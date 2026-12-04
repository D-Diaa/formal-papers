/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Brislawn–Birman Box-Averaging Trace Formula for $L^2$ Integral Operators

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`). When an $L^2$ kernel $K$ is
merely measurable rather than continuous, restricting $K$ directly to the diagonal $\{(t, t)\}$ is
ill-defined because the diagonal has product measure zero. Brislawn (1988) proved that for any
trace-class integral operator $\mathcal{T}_K$ on $L^2(E)$ ($E \subseteq \mathbb{R}$ measurable),
symmetric $2\varepsilon \times 2\varepsilon$ box averaging around the diagonal regularizes the
zero-extended kernel $K^\circ \in L^2(\mathbb{R}^2)$ so that the diagonal integral of the box
averages converges as $\varepsilon \to 0^+$ to the canonical operator trace
$\mathrm{tr}(\mathcal{T}_K)$. Birman (1989/2015) gave a transparent operator-theoretic proof by
factoring $K = K_1 \diamond K_2$ in $L^2$ and reducing 2D diagonal box averaging to strong $L^2$
continuity of 1D symmetric coordinate averages.

## Main declarations

- `PaperLib.MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_compKernelL2`,
  `PaperLib.MeasureTheory.nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_iff_exists_compKernelL2`,
  `PaperLib.MeasureTheory.mem_traceClass_hilbertSchmidtIntegralCLM_iff_exists_compKernelL2`,
  `PaperLib.MeasureTheory.exists_compKernelL2_and_operatorTrace_eq`,
  `PaperLib.MeasureTheory.summable_norm_inner_hilbertSchmidtIntegralCLM`.
- `PaperLib.MeasureTheory.memLp_indicator_prod_kernel`,
  `PaperLib.MeasureTheory.extendZeroKernelL2`,
  `PaperLib.MeasureTheory.extendZeroKernelL2_def`,
  `PaperLib.MeasureTheory.coeFn_extendZeroKernelL2`,
  `PaperLib.MeasureTheory.coeFn_extendZeroKernelL2_of_ae_eq`,
  `PaperLib.MeasureTheory.extendZeroKernelL2_compKernelL2`,
  `PaperLib.MeasureTheory.integral_swap_mul_extendZeroKernelL2`.
- `PaperLib.MeasureTheory.fstBoxAvgFun`, `PaperLib.MeasureTheory.memLp_fstBoxAvgFun`,
  `PaperLib.MeasureTheory.fstBoxAvgL2`, `PaperLib.MeasureTheory.fstBoxAvgL2_def`,
  `PaperLib.MeasureTheory.coeFn_fstBoxAvgL2`,
  `PaperLib.MeasureTheory.norm_fstBoxAvgL2_apply_le`,
  `PaperLib.MeasureTheory.norm_fstBoxAvgL2_le`, `PaperLib.MeasureTheory.tendsto_fstBoxAvgL2`.
- `PaperLib.MeasureTheory.kernelBoxAvg`, `PaperLib.MeasureTheory.kernelBoxAvg_def`,
  `PaperLib.MeasureTheory.kernelBoxAvg_eq_setIntegral_abs`,
  `PaperLib.MeasureTheory.kernelBoxAvg_eq_of_ae_eq`,
  `PaperLib.MeasureTheory.integrableOn_kernelBoxAvg_diag`,
  `PaperLib.MeasureTheory.tendsto_setIntegral_kernelBoxAvg_diag_operatorTrace`,
  `PaperLib.MeasureTheory.tendsto_setIntegral_kernelBoxAvg_diag_tsum`,
  `PaperLib.MeasureTheory.integrableOn_Icc_kernelBoxAvg_diag`,
  `PaperLib.MeasureTheory.tendsto_setIntegral_Icc_kernelBoxAvg_diag_operatorTrace`,
  `PaperLib.MeasureTheory.tendsto_setIntegral_Icc_kernelBoxAvg_diag_tsum`.
- `PaperLib.MeasureTheory.unitIcc_const_one_trace_and_kernelBoxAvg`,
  `PaperLib.MeasureTheory.exists_unitIcc_hilbertSchmidt_nuclearENorm_eq_top_not_summable_diag`.
-/

public section

noncomputable section

open Filter Function Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace PaperLib

namespace MeasureTheory

open _root_.MeasureTheory

/-! ### Part 1: Kernel composition characterization of trace-class $L^2$ integral operators -/

section CompositionCharacterization

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- **Integral trace of a composed $L^2$ kernel**: for any $K_1, K_2 \in L^2(\mu \otimes \mu)$ on a
$\sigma$-finite measure space $(\alpha, \mu)$, the canonical operator trace of
$\mathcal{T}_{K_1 \diamond K_2}$ equals
$\int_{\alpha \times \alpha} K_1(y, x)\,K_2(x, y)\,d(\mu \otimes \mu)(x, y)$. -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_compKernelL2 (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    (hilbertSchmidtIntegralCLM (compKernelL2 K₁ K₂)).operatorTrace =
      ∫ p : α × α, K₁ p.swap * K₂ p ∂(μ.prod μ) := by
  rw [hilbertSchmidtIntegralCLM_compKernelL2,
    PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM]

/-- **Kernel composition characterization of trace-class $L^2$ integral operators (nuclear gauge
form)**: on a $\sigma$-finite measure space $(\alpha, \mu)$, the Hilbert–Schmidt integral operator
$\mathcal{T}_K$ has finite nuclear gauge if and only if $K = K_1 \diamond K_2$ for some kernels
$K_1, K_2 \in L^2(\mu \otimes \mu)$. -/
theorem nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_iff_exists_compKernelL2
    {K : Lp 𝕜 2 (μ.prod μ)} :
    (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤ ↔
      ∃ K₁ K₂ : Lp 𝕜 2 (μ.prod μ), K = compKernelL2 K₁ K₂ := by
  constructor
  · intro hK
    have hmem : hilbertSchmidtIntegralCLM K ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
          (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)).finiteSubmodule := by
      rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
    obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
      ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hmem
    obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
    obtain ⟨K₁, hK₁, -⟩ := PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq b _
      ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).1 hS₂.adjoint)
    obtain ⟨K₂, hK₂, -⟩ := PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq b S₁
      ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).1 hS₁)
    refine ⟨K₁, K₂, PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_injective ?_⟩
    rw [hilbertSchmidtIntegralCLM_compKernelL2, hK₁, hK₂, ← hfac]
  · rintro ⟨K₁, K₂, rfl⟩
    rw [hilbertSchmidtIntegralCLM_compKernelL2]
    exact (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM
        K₁).nuclearENorm_comp_lt_top
      (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K₂)

/-- **Kernel composition characterization of trace-class $L^2$ integral operators (submodule
form)**: $\mathcal{T}_K$ belongs to the trace-class submodule on $L^2(\mu)$ if and only if
$K = K_1 \diamond K_2$ for some $K_1, K_2 \in L^2(\mu \otimes \mu)$. -/
theorem mem_traceClass_hilbertSchmidtIntegralCLM_iff_exists_compKernelL2
    {K : Lp 𝕜 2 (μ.prod μ)} :
    hilbertSchmidtIntegralCLM K ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
        (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)).finiteSubmodule ↔
      ∃ K₁ K₂ : Lp 𝕜 2 (μ.prod μ), K = compKernelL2 K₁ K₂ := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  exact nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_iff_exists_compKernelL2

/-- **Simultaneous $L^2$ kernel factorization and integral trace formula**: every $L^2$ kernel $K$
whose integral operator $\mathcal{T}_K$ has finite nuclear gauge factors as $K = K_1 \diamond K_2$
with
$\mathrm{tr}(\mathcal{T}_K) = \int_{\alpha \times \alpha} K_1(y, x)\,K_2(x, y)\,d(\mu \otimes \mu)$.
-/
theorem exists_compKernelL2_and_operatorTrace_eq {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤) :
    ∃ K₁ K₂ : Lp 𝕜 2 (μ.prod μ),
      K = compKernelL2 K₁ K₂ ∧
      (hilbertSchmidtIntegralCLM K).operatorTrace =
        ∫ p : α × α, K₁ p.swap * K₂ p ∂(μ.prod μ) := by
  obtain ⟨K₁, K₂, rfl⟩ :=
    nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_iff_exists_compKernelL2.1 hK
  exact ⟨K₁, K₂, rfl, operatorTrace_hilbertSchmidtIntegralCLM_compKernelL2 K₁ K₂⟩

/-- **Absolute diagonal summability of trace-class $L^2$ integral operators**: when
$\mathcal{T}_K$ has finite nuclear gauge, the diagonal inner-product series is absolutely summable
in every Hilbert basis $b$ of $L^2(\mu)$. -/
theorem summable_norm_inner_hilbertSchmidtIntegralCLM {ι : Type*}
    {K : Lp 𝕜 2 (μ.prod μ)} (hK : (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤)
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) :
    Summable fun i : ι ↦ ‖⟪b i, hilbertSchmidtIntegralCLM K (b i)⟫_𝕜‖ := by
  have hmem : hilbertSchmidtIntegralCLM K ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
        (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  exact ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem b

end CompositionCharacterization

/-! ### Part 2: Zero extension of kernels from $E \times E$ to $\mathbb{R} \times \mathbb{R}$ -/

section ZeroExtensionPrelim

private theorem indicator_ae_eq_of_ae_eq_restrict {α β : Type*} [MeasurableSpace α] [Zero β]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f g : α → β}
    (h : f =ᵐ[μ.restrict s] g) : s.indicator f =ᵐ[μ] s.indicator g := by
  filter_upwards [(ae_restrict_iff' hs).1 h] with x hx
  by_cases hxs : x ∈ s <;> simp [hxs, hx]

private theorem ae_eq_prod_fst_slice_real {ε : Type*} {f g : ℝ × ℝ → ε}
    (h : f =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)] g) :
    ∀ᵐ q : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      ∀ᵐ y : ℝ ∂volume, f (q.1, y) = g (q.1, y) :=
  (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).tendsto_ae.eventually (Measure.ae_ae_of_ae_prod h)

private theorem ae_eq_prod_snd_slice_real {ε : Type*} {f g : ℝ × ℝ → ε}
    (h : f =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)] g) :
    ∀ᵐ q : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      ∀ᵐ y : ℝ ∂volume, f (y, q.2) = g (y, q.2) :=
  (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp h)

end ZeroExtensionPrelim

section ZeroExtension

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For a measurable subset $E \subseteq \mathbb{R}$ and $K \in L^2(E \times E)$, extending $K$ by
zero outside $E \times E$ yields a square-integrable function on $\mathbb{R} \times \mathbb{R}$. -/
theorem memLp_indicator_prod_kernel (E : Set ℝ) (hE : MeasurableSet E)
    (K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))) :
    MemLp ((E ×ˢ E).indicator K) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [memLp_indicator_iff_restrict (hE.prod hE).nullMeasurableSet, ← Measure.prod_restrict]
  exact Lp.memLp K

/-- **Isometric zero extension** $K \mapsto K^\circ$ of $L^2$ kernels from $E \times E$ to
$\mathbb{R} \times \mathbb{R}$, sending $K$ to the $L^2(\mathbb{R} \times \mathbb{R})$ class of
$(E \times E).\mathrm{indicator}\;K$. -/
@[expose]
def extendZeroKernelL2 (E : Set ℝ) (hE : MeasurableSet E) :
    Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)) →ₗᵢ[𝕜]
      Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) where
  toFun K := (memLp_indicator_prod_kernel E hE K).toLp ((E ×ˢ E).indicator K)
  map_add' K₁ K₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have hadd : (⇑(K₁ + K₂) : ℝ × ℝ → 𝕜) =ᵐ[
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (E ×ˢ E)] ⇑K₁ + ⇑K₂ := by
      rw [← Measure.prod_restrict]; exact Lp.coeFn_add K₁ K₂
    filter_upwards [indicator_ae_eq_of_ae_eq_restrict (hE.prod hE) hadd] with p hp
    rw [hp]
    by_cases hpE : p ∈ E ×ˢ E <;> simp [hpE]
  map_smul' c K := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have hsmul : (⇑(c • K) : ℝ × ℝ → 𝕜) =ᵐ[
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (E ×ˢ E)] c • ⇑K := by
      rw [← Measure.prod_restrict]; exact Lp.coeFn_smul c K
    filter_upwards [indicator_ae_eq_of_ae_eq_restrict (hE.prod hE) hsmul] with p hp
    rw [hp]
    by_cases hpE : p ∈ E ×ˢ E <;> simp [hpE]
  norm_map' K := by
    change ‖(memLp_indicator_prod_kernel E hE K).toLp ((E ×ˢ E).indicator K)‖ = ‖K‖
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_indicator_eq_eLpNorm_restrict (hE.prod hE).nullMeasurableSet,
      ← Measure.prod_restrict]

theorem extendZeroKernelL2_def (E : Set ℝ) (hE : MeasurableSet E)
    (K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))) :
    extendZeroKernelL2 E hE K =
      (memLp_indicator_prod_kernel E hE K).toLp ((E ×ˢ E).indicator K) :=
  rfl

/-- `extendZeroKernelL2 E hE K` agrees almost everywhere on $\mathbb{R} \times \mathbb{R}$ with
$(E \times E).\mathrm{indicator}\;K$. -/
theorem coeFn_extendZeroKernelL2 (E : Set ℝ) (hE : MeasurableSet E)
    (K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))) :
    extendZeroKernelL2 E hE K =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      (E ×ˢ E).indicator K :=
  MemLp.coeFn_toLp (memLp_indicator_prod_kernel E hE K)

/-- For any representative $k$ of $K$ on $E \times E$, `extendZeroKernelL2 E hE K` agrees almost
everywhere on $\mathbb{R} \times \mathbb{R}$ with $(E \times E).\mathrm{indicator}\;k$. -/
theorem coeFn_extendZeroKernelL2_of_ae_eq (E : Set ℝ) (hE : MeasurableSet E)
    {K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))}
    {k : ℝ × ℝ → 𝕜}
    (hk : K =ᵐ[((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)] k) :
    extendZeroKernelL2 E hE K =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      (E ×ˢ E).indicator k := by
  have hk' : (⇑K : ℝ × ℝ → 𝕜) =ᵐ[
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (E ×ˢ E)] k := by
    rwa [← Measure.prod_restrict]
  exact (coeFn_extendZeroKernelL2 E hE K).trans (indicator_ae_eq_of_ae_eq_restrict (hE.prod hE) hk')

/-- **Global composition compatibility of zero extension**: zero-extending a composed kernel from
$E \times E$ to $\mathbb{R} \times \mathbb{R}$ equals composing the zero-extended factors on
$\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem extendZeroKernelL2_compKernelL2 (E : Set ℝ) (hE : MeasurableSet E)
    (K₁ K₂ : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))) :
    extendZeroKernelL2 E hE (compKernelL2 K₁ K₂) =
      compKernelL2 (extendZeroKernelL2 E hE K₁) (extendZeroKernelL2 E hE K₂) := by
  symm
  refine compKernelL2_eq_iff.2 ?_
  filter_upwards [ae_eq_prod_fst_slice_real (coeFn_extendZeroKernelL2 E hE K₁),
    ae_eq_prod_snd_slice_real (coeFn_extendZeroKernelL2 E hE K₂),
    coeFn_extendZeroKernelL2_of_ae_eq E hE (coeFn_compKernelL2 K₁ K₂)] with q hq1 hq2 hcomp
  rw [hcomp]
  have hint :
      (∫ y : ℝ, extendZeroKernelL2 E hE K₁ (q.1, y) * extendZeroKernelL2 E hE K₂ (y, q.2)) =
        ∫ y : ℝ, (E ×ˢ E).indicator K₁ (q.1, y) * (E ×ˢ E).indicator K₂ (y, q.2) :=
    integral_congr_ae ((hq1.and hq2).mono fun y hy ↦ by
      dsimp only
      rw [hy.1, hy.2])
  rw [hint]
  by_cases hq : q ∈ E ×ˢ E
  · have hq1E : q.1 ∈ E := hq.1
    have hq2E : q.2 ∈ E := hq.2
    rw [Set.indicator_of_mem hq, ← integral_indicator hE]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ E
    · have h1 : (q.1, y) ∈ E ×ˢ E := ⟨hq1E, hy⟩
      have h2 : (y, q.2) ∈ E ×ˢ E := ⟨hy, hq2E⟩
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : (q.1, y) ∉ E ×ˢ E := fun h ↦ hy h.2
      simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem h1, zero_mul]
  · rw [Set.indicator_of_notMem hq]
    have hzero :
        (fun y : ℝ ↦ (E ×ˢ E).indicator K₁ (q.1, y) * (E ×ˢ E).indicator K₂ (y, q.2)) = 0 := by
      ext y
      by_cases hq1E : q.1 ∈ E
      · have h2 : (y, q.2) ∉ E ×ˢ E := fun h ↦ hq ⟨hq1E, h.2⟩
        simp only [Set.indicator_of_notMem h2, mul_zero, Pi.zero_apply]
      · have h1 : (q.1, y) ∉ E ×ˢ E := fun h ↦ hq1E h.1
        simp only [Set.indicator_of_notMem h1, zero_mul, Pi.zero_apply]
    rw [hzero, Pi.zero_def, integral_zero]

/-- **Swapped trace-pairing invariance under zero extension**: for all
$K_1, K_2 \in L^2(E \times E)$, integrating $K_1^\circ(y, x)\,K_2^\circ(x, y)$ over
$\mathbb{R} \times \mathbb{R}$ equals integrating $K_1(y, x)\,K_2(x, y)$ over $E \times E$. -/
theorem integral_swap_mul_extendZeroKernelL2 (E : Set ℝ) (hE : MeasurableSet E)
    (K₁ K₂ : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))) :
    ∫ p : ℝ × ℝ, extendZeroKernelL2 E hE K₁ p.swap * extendZeroKernelL2 E hE K₂ p
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ∫ p : ℝ × ℝ, K₁ p.swap * K₂ p
        ∂(((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)) := by
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp
    (coeFn_extendZeroKernelL2 E hE K₁)
  calc ∫ p : ℝ × ℝ, extendZeroKernelL2 E hE K₁ p.swap * extendZeroKernelL2 E hE K₂ p
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
      = ∫ p : ℝ × ℝ, (E ×ˢ E).indicator K₁ p.swap * (E ×ˢ E).indicator K₂ p
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        refine integral_congr_ae ?_
        filter_upwards [hswap, coeFn_extendZeroKernelL2 E hE K₂] with p hp1 hp2
        have hp1' : extendZeroKernelL2 E hE K₁ p.swap = (E ×ˢ E).indicator K₁ p.swap := hp1
        rw [hp1', hp2]
    _ = ∫ p : ℝ × ℝ, (E ×ˢ E).indicator (fun p ↦ K₁ p.swap * K₂ p) p
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ E ×ˢ E
        · have hps : p.swap ∈ E ×ˢ E := ⟨hp.2, hp.1⟩
          simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hps]
        · simp only [Set.indicator_of_notMem hp, mul_zero]
    _ = ∫ p : ℝ × ℝ, K₁ p.swap * K₂ p
          ∂(((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)) := by
        let g : ℝ × ℝ → 𝕜 := fun p ↦ K₁ p.swap * K₂ p
        change (∫ p : ℝ × ℝ, (E ×ˢ E).indicator g p
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
          ∫ p : ℝ × ℝ, g p
            ∂(((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))
        rw [integral_indicator (hE.prod hE), Measure.prod_restrict]

end ZeroExtension

/-! ### Part 3: Coordinate box averaging in $L^2(\mathbb{R}^2)$ and the Brislawn–Birman theorem -/

section BoxAveragingPrelim

private theorem setIntegral_Icc_sub_add_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (g : ℝ → E') (t ε : ℝ) :
    ∫ θ in Set.Icc (t - ε) (t + ε), g θ = ∫ u in Set.Icc (-ε) ε, g (t + u) := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_add_left_eq_self _ t]
  congr 1 with u
  by_cases hu : u ∈ Set.Icc (-ε) ε
  · have htu : t + u ∈ Set.Icc (t - ε) (t + ε) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [Set.indicator_of_mem hu, Set.indicator_of_mem htu]
  · have htu : t + u ∉ Set.Icc (t - ε) (t + ε) := fun h ↦
      hu ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem htu]

private theorem measurePreserving_shear_fst (u : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + u, p.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (measurePreserving_add_right (volume : Measure ℝ) u).prod (MeasurePreserving.id _)

private theorem measurePreserving_shear3 (ν : Measure ℝ) [SFinite ν] :
    MeasurePreserving (fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.1 + q.2, q.1.2), q.2))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod ν)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod ν) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.1 + q.2, q.1.2), q.2)) :=
    ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd).prodMk measurable_snd
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm hs, Measure.prod_apply_symm (hm hs)]
  exact lintegral_congr fun u ↦ (measurePreserving_shear_fst u).measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

private theorem box_set_eq_Icc_prod_Icc (t τ ε : ℝ) :
    {p : ℝ × ℝ | |t - p.1| ≤ ε ∧ |τ - p.2| ≤ ε} =
      Set.Icc (t - ε) (t + ε) ×ˢ Set.Icc (τ - ε) (τ + ε) := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem eLpNorm_two_sq_eq_lintegral {α E' : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E'] {μ : Measure α} {f : α → E'} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

end BoxAveragingPrelim

section BoxAveraging

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem aestronglyMeasurable_shifted_fst {f : ℝ × ℝ → 𝕜}
    (hf : AEStronglyMeasurable f ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (ν : Measure ℝ) [SigmaFinite ν] :
    AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ f (q.1.1 + q.2, q.1.2))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod ν) :=
  hf.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst.comp (measurePreserving_shear3 ν).quasiMeasurePreserving)

private theorem enorm_integral_mul_le_eLpNorm_two_aux {β : Type*} [MeasurableSpace β]
    {ν : Measure β} (f g : β → 𝕜) :
    ‖∫ y, f y * g y ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm g 2 ν :=
  ((eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one).trans
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := 2) (q := 2) zero_lt_one)

private theorem enorm_sq_inv_smul_setIntegral_Icc_le {ε : ℝ} (hε : 0 < ε) (g : ℝ → 𝕜) :
    ‖(2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, g u‖ₑ ^ 2 ≤
      (ENNReal.ofReal (2 * ε))⁻¹ * ∫⁻ u in Set.Icc (-ε) ε, ‖g u‖ₑ ^ 2 := by
  by_cases hg : Integrable g ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))
  · have hc0 : ENNReal.ofReal (2 * ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hctop : ENNReal.ofReal (2 * ε) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hν_univ : ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) Set.univ =
        ENNReal.ofReal (2 * ε) := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; congr 1; ring
    have h1_sq : eLpNorm (fun _ : ℝ ↦ (1 : 𝕜)) 2
        ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) ^ 2 = ENNReal.ofReal (2 * ε) := by
      rw [eLpNorm_two_sq_eq_lintegral aestronglyMeasurable_const]
      simp [hν_univ]
    have hg_sq := eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable
    have hcs : ‖∫ u in Set.Icc (-ε) ε, g u‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * ε) * ∫⁻ u in Set.Icc (-ε) ε, ‖g u‖ₑ ^ 2 := by
      have hmul := pow_le_pow_left' (enorm_integral_mul_le_eLpNorm_two_aux
        (ν := (volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) (fun _ ↦ (1 : 𝕜)) g) 2
      simpa only [one_mul, mul_pow, h1_sq, hg_sq] using hmul
    have hsmul : ‖(2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, g u‖ₑ =
        (ENNReal.ofReal (2 * ε))⁻¹ * ‖∫ u in Set.Icc (-ε) ε, g u‖ₑ := by
      rw [eNorm_smul, Real.eNorm_of_nonneg (inv_nonneg.2 (by positivity)),
        ENNReal.ofReal_inv_of_pos (by positivity)]
    set c := ENNReal.ofReal (2 * ε)
    set L := ∫⁻ u in Set.Icc (-ε) ε, ‖g u‖ₑ ^ 2
    calc ‖(2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, g u‖ₑ ^ 2
        = (c⁻¹ * c⁻¹) * ‖∫ u in Set.Icc (-ε) ε, g u‖ₑ ^ 2 := by rw [hsmul, mul_pow, sq]
      _ ≤ (c⁻¹ * c⁻¹) * (c * L) := by gcongr
      _ = c⁻¹ * (c⁻¹ * c) * L := by rw [mul_assoc, ← mul_assoc c⁻¹ c L, ← mul_assoc]
      _ = c⁻¹ * L := by rw [ENNReal.inv_mul_cancel hc0 hctop, mul_one]
  · simp [integral_undef hg]

private theorem lintegral_sq_inv_smul_setIntegral_Icc_le {ε : ℝ} (hε : 0 < ε)
    {G : (ℝ × ℝ) × ℝ → 𝕜}
    (hG : AEStronglyMeasurable G
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
        ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε)))) :
    (∫⁻ (p : ℝ × ℝ), ‖(2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, G (p, u)‖ₑ ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) ≤
      (ENNReal.ofReal (2 * ε))⁻¹ *
        ∫⁻ (u : ℝ) in Set.Icc (-ε) ε,
          ∫⁻ (p : ℝ × ℝ), ‖G (p, u)‖ₑ ^ 2 ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hG_aem : AEMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ ‖G q‖ₑ ^ 2)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
        ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))) :=
    hG.eNorm.pow_const 2
  calc ∫⁻ (p : ℝ × ℝ), ‖(2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, G (p, u)‖ₑ ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
      ≤ ∫⁻ (p : ℝ × ℝ), (ENNReal.ofReal (2 * ε))⁻¹ * (∫⁻ u in Set.Icc (-ε) ε, ‖G (p, u)‖ₑ ^ 2)
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        lintegral_mono fun p : ℝ × ℝ ↦
          enorm_sq_inv_smul_setIntegral_Icc_le hε fun u ↦ G (p, u)
    _ = (ENNReal.ofReal (2 * ε))⁻¹ *
          ∫⁻ (p : ℝ × ℝ), (∫⁻ (u : ℝ) in Set.Icc (-ε) ε, ‖G (p, u)‖ₑ ^ 2)
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        lintegral_const_mul'' _ hG_aem.lintegral_prod_right'
    _ = (ENNReal.ofReal (2 * ε))⁻¹ *
          ∫⁻ (u : ℝ) in Set.Icc (-ε) ε,
            ∫⁻ (p : ℝ × ℝ), ‖G (p, u)‖ₑ ^ 2
              ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        rw [← lintegral_prod _ hG_aem, lintegral_prod_symm _ hG_aem]

private theorem lintegral_shifted_fst_sq_eq
    (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) (u : ℝ) :
    (∫⁻ p : ℝ × ℝ, ‖F (p.1 + u, p.2)‖ₑ ^ 2 ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      eLpNorm F 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ^ 2 := by
  have h := eLpNorm_two_sq_eq_lintegral
    ((Lp.aestronglyMeasurable F).comp_measurePreserving (measurePreserving_shear_fst u))
  rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable F) (measurePreserving_shear_fst u)]
    at h
  exact h.symm

/-- Pointwise first-coordinate 1D symmetric box-averaging function on $\mathbb{R} \times \mathbb{R}$
(vanishing for $\varepsilon \le 0$). -/
def fstBoxAvgFun (ε : ℝ) (F : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) : 𝕜 :=
  if 0 < ε then (2 * ε)⁻¹ • ∫ θ in Set.Icc (p.1 - ε) (p.1 + ε), F (θ, p.2) else 0

private theorem fstBoxAvgFun_eq_shift_of_pos {ε : ℝ} (hε : 0 < ε) (F : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    fstBoxAvgFun ε F p = (2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, F (p.1 + u, p.2) := by
  rw [fstBoxAvgFun, ite_eq_left hε, setIntegral_Icc_sub_add_eq (fun θ ↦ F (θ, p.2)) p.1 ε]

private theorem eLpNorm_fstBoxAvgFun_le (ε : ℝ)
    (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    eLpNorm (fstBoxAvgFun ε F) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ≤
      eLpNorm F 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  by_cases hε : 0 < ε
  · have hc0 : ENNReal.ofReal (2 * ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hctop : ENNReal.ofReal (2 * ε) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hν_univ : ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) Set.univ =
        ENNReal.ofReal (2 * ε) := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; congr 1; ring
    have hshift_meas := aestronglyMeasurable_shifted_fst (Lp.aestronglyMeasurable F)
      ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))
    have havg_meas : AEStronglyMeasurable (fstBoxAvgFun ε F)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [funext (fstBoxAvgFun_eq_shift_of_pos hε F)]
      exact hshift_meas.integral_prod_right'.const_smul (2 * ε)⁻¹
    rw [← ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 2)]
    simp only [ENNReal.rpow_two, eLpNorm_two_sq_eq_lintegral havg_meas]
    calc ∫⁻ p : ℝ × ℝ, ‖fstBoxAvgFun ε F p‖ₑ ^ 2
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
        = ∫⁻ p : ℝ × ℝ, ‖(2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, F (p.1 + u, p.2)‖ₑ ^ 2
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          lintegral_congr fun p ↦ by rw [fstBoxAvgFun_eq_shift_of_pos hε]
      _ ≤ (ENNReal.ofReal (2 * ε))⁻¹ *
            ∫⁻ (u : ℝ) in Set.Icc (-ε) ε,
              ∫⁻ (p : ℝ × ℝ), ‖F (p.1 + u, p.2)‖ₑ ^ 2
                ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          lintegral_sq_inv_smul_setIntegral_Icc_le hε hshift_meas
      _ = (ENNReal.ofReal (2 * ε))⁻¹ *
            ∫⁻ _ in Set.Icc (-ε) ε,
              eLpNorm F 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ^ 2 := by
          congr 1
          exact lintegral_congr fun u ↦ lintegral_shifted_fst_sq_eq F u
      _ = eLpNorm F 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ^ 2 := by
          rw [lintegral_const, hν_univ, mul_comm (eLpNorm F 2 _ ^ 2), ← mul_assoc,
            ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  · have hz : fstBoxAvgFun ε F = 0 := funext fun p ↦ by simp [fstBoxAvgFun, hε]
    rw [hz]; simp

/-- For every $\varepsilon \in \mathbb{R}$ and $F \in L^2(\mathbb{R} \times \mathbb{R})$, the 1D
first-coordinate symmetric box average `fstBoxAvgFun ε F` belongs to
$L^2(\mathbb{R} \times \mathbb{R})$. -/
theorem memLp_fstBoxAvgFun (ε : ℝ)
    (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    MemLp (fstBoxAvgFun ε F) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (eLpNorm_fstBoxAvgFun_le ε F).trans_lt (Lp.eLpNorm_lt_top F)

private theorem ae_integrable_shifted_fst (ε : ℝ)
    (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      Integrable (fun u ↦ F (p.1 + u, p.2)) ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) := by
  have : Fact ((volume : Measure ℝ) (Set.Icc (-ε) ε) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hshift_meas := aestronglyMeasurable_shifted_fst (Lp.aestronglyMeasurable F)
    ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))
  have hmem2 : MemLp (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1 + q.2, q.1.2)) 2
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
        ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))) := by
    rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 2)]
    simp only [ENNReal.rpow_two, eLpNorm_two_sq_eq_lintegral hshift_meas]
    have hG_aem : AEMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ ‖F (q.1.1 + q.2, q.1.2)‖ₑ ^ 2)
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
          ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))) :=
      hshift_meas.eNorm.pow_const 2
    rw [lintegral_prod_symm _ hG_aem,
      lintegral_congr fun u ↦ lintegral_shifted_fst_sq_eq F u, lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (Lp.eLpNorm_lt_top F)) (measure_lt_top _ _)
  exact hmem2.ae_memLp_prod_right.mono fun _ hp ↦ hp.integrable one_le_two

/-- **First-coordinate 1D symmetric box-averaging operator** $M_{1, \varepsilon}$ on
$L^2(\mathbb{R} \times \mathbb{R})$, sending $F$ to the class of
$(t, \xi) \mapsto (2\varepsilon)^{-1}
\int_{t - \varepsilon}^{t + \varepsilon} F(\theta, \xi)\,d\theta$ for $\varepsilon > 0$ (and $0$
when $\varepsilon \le 0$). -/
@[expose]
def fstBoxAvgL2 (ε : ℝ) :
    Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) →L[𝕜]
      Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  LinearMap.mkContinuous
    { toFun F := (memLp_fstBoxAvgFun ε F).toLp (fstBoxAvgFun ε F)
      map_add' F₁ F₂ := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        by_cases hε : 0 < ε
        · have h_ae :
              ∀ᵐ q : (ℝ × ℝ) × ℝ ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
                  ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))),
                (F₁ + F₂) (q.1.1 + q.2, q.1.2) =
                  F₁ (q.1.1 + q.2, q.1.2) + F₂ (q.1.1 + q.2, q.1.2) :=
            (Measure.quasiMeasurePreserving_fst.comp
              (measurePreserving_shear3 _).quasiMeasurePreserving).tendsto_ae.eventually
              (Lp.coeFn_add F₁ F₂)
          filter_upwards [ae_integrable_shifted_fst ε F₁, ae_integrable_shifted_fst ε F₂,
            Measure.ae_ae_of_ae_prod h_ae] with p hi1 hi2 hp
          rw [fstBoxAvgFun_eq_shift_of_pos hε, Pi.add_apply, fstBoxAvgFun_eq_shift_of_pos hε,
            fstBoxAvgFun_eq_shift_of_pos hε, ← smul_add, ← integral_add hi1 hi2]
          exact congrArg ((2 * ε)⁻¹ • ·) (integral_congr_ae hp)
        · exact .of_forall fun p ↦ by simp [fstBoxAvgFun, hε]
      map_smul' c F := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        by_cases hε : 0 < ε
        · have h_ae :
              ∀ᵐ q : (ℝ × ℝ) × ℝ ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
                  ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))),
                (c • F) (q.1.1 + q.2, q.1.2) = c • F (q.1.1 + q.2, q.1.2) :=
            (Measure.quasiMeasurePreserving_fst.comp
              (measurePreserving_shear3 _).quasiMeasurePreserving).tendsto_ae.eventually
              (Lp.coeFn_smul c F)
          filter_upwards [Measure.ae_ae_of_ae_prod h_ae] with p hp
          rw [fstBoxAvgFun_eq_shift_of_pos hε, Pi.smul_apply, fstBoxAvgFun_eq_shift_of_pos hε,
            smul_comm c (2 * ε)⁻¹, ← integral_smul c]
          exact congrArg ((2 * ε)⁻¹ • ·) (integral_congr_ae hp)
        · exact .of_forall fun p ↦ by simp [fstBoxAvgFun, hε] }
    1 fun F ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_fstBoxAvgFun_le ε F)

theorem fstBoxAvgL2_def (ε : ℝ)
    (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    fstBoxAvgL2 ε F = (memLp_fstBoxAvgFun ε F).toLp (fstBoxAvgFun ε F) :=
  rfl

/-- For $\varepsilon > 0$, `fstBoxAvgL2 ε F` agrees almost everywhere on
$\mathbb{R} \times \mathbb{R}$ with
$(t, \xi) \mapsto (2\varepsilon)^{-1}
\int_{t - \varepsilon}^{t + \varepsilon} F(\theta, \xi)\,d\theta$. -/
theorem coeFn_fstBoxAvgL2 {ε : ℝ} (hε : 0 < ε)
    (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    fstBoxAvgL2 ε F =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      fun p : ℝ × ℝ ↦ (2 * ε)⁻¹ • ∫ θ in Set.Icc (p.1 - ε) (p.1 + ε), F (θ, p.2) :=
  (MemLp.coeFn_toLp (memLp_fstBoxAvgFun ε F)).mono fun p hp ↦ by
    rw [fstBoxAvgL2_def, hp, fstBoxAvgFun, ite_eq_left hε]

/-- **Contractivity of 1D coordinate box averaging**:
$\|M_{1, \varepsilon} F\|_{L^2} \le \|F\|_{L^2}$. -/
theorem norm_fstBoxAvgL2_apply_le (ε : ℝ)
    (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    ‖fstBoxAvgL2 ε F‖ ≤ ‖F‖ := by
  have h := (fstBoxAvgL2 (𝕜 := 𝕜) ε).le_opNorm F
  exact h.trans (mul_le_of_le_one_left (norm_nonneg F)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Operator norm bound $\|M_{1, \varepsilon}\| \le 1$ on $L^2(\mathbb{R} \times \mathbb{R})$. -/
theorem norm_fstBoxAvgL2_le (ε : ℝ) :
    ‖fstBoxAvgL2 (𝕜 := 𝕜) ε‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem continuous_compMeasurePreserving_shear_fst
    (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    Continuous (fun u : ℝ ↦
      Lp.compMeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + u, p.2))
        (measurePreserving_shear_fst u) F) := by
  let g : C(ℝ, C(ℝ × ℝ, ℝ × ℝ)) :=
    ContinuousMap.curry
      ⟨fun up : ℝ × (ℝ × ℝ) ↦ (up.2.1 + up.1, up.2.2),
        (continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd⟩
  exact continuous_const.compMeasurePreservingLp g.continuous
    (fun u ↦ measurePreserving_shear_fst u) ENNReal.ofNat_ne_top

/-- **Birman's $L^2$ approximation lemma**: as $\varepsilon \to 0^+$, the 1D symmetric coordinate
box average $M_{1, \varepsilon} F$ converges to $F$ in $L^2(\mathbb{R} \times \mathbb{R})$ norm. -/
theorem tendsto_fstBoxAvgL2 (F : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    Tendsto (fun ε : ℝ ↦ fstBoxAvgL2 ε F) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 F) := by
  let τ : ℝ → Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := fun u ↦
    Lp.compMeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + u, p.2)) (measurePreserving_shear_fst u) F
  have hcont : Continuous (fun u : ℝ ↦ ‖τ u - F‖) :=
    ((continuous_compMeasurePreserving_shear_fst F).sub continuous_const).norm
  have hzero : ‖τ 0 - F‖ = 0 := by
    have hτ0 : τ 0 = F := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving F (measurePreserving_shear_fst 0)] with p hp
      have hp' : τ 0 p = F (p.1 + 0, p.2) := hp
      simpa only [add_zero] using hp'
    rw [hτ0, sub_self, norm_zero]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hball_nhds : Metric.ball (0 : ℝ) (δ / 2) ∈ 𝓝 ‖τ 0 - F‖ := by
    rw [hzero]; exact Metric.ball_mem_nhds 0 (by positivity)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 <|
    hcont.continuousAt.preimage_mem_nhds hball_nhds
  refine mem_nhdsWithin.2 ⟨Metric.ball 0 (r / 2), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), fun ε ⟨hε_ball, hε0⟩ ↦ ?_⟩
  have hε_pos : 0 < ε := hε0
  have hε_lt : ε < r / 2 := by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_ball
  have hc0 : ENNReal.ofReal (2 * ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hctop : ENNReal.ofReal (2 * ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hν_univ : ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε)) Set.univ =
      ENNReal.ofReal (2 * ε) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; congr 1; ring
  have hsub_ae : ⇑(fstBoxAvgL2 ε F - F) =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      fun p : ℝ × ℝ ↦ (2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, (F (p.1 + u, p.2) - F p) := by
    have : Fact ((volume : Measure ℝ) (Set.Icc (-ε) ε) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    filter_upwards [Lp.coeFn_sub (fstBoxAvgL2 ε F) F, coeFn_fstBoxAvgL2 hε_pos F,
      ae_integrable_shifted_fst ε F] with p hsub havg hint
    rw [hsub, Pi.sub_apply, havg, setIntegral_Icc_sub_add_eq (fun θ ↦ F (θ, p.2)) p.1 ε]
    have hconst_eq : (2 * ε)⁻¹ • ∫ _ : ℝ in Set.Icc (-ε) ε, F p = F p := by
      rw [integral_const, Measure.real, hν_univ, ENNReal.toReal_ofReal (by positivity),
        smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    calc ((2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, F (p.1 + u, p.2)) - F p
        = ((2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, F (p.1 + u, p.2)) -
            ((2 * ε)⁻¹ • ∫ _ : ℝ in Set.Icc (-ε) ε, F p) := by rw [hconst_eq]
      _ = (2 * ε)⁻¹ •
            ((∫ u in Set.Icc (-ε) ε, F (p.1 + u, p.2)) - ∫ _ : ℝ in Set.Icc (-ε) ε, F p) := by
          rw [smul_sub]
      _ = (2 * ε)⁻¹ • ∫ u in Set.Icc (-ε) ε, (F (p.1 + u, p.2) - F p) := by
          rw [integral_sub hint (integrable_const (F p))]
  have hshift_meas : AEStronglyMeasurable
      (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1 + q.2, q.1.2) - F q.1)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
        ((volume : Measure ℝ).restrict (Set.Icc (-ε) ε))) :=
    (aestronglyMeasurable_shifted_fst (Lp.aestronglyMeasurable F) _).sub
      (Lp.aestronglyMeasurable F).comp_fst
  have hdiff_sq :
      eLpNorm (fstBoxAvgL2 ε F - F) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ^ 2 ≤
        ENNReal.ofReal ((δ / 2) ^ 2) := by
    rw [eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _),
      lintegral_congr_ae (hsub_ae.mono fun p hp ↦ by rw [hp])]
    refine (lintegral_sq_inv_smul_setIntegral_Icc_le hε_pos hshift_meas).trans ?_
    calc (ENNReal.ofReal (2 * ε))⁻¹ *
          ∫⁻ (u : ℝ) in Set.Icc (-ε) ε,
            ∫⁻ (p : ℝ × ℝ), ‖F (p.1 + u, p.2) - F p‖ₑ ^ 2
              ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
        ≤ (ENNReal.ofReal (2 * ε))⁻¹ *
            ∫⁻ (_ : ℝ) in Set.Icc (-ε) ε, ENNReal.ofReal ((δ / 2) ^ 2) := by
          refine mul_le_mul' le_rfl
            (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu ↦ ?_)))
          have hv_ae : ⇑(τ u - F) =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
              fun p : ℝ × ℝ ↦ F (p.1 + u, p.2) - F p := by
            filter_upwards [Lp.coeFn_sub (τ u) F,
              Lp.coeFn_compMeasurePreserving F (measurePreserving_shear_fst u)] with p h1 h2
            rw [h1, Pi.sub_apply, h2, Function.comp_apply]
          have hnorm_eq :
              (∫⁻ (p : ℝ × ℝ), ‖F (p.1 + u, p.2) - F p‖ₑ ^ 2
                  ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
                eLpNorm (τ u - F) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ^ 2 := by
            rw [eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
            exact lintegral_congr_ae (hv_ae.symm.mono fun p hp ↦ by
              dsimp only at hp ⊢
              rw [hp])
          have hu_lt : ‖τ u - F‖ ≤ δ / 2 := by
            have hball : ‖τ u - F‖ ∈ Metric.ball (0 : ℝ) (δ / 2) :=
              hr_sub (by
                rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
                exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hball
            exact hball.le
          rw [hnorm_eq, ← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hu_lt 2)
      _ = ENNReal.ofReal ((δ / 2) ^ 2) := by
          rw [lintegral_const, hν_univ, mul_comm (ENNReal.ofReal ((δ / 2) ^ 2)), ← mul_assoc,
            ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  have h1 : eLpNorm (fstBoxAvgL2 ε F - F) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ≤
      ENNReal.ofReal (δ / 2) := by
    rw [← ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 2)]
    simpa only [ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity : 0 ≤ δ / 2)] using hdiff_sq
  change dist (fstBoxAvgL2 ε F) F < δ
  rw [dist_eq_norm, Lp.norm_def]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt (by linarith)

/-- **Brislawn's 2D symmetric box-averaging operator** $S_\varepsilon K$ for a kernel
$K \in L^2(E \times E)$ on a measurable subset $E \subseteq \mathbb{R}$:
$(S_\varepsilon K)(t, \tau) = \frac{1}{4\varepsilon^2}
\int_{[t - \varepsilon, t + \varepsilon] \times [\tau - \varepsilon, \tau + \varepsilon]}
K^\circ(s, \sigma)\,ds\,d\sigma$. -/
@[expose]
def kernelBoxAvg (E : Set ℝ) (hE : MeasurableSet E) (ε : ℝ)
    (K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)))
    (t τ : ℝ) : 𝕜 :=
  ((1 : ℝ) / (4 * ε ^ 2)) •
    ∫ p in Set.Icc (t - ε) (t + ε) ×ˢ Set.Icc (τ - ε) (τ + ε),
      extendZeroKernelL2 E hE K p

theorem kernelBoxAvg_def (E : Set ℝ) (hE : MeasurableSet E) (ε : ℝ)
    (K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)))
    (t τ : ℝ) :
    kernelBoxAvg E hE ε K t τ =
      ((1 : ℝ) / (4 * ε ^ 2)) •
        ∫ p in Set.Icc (t - ε) (t + ε) ×ˢ Set.Icc (τ - ε) (τ + ε),
          extendZeroKernelL2 E hE K p :=
  rfl

/-- Equivalence of `kernelBoxAvg` with integration over the metric square
$\{(s, \sigma) \in \mathbb{R}^2 : |t - s| \le \varepsilon \wedge |\tau - \sigma| \le \varepsilon\}$.
-/
theorem kernelBoxAvg_eq_setIntegral_abs (E : Set ℝ) (hE : MeasurableSet E) (ε : ℝ)
    (K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)))
    (t τ : ℝ) :
    kernelBoxAvg E hE ε K t τ =
      ((1 : ℝ) / (4 * ε ^ 2)) •
        ∫ p in {p : ℝ × ℝ | |t - p.1| ≤ ε ∧ |τ - p.2| ≤ ε},
          extendZeroKernelL2 E hE K p := by
  rw [kernelBoxAvg_def, box_set_eq_Icc_prod_Icc]

/-- **Representative-independence of `kernelBoxAvg`**: for any almost-everywhere representative
$k \colon \mathbb{R} \times \mathbb{R} \to \mathbb{K}$ of $K$ on $E \times E$, `kernelBoxAvg`
equals the normalized box integral of $(E \times E).\mathrm{indicator}\;k$. -/
theorem kernelBoxAvg_eq_of_ae_eq (E : Set ℝ) (hE : MeasurableSet E) (ε : ℝ)
    {K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))}
    {k : ℝ × ℝ → 𝕜}
    (hk : K =ᵐ[((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)] k)
    (t τ : ℝ) :
    kernelBoxAvg E hE ε K t τ =
      ((1 : ℝ) / (4 * ε ^ 2)) •
        ∫ p in {p : ℝ × ℝ | |t - p.1| ≤ ε ∧ |τ - p.2| ≤ ε}, (E ×ˢ E).indicator k p := by
  rw [kernelBoxAvg_eq_setIntegral_abs]
  exact congrArg (((1 : ℝ) / (4 * ε ^ 2)) • ·)
    (integral_congr_ae (ae_restrict_of_ae (coeFn_extendZeroKernelL2_of_ae_eq E hE hk)))

private theorem integrable_compKernel_box_triple
    (F₁ F₂ : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) (t ε : ℝ) :
    Integrable (fun r : (ℝ × ℝ) × ℝ ↦ F₁ (r.1.1, r.2) * F₂ (r.2, r.1.2))
      ((((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))).prod
          ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε)))).prod
        (volume : Measure ℝ)) := by
  have : Fact ((volume : Measure ℝ) (Set.Icc (t - ε) (t + ε)) < ⊤) :=
    ⟨isCompact_Icc.measure_lt_top⟩
  have hm2 : AEStronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦ F₂ (r.2, r.1.2))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) :=
    ((Lp.aestronglyMeasurable F₂).prod_swap.comp_snd
      (μ := (volume : Measure ℝ))).comp_measurePreserving
      (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))
  have hm1 : AEStronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦ F₁ (r.1.1, r.2))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) :=
    (((Lp.aestronglyMeasurable F₁).comp_fst
      (ν := (volume : Measure ℝ))).comp_measurePreserving
      (MeasurePreserving.symm _
        (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
          (volume : Measure ℝ)))).comp_measurePreserving
      (((MeasurePreserving.id (volume : Measure ℝ)).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
          (volume : Measure ℝ)))
  have hm_box : AEStronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦ F₁ (r.1.1, r.2) * F₂ (r.2, r.1.2))
      ((((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))).prod
          ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε)))).prod
        (volume : Measure ℝ)) :=
    (hm1.mul hm2).mono_measure
      (Measure.prod_mono
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) le_rfl)
  refine ⟨hm_box, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod_symm _ hm_box.eNorm]
  have hF₁_swap : AEStronglyMeasurable (⇑F₁ ∘ Prod.swap)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (Lp.aestronglyMeasurable F₁).prod_swap
  let a : ℝ → ℝ≥0∞ := fun ξ ↦ eLpNorm (fun θ ↦ F₁ (θ, ξ)) 2 (volume : Measure ℝ)
  let b : ℝ → ℝ≥0∞ := fun ξ ↦ eLpNorm (fun η ↦ F₂ (ξ, η)) 2 (volume : Measure ℝ)
  have ha_meas : AEStronglyMeasurable a (volume : Measure ℝ) := hF₁_swap.eLpNorm_prod_right
  have hb_meas : AEStronglyMeasurable b (volume : Measure ℝ) :=
    (Lp.aestronglyMeasurable F₂).eLpNorm_prod_right
  set C :=
    ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))) Set.univ ^ (1 / (1 : ℝ) - 1 / 2)
  have hC : C < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hsec_le : ∀ᵐ ξ : ℝ ∂(volume : Measure ℝ),
      (∫⁻ p : ℝ × ℝ, ‖F₁ (p.1, ξ) * F₂ (ξ, p.2)‖ₑ
          ∂(((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))).prod
            ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))))) ≤
        (C * C) * (a ξ * b ξ) := by
    filter_upwards [hF₁_swap.prodMk_left, (Lp.aestronglyMeasurable F₂).prodMk_left] with ξ hξ1 hξ2
    have hξ1_ν : AEStronglyMeasurable (fun θ ↦ F₁ (θ, ξ))
        ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))) :=
      hξ1.mono_measure Measure.restrict_le_self
    have hξ2_ν : AEStronglyMeasurable (fun η ↦ F₂ (ξ, η))
        ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))) :=
      hξ2.mono_measure Measure.restrict_le_self
    have h1 : (∫⁻ θ in Set.Icc (t - ε) (t + ε), ‖F₁ (θ, ξ)‖ₑ) ≤ a ξ * C := by
      rw [← eLpNorm_one_eq_lintegral_eNorm hξ1_ν]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hξ1_ν).trans ?_
      have hmono : eLpNorm (fun θ ↦ F₁ (θ, ξ)) 2
          ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))) ≤ a ξ :=
        eLpNorm_mono_measure (fun θ ↦ F₁ (θ, ξ)) Measure.restrict_le_self
      exact mul_le_mul' hmono le_rfl
    have h2 : (∫⁻ η in Set.Icc (t - ε) (t + ε), ‖F₂ (ξ, η)‖ₑ) ≤ b ξ * C := by
      rw [← eLpNorm_one_eq_lintegral_eNorm hξ2_ν]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hξ2_ν).trans ?_
      have hmono : eLpNorm (fun η ↦ F₂ (ξ, η)) 2
          ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))) ≤ b ξ :=
        eLpNorm_mono_measure (fun η ↦ F₂ (ξ, η)) Measure.restrict_le_self
      exact mul_le_mul' hmono le_rfl
    set A₁ := ∫⁻ θ in Set.Icc (t - ε) (t + ε), ‖F₁ (θ, ξ)‖ₑ
    set A₂ := ∫⁻ η in Set.Icc (t - ε) (t + ε), ‖F₂ (ξ, η)‖ₑ
    calc ∫⁻ p : ℝ × ℝ, ‖F₁ (p.1, ξ) * F₂ (ξ, p.2)‖ₑ
          ∂(((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))).prod
            ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))))
        ≤ ∫⁻ p : ℝ × ℝ, ‖F₁ (p.1, ξ)‖ₑ * ‖F₂ (ξ, p.2)‖ₑ
            ∂(((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))).prod
              ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε)))) :=
          lintegral_mono fun _ ↦ by simp [eNorm_mul]
      _ = A₁ * A₂ := _root_.MeasureTheory.lintegral_prod_mul hξ1_ν.eNorm hξ2_ν.eNorm
      _ ≤ (a ξ * C) * (b ξ * C) := mul_le_mul' h1 h2
      _ = (C * C) * (a ξ * b ξ) := by
          rw [mul_comm (a ξ) C, mul_comm (b ξ) C, mul_mul_mul_comm]
  have hab_lt : ∫⁻ ξ : ℝ, a ξ * b ξ < ⊤ := by
    have ha_norm : eLpNorm a 2 (volume : Measure ℝ) =
        eLpNorm F₁ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hswap_eq := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := 2) hF₁_swap
      dsimp only [Function.comp_apply, Prod.swap_prod_mk] at hswap_eq
      rw [← hswap_eq]
      exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable F₁)
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    have hb_norm : eLpNorm b 2 (volume : Measure ℝ) =
        eLpNorm F₂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := 2) (Lp.aestronglyMeasurable F₂)).symm
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ)
      Real.HolderConjugate.two_two ha_meas.aemeasurable hb_meas.aemeasurable
    have ha2 : (∫⁻ ξ, a ξ ^ (2 : ℝ) ∂(volume : Measure ℝ)) ^ (1 / (2 : ℝ)) =
        eLpNorm a 2 (volume : Measure ℝ) := by
      simpa only [ENNReal.toReal_ofNat, eNorm_eq_self] using
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ha_meas).symm
    have hb2 : (∫⁻ ξ, b ξ ^ (2 : ℝ) ∂(volume : Measure ℝ)) ^ (1 / (2 : ℝ)) =
        eLpNorm b 2 (volume : Measure ℝ) := by
      simpa only [ENNReal.toReal_ofNat, eNorm_eq_self] using
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hb_meas).symm
    exact hholder.trans_lt (by
      rw [ha2, hb2, ha_norm, hb_norm]
      exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top F₁) (Lp.eLpNorm_lt_top F₂))
  refine (lintegral_mono_ae hsec_le).trans_lt ?_
  rw [lintegral_const_mul'' _ (ha_meas.aemeasurable.fun_mul hb_meas.aemeasurable)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hC) hab_lt

private theorem kernelBoxAvg_compKernelL2_diag_ae (E : Set ℝ) (hE : MeasurableSet E)
    (K₁ K₂ : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E)))
    {ε : ℝ} (hε : 0 < ε) :
    let F₁ := extendZeroKernelL2 E hE K₁
    let F₂_swap := Lp.compMeasurePreserving Prod.swap
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
      (extendZeroKernelL2 E hE K₂)
    (fun t : ℝ ↦ kernelBoxAvg E hE ε (compKernelL2 K₁ K₂) t t) =ᵐ[volume]
      fun t : ℝ ↦ ∫ ξ : ℝ, fstBoxAvgL2 ε F₁ (t, ξ) * fstBoxAvgL2 ε F₂_swap (t, ξ) := by
  intro F₁ F₂_swap
  let F₂ := extendZeroKernelL2 E hE K₂
  have hF₂_swap_ae : ∀ᵐ ξ : ℝ ∂volume, ∀ᵐ η : ℝ ∂volume, F₂_swap (η, ξ) = F₂ (ξ, η) :=
    Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving F₂
          (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))))
  filter_upwards [Measure.ae_ae_of_ae_prod (coeFn_fstBoxAvgL2 hε F₁),
    Measure.ae_ae_of_ae_prod (coeFn_fstBoxAvgL2 hε F₂_swap)] with t ht1 ht2
  rw [kernelBoxAvg_def, extendZeroKernelL2_compKernelL2]
  have hbox_eq :
      (∫ p in Set.Icc (t - ε) (t + ε) ×ˢ Set.Icc (t - ε) (t + ε), compKernelL2 F₁ F₂ p) =
        ∫ p, (∫ ξ : ℝ, F₁ (p.1, ξ) * F₂ (ξ, p.2))
          ∂(((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))).prod
            ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε)))) := by
    rw [Measure.prod_restrict]
    exact integral_congr_ae (ae_restrict_of_ae (coeFn_compKernelL2 F₁ F₂))
  rw [hbox_eq, integral_integral_swap (integrable_compKernel_box_triple F₁ F₂ t ε), ← integral_smul]
  refine integral_congr_ae ((ht1.and (ht2.and hF₂_swap_ae)).mono fun ξ ⟨hξ1, hξ2, hξ_swap⟩ ↦ ?_)
  dsimp only
  have hprod :
      (∫ p, F₁ (p.1, ξ) * F₂ (ξ, p.2)
          ∂(((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))).prod
            ((volume : Measure ℝ).restrict (Set.Icc (t - ε) (t + ε))))) =
        (∫ θ in Set.Icc (t - ε) (t + ε), F₁ (θ, ξ)) *
          (∫ η in Set.Icc (t - ε) (t + ε), F₂ (ξ, η)) := by
    rw [Measure.prod_restrict]
    exact setIntegral_prod_mul (fun θ ↦ F₁ (θ, ξ)) (fun η ↦ F₂ (ξ, η)) _ _
  have hη_eq : (∫ η in Set.Icc (t - ε) (t + ε), F₂ (ξ, η)) =
      ∫ η in Set.Icc (t - ε) (t + ε), F₂_swap (η, ξ) :=
    integral_congr_ae (ae_restrict_of_ae (hξ_swap.mono fun _ hη ↦ hη.symm))
  rw [hprod, hη_eq, hξ1, hξ2, show (1 : ℝ) / (4 * ε ^ 2) = (2 * ε)⁻¹ * (2 * ε)⁻¹ by ring,
    Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
  ring

private theorem tendsto_setIntegral_mul_L2 {ι : Type*} {l : Filter ι}
    {u v : ι → Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))}
    {u₀ v₀ : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))}
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) (S : Set (ℝ × ℝ)) :
    Tendsto (fun i ↦ ∫ p in S, u i p * v i p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))
      l (𝓝 (∫ p in S, u₀ p * v₀ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))) := by
  have hbound (f g : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
      ‖∫ p in S, f p * g p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))‖ ≤ ‖f‖ * ‖g‖ := by
    have hle := (enorm_integral_mul_le_eLpNorm_two_aux
      (ν := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict S) f g).trans
      (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self)
        (eLpNorm_mono_measure _ Measure.restrict_le_self))
    rw [← toReal_eNorm, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)) hle
  have hdiff (i : ι) :
      ‖(∫ p in S, u i p * v i p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) -
          (∫ p in S, u₀ p * v₀ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))‖ ≤
        ‖u i - u₀‖ * ‖v i‖ + ‖u₀‖ * ‖v i - v₀‖ := by
    have hint (f g : Lp 𝕜 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
        Integrable (fun p ↦ f p * g p)
          (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict S) :=
      (memLp_one_iff_integrable.1 ((Lp.memLp f).mul (Lp.memLp g))).restrict
    have hcongr :
        (∫ p in S, (u i p * v i p - u₀ p * v₀ p)
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
          (∫ p in S, (u i - u₀) p * v i p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) +
            ∫ p in S, u₀ p * (v i - v₀) p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← integral_add (hint (u i - u₀) (v i)) (hint u₀ (v i - v₀))]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [Lp.coeFn_sub (u i) u₀, Lp.coeFn_sub (v i) v₀] with p hp1 hp2
      rw [hp1, hp2, Pi.sub_apply, Pi.sub_apply]; ring
    rw [← integral_sub (hint (u i) (v i)) (hint u₀ v₀), hcongr]
    exact (norm_add_le _ _).trans (add_le_add (hbound (u i - u₀) (v i)) (hbound u₀ (v i - v₀)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff ?_
  rw [show (0 : ℝ) = 0 * ‖v₀‖ + ‖u₀‖ * 0 by ring]
  exact ((tendsto_iff_norm_sub_tendsto_zero.1 hu).mul hv.norm).add
    (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hv))

/-- **Diagonal $L^1(E)$ integrability of Brislawn's box-averaged kernel**: for any measurable
$E \subseteq \mathbb{R}$, any $K \in L^2(E \times E)$ with
`(hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤`, and any $\varepsilon > 0$, the diagonal
$t \mapsto (S_\varepsilon K)(t, t)$ is integrable on $E$. -/
theorem integrableOn_kernelBoxAvg_diag {E : Set ℝ} (hE : MeasurableSet E)
    {K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))}
    (hK : (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t ↦ kernelBoxAvg E hE ε K t t) E volume := by
  obtain ⟨K₁, K₂, rfl⟩ :=
    nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_iff_exists_compKernelL2.1 hK
  let F₁ := extendZeroKernelL2 E hE K₁
  let F₂_swap := Lp.compMeasurePreserving Prod.swap
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    (extendZeroKernelL2 E hE K₂)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ fstBoxAvgL2 ε F₁ p * fstBoxAvgL2 ε F₂_swap p)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    memLp_one_iff_integrable.1
      ((Lp.memLp (fstBoxAvgL2 ε F₁)).mul (Lp.memLp (fstBoxAvgL2 ε F₂_swap)))
  exact (hprod.integral_prod_left.congr
    (kernelBoxAvg_compKernelL2_diag_ae E hE K₁ K₂ hε).symm).integrableOn

/-- **Brislawn–Birman Box-Averaging Trace Theorem (Operator Trace Form)**: for any measurable set
$E \subseteq \mathbb{R}$ and any kernel $K \in L^2(E \times E)$ whose integral operator
$\mathcal{T}_K$ on $L^2(E)$ has finite nuclear gauge,
$\lim_{\varepsilon \to 0^+} \int_E (S_\varepsilon K)(t, t)\,dt = \mathrm{tr}(\mathcal{T}_K)$. -/
theorem tendsto_setIntegral_kernelBoxAvg_diag_operatorTrace {E : Set ℝ} (hE : MeasurableSet E)
    {K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))}
    (hK : (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤) :
    Tendsto (fun ε : ℝ ↦ ∫ t in E, kernelBoxAvg E hE ε K t t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (hilbertSchmidtIntegralCLM K).operatorTrace) := by
  obtain ⟨K₁, K₂, rfl, htr⟩ := exists_compKernelL2_and_operatorTrace_eq hK
  let F₁ := extendZeroKernelL2 E hE K₁
  let F₂ := extendZeroKernelL2 E hE K₂
  let F₂_swap := Lp.compMeasurePreserving Prod.swap
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))) F₂
  have hlim_prod :=
    tendsto_setIntegral_mul_L2 (tendsto_fstBoxAvgL2 F₁) (tendsto_fstBoxAvgL2 F₂_swap)
      (E ×ˢ Set.univ)
  have htarget :
      (∫ p in E ×ˢ Set.univ, F₁ p * F₂_swap p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
        (hilbertSchmidtIntegralCLM (compKernelL2 K₁ K₂)).operatorTrace := by
    rw [htr, ← integral_swap_mul_extendZeroKernelL2 E hE K₁ K₂]
    change (∫ p in E ×ˢ Set.univ, F₁ p * F₂_swap p
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      ∫ p : ℝ × ℝ, F₁ p.swap * F₂ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
    rw [← integral_indicator (hE.prod MeasurableSet.univ), ← integral_prod_swap]
    have hF₁_swap_ae := (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp
      (coeFn_extendZeroKernelL2 E hE K₁)
    have hF₂_swap_ae := (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving F₂
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))))
    refine integral_congr_ae ?_
    filter_upwards [hF₁_swap_ae, hF₂_swap_ae] with p hp1 hp2
    have hp1' : F₁ p.swap = (E ×ˢ E).indicator K₁ p.swap := hp1
    have hp2' : F₂_swap p.swap = F₂ p := by
      change F₂_swap p.swap = F₂ p.swap.swap at hp2
      simpa using hp2
    by_cases hpE : p.2 ∈ E
    · have hmem : p.swap ∈ E ×ˢ Set.univ := ⟨hpE, trivial⟩
      rw [Set.indicator_of_mem hmem, hp2']
    · have hnot : p.swap ∉ E ×ˢ Set.univ := fun h ↦ hpE h.1
      have hnot2 : p.swap ∉ E ×ˢ E := fun h ↦ hpE h.1
      rw [Set.indicator_of_notMem hnot, hp1', Set.indicator_of_notMem hnot2, zero_mul]
  rw [← htarget]
  refine hlim_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ fstBoxAvgL2 ε F₁ p * fstBoxAvgL2 ε F₂_swap p)
      (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict Set.univ)) := by
    rw [Measure.prod_restrict]
    exact (memLp_one_iff_integrable.1
      ((Lp.memLp (fstBoxAvgL2 ε F₁)).mul (Lp.memLp (fstBoxAvgL2 ε F₂_swap)))).restrict
  rw [← Measure.prod_restrict, integral_prod _ hprod_int, Measure.restrict_univ]
  exact integral_congr_ae
    (ae_restrict_of_ae (kernelBoxAvg_compKernelL2_diag_ae E hE K₁ K₂ hε).symm)

/-- **Brislawn–Birman Box-Averaging Trace Theorem (Hilbert Basis Form)**: for any measurable set
$E \subseteq \mathbb{R}$, any $K \in L^2(E \times E)$ with
`(hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤`, and every Hilbert basis $b$ of $L^2(E)$, the
diagonal series $\sum_i \langle b_i, \mathcal{T}_K b_i \rangle$ is absolutely summable and equals
$\lim_{\varepsilon \to 0^+} \int_E (S_\varepsilon K)(t, t)\,dt$. -/
theorem tendsto_setIntegral_kernelBoxAvg_diag_tsum {ι : Type*} {E : Set ℝ}
    (hE : MeasurableSet E)
    {K : Lp 𝕜 2 (((volume : Measure ℝ).restrict E).prod ((volume : Measure ℝ).restrict E))}
    (hK : (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤)
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ((volume : Measure ℝ).restrict E))) :
    Summable (fun i : ι ↦ ‖⟪b i, hilbertSchmidtIntegralCLM K (b i)⟫_𝕜‖) ∧
      Tendsto (fun ε : ℝ ↦ ∫ t in E, kernelBoxAvg E hE ε K t t)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (∑' i : ι, ⟪b i, hilbertSchmidtIntegralCLM K (b i)⟫_𝕜)) := by
  have hmem : hilbertSchmidtIntegralCLM K ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
        (Lp 𝕜 2 ((volume : Measure ℝ).restrict E))
        (Lp 𝕜 2 ((volume : Measure ℝ).restrict E))).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  refine ⟨ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem b, ?_⟩
  rw [ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
  exact tendsto_setIntegral_kernelBoxAvg_diag_operatorTrace hE hK

/-- Compact-interval specialization of diagonal $L^1$ integrability on $[t_0, T]$. -/
theorem integrableOn_Icc_kernelBoxAvg_diag {t₀ T : ℝ}
    {K : Lp 𝕜 2
      (((volume : Measure ℝ).restrict (Set.Icc t₀ T)).prod
        ((volume : Measure ℝ).restrict (Set.Icc t₀ T)))}
    (hK : (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t ↦ kernelBoxAvg (Set.Icc t₀ T) measurableSet_Icc ε K t t)
      (Set.Icc t₀ T) volume :=
  integrableOn_kernelBoxAvg_diag measurableSet_Icc hK hε

/-- **Compact-interval Brislawn–Birman trace formula (operator trace form)** on $[t_0, T]$. -/
theorem tendsto_setIntegral_Icc_kernelBoxAvg_diag_operatorTrace {t₀ T : ℝ}
    {K : Lp 𝕜 2
      (((volume : Measure ℝ).restrict (Set.Icc t₀ T)).prod
        ((volume : Measure ℝ).restrict (Set.Icc t₀ T)))}
    (hK : (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤) :
    Tendsto
      (fun ε : ℝ ↦ ∫ t in Set.Icc t₀ T,
        kernelBoxAvg (Set.Icc t₀ T) measurableSet_Icc ε K t t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (hilbertSchmidtIntegralCLM K).operatorTrace) :=
  tendsto_setIntegral_kernelBoxAvg_diag_operatorTrace measurableSet_Icc hK

/-- **Compact-interval Brislawn–Birman trace formula (Hilbert basis form)** on $[t_0, T]$. -/
theorem tendsto_setIntegral_Icc_kernelBoxAvg_diag_tsum {ι : Type*} {t₀ T : ℝ}
    {K : Lp 𝕜 2
      (((volume : Measure ℝ).restrict (Set.Icc t₀ T)).prod
        ((volume : Measure ℝ).restrict (Set.Icc t₀ T)))}
    (hK : (hilbertSchmidtIntegralCLM K).nuclearENorm < ⊤)
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ((volume : Measure ℝ).restrict (Set.Icc t₀ T)))) :
    Summable (fun i : ι ↦ ‖⟪b i, hilbertSchmidtIntegralCLM K (b i)⟫_𝕜‖) ∧
      Tendsto
        (fun ε : ℝ ↦ ∫ t in Set.Icc t₀ T,
          kernelBoxAvg (Set.Icc t₀ T) measurableSet_Icc ε K t t)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (∑' i : ι, ⟪b i, hilbertSchmidtIntegralCLM K (b i)⟫_𝕜)) :=
  tendsto_setIntegral_kernelBoxAvg_diag_tsum measurableSet_Icc hK b

end BoxAveraging

/-! ### Part 4: Concrete positive and sharpness witnesses on $[0, 1]$ -/

section Witnesses

/-- **Positive trace-class witness on $[0, 1]$**: for $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
the constant-$1$ kernel $K_1 \equiv 1$ in $L^2([0, 1]^2; \mathbb{K})$ defines a trace-class
integral operator of canonical trace $1$, and the diagonal integral of its 2D box averages on
$[0, 1]$ converges to $1$ as $\varepsilon \to 0^+$. -/
theorem unitIcc_const_one_trace_and_kernelBoxAvg (𝕜 : Type*) [RCLike 𝕜] :
    let K₁ : Lp 𝕜 2
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
      Lp.const 2 _ 1
    (hilbertSchmidtIntegralCLM K₁).nuclearENorm < ⊤ ∧
      (hilbertSchmidtIntegralCLM K₁).operatorTrace = 1 ∧
      Tendsto
        (fun ε : ℝ ↦ ∫ t in Set.Icc (0 : ℝ) 1,
          kernelBoxAvg (Set.Icc (0 : ℝ) 1) measurableSet_Icc ε K₁ t t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 : 𝕜)) := by
  intro K₁
  have hμ_univ : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Icc]
  have hμ_prod_univ :
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))).real Set.univ = 1 := by
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [Real.volume_Icc]
  have hK₁_ae := Lp.coeFn_const 2
    (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) (1 : 𝕜)
  have hcomp : compKernelL2 K₁ K₁ = K₁ := by
    refine compKernelL2_eq_iff.2 ?_
    have hswap_K₁ := (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (ν := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))).quasiMeasurePreserving.ae_eq_comp
      hK₁_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (ν := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod hK₁_ae),
      (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (ν := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod hswap_K₁),
      hK₁_ae] with q hq1 hq2 hq
    rw [hq, Function.const_apply]
    have hint :
        (∫ y : ℝ, K₁ (q.1, y) * K₁ (y, q.2)
            ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) =
          ∫ _ : ℝ, (1 : 𝕜) ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
      integral_congr_ae ((hq1.and hq2).mono fun y ⟨hy1, hy2⟩ ↦ by
        dsimp only [Function.comp_apply, Prod.swap_prod_mk] at hy1 hy2 ⊢
        rw [hy1, hy2, Function.const_apply, Function.const_apply, one_mul])
    rw [hint, integral_const, hμ_univ, one_smul]
  have hnuc : (hilbertSchmidtIntegralCLM K₁).nuclearENorm < ⊤ :=
    nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_iff_exists_compKernelL2.2 ⟨K₁, K₁, hcomp.symm⟩
  have htr : (hilbertSchmidtIntegralCLM K₁).operatorTrace = 1 := by
    rw [← hcomp, operatorTrace_hilbertSchmidtIntegralCLM_compKernelL2]
    have hint :
        (∫ p : ℝ × ℝ, K₁ p.swap * K₁ p
            ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
              ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) =
          ∫ _ : ℝ × ℝ, (1 : 𝕜)
            ∂(((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
              ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) := by
      refine integral_congr_ae ?_
      filter_upwards [(Measure.measurePreserving_swap
        (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (ν := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))).quasiMeasurePreserving.ae_eq_comp
        hK₁_ae, hK₁_ae] with p hp1 hp2
      have hp1' : K₁ p.swap = 1 := hp1
      rw [hp1', hp2, Function.const_apply, one_mul]
    rw [hint, integral_const, hμ_prod_univ, one_smul]
  exact ⟨hnuc, htr, htr ▸ tendsto_setIntegral_Icc_kernelBoxAvg_diag_operatorTrace hnuc⟩

private theorem not_finiteDimensional_lp_unitIcc :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) := by
  let s : ℕ → Set ℝ := fun n ↦ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  have hs_sub (n : ℕ) : s n ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨le_trans (by positivity) hx.1.le,
      hx.2.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))⟩
  have hs_fin (n : ℕ) : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (s n) ≠ ⊤ :=
    measure_ne_top _ (s n)
  let v : ℕ → Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := fun n ↦
    indicatorConstLp 2 measurableSet_Ioo (hs_fin n) (1 : ℝ)
  have hv_ne (n : ℕ) : v n ≠ 0 := fun h0 ↦ by
    have hn : ‖v n‖ = 0 := by rw [h0, norm_zero]
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul] at hn
    have hμ_pos : 0 < ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).real (s n) := by
      rw [Measure.real, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.2 (hs_sub n), Real.volume_Ioo]
      refine ENNReal.toReal_pos (ENNReal.ofReal_pos.2 ?_).ne' ENNReal.ofReal_ne_top
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [Real.rpow_pos_of_pos hμ_pos (1 / (2 : ℝ≥0∞).toReal)]
  have hv_disj : Pairwise (Disjoint on s) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
      have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1)
      linarith [hxi.1, hxj.2]
    · exact (hij rfl).elim
    · refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
      have hle : 1 / ((i : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1)
      linarith [hxj.1, hxi.2]
  have hv_orth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only
    rw [L2.inner_def]
    have hzero : ∀ᵐ x : ℝ ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
        ⟪v i x, v j x⟫_ℝ = 0 := by
      filter_upwards [indicatorConstLp_coeFn (s := s i) (hs := measurableSet_Ioo)
          (hμs := hs_fin i) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (s := s j) (hs := measurableSet_Ioo)
          (hμs := hs_fin j) (c := (1 : ℝ))] with x hxi hxj
      rw [hxi, hxj]
      by_cases hx : x ∈ s i
      · simp [hx, Set.disjoint_left.1 (hv_disj hij) hx]
      · simp [hx]
    rw [integral_congr_ae hzero, integral_zero]
  intro hfd
  have hcard :=
    (linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_orth).lt_aleph0_of_finiteDimensional
  simp at hcard

private theorem nonempty_hilbertBasis_nat_unitIcc :
    Nonempty (HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) := by
  obtain ⟨w, b, -⟩ :=
    exists_hilbertBasis ℝ (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
  have hw_count : Countable w := by
    have hdisj : Pairwise fun i j : w ↦
        Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2)) := fun i j hij ↦ by
      apply Metric.ball_disjoint_ball
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [@norm_sub_sq ℝ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
        simp; norm_num
      rw [dist_eq_norm]; nlinarith [norm_nonneg (b i - b j)]
    have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    have : TopologicalSpace.SeparableSpace
        (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
      TopologicalSpace.SecondCountableTopology.to_separableSpace
    exact Pairwise.countable_of_isOpen_disjoint hdisj (fun _ ↦ Metric.isOpen_ball)
      (fun _ ↦ Metric.nonempty_ball.2 (by norm_num))
  have hw_inf : Infinite w := not_finite_iff_infinite.1 fun hfin ↦
    not_finiteDimensional_lp_unitIcc <| by
      let _ : Fintype w := Fintype.ofFinite w
      exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ w) := nonempty_equiv_of_countable
  have hv : Orthonormal ℝ (b ∘ σ) := b.orthonormal.comp σ σ.injective
  have hrange : Set.range (b ∘ σ) = Set.range b := by
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
  exact ⟨HilbertBasis.mk hv (by rw [hrange, b.dense_span])⟩

/-- **Sharpness of the trace-class hypothesis on $[0, 1]$**: there exist a real $L^2$ kernel
$K \in L^2([0, 1]^2; \mathbb{R})$ and a countable Hilbert basis $(b_n)_{n \in \mathbb{N}}$ of
$L^2([0, 1]; \mathbb{R})$ such that $\mathcal{T}_K$ is Hilbert–Schmidt, yet
$(\mathcal{T}_K).\mathrm{nuclearENorm} = \infty$ and the diagonal series
$n \mapsto \|\langle b_n, \mathcal{T}_K b_n \rangle\|$ is not summable. -/
theorem exists_unitIcc_hilbertSchmidt_nuclearENorm_eq_top_not_summable_diag :
    ∃ (K : Lp ℝ 2
        (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))))
      (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))),
      (hilbertSchmidtIntegralCLM K).IsHilbertSchmidt ∧
      (hilbertSchmidtIntegralCLM K).nuclearENorm = ⊤ ∧
      ¬ Summable fun n : ℕ ↦ ‖⟪b n, hilbertSchmidtIntegralCLM K (b n)⟫_ℝ‖ := by
  classical
  obtain ⟨b⟩ := nonempty_hilbertBasis_nat_unitIcc
  let c : ℕ × ℕ → ℝ := fun p ↦ if p.1 = p.2 then 1 / ((p.1 : ℝ) + 1) else 0
  have hc_mem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hdiag_inj : Function.Injective (fun n : ℕ ↦ (n, n)) := fun _ _ h ↦ (Prod.mk.inj h).1
    refine (Function.Injective.summable_iff hdiag_inj fun ⟨i, j⟩ hp ↦ ?_).1 ?_
    · have hij : i ≠ j := fun h ↦ hp ⟨i, Prod.ext rfl h⟩
      simp [c, hij]
    · have h2 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
          (Real.summable_one_div_nat_pow.2 one_lt_two)
      refine h2.congr fun n ↦ ?_
      change 1 / ((n + 1 : ℕ) : ℝ) ^ 2 = ‖c (n, n)‖ ^ 2
      simp only [c, ↓reduceIte, Real.norm_eq_abs, sq_abs, Nat.cast_add, Nat.cast_one, div_pow,
        one_pow]
  let K := (b.prod (PaperLib.MeasureTheory.hilbertBasisStar b)).repr.symm ⟨c, hc_mem⟩
  have hdiag (n : ℕ) : ⟪b n, hilbertSchmidtIntegralCLM K (b n)⟫_ℝ = 1 / ((n : ℝ) + 1) := by
    rw [← PaperLib.MeasureTheory.inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM b b K n n,
      ← (b.prod (PaperLib.MeasureTheory.hilbertBasisStar b)).repr_apply_apply]
    simp [K, c]
  have hnot_sum : ¬ Summable fun n : ℕ ↦ ‖⟪b n, hilbertSchmidtIntegralCLM K (b n)⟫_ℝ‖ := by
    intro hs
    have hs' : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := hs.congr fun n ↦ by
      rw [hdiag n, Real.norm_of_nonneg (by positivity)]
      push_cast; rfl
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1 hs')
  have htop : (hilbertSchmidtIntegralCLM K).nuclearENorm = ⊤ := by
    by_contra hne
    exact hnot_sum (summable_norm_inner_hilbertSchmidtIntegralCLM (lt_top_iff_ne_top.2 hne) b)
  exact ⟨K, b, PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K, htop, hnot_sum⟩

end Witnesses

end MeasureTheory

end PaperLib
