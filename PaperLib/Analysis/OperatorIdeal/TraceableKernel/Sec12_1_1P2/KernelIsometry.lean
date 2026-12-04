module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Bases
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.StrongConvergence
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.IntegralEquation.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Hilbert–Schmidt Kernel Isometry, Left-Multiplied Kernels, and Finite-Rank Basis Projectors

Building on the Hilbert–Schmidt energy and existence-uniqueness results in
`PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace` and `MeasureTheory.mulLeftKernel` from
`PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.StrongConvergence`, establishes
the bundled isometric equivalence between $L^2(\mu \otimes \nu; \mathbb{K})$ and the Hilbert space
of Hilbert–Schmidt operators $\mathcal{S}_2(L^2(\nu; \mathbb{K}), L^2(\mu; \mathbb{K}))$ for
$\sigma$-finite measure spaces $(X, \mu)$ and $(Y, \nu)$ over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$, bridges left-multiplied kernels `MeasureTheory.mulLeftKernel` to post-composition
by `MeasureTheory.Lp.multiplicationOperator` on complex $L^2$, and provides finite-rank basis
projectors $P_N$, their $L^2$ integral kernels, and exact diagonal integral formulas for their
canonical operator traces.

## Main declarations

- `MeasureTheory.hilbertSchmidtIntegralCLM_prodMul_star`,
  `MeasureTheory.hilbertSchmidtIntegralOp`,
  `MeasureTheory.hilbertSchmidtIntegralOp_def`,
  `MeasureTheory.toContinuousLinearMap_hilbertSchmidtIntegralOp`,
  `MeasureTheory.hilbertSchmidtIntegralOp_prodMul_star`,
  `MeasureTheory.hilbertSchmidtIntegralOp_norm_eq`,
  `MeasureTheory.hilbertSchmidtIntegralEquiv`,
  `MeasureTheory.hilbertSchmidtIntegralEquiv_def`,
  `MeasureTheory.toContinuousLinearMap_hilbertSchmidtIntegralEquiv`,
  `MeasureTheory.hilbertSchmidtIntegralEquiv_apply`,
  `MeasureTheory.hilbertSchmidtIntegralEquiv_symm_toContinuousLinearMap`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_eq_of_isHilbertSchmidt`,
  `MeasureTheory.tendsto_hilbertSchmidtIntegralOp_iff`:
  isometric equivalence $L^2(\mu \otimes \nu; \mathbb{K}) \simeq_{\ell i}
  \mathcal{S}_2(L^2(\nu; \mathbb{K}), L^2(\mu; \mathbb{K}))$, unique $L^2$-kernel
  representation of every Hilbert–Schmidt operator, and convergence equivalence.
- `MeasureTheory.hilbertSchmidtIntegralCLM_mulLeftKernel`:
  compatibility of `MeasureTheory.mulLeftKernel` with `MeasureTheory.Lp.multiplicationOperator`.
- `MeasureTheory.basisProjector`, `MeasureTheory.basisProjector_def`,
  `MeasureTheory.basisProjector_apply`, `MeasureTheory.basisProjector_comp_eq_sum_rankOne`,
  `MeasureTheory.basisProjector_comp_mem_traceClass`, `MeasureTheory.basisProjectorKernel`,
  `MeasureTheory.basisProjectorKernel_def`, `MeasureTheory.coeFn_basisProjectorKernel`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_basisProjectorKernel`,
  `MeasureTheory.coeFn_basisProjector_comp_apply`, `MeasureTheory.basisProjectorDiag`,
  `MeasureTheory.basisProjectorDiag_def`, `MeasureTheory.basisProjectorDiag_apply`,
  `MeasureTheory.integrable_basisProjectorDiag`,
  `MeasureTheory.operatorTrace_basisProjector_comp`,
  `MeasureTheory.integrable_mul_basisProjectorDiag`,
  `MeasureTheory.operatorTrace_multiplicationOperator_comp_basisProjector_comp`,
  `MeasureTheory.schauderBasisDual`, `MeasureTheory.schauderBasisDual_def`,
  `MeasureTheory.inner_schauderBasisDual`, `MeasureTheory.inner_schauderBasisDual_basis`,
  `MeasureTheory.basisProjector_schauderBasis`,
  `MeasureTheory.exists_norm_basisProjector_schauderBasis_le`,
  `MeasureTheory.tendsto_basisProjector_schauderBasis`:
  finite-rank basis projectors, integral kernels, integrability of diagonal restrictions, exact
  diagonal trace formulas with and without $L^\infty$ left multipliers, and the canonical bridge
  to Mathlib's `SchauderBasis` (Riesz dual sequence, projection identification, uniform operator
  norm boundedness, and strong convergence to the identity).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Exact Hilbert–Schmidt kernel isometry -/

section HilbertSchmidtIsometry

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- The integral operator with rank-one kernel $(x, y) \mapsto f(x)\,\overline{g(y)}$ equals
`InnerProductSpace.rankOne 𝕜 f g`, sending $u \mapsto \langle g, u \rangle\,f$. -/
@[simp]
theorem hilbertSchmidtIntegralCLM_prodMul_star [SFinite ν] (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    hilbertSchmidtIntegralCLM (Lp.prodMul f (star g)) = InnerProductSpace.rankOne 𝕜 f g := by
  refine ContinuousLinearMap.ext fun u ↦ hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_prodMul f (star g)),
    Lp.coeFn_smul ⟪g, u⟫_𝕜 f] with x hprod hsmul
  rw [InnerProductSpace.rankOne_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hint : ∫ y, (Lp.prodMul f (star g)) (x, y) * u y ∂ν =
      ∫ y, f x * (starRingEnd 𝕜 (g y) * u y) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hprod, Lp.coeFn_star g] with y hy hstar
    rw [hy, hstar, Pi.star_apply, RCLike.star_def, mul_assoc]
  rw [hint, integral_const_mul, mul_comm, L2.inner_def]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, mul_comm]

/-- Bundled contractive linear map sending an $L^2(\mu \otimes \nu)$ kernel $K$ to the
Hilbert–Schmidt operator $\mathcal{T}_K \in \mathcal{S}_2(L^2(\nu), L^2(\mu))$. -/
def hilbertSchmidtIntegralOp [SFinite ν] :
    Lp 𝕜 2 (μ.prod ν) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  LinearMap.mkContinuous
    { toFun K := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (hilbertSchmidtIntegralCLM K)
        (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K)
      map_add' K₁ K₂ := by
        apply TauCeti.OperatorGauge.Carrier.ext
        simp
      map_smul' c K := by
        apply TauCeti.OperatorGauge.Carrier.ext
        simp }
    1 fun K ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul,
        TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]
      exact hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le K

/-- Definitional formula for `MeasureTheory.hilbertSchmidtIntegralOp`. -/
theorem hilbertSchmidtIntegralOp_def [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralOp K =
      TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (hilbertSchmidtIntegralCLM K)
        (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K) := by
  rfl

/-- The underlying continuous linear map of `hilbertSchmidtIntegralOp K` is
`hilbertSchmidtIntegralCLM K`. -/
@[simp, grind =]
theorem toContinuousLinearMap_hilbertSchmidtIntegralOp [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralOp K).toContinuousLinearMap = hilbertSchmidtIntegralCLM K := by
  rfl

/-- `hilbertSchmidtIntegralOp` maps the elementary kernel $f \otimes \overline{g}$ to the
rank-one Hilbert–Schmidt operator $u \mapsto \langle g, u \rangle\,f$
(`TauCeti.HilbertSchmidtOp.rankOne g f`). -/
@[simp]
theorem hilbertSchmidtIntegralOp_prodMul_star [SFinite ν] (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    hilbertSchmidtIntegralOp (Lp.prodMul f (star g)) =
      TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) g f := by
  apply TauCeti.OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_hilbertSchmidtIntegralOp, hilbertSchmidtIntegralCLM_prodMul_star,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne, InnerProductSpace.rankOne_def]

/-- For $\sigma$-finite measures $\mu, \nu$, the Hilbert–Schmidt norm of
`hilbertSchmidtIntegralOp K` equals the $L^2(\mu \otimes \nu)$ norm of $K$. -/
@[simp]
theorem hilbertSchmidtIntegralOp_norm_eq [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp 𝕜 2 (μ.prod ν)) : ‖hilbertSchmidtIntegralOp K‖ = ‖K‖ := by
  rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
    toContinuousLinearMap_hilbertSchmidtIntegralOp,
    PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM]

/-- **Exact Hilbert–Schmidt kernel isometry**: for $\sigma$-finite measure spaces $(X, \mu)$ and
$(Y, \nu)$, assigning $K \mapsto \mathcal{T}_K$ is a $\mathbb{K}$-linear isometric equivalence
$L^2(\mu \otimes \nu; \mathbb{K}) \simeq_{\ell i}
\mathcal{S}_2(L^2(\nu; \mathbb{K}), L^2(\mu; \mathbb{K}))$. -/
def hilbertSchmidtIntegralEquiv [SigmaFinite μ] [SigmaFinite ν] :
    Lp 𝕜 2 (μ.prod ν) ≃ₗᵢ[𝕜] TauCeti.HilbertSchmidtOp 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (hilbertSchmidtIntegralOp (𝕜 := 𝕜) (μ := μ) (ν := ν)).toLinearMap
      norm_map' := hilbertSchmidtIntegralOp_norm_eq }
    fun T ↦ by
      obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
      have hfin : T.toContinuousLinearMap.hilbertSchmidtEnergy b₂ ≠ ⊤ :=
        (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b₂).1
          T.isHilbertSchmidt_toContinuousLinearMap
      obtain ⟨K, hK, -⟩ :=
        PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq b₂
          T.toContinuousLinearMap hfin
      refine ⟨K, ?_⟩
      apply TauCeti.OperatorGauge.Carrier.ext
      exact hK

/-- Definitional formula for `MeasureTheory.hilbertSchmidtIntegralEquiv`. -/
theorem hilbertSchmidtIntegralEquiv_def [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralEquiv K =
      TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (hilbertSchmidtIntegralCLM K)
        (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K) := by
  rfl

/-- `MeasureTheory.hilbertSchmidtIntegralEquiv` agrees pointwise with
`MeasureTheory.hilbertSchmidtIntegralOp`. -/
@[simp, grind =]
theorem hilbertSchmidtIntegralEquiv_apply [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralEquiv K = hilbertSchmidtIntegralOp K := by
  rfl

/-- The underlying continuous linear map of `hilbertSchmidtIntegralEquiv K` is
`hilbertSchmidtIntegralCLM K`. -/
@[grind =]
theorem toContinuousLinearMap_hilbertSchmidtIntegralEquiv [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralEquiv K).toContinuousLinearMap = hilbertSchmidtIntegralCLM K := by
  rfl

/-- Recovering the underlying continuous linear map from the inverse kernel of a Hilbert–Schmidt
operator. -/
@[simp, grind =]
theorem hilbertSchmidtIntegralEquiv_symm_toContinuousLinearMap [SigmaFinite μ] [SigmaFinite ν]
    (T : TauCeti.HilbertSchmidtOp 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    hilbertSchmidtIntegralCLM (hilbertSchmidtIntegralEquiv.symm T) = T.toContinuousLinearMap := by
  rw [← toContinuousLinearMap_hilbertSchmidtIntegralEquiv,
    LinearIsometryEquiv.apply_symm_apply]

/-- Every Hilbert–Schmidt operator $T : L^2(\nu; \mathbb{K}) \to_L L^2(\mu; \mathbb{K})$ on
$\sigma$-finite spaces is uniquely represented by an $L^2(\mu \otimes \nu; \mathbb{K})$ kernel
$K$ with $\|K\|_{L^2(\mu \otimes \nu)} = \|T\|_{\mathrm{HS}}$. -/
theorem hilbertSchmidtIntegralCLM_eq_of_isHilbertSchmidt [SigmaFinite μ] [SigmaFinite ν]
    {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} (hT : T.IsHilbertSchmidt) :
    ∃! K : Lp 𝕜 2 (μ.prod ν), T = hilbertSchmidtIntegralCLM K ∧ ‖K‖ = T.hilbertSchmidtNorm := by
  refine ⟨hilbertSchmidtIntegralEquiv.symm (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt T hT),
    ⟨?_, ?_⟩, ?_⟩
  · simp
  · rw [LinearIsometryEquiv.norm_map, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]
  · rintro K ⟨hK, -⟩
    apply hilbertSchmidtIntegralEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply TauCeti.OperatorGauge.Carrier.ext
    rw [toContinuousLinearMap_hilbertSchmidtIntegralEquiv,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt, hK]

/-- Convergence of integral operators in the Hilbert–Schmidt topology is equivalent to convergence
of their kernels in $L^2(\mu \otimes \nu; \mathbb{K})$. -/
theorem tendsto_hilbertSchmidtIntegralOp_iff [SigmaFinite μ] [SigmaFinite ν] {ι : Type*}
    {l : Filter ι} {K : ι → Lp 𝕜 2 (μ.prod ν)} {K₀ : Lp 𝕜 2 (μ.prod ν)} :
    Tendsto (fun m ↦ hilbertSchmidtIntegralOp (K m)) l (𝓝 (hilbertSchmidtIntegralOp K₀)) ↔
      Tendsto K l (𝓝 K₀) := by
  simp_rw [← hilbertSchmidtIntegralEquiv_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ (hilbertSchmidtIntegralEquiv.continuous.tendsto K₀).comp h⟩
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
    (hilbertSchmidtIntegralEquiv.symm.continuous.tendsto (hilbertSchmidtIntegralEquiv K₀)).comp h

end HilbertSchmidtIsometry

/-! ### Left multiplication of $L^2$ kernels by $L^\infty$ symbols -/

section LeftMulKernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Left multiplication `MeasureTheory.mulLeftKernel` of an $L^2$ kernel by
$\rho \in L^\infty(\mu; \mathbb{C})$ corresponds to post-composing the Hilbert–Schmidt integral
operator with `Lp.multiplicationOperator ρ`. -/
@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_mulLeftKernel [SFinite ν]
    (ρ : Lp ℂ ∞ μ) (K : Lp ℂ 2 (μ.prod ν)) :
    hilbertSchmidtIntegralCLM (mulLeftKernel ρ K) =
      Lp.multiplicationOperator ρ ∘L hilbertSchmidtIntegralCLM K := by
  refine ContinuousLinearMap.ext fun u ↦ hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (coeFn_mulLeftKernel ρ K),
    Lp.multiplicationOperator_ae ρ (hilbertSchmidtIntegralCLM K u),
    coeFn_hilbertSchmidtIntegralCLM K u] with x hmk hmul hTK
  rw [ContinuousLinearMap.comp_apply, hmul, smul_eq_mul, hTK, ← integral_const_mul]
  refine integral_congr_ae (hmk.mono fun y hy ↦ ?_)
  dsimp only
  rw [hy, mul_assoc]

end LeftMulKernel

/-! ### Finite-rank basis projectors, kernels, and diagonal trace formulas -/

section BasisProjector

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}

/-- Finite-rank basis projector $P_N(u) = \sum_{m = 0}^{N} \langle \theta_m, u \rangle\,\varphi_m$
on $L^2(\mu; \mathbb{K})$. -/
def basisProjector (φ θ : ℕ → Lp 𝕜 2 μ) (N : ℕ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  ∑ m ∈ Finset.range (N + 1), InnerProductSpace.rankOne 𝕜 (φ m) (θ m)

/-- Definitional formula for `MeasureTheory.basisProjector`. -/
theorem basisProjector_def (φ θ : ℕ → Lp 𝕜 2 μ) (N : ℕ) :
    basisProjector φ θ N =
      ∑ m ∈ Finset.range (N + 1), InnerProductSpace.rankOne 𝕜 (φ m) (θ m) := by
  rfl

/-- Evaluation of `MeasureTheory.basisProjector` on a vector $u \in L^2(\mu; \mathbb{K})$. -/
@[simp, grind =]
theorem basisProjector_apply (φ θ : ℕ → Lp 𝕜 2 μ) (N : ℕ) (u : Lp 𝕜 2 μ) :
    basisProjector φ θ N u = ∑ m ∈ Finset.range (N + 1), ⟪θ m, u⟫_𝕜 • φ m := by
  simp [basisProjector_def]

/-- Composing a finite-rank basis projector on the left with a bounded operator $T$ gives a
finite sum of rank-one operators with right vectors $T^* \theta_m$. -/
theorem basisProjector_comp_eq_sum_rankOne (φ θ : ℕ → Lp 𝕜 2 μ)
    (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    basisProjector φ θ N ∘L T =
      ∑ m ∈ Finset.range (N + 1),
        InnerProductSpace.rankOne 𝕜 (φ m) (ContinuousLinearMap.adjoint T (θ m)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, basisProjector_apply, sum_apply,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Every composition `basisProjector φ θ N ∘L T` belongs to the trace-class ideal on
$L^2(\mu; \mathbb{K})$. -/
theorem basisProjector_comp_mem_traceClass (φ θ : ℕ → Lp 𝕜 2 μ)
    (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    basisProjector φ θ N ∘L T ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
        (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)).finiteSubmodule := by
  rw [basisProjector_comp_eq_sum_rankOne]
  exact Submodule.sum_mem _ fun m _ ↦ ContinuousLinearMap.rankOne_mem_traceClass _ _

/-- The finite-rank $L^2(\mu \otimes \mu)$ integral kernel
$(x, y) \mapsto \sum_{m = 0}^{N} \varphi_m(x)\,\overline{(T^* \theta_m)(y)}$ representing
`basisProjector φ θ N ∘L T`. -/
def basisProjectorKernel (φ θ : ℕ → Lp 𝕜 2 μ) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    Lp 𝕜 2 (μ.prod μ) :=
  ∑ m ∈ Finset.range (N + 1), Lp.prodMul (φ m) (star (ContinuousLinearMap.adjoint T (θ m)))

/-- Definitional formula for `MeasureTheory.basisProjectorKernel`. -/
theorem basisProjectorKernel_def (φ θ : ℕ → Lp 𝕜 2 μ) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    basisProjectorKernel φ θ T N =
      ∑ m ∈ Finset.range (N + 1),
        Lp.prodMul (φ m) (star (ContinuousLinearMap.adjoint T (θ m))) := by
  rfl

private theorem coeFn_finset_sum_prodMul_star (φ θ : ℕ → Lp 𝕜 2 μ)
    (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (s : Finset ℕ) :
    (∑ m ∈ s, Lp.prodMul (φ m) (star (ContinuousLinearMap.adjoint T (θ m))) :
        Lp 𝕜 2 (μ.prod μ)) =ᵐ[μ.prod μ]
      fun p ↦ ∑ m ∈ s, φ m p.1 * star (ContinuousLinearMap.adjoint T (θ m) p.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero 𝕜 2 (μ.prod μ)] with p hp
    simpa [hp]
  | insert m s hm ih =>
    rw [Finset.sum_insert hm]
    filter_upwards [Lp.coeFn_add (Lp.prodMul (φ m) (star (ContinuousLinearMap.adjoint T (θ m))))
        (∑ k ∈ s, Lp.prodMul (φ k) (star (ContinuousLinearMap.adjoint T (θ k)))),
      Lp.coeFn_prodMul (φ m) (star (ContinuousLinearMap.adjoint T (θ m))),
      (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
        (Lp.coeFn_star (ContinuousLinearMap.adjoint T (θ m))), ih] with p hadd hpm hstar hih
    rw [hadd, Pi.add_apply, hpm, hstar, Pi.star_apply, hih, Finset.sum_insert hm]

/-- Almost-everywhere representative of `MeasureTheory.basisProjectorKernel`. -/
theorem coeFn_basisProjectorKernel (φ θ : ℕ → Lp 𝕜 2 μ)
    (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    basisProjectorKernel φ θ T N =ᵐ[μ.prod μ]
      fun p ↦ ∑ m ∈ Finset.range (N + 1),
        φ m p.1 * star (ContinuousLinearMap.adjoint T (θ m) p.2) := by
  rw [basisProjectorKernel_def]
  exact coeFn_finset_sum_prodMul_star φ θ T (Finset.range (N + 1))

/-- The integral operator of `basisProjectorKernel φ θ T N` equals `basisProjector φ θ N ∘L T`. -/
@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_basisProjectorKernel [SFinite μ]
    (φ θ : ℕ → Lp 𝕜 2 μ) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    hilbertSchmidtIntegralCLM (basisProjectorKernel φ θ T N) = basisProjector φ θ N ∘L T := by
  rw [basisProjectorKernel_def, map_sum, basisProjector_comp_eq_sum_rankOne]
  exact Finset.sum_congr rfl fun m _ ↦
    hilbertSchmidtIntegralCLM_prodMul_star (φ m) (ContinuousLinearMap.adjoint T (θ m))

/-- Almost-everywhere integral representation of `basisProjector φ θ N (T u)` via
`basisProjectorKernel φ θ T N`. -/
theorem coeFn_basisProjector_comp_apply [SFinite μ]
    (φ θ : ℕ → Lp 𝕜 2 μ) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) (u : Lp 𝕜 2 μ) :
    (basisProjector φ θ N (T u) : α → 𝕜) =ᵐ[μ]
      fun x ↦ ∫ y, (basisProjectorKernel φ θ T N) (x, y) * u y ∂μ := by
  have h : basisProjector φ θ N (T u) =
      hilbertSchmidtIntegralCLM (basisProjectorKernel φ θ T N) u := by
    rw [hilbertSchmidtIntegralCLM_basisProjectorKernel, ContinuousLinearMap.comp_apply]
  rw [h]
  exact coeFn_hilbertSchmidtIntegralCLM (basisProjectorKernel φ θ T N) u

/-- Diagonal restriction $x \mapsto \sum_{m = 0}^{N} \varphi_m(x)\,\overline{(T^* \theta_m)(x)}$
of `basisProjectorKernel φ θ T N`. -/
def basisProjectorDiag (φ θ : ℕ → Lp 𝕜 2 μ) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) (x : α) : 𝕜 :=
  ∑ m ∈ Finset.range (N + 1), φ m x * star (ContinuousLinearMap.adjoint T (θ m) x)

/-- Definitional formula for `MeasureTheory.basisProjectorDiag`. -/
theorem basisProjectorDiag_def (φ θ : ℕ → Lp 𝕜 2 μ) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    basisProjectorDiag φ θ T N =
      fun x ↦ ∑ m ∈ Finset.range (N + 1),
        φ m x * star (ContinuousLinearMap.adjoint T (θ m) x) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.basisProjectorDiag`. -/
@[simp, grind =]
theorem basisProjectorDiag_apply (φ θ : ℕ → Lp 𝕜 2 μ) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ)
    (x : α) :
    basisProjectorDiag φ θ T N x =
      ∑ m ∈ Finset.range (N + 1), φ m x * star (ContinuousLinearMap.adjoint T (θ m) x) := by
  rfl

private theorem integrable_basisProjectorDiag_term (φ θ : ℕ → Lp 𝕜 2 μ)
    (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (m : ℕ) :
    Integrable (fun x ↦ φ m x * star (ContinuousLinearMap.adjoint T (θ m) x)) μ :=
  memLp_one_iff_integrable.1
    ((Lp.memLp (φ m)).mul (Lp.memLp (ContinuousLinearMap.adjoint T (θ m))).star)

/-- The diagonal kernel restriction `basisProjectorDiag φ θ T N` is $\mu$-integrable. -/
theorem integrable_basisProjectorDiag (φ θ : ℕ → Lp 𝕜 2 μ)
    (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    Integrable (basisProjectorDiag φ θ T N) μ := by
  rw [basisProjectorDiag_def]
  exact integrable_finsetSum _ fun m _ ↦ integrable_basisProjectorDiag_term φ θ T m

/-- **Exact diagonal trace formula for finite-rank basis projectors**:
$\mathrm{tr}(P_N T) = \int \sum_{m = 0}^{N} \varphi_m(x)\,\overline{(T^* \theta_m)(x)}\,d\mu(x)$.
-/
theorem operatorTrace_basisProjector_comp (φ θ : ℕ → Lp 𝕜 2 μ)
    (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (N : ℕ) :
    (basisProjector φ θ N ∘L T).operatorTrace = ∫ x, basisProjectorDiag φ θ T N x ∂μ := by
  rw [basisProjector_comp_eq_sum_rankOne,
    ContinuousLinearMap.operatorTrace_finset_sum fun m _ ↦
      ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (ContinuousLinearMap.rankOne_mem_traceClass _ _) _,
    basisProjectorDiag_def,
    integral_finsetSum _ fun m _ ↦ integrable_basisProjectorDiag_term φ θ T m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ContinuousLinearMap.operatorTrace_rankOne, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, RCLike.star_def]

/-! #### Connection to Mathlib's `SchauderBasis` on `L²` -/

/-- The Riesz dual sequence in $L^2(\mu; \mathbb{K})$ representing the continuous coordinate
functionals of a `SchauderBasis 𝕜 (Lp 𝕜 2 μ)`. -/
def schauderBasisDual (b : SchauderBasis 𝕜 (Lp 𝕜 2 μ)) (m : ℕ) : Lp 𝕜 2 μ :=
  (InnerProductSpace.toDual 𝕜 (Lp 𝕜 2 μ)).symm (b.coord m)

/-- Definitional formula for `MeasureTheory.schauderBasisDual`. -/
theorem schauderBasisDual_def (b : SchauderBasis 𝕜 (Lp 𝕜 2 μ)) (m : ℕ) :
    schauderBasisDual b m = (InnerProductSpace.toDual 𝕜 (Lp 𝕜 2 μ)).symm (b.coord m) := by
  rfl

/-- Inner product with `MeasureTheory.schauderBasisDual b m` computes the `m`-th Schauder
coordinate functional `b.coord m`. -/
@[simp, grind =]
theorem inner_schauderBasisDual (b : SchauderBasis 𝕜 (Lp 𝕜 2 μ)) (m : ℕ) (u : Lp 𝕜 2 μ) :
    ⟪schauderBasisDual b m, u⟫_𝕜 = b.coord m u := by
  rw [schauderBasisDual_def, InnerProductSpace.toDual_symm_apply]

/-- Biorthogonality of a `SchauderBasis` on $L^2(\mu; \mathbb{K})$ and its Riesz dual sequence
`MeasureTheory.schauderBasisDual`. -/
theorem inner_schauderBasisDual_basis (b : SchauderBasis 𝕜 (Lp 𝕜 2 μ)) (m n : ℕ) :
    ⟪schauderBasisDual b m, b n⟫_𝕜 = if m = n then 1 else 0 := by
  rw [inner_schauderBasisDual, b.ortho m n]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

/-- The finite-rank basis projector `basisProjector b (schauderBasisDual b) N` coincides with the
canonical Schauder projection `b.proj (N + 1)`. -/
@[simp, grind =]
theorem basisProjector_schauderBasis (b : SchauderBasis 𝕜 (Lp 𝕜 2 μ)) (N : ℕ) :
    basisProjector (fun m ↦ b m) (schauderBasisDual b) N = b.proj (N + 1) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [basisProjector_apply, b.proj_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_schauderBasisDual]

/-- The basis projectors associated with a `SchauderBasis 𝕜 (Lp 𝕜 2 μ)` are uniformly bounded in
operator norm. -/
theorem exists_norm_basisProjector_schauderBasis_le (b : SchauderBasis 𝕜 (Lp 𝕜 2 μ)) :
    ∃ C : ℝ, ∀ N : ℕ, ‖basisProjector (fun m ↦ b m) (schauderBasisDual b) N‖ ≤ C := by
  obtain ⟨C, hC⟩ := b.exists_norm_proj_le
  refine ⟨C, fun N ↦ ?_⟩
  rw [basisProjector_schauderBasis]
  exact hC (N + 1)

/-- The basis projectors associated with a `SchauderBasis 𝕜 (Lp 𝕜 2 μ)` converge strongly to the
identity on $L^2(\mu; \mathbb{K})$. -/
theorem tendsto_basisProjector_schauderBasis (b : SchauderBasis 𝕜 (Lp 𝕜 2 μ)) (u : Lp 𝕜 2 μ) :
    Tendsto (fun N ↦ basisProjector (fun m ↦ b m) (schauderBasisDual b) N u) atTop (𝓝 u) := by
  simp_rw [basisProjector_schauderBasis]
  exact (b.tendsto_proj u).comp (tendsto_add_atTop_nat 1)

end BasisProjector

section ComplexBasisProjector

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise multiplication of `basisProjectorDiag φ θ T N` by an $L^\infty(\mu; \mathbb{C})$
symbol is $\mu$-integrable. -/
theorem integrable_mul_basisProjectorDiag (ρ : Lp ℂ ∞ μ)
    (φ θ : ℕ → Lp ℂ 2 μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (N : ℕ) :
    Integrable (fun x ↦ ρ x * basisProjectorDiag φ θ T N x) μ := by
  refine ((integrable_basisProjectorDiag φ θ T N).norm.const_mul ‖ρ‖).mono'
    ((Lp.aestronglyMeasurable ρ).mul
      (integrable_basisProjectorDiag φ θ T N).aestronglyMeasurable) ?_
  filter_upwards [Lp.ae_norm_le_norm_top ρ] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- **Exact diagonal trace formula with an $L^\infty$ multiplier**:
$\mathrm{tr}(M_\rho P_N T) = \int \rho(x)\,d_N(x)\,d\mu(x)$, where $d_N$ is
`basisProjectorDiag φ θ T N`. -/
theorem operatorTrace_multiplicationOperator_comp_basisProjector_comp (ρ : Lp ℂ ∞ μ)
    (φ θ : ℕ → Lp ℂ 2 μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (N : ℕ) :
    (Lp.multiplicationOperator ρ ∘L (basisProjector φ θ N ∘L T)).operatorTrace =
      ∫ x, ρ x * basisProjectorDiag φ θ T N x ∂μ := by
  have hcomp : Lp.multiplicationOperator ρ ∘L (basisProjector φ θ N ∘L T) =
      basisProjector (fun m ↦ Lp.multiplicationOperator ρ (φ m)) θ N ∘L T := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp [ContinuousLinearMap.comp_apply, basisProjector_apply, map_sum, map_smul]
  rw [hcomp, operatorTrace_basisProjector_comp]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun m ↦ Lp.multiplicationOperator_ae ρ (φ m)] with x hx
  simp only [basisProjectorDiag_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hx m, smul_eq_mul, mul_assoc]

end ComplexBasisProjector

end MeasureTheory
