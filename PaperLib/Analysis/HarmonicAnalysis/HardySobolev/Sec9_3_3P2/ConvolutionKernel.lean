module

public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Group.Convolution.Support

/-!
# Convolution–Multiplication Commutator Kernels, Hilbert–Schmidt Identification, and Diagonal Traces

Let $G$ be a second-countable locally compact Hausdorff abelian group with a regular Haar measure
$\mu$ (`[CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
[T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [μ.IsHaarMeasure]
[μ.Regular]`). Given $\varphi \in L^1(G, \mu) \cap L^2(G, \mu)$ and
$\rho \in L^2(G, \mu) \cap L^\infty(G, \mu)$, this module establishes the Hilbert–Schmidt kernel
identifications and trace-class diagonal evaluations of Equations (9.3.3.11)–(9.3.3.15):

1. **Right-localized convolution operator** $C_\varphi \circ M_\rho$ has $L^2(G \times G)$
   integral kernel $K'_{\varphi, \rho}(x, y) = \varphi(x y^{-1})\,\rho(y)$
   (Equations (9.3.3.14)–(9.3.3.15)).
2. **Left-localized convolution operator** $M_\rho \circ C_\varphi$ has $L^2(G \times G)$
   integral kernel $L_{\varphi, \rho}(x, y) = \rho(x)\,\varphi(x y^{-1})$.
3. **Commutator operator** $[M_\rho, C_\varphi] = M_\rho \circ C_\varphi - C_\varphi \circ M_\rho$
   is Hilbert–Schmidt with unique $L^2(G \times G)$ integral kernel
   $K_{\varphi, \rho}(x, y) = (\rho(x) - \rho(y))\,\varphi(x y^{-1})$
   (Equations (9.3.3.12)–(9.3.3.13)), which vanishes identically on the diagonal $x = y$.
4. **Trace-class (nuclear) membership and exact diagonal trace** via compact-support localization
   and convolution factorization:
   whenever $\varphi = \sum_{i \in s} \psi_i \star \eta_i$ admits a finite $L^1 \cap L^2$
   compactly supported convolution factorization and $\rho \in L^2(\mu) \cap L^\infty(\mu)$ has
   compact support, all three operators $C_\varphi \circ M_\rho$, $M_\rho \circ C_\varphi$, and
   $[M_\rho, C_\varphi]$ are trace-class on $L^2(G, \mu)$, with
   $$\mathrm{tr}(C_\varphi \circ M_\rho) = \mathrm{tr}(M_\rho \circ C_\varphi) =
     \left(\sum_{i \in s} \int_G \psi_i(z^{-1})\,\eta_i(z)\,d\mu(z)\right) \int_G \rho(x)\,d\mu(x)$$
   and $\mathrm{tr}([M_\rho, C_\varphi]) = 0$. When $\varphi, \psi_i, \eta_i$ are continuous and
   compactly supported with pointwise factorization $\varphi = \sum_i \psi_i \star \eta_i$,
   the trace equals $\int_G \varphi(1)\,\rho(x)\,d\mu(x)$.

## Main declarations

- `MeasureTheory.convMulKernel`, `MeasureTheory.mulConvKernel`, `MeasureTheory.commutatorKernel`:
  the explicit kernel functions $K'_{\varphi, \rho}$, $L_{\varphi, \rho}$, and $K_{\varphi, \rho}$.
- `MeasureTheory.shearRightEquiv`, `MeasureTheory.shearLeftEquiv`,
  `MeasureTheory.measurePreserving_shearRightEquiv`,
  `MeasureTheory.measurePreserving_shearLeftEquiv`: measure-preserving group-shear equivalences on
  $(G \times G, \mu \otimes \mu)$.
- `MeasureTheory.memLp_convMulKernel`, `MeasureTheory.memLp_mulConvKernel`,
  `MeasureTheory.memLp_commutatorKernel`, `MeasureTheory.integrable_convMulKernel`,
  `MeasureTheory.integrable_mulConvKernel`, `MeasureTheory.integrable_commutatorKernel`:
  $L^2(\mu \otimes \mu)$ and $L^1(\mu \otimes \mu)$ membership for all three kernels.
- `MeasureTheory.convMul_eq_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.mulConv_eq_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.commutator_eq_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.isHilbertSchmidt_convMul`, `MeasureTheory.isHilbertSchmidt_mulConv`,
  `MeasureTheory.isHilbertSchmidt_commutator`: exact operator identifications on
  $L^2(G, \mu; \mathbb{C})$.
- `MeasureTheory.operatorTrace_convMul_comp_convMul`,
  `MeasureTheory.operatorTrace_mulConv_comp_mulConv`,
  `MeasureTheory.operatorTrace_mulConv_comp_convMul`: exact trace-class membership and diagonal
  trace evaluations for pairwise products of localized convolution operators.
- `MeasureTheory.traceClass_and_operatorTrace_convMul_mulConv_commutator`,
  `MeasureTheory.traceClass_and_operatorTrace_of_continuous_factorization`: full trace-class
  package for $C_\varphi \circ M_\rho$, $M_\rho \circ C_\varphi$, and $[M_\rho, C_\varphi]$
  (including $\mathrm{tr}([M_\rho, C_\varphi]) = 0$).

## Source correspondence

Corresponds to Equations (9.3.3.11)–(9.3.3.15), the Hilbert–Schmidt kernel identification of
$[M_\rho, C_\varphi]$ and $C_\varphi \circ M_\rho$, the vanishing diagonal of $K_{\varphi,\rho}$,
and the nuclearity and trace computation of Section 9.3.3.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Pointwise

namespace MeasureTheory

section KernelDefs

variable {G : Type*} [Group G]

/-- Right-localized convolution kernel (9.3.3.15):
$K'_{\varphi, \rho}(x, y) = \varphi(x y^{-1})\,\rho(y)$. -/
def convMulKernel (φ ρ : G → ℂ) (p : G × G) : ℂ :=
  φ (p.1 * p.2⁻¹) * ρ p.2

/-- Left-localized convolution kernel:
$L_{\varphi, \rho}(x, y) = \rho(x)\,\varphi(x y^{-1})$. -/
def mulConvKernel (φ ρ : G → ℂ) (p : G × G) : ℂ :=
  ρ p.1 * φ (p.1 * p.2⁻¹)

/-- Commutator integral kernel (9.3.3.12)–(9.3.3.13):
$K_{\varphi, \rho}(x, y) = (\rho(x) - \rho(y))\,\varphi(x y^{-1})$. -/
def commutatorKernel (φ ρ : G → ℂ) (p : G × G) : ℂ :=
  (ρ p.1 - ρ p.2) * φ (p.1 * p.2⁻¹)

/-- Definitional characterization of `convMulKernel`. -/
@[simp, grind =]
theorem convMulKernel_apply (φ ρ : G → ℂ) (x y : G) :
    convMulKernel φ ρ (x, y) = φ (x * y⁻¹) * ρ y := rfl

/-- Definitional characterization of `mulConvKernel`. -/
@[simp, grind =]
theorem mulConvKernel_apply (φ ρ : G → ℂ) (x y : G) :
    mulConvKernel φ ρ (x, y) = ρ x * φ (x * y⁻¹) := rfl

/-- Definitional characterization of `commutatorKernel`. -/
@[simp, grind =]
theorem commutatorKernel_apply (φ ρ : G → ℂ) (x y : G) :
    commutatorKernel φ ρ (x, y) = (ρ x - ρ y) * φ (x * y⁻¹) := rfl

/-- Algebraic decomposition: $K_{\varphi, \rho} = L_{\varphi, \rho} - K'_{\varphi, \rho}$. -/
theorem commutatorKernel_eq_sub (φ ρ : G → ℂ) (p : G × G) :
    commutatorKernel φ ρ p = mulConvKernel φ ρ p - convMulKernel φ ρ p := by
  simp only [commutatorKernel, mulConvKernel, convMulKernel]
  ring

/-- The commutator kernel vanishes identically on the diagonal $x = y$. -/
theorem commutatorKernel_diag (φ ρ : G → ℂ) (x : G) :
    commutatorKernel φ ρ (x, x) = 0 := by
  simp [commutatorKernel]

/-- On the diagonal $x = y$, the right-localized convolution kernel evaluates to
$K'_{\varphi, \rho}(x, x) = \varphi(1)\,\rho(x)$. -/
theorem convMulKernel_diag (φ ρ : G → ℂ) (x : G) :
    convMulKernel φ ρ (x, x) = φ 1 * ρ x := by
  simp [convMulKernel]

/-- On the diagonal $x = y$, the left-localized convolution kernel evaluates to
$L_{\varphi, \rho}(x, x) = \varphi(1)\,\rho(x)$. -/
theorem mulConvKernel_diag (φ ρ : G → ℂ) (x : G) :
    mulConvKernel φ ρ (x, x) = φ 1 * ρ x := by
  simp [mulConvKernel, mul_comm]

end KernelDefs

private theorem isMulRightInvariant_of_commGroup {G : Type*} [CommGroup G] [MeasurableSpace G]
    {μ : Measure G} [μ.IsMulLeftInvariant] :
    μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have heq : (fun x : G ↦ x * g) = fun x : G ↦ g * x := funext fun x ↦ mul_comm x g
    rw [heq]
    exact map_mul_left_eq_self μ g

section ShearAndL2

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Shear measurable equivalence `(x, y) ↦ (x * y⁻¹, y)` on `G × G`. -/
def shearRightEquiv : G × G ≃ᵐ G × G where
  toFun p := (p.1 * p.2⁻¹, p.2)
  invFun q := (q.1 * q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (continuous_fst.mul continuous_snd.inv).prodMk continuous_snd |>.measurable
  measurable_invFun := (continuous_fst.mul continuous_snd).prodMk continuous_snd |>.measurable

/-- Evaluative formula for `shearRightEquiv`. -/
@[simp, grind =]
theorem shearRightEquiv_apply (p : G × G) : shearRightEquiv p = (p.1 * p.2⁻¹, p.2) := rfl

/-- Shear measurable equivalence `(x, y) ↦ (x, x * y⁻¹)` on `G × G`. -/
def shearLeftEquiv : G × G ≃ᵐ G × G where
  toFun p := (p.1, p.1 * p.2⁻¹)
  invFun q := (q.1, q.2⁻¹ * q.1)
  left_inv p := by ext <;> simp [mul_comm]
  right_inv q := by ext <;> simp [mul_comm]
  measurable_toFun := continuous_fst.prodMk (continuous_fst.mul continuous_snd.inv) |>.measurable
  measurable_invFun := continuous_fst.prodMk (continuous_snd.inv.mul continuous_fst) |>.measurable

/-- Evaluative formula for `shearLeftEquiv`. -/
@[simp, grind =]
theorem shearLeftEquiv_apply (p : G × G) : shearLeftEquiv p = (p.1, p.1 * p.2⁻¹) := rfl

variable {μ : Measure G} [μ.IsMulLeftInvariant] [SigmaFinite μ]

/-- The right shear `(x, y) ↦ (x * y⁻¹, y)` preserves the product Haar measure `μ ⊗ μ`. -/
theorem measurePreserving_shearRightEquiv :
    MeasurePreserving (shearRightEquiv (G := G)) (μ.prod μ) (μ.prod μ) := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_commGroup
  refine ⟨shearRightEquiv.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply shearRightEquiv.measurable (hs.prod ht)]
  have hpre : (⇑shearRightEquiv ⁻¹' (s ×ˢ t)) = {p : G × G | p.1 * p.2⁻¹ ∈ s ∧ p.2 ∈ t} := by
    ext p; simp
  have hmeas_set : MeasurableSet {p : G × G | p.1 * p.2⁻¹ ∈ s ∧ p.2 ∈ t} :=
    hpre ▸ shearRightEquiv.measurable (hs.prod ht)
  rw [hpre, Measure.prod_apply_symm hmeas_set]
  have hslice (y : G) :
      μ ((fun x : G ↦ (x, y)) ⁻¹' {p : G × G | p.1 * p.2⁻¹ ∈ s ∧ p.2 ∈ t}) =
        t.indicator (fun _ ↦ μ s) y := by
    by_cases hy : y ∈ t
    · simp only [Set.indicator_of_mem hy]
      have hset : ((fun x : G ↦ (x, y)) ⁻¹' {p : G × G | p.1 * p.2⁻¹ ∈ s ∧ p.2 ∈ t}) =
          (· * y⁻¹) ⁻¹' s := by
        ext x; simp [hy]
      rw [hset]
      exact (measurePreserving_mul_right μ y⁻¹).measure_preimage hs.nullMeasurableSet
    · simp only [Set.indicator_of_notMem hy]
      have hset : ((fun x : G ↦ (x, y)) ⁻¹' {p : G × G | p.1 * p.2⁻¹ ∈ s ∧ p.2 ∈ t}) = ∅ := by
        ext x; simp [hy]
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator_const ht, mul_comm]

/-- The left shear `(x, y) ↦ (x, x * y⁻¹)` preserves `μ ⊗ μ` when `μ` is inversion-invariant. -/
theorem measurePreserving_shearLeftEquiv [μ.IsInvInvariant] :
    MeasurePreserving (shearLeftEquiv (G := G)) (μ.prod μ) (μ.prod μ) := by
  refine ⟨shearLeftEquiv.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply shearLeftEquiv.measurable (hs.prod ht)]
  have hpre : (⇑shearLeftEquiv ⁻¹' (s ×ˢ t)) = {p : G × G | p.1 ∈ s ∧ p.1 * p.2⁻¹ ∈ t} := by
    ext p; simp
  have hmeas_set : MeasurableSet {p : G × G | p.1 ∈ s ∧ p.1 * p.2⁻¹ ∈ t} :=
    hpre ▸ shearLeftEquiv.measurable (hs.prod ht)
  rw [hpre, Measure.prod_apply hmeas_set]
  have hslice (x : G) :
      μ (Prod.mk x ⁻¹' {p : G × G | p.1 ∈ s ∧ p.1 * p.2⁻¹ ∈ t}) =
        s.indicator (fun _ ↦ μ t) x := by
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx]
      have hset : (Prod.mk x ⁻¹' {p : G × G | p.1 ∈ s ∧ p.1 * p.2⁻¹ ∈ t}) =
          (fun y ↦ x * y⁻¹) ⁻¹' t := by
        ext y; simp [hx]
      rw [hset]
      have hmp : MeasurePreserving (fun y : G ↦ x * y⁻¹) μ μ :=
        (measurePreserving_mul_left μ x).comp (Measure.measurePreserving_inv μ)
      exact hmp.measure_preimage ht.nullMeasurableSet
    · simp only [Set.indicator_of_notMem hx]
      have hset : (Prod.mk x ⁻¹' {p : G × G | p.1 ∈ s ∧ p.1 * p.2⁻¹ ∈ t}) = ∅ := by
        ext y; simp [hx]
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator_const hs, mul_comm]

/-- Square-integrability of $K'_{\varphi, \rho}(x, y) = \varphi(x y^{-1})\,\rho(y)$ on
$(G \times G, \mu \otimes \mu)$ whenever $\varphi, \rho \in L^2(\mu)$. -/
theorem memLp_convMulKernel {φ ρ : G → ℂ} (hφ : MemLp φ 2 μ) (hρ : MemLp ρ 2 μ) :
    MemLp (convMulKernel φ ρ) 2 (μ.prod μ) := by
  have hprod : MemLp (fun q : G × G ↦ φ q.1 * ρ q.2) 2 (μ.prod μ) := hφ.mul_prod hρ
  exact hprod.comp_measurePreserving measurePreserving_shearRightEquiv

/-- Square-integrability of $L_{\varphi, \rho}(x, y) = \rho(x)\,\varphi(x y^{-1})$ on
$(G \times G, \mu \otimes \mu)$ whenever $\varphi, \rho \in L^2(\mu)$ and $\mu$ is
inversion-invariant. -/
theorem memLp_mulConvKernel [μ.IsInvInvariant] {φ ρ : G → ℂ}
    (hφ : MemLp φ 2 μ) (hρ : MemLp ρ 2 μ) :
    MemLp (mulConvKernel φ ρ) 2 (μ.prod μ) := by
  have hprod : MemLp (fun q : G × G ↦ ρ q.1 * φ q.2) 2 (μ.prod μ) := hρ.mul_prod hφ
  exact hprod.comp_measurePreserving measurePreserving_shearLeftEquiv

/-- Square-integrability of the commutator kernel
$K_{\varphi, \rho}(x, y) = (\rho(x) - \rho(y))\,\varphi(x y^{-1})$ on
$(G \times G, \mu \otimes \mu)$. -/
theorem memLp_commutatorKernel [μ.IsInvInvariant] {φ ρ : G → ℂ}
    (hφ : MemLp φ 2 μ) (hρ : MemLp ρ 2 μ) :
    MemLp (commutatorKernel φ ρ) 2 (μ.prod μ) := by
  have hsub := (memLp_mulConvKernel hφ hρ).sub (memLp_convMulKernel hφ hρ)
  exact hsub.ae_eq (.of_forall fun p ↦ (commutatorKernel_eq_sub φ ρ p).symm)

/-- Integrability of $K'_{\varphi, \rho}$ on $(G \times G, \mu \otimes \mu)$ when
$\varphi, \rho \in L^1(\mu)$. -/
theorem integrable_convMulKernel {φ ρ : G → ℂ} (hφ : Integrable φ μ) (hρ : Integrable ρ μ) :
    Integrable (convMulKernel φ ρ) (μ.prod μ) := by
  have hprod : Integrable (fun q : G × G ↦ φ q.1 * ρ q.2) (μ.prod μ) := hφ.mul_prod hρ
  exact (measurePreserving_shearRightEquiv (μ := μ)).integrable_comp_emb
    shearRightEquiv.measurableEmbedding |>.2 hprod

/-- Integrability of $L_{\varphi, \rho}$ on $(G \times G, \mu \otimes \mu)$ when
$\varphi, \rho \in L^1(\mu)$ and $\mu$ is inversion-invariant. -/
theorem integrable_mulConvKernel [μ.IsInvInvariant] {φ ρ : G → ℂ}
    (hφ : Integrable φ μ) (hρ : Integrable ρ μ) :
    Integrable (mulConvKernel φ ρ) (μ.prod μ) := by
  have hprod : Integrable (fun q : G × G ↦ ρ q.1 * φ q.2) (μ.prod μ) := hρ.mul_prod hφ
  exact (measurePreserving_shearLeftEquiv (μ := μ)).integrable_comp_emb
    shearLeftEquiv.measurableEmbedding |>.2 hprod

/-- Integrability of the commutator kernel $K_{\varphi, \rho}$ on $(G \times G, \mu \otimes \mu)$
when $\varphi, \rho \in L^1(\mu)$ and $\mu$ is inversion-invariant. -/
theorem integrable_commutatorKernel [μ.IsInvInvariant] {φ ρ : G → ℂ}
    (hφ : Integrable φ μ) (hρ : Integrable ρ μ) :
    Integrable (commutatorKernel φ ρ) (μ.prod μ) := by
  have hsub := (integrable_mulConvKernel hφ hρ).sub (integrable_convMulKernel hφ hρ)
  exact hsub.congr (.of_forall fun p ↦ (commutatorKernel_eq_sub φ ρ p).symm)

end ShearAndL2

section OperatorIdentification

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]

/-- Inner-product characterization of `Lp.convolutionL μ 2` against `u, v ∈ L²(μ)`:
`⟪v, C_φ u⟫ = ∫ p, conj (v p.1) * φ (p.1 * p.2⁻¹) * u p.2 ∂(μ ⊗ μ)`. -/
theorem inner_convolutionL_L2_right {φ : G → ℂ} (hφ1 : Integrable φ μ)
    (u v : Lp ℂ 2 μ) :
    ⟪v, Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ) u⟫_ℂ =
      ∫ p : G × G, starRingEnd ℂ (v p.1) * φ (p.1 * p.2⁻¹) * u p.2 ∂(μ.prod μ) := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_commGroup
  rw [Lp.convolutionL_toL1 hφ1, ← innerSL_apply_apply (𝕜 := ℂ) v,
    ← (innerSL ℂ v).integral_comp_comm
      (Lp.integrable_smul_leftTranslation ENNReal.ofNat_ne_top hφ1 u)]
  have hinner_g (g : G) :
      innerSL ℂ v (φ g • Lp.leftTranslation μ 2 ℂ g u) =
        ∫ x, starRingEnd ℂ (v x) * φ g * u (g⁻¹ * x) ∂μ := by
    rw [innerSL_apply_apply, inner_smul_right, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) g u] with x hx
    rw [hx, RCLike.inner_apply]
    ring
  simp_rw [hinner_g]
  have hm_gx : Measurable (fun p : G × G ↦ (p.1, p.1⁻¹ * p.2)) :=
    (continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd)).measurable
  have hmp_gx : MeasurePreserving (fun p : G × G ↦ (p.1, p.1⁻¹ * p.2)) (μ.prod μ) (μ.prod μ) := by
    refine ⟨hm_gx, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hm_gx (hs.prod ht), Measure.prod_apply (hm_gx (hs.prod ht))]
    have hslice (g : G) :
        μ (Prod.mk g ⁻¹' ((fun p : G × G ↦ (p.1, p.1⁻¹ * p.2)) ⁻¹' (s ×ˢ t))) =
          s.indicator (fun _ ↦ μ t) g := by
      by_cases hg : g ∈ s
      · simp only [Set.indicator_of_mem hg]
        have hset : (Prod.mk g ⁻¹' ((fun p : G × G ↦ (p.1, p.1⁻¹ * p.2)) ⁻¹' (s ×ˢ t))) =
            (g⁻¹ * ·) ⁻¹' t := by ext x; simp [hg]
        rw [hset]
        exact (measurePreserving_mul_left μ g⁻¹).measure_preimage ht.nullMeasurableSet
      · simp only [Set.indicator_of_notMem hg]
        have hset : (Prod.mk g ⁻¹' ((fun p : G × G ↦ (p.1, p.1⁻¹ * p.2)) ⁻¹' (s ×ˢ t))) = ∅ := by
          ext x; simp [hg]
        rw [hset, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator_const hs, mul_comm]
  have hmeas_gx : AEStronglyMeasurable
      (fun p : G × G ↦ starRingEnd ℂ (v p.2) * φ p.1 * u (p.1⁻¹ * p.2)) (μ.prod μ) := by
    have hv' : AEStronglyMeasurable (fun p : G × G ↦ starRingEnd ℂ (v p.2)) (μ.prod μ) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).comp_snd
    have hφ' : AEStronglyMeasurable (fun p : G × G ↦ φ p.1) (μ.prod μ) :=
      hφ1.aestronglyMeasurable.comp_fst
    have hu' : AEStronglyMeasurable (fun p : G × G ↦ u (p.1⁻¹ * p.2)) (μ.prod μ) :=
      (Lp.aestronglyMeasurable u).comp_snd.comp_measurePreserving hmp_gx
    exact (hv'.mul hφ').mul hu'
  have hint_gx : Integrable (fun p : G × G ↦ starRingEnd ℂ (v p.2) * φ p.1 * u (p.1⁻¹ * p.2))
      (μ.prod μ) := by
    refine ⟨hmeas_gx, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas_gx.eNorm]
    have hbound (g : G) :
        ∫⁻ x, ‖starRingEnd ℂ (v x) * φ g * u (g⁻¹ * x)‖ₑ ∂μ ≤
          ‖φ g‖ₑ * (eLpNorm v 2 μ * eLpNorm u 2 μ) := by
      have hmul_le :
          ∫⁻ x, ‖v x‖ₑ * ‖u (g⁻¹ * x)‖ₑ ∂μ ≤ eLpNorm v 2 μ * eLpNorm u 2 μ := by
        have hcs := eLpNorm_smul_le_mul_eLpNorm_of_pos
          (φ := fun x ↦ v x) (f := fun x ↦ u (g⁻¹ * x)) (μ := μ) (p := 2) (q := 2) zero_lt_one
        have hleft : ∫⁻ x, ‖v x‖ₑ * ‖u (g⁻¹ * x)‖ₑ ∂μ =
            eLpNorm (fun x ↦ v x • u (g⁻¹ * x)) 1 μ := by
          have hm : AEStronglyMeasurable (fun x : G ↦ v x • u (g⁻¹ * x)) μ :=
            (Lp.aestronglyMeasurable v).smul
              ((Lp.aestronglyMeasurable u).comp_measurePreserving
                (measurePreserving_mul_left μ g⁻¹))
          rw [eLpNorm_one_eq_lintegral_eNorm hm]
          refine lintegral_congr fun x ↦ ?_
          rw [smul_eq_mul, eNorm_mul]
        rw [hleft]
        refine hcs.trans_eq ?_
        congr 1
        exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u)
          (measurePreserving_mul_left μ g⁻¹)
      calc ∫⁻ x, ‖starRingEnd ℂ (v x) * φ g * u (g⁻¹ * x)‖ₑ ∂μ
          = ∫⁻ x, ‖φ g‖ₑ * (‖v x‖ₑ * ‖u (g⁻¹ * x)‖ₑ) ∂μ := by
            refine lintegral_congr fun x ↦ ?_
            rw [eNorm_mul, eNorm_mul, ← ofReal_norm, Complex.norm_conj, ofReal_norm]
            ring
        _ = ‖φ g‖ₑ * ∫⁻ x, ‖v x‖ₑ * ‖u (g⁻¹ * x)‖ₑ ∂μ := lintegral_const_mul' _ _ eNorm_ne_top
        _ ≤ ‖φ g‖ₑ * (eLpNorm v 2 μ * eLpNorm u 2 μ) := by gcongr
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top v) (Lp.eLpNorm_ne_top u))]
    exact ENNReal.mul_lt_top hφ1.2 (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top v) (Lp.eLpNorm_lt_top u))
  let e : G × G ≃ᵐ G × G :=
    { toFun := fun p ↦ (p.1 * p.2⁻¹, p.1)
      invFun := fun q ↦ (q.2, q.1⁻¹ * q.2)
      left_inv := fun p ↦ by ext <;> simp [mul_comm]
      right_inv := fun q ↦ by ext <;> simp [mul_comm]
      measurable_toFun :=
        ((continuous_fst.mul continuous_snd.inv).prodMk continuous_fst).measurable
      measurable_invFun :=
        (continuous_snd.prodMk (continuous_fst.inv.mul continuous_snd)).measurable }
  have he_mp : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).comp measurePreserving_shearLeftEquiv
  rw [← integral_prod _ hint_gx, ← he_mp.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  have harg : (p.1 * p.2⁻¹)⁻¹ * p.1 = p.2 := by group
  rw [harg]

/-- **Equation (9.3.3.14)–(9.3.3.15)**: for $\varphi \in L^1(\mu) \cap L^2(\mu)$ and
$\rho \in L^2(\mu) \cap L^\infty(\mu)$, the operator $C_\varphi \circ M_\rho$ coincides on
$L^2(G, \mu; \mathbb{C})$ with the Hilbert–Schmidt integral operator of
$K'_{\varphi, \rho}(x, y) = \varphi(x y^{-1})\,\rho(y)$. -/
theorem convMul_eq_hilbertSchmidtIntegralCLM {φ ρ : G → ℂ}
    (hφ1 : Integrable φ μ) (hφ2 : MemLp φ 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ) :
    Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ) ∘L
        Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) =
      hilbertSchmidtIntegralCLM ((memLp_convMulKernel hφ2 hρ2).toLp (convMulKernel φ ρ)) := by
  ext1 u
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [comp_apply, inner_convolutionL_L2_right hφ1, inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (Lp.multiplicationOperator_ae (hρInf.toLp ρ) u),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hρInf.coeFn_toLp,
    (memLp_convMulKernel hφ2 hρ2).coeFn_toLp] with p hmul hρp hK
  dsimp only [Function.comp_apply] at hmul hρp
  rw [hmul, hρp, hK, smul_eq_mul, convMulKernel]
  ring

/-- For $\varphi \in L^1(\mu) \cap L^2(\mu)$ and $\rho \in L^2(\mu) \cap L^\infty(\mu)$,
the operator $M_\rho \circ C_\varphi$ coincides on $L^2(G, \mu; \mathbb{C})$ with the
Hilbert–Schmidt integral operator of $L_{\varphi, \rho}(x, y) = \rho(x)\,\varphi(x y^{-1})$. -/
theorem mulConv_eq_hilbertSchmidtIntegralCLM {φ ρ : G → ℂ}
    (hφ1 : Integrable φ μ) (hφ2 : MemLp φ 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ) :
    Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ) =
      hilbertSchmidtIntegralCLM ((memLp_mulConvKernel hφ2 hρ2).toLp (mulConvKernel φ ρ)) := by
  ext1 u
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [comp_apply, ← adjoint_inner_left, Lp.adjoint_multiplicationOperator,
    inner_convolutionL_L2_right hφ1, inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (Lp.multiplicationOperator_ae (star (hρInf.toLp ρ)) v),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_star (hρInf.toLp ρ)),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hρInf.coeFn_toLp,
    (memLp_mulConvKernel hφ2 hρ2).coeFn_toLp] with p hmul hstar hρp hK
  dsimp only [Function.comp_apply] at hmul hstar hρp
  rw [hmul, hstar, Pi.star_apply, hρp, hK, smul_eq_mul, RCLike.star_def, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, mulConvKernel]
  ring

/-- **Equations (9.3.3.12)–(9.3.3.13)**: the commutator
$[M_\rho, C_\varphi] = M_\rho \circ C_\varphi - C_\varphi \circ M_\rho$ on $L^2(G, \mu; \mathbb{C})$
is a Hilbert–Schmidt integral operator whose unique $L^2(\mu \otimes \mu)$ integral kernel is
$K_{\varphi, \rho}(x, y) = (\rho(x) - \rho(y))\,\varphi(x y^{-1})$. -/
theorem commutator_eq_hilbertSchmidtIntegralCLM {φ ρ : G → ℂ}
    (hφ1 : Integrable φ μ) (hφ2 : MemLp φ 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ) :
    Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ) -
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ) ∘L
        Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) =
      hilbertSchmidtIntegralCLM ((memLp_commutatorKernel hφ2 hρ2).toLp (commutatorKernel φ ρ)) := by
  rw [mulConv_eq_hilbertSchmidtIntegralCLM hφ1 hφ2 hρ2 hρInf,
    convMul_eq_hilbertSchmidtIntegralCLM hφ1 hφ2 hρ2 hρInf, ← map_sub]
  congr 1
  rw [← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ (.of_forall fun p ↦ ?_)
  exact (commutatorKernel_eq_sub φ ρ p).symm

/-- The commutator $[M_\rho, C_\varphi]$ is Hilbert–Schmidt on $L^2(G, \mu; \mathbb{C})$. -/
theorem isHilbertSchmidt_commutator {φ ρ : G → ℂ}
    (hφ1 : Integrable φ μ) (hφ2 : MemLp φ 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ) :
    (Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ) -
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ) ∘L
        Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ)).IsHilbertSchmidt := by
  rw [commutator_eq_hilbertSchmidtIntegralCLM hφ1 hφ2 hρ2 hρInf]
  exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _

/-- The right-localized convolution operator $C_\varphi \circ M_\rho$ is Hilbert–Schmidt on
$L^2(G, \mu; \mathbb{C})$. -/
theorem isHilbertSchmidt_convMul {φ ρ : G → ℂ}
    (hφ1 : Integrable φ μ) (hφ2 : MemLp φ 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ) :
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ) ∘L
        Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ)).IsHilbertSchmidt := by
  rw [convMul_eq_hilbertSchmidtIntegralCLM hφ1 hφ2 hρ2 hρInf]
  exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _

/-- The left-localized convolution operator $M_\rho \circ C_\varphi$ is Hilbert–Schmidt on
$L^2(G, \mu; \mathbb{C})$. -/
theorem isHilbertSchmidt_mulConv {φ ρ : G → ℂ}
    (hφ1 : Integrable φ μ) (hφ2 : MemLp φ 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ) :
    (Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top
          (hφ1.toL1 φ)).IsHilbertSchmidt := by
  rw [mulConv_eq_hilbertSchmidtIntegralCLM hφ1 hφ2 hρ2 hρInf]
  exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _

end OperatorIdentification

/-! ### Nuclearity (trace-class) and exact diagonal trace via convolution factorization -/

section TraceClassAndDiagonalTrace

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]

/-- **Support absorption on the left**: if `χ : G → ℂ` satisfies
`χ x * (η(x y⁻¹) * ρ y) = η(x y⁻¹) * ρ y` a.e., then `M_χ ∘ C_η ∘ M_ρ = C_η ∘ M_ρ`. -/
theorem mul_comp_convMul_eq_of_ae_support {η ρ χ : G → ℂ}
    (hη1 : Integrable η μ) (hη2 : MemLp η 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ)
    (hχInf : MemLp χ ∞ μ)
    (hsupp : ∀ᵐ p : G × G ∂(μ.prod μ),
      χ p.1 * (η (p.1 * p.2⁻¹) * ρ p.2) = η (p.1 * p.2⁻¹) * ρ p.2) :
    Lp.multiplicationOperator (E := ℂ) (hχInf.toLp χ) ∘L
        (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hη1.toL1 η) ∘L
          Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ)) =
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hη1.toL1 η) ∘L
        Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) := by
  rw [convMul_eq_hilbertSchmidtIntegralCLM hη1 hη2 hρ2 hρInf]
  ext1 u
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [comp_apply, ← adjoint_inner_left, Lp.adjoint_multiplicationOperator,
    inner_hilbertSchmidtIntegralCLM_right, inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (Lp.multiplicationOperator_ae (star (hχInf.toLp χ)) v),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_star (hχInf.toLp χ)),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hχInf.coeFn_toLp,
    (memLp_convMulKernel hη2 hρ2).coeFn_toLp, hsupp] with p hmul hstar hχp hK hs
  dsimp only [Function.comp_apply] at hmul hstar hχp
  rw [hmul, hstar, Pi.star_apply, hχp, hK, smul_eq_mul, RCLike.star_def, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, convMulKernel]
  calc (χ p.1 * starRingEnd ℂ (v p.1)) * (η (p.1 * p.2⁻¹) * ρ p.2) * u p.2
      = starRingEnd ℂ (v p.1) * (χ p.1 * (η (p.1 * p.2⁻¹) * ρ p.2)) * u p.2 := by ring
    _ = starRingEnd ℂ (v p.1) * (η (p.1 * p.2⁻¹) * ρ p.2) * u p.2 := by rw [hs]

/-- **Support absorption on the right**: if `χ : G → ℂ` satisfies
`(ρ x * ψ(x y⁻¹)) * χ y = ρ x * ψ(x y⁻¹)` a.e., then `M_ρ ∘ C_ψ ∘ M_χ = M_ρ ∘ C_ψ`. -/
theorem mulConv_comp_mul_eq_of_ae_support {ψ ρ χ : G → ℂ}
    (hψ1 : Integrable ψ μ) (hψ2 : MemLp ψ 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ)
    (hχInf : MemLp χ ∞ μ)
    (hsupp : ∀ᵐ p : G × G ∂(μ.prod μ),
      (ρ p.1 * ψ (p.1 * p.2⁻¹)) * χ p.2 = ρ p.1 * ψ (p.1 * p.2⁻¹)) :
    (Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hψ1.toL1 ψ)) ∘L
        Lp.multiplicationOperator (E := ℂ) (hχInf.toLp χ) =
      Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hψ1.toL1 ψ) := by
  rw [mulConv_eq_hilbertSchmidtIntegralCLM hψ1 hψ2 hρ2 hρInf]
  ext1 u
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [comp_apply, inner_hilbertSchmidtIntegralCLM_right, inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (Lp.multiplicationOperator_ae (hχInf.toLp χ) u),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hχInf.coeFn_toLp,
    (memLp_mulConvKernel hψ2 hρ2).coeFn_toLp, hsupp] with p hmul hχp hK hs
  dsimp only [Function.comp_apply] at hmul hχp
  rw [hmul, hχp, hK, smul_eq_mul, mulConvKernel]
  calc starRingEnd ℂ (v p.1) * (ρ p.1 * ψ (p.1 * p.2⁻¹)) * (χ p.2 * u p.2)
      = starRingEnd ℂ (v p.1) * ((ρ p.1 * ψ (p.1 * p.2⁻¹)) * χ p.2) * u p.2 := by ring
    _ = starRingEnd ℂ (v p.1) * (ρ p.1 * ψ (p.1 * p.2⁻¹)) * u p.2 := by rw [hs]

/-- **Pairwise trace identity (right-localized)**:
`(C_ψ ∘ M_χ) ∘ (C_η ∘ M_ρ)` is trace-class on `L²(G, μ)` whenever `ψ, η ∈ L¹ ∩ L²` and
`χ, ρ ∈ L² ∩ L∞`, and if `χ(x) * (η(x y⁻¹) * ρ(y)) = η(x y⁻¹) * ρ(y)` a.e. then its canonical
operator trace equals `(∫ z, ψ z⁻¹ * η z ∂μ) * (∫ x, ρ x ∂μ)`. -/
theorem operatorTrace_convMul_comp_convMul {ψ η χ ρ : G → ℂ}
    (hψ1 : Integrable ψ μ) (hψ2 : MemLp ψ 2 μ)
    (hη1 : Integrable η μ) (hη2 : MemLp η 2 μ)
    (hχ2 : MemLp χ 2 μ) (hχInf : MemLp χ ∞ μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ)
    (hsupp : ∀ᵐ p : G × G ∂(μ.prod μ),
      χ p.1 * (η (p.1 * p.2⁻¹) * ρ p.2) = η (p.1 * p.2⁻¹) * ρ p.2) :
    let T₁ := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hψ1.toL1 ψ) ∘L
        Lp.multiplicationOperator (E := ℂ) (hχInf.toLp χ)
    let T₂ := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hη1.toL1 η) ∘L
        Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ)
    (T₁ ∘L T₂).nuclearENorm < ∞ ∧
      (T₁ ∘L T₂).operatorTrace = (∫ z, ψ z⁻¹ * η z ∂μ) * (∫ x, ρ x ∂μ) := by
  dsimp only
  have hT₁ := convMul_eq_hilbertSchmidtIntegralCLM hψ1 hψ2 hχ2 hχInf
  have hT₂ := convMul_eq_hilbertSchmidtIntegralCLM hη1 hη2 hρ2 hρInf
  refine ⟨(isHilbertSchmidt_convMul hψ1 hψ2 hχ2 hχInf).nuclearENorm_comp_lt_top
      (isHilbertSchmidt_convMul hη1 hη2 hρ2 hρInf), ?_⟩
  rw [hT₁, hT₂, PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM]
  have hswap_ae := (Measure.measurePreserving_swap (μ := μ)
    (ν := μ)).quasiMeasurePreserving.ae_eq_comp (memLp_convMulKernel hψ2 hχ2).coeFn_toLp
  have hcongr :
      (fun p : G × G ↦
        ((memLp_convMulKernel hψ2 hχ2).toLp (convMulKernel ψ χ)) p.swap *
        ((memLp_convMulKernel hη2 hρ2).toLp (convMulKernel η ρ)) p) =ᵐ[μ.prod μ]
      fun p : G × G ↦ (fun q : G × G ↦ (ψ q.1⁻¹ * η q.1) * ρ q.2) (shearRightEquiv p) := by
    filter_upwards [hswap_ae, (memLp_convMulKernel hη2 hρ2).coeFn_toLp, hsupp] with p hp1 hp2 hs
    dsimp only [Function.comp_apply] at hp1
    rw [hp1, hp2, convMulKernel, convMulKernel, shearRightEquiv_apply]
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    have hinv : (p.1 * p.2⁻¹)⁻¹ = p.2 * p.1⁻¹ := by group
    rw [hinv]
    calc (ψ (p.2 * p.1⁻¹) * χ p.1) * (η (p.1 * p.2⁻¹) * ρ p.2)
        = ψ (p.2 * p.1⁻¹) * (χ p.1 * (η (p.1 * p.2⁻¹) * ρ p.2)) := by ring
      _ = ψ (p.2 * p.1⁻¹) * (η (p.1 * p.2⁻¹) * ρ p.2) := by rw [hs]
      _ = (ψ (p.2 * p.1⁻¹) * η (p.1 * p.2⁻¹)) * ρ p.2 := by ring
  rw [integral_congr_ae hcongr,
    (measurePreserving_shearRightEquiv (G := G) (μ := μ)).integral_comp
      shearRightEquiv.measurableEmbedding (fun q : G × G ↦ (ψ q.1⁻¹ * η q.1) * ρ q.2)]
  exact integral_prod_mul (fun z : G ↦ ψ z⁻¹ * η z) ρ

/-- **Pairwise trace identity (left-localized)**:
`(M_ρ ∘ C_ψ) ∘ (M_χ ∘ C_η)` is trace-class on `L²(G, μ)` whenever `ψ, η ∈ L¹ ∩ L²` and
`ρ, χ ∈ L² ∩ L∞`, and if `(ρ x * ψ(x y⁻¹)) * χ y = ρ x * ψ(x y⁻¹)` a.e. then its canonical
operator trace equals `(∫ z, ψ z⁻¹ * η z ∂μ) * (∫ x, ρ x ∂μ)`. -/
theorem operatorTrace_mulConv_comp_mulConv {ψ η ρ χ : G → ℂ}
    (hψ1 : Integrable ψ μ) (hψ2 : MemLp ψ 2 μ)
    (hη1 : Integrable η μ) (hη2 : MemLp η 2 μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ)
    (hχ2 : MemLp χ 2 μ) (hχInf : MemLp χ ∞ μ)
    (hsupp : ∀ᵐ p : G × G ∂(μ.prod μ),
      (ρ p.1 * ψ (p.1 * p.2⁻¹)) * χ p.2 = ρ p.1 * ψ (p.1 * p.2⁻¹)) :
    let T₁ := Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hψ1.toL1 ψ)
    let T₂ := Lp.multiplicationOperator (E := ℂ) (hχInf.toLp χ) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hη1.toL1 η)
    (T₁ ∘L T₂).nuclearENorm < ∞ ∧
      (T₁ ∘L T₂).operatorTrace = (∫ z, ψ z⁻¹ * η z ∂μ) * (∫ x, ρ x ∂μ) := by
  dsimp only
  have hT₁ := mulConv_eq_hilbertSchmidtIntegralCLM hψ1 hψ2 hρ2 hρInf
  have hT₂ := mulConv_eq_hilbertSchmidtIntegralCLM hη1 hη2 hχ2 hχInf
  refine ⟨(isHilbertSchmidt_mulConv hψ1 hψ2 hρ2 hρInf).nuclearENorm_comp_lt_top
      (isHilbertSchmidt_mulConv hη1 hη2 hχ2 hχInf), ?_⟩
  rw [hT₁, hT₂, PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM]
  have hsupp_swap : ∀ᵐ p : G × G ∂(μ.prod μ),
      (ρ p.2 * ψ (p.2 * p.1⁻¹)) * χ p.1 = ρ p.2 * ψ (p.2 * p.1⁻¹) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hsupp
  have hswap_ae := (Measure.measurePreserving_swap (μ := μ)
    (ν := μ)).quasiMeasurePreserving.ae_eq_comp (memLp_mulConvKernel hψ2 hρ2).coeFn_toLp
  have hcongr :
      (fun p : G × G ↦
        ((memLp_mulConvKernel hψ2 hρ2).toLp (mulConvKernel ψ ρ)) p.swap *
        ((memLp_mulConvKernel hη2 hχ2).toLp (mulConvKernel η χ)) p) =ᵐ[μ.prod μ]
      fun p : G × G ↦ (fun q : G × G ↦ (ψ q.1⁻¹ * η q.1) * ρ q.2) (shearRightEquiv p) := by
    filter_upwards [hswap_ae, (memLp_mulConvKernel hη2 hχ2).coeFn_toLp, hsupp_swap] with
      p hp1 hp2 hs
    dsimp only [Function.comp_apply] at hp1
    rw [hp1, hp2, mulConvKernel, mulConvKernel, shearRightEquiv_apply]
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    have hinv : (p.1 * p.2⁻¹)⁻¹ = p.2 * p.1⁻¹ := by group
    rw [hinv]
    calc (ρ p.2 * ψ (p.2 * p.1⁻¹)) * (χ p.1 * η (p.1 * p.2⁻¹))
        = ((ρ p.2 * ψ (p.2 * p.1⁻¹)) * χ p.1) * η (p.1 * p.2⁻¹) := by ring
      _ = (ρ p.2 * ψ (p.2 * p.1⁻¹)) * η (p.1 * p.2⁻¹) := by rw [hs]
      _ = (ψ (p.2 * p.1⁻¹) * η (p.1 * p.2⁻¹)) * ρ p.2 := by ring
  rw [integral_congr_ae hcongr,
    (measurePreserving_shearRightEquiv (G := G) (μ := μ)).integral_comp
      shearRightEquiv.measurableEmbedding (fun q : G × G ↦ (ψ q.1⁻¹ * η q.1) * ρ q.2)]
  exact integral_prod_mul (fun z : G ↦ ψ z⁻¹ * η z) ρ

/-- **Pairwise trace identity (two-sided localization)**:
`(M_{ρ₁} ∘ C_ψ) ∘ (C_η ∘ M_{ρ₂})` is trace-class on `L²(G, μ)` with canonical trace
`(∫ z, ψ z⁻¹ * η z ∂μ) * (∫ x, ρ₁ x * ρ₂ x ∂μ)`. -/
theorem operatorTrace_mulConv_comp_convMul {ψ η ρ₁ ρ₂ : G → ℂ}
    (hψ1 : Integrable ψ μ) (hψ2 : MemLp ψ 2 μ)
    (hη1 : Integrable η μ) (hη2 : MemLp η 2 μ)
    (hρ₁2 : MemLp ρ₁ 2 μ) (hρ₁Inf : MemLp ρ₁ ∞ μ)
    (hρ₂2 : MemLp ρ₂ 2 μ) (hρ₂Inf : MemLp ρ₂ ∞ μ) :
    let T₁ := Lp.multiplicationOperator (E := ℂ) (hρ₁Inf.toLp ρ₁) ∘L
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hψ1.toL1 ψ)
    let T₂ := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hη1.toL1 η) ∘L
        Lp.multiplicationOperator (E := ℂ) (hρ₂Inf.toLp ρ₂)
    (T₁ ∘L T₂).nuclearENorm < ∞ ∧
      (T₁ ∘L T₂).operatorTrace =
        (∫ z, ψ z⁻¹ * η z ∂μ) * (∫ x, ρ₁ x * ρ₂ x ∂μ) := by
  dsimp only
  have hT₁ := mulConv_eq_hilbertSchmidtIntegralCLM hψ1 hψ2 hρ₁2 hρ₁Inf
  have hT₂ := convMul_eq_hilbertSchmidtIntegralCLM hη1 hη2 hρ₂2 hρ₂Inf
  refine ⟨(isHilbertSchmidt_mulConv hψ1 hψ2 hρ₁2 hρ₁Inf).nuclearENorm_comp_lt_top
      (isHilbertSchmidt_convMul hη1 hη2 hρ₂2 hρ₂Inf), ?_⟩
  rw [hT₁, hT₂, PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM]
  have hswap_ae := (Measure.measurePreserving_swap (μ := μ)
    (ν := μ)).quasiMeasurePreserving.ae_eq_comp (memLp_mulConvKernel hψ2 hρ₁2).coeFn_toLp
  have hcongr :
      (fun p : G × G ↦
        ((memLp_mulConvKernel hψ2 hρ₁2).toLp (mulConvKernel ψ ρ₁)) p.swap *
        ((memLp_convMulKernel hη2 hρ₂2).toLp (convMulKernel η ρ₂)) p) =ᵐ[μ.prod μ]
      fun p : G × G ↦
        (fun q : G × G ↦ (ψ q.1⁻¹ * η q.1) * (ρ₁ q.2 * ρ₂ q.2)) (shearRightEquiv p) := by
    filter_upwards [hswap_ae, (memLp_convMulKernel hη2 hρ₂2).coeFn_toLp] with p hp1 hp2
    dsimp only [Function.comp_apply] at hp1
    rw [hp1, hp2, mulConvKernel, convMulKernel, shearRightEquiv_apply]
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    have hinv : (p.1 * p.2⁻¹)⁻¹ = p.2 * p.1⁻¹ := by group
    rw [hinv]
    ring
  rw [integral_congr_ae hcongr,
    (measurePreserving_shearRightEquiv (G := G) (μ := μ)).integral_comp
      shearRightEquiv.measurableEmbedding (fun q : G × G ↦ (ψ q.1⁻¹ * η q.1) * (ρ₁ q.2 * ρ₂ q.2))]
  exact integral_prod_mul (fun z : G ↦ ψ z⁻¹ * η z) (fun x : G ↦ ρ₁ x * ρ₂ x)

private theorem finset_sum_comp_clm {ι 𝕜 E F H : Type*} [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace H] [AddCommMonoid H] [Module 𝕜 H] [ContinuousAdd H]
    (s : Finset ι) (f : ι → F →L[𝕜] H) (g : E →L[𝕜] F) :
    (∑ i ∈ s, f i) ∘L g = ∑ i ∈ s, (f i ∘L g) := by
  ext x; simp

private theorem clm_comp_finset_sum {ι 𝕜 E F H : Type*} [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F] [ContinuousAdd F]
    [TopologicalSpace H] [AddCommMonoid H] [Module 𝕜 H] [ContinuousAdd H]
    (s : Finset ι) (f : F →L[𝕜] H) (g : ι → E →L[𝕜] F) :
    f ∘L (∑ i ∈ s, g i) = ∑ i ∈ s, (f ∘L g i) := by
  ext x; simp [map_sum]

private theorem coeFn_finset_sum_Lp {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι) (f : ι → Lp E p ν) :
    (∑ i ∈ s, f i : Lp E p ν) =ᵐ[ν] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p ν] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

/-- **Main nuclearity and trace theorem for Sections (9.3.3.11)–(9.3.3.15)**:
Suppose `φ ∈ L¹(μ)` admits a finite `L¹ ∩ L²` compactly supported convolution factorization
`φ = ∑ i ∈ s, ψ i ⋆ η i`, and `ρ ∈ L²(μ) ∩ L∞(μ)` has compact support. Then:
1. `C_φ ∘ M_ρ`, `M_ρ ∘ C_φ`, and `[M_ρ, C_φ] = M_ρ ∘ C_φ - C_φ ∘ M_ρ` are all trace-class
   (nuclear) on `L²(G, μ; ℂ)`.
2. `tr(C_φ ∘ M_ρ) = tr(M_ρ ∘ C_φ) = (∑ i ∈ s, ∫ z, ψ i z⁻¹ * η i z ∂μ) * ∫ x, ρ x ∂μ`.
3. `tr([M_ρ, C_φ]) = 0`. -/
theorem traceClass_and_operatorTrace_convMul_mulConv_commutator {ι : Type*} (s : Finset ι)
    {φ ρ : G → ℂ} {ψ η : ι → G → ℂ}
    (hφ1 : Integrable φ μ)
    (hψ1 : ∀ i ∈ s, Integrable (ψ i) μ) (hψ2 : ∀ i ∈ s, MemLp (ψ i) 2 μ)
    (hψ_supp : ∀ i ∈ s, HasCompactSupport (ψ i))
    (hη1 : ∀ i ∈ s, Integrable (η i) μ) (hη2 : ∀ i ∈ s, MemLp (η i) 2 μ)
    (hη_supp : ∀ i ∈ s, HasCompactSupport (η i))
    (hfac : hφ1.toL1 φ = ∑ i ∈ s.attach,
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top
        ((hψ1 i.1 i.2).toL1 (ψ i.1)) ((hη1 i.1 i.2).toL1 (η i.1)))
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ) (hρ_supp : HasCompactSupport ρ) :
    let Cφ := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ)
    let Mρ := Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ)
    (Cφ ∘L Mρ).nuclearENorm < ∞ ∧
      (Mρ ∘L Cφ).nuclearENorm < ∞ ∧
      (Mρ ∘L Cφ - Cφ ∘L Mρ).nuclearENorm < ∞ ∧
      (Cφ ∘L Mρ).operatorTrace =
        (∑ i ∈ s, ∫ z, ψ i z⁻¹ * η i z ∂μ) * (∫ x, ρ x ∂μ) ∧
      (Mρ ∘L Cφ).operatorTrace =
        (∑ i ∈ s, ∫ z, ψ i z⁻¹ * η i z ∂μ) * (∫ x, ρ x ∂μ) ∧
      (Mρ ∘L Cφ - Cφ ∘L Mρ).operatorTrace = 0 := by
  classical
  let Cφ := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ)
  let Mρ := Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ)
  let K : Set G :=
    ⋃ i ∈ s, ((tsupport (η i) * tsupport ρ) ∪ ((tsupport (ψ i))⁻¹ * tsupport ρ))
  have hK_compact : IsCompact K :=
    s.isCompact_biUnion fun i hi ↦
      ((hη_supp i hi).mul hρ_supp).union ((hψ_supp i hi).inv.mul hρ_supp)
  have hK_meas : NullMeasurableSet K μ := hK_compact.measurableSet.nullMeasurableSet
  have hK_fin : μ K < ∞ := hK_compact.measure_lt_top
  let χ : G → ℂ := K.indicator (fun _ ↦ (1 : ℂ))
  have hχ2 : MemLp χ 2 μ := memLp_indicator_const 2 hK_meas (1 : ℂ) (Or.inr hK_fin.ne)
  have hχInf : MemLp χ ∞ μ := memLp_indicator_const ∞ hK_meas (1 : ℂ) (Or.inr hK_fin.ne)
  let Mχ := Lp.multiplicationOperator (E := ℂ) (hχInf.toLp χ)
  let Cψ (i : {x // x ∈ s}) :=
    Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top ((hψ1 i.1 i.2).toL1 (ψ i.1))
  let Cη (i : {x // x ∈ s}) :=
    Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top ((hη1 i.1 i.2).toL1 (η i.1))
  have hCφ_sum : Cφ = ∑ i ∈ s.attach, (Cψ i ∘L Cη i) := by
    dsimp only [Cφ, Cψ, Cη]
    rw [hfac, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext1 u
    exact Lp.convolutionL_assoc _ _ u
  have hsupp_right (i : {x // x ∈ s}) : ∀ᵐ p : G × G ∂(μ.prod μ),
      χ p.1 * (η i.1 (p.1 * p.2⁻¹) * ρ p.2) = η i.1 (p.1 * p.2⁻¹) * ρ p.2 :=
    .of_forall fun p ↦ by
      by_cases h0 : η i.1 (p.1 * p.2⁻¹) * ρ p.2 = 0
      · simp [h0]
      · have hη_ne : η i.1 (p.1 * p.2⁻¹) ≠ 0 := left_ne_zero_of_mul h0
        have hρ_ne : ρ p.2 ≠ 0 := right_ne_zero_of_mul h0
        have hp1_mem : p.1 ∈ K := by
          refine Set.mem_biUnion i.2 (Or.inl ?_)
          exact ⟨p.1 * p.2⁻¹, subset_tsupport _ hη_ne, p.2, subset_tsupport _ hρ_ne, by group⟩
        simp [χ, Set.indicator_of_mem hp1_mem]
  have hsupp_left (i : {x // x ∈ s}) : ∀ᵐ p : G × G ∂(μ.prod μ),
      (ρ p.1 * ψ i.1 (p.1 * p.2⁻¹)) * χ p.2 = ρ p.1 * ψ i.1 (p.1 * p.2⁻¹) :=
    .of_forall fun p ↦ by
      by_cases h0 : ρ p.1 * ψ i.1 (p.1 * p.2⁻¹) = 0
      · simp [h0]
      · have hρ_ne : ρ p.1 ≠ 0 := left_ne_zero_of_mul h0
        have hψ_ne : ψ i.1 (p.1 * p.2⁻¹) ≠ 0 := right_ne_zero_of_mul h0
        have hp2_mem : p.2 ∈ K := by
          refine Set.mem_biUnion i.2 (Or.inr ?_)
          refine ⟨(p.1 * p.2⁻¹)⁻¹, Set.mem_inv.2 (by simpa using subset_tsupport _ hψ_ne),
            p.1, subset_tsupport _ hρ_ne, ?_⟩
          group
        simp [χ, Set.indicator_of_mem hp2_mem]
  let Rterm (i : {x // x ∈ s}) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (Cψ i ∘L Mχ) ∘L (Cη i ∘L Mρ)
  let Lterm (i : {x // x ∈ s}) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (Mρ ∘L Cψ i) ∘L (Mχ ∘L Cη i)
  have hCφMρ_eq : Cφ ∘L Mρ = ∑ i ∈ s.attach, Rterm i := by
    rw [hCφ_sum, finset_sum_comp_clm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Rterm, Cψ, Cη, Mχ, Mρ]
    rw [comp_assoc, comp_assoc,
      mul_comp_convMul_eq_of_ae_support (hη1 i.1 i.2) (hη2 i.1 i.2) hρ2 hρInf hχInf (hsupp_right i)]
  have hMρCφ_eq : Mρ ∘L Cφ = ∑ i ∈ s.attach, Lterm i := by
    rw [hCφ_sum, clm_comp_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Lterm, Cψ, Cη, Mχ, Mρ]
    rw [← comp_assoc, ← comp_assoc,
      mulConv_comp_mul_eq_of_ae_support (hψ1 i.1 i.2) (hψ2 i.1 i.2) hρ2 hρInf hχInf (hsupp_left i),
      comp_assoc]
  have hR_info (i : {x // x ∈ s}) :
      (Rterm i).nuclearENorm < ∞ ∧
        (Rterm i).operatorTrace = (∫ z, ψ i.1 z⁻¹ * η i.1 z ∂μ) * (∫ x, ρ x ∂μ) :=
    operatorTrace_convMul_comp_convMul (hψ1 i.1 i.2) (hψ2 i.1 i.2) (hη1 i.1 i.2) (hη2 i.1 i.2)
      hχ2 hχInf hρ2 hρInf (hsupp_right i)
  have hL_info (i : {x // x ∈ s}) :
      (Lterm i).nuclearENorm < ∞ ∧
        (Lterm i).operatorTrace = (∫ z, ψ i.1 z⁻¹ * η i.1 z ∂μ) * (∫ x, ρ x ∂μ) :=
    operatorTrace_mulConv_comp_mulConv (hψ1 i.1 i.2) (hψ2 i.1 i.2) (hη1 i.1 i.2) (hη2 i.1 i.2)
      hρ2 hρInf hχ2 hχInf (hsupp_left i)
  have hR_nuc : (Cφ ∘L Mρ).nuclearENorm < ∞ := by
    rw [hCφMρ_eq]
    exact (nuclearENorm_sum_le s.attach Rterm).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ ↦ (hR_info i).1)
  have hL_nuc : (Mρ ∘L Cφ).nuclearENorm < ∞ := by
    rw [hMρCφ_eq]
    exact (nuclearENorm_sum_le s.attach Lterm).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ ↦ (hL_info i).1)
  have hComm_nuc : (Mρ ∘L Cφ - Cφ ∘L Mρ).nuclearENorm < ∞ := by
    rw [sub_eq_add_neg]
    exact (nuclearENorm_add_le _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨hL_nuc, by rw [nuclearENorm_neg]; exact hR_nuc⟩)
  have hmem_tc {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm < ∞) :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hR_tr : (Cφ ∘L Mρ).operatorTrace =
      (∑ i ∈ s, ∫ z, ψ i z⁻¹ * η i z ∂μ) * (∫ x, ρ x ∂μ) := by
    rw [hCφMρ_eq, operatorTrace_finset_sum fun i _ ↦
      hasSummableDiagonalTrace_of_mem_traceClass (hmem_tc (hR_info i).1) _]
    simp_rw [fun i ↦ (hR_info i).2, ← Finset.sum_mul]
    congr 1
    exact Finset.sum_attach s (fun i ↦ ∫ z, ψ i z⁻¹ * η i z ∂μ)
  have hL_tr : (Mρ ∘L Cφ).operatorTrace =
      (∑ i ∈ s, ∫ z, ψ i z⁻¹ * η i z ∂μ) * (∫ x, ρ x ∂μ) := by
    rw [hMρCφ_eq, operatorTrace_finset_sum fun i _ ↦
      hasSummableDiagonalTrace_of_mem_traceClass (hmem_tc (hL_info i).1) _]
    simp_rw [fun i ↦ (hL_info i).2, ← Finset.sum_mul]
    congr 1
    exact Finset.sum_attach s (fun i ↦ ∫ z, ψ i z⁻¹ * η i z ∂μ)
  have hComm_tr : (Mρ ∘L Cφ - Cφ ∘L Mρ).operatorTrace = 0 := by
    rw [operatorTrace_sub
        (hasSummableDiagonalTrace_of_mem_traceClass (hmem_tc hL_nuc) _)
        (hasSummableDiagonalTrace_of_mem_traceClass (hmem_tc hR_nuc) _),
      hL_tr, hR_tr, sub_self]
  exact ⟨hR_nuc, hL_nuc, hComm_nuc, hR_tr, hL_tr, hComm_tr⟩

/-- **Pointwise convolution evaluation at `1`**: on an abelian group with Haar measure,
`∫ z, ψ z⁻¹ * η z ∂μ = ∫ z, ψ z * η (z⁻¹ * 1) ∂μ`. -/
theorem integral_inv_mul_eq_convolution_one {ψ η : G → ℂ} :
    (∫ z, ψ z⁻¹ * η z ∂μ) = ∫ z, ψ z * η (z⁻¹ * 1) ∂μ := by
  have hmp : MeasurePreserving Inv.inv μ μ := Measure.measurePreserving_inv μ
  simpa using hmp.integral_comp (MeasurableEquiv.inv G).measurableEmbedding (fun z ↦ ψ z * η z⁻¹)

/-- **Continuity specialization of `traceClass_and_operatorTrace_convMul_mulConv_commutator`**:
when `φ, ψ i, η i` are continuous compactly supported functions satisfying
`φ x = ∑ i ∈ s, ∫ y, ψ i y * η i (y⁻¹ * x) ∂μ` for all `x : G`, and `ρ ∈ L²(μ) ∩ L∞(μ)` has
compact support, then:
- `C_φ ∘ M_ρ`, `M_ρ ∘ C_φ`, and `[M_ρ, C_φ]` are all trace-class on `L²(G, μ; ℂ)`,
- `tr(C_φ ∘ M_ρ) = tr(M_ρ ∘ C_φ) = ∫ x, φ 1 * ρ x ∂μ`, and
- `tr([M_ρ, C_φ]) = 0`. -/
theorem traceClass_and_operatorTrace_of_continuous_factorization {ι : Type*} (s : Finset ι)
    {φ ρ : G → ℂ} {ψ η : ι → G → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hψ_cont : ∀ i ∈ s, Continuous (ψ i)) (hψ_supp : ∀ i ∈ s, HasCompactSupport (ψ i))
    (hη_cont : ∀ i ∈ s, Continuous (η i)) (hη_supp : ∀ i ∈ s, HasCompactSupport (η i))
    (hfac_pt : ∀ x : G, φ x = ∑ i ∈ s, ∫ y, ψ i y * η i (y⁻¹ * x) ∂μ)
    (hρ2 : MemLp ρ 2 μ) (hρInf : MemLp ρ ∞ μ) (hρ_supp : HasCompactSupport ρ) :
    let hφ1 := hφ_cont.integrable_of_hasCompactSupport (μ := μ) hφ_supp
    let Cφ := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 2 ENNReal.ofNat_ne_top (hφ1.toL1 φ)
    let Mρ := Lp.multiplicationOperator (E := ℂ) (hρInf.toLp ρ)
    (Cφ ∘L Mρ).nuclearENorm < ∞ ∧
      (Mρ ∘L Cφ).nuclearENorm < ∞ ∧
      (Mρ ∘L Cφ - Cφ ∘L Mρ).nuclearENorm < ∞ ∧
      (Cφ ∘L Mρ).operatorTrace = ∫ x, φ 1 * ρ x ∂μ ∧
      (Mρ ∘L Cφ).operatorTrace = ∫ x, φ 1 * ρ x ∂μ ∧
      (Mρ ∘L Cφ - Cφ ∘L Mρ).operatorTrace = 0 := by
  have hφ1 : Integrable φ μ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hψ1 : ∀ i ∈ s, Integrable (ψ i) μ := fun i hi ↦
    (hψ_cont i hi).integrable_of_hasCompactSupport (hψ_supp i hi)
  have hη1 : ∀ i ∈ s, Integrable (η i) μ := fun i hi ↦
    (hη_cont i hi).integrable_of_hasCompactSupport (hη_supp i hi)
  have hψ2 : ∀ i ∈ s, MemLp (ψ i) 2 μ := fun i hi ↦
    (hψ_cont i hi).memLp_of_hasCompactSupport (hψ_supp i hi)
  have hη2 : ∀ i ∈ s, MemLp (η i) 2 μ := fun i hi ↦
    (hη_cont i hi).memLp_of_hasCompactSupport (hη_supp i hi)
  have hfac_L1 : hφ1.toL1 φ = ∑ i ∈ s.attach,
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top
        ((hψ1 i.1 i.2).toL1 (ψ i.1)) ((hη1 i.1 i.2).toL1 (η i.1)) := by
    refine Lp.ext ?_
    have hsum_ae :
        (∑ i ∈ s.attach,
          Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top
            ((hψ1 i.1 i.2).toL1 (ψ i.1)) ((hη1 i.1 i.2).toL1 (η i.1))) =ᵐ[μ]
          fun x ↦ ∑ i ∈ s.attach, ∫ y, ψ i.1 y * η i.1 (y⁻¹ * x) ∂μ := by
      have h1 := coeFn_finset_sum_Lp s.attach fun i : {x // x ∈ s} ↦
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top
          ((hψ1 i.1 i.2).toL1 (ψ i.1)) ((hη1 i.1 i.2).toL1 (η i.1))
      have h2 : ∀ i ∈ s.attach,
          Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top
            ((hψ1 i.1 i.2).toL1 (ψ i.1)) ((hη1 i.1 i.2).toL1 (η i.1)) =ᵐ[μ]
            fun x ↦ ∫ y, ψ i.1 y * η i.1 (y⁻¹ * x) ∂μ := fun i _ ↦ by
        simpa [smul_eq_mul] using Lp.convolutionL_toL1_ae_eq (μ := μ)
          (hψ_cont i.1 i.2) (hψ_supp i.1 i.2) (hη_cont i.1 i.2) (hη_supp i.1 i.2)
      filter_upwards [h1, (ae_ball_iff (Finset.countable_toSet s.attach)).2 h2] with x hx hix
      rw [hx]
      exact Finset.sum_congr rfl fun i hi ↦ hix i hi
    filter_upwards [hφ1.coeFn_toL1, hsum_ae] with x hφx hsx
    rw [hφx, hsx, hfac_pt x]
    exact (Finset.sum_attach s fun i ↦ ∫ y, ψ i y * η i (y⁻¹ * x) ∂μ).symm
  have hmain := traceClass_and_operatorTrace_convMul_mulConv_commutator s hφ1 hψ1 hψ2 hψ_supp
    hη1 hη2 hη_supp hfac_L1 hρ2 hρInf hρ_supp
  have hφ1_val : (∑ i ∈ s, ∫ z, ψ i z⁻¹ * η i z ∂μ) = φ 1 := by
    rw [hfac_pt 1]
    exact Finset.sum_congr rfl fun i _ ↦ integral_inv_mul_eq_convolution_one (μ := μ)
  rcases hmain with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [hφ1_val, ← integral_const_mul] at h4 h5
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end TraceClassAndDiagonalTrace

end MeasureTheory
