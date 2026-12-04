/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_3_3P1.HaarWitness
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_3_3P1.RegularRepConvolution
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Truncated Regular Representation Kernels, Commutators, and Exact Trace Formulas

For a topological group $G$ and bounded compactly supported functions
$\varphi, \rho : G \to \mathbb{C}$,
this module defines the left-truncated, right-truncated, and commutator integral kernels
$K^L_{\varphi, \rho}(x, y) = \rho(x)\varphi(xy^{-1})$,
$K^R_{\varphi, \rho}(x, y) = \varphi(xy^{-1})\rho(y)$, and
$K_{\varphi, \rho}(x, y) = \varphi(xy^{-1})(\rho(x) - \rho(y))$ on $G \times G$, establishes
their compact support inclusions on arbitrary Hausdorff topological groups and their
$L^p(\mu \otimes \mu)$-integrability on second-countable topological groups with a right-invariant
measure, and develops the Hilbert–Schmidt norm identities, trace-class factorizations, and
weight-independent exact trace formulas for truncated regular representation operators on the
Hardy–Sobolev Hilbert spaces $W_{[-\alpha, \alpha]}^{s,2}(G)$ of an $\mathbb{R}_{>0}$-modulated
locally compact abelian group $(G, |\cdot|_G, \tau)$.

## Main definitions (in `PaperLib.MeasureTheory` and `PaperLib.MeasureTheory.ModulatedGroup`)

- `leftTruncKernel`, `rightTruncKernel`, `truncCommutatorKernel`: left-truncated, right-truncated,
  and commutator integral kernels on $G \times G$ for any group $G$.
- `ModulatedGroup.weightedKernel`: the Hardy–Sobolev weighted kernel
  $K^{(\alpha, s)}(x, y) = \sqrt{w_{\alpha, s}(x) / w_{\alpha, s}(y)}\,K(x, y)$.

## Main results

- `tsupport_leftTruncKernel_subset`, `tsupport_rightTruncKernel_subset`,
  `tsupport_commutatorKernel_subset`, `hasCompactSupport_leftTruncKernel`,
  `hasCompactSupport_rightTruncKernel`, `hasCompactSupport_commutatorKernel`: compact support
  inclusions for the truncated and commutator kernels on any Hausdorff topological group $G$.
- `separableSpace_L2_of_secondCountable`, `memLp_leftTruncKernel`, `memLp_rightTruncKernel`,
  `memLp_commutatorKernel`: separability of $L^2(\mu)$ and $L^p(\mu \otimes \mu)$-integrability
  for every $p \in [0, \infty]$ on second-countable topological groups with right-invariant
  measure.
- `ModulatedGroup.tsupport_commutatorKernel_subset_of_isCutoff`,
  `ModulatedGroup.exists_null_singularLocus_commutatorKernel`: cutoff support inclusion and
  $(\mu \otimes \mu)$-nullity of the jump-discontinuity locus for $(\Lambda, \varepsilon)$-cutoffs.
- `ModulatedGroup.hardySobolevToL2_conj_truncationOp_comp_regularRepOp`,
  `ModulatedGroup.hardySobolevToL2_conj_regularRepOp_comp_truncationOp`,
  `ModulatedGroup.hardySobolevToL2_conj_commutator`,
  `ModulatedGroup.isHilbertSchmidt_truncationOp_comp_regularRepOp`,
  `ModulatedGroup.isHilbertSchmidt_regularRepOp_comp_truncationOp`,
  `ModulatedGroup.isHilbertSchmidt_commutator`,
  `ModulatedGroup.hilbertSchmidtNorm_commutator`,
  `ModulatedGroup.hilbertSchmidtNorm_truncationOp_comp_regularRepOp_zero_zero`:
  Hilbert–Schmidt identification and exact norm formulas on $W_{[-\alpha, \alpha]}^{s,2}(G)$.
- `ModulatedGroup.truncationOp_comp_regularRepOp_groupConv_mem_traceClass`,
  `ModulatedGroup.regularRepOp_groupConv_comp_truncationOp_mem_traceClass`,
  `ModulatedGroup.operatorTrace_truncationOp_comp_regularRepOp_groupConv`,
  `ModulatedGroup.operatorTrace_regularRepOp_groupConv_comp_truncationOp`,
  `ModulatedGroup.operatorTrace_commutator_groupConv`,
  `ModulatedGroup.operatorTrace_twoSided_truncationOp_regularRepOp_groupConv`,
  `ModulatedGroup.operatorTrace_sharpCutoff_comp_regularRepOp_groupConv`:
  trace-class factorizations and weight-independent exact trace formulas on
  $W_{[-\alpha, \alpha]}^{s,2}(G)$.
- `operatorTrace_sharpCutoff_nnrealUnits`,
  `exists_smoothCutoff_operatorTrace_ne_zero_nnrealUnits`,
  `regularRepOp_nnrealUnitsBump_not_isHilbertSchmidt_and_not_mem_traceClass`:
  explicit $2 \log \Lambda$ trace formula for sharp cutoffs, existence of smooth cutoffs with
  nonzero trace, and non-Hilbert–Schmidt / non-trace-class behavior of untruncated convolution
  operators on $\mathbb{R}_{>0}$.

## References

- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  **120**, AMS, Providence, RI, 2005, doi:10.1090/surv/120.
- I. Gohberg and M. G. Kreĭn, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs **18**, AMS, 1969,
  doi:10.1090/mmono/018.
- A. Connes, *Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*,
  Selecta Math. (N.S.) **5** (1999), 29–106, doi:10.1007/s000290050042.
- R. Meyer, *On a representation of the idele class group related to primes and zeros of
  $L$-functions*, Duke Math. J. **127** (2005), 519–595, doi:10.1215/s0012-7094-04-12734-4.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ComplexInnerProductSpace InnerProduct

namespace PaperLib

namespace MeasureTheory

open _root_.MeasureTheory

/-! ### Unweighted integral kernels and compact support inclusions -/

section Kernels

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left-truncated convolution kernel `K^L_{φ, ρ}(x, y) = ρ(x) * φ(x * y⁻¹)`. -/
@[expose] def leftTruncKernel (φ ρ : G → ℂ) (p : G × G) : ℂ :=
  ρ p.1 * φ (p.1 * p.2⁻¹)

/-- Right-truncated convolution kernel `K^R_{φ, ρ}(x, y) = φ(x * y⁻¹) * ρ(y)`. -/
@[expose] def rightTruncKernel (φ ρ : G → ℂ) (p : G × G) : ℂ :=
  φ (p.1 * p.2⁻¹) * ρ p.2

/-- Commutator integral kernel `K_{φ, ρ}(x, y) = φ(x * y⁻¹) * (ρ(x) - ρ(y))`. -/
@[expose] def truncCommutatorKernel (φ ρ : G → ℂ) (p : G × G) : ℂ :=
  φ (p.1 * p.2⁻¹) * (ρ p.1 - ρ p.2)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem leftTruncKernel_def (φ ρ : G → ℂ) (p : G × G) :
    leftTruncKernel φ ρ p = ρ p.1 * φ (p.1 * p.2⁻¹) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem rightTruncKernel_def (φ ρ : G → ℂ) (p : G × G) :
    rightTruncKernel φ ρ p = φ (p.1 * p.2⁻¹) * ρ p.2 := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem truncCommutatorKernel_def (φ ρ : G → ℂ) (p : G × G) :
    truncCommutatorKernel φ ρ p = φ (p.1 * p.2⁻¹) * (ρ p.1 - ρ p.2) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Algebraic decomposition `K_{φ, ρ} = K^L_{φ, ρ} - K^R_{φ, ρ}`. -/
theorem truncCommutatorKernel_eq_sub (φ ρ : G → ℂ) (p : G × G) :
    truncCommutatorKernel φ ρ p = leftTruncKernel φ ρ p - rightTruncKernel φ ρ p := by
  simp only [truncCommutatorKernel, leftTruncKernel, rightTruncKernel]
  ring

/-- The topological support of `leftTruncKernel φ ρ` is contained in
`(tsupport ρ) × ((tsupport φ)⁻¹ * tsupport ρ)`. -/
theorem tsupport_leftTruncKernel_subset [T2Space G] {φ ρ : G → ℂ}
    (hφ : HasCompactSupport φ) (hρ : HasCompactSupport ρ) :
    tsupport (leftTruncKernel φ ρ) ⊆
      tsupport ρ ×ˢ ((fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ ×ˢ tsupport ρ)) := by
  have hcomp : IsCompact
      (tsupport ρ ×ˢ ((fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ ×ˢ tsupport ρ))) :=
    hρ.prod ((hφ.prod hρ).image (continuous_fst.inv.mul continuous_snd))
  refine closure_minimal (fun p hp ↦ ?_) hcomp.isClosed
  have hne : ρ p.1 * φ (p.1 * p.2⁻¹) ≠ 0 := hp
  have h1 : p.1 ∈ tsupport ρ := subset_closure (left_ne_zero_of_mul hne)
  have h2 : p.1 * p.2⁻¹ ∈ tsupport φ := subset_closure (right_ne_zero_of_mul hne)
  refine ⟨h1, (p.1 * p.2⁻¹, p.1), ⟨h2, h1⟩, ?_⟩
  group

/-- The topological support of `rightTruncKernel φ ρ` is contained in
`((tsupport φ) * tsupport ρ) × (tsupport ρ)`. -/
theorem tsupport_rightTruncKernel_subset [T2Space G] {φ ρ : G → ℂ}
    (hφ : HasCompactSupport φ) (hρ : HasCompactSupport ρ) :
    tsupport (rightTruncKernel φ ρ) ⊆
      ((fun p : G × G ↦ p.1 * p.2) '' (tsupport φ ×ˢ tsupport ρ)) ×ˢ tsupport ρ := by
  have hcomp : IsCompact
      (((fun p : G × G ↦ p.1 * p.2) '' (tsupport φ ×ˢ tsupport ρ)) ×ˢ tsupport ρ) :=
    ((hφ.prod hρ).image (continuous_fst.mul continuous_snd)).prod hρ
  refine closure_minimal (fun p hp ↦ ?_) hcomp.isClosed
  have hne : φ (p.1 * p.2⁻¹) * ρ p.2 ≠ 0 := hp
  have h1 : p.1 * p.2⁻¹ ∈ tsupport φ := subset_closure (left_ne_zero_of_mul hne)
  have h2 : p.2 ∈ tsupport ρ := subset_closure (right_ne_zero_of_mul hne)
  refine ⟨⟨(p.1 * p.2⁻¹, p.2), ⟨h1, h2⟩, ?_⟩, h2⟩
  group

/-- The topological support of the commutator kernel `K_{φ, ρ}` is contained in the compact union
`(A × B⁻¹·A) ∪ (B·A × A)` where `A = tsupport ρ` and `B = tsupport φ`. -/
theorem tsupport_commutatorKernel_subset [T2Space G] {φ ρ : G → ℂ}
    (hφ : HasCompactSupport φ) (hρ : HasCompactSupport ρ) :
    tsupport (truncCommutatorKernel φ ρ) ⊆
      (tsupport ρ ×ˢ ((fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ ×ˢ tsupport ρ))) ∪
      (((fun p : G × G ↦ p.1 * p.2) '' (tsupport φ ×ˢ tsupport ρ)) ×ˢ tsupport ρ) := by
  have hcomp1 : IsCompact
      (tsupport ρ ×ˢ ((fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ ×ˢ tsupport ρ))) :=
    hρ.prod ((hφ.prod hρ).image (continuous_fst.inv.mul continuous_snd))
  have hcomp2 : IsCompact
      (((fun p : G × G ↦ p.1 * p.2) '' (tsupport φ ×ˢ tsupport ρ)) ×ˢ tsupport ρ) :=
    ((hφ.prod hρ).image (continuous_fst.mul continuous_snd)).prod hρ
  refine closure_minimal (fun p hp ↦ ?_) (hcomp1.union hcomp2).isClosed
  have hne : leftTruncKernel φ ρ p - rightTruncKernel φ ρ p ≠ 0 := by
    rwa [← truncCommutatorKernel_eq_sub]
  by_cases hL : leftTruncKernel φ ρ p ≠ 0
  · exact Or.inl (tsupport_leftTruncKernel_subset hφ hρ (subset_closure hL))
  · push Not at hL
    have hR : rightTruncKernel φ ρ p ≠ 0 := fun hR0 ↦ hne (by simp [hL, hR0])
    exact Or.inr (tsupport_rightTruncKernel_subset hφ hρ (subset_closure hR))

/-- Compact support of `leftTruncKernel φ ρ`. -/
theorem hasCompactSupport_leftTruncKernel [T2Space G] {φ ρ : G → ℂ}
    (hφ : HasCompactSupport φ) (hρ : HasCompactSupport ρ) :
    HasCompactSupport (leftTruncKernel φ ρ) :=
  (hρ.prod ((hφ.prod hρ).image (continuous_fst.inv.mul continuous_snd))).of_isClosed_subset
    isClosed_closure (tsupport_leftTruncKernel_subset hφ hρ)

/-- Compact support of `rightTruncKernel φ ρ`. -/
theorem hasCompactSupport_rightTruncKernel [T2Space G] {φ ρ : G → ℂ}
    (hφ : HasCompactSupport φ) (hρ : HasCompactSupport ρ) :
    HasCompactSupport (rightTruncKernel φ ρ) :=
  (((hφ.prod hρ).image (continuous_fst.mul continuous_snd)).prod hρ).of_isClosed_subset
    isClosed_closure (tsupport_rightTruncKernel_subset hφ hρ)

/-- Compact support of the commutator kernel `K_{φ, ρ}`. -/
theorem hasCompactSupport_commutatorKernel [T2Space G] {φ ρ : G → ℂ}
    (hφ : HasCompactSupport φ) (hρ : HasCompactSupport ρ) :
    HasCompactSupport (truncCommutatorKernel φ ρ) :=
  ((hρ.prod ((hφ.prod hρ).image (continuous_fst.inv.mul continuous_snd))).union
    (((hφ.prod hρ).image (continuous_fst.mul continuous_snd)).prod hρ)).of_isClosed_subset
    isClosed_closure (tsupport_commutatorKernel_subset hφ hρ)

end Kernels

/-! ### General $L^p$-integrability and separability on locally compact second-countable spaces -/

section GeneralLp

/-- `L²(X, μ; ℂ)` is separable for any locally finite Borel measure on a second-countable
topological space `X`. -/
theorem separableSpace_L2_of_secondCountable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 2 μ) := inferInstance
  infer_instance

/-- Any bounded a.e. strongly measurable compactly supported function on a locally compact
Hausdorff space belongs to `MemLp _ p ν` for any locally finite Borel measure `ν` and every
exponent `p : ℝ≥0∞`. -/
private theorem memLp_of_bounded_hasCompactSupport {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsLocallyFiniteMeasure ν] {K : X → ℂ}
    (hK_meas : AEStronglyMeasurable K ν) {C : ℝ} (hC : ∀ x, ‖K x‖ ≤ C)
    (hK_supp : HasCompactSupport K) (p : ℝ≥0∞) :
    MemLp K p ν := by
  have hfin : ν (tsupport K) ≠ ⊤ := hK_supp.measure_lt_top.ne
  have hmem_ind : MemLp ((tsupport K).indicator fun _ ↦ max C 0) p ν :=
    memLp_indicator_const p hK_supp.isClosed.measurableSet.nullMeasurableSet _ (Or.inr hfin)
  refine hmem_ind.mono' hK_meas (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport K
  · rw [Set.indicator_of_mem hx]
    exact (hC x).trans (le_max_left C 0)
  · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]

section UnweightedLp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
private theorem aestronglyMeasurable_mul_inv_right (μ : Measure G) [μ.IsMulRightInvariant]
    [SigmaFinite μ] {φ : G → ℂ} (hφ : AEStronglyMeasurable φ μ) :
    AEStronglyMeasurable (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (μ.prod μ) := by
  let f : G × G → G × G := fun p ↦ (p.1 * p.2⁻¹, p.2)
  have hf_meas : Measurable f :=
    (continuous_fst.mul continuous_snd.inv).measurable.prodMk measurable_snd
  have hmp : MeasurePreserving f (μ.prod μ) (μ.prod μ) := by
    refine ⟨hf_meas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hf_meas hs, Measure.prod_apply_symm (hf_meas hs),
      Measure.prod_apply_symm hs]
    refine lintegral_congr fun y ↦ ?_
    have hpre : (fun x ↦ (x, y)) ⁻¹' (f ⁻¹' s) =
        (· * y⁻¹) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
    rw [hpre]
    exact (measurePreserving_mul_right μ y⁻¹).measure_preimage
      (measurable_prodMk_right hs).nullMeasurableSet
  exact hφ.comp_fst.comp_measurePreserving hmp

/-- Unweighted `L^p`-integrability of `leftTruncKernel φ ρ` for every `p : ℝ≥0∞` on a
second-countable locally compact group with a right-invariant locally finite Borel measure (in
particular, any left-invariant locally finite Borel measure on a commutative group). -/
theorem memLp_leftTruncKernel (μ : Measure G) [μ.IsMulRightInvariant] [IsLocallyFiniteMeasure μ]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) (p : ℝ≥0∞) :
    MemLp (leftTruncKernel φ ρ) p (μ.prod μ) := by
  refine memLp_of_bounded_hasCompactSupport (μ.prod μ)
    (hρ_meas.comp_fst.mul (aestronglyMeasurable_mul_inv_right μ hφ_meas))
    (C := max Cρ 0 * max Cφ 0) (fun q ↦ ?_)
    (hasCompactSupport_leftTruncKernel hφ_supp hρ_supp) p
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul ((hCρ q.1).trans (le_max_left _ _)) ((hCφ _).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

/-- Unweighted `L^p`-integrability of `rightTruncKernel φ ρ` for every `p : ℝ≥0∞` on a
second-countable locally compact group with a right-invariant locally finite Borel measure. -/
theorem memLp_rightTruncKernel (μ : Measure G) [μ.IsMulRightInvariant] [IsLocallyFiniteMeasure μ]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) (p : ℝ≥0∞) :
    MemLp (rightTruncKernel φ ρ) p (μ.prod μ) := by
  refine memLp_of_bounded_hasCompactSupport (μ.prod μ)
    ((aestronglyMeasurable_mul_inv_right μ hφ_meas).mul hρ_meas.comp_snd)
    (C := max Cφ 0 * max Cρ 0) (fun q ↦ ?_)
    (hasCompactSupport_rightTruncKernel hφ_supp hρ_supp) p
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul ((hCφ _).trans (le_max_left _ _)) ((hCρ q.2).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

/-- Unweighted `L^p`-integrability of the commutator kernel `K_{φ, ρ}` for every `p : ℝ≥0∞` on a
second-countable locally compact group with a right-invariant locally finite Borel measure. -/
theorem memLp_commutatorKernel (μ : Measure G) [μ.IsMulRightInvariant] [IsLocallyFiniteMeasure μ]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) (p : ℝ≥0∞) :
    MemLp (truncCommutatorKernel φ ρ) p (μ.prod μ) := by
  have hL := memLp_leftTruncKernel μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp p
  have hR := memLp_rightTruncKernel μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp p
  have hEq : truncCommutatorKernel φ ρ = leftTruncKernel φ ρ - rightTruncKernel φ ρ :=
    funext fun q ↦ truncCommutatorKernel_eq_sub φ ρ q
  rw [hEq]
  exact hL.sub hR

end UnweightedLp

end GeneralLp

/-! ### Weighted kernels, Hilbert–Schmidt calculus, and trace formulas on modulated groups -/

namespace ModulatedGroup

section TruncatedTraceTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : _root_.MeasureTheory.ModulatedGroup G)
  [MeasurableSpace G] [BorelSpace G]

/-- The Hardy–Sobolev weighted kernel
`K^{(α, s)}(x, y) = √(w_{α, s}(x) / w_{α, s}(y)) * K(x, y)`. -/
@[expose] def weightedKernel (α s : ℝ) (K : G × G → ℂ) (p : G × G) : ℂ :=
  ((√(M.hardySobolevWeight α s p.1 / M.hardySobolevWeight α s p.2) : ℝ) : ℂ) * K p

omit [MeasurableSpace G] [BorelSpace G] in
theorem weightedKernel_def (α s : ℝ) (K : G × G → ℂ) (p : G × G) :
    weightedKernel M α s K p =
      ((√(M.hardySobolevWeight α s p.1 / M.hardySobolevWeight α s p.2) : ℝ) : ℂ) * K p := rfl

omit [MeasurableSpace G] [BorelSpace G] in
@[simp]
theorem weightedKernel_zero_zero (K : G × G → ℂ) (p : G × G) :
    weightedKernel M 0 0 K p = K p := by
  simp [weightedKernel]

omit [MeasurableSpace G] [BorelSpace G] in
/-- **Exact diagonal weight cancellation**: in the product
`K₁^{(α, s)}(x, y) * K₂^{(α, s)}(y, x)`, the Hardy–Sobolev weight ratios cancel identically. -/
theorem weightedKernel_mul_swap (α s : ℝ) (K₁ K₂ : G × G → ℂ) (x y : G) :
    weightedKernel M α s K₁ (x, y) * weightedKernel M α s K₂ (y, x) = K₁ (x, y) * K₂ (y, x) := by
  simp only [weightedKernel]
  have hx := M.hardySobolevWeight_pos α s x
  have hy := M.hardySobolevWeight_pos α s y
  have hprod :
      ((√(M.hardySobolevWeight α s x / M.hardySobolevWeight α s y) : ℝ) : ℂ) *
        ((√(M.hardySobolevWeight α s y / M.hardySobolevWeight α s x) : ℝ) : ℂ) = 1 := by
    norm_cast
    rw [← Real.sqrt_mul (div_nonneg hx.le hy.le),
      div_mul_div_cancel₀ hy.ne', div_self hx.ne', Real.sqrt_one]
  calc (((√(M.hardySobolevWeight α s x / M.hardySobolevWeight α s y) : ℝ) : ℂ) * K₁ (x, y)) *
          (((√(M.hardySobolevWeight α s y / M.hardySobolevWeight α s x) : ℝ) : ℂ) * K₂ (y, x))
      = (((√(M.hardySobolevWeight α s x / M.hardySobolevWeight α s y) : ℝ) : ℂ) *
          ((√(M.hardySobolevWeight α s y / M.hardySobolevWeight α s x) : ℝ) : ℂ)) *
          (K₁ (x, y) * K₂ (y, x)) := by ring
    _ = K₁ (x, y) * K₂ (y, x) := by rw [hprod, one_mul]

omit [MeasurableSpace G] [BorelSpace G] in
/-- Cutoff specialization of the support bound for the commutator kernel `K_{φ, ρ}`:
`tsupport K_{φ, ρ} ⊆ (G_{[1/Λ, Λ]} × B⁻¹·G_{[1/Λ, Λ]}) ∪ (B·G_{[1/Λ, Λ]} × G_{[1/Λ, Λ]})`. -/
theorem tsupport_commutatorKernel_subset_of_isCutoff {Λ ε : ℝ} (hΛ : 0 < Λ) {φ ρ : G → ℂ}
    (hφ : HasCompactSupport φ) (hρ : M.IsCutoff Λ ε ρ) :
    tsupport (truncCommutatorKernel φ ρ) ⊆
      (M.symmShell Λ ×ˢ ((fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ ×ˢ M.symmShell Λ))) ∪
      (((fun p : G × G ↦ p.1 * p.2) '' (tsupport φ ×ˢ M.symmShell Λ)) ×ˢ M.symmShell Λ) := by
  refine (tsupport_commutatorKernel_subset hφ (hρ.hasCompactSupport hΛ)).trans ?_
  have hsub := hρ.tsupport_subset
  refine Set.union_subset_union ?_ ?_
  · exact Set.prod_mono hsub (Set.image_mono (Set.prod_mono Subset.rfl hsub))
  · exact Set.prod_mono (Set.image_mono (Set.prod_mono Subset.rfl hsub)) hsub

/-- **Negligibility of the singular locus of `K_{φ, ρ}`**: for any `(Λ, ε)`-cutoff `ρ` with finite
jump set `S ⊆ (0, ∞)`, the union `(G_S × G) ∪ (G × G_S)` has `(μ ⊗ μ)`-measure zero, and whenever
`φ` is continuous, `K_{φ, ρ}` is continuous on the complement. -/
theorem exists_null_singularLocus_commutatorKernel [SecondCountableTopology G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] {Λ ε : ℝ} {φ ρ : G → ℂ}
    (hφ : Continuous φ) (hρ : M.IsCutoff Λ ε ρ) :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, 0 < t) ∧
      (μ.prod μ) ((M.shell (S : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ M.shell (S : Set ℝ))) = 0 ∧
      ContinuousOn (truncCommutatorKernel φ ρ)
        ((M.shell (S : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ M.shell (S : Set ℝ)))ᶜ := by
  rw [M.isCutoff_def] at hρ
  obtain ⟨profile, S, hS_pos, hprof, -, -, hsmooth, -, -, -, -⟩ := hρ
  refine ⟨S, hS_pos, ?_, ?_⟩
  · have hS0 : μ (M.shell (S : Set ℝ)) = 0 := M.measure_shell_finset_eq_zero μ S
    have h1 : (μ.prod μ) (M.shell (S : Set ℝ) ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hS0, zero_mul]
    have h2 : (μ.prod μ) (Set.univ ×ˢ M.shell (S : Set ℝ)) = 0 := by
      rw [Measure.prod_prod, hS0, mul_zero]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])) bot_le
  · set N : Set (G × G) := (M.shell (S : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ M.shell (S : Set ℝ))
    have hρ_contOn : ContinuousOn ρ (M.shell (S : Set ℝ))ᶜ := by
      have hfun : ρ = fun g ↦ (profile (M.normReal g) : ℂ) := funext hprof
      rw [hfun]
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine hsmooth.continuousOn.comp M.continuous_normReal.continuousOn fun g hg ↦ ?_
      exact ⟨M.normReal_pos g, hg⟩
    have h1 : ContinuousOn (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) Nᶜ :=
      (hφ.comp (continuous_fst.mul continuous_snd.inv)).continuousOn
    have h2 : ContinuousOn (fun p : G × G ↦ ρ p.1) Nᶜ :=
      hρ_contOn.comp continuous_fst.continuousOn fun p hp hp1 ↦ hp (Or.inl ⟨hp1, trivial⟩)
    have h3 : ContinuousOn (fun p : G × G ↦ ρ p.2) Nᶜ :=
      hρ_contOn.comp continuous_snd.continuousOn fun p hp hp2 ↦ hp (Or.inr ⟨trivial, hp2⟩)
    exact h1.mul (h2.sub h3)

/-- Any bounded a.e. strongly measurable compactly supported kernel `K : G × G → ℂ`, multiplied by
the Hardy–Sobolev weight ratio `√(w_{α, s}(x) / w_{α, s}(y))`, belongs to `Lp ℂ p (μ.prod μ)` for
every exponent `p : ℝ≥0∞` (in particular every `p ≥ 1` and `p = ∞`). -/
theorem memLp_weightedKernel_of_bounded_hasCompactSupport [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [IsLocallyFiniteMeasure μ] {K : G × G → ℂ}
    (hK_meas : AEStronglyMeasurable K (μ.prod μ)) {C : ℝ} (hC : ∀ p, ‖K p‖ ≤ C)
    (hK_supp : HasCompactSupport K) (p : ℝ≥0∞) :
    MemLp (weightedKernel M α s K) p (μ.prod μ) := by
  have hw_cont : Continuous fun q : G × G ↦
      √(M.hardySobolevWeight α s q.1 / M.hardySobolevWeight α s q.2) :=
    (((M.continuous_hardySobolevWeight α s).comp continuous_fst).div
      ((M.continuous_hardySobolevWeight α s).comp continuous_snd)
      (fun q ↦ (M.hardySobolevWeight_pos α s q.2).ne')).sqrt
  have hmeas : AEStronglyMeasurable (weightedKernel M α s K) (μ.prod μ) :=
    (Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul hK_meas
  have hfin : (μ.prod μ) (tsupport K) ≠ ⊤ := hK_supp.measure_lt_top.ne
  obtain ⟨Cw, hCw_nonneg, hCw⟩ : ∃ Cw : ℝ, 0 ≤ Cw ∧
      ∀ q ∈ tsupport K, √(M.hardySobolevWeight α s q.1 / M.hardySobolevWeight α s q.2) ≤ Cw := by
    rcases (tsupport K).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun _ hq ↦ (hemp ▸ hq).elim⟩
    · obtain ⟨qmax, _, hmax⟩ := hK_supp.exists_isMaxOn hne hw_cont.continuousOn
      exact ⟨√(M.hardySobolevWeight α s qmax.1 / M.hardySobolevWeight α s qmax.2),
        Real.sqrt_nonneg _, fun q hq ↦ hmax hq⟩
  have hmem_ind : MemLp ((tsupport K).indicator fun _ ↦ Cw * max C 0) p (μ.prod μ) :=
    memLp_indicator_const p hK_supp.isClosed.measurableSet.nullMeasurableSet _ (Or.inr hfin)
  refine hmem_ind.mono' hmeas (Eventually.of_forall fun q ↦ ?_)
  by_cases hq : q ∈ tsupport K
  · rw [Set.indicator_of_mem hq, weightedKernel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (hCw q hq) ((hC q).trans (le_max_left C 0)) (norm_nonneg _) hCw_nonneg
  · rw [Set.indicator_of_notMem hq, weightedKernel, image_eq_zero_of_notMem_tsupport hq,
      mul_zero, norm_zero]

/-- `leftTruncKernel φ ρ` is in `MemLp _ p (μ.prod μ)` (with Hardy–Sobolev weight ratio) for every
`p : ℝ≥0∞`. -/
theorem memLp_weighted_leftTruncKernel [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) (p : ℝ≥0∞) :
    MemLp (weightedKernel M α s (leftTruncKernel φ ρ)) p (μ.prod μ) := by
  refine memLp_weightedKernel_of_bounded_hasCompactSupport M α s μ
    (hρ_meas.comp_fst.mul (aestronglyMeasurable_mul_inv μ hφ_meas))
    (C := max Cρ 0 * max Cφ 0) (fun q ↦ ?_)
    (hasCompactSupport_leftTruncKernel hφ_supp hρ_supp) p
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul ((hCρ q.1).trans (le_max_left _ _)) ((hCφ _).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

/-- `rightTruncKernel φ ρ` is in `MemLp _ p (μ.prod μ)` (with Hardy–Sobolev weight ratio) for
every `p : ℝ≥0∞`. -/
theorem memLp_weighted_rightTruncKernel [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) (p : ℝ≥0∞) :
    MemLp (weightedKernel M α s (rightTruncKernel φ ρ)) p (μ.prod μ) := by
  refine memLp_weightedKernel_of_bounded_hasCompactSupport M α s μ
    ((aestronglyMeasurable_mul_inv μ hφ_meas).mul hρ_meas.comp_snd)
    (C := max Cφ 0 * max Cρ 0) (fun q ↦ ?_)
    (hasCompactSupport_rightTruncKernel hφ_supp hρ_supp) p
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul ((hCφ _).trans (le_max_left _ _)) ((hCρ q.2).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

/-- The weighted commutator kernel `K_{φ, ρ}^{(α, s)}` belongs to `Lp ℂ p (μ.prod μ)` for every
`p : ℝ≥0∞` (in particular every `p ≥ 1`). -/
theorem memLp_weighted_commutatorKernel [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) (p : ℝ≥0∞) :
    MemLp (weightedKernel M α s (truncCommutatorKernel φ ρ)) p (μ.prod μ) := by
  have hL := memLp_weighted_leftTruncKernel M α s μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp p
  have hR := memLp_weighted_rightTruncKernel M α s μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp p
  have hEq : weightedKernel M α s (truncCommutatorKernel φ ρ) =
      weightedKernel M α s (leftTruncKernel φ ρ) -
        weightedKernel M α s (rightTruncKernel φ ρ) := by
    funext q
    simp only [Pi.sub_apply, weightedKernel, truncCommutatorKernel_eq_sub]
    ring
  rw [hEq]
  exact hL.sub hR

/-! ### Hilbert–Schmidt kernel identification on $W_{[-\alpha, \alpha]}^{s,2}(G)$ -/

/-- Under `hardySobolevToL2 α s μ`, the left-truncated operator `M_ρ ∘ A_G(φ)` is the
Hilbert–Schmidt integral operator with kernel `weightedKernel M α s (leftTruncKernel φ ρ)`. -/
theorem hardySobolevToL2_conj_truncationOp_comp_regularRepOp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) :
    (M.hardySobolevToL2 α s μ).toLinearIsometry.toContinuousLinearMap ∘L
      (M.truncationOp α s μ ρ (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)) ∘L
        M.regularRepOp α s μ φ hφ_meas
          (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp)) ∘L
      (M.hardySobolevToL2 α s μ).symm.toLinearIsometry.toContinuousLinearMap =
      hilbertSchmidtIntegralCLM
        ((memLp_weighted_leftTruncKernel M α s μ hφ_meas hρ_meas hCφ hCρ
          hφ_supp hρ_supp 2).toLp _) := by
  set hφ_int := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp
  set hρ_top : MemLp ρ ⊤ μ := memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)
  set hKL := memLp_weighted_leftTruncKernel M α s μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp 2
  set U := M.hardySobolevToL2 α s μ
  ext1 f
  refine Lp.ext ?_
  change U (M.truncationOp α s μ ρ hρ_top (M.regularRepOp α s μ φ hφ_meas hφ_int (U.symm f))) =ᵐ[μ]
    hilbertSchmidtIntegralCLM (hKL.toLp _) f
  rw [M.hardySobolevToL2_truncationOp α s μ hρ_top]
  have hK_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (hKL.toLp _) (x, y) = weightedKernel M α s (leftTruncKernel φ ρ) (x, y) :=
    Measure.ae_ae_of_ae_prod hKL.coeFn_toLp
  filter_upwards [Lp.multiplicationOperator_ae (hρ_top.toLp ρ)
      (U (M.regularRepOp α s μ φ hφ_meas hφ_int (U.symm f))),
    hρ_top.coeFn_toLp,
    M.hardySobolevToL2_regularRepOp_ae α s μ hφ_meas hφ_int (U.symm f),
    coeFn_hilbertSchmidtIntegralCLM (hKL.toLp _) f, hK_ae] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, smul_eq_mul, LinearIsometryEquiv.apply_symm_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h5] with y hy
  rw [hy, weightedKernel, leftTruncKernel]
  ring

/-- Under `hardySobolevToL2 α s μ`, the right-truncated operator `A_G(φ) ∘ M_ρ` is the
Hilbert–Schmidt integral operator with kernel `weightedKernel M α s (rightTruncKernel φ ρ)`. -/
theorem hardySobolevToL2_conj_regularRepOp_comp_truncationOp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) :
    (M.hardySobolevToL2 α s μ).toLinearIsometry.toContinuousLinearMap ∘L
      (M.regularRepOp α s μ φ hφ_meas
          (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp) ∘L
        M.truncationOp α s μ ρ (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ))) ∘L
      (M.hardySobolevToL2 α s μ).symm.toLinearIsometry.toContinuousLinearMap =
      hilbertSchmidtIntegralCLM
        ((memLp_weighted_rightTruncKernel M α s μ hφ_meas hρ_meas hCφ hCρ
          hφ_supp hρ_supp 2).toLp _) := by
  set hφ_int := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp
  set hρ_top : MemLp ρ ⊤ μ := memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)
  set hKR := memLp_weighted_rightTruncKernel M α s μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp 2
  set U := M.hardySobolevToL2 α s μ
  ext1 f
  refine Lp.ext ?_
  change U (M.regularRepOp α s μ φ hφ_meas hφ_int (M.truncationOp α s μ ρ hρ_top (U.symm f))) =ᵐ[μ]
    hilbertSchmidtIntegralCLM (hKR.toLp _) f
  have hK_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (hKR.toLp _) (x, y) = weightedKernel M α s (rightTruncKernel φ ρ) (x, y) :=
    Measure.ae_ae_of_ae_prod hKR.coeFn_toLp
  have hM_ae : U (M.truncationOp α s μ ρ hρ_top (U.symm f)) =ᵐ[μ] fun y ↦ ρ y * f y := by
    rw [M.hardySobolevToL2_truncationOp α s μ hρ_top, LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [Lp.multiplicationOperator_ae (hρ_top.toLp ρ) f,
      hρ_top.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, smul_eq_mul]
  filter_upwards [M.hardySobolevToL2_regularRepOp_ae α s μ hφ_meas hφ_int
      (M.truncationOp α s μ ρ hρ_top (U.symm f)),
    coeFn_hilbertSchmidtIntegralCLM (hKR.toLp _) f, hK_ae] with x h1 h2 h3
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [h3, hM_ae] with y hy1 hy2
  rw [hy1, hy2, weightedKernel, rightTruncKernel]
  ring

/-- **Commutator Hilbert–Schmidt kernel identification**: under `hardySobolevToL2 α s μ`, the
commutator `[M_ρ, A_G(φ)] = M_ρ ∘ A_G(φ) - A_G(φ) ∘ M_ρ` on `W_{[-α, α]}^{s,2}(G)` is the
Hilbert–Schmidt integral operator with kernel
`weightedKernel M α s (truncCommutatorKernel φ ρ)`. -/
theorem hardySobolevToL2_conj_commutator [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) :
    (M.hardySobolevToL2 α s μ).toLinearIsometry.toContinuousLinearMap ∘L
      (M.truncationOp α s μ ρ (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)) ∘L
        M.regularRepOp α s μ φ hφ_meas
          (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp) -
        M.regularRepOp α s μ φ hφ_meas
          (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp) ∘L
        M.truncationOp α s μ ρ (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ))) ∘L
      (M.hardySobolevToL2 α s μ).symm.toLinearIsometry.toContinuousLinearMap =
      hilbertSchmidtIntegralCLM
        ((memLp_weighted_commutatorKernel M α s μ hφ_meas hρ_meas hCφ hCρ
          hφ_supp hρ_supp 2).toLp _) := by
  set hφ_int := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp
  set hρ_top : MemLp ρ ⊤ μ := memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)
  set hKL := memLp_weighted_leftTruncKernel M α s μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp 2
  set hKR := memLp_weighted_rightTruncKernel M α s μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp 2
  set hKC := memLp_weighted_commutatorKernel M α s μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp 2
  have hL := hardySobolevToL2_conj_truncationOp_comp_regularRepOp M α s μ
    hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp
  have hR := hardySobolevToL2_conj_regularRepOp_comp_truncationOp M α s μ
    hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp
  have hsub_op :
      (M.hardySobolevToL2 α s μ).toLinearIsometry.toContinuousLinearMap ∘L
        (M.truncationOp α s μ ρ hρ_top ∘L M.regularRepOp α s μ φ hφ_meas hφ_int -
          M.regularRepOp α s μ φ hφ_meas hφ_int ∘L M.truncationOp α s μ ρ hρ_top) ∘L
        (M.hardySobolevToL2 α s μ).symm.toLinearIsometry.toContinuousLinearMap =
      hilbertSchmidtIntegralCLM (hKL.toLp _) - hilbertSchmidtIntegralCLM (hKR.toLp _) := by
    rw [← hL, ← hR]
    ext1 f; simp
  rw [hsub_op, ← map_sub]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (hKL.toLp _) (hKR.toLp _), hKL.coeFn_toLp, hKR.coeFn_toLp,
    hKC.coeFn_toLp] with q h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, weightedKernel, weightedKernel, weightedKernel,
    truncCommutatorKernel_eq_sub]
  ring

/-- `M_ρ ∘ A_G(φ)` is Hilbert–Schmidt on `W_{[-α, α]}^{s,2}(G)`. -/
theorem isHilbertSchmidt_truncationOp_comp_regularRepOp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) :
    (M.truncationOp α s μ ρ (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)) ∘L
      M.regularRepOp α s μ φ hφ_meas
        (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ
          hφ_meas hCφ hφ_supp)).IsHilbertSchmidt := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := separableSpace_L2_of_secondCountable μ
  rw [← PaperLib.ContinuousLinearMap.isHilbertSchmidt_conj_linearIsometryEquiv_iff
      (M.hardySobolevToL2 α s μ),
    hardySobolevToL2_conj_truncationOp_comp_regularRepOp M α s μ
      hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp]
  exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _

/-- `A_G(φ) ∘ M_ρ` is Hilbert–Schmidt on `W_{[-α, α]}^{s,2}(G)`. -/
theorem isHilbertSchmidt_regularRepOp_comp_truncationOp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) :
    (M.regularRepOp α s μ φ hφ_meas
        (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp) ∘L
      M.truncationOp α s μ ρ
        (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ))).IsHilbertSchmidt := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := separableSpace_L2_of_secondCountable μ
  rw [← PaperLib.ContinuousLinearMap.isHilbertSchmidt_conj_linearIsometryEquiv_iff
      (M.hardySobolevToL2 α s μ),
    hardySobolevToL2_conj_regularRepOp_comp_truncationOp M α s μ
      hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp]
  exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _

/-- The commutator `[M_ρ, A_G(φ)]` is Hilbert–Schmidt on `W_{[-α, α]}^{s,2}(G)`. -/
theorem isHilbertSchmidt_commutator [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) :
    (M.truncationOp α s μ ρ (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)) ∘L
      M.regularRepOp α s μ φ hφ_meas
        (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp) -
      M.regularRepOp α s μ φ hφ_meas
        (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp) ∘L
      M.truncationOp α s μ ρ
        (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ))).IsHilbertSchmidt :=
  (isHilbertSchmidt_truncationOp_comp_regularRepOp M α s μ
    hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp).sub
    (isHilbertSchmidt_regularRepOp_comp_truncationOp M α s μ
      hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp)

/-- Exact Hilbert–Schmidt norm of the commutator `[M_ρ, A_G(φ)]` on `W_{[-α, α]}^{s,2}(G)`:
`‖[M_ρ, A_G(φ)]‖_HS = ‖weightedKernel M α s (truncCommutatorKernel φ ρ)‖_{L²(μ ⊗ μ)}`. -/
theorem hilbertSchmidtNorm_commutator [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) :
    (M.truncationOp α s μ ρ (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)) ∘L
      M.regularRepOp α s μ φ hφ_meas
        (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp) -
      M.regularRepOp α s μ φ hφ_meas
        (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ hφ_meas hCφ hφ_supp) ∘L
      M.truncationOp α s μ ρ
        (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ))).hilbertSchmidtNorm =
      ‖(memLp_weighted_commutatorKernel M α s μ
        hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp 2).toLp _‖ := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := separableSpace_L2_of_secondCountable μ
  rw [← PaperLib.ContinuousLinearMap.hilbertSchmidtNorm_conj_linearIsometryEquiv
      (M.hardySobolevToL2 α s μ),
    hardySobolevToL2_conj_commutator M α s μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp,
    hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq]

/-- Exact $L^2$ Hilbert–Schmidt norm of `M_ρ ∘ A_G(φ)` at `α = 0, s = 0`:
`‖M_ρ ∘ A_G(φ)‖_HS = (eLpNorm ρ 2 μ * eLpNorm φ 2 μ).toReal`. -/
theorem hilbertSchmidtNorm_truncationOp_comp_regularRepOp_zero_zero [SecondCountableTopology G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ ρ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ) (hρ_meas : AEStronglyMeasurable ρ μ)
    {Cφ Cρ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (hφ_supp : HasCompactSupport φ) (hρ_supp : HasCompactSupport ρ) :
    (M.truncationOp 0 0 μ ρ (memLp_top_of_bound hρ_meas Cρ (Eventually.of_forall hCρ)) ∘L
      M.regularRepOp 0 0 μ φ hφ_meas
        (M.weightedIntegrable_of_bounded_hasCompactSupport 0 0 μ
          hφ_meas hCφ hφ_supp)).hilbertSchmidtNorm =
      (eLpNorm ρ 2 μ * eLpNorm φ 2 μ).toReal := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := separableSpace_L2_of_secondCountable μ
  set hKL := memLp_weighted_leftTruncKernel M 0 0 μ hφ_meas hρ_meas hCφ hCρ hφ_supp hρ_supp 2
  rw [← PaperLib.ContinuousLinearMap.hilbertSchmidtNorm_conj_linearIsometryEquiv
      (M.hardySobolevToL2 0 0 μ),
    hardySobolevToL2_conj_truncationOp_comp_regularRepOp M 0 0 μ hφ_meas hρ_meas hCφ hCρ
      hφ_supp hρ_supp,
    hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq, Lp.norm_toLp]
  congr 1
  have hEq : weightedKernel M 0 0 (leftTruncKernel φ ρ) =
      fun p : G × G ↦ ρ p.1 * φ (p.1 * p.2⁻¹) := funext fun p ↦ by
    rw [weightedKernel_zero_zero, leftTruncKernel]
  rw [hEq]
  have hm : AEStronglyMeasurable (fun p : G × G ↦ ρ p.1 * φ (p.1 * p.2⁻¹)) (μ.prod μ) :=
    hρ_meas.comp_fst.mul (aestronglyMeasurable_mul_inv μ hφ_meas)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hρ_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hφ_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  congr 1
  have hprod : ∫⁻ p : G × G, ‖ρ p.1 * φ (p.1 * p.2⁻¹)‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) =
      ∫⁻ x, ∫⁻ y, ‖ρ x‖ₑ ^ (2 : ℝ) * ‖φ (x * y⁻¹)‖ₑ ^ (2 : ℝ) ∂μ ∂μ := by
    rw [lintegral_prod _ (hm.eNorm.pow_const _)]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [hprod]
  have hinner : ∀ x : G,
      ∫⁻ y, ‖ρ x‖ₑ ^ (2 : ℝ) * ‖φ (x * y⁻¹)‖ₑ ^ (2 : ℝ) ∂μ =
        ‖ρ x‖ₑ ^ (2 : ℝ) * ∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ := fun x ↦ by
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top)]
    congr 1
    calc ∫⁻ y, ‖φ (x * y⁻¹)‖ₑ ^ (2 : ℝ) ∂μ
        = ∫⁻ y, ‖φ (x * y)‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_inv_eq_self fun y ↦ ‖φ (x * y)‖ₑ ^ (2 : ℝ)
      _ = ∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_mul_left_eq_self (fun g ↦ ‖φ g‖ₑ ^ (2 : ℝ)) x
  simp_rw [hinner]
  exact lintegral_mul_const'' _ (hρ_meas.eNorm.pow_const _)

/-! ### Localization factorization, trace-class membership, and exact trace formulas -/

/-- **Localization identity (left truncation)**: if `η` is identically `1` on
`(tsupport φ₁)⁻¹ * tsupport ρ`, then `M_ρ ∘ A_G(φ₁) = M_ρ ∘ A_G(φ₁) ∘ M_η` on
`W_{[-α, α]}^{s,2}(G)`. -/
theorem truncationOp_comp_regularRepOp_eq_comp_truncationOp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ ρ η : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (hρm : AEStronglyMeasurable ρ μ)
    (hηm : AEStronglyMeasurable η μ)
    {C₁ Cρ Cη : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ) (hCη : ∀ g, ‖η g‖ ≤ Cη)
    (h1s : HasCompactSupport φ₁)
    (h1_on : ∀ y ∈ (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ₁ ×ˢ tsupport ρ), η y = 1) :
    M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
        M.regularRepOp α s μ φ₁ h1m
          (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h1m hC₁ h1s) =
      M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
        M.regularRepOp α s μ φ₁ h1m
          (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h1m hC₁ h1s) ∘L
        M.truncationOp α s μ η (memLp_top_of_bound hηm Cη (Eventually.of_forall hCη)) := by
  set h1i := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h1m hC₁ h1s
  set hρt : MemLp ρ ⊤ μ := memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)
  set hηt : MemLp η ⊤ μ := memLp_top_of_bound hηm Cη (Eventually.of_forall hCη)
  ext1 ψ
  refine Lp.ext <| (M.hardySobolevMeasure_absolutelyContinuous α s μ).ae_eq ?_
  filter_upwards [M.coeFn_truncationOp α s μ hρt (M.regularRepOp α s μ φ₁ h1m h1i ψ),
    M.coeFn_truncationOp α s μ hρt
      (M.regularRepOp α s μ φ₁ h1m h1i (M.truncationOp α s μ η hηt ψ)),
    M.coeFn_regularRepOp_mul_inv α s μ h1m h1i ψ,
    M.coeFn_regularRepOp_mul_inv α s μ h1m h1i (M.truncationOp α s μ η hηt ψ)] with x h1 h2 h3 h4
  simp only [ContinuousLinearMap.comp_apply]
  rw [h1, h2, h3, h4, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_truncationOp α s μ hηt ψ] with y hy
  rw [hy]
  by_cases hρx : ρ x = 0
  · simp [hρx]
  · by_cases hφxy : φ₁ (x * y⁻¹) = 0
    · simp [hφxy]
    · have hy_mem : y ∈ (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ₁ ×ˢ tsupport ρ) :=
        ⟨(x * y⁻¹, x), ⟨subset_closure hφxy, subset_closure hρx⟩, by
          dsimp only
          rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]⟩
      rw [h1_on y hy_mem, one_mul]

/-- **Localization identity (right truncation)**: if `η` is identically `1` on
`(tsupport φ₂) * tsupport ρ`, then `A_G(φ₂) ∘ M_ρ = M_η ∘ A_G(φ₂) ∘ M_ρ` on
`W_{[-α, α]}^{s,2}(G)`. -/
theorem regularRepOp_comp_truncationOp_eq_truncationOp_comp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₂ ρ η : G → ℂ} (h2m : AEStronglyMeasurable φ₂ μ) (hρm : AEStronglyMeasurable ρ μ)
    (hηm : AEStronglyMeasurable η μ)
    {C₂ Cρ Cη : ℝ} (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ) (hCη : ∀ g, ‖η g‖ ≤ Cη)
    (h2s : HasCompactSupport φ₂)
    (h1_on : ∀ y ∈ (fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₂ ×ˢ tsupport ρ), η y = 1) :
    M.regularRepOp α s μ φ₂ h2m
        (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h2m hC₂ h2s) ∘L
        M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) =
      M.truncationOp α s μ η (memLp_top_of_bound hηm Cη (Eventually.of_forall hCη)) ∘L
        M.regularRepOp α s μ φ₂ h2m
          (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h2m hC₂ h2s) ∘L
        M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) := by
  set h2i := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h2m hC₂ h2s
  set hρt : MemLp ρ ⊤ μ := memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)
  set hηt : MemLp η ⊤ μ := memLp_top_of_bound hηm Cη (Eventually.of_forall hCη)
  ext1 ψ
  refine Lp.ext <| (M.hardySobolevMeasure_absolutelyContinuous α s μ).ae_eq ?_
  filter_upwards [M.coeFn_regularRepOp_mul_inv α s μ h2m h2i (M.truncationOp α s μ ρ hρt ψ),
    M.coeFn_truncationOp α s μ hηt
      (M.regularRepOp α s μ φ₂ h2m h2i (M.truncationOp α s μ ρ hρt ψ))] with x h1 h2
  simp only [ContinuousLinearMap.comp_apply]
  rw [h2, h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_truncationOp α s μ hρt ψ] with y hy
  rw [hy]
  by_cases hρy : ρ y = 0
  · simp [hρy]
  · by_cases hφxy : φ₂ (x * y⁻¹) = 0
    · simp [hφxy]
    · have hx_mem : x ∈ (fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₂ ×ˢ tsupport ρ) :=
        ⟨(x * y⁻¹, y), ⟨subset_closure hφxy, subset_closure hρy⟩, by
          dsimp only
          rw [mul_assoc, inv_mul_cancel, mul_one]⟩
      rw [h1_on x hx_mem, one_mul]

/-- Auxiliary compact-indicator localization function `1_{B⁻¹ * A}` for left truncation. -/
private def auxLeftCutoff (φ₁ ρ : G → ℂ) : G → ℂ :=
  ((fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ₁ ×ˢ tsupport ρ)).indicator fun _ ↦ (1 : ℂ)

omit [LocallyCompactSpace G] in
private theorem auxLeftCutoff_props (μ : Measure G) {φ₁ ρ : G → ℂ}
    (h1s : HasCompactSupport φ₁) (hρs : HasCompactSupport ρ) :
    AEStronglyMeasurable (auxLeftCutoff φ₁ ρ) μ ∧
      (∀ g, ‖auxLeftCutoff φ₁ ρ g‖ ≤ 1) ∧
      HasCompactSupport (auxLeftCutoff φ₁ ρ) ∧
      ∀ y ∈ (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ₁ ×ˢ tsupport ρ),
        auxLeftCutoff φ₁ ρ y = 1 := by
  set K : Set G := (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ₁ ×ˢ tsupport ρ)
  have hK_comp : IsCompact K := (h1s.prod hρs).image (continuous_fst.inv.mul continuous_snd)
  refine ⟨(measurable_const.indicator hK_comp.isClosed.measurableSet).aestronglyMeasurable,
    fun g ↦ ?_, ?_, fun y hy ↦ Set.indicator_of_mem hy _⟩
  · change ‖K.indicator (fun _ ↦ (1 : ℂ)) g‖ ≤ 1
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg, norm_one]
    · rw [Set.indicator_of_notMem hg, norm_zero]; exact zero_le_one
  · refine hK_comp.of_isClosed_subset isClosed_closure (closure_minimal (fun g hg ↦ ?_)
      hK_comp.isClosed)
    by_contra hnot
    exact hg (Set.indicator_of_notMem hnot _)

/-- Auxiliary compact-indicator localization function `1_{B * A}` for right truncation. -/
private def auxRightCutoff (φ₂ ρ : G → ℂ) : G → ℂ :=
  ((fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₂ ×ˢ tsupport ρ)).indicator fun _ ↦ (1 : ℂ)

omit [LocallyCompactSpace G] in
private theorem auxRightCutoff_props (μ : Measure G) {φ₂ ρ : G → ℂ}
    (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    AEStronglyMeasurable (auxRightCutoff φ₂ ρ) μ ∧
      (∀ g, ‖auxRightCutoff φ₂ ρ g‖ ≤ 1) ∧
      HasCompactSupport (auxRightCutoff φ₂ ρ) ∧
      ∀ y ∈ (fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₂ ×ˢ tsupport ρ),
        auxRightCutoff φ₂ ρ y = 1 := by
  set K : Set G := (fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₂ ×ˢ tsupport ρ)
  have hK_comp : IsCompact K := (h2s.prod hρs).image (continuous_fst.mul continuous_snd)
  refine ⟨(measurable_const.indicator hK_comp.isClosed.measurableSet).aestronglyMeasurable,
    fun g ↦ ?_, ?_, fun y hy ↦ Set.indicator_of_mem hy _⟩
  · change ‖K.indicator (fun _ ↦ (1 : ℂ)) g‖ ≤ 1
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg, norm_one]
    · rw [Set.indicator_of_notMem hg, norm_zero]; exact zero_le_one
  · refine hK_comp.of_isClosed_subset isClosed_closure (closure_minimal (fun g hg ↦ ?_)
      hK_comp.isClosed)
    by_contra hnot
    exact hg (Set.indicator_of_notMem hnot _)

/-- Weighted $L^1$ integrability of `groupConv μ φ₁ φ₂` for bounded compactly supported
`φ₁, φ₂`. -/
theorem weightedIntegrable_groupConv [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    {φ₁ φ₂ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    {C₁ C₂ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) :
    Integrable (fun g ↦ ‖groupConv μ φ₁ φ₂ g‖ * √(M.hardySobolevWeight α |s| g)) μ := by
  exact M.weightedIntegrable_of_bounded_hasCompactSupport α s μ
    (aestronglyMeasurable_groupConv μ h1m h2m)
    (norm_groupConv_le μ (le_max_right C₁ 0) (le_max_right C₂ 0)
      (fun g ↦ (hC₁ g).trans (le_max_left _ _)) (fun g ↦ (hC₂ g).trans (le_max_left _ _)) h1s)
    (hasCompactSupport_groupConv μ h1s h2s)

/-- Private left-localization factorization of `M_ρ ∘ A_G(φ₁ *ₘ φ₂)` into two Hilbert–Schmidt
operators using `auxLeftCutoff φ₁ ρ`. -/
private theorem left_groupConv_factorization [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ φ₂ ρ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (hρm : AEStronglyMeasurable ρ μ)
    {C₁ C₂ Cρ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
        M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
          (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) =
      (M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
          M.regularRepOp α s μ φ₁ h1m
            (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h1m hC₁ h1s)) ∘L
        (M.truncationOp α s μ (auxLeftCutoff φ₁ ρ)
            (memLp_top_of_bound (auxLeftCutoff_props μ h1s hρs).1 1
              (Eventually.of_forall (auxLeftCutoff_props μ h1s hρs).2.1)) ∘L
          M.regularRepOp α s μ φ₂ h2m
            (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h2m hC₂ h2s)) := by
  have hη := auxLeftCutoff_props μ h1s hρs
  set h1i := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h1m hC₁ h1s
  set h2i := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h2m hC₂ h2s
  set h12m := aestronglyMeasurable_groupConv μ h1m h2m
  set h12i := weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s
  set hρt : MemLp ρ ⊤ μ := memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)
  set hηt : MemLp (auxLeftCutoff φ₁ ρ) ⊤ μ :=
    memLp_top_of_bound hη.1 1 (Eventually.of_forall hη.2.1)
  have hloc := truncationOp_comp_regularRepOp_eq_comp_truncationOp M α s μ
    h1m hρm hη.1 hC₁ hCρ hη.2.1 h1s hη.2.2.2
  rw [← M.regularRepOp_comp_regularRepOp α s μ h1m h2m h1i h2i h12m h12i]
  exact ContinuousLinearMap.ext fun ψ ↦ by
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hloc (M.regularRepOp α s μ φ₂ h2m h2i ψ)

/-- Private right-localization factorization of `A_G(φ₁ *ₘ φ₂) ∘ M_ρ` into two Hilbert–Schmidt
operators using `auxRightCutoff φ₂ ρ`. -/
private theorem right_groupConv_factorization [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ φ₂ ρ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (hρm : AEStronglyMeasurable ρ μ)
    {C₁ C₂ Cρ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
        (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) ∘L
        M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) =
      (M.regularRepOp α s μ φ₁ h1m
            (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h1m hC₁ h1s) ∘L
          M.truncationOp α s μ (auxRightCutoff φ₂ ρ)
            (memLp_top_of_bound (auxRightCutoff_props μ h2s hρs).1 1
              (Eventually.of_forall (auxRightCutoff_props μ h2s hρs).2.1))) ∘L
        (M.regularRepOp α s μ φ₂ h2m
            (M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h2m hC₂ h2s) ∘L
          M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ))) := by
  have hη := auxRightCutoff_props μ h2s hρs
  set h1i := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h1m hC₁ h1s
  set h2i := M.weightedIntegrable_of_bounded_hasCompactSupport α s μ h2m hC₂ h2s
  set h12m := aestronglyMeasurable_groupConv μ h1m h2m
  set h12i := weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s
  set hρt : MemLp ρ ⊤ μ := memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)
  set hηt : MemLp (auxRightCutoff φ₂ ρ) ⊤ μ :=
    memLp_top_of_bound hη.1 1 (Eventually.of_forall hη.2.1)
  have hloc := regularRepOp_comp_truncationOp_eq_truncationOp_comp M α s μ
    h2m hρm hη.1 hC₂ hCρ hη.2.1 h2s hη.2.2.2
  rw [← M.regularRepOp_comp_regularRepOp α s μ h1m h2m h1i h2i h12m h12i]
  exact ContinuousLinearMap.ext fun ψ ↦ by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (M.regularRepOp α s μ φ₁ h1m h1i) (DFunLike.congr_fun hloc ψ)

omit [LocallyCompactSpace G] [T2Space G] in
/-- Private group-integral reduction of `∫ y, φ₁(x y⁻¹) * φ₂(y x⁻¹)` to `(φ₁ *ₘ φ₂)(1)`. -/
private theorem integral_mul_inv_swap_eq_groupConv_one (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (φ₁ φ₂ : G → ℂ) (x : G) :
    ∫ y, φ₁ (x * y⁻¹) * φ₂ (y * x⁻¹) ∂μ = groupConv μ φ₁ φ₂ 1 := by
  rw [groupConv_one]
  calc ∫ y, φ₁ (x * y⁻¹) * φ₂ (y * x⁻¹) ∂μ
      = ∫ y, φ₁ (x * y) * φ₂ (y⁻¹ * x⁻¹) ∂μ := by
        simpa [inv_inv] using integral_inv_eq_self (fun y ↦ φ₁ (x * y) * φ₂ (y⁻¹ * x⁻¹)) μ
    _ = ∫ y, φ₁ (x * y) * φ₂ (x * y)⁻¹ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [mul_inv_rev]
    _ = ∫ g, φ₁ g * φ₂ g⁻¹ ∂μ :=
        integral_mul_left_eq_self (fun g ↦ φ₁ g * φ₂ g⁻¹) x

/-- **Trace-class membership of `M_ρ ∘ A_G(φ₁ *ₘ φ₂)` on `W_{[-α, α]}^{s,2}(G)`** for all
`α, s : ℝ` and all bounded measurable compactly supported `φ₁, φ₂, ρ`. -/
theorem truncationOp_comp_regularRepOp_groupConv_mem_traceClass [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ φ₂ ρ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (hρm : AEStronglyMeasurable ρ μ)
    {C₁ C₂ Cρ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
        M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
          (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (M.HardySobolevSpace α s μ) (M.HardySobolevSpace α s μ)).finiteSubmodule := by
  have hη := auxLeftCutoff_props μ h1s hρs
  have hfac := left_groupConv_factorization M α s μ h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  rw [hfac]
  exact (isHilbertSchmidt_truncationOp_comp_regularRepOp M α s μ
      h1m hρm hC₁ hCρ h1s hρs).comp_mem_traceClass
    (isHilbertSchmidt_truncationOp_comp_regularRepOp M α s μ
      h2m hη.1 hC₂ hη.2.1 h2s hη.2.2.1)

/-- **Exact trace formula for `M_ρ ∘ A_G(φ₁ *ₘ φ₂)` on `W_{[-α, α]}^{s,2}(G)`** (independent of
`α` and `s`):
$$\mathrm{Tr}_{W_{[-\alpha, \alpha]}^{s,2}(G)}(M_\rho \circ A_G(\varphi_1 *_\mu \varphi_2))
  = (\varphi_1 *_\mu \varphi_2)(1) \int_G \rho(x)\,d\mu(x).$$ -/
theorem operatorTrace_truncationOp_comp_regularRepOp_groupConv [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ φ₂ ρ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (hρm : AEStronglyMeasurable ρ μ)
    {C₁ C₂ Cρ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    (M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
      M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
        (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s)).operatorTrace =
      groupConv μ φ₁ φ₂ 1 * ∫ x, ρ x ∂μ := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := separableSpace_L2_of_secondCountable μ
  have hη := auxLeftCutoff_props μ h1s hρs
  have hTC := truncationOp_comp_regularRepOp_groupConv_mem_traceClass M α s μ
    h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  have hfac := left_groupConv_factorization M α s μ h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  have hconj1 := hardySobolevToL2_conj_truncationOp_comp_regularRepOp M α s μ
    h1m hρm hC₁ hCρ h1s hρs
  have hconj2 := hardySobolevToL2_conj_truncationOp_comp_regularRepOp M α s μ
    h2m hη.1 hC₂ hη.2.1 h2s hη.2.2.1
  set U := M.hardySobolevToL2 α s μ
  set hK1 := memLp_weighted_leftTruncKernel M α s μ h1m hρm hC₁ hCρ h1s hρs 2
  set hK2 := memLp_weighted_leftTruncKernel M α s μ h2m hη.1 hC₂ hη.2.1 h2s hη.2.2.1 2
  rw [← PaperLib.ContinuousLinearMap.operatorTrace_conj_linearIsometryEquiv U hTC]
  have hconj :
      U.toLinearIsometry.toContinuousLinearMap ∘L
        (M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
          M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
            (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s)) ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap =
      hilbertSchmidtIntegralCLM (hK1.toLp _) ∘L hilbertSchmidtIntegralCLM (hK2.toLp _) := by
    rw [hfac, ← hconj1, ← hconj2]
    ext1 f; simp [U]
  rw [hconj, PaperLib.MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_comp_iterated]
  have hK1_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (hK1.toLp _) (x, y) = weightedKernel M α s (leftTruncKernel φ₁ ρ) (x, y) :=
    Measure.ae_ae_of_ae_prod hK1.coeFn_toLp
  have hK2_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (hK2.toLp _) (y, x) =
        weightedKernel M α s (leftTruncKernel φ₂ (auxLeftCutoff φ₁ ρ)) (y, x) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
        hK2.coeFn_toLp)
  have hiter : ∫ x, ∫ y, (hK1.toLp _) (x, y) * (hK2.toLp _) (y, x) ∂μ ∂μ =
      ∫ x, ρ x * groupConv μ φ₁ φ₂ 1 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hK1_ae, hK2_ae] with x hx1 hx2
    have hinner : ∫ y, (hK1.toLp _) (x, y) * (hK2.toLp _) (y, x) ∂μ =
        ∫ y, ρ x * (φ₁ (x * y⁻¹) * φ₂ (y * x⁻¹)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hx1, hx2] with y hy1 hy2
      rw [hy1, hy2, weightedKernel_mul_swap, leftTruncKernel, leftTruncKernel]
      by_cases hρx : ρ x = 0
      · simp [hρx]
      · by_cases hφxy : φ₁ (x * y⁻¹) = 0
        · simp [hφxy]
        · have hy_mem : y ∈ (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ₁ ×ˢ tsupport ρ) :=
            ⟨(x * y⁻¹, x), ⟨subset_closure hφxy, subset_closure hρx⟩, by
              dsimp only
              rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]⟩
          rw [hη.2.2.2 y hy_mem, one_mul]
          ring
    rw [hinner, integral_const_mul, integral_mul_inv_swap_eq_groupConv_one μ φ₁ φ₂ x]
  rw [hiter, integral_mul_const, mul_comm]

/-- **Trace-class membership of `A_G(φ₁ *ₘ φ₂) ∘ M_ρ` on `W_{[-α, α]}^{s,2}(G)`**. -/
theorem regularRepOp_groupConv_comp_truncationOp_mem_traceClass [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ φ₂ ρ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (hρm : AEStronglyMeasurable ρ μ)
    {C₁ C₂ Cρ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
        (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) ∘L
        M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (M.HardySobolevSpace α s μ) (M.HardySobolevSpace α s μ)).finiteSubmodule := by
  have hη := auxRightCutoff_props μ h2s hρs
  have hfac := right_groupConv_factorization M α s μ h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  rw [hfac]
  exact (isHilbertSchmidt_regularRepOp_comp_truncationOp M α s μ
      h1m hη.1 hC₁ hη.2.1 h1s hη.2.2.1).comp_mem_traceClass
    (isHilbertSchmidt_regularRepOp_comp_truncationOp M α s μ h2m hρm hC₂ hCρ h2s hρs)

/-- **Exact trace formula for right truncation `A_G(φ₁ *ₘ φ₂) ∘ M_ρ` on `W_{[-α, α]}^{s,2}(G)`**:
agrees identically with left truncation. -/
theorem operatorTrace_regularRepOp_groupConv_comp_truncationOp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ φ₂ ρ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (hρm : AEStronglyMeasurable ρ μ)
    {C₁ C₂ Cρ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    (M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
        (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) ∘L
      M.truncationOp α s μ ρ
        (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ))).operatorTrace =
      groupConv μ φ₁ φ₂ 1 * ∫ x, ρ x ∂μ := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := separableSpace_L2_of_secondCountable μ
  have hη := auxRightCutoff_props μ h2s hρs
  have hTC := regularRepOp_groupConv_comp_truncationOp_mem_traceClass M α s μ
    h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  have hfac := right_groupConv_factorization M α s μ h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  have hconj1 := hardySobolevToL2_conj_regularRepOp_comp_truncationOp M α s μ
    h1m hη.1 hC₁ hη.2.1 h1s hη.2.2.1
  have hconj2 := hardySobolevToL2_conj_regularRepOp_comp_truncationOp M α s μ
    h2m hρm hC₂ hCρ h2s hρs
  set U := M.hardySobolevToL2 α s μ
  set hK1 := memLp_weighted_rightTruncKernel M α s μ h1m hη.1 hC₁ hη.2.1 h1s hη.2.2.1 2
  set hK2 := memLp_weighted_rightTruncKernel M α s μ h2m hρm hC₂ hCρ h2s hρs 2
  rw [← PaperLib.ContinuousLinearMap.operatorTrace_conj_linearIsometryEquiv U hTC]
  have hconj :
      U.toLinearIsometry.toContinuousLinearMap ∘L
        (M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
          (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) ∘L
          M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ))) ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap =
      hilbertSchmidtIntegralCLM (hK1.toLp _) ∘L hilbertSchmidtIntegralCLM (hK2.toLp _) := by
    rw [hfac, ← hconj1, ← hconj2]
    ext1 f; simp [U]
  rw [hconj, PaperLib.MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_comp_iterated]
  have hK1_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (hK1.toLp _) (x, y) =
        weightedKernel M α s (rightTruncKernel φ₁ (auxRightCutoff φ₂ ρ)) (x, y) :=
    Measure.ae_ae_of_ae_prod hK1.coeFn_toLp
  have hK2_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (hK2.toLp _) (y, x) = weightedKernel M α s (rightTruncKernel φ₂ ρ) (y, x) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
        hK2.coeFn_toLp)
  have hiter : ∫ x, ∫ y, (hK1.toLp _) (x, y) * (hK2.toLp _) (y, x) ∂μ ∂μ =
      ∫ x, ρ x * groupConv μ φ₁ φ₂ 1 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hK1_ae, hK2_ae] with x hx1 hx2
    have hinner : ∫ y, (hK1.toLp _) (x, y) * (hK2.toLp _) (y, x) ∂μ =
        ∫ y, ρ x * (φ₁ (x * y⁻¹) * φ₂ (y * x⁻¹)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hx1, hx2] with y hy1 hy2
      rw [hy1, hy2, weightedKernel_mul_swap, rightTruncKernel, rightTruncKernel]
      by_cases hρx : ρ x = 0
      · simp [hρx]
      · by_cases hφyx : φ₂ (y * x⁻¹) = 0
        · simp [hφyx]
        · have hy_mem : y ∈ (fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₂ ×ˢ tsupport ρ) :=
            ⟨(y * x⁻¹, x), ⟨subset_closure hφyx, subset_closure hρx⟩, by
              dsimp only
              rw [mul_assoc, inv_mul_cancel, mul_one]⟩
          rw [hη.2.2.2 y hy_mem, mul_one]
          ring
    rw [hinner, integral_const_mul, integral_mul_inv_swap_eq_groupConv_one μ φ₁ φ₂ x]
  rw [hiter, integral_mul_const, mul_comm]

/-- **Commutator trace vanishing**: `[M_ρ, A_G(φ₁ *ₘ φ₂)]` is trace-class on
`W_{[-α, α]}^{s,2}(G)` with canonical trace `0`. -/
theorem operatorTrace_commutator_groupConv [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ φ₂ ρ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (hρm : AEStronglyMeasurable ρ μ)
    {C₁ C₂ Cρ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    (M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
        M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
          (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) -
      M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
          (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) ∘L
        M.truncationOp α s μ ρ
          (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ))).operatorTrace = 0 := by
  have hL := truncationOp_comp_regularRepOp_groupConv_mem_traceClass M α s μ
    h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  have hR := regularRepOp_groupConv_comp_truncationOp_mem_traceClass M α s μ
    h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  have htrL := operatorTrace_truncationOp_comp_regularRepOp_groupConv M α s μ
    h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  have htrR := operatorTrace_regularRepOp_groupConv_comp_truncationOp M α s μ
    h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  rw [PaperLib.ContinuousLinearMap.operatorTrace_sub_of_mem_traceClass hL hR, htrL, htrR, sub_self]

/-- **Two-sided truncation trace formula**: `M_ρ ∘ A_G(φ₁ *ₘ φ₂) ∘ M_ρ` is trace-class on
`W_{[-α, α]}^{s,2}(G)` with canonical trace `(φ₁ *ₘ φ₂)(1) * ∫ x, (ρ x) ^ 2 ∂μ`. -/
theorem operatorTrace_twoSided_truncationOp_regularRepOp_groupConv [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {φ₁ φ₂ ρ : G → ℂ} (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (hρm : AEStronglyMeasurable ρ μ)
    {C₁ C₂ Cρ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (hCρ : ∀ g, ‖ρ g‖ ≤ Cρ)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) (hρs : HasCompactSupport ρ) :
    (M.truncationOp α s μ ρ (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)) ∘L
        M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
          (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s) ∘L
        M.truncationOp α s μ ρ
          (memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ))).operatorTrace =
      groupConv μ φ₁ φ₂ 1 * ∫ x, (ρ x) ^ 2 ∂μ := by
  set h12m := aestronglyMeasurable_groupConv μ h1m h2m
  set h12i := weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s
  set hρt : MemLp ρ ⊤ μ := memLp_top_of_bound hρm Cρ (Eventually.of_forall hCρ)
  have hTC_R := regularRepOp_groupConv_comp_truncationOp_mem_traceClass M α s μ
    h1m h2m hρm hC₁ hC₂ hCρ h1s h2s hρs
  rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hTC_R _]
  have hρ2_meas : AEStronglyMeasurable (fun x ↦ (ρ x) ^ 2) μ := hρm.pow 2
  have hρ2_bound : ∀ g, ‖(ρ g) ^ 2‖ ≤ (max Cρ 0) ^ 2 := fun g ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((hCρ g).trans (le_max_left _ _)) 2
  have hρ2_supp : HasCompactSupport (fun x ↦ (ρ x) ^ 2) :=
    hρs.of_isClosed_subset isClosed_closure (closure_minimal
      (fun x hx ↦ subset_closure fun h0 ↦ hx (by simp [h0])) isClosed_closure)
  set hρ2t : MemLp (fun x ↦ (ρ x) ^ 2) ⊤ μ :=
    memLp_top_of_bound hρ2_meas ((max Cρ 0) ^ 2) (Eventually.of_forall hρ2_bound)
  have hcomp :
      (M.regularRepOp α s μ (groupConv μ φ₁ φ₂) h12m h12i ∘L M.truncationOp α s μ ρ hρt) ∘L
        M.truncationOp α s μ ρ hρt =
      M.regularRepOp α s μ (groupConv μ φ₁ φ₂) h12m h12i ∘L
        M.truncationOp α s μ (fun x ↦ (ρ x) ^ 2) hρ2t := by
    rw [ContinuousLinearMap.comp_assoc]; congr 1; ext1 ψ
    refine Lp.ext <| (M.hardySobolevMeasure_absolutelyContinuous α s μ).ae_eq ?_
    filter_upwards [M.coeFn_truncationOp α s μ hρt (M.truncationOp α s μ ρ hρt ψ),
      M.coeFn_truncationOp α s μ hρt ψ, M.coeFn_truncationOp α s μ hρ2t ψ] with x h1 h2 h3
    simp only [ContinuousLinearMap.comp_apply]; rw [h1, h2, h3, sq, mul_assoc]
  rw [hcomp]
  exact operatorTrace_regularRepOp_groupConv_comp_truncationOp M α s μ
    h1m h2m hρ2_meas hC₁ hC₂ hρ2_bound h1s h2s hρ2_supp

/-- **Sharp shell cutoff trace formula**: for `ρ = 1_{G_{[1/Λ, Λ]}}` (`Λ > 1`),
$$\mathrm{Tr}_{W_{[-\alpha, \alpha]}^{s,2}(G)}\bigl(M_{\mathbf{1}_{G_{[1/\Lambda, \Lambda]}}} \circ
  A_G(\varphi_1 *_\mu \varphi_2)\bigr) =
  (\varphi_1 *_\mu \varphi_2)(1) \cdot \mu(G_{[1/\Lambda, \Lambda]}).$$ -/
theorem operatorTrace_sharpCutoff_comp_regularRepOp_groupConv [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {Λ : ℝ} (hΛ : 1 < Λ) {φ₁ φ₂ : G → ℂ}
    (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    {C₁ C₂ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) :
    (M.truncationOp α s μ (M.sharpCutoff Λ)
        (memLp_top_of_bound
          (M.isCutoff_sharpCutoff (ε := 0) hΛ le_rfl).measurable.aestronglyMeasurable 1
          (Eventually.of_forall (M.isCutoff_sharpCutoff (ε := 0) hΛ le_rfl).norm_le_one)) ∘L
      M.regularRepOp α s μ (groupConv μ φ₁ φ₂) (aestronglyMeasurable_groupConv μ h1m h2m)
        (weightedIntegrable_groupConv M α s μ h1m h2m hC₁ hC₂ h1s h2s)).operatorTrace =
      groupConv μ φ₁ φ₂ 1 * ((μ (M.symmShell Λ)).toReal : ℂ) := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hcut := M.isCutoff_sharpCutoff (ε := 0) hΛ le_rfl
  have htr := operatorTrace_truncationOp_comp_regularRepOp_groupConv M α s μ h1m h2m
    hcut.measurable.aestronglyMeasurable hC₁ hC₂ hcut.norm_le_one h1s h2s
    (hcut.hasCompactSupport hΛ_pos)
  rw [htr]
  congr 1
  rw [show M.sharpCutoff Λ = (M.symmShell Λ).indicator fun _ ↦ (1 : ℂ) from rfl,
    integral_indicator_const _ (M.measurableSet_symmShell Λ), Complex.real_smul, mul_one,
    Measure.real_def]

end TruncatedTraceTheory

end ModulatedGroup

/-! ### Explicit trace computations and non-compactness obstruction on $\mathbb{R}_{>0}$ -/

section NNRealUnitsExamples

open _root_.MeasureTheory.ModulatedGroup (nnrealUnits)

/-- Second countability of `ℝ≥0ˣ`, transported from `ℝ` along `nnrealUnitsLogHomeomorph`. -/
local instance instSecondCountableTopologyNNRealUnitsLog : SecondCountableTopology ℝ≥0ˣ :=
  nnrealUnitsLogHomeomorph.isInducing.secondCountableTopology

/-- **Exact `2 log Λ` trace formula on `W_{[-α, α]}^{s,2}(ℝ>0)`** for the sharp shell cutoff
`1_{G_{[1/Λ, Λ]}}` (`Λ > 1`) and any bounded measurable compactly supported `φ₁, φ₂`. -/
theorem operatorTrace_sharpCutoff_nnrealUnits (α s : ℝ) {Λ : ℝ} (hΛ : 1 < Λ)
    {φ₁ φ₂ : ℝ≥0ˣ → ℂ}
    (h1m : AEStronglyMeasurable φ₁ nnrealUnitsExpHaar)
    (h2m : AEStronglyMeasurable φ₂ nnrealUnitsExpHaar)
    {C₁ C₂ : ℝ} (hC₁ : ∀ g, ‖φ₁ g‖ ≤ C₁) (hC₂ : ∀ g, ‖φ₂ g‖ ≤ C₂)
    (h1s : HasCompactSupport φ₁) (h2s : HasCompactSupport φ₂) :
    (nnrealUnits.truncationOp α s nnrealUnitsExpHaar (nnrealUnits.sharpCutoff Λ)
        (memLp_top_of_bound
          (nnrealUnits.isCutoff_sharpCutoff (ε := 0) hΛ le_rfl).measurable.aestronglyMeasurable 1
          (Eventually.of_forall
            (nnrealUnits.isCutoff_sharpCutoff (ε := 0) hΛ le_rfl).norm_le_one)) ∘L
      nnrealUnits.regularRepOp α s nnrealUnitsExpHaar (groupConv nnrealUnitsExpHaar φ₁ φ₂)
        (aestronglyMeasurable_groupConv nnrealUnitsExpHaar h1m h2m)
        (ModulatedGroup.weightedIntegrable_groupConv nnrealUnits α s nnrealUnitsExpHaar
          h1m h2m hC₁ hC₂ h1s h2s)).operatorTrace =
      groupConv nnrealUnitsExpHaar φ₁ φ₂ 1 * ((2 * Real.log Λ : ℝ) : ℂ) := by
  have htr := ModulatedGroup.operatorTrace_sharpCutoff_comp_regularRepOp_groupConv
    nnrealUnits α s nnrealUnitsExpHaar hΛ h1m h2m hC₁ hC₂ h1s h2s
  rw [htr, nnrealUnitsHaar_symmShell hΛ.le,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Real.log_nonneg hΛ.le))]

/-- **Nonzero trace for smooth cutoffs on `W_{[-α, α]}^{s,2}(ℝ>0)`**: for every `α, s : ℝ`,
parameters `Λ > 1`, `ε > 0` with `Λ⁻¹ + ε < Λ - ε`, and bump radii `0 < rIn < rOut`, there exists
a smooth `(Λ, ε)`-cutoff `ρ` on `ℝ>0` such that `M_ρ ∘ A_{ℝ>0}(β * β)` (with
`β = nnrealUnitsBump rIn rOut hrIn hlt`) is trace-class on `W_{[-α, α]}^{s,2}(ℝ>0)` with strictly
nonzero canonical trace. -/
theorem exists_smoothCutoff_operatorTrace_ne_zero_nnrealUnits (α s : ℝ)
    {Λ ε rIn rOut : ℝ} (hΛ : 1 < Λ) (hε : 0 < ε) (hgap : Λ⁻¹ + ε < Λ - ε)
    (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    ∃ (ρ : ℝ≥0ˣ → ℂ) (hρ : nnrealUnits.IsSmoothCutoff Λ ε ρ),
      (nnrealUnits.truncationOp α s nnrealUnitsExpHaar ρ
          (memLp_top_of_bound hρ.isCutoff.measurable.aestronglyMeasurable 1
            (Eventually.of_forall hρ.isCutoff.norm_le_one)) ∘L
        nnrealUnits.regularRepOp α s nnrealUnitsExpHaar
          (groupConv nnrealUnitsExpHaar
            (nnrealUnitsBump rIn rOut hrIn hlt) (nnrealUnitsBump rIn rOut hrIn hlt))
          (aestronglyMeasurable_groupConv nnrealUnitsExpHaar
            (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
            (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable)
          (ModulatedGroup.weightedIntegrable_groupConv nnrealUnits α s nnrealUnitsExpHaar
            (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
            (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
            (norm_nnrealUnitsBump_le_one hrIn hlt) (norm_nnrealUnitsBump_le_one hrIn hlt)
            (hasCompactSupport_nnrealUnitsBump hrIn hlt)
            (hasCompactSupport_nnrealUnitsBump hrIn hlt)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (nnrealUnits.HardySobolevSpace α s nnrealUnitsExpHaar)
          (nnrealUnits.HardySobolevSpace α s nnrealUnitsExpHaar)).finiteSubmodule) ∧
      (nnrealUnits.truncationOp α s nnrealUnitsExpHaar ρ
          (memLp_top_of_bound hρ.isCutoff.measurable.aestronglyMeasurable 1
            (Eventually.of_forall hρ.isCutoff.norm_le_one)) ∘L
        nnrealUnits.regularRepOp α s nnrealUnitsExpHaar
          (groupConv nnrealUnitsExpHaar
            (nnrealUnitsBump rIn rOut hrIn hlt) (nnrealUnitsBump rIn rOut hrIn hlt))
          (aestronglyMeasurable_groupConv nnrealUnitsExpHaar
            (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
            (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable)
          (ModulatedGroup.weightedIntegrable_groupConv nnrealUnits α s nnrealUnitsExpHaar
            (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
            (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
            (norm_nnrealUnitsBump_le_one hrIn hlt) (norm_nnrealUnitsBump_le_one hrIn hlt)
            (hasCompactSupport_nnrealUnitsBump hrIn hlt)
            (hasCompactSupport_nnrealUnitsBump hrIn hlt))).operatorTrace ≠ 0 := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  obtain ⟨ρ, hρ⟩ := nnrealUnits.exists_isSmoothCutoff hΛ hε hgap.le
  refine ⟨ρ, hρ, ?_, ?_⟩
  · exact ModulatedGroup.truncationOp_comp_regularRepOp_groupConv_mem_traceClass
      nnrealUnits α s nnrealUnitsExpHaar
      (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
      (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
      hρ.isCutoff.measurable.aestronglyMeasurable
      (norm_nnrealUnitsBump_le_one hrIn hlt) (norm_nnrealUnitsBump_le_one hrIn hlt)
      hρ.isCutoff.norm_le_one
      (hasCompactSupport_nnrealUnitsBump hrIn hlt) (hasCompactSupport_nnrealUnitsBump hrIn hlt)
      (hρ.isCutoff.hasCompactSupport hΛ_pos)
  · have htr := ModulatedGroup.operatorTrace_truncationOp_comp_regularRepOp_groupConv
      nnrealUnits α s nnrealUnitsExpHaar
      (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
      (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
      hρ.isCutoff.measurable.aestronglyMeasurable
      (norm_nnrealUnitsBump_le_one hrIn hlt) (norm_nnrealUnitsBump_le_one hrIn hlt)
      hρ.isCutoff.norm_le_one
      (hasCompactSupport_nnrealUnitsBump hrIn hlt) (hasCompactSupport_nnrealUnitsBump hrIn hlt)
      (hρ.isCutoff.hasCompactSupport hΛ_pos)
    rw [htr]
    refine mul_ne_zero ?_ (integral_ne_zero_of_isCutoff_nnrealUnits hΛ hε hgap hρ.isCutoff)
    rw [groupConv_one]
    intro h0
    have hpos := integral_mul_inv_nnrealUnitsBump_pos hrIn hlt
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-- **Necessity of truncation on `L²(ℝ>0, dx/x)`**: for any compactly supported logarithmic bump
`β = nnrealUnitsBump rIn rOut hrIn hlt` (`0 < rIn < rOut`), the untruncated convolution operator
`A_{ℝ>0}(β * β)` on `L²(ℝ>0, nnrealUnitsExpHaar)` is nonzero and therefore neither Hilbert–Schmidt
nor trace-class. -/
theorem regularRepOp_nnrealUnitsBump_not_isHilbertSchmidt_and_not_mem_traceClass
    {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    nnrealUnits.regularRepOp 0 0 nnrealUnitsExpHaar
        (groupConv nnrealUnitsExpHaar (nnrealUnitsBump rIn rOut hrIn hlt)
          (nnrealUnitsBump rIn rOut hrIn hlt))
        (aestronglyMeasurable_groupConv nnrealUnitsExpHaar
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable)
        (ModulatedGroup.weightedIntegrable_groupConv nnrealUnits 0 0 nnrealUnitsExpHaar
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (norm_nnrealUnitsBump_le_one hrIn hlt) (norm_nnrealUnitsBump_le_one hrIn hlt)
          (hasCompactSupport_nnrealUnitsBump hrIn hlt)
          (hasCompactSupport_nnrealUnitsBump hrIn hlt)) ≠ 0 ∧
      ¬ (nnrealUnits.regularRepOp 0 0 nnrealUnitsExpHaar
        (groupConv nnrealUnitsExpHaar (nnrealUnitsBump rIn rOut hrIn hlt)
          (nnrealUnitsBump rIn rOut hrIn hlt))
        (aestronglyMeasurable_groupConv nnrealUnitsExpHaar
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable)
        (ModulatedGroup.weightedIntegrable_groupConv nnrealUnits 0 0 nnrealUnitsExpHaar
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (norm_nnrealUnitsBump_le_one hrIn hlt) (norm_nnrealUnitsBump_le_one hrIn hlt)
          (hasCompactSupport_nnrealUnitsBump hrIn hlt)
          (hasCompactSupport_nnrealUnitsBump hrIn hlt))).IsHilbertSchmidt ∧
      nnrealUnits.regularRepOp 0 0 nnrealUnitsExpHaar
        (groupConv nnrealUnitsExpHaar (nnrealUnitsBump rIn rOut hrIn hlt)
          (nnrealUnitsBump rIn rOut hrIn hlt))
        (aestronglyMeasurable_groupConv nnrealUnitsExpHaar
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable)
        (ModulatedGroup.weightedIntegrable_groupConv nnrealUnits 0 0 nnrealUnitsExpHaar
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
          (norm_nnrealUnitsBump_le_one hrIn hlt) (norm_nnrealUnitsBump_le_one hrIn hlt)
          (hasCompactSupport_nnrealUnitsBump hrIn hlt)
          (hasCompactSupport_nnrealUnitsBump hrIn hlt)) ∉
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (nnrealUnits.HardySobolevSpace 0 0 nnrealUnitsExpHaar)
          (nnrealUnits.HardySobolevSpace 0 0 nnrealUnitsExpHaar)).finiteSubmodule := by
  set β := nnrealUnitsBump rIn rOut hrIn hlt
  have hβm : AEStronglyMeasurable β nnrealUnitsExpHaar :=
    (continuous_nnrealUnitsBump hrIn hlt).aestronglyMeasurable
  have hβb : ∀ g, ‖β g‖ ≤ 1 := norm_nnrealUnitsBump_le_one hrIn hlt
  have hβs : HasCompactSupport β := hasCompactSupport_nnrealUnitsBump hrIn hlt
  set h12m := aestronglyMeasurable_groupConv nnrealUnitsExpHaar hβm hβm
  set h12i := ModulatedGroup.weightedIntegrable_groupConv nnrealUnits 0 0 nnrealUnitsExpHaar
    hβm hβm hβb hβb hβs hβs
  set T := nnrealUnits.regularRepOp 0 0 nnrealUnitsExpHaar (groupConv nnrealUnitsExpHaar β β)
    h12m h12i
  have hT_ne : T ≠ 0 := by
    intro h0
    have htr := operatorTrace_sharpCutoff_nnrealUnits 0 0 (Λ := 2) one_lt_two
      hβm hβm hβb hβb hβs hβs
    change (nnrealUnits.truncationOp 0 0 nnrealUnitsExpHaar (nnrealUnits.sharpCutoff 2) _ ∘L
      T).operatorTrace = _ at htr
    rw [h0, ContinuousLinearMap.comp_zero, ContinuousLinearMap.operatorTrace_zero] at htr
    rcases mul_eq_zero.mp htr.symm with hconv | hlog
    · rw [groupConv_one] at hconv
      have hpos := integral_mul_inv_nnrealUnitsBump_pos hrIn hlt
      rw [hconv, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    · exact (mul_pos zero_lt_two (Real.log_pos one_lt_two)).ne' (Complex.ofReal_eq_zero.mp hlog)
  set U := nnrealUnits.hardySobolevToL2 0 0 nnrealUnitsExpHaar
  set S : Lp ℂ 2 nnrealUnitsExpHaar →L[ℂ] Lp ℂ 2 nnrealUnitsExpHaar :=
    U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L U.symm.toLinearIsometry.toContinuousLinearMap
  have hS_ne : S ≠ 0 := by
    intro hS0
    apply hT_ne
    ext1 ψ
    have h := DFunLike.congr_fun hS0 (U ψ)
    simp only [S, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
      zero_apply] at h
    exact U.injective (by simpa using h)
  have hS_comm : ∀ g : ℝ≥0ˣ,
      S ∘L (Lp.leftTranslation nnrealUnitsExpHaar 2 ℂ g).toLinearIsometry.toContinuousLinearMap =
        (Lp.leftTranslation nnrealUnitsExpHaar 2 ℂ g).toLinearIsometry.toContinuousLinearMap ∘L
          S := by
    intro g
    ext1 f
    simp only [S, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    have hU_reg : U.symm (Lp.leftTranslation nnrealUnitsExpHaar 2 ℂ g f) =
        nnrealUnits.regularRep 0 0 nnrealUnitsExpHaar g (U.symm f) := by
      apply U.injective
      rw [LinearIsometryEquiv.apply_symm_apply, nnrealUnits.hardySobolevToL2_zero_zero_regularRep,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hU_reg]
    have hcomm := DFunLike.congr_fun
      (nnrealUnits.regularRep_comp_regularRepOp 0 0 nnrealUnitsExpHaar h12m h12i g) (U.symm f)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [← hcomm, nnrealUnits.hardySobolevToL2_zero_zero_regularRep]
  refine ⟨hT_ne, ?_, ?_⟩
  · intro hHS
    exact nnrealUnits.not_isHilbertSchmidt_of_commute_leftTranslation nnrealUnitsExpHaar hS_ne
      hS_comm ((PaperLib.ContinuousLinearMap.isHilbertSchmidt_conj_linearIsometryEquiv_iff
        U T).mpr hHS)
  · intro hTC
    exact nnrealUnits.not_mem_traceClass_of_commute_leftTranslation nnrealUnitsExpHaar hS_ne hS_comm
      ((PaperLib.ContinuousLinearMap.mem_traceClass_conj_linearIsometryEquiv_iff U T).mpr hTC)

end NNRealUnitsExamples

end MeasureTheory

end PaperLib
