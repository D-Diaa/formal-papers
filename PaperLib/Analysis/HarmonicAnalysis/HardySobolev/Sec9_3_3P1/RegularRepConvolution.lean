/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_3_3P1.HardySobolevSpace
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular

/-!
# Integrated Regular Representation Operators $A_G(\varphi)$ on $W_{[-\alpha, \alpha]}^{s,2}(G)$

Let $(G, |\cdot|_G, \tau)$ be an $\mathbb{R}_{>0}$-modulated Hausdorff locally compact abelian group
with left- and inversion-invariant locally finite inner-regular Borel measure $\mu$ (in particular,
any regular Haar measure). For any measurable kernel $\varphi : G \to \mathbb{C}$ satisfying the
weighted $L^1$ condition
$$
  \int_G |\varphi(g)| \sqrt{w_{\alpha, |s|}(g)}\,d\mu(g) < \infty
$$
(in particular, every bounded measurable compactly supported function $\varphi$), this module
constructs the integrated regular representation operator
$$
  A_G(\varphi) : W_{[-\alpha, \alpha]}^{s,2}(G) \to_L W_{[-\alpha, \alpha]}^{s,2}(G), \qquad
  A_G(\varphi)\psi := \int_G \varphi(g)\,\rho_G(g)\psi\,d\mu(g),
$$
and establishes its operator norm estimate, pointwise convolution representation
$(A_G(\varphi)\psi)(x) = \int_G \varphi(g)\,\psi(g^{-1}x)\,d\mu(g) =
  \int_G \varphi(xy^{-1})\,\psi(y)\,d\mu(y)$,
representation-algebra multiplicativity $A_G(\varphi_1) \circ A_G(\varphi_2) =
  A_G(\varphi_1 *_\mu \varphi_2)$,
commutation with $\rho_G(h)$, unitary conjugation to an integral operator on $L^2(G, \mu)$,
exact bridge to `MeasureTheory.Lp.convolutionL` at $\alpha = s = 0$, and $L^2$-adjoint identity
$A_G(\varphi)^\dagger = A_G(\varphi^*)$.

## Main declarations

- `MeasureTheory.groupConv`: pointwise group convolution
  `(groupConv μ φ₁ φ₂) x = ∫ g, φ₁ g * φ₂ (g⁻¹ * x) ∂μ`, with compact-support, boundedness,
  measurability, and evaluation-at-$1$ lemmas.
- `MeasureTheory.ModulatedGroup.one_le_hardySobolevWeight_abs`,
  `MeasureTheory.ModulatedGroup.weightedIntegrable_of_bounded_hasCompactSupport`: uniform lower
  bound $w_{\alpha, |s|} \ge 1$ and weighted $L^1$ integrability of bounded compactly supported
  measurable functions.
- `MeasureTheory.ModulatedGroup.integrable_smul_regularRep`,
  `MeasureTheory.ModulatedGroup.regularRepOp`,
  `MeasureTheory.ModulatedGroup.regularRepOp_apply`,
  `MeasureTheory.ModulatedGroup.norm_regularRepOp_le`: the integrated regular representation
  operator $A_G(\varphi)$ on $W_{[-\alpha, \alpha]}^{s,2}(G)$ and its Peetre-weighted $L^1$ norm
  bound.
- `MeasureTheory.ModulatedGroup.regularRep_comp_regularRepOp`,
  `MeasureTheory.ModulatedGroup.regularRepOp_comp_regularRepOp`: translation equivariance and
  convolution multiplicativity
  $A_G(\varphi_1) \circ A_G(\varphi_2) = A_G(\varphi_1 *_\mu \varphi_2)$.
- `MeasureTheory.ModulatedGroup.coeFn_regularRepOp`,
  `MeasureTheory.ModulatedGroup.coeFn_regularRepOp_mul_inv`,
  `MeasureTheory.ModulatedGroup.hardySobolevToL2_regularRepOp_ae`: pointwise convolution
  formula and unitary conjugation to $L^2(G, \mu)$.
- `MeasureTheory.ModulatedGroup.hardySobolevToL2_zero_zero_regularRepOp`,
  `MeasureTheory.ModulatedGroup.adjoint_regularRepOp_zero_zero`: bridge to `Lp.convolutionL` and
  $L^2$-adjoint formula at $\alpha = s = 0$.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal ComplexInnerProductSpace InnerProduct

namespace MeasureTheory

/-! ### Shear measure-preserving maps and pointwise group convolution -/

section GroupConv

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
/-- The shear homeomorphism `(x, y) ↦ (x * y⁻¹, y)` on `G × G`. -/
def shearMulInvHomeomorph : G × G ≃ₜ G × G where
  toFun p := (p.1 * p.2⁻¹, p.2)
  invFun p := (p.1 * p.2, p.2)
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  continuous_toFun := (continuous_fst.mul continuous_snd.inv).prodMk continuous_snd
  continuous_invFun := (continuous_fst.mul continuous_snd).prodMk continuous_snd

omit [MeasurableSpace G] [BorelSpace G] in
@[simp]
theorem shearMulInvHomeomorph_apply (p : G × G) :
    shearMulInvHomeomorph p = (p.1 * p.2⁻¹, p.2) := by
  unfold shearMulInvHomeomorph; rfl

omit [MeasurableSpace G] [BorelSpace G] in
@[simp]
theorem shearMulInvHomeomorph_symm_apply (p : G × G) :
    shearMulInvHomeomorph.symm p = (p.1 * p.2, p.2) := by
  unfold shearMulInvHomeomorph; rfl

/-- The shear `(x, y) ↦ (x * y⁻¹, y)` preserves the product measure `μ.prod μ` for any
left-invariant $\sigma$-finite Borel measure `μ` on a second-countable commutative topological
group `G`. -/
theorem measurePreserving_shearMulInv [SecondCountableTopology G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [SigmaFinite μ] :
    MeasurePreserving (shearMulInvHomeomorph (G := G)) (μ.prod μ) (μ.prod μ) := by
  refine ⟨shearMulInvHomeomorph.continuous.measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply shearMulInvHomeomorph.continuous.measurable hs]
  have hmeas_ind : AEMeasurable
      (fun p : G × G ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 * p.2⁻¹, p.2)) (μ.prod μ) :=
    ((measurable_const.indicator hs).comp shearMulInvHomeomorph.continuous.measurable).aemeasurable
  have h1 : (μ.prod μ) (shearMulInvHomeomorph ⁻¹' s) =
      ∫⁻ p : G × G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 * p.2⁻¹, p.2) ∂(μ.prod μ) := by
    rw [← lintegral_indicator_one (hs.preimage shearMulInvHomeomorph.continuous.measurable)]
    refine lintegral_congr fun p ↦ ?_
    change (shearMulInvHomeomorph ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p =
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (shearMulInvHomeomorph p)
    by_cases hp : shearMulInvHomeomorph p ∈ s
    · rw [Set.indicator_of_mem (show p ∈ shearMulInvHomeomorph ⁻¹' s from hp),
        Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (show p ∉ shearMulInvHomeomorph ⁻¹' s from hp),
        Set.indicator_of_notMem hp]
  rw [h1, lintegral_prod_symm _ hmeas_ind]
  have hinner : ∀ y : G,
      ∫⁻ x : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x * y⁻¹, y) ∂μ =
        ∫⁻ x : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ := fun y ↦
    lintegral_mul_right_eq_self (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) y⁻¹
  simp_rw [hinner]
  rw [← lintegral_prod_symm _ (measurable_const.indicator hs).aemeasurable]
  exact lintegral_indicator_one hs

omit [MeasurableSpace G] [BorelSpace G] in
/-- The shear homeomorphism `(x, y) ↦ (x, x * y⁻¹)` on `G × G` (an involution on abelian `G`). -/
def shearFstMulInvHomeomorph : G × G ≃ₜ G × G where
  toFun p := (p.1, p.1 * p.2⁻¹)
  invFun p := (p.1, p.1 * p.2⁻¹)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk (continuous_fst.mul continuous_snd.inv)
  continuous_invFun := continuous_fst.prodMk (continuous_fst.mul continuous_snd.inv)

omit [MeasurableSpace G] [BorelSpace G] in
@[simp]
theorem shearFstMulInvHomeomorph_apply (p : G × G) :
    shearFstMulInvHomeomorph p = (p.1, p.1 * p.2⁻¹) := by
  unfold shearFstMulInvHomeomorph; rfl

/-- The shear `(x, y) ↦ (x, x * y⁻¹)` preserves `μ.prod μ` for any left- and inversion-invariant
$\sigma$-finite Borel measure `μ` on a second-countable commutative topological group `G`. -/
theorem measurePreserving_shearFstMulInv [SecondCountableTopology G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [SigmaFinite μ] :
    MeasurePreserving (shearFstMulInvHomeomorph (G := G)) (μ.prod μ) (μ.prod μ) := by
  refine ⟨shearFstMulInvHomeomorph.continuous.measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply shearFstMulInvHomeomorph.continuous.measurable hs]
  have hmeas_ind : AEMeasurable
      (fun p : G × G ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, p.1 * p.2⁻¹)) (μ.prod μ) :=
    ((measurable_const.indicator hs).comp
      shearFstMulInvHomeomorph.continuous.measurable).aemeasurable
  have h1 : (μ.prod μ) (shearFstMulInvHomeomorph ⁻¹' s) =
      ∫⁻ p : G × G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, p.1 * p.2⁻¹) ∂(μ.prod μ) := by
    rw [← lintegral_indicator_one (hs.preimage shearFstMulInvHomeomorph.continuous.measurable)]
    refine lintegral_congr fun p ↦ ?_
    change (shearFstMulInvHomeomorph ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p =
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (shearFstMulInvHomeomorph p)
    by_cases hp : shearFstMulInvHomeomorph p ∈ s
    · rw [Set.indicator_of_mem (show p ∈ shearFstMulInvHomeomorph ⁻¹' s from hp),
        Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (show p ∉ shearFstMulInvHomeomorph ⁻¹' s from hp),
        Set.indicator_of_notMem hp]
  rw [h1, lintegral_prod _ hmeas_ind]
  have hinner : ∀ x : G,
      ∫⁻ y : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, x * y⁻¹) ∂μ =
        ∫⁻ y : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ := fun x ↦ by
    calc ∫⁻ y : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, x * y⁻¹) ∂μ
        = ∫⁻ y : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, x * y) ∂μ :=
          lintegral_inv_eq_self (fun y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, x * y))
      _ = ∫⁻ y : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ :=
          lintegral_mul_left_eq_self (fun y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) x
  simp_rw [hinner]
  rw [← lintegral_prod _ (measurable_const.indicator hs).aemeasurable]
  exact lintegral_indicator_one hs

omit [MeasurableSpace G] [BorelSpace G] in
/-- The shear homeomorphism `(g, h) ↦ (g, g⁻¹ * h)` on `G × G`. -/
def shearFstInvMulHomeomorph : G × G ≃ₜ G × G where
  toFun p := (p.1, p.1⁻¹ * p.2)
  invFun p := (p.1, p.1 * p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_fst.mul continuous_snd)

/-- The shear `(g, h) ↦ (g, g⁻¹ * h)` preserves `μ.prod μ`. -/
theorem measurePreserving_shearFstInvMul [SecondCountableTopology G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [SigmaFinite μ] :
    MeasurePreserving (shearFstInvMulHomeomorph (G := G)) (μ.prod μ) (μ.prod μ) := by
  refine ⟨shearFstInvMulHomeomorph.continuous.measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply shearFstInvMulHomeomorph.continuous.measurable hs]
  have hmeas_ind : AEMeasurable
      (fun p : G × G ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, p.1⁻¹ * p.2)) (μ.prod μ) :=
    ((measurable_const.indicator hs).comp
      shearFstInvMulHomeomorph.continuous.measurable).aemeasurable
  have h1 : (μ.prod μ) (shearFstInvMulHomeomorph ⁻¹' s) =
      ∫⁻ p : G × G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, p.1⁻¹ * p.2) ∂(μ.prod μ) := by
    rw [← lintegral_indicator_one (hs.preimage shearFstInvMulHomeomorph.continuous.measurable)]
    refine lintegral_congr fun p ↦ ?_
    change (shearFstInvMulHomeomorph ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p =
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (shearFstInvMulHomeomorph p)
    by_cases hp : shearFstInvMulHomeomorph p ∈ s
    · rw [Set.indicator_of_mem (show p ∈ shearFstInvMulHomeomorph ⁻¹' s from hp),
        Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (show p ∉ shearFstInvMulHomeomorph ⁻¹' s from hp),
        Set.indicator_of_notMem hp]
  rw [h1, lintegral_prod _ hmeas_ind]
  have hinner : ∀ x : G,
      ∫⁻ y : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, x⁻¹ * y) ∂μ =
        ∫⁻ y : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ := fun x ↦
    lintegral_mul_left_eq_self (fun y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) x⁻¹
  simp_rw [hinner]
  rw [← lintegral_prod _ (measurable_const.indicator hs).aemeasurable]
  exact lintegral_indicator_one hs

/-- If `φ : G → ℂ` is a.e. strongly measurable for `μ`, then `(x, y) ↦ φ (x * y⁻¹)` is a.e.
strongly measurable for `μ.prod μ`. -/
theorem aestronglyMeasurable_mul_inv [SecondCountableTopology G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [SigmaFinite μ]
    {φ : G → ℂ} (hφ : AEStronglyMeasurable φ μ) :
    AEStronglyMeasurable (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (μ.prod μ) :=
  hφ.comp_fst.comp_measurePreserving (measurePreserving_shearMulInv μ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Pointwise group convolution `(φ₁ *ₘ φ₂)(x) = ∫ g, φ₁ g * φ₂ (g⁻¹ * x) ∂μ`. -/
@[expose] def groupConv (μ : Measure G) (φ₁ φ₂ : G → ℂ) (x : G) : ℂ :=
  ∫ g, φ₁ g * φ₂ (g⁻¹ * x) ∂μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Definitional formula for `MeasureTheory.groupConv`. -/
theorem groupConv_def (μ : Measure G) (φ₁ φ₂ : G → ℂ) (x : G) :
    groupConv μ φ₁ φ₂ x = ∫ g, φ₁ g * φ₂ (g⁻¹ * x) ∂μ := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Evaluation of `groupConv μ φ₁ φ₂` at the identity element `1 ∈ G`. -/
@[simp]
theorem groupConv_one (μ : Measure G) (φ₁ φ₂ : G → ℂ) :
    groupConv μ φ₁ φ₂ 1 = ∫ g, φ₁ g * φ₂ g⁻¹ ∂μ := by
  simp [groupConv]

/-- Equivalent form of `groupConv` obtained by substituting `y = g⁻¹ * x`. -/
theorem groupConv_eq_mul_inv (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (φ₁ φ₂ : G → ℂ) (x : G) :
    groupConv μ φ₁ φ₂ x = ∫ y, φ₁ (x * y⁻¹) * φ₂ y ∂μ := by
  unfold groupConv
  calc ∫ g, φ₁ g * φ₂ (g⁻¹ * x) ∂μ
      = ∫ g, φ₁ (x * g) * φ₂ ((x * g)⁻¹ * x) ∂μ :=
        (integral_mul_left_eq_self (fun g ↦ φ₁ g * φ₂ (g⁻¹ * x)) x).symm
    _ = ∫ g, φ₁ (x * g) * φ₂ g⁻¹ ∂μ := by
        refine integral_congr_ae (.of_forall fun g ↦ ?_)
        dsimp only
        have h : (x * g)⁻¹ * x = g⁻¹ := by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        rw [h]
    _ = ∫ y, φ₁ (x * y⁻¹) * φ₂ y ∂μ := by
        simpa [inv_inv] using integral_inv_eq_self (fun y ↦ φ₁ (x * y⁻¹) * φ₂ y) μ

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- `groupConv μ φ₁ φ₂` vanishes outside `(tsupport φ₁) * (tsupport φ₂)`. -/
theorem groupConv_eq_zero_of_notMem_mul (μ : Measure G) {φ₁ φ₂ : G → ℂ} {x : G}
    (hx : x ∉ (fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₁ ×ˢ tsupport φ₂)) :
    groupConv μ φ₁ φ₂ x = 0 := by
  unfold groupConv
  have hzero : ∀ g : G, φ₁ g * φ₂ (g⁻¹ * x) = 0 := fun g ↦ by
    by_cases h1 : g ∈ tsupport φ₁
    · by_cases h2 : g⁻¹ * x ∈ tsupport φ₂
      · exfalso
        exact hx ⟨(g, g⁻¹ * x), ⟨h1, h2⟩, mul_inv_cancel_left g x⟩
      · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
  simp [hzero]

omit [BorelSpace G] in
/-- If `φ₁` and `φ₂` have compact supports on a Hausdorff group `G`, then the topological support
of `groupConv μ φ₁ φ₂` is contained in the compact product `(tsupport φ₁) * (tsupport φ₂)`. -/
theorem tsupport_groupConv_subset [T2Space G] (μ : Measure G) {φ₁ φ₂ : G → ℂ}
    (h1 : HasCompactSupport φ₁) (h2 : HasCompactSupport φ₂) :
    tsupport (groupConv μ φ₁ φ₂) ⊆
      (fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₁ ×ˢ tsupport φ₂) := by
  have hcomp : IsCompact ((fun p : G × G ↦ p.1 * p.2) '' (tsupport φ₁ ×ˢ tsupport φ₂)) :=
    (h1.prod h2).image (continuous_fst.mul continuous_snd)
  refine closure_minimal (fun x hx ↦ ?_) hcomp.isClosed
  by_contra hnot
  exact hx (groupConv_eq_zero_of_notMem_mul μ hnot)

omit [BorelSpace G] in
/-- Convolution of two compactly supported functions has compact support. -/
theorem hasCompactSupport_groupConv [T2Space G] (μ : Measure G) {φ₁ φ₂ : G → ℂ}
    (h1 : HasCompactSupport φ₁) (h2 : HasCompactSupport φ₂) :
    HasCompactSupport (groupConv μ φ₁ φ₂) :=
  ((h1.prod h2).image (continuous_fst.mul continuous_snd)).of_isClosed_subset isClosed_closure
    (tsupport_groupConv_subset μ h1 h2)

omit [IsTopologicalGroup G] in
/-- Uniform pointwise bound on `groupConv μ φ₁ φ₂` for bounded compactly supported functions. -/
theorem norm_groupConv_le [T2Space G] (μ : Measure G) [IsLocallyFiniteMeasure μ] {φ₁ φ₂ : G → ℂ}
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hb₁ : ∀ g, ‖φ₁ g‖ ≤ C₁)
    (hb₂ : ∀ g, ‖φ₂ g‖ ≤ C₂) (h1 : HasCompactSupport φ₁) (x : G) :
    ‖groupConv μ φ₁ φ₂ x‖ ≤ C₁ * C₂ * (μ (tsupport φ₁)).toReal := by
  unfold groupConv
  have hfin : μ (tsupport φ₁) ≠ ⊤ := h1.measure_lt_top.ne
  have hdom : Integrable ((tsupport φ₁).indicator fun _ ↦ C₁ * C₂) μ :=
    (integrableOn_const (hs := hfin)).integrable_indicator h1.isClosed.measurableSet
  calc ‖∫ g, φ₁ g * φ₂ (g⁻¹ * x) ∂μ‖
      ≤ ∫ g, ‖φ₁ g * φ₂ (g⁻¹ * x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g, (tsupport φ₁).indicator (fun _ ↦ C₁ * C₂) g ∂μ := by
        by_cases hint : Integrable (fun g ↦ ‖φ₁ g * φ₂ (g⁻¹ * x)‖) μ
        · refine integral_mono hint hdom fun g ↦ ?_
          by_cases hg : g ∈ tsupport φ₁
          · rw [Set.indicator_of_mem hg, norm_mul]
            exact mul_le_mul (hb₁ g) (hb₂ _) (norm_nonneg _) hC₁
          · rw [Set.indicator_of_notMem hg, image_eq_zero_of_notMem_tsupport hg, zero_mul,
              norm_zero]
        · rw [integral_undef hint]
          exact integral_nonneg fun g ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hC₁ hC₂) g
    _ = C₁ * C₂ * (μ (tsupport φ₁)).toReal := by
        rw [integral_indicator_const _ h1.isClosed.measurableSet, smul_eq_mul, mul_comm,
          Measure.real_def]

/-- `groupConv μ φ₁ φ₂` is a.e. strongly measurable whenever `φ₁` and `φ₂` are a.e. strongly
measurable and `μ` is left-invariant and $\sigma$-finite. -/
theorem aestronglyMeasurable_groupConv [SecondCountableTopology G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [SigmaFinite μ]
    {φ₁ φ₂ : G → ℂ} (h1 : AEStronglyMeasurable φ₁ μ) (h2 : AEStronglyMeasurable φ₂ μ) :
    AEStronglyMeasurable (groupConv μ φ₁ φ₂) μ := by
  have hprod : AEStronglyMeasurable (fun p : G × G ↦ φ₁ p.2 * φ₂ (p.2⁻¹ * p.1)) (μ.prod μ) := by
    have h1' : AEStronglyMeasurable (fun p : G × G ↦ φ₁ p.2) (μ.prod μ) := h1.comp_snd
    have h2' : AEStronglyMeasurable (fun p : G × G ↦ φ₂ (p.2⁻¹ * p.1)) (μ.prod μ) := by
      have heq : (fun p : G × G ↦ φ₂ (p.2⁻¹ * p.1)) = fun p : G × G ↦ φ₂ (p.1 * p.2⁻¹) := by
        funext p; rw [mul_comm]
      rw [heq]
      exact aestronglyMeasurable_mul_inv μ h2
    exact h1'.mul h2'
  exact hprod.integral_prod_right'

end GroupConv

namespace ModulatedGroup

section RegularRepOp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : ModulatedGroup G)
  [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
/-- The Hardy–Sobolev weight with nonnegative Sobolev exponent `|s|` is everywhere at least `1`. -/
theorem one_le_hardySobolevWeight_abs (α s : ℝ) (g : G) :
    1 ≤ M.hardySobolevWeight α |s| g := by
  rw [hardySobolevWeight_def]
  have h1 : 1 ≤ max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) := by
    have hpos := M.normReal_pos g
    have hprod : M.normReal g ^ (-2 * α) * M.normReal g ^ (2 * α) = 1 := by
      rw [← Real.rpow_add hpos, show (-2 * α + 2 * α : ℝ) = 0 by ring, Real.rpow_zero]
    rcases le_or_gt 1 (M.normReal g ^ (2 * α)) with hge | hlt
    · exact hge.trans (le_max_right _ _)
    · have hgt : 1 ≤ M.normReal g ^ (-2 * α) := by
        have hp : 0 < M.normReal g ^ (2 * α) := Real.rpow_pos_of_pos hpos _
        nlinarith
      exact hgt.trans (le_max_left _ _)
  have h2 : 1 ≤ (1 + (M.logNorm g) ^ 2) ^ (|s| / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg (M.logNorm g)]) (by positivity)
  nlinarith

/-- Any bounded a.e. strongly measurable compactly supported function `φ : G → ℂ` satisfies the
weighted $L^1$ integrability condition `Integrable (fun g ↦ ‖φ g‖ * √(w_{α, |s|}(g))) μ`. -/
theorem weightedIntegrable_of_bounded_hasCompactSupport (α s : ℝ) (μ : Measure G)
    [IsLocallyFiniteMeasure μ] {φ : G → ℂ} (hφ_meas : AEStronglyMeasurable φ μ)
    {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (hsupp : HasCompactSupport φ) :
    Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ := by
  obtain ⟨_, Cw, _, _, hCw⟩ :=
    M.exists_bounds_hardySobolevWeight_of_isCompact α |s| hsupp
  have hfin : μ (tsupport φ) ≠ ⊤ := hsupp.measure_lt_top.ne
  have hdom : Integrable ((tsupport φ).indicator fun _ ↦ max C 0 * √Cw) μ :=
    (integrableOn_const (hs := hfin)).integrable_indicator hsupp.isClosed.measurableSet
  refine hdom.mono' (hφ_meas.norm.mul
    (M.continuous_hardySobolevWeight α |s|).sqrt.aestronglyMeasurable)
    (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  by_cases hg : g ∈ tsupport φ
  · rw [Set.indicator_of_mem hg]
    exact mul_le_mul ((hC g).trans (le_max_left C 0)) (Real.sqrt_le_sqrt (hCw g hg).2)
      (Real.sqrt_nonneg _) (le_max_right C 0)
  · rw [Set.indicator_of_notMem hg, image_eq_zero_of_notMem_tsupport hg, norm_zero, zero_mul]

omit [BorelSpace G] in
/-- The weighted $L^1$ condition implies ordinary `Integrable φ μ`. -/
theorem integrable_of_weightedIntegrable {α s : ℝ} {μ : Measure G} {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ) :
    Integrable φ μ := by
  refine hφ_int.mono' hφ_meas (Eventually.of_forall fun g ↦ ?_)
  have hge : 1 ≤ √(M.hardySobolevWeight α |s| g) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (M.one_le_hardySobolevWeight_abs α s g)
  nlinarith [norm_nonneg (φ g)]

/-- The integrand `g ↦ φ g • M.regularRep α s μ g ψ` is Bochner-integrable in
`W_{[-α, α]}^{s,2}(G)`. -/
theorem integrable_smul_regularRep (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (ψ : M.HardySobolevSpace α s μ) :
    Integrable (fun g ↦ φ g • M.regularRep α s μ g ψ) μ := by
  have hL1 : Integrable φ μ := M.integrable_of_weightedIntegrable hφ_meas hφ_int
  have hmeas : AEStronglyMeasurable (fun g ↦ φ g • M.regularRep α s μ g ψ) μ :=
    hL1.aefinStronglyMeasurable.aestronglyMeasurable_smul (M.continuous_regularRep_apply α s μ ψ)
  refine (hφ_int.const_mul ((2 : ℝ) ^ (|s| / 4) * ‖ψ‖)).mono' hmeas
    (Eventually.of_forall fun g ↦ ?_)
  rw [norm_smul]
  have hreg := M.norm_regularRep_apply_le α s μ g ψ
  have hmul : ‖φ g‖ * ‖M.regularRep α s μ g ψ‖ ≤
      ‖φ g‖ * ((2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| g) * ‖ψ‖) :=
    mul_le_mul_of_nonneg_left hreg (norm_nonneg _)
  linarith

/-- Norm bound for the Bochner integral defining `regularRepOp`. -/
private theorem norm_integral_smul_regularRep_le (α s : ℝ) (μ : Measure G)
    [μ.IsMulLeftInvariant] {φ : G → ℂ}
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (ψ : M.HardySobolevSpace α s μ) :
    ‖∫ g, φ g • M.regularRep α s μ g ψ ∂μ‖ ≤
      ((2 : ℝ) ^ (|s| / 4) * ∫ g, ‖φ g‖ * √(M.hardySobolevWeight α |s| g) ∂μ) * ‖ψ‖ := by
  have hrhs : ((2 : ℝ) ^ (|s| / 4) * ∫ g, ‖φ g‖ * √(M.hardySobolevWeight α |s| g) ∂μ) * ‖ψ‖ =
      ∫ g, ((2 : ℝ) ^ (|s| / 4) * ‖ψ‖) *
        (‖φ g‖ * √(M.hardySobolevWeight α |s| g)) ∂μ := by
    rw [integral_const_mul]; ring
  rw [hrhs]
  refine norm_integral_le_of_norm_le (hφ_int.const_mul _) (Eventually.of_forall fun g ↦ ?_)
  rw [norm_smul]
  have hreg := M.norm_regularRep_apply_le α s μ g ψ
  have hmul : ‖φ g‖ * ‖M.regularRep α s μ g ψ‖ ≤
      ‖φ g‖ * ((2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| g) * ‖ψ‖) :=
    mul_le_mul_of_nonneg_left hreg (norm_nonneg _)
  linarith

/-- **Integrated regular representation operator** $A_G(\varphi)$ on
$W_{[-\alpha, \alpha]}^{s,2}(G)$, defined by the Bochner integral
$A_G(\varphi)\psi = \int_G \varphi(g)\,\rho_G(g)\psi\,d\mu(g)$. -/
def regularRepOp (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (φ : G → ℂ) (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ) :
    M.HardySobolevSpace α s μ →L[ℂ] M.HardySobolevSpace α s μ :=
  LinearMap.mkContinuous
    { toFun ψ := ∫ g, φ g • M.regularRep α s μ g ψ ∂μ
      map_add' ψ₁ ψ₂ := by
        simp_rw [map_add, smul_add]
        exact integral_add (M.integrable_smul_regularRep α s μ hφ_meas hφ_int ψ₁)
          (M.integrable_smul_regularRep α s μ hφ_meas hφ_int ψ₂)
      map_smul' c ψ := by
        simp only [RingHom.id_apply, map_smul, smul_comm (φ _) c]
        exact integral_smul c _ }
    ((2 : ℝ) ^ (|s| / 4) * ∫ g, ‖φ g‖ * √(M.hardySobolevWeight α |s| g) ∂μ)
    (M.norm_integral_smul_regularRep_le α s μ hφ_int)

/-- Defining Bochner integral formula for `MeasureTheory.ModulatedGroup.regularRepOp`. -/
theorem regularRepOp_apply (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (ψ : M.HardySobolevSpace α s μ) :
    M.regularRepOp α s μ φ hφ_meas hφ_int ψ =
      ∫ g, φ g • M.regularRep α s μ g ψ ∂μ := by
  unfold regularRepOp
  rfl

/-- Operator norm bound for `A_G(φ)` on `W_{[-α, α]}^{s,2}(G)`. -/
theorem norm_regularRepOp_le (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ) :
    ‖M.regularRepOp α s μ φ hφ_meas hφ_int‖ ≤
      (2 : ℝ) ^ (|s| / 4) * ∫ g, ‖φ g‖ * √(M.hardySobolevWeight α |s| g) ∂μ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))) _

/-- Pointwise norm bound for `A_G(φ) ψ`. -/
theorem norm_regularRepOp_apply_le (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (ψ : M.HardySobolevSpace α s μ) :
    ‖M.regularRepOp α s μ φ hφ_meas hφ_int ψ‖ ≤
      ((2 : ℝ) ^ (|s| / 4) * ∫ g, ‖φ g‖ * √(M.hardySobolevWeight α |s| g) ∂μ) * ‖ψ‖ :=
  M.norm_integral_smul_regularRep_le α s μ hφ_int ψ

/-- `A_G(φ)` depends only on the `μ`-almost-everywhere equivalence class of `φ`. -/
theorem regularRepOp_congr_ae (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ₁ φ₂ : G → ℂ}
    (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (h1i : Integrable (fun g ↦ ‖φ₁ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (h2i : Integrable (fun g ↦ ‖φ₂ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (h : φ₁ =ᵐ[μ] φ₂) :
    M.regularRepOp α s μ φ₁ h1m h1i = M.regularRepOp α s μ φ₂ h2m h2i := by
  ext1 ψ
  rw [regularRepOp_apply, regularRepOp_apply]
  refine integral_congr_ae ?_
  filter_upwards [h] with g hg
  rw [hg]

/-- `A_G(φ)` commutes with the regular representation `ρ_G(h)` on `W_{[-α, α]}^{s,2}(G)`. -/
theorem regularRep_comp_regularRepOp (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ) (h : G) :
    M.regularRep α s μ h ∘L M.regularRepOp α s μ φ hφ_meas hφ_int =
      M.regularRepOp α s μ φ hφ_meas hφ_int ∘L M.regularRep α s μ h := by
  ext1 ψ
  simp only [ContinuousLinearMap.comp_apply, regularRepOp_apply]
  have hcomm := (M.regularRep α s μ h).integral_comp_comm
    (M.integrable_smul_regularRep α s μ hφ_meas hφ_int ψ)
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [map_smul]
  congr 1
  have h1 := DFunLike.congr_fun (M.regularRep_mul α s μ h g) ψ
  have h2 := DFunLike.congr_fun (M.regularRep_mul α s μ g h) ψ
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [← h1, mul_comm h g, h2]

/-- **Bridge at `α = 0, s = 0`**: `hardySobolevToL2 0 0 μ` intertwines `regularRepOp 0 0 μ φ`
with `MeasureTheory.Lp.convolutionL μ 2` on `L²(G, μ)`. -/
theorem hardySobolevToL2_zero_zero_regularRepOp (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight 0 |(0 : ℝ)| g)) μ)
    (ψ : M.HardySobolevSpace 0 0 μ) :
    M.hardySobolevToL2 0 0 μ (M.regularRepOp 0 0 μ φ hφ_meas hφ_int ψ) =
      Lp.convolutionL μ 2 ENNReal.ofNat_ne_top
        ((M.integrable_of_weightedIntegrable hφ_meas hφ_int).toL1 φ)
        (M.hardySobolevToL2 0 0 μ ψ) := by
  rw [regularRepOp_apply, Lp.convolutionL_toL1]
  have hcomm :=
    (M.hardySobolevToL2 0 0 μ).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
      (M.integrable_smul_regularRep 0 0 μ hφ_meas hφ_int ψ)
  change (M.hardySobolevToL2 0 0 μ).toLinearIsometry.toContinuousLinearMap
      (∫ g, φ g • M.regularRep 0 0 μ g ψ ∂μ) = _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  change M.hardySobolevToL2 0 0 μ (φ g • M.regularRep 0 0 μ g ψ) = _
  rw [map_smul, M.hardySobolevToL2_zero_zero_regularRep]

/-- **Weighted integral kernel representation of `U ∘ A_G(φ) ∘ U⁻¹` on `L²(G, μ)`**, proved via
Schur's test (`TauCeti.integralOperatorLp`) and Fubini's theorem. -/
theorem hardySobolevToL2_regularRepOp_ae [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (ψ : M.HardySobolevSpace α s μ) :
    M.hardySobolevToL2 α s μ (M.regularRepOp α s μ φ hφ_meas hφ_int ψ) =ᵐ[μ]
      fun x ↦ ∫ y,
        ((√(M.hardySobolevWeight α s x / M.hardySobolevWeight α s y) : ℝ) : ℂ) *
          φ (x * y⁻¹) * (M.hardySobolevToL2 α s μ ψ) y ∂μ := by
  have : SigmaCompactSpace G := M.sigmaCompactSpace
  let k : G → G → ℂ := fun x y ↦
    ((√(M.hardySobolevWeight α s x / M.hardySobolevWeight α s y) : ℝ) : ℂ) * φ (x * y⁻¹)
  let K : G → G → ℂ →L[ℂ] ℂ := fun x y ↦ k x y • ContinuousLinearMap.id ℂ ℂ
  have hk_meas : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ) := by
    have hr : Continuous fun p : G × G ↦
        ((√(M.hardySobolevWeight α s p.1 / M.hardySobolevWeight α s p.2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (((M.continuous_hardySobolevWeight α s).comp continuous_fst).div
          ((M.continuous_hardySobolevWeight α s).comp continuous_snd)
          (fun p ↦ (M.hardySobolevWeight_pos α s p.2).ne')).sqrt
    exact hr.aestronglyMeasurable.mul (aestronglyMeasurable_mul_inv μ hφ_meas)
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
    (Continuous.smul continuous_id continuous_const).comp_aestronglyMeasurable hk_meas
  set A_real : ℝ := (2 : ℝ) ^ (|s| / 4) * ∫ g, ‖φ g‖ * √(M.hardySobolevWeight α |s| g) ∂μ
  have hA_nonneg : 0 ≤ A_real :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  set A : ℝ≥0 := ⟨A_real, hA_nonneg⟩
  let dom : G → ℝ≥0∞ := fun g ↦
    ENNReal.ofReal ((2 : ℝ) ^ (|s| / 4) * (‖φ g‖ * √(M.hardySobolevWeight α |s| g)))
  have hInt_enorm : ∫⁻ g, dom g ∂μ = (A : ℝ≥0∞) := by
    have hnonneg : ∀ g, 0 ≤ (2 : ℝ) ^ (|s| / 4) * (‖φ g‖ * √(M.hardySobolevWeight α |s| g)) :=
      fun _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal (hφ_int.const_mul _) (Eventually.of_forall hnonneg),
      integral_const_mul]
    exact ENNReal.ofReal_eq_coe_nnreal hA_nonneg
  have hK_enorm : ∀ x y, ‖K x y‖ₑ = ‖k x y‖ₑ := fun x y ↦ by
    simp [K, ← ofReal_norm, norm_smul]
  have hk_bound : ∀ x y, ‖k x y‖ ≤
      (2 : ℝ) ^ (|s| / 4) * (‖φ (x * y⁻¹)‖ * √(M.hardySobolevWeight α |s| (x * y⁻¹))) := by
    intro x y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hdiv : M.hardySobolevWeight α s x / M.hardySobolevWeight α s y ≤
        (2 : ℝ) ^ (|s| / 2) * M.hardySobolevWeight α |s| (x * y⁻¹) := by
      have hm := M.hardySobolevWeight_mul_le α s (x * y⁻¹) y
      rw [inv_mul_cancel_right] at hm
      exact (div_le_iff₀ (M.hardySobolevWeight_pos α s y)).mpr hm
    have h2pow : √((2 : ℝ) ^ (|s| / 2)) = (2 : ℝ) ^ (|s| / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hratio : √(M.hardySobolevWeight α s x / M.hardySobolevWeight α s y) ≤
        (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| (x * y⁻¹)) := by
      calc √(M.hardySobolevWeight α s x / M.hardySobolevWeight α s y)
          ≤ √((2 : ℝ) ^ (|s| / 2) * M.hardySobolevWeight α |s| (x * y⁻¹)) :=
            Real.sqrt_le_sqrt hdiv
        _ = (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| (x * y⁻¹)) := by
            rw [Real.sqrt_mul (Real.rpow_nonneg zero_le_two _), h2pow]
    have := mul_le_mul_of_nonneg_right hratio (norm_nonneg (φ (x * y⁻¹)))
    linarith
  have hA_row : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A := Eventually.of_forall fun x ↦ by
    simp_rw [hK_enorm]
    calc ∫⁻ y, ‖k x y‖ₑ ∂μ
        ≤ ∫⁻ y, dom (x * y⁻¹) ∂μ := lintegral_mono fun y ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hk_bound x y)
      _ = ∫⁻ y, dom (x * y) ∂μ := lintegral_inv_eq_self (fun y ↦ dom (x * y))
      _ = ∫⁻ g, dom g ∂μ := lintegral_mul_left_eq_self dom x
      _ = A := hInt_enorm
  have hB_col : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ A := Eventually.of_forall fun y ↦ by
    simp_rw [hK_enorm]
    calc ∫⁻ x, ‖k x y‖ₑ ∂μ
        ≤ ∫⁻ x, dom (x * y⁻¹) ∂μ := lintegral_mono fun x ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hk_bound x y)
      _ = ∫⁻ g, dom g ∂μ := lintegral_mul_right_eq_self dom y⁻¹
      _ = A := hInt_enorm
  set U := M.hardySobolevToL2 α s μ
  set T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := TauCeti.integralOperatorLp K 2 hK_meas hA_row hB_col
  have hEq : U (M.regularRepOp α s μ φ hφ_meas hφ_int ψ) = T (U ψ) := by
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [TauCeti.inner_integralOperatorLp hK_meas hA_row hB_col (U ψ) v]
    have hpull : ⟪U (M.regularRepOp α s μ φ hφ_meas hφ_int ψ), v⟫ =
        ∫ g, (starRingEnd ℂ (φ g)) * ⟪U (M.regularRep α s μ g ψ), v⟫ ∂μ := by
      have hint := M.integrable_smul_regularRep α s μ hφ_meas hφ_int ψ
      have hU_int : U (M.regularRepOp α s μ φ hφ_meas hφ_int ψ) =
          ∫ g, φ g • U (M.regularRep α s μ g ψ) ∂μ := by
        rw [regularRepOp_apply]
        have hcomm := U.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hint
        simpa [map_smul] using hcomm.symm
      rw [hU_int]
      have hU_integrable : Integrable (fun g ↦ φ g • U (M.regularRep α s μ g ψ)) μ := by
        simpa [map_smul] using U.toLinearIsometry.toContinuousLinearMap.integrable_comp hint
      -- Pull the real-linear functional `w ↦ ⟪w, v⟫` through the Bochner integral.
      let L : Lp ℂ 2 μ →L[ℝ] ℂ := (innerSL ℂ v).restrictScalars ℝ
      have hL : ⟪∫ g, φ g • U (M.regularRep α s μ g ψ) ∂μ, v⟫ =
          starRingEnd ℂ (∫ g, ⟪v, φ g • U (M.regularRep α s μ g ψ)⟫ ∂μ) := by
        rw [← inner_conj_symm]
        congr 1
        exact (L.integral_comp_comm hU_integrable).symm
      rw [hL, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [inner_conj_symm, inner_smul_left]
    rw [hpull]
    have hprod_int : Integrable (fun p : G × G ↦ ⟪K p.1 p.2 ((U ψ) p.2), v p.1⟫) (μ.prod μ) :=
      TauCeti.integrable_inner_apply_kernel hK_meas hA_row hB_col (Lp.memLp (U ψ)) (Lp.memLp v)
    let e : G × G ≃ᵐ G × G := shearFstMulInvHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
      measurePreserving_shearFstMulInv μ
    have hshear : ∫ p : G × G, ⟪K (e p).1 (e p).2 ((U ψ) (e p).2), v (e p).1⟫ ∂(μ.prod μ) =
        ∫ p : G × G, ⟪K p.1 p.2 ((U ψ) p.2), v p.1⟫ ∂(μ.prod μ) :=
      hmp.integral_comp e.measurableEmbedding (fun p : G × G ↦ ⟪K p.1 p.2 ((U ψ) p.2), v p.1⟫)
    have hprod_int' : Integrable
        (fun p : G × G ↦ ⟪K (e p).1 (e p).2 ((U ψ) (e p).2), v (e p).1⟫) (μ.prod μ) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
    rw [← hshear, integral_prod_symm _ hprod_int']
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hshift : U (M.regularRep α s μ g ψ) =ᵐ[μ] fun x ↦
        ((√(M.hardySobolevWeight α s x / M.hardySobolevWeight α s (g⁻¹ * x)) : ℝ) : ℂ) *
          (U ψ) (g⁻¹ * x) := by
      have hUψ_shift := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
        (M.coeFn_hardySobolevToL2 α s μ ψ)
      filter_upwards [M.coeFn_hardySobolevToL2 α s μ (M.regularRep α s μ g ψ),
        M.coeFn_regularRep α s μ g ψ, hUψ_shift] with x h1 h2 h3
      rw [h1, h2, h3, Complex.real_smul, Complex.real_smul,
        Real.sqrt_div (M.hardySobolevWeight_pos α s x).le]
      have hwg : ((√(M.hardySobolevWeight α s (g⁻¹ * x)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (M.hardySobolevWeight_pos α s (g⁻¹ * x))).ne'
      push_cast
      field_simp [hwg]
    filter_upwards [hshift] with x hx
    rw [hx]
    have hxy : x * (g⁻¹ * x)⁻¹ = g := by
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    have hgx : x * g⁻¹ = g⁻¹ * x := mul_comm x g⁻¹
    have he : e (x, g) = (x, x * g⁻¹) := shearFstMulInvHomeomorph_apply (x, g)
    simp only [he, K, k, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      hgx, hxy, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [hEq]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (hK := hK_meas) (hA := hA_row) (hB := hB_col)
    (U ψ)] with x hx
  simpa only [K, k, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using hx

/-- **Pointwise convolution formula (kernel form)** for `A_G(φ)` on `W_{[-α, α]}^{s,2}(G)`:
`(A_G(φ) ψ) x = ∫ y, φ (x * y⁻¹) * ψ y ∂μ` for `μ`-almost every `x ∈ G`. -/
theorem coeFn_regularRepOp_mul_inv [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (ψ : M.HardySobolevSpace α s μ) :
    M.regularRepOp α s μ φ hφ_meas hφ_int ψ =ᵐ[μ] fun x ↦ ∫ y, φ (x * y⁻¹) * ψ y ∂μ := by
  filter_upwards [M.coeFn_hardySobolevToL2 α s μ (M.regularRepOp α s μ φ hφ_meas hφ_int ψ),
    M.hardySobolevToL2_regularRepOp_ae α s μ hφ_meas hφ_int ψ] with x h1 h2
  have hw_pos : 0 < √(M.hardySobolevWeight α s x) :=
    Real.sqrt_pos.mpr (M.hardySobolevWeight_pos α s x)
  have hw_ne : ((√(M.hardySobolevWeight α s x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hmul : ((√(M.hardySobolevWeight α s x) : ℝ) : ℂ) *
      (M.regularRepOp α s μ φ hφ_meas hφ_int ψ) x =
      ((√(M.hardySobolevWeight α s x) : ℝ) : ℂ) * ∫ y, φ (x * y⁻¹) * ψ y ∂μ := by
    calc ((√(M.hardySobolevWeight α s x) : ℝ) : ℂ) *
            (M.regularRepOp α s μ φ hφ_meas hφ_int ψ) x
        = (M.hardySobolevToL2 α s μ (M.regularRepOp α s μ φ hφ_meas hφ_int ψ)) x := by
          rw [h1, Complex.real_smul]
      _ = ∫ y, ((√(M.hardySobolevWeight α s x / M.hardySobolevWeight α s y) : ℝ) : ℂ) *
            φ (x * y⁻¹) * (M.hardySobolevToL2 α s μ ψ) y ∂μ := h2
      _ = ∫ y, ((√(M.hardySobolevWeight α s x) : ℝ) : ℂ) * (φ (x * y⁻¹) * ψ y) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [M.coeFn_hardySobolevToL2 α s μ ψ] with y hy
          rw [hy, Complex.real_smul, Real.sqrt_div (M.hardySobolevWeight_pos α s x).le]
          have hwy : ((√(M.hardySobolevWeight α s y) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (M.hardySobolevWeight_pos α s y)).ne'
          push_cast
          field_simp [hwy]
      _ = ((√(M.hardySobolevWeight α s x) : ℝ) : ℂ) * ∫ y, φ (x * y⁻¹) * ψ y ∂μ :=
          integral_const_mul _ _
  exact mul_left_cancel₀ hw_ne hmul

/-- **Pointwise convolution formula (translation form)** for `A_G(φ)` on `W_{[-α, α]}^{s,2}(G)`:
`(A_G(φ) ψ) x = ∫ g, φ g * ψ (g⁻¹ * x) ∂μ` for `μ`-almost every `x ∈ G`. -/
theorem coeFn_regularRepOp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (ψ : M.HardySobolevSpace α s μ) :
    M.regularRepOp α s μ φ hφ_meas hφ_int ψ =ᵐ[μ] fun x ↦ ∫ g, φ g * ψ (g⁻¹ * x) ∂μ := by
  filter_upwards [M.coeFn_regularRepOp_mul_inv α s μ hφ_meas hφ_int ψ] with x hx
  rw [hx]
  exact (groupConv_eq_mul_inv μ φ ψ x).symm

/-- **Multiplicativity of the integrated regular representation**:
$A_G(\varphi_1) \circ A_G(\varphi_2) = A_G(\varphi_1 *_\mu \varphi_2)$ on
$W_{[-\alpha, \alpha]}^{s,2}(G)$ whenever $\varphi_1, \varphi_2$ and $\varphi_1 *_\mu \varphi_2$
satisfy the weighted $L^1$ condition. -/
theorem regularRepOp_comp_regularRepOp [SecondCountableTopology G]
    (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ₁ φ₂ : G → ℂ}
    (h1m : AEStronglyMeasurable φ₁ μ) (h2m : AEStronglyMeasurable φ₂ μ)
    (h1i : Integrable (fun g ↦ ‖φ₁ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (h2i : Integrable (fun g ↦ ‖φ₂ g‖ * √(M.hardySobolevWeight α |s| g)) μ)
    (h12m : AEStronglyMeasurable (groupConv μ φ₁ φ₂) μ)
    (h12i : Integrable (fun g ↦ ‖groupConv μ φ₁ φ₂ g‖ * √(M.hardySobolevWeight α |s| g)) μ) :
    M.regularRepOp α s μ φ₁ h1m h1i ∘L M.regularRepOp α s μ φ₂ h2m h2i =
      M.regularRepOp α s μ (groupConv μ φ₁ φ₂) h12m h12i := by
  have : SigmaCompactSpace G := M.sigmaCompactSpace
  ext1 ψ
  simp only [ContinuousLinearMap.comp_apply, regularRepOp_apply]
  have h2_int := M.integrable_smul_regularRep α s μ h2m h2i ψ
  have hpull : ∀ g₁ : G,
      φ₁ g₁ • M.regularRep α s μ g₁ (∫ g₂, φ₂ g₂ • M.regularRep α s μ g₂ ψ ∂μ) =
        ∫ g₂, (φ₁ g₁ * φ₂ g₂) • M.regularRep α s μ (g₁ * g₂) ψ ∂μ := fun g₁ ↦ by
    rw [← (M.regularRep α s μ g₁).integral_comp_comm h2_int, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun g₂ ↦ ?_)
    dsimp only
    rw [map_smul, smul_smul]
    congr 1
    exact (DFunLike.congr_fun (M.regularRep_mul α s μ g₁ g₂) ψ).symm
  simp_rw [hpull]
  have hF_int : Integrable
      (fun p : G × G ↦ (φ₁ p.1 * φ₂ p.2) • M.regularRep α s μ (p.1 * p.2) ψ) (μ.prod μ) := by
    have hF_meas : AEStronglyMeasurable
        (fun p : G × G ↦ (φ₁ p.1 * φ₂ p.2) • M.regularRep α s μ (p.1 * p.2) ψ) (μ.prod μ) :=
      (h1m.comp_fst.mul h2m.comp_snd).smul
        ((M.continuous_regularRep_apply α s μ ψ).comp
          (continuous_fst.mul continuous_snd)).aestronglyMeasurable
    have hdom_int : Integrable
        (fun p : G × G ↦ ((2 : ℝ) ^ (|s| / 2) * ‖ψ‖) *
          ((‖φ₁ p.1‖ * √(M.hardySobolevWeight α |s| p.1)) *
            (‖φ₂ p.2‖ * √(M.hardySobolevWeight α |s| p.2)))) (μ.prod μ) :=
      (h1i.mul_prod h2i).const_mul _
    refine hdom_int.mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, norm_mul]
    have hreg := M.norm_regularRep_apply_le α s μ (p.1 * p.2) ψ
    have hsub := M.hardySobolevWeight_mul_le α |s| p.1 p.2
    rw [abs_abs] at hsub
    have hsqrt_sub : √(M.hardySobolevWeight α |s| (p.1 * p.2)) ≤
        (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| p.1) *
          √(M.hardySobolevWeight α |s| p.2) := by
      have h2pow : √((2 : ℝ) ^ (|s| / 2)) = (2 : ℝ) ^ (|s| / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      calc √(M.hardySobolevWeight α |s| (p.1 * p.2))
          ≤ √((2 : ℝ) ^ (|s| / 2) * M.hardySobolevWeight α |s| p.1 *
              M.hardySobolevWeight α |s| p.2) := Real.sqrt_le_sqrt hsub
        _ = (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| p.1) *
              √(M.hardySobolevWeight α |s| p.2) := by
            rw [Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                  (M.hardySobolevWeight_pos α |s| p.1).le),
              Real.sqrt_mul (Real.rpow_nonneg zero_le_two _), h2pow]
    have h2sq : (2 : ℝ) ^ (|s| / 4) * (2 : ℝ) ^ (|s| / 4) = (2 : ℝ) ^ (|s| / 2) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hstep1 : ‖M.regularRep α s μ (p.1 * p.2) ψ‖ ≤
        (2 : ℝ) ^ (|s| / 2) * √(M.hardySobolevWeight α |s| p.1) *
          √(M.hardySobolevWeight α |s| p.2) * ‖ψ‖ := by
      have h' := mul_le_mul_of_nonneg_left hsqrt_sub (Real.rpow_nonneg zero_le_two (|s| / 4))
      have h'' := mul_le_mul_of_nonneg_right h' (norm_nonneg ψ)
      calc ‖M.regularRep α s μ (p.1 * p.2) ψ‖
          ≤ (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| (p.1 * p.2)) * ‖ψ‖ := hreg
        _ ≤ (2 : ℝ) ^ (|s| / 4) * ((2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| p.1) *
              √(M.hardySobolevWeight α |s| p.2)) * ‖ψ‖ := by linarith
        _ = (2 : ℝ) ^ (|s| / 2) * √(M.hardySobolevWeight α |s| p.1) *
              √(M.hardySobolevWeight α |s| p.2) * ‖ψ‖ := by
            rw [← h2sq]; ring
    have hstep2 := mul_le_mul_of_nonneg_left hstep1
      (mul_nonneg (norm_nonneg (φ₁ p.1)) (norm_nonneg (φ₂ p.2)))
    linarith
  have hshift_eq : ∀ g₁ : G,
      ∫ g₂, (φ₁ g₁ * φ₂ g₂) • M.regularRep α s μ (g₁ * g₂) ψ ∂μ =
        ∫ h, (φ₁ g₁ * φ₂ (g₁⁻¹ * h)) • M.regularRep α s μ h ψ ∂μ := fun g₁ ↦ by
    simpa [inv_mul_cancel_left] using
      integral_mul_left_eq_self
        (fun h ↦ (φ₁ g₁ * φ₂ (g₁⁻¹ * h)) • M.regularRep α s μ h ψ) g₁
  simp_rw [hshift_eq]
  let e : G × G ≃ᵐ G × G := shearFstInvMulHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
    measurePreserving_shearFstInvMul μ
  have hG_int : Integrable
      (fun p : G × G ↦ (φ₁ p.1 * φ₂ (p.1⁻¹ * p.2)) • M.regularRep α s μ p.2 ψ) (μ.prod μ) := by
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
    refine hcomp.congr (Eventually.of_forall fun p ↦ ?_)
    change (φ₁ p.1 * φ₂ (p.1⁻¹ * p.2)) • M.regularRep α s μ (p.1 * (p.1⁻¹ * p.2)) ψ = _
    rw [mul_inv_cancel_left]
  rw [← integral_prod _ hG_int, integral_prod_symm _ hG_int]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  exact integral_smul_const (fun g₁ ↦ φ₁ g₁ * φ₂ (g₁⁻¹ * h)) (M.regularRep α s μ h ψ)

/-- The `L²`-adjoint of `A_G(φ)` at `α = 0, s = 0` is `A_G(φ^*)`, where `φ^*(g) = star (φ g⁻¹)`. -/
theorem adjoint_regularRepOp_zero_zero (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {φ : G → ℂ}
    (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_int : Integrable (fun g ↦ ‖φ g‖ * √(M.hardySobolevWeight 0 |(0 : ℝ)| g)) μ)
    (hφs_meas : AEStronglyMeasurable (fun g ↦ star (φ g⁻¹)) μ)
    (hφs_int : Integrable (fun g ↦ ‖star (φ g⁻¹)‖ * √(M.hardySobolevWeight 0 |(0 : ℝ)| g)) μ) :
    ContinuousLinearMap.adjoint (M.regularRepOp 0 0 μ φ hφ_meas hφ_int) =
      M.regularRepOp 0 0 μ (fun g ↦ star (φ g⁻¹)) hφs_meas hφs_int := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ₁ ψ₂ ↦ ?_).symm
  rw [regularRepOp_apply, regularRepOp_apply]
  have h1 := M.integrable_smul_regularRep 0 0 μ hφs_meas hφs_int ψ₁
  have h2 := M.integrable_smul_regularRep 0 0 μ hφ_meas hφ_int ψ₂
  let L₁ : M.HardySobolevSpace 0 0 μ →L[ℝ] ℂ := (innerSL ℂ ψ₂).restrictScalars ℝ
  let L₂ : M.HardySobolevSpace 0 0 μ →L[ℝ] ℂ := (innerSL ℂ ψ₁).restrictScalars ℝ
  have hlhs : ⟪∫ g, star (φ g⁻¹) • M.regularRep 0 0 μ g ψ₁ ∂μ, ψ₂⟫ =
      ∫ g, φ g⁻¹ * ⟪M.regularRep 0 0 μ g ψ₁, ψ₂⟫ ∂μ := by
    rw [← inner_conj_symm]
    change starRingEnd ℂ (L₁ (∫ g, star (φ g⁻¹) • M.regularRep 0 0 μ g ψ₁ ∂μ)) = _
    rw [← L₁.integral_comp_comm h1, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    change starRingEnd ℂ ⟪ψ₂, star (φ g⁻¹) • M.regularRep 0 0 μ g ψ₁⟫ = _
    rw [inner_conj_symm, inner_smul_left]
    simp [RCLike.star_def]
  have hrhs : ⟪ψ₁, ∫ g, φ g • M.regularRep 0 0 μ g ψ₂ ∂μ⟫ =
      ∫ g, φ g * ⟪ψ₁, M.regularRep 0 0 μ g ψ₂⟫ ∂μ := by
    change L₂ (∫ g, φ g • M.regularRep 0 0 μ g ψ₂ ∂μ) = _
    rw [← L₂.integral_comp_comm h2]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    change ⟪ψ₁, φ g • M.regularRep 0 0 μ g ψ₂⟫ = _
    rw [inner_smul_right]
  rw [hlhs, hrhs, ← integral_inv_eq_self (fun g ↦ φ g * ⟪ψ₁, M.regularRep 0 0 μ g ψ₂⟫) μ]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  congr 1
  have hU := (M.hardySobolevToL2 0 0 μ).inner_map_map (M.regularRep 0 0 μ g ψ₁) ψ₂
  have hU' := (M.hardySobolevToL2 0 0 μ).inner_map_map ψ₁ (M.regularRep 0 0 μ g⁻¹ ψ₂)
  have hL := (Lp.leftTranslation μ 2 ℂ g⁻¹).inner_map_map
    (M.hardySobolevToL2 0 0 μ (M.regularRep 0 0 μ g ψ₁)) (M.hardySobolevToL2 0 0 μ ψ₂)
  rw [← hU, ← hU', ← hL, ← M.hardySobolevToL2_zero_zero_regularRep,
    ← M.hardySobolevToL2_zero_zero_regularRep]
  congr 1
  have hcomp := DFunLike.congr_fun (M.regularRep_mul 0 0 μ g⁻¹ g) ψ₁
  simp only [ContinuousLinearMap.comp_apply, inv_mul_cancel, M.regularRep_one,
    ContinuousLinearMap.id_apply] at hcomp
  rw [← hcomp]

end RegularRepOp

end ModulatedGroup

end MeasureTheory
