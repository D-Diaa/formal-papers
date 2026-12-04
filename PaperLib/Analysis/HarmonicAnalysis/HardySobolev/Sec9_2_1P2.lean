/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.AnalyticSubspaces
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.ModulatedGroup

import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Modulated Group Mellin–Sobolev Unitaries and Vector-Valued Point Evaluation

This module combines the vertical Mellin–Sobolev unitaries on analytic Hardy–Sobolev and
Paley–Wiener subspaces with the Fubini Hilbert-tensor splittings on modulated locally compact
abelian groups, constructs vector-valued point-evaluation operators, and proves non-degeneracy
across radial, analytic, and modulated-group spaces:

1. **Modulated LCA group Mellin–Sobolev unitaries and commutative short exact diagram**:
   For any modulated locally compact abelian group `M : ModulatedLCAGroup G`, constructs the
   unitary equivalence `PaperLib.MeasureTheory.HardySobolev.groupMellinEquiv` from
   `GroupBLineSpace M b (2 * N)` onto
   `HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSobolevSpace N)`, its support restrictions, the
   tensored analytic split short exact sequence, its orthogonal decomposition and Pythagorean
   identity, and full square commutativity with the radial support exact sequence on $G$.
2. **Vector-valued Hilbert-tensor point-evaluation operators**:
   Constructs the general right-slot contraction against any bounded linear functional
   $\ell : K \to \mathbb{C}$, specializes it to Hardy–Sobolev, Paley–Wiener, and boundary Sobolev
   point-evaluation derivative operators into $L^2(G_1, \mu_{G_1})$, and proves sharp operator-norm
   bounds off and along $\mathrm{Re}\,s = b$ as well as on the boundary line.
3. **Non-degeneracy on $\mathbb{R}_{>0}$ and $\mathbb{C}^\times$**:
   Constructs nonzero indicator elements in `compactSupportSubspace`, `geOneSubspace`,
   `leOneSubspace`, and all corresponding analytic subspaces, together with nonzero pure-tensor
   elements on the infinite compact-kernel group $\mathbb{C}^\times$ (`modulatedComplexUnits`).

## Main definitions

* `PaperLib.MeasureTheory.HardySobolev.groupMellinEquiv`,
  `PaperLib.MeasureTheory.HardySobolev.groupCompactMellinEquiv`,
  `PaperLib.MeasureTheory.HardySobolev.groupLowerBoundedMellinEquiv`,
  `PaperLib.MeasureTheory.HardySobolev.groupGeOneMellinEquiv`: modulated-group Mellin–Sobolev
  unitaries and support-restricted unitaries.
* `PaperLib.MeasureTheory.HardySobolev.groupPaleyWienerToLowerBoundedₗᵢ`,
  `PaperLib.MeasureTheory.HardySobolev.groupLeftHardyToLowerBoundedₗᵢ`,
  `PaperLib.MeasureTheory.HardySobolev.groupLowerBoundedToLeftHardyL`,
  `PaperLib.MeasureTheory.HardySobolev.groupLowerBoundedToPaleyWienerL`: tensored analytic
  inclusions and orthogonal projections.
* `PaperLib.MeasureTheory.HardySobolev.hilbertTensorRightEvalCLM`,
  `PaperLib.MeasureTheory.HardySobolev.groupHardySobolevPointEvalDerivCLM`,
  `PaperLib.MeasureTheory.HardySobolev.groupPaleyWienerPointEvalDerivCLM`,
  `PaperLib.MeasureTheory.HardySobolev.groupPaleyWienerPointEvalCLM`,
  `PaperLib.MeasureTheory.HardySobolev.groupBLineSobolevBoundaryEvalDerivCLM`: right-slot
  Hilbert-tensor contraction and vector-valued point-evaluation derivative operators.

## Main results

* `PaperLib.MeasureTheory.HardySobolev.groupAnalytic_shortExact`,
  `PaperLib.MeasureTheory.HardySobolev.groupAnalyticLowerBounded_decomp`,
  `PaperLib.MeasureTheory.HardySobolev.groupAnalyticLowerBounded_norm_sq_eq`: tensored analytic
  split short exact sequence, orthogonal decomposition, and Pythagorean identity.
* `groupLowerBoundedMellinEquiv_comp_groupCompactToLowerBoundedₗᵢ`,
  `groupLowerBoundedMellinEquiv_comp_groupGeOneToLowerBoundedₗᵢ`,
  `groupGeOneMellinEquiv_comp_groupLowerBoundedToGeOneL`,
  `groupCompactMellinEquiv_comp_groupLowerBoundedToCompactL` (in
  `PaperLib.MeasureTheory.HardySobolev`): square commutativity intertwining the radial and
  tensored analytic diagrams.
* `PaperLib.MeasureTheory.HardySobolev.norm_hilbertTensorRightEvalCLM_le`,
  `PaperLib.MeasureTheory.HardySobolev.norm_groupPaleyWienerPointEvalCLM_le_of_re_ne_b`,
  `PaperLib.MeasureTheory.HardySobolev.norm_groupPaleyWienerPointEvalCLM_le_of_re_eq_b`,
  `PaperLib.MeasureTheory.HardySobolev.norm_groupBLineSobolevBoundaryEvalDerivCLM_le`: sharp
  operator-norm bounds for vector-valued point-evaluation operators.
* `PaperLib.MeasureTheory.HardySobolev.exists_ne_zero_compactSupportSubspace`,
  `PaperLib.MeasureTheory.HardySobolev.exists_ne_zero_paleyWienerSubspace`,
  `PaperLib.MeasureTheory.HardySobolev.exists_ne_zero_groupCompactSupportSubspace_complexUnits`,
  `PaperLib.MeasureTheory.HardySobolev.exists_ne_zero_groupPaleyWienerEval_complexUnits`:
  nontriviality of the radial, analytic, and modulated-group spaces and evaluation operators.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 19, ISBN
  0-07-100276-6.
* [J. B. Conway, *A course in functional analysis*][conway1990] (1990), Springer-Verlag, New York,
  Ch. I–II, ISBN 0-387-97245-5, Zbl 0706.46003.
-/

public section

open Filter MeasureTheory MeasureTheory.HardySobolev Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators MeasureTheory.HardySobolev

namespace PaperLib.MeasureTheory.HardySobolev

/-! ### 1. Modulated LCA group Mellin–Sobolev unitaries and commutative diagram -/

section ModulatedGroupMellin

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Modulated LCA group Mellin–Sobolev unitary
$W_b^{2N,2}(G) \simeq_{\ell^2}
L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} H^N(b + i\mathbb{R})$. -/
noncomputable def groupMellinEquiv (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    GroupBLineSpace M b (2 * (N : ℝ)) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSobolevSpace N) :=
  (groupBLineFubiniEquiv M b (2 * (N : ℝ))).symm.trans
    (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure)) (mellinBLineEquiv b N))

/-- Inner-product preservation of `groupMellinEquiv`. -/
theorem inner_groupMellinEquiv (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (f g : GroupBLineSpace M b (2 * (N : ℝ))) :
    ⟪groupMellinEquiv M b N f, groupMellinEquiv M b N g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (groupMellinEquiv M b N).inner_map_map f g

/-- Action of `groupMellinEquiv` on Fubini pure tensors:
`groupBLineFubiniEquiv (φ ⊗̂ ψ) ↦ φ ⊗̂ mellinBLineEquiv b N ψ`. -/
theorem groupMellinEquiv_fubini_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (φ : Lp ℂ 2 M.unitMeasure) (ψ : BLineSpace b (2 * (N : ℝ))) :
    groupMellinEquiv M b N (groupBLineFubiniEquiv M b (2 * (N : ℝ)) (HilbertTensor.tmul ℂ φ ψ)) =
      HilbertTensor.tmul ℂ φ (mellinBLineEquiv b N ψ) := by
  simp [groupMellinEquiv]

/-- Restricted modulated-group Mellin unitary on compactly supported shells (`1 < a`):
$M_{[1/a, 1]} W_b^{2N,2}(G) \simeq_{\ell^2}
L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} \mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$. -/
noncomputable def groupCompactMellinEquiv (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    groupCompactSupportSubspace M b (2 * (N : ℝ)) a ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (PaleyWienerSubspace b N a) :=
  (groupCompactSupportFubiniEquiv M b (2 * (N : ℝ)) a).symm.trans
    (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure))
      (mellinPaleyWienerEquiv b N ha))

/-- Restricted modulated-group Mellin unitary on lower-bounded shells (`1 < a`):
$M_{[1/a, \infty)} W_b^{2N,2}(G) \simeq_{\ell^2}
L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} H^{2N,2}_a(\mathbb{C}_{<b})$. -/
noncomputable def groupLowerBoundedMellinEquiv (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    groupLowerBoundedSubspace M b (2 * (N : ℝ)) a ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LowerBoundedHardySobolevSubspace b N a) :=
  (groupLowerBoundedFubiniEquiv M b (2 * (N : ℝ)) a).symm.trans
    (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure))
      (mellinLowerBoundedEquiv b N ha))

/-- Restricted modulated-group Mellin unitary on `[1, ∞)`-supported classes:
$M_{[1, \infty)} W_b^{2N,2}(G) \simeq_{\ell^2}
L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} H^{2N,2}(\mathbb{C}_{<b})$. -/
noncomputable def groupGeOneMellinEquiv (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    groupGeOneSubspace M b (2 * (N : ℝ)) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LeftHardySobolevSubspace b N) :=
  (groupGeOneFubiniEquiv M b (2 * (N : ℝ))).symm.trans
    (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure))
      (mellinLeftHardyEquiv b N))

/-- Action of `groupCompactMellinEquiv` on Fubini pure tensors. -/
theorem groupCompactMellinEquiv_fubini_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) (φ : Lp ℂ 2 M.unitMeasure)
    (ψ : compactSupportSubspace b (2 * (N : ℝ)) a) :
    groupCompactMellinEquiv M b N ha
        (groupCompactSupportFubiniEquiv M b (2 * (N : ℝ)) a (HilbertTensor.tmul ℂ φ ψ)) =
      HilbertTensor.tmul ℂ φ (mellinPaleyWienerEquiv b N ha ψ) := by
  simp [groupCompactMellinEquiv]

/-- Action of `groupLowerBoundedMellinEquiv` on Fubini pure tensors. -/
theorem groupLowerBoundedMellinEquiv_fubini_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) (φ : Lp ℂ 2 M.unitMeasure)
    (ψ : lowerBoundedSubspace b (2 * (N : ℝ)) a) :
    groupLowerBoundedMellinEquiv M b N ha
        (groupLowerBoundedFubiniEquiv M b (2 * (N : ℝ)) a (HilbertTensor.tmul ℂ φ ψ)) =
      HilbertTensor.tmul ℂ φ (mellinLowerBoundedEquiv b N ha ψ) := by
  simp [groupLowerBoundedMellinEquiv]

/-- Action of `groupGeOneMellinEquiv` on Fubini pure tensors. -/
theorem groupGeOneMellinEquiv_fubini_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (φ : Lp ℂ 2 M.unitMeasure) (ψ : geOneSubspace b (2 * (N : ℝ))) :
    groupGeOneMellinEquiv M b N
        (groupGeOneFubiniEquiv M b (2 * (N : ℝ)) (HilbertTensor.tmul ℂ φ ψ)) =
      HilbertTensor.tmul ℂ φ (mellinLeftHardyEquiv b N ψ) := by
  simp [groupGeOneMellinEquiv]

/-- Left isometric inclusion on the tensored analytic bottom row (`1 < a`):
$L^2(G_1) \mathbin{\widehat{\otimes}} \mathrm{PW}_b^{2N,2}(\mathbb{C}, a) \hookrightarrow
L^2(G_1) \mathbin{\widehat{\otimes}} H^{2N,2}_a(\mathbb{C}_{<b})$. -/
noncomputable def groupPaleyWienerToLowerBoundedₗᵢ (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (PaleyWienerSubspace b N a) →ₗᵢ[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LowerBoundedHardySobolevSubspace b N a) :=
  have := completeSpace_paleyWienerSubspace b N ha
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  hilbertTensorLeftInclₗᵢ (Lp ℂ 2 M.unitMeasure) (paleyWienerToLowerBoundedₗᵢ b N a)

/-- Right splitting isometric inclusion on the tensored analytic bottom row (`1 < a`):
$L^2(G_1) \mathbin{\widehat{\otimes}} H^{2N,2}(\mathbb{C}_{<b}) \hookrightarrow
L^2(G_1) \mathbin{\widehat{\otimes}} H^{2N,2}_a(\mathbb{C}_{<b})$. -/
noncomputable def groupLeftHardyToLowerBoundedₗᵢ (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LeftHardySobolevSubspace b N) →ₗᵢ[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LowerBoundedHardySobolevSubspace b N a) :=
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  hilbertTensorLeftInclₗᵢ (Lp ℂ 2 M.unitMeasure) (leftHardyToLowerBoundedₗᵢ b N a)

/-- Orthogonal projection onto the tensored left Hardy–Sobolev factor (`1 < a`). -/
noncomputable def groupLowerBoundedToLeftHardyL (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LowerBoundedHardySobolevSubspace b N a) →L[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LeftHardySobolevSubspace b N) :=
  HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) (lowerBoundedToLeftHardyL b N ha)

/-- Orthogonal projection onto the tensored Paley–Wiener factor (`1 < a`). -/
noncomputable def groupLowerBoundedToPaleyWienerL (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LowerBoundedHardySobolevSubspace b N a) →L[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (PaleyWienerSubspace b N a) :=
  HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) (lowerBoundedToPaleyWienerL b N ha)

/-- Action of `groupPaleyWienerToLowerBoundedₗᵢ` on completed pure tensors. -/
theorem groupPaleyWienerToLowerBoundedₗᵢ_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) (φ : Lp ℂ 2 M.unitMeasure) (Φ : PaleyWienerSubspace b N a) :
    groupPaleyWienerToLowerBoundedₗᵢ M b N ha (HilbertTensor.tmul ℂ φ Φ) =
      HilbertTensor.tmul ℂ φ (paleyWienerToLowerBoundedₗᵢ b N a Φ) := by
  have := completeSpace_paleyWienerSubspace b N ha
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  exact hilbertTensorLeftInclₗᵢ_tmul (Lp ℂ 2 M.unitMeasure) (paleyWienerToLowerBoundedₗᵢ b N a) φ Φ

/-- Action of `groupLeftHardyToLowerBoundedₗᵢ` on completed pure tensors. -/
theorem groupLeftHardyToLowerBoundedₗᵢ_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) (φ : Lp ℂ 2 M.unitMeasure) (Ψ : LeftHardySobolevSubspace b N) :
    groupLeftHardyToLowerBoundedₗᵢ M b N ha (HilbertTensor.tmul ℂ φ Ψ) =
      HilbertTensor.tmul ℂ φ (leftHardyToLowerBoundedₗᵢ b N a Ψ) := by
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  exact hilbertTensorLeftInclₗᵢ_tmul (Lp ℂ 2 M.unitMeasure) (leftHardyToLowerBoundedₗᵢ b N a) φ Ψ

/-- Action of `groupLowerBoundedToLeftHardyL` on completed pure tensors. -/
theorem groupLowerBoundedToLeftHardyL_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) (φ : Lp ℂ 2 M.unitMeasure)
    (F : LowerBoundedHardySobolevSubspace b N a) :
    groupLowerBoundedToLeftHardyL M b N ha (HilbertTensor.tmul ℂ φ F) =
      HilbertTensor.tmul ℂ φ (lowerBoundedToLeftHardyL b N ha F) := by
  simp [groupLowerBoundedToLeftHardyL]

/-- Action of `groupLowerBoundedToPaleyWienerL` on completed pure tensors. -/
theorem groupLowerBoundedToPaleyWienerL_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) (φ : Lp ℂ 2 M.unitMeasure)
    (F : LowerBoundedHardySobolevSubspace b N a) :
    groupLowerBoundedToPaleyWienerL M b N ha (HilbertTensor.tmul ℂ φ F) =
      HilbertTensor.tmul ℂ φ (lowerBoundedToPaleyWienerL b N ha F) := by
  simp [groupLowerBoundedToPaleyWienerL]

private lemma hilbertTensor_leftIncl_inner_eq_zero {H A B C : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (i : A →ₗᵢ[ℂ] B) (j : C →ₗᵢ[ℂ] B) (horth : ∀ a c, ⟪i a, j c⟫_ℂ = 0)
    (U : HilbertTensor ℂ H A) (V : HilbertTensor ℂ H C) :
    ⟪hilbertTensorLeftInclₗᵢ H i U, hilbertTensorLeftInclₗᵢ H j V⟫_ℂ = 0 := by
  have hadj : i.toContinuousLinearMap.adjoint ∘L j.toContinuousLinearMap = 0 := by
    refine ContinuousLinearMap.ext fun c ↦ ext_inner_left ℂ fun a ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
      horth a c, zero_apply, inner_zero_right]
  have hTadj :
      (HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap).adjoint ∘L
        HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap = 0 := by
    rw [HilbertTensor.adjoint_mapL_id_left, ← HilbertTensor.mapL_comp,
      ContinuousLinearMap.id_comp, hadj, HilbertTensor.mapL_zero_right]
  rw [hilbertTensorLeftInclₗᵢ_apply, hilbertTensorLeftInclₗᵢ_apply,
    ← ContinuousLinearMap.adjoint_inner_right]
  have hV := congrArg (fun T : HilbertTensor ℂ H C →L[ℂ] HilbertTensor ℂ H A ↦ T V) hTadj
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hV
  rw [hV, inner_zero_right]

private lemma hilbertTensor_leftIncl_norm_sq_eq {H A B C : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (i : A →ₗᵢ[ℂ] B) (j : C →ₗᵢ[ℂ] B) (p : B →L[ℂ] C) (q : B →L[ℂ] A)
    (hdecomp : ∀ b, b = i (q b) + j (p b)) (horth : ∀ a c, ⟪i a, j c⟫_ℂ = 0)
    (W : HilbertTensor ℂ H B) :
    ‖W‖ ^ 2 =
      ‖HilbertTensor.mapL (.id ℂ H) q W‖ ^ 2 +
        ‖HilbertTensor.mapL (.id ℂ H) p W‖ ^ 2 := by
  have hd : W = hilbertTensorLeftInclₗᵢ H i (HilbertTensor.mapL (.id ℂ H) q W) +
      hilbertTensorLeftInclₗᵢ H j (HilbertTensor.mapL (.id ℂ H) p W) := by
    rw [hilbertTensorLeftInclₗᵢ_apply, hilbertTensorLeftInclₗᵢ_apply]
    exact hilbertTensor_shortExact_decomp H i j p q hdecomp W
  have ho := hilbertTensor_leftIncl_inner_eq_zero i j horth
    (HilbertTensor.mapL (.id ℂ H) q W) (HilbertTensor.mapL (.id ℂ H) p W)
  calc ‖W‖ ^ 2
      = ‖hilbertTensorLeftInclₗᵢ H i (HilbertTensor.mapL (.id ℂ H) q W) +
          hilbertTensorLeftInclₗᵢ H j (HilbertTensor.mapL (.id ℂ H) p W)‖ ^ 2 := by rw [← hd]
    _ = ‖hilbertTensorLeftInclₗᵢ H i (HilbertTensor.mapL (.id ℂ H) q W)‖ ^ 2 +
          ‖hilbertTensorLeftInclₗᵢ H j (HilbertTensor.mapL (.id ℂ H) p W)‖ ^ 2 := by
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    _ = ‖HilbertTensor.mapL (.id ℂ H) q W‖ ^ 2 +
          ‖HilbertTensor.mapL (.id ℂ H) p W‖ ^ 2 := by
        rw [(hilbertTensorLeftInclₗᵢ H i).norm_map, (hilbertTensorLeftInclₗᵢ H j).norm_map]

private lemma hilbertTensor_mellin_comm_proj {H X Y A B C D : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (fX : HilbertTensor ℂ H A ≃ₗᵢ[ℂ] X) (fY : HilbertTensor ℂ H B ≃ₗᵢ[ℂ] Y)
    (eA : A ≃ₗᵢ[ℂ] C) (eB : B ≃ₗᵢ[ℂ] D)
    (gP : X →L[ℂ] Y) (rP : A →L[ℂ] B) (aP : C →L[ℂ] D)
    (h_top : gP ∘L fX.toLinearIsometry.toContinuousLinearMap =
      fY.toLinearIsometry.toContinuousLinearMap ∘L HilbertTensor.mapL (.id ℂ H) rP)
    (h_rad : eB.toLinearIsometry.toContinuousLinearMap ∘L rP =
      aP ∘L eA.toLinearIsometry.toContinuousLinearMap) :
    (fY.symm.trans
          (HilbertTensor.congrIsometry (.refl ℂ H) eB)).toLinearIsometry.toContinuousLinearMap
        ∘L gP =
      HilbertTensor.mapL (.id ℂ H) aP ∘L
        (fX.symm.trans
          (HilbertTensor.congrIsometry (.refl ℂ H) eA)).toLinearIsometry.toContinuousLinearMap := by
  have hmid :
      (HilbertTensor.congrIsometry (.refl ℂ H) eB).toLinearIsometry.toContinuousLinearMap ∘L
          HilbertTensor.mapL (.id ℂ H) rP =
        HilbertTensor.mapL (.id ℂ H) aP ∘L
          (HilbertTensor.congrIsometry (.refl ℂ H) eA).toLinearIsometry.toContinuousLinearMap := by
    refine HilbertTensor.hom_ext fun h a ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, HilbertTensor.mapL_tmul,
      ContinuousLinearMap.id_apply, HilbertTensor.congrIsometry_tmul,
      LinearIsometryEquiv.coe_refl, id_eq]
    have hr := congrArg (fun T ↦ T a) h_rad
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] using congrArg (HilbertTensor.tmul ℂ h) hr
  ext1 x
  let u := fX.symm x
  have hx : x = fX u := (fX.apply_symm_apply x).symm
  rw [hx]
  have h1 := congrArg (fun T ↦ T u) h_top
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at h1 ⊢
  rw [h1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    fY.symm_apply_apply, fX.symm_apply_apply]
  have h2 := congrArg (fun T ↦ T u) hmid
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] using h2

private lemma hilbertTensor_mellin_comm_incl {H X Y A B C D : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    (fX : HilbertTensor ℂ H A ≃ₗᵢ[ℂ] X) (fY : HilbertTensor ℂ H B ≃ₗᵢ[ℂ] Y)
    (eA : A ≃ₗᵢ[ℂ] C) (eB : B ≃ₗᵢ[ℂ] D)
    (gI : X →ₗᵢ[ℂ] Y) (rI : A →ₗᵢ[ℂ] B) (aI : C →ₗᵢ[ℂ] D)
    (h_top : gI.toContinuousLinearMap ∘L fX.toLinearIsometry.toContinuousLinearMap =
      fY.toLinearIsometry.toContinuousLinearMap ∘L
        (hilbertTensorLeftInclₗᵢ H rI).toContinuousLinearMap)
    (h_rad : eB.toLinearIsometry.toContinuousLinearMap ∘L rI.toContinuousLinearMap =
      aI.toContinuousLinearMap ∘L eA.toLinearIsometry.toContinuousLinearMap) :
    (fY.symm.trans
          (HilbertTensor.congrIsometry (.refl ℂ H) eB)).toLinearIsometry.toContinuousLinearMap
        ∘L gI.toContinuousLinearMap =
      (hilbertTensorLeftInclₗᵢ H aI).toContinuousLinearMap ∘L
        (fX.symm.trans
          (HilbertTensor.congrIsometry (.refl ℂ H) eA)).toLinearIsometry.toContinuousLinearMap := by
  have hr : (hilbertTensorLeftInclₗᵢ H rI).toContinuousLinearMap =
      HilbertTensor.mapL (.id ℂ H) rI.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun w ↦ hilbertTensorLeftInclₗᵢ_apply H rI w
  have ha : (hilbertTensorLeftInclₗᵢ H aI).toContinuousLinearMap =
      HilbertTensor.mapL (.id ℂ H) aI.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun w ↦ hilbertTensorLeftInclₗᵢ_apply H aI w
  rw [ha]
  rw [hr] at h_top
  exact hilbertTensor_mellin_comm_proj fX fY eA eB gI.toContinuousLinearMap
    rI.toContinuousLinearMap aI.toContinuousLinearMap h_top h_rad

private lemma hilbertTensor_leftIncl_decomp {H A B C : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    (i : A →ₗᵢ[ℂ] B) (j : C →ₗᵢ[ℂ] B) (p : B →L[ℂ] C) (q : B →L[ℂ] A)
    (hdecomp : ∀ b, b = i (q b) + j (p b)) (W : HilbertTensor ℂ H B) :
    W = hilbertTensorLeftInclₗᵢ H i (HilbertTensor.mapL (.id ℂ H) q W) +
        hilbertTensorLeftInclₗᵢ H j (HilbertTensor.mapL (.id ℂ H) p W) := by
  rw [hilbertTensorLeftInclₗᵢ_apply, hilbertTensorLeftInclₗᵢ_apply]
  exact hilbertTensor_shortExact_decomp H i j p q hdecomp W

/-- Direct-sum decomposition of the tensored analytic lower-bounded space (`1 < a`). -/
theorem groupAnalyticLowerBounded_decomp (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a)
    (W : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LowerBoundedHardySobolevSubspace b N a)) :
    W = groupPaleyWienerToLowerBoundedₗᵢ M b N ha
          (groupLowerBoundedToPaleyWienerL M b N ha W) +
        groupLeftHardyToLowerBoundedₗᵢ M b N ha
          (groupLowerBoundedToLeftHardyL M b N ha W) := by
  have := completeSpace_paleyWienerSubspace b N ha
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  exact hilbertTensor_leftIncl_decomp
    (paleyWienerToLowerBoundedₗᵢ b N a) (leftHardyToLowerBoundedₗᵢ b N a)
    (lowerBoundedToLeftHardyL b N ha) (lowerBoundedToPaleyWienerL b N ha)
    (lowerBoundedHardySobolev_decomp b N ha) W

/-- Orthogonality of the tensored Paley–Wiener and left Hardy–Sobolev inclusions (`1 < a`). -/
theorem groupAnalyticLowerBounded_inner_eq_zero (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a)
    (U : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (PaleyWienerSubspace b N a))
    (V : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LeftHardySobolevSubspace b N)) :
    ⟪groupPaleyWienerToLowerBoundedₗᵢ M b N ha U,
      groupLeftHardyToLowerBoundedₗᵢ M b N ha V⟫_ℂ = 0 := by
  have := completeSpace_paleyWienerSubspace b N ha
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  exact hilbertTensor_leftIncl_inner_eq_zero
    (paleyWienerToLowerBoundedₗᵢ b N a) (leftHardyToLowerBoundedₗᵢ b N a)
    (lowerBoundedHardySobolev_inner_eq_zero b N ha) U V

/-- Pythagorean norm-squared identity on the tensored analytic lower-bounded space (`1 < a`). -/
theorem groupAnalyticLowerBounded_norm_sq_eq (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a)
    (W : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LowerBoundedHardySobolevSubspace b N a)) :
    ‖W‖ ^ 2 =
      ‖groupLowerBoundedToPaleyWienerL M b N ha W‖ ^ 2 +
        ‖groupLowerBoundedToLeftHardyL M b N ha W‖ ^ 2 := by
  have := completeSpace_paleyWienerSubspace b N ha
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  exact hilbertTensor_leftIncl_norm_sq_eq
    (paleyWienerToLowerBoundedₗᵢ b N a) (leftHardyToLowerBoundedₗᵢ b N a)
    (lowerBoundedToLeftHardyL b N ha) (lowerBoundedToPaleyWienerL b N ha)
    (lowerBoundedHardySobolev_decomp b N ha) (lowerBoundedHardySobolev_inner_eq_zero b N ha) W

/-- Exactness of the tensored analytic short exact sequence (`1 < a`):
$0 \to L^2(G_1) \mathbin{\widehat{\otimes}} \mathrm{PW}_b^{2N,2}(\mathbb{C}, a) \to
L^2(G_1) \mathbin{\widehat{\otimes}} H^{2N,2}_a(\mathbb{C}_{<b}) \to
L^2(G_1) \mathbin{\widehat{\otimes}} H^{2N,2}(\mathbb{C}_{<b}) \to 0$. -/
theorem groupAnalytic_shortExact (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    Function.Injective (groupPaleyWienerToLowerBoundedₗᵢ M b N ha) ∧
      Function.Surjective (groupLowerBoundedToLeftHardyL M b N ha) ∧
        LinearMap.range (groupPaleyWienerToLowerBoundedₗᵢ M b N ha).toLinearMap =
          LinearMap.ker (groupLowerBoundedToLeftHardyL M b N ha).toLinearMap := by
  have := completeSpace_paleyWienerSubspace b N ha
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  refine ⟨(groupPaleyWienerToLowerBoundedₗᵢ M b N ha).injective,
    hilbertTensor_shortExact_surjective (Lp ℂ 2 M.unitMeasure)
      (leftHardyToLowerBoundedₗᵢ b N a) (lowerBoundedToLeftHardyL b N ha)
      (lowerBoundedToLeftHardyL_comp_leftHardyToLowerBoundedₗᵢ b N ha), ?_⟩
  exact (hilbertTensor_shortExact_ker_eq_range (Lp ℂ 2 M.unitMeasure)
    (paleyWienerToLowerBoundedₗᵢ b N a) (leftHardyToLowerBoundedₗᵢ b N a)
    (lowerBoundedToLeftHardyL b N ha) (lowerBoundedToPaleyWienerL b N ha)
    (lowerBoundedToLeftHardyL_comp_paleyWienerToLowerBoundedₗᵢ b N ha)
    (lowerBoundedHardySobolev_decomp b N ha)).symm

/-- Closed range of `groupPaleyWienerToLowerBoundedₗᵢ M b N ha`. -/
theorem isClosed_range_groupPaleyWienerToLowerBoundedₗᵢ (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    IsClosed (Set.range (groupPaleyWienerToLowerBoundedₗᵢ M b N ha)) := by
  have := completeSpace_paleyWienerSubspace b N ha
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  exact isClosed_range_hilbertTensorLeftInclₗᵢ (Lp ℂ 2 M.unitMeasure)
    (paleyWienerToLowerBoundedₗᵢ b N a)

/-- `groupLowerBoundedToLeftHardyL M b N ha` is an open map. -/
theorem isOpenMap_groupLowerBoundedToLeftHardyL (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    IsOpenMap (groupLowerBoundedToLeftHardyL M b N ha) :=
  hilbertTensor_shortExact_isOpenMap (Lp ℂ 2 M.unitMeasure)
    (paleyWienerToLowerBoundedₗᵢ b N a) (leftHardyToLowerBoundedₗᵢ b N a)
    (lowerBoundedToLeftHardyL b N ha) (lowerBoundedToPaleyWienerL b N ha)
    (lowerBoundedToLeftHardyL_comp_paleyWienerToLowerBoundedₗᵢ b N ha)
    (lowerBoundedToLeftHardyL_comp_leftHardyToLowerBoundedₗᵢ b N ha)
    (lowerBoundedHardySobolev_decomp b N ha)

/-- Splitting identity `groupLowerBoundedToLeftHardyL ∘L groupLeftHardyToLowerBoundedₗᵢ = id`. -/
theorem groupLowerBoundedToLeftHardyL_comp_groupLeftHardyToLowerBoundedₗᵢ
    (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (groupLowerBoundedToLeftHardyL M b N ha).comp
        (groupLeftHardyToLowerBoundedₗᵢ M b N ha).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ
        (HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LeftHardySobolevSubspace b N)) := by
  refine HilbertTensor.hom_ext fun φ Ψ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    groupLeftHardyToLowerBoundedₗᵢ_tmul, groupLowerBoundedToLeftHardyL_tmul,
    ContinuousLinearMap.id_apply]
  have h := congrArg (fun T ↦ T Ψ)
    (lowerBoundedToLeftHardyL_comp_leftHardyToLowerBoundedₗᵢ b N ha)
  simpa using congrArg (HilbertTensor.tmul ℂ φ) h

/-- Splitting identity `groupLowerBoundedToPaleyWienerL ∘L groupPaleyWienerToLowerBoundedₗᵢ = id`.
-/
theorem groupLowerBoundedToPaleyWienerL_comp_groupPaleyWienerToLowerBoundedₗᵢ
    (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (groupLowerBoundedToPaleyWienerL M b N ha).comp
        (groupPaleyWienerToLowerBoundedₗᵢ M b N ha).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ
        (HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (PaleyWienerSubspace b N a)) := by
  refine HilbertTensor.hom_ext fun φ Φ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    groupPaleyWienerToLowerBoundedₗᵢ_tmul, groupLowerBoundedToPaleyWienerL_tmul,
    ContinuousLinearMap.id_apply]
  have h := congrArg (fun T ↦ T Φ)
    (lowerBoundedToPaleyWienerL_comp_paleyWienerToLowerBoundedₗᵢ b N ha)
  simpa using congrArg (HilbertTensor.tmul ℂ φ) h

/-- Square commutativity of `groupLowerBoundedMellinEquiv` with `groupCompactToLowerBoundedₗᵢ`. -/
theorem groupLowerBoundedMellinEquiv_comp_groupCompactToLowerBoundedₗᵢ
    (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (groupLowerBoundedMellinEquiv M b N ha).toLinearIsometry.toContinuousLinearMap ∘L
        (groupCompactToLowerBoundedₗᵢ M b (2 * (N : ℝ)) a).toContinuousLinearMap =
      (groupPaleyWienerToLowerBoundedₗᵢ M b N ha).toContinuousLinearMap ∘L
        (groupCompactMellinEquiv M b N ha).toLinearIsometry.toContinuousLinearMap := by
  have := completeSpace_paleyWienerSubspace b N ha
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  exact hilbertTensor_mellin_comm_incl
    (groupCompactSupportFubiniEquiv M b (2 * (N : ℝ)) a)
    (groupLowerBoundedFubiniEquiv M b (2 * (N : ℝ)) a)
    (mellinPaleyWienerEquiv b N ha) (mellinLowerBoundedEquiv b N ha)
    (groupCompactToLowerBoundedₗᵢ M b (2 * (N : ℝ)) a)
    (compactToLowerBoundedₗᵢ b (2 * (N : ℝ)) a) (paleyWienerToLowerBoundedₗᵢ b N a)
    (groupCompactToLowerBoundedₗᵢ_comp_fubiniEquiv M b (2 * (N : ℝ)) a)
    (mellinLowerBoundedEquiv_comp_compactToLowerBoundedₗᵢ b N ha)

/-- Square commutativity of `groupLowerBoundedMellinEquiv` with `groupGeOneToLowerBoundedₗᵢ`. -/
theorem groupLowerBoundedMellinEquiv_comp_groupGeOneToLowerBoundedₗᵢ
    (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (groupLowerBoundedMellinEquiv M b N ha).toLinearIsometry.toContinuousLinearMap ∘L
        (groupGeOneToLowerBoundedₗᵢ M b (2 * (N : ℝ)) ha).toContinuousLinearMap =
      (groupLeftHardyToLowerBoundedₗᵢ M b N ha).toContinuousLinearMap ∘L
        (groupGeOneMellinEquiv M b N).toLinearIsometry.toContinuousLinearMap := by
  have := completeSpace_lowerBoundedHardySobolevSubspace b N ha
  exact hilbertTensor_mellin_comm_incl
    (groupGeOneFubiniEquiv M b (2 * (N : ℝ)))
    (groupLowerBoundedFubiniEquiv M b (2 * (N : ℝ)) a)
    (mellinLeftHardyEquiv b N) (mellinLowerBoundedEquiv b N ha)
    (groupGeOneToLowerBoundedₗᵢ M b (2 * (N : ℝ)) ha)
    (geOneToLowerBoundedₗᵢ b (2 * (N : ℝ)) ha) (leftHardyToLowerBoundedₗᵢ b N a)
    (groupGeOneToLowerBoundedₗᵢ_comp_fubiniEquiv M b (2 * (N : ℝ)) ha)
    (mellinLowerBoundedEquiv_comp_geOneToLowerBoundedₗᵢ b N ha)

/-- Square commutativity of `groupGeOneMellinEquiv` with `groupLowerBoundedToGeOneL`. -/
theorem groupGeOneMellinEquiv_comp_groupLowerBoundedToGeOneL
    (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (groupGeOneMellinEquiv M b N).toLinearIsometry.toContinuousLinearMap ∘L
        groupLowerBoundedToGeOneL M b (2 * (N : ℝ)) a =
      groupLowerBoundedToLeftHardyL M b N ha ∘L
        (groupLowerBoundedMellinEquiv M b N ha).toLinearIsometry.toContinuousLinearMap :=
  hilbertTensor_mellin_comm_proj
    (groupLowerBoundedFubiniEquiv M b (2 * (N : ℝ)) a)
    (groupGeOneFubiniEquiv M b (2 * (N : ℝ)))
    (mellinLowerBoundedEquiv b N ha) (mellinLeftHardyEquiv b N)
    (groupLowerBoundedToGeOneL M b (2 * (N : ℝ)) a)
    (lowerBoundedToGeOneL b (2 * (N : ℝ)) a) (lowerBoundedToLeftHardyL b N ha)
    (groupLowerBoundedToGeOneL_comp_fubiniEquiv M b (2 * (N : ℝ)) a)
    (mellinLeftHardyEquiv_comp_lowerBoundedToGeOneL b N ha)

/-- Square commutativity of `groupCompactMellinEquiv` with `groupLowerBoundedToCompactL`. -/
theorem groupCompactMellinEquiv_comp_groupLowerBoundedToCompactL
    (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (groupCompactMellinEquiv M b N ha).toLinearIsometry.toContinuousLinearMap ∘L
        groupLowerBoundedToCompactL M b (2 * (N : ℝ)) a =
      groupLowerBoundedToPaleyWienerL M b N ha ∘L
        (groupLowerBoundedMellinEquiv M b N ha).toLinearIsometry.toContinuousLinearMap :=
  hilbertTensor_mellin_comm_proj
    (groupLowerBoundedFubiniEquiv M b (2 * (N : ℝ)) a)
    (groupCompactSupportFubiniEquiv M b (2 * (N : ℝ)) a)
    (mellinLowerBoundedEquiv b N ha) (mellinPaleyWienerEquiv b N ha)
    (groupLowerBoundedToCompactL M b (2 * (N : ℝ)) a)
    (lowerBoundedToCompactL b (2 * (N : ℝ)) a) (lowerBoundedToPaleyWienerL b N ha)
    (groupLowerBoundedToCompactL_comp_fubiniEquiv M b (2 * (N : ℝ)) a)
    (mellinPaleyWienerEquiv_comp_lowerBoundedToCompactL b N ha)

end ModulatedGroupMellin

/-! ### 2. Vector-valued Hilbert-tensor point-evaluation operators -/

section VectorValuedPointEvaluation

/-- Right-slot contraction of a completed Hilbert tensor product `HilbertTensor ℂ H K` against any
continuous linear functional `ℓ : K →L[ℂ] ℂ`, valued in a complete Hilbert space `H`. -/
noncomputable def hilbertTensorRightEvalCLM {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ℓ : K →L[ℂ] ℂ) :
    HilbertTensor ℂ H K →L[ℂ] H :=
  (HilbertTensor.ridIsometry ℂ H).toLinearIsometry.toContinuousLinearMap ∘L
    HilbertTensor.mapL (.id ℂ H) ℓ

/-- Action of `hilbertTensorRightEvalCLM` on completed pure tensors:
`tmul ℂ h k ↦ ℓ k • h`. -/
@[simp]
theorem hilbertTensorRightEvalCLM_tmul {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ℓ : K →L[ℂ] ℂ) (h : H) (k : K) :
    hilbertTensorRightEvalCLM ℓ (HilbertTensor.tmul ℂ h k) = ℓ k • h := by
  simp [hilbertTensorRightEvalCLM]

/-- Operator-norm bound `‖hilbertTensorRightEvalCLM ℓ‖ ≤ ‖ℓ‖`. -/
theorem norm_hilbertTensorRightEvalCLM_le {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ℓ : K →L[ℂ] ℂ) :
    ‖(hilbertTensorRightEvalCLM ℓ : HilbertTensor ℂ H K →L[ℂ] H)‖ ≤ ‖ℓ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun w ↦ ?_
  calc ‖hilbertTensorRightEvalCLM ℓ w‖
      = ‖HilbertTensor.mapL (.id ℂ H) ℓ w‖ :=
        (HilbertTensor.ridIsometry ℂ H).norm_map _
    _ ≤ ‖HilbertTensor.mapL (.id ℂ H) ℓ‖ * ‖w‖ :=
        (HilbertTensor.mapL (.id ℂ H) ℓ).le_opNorm w
    _ ≤ (‖(.id ℂ H : H →L[ℂ] H)‖ * ‖ℓ‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (HilbertTensor.norm_mapL_le (.id ℂ H) ℓ) (norm_nonneg w)
    _ ≤ (1 * ‖ℓ‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_id_le) (norm_nonneg ℓ))
          (norm_nonneg w)
    _ = ‖ℓ‖ * ‖w‖ := by ring

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Vector-valued `m`-th derivative point-evaluation operator at `z ∈ leftHalfPlane b` on
$L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} H^{2N,2}_a(\mathbb{C}_{<b})$ (`1 < a`). -/
noncomputable def groupHardySobolevPointEvalDerivCLM (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : z ∈ leftHalfPlane b) (m : ℕ) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (LowerBoundedHardySobolevSubspace b N a) →L[ℂ]
      Lp ℂ 2 M.unitMeasure :=
  hilbertTensorRightEvalCLM (hardySobolevPointEvalDerivCLM b N ha hz m)

/-- Pure-tensor evaluation of `groupHardySobolevPointEvalDerivCLM`. -/
theorem groupHardySobolevPointEvalDerivCLM_tmul (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : z ∈ leftHalfPlane b) (m : ℕ)
    (φ : Lp ℂ 2 M.unitMeasure) (F : LowerBoundedHardySobolevSubspace b N a) :
    groupHardySobolevPointEvalDerivCLM M b N ha hz m (HilbertTensor.tmul ℂ φ F) =
      iteratedDeriv m (lowerBoundedHardyRep b N ha F) z • φ := by
  simp [groupHardySobolevPointEvalDerivCLM]

/-- Operator-norm bound on `groupHardySobolevPointEvalDerivCLM`. -/
theorem norm_groupHardySobolevPointEvalDerivCLM_le (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : z ∈ leftHalfPlane b) (m : ℕ) :
    ‖groupHardySobolevPointEvalDerivCLM M b N ha hz m‖ ≤
      ‖hardySobolevPointEvalDerivCLM b N ha hz m‖ :=
  norm_hilbertTensorRightEvalCLM_le _

/-- Vector-valued `m`-th derivative point-evaluation operator at any `z : ℂ` on
$L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} \mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$ (`1 < a`). -/
noncomputable def groupPaleyWienerPointEvalDerivCLM (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) (z : ℂ) (m : ℕ) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (PaleyWienerSubspace b N a) →L[ℂ]
      Lp ℂ 2 M.unitMeasure :=
  hilbertTensorRightEvalCLM (paleyWienerPointEvalDerivCLM b N ha z m)

/-- Pure-tensor evaluation of `groupPaleyWienerPointEvalDerivCLM`. -/
theorem groupPaleyWienerPointEvalDerivCLM_tmul (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) (z : ℂ) (m : ℕ)
    (φ : Lp ℂ 2 M.unitMeasure) (Φ : PaleyWienerSubspace b N a) :
    groupPaleyWienerPointEvalDerivCLM M b N ha z m (HilbertTensor.tmul ℂ φ Φ) =
      iteratedDeriv m (paleyWienerRep b N ha Φ) z • φ := by
  simp [groupPaleyWienerPointEvalDerivCLM]

/-- Vector-valued point-evaluation operator at `s : ℂ` on
$L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} \mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$ (`1 < a`). -/
noncomputable def groupPaleyWienerPointEvalCLM (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) (s : ℂ) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (PaleyWienerSubspace b N a) →L[ℂ]
      Lp ℂ 2 M.unitMeasure :=
  hilbertTensorRightEvalCLM (paleyWienerPointEvalCLM b N ha s)

/-- Pure-tensor evaluation of `groupPaleyWienerPointEvalCLM`. -/
theorem groupPaleyWienerPointEvalCLM_tmul (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) (s : ℂ)
    (φ : Lp ℂ 2 M.unitMeasure) (Φ : PaleyWienerSubspace b N a) :
    groupPaleyWienerPointEvalCLM M b N ha s (HilbertTensor.tmul ℂ φ Φ) =
      paleyWienerRep b N ha Φ s • φ := by
  simp [groupPaleyWienerPointEvalCLM]

/-- Sharp operator-norm bound on `groupPaleyWienerPointEvalCLM` for `s.re ≠ b`. -/
theorem norm_groupPaleyWienerPointEvalCLM_le_of_re_ne_b (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) {s : ℂ} (hs : s.re ≠ b) :
    ‖groupPaleyWienerPointEvalCLM M b N ha s‖ ≤
      Real.sqrt ((1 - a ^ (-2 * (s.re - b))) / (2 * (s.re - b))) :=
  (norm_hilbertTensorRightEvalCLM_le _).trans
    (norm_paleyWienerPointEvalCLM_le_of_re_ne_b b N ha hs)

/-- Sharp operator-norm bound on `groupPaleyWienerPointEvalCLM` along `s.re = b`. -/
theorem norm_groupPaleyWienerPointEvalCLM_le_of_re_eq_b (M : ModulatedLCAGroup G)
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) {s : ℂ} (hs : s.re = b) :
    ‖groupPaleyWienerPointEvalCLM M b N ha s‖ ≤ Real.sqrt (Real.log a) :=
  (norm_hilbertTensorRightEvalCLM_le _).trans
    (norm_paleyWienerPointEvalCLM_le_of_re_eq_b b N ha hs)

/-- Vector-valued boundary Sobolev derivative evaluation operator for `m < N` at `b + y * I` on
$L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} H^N(b + i\mathbb{R})$. -/
noncomputable def groupBLineSobolevBoundaryEvalDerivCLM (M : ModulatedLCAGroup G)
    (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSobolevSpace N) →L[ℂ]
      Lp ℂ 2 M.unitMeasure :=
  hilbertTensorRightEvalCLM (bLineSobolevBoundaryEvalDerivCLM b hm y)

/-- Pure-tensor evaluation of `groupBLineSobolevBoundaryEvalDerivCLM`. -/
theorem groupBLineSobolevBoundaryEvalDerivCLM_tmul (M : ModulatedLCAGroup G)
    (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ)
    (φ : Lp ℂ 2 M.unitMeasure) (Φ : BLineSobolevSpace N) :
    groupBLineSobolevBoundaryEvalDerivCLM M b hm y (HilbertTensor.tmul ℂ φ Φ) =
      bLineSobolevBoundaryEvalDerivCLM b hm y Φ • φ := by
  simp [groupBLineSobolevBoundaryEvalDerivCLM]

/-- Operator-norm bound `‖groupBLineSobolevBoundaryEvalDerivCLM M b hm y‖ ≤ √π` for `m < N`. -/
theorem norm_groupBLineSobolevBoundaryEvalDerivCLM_le (M : ModulatedLCAGroup G)
    (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ) :
    ‖groupBLineSobolevBoundaryEvalDerivCLM M b hm y‖ ≤ Real.sqrt Real.pi :=
  (norm_hilbertTensorRightEvalCLM_le _).trans
    (norm_bLineSobolevBoundaryEvalDerivCLM_le b hm y)

end VectorValuedPointEvaluation

/-! ### 3. Nontriviality on $\mathbb{R}_{>0}$ and $\mathbb{C}^\times$ -/

section Nontriviality

private lemma bLineMeasure_Icc_lt_top (b s : ℝ) {c d : ℝ} (hc : 0 < c) :
    bLineMeasure b s (Set.Icc c d) < ⊤ := by
  by_cases hcd : c ≤ d
  · let E : Set ℝ := Set.Icc c d
    have hE_sub : E ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le hc ht.1
    have hmb : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * b - 1))) :=
      (measurable_id.pow_const (2 * b - 1)).ennreal_ofReal
    have hml : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ (s / 2))) :=
      ((measurable_const.add (Real.measurable_log.pow_const 2)).pow_const (s / 2)).ennreal_ofReal
    have hmeas : bLineMeasure b s E =
        ∫⁻ t in E, ENNReal.ofReal (t ^ (2 * b - 1) * (1 + (Real.log t) ^ 2) ^ (s / 2)) ∂volume := by
      rw [bLineMeasure_eq_withDensity_mellinMeasure, mellinMeasure_def,
        ← withDensity_mul _ hmb hml, withDensity_apply _ measurableSet_Icc,
        Measure.restrict_restrict_of_subset hE_sub]
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hE_sub ht).le _)]
    let w : ℝ → ℝ := fun t ↦ t ^ (2 * b - 1) * (1 + (Real.log t) ^ 2) ^ (s / 2)
    have hw_cont : ContinuousOn w E := by
      refine ContinuousOn.mul ?_ ?_
      · exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (hE_sub ht).ne'
      · refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inl (by positivity))
        exact continuousOn_const.add
          ((Real.continuousOn_log.mono fun t ht ↦ (hE_sub ht).ne').pow 2)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    have hle : bLineMeasure b s E ≤ ENNReal.ofReal C * volume E := by
      rw [hmeas]
      calc ∫⁻ t in E, ENNReal.ofReal (w t) ∂volume
          ≤ ∫⁻ _ in E, ENNReal.ofReal C ∂volume := by
            refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
            exact (le_abs_self (w t)).trans (by simpa [Real.norm_eq_abs] using hC t ht)
        _ = ENNReal.ofReal C * volume E := by rw [setLIntegral_const]
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · rw [Set.Icc_eq_empty hcd, measure_empty]
    exact ENNReal.zero_lt_top

private lemma bLineMeasure_Icc_ne_zero (b s : ℝ) {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    bLineMeasure b s (Set.Icc c d) ≠ 0 := by
  intro h0
  have hae : ∀ᵐ t ∂bLineMeasure b s, t ∉ Set.Icc c d := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using h0
  rw [ae_bLineMeasure_iff, ae_iff] at hae
  have hsub : Set.Icc c d ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le hc ht.1
  have hvol : volume (Set.Icc c d) = 0 := by
    have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Icc c d) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using hae
    rwa [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub] at h1
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
  linarith

private lemma indicatorConst_bLineSpace_ne_zero (b s : ℝ) {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    ∃ u : BLineSpace b s, u ≠ 0 ∧
      (u : ℝ → ℂ) =ᵐ[bLineMeasure b s] (Set.Icc c d).indicator (fun _ ↦ (1 : ℂ)) := by
  have hfin : bLineMeasure b s (Set.Icc c d) ≠ ⊤ := (bLineMeasure_Icc_lt_top b s (d := d) hc).ne
  let u : BLineSpace b s := indicatorConstLp 2 measurableSet_Icc hfin (1 : ℂ)
  refine ⟨u, fun hu0 ↦ ?_, ?_⟩
  · have hnorm : ‖u‖ = Real.sqrt ((bLineMeasure b s).real (Set.Icc c d)) := by
      rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
      simp [Real.sqrt_eq_rpow]
    rw [hu0, norm_zero, eq_comm, Real.sqrt_eq_zero measureReal_nonneg,
      Measure.real_def, ENNReal.toReal_eq_zero_iff] at hnorm
    exact hnorm.elim (bLineMeasure_Icc_ne_zero b s hc hcd) hfin
  · refine indicatorConstLp_coeFn.trans (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc c d <;> simp [ht]

/-- Existence of a nonzero element in `compactSupportSubspace b s a` for `1 < a`. -/
theorem exists_ne_zero_compactSupportSubspace (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    ∃ u : compactSupportSubspace b s a, u ≠ 0 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨u, hu_ne, hu_coe⟩ :=
    indicatorConst_bLineSpace_ne_zero b s (inv_pos.mpr ha0) (inv_lt_one_of_one_lt₀ ha)
  refine ⟨⟨u, ?_⟩, fun h0 ↦ hu_ne (congrArg Subtype.val h0)⟩
  rw [mem_compactSupportSubspace_iff]
  filter_upwards [hu_coe] with t ht hnot
  rw [ht, Set.indicator_of_notMem hnot]

/-- Existence of a nonzero element in `geOneSubspace b s`. -/
theorem exists_ne_zero_geOneSubspace (b s : ℝ) :
    ∃ u : geOneSubspace b s, u ≠ 0 := by
  obtain ⟨u, hu_ne, hu_coe⟩ :=
    indicatorConst_bLineSpace_ne_zero b s zero_lt_one one_lt_two
  refine ⟨⟨u, ?_⟩, fun h0 ↦ hu_ne (congrArg Subtype.val h0)⟩
  rw [mem_geOneSubspace_iff]
  filter_upwards [hu_coe] with t ht hnot
  have ht_not : t ∉ Set.Icc (1 : ℝ) 2 := fun hmem ↦ hnot hmem.1
  rw [ht, Set.indicator_of_notMem ht_not]

/-- Existence of a nonzero element in `leOneSubspace b s`. -/
theorem exists_ne_zero_leOneSubspace (b s : ℝ) :
    ∃ u : leOneSubspace b s, u ≠ 0 := by
  obtain ⟨u, hu_ne, hu_coe⟩ :=
    indicatorConst_bLineSpace_ne_zero b s (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨⟨u, ?_⟩, fun h0 ↦ hu_ne (congrArg Subtype.val h0)⟩
  rw [mem_leOneSubspace_iff]
  filter_upwards [hu_coe] with t ht hnot
  have ht_not : t ∉ Set.Icc (1 / 2 : ℝ) 1 := fun hmem ↦
    hnot ⟨by linarith [hmem.1], hmem.2⟩
  rw [ht, Set.indicator_of_notMem ht_not]

/-- Existence of a nonzero element in `PaleyWienerSubspace b N a` for `1 < a`. -/
theorem exists_ne_zero_paleyWienerSubspace (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ Φ : PaleyWienerSubspace b N a, Φ ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne_zero_compactSupportSubspace b (2 * (N : ℝ)) ha
  exact ⟨mellinPaleyWienerEquiv b N ha u, fun h0 ↦
    hu ((mellinPaleyWienerEquiv b N ha).injective (by simpa using h0))⟩

/-- `LeftHardySobolevSubspace b N` is nontrivial for all `b : ℝ` and `N : ℕ`. -/
instance instNontrivialLeftHardySobolevSubspace (b : ℝ) (N : ℕ) :
    Nontrivial (LeftHardySobolevSubspace b N) := by
  obtain ⟨u, hu⟩ := exists_ne_zero_geOneSubspace b (2 * (N : ℝ))
  exact ⟨⟨mellinLeftHardyEquiv b N u, 0, fun h0 ↦
    hu ((mellinLeftHardyEquiv b N).injective (by simpa using h0))⟩⟩

/-- `RightHardySobolevSubspace b N` is nontrivial for all `b : ℝ` and `N : ℕ`. -/
instance instNontrivialRightHardySobolevSubspace (b : ℝ) (N : ℕ) :
    Nontrivial (RightHardySobolevSubspace b N) := by
  obtain ⟨u, hu⟩ := exists_ne_zero_leOneSubspace b (2 * (N : ℝ))
  exact ⟨⟨mellinRightHardyEquiv b N u, 0, fun h0 ↦
    hu ((mellinRightHardyEquiv b N).injective (by simpa using h0))⟩⟩

/-- Existence of a nonzero element in `LowerBoundedHardySobolevSubspace b N a` for `1 < a`. -/
theorem exists_ne_zero_lowerBoundedHardySobolevSubspace (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ F : LowerBoundedHardySobolevSubspace b N a, F ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_ne_zero_paleyWienerSubspace b N ha
  exact ⟨paleyWienerToLowerBoundedₗᵢ b N a Φ, fun h0 ↦
    hΦ ((paleyWienerToLowerBoundedₗᵢ b N a).injective (by simpa using h0))⟩

/-- On the infinite-compact-kernel group `ℂˣ`,
`groupCompactSupportSubspace modulatedComplexUnits b (2 * N) a` contains a nonzero element for
`1 < a`. -/
theorem exists_ne_zero_groupCompactSupportSubspace_complexUnits (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    ∃ w : groupCompactSupportSubspace modulatedComplexUnits b (2 * (N : ℝ)) a, w ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_ne (0 : Lp ℂ 2 modulatedComplexUnits.unitMeasure)
  obtain ⟨u, hu⟩ := exists_ne_zero_compactSupportSubspace b (2 * (N : ℝ)) ha
  let w := groupCompactSupportFubiniEquiv modulatedComplexUnits b (2 * (N : ℝ)) a
    (HilbertTensor.tmul ℂ φ u)
  refine ⟨w, fun hw0 ↦ ?_⟩
  have hnorm : ‖w‖ = ‖φ‖ * ‖u‖ := by
    rw [(groupCompactSupportFubiniEquiv modulatedComplexUnits b (2 * (N : ℝ)) a).norm_map,
      HilbertTensor.norm_tmul]
  rw [hw0, norm_zero, eq_comm, mul_eq_zero] at hnorm
  exact hnorm.elim (fun h ↦ hφ (norm_eq_zero.mp h)) (fun h ↦ hu (norm_eq_zero.mp h))

/-- Every nonzero element of `PaleyWienerSubspace b N a` (`1 < a`) has a point `s : ℂ` at which its
canonical entire representative `paleyWienerRep` is nonzero. -/
theorem exists_paleyWienerRep_ne_zero (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {Φ : PaleyWienerSubspace b N a} (hΦ : Φ ≠ 0) :
    ∃ s : ℂ, paleyWienerRep b N ha Φ s ≠ 0 := by
  by_contra! hzero
  have hrep_eq : paleyWienerRep b N ha Φ = paleyWienerRep b N ha 0 := by
    ext s
    have h0 := (paleyWienerPointEvalCLM b N ha s).map_zero
    rw [paleyWienerPointEvalCLM_apply] at h0
    rw [hzero s, h0]
  obtain ⟨ϕ, hϕ, hbd⟩ := (mem_paleyWienerSubspace_iff b N a).mp Φ.2
  obtain ⟨ϕ₀, hϕ₀, hbd₀⟩ := (mem_paleyWienerSubspace_iff b N a).mp
    (PaleyWienerSubspace b N a).zero_mem
  have hϕ_eq : ϕ = ϕ₀ :=
    (eq_paleyWienerRep_of_isInPaleyWiener b N ha Φ hϕ hbd).trans
      (hrep_eq.trans (eq_paleyWienerRep_of_isInPaleyWiener b N ha 0 hϕ₀ hbd₀).symm)
  have hΦ0 : Φ = 0 := by
    refine Subtype.ext (Subtype.ext ?_)
    ext1 k
    have hc : 0 < (Nat.choose N k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))
    refine Lp.ext ((ae_smul_mellinVerticalMeasure_iff hc).mpr ?_)
    refine (hbd k).trans ?_
    rw [hϕ_eq]
    exact (hbd₀ k).symm
  exact hΦ hΦ0

/-- For `1 < a`, there exist `s : ℂ` and `Φ : PaleyWienerSubspace b N a` where
`paleyWienerPointEvalCLM b N ha s Φ ≠ 0`. -/
theorem exists_ne_zero_paleyWienerPointEvalCLM (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ (s : ℂ) (Φ : PaleyWienerSubspace b N a), paleyWienerPointEvalCLM b N ha s Φ ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_ne_zero_paleyWienerSubspace b N ha
  obtain ⟨s, hs⟩ := exists_paleyWienerRep_ne_zero b N ha hΦ
  exact ⟨s, Φ, by rwa [paleyWienerPointEvalCLM_apply]⟩

private lemma exists_param_hilbertTensorRightEval {ι H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (L : ι → K →L[ℂ] ℂ) (hex : ∃ (i : ι) (k : K), L i k ≠ 0) :
    ∃ (i : ι) (W : HilbertTensor ℂ H K), hilbertTensorRightEvalCLM (L i) W ≠ 0 := by
  obtain ⟨i, k, hk⟩ := hex
  obtain ⟨h, hh⟩ := exists_ne (0 : H)
  refine ⟨i, HilbertTensor.tmul ℂ h k, ?_⟩
  rw [hilbertTensorRightEvalCLM_tmul]
  exact smul_ne_zero hk hh

/-- Nontriviality of vector-valued Paley–Wiener point evaluation on any modulated LCA group
with nontrivial unit $L^2$ space (`1 < a`). -/
theorem exists_ne_zero_groupPaleyWienerEval {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCAGroup G)
    [Nontrivial (Lp ℂ 2 M.unitMeasure)] (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ (s : ℂ) (W : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (PaleyWienerSubspace b N a)),
      groupPaleyWienerPointEvalCLM M b N ha s W ≠ 0 :=
  exists_param_hilbertTensorRightEval (paleyWienerPointEvalCLM b N ha)
    (exists_ne_zero_paleyWienerPointEvalCLM b N ha)

/-- Nontriviality of vector-valued Paley–Wiener point evaluation on `ℂˣ` (`1 < a`). -/
theorem exists_ne_zero_groupPaleyWienerEval_complexUnits (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ (s : ℂ) (W : HilbertTensor ℂ (Lp ℂ 2 modulatedComplexUnits.unitMeasure)
      (PaleyWienerSubspace b N a)),
      groupPaleyWienerPointEvalCLM modulatedComplexUnits b N ha s W ≠ 0 :=
  exists_ne_zero_groupPaleyWienerEval modulatedComplexUnits b N ha

end Nontriviality

end PaperLib.MeasureTheory.HardySobolev
