/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.Analysis.SymmetricFock.SegalBargmann
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic

import PaperLib.Analysis.SymmetricFock.Weyl
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Composition Operators on Segal–Bargmann Spaces

Boundedness, exact operator norm, essential norm, compactness, and finite-dimensional
characterizations for composition operators $C_\varphi f = f \circ \varphi$ acting between
holomorphic Segal–Bargmann spaces $\mathcal{H}(\mathfrak{h}_2) \to \mathcal{H}(\mathfrak{h}_1)$
over complex Hilbert spaces $\mathfrak{h}_1, \mathfrak{h}_2$.

## Main declarations

* Minimal-norm preimages and contraction defect operators:
  `SymmetricFock.IsMinNormPreimage`, `SymmetricFock.minNormPreimage`,
  `SymmetricFock.existsUnique_isMinNormPreimage`,
  `SymmetricFock.norm_sq_eq_of_isMinNormPreimage`,
  `SymmetricFock.defectOp`, `SymmetricFock.defectOp_mul_self`, `SymmetricFock.norm_defectOp_sq`,
  `SymmetricFock.comp_defectOp`, `SymmetricFock.defectOp_comp_adjoint`,
  `SymmetricFock.isMinNormPreimage_defectOp_adjoint_iff`,
  `SymmetricFock.norm_affine_sq_sub_norm_sq`.
* Bounded composition operators and reproducing-kernel adjoint identities:
  `SymmetricFock.SegalBargmann.IsBoundedCompSymbol`,
  `SymmetricFock.SegalBargmann.compOp`, `SymmetricFock.SegalBargmann.compOp_apply`,
  `SymmetricFock.SegalBargmann.compOp_adjoint_scalarKer`,
  `SymmetricFock.SegalBargmann.compOp_adjoint_normKerFun`,
  `SymmetricFock.SegalBargmann.norm_compOp_adjoint_normKerFun`.
* Trieu Le's boundedness, exact norm, and essential norm theorems, and
  Carswell–MacCluer–Schuster's finite-dimensional characterization (see also
  `PaperLib.Analysis.SymmetricFock.CompactComposition` for compactness):
  `SymmetricFock.SegalBargmann.norm_compOp_eq_of_isMinNormPreimage`,
  `SymmetricFock.SegalBargmann.norm_compOp_sq_eq_of_isMinNormPreimage`,
  `SymmetricFock.SegalBargmann.isBoundedCompSymbol_iff`,
  `SymmetricFock.SegalBargmann.essentialNorm_compOp_eq_opNorm_of_opNorm_eq_one`,
  `SymmetricFock.SegalBargmann.isBoundedCompSymbol_iff_finiteDimensional`,
  `SymmetricFock.SegalBargmann.norm_compOp_eq_of_finiteDimensional`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u u₁ u₂

/-! ### 1. Minimal-Norm Preimages for Bounded Self-Adjoint Operators -/

section MinNormPreimage

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `IsMinNormPreimage P y v` asserts that `v` lies in `(LinearMap.ker P.toLinearMap)ᗮ` and
satisfies `P v = y`. When `P` is self-adjoint on a Hilbert space and
`y ∈ LinearMap.range P.toLinearMap`, this uniquely characterizes the minimal-norm preimage of
`y` under `P`. -/
def IsMinNormPreimage (P : H →L[ℂ] H) (y v : H) : Prop :=
  v ∈ (LinearMap.ker P.toLinearMap)ᗮ ∧ P v = y

/-- Unfolding lemma for `IsMinNormPreimage`. -/
theorem isMinNormPreimage_def (P : H →L[ℂ] H) (y v : H) :
    IsMinNormPreimage P y v ↔ v ∈ (LinearMap.ker P.toLinearMap)ᗮ ∧ P v = y := Iff.rfl

private lemma isSymmetric_apply [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsSelfAdjoint P) (x y : H) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP x y

/-- Orthogonal complement of `LinearMap.range P.toLinearMap` equals `LinearMap.ker P.toLinearMap`
when `P` is self-adjoint. -/
theorem orthogonal_range_eq_ker [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsSelfAdjoint P) :
    (LinearMap.range P.toLinearMap)ᗮ = LinearMap.ker P.toLinearMap := by
  ext x
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ ext_inner_left ℂ fun z ↦ ?_, fun hx z ↦ ?_⟩
  · rw [inner_zero_right, ← isSymmetric_apply hP z x, h z]
  · rw [isSymmetric_apply hP z x, hx, inner_zero_right]

/-- Orthogonal complement of `LinearMap.ker P.toLinearMap` equals
`(LinearMap.range P.toLinearMap).topologicalClosure` when `P` is self-adjoint on a complete
inner product space. -/
theorem orthogonal_ker_eq_topologicalClosure_range [CompleteSpace H] {P : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) :
    (LinearMap.ker P.toLinearMap)ᗮ = (LinearMap.range P.toLinearMap).topologicalClosure := by
  rw [← orthogonal_range_eq_ker hP]
  exact (LinearMap.range P.toLinearMap).orthogonal_orthogonal_eq_closure

/-- Uniqueness of `IsMinNormPreimage P y v` for any bounded linear operator `P`. -/
theorem IsMinNormPreimage.unique {P : H →L[ℂ] H} {y v₁ v₂ : H}
    (h₁ : IsMinNormPreimage P y v₁) (h₂ : IsMinNormPreimage P y v₂) : v₁ = v₂ := by
  have hker : v₁ - v₂ ∈ LinearMap.ker P.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, h₁.2, h₂.2, sub_self]
  have horth : v₁ - v₂ ∈ (LinearMap.ker P.toLinearMap)ᗮ :=
    (LinearMap.ker P.toLinearMap)ᗮ.sub_mem h₁.1 h₂.1
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _)) _ hker horth)

/-- Pythagoras identity `‖w‖ ^ 2 = ‖v‖ ^ 2 + ‖w - v‖ ^ 2` for any preimage `w` (`P w = y`) relative
to `IsMinNormPreimage P y v`. -/
theorem norm_sq_eq_of_isMinNormPreimage {P : H →L[ℂ] H} {y v w : H}
    (hv : IsMinNormPreimage P y v) (hw : P w = y) :
    ‖w‖ ^ 2 = ‖v‖ ^ 2 + ‖w - v‖ ^ 2 := by
  have hker : w - v ∈ LinearMap.ker P.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hw, hv.2, sub_self]
  have hv1 := hv.1
  rw [Submodule.mem_orthogonal] at hv1
  have horth : ⟪v, w - v⟫_ℂ = 0 := inner_eq_zero_symm.mp (hv1 (w - v) hker)
  have hsum : v + (w - v) = w := add_sub_cancel v w
  calc ‖w‖ ^ 2 = ‖v + (w - v)‖ ^ 2 := by rw [hsum]
    _ = ‖v‖ ^ 2 + 2 * (⟪v, w - v⟫_ℂ).re + ‖w - v‖ ^ 2 := norm_add_sq (𝕜 := ℂ) v (w - v)
    _ = ‖v‖ ^ 2 + ‖w - v‖ ^ 2 := by rw [horth, Complex.zero_re]; ring

/-- Norm minimality `‖v‖ ≤ ‖w‖` for `IsMinNormPreimage P y v` among all solutions `P w = y`. -/
theorem norm_le_of_isMinNormPreimage {P : H →L[ℂ] H} {y v w : H}
    (hv : IsMinNormPreimage P y v) (hw : P w = y) : ‖v‖ ≤ ‖w‖ := by
  have hsq := norm_sq_eq_of_isMinNormPreimage hv hw
  have hle : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w - v‖]
  exact (sq_le_sq₀ (norm_nonneg v) (norm_nonneg w)).mp hle

/-- Existence and uniqueness of `IsMinNormPreimage P y v` for every
`y ∈ LinearMap.range P.toLinearMap` when `P` is a bounded linear operator on a complete Hilbert
space. -/
theorem existsUnique_isMinNormPreimage [CompleteSpace H] {P : H →L[ℂ] H} {y : H}
    (hy : y ∈ LinearMap.range P.toLinearMap) : ∃! v : H, IsMinNormPreimage P y v := by
  obtain ⟨w, hw⟩ := hy
  change P w = y at hw
  let K := LinearMap.ker P.toLinearMap
  let v : H := Kᗮ.starProjection w
  have hv_mem : v ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ w
  have hsub_mem : w - v ∈ K := by
    have h1 : w - Kᗮ.starProjection w ∈ Kᗮᗮ := Submodule.sub_starProjection_mem_orthogonal w
    rwa [Submodule.orthogonal_orthogonal] at h1
  have hPv : P v = y := by
    have h0 : P (w - v) = 0 := LinearMap.mem_ker.mp hsub_mem
    rw [map_sub, hw, sub_eq_zero] at h0
    exact h0.symm
  exact ⟨v, ⟨hv_mem, hPv⟩, fun v' hv' ↦ hv'.unique ⟨hv_mem, hPv⟩⟩

/-- Canonical minimal-norm preimage of `y` under `P` (characterized by `IsMinNormPreimage P y`). -/
noncomputable def minNormPreimage (P : H →L[ℂ] H) (y : H) : H :=
  Classical.epsilon (IsMinNormPreimage P y)

/-- `minNormPreimage P y` satisfies `IsMinNormPreimage P y` whenever
`y ∈ LinearMap.range P.toLinearMap` on a complete Hilbert space. -/
theorem isMinNormPreimage_minNormPreimage [CompleteSpace H] {P : H →L[ℂ] H} {y : H}
    (hy : y ∈ LinearMap.range P.toLinearMap) : IsMinNormPreimage P y (minNormPreimage P y) :=
  Classical.epsilon_spec (existsUnique_isMinNormPreimage hy).exists

/-- Uniqueness characterization `minNormPreimage P y = v` from `IsMinNormPreimage P y v`. -/
theorem minNormPreimage_eq_of_isMinNormPreimage {P : H →L[ℂ] H} {y v : H}
    (hv : IsMinNormPreimage P y v) : minNormPreimage P y = v :=
  (Classical.epsilon_spec ⟨v, hv⟩).unique hv

end MinNormPreimage

/-! ### 2. Contraction Defect Operators and Range Duality -/

section DefectOperator

variable {H₁ : Type u₁} {H₂ : Type u₂}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The defect operator $D_A = (I - A^* A)^{1/2} \in \mathcal{B}(H_1)$ of `A : H₁ →L[ℂ] H₂`. -/
noncomputable def defectOp (A : H₁ →L[ℂ] H₂) : H₁ →L[ℂ] H₁ :=
  CFC.sqrt (1 - A† ∘L A)

/-- Unfolding lemma for `defectOp`. -/
theorem defectOp_def (A : H₁ →L[ℂ] H₂) : defectOp A = CFC.sqrt (1 - A† ∘L A) := rfl

/-- For a contraction `A : H₁ →L[ℂ] H₂` (`‖A‖ ≤ 1`), `0 ≤ 1 - A† ∘L A`. -/
theorem zero_le_one_sub_adjoint_comp_self {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1) :
    (0 : H₁ →L[ℂ] H₁) ≤ 1 - A† ∘L A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, star_sub, star_one, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq, map_sub, sub_nonneg]
    have hAx : ‖A x‖ ≤ ‖x‖ := (A.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hA)
    exact (sq_le_sq₀ (norm_nonneg (A x)) (norm_nonneg x)).mpr hAx

/-- `defectOp A` is self-adjoint. -/
theorem isSelfAdjoint_defectOp (A : H₁ →L[ℂ] H₂) : IsSelfAdjoint (defectOp A) :=
  (CFC.sqrt_nonneg (1 - A† ∘L A)).isSelfAdjoint

/-- `defectOp A * defectOp A = 1 - A† ∘L A` for every contraction `A` (`‖A‖ ≤ 1`). -/
theorem defectOp_mul_self {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1) :
    defectOp A * defectOp A = 1 - A† ∘L A :=
  CFC.sqrt_mul_sqrt_self (1 - A† ∘L A) (zero_le_one_sub_adjoint_comp_self hA)

/-- `defectOp A ∘L defectOp A = 1 - A† ∘L A` for every contraction `A` (`‖A‖ ≤ 1`). -/
theorem defectOp_comp_self {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1) :
    defectOp A ∘L defectOp A = 1 - A† ∘L A :=
  defectOp_mul_self hA

/-- Norm-squared identity `‖defectOp A z‖ ^ 2 = ‖z‖ ^ 2 - ‖A z‖ ^ 2` for contractions. -/
theorem norm_defectOp_sq {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1) (z : H₁) :
    ‖defectOp A z‖ ^ 2 = ‖z‖ ^ 2 - ‖A z‖ ^ 2 := by
  have h1 : ⟪defectOp A z, defectOp A z⟫_ℂ = ⟪(defectOp A ∘L defectOp A) z, z⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply,
      isSymmetric_apply (isSelfAdjoint_defectOp A) (defectOp A z) z]
  have h2 := congrArg Complex.re h1
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, defectOp_comp_self hA,
    sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    inner_sub_left, ContinuousLinearMap.adjoint_inner_left, Complex.sub_re,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at h2
  exact h2

/-- Kernel identity `LinearMap.ker (defectOp A).toLinearMap =
LinearMap.ker (1 - A† ∘L A).toLinearMap` for contractions. -/
theorem ker_defectOp_eq_ker_one_sub {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1) :
    LinearMap.ker (defectOp A).toLinearMap =
      LinearMap.ker (1 - A† ∘L A : H₁ →L[ℂ] H₁).toLinearMap := by
  ext z
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have h := congrArg (defectOp A) hz
    rw [map_zero, ← ContinuousLinearMap.comp_apply, defectOp_comp_self hA] at h
    exact h
  · have h := congrArg (fun w ↦ ⟪w, z⟫_ℂ) hz
    rw [inner_zero_left, ← defectOp_comp_self hA, ContinuousLinearMap.comp_apply,
      isSymmetric_apply (isSelfAdjoint_defectOp A) (defectOp A z) z] at h
    exact inner_self_eq_zero.mp h

private noncomputable def toLp2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂) :=
  ((WithLp.linearEquiv 2 ℂ (E₁ × E₂)).symm.toLinearMap).mkContinuous (Real.sqrt 2) fun p ↦ by
    have hsq : ‖WithLp.toLp 2 p‖ ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, mul_pow,
        Real.sq_sqrt (by norm_num)]
      have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private noncomputable def ofLp2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℂ] (E₁ × E₂) :=
  ((WithLp.linearEquiv 2 ℂ (E₁ × E₂)).toLinearMap).mkContinuous 1 fun p ↦ by
    rw [one_mul, Prod.norm_def, max_le_iff]
    have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
    refine ⟨?_, ?_⟩
    · have h1 : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by linarith [sq_nonneg ‖p.snd‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
    · have h2 : ‖p.snd‖ ^ 2 ≤ ‖p‖ ^ 2 := by linarith [sq_nonneg ‖p.fst‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

private noncomputable def inlLp2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    E₁ →L[ℂ] WithLp 2 (E₁ × E₂) :=
  toLp2.comp (ContinuousLinearMap.inl ℂ E₁ E₂)

private noncomputable def inrLp2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    E₂ →L[ℂ] WithLp 2 (E₁ × E₂) :=
  toLp2.comp (ContinuousLinearMap.inr ℂ E₁ E₂)

private noncomputable def fstLp2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℂ] E₁ :=
  (ContinuousLinearMap.fst ℂ E₁ E₂).comp ofLp2

private noncomputable def sndLp2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℂ] E₂ :=
  (ContinuousLinearMap.snd ℂ E₁ E₂).comp ofLp2

private lemma inlLp2_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (x : E₁) :
    (inlLp2 x : WithLp 2 (E₁ × E₂)) = WithLp.toLp 2 (x, (0 : E₂)) := by
  simp [inlLp2, toLp2]

private lemma inrLp2_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (y : E₂) :
    (inrLp2 y : WithLp 2 (E₁ × E₂)) = WithLp.toLp 2 ((0 : E₁), y) := by
  simp [inrLp2, toLp2]

private lemma fstLp2_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (p : WithLp 2 (E₁ × E₂)) :
    fstLp2 p = p.fst := by
  simp [fstLp2, ofLp2]

private lemma sndLp2_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (p : WithLp 2 (E₁ × E₂)) :
    sndLp2 p = p.snd := by
  simp [sndLp2, ofLp2]

private noncomputable def blockDefectDiag (A : H₁ →L[ℂ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
  inlLp2.comp ((defectOp A).comp fstLp2) + inrLp2.comp ((defectOp (A†)).comp sndLp2)

private lemma blockDefectDiag_apply (A : H₁ →L[ℂ] H₂) (p : WithLp 2 (H₁ × H₂)) :
    blockDefectDiag A p = WithLp.toLp 2 (defectOp A p.fst, defectOp (A†) p.snd) :=
  WithLp.ofLp_injective (p := 2) (Prod.ext (by simp [blockDefectDiag, inlLp2_apply, inrLp2_apply,
    fstLp2_apply]) (by simp [blockDefectDiag, inlLp2_apply, inrLp2_apply, sndLp2_apply]))

private lemma zero_le_blockDefectDiag (A : H₁ →L[ℂ] H₂) : (0 : _ →L[ℂ] _) ≤ blockDefectDiag A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_, fun p ↦ ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext q : 1
    refine ext_inner_right ℂ fun r ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, blockDefectDiag_apply, blockDefectDiag_apply,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪q.ofLp.1, defectOp A r.ofLp.1⟫_ℂ + ⟪q.ofLp.2, defectOp (A†) r.ofLp.2⟫_ℂ =
      ⟪defectOp A q.ofLp.1, r.ofLp.1⟫_ℂ + ⟪defectOp (A†) q.ofLp.2, r.ofLp.2⟫_ℂ
    rw [isSymmetric_apply (isSelfAdjoint_defectOp A) q.ofLp.1 r.ofLp.1,
      isSymmetric_apply (isSelfAdjoint_defectOp (A†)) q.ofLp.2 r.ofLp.2]
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, blockDefectDiag_apply,
      WithLp.prod_inner_apply, map_add]
    have h1 := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (1 - A† ∘L A))
    have h2 := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (1 - (A†)† ∘L A†))
    exact add_nonneg (h1.2 p.fst) (h2.2 p.snd)

/-- Intertwining identity `A ∘L defectOp A = defectOp (A†) ∘L A` for contractions `‖A‖ ≤ 1`. -/
theorem comp_defectOp {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1) :
    A ∘L defectOp A = defectOp (A†) ∘L A := by
  have hA' : ‖A†‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hD_eq : (1 - (A†)† ∘L A†) = 1 - A ∘L A† := by rw [ContinuousLinearMap.adjoint_adjoint]
  let E := WithLp 2 (H₁ × H₂)
  let Z : E →L[ℂ] E :=
    inlLp2.comp ((1 - A† ∘L A).comp fstLp2) + inrLp2.comp ((1 - A ∘L A†).comp sndLp2)
  let B : E →L[ℂ] E := inrLp2.comp (A.comp fstLp2)
  have hZ_apply : ∀ p : E,
      Z p = WithLp.toLp 2 ((1 - A† ∘L A) p.fst, (1 - A ∘L A†) p.snd) := fun p ↦ by
    apply WithLp.ofLp_injective (p := 2)
    change (inlLp2 ((1 - A† ∘L A) (fstLp2 p)) + inrLp2 ((1 - A ∘L A†) (sndLp2 p))).ofLp =
      ((1 - A† ∘L A) p.fst, (1 - A ∘L A†) p.snd)
    rw [WithLp.ofLp_add, inlLp2_apply, inrLp2_apply]
    exact Prod.ext (add_zero _) (zero_add _)
  have hB_apply : ∀ p : E, B p = WithLp.toLp 2 (0, A p.fst) := fun p ↦ by
    apply WithLp.ofLp_injective (p := 2)
    change (inrLp2 (A (fstLp2 p))).ofLp = (0, A p.fst)
    rw [inrLp2_apply]
    rfl
  have hsqrtZ : CFC.sqrt Z = blockDefectDiag A := by
    refine CFC.sqrt_unique (a := Z) (b := blockDefectDiag A) ?_ (zero_le_blockDefectDiag A)
    ext p : 1
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      blockDefectDiag_apply, blockDefectDiag_apply, hZ_apply]
    refine WithLp.ofLp_injective (p := 2) (Prod.ext ?_ ?_)
    · simp only [WithLp.toLp_fst, ← ContinuousLinearMap.comp_apply, defectOp_comp_self hA]
    · simp only [WithLp.toLp_snd, ← ContinuousLinearMap.comp_apply, defectOp_comp_self hA', hD_eq]
  have hcomm : Commute Z B := by
    rw [commute_iff_eq]
    ext p : 1
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hZ_apply, hB_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, map_zero, sub_apply, one_apply_eq_self, map_sub]
  have hcomm_sqrt : Commute (CFC.sqrt Z) B := by
    rw [CFC.sqrt_eq_cfc]
    exact hcomm.cfc_nnreal NNReal.sqrt
  ext x : 1
  have hpt := congrArg (fun p : E ↦ p.snd)
    (DFunLike.congr_fun hcomm_sqrt (WithLp.toLp 2 (x, (0 : H₂))))
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hsqrtZ, hB_apply,
    blockDefectDiag_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero] at hpt
  rw [blockDefectDiag_apply, WithLp.toLp_fst] at hpt
  exact hpt.symm

/-- Adjoint intertwining identity `defectOp A ∘L A† = A† ∘L defectOp (A†)` for contractions. -/
theorem defectOp_comp_adjoint {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1) :
    defectOp A ∘L A† = A† ∘L defectOp (A†) := by
  have hA' : ‖A†‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using (comp_defectOp hA').symm

private lemma map_mem_topologicalClosure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) (M : Submodule ℂ E)
    (N : Submodule ℂ F) (hMN : ∀ x ∈ M, T x ∈ N) {y : E} (hy : y ∈ M.topologicalClosure) :
    T y ∈ N.topologicalClosure := by
  have hsub : (M : Set E) ⊆ T ⁻¹' (N.topologicalClosure : Set F) := fun x hx ↦
    Submodule.le_topologicalClosure N (hMN x hx)
  exact closure_minimal hsub (N.isClosed_topologicalClosure.preimage T.continuous) hy

/-- Range and minimal-norm preimage duality between `defectOp A` and `defectOp (A†)` for
contractions `‖A‖ ≤ 1`. -/
theorem isMinNormPreimage_defectOp_adjoint_iff {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1)
    (b : H₂) (v : H₁) :
    IsMinNormPreimage (defectOp A) ((A†) b) v ↔
      ∃ u : H₂, IsMinNormPreimage (defectOp (A†)) b u ∧ v = (A†) u ∧
        ‖v‖ ^ 2 + ‖b‖ ^ 2 = ‖u‖ ^ 2 := by
  have hA' : ‖A†‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hD_eq : (1 - (A†)† ∘L A†) = 1 - A ∘L A† := by rw [ContinuousLinearMap.adjoint_adjoint]
  constructor
  · rintro ⟨hv_orth, hv_eq⟩
    let u : H₂ := A v + defectOp (A†) b
    have hu_eq : defectOp (A†) u = b := by
      calc defectOp (A†) (A v + defectOp (A†) b)
          = (defectOp (A†) ∘L A) v + (defectOp (A†) ∘L defectOp (A†)) b := by
              rw [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        _ = (A ∘L defectOp A) v + (1 - A ∘L A†) b := by
              rw [comp_defectOp hA, defectOp_comp_self hA', hD_eq]
        _ = A ((A†) b) + (b - A ((A†) b)) := by simp [hv_eq]
        _ = b := add_sub_cancel _ _
    have hu_orth : u ∈ (LinearMap.ker (defectOp (A†)).toLinearMap)ᗮ := by
      rw [orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp (A†))]
      rw [orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp A)] at hv_orth
      have hu1 : A v ∈ (LinearMap.range (defectOp (A†)).toLinearMap).topologicalClosure := by
        refine map_mem_topologicalClosure A _ _ ?_ hv_orth
        rintro _ ⟨x, rfl⟩
        exact ⟨A x, (DFunLike.congr_fun (comp_defectOp hA) x).symm⟩
      have hu2 : defectOp (A†) b ∈
          (LinearMap.range (defectOp (A†)).toLinearMap).topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨b, rfl⟩
      exact (LinearMap.range (defectOp (A†)).toLinearMap).topologicalClosure.add_mem hu1 hu2
    have hv_Au : v = (A†) u := by
      have hv_A'u : IsMinNormPreimage (defectOp A) ((A†) b) ((A†) u) := by
        refine ⟨?_, ?_⟩
        · rw [orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp A)]
          rw [orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp (A†))] at hu_orth
          refine map_mem_topologicalClosure (A†) _ _ ?_ hu_orth
          rintro _ ⟨y, rfl⟩
          exact ⟨(A†) y, DFunLike.congr_fun (defectOp_comp_adjoint hA) y⟩
        · rw [← ContinuousLinearMap.comp_apply, defectOp_comp_adjoint hA,
            ContinuousLinearMap.comp_apply, hu_eq]
      exact (IsMinNormPreimage.unique ⟨hv_orth, hv_eq⟩ hv_A'u)
    have hnorm : ‖v‖ ^ 2 + ‖b‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [hv_Au, ← hu_eq, norm_defectOp_sq hA' u]
      linarith
    exact ⟨u, ⟨hu_orth, hu_eq⟩, hv_Au, hnorm⟩
  · rintro ⟨u, ⟨hu_orth, hu_eq⟩, rfl, _⟩
    refine ⟨?_, ?_⟩
    · rw [orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp A)]
      rw [orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp (A†))] at hu_orth
      refine map_mem_topologicalClosure (A†) _ _ ?_ hu_orth
      rintro _ ⟨y, rfl⟩
      exact ⟨(A†) y, DFunLike.congr_fun (defectOp_comp_adjoint hA) y⟩
    · rw [← ContinuousLinearMap.comp_apply, defectOp_comp_adjoint hA,
        ContinuousLinearMap.comp_apply, hu_eq]

/-- Exact quadratic identity
`‖A z + b‖ ^ 2 - ‖z‖ ^ 2 = -‖defectOp A z - v‖ ^ 2 + ‖v‖ ^ 2 + ‖b‖ ^ 2`
for a contraction `A` (`‖A‖ ≤ 1`) and `defectOp A v = (A†) b`. -/
theorem norm_affine_sq_sub_norm_sq {A : H₁ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1)
    {b : H₂} {v : H₁} (hv : defectOp A v = (A†) b) (z : H₁) :
    ‖A z + b‖ ^ 2 - ‖z‖ ^ 2 = -‖defectOp A z - v‖ ^ 2 + ‖v‖ ^ 2 + ‖b‖ ^ 2 := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_defectOp A)
  have hinner : ⟪defectOp A z, v⟫_ℂ = ⟪A z, b⟫_ℂ := by
    calc ⟪defectOp A z, v⟫_ℂ = ⟪z, defectOp A v⟫_ℂ := hsym z v
      _ = ⟪z, (A†) b⟫_ℂ := by rw [hv]
      _ = ⟪A z, b⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A z b
  have h1 : ‖A z + b‖ ^ 2 = ‖A z‖ ^ 2 + 2 * (⟪A z, b⟫_ℂ).re + ‖b‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) (A z) b
  have h2 : ‖defectOp A z - v‖ ^ 2 = ‖defectOp A z‖ ^ 2 - 2 * (⟪defectOp A z, v⟫_ℂ).re + ‖v‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) (defectOp A z) v
  have h3 := norm_defectOp_sq hA z
  rw [hinner] at h2
  linarith

end DefectOperator

/-! ### 3. Composition Operators on Segal–Bargmann Spaces -/

namespace SegalBargmann

section BasicCompOp

variable {H₁ : Type u₁} {H₂ : Type u₂}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- `IsBoundedCompSymbol φ` holds when `f ∘ φ` belongs to `SegalBargmann H₁` for every
`f : SegalBargmann H₂`. By the Closed Graph Theorem, this is equivalent to boundedness of the
composition operator $C_\varphi : \mathcal{H}(H_2) \to_L \mathcal{H}(H_1)$. -/
def IsBoundedCompSymbol (φ : H₁ → H₂) : Prop :=
  ∀ f : SegalBargmann H₂, ∃ g : SegalBargmann H₁, ∀ z : H₁, g z = f (φ z)

/-- Unfolding lemma for `IsBoundedCompSymbol`. -/
theorem isBoundedCompSymbol_def (φ : H₁ → H₂) :
    IsBoundedCompSymbol φ ↔
      ∀ f : SegalBargmann H₂, ∃ g : SegalBargmann H₁, ∀ z : H₁, g z = f (φ z) :=
  Iff.rfl

/-- Underlying `ℂ`-linear map of $f \mapsto f \circ \varphi$ when `IsBoundedCompSymbol φ` holds. -/
def compLinearMapOfBounded {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) :
    SegalBargmann H₂ →ₗ[ℂ] SegalBargmann H₁ where
  toFun f := Classical.epsilon (fun g : SegalBargmann H₁ ↦ ∀ z : H₁, g z = f (φ z))
  map_add' f₁ f₂ := by
    have hg₁ := Classical.epsilon_spec (hφ f₁)
    have hg₂ := Classical.epsilon_spec (hφ f₂)
    have hg₁₂ := Classical.epsilon_spec (hφ (f₁ + f₂))
    exact RKHS.ext fun z ↦ by
      rw [hg₁₂ z, RKHS.coe_add, RKHS.coe_add, Pi.add_apply, Pi.add_apply, hg₁ z, hg₂ z]
  map_smul' c f := by
    have hg := Classical.epsilon_spec (hφ f)
    have hcg := Classical.epsilon_spec (hφ (c • f))
    exact RKHS.ext fun z ↦ by
      rw [RingHom.id_apply, hcg z, RKHS.coe_smul, RKHS.coe_smul, Pi.smul_apply, Pi.smul_apply, hg z]

/-- Closedness of the graph of `compLinearMapOfBounded hφ` via continuity of point evaluations. -/
theorem isClosed_graph_compLinearMapOfBounded {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) :
    IsClosed ((compLinearMapOfBounded hφ).graph : Set (SegalBargmann H₂ × SegalBargmann H₁)) := by
  have heq : ((compLinearMapOfBounded hφ).graph : Set (SegalBargmann H₂ × SegalBargmann H₁)) =
      ⋂ z : H₁, {p : SegalBargmann H₂ × SegalBargmann H₁ | p.2 z = p.1 (φ z)} := by
    ext ⟨f, g⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at h
      have hfg : g = compLinearMapOfBounded hφ f := h
      rw [hfg]
      exact Classical.epsilon_spec (hφ f) z
    · rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
      exact RKHS.ext fun z ↦ (h z).trans (Classical.epsilon_spec (hφ f) z).symm
  rw [heq]
  exact isClosed_iInter fun z ↦ isClosed_eq
    ((RKHS.continuous_eval_const z).comp continuous_snd)
    ((RKHS.continuous_eval_const (φ z)).comp continuous_fst)

/-- The bounded composition operator $C_\varphi : \mathcal{H}(H_2) \to_L \mathcal{H}(H_1)$
induced by $\varphi : H_1 \to H_2$ (defined via the Closed Graph Theorem when
`IsBoundedCompSymbol φ` holds, and `0` otherwise). -/
def compOp (φ : H₁ → H₂) : SegalBargmann H₂ →L[ℂ] SegalBargmann H₁ := by
  classical
  exact if hφ : IsBoundedCompSymbol φ then
    ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_compLinearMapOfBounded hφ)
  else 0

/-- Pointwise evaluation identity `(compOp φ f) z = f (φ z)` when `IsBoundedCompSymbol φ`. -/
@[simp, grind =]
theorem compOp_apply {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ)
    (f : SegalBargmann H₂) (z : H₁) :
    compOp φ f z = f (φ z) := by
  classical
  have hdef : compOp φ =
      ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_compLinearMapOfBounded hφ) := by
    simp only [compOp, hφ, ↓reduceDIte]
  rw [hdef, ContinuousLinearMap.coeFn_ofIsClosedGraph]
  exact Classical.epsilon_spec (hφ f) z

/-- Reproducing-kernel adjoint identity `(compOp φ)† (scalarKer w) = scalarKer (φ w)`. -/
@[simp, grind =]
theorem compOp_adjoint_scalarKer {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) (w : H₁) :
    ((compOp φ)†) (RKHS.scalarKer (SegalBargmann H₁) w) =
      RKHS.scalarKer (SegalBargmann H₂) (φ w) := by
  refine eq_of_forall_inner_scalarKer_right fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_scalarKer_scalarKer,
    RKHS.inner_scalarKer_left, compOp_apply hφ, scalarKer_apply_eq]

/-- Normalized reproducing-kernel adjoint formula:
`((compOp φ)†) (normKerFun w) = exp((‖φ w‖ ^ 2 - ‖w‖ ^ 2) / 2) • normKerFun (φ w)`. -/
theorem compOp_adjoint_normKerFun {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) (w : H₁) :
    ((compOp φ)†) (RKHS.normKerFun (SegalBargmann H₁) w) =
      ((Real.exp ((‖φ w‖ ^ 2 - ‖w‖ ^ 2) / 2) : ℝ) : ℂ) •
        RKHS.normKerFun (SegalBargmann H₂) (φ w) := by
  rw [normKerFun_eq_smul_scalarKer w, normKerFun_eq_smul_scalarKer (φ w), map_smul,
    compOp_adjoint_scalarKer hφ, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring_nf

/-- Norm of `((compOp φ)†) (normKerFun w)`:
`‖((compOp φ)†) (normKerFun w)‖ = Real.exp ((‖φ w‖ ^ 2 - ‖w‖ ^ 2) / 2)`. -/
@[simp, grind =]
theorem norm_compOp_adjoint_normKerFun {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) (w : H₁) :
    ‖((compOp φ)†) (RKHS.normKerFun (SegalBargmann H₁) w)‖ =
      Real.exp ((‖φ w‖ ^ 2 - ‖w‖ ^ 2) / 2) := by
  rw [compOp_adjoint_normKerFun hφ, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), norm_normKerFun_eq_one, mul_one]

/-- Operator-norm lower bound `Real.exp ((‖φ w‖ ^ 2 - ‖w‖ ^ 2) / 2) ≤ ‖compOp φ‖` for every
`w : H₁`. -/
theorem exp_half_norm_sub_le_norm_compOp {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) (w : H₁) :
    Real.exp ((‖φ w‖ ^ 2 - ‖w‖ ^ 2) / 2) ≤ ‖compOp φ‖ := by
  calc Real.exp ((‖φ w‖ ^ 2 - ‖w‖ ^ 2) / 2)
      = ‖((compOp φ)†) (RKHS.normKerFun (SegalBargmann H₁) w)‖ :=
        (norm_compOp_adjoint_normKerFun hφ w).symm
    _ ≤ ‖(compOp φ)†‖ * ‖RKHS.normKerFun (SegalBargmann H₁) w‖ :=
        ((compOp φ)†).le_opNorm _
    _ = ‖compOp φ‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map, norm_normKerFun_eq_one, mul_one]

end BasicCompOp

/-! ### 4. Trieu Le's Boundedness and Exact Norm Characterization -/

section TrieuLeBounded

variable {H₁ : Type u₁} {H₂ : Type u₂}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma quad_nonneg_imp_sq_le {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) : b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, zero_sub] at h
    have hb0 : b = 0 := by
      by_contra hb
      have h1 := h ((c + 1) / (2 * b))
      have h2 : 2 * b * ((c + 1) / (2 * b)) = c + 1 := by field_simp [hb]
      linarith
    rw [hb0]; norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := h (b / a)
    have h2 : a * (b / a) ^ 2 - 2 * b * (b / a) + c = c - b ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    rw [h2, sub_nonneg, div_le_iff₀ ha_pos] at h1
    linarith

private theorem isBoundedCompSymbol_imp_affine {φ : H₁ → H₂} (hφ : IsBoundedCompSymbol φ) :
    ∃ (A : H₁ →L[ℂ] H₂) (b : H₂) (v : H₁),
      ‖A‖ ≤ 1 ∧ IsMinNormPreimage (defectOp A) ((A†) b) v ∧
      (∀ z : H₁, φ z = A z + b) ∧
      Real.exp ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2) ≤ ‖compOp φ‖ := by
  let M : ℝ := ‖compOp φ‖
  have h0_le : Real.exp ((‖φ 0‖ ^ 2 - ‖(0 : H₁)‖ ^ 2) / 2) ≤ M :=
    exp_half_norm_sub_le_norm_compOp hφ 0
  have hM_ge_one : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ Real.exp (‖φ 0‖ ^ 2 / 2) := Real.one_le_exp (by positivity)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      at h0_le
    exact h1.trans h0_le
  have hgrowth : ∀ z : H₁, ‖φ z‖ ^ 2 ≤ ‖z‖ ^ 2 + 2 * Real.log M := fun z ↦ by
    have hle := exp_half_norm_sub_le_norm_compOp hφ z
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    linarith
  let b : H₂ := φ 0
  let ψ : H₁ → H₂ := fun z ↦ φ z - b
  have hψ_deriv : ∀ (w : H₂) (z : H₁),
      ⟪w, ψ z⟫_ℂ = fderiv ℂ (fun x : H₁ ↦ ⟪w, ψ x⟫_ℂ) 0 z := by
    intro w z
    let g_w : SegalBargmann H₁ :=
      compOp φ (linearCoord w) - ⟪w, b⟫_ℂ • RKHS.scalarKer (SegalBargmann H₁) 0
    have hgw_apply : ∀ x : H₁, g_w x = ⟪w, ψ x⟫_ℂ := fun x ↦ by
      dsimp [g_w, ψ, b]
      rw [RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply, compOp_apply hφ,
        linearCoord_apply, scalarKer_zero_apply, smul_eq_mul, mul_one, inner_sub_right]
    have hgw_diff : Differentiable ℂ (fun x : H₁ ↦ ⟪w, ψ x⟫_ℂ) := by
      rw [show (fun x : H₁ ↦ ⟪w, ψ x⟫_ℂ) = (g_w : H₁ → ℂ) from funext fun x ↦ (hgw_apply x).symm]
      exact g_w.differentiable
    have hgw_zero : ⟪w, ψ 0⟫_ℂ = 0 := by simp [ψ, b]
    let L : ℂ →L[ℂ] H₁ := (ContinuousLinearMap.id ℂ ℂ).smulRight z
    let h_line : ℂ → ℂ := fun lam ↦ ⟪w, ψ (lam • z)⟫_ℂ
    have hh_diff : Differentiable ℂ h_line := hgw_diff.comp L.differentiable
    have hh_deriv0 : HasDerivAt h_line (fderiv ℂ (fun x : H₁ ↦ ⟪w, ψ x⟫_ℂ) 0 z) 0 := by
      have hc := (hgw_diff (L 0)).hasFDerivAt.comp (0 : ℂ) L.hasFDerivAt
      have hd := hc.hasDerivAt
      have hL0 : L 0 = 0 := map_zero L
      have hL1 : L 1 = z := by simp [L]
      rw [hL0, ContinuousLinearMap.comp_apply, hL1] at hd
      exact hd
    let q : ℂ → ℂ := dslope h_line 0
    have hq_diff : Differentiable ℂ q :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        hh_diff.differentiableOn)
    let C : ℝ := ‖w‖ * (Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖) +
      sSup (norm ∘ q '' Metric.closedBall (0 : ℂ) 1)
    have hq_bdd : Bornology.IsBounded (Set.range q) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨C, ?_⟩
      rintro _ ⟨lam, rfl⟩
      have hs_nonneg : 0 ≤ sSup (norm ∘ q '' Metric.closedBall (0 : ℂ) 1) := by
        apply Real.sSup_nonneg
        rintro _ ⟨x, _, rfl⟩
        exact norm_nonneg _
      by_cases hlam1 : 1 ≤ ‖lam‖
      · have hlam0 : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlam1; norm_num at hlam1
        have hqlam : q lam = h_line lam / lam := by
          simp [q, dslope_of_ne _ hlam0, slope_def_field, h_line, hgw_zero]
        rw [hqlam, norm_div]
        have hlog_nonneg : 0 ≤ 2 * Real.log M :=
          mul_nonneg (by norm_num) (Real.log_nonneg hM_ge_one)
        have hψ_norm : ‖ψ (lam • z)‖ ≤ ‖lam‖ * (Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖) := by
          have h1 : ‖ψ (lam • z)‖ ≤ ‖φ (lam • z)‖ + ‖b‖ := norm_sub_le _ _
          have h2 : ‖φ (lam • z)‖ ^ 2 ≤ (‖lam‖ * Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M)) ^ 2 := by
            have hgr := hgrowth (lam • z)
            rw [norm_smul, mul_pow] at hgr
            rw [mul_pow, Real.sq_sqrt (by linarith [sq_nonneg ‖z‖])]
            have hlam_sq : 1 ≤ ‖lam‖ ^ 2 := one_le_pow₀ hlam1
            nlinarith
          have h3 : ‖φ (lam • z)‖ ≤ ‖lam‖ * Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M) :=
            (sq_le_sq₀ (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp h2
          nlinarith [norm_nonneg b]
        have hh_norm : ‖h_line lam‖ ≤
            ‖w‖ * (‖lam‖ * (Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖)) :=
          (norm_inner_le_norm w _).trans (mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg w))
        have hdiv : ‖h_line lam‖ / ‖lam‖ ≤ ‖w‖ * (Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖) := by
          rw [div_le_iff₀ (norm_pos_iff.mpr hlam0)]
          calc ‖h_line lam‖ ≤
              ‖w‖ * (‖lam‖ * (Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖)) := hh_norm
            _ = ‖w‖ * (Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖) * ‖lam‖ := by ring
        dsimp [C]; linarith
      · push Not at hlam1
        have hmem : lam ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hlam1.le]
        have hbdd_im : BddAbove (norm ∘ q '' Metric.closedBall (0 : ℂ) 1) :=
          ((isCompact_closedBall (0 : ℂ) 1).image
            (continuous_norm.comp hq_diff.continuous)).bddAbove
        have hle_sup : ‖q lam‖ ≤ sSup (norm ∘ q '' Metric.closedBall (0 : ℂ) 1) :=
          le_csSup hbdd_im ⟨lam, hmem, rfl⟩
        have hc1 : 0 ≤ ‖w‖ * (Real.sqrt (‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖) := by positivity
        dsimp [C]; linarith
    have hq_const := Complex.liouville_theorem_aux hq_diff hq_bdd 1 0
    have hq1 : q 1 = h_line 1 := by
      simp [q, dslope_of_ne _ one_ne_zero, slope_def_field, h_line, hgw_zero]
    have hq0 : q 0 = fderiv ℂ (fun x : H₁ ↦ ⟪w, ψ x⟫_ℂ) 0 z := by
      dsimp [q]
      rw [dslope_same, hh_deriv0.deriv]
    rw [hq1, hq0] at hq_const
    simpa [h_line] using hq_const
  let ψ_lin : H₁ →ₗ[ℂ] H₂ :=
    { toFun := ψ
      map_add' := fun z₁ z₂ ↦ ext_inner_left ℂ fun w ↦ by
        rw [hψ_deriv w (z₁ + z₂), map_add, inner_add_right, hψ_deriv w z₁, hψ_deriv w z₂]
      map_smul' := fun c z ↦ ext_inner_left ℂ fun w ↦ by
        rw [RingHom.id_apply, hψ_deriv w (c • z), map_smul, inner_smul_right, hψ_deriv w z,
          smul_eq_mul] }
  have hψ_bdd : ∀ z : H₁, ‖ψ_lin z‖ ≤ 1 * ‖z‖ := fun z ↦ by
    rw [one_mul]
    by_cases hz : z = 0
    · subst hz; simp [ψ_lin, ψ, b]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hlog_nonneg : 0 ≤ 2 * Real.log M :=
        mul_nonneg (by norm_num) (Real.log_nonneg hM_ge_one)
      have htend1 : Tendsto (fun t : ℝ ↦ Real.sqrt (‖z‖ ^ 2 + (2 * Real.log M) / t ^ 2))
          atTop (𝓝 (Real.sqrt (‖z‖ ^ 2 + 0))) := by
        refine (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add ?_)
        exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      rw [add_zero, Real.sqrt_sq hz_pos.le] at htend1
      have htend2 : Tendsto (fun t : ℝ ↦ Real.sqrt (‖z‖ ^ 2 + (2 * Real.log M) / t ^ 2) + ‖b‖ / t)
          atTop (𝓝 (‖z‖ + 0)) := htend1.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at htend2
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend2 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hmul_le : t * ‖ψ_lin z‖ ≤ Real.sqrt (t ^ 2 * ‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖ := by
        have h1 : t * ‖ψ_lin z‖ = ‖ψ ((t : ℂ) • z)‖ := by
          have hmap : ψ_lin ((t : ℂ) • z) = (t : ℂ) • ψ_lin z := ψ_lin.map_smul (t : ℂ) z
          rw [show ψ ((t : ℂ) • z) = ψ_lin ((t : ℂ) • z) from rfl, hmap, norm_smul,
            Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        rw [h1]
        have h2 : ‖ψ ((t : ℂ) • z)‖ ≤ ‖φ ((t : ℂ) • z)‖ + ‖b‖ := norm_sub_le _ _
        have h3 : ‖φ ((t : ℂ) • z)‖ ≤ Real.sqrt (t ^ 2 * ‖z‖ ^ 2 + 2 * Real.log M) := by
          refine Real.le_sqrt_of_sq_le ?_
          have hgr := hgrowth ((t : ℂ) • z)
          rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow] at hgr
        linarith
      have hdiv : ‖ψ_lin z‖ ≤ (Real.sqrt (t ^ 2 * ‖z‖ ^ 2 + 2 * Real.log M) + ‖b‖) / t :=
        (le_div_iff₀' ht_pos).mpr hmul_le
      have hsqrt_eq : Real.sqrt (t ^ 2 * ‖z‖ ^ 2 + 2 * Real.log M) / t =
          Real.sqrt (‖z‖ ^ 2 + (2 * Real.log M) / t ^ 2) := by
        rw [div_eq_iff ht_pos.ne', ← Real.sqrt_sq ht_pos.le, ← Real.sqrt_mul (by positivity)]
        congr 1
        rw [Real.sq_sqrt (sq_nonneg t)]
        field_simp [ht_pos.ne']
      rwa [add_div, hsqrt_eq] at hdiv
  let A : H₁ →L[ℂ] H₂ := ψ_lin.mkContinuous 1 hψ_bdd
  have hA_norm : ‖A‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one hψ_bdd
  have hφ_eq : ∀ z : H₁, φ z = A z + b := fun z ↦ by
    change φ z = φ z - b + b
    exact (sub_add_cancel (φ z) b).symm
  have hb_le : ‖b‖ ^ 2 ≤ 2 * Real.log M := by
    have h0 := hgrowth 0
    simpa [b] using h0
  have hquad_bound : ∀ z : H₁,
      ‖⟪z, (A†) b⟫_ℂ‖ ^ 2 ≤ (2 * Real.log M - ‖b‖ ^ 2) * ‖defectOp A z‖ ^ 2 := fun z ↦ by
    let α : ℂ := ⟪(A†) b, z⟫_ℂ
    have hα_norm : ‖α‖ = ‖⟪z, (A†) b⟫_ℂ‖ := by
      dsimp [α]
      rw [← inner_conj_symm, Complex.norm_conj]
    obtain ⟨θ, hθ_norm, hθα⟩ : ∃ θ : ℂ, ‖θ‖ = 1 ∧ (θ * α).re = ‖α‖ := by
      by_cases hα : α = 0
      · exact ⟨1, norm_one, by simp [hα]⟩
      · refine ⟨((‖α‖ : ℝ) : ℂ) / α, ?_, ?_⟩
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg α),
            div_self (norm_ne_zero_iff.mpr hα)]
        · rw [div_mul_cancel₀ _ hα, Complex.ofReal_re]
    rw [← hα_norm, mul_comm]
    refine quad_nonneg_imp_sq_le (sq_nonneg ‖defectOp A z‖) fun t ↦ ?_
    have hgr := hgrowth (((t : ℂ) * θ) • z)
    have h1 : ‖((t : ℂ) * θ) • z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hθ_norm, mul_one, mul_pow,
        sq_abs]
    have h2 : ‖A (((t : ℂ) * θ) • z)‖ ^ 2 = t ^ 2 * ‖A z‖ ^ 2 := by
      rw [map_smul, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hθ_norm, mul_one,
        mul_pow, sq_abs]
    have h3 : (⟪A (((t : ℂ) * θ) • z), b⟫_ℂ).re = t * ‖α‖ := by
      have hconj_ab : ⟪A z, b⟫_ℂ = starRingEnd ℂ α := by
        dsimp [α]
        rw [ContinuousLinearMap.adjoint_inner_left, inner_conj_symm]
      rw [map_smul, inner_smul_left, hconj_ab, ← map_mul, Complex.conj_re, mul_assoc,
        Complex.re_ofReal_mul, hθα]
    have hdef := norm_defectOp_sq hA_norm z
    have hdef_t : t ^ 2 * ‖defectOp A z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 - t ^ 2 * ‖A z‖ ^ 2 := by
      rw [hdef]; ring
    dsimp [α] at h3 ⊢
    rw [hφ_eq, norm_add_sq (𝕜 := ℂ), h1, h2, RCLike.re_to_complex, h3] at hgr
    linarith
  let R : ℝ := Real.sqrt (2 * Real.log M - ‖b‖ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 2 * Real.log M - ‖b‖ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hb_le)
  have hAb_orth : (A†) b ∈ (LinearMap.ker (defectOp A).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hDz : defectOp A z = 0 := hz
    have hqb := hquad_bound z
    rw [hDz, norm_zero] at hqb
    norm_num at hqb
    exact hqb
  have hmin_add : ∀ y₁ y₂ : LinearMap.range (defectOp A).toLinearMap,
      minNormPreimage (defectOp A) (y₁.1 + y₂.1) =
        minNormPreimage (defectOp A) y₁.1 + minNormPreimage (defectOp A) y₂.1 := fun y₁ y₂ ↦ by
    have h1 := isMinNormPreimage_minNormPreimage y₁.2
    have h2 := isMinNormPreimage_minNormPreimage y₂.2
    exact minNormPreimage_eq_of_isMinNormPreimage
      ⟨(LinearMap.ker (defectOp A).toLinearMap)ᗮ.add_mem h1.1 h2.1, by rw [map_add, h1.2, h2.2]⟩
  have hmin_smul : ∀ (c : ℂ) (y : LinearMap.range (defectOp A).toLinearMap),
      minNormPreimage (defectOp A) (c • y.1) = c • minNormPreimage (defectOp A) y.1 := fun c y ↦ by
    have h1 := isMinNormPreimage_minNormPreimage y.2
    exact minNormPreimage_eq_of_isMinNormPreimage
      ⟨(LinearMap.ker (defectOp A).toLinearMap)ᗮ.smul_mem c h1.1, by rw [map_smul, h1.2]⟩
  let ℓ₀ : LinearMap.range (defectOp A).toLinearMap →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ ⟪(A†) b, minNormPreimage (defectOp A) y.1⟫_ℂ
      map_add' := fun y₁ y₂ ↦ by
        change ⟪(A†) b, minNormPreimage (defectOp A) (y₁.1 + y₂.1)⟫_ℂ = _
        rw [hmin_add, inner_add_right]
      map_smul' := fun c y ↦ by
        change ⟪(A†) b, minNormPreimage (defectOp A) (c • y.1)⟫_ℂ = _
        rw [hmin_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hℓ₀_bdd : ∀ y : LinearMap.range (defectOp A).toLinearMap, ‖ℓ₀ y‖ ≤ R * ‖y‖ := fun y ↦ by
    have hy_eq := (isMinNormPreimage_minNormPreimage y.2).2
    have h1 : ‖ℓ₀ y‖ ^ 2 ≤ (R * ‖y‖) ^ 2 := by
      dsimp [ℓ₀]
      rw [← inner_conj_symm, Complex.norm_conj, mul_pow, hR_sq]
      have hqb := hquad_bound (minNormPreimage (defectOp A) y.1)
      rwa [hy_eq] at hqb
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1
  let ℓ₀C : LinearMap.range (defectOp A).toLinearMap →L[ℂ] ℂ := ℓ₀.mkContinuous R hℓ₀_bdd
  have hℓ₀C_norm : ‖ℓ₀C‖ ≤ R := LinearMap.mkContinuous_norm_le _ hR_nonneg hℓ₀_bdd
  let K : Submodule ℂ H₁ := (LinearMap.ker (defectOp A).toLinearMap)ᗮ
  have hK_eq : K = (LinearMap.range (defectOp A).toLinearMap).topologicalClosure :=
    orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp A)
  let incl : LinearMap.range (defectOp A).toLinearMap →L[ℂ] K :=
    (Submodule.inclusion (hK_eq ▸ Submodule.le_topologicalClosure _)).mkContinuous 1
      fun y ↦ by simp
  have h_dense : DenseRange incl := by
    rw [denseRange_iff_closure_range]
    ext ⟨x, hx⟩
    rw [hK_eq] at hx
    change x ∈ (↑(LinearMap.range (defectOp A).toLinearMap).topologicalClosure : Set H₁) at hx
    rw [Submodule.topologicalClosure_coe] at hx
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [_root_.mem_closure_iff]
    intro U hU hmemU
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hU
    rw [← hV_eq, mem_ofPred_eq] at hmemU
    obtain ⟨z, hzV, hz_range⟩ := _root_.mem_closure_iff.mp hx V hV_open hmemU
    refine ⟨⟨z, hK_eq ▸ Submodule.le_topologicalClosure _ hz_range⟩, ?_,
      ⟨⟨z, hz_range⟩, rfl⟩⟩
    rw [← hV_eq]
    exact hzV
  have h_uni : IsUniformInducing incl :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  let ℓ : K →L[ℂ] ℂ := ℓ₀C.extend incl
  have hℓ_norm : ‖ℓ‖ ≤ R := by
    refine ContinuousLinearMap.opNorm_le_bound _ hR_nonneg fun x ↦ ?_
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (h_dense x)
    choose w hw using fun n ↦ hu_mem n
    have hu : Tendsto (fun n ↦ incl (w n)) atTop (𝓝 x) := by
      simpa only [hw] using hu_tend
    have hlim1 : Tendsto (fun n ↦ ‖ℓ (incl (w n))‖) atTop (𝓝 ‖ℓ x‖) :=
      (continuous_norm.comp ℓ.continuous).tendsto x |>.comp hu
    have hlim2 : Tendsto (fun n ↦ R * ‖incl (w n)‖) atTop (𝓝 (R * ‖x‖)) :=
      (tendsto_const_nhds.mul (continuous_norm.tendsto x)).comp hu
    refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [ContinuousLinearMap.extend_eq ℓ₀C h_dense h_uni]
    exact (ℓ₀C.le_opNorm (w n)).trans (mul_le_mul_of_nonneg_right hℓ₀C_norm (norm_nonneg _))
  let v₀ : K := (InnerProductSpace.toDual ℂ K).symm ℓ
  let v : H₁ := (v₀ : H₁)
  have hv_mem : v ∈ K := v₀.2
  have hv_eq : defectOp A v = (A†) b := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_defectOp A)
    refine ext_inner_right ℂ fun z ↦ ?_
    have hz_ker : z - minNormPreimage (defectOp A) (defectOp A z) ∈
        LinearMap.ker (defectOp A).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
      change (defectOp A) z -
        (defectOp A) (minNormPreimage (defectOp A) ((defectOp A) z)) = 0
      have hrange_z : defectOp A z ∈ LinearMap.range (defectOp A).toLinearMap := ⟨z, rfl⟩
      rw [(isMinNormPreimage_minNormPreimage hrange_z).2, sub_self]
    have horth_mem : (A†) b ∈ (LinearMap.ker (defectOp A).toLinearMap)ᗮ := hAb_orth
    rw [Submodule.mem_orthogonal] at horth_mem
    have hz_orth : ⟪(A†) b, z - minNormPreimage (defectOp A) (defectOp A z)⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (horth_mem _ hz_ker)
    have hAb_z : ⟪(A†) b, z⟫_ℂ = ⟪(A†) b, minNormPreimage (defectOp A) (defectOp A z)⟫_ℂ := by
      have hsub := inner_sub_right (𝕜 := ℂ) ((A†) b) z
        (minNormPreimage (defectOp A) (defectOp A z))
      rw [hz_orth] at hsub
      exact sub_eq_zero.mp hsub.symm
    let y : LinearMap.range (defectOp A).toLinearMap := ⟨defectOp A z, ⟨z, rfl⟩⟩
    calc ⟪defectOp A v, z⟫_ℂ = ⟪v, defectOp A z⟫_ℂ := hsym v z
      _ = ⟪v₀, incl y⟫_ℂ := rfl
      _ = ℓ (incl y) := InnerProductSpace.toDual_symm_apply
      _ = ℓ₀C y := ContinuousLinearMap.extend_eq ℓ₀C h_dense h_uni y
      _ = ⟪(A†) b, minNormPreimage (defectOp A) (defectOp A z)⟫_ℂ := rfl
      _ = ⟪(A†) b, z⟫_ℂ := hAb_z.symm
  have hv_norm_sq : ‖v‖ ^ 2 ≤ 2 * Real.log M - ‖b‖ ^ 2 := by
    have hv0_norm : ‖v‖ = ‖v₀‖ := rfl
    rw [hv0_norm, LinearIsometryEquiv.norm_map, ← hR_sq]
    exact (sq_le_sq₀ (norm_nonneg ℓ) hR_nonneg).mpr hℓ_norm
  have hexp_le : Real.exp ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2) ≤ M := by
    have hle : (‖v‖ ^ 2 + ‖b‖ ^ 2) / 2 ≤ Real.log M := by linarith
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (lt_of_lt_of_le zero_lt_one hM_ge_one))
  exact ⟨A, b, v, hA_norm, ⟨hv_mem, hv_eq⟩, hφ_eq, hexp_le⟩

private theorem isBoundedCompSymbol_of_affine_and_norm_le {φ : H₁ → H₂} {A : H₁ →L[ℂ] H₂}
    {b : H₂} {v : H₁} (hφ_eq : ∀ z : H₁, φ z = A z + b) (hA : ‖A‖ ≤ 1)
    (hv : IsMinNormPreimage (defectOp A) ((A†) b) v) :
    IsBoundedCompSymbol φ ∧ ‖compOp φ‖ ≤ Real.exp ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2) := by
  obtain ⟨u, ⟨_, hu_eq⟩, _, hnorm_u⟩ :=
    (isMinNormPreimage_defectOp_adjoint_iff hA b v).mp hv
  have hA' : ‖A†‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  let E := WithLp 2 (H₂ × H₁)
  let T₀ : H₂ →L[ℂ] E :=
    inlLp2.comp (defectOp (A†)) + inrLp2.comp (A†)
  have hT₀_apply : ∀ y : H₂, T₀ y = WithLp.toLp 2 (defectOp (A†) y, (A†) y) := fun y ↦ by
    apply WithLp.ofLp_injective (p := 2)
    change (inlLp2 (defectOp (A†) y) + inrLp2 ((A†) y)).ofLp = (defectOp (A†) y, (A†) y)
    rw [WithLp.ofLp_add, inlLp2_apply, inrLp2_apply]
    exact Prod.ext (add_zero _) (zero_add _)
  have hT₀_norm : ‖T₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    have hsq : ‖T₀ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hT₀_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        norm_defectOp_sq hA' y]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hT₀_adj : ∀ p : E, (T₀†) p = defectOp (A†) p.fst + A p.snd := fun p ↦ by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_defectOp (A†))
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hT₀_apply, WithLp.prod_inner_apply]
    have hsym' : ⟪p.ofLp.1, defectOp (A†) y⟫_ℂ = ⟪defectOp (A†) p.ofLp.1, y⟫_ℂ :=
      (hsym p.ofLp.1 y).symm
    change ⟪p.ofLp.1, defectOp (A†) y⟫_ℂ + ⟪p.ofLp.2, (A†) y⟫_ℂ =
      ⟪defectOp (A†) p.ofLp.1 + A p.ofLp.2, y⟫_ℂ
    rw [hsym', ContinuousLinearMap.adjoint_inner_right, inner_add_left]
  let π₁ : E →L[ℂ] H₁ := sndLp2
  have hπ₁_norm : ‖π₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul, sndLp2_apply]
    have hsq : ‖p.snd‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.fst‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hπ₁_adj : ∀ z : H₁, (π₁†) z = WithLp.toLp 2 (0, z) := fun z ↦ by
    refine ext_inner_right ℂ fun p ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply]
    simp [π₁]
    rfl
  let S₁ : ConjHilbert E →L[ℂ] ConjHilbert H₁ := conjCLM π₁
  have hS₁ : ‖S₁‖ ≤ 1 := by
    rw [norm_conjCLM]; exact hπ₁_norm
  let S₂ : ConjHilbert H₂ →L[ℂ] ConjHilbert E := conjCLM T₀
  have hS₂ : ‖S₂‖ ≤ 1 := by
    rw [norm_conjCLM]; exact hT₀_norm
  let w_u : ConjHilbert E := toConj (WithLp.toLp 2 (-u, (0 : H₁)))
  let U_weyl : SymFock (ConjHilbert E) →L[ℂ] SymFock (ConjHilbert E) := weylOp w_u
  have hU_norm : ‖U_weyl‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ ↦ ?_
    rw [one_mul]
    exact (weylOp w_u).norm_map Ψ |>.le
  let c_u : ℂ := ((Real.exp (‖u‖ ^ 2 / 2) : ℝ) : ℂ)
  let C_cand : SegalBargmann H₂ →L[ℂ] SegalBargmann H₁ :=
    c_u • ((toSymFockLIE (H := H₁)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((secondQuantContraction₂ S₁ hS₁).comp
        (U_weyl.comp
          ((secondQuantContraction₂ S₂ hS₂).comp
            (toSymFockLIE (H := H₂)).toContinuousLinearEquiv.toContinuousLinearMap))))
  have hC_apply : ∀ (f : SegalBargmann H₂) (z : H₁), C_cand f z = f (φ z) := by
    intro f z
    let p_z : E := WithLp.toLp 2 (0, z)
    let p_u : E := WithLp.toLp 2 (u, 0)
    have hstep1 : ((secondQuantContraction₂ S₁ hS₁)†) (expVec (toConj z)) =
        expVec (toConj p_z) := by
      refine eq_of_forall_inner_expVec_right fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, secondQuantContraction₂_expVec,
        inner_expVec, inner_expVec]
      congr 1
      dsimp [S₁]
      rw [← toConj.apply_symm_apply v, conjCLM_toConj, inner_toConj, inner_toConj,
        ← ContinuousLinearMap.adjoint_inner_right, hπ₁_adj]
    have hU_adj : U_weyl† =
        (weylOp (toConj p_u)).toContinuousLinearEquiv.toContinuousLinearMap := by
      dsimp [U_weyl, w_u, p_u]
      rw [weylOp_adjoint]
      congr 1
      have harg :
          -toConj (WithLp.toLp 2 (-u, (0 : H₁))) = toConj (WithLp.toLp 2 (u, (0 : H₁))) := by
        apply_fun toConj.symm using toConj.symm.injective
        simp only [map_neg]
        exact WithLp.ofLp_injective (p := 2) (Prod.ext (by simp) (by simp))
      rw [harg]
    have hstep2 : ((secondQuantContraction₂ S₂ hS₂)†) (expVec (toConj (p_z + p_u))) =
        expVec (toConj (φ z)) := by
      refine eq_of_forall_inner_expVec_right fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, secondQuantContraction₂_expVec,
        inner_expVec, inner_expVec]
      congr 1
      dsimp [S₂]
      rw [← toConj.apply_symm_apply v, conjCLM_toConj, inner_toConj, inner_toConj,
        ← ContinuousLinearMap.adjoint_inner_right, hT₀_adj]
      have hfst : (p_z + p_u).fst = u := by
        change (0 : H₂) + u = u
        exact zero_add u
      have hsnd : (p_z + p_u).snd = z := by
        change z + (0 : H₁) = z
        exact add_zero z
      rw [hfst, hsnd, hu_eq, hφ_eq, add_comm]
    have hscalar : c_u * starRingEnd ℂ (weylScalar (toConj p_u) (toConj p_z)) = 1 := by
      rw [weylScalar_def]
      dsimp [c_u, p_u, p_z]
      have hnorm_pu : ‖WithLp.toLp 2 (u, (0 : H₁))‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      rw [norm_toConj, hnorm_pu]
      have hinner0 : ⟪WithLp.toLp 2 (0, z), WithLp.toLp 2 (u, 0)⟫_ℂ = 0 := by
        rw [WithLp.prod_inner_apply]
        simp
      rw [hinner0, sub_zero, ← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add, map_neg,
        map_div₀, Complex.conj_ofReal, map_ofNat]
      convert Complex.exp_zero using 2
      push_cast
      ring
    rw [apply_eq_inner_expVec]
    dsimp [C_cand]
    rw [smul_apply, map_smul, inner_smul_right]
    change c_u * ⟪expVec (toConj z),
      toSymFockLIE (toSymFockLIE.symm
        ((secondQuantContraction₂ S₁ hS₁) (U_weyl ((secondQuantContraction₂ S₂ hS₂)
          (toSymFockLIE f)))))⟫_ℂ = f (φ z)
    rw [LinearIsometryEquiv.apply_symm_apply, ← ContinuousLinearMap.adjoint_inner_left, hstep1,
      ← ContinuousLinearMap.adjoint_inner_left,
      show (U_weyl†) (expVec (toConj p_z)) = (weylOp (toConj p_u)) (expVec (toConj p_z)) by
        rw [hU_adj]; rfl,
      weylOp_expVec, inner_smul_left,
      ← ContinuousLinearMap.adjoint_inner_left,
      show toConj p_z + toConj p_u = toConj (p_z + p_u) from rfl, hstep2,
      ← apply_eq_inner_expVec, ← mul_assoc]
    rw [weylScalar_def] at hscalar
    rw [hscalar, one_mul]
  have hφ_bdd : IsBoundedCompSymbol φ := fun f ↦ ⟨C_cand f, hC_apply f⟩
  have hcomp_eq : compOp φ = C_cand :=
    ContinuousLinearMap.ext fun f ↦ RKHS.ext fun z ↦
      (compOp_apply hφ_bdd f z).trans (hC_apply f z).symm
  have hnorm_le : ‖compOp φ‖ ≤ Real.exp ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2) := by
    rw [hcomp_eq, hnorm_u]
    dsimp [C_cand, c_u]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hprod_le :
        ‖(toSymFockLIE (H := H₁)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((secondQuantContraction₂ S₁ hS₁).comp
            (U_weyl.comp
              ((secondQuantContraction₂ S₂ hS₂).comp
                (toSymFockLIE (H := H₂)).toContinuousLinearEquiv.toContinuousLinearMap)))‖ ≤ 1 := by
      have h1 :
          ‖(toSymFockLIE (H := H₁)).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        (toSymFockLIE (H := H₁)).symm.toLinearIsometry.norm_toContinuousLinearMap_le
      have h2 :
          ‖(toSymFockLIE (H := H₂)).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        (toSymFockLIE (H := H₂)).toLinearIsometry.norm_toContinuousLinearMap_le
      calc _ ≤ ‖(toSymFockLIE (H := H₁)).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ *
              ‖(secondQuantContraction₂ S₁ hS₁).comp (U_weyl.comp
                ((secondQuantContraction₂ S₂ hS₂).comp
                  (toSymFockLIE (H := H₂)).toContinuousLinearEquiv.toContinuousLinearMap))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖secondQuantContraction₂ S₁ hS₁‖ *
              ‖U_weyl.comp ((secondQuantContraction₂ S₂ hS₂).comp
                (toSymFockLIE (H := H₂)).toContinuousLinearEquiv.toContinuousLinearMap)‖) :=
            mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * (‖U_weyl‖ * ‖(secondQuantContraction₂ S₂ hS₂).comp
              (toSymFockLIE (H := H₂)).toContinuousLinearEquiv.toContinuousLinearMap‖)) := by
            gcongr
            · exact norm_secondQuantContraction₂_le S₁ hS₁
            · exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (1 * (1 * (‖secondQuantContraction₂ S₂ hS₂‖ *
              ‖(toSymFockLIE (H := H₂)).toContinuousLinearEquiv.toContinuousLinearMap‖))) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (1 * (1 * (1 * 1))) := by
            gcongr
            exact norm_secondQuantContraction₂_le S₂ hS₂
        _ = 1 := by ring
    exact mul_le_of_le_one_right (Real.exp_nonneg _) hprod_le
  exact ⟨hφ_bdd, hnorm_le⟩

/-- **Trieu Le's Boundedness Sufficiency**: if $\varphi(z) = A z + b$ with $\|A\| \le 1$ and
`IsMinNormPreimage (defectOp A) ((A†) b) v`, then `IsBoundedCompSymbol φ` holds. -/
theorem isBoundedCompSymbol_of_affine {φ : H₁ → H₂} {A : H₁ →L[ℂ] H₂}
    {b : H₂} {v : H₁} (hφ_eq : ∀ z : H₁, φ z = A z + b) (hA : ‖A‖ ≤ 1)
    (hv : IsMinNormPreimage (defectOp A) ((A†) b) v) :
    IsBoundedCompSymbol φ :=
  (isBoundedCompSymbol_of_affine_and_norm_le hφ_eq hA hv).1

/-- **Trieu Le's Exact Norm Formula**: for $\varphi(z) = A z + b$ with $\|A\| \le 1$ and
`IsMinNormPreimage (defectOp A) ((A†) b) v`,
`‖compOp φ‖ = Real.exp ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2)`. -/
theorem norm_compOp_eq_of_isMinNormPreimage {φ : H₁ → H₂} {A : H₁ →L[ℂ] H₂}
    {b : H₂} {v : H₁} (hφ_eq : ∀ z : H₁, φ z = A z + b) (hA : ‖A‖ ≤ 1)
    (hv : IsMinNormPreimage (defectOp A) ((A†) b) v) :
    ‖compOp φ‖ = Real.exp ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2) := by
  obtain ⟨hφ, hle⟩ := isBoundedCompSymbol_of_affine_and_norm_le hφ_eq hA hv
  obtain ⟨A', b', v', _, hv', hφ_eq', hge⟩ := isBoundedCompSymbol_imp_affine hφ
  have hb_eq : b' = b := by
    have h0 := (hφ_eq' 0).symm.trans (hφ_eq 0)
    simpa using h0
  subst hb_eq
  have hA_eq : A' = A := by
    ext z
    have hz := (hφ_eq' z).symm.trans (hφ_eq z)
    exact add_right_cancel hz
  subst hA_eq
  have hv_eq : v' = v := hv'.unique hv
  subst hv_eq
  exact le_antisymm hle hge

/-- Squared norm formula `‖compOp φ‖ ^ 2 = Real.exp (‖v‖ ^ 2 + ‖b‖ ^ 2)` for bounded composition
operators on Segal–Bargmann spaces. -/
theorem norm_compOp_sq_eq_of_isMinNormPreimage {φ : H₁ → H₂} {A : H₁ →L[ℂ] H₂}
    {b : H₂} {v : H₁} (hφ_eq : ∀ z : H₁, φ z = A z + b) (hA : ‖A‖ ≤ 1)
    (hv : IsMinNormPreimage (defectOp A) ((A†) b) v) :
    ‖compOp φ‖ ^ 2 = Real.exp (‖v‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_compOp_eq_of_isMinNormPreimage hφ_eq hA hv, ← Real.exp_nat_mul]
  congr 1
  ring

/-- **Trieu Le's Boundedness Characterization**: `IsBoundedCompSymbol φ` holds if and only if
there exist `A : H₁ →L[ℂ] H₂` with `‖A‖ ≤ 1` and `b : H₂` with
`(A†) b ∈ LinearMap.range (defectOp A).toLinearMap` such that `φ z = A z + b` for all `z : H₁`. -/
theorem isBoundedCompSymbol_iff (φ : H₁ → H₂) :
    IsBoundedCompSymbol φ ↔
      ∃ (A : H₁ →L[ℂ] H₂) (b : H₂),
        ‖A‖ ≤ 1 ∧ (A†) b ∈ LinearMap.range (defectOp A).toLinearMap ∧ ∀ z : H₁, φ z = A z + b := by
  refine ⟨fun hφ ↦ ?_, fun ⟨A, b, hA, hrange, hφ_eq⟩ ↦ ?_⟩
  · obtain ⟨A, b, v, hA, hv, hφ_eq, _⟩ := isBoundedCompSymbol_imp_affine hφ
    exact ⟨A, b, hA, ⟨v, hv.2⟩, hφ_eq⟩
  · obtain ⟨v, hv⟩ := existsUnique_isMinNormPreimage hrange
    exact isBoundedCompSymbol_of_affine hφ_eq hA hv.1

end TrieuLeBounded

/-! ### 5. Essential Norm, Compactness, and Finite-Dimensional Characterization -/

section EssentialNormAndCompact

variable {H₁ : Type u₁} {H₂ : Type u₂}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma tendsto_zero_of_isCompactOperator_of_weak_null {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {L : E →L[ℂ] F} (hL : IsCompactOperator L) {x : ℕ → E} (hx_norm : ∀ n, ‖x n‖ = 1)
    (hx_weak : ∀ g : E, Tendsto (fun n ↦ ⟪g, x n⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ L (x n)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose nxt hnxt_ge hnxt_dist using fun N : ℕ ↦ hfreq N
  let φ : ℕ → ℕ := Nat.rec (nxt 0) (fun _ prev ↦ nxt (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnxt_ge (φ k + 1))
  have hφ_dist : ∀ k : ℕ, ε ≤ dist (L (x (φ k))) 0 := fun k ↦ by
    cases k with
    | zero => exact hnxt_dist 0
    | succ m => exact hnxt_dist (φ m + 1)
  have hcomp : IsCompact (closure (L '' Metric.closedBall (0 : E) 1)) :=
    hL.isCompact_closure_image_closedBall 1
  obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq fun k ↦
    subset_closure ⟨x (φ k), by simp [hx_norm (φ k)], rfl⟩
  have hy_zero : y = 0 := by
    refine ext_inner_left ℂ fun g ↦ ?_
    rw [inner_zero_right]
    have h1 : Tendsto (fun j ↦ ⟪g, L (x (φ (ψ j)))⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ) :=
      ((innerSL ℂ g).continuous.tendsto y).comp hψ_lim
    have h2 : Tendsto (fun j ↦ ⟪g, L (x (φ (ψ j)))⟫_ℂ) atTop (𝓝 0) := by
      have hc : Tendsto (fun n ↦ ⟪(L†) g, x n⟫_ℂ) atTop (𝓝 0) := hx_weak ((L†) g)
      have hc' := hc.comp (hφ_mono.comp hψ_mono).tendsto_atTop
      simpa only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left] using hc'
    exact tendsto_nhds_unique h1 h2
  have hdist_le : ε ≤ dist y 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      ((continuous_id.dist continuous_const).tendsto y |>.comp hψ_lim)
      (Eventually.of_forall fun j ↦ hφ_dist (ψ j))
  rw [hy_zero, dist_self] at hdist_le
  linarith

/-- **Trieu Le's Essential Norm Equality**: when $\varphi(z) = A z + b$ induces a bounded
composition operator with $\|A\| = 1$, its essential norm equals its operator norm:
`(compOp φ).essentialNorm = ‖compOp φ‖`. -/
theorem essentialNorm_compOp_eq_opNorm_of_opNorm_eq_one {φ : H₁ → H₂}
    {A : H₁ →L[ℂ] H₂} {b : H₂} (hφ_eq : ∀ z : H₁, φ z = A z + b)
    (hA1 : ‖A‖ = 1) (hφ : IsBoundedCompSymbol φ) :
    (compOp φ).essentialNorm = ‖compOp φ‖ := by
  have hA : ‖A‖ ≤ 1 := hA1.le
  obtain ⟨A', b', v, _, hv', hφ_eq', _⟩ := isBoundedCompSymbol_imp_affine hφ
  have hb_eq : b' = b := by
    have h0 := (hφ_eq' 0).symm.trans (hφ_eq 0)
    simpa using h0
  have hA_eq : A' = A := by
    ext z
    have hz := (hφ_eq' z).symm.trans (hφ_eq z)
    rw [hb_eq] at hz
    exact add_right_cancel hz
  have hv : IsMinNormPreimage (defectOp A) ((A†) b) v := by
    rwa [hA_eq, hb_eq] at hv'
  have hnorm_eq := norm_compOp_eq_of_isMinNormPreimage hφ_eq hA hv
  refine le_antisymm (ContinuousLinearMap.essentialNorm_le_opNorm _) ?_
  rw [ContinuousLinearMap.essentialNorm_eq_sInf_norm_sub]
  refine le_csInf ⟨‖compOp φ - 0‖, 0, isCompactOperator_zero, rfl⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  have hK_adj : IsCompactOperator (K†) :=
    ContinuousLinearMap.essentialNorm_eq_zero_iff.mp
      ((ContinuousLinearMap.essentialNorm_adjoint K).trans
        (ContinuousLinearMap.essentialNorm_eq_zero_iff.mpr hK))
  have hv_cl : v ∈ (LinearMap.range (defectOp A).toLinearMap).topologicalClosure :=
    orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp A) ▸ hv.1
  have hex_seq : ∀ m : ℕ, ∃ w : H₁,
      ((m : ℝ) + 1) ≤ ‖w‖ ∧ ‖defectOp A w - v‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨y, hy_range, hy_lt⟩ := Metric.mem_closure_iff.mp hv_cl
      (1 / (2 * ((m : ℝ) + 1))) (by positivity)
    obtain ⟨z_m, rfl⟩ := hy_range
    rw [dist_comm, dist_eq_norm] at hy_lt
    let C_m : ℝ := (m : ℝ) + ‖z_m‖ + 1
    have hCm_pos : 0 < C_m := by dsimp [C_m]; positivity
    let η : ℝ := 1 / (8 * ((m : ℝ) + 1) ^ 2 * C_m ^ 2 + 2)
    have hη_pos : 0 < η := by positivity
    have hη_lt1 : η < 1 := by
      dsimp [η]; rw [div_lt_one (by positivity)]
      nlinarith [sq_nonneg ((m : ℝ) + 1), sq_nonneg C_m]
    obtain ⟨ξ, hξ_lt⟩ := A.exists_mul_lt_of_lt_opNorm
      (show (0 : ℝ) ≤ 1 - η by linarith) (show 1 - η < ‖A‖ by linarith [hA1, hη_pos])
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ_lt
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    let ξ₁ : H₁ := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ
    have hξ₁_norm : ‖ξ₁‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le),
        inv_mul_cancel₀ hξ_pos.ne']
    have hAξ₁ : 1 - η < ‖A ξ₁‖ := by
      dsimp [ξ₁]
      rw [A.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le),
        inv_mul_eq_div, lt_div_iff₀ hξ_pos]
      exact hξ_lt
    have hDξ₁_sq : ‖defectOp A ξ₁‖ ^ 2 < 2 * η := by
      rw [norm_defectOp_sq hA ξ₁, hξ₁_norm, one_pow]
      have h1 : (1 - η) ^ 2 < ‖A ξ₁‖ ^ 2 :=
        pow_lt_pow_left₀ hAξ₁ (by linarith) two_ne_zero
      nlinarith [sq_nonneg η]
    have hDξ₁_lt : C_m * ‖defectOp A ξ₁‖ < 1 / (2 * ((m : ℝ) + 1)) := by
      have hsq : (C_m * ‖defectOp A ξ₁‖) ^ 2 < (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by
        rw [mul_pow, div_pow, one_pow]
        have h2 : C_m ^ 2 * ‖defectOp A ξ₁‖ ^ 2 < C_m ^ 2 * (2 * η) :=
          mul_lt_mul_of_pos_left hDξ₁_sq (sq_pos_of_pos hCm_pos)
        have h3 : C_m ^ 2 * (2 * η) < 1 / (2 * ((m : ℝ) + 1)) ^ 2 := by
          dsimp [η]
          rw [← mul_assoc, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hm_pos, sq_pos_of_pos hCm_pos]
        exact h2.trans h3
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    let w : H₁ := z_m + (C_m : ℂ) • ξ₁
    refine ⟨w, ?_, ?_⟩
    · have h1 : C_m - ‖z_m‖ ≤ ‖w‖ := by
        have htri : ‖(C_m : ℂ) • ξ₁‖ ≤ ‖w‖ + ‖z_m‖ := by
          simpa [w, add_sub_cancel_left] using norm_sub_le w z_m
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hCm_pos.le, hξ₁_norm, mul_one] at htri
        linarith
      dsimp [C_m] at h1; linarith
    · calc ‖defectOp A w - v‖
          = ‖(defectOp A z_m - v) + (C_m : ℂ) • defectOp A ξ₁‖ := by
              dsimp [w]; rw [map_add, (defectOp A).map_smul_of_tower]; congr 1; abel
        _ ≤ ‖defectOp A z_m - v‖ + ‖(C_m : ℂ) • defectOp A ξ₁‖ := norm_add_le _ _
        _ = ‖defectOp A z_m - v‖ + C_m * ‖defectOp A ξ₁‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hCm_pos.le]
        _ < 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) := add_lt_add hy_lt hDξ₁_lt
        _ = 1 / ((m : ℝ) + 1) := by field_simp; norm_num
  choose w hw_norm hw_def using hex_seq
  let k_seq : ℕ → SegalBargmann H₁ := fun m ↦ RKHS.normKerFun (SegalBargmann H₁) (w m)
  have hk_weak : ∀ g : SegalBargmann H₁, Tendsto (fun m ↦ ⟪g, k_seq m⟫_ℂ) atTop (𝓝 0) := by
    have hker : ∀ z : H₁, Tendsto (fun m ↦ ⟪RKHS.scalarKer (SegalBargmann H₁) z, k_seq m⟫_ℂ)
        atTop (𝓝 0) := fun z ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbnd : ∀ᶠ m in atTop, ‖⟪RKHS.scalarKer (SegalBargmann H₁) z, k_seq m⟫_ℂ‖ ≤
          Real.exp (((m : ℝ) + 1) * (‖z‖ - ((m : ℝ) + 1) / 2)) := by
        rw [eventually_atTop]
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * ‖z‖)
        refine ⟨M₀, fun m hm ↦ ?_⟩
        dsimp [k_seq]
        rw [RKHS.inner_scalarKer_left, normKerFun_apply_eq, Complex.norm_exp]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]
        refine Real.exp_le_exp.mpr ?_
        have hre : (⟪w m, z⟫_ℂ).re ≤ ‖w m‖ * ‖z‖ := re_inner_le_norm (𝕜 := ℂ) (w m) z
        have hwm := hw_norm m
        have hmR : (M₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
        have hsq : ((m : ℝ) + 1) * ‖w m‖ ≤ ‖w m‖ ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hwm (norm_nonneg _)
        have hneg : ‖z‖ - ((m : ℝ) + 1) / 2 ≤ 0 := by linarith
        nlinarith [norm_nonneg z]
      have htend_exp : Tendsto (fun m : ℕ ↦ Real.exp (((m : ℝ) + 1) * (‖z‖ - ((m : ℝ) + 1) / 2)))
          atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot.mpr fun B ↦ ?_)
        rw [eventually_atTop]
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖z‖ + 2 * |B| + 2)
        refine ⟨N, fun m hm ↦ ?_⟩
        have hmR : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        have h1 : 1 ≤ (m : ℝ) + 1 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
        have h2 : ‖z‖ - ((m : ℝ) + 1) / 2 ≤ -(|B| + 1) := by linarith [abs_nonneg B]
        have h3 : ((m : ℝ) + 1) * (‖z‖ - ((m : ℝ) + 1) / 2) ≤ 1 * -(|B| + 1) :=
          mul_le_mul_of_nonneg_of_nonpos h1 h2 (by positivity) (by linarith [abs_nonneg B])
        linarith [le_abs_self (-B), abs_neg B]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbnd
    intro g
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨s, hs_span, hs_dist⟩ := Metric.mem_closure_iff.mp
      (dense_span_range_scalarKer g) (ε / 2) hε2
    rw [dist_eq_norm] at hs_dist
    have hs_tend : Tendsto (fun m ↦ ‖⟪s, k_seq m⟫_ℂ‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hs_span
      · rintro _ ⟨z, rfl⟩; exact hker z
      · simp
      · intro u v _ _ hu hv
        simpa only [inner_add_left, add_zero] using hu.add hv
      · intro c u _ hu
        simpa only [inner_smul_left, mul_zero] using hu.const_mul (starRingEnd ℂ c)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_tend (ε / 2) hε2
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hsplit : ⟪g, k_seq m⟫_ℂ = ⟪g - s, k_seq m⟫_ℂ + ⟪s, k_seq m⟫_ℂ := by
      rw [← inner_add_left, sub_add_cancel]
    calc ‖⟪g, k_seq m⟫_ℂ‖
        ≤ ‖⟪g - s, k_seq m⟫_ℂ‖ + ‖⟪s, k_seq m⟫_ℂ‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖g - s‖ * ‖k_seq m‖ + ‖⟪s, k_seq m⟫_ℂ‖ :=
          add_le_add_left (norm_inner_le_norm _ _) _
      _ = ‖g - s‖ + ‖⟪s, k_seq m⟫_ℂ‖ := by rw [norm_normKerFun_eq_one, mul_one]
      _ < ε / 2 + ε / 2 := add_lt_add hs_dist hm1
      _ = ε := add_halves ε
  have hK_tend : Tendsto (fun m ↦ ‖(K†) (k_seq m)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_zero_of_isCompactOperator_of_weak_null hK_adj
        (fun m ↦ norm_normKerFun_eq_one (w m)) hk_weak)
  have hC_tend : Tendsto (fun m ↦ ‖((compOp φ)†) (k_seq m)‖) atTop
      (𝓝 (Real.exp ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2))) := by
    have hdef_tend : Tendsto (fun m : ℕ ↦ ‖defectOp A (w m) - v‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hw_def m).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have harg_tend : Tendsto
        (fun m : ℕ ↦ (-‖defectOp A (w m) - v‖ ^ 2 + ‖v‖ ^ 2 + ‖b‖ ^ 2) / 2) atTop
        (𝓝 ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2)) := by
      have h1 : Tendsto (fun m : ℕ ↦ (-‖defectOp A (w m) - v‖ ^ 2 + ‖v‖ ^ 2 + ‖b‖ ^ 2) / 2)
          atTop (𝓝 ((-0 ^ 2 + ‖v‖ ^ 2 + ‖b‖ ^ 2) / 2)) :=
        (((hdef_tend.pow 2).neg.add_const (‖v‖ ^ 2)).add_const (‖b‖ ^ 2)).div_const 2
      simpa using h1
    refine ((Real.continuous_exp.tendsto _).comp harg_tend).congr fun m ↦ ?_
    dsimp [k_seq]
    rw [norm_compOp_adjoint_normKerFun hφ (w m), hφ_eq (w m),
      norm_affine_sq_sub_norm_sq hA hv.2 (w m)]
  have hle_seq : ∀ m : ℕ, ‖((compOp φ)†) (k_seq m)‖ - ‖(K†) (k_seq m)‖ ≤ ‖compOp φ - K‖ :=
    fun m ↦ by
      have htri : ‖((compOp φ)†) (k_seq m)‖ - ‖(K†) (k_seq m)‖ ≤
          ‖((compOp φ)† - K†) (k_seq m)‖ := by
        rw [sub_apply]
        exact norm_sub_norm_le _ _
      have hop : ‖((compOp φ)† - K†) (k_seq m)‖ ≤ ‖compOp φ - K‖ := by
        calc ‖((compOp φ)† - K†) (k_seq m)‖
            ≤ ‖(compOp φ)† - K†‖ * ‖k_seq m‖ := ((compOp φ)† - K†).le_opNorm _
          _ = ‖(compOp φ - K)†‖ := by
              rw [norm_normKerFun_eq_one, mul_one, map_sub]
          _ = ‖compOp φ - K‖ := ContinuousLinearMap.adjoint.norm_map _
      exact htri.trans hop
  have hlim_sub : Tendsto (fun m ↦ ‖((compOp φ)†) (k_seq m)‖ - ‖(K†) (k_seq m)‖) atTop
      (𝓝 (Real.exp ((‖v‖ ^ 2 + ‖b‖ ^ 2) / 2) - 0)) := hC_tend.sub hK_tend
  rw [sub_zero, ← hnorm_eq] at hlim_sub
  exact le_of_tendsto_of_tendsto hlim_sub tendsto_const_nhds (Eventually.of_forall hle_seq)

/-- **Carswell–MacCluer–Schuster Finite-Dimensional Boundedness Characterization**:
when `H₁` is finite-dimensional over `ℂ`, `IsBoundedCompSymbol φ` holds iff
$\varphi(z) = A z + b$ with $\|A\| \le 1$ and $\langle A \zeta, b \rangle = 0$ whenever
$\|A \zeta\| = \|\zeta\|$. -/
theorem isBoundedCompSymbol_iff_finiteDimensional [FiniteDimensional ℂ H₁] (φ : H₁ → H₂) :
    IsBoundedCompSymbol φ ↔
      ∃ (A : H₁ →L[ℂ] H₂) (b : H₂),
        ‖A‖ ≤ 1 ∧ (∀ ζ : H₁, ‖A ζ‖ = ‖ζ‖ → ⟪A ζ, b⟫_ℂ = 0) ∧ ∀ z : H₁, φ z = A z + b := by
  rw [isBoundedCompSymbol_iff]
  refine ⟨fun ⟨A, b, hA, hrange, hφ_eq⟩ ↦ ?_, fun ⟨A, b, hA, horth, hφ_eq⟩ ↦ ?_⟩
  · refine ⟨A, b, hA, fun ζ hζ ↦ ?_, hφ_eq⟩
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_defectOp A)
    obtain ⟨v, hv⟩ := hrange
    have hDz : defectOp A ζ = 0 := by
      have hsq := norm_defectOp_sq hA ζ
      rw [hζ, sub_self, sq_eq_zero_iff, norm_eq_zero] at hsq
      exact hsq
    calc ⟪A ζ, b⟫_ℂ = ⟪ζ, (A†) b⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right A ζ b).symm
      _ = ⟪ζ, defectOp A v⟫_ℂ := by rw [← hv]; rfl
      _ = ⟪defectOp A ζ, v⟫_ℂ := (hsym ζ v).symm
      _ = 0 := by rw [hDz, inner_zero_left]
  · refine ⟨A, b, hA, ?_, hφ_eq⟩
    have hclosed : IsClosed (LinearMap.range (defectOp A).toLinearMap : Set H₁) :=
      Submodule.isClosed_of_finiteDimensional _
    have hrange_eq : (LinearMap.range (defectOp A).toLinearMap).topologicalClosure =
        LinearMap.range (defectOp A).toLinearMap := by
      refine Submodule.ext fun x ↦ ?_
      change x ∈ closure (LinearMap.range (defectOp A).toLinearMap : Set H₁) ↔ _
      rw [hclosed.closure_eq]
      rfl
    rw [← hrange_eq, ← orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp A),
      Submodule.mem_orthogonal]
    intro ζ hζ
    have hAζ : ‖A ζ‖ = ‖ζ‖ := by
      have hsq := norm_defectOp_sq hA ζ
      have h0 : defectOp A ζ = 0 := hζ
      rw [h0, norm_zero, sq, zero_mul] at hsq
      have hnorm_sq : ‖A ζ‖ ^ 2 = ‖ζ‖ ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact horth ζ hAζ

/-- **Carswell–MacCluer–Schuster Norm Formula**: whenever $\varphi(z) = A z + b$ with
$\|A\| \le 1$ and `(1 - A† ∘L A) w₀ = (A†) b` (in particular on finite-dimensional complex
Hilbert spaces), the operator norm is
`‖compOp φ‖ = Real.exp ((‖w₀‖ ^ 2 - ‖A w₀‖ ^ 2 + ‖b‖ ^ 2) / 2)`. -/
theorem norm_compOp_eq_of_finiteDimensional {φ : H₁ → H₂} {A : H₁ →L[ℂ] H₂} {b : H₂} {w₀ : H₁}
    (hφ_eq : ∀ z : H₁, φ z = A z + b) (hA : ‖A‖ ≤ 1)
    (hw₀ : (1 - A† ∘L A) w₀ = (A†) b) :
    ‖compOp φ‖ = Real.exp ((‖w₀‖ ^ 2 - ‖A w₀‖ ^ 2 + ‖b‖ ^ 2) / 2) := by
  have hv_min : IsMinNormPreimage (defectOp A) ((A†) b) (defectOp A w₀) := by
    refine ⟨?_, ?_⟩
    · rw [orthogonal_ker_eq_topologicalClosure_range (isSelfAdjoint_defectOp A)]
      exact Submodule.le_topologicalClosure _ ⟨w₀, rfl⟩
    · rw [← ContinuousLinearMap.comp_apply, defectOp_comp_self hA, hw₀]
  rw [norm_compOp_eq_of_isMinNormPreimage hφ_eq hA hv_min, norm_defectOp_sq hA w₀]

end EssentialNormAndCompact

/-! ### 6. Concrete Non-Vacuity Witness on `H = ℂ` -/

section ConcreteWitness

/-- Concrete non-vacuity check on `H = ℂ`: the constant symbol `φ z = 1` induces a bounded
composition operator on `SegalBargmann ℂ` with exact operator norm `Real.exp (1 / 2)`. -/
theorem norm_compOp_const_one_complex :
    ‖compOp (fun _ : ℂ ↦ (1 : ℂ))‖ = Real.exp (1 / 2) := by
  let A : ℂ →L[ℂ] ℂ := 0
  have hA : ‖A‖ ≤ 1 := by simp [A]
  have hD1 : defectOp A = ContinuousLinearMap.id ℂ ℂ := by
    have h1 : (1 - A† ∘L A : ℂ →L[ℂ] ℂ) = 1 := by simp [A]
    rw [defectOp_def, h1, CFC.sqrt_one]
    rfl
  have hv : IsMinNormPreimage (defectOp A) ((A†) (1 : ℂ)) (0 : ℂ) := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    simp [hD1, A]
  have hφ : ∀ z : ℂ, (fun _ : ℂ ↦ (1 : ℂ)) z = A z + 1 := fun _ ↦ by simp [A]
  rw [norm_compOp_eq_of_isMinNormPreimage hφ hA hv]
  norm_num

end ConcreteWitness

end SegalBargmann

end SymmetricFock
end
