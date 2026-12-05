/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.Normed.KreinRutman.Basic
public import PaperLib.Analysis.Spectral.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Transpose
public import TauCeti.Analysis.Normed.Module.Dual.Complexification
public import TauCeti.Analysis.Normed.Module.Dual.Spectrum
public import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Spectral and Multiplicity Invariance for Compact and Positive Operators

This module develops reusable spectral and algebraic-multiplicity invariance principles for
positive operators on Banach lattices, Banach transposes, operator products, dense-range
intertwiners, and compatible Banach-space intersections.

## Main declarations

* Positive operator spectral radius monotonicity: `pow_nonneg_and_le_of_nonneg_and_le`,
  `norm_pow_apply_le_norm_pow_abs`, `norm_pow_le_of_nonneg_and_le`,
  `gelfandRadius_le_of_nonneg_and_le`, `gelfandRadius_le_of_mapsTo_nonneg_sub`.
* Generalized eigenspace stabilization: `iteratedKernel_eq_genEigenspace`,
  `HasAscent.maxGenEigenspace_eq_iteratedKernel`,
  `HasAscent.finrank_maxGenEigenspace_eq_algebraicMultiplicity`.
* Banach transpose invariance (`spectrum_precomp` re-exported from
  `TauCeti.Analysis.Normed.Module.Dual.Spectrum`): `gelfandRadius_precomp`,
  `finrank_iteratedKernel_precomp`, `hasAscent_precomp_iff`, `algebraicMultiplicity_precomp`,
  `finrank_maxGenEigenspace_precomp`, `spectrum_complexify_precomp`,
  `hasAscent_complexify_precomp_iff`, `algebraicMultiplicity_complexify_precomp`,
  `finrank_maxGenEigenspace_complexify_precomp`.
* Product commutation (`A ∘L B` vs `B ∘L A`):
  `zero_mem_spectrum_of_infiniteDimensional_of_isCompactOperator`,
  `spectrum_sdiff_zero_comp_comm`, `gelfandRadius_comp_comm`,
  `spectrum_comp_comm_of_finiteDimensional`, `spectrum_comp_comm_of_isCompactOperator`,
  `mapsTo_iteratedKernel_comp`, `iteratedKernelCompEquiv`, `finrank_iteratedKernel_comp_comm`,
  `hasAscent_comp_comm_iff`, `algebraicMultiplicity_comp_comm`, `maxGenEigenspaceCompEquiv`,
  `finrank_maxGenEigenspace_comp_comm`.
* Dense intertwiners and compatible Banach intersections: `mapsTo_iteratedKernel_of_intertwine`,
  `iteratedKernelIntertwineEquiv`, `finrank_iteratedKernel_eq_of_intertwine_denseRange`,
  `hasAscent_iff_of_intertwine_denseRange`, `algebraicMultiplicity_eq_of_intertwine_denseRange`,
  `finrank_maxGenEigenspace_eq_of_intertwine_denseRange`,
  `gelfandRadius_eq_of_intertwine_denseRange_of_isRCLikeNormedField`, `BanachIntersection`,
  `BanachIntersection.fstCLM`, `BanachIntersection.sndCLM`, `BanachIntersection.clmOfConsistent`,
  `BanachIntersection.spectrum_sdiff_zero_eq_of_consistent`,
  `BanachIntersection.spectrum_eq_of_consistent_infiniteDimensional`,
  `BanachIntersection.spectrum_eq_of_consistent_finiteDimensional`,
  `BanachIntersection.gelfandRadius_eq_of_consistent`,
  `BanachIntersection.hasAscent_iff_of_consistent`,
  `BanachIntersection.algebraicMultiplicity_eq_of_consistent`,
  `BanachIntersection.finrank_maxGenEigenspace_eq_of_consistent`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace ContinuousLinearMap

/-! ### Section 1: Spectral radius monotonicity for positive operators on solid-norm lattices -/

section PositiveMonotonicity

/-- If `0 ≤ B x ≤ A x` for all `0 ≤ x`, then `0 ≤ (B ^ n) x ≤ (A ^ n) x` for all `n` and `0 ≤ x`. -/
theorem pow_nonneg_and_le_of_nonneg_and_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] {B A : E →L[ℝ] E}
    (hBA : ∀ x : E, 0 ≤ x → 0 ≤ B x ∧ B x ≤ A x) (n : ℕ) {x : E} (hx : 0 ≤ x) :
    0 ≤ (B ^ n) x ∧ (B ^ n) x ≤ (A ^ n) x := by
  have hAmono : Monotone A := fun u v huv ↦ by
    rw [← sub_nonneg] at huv ⊢
    simpa only [map_sub] using (hBA (v - u) huv).1.trans (hBA (v - u) huv).2
  induction n with
  | zero => exact ⟨hx, le_rfl⟩
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact ⟨(hBA _ ih.1).1, (hBA _ ih.1).2.trans (hAmono ih.2)⟩

/-- Pointwise norm domination of operator powers on a solid-norm lattice: if `0 ≤ B ≤ A` on the
nonnegative cone, then `‖(B ^ n) x‖ ≤ ‖(A ^ n) |x|‖` for all `n : ℕ` and `x : E`. -/
theorem norm_pow_apply_le_norm_pow_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] {B A : E →L[ℝ] E}
    (hBA : ∀ x : E, 0 ≤ x → 0 ≤ B x ∧ B x ≤ A x) (n : ℕ) (x : E) :
    ‖(B ^ n) x‖ ≤ ‖(A ^ n) |x|‖ := by
  have hBn_mono : Monotone (B ^ n) := fun u v huv ↦ by
    rw [← sub_nonneg] at huv ⊢
    simpa only [map_sub] using (pow_nonneg_and_le_of_nonneg_and_le hBA n huv).1
  have habs := pow_nonneg_and_le_of_nonneg_and_le hBA n (abs_nonneg x)
  have habs_le : |(B ^ n) x| ≤ (A ^ n) |x| :=
    (sup_le (hBn_mono (le_abs_self x)) (map_neg (B ^ n) x ▸ hBn_mono (neg_le_abs x))).trans habs.2
  exact HasSolidNorm.solid (habs_le.trans_eq (abs_of_nonneg (habs.1.trans habs.2)).symm)

/-- Operator-norm monotonicity of powers on a solid-norm real normed lattice: if `0 ≤ B ≤ A` on
the nonnegative cone, then `‖B ^ n‖ ≤ ‖A ^ n‖` for all `n : ℕ`. -/
theorem norm_pow_le_of_nonneg_and_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] {B A : E →L[ℝ] E}
    (hBA : ∀ x : E, 0 ≤ x → 0 ≤ B x ∧ B x ≤ A x) (n : ℕ) :
    ‖B ^ n‖ ≤ ‖A ^ n‖ :=
  opNorm_le_bound (B ^ n) (norm_nonneg (A ^ n)) fun x ↦
    (norm_pow_apply_le_norm_pow_abs hBA n x).trans <|
      ((A ^ n).le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm])

/-- **Marek's spectral radius monotonicity** on a solid-norm real normed lattice: if `B` and
`A - B` preserve the nonnegative cone (`0 ≤ B x ≤ A x` for all `0 ≤ x`), then
`gelfandRadius B ≤ gelfandRadius A`. -/
theorem gelfandRadius_le_of_nonneg_and_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] {B A : E →L[ℝ] E}
    (hBA : ∀ x : E, 0 ≤ x → 0 ≤ B x ∧ B x ≤ A x) :
    gelfandRadius B ≤ gelfandRadius A :=
  gelfandRadius_le_of_norm_pow_le 1 fun n ↦ by
    simpa only [one_mul] using norm_pow_le_of_nonneg_and_le hBA n

/-- Cone `MapsTo` formulation of spectral radius monotonicity: if `B` and `A - B` map `{x | 0 ≤ x}`
into `{x | 0 ≤ x}`, then `gelfandRadius B ≤ gelfandRadius A`. -/
theorem gelfandRadius_le_of_mapsTo_nonneg_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] {B A : E →L[ℝ] E}
    (hB : MapsTo B {x : E | 0 ≤ x} {x : E | 0 ≤ x})
    (hAB : MapsTo (A - B) {x : E | 0 ≤ x} {x : E | 0 ≤ x}) :
    gelfandRadius B ≤ gelfandRadius A :=
  gelfandRadius_le_of_nonneg_and_le fun x hx ↦
    ⟨hB hx, sub_nonneg.mp (show 0 ≤ (A - B) x from hAB hx)⟩

end PositiveMonotonicity

/-! ### Section 1b: Stabilization bridge to `Module.End.maxGenEigenspace` -/

section MaxGenEigenspaceBridge

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma ker_pow_sub_smul_eq_iteratedKernel (T : E →L[𝕜] E) (μ : 𝕜) (k : ℕ) :
    LinearMap.ker (((T - μ • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ k) = iteratedKernel T μ k := by
  have hneg : ((T - μ • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) = (-1 : 𝕜) • (shiftedCLM T μ : E →ₗ[𝕜] E) := by
    ext x; simp [shiftedCLM_apply, sub_eq_add_neg, add_comm]
  rw [hneg, smul_pow, LinearMap.ker_smul _ _ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)),
    ← toLinearMap_pow, iteratedKernel_def]

/-- `iteratedKernel T μ k` agrees with `Module.End.genEigenspace T.toLinearMap μ k`. -/
theorem iteratedKernel_eq_genEigenspace (T : E →L[𝕜] E) (μ : 𝕜) (k : ℕ) :
    iteratedKernel T μ k = Module.End.genEigenspace T.toLinearMap μ k := by
  rw [← ker_pow_sub_smul_eq_iteratedKernel]
  ext x; rw [Module.End.mem_genEigenspace_nat]; rfl

/-- If `T` has Riesz ascent `α` at `μ`, then `Module.End.maxGenEigenspace T.toLinearMap μ` equals
the stabilized iterated kernel `iteratedKernel T μ α`. -/
theorem HasAscent.maxGenEigenspace_eq_iteratedKernel {T : E →L[𝕜] E} {μ : 𝕜} {α : ℕ}
    (hα : HasAscent T μ α) :
    Module.End.maxGenEigenspace T.toLinearMap μ = iteratedKernel T μ α := by
  ext x
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨α, ?_⟩⟩
  · have hk' : x ∈ iteratedKernel T μ k := by
      rw [iteratedKernel_eq_genEigenspace, Module.End.mem_genEigenspace_nat]; exact hk
    rcases le_or_gt k α with hle | hgt
    · exact iteratedKernel_mono T μ hle hk'
    · exact hα.iteratedKernel_eq_of_le hgt.le ▸ hk'
  · rw [iteratedKernel_eq_genEigenspace, Module.End.mem_genEigenspace_nat] at hx; exact hx

/-- If `T` has Riesz ascent `α` at `μ`, then the dimension of `Module.End.maxGenEigenspace` equals
`algebraicMultiplicity T μ α`. -/
theorem HasAscent.finrank_maxGenEigenspace_eq_algebraicMultiplicity {T : E →L[𝕜] E} {μ : 𝕜} {α : ℕ}
    (hα : HasAscent T μ α) :
    Module.finrank 𝕜 (Module.End.maxGenEigenspace T.toLinearMap μ) =
      algebraicMultiplicity T μ α := by
  rw [hα.maxGenEigenspace_eq_iteratedKernel, algebraicMultiplicity_def]

end MaxGenEigenspaceBridge

/-! ### Section 2: Banach transpose spectral and multiplicity invariance -/

section TransposeInvariance

private lemma precomp_pow {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module 𝕜 E] (T : E →L[𝕜] E) (k : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ^ k = precomp 𝕜 (T ^ k) := by
  induction k with
  | zero => exact precomp_id.symm
  | succ k ih => rw [pow_succ', pow_succ, mul_def, mul_def, precomp_comp, ih]

private lemma precomp_shiftedCLM_pow {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]
    (T : E →L[𝕜] E) (μ : 𝕜) (k : ℕ) :
    shiftedCLM (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) μ ^ k =
      precomp 𝕜 (shiftedCLM T μ ^ k) := by
  rw [show shiftedCLM (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) μ =
      precomp 𝕜 (shiftedCLM T μ) by ext; simp [shiftedCLM_apply], precomp_pow]

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Taking the Banach transpose preserves the Gelfand spectral radius identically. -/
@[simp] theorem gelfandRadius_precomp (T : E →L[𝕜] E) :
    gelfandRadius (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) = gelfandRadius T :=
  gelfandRadius_eq_of_norm_pow_eq fun k ↦ by rw [precomp_pow, norm_precomp]

variable [CompleteSpace E]

/-- For a compact operator `T` on a real or complex Banach space and `μ ≠ 0`, every iterated kernel
of the Banach transpose `precomp 𝕜 T` at `μ` has the same finite dimension as that of `T`. -/
theorem finrank_iteratedKernel_precomp {T : E →L[𝕜] E} (hT : IsCompactOperator T) {μ : 𝕜}
    (hμ : μ ≠ 0) (k : ℕ) :
    Module.finrank 𝕜 (iteratedKernel (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) μ k) =
      Module.finrank 𝕜 (iteratedKernel T μ k) := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let A : E →L[𝕜] E := 1 - μ⁻¹ • T
  let Kk : E →L[𝕜] E := 1 - A ^ k
  have hKk : IsCompactOperator Kk := (hT.smul μ⁻¹).isCompactOperator_one_sub_pow k
  have hA_eq : A ^ k = 1 - Kk := by simp [Kk]
  have hshift_eq : shiftedCLM T μ ^ k = (μ ^ k) • (A ^ k) := by
    rw [show shiftedCLM T μ = μ • A by ext x; simp [shiftedCLM_apply, A, smul_sub, smul_smul, hμ],
      smul_pow]
  have hμk : μ ^ k ≠ 0 := pow_ne_zero k hμ
  have hFredA : IsFredholm (A ^ k) := hA_eq ▸ TauCeti.isFredholm_one_sub hKk
  have hSk_range : (shiftedCLM T μ ^ k).range = (A ^ k).range :=
    hshift_eq ▸ LinearMap.range_smul _ _ hμk
  have hSk_closed : IsClosed ((shiftedCLM T μ ^ k).range : Set E) :=
    hSk_range ▸ hFredA.isClosed_range
  have _ : FiniteDimensional 𝕜 (E ⧸ (shiftedCLM T μ ^ k).range) := hSk_range ▸ hFredA.finite_coker
  have hidx_Sk : (shiftedCLM T μ ^ k).index = 0 := by
    rw [hshift_eq, index_smul _ hμk, show (A ^ k).index = 0 from hA_eq ▸ index_one_sub_eq_zero hKk]
  have hsub := index_eq_finrank_sub (shiftedCLM T μ ^ k); rw [hidx_Sk] at hsub
  have hker_coker : Module.finrank 𝕜 (shiftedCLM T μ ^ k).ker =
      Module.finrank 𝕜 (E ⧸ (shiftedCLM T μ ^ k).range) := by omega
  rw [iteratedKernel_def, precomp_shiftedCLM_pow,
    finrank_ker_precomp_eq_finrank_quotient_range _ hSk_closed, ← hker_coker, iteratedKernel_def]

/-- For a compact operator `T` on a real or complex Banach space and `μ ≠ 0`, `precomp 𝕜 T` has
Riesz ascent `α` at `μ` if and only if `T` has Riesz ascent `α` at `μ`. -/
theorem hasAscent_precomp_iff {T : E →L[𝕜] E} (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0)
    (α : ℕ) :
    HasAscent (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) μ α ↔ HasAscent T μ α := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have heq_iff (k : ℕ) :
      iteratedKernel (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) μ (k + 1) =
        iteratedKernel (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) μ k ↔
        iteratedKernel T μ (k + 1) = iteratedKernel T μ k := by
    have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hT hμ (k + 1)
    have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hT.precomp hμ (k + 1)
    exact ⟨fun h ↦ (Submodule.eq_of_le_of_finrank_eq (iteratedKernel_mono T μ (Nat.le_succ k))
      (by rw [← finrank_iteratedKernel_precomp hT hμ k,
            ← finrank_iteratedKernel_precomp hT hμ (k + 1), h])).symm,
      fun h ↦ (Submodule.eq_of_le_of_finrank_eq
        (iteratedKernel_mono (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] _) μ (Nat.le_succ k))
        (by rw [finrank_iteratedKernel_precomp hT hμ k,
              finrank_iteratedKernel_precomp hT hμ (k + 1), h])).symm⟩
  rw [hasAscent_iff, hasAscent_iff, heq_iff α]
  exact and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ not_congr (heq_iff k)

/-- For a compact operator `T` on a real or complex Banach space and `μ ≠ 0`, `precomp 𝕜 T` and `T`
have identical algebraic multiplicities at every order `α`. -/
theorem algebraicMultiplicity_precomp {T : E →L[𝕜] E} (hT : IsCompactOperator T) {μ : 𝕜}
    (hμ : μ ≠ 0) (α : ℕ) :
    algebraicMultiplicity (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) μ α =
      algebraicMultiplicity T μ α :=
  finrank_iteratedKernel_precomp hT hμ α

/-- Order-free algebraic-multiplicity invariance of the Banach transpose: for compact `T` and
`μ ≠ 0`, `maxGenEigenspace` of `precomp 𝕜 T` and of `T` at `μ` have equal `finrank`. -/
theorem finrank_maxGenEigenspace_precomp {T : E →L[𝕜] E} (hT : IsCompactOperator T) {μ : 𝕜}
    (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (Module.End.maxGenEigenspace
        (precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E).toLinearMap μ) =
      Module.finrank 𝕜 (Module.End.maxGenEigenspace T.toLinearMap μ) := by
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hT hμ
  rw [((hasAscent_precomp_iff hT hμ α).mpr hα).finrank_maxGenEigenspace_eq_algebraicMultiplicity,
    hα.finrank_maxGenEigenspace_eq_algebraicMultiplicity, algebraicMultiplicity_precomp hT hμ α]

end TransposeInvariance

section ComplexifiedTranspose

open TauCeti TauCeti.Complexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma conj_strongDualEquiv_complexify_precomp (T : E →L[ℝ] E) :
    (strongDualEquiv E).conjContinuousAlgEquiv
        ((precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).complexify) =
      (precomp ℂ T.complexify :
        StrongDual ℂ (Complexification E) →L[ℂ] StrongDual ℂ (Complexification E)) := by
  ext f w; obtain ⟨z, rfl⟩ := (strongDualEquiv E).surjective f
  simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, strongDualEquiv_apply]

private lemma iteratedKernel_conjContinuousAlgEquiv {𝕜 G H : Type*} [NormedField 𝕜]
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G] [Module 𝕜 G]
    [ContinuousSMul 𝕜 G] [TopologicalSpace H] [AddCommGroup H] [IsTopologicalAddGroup H]
    [Module 𝕜 H] [ContinuousSMul 𝕜 H] (e : G ≃L[𝕜] H) (S : G →L[𝕜] G) (μ : 𝕜) (k : ℕ) :
    iteratedKernel (e.conjContinuousAlgEquiv S) μ k =
      (iteratedKernel S μ k).map (e.toLinearEquiv : G →ₗ[𝕜] H) := by
  have hshift : shiftedCLM (e.conjContinuousAlgEquiv S) μ ^ k =
      e.conjContinuousAlgEquiv (shiftedCLM S μ ^ k) := by
    rw [show shiftedCLM (e.conjContinuousAlgEquiv S) μ = e.conjContinuousAlgEquiv (shiftedCLM S μ)
      by ext y; simp [shiftedCLM_apply, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply],
      map_pow]
  ext y
  rw [mem_iteratedKernel_iff, hshift, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · rw [mem_iteratedKernel_iff]; exact e.injective (by simpa using hy)
  · subst hxy; rw [mem_iteratedKernel_iff] at hx; simp [hx]

variable [CompleteSpace E]

/-- On a real Banach space `E`, the complexified Banach transpose `(precomp ℝ T).complexify` has
the same complex spectrum as `T.complexify`. -/
@[simp] theorem spectrum_complexify_precomp (T : E →L[ℝ] E) :
    spectrum ℂ ((precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).complexify) =
      spectrum ℂ T.complexify := by
  rw [← AlgEquiv.spectrum_eq (strongDualEquiv E).conjContinuousAlgEquiv.toAlgEquiv,
    ContinuousAlgEquiv.coe_toAlgEquiv, conj_strongDualEquiv_complexify_precomp, spectrum_precomp]

/-- On a real Banach space `E`, for compact `T` and `μ ≠ 0`, `(precomp ℝ T).complexify` and
`T.complexify` have the same Riesz ascents at `μ`. -/
theorem hasAscent_complexify_precomp_iff {T : E →L[ℝ] E} (hT : IsCompactOperator T) {μ : ℂ}
    (hμ : μ ≠ 0) (α : ℕ) :
    HasAscent ((precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).complexify) μ α ↔
      HasAscent T.complexify μ α := by
  have hsim (k : ℕ) :
      iteratedKernel ((precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).complexify) μ (k + 1) =
        iteratedKernel ((precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).complexify) μ k ↔
        iteratedKernel (precomp ℂ T.complexify :
          StrongDual ℂ (Complexification E) →L[ℂ] _) μ (k + 1) =
          iteratedKernel (precomp ℂ T.complexify :
            StrongDual ℂ (Complexification E) →L[ℂ] _) μ k := by
    rw [← conj_strongDualEquiv_complexify_precomp T,
      iteratedKernel_conjContinuousAlgEquiv, iteratedKernel_conjContinuousAlgEquiv]
    exact (Submodule.map_injective_of_injective (strongDualEquiv E).injective).eq_iff.symm
  rw [← hasAscent_precomp_iff hT.complexify hμ α, hasAscent_iff, hasAscent_iff, hsim α]
  exact and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ not_congr (hsim k)

/-- On a real Banach space `E`, for compact `T` and `μ ≠ 0`, `(precomp ℝ T).complexify` and
`T.complexify` have identical algebraic multiplicities at every order `α`. -/
theorem algebraicMultiplicity_complexify_precomp {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) (α : ℕ) :
    algebraicMultiplicity ((precomp ℝ T : StrongDual ℝ E →L[ℝ] _).complexify) μ α =
      algebraicMultiplicity T.complexify μ α := by
  rw [← algebraicMultiplicity_precomp hT.complexify hμ α, algebraicMultiplicity_def,
    algebraicMultiplicity_def, ← conj_strongDualEquiv_complexify_precomp T,
    iteratedKernel_conjContinuousAlgEquiv]
  exact (LinearEquiv.finrank_map_eq (strongDualEquiv E).toLinearEquiv _).symm

/-- On a real Banach space `E`, for compact `T` and `μ ≠ 0`, `(precomp ℝ T).complexify` and
`T.complexify` have equal `finrank` of `Module.End.maxGenEigenspace` at `μ`. -/
theorem finrank_maxGenEigenspace_complexify_precomp {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace
        ((precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).complexify).toLinearMap μ) =
      Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap μ) := by
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hT.complexify hμ
  rw [((hasAscent_complexify_precomp_iff hT hμ α).mpr hα
        ).finrank_maxGenEigenspace_eq_algebraicMultiplicity,
    hα.finrank_maxGenEigenspace_eq_algebraicMultiplicity,
    algebraicMultiplicity_complexify_precomp hT hμ α]

end ComplexifiedTranspose

/-! ### Section 3: Product commutation spectral and multiplicity invariance -/

section ProductCommutation

/-- On an infinite-dimensional normed space over a complete nontrivially normed field, `0` always
belongs to the spectrum of every compact operator. -/
theorem zero_mem_spectrum_of_infiniteDimensional_of_isCompactOperator {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    (0 : 𝕜) ∈ spectrum 𝕜 T := by
  rw [spectrum.zero_mem_iff]
  rintro ⟨u, hu⟩
  have hid_eq : (1 : E →L[𝕜] E) = T.comp (↑u⁻¹ : E →L[𝕜] E) := by
    rw [← mul_def, ← hu, Units.mul_inv]
  have hid_cpt : IsCompactOperator (_root_.id : E → E) := by
    change IsCompactOperator ⇑(1 : E →L[𝕜] E); rw [hid_eq]; exact hT.comp_clm _
  exact hinf (FiniteDimensional.of_isCompactOperator_id hid_cpt)

private lemma gelfandRadius_comp_le_comm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : F →L[𝕜] E) (B : E →L[𝕜] F) :
    gelfandRadius (A.comp B) ≤ gelfandRadius (B.comp A) := by
  have hpow (n : ℕ) : (A.comp B) ^ (n + 1) = A.comp (((B.comp A) ^ n).comp B) := by
    induction n with
    | zero => ext x; simp
    | succ n ih => rw [pow_succ', mul_def, ih, pow_succ', mul_def]; ext x; simp only [comp_apply]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hr0 : 0 < r := (gelfandRadius_nonneg _).trans_lt hr
  obtain ⟨D, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B.comp A) hr
  refine gelfandRadius_le_of_bound (C := max ‖(1 : E →L[𝕜] E)‖ (‖A‖ * ‖B‖ * D * r⁻¹)) hr0.le
    fun n ↦ ?_
  cases n with
  | zero => simpa only [pow_zero, mul_one] using le_max_left _ _
  | succ n =>
    rw [hpow n]
    calc
      ‖A.comp (((B.comp A) ^ n).comp B)‖
          ≤ ‖A‖ * (‖(B.comp A) ^ n‖ * ‖B‖) :=
            (opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖A‖ * ((D * r ^ n) * ‖B‖) := by gcongr; exact hbound n
      _ = (‖A‖ * ‖B‖ * D * r⁻¹) * r ^ (n + 1) := by
          rw [pow_succ', ← mul_assoc]; field_simp [hr0.ne']
      _ ≤ max ‖(1 : E →L[𝕜] E)‖ (‖A‖ * ‖B‖ * D * r⁻¹) * r ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

section DifferentSpaces

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma isUnit_sub_comp_comm {A : F →L[𝕜] E} {B : E →L[𝕜] F} {μ : 𝕜} (hμ : μ ≠ 0)
    (h : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) μ - A.comp B)) :
    IsUnit (algebraMap 𝕜 (F →L[𝕜] F) μ - B.comp A) := by
  obtain ⟨u, hu⟩ := h
  let R : E →L[𝕜] E := ↑u⁻¹
  have hAB_R (z : E) : A (B (R z)) = μ • R z - z := by
    have h1 := DFunLike.congr_fun u.mul_inv z
    rw [hu, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, sub_apply, smul_apply,
      one_apply_eq_self, comp_apply, one_apply_eq_self] at h1
    exact (sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp h1)).symm
  have hR_AB (z : E) : R (A (B z)) = μ • R z - z := by
    have h1 := DFunLike.congr_fun u.inv_mul z
    rw [hu, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, sub_apply, map_sub, smul_apply,
      map_smul, one_apply_eq_self, comp_apply] at h1
    exact (sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp h1)).symm
  refine ⟨⟨algebraMap 𝕜 (F →L[𝕜] F) μ - B.comp A,
    μ⁻¹ • ((1 : F →L[𝕜] F) + B.comp (R.comp A)), ?_, ?_⟩, rfl⟩
  · rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm]
    have hprod : (μ • (1 : F →L[𝕜] F) - B.comp A) * ((1 : F →L[𝕜] F) + B.comp (R.comp A)) =
        μ • (1 : F →L[𝕜] F) := by
      ext y
      simp only [mul_apply_eq_comp, add_apply, sub_apply, smul_apply, one_apply_eq_self,
        comp_apply, map_add, hAB_R (A y), map_sub, map_smul]
      abel
    rw [hprod, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
    have hprod : ((1 : F →L[𝕜] F) + B.comp (R.comp A)) * (μ • (1 : F →L[𝕜] F) - B.comp A) =
        μ • (1 : F →L[𝕜] F) := by
      ext y
      simp only [mul_apply_eq_comp, add_apply, sub_apply, smul_apply, one_apply_eq_self,
        comp_apply, map_sub, map_smul, hR_AB (A y), smul_add]
      abel
    rw [hprod, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- For bounded operators `A : F →L[𝕜] E` and `B : E →L[𝕜] F` between seminormed spaces, the
nonzero spectra of `A.comp B` and `B.comp A` coincide. -/
theorem spectrum_sdiff_zero_comp_comm (A : F →L[𝕜] E) (B : E →L[𝕜] F) :
    spectrum 𝕜 (A.comp B) \ {0} = spectrum 𝕜 (B.comp A) \ {0} := by
  ext μ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, spectrum.mem_iff]
  exact and_congr_left fun hμ ↦ not_congr ⟨isUnit_sub_comp_comm hμ, isUnit_sub_comp_comm hμ⟩

/-- For bounded operators `A : F →L[𝕜] E` and `B : E →L[𝕜] F`, the Gelfand spectral radii of
`A.comp B` and `B.comp A` coincide. -/
theorem gelfandRadius_comp_comm (A : F →L[𝕜] E) (B : E →L[𝕜] F) :
    gelfandRadius (A.comp B) = gelfandRadius (B.comp A) :=
  le_antisymm (gelfandRadius_comp_le_comm A B) (gelfandRadius_comp_le_comm B A)

private lemma comp_shiftedCLM_pow (A : F →L[𝕜] E) (B : E →L[𝕜] F) (μ : 𝕜) (k : ℕ) :
    B.comp (shiftedCLM (A.comp B) μ ^ k) = (shiftedCLM (B.comp A) μ ^ k).comp B := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    have h1 : B.comp (shiftedCLM (A.comp B) μ) = (shiftedCLM (B.comp A) μ).comp B := by
      ext x; simp [shiftedCLM_apply]
    rw [pow_succ, mul_def, ← comp_assoc, ih, comp_assoc, h1, ← comp_assoc, ← mul_def, ← pow_succ]

/-- For `A : F →L[𝕜] E` and `B : E →L[𝕜] F`, `B` maps `iteratedKernel (A.comp B) μ k` into
`iteratedKernel (B.comp A) μ k`. -/
theorem mapsTo_iteratedKernel_comp (A : F →L[𝕜] E) (B : E →L[𝕜] F) (μ : 𝕜) (k : ℕ) {x : E}
    (hx : x ∈ iteratedKernel (A.comp B) μ k) : B x ∈ iteratedKernel (B.comp A) μ k := by
  rw [mem_iteratedKernel_iff] at hx ⊢
  simpa only [comp_apply, hx, map_zero] using
    (DFunLike.congr_fun (comp_shiftedCLM_pow A B μ k) x).symm

private lemma comp_geom_sum_shiftedCLM {S : E →L[𝕜] E} {μ : 𝕜} (hμ : μ ≠ 0) (k : ℕ) {x : E}
    (hx : x ∈ iteratedKernel S μ k) :
    S (∑ j ∈ Finset.range k, (μ⁻¹) ^ (j + 1) • (shiftedCLM S μ ^ j) x) = x := by
  let N : E →L[𝕜] E := μ⁻¹ • shiftedCLM S μ
  have htel : (1 : E →L[𝕜] E) - N ^ k = (μ⁻¹ • S) * ∑ j ∈ Finset.range k, N ^ j := by
    have hsub : (1 : E →L[𝕜] E) - N = μ⁻¹ • S := by
      ext v; simp [N, shiftedCLM_apply, smul_sub, smul_smul, hμ]
    have hcomm : Commute (∑ j ∈ Finset.range k, N ^ j) ((1 : E →L[𝕜] E) - N) :=
      Commute.sum_left _ _ _ fun j _ ↦
        ((Commute.one_right N).sub_right (Commute.refl N)).pow_left j
    rw [← geom_sum_mul_neg N k, hcomm.eq, hsub]
  have hx0 : (N ^ k) x = 0 := by
    dsimp only [N]; rw [smul_pow, smul_apply, mem_iteratedKernel_iff.mp hx, smul_zero]
  have heval := DFunLike.congr_fun htel x
  rw [sub_apply, one_apply_eq_self, hx0, sub_zero, mul_apply_eq_comp, smul_apply] at heval
  calc
    S (∑ j ∈ Finset.range k, (μ⁻¹) ^ (j + 1) • (shiftedCLM S μ ^ j) x)
        = S (μ⁻¹ • ((∑ j ∈ Finset.range k, N ^ j) x)) := by
          congr 1; rw [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [N]; rw [smul_pow, smul_apply, pow_succ', mul_smul]
    _ = x := (map_smul S _ _).trans heval.symm

private lemma mem_iteratedKernel_geom_sum {S : E →L[𝕜] E} (μ : 𝕜) (k : ℕ) {x : E}
    (hx : x ∈ iteratedKernel S μ k) :
    (∑ j ∈ Finset.range k, (μ⁻¹) ^ (j + 1) • (shiftedCLM S μ ^ j) x) ∈ iteratedKernel S μ k := by
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [mem_iteratedKernel_iff] at hx ⊢
  rw [← mul_apply_eq_comp, ← pow_add, add_comm, pow_add, mul_apply_eq_comp, hx, map_zero]

private lemma eq_zero_of_apply_eq_zero_of_mem_iteratedKernel_comp {A : F →L[𝕜] E} {B : E →L[𝕜] F}
    {μ : 𝕜} (hμ : μ ≠ 0) {k : ℕ} {x : E} (hx : x ∈ iteratedKernel (A.comp B) μ k) (hBx : B x = 0) :
    x = 0 := by
  have hpow_zero (j : ℕ) : (shiftedCLM (A.comp B) μ ^ j) x = μ ^ j • x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, shiftedCLM_apply, comp_apply, hBx,
        map_zero, sub_zero, smul_smul, mul_comm, ← pow_succ']
  have h0 : μ ^ k • x = 0 := by rw [← hpow_zero k, mem_iteratedKernel_iff.mp hx]
  exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero k hμ)

/-- For `A : F →L[𝕜] E`, `B : E →L[𝕜] F`, `μ ≠ 0`, and `k : ℕ`, restriction of `B` defines an
explicit `𝕜`-linear isomorphism `iteratedKernel (A.comp B) μ k ≃ₗ[𝕜] iteratedKernel (B.comp A) μ k`
with polynomial inverse `y ↦ A (∑_{j < k} μ^{-(j+1)} (μ • 1 - B.comp A)^j y)`. -/
noncomputable def iteratedKernelCompEquiv (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0)
    (k : ℕ) :
    iteratedKernel (A.comp B) μ k ≃ₗ[𝕜] iteratedKernel (B.comp A) μ k where
  toFun x := ⟨B x.1, mapsTo_iteratedKernel_comp A B μ k x.2⟩
  invFun y := ⟨A (∑ j ∈ Finset.range k, (μ⁻¹) ^ (j + 1) • (shiftedCLM (B.comp A) μ ^ j) y.1),
    mapsTo_iteratedKernel_comp B A μ k (mem_iteratedKernel_geom_sum μ k y.2)⟩
  map_add' x y := Subtype.ext (map_add B x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul B c x.1)
  left_inv x := Subtype.ext <| by
    have hinv := comp_geom_sum_shiftedCLM hμ k x.2
    rw [comp_apply] at hinv
    have hsum : (∑ j ∈ Finset.range k, (μ⁻¹) ^ (j + 1) • (shiftedCLM (B.comp A) μ ^ j) (B x.1)) =
        B (∑ j ∈ Finset.range k, (μ⁻¹) ^ (j + 1) • (shiftedCLM (A.comp B) μ ^ j) x.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← comp_apply (shiftedCLM (B.comp A) μ ^ j) B x.1,
        ← comp_shiftedCLM_pow A B μ j, comp_apply]
    exact (congrArg A hsum).trans hinv
  right_inv y := Subtype.ext (comp_geom_sum_shiftedCLM hμ k y.2)

@[simp]
theorem iteratedKernelCompEquiv_apply_coe (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0)
    (k : ℕ) (x : iteratedKernel (A.comp B) μ k) :
    (iteratedKernelCompEquiv A B hμ k x : F) = B x := by rfl

@[simp]
theorem iteratedKernelCompEquiv_symm_apply_coe (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜}
    (hμ : μ ≠ 0) (k : ℕ) (y : iteratedKernel (B.comp A) μ k) :
    ((iteratedKernelCompEquiv A B hμ k).symm y : E) =
      A (∑ j ∈ Finset.range k, (μ⁻¹) ^ (j + 1) • (shiftedCLM (B.comp A) μ ^ j) y) := by rfl

/-- For `A : F →L[𝕜] E`, `B : E →L[𝕜] F`, and `μ ≠ 0`, every iterated kernel of `A.comp B` and
`B.comp A` at `μ` has equal `finrank`. -/
theorem finrank_iteratedKernel_comp_comm (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0)
    (k : ℕ) :
    Module.finrank 𝕜 (iteratedKernel (A.comp B) μ k) =
      Module.finrank 𝕜 (iteratedKernel (B.comp A) μ k) :=
  (iteratedKernelCompEquiv A B hμ k).finrank_eq

/-- For `A : F →L[𝕜] E`, `B : E →L[𝕜] F`, and `μ ≠ 0`, `A.comp B` has Riesz ascent `α` at `μ` if
and only if `B.comp A` has Riesz ascent `α` at `μ`. -/
theorem hasAscent_comp_comm_iff (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0) (α : ℕ) :
    HasAscent (A.comp B) μ α ↔ HasAscent (B.comp A) μ α := by
  have heq_iff (k : ℕ) :
      iteratedKernel (A.comp B) μ (k + 1) = iteratedKernel (A.comp B) μ k ↔
        iteratedKernel (B.comp A) μ (k + 1) = iteratedKernel (B.comp A) μ k := by
    refine ⟨fun h ↦ le_antisymm (fun y hy ↦ ?_) (iteratedKernel_mono _ _ (Nat.le_succ k)),
      fun h ↦ le_antisymm (fun x hx ↦ ?_) (iteratedKernel_mono _ _ (Nat.le_succ k))⟩
    · obtain ⟨⟨x, hx1⟩, hxy⟩ := (iteratedKernelCompEquiv A B hμ (k + 1)).surjective ⟨y, hy⟩
      have hBx : B x = y := congrArg Subtype.val hxy
      exact hBx ▸ mapsTo_iteratedKernel_comp A B μ k (h ▸ hx1)
    · obtain ⟨⟨y, hy1⟩, hyx⟩ := (iteratedKernelCompEquiv B A hμ (k + 1)).surjective ⟨x, hx⟩
      have hAy : A y = x := congrArg Subtype.val hyx
      exact hAy ▸ mapsTo_iteratedKernel_comp B A μ k (h ▸ hy1)
  rw [hasAscent_iff, hasAscent_iff, heq_iff α]
  exact and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ not_congr (heq_iff k)

/-- For `A : F →L[𝕜] E`, `B : E →L[𝕜] F`, and `μ ≠ 0`, `A.comp B` and `B.comp A` have equal
algebraic multiplicities at every order `α`. -/
theorem algebraicMultiplicity_comp_comm (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0)
    (α : ℕ) :
    algebraicMultiplicity (A.comp B) μ α = algebraicMultiplicity (B.comp A) μ α :=
  finrank_iteratedKernel_comp_comm A B hμ α

/-- For `A : F →L[𝕜] E`, `B : E →L[𝕜] F`, and `μ ≠ 0`, restriction of `B` defines a canonical
`𝕜`-linear isomorphism between `Module.End.maxGenEigenspace (A.comp B).toLinearMap μ` and
`Module.End.maxGenEigenspace (B.comp A).toLinearMap μ` (with no compactness assumption). -/
noncomputable def maxGenEigenspaceCompEquiv (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.End.maxGenEigenspace (A.comp B).toLinearMap μ ≃ₗ[𝕜]
      Module.End.maxGenEigenspace (B.comp A).toLinearMap μ :=
  LinearEquiv.ofBijective
    ((B : E →ₗ[𝕜] F).restrict fun x hx ↦ by
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
      have hk' : x ∈ iteratedKernel (A.comp B) μ k := by
        rw [iteratedKernel_eq_genEigenspace, Module.End.mem_genEigenspace_nat]; exact hk
      have hBk := mapsTo_iteratedKernel_comp A B μ k hk'
      rw [iteratedKernel_eq_genEigenspace, Module.End.mem_genEigenspace_nat] at hBk
      exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, hBk⟩)
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
      apply Subtype.ext
      have hsub : x - y ∈ Module.End.maxGenEigenspace (A.comp B).toLinearMap μ :=
        Submodule.sub_mem _ hx hy
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hsub
      have hk' : x - y ∈ iteratedKernel (A.comp B) μ k := by
        rw [iteratedKernel_eq_genEigenspace, Module.End.mem_genEigenspace_nat]; exact hk
      have hval : B x = B y := congrArg Subtype.val hxy
      have hBxy : B (x - y) = 0 := by rw [map_sub, hval, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_apply_eq_zero_of_mem_iteratedKernel_comp hμ hk' hBxy),
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
      have hk' : y ∈ iteratedKernel (B.comp A) μ k := by
        rw [iteratedKernel_eq_genEigenspace, Module.End.mem_genEigenspace_nat]; exact hk
      obtain ⟨⟨x, hx⟩, hxy⟩ := (iteratedKernelCompEquiv A B hμ k).surjective ⟨y, hk'⟩
      have hBx : B x = y := congrArg Subtype.val hxy
      rw [iteratedKernel_eq_genEigenspace, Module.End.mem_genEigenspace_nat] at hx
      exact ⟨⟨x, (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, hx⟩⟩, Subtype.ext hBx⟩⟩

theorem maxGenEigenspaceCompEquiv_apply_coe (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0)
    (x : Module.End.maxGenEigenspace (A.comp B).toLinearMap μ) :
    (maxGenEigenspaceCompEquiv A B hμ x : F) = B x := by rfl

/-- Order-free algebraic-multiplicity invariance of operator products: for `A : F →L[𝕜] E`,
`B : E →L[𝕜] F`, and `μ ≠ 0`, `Module.End.maxGenEigenspace (A.comp B).toLinearMap μ` and
`Module.End.maxGenEigenspace (B.comp A).toLinearMap μ` have equal `finrank`. -/
theorem finrank_maxGenEigenspace_comp_comm (A : F →L[𝕜] E) (B : E →L[𝕜] F) {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (Module.End.maxGenEigenspace (A.comp B).toLinearMap μ) =
      Module.finrank 𝕜 (Module.End.maxGenEigenspace (B.comp A).toLinearMap μ) :=
  (maxGenEigenspaceCompEquiv A B hμ).finrank_eq

end DifferentSpaces

section SameSpaceSpectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a finite-dimensional normed space `E` over a complete nontrivially normed field `𝕜`,
`spectrum 𝕜 (A.comp B) = spectrum 𝕜 (B.comp A)` for all `A, B : E →L[𝕜] E`. -/
theorem spectrum_comp_comm_of_finiteDimensional [FiniteDimensional 𝕜 E] (A B : E →L[𝕜] E) :
    spectrum 𝕜 (A.comp B) = spectrum 𝕜 (B.comp A) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hnonzero := spectrum_sdiff_zero_comp_comm A B
  have hzero : (0 : 𝕜) ∈ spectrum 𝕜 (A.comp B) ↔ (0 : 𝕜) ∈ spectrum 𝕜 (B.comp A) := by
    rw [spectrum.zero_mem_iff, spectrum.zero_mem_iff, isUnit_iff_isUnit_toLinearMap,
      isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det,
      LinearMap.isUnit_iff_isUnit_det, toLinearMap_comp, toLinearMap_comp, LinearMap.det_comp,
      LinearMap.det_comp, mul_comm]
  ext μ
  by_cases hμ : μ = 0
  · subst hμ; exact hzero
  · simpa [hμ] using congrArg (μ ∈ ·) hnonzero

/-- On a normed space `E` over a complete nontrivially normed field `𝕜`, if both `A.comp B` and
`B.comp A` are compact (in particular if `A` or `B` is compact), then
`spectrum 𝕜 (A.comp B) = spectrum 𝕜 (B.comp A)`. -/
theorem spectrum_comp_comm_of_isCompactOperator {A B : E →L[𝕜] E}
    (hAB : IsCompactOperator (A.comp B)) (hBA : IsCompactOperator (B.comp A)) :
    spectrum 𝕜 (A.comp B) = spectrum 𝕜 (B.comp A) := by
  by_cases hfin : FiniteDimensional 𝕜 E
  · exact spectrum_comp_comm_of_finiteDimensional A B
  · have h0AB := zero_mem_spectrum_of_infiniteDimensional_of_isCompactOperator hfin hAB
    have h0BA := zero_mem_spectrum_of_infiniteDimensional_of_isCompactOperator hfin hBA
    have hnonzero := spectrum_sdiff_zero_comp_comm A B
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; exact ⟨fun _ ↦ h0BA, fun _ ↦ h0AB⟩
    · simpa [hμ] using congrArg (μ ∈ ·) hnonzero

end SameSpaceSpectrum

end ProductCommutation

/-! ### Section 4: Dense-range intertwiners and compatible Banach intersections -/

section DenseIntertwine

private lemma intertwine_shiftedCLM_pow {𝕜 E F : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : F →ₗ[𝕜] E} {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) (μ : 𝕜) (k : ℕ) (x : F) :
    (shiftedCLM T_E μ ^ k) (ι x) = ι ((shiftedCLM T_F μ ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, shiftedCLM_apply,
      shiftedCLM_apply, map_sub, map_smul, ih, hcomm]

private lemma range_pow_sub_smul_eq_range_shiftedCLM {𝕜 G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (T : G →L[𝕜] G) (μ : 𝕜) (n : ℕ) :
    LinearMap.range (((T - μ • 1 : G →L[𝕜] G) : G →ₗ[𝕜] G) ^ n) =
      LinearMap.range ((shiftedCLM T μ ^ n : G →L[𝕜] G) : G →ₗ[𝕜] G) := by
  have hneg : ((T - μ • 1 : G →L[𝕜] G) : G →ₗ[𝕜] G) = (-1 : 𝕜) • (shiftedCLM T μ : G →ₗ[𝕜] G) := by
    ext x; simp [shiftedCLM_apply, sub_eq_add_neg, add_comm]
  rw [hneg, smul_pow, LinearMap.range_smul _ _ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)),
    ← toLinearMap_pow]

/-- A linear map intertwining two operators maps every iterated kernel of `T_F` into the
corresponding iterated kernel of `T_E`. -/
theorem mapsTo_iteratedKernel_of_intertwine {𝕜 E F : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : F →ₗ[𝕜] E} {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) (μ : 𝕜) (k : ℕ) {u : F}
    (hu : u ∈ iteratedKernel T_F μ k) : ι u ∈ iteratedKernel T_E μ k := by
  rw [mem_iteratedKernel_iff] at hu ⊢
  rw [intertwine_shiftedCLM_pow hcomm μ k u, hu, map_zero]

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem bijective_restrict_iteratedKernel_of_intertwine_denseRange {ι : F →ₗ[𝕜] E}
    (hinj : Function.Injective ι) (hdense : Dense (Set.range ι)) {T_E : E →L[𝕜] E}
    {T_F : F →L[𝕜] F} (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) {μ : 𝕜} (hμ : μ ≠ 0) (k : ℕ) :
    Function.Bijective
      (ι.restrict fun _ hu ↦ mapsTo_iteratedKernel_of_intertwine hcomm μ k hu) := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  refine ⟨fun ⟨x, _⟩ ⟨y, _⟩ hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy)), fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨pE, hpE, hcE⟩ := hTE.exists_stable_ker_range_pow_sub_smul hμ
  obtain ⟨pF, hpF, hcF⟩ := hTF.exists_stable_ker_range_pow_sub_smul hμ
  let m : ℕ := max (max pE pF) k
  have hpEm : pE ≤ m := (le_max_left pE pF).trans (le_max_left _ k)
  have hpFm : pF ≤ m := (le_max_right pE pF).trans (le_max_left _ k)
  let ME := LinearMap.ker (((T_E - μ • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ m)
  let NE := LinearMap.range (((T_E - μ • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ m)
  let MF := LinearMap.ker (((T_F - μ • 1 : F →L[𝕜] F) : F →ₗ[𝕜] F) ^ m)
  let NF := LinearMap.range (((T_F - μ • 1 : F →L[𝕜] F) : F →ₗ[𝕜] F) ^ m)
  have hcEm : ME.IsTopCompl NE := by
    dsimp only [ME, NE]; rw [(hpE m hpEm).1, (hpE m hpEm).2]; exact hcE
  have hcFm : MF.IsTopCompl NF := by
    dsimp only [MF, NF]; rw [(hpF m hpFm).1, (hpF m hpFm).2]; exact hcF
  have hME_eq : ME = iteratedKernel T_E μ m := ker_pow_sub_smul_eq_iteratedKernel T_E μ m
  have hMF_eq : MF = iteratedKernel T_F μ m := ker_pow_sub_smul_eq_iteratedKernel T_F μ m
  have _ : FiniteDimensional 𝕜 ME :=
    hME_eq ▸ finiteDimensional_iteratedKernel_of_isCompactOperator hTE hμ m
  let W : Submodule 𝕜 E := MF.map ι
  have hW_le : W ≤ ME := by
    rintro _ ⟨u, hu, rfl⟩; rw [hME_eq]; rw [hMF_eq] at hu
    exact mapsTo_iteratedKernel_of_intertwine hcomm μ m hu
  have _ : FiniteDimensional 𝕜 W :=
    Module.Finite.of_injective (Submodule.inclusion hW_le) (Submodule.inclusion_injective hW_le)
  let P : E →L[𝕜] E := ME.projectionL NE hcEm
  have hrange_sub : Set.range ι ⊆ P ⁻¹' (W : Set E) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
      (hcFm.isCompl.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ MF ⊔ NF)
    rw [Set.mem_preimage, map_add, map_add]
    have hιu_W : ι u ∈ W := Submodule.mem_map_of_mem hu
    have hιv_NE : ι v ∈ NE := by
      dsimp only [NE, NF] at hv ⊢; rw [range_pow_sub_smul_eq_range_shiftedCLM] at hv ⊢
      obtain ⟨w, rfl⟩ := hv; exact ⟨ι w, intertwine_shiftedCLM_pow hcomm μ m w⟩
    rw [Submodule.projectionL_apply_left hcEm ⟨ι u, hW_le hιu_W⟩,
      Submodule.projectionL_apply_eq_zero_of_mem_right hcEm hιv_NE, add_zero]
    exact hιu_W
  have huniv : P ⁻¹' (W : Set E) = Set.univ := Set.eq_univ_of_subset
    (closure_minimal hrange_sub (W.isClosed_of_finiteDimensional.preimage P.continuous))
    hdense.closure_eq
  have hy_ME : y ∈ ME := hME_eq ▸ iteratedKernel_mono T_E μ (le_max_right _ k) hy
  have hmem : y ∈ P ⁻¹' (W : Set E) := huniv.symm ▸ Set.mem_univ y
  rw [Set.mem_preimage, Submodule.projectionL_apply_left hcEm ⟨y, hy_ME⟩] at hmem
  obtain ⟨u, _, rfl⟩ := hmem
  refine ⟨⟨u, ?_⟩, rfl⟩
  rw [mem_iteratedKernel_iff] at hy ⊢
  rw [intertwine_shiftedCLM_pow hcomm μ k u] at hy
  exact hinj (hy.trans (map_zero ι).symm)

/-- If `ι : F →ₗ[𝕜] E` is an injective linear map with dense range intertwining compact operators
`T_F : F →L[𝕜] F` and `T_E : E →L[𝕜] E` on Banach spaces, then for every `μ ≠ 0` and `k : ℕ`,
restriction of `ι` defines a `𝕜`-linear isomorphism
`iteratedKernel T_F μ k ≃ₗ[𝕜] iteratedKernel T_E μ k`. -/
noncomputable def iteratedKernelIntertwineEquiv {ι : F →ₗ[𝕜] E} (hinj : Function.Injective ι)
    (hdense : Dense (Set.range ι)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) {μ : 𝕜} (hμ : μ ≠ 0) (k : ℕ) :
    iteratedKernel T_F μ k ≃ₗ[𝕜] iteratedKernel T_E μ k :=
  LinearEquiv.ofBijective (ι.restrict fun _ hu ↦ mapsTo_iteratedKernel_of_intertwine hcomm μ k hu)
    (bijective_restrict_iteratedKernel_of_intertwine_denseRange hinj hdense hTE hTF hcomm hμ k)

@[simp]
theorem iteratedKernelIntertwineEquiv_apply_coe {ι : F →ₗ[𝕜] E} (hinj : Function.Injective ι)
    (hdense : Dense (Set.range ι)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) {μ : 𝕜} (hμ : μ ≠ 0) (k : ℕ)
    (u : iteratedKernel T_F μ k) :
    (iteratedKernelIntertwineEquiv hinj hdense hTE hTF hcomm hμ k u : E) = ι u := by rfl

@[simp]
theorem map_iteratedKernelIntertwineEquiv_symm_coe {ι : F →ₗ[𝕜] E} (hinj : Function.Injective ι)
    (hdense : Dense (Set.range ι)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) {μ : 𝕜} (hμ : μ ≠ 0) (k : ℕ)
    (y : iteratedKernel T_E μ k) :
    ι ((iteratedKernelIntertwineEquiv hinj hdense hTE hTF hcomm hμ k).symm y : F) = y :=
  congrArg Subtype.val
    ((iteratedKernelIntertwineEquiv hinj hdense hTE hTF hcomm hμ k).apply_symm_apply y)

/-- Under an injective dense-range linear intertwiner between compact operators on Banach spaces,
all nonzero iterated kernels have equal `finrank`. -/
theorem finrank_iteratedKernel_eq_of_intertwine_denseRange {ι : F →ₗ[𝕜] E}
    (hinj : Function.Injective ι) (hdense : Dense (Set.range ι)) {T_E : E →L[𝕜] E}
    {T_F : F →L[𝕜] F} (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) {μ : 𝕜} (hμ : μ ≠ 0) (k : ℕ) :
    Module.finrank 𝕜 (iteratedKernel T_E μ k) = Module.finrank 𝕜 (iteratedKernel T_F μ k) :=
  (iteratedKernelIntertwineEquiv hinj hdense hTE hTF hcomm hμ k).finrank_eq.symm

/-- Under an injective dense-range linear intertwiner between compact operators on Banach spaces,
Riesz ascents at `μ ≠ 0` coincide. -/
theorem hasAscent_iff_of_intertwine_denseRange {ι : F →ₗ[𝕜] E} (hinj : Function.Injective ι)
    (hdense : Dense (Set.range ι)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) {μ : 𝕜} (hμ : μ ≠ 0) (α : ℕ) :
    HasAscent T_E μ α ↔ HasAscent T_F μ α := by
  have heq_iff (k : ℕ) :
      iteratedKernel T_E μ (k + 1) = iteratedKernel T_E μ k ↔
        iteratedKernel T_F μ (k + 1) = iteratedKernel T_F μ k := by
    refine ⟨fun h ↦ le_antisymm (fun u hu ↦ ?_) (iteratedKernel_mono _ _ (Nat.le_succ k)),
      fun h ↦ le_antisymm (fun y hy ↦ ?_) (iteratedKernel_mono _ _ (Nat.le_succ k))⟩
    · rw [mem_iteratedKernel_iff] at hu ⊢
      have hιu := mapsTo_iteratedKernel_of_intertwine hcomm μ (k + 1) hu
      have hιu' : (shiftedCLM T_E μ ^ k) (ι u) = 0 := mem_iteratedKernel_iff.mp (h ▸ hιu)
      rw [intertwine_shiftedCLM_pow hcomm μ k u] at hιu'
      exact hinj (hιu'.trans (map_zero ι).symm)
    · obtain ⟨⟨u, hu1⟩, huy⟩ :=
        (iteratedKernelIntertwineEquiv hinj hdense hTE hTF hcomm hμ (k + 1)).surjective ⟨y, hy⟩
      have hιu : ι u = y := congrArg Subtype.val huy
      exact hιu ▸ mapsTo_iteratedKernel_of_intertwine hcomm μ k (h ▸ hu1)
  rw [hasAscent_iff, hasAscent_iff, heq_iff α]
  exact and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ not_congr (heq_iff k)

/-- Under an injective dense-range linear intertwiner between compact operators on Banach spaces,
algebraic multiplicities at `μ ≠ 0` coincide at every order `α`. -/
theorem algebraicMultiplicity_eq_of_intertwine_denseRange {ι : F →ₗ[𝕜] E}
    (hinj : Function.Injective ι) (hdense : Dense (Set.range ι)) {T_E : E →L[𝕜] E}
    {T_F : F →L[𝕜] F} (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) {μ : 𝕜} (hμ : μ ≠ 0) (α : ℕ) :
    algebraicMultiplicity T_E μ α = algebraicMultiplicity T_F μ α :=
  finrank_iteratedKernel_eq_of_intertwine_denseRange hinj hdense hTE hTF hcomm hμ α

/-- Order-free algebraic-multiplicity invariance under an injective dense-range linear intertwiner
between compact operators on Banach spaces (`μ ≠ 0`). -/
theorem finrank_maxGenEigenspace_eq_of_intertwine_denseRange {ι : F →ₗ[𝕜] E}
    (hinj : Function.Injective ι) (hdense : Dense (Set.range ι)) {T_E : E →L[𝕜] E}
    {T_F : F →L[𝕜] F} (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (Module.End.maxGenEigenspace T_E.toLinearMap μ) =
      Module.finrank 𝕜 (Module.End.maxGenEigenspace T_F.toLinearMap μ) := by
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hTF hμ
  rw [((hasAscent_iff_of_intertwine_denseRange hinj hdense hTE hTF hcomm hμ α).mpr hα
        ).finrank_maxGenEigenspace_eq_algebraicMultiplicity,
    hα.finrank_maxGenEigenspace_eq_algebraicMultiplicity,
    algebraicMultiplicity_eq_of_intertwine_denseRange hinj hdense hTE hTF hcomm hμ α]

end DenseIntertwine

end ContinuousLinearMap

/-! ### Section 4b: Banach intersection of embedded normed spaces and consistent operators -/

private lemma norm_pow_restrictScalars_eq {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (T : G →L[𝕜] G) (n : ℕ) :
    let _ : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ 𝕜 G
    ‖(T.restrictScalars ℝ) ^ n‖ = ‖T ^ n‖ := by
  let _ : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ 𝕜 G
  have hcoe : ⇑((T.restrictScalars ℝ) ^ n) = ⇑(T ^ n) := by
    induction n with
    | zero => rfl
    | succ n ih => ext x; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [hcoe]; exact (T ^ n).le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [← hcoe]; exact ((T.restrictScalars ℝ) ^ n).le_opNorm x)

/-- For compact operators intertwined by an injective `𝕜`-linear map with dense range on real or
complex Banach spaces (`[IsRCLikeNormedField 𝕜]`), the Gelfand spectral radii coincide. -/
theorem ContinuousLinearMap.gelfandRadius_eq_of_intertwine_denseRange_of_isRCLikeNormedField
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {ι : F →ₗ[𝕜] E} (hinj : Function.Injective ι) (hdense : Dense (Set.range ι))
    {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F} (hTE : IsCompactOperator T_E)
    (hTF : IsCompactOperator T_F) (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) :
    gelfandRadius T_E = gelfandRadius T_F := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  rw [← gelfandRadius_eq_of_norm_pow_eq (norm_pow_restrictScalars_eq T_E),
    ← gelfandRadius_eq_of_norm_pow_eq (norm_pow_restrictScalars_eq T_F)]
  exact ContinuousLinearMap.gelfandRadius_eq_of_intertwine_denseRange (ι := ι.restrictScalars ℝ)
    hinj hdense hTE hTF hcomm

/-- The Banach intersection `{(x, y) ∈ E × F : ιE x = ιF y}` of two spaces embedded into an
ambient space `X`, defined as a distinct type carrying the sum norm `‖u.fst‖ + ‖u.snd‖`. -/
@[expose]
def BanachIntersection {𝕜 E F X : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (ιE : E →L[𝕜] X) (ιF : F →L[𝕜] X) : Type _ :=
  {p : E × F // ιE p.1 = ιF p.2}

namespace BanachIntersection

section Basic

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  {ιE : E →L[𝕜] X} {ιF : F →L[𝕜] X}

/-- First coordinate in `E` of an element of `BanachIntersection ιE ιF`. -/
@[expose] def fst (u : BanachIntersection ιE ιF) : E := u.1.1

/-- Second coordinate in `F` of an element of `BanachIntersection ιE ιF`. -/
@[expose] def snd (u : BanachIntersection ιE ιF) : F := u.1.2

/-- Construct an element of `BanachIntersection ιE ιF` from `x : E`, `y : F`, and `ιE x = ιF y`. -/
@[expose] def mk (x : E) (y : F) (h : ιE x = ιF y) : BanachIntersection ιE ιF := ⟨(x, y), h⟩

/-- Compatibility equation `ιE u.fst = ιF u.snd` in `X`. -/
theorem map_fst_eq_map_snd (u : BanachIntersection ιE ιF) : ιE u.fst = ιF u.snd := u.2

/-- Extensionality of elements in `BanachIntersection ιE ιF` by their two coordinates. -/
@[ext] theorem ext {u v : BanachIntersection ιE ιF} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) :
    u = v := Subtype.ext (Prod.ext h1 h2)

@[simp] theorem fst_mk (x : E) (y : F) (h : ιE x = ιF y) : (mk x y h).fst = x := rfl

@[simp] theorem snd_mk (x : E) (y : F) (h : ιE x = ιF y) : (mk x y h).snd = y := rfl

/-- Additive commutative group structure on `BanachIntersection ιE ιF`. -/
instance instAddCommGroup : AddCommGroup (BanachIntersection ιE ιF) where
  zero := mk 0 0 (by simp)
  add u v := mk (u.fst + v.fst) (u.snd + v.snd)
    (by rw [map_add, map_add, u.map_fst_eq_map_snd, v.map_fst_eq_map_snd])
  neg u := mk (-u.fst) (-u.snd) (by rw [map_neg, map_neg, u.map_fst_eq_map_snd])
  sub u v := mk (u.fst - v.fst) (u.snd - v.snd)
    (by rw [map_sub, map_sub, u.map_fst_eq_map_snd, v.map_fst_eq_map_snd])
  nsmul n u := mk (n • u.fst) (n • u.snd) (by rw [map_nsmul, map_nsmul, u.map_fst_eq_map_snd])
  zsmul n u := mk (n • u.fst) (n • u.snd) (by rw [map_zsmul, map_zsmul, u.map_fst_eq_map_snd])
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)

@[simp] theorem fst_zero : (0 : BanachIntersection ιE ιF).fst = 0 := rfl

@[simp] theorem snd_zero : (0 : BanachIntersection ιE ιF).snd = 0 := rfl

@[simp] theorem fst_add (u v : BanachIntersection ιE ιF) : (u + v).fst = u.fst + v.fst := rfl

@[simp] theorem snd_add (u v : BanachIntersection ιE ιF) : (u + v).snd = u.snd + v.snd := rfl

@[simp] theorem fst_neg (u : BanachIntersection ιE ιF) : (-u).fst = -u.fst := rfl

@[simp] theorem snd_neg (u : BanachIntersection ιE ιF) : (-u).snd = -u.snd := rfl

@[simp] theorem fst_sub (u v : BanachIntersection ιE ιF) : (u - v).fst = u.fst - v.fst := rfl

@[simp] theorem snd_sub (u v : BanachIntersection ιE ιF) : (u - v).snd = u.snd - v.snd := rfl

/-- `𝕜`-module structure on `BanachIntersection ιE ιF`. -/
instance instModule : Module 𝕜 (BanachIntersection ιE ιF) where
  smul c u := mk (c • u.fst) (c • u.snd) (by rw [map_smul, map_smul, u.map_fst_eq_map_snd])
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)

@[simp] theorem fst_smul (c : 𝕜) (u : BanachIntersection ιE ιF) : (c • u).fst = c • u.fst := rfl

@[simp] theorem snd_smul (c : 𝕜) (u : BanachIntersection ιE ιF) : (c • u).snd = c • u.snd := rfl

/-- The sum norm `‖u‖ = ‖u.fst‖ + ‖u.snd‖` on `BanachIntersection ιE ιF`. -/
instance instNorm : Norm (BanachIntersection ιE ιF) where norm u := ‖u.fst‖ + ‖u.snd‖

/-- Definitional formula for the sum norm on `BanachIntersection ιE ιF`. -/
theorem norm_def (u : BanachIntersection ιE ιF) : ‖u‖ = ‖u.fst‖ + ‖u.snd‖ := rfl

/-- The `E`-norm of the first coordinate is bounded by the intersection norm. -/
theorem norm_fst_le (u : BanachIntersection ιE ιF) : ‖u.fst‖ ≤ ‖u‖ :=
  le_add_of_nonneg_right (norm_nonneg u.snd)

/-- The `F`-norm of the second coordinate is bounded by the intersection norm. -/
theorem norm_snd_le (u : BanachIntersection ιE ιF) : ‖u.snd‖ ≤ ‖u‖ :=
  le_add_of_nonneg_left (norm_nonneg u.fst)

/-- `NormedSpace.Core` witness for the sum norm on `BanachIntersection ιE ιF`. -/
lemma normedSpaceCore : NormedSpace.Core 𝕜 (BanachIntersection ιE ιF) where
  norm_nonneg u := add_nonneg (norm_nonneg u.fst) (norm_nonneg u.snd)
  norm_eq_zero_iff u := by
    rw [norm_def, add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _), norm_eq_zero,
      norm_eq_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ ext h1 h2, fun h ↦ by rw [h]; exact ⟨fst_zero, snd_zero⟩⟩
  norm_smul c u := by rw [norm_def, norm_def, fst_smul, snd_smul, norm_smul, norm_smul, mul_add]
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def, fst_add, snd_add]
    linarith [norm_add_le u.fst v.fst, norm_add_le u.snd v.snd]

/-- Normed additive group structure on `BanachIntersection ιE ιF` with the sum norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BanachIntersection ιE ιF) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Normed `𝕜`-vector space structure on `BanachIntersection ιE ιF`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (BanachIntersection ιE ιF) :=
  NormedSpace.ofCore normedSpaceCore

/-- Continuous linear projection `BanachIntersection ιE ιF →L[𝕜] E`. -/
noncomputable def fstCLM (ιE : E →L[𝕜] X) (ιF : F →L[𝕜] X) : BanachIntersection ιE ιF →L[𝕜] E :=
  LinearMap.mkContinuous ({ toFun := fst, map_add' := fst_add, map_smul' := fst_smul } :
      BanachIntersection ιE ιF →ₗ[𝕜] E) 1 fun u ↦ by
    change ‖u.fst‖ ≤ 1 * ‖u‖; simpa only [one_mul] using norm_fst_le u

/-- Continuous linear projection `BanachIntersection ιE ιF →L[𝕜] F`. -/
noncomputable def sndCLM (ιE : E →L[𝕜] X) (ιF : F →L[𝕜] X) : BanachIntersection ιE ιF →L[𝕜] F :=
  LinearMap.mkContinuous ({ toFun := snd, map_add' := snd_add, map_smul' := snd_smul } :
      BanachIntersection ιE ιF →ₗ[𝕜] F) 1 fun u ↦ by
    change ‖u.snd‖ ≤ 1 * ‖u‖; simpa only [one_mul] using norm_snd_le u

@[simp] theorem fstCLM_apply (u : BanachIntersection ιE ιF) : fstCLM ιE ιF u = u.fst := by rfl

@[simp] theorem sndCLM_apply (u : BanachIntersection ιE ιF) : sndCLM ιE ιF u = u.snd := by rfl

/-- The first-coordinate projection `fstCLM ιE ιF` has operator norm at most `1`. -/
theorem norm_fstCLM_le_one : ‖fstCLM ιE ιF‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun u ↦ by
    change ‖u.fst‖ ≤ 1 * ‖u‖; simpa only [one_mul] using norm_fst_le u

/-- The second-coordinate projection `sndCLM ιE ιF` has operator norm at most `1`. -/
theorem norm_sndCLM_le_one : ‖sndCLM ιE ιF‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun u ↦ by
    change ‖u.snd‖ ≤ 1 * ‖u‖; simpa only [one_mul] using norm_snd_le u

/-- If `ιF` is injective, then `fstCLM ιE ιF` is injective. -/
theorem fstCLM_injective (hinjF : Function.Injective ιF) : Function.Injective (fstCLM ιE ιF) :=
  fun u v h ↦ ext h <| hinjF <| by
    rw [← u.map_fst_eq_map_snd, ← v.map_fst_eq_map_snd]; exact congrArg ιE h

/-- If `ιE` is injective, then `sndCLM ιE ιF` is injective. -/
theorem sndCLM_injective (hinjE : Function.Injective ιE) : Function.Injective (sndCLM ιE ιF) :=
  fun u v h ↦ ext (hinjE <| by
    rw [u.map_fst_eq_map_snd, v.map_fst_eq_map_snd]; exact congrArg ιF h) h

/-- When `E` and `F` are Banach spaces and `X` is Hausdorff (`T2Space X`), `BanachIntersection`
is a Banach space under the sum norm. -/
instance instCompleteSpace [CompleteSpace E] [CompleteSpace F] [T2Space X] :
    CompleteSpace (BanachIntersection ιE ιF) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((fstCLM ιE ιF).lipschitzWith.cauchySeq_comp hu)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((sndCLM ιE ιF).lipschitzWith.cauchySeq_comp hu)
  have hE : Tendsto (fun n ↦ ιE (u n).fst) atTop (𝓝 (ιE x)) := (ιE.continuous.tendsto x).comp hx
  have hF : Tendsto (fun n ↦ ιF (u n).snd) atTop (𝓝 (ιF y)) := (ιF.continuous.tendsto y).comp hy
  have heq : (fun n ↦ ιE (u n).fst) = fun n ↦ ιF (u n).snd :=
    funext fun n ↦ (u n).map_fst_eq_map_snd
  have hxy : ιE x = ιF y := tendsto_nhds_unique (heq ▸ hE) hF
  refine ⟨mk x y hxy, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : (fun n ↦ ‖u n - mk x y hxy‖) = fun n ↦ ‖(u n).fst - x‖ + ‖(u n).snd - y‖ :=
    funext fun _ ↦ by simp [norm_def]
  rw [hnorm, ← add_zero (0 : ℝ)]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hx).add (tendsto_iff_norm_sub_tendsto_zero.mp hy)

end Basic

section ConsistentOperators

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] {ιE : E →L[𝕜] X} {ιF : F →L[𝕜] X}

/-- Underlying linear map on `BanachIntersection ιE ιF` induced by consistent operators `T_E` and
`T_F`. -/
@[expose] def linearMapOfConsistent (T_E : E →L[𝕜] E) (T_F : F →L[𝕜] F)
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd)) :
    BanachIntersection ιE ιF →ₗ[𝕜] BanachIntersection ιE ιF where
  toFun u := mk (T_E u.fst) (T_F u.snd) (hcons u)
  map_add' u v := ext (map_add T_E u.fst v.fst) (map_add T_F u.snd v.snd)
  map_smul' c u := ext (map_smul T_E c u.fst) (map_smul T_F c u.snd)

/-- Sequential closedness of the graph of `linearMapOfConsistent T_E T_F hcons`. -/
theorem seqClosedGraph_linearMapOfConsistent (T_E : E →L[𝕜] E) (T_F : F →L[𝕜] F)
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (u : ℕ → BanachIntersection ιE ιF) (v w : BanachIntersection ιE ιF)
    (hu : Tendsto u atTop (𝓝 v))
    (hw : Tendsto (linearMapOfConsistent T_E T_F hcons ∘ u) atTop (𝓝 w)) :
    w = linearMapOfConsistent T_E T_F hcons v :=
  ext (tendsto_nhds_unique (((fstCLM ιE ιF).continuous.tendsto w).comp hw)
        ((T_E.continuous.tendsto v.fst).comp (((fstCLM ιE ιF).continuous.tendsto v).comp hu)))
    (tendsto_nhds_unique (((sndCLM ιE ιF).continuous.tendsto w).comp hw)
        ((T_F.continuous.tendsto v.snd).comp (((sndCLM ιE ιF).continuous.tendsto v).comp hu)))

variable [CompleteSpace E] [CompleteSpace F] [T2Space X]

/-- Continuous linear operator on `BanachIntersection ιE ιF` induced by consistent bounded
operators `T_E : E →L[𝕜] E` and `T_F : F →L[𝕜] F`, constructed via the closed graph theorem. -/
noncomputable def clmOfConsistent (T_E : E →L[𝕜] E) (T_F : F →L[𝕜] F)
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd)) :
    BanachIntersection ιE ιF →L[𝕜] BanachIntersection ιE ιF :=
  ContinuousLinearMap.ofSeqClosedGraph (seqClosedGraph_linearMapOfConsistent T_E T_F hcons)

@[simp] theorem fst_clmOfConsistent (T_E : E →L[𝕜] E) (T_F : F →L[𝕜] F)
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (u : BanachIntersection ιE ιF) : (clmOfConsistent T_E T_F hcons u).fst = T_E u.fst := by rfl

@[simp] theorem snd_clmOfConsistent (T_E : E →L[𝕜] E) (T_F : F →L[𝕜] F)
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (u : BanachIntersection ιE ιF) : (clmOfConsistent T_E T_F hcons u).snd = T_F u.snd := by rfl

/-- The induced operator `clmOfConsistent T_E T_F hcons` has norm bounded by `max ‖T_E‖ ‖T_F‖`. -/
theorem norm_clmOfConsistent_le (T_E : E →L[𝕜] E) (T_F : F →L[𝕜] F)
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd)) :
    ‖clmOfConsistent T_E T_F hcons‖ ≤ max ‖T_E‖ ‖T_F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg T_E)) fun u ↦ by
    rw [norm_def, fst_clmOfConsistent, snd_clmOfConsistent, norm_def, mul_add]
    exact add_le_add ((T_E.le_opNorm u.fst).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((T_F.le_opNorm u.snd).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

variable [IsRCLikeNormedField 𝕜]

/-- On compatible Banach spaces (`DenseRange (fstCLM ιE ιF)` and `DenseRange (sndCLM ιE ιF)`),
consistent compact operators `T_E` and `T_F` whose induced operator on `BanachIntersection ιE ιF`
is compact have identical nonzero spectra. -/
theorem spectrum_sdiff_zero_eq_of_consistent (hinjE : Function.Injective ιE)
    (hinjF : Function.Injective ιF) (hdenseE : DenseRange (fstCLM ιE ιF))
    (hdenseF : DenseRange (sndCLM ιE ιF)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hTI : IsCompactOperator (clmOfConsistent T_E T_F hcons)) :
    spectrum 𝕜 T_E \ {0} = spectrum 𝕜 T_F \ {0} :=
  (ContinuousLinearMap.spectrum_sdiff_zero_eq_of_intertwine_denseRange
    (ι := (fstCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] E)) (fstCLM_injective hinjF) hdenseE
    hTE hTI fun _ ↦ rfl).trans
  (ContinuousLinearMap.spectrum_sdiff_zero_eq_of_intertwine_denseRange
    (ι := (sndCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] F)) (sndCLM_injective hinjE) hdenseF
    hTF hTI fun _ ↦ rfl).symm

/-- On compatible infinite-dimensional Banach spaces, consistent compact operators `T_E` and `T_F`
whose induced operator on `BanachIntersection ιE ιF` is compact have identical full spectra. -/
theorem spectrum_eq_of_consistent_infiniteDimensional (hinjE : Function.Injective ιE)
    (hinjF : Function.Injective ιF) (hdenseE : DenseRange (fstCLM ιE ιF))
    (hdenseF : DenseRange (sndCLM ιE ιF)) (hinfE : ¬ FiniteDimensional 𝕜 E)
    (hinfF : ¬ FiniteDimensional 𝕜 F) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hTI : IsCompactOperator (clmOfConsistent T_E T_F hcons)) :
    spectrum 𝕜 T_E = spectrum 𝕜 T_F := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have h0E :=
    ContinuousLinearMap.zero_mem_spectrum_of_infiniteDimensional_of_isCompactOperator hinfE hTE
  have h0F :=
    ContinuousLinearMap.zero_mem_spectrum_of_infiniteDimensional_of_isCompactOperator hinfF hTF
  have hnonzero :=
    spectrum_sdiff_zero_eq_of_consistent hinjE hinjF hdenseE hdenseF hcons hTE hTF hTI
  ext μ
  by_cases hμ : μ = 0
  · subst hμ; exact ⟨fun _ ↦ h0F, fun _ ↦ h0E⟩
  · simpa [hμ] using congrArg (μ ∈ ·) hnonzero

/-- On compatible finite-dimensional spaces, consistent operators `T_E` and `T_F` have identical
full spectra. -/
theorem spectrum_eq_of_consistent_finiteDimensional [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (hinjE : Function.Injective ιE) (hinjF : Function.Injective ιF)
    (hdenseE : DenseRange (fstCLM ιE ιF)) (hdenseF : DenseRange (sndCLM ιE ιF))
    (T_E : E →L[𝕜] E) (T_F : F →L[𝕜] F)
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd)) :
    spectrum 𝕜 T_E = spectrum 𝕜 T_F := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let fE : BanachIntersection ιE ιF →ₗ[𝕜] E := fstCLM ιE ιF
  let fF : BanachIntersection ιE ιF →ₗ[𝕜] F := sndCLM ιE ιF
  have hsurjE : Function.Surjective fE := LinearMap.range_eq_top.mp <| SetLike.ext' <|
    Set.eq_univ_of_subset (closure_minimal Subset.rfl
      (LinearMap.range fE).isClosed_of_finiteDimensional) hdenseE.closure_eq
  have hsurjF : Function.Surjective fF := LinearMap.range_eq_top.mp <| SetLike.ext' <|
    Set.eq_univ_of_subset (closure_minimal Subset.rfl
      (LinearMap.range fF).isClosed_of_finiteDimensional) hdenseF.closure_eq
  have _ : FiniteDimensional 𝕜 (BanachIntersection ιE ιF) :=
    Module.Finite.of_injective fE (fstCLM_injective hinjF)
  let eE : BanachIntersection ιE ιF ≃L[𝕜] E :=
    (LinearEquiv.ofBijective fE ⟨fstCLM_injective hinjF, hsurjE⟩).toContinuousLinearEquiv
  let eF : BanachIntersection ιE ιF ≃L[𝕜] F :=
    (LinearEquiv.ofBijective fF ⟨sndCLM_injective hinjE, hsurjF⟩).toContinuousLinearEquiv
  let TI := clmOfConsistent T_E T_F hcons
  have hconjE : eE.conjContinuousAlgEquiv TI = T_E := by
    ext x; obtain ⟨u, rfl⟩ := eE.surjective x
    change eE (TI (eE.symm (eE u))) = T_E (eE u); rw [eE.symm_apply_apply]; rfl
  have hconjF : eF.conjContinuousAlgEquiv TI = T_F := by
    ext y; obtain ⟨u, rfl⟩ := eF.surjective y
    change eF (TI (eF.symm (eF u))) = T_F (eF u); rw [eF.symm_apply_apply]; rfl
  rw [← hconjE, ← hconjF, ← ContinuousAlgEquiv.coe_toAlgEquiv,
    ← ContinuousAlgEquiv.coe_toAlgEquiv, AlgEquiv.spectrum_eq, AlgEquiv.spectrum_eq]

/-- On compatible Banach spaces, consistent compact operators `T_E` and `T_F` whose induced
operator on `BanachIntersection ιE ιF` is compact have identical Gelfand spectral radii. -/
theorem gelfandRadius_eq_of_consistent (hinjE : Function.Injective ιE)
    (hinjF : Function.Injective ιF) (hdenseE : DenseRange (fstCLM ιE ιF))
    (hdenseF : DenseRange (sndCLM ιE ιF)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hTI : IsCompactOperator (clmOfConsistent T_E T_F hcons)) :
    gelfandRadius T_E = gelfandRadius T_F :=
  (ContinuousLinearMap.gelfandRadius_eq_of_intertwine_denseRange_of_isRCLikeNormedField
    (ι := (fstCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] E)) (fstCLM_injective hinjF) hdenseE
    hTE hTI fun _ ↦ rfl).trans
  (ContinuousLinearMap.gelfandRadius_eq_of_intertwine_denseRange_of_isRCLikeNormedField
    (ι := (sndCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] F)) (sndCLM_injective hinjE) hdenseF
    hTF hTI fun _ ↦ rfl).symm

/-- On compatible Banach spaces, consistent compact operators `T_E` and `T_F` whose induced
operator on `BanachIntersection ιE ιF` is compact have identical Riesz ascents at every `μ ≠ 0`. -/
theorem hasAscent_iff_of_consistent (hinjE : Function.Injective ιE)
    (hinjF : Function.Injective ιF) (hdenseE : DenseRange (fstCLM ιE ιF))
    (hdenseF : DenseRange (sndCLM ιE ιF)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hTI : IsCompactOperator (clmOfConsistent T_E T_F hcons)) {μ : 𝕜} (hμ : μ ≠ 0) (α : ℕ) :
    ContinuousLinearMap.HasAscent T_E μ α ↔ ContinuousLinearMap.HasAscent T_F μ α :=
  (ContinuousLinearMap.hasAscent_iff_of_intertwine_denseRange
    (ι := (fstCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] E)) (fstCLM_injective hinjF) hdenseE
    hTE hTI (fun _ ↦ rfl) hμ α).trans
  (ContinuousLinearMap.hasAscent_iff_of_intertwine_denseRange
    (ι := (sndCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] F)) (sndCLM_injective hinjE) hdenseF
    hTF hTI (fun _ ↦ rfl) hμ α).symm

/-- On compatible Banach spaces, consistent compact operators `T_E` and `T_F` whose induced
operator on `BanachIntersection ιE ιF` is compact have identical algebraic multiplicities at every
`μ ≠ 0` and order `α`. -/
theorem algebraicMultiplicity_eq_of_consistent (hinjE : Function.Injective ιE)
    (hinjF : Function.Injective ιF) (hdenseE : DenseRange (fstCLM ιE ιF))
    (hdenseF : DenseRange (sndCLM ιE ιF)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hTI : IsCompactOperator (clmOfConsistent T_E T_F hcons)) {μ : 𝕜} (hμ : μ ≠ 0) (α : ℕ) :
    ContinuousLinearMap.algebraicMultiplicity T_E μ α =
      ContinuousLinearMap.algebraicMultiplicity T_F μ α :=
  (ContinuousLinearMap.algebraicMultiplicity_eq_of_intertwine_denseRange
    (ι := (fstCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] E)) (fstCLM_injective hinjF) hdenseE
    hTE hTI (fun _ ↦ rfl) hμ α).trans
  (ContinuousLinearMap.algebraicMultiplicity_eq_of_intertwine_denseRange
    (ι := (sndCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] F)) (sndCLM_injective hinjE) hdenseF
    hTF hTI (fun _ ↦ rfl) hμ α).symm

/-- Order-free algebraic-multiplicity invariance (`Module.finrank` of `Module.End.maxGenEigenspace`)
for consistent compact operators on compatible Banach spaces at every `μ ≠ 0`. -/
theorem finrank_maxGenEigenspace_eq_of_consistent (hinjE : Function.Injective ιE)
    (hinjF : Function.Injective ιF) (hdenseE : DenseRange (fstCLM ιE ιF))
    (hdenseF : DenseRange (sndCLM ιE ιF)) {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F}
    (hcons : ∀ u : BanachIntersection ιE ιF, ιE (T_E u.fst) = ιF (T_F u.snd))
    (hTE : IsCompactOperator T_E) (hTF : IsCompactOperator T_F)
    (hTI : IsCompactOperator (clmOfConsistent T_E T_F hcons)) {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (Module.End.maxGenEigenspace T_E.toLinearMap μ) =
      Module.finrank 𝕜 (Module.End.maxGenEigenspace T_F.toLinearMap μ) :=
  (ContinuousLinearMap.finrank_maxGenEigenspace_eq_of_intertwine_denseRange
    (ι := (fstCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] E)) (fstCLM_injective hinjF) hdenseE
    hTE hTI (fun _ ↦ rfl) hμ).trans
  (ContinuousLinearMap.finrank_maxGenEigenspace_eq_of_intertwine_denseRange
    (ι := (sndCLM ιE ιF : BanachIntersection ιE ιF →ₗ[𝕜] F)) (sndCLM_injective hinjE) hdenseF
    hTF hTI (fun _ ↦ rfl) hμ).symm

end ConsistentOperators

end BanachIntersection

/-! ### Section 5: Concrete two-dimensional witnesses and sharpness counterexamples -/

namespace ContinuousLinearMap

section Witnesses

private noncomputable def fin2DiagCLM (a b : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![a * v 0, b * v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma norm_fin2DiagCLM_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    ‖fin2DiagCLM a b‖ = b := by
  refine le_antisymm (opNorm_le_bound _ hb fun v ↦ ?_) ?_
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hb (norm_nonneg v))).mpr fun i ↦ ?_
    fin_cases i
    · change |a * v 0| ≤ b * ‖v‖; rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul hab (norm_le_pi_norm v 0) (abs_nonneg _) hb
    · change |b * v 1| ≤ b * ‖v‖; rw [abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v 1) hb
  · let e1 : Fin 2 → ℝ := ![0, 1]
    have he1 : ‖e1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> simp [e1]
    have happly : ‖fin2DiagCLM a b e1‖ = b :=
      le_antisymm ((pi_norm_le_iff_of_nonneg hb).mpr fun i ↦ by
          fin_cases i <;> simp [fin2DiagCLM, e1, abs_of_nonneg hb, hb])
        (by simpa [fin2DiagCLM, e1, abs_of_nonneg hb] using norm_le_pi_norm (fin2DiagCLM a b e1) 1)
    exact happly.symm.trans_le <| ((fin2DiagCLM a b).le_opNorm e1).trans <|
      (mul_le_mul_of_nonneg_left he1 (norm_nonneg _)).trans_eq (mul_one _)

private lemma gelfandRadius_fin2DiagCLM {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    gelfandRadius (fin2DiagCLM a b) = b := by
  have hpow (n : ℕ) : fin2DiagCLM a b ^ n = fin2DiagCLM (a ^ n) (b ^ n) := by
    induction n with
    | zero => ext v i; fin_cases i <;> simp [fin2DiagCLM]
    | succ n ih =>
      rw [pow_succ', mul_def, ih]; ext v i; fin_cases i <;> simp [fin2DiagCLM, pow_succ'] <;> ring
  refine tendsto_nhds_unique (tendsto_gelfandRadius (fin2DiagCLM a b))
    ((tendsto_const_nhds (x := b)).congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [hpow n, norm_fin2DiagCLM_of_nonneg (pow_nonneg ha n) (pow_nonneg hb.le n)
    (pow_le_pow_left₀ ha hab n), ← Real.rpow_natCast b n,
    ← Real.rpow_mul hb.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

/-- Concrete `[Nontrivial]` witness on `Fin 2 → ℝ` for positive-operator spectral radius
monotonicity: `B = diag(1, 2)` and `A = diag(3, 4)` satisfy `0 ≤ B ≤ A` on the nonnegative cone
with `gelfandRadius B = 2 ≤ 4 = gelfandRadius A`. -/
theorem positive_gelfandRadius_fin2_witness :
    ∃ B A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      (∀ x : Fin 2 → ℝ, 0 ≤ x → 0 ≤ B x ∧ B x ≤ A x) ∧
      gelfandRadius B = 2 ∧ gelfandRadius A = 4 ∧ gelfandRadius B < gelfandRadius A := by
  have hB := gelfandRadius_fin2DiagCLM zero_le_one (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hA := gelfandRadius_fin2DiagCLM (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 4)
    (by norm_num)
  refine ⟨fin2DiagCLM 1 2, fin2DiagCLM 3 4, fun x hx ↦ ?_, hB, hA, by linarith⟩
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  exact ⟨fun i ↦ by fin_cases i <;> simp [fin2DiagCLM] <;> linarith,
    fun i ↦ by fin_cases i <;> simp [fin2DiagCLM] <;> linarith⟩

/-- Sharpness counterexample on `Fin 2 → ℝ`: dropping `0 ≤ B` in
`gelfandRadius_le_of_nonneg_and_le` fails, as `B = -2 • 1` and `A = 0` satisfy `B x ≤ A x` for
all `0 ≤ x`, yet `gelfandRadius B = 2 > 0 = gelfandRadius A`. -/
theorem nonpositive_gelfandRadius_counterexample_fin2 :
    ∃ B A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      (∀ x : Fin 2 → ℝ, 0 ≤ x → B x ≤ A x) ∧
      gelfandRadius B = 2 ∧ gelfandRadius A = 0 ∧ gelfandRadius A < gelfandRadius B := by
  let B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (-2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
  let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := 0
  have hB : gelfandRadius B = 2 := by rw [gelfandRadius_smul, gelfandRadius_one]; norm_num
  refine ⟨B, A, fun x hx i ↦ ?_, hB, gelfandRadius_zero, by rw [hB, gelfandRadius_zero]; norm_num⟩
  have hxi : 0 ≤ x i := hx i
  simp only [B, A, smul_apply, one_apply_eq_self, zero_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul]
  linarith

/-- Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` for transpose and complexified
transpose invariance on the non-diagonalizable `2 × 2` Jordan block `jordanOpFin2 2`: both `J`
and `precomp ℝ J` (as well as `(precomp ℝ J).complexify`) have Riesz ascent `2`, geometric
multiplicity `1`, and algebraic multiplicity `2` at `μ = 2`. -/
theorem jordan_precomp_and_comp_comm_fin2_witness :
    let J := jordanOpFin2 2
    HasAscent J 2 2 ∧
      HasAscent (precomp ℝ J : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] _) 2 2 ∧
      HasAscent ((precomp ℝ J : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] _).complexify) 2 2 ∧
      algebraicMultiplicity (precomp ℝ J : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] _) 2 1 =
        1 ∧
      algebraicMultiplicity (precomp ℝ J : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] _) 2 2 =
        2 ∧
      Module.finrank ℝ (Module.End.maxGenEigenspace
        (precomp ℝ J : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] _).toLinearMap 2) = 2 := by
  intro J
  have hcpt : IsCompactOperator J := isCompactOperator_jordanOpFin2 2
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h2C : (2 : ℂ) ≠ 0 := by norm_num
  have hasc : HasAscent J 2 2 := hasAscent_jordanOpFin2 2
  have hker2 : iteratedKernel J 2 2 = ⊤ := by
    ext x
    rw [mem_iteratedKernel_iff, show shiftedCLM J 2 ^ 2 = 0 from shiftedCLM_jordanOpFin2_sq 2]
    simp
  have hm2 : algebraicMultiplicity J 2 2 = 2 := by
    rw [algebraicMultiplicity_def, hker2, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  have hm1 : algebraicMultiplicity J 2 1 = 1 := by
    have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hcpt h2 2
    have h0_lt := Submodule.finrank_lt_finrank_of_lt (hasc.2 0 (by omega))
    have h1_lt := Submodule.finrank_lt_finrank_of_lt (hasc.2 1 (by omega))
    rw [iteratedKernel_zero, finrank_bot, Nat.zero_add] at h0_lt
    rw [← algebraicMultiplicity_def J 2 2, hm2] at h1_lt; rw [algebraicMultiplicity_def]; omega
  have hasc_C : HasAscent J.complexify 2 2 := by
    have hkerC (k : ℕ) : Module.finrank ℂ (iteratedKernel J.complexify 2 k) =
        Module.finrank ℝ (iteratedKernel J 2 k) := by
      rw [iteratedKernel_eq_genEigenspace, iteratedKernel_eq_genEigenspace]
      simpa using finrank_genEigenspace_complexify_ofReal J 2 k
    have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hcpt.complexify h2C
    have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hcpt h2
    have hstep (k : ℕ) : iteratedKernel J.complexify 2 (k + 1) = iteratedKernel J.complexify 2 k ↔
        iteratedKernel J 2 (k + 1) = iteratedKernel J 2 k :=
      ⟨fun h ↦ (Submodule.eq_of_le_of_finrank_eq (iteratedKernel_mono J 2 (Nat.le_succ k))
          (by rw [← hkerC k, ← hkerC (k + 1), h])).symm,
       fun h ↦ (Submodule.eq_of_le_of_finrank_eq
          (iteratedKernel_mono J.complexify 2 (Nat.le_succ k))
          (by rw [hkerC k, hkerC (k + 1), h])).symm⟩
    rw [hasAscent_iff] at hasc ⊢
    exact ⟨(hstep 2).mpr hasc.1, fun k hk ↦ mt (hstep k).mp (hasc.2 k hk)⟩
  exact ⟨hasc, (hasAscent_precomp_iff hcpt h2 2).mpr hasc,
    (hasAscent_complexify_precomp_iff hcpt h2C 2).mpr hasc_C,
    (algebraicMultiplicity_precomp hcpt h2 1).trans hm1,
    (algebraicMultiplicity_precomp hcpt h2 2).trans hm2,
    (finrank_maxGenEigenspace_precomp hcpt h2).trans
      (hasc.finrank_maxGenEigenspace_eq_algebraicMultiplicity.trans hm2)⟩

/-- Sharpness counterexample for `algebraicMultiplicity_comp_comm` and
`spectrum_sdiff_zero_comp_comm` at `μ = 0` between spaces of different dimensions: for
`A : ℝ →L[ℝ] (Fin 2 → ℝ)`, `A t = ![t, 0]`, and `B : (Fin 2 → ℝ) →L[ℝ] ℝ`, `B v = v 0`, we have
`0 ∈ spectrum ℝ (A.comp B)` and `algebraicMultiplicity (A.comp B) 0 1 = 1`, whereas
`0 ∉ spectrum ℝ (B.comp A)` and `algebraicMultiplicity (B.comp A) 0 1 = 0`. -/
theorem comp_comm_zero_multiplicity_counterexample_fin2 :
    ∃ (A : ℝ →L[ℝ] (Fin 2 → ℝ)) (B : (Fin 2 → ℝ) →L[ℝ] ℝ),
      (0 : ℝ) ∈ spectrum ℝ (A.comp B) ∧ (0 : ℝ) ∉ spectrum ℝ (B.comp A) ∧
      algebraicMultiplicity (A.comp B) 0 1 = 1 ∧ algebraicMultiplicity (B.comp A) 0 1 = 0 := by
  let A : ℝ →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ ![t, 0], map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  let B : (Fin 2 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hBA : B.comp A = 1 := by ext; simp [A, B]
  have h0_not_BA : (0 : ℝ) ∉ spectrum ℝ (B.comp A) := by
    rw [hBA, spectrum.zero_mem_iff]; exact not_not.mpr isUnit_one
  have h0_AB : (0 : ℝ) ∈ spectrum ℝ (A.comp B) := by
    rw [spectrum.zero_mem_iff]; rintro ⟨u, hu⟩
    let e1 : Fin 2 → ℝ := ![0, 1]
    have he1_ker : (A.comp B) e1 = 0 := by ext i; fin_cases i <;> simp [A, B, e1]
    have h := congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ f e1 1) u.inv_mul
    rw [hu, mul_apply_eq_comp, he1_ker, map_zero] at h; simp [e1] at h
  have hker_BA : iteratedKernel (B.comp A) 0 1 = ⊥ := by
    rw [hBA]; ext t; simp [mem_iteratedKernel_iff, shiftedCLM_apply]
  have hker_AB : iteratedKernel (A.comp B) 0 1 = Submodule.span ℝ {![0, (1 : ℝ)]} := by
    ext v
    rw [mem_iteratedKernel_iff, pow_one, shiftedCLM_apply, zero_smul, zero_sub, neg_eq_zero,
      Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by ext i; fin_cases i <;> simp [A, B]⟩
    have hv0 : v 0 = 0 := by simpa [A, B] using congrArg (fun f : Fin 2 → ℝ ↦ f 0) hv
    exact ⟨v 1, by ext i; fin_cases i <;> simp [hv0]⟩
  exact ⟨A, B, h0_AB, h0_not_BA,
    by rw [algebraicMultiplicity_def, hker_AB, finrank_span_singleton]
       exact fun h0 ↦ by simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 1) h0,
    by rw [algebraicMultiplicity_def, hker_BA, finrank_bot]⟩

end Witnesses

end ContinuousLinearMap

end
