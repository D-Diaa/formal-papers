module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import PaperLib.Analysis.NormaloidOperator.Basic

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Binormal Operators, Reducing-Subspace Block Calculus, and Scalar Toeplitz Binormality

Foundational theory of binormal bounded linear operators (`T† * T` commuting with `T * T†`),
unitary invariance of binormality and reducibility, reducing-subspace and `2 × 2` / `ℓ²` block
criteria for normality and binormality, and scalar Toeplitz binormality on boundary Hardy space
`TauCeti.HardySpace` (`H²(𝕋)`), proved under standard Lean axioms.

## Main definitions

- `PaperLib.ContinuousLinearMap.IsBinormal`: a bounded operator `T : H →L[𝕜] H` is binormal when
  `T† * T` and `T * T†` commute.
- `PaperLib.Submodule.orthogonalSplitEquiv`: canonical linear isometric equivalence
  `H ≃ₗᵢ[𝕜] WithLp 2 (↥M × ↥Mᗮ)` induced by an orthogonal projection onto `M`.
- `PaperLib.BlockToeplitz.IsBoundedType`: essentially bounded symbols `φ ∈ L∞(𝕋)` representable as
  a ratio `φ₁ / φ₂` of bounded analytic multipliers in `hardyMultiplierAlgebra` (`φ₂ ≠ 0`).

## Main results

- **Binormal operators & conjugation invariance**:
  `PaperLib.ContinuousLinearMap.isBinormal_def`, `PaperLib.ContinuousLinearMap.isBinormal_iff`,
  `PaperLib.IsStarNormal.isBinormal`, `PaperLib.ContinuousLinearMap.IsQuasinormal.isBinormal`,
  `PaperLib.ContinuousLinearMap.isBinormal_adjoint_iff`,
  `PaperLib.ContinuousLinearMap.isBinormal_conj_iff`,
  `PaperLib.ContinuousLinearMap.isBinormal_unitaryConj_iff`.
- **Reducing subspaces & block criteria**:
  `PaperLib.Submodule.starProjection_comp_linearIsometryEquiv`,
  `PaperLib.Submodule.orthogonal_map_linearIsometryEquiv`,
  `PaperLib.Submodule.isReducing_map_conj_iff`,
  `PaperLib.Submodule.isReducing_map_unitaryConj_iff`,
  `PaperLib.ContinuousLinearMap.isReducibleOperator_conj_iff`,
  `PaperLib.ContinuousLinearMap.isReducibleOperator_unitaryConj_iff`,
  `PaperLib.Submodule.orthogonalSplitEquiv_def`,
  `PaperLib.Submodule.orthogonalSplitEquiv_apply`,
  `PaperLib.Submodule.orthogonalSplitEquiv_symm_apply`,
  `PaperLib.Submodule.isReducing_iff_blockOp_offDiag_zero`,
  `PaperLib.ContinuousLinearMap.isReducing_mapsTo`,
  `PaperLib.ContinuousLinearMap.isReducing_orthogonal_mapsTo`,
  `PaperLib.ContinuousLinearMap.conj_orthogonalSplitEquiv_of_isReducing`,
  `PaperLib.ContinuousLinearMap.isBinormal_blockOp_iff`,
  `PaperLib.ContinuousLinearMap.isStarNormal_blockOp_iff`,
  `PaperLib.ContinuousLinearMap.isBinormal_blockOp_diag_iff`,
  `PaperLib.ContinuousLinearMap.isBinormal_iff_restrict_of_isReducing`,
  `PaperLib.ContinuousLinearMap.isBinormal_lp_mapCLM_iff`.
- **Scalar Toeplitz binormality & bounded type**:
  `PaperLib.BlockToeplitz.isBinormal_toeplitz_iff_isSelfAdjoint`,
  `PaperLib.BlockToeplitz.isBinormal_toeplitz_smul_of_isInnerMultiplier`,
  `PaperLib.BlockToeplitz.isBinormal_toeplitz_star_smul_of_isInnerMultiplier`,
  `PaperLib.BlockToeplitz.isBinormal_toeplitz_iff_isStarNormal_of_trigPoly`,
  `PaperLib.BlockToeplitz.isBoundedType_def`, `PaperLib.BlockToeplitz.isBoundedType_iff`,
  `PaperLib.BlockToeplitz.ae_ne_zero_of_mem_hardyMultiplierAlgebra`,
  `PaperLib.BlockToeplitz.isBoundedType_iff_ae_div`,
  `PaperLib.BlockToeplitz.isBoundedType_of_mem_hardyMultiplierAlgebra`,
  `PaperLib.BlockToeplitz.isBoundedType_fourierLp`, `PaperLib.BlockToeplitz.IsBoundedType.add`,
  `PaperLib.BlockToeplitz.IsBoundedType.mul`, `PaperLib.BlockToeplitz.IsBoundedType.smul`.
- **Concrete shift & Toeplitz examples**: `PaperLib.ContinuousLinearMap.isBinormal_shift2Op`,
  `PaperLib.ContinuousLinearMap.not_isStarNormal_shift2Op_block`,
  `PaperLib.BlockToeplitz.not_isBinormal_toeplitz_fourier_add`.

## References

- A. Brown, *The Unitary Equivalence of Binormal Operators*, American Journal of Mathematics
  (1954), `doi:10.2307/2372582`.
- S. L. Campbell, *Linear Operators for which $T^*T$ and $TT^*$ Commute*, Proceedings of the
  American Mathematical Society (1972), `doi:10.2307/2037922`.
- A. Brown and P. R. Halmos, *Algebraic Properties of Toeplitz Operators*, Journal für die reine
  und angewandte Mathematik (1964), `doi:10.1515/crll.1964.213.89`.
- A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 2006,
  `doi:10.1007/3-540-32436-4`.

## Tags

binormal operator, reducing subspace, block operator, Toeplitz operator, Hardy space, bounded type
-/

public section
noncomputable section

open Filter MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace lp Topology

/-! ### Section 1: Binormal Operators and Conjugation Invariance -/

namespace PaperLib

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section Binormal

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- A bounded linear operator `T : H →L[𝕜] H` is *binormal* if `T† * T` commutes with
`T * T†`. -/
@[expose] def IsBinormal (T : H →L[𝕜] H) : Prop :=
  Commute (T.adjoint * T) (T * T.adjoint)

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.IsBinormal`. -/
theorem isBinormal_def (T : H →L[𝕜] H) :
    IsBinormal T = Commute (T.adjoint * T) (T * T.adjoint) := rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsBinormal`. -/
@[simp, grind =]
theorem isBinormal_iff (T : H →L[𝕜] H) :
    IsBinormal T ↔ Commute (T.adjoint * T) (T * T.adjoint) := Iff.rfl

end Binormal

end ContinuousLinearMap

namespace IsStarNormal

section Binormal

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every normal bounded linear operator is binormal. -/
theorem isBinormal {T : H →L[𝕜] H} (hT : _root_.IsStarNormal T) :
    PaperLib.ContinuousLinearMap.IsBinormal T := by
  rw [PaperLib.ContinuousLinearMap.isBinormal_iff, show T.adjoint * T = T * T.adjoint by
    simpa [_root_.ContinuousLinearMap.star_eq_adjoint] using hT.star_comm_self.eq]

end Binormal

end IsStarNormal

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap
open PaperLib.LinearIsometryEquiv (unitaryConj unitaryConj_apply)

section Binormal

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Every quasinormal operator is binormal. -/
theorem IsQuasinormal.isBinormal {T : H →L[𝕜] H} (hT : T.IsQuasinormal) : IsBinormal T := by
  have h1 : Commute (T.adjoint * T) T := ((isQuasinormal_iff T).mp hT).symm
  have h2 : Commute (T.adjoint * T) T.adjoint := by
    rw [Commute, SemiconjBy, ← star_eq_adjoint]
    have hstar : star (T * (star T * T)) = star ((star T * T) * T) := congrArg star h1.symm.eq
    simpa [star_mul, mul_assoc] using hstar
  exact (isBinormal_iff T).mpr (h1.mul_right h2)

/-- An operator is binormal if and only if its adjoint is binormal. -/
theorem isBinormal_adjoint_iff (T : H →L[𝕜] H) : IsBinormal T.adjoint ↔ IsBinormal T := by
  rw [isBinormal_iff, isBinormal_iff, adjoint_adjoint]
  exact Commute.symm_iff

private lemma conj_eq_conjStarAlgEquiv (U : H ≃ₗᵢ[𝕜] K) (T : H →L[𝕜] H) :
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap = U.conjStarAlgEquiv T := by
  ext y
  rfl

/-- Linear isometric conjugation preserves and reflects binormality over any `RCLike` field. -/
theorem isBinormal_conj_iff (U : H ≃ₗᵢ[𝕜] K) (T : H →L[𝕜] H) :
    IsBinormal (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap) ↔ IsBinormal T := by
  rw [conj_eq_conjStarAlgEquiv, isBinormal_iff, isBinormal_iff]
  have hadj : (U.conjStarAlgEquiv T).adjoint = U.conjStarAlgEquiv T.adjoint := by
    rw [← star_eq_adjoint, ← star_eq_adjoint]
    exact (map_star U.conjStarAlgEquiv T).symm
  simp only [hadj, Commute, SemiconjBy, ← map_mul]
  exact U.conjStarAlgEquiv.injective.eq_iff

end Binormal

section UnitaryConjBinormal

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Unitary conjugation `unitaryConj U T` preserves and reflects binormality on complex Hilbert
spaces. -/
theorem isBinormal_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    IsBinormal (unitaryConj U T) ↔ IsBinormal T := by
  have h : unitaryConj U T = U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext y
    simp [unitaryConj_apply]
  rw [h]
  exact isBinormal_conj_iff U T

end UnitaryConjBinormal

end ContinuousLinearMap

/-! ### Section 2: Reducing-Subspace Calculus and Block Criteria -/

namespace Submodule

open _root_.Submodule

section ProjectionAndReducing

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- Linear isometric equivalences intertwine orthogonal projections onto a subspace and its
image. -/
theorem starProjection_comp_linearIsometryEquiv (M : Submodule 𝕜 H) (U : H ≃ₗᵢ[𝕜] K)
    [M.HasOrthogonalProjection] [(M.map U.toLinearMap).HasOrthogonalProjection] :
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L M.starProjection =
      (M.map U.toLinearMap).starProjection ∘L U.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hinst : (M.map U.toLinearIsometry.toLinearMap).HasOrthogonalProjection := ‹_›
  ext x
  exact U.toLinearIsometry.map_starProjection M x

/-- The orthogonal complement of the image of `M` under a linear isometric equivalence `U` equals
the image of `Mᗮ` under `U`. -/
theorem orthogonal_map_linearIsometryEquiv (M : Submodule 𝕜 H) (U : H ≃ₗᵢ[𝕜] K) :
    (M.map U.toLinearMap)ᗮ = Mᗮ.map U.toLinearMap := by
  ext y
  rw [mem_orthogonal, _root_.Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨U.symm y, ?_, U.apply_symm_apply y⟩, ?_⟩
  · rw [mem_orthogonal]
    intro x hx
    rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]
    exact hy (U x) (_root_.Submodule.mem_map_of_mem hx)
  · rintro ⟨x, hx, rfl⟩ z hz
    obtain ⟨w, hw, rfl⟩ := _root_.Submodule.mem_map.mp hz
    change ⟪U w, U x⟫_𝕜 = 0
    rw [U.inner_map_map]
    exact (mem_orthogonal M x).mp hx w hw

private lemma mapsTo_map_conj_iff (N : Submodule 𝕜 H) (U : H ≃ₗᵢ[𝕜] K) (T : H →L[𝕜] H) :
    (∀ y ∈ N.map U.toLinearMap,
      (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap) y ∈ N.map U.toLinearMap) ↔
      ∀ x ∈ N, T x ∈ N := by
  constructor
  · intro h x hx
    have hx' := h (U x) (mem_map_of_mem hx)
    obtain ⟨w, hw, hweq⟩ := mem_map.mp hx'
    have heq : T x = w := U.injective (by simpa using hweq.symm)
    simpa [heq] using hw
  · rintro h _ ⟨x, hx, rfl⟩
    exact ⟨T x, h x hx, by simp⟩

/-- A subspace `M` reduces `T` if and only if `M.map U.toLinearMap` reduces the `U`-conjugate of
`T`. -/
theorem isReducing_map_conj_iff (M : Submodule 𝕜 H) (U : H ≃ₗᵢ[𝕜] K) (T : H →L[𝕜] H) :
    (M.map U.toLinearMap).IsReducing
        ((U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap : K →L[𝕜] K) : Module.End 𝕜 K) ↔
      M.IsReducing (T : Module.End 𝕜 H) := by
  rw [isReducing_iff, isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem, orthogonal_map_linearIsometryEquiv]
  exact and_congr (mapsTo_map_conj_iff M U T) (mapsTo_map_conj_iff Mᗮ U T)

end ProjectionAndReducing

section UnitaryConjReducing

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Complex unitary conjugation preserves reducing subspaces via `Submodule.map`. -/
theorem isReducing_map_unitaryConj_iff (M : Submodule ℂ H) (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    (M.map U.toLinearMap).IsReducing
        ((PaperLib.LinearIsometryEquiv.unitaryConj U T : K →L[ℂ] K) : Module.End ℂ K) ↔
      M.IsReducing (T : Module.End ℂ H) := by
  have h : PaperLib.LinearIsometryEquiv.unitaryConj U T =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext y
    simp [PaperLib.LinearIsometryEquiv.unitaryConj_apply]
  rw [h]
  exact isReducing_map_conj_iff M U T

end UnitaryConjReducing

section OrthogonalSplit

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Canonical linear isometric equivalence `H ≃ₗᵢ[𝕜] WithLp 2 (M × Mᗮ)` for any submodule `M`
admitting an orthogonal projection. -/
@[expose] def orthogonalSplitEquiv (M : Submodule 𝕜 H) [M.HasOrthogonalProjection] :
    H ≃ₗᵢ[𝕜] WithLp 2 (↥M × ↥Mᗮ) :=
  M.orthogonalDecomposition

/-- Definitional equality linking `PaperLib.Submodule.orthogonalSplitEquiv` and
`Submodule.orthogonalDecomposition`. -/
theorem orthogonalSplitEquiv_def (M : Submodule 𝕜 H) [M.HasOrthogonalProjection] :
    orthogonalSplitEquiv M = M.orthogonalDecomposition := rfl

/-- Evaluation of `PaperLib.Submodule.orthogonalSplitEquiv`. -/
@[simp, grind =]
theorem orthogonalSplitEquiv_apply (M : Submodule 𝕜 H) [M.HasOrthogonalProjection] (x : H) :
    orthogonalSplitEquiv M x =
      WithLp.toLp 2 (M.orthogonalProjectionOnto x, Mᗮ.orthogonalProjectionOnto x) :=
  M.orthogonalDecomposition_apply x

/-- Inverse evaluation of `PaperLib.Submodule.orthogonalSplitEquiv`. -/
@[grind =]
theorem orthogonalSplitEquiv_symm_apply (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    (p : WithLp 2 (↥M × ↥Mᗮ)) :
    (orthogonalSplitEquiv M).symm p = (p.fst : H) + (p.snd : H) := rfl

/-- A submodule `M` with an orthogonal projection reduces `T` if and only if both off-diagonal
block entries `blockEntry12` and `blockEntry21` of `T` conjugated by `orthogonalSplitEquiv M`
vanish. -/
theorem isReducing_iff_blockOp_offDiag_zero (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    (T : H →L[𝕜] H) :
    M.IsReducing (T : Module.End 𝕜 H) ↔
      (((orthogonalSplitEquiv M).toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        (orthogonalSplitEquiv M).symm.toContinuousLinearEquiv.toContinuousLinearMap).blockEntry12 =
          0 ∧
       ((orthogonalSplitEquiv M).toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        (orthogonalSplitEquiv M).symm.toContinuousLinearEquiv.toContinuousLinearMap).blockEntry21 =
          0) := by
  rw [isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem, and_comm]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      refine _root_.ContinuousLinearMap.ext fun v ↦ ?_
      change M.orthogonalProjectionOnto (T (((0 : M) : H) + (v : H))) = 0
      rw [ZeroMemClass.coe_zero, zero_add]
      exact orthogonalProjectionOnto_apply_of_mem_orthogonal (h v v.2)
    · intro h x hx
      have h0 : M.orthogonalProjectionOnto (T x) = 0 := by
        simpa [_root_.ContinuousLinearMap.blockEntry12_apply, orthogonalSplitEquiv_symm_apply]
          using DFunLike.congr_fun h ⟨x, hx⟩
      exact orthogonalProjectionOnto_eq_zero_iff.mp h0
  · constructor
    · intro h
      refine _root_.ContinuousLinearMap.ext fun u ↦ ?_
      have hsymm : (orthogonalSplitEquiv M).symm (WithLp.toLp 2 (u, 0)) = (u : H) := by
        simp [orthogonalSplitEquiv_symm_apply]
      have hsnd (y : H) : (orthogonalSplitEquiv M y).snd = Mᗮ.orthogonalProjectionOnto y := by
        simp
      rw [_root_.ContinuousLinearMap.blockEntry21_apply, zero_apply]
      change (orthogonalSplitEquiv M
        (T ((orthogonalSplitEquiv M).symm (WithLp.toLp 2 (u, 0))))).snd = 0
      rw [hsymm, hsnd]
      exact orthogonalProjectionOnto_orthogonal_apply_eq_zero (h u u.2)
    · intro h x hx
      have h0 : Mᗮ.orthogonalProjectionOnto (T x) = 0 := by
        simpa [_root_.ContinuousLinearMap.blockEntry21_apply, orthogonalSplitEquiv_symm_apply]
          using DFunLike.congr_fun h ⟨x, hx⟩
      rwa [orthogonalProjectionOnto_eq_zero_iff, orthogonal_orthogonal] at h0

end OrthogonalSplit

end Submodule

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap
open PaperLib.LinearIsometryEquiv (unitaryConj unitaryConj_apply)

section ReducibilityAndBlocks

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

private lemma isReducibleOperator_conj_of (U : H ≃ₗᵢ[𝕜] K) {T : H →L[𝕜] H}
    (hT : T.IsReducibleOperator) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap).IsReducibleOperator := by
  obtain ⟨M, hMcl, hMnt, hMred⟩ := hT
  refine ⟨M.map U.toLinearMap, ?_, ?_,
    (PaperLib.Submodule.isReducing_map_conj_iff M U T).mpr hMred⟩
  · have himg : (M.map U.toLinearMap : Set K) = U '' (M : Set H) := by
      ext y
      simp
    rw [himg]
    exact U.toHomeomorph.isClosed_image.mpr hMcl
  · rw [_root_.Submodule.isNontrivial_iff]
    refine ⟨fun hbot ↦ hMnt.ne_bot ?_, fun htop ↦ hMnt.ne_top ?_⟩
    · rw [_root_.Submodule.eq_bot_iff]
      intro x hx
      have hmem : U x ∈ (⊥ : Submodule 𝕜 K) := hbot ▸ _root_.Submodule.mem_map_of_mem hx
      exact U.injective (by simpa using (_root_.Submodule.mem_bot 𝕜).mp hmem)
    · rw [eq_top_iff]
      intro x _
      have hx : U x ∈ M.map U.toLinearMap := htop.symm ▸ _root_.Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := _root_.Submodule.mem_map.mp hx
      rwa [U.injective hyx] at hy

/-- Linear isometric conjugation preserves and reflects reducibility of bounded operators. -/
theorem isReducibleOperator_conj_iff (U : H ≃ₗᵢ[𝕜] K) (T : H →L[𝕜] H) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap).IsReducibleOperator ↔
      T.IsReducibleOperator := by
  refine ⟨fun h ↦ ?_, isReducibleOperator_conj_of U⟩
  have h' := isReducibleOperator_conj_of U.symm h
  have hEq : U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
      U.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap = T := by
    ext x
    simp
  rwa [hEq] at h'

/-- Membership in a reducing subspace `M` is preserved by `T`. -/
theorem isReducing_mapsTo {M : Submodule 𝕜 H} {T : H →L[𝕜] H}
    (hM : M.IsReducing (T : Module.End 𝕜 H)) : ∀ x ∈ M, T x ∈ M :=
  fun _ hx ↦ hM.mem_invtSubmodule hx

/-- Membership in the orthogonal complement `Mᗮ` of a reducing subspace is preserved by `T`. -/
theorem isReducing_orthogonal_mapsTo {M : Submodule 𝕜 H} {T : H →L[𝕜] H}
    (hM : M.IsReducing (T : Module.End 𝕜 H)) : ∀ x ∈ Mᗮ, T x ∈ Mᗮ :=
  fun _ hx ↦ hM.orthogonal_mem_invtSubmodule hx

/-- Conjugating a bounded operator `T` by `orthogonalSplitEquiv M` for a reducing subspace `M`
yields a block-diagonal operator with the two restrictions on the diagonal. -/
theorem conj_orthogonalSplitEquiv_of_isReducing {M : Submodule 𝕜 H} [M.HasOrthogonalProjection]
    {T : H →L[𝕜] H} (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    (PaperLib.Submodule.orthogonalSplitEquiv M).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        T ∘L
        _root_.ContinuousLinearEquiv.toContinuousLinearMap
          (PaperLib.Submodule.orthogonalSplitEquiv M).symm.toContinuousLinearEquiv =
      blockOp (T.restrict (isReducing_mapsTo hM)) 0 0
        (T.restrict (isReducing_orthogonal_mapsTo hM)) := by
  refine _root_.ContinuousLinearMap.ext fun p ↦ ?_
  change PaperLib.Submodule.orthogonalSplitEquiv M
      (T ((PaperLib.Submodule.orthogonalSplitEquiv M).symm p)) =
    blockOp (T.restrict (isReducing_mapsTo hM)) 0 0
      (T.restrict (isReducing_orthogonal_mapsTo hM)) p
  rw [PaperLib.Submodule.orthogonalSplitEquiv_symm_apply,
    PaperLib.Submodule.orthogonalSplitEquiv_apply, blockOp_apply]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · change M.orthogonalProjectionOnto (T ((p.fst : H) + (p.snd : H))) =
      T.restrict (isReducing_mapsTo hM) p.fst + 0
    rw [map_add, map_add, _root_.Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (isReducing_orthogonal_mapsTo hM _ p.snd.2), add_zero, add_zero]
    exact Subtype.ext (by simp [_root_.Submodule.starProjection_eq_self_iff.mpr
      (isReducing_mapsTo hM _ p.fst.2)])
  · change Mᗮ.orthogonalProjectionOnto (T ((p.fst : H) + (p.snd : H))) =
      0 + T.restrict (isReducing_orthogonal_mapsTo hM) p.snd
    rw [map_add, map_add, _root_.Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (isReducing_mapsTo hM _ p.fst.2), zero_add, zero_add]
    exact Subtype.ext (by simp [_root_.Submodule.starProjection_eq_self_iff.mpr
      (isReducing_orthogonal_mapsTo hM _ p.snd.2)])

end ReducibilityAndBlocks

section UnitaryConjReducible

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Complex unitary conjugation `unitaryConj U T` preserves and reflects reducibility. -/
theorem isReducibleOperator_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    (unitaryConj U T).IsReducibleOperator ↔ T.IsReducibleOperator := by
  have h : unitaryConj U T = U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext y
    simp [unitaryConj_apply]
  rw [h]
  exact isReducibleOperator_conj_iff U T

end UnitaryConjReducible

section BlockNormality

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

/-- Characterization of normality (`IsStarNormal`) for a `2 × 2` block operator
`blockOp A B C D` on `WithLp 2 (E₁ × E₂)`. -/
theorem isStarNormal_blockOp_iff
    (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂) :
    IsStarNormal (blockOp A B C D) ↔
      let t₁ := A.adjoint ∘L A + C.adjoint ∘L C
      let t₂ := A.adjoint ∘L B + C.adjoint ∘L D
      let t₃ := B.adjoint ∘L B + D.adjoint ∘L D
      let s₁ := A ∘L A.adjoint + B ∘L B.adjoint
      let s₂ := A ∘L C.adjoint + B ∘L D.adjoint
      let s₃ := C ∘L C.adjoint + D ∘L D.adjoint
      t₁ = s₁ ∧ t₃ = s₃ ∧ t₂ = s₂ := by
  rw [isStarNormal_iff, Commute, SemiconjBy, star_eq_adjoint, adjoint_blockOp,
    blockOp_mul_blockOp, blockOp_mul_blockOp, blockOp_eq_iff]
  dsimp only
  constructor
  · rintro ⟨h11, h12, -, h22⟩
    exact ⟨h11, h22, h12⟩
  · rintro ⟨h11, h22, h12⟩
    refine ⟨h11, h12, ?_, h22⟩
    have hadj := congrArg _root_.ContinuousLinearMap.adjoint h12
    simpa [map_add, adjoint_comp, adjoint_adjoint] using hadj

/-- Characterization of binormality (`PaperLib.ContinuousLinearMap.IsBinormal`) for a `2 × 2`
block operator `blockOp A B C D` on `WithLp 2 (E₁ × E₂)`. -/
theorem isBinormal_blockOp_iff
    (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂) :
    IsBinormal (blockOp A B C D) ↔
      let t₁ := A.adjoint ∘L A + C.adjoint ∘L C
      let t₂ := A.adjoint ∘L B + C.adjoint ∘L D
      let t₃ := B.adjoint ∘L B + D.adjoint ∘L D
      let s₁ := A ∘L A.adjoint + B ∘L B.adjoint
      let s₂ := A ∘L C.adjoint + B ∘L D.adjoint
      let s₃ := C ∘L C.adjoint + D ∘L D.adjoint
      t₁ ∘L s₁ + t₂ ∘L s₂.adjoint = s₁ ∘L t₁ + s₂ ∘L t₂.adjoint ∧
      t₂.adjoint ∘L s₂ + t₃ ∘L s₃ = s₂.adjoint ∘L t₂ + s₃ ∘L t₃ ∧
      t₁ ∘L s₂ + t₂ ∘L s₃ = s₁ ∘L t₂ + s₂ ∘L t₃ := by
  rw [isBinormal_iff, Commute, SemiconjBy, adjoint_blockOp,
    blockOp_mul_blockOp, blockOp_mul_blockOp, blockOp_mul_blockOp, blockOp_mul_blockOp,
    blockOp_eq_iff]
  dsimp only
  have ht2adj : (A.adjoint ∘L B + C.adjoint ∘L D).adjoint = B.adjoint ∘L A + D.adjoint ∘L C := by
    simp [map_add, adjoint_comp, adjoint_adjoint]
  have hs2adj : (A ∘L C.adjoint + B ∘L D.adjoint).adjoint = C ∘L A.adjoint + D ∘L B.adjoint := by
    simp [map_add, adjoint_comp, adjoint_adjoint]
  have ht1sa : (A.adjoint ∘L A + C.adjoint ∘L C).adjoint = A.adjoint ∘L A + C.adjoint ∘L C := by
    simp [map_add, adjoint_comp, adjoint_adjoint]
  have ht3sa : (B.adjoint ∘L B + D.adjoint ∘L D).adjoint = B.adjoint ∘L B + D.adjoint ∘L D := by
    simp [map_add, adjoint_comp, adjoint_adjoint]
  have hs1sa : (A ∘L A.adjoint + B ∘L B.adjoint).adjoint = A ∘L A.adjoint + B ∘L B.adjoint := by
    simp [map_add, adjoint_comp, adjoint_adjoint]
  have hs3sa : (C ∘L C.adjoint + D ∘L D.adjoint).adjoint = C ∘L C.adjoint + D ∘L D.adjoint := by
    simp [map_add, adjoint_comp, adjoint_adjoint]
  rw [← ht2adj, ← hs2adj]
  constructor
  · rintro ⟨h11, h12, -, h22⟩
    exact ⟨h11, h22, h12⟩
  · rintro ⟨h11, h22, h12⟩
    refine ⟨h11, h12, ?_, h22⟩
    have hadj := congrArg _root_.ContinuousLinearMap.adjoint h12
    simpa only [map_add, adjoint_comp, ht1sa, ht3sa, hs1sa, hs3sa] using hadj.symm

/-- A block-diagonal operator `blockOp A 0 0 D` is binormal if and only if both `A` and `D` are
binormal. -/
theorem isBinormal_blockOp_diag_iff (A : E₁ →L[𝕜] E₁) (D : E₂ →L[𝕜] E₂) :
    IsBinormal (blockOp A 0 0 D) ↔ IsBinormal A ∧ IsBinormal D := by
  rw [isBinormal_blockOp_iff]
  simp [isBinormal_iff, Commute, SemiconjBy, mul_def]

end BlockNormality

section RestrictBinormal

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- When `M` reduces `T`, `T` is binormal if and only if its restrictions to `M` and `Mᗮ` are
binormal. -/
theorem isBinormal_iff_restrict_of_isReducing {T : H →L[𝕜] H} {M : Submodule 𝕜 H}
    [CompleteSpace M] (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    IsBinormal T ↔
      IsBinormal (T.restrict (isReducing_mapsTo hM)) ∧
      IsBinormal (T.restrict (isReducing_orthogonal_mapsTo hM)) := by
  rw [← isBinormal_conj_iff (PaperLib.Submodule.orthogonalSplitEquiv M) T,
    conj_orthogonalSplitEquiv_of_isReducing hM, isBinormal_blockOp_diag_iff]

end RestrictBinormal

section LpMapCLMBinormal

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]

/-- An `ℓ²` Hilbert direct sum `lp.mapCLM 2 T hK hTK` is binormal if and only if every summand
`T i` is binormal. -/
theorem isBinormal_lp_mapCLM_iff (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) :
    IsBinormal (lp.mapCLM 2 T hK hTK) ↔ ∀ i, IsBinormal (T i) := by
  have hTK' : ∀ i, ‖(T i).adjoint‖ ≤ K := fun i ↦ by
    rw [adjoint.norm_map]
    exact hTK i
  have hK2 : 0 ≤ K * K := mul_nonneg hK hK
  have hT2a : ∀ i, ‖(T i).adjoint ∘L T i‖ ≤ K * K := fun i ↦
    (opNorm_comp_le _ _).trans (mul_le_mul (hTK' i) (hTK i) (norm_nonneg _) hK)
  have hT2b : ∀ i, ‖T i ∘L (T i).adjoint‖ ≤ K * K := fun i ↦
    (opNorm_comp_le _ _).trans (mul_le_mul (hTK i) (hTK' i) (norm_nonneg _) hK)
  have hK4 : 0 ≤ (K * K) * (K * K) := mul_nonneg hK2 hK2
  have hT4a : ∀ i, ‖((T i).adjoint ∘L T i) ∘L (T i ∘L (T i).adjoint)‖ ≤ (K * K) * (K * K) :=
    fun i ↦ (opNorm_comp_le _ _).trans (mul_le_mul (hT2a i) (hT2b i) (norm_nonneg _) hK2)
  have hT4b : ∀ i, ‖(T i ∘L (T i).adjoint) ∘L ((T i).adjoint ∘L T i)‖ ≤ (K * K) * (K * K) :=
    fun i ↦ (opNorm_comp_le _ _).trans (mul_le_mul (hT2b i) (hT2a i) (norm_nonneg _) hK2)
  rw [isBinormal_iff, Commute, SemiconjBy, lp.adjoint_mapCLM T hK hTK hK hTK']
  simp only [mul_def]
  rw [← lp.mapCLM_comp (fun i ↦ (T i).adjoint) T hK hTK' hK hTK hK2 hT2a,
    ← lp.mapCLM_comp T (fun i ↦ (T i).adjoint) hK hTK hK hTK' hK2 hT2b,
    ← lp.mapCLM_comp (fun i ↦ (T i).adjoint ∘L T i) (fun i ↦ T i ∘L (T i).adjoint)
      hK2 hT2a hK2 hT2b hK4 hT4a,
    ← lp.mapCLM_comp (fun i ↦ T i ∘L (T i).adjoint) (fun i ↦ (T i).adjoint ∘L T i)
      hK2 hT2b hK2 hT2a hK4 hT4b,
    lp.mapCLM_inj, funext_iff]
  rfl

end LpMapCLMBinormal

end ContinuousLinearMap

/-! ### Section 3: Scalar Toeplitz Binormality and Bounded Type -/

namespace BlockToeplitz

section ToeplitzBinormality

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma norm_hardyShift_pow_apply (k : ℕ) (f : HardySpace) :
    ‖(hardyShift ^ k) f‖ = ‖f‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', _root_.ContinuousLinearMap.mul_def, _root_.ContinuousLinearMap.comp_apply,
      norm_hardyShift_apply, ih]

private lemma tendsto_norm_hankel_hardyShift_pow (b : LinfT) (f : HardySpace) :
    Tendsto (fun k : ℕ ↦ ‖hankel b ((hardyShift ^ k) f)‖) atTop (𝓝 0) := by
  let w : L2T := Lp.multiplicationOperator b (f : L2T)
  have hcomm (k : ℕ) :
      b • (((hardyShift ^ k) f : HardySpace) : L2T) = fourierLp (T := 1) ∞ (k : ℤ) • w := by
    rw [hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply, ← Lp.multiplicationOperator_apply,
      ← Lp.multiplicationOperator_apply, ← _root_.ContinuousLinearMap.comp_apply,
      ← _root_.ContinuousLinearMap.mul_def,
      (Lp.commute_multiplicationOperator (E := ℂ) b (fourierLp (T := 1) ∞ (k : ℤ))).eq,
      _root_.ContinuousLinearMap.mul_def, _root_.ContinuousLinearMap.comp_apply,
      Lp.multiplicationOperator_apply]
  have hrepr (k i : ℕ) :
      negativeHardyBasis.repr (hankel b ((hardyShift ^ k) f)) i =
        fourierCoeff w (-(i : ℤ) - 1 - k) := by
    rw [negativeHardyBasis_repr, coe_hankel_apply, hcomm k,
      ← _root_.Submodule.starProjection_orthogonal_val, _root_.Submodule.starProjection_apply]
    have hcoeff_sub :
        fourierCoeff (fourierLp (T := 1) ∞ (k : ℤ) • w -
          (hardySubmodule.starProjection (fourierLp (T := 1) ∞ (k : ℤ) • w) : L2T))
          (-(i : ℤ) - 1) =
        fourierCoeff (fourierLp (T := 1) ∞ (k : ℤ) • w) (-(i : ℤ) - 1) -
          fourierCoeff (hardySubmodule.starProjection (fourierLp (T := 1) ∞ (k : ℤ) • w))
            (-(i : ℤ) - 1) := by
      rw [fourierCoeff_congr_ae (Lp.coeFn_sub _ _), fourierCoeff, fourierCoeff, fourierCoeff]
      simp_rw [Pi.sub_apply, smul_sub]
      rw [integral_sub
        (((Lp.memLp _).integrable (by norm_num)).fourier_smul _)
        (((Lp.memLp _).integrable (by norm_num)).fourier_smul _)]
    have hsub_val :
        (hardySubmoduleᗮ.orthogonalProjectionOnto
          (fourierLp (T := 1) ∞ (k : ℤ) • w) : L2T) =
          fourierLp (T := 1) ∞ (k : ℤ) • w -
            hardySubmodule.starProjection (fourierLp (T := 1) ∞ (k : ℤ) • w) := by
      rw [← _root_.Submodule.starProjection_apply, _root_.Submodule.starProjection_orthogonal_val]
    rw [hsub_val, hcoeff_sub, fourierCoeff_hardySubmodule_starProjection,
      ite_eq_right (by omega), sub_zero, fourierCoeff_fourierLp_smul]
  let g : ℕ → ℝ := fun m ↦ ‖fourierCoeff w (-(m : ℤ) - 1)‖ ^ 2
  have hg_sum : Summable g := by
    have h2 : Summable (fun n : ℤ ↦ ‖(fourierBasis (T := 1)).repr w n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp ((fourierBasis (T := 1)).repr w)).summable (by norm_num)
    have hinj : Function.Injective (fun m : ℕ ↦ -(m : ℤ) - 1) := by
      intro a b h
      simp only [sub_left_inj, neg_inj, Nat.cast_inj] at h
      exact h
    exact (h2.comp_injective hinj).congr fun m ↦ by
      simp [g, fourierBasis_repr]
  have hsq (k : ℕ) : ‖hankel b ((hardyShift ^ k) f)‖ ^ 2 = ∑' i : ℕ, g (i + k) := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (negativeHardyBasis.repr (hankel b ((hardyShift ^ k) f)))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hn
    rw [hn]
    refine tsum_congr fun i ↦ ?_
    simp only [Real.rpow_two, hrepr k i, g]
    have hidx : -(i : ℤ) - 1 - (k : ℤ) = -(((i + k : ℕ) : ℤ)) - 1 := by
      push_cast
      ring
    rw [hidx]
  have htail : Tendsto (fun k : ℕ ↦ ∑' i : ℕ, g (i + k)) atTop (𝓝 0) := by
    have hpart : Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range k, g m) atTop (𝓝 (∑' m : ℕ, g m)) :=
      hg_sum.hasSum.tendsto_sum_nat
    have heq : (fun k : ℕ ↦ ∑' i : ℕ, g (i + k)) =
        fun k : ℕ ↦ (∑' m : ℕ, g m) - ∑ m ∈ Finset.range k, g m := by
      ext k
      exact eq_sub_of_add_eq' (hg_sum.sum_add_tsum_nat_add k)
    rw [heq]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' m : ℕ, g m)).sub hpart
  have hsqrt := htail.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ by
    rw [← hsq k, Real.sqrt_sq (norm_nonneg _)]

private lemma inner_hankel_left_tendsto_zero
    (b : LinfT) (X : HardySpace →L[ℂ] HardySpace) (f g : HardySpace) :
    Tendsto (fun k : ℕ ↦
      ⟪(hardyShift ^ k) f,
        (((hankel b).adjoint ∘L hankel b) ∘L X) ((hardyShift ^ k) g)⟫_ℂ) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun k : ℕ ↦
      ‖hankel b ((hardyShift ^ k) f)‖ * (‖hankel b‖ * (‖X‖ * ‖g‖))) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_norm_hankel_hardyShift_pow b f).mul
        (tendsto_const_nhds (x := ‖hankel b‖ * (‖X‖ * ‖g‖)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [_root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearMap.comp_apply,
    _root_.ContinuousLinearMap.adjoint_inner_right]
  refine (norm_inner_le_norm _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((hankel b).le_opNorm _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [norm_hardyShift_pow_apply] using X.le_opNorm ((hardyShift ^ k) g)

private lemma inner_hankel_right_tendsto_zero
    (b : LinfT) (X : HardySpace →L[ℂ] HardySpace) (f g : HardySpace) :
    Tendsto (fun k : ℕ ↦
      ⟪(hardyShift ^ k) f,
        (X ∘L ((hankel b).adjoint ∘L hankel b)) ((hardyShift ^ k) g)⟫_ℂ) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun k : ℕ ↦
      (‖hankel b‖ * (‖X‖ * ‖f‖)) * ‖hankel b ((hardyShift ^ k) g)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := ‖hankel b‖ * (‖X‖ * ‖f‖))).mul
        (tendsto_norm_hankel_hardyShift_pow b g)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [_root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearMap.comp_apply,
    ← _root_.ContinuousLinearMap.adjoint_inner_left, _root_.ContinuousLinearMap.adjoint_inner_right]
  refine (norm_inner_le_norm _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine ((hankel b).le_opNorm _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖X.adjoint ((hardyShift ^ k) f)‖
      ≤ ‖X.adjoint‖ * ‖(hardyShift ^ k) f‖ := X.adjoint.le_opNorm _
    _ = ‖X‖ * ‖f‖ := by
      rw [_root_.ContinuousLinearMap.adjoint.norm_map, norm_hardyShift_pow_apply]

private lemma toeplitz_adjoint_mul_toeplitz (φ : LinfT) :
    (toeplitz φ).adjoint * toeplitz φ =
      toeplitz (star φ * φ) - (hankel φ).adjoint ∘L hankel φ := by
  have hsub := toeplitz_comp_sub_toeplitz (star φ) φ
  rw [star_star, ← adjoint_toeplitz φ] at hsub
  change (toeplitz φ).adjoint * toeplitz φ - toeplitz (star φ * φ) =
    -((hankel φ).adjoint ∘L hankel φ) at hsub
  calc (toeplitz φ).adjoint * toeplitz φ
      = -((hankel φ).adjoint ∘L hankel φ) + toeplitz (star φ * φ) :=
        @eq_add_of_sub_eq (HardySpace →L[ℂ] HardySpace) _ _ _ _ hsub
    _ = toeplitz (star φ * φ) - (hankel φ).adjoint ∘L hankel φ :=
        @neg_add_eq_sub (HardySpace →L[ℂ] HardySpace) _ _ _

private lemma toeplitz_mul_adjoint_toeplitz (φ : LinfT) :
    toeplitz φ * (toeplitz φ).adjoint =
      toeplitz (star φ * φ) - (hankel (star φ)).adjoint ∘L hankel (star φ) := by
  have hsub := toeplitz_comp_sub_toeplitz φ (star φ)
  rw [mul_comm φ (star φ), ← adjoint_toeplitz φ] at hsub
  change toeplitz φ * (toeplitz φ).adjoint - toeplitz (star φ * φ) =
    -((hankel (star φ)).adjoint ∘L hankel (star φ)) at hsub
  calc toeplitz φ * (toeplitz φ).adjoint
      = -((hankel (star φ)).adjoint ∘L hankel (star φ)) + toeplitz (star φ * φ) :=
        @eq_add_of_sub_eq (HardySpace →L[ℂ] HardySpace) _ _ _ _ hsub
    _ = toeplitz (star φ * φ) - (hankel (star φ)).adjoint ∘L hankel (star φ) :=
        @neg_add_eq_sub (HardySpace →L[ℂ] HardySpace) _ _ _

private lemma sub_mul_sub_comm_expand {R : Type*} [Ring R] (M R₁ R₂ : R) :
    (M - R₁) * (M - R₂) - (M - R₂) * (M - R₁) =
      (M * R₁ - R₁ * M) + (R₂ * M - M * R₂) + (R₁ * R₂ - R₂ * R₁) := by
  noncomm_ring

private lemma shift_conj_sub_eq {R : Type*} [Ring R] (S S' A B F F' : R)
    (hFdef : F = S * A * B * S' - A * B) (hFstar : F' = S * B * A * S' - B * A)
    (heq : F' = F) :
    S * (A * B - B * A) * S' = A * B - B * A := by
  subst hFdef hFstar
  calc S * (A * B - B * A) * S'
      = (S * A * B * S' - A * B) - (S * B * A * S' - B * A) + (A * B - B * A) := by noncomm_ring
    _ = A * B - B * A := by rw [heq, sub_self, zero_add]

private lemma tendsto_inner_hankel_comm_zero
    (φ : LinfT) (M : HardySpace →L[ℂ] HardySpace) (f g : HardySpace) :
    Tendsto (fun k : ℕ ↦ ⟪(hardyShift ^ k) f,
      ((M ∘L ((hankel φ).adjoint ∘L hankel φ) -
          ((hankel φ).adjoint ∘L hankel φ) ∘L M) +
        (((hankel (star φ)).adjoint ∘L hankel (star φ)) ∘L M -
          M ∘L ((hankel (star φ)).adjoint ∘L hankel (star φ))) +
        (((hankel φ).adjoint ∘L hankel φ) ∘L
          ((hankel (star φ)).adjoint ∘L hankel (star φ)) -
          ((hankel (star φ)).adjoint ∘L hankel (star φ)) ∘L
            ((hankel φ).adjoint ∘L hankel φ))) ((hardyShift ^ k) g)⟫_ℂ) atTop (𝓝 0) := by
  let R₁ : HardySpace →L[ℂ] HardySpace := (hankel φ).adjoint ∘L hankel φ
  let R₂ : HardySpace →L[ℂ] HardySpace := (hankel (star φ)).adjoint ∘L hankel (star φ)
  have h1 := inner_hankel_right_tendsto_zero φ M f g
  have h2 := inner_hankel_left_tendsto_zero φ M f g
  have h3 := inner_hankel_left_tendsto_zero (star φ) M f g
  have h4 := inner_hankel_right_tendsto_zero (star φ) M f g
  have h5 := inner_hankel_left_tendsto_zero φ R₂ f g
  have h6 := inner_hankel_left_tendsto_zero (star φ) R₁ f g
  have hlim : Tendsto (fun k : ℕ ↦
      (⟪(hardyShift ^ k) f, (M ∘L R₁) ((hardyShift ^ k) g)⟫_ℂ -
        ⟪(hardyShift ^ k) f, (R₁ ∘L M) ((hardyShift ^ k) g)⟫_ℂ) +
      (⟪(hardyShift ^ k) f, (R₂ ∘L M) ((hardyShift ^ k) g)⟫_ℂ -
        ⟪(hardyShift ^ k) f, (M ∘L R₂) ((hardyShift ^ k) g)⟫_ℂ) +
      (⟪(hardyShift ^ k) f, (R₁ ∘L R₂) ((hardyShift ^ k) g)⟫_ℂ -
        ⟪(hardyShift ^ k) f, (R₂ ∘L R₁) ((hardyShift ^ k) g)⟫_ℂ))
      atTop (𝓝 (((0 - 0) + (0 - 0)) + (0 - 0))) :=
    ((h1.sub h2).add (h3.sub h4)).add (h5.sub h6)
  simp only [sub_zero, add_zero] at hlim
  have heq : (fun k : ℕ ↦ ⟪(hardyShift ^ k) f,
      ((M ∘L R₁ - R₁ ∘L M) + (R₂ ∘L M - M ∘L R₂) +
        (R₁ ∘L R₂ - R₂ ∘L R₁)) ((hardyShift ^ k) g)⟫_ℂ) =
      fun k : ℕ ↦
        (⟪(hardyShift ^ k) f, (M ∘L R₁) ((hardyShift ^ k) g)⟫_ℂ -
          ⟪(hardyShift ^ k) f, (R₁ ∘L M) ((hardyShift ^ k) g)⟫_ℂ) +
        (⟪(hardyShift ^ k) f, (R₂ ∘L M) ((hardyShift ^ k) g)⟫_ℂ -
          ⟪(hardyShift ^ k) f, (M ∘L R₂) ((hardyShift ^ k) g)⟫_ℂ) +
        (⟪(hardyShift ^ k) f, (R₁ ∘L R₂) ((hardyShift ^ k) g)⟫_ℂ -
          ⟪(hardyShift ^ k) f, (R₂ ∘L R₁) ((hardyShift ^ k) g)⟫_ℂ) := by
    funext k
    simp only [add_apply, sub_apply, inner_add_right, inner_sub_right]
  change Tendsto (fun k : ℕ ↦ ⟪(hardyShift ^ k) f,
    ((M ∘L R₁ - R₁ ∘L M) + (R₂ ∘L M - M ∘L R₂) +
      (R₁ ∘L R₂ - R₂ ∘L R₁)) ((hardyShift ^ k) g)⟫_ℂ) atTop (𝓝 0)
  rw [heq]
  exact hlim

/-- **Gu–Kang–Ko–Lee Lemma 2.1**: a scalar Toeplitz operator `toeplitz φ` is binormal if and only
if `hardyShift† * A * B * hardyShift - A * B` is self-adjoint, where `A = T_φ† * T_φ` and
`B = T_φ * T_φ†`. -/
theorem isBinormal_toeplitz_iff_isSelfAdjoint
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    PaperLib.ContinuousLinearMap.IsBinormal (toeplitz φ) ↔
      IsSelfAdjoint
        (hardyShift.adjoint * ((toeplitz φ).adjoint * toeplitz φ) *
            (toeplitz φ * (toeplitz φ).adjoint) * hardyShift -
          ((toeplitz φ).adjoint * toeplitz φ) * (toeplitz φ * (toeplitz φ).adjoint)) := by
  let A : HardySpace →L[ℂ] HardySpace := (toeplitz φ).adjoint * toeplitz φ
  let B : HardySpace →L[ℂ] HardySpace := toeplitz φ * (toeplitz φ).adjoint
  let F : HardySpace →L[ℂ] HardySpace := hardyShift.adjoint * A * B * hardyShift - A * B
  have hAadj : A.adjoint = A := by
    simp only [A, _root_.ContinuousLinearMap.mul_def, _root_.ContinuousLinearMap.adjoint_comp,
      _root_.ContinuousLinearMap.adjoint_adjoint]
  have hBadj : B.adjoint = B := by
    simp only [B, _root_.ContinuousLinearMap.mul_def, _root_.ContinuousLinearMap.adjoint_comp,
      _root_.ContinuousLinearMap.adjoint_adjoint]
  have hF_star : star F = hardyShift.adjoint * B * A * hardyShift - B * A := by
    rw [_root_.ContinuousLinearMap.star_eq_adjoint]
    dsimp only [F]
    rw [LinearIsometryEquiv.map_sub]
    simp only [_root_.ContinuousLinearMap.mul_def, _root_.ContinuousLinearMap.adjoint_comp,
      _root_.ContinuousLinearMap.adjoint_adjoint, hAadj, hBadj]
    simp only [← _root_.ContinuousLinearMap.mul_def, mul_assoc]
  constructor
  · intro hbin
    change star F = F
    rw [hF_star]
    have hAB : A * B = B * A := hbin.eq
    calc hardyShift.adjoint * B * A * hardyShift - B * A
        = hardyShift.adjoint * (B * A) * hardyShift - B * A := by simp only [mul_assoc]
      _ = hardyShift.adjoint * (A * B) * hardyShift - A * B := by rw [hAB]
      _ = F := by simp only [F, mul_assoc]
  · intro hsa
    have hdiff : hardyShift.adjoint * (A * B - B * A) * hardyShift = A * B - B * A :=
      shift_conj_sub_eq hardyShift.adjoint hardyShift A B F (star F) rfl hF_star hsa.star_eq
    have hpow (k : ℕ) (f g : HardySpace) :
        ⟪(hardyShift ^ k) f, (A * B - B * A) ((hardyShift ^ k) g)⟫_ℂ =
          ⟪f, (A * B - B * A) g⟫_ℂ := by
      induction k generalizing f g with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, _root_.ContinuousLinearMap.mul_def, _root_.ContinuousLinearMap.comp_apply,
          _root_.ContinuousLinearMap.comp_apply, ih,
          ← _root_.ContinuousLinearMap.adjoint_inner_right hardyShift]
        change ⟪f, (hardyShift.adjoint * (A * B - B * A) * hardyShift) g⟫_ℂ = _
        rw [hdiff]
    let M : HardySpace →L[ℂ] HardySpace := toeplitz (star φ * φ)
    let R₁ : HardySpace →L[ℂ] HardySpace := (hankel φ).adjoint ∘L hankel φ
    let R₂ : HardySpace →L[ℂ] HardySpace := (hankel (star φ)).adjoint ∘L hankel (star φ)
    have hA_eq : A = M - R₁ := toeplitz_adjoint_mul_toeplitz φ
    have hB_eq : B = M - R₂ := toeplitz_mul_adjoint_toeplitz φ
    have hC_eq : A * B - B * A =
        (M ∘L R₁ - R₁ ∘L M) + (R₂ ∘L M - M ∘L R₂) + (R₁ ∘L R₂ - R₂ ∘L R₁) := by
      rw [hA_eq, hB_eq, sub_mul_sub_comm_expand M R₁ R₂]
      simp only [_root_.ContinuousLinearMap.mul_def]
    have hC_zero (f g : HardySpace) : ⟪f, (A * B - B * A) g⟫_ℂ = 0 := by
      have hlim : Tendsto (fun k : ℕ ↦
          ⟪(hardyShift ^ k) f, (A * B - B * A) ((hardyShift ^ k) g)⟫_ℂ) atTop (𝓝 0) := by
        have heq_seq : (fun k : ℕ ↦ ⟪(hardyShift ^ k) f, (A * B - B * A) ((hardyShift ^ k) g)⟫_ℂ) =
            fun k : ℕ ↦ ⟪(hardyShift ^ k) f,
              ((M ∘L R₁ - R₁ ∘L M) + (R₂ ∘L M - M ∘L R₂) +
                (R₁ ∘L R₂ - R₂ ∘L R₁)) ((hardyShift ^ k) g)⟫_ℂ := by
          funext k
          rw [hC_eq]
        rw [heq_seq]
        exact tendsto_inner_hankel_comm_zero φ M f g
      have hconst : Tendsto (fun _ : ℕ ↦ ⟪f, (A * B - B * A) g⟫_ℂ) atTop (𝓝 0) :=
        hlim.congr fun k ↦ hpow k f g
      exact tendsto_nhds_unique tendsto_const_nhds hconst
    rw [PaperLib.ContinuousLinearMap.isBinormal_iff, Commute, SemiconjBy, ← sub_eq_zero]
    refine _root_.ContinuousLinearMap.ext fun g ↦ ?_
    refine ext_inner_left ℂ fun f ↦ ?_
    rw [hC_zero f g, zero_apply, inner_zero_right]

/-- For any `c : ℂ` and inner multiplier `θ`, `toeplitz (c • θ)` is binormal. -/
theorem isBinormal_toeplitz_smul_of_isInnerMultiplier (c : ℂ)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    PaperLib.ContinuousLinearMap.IsBinormal (toeplitz (c • θ)) := by
  have hTiso : (toeplitz θ).adjoint * toeplitz θ = 1 := by
    rw [_root_.ContinuousLinearMap.mul_def]
    exact (_root_.ContinuousLinearMap.isometry_iff_adjoint_comp_self (toeplitz θ)).mp
      (isometry_toeplitz_of_isInnerMultiplier hθ)
  have hprod : (toeplitz (c • θ)).adjoint * toeplitz (c • θ) =
      (star c * c) • (1 : HardySpace →L[ℂ] HardySpace) := by
    rw [map_smul, _root_.ContinuousLinearMap.adjoint.map_smulₛₗ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hTiso, RCLike.star_def, mul_comm]
  rw [PaperLib.ContinuousLinearMap.isBinormal_iff, hprod]
  exact Commute.smul_left (Commute.one_left _) _

/-- For any `c : ℂ` and inner multiplier `θ`, `toeplitz (star (c • θ))` is binormal. -/
theorem isBinormal_toeplitz_star_smul_of_isInnerMultiplier (c : ℂ)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    PaperLib.ContinuousLinearMap.IsBinormal (toeplitz (star (c • θ))) := by
  rw [← adjoint_toeplitz, PaperLib.ContinuousLinearMap.isBinormal_adjoint_iff]
  exact isBinormal_toeplitz_smul_of_isInnerMultiplier c hθ

private lemma fourierCoeff_lp_add (a b : LinfT) (k : ℤ) :
    fourierCoeff (a + b) k = fourierCoeff a k + fourierCoeff b k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_add a b), fourierCoeff, fourierCoeff, fourierCoeff]
  simp_rw [Pi.add_apply, smul_add]
  exact integral_add
    (((Lp.memLp a).integrable le_top).fourier_smul _)
    (((Lp.memLp b).integrable le_top).fourier_smul _)

private lemma fourierCoeff_lp_smul (c : ℂ) (a : LinfT) (k : ℤ) :
    fourierCoeff (c • a) k = c * fourierCoeff a k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_smul c a), fourierCoeff, fourierCoeff,
    ← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma fourierCoeff_lp_zero (k : ℤ) : fourierCoeff (0 : LinfT) k = 0 := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ ∞ μT), fourierCoeff]
  simp

private lemma finite_support_fourierCoeff_of_mem_span {φ : LinfT}
    (hφ : φ ∈ _root_.Submodule.span ℂ (Set.range (fourierLp (T := 1) ∞))) :
    Set.Finite {k : ℤ | fourierCoeff φ k ≠ 0} := by
  induction hφ using _root_.Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨n, rfl⟩ := hx
    refine (Set.finite_singleton n).subset fun k hk ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hkn
    apply hk
    rw [fourierCoeff_fourierLp, ite_eq_right hkn]
  | zero =>
    exact Set.finite_empty.subset fun k hk ↦ hk (fourierCoeff_lp_zero k)
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq, fourierCoeff_lp_add] at hk
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hk (by rw [hnot.1, hnot.2, add_zero])
  | smul c a _ ha =>
    refine ha.subset fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq, fourierCoeff_lp_smul] at hk
    exact fun ha0 ↦ hk (by rw [ha0, mul_zero])

private lemma fourierCoeff_star_mul_eq_tsum (φ : LinfT) (k : ℤ) :
    fourierCoeff (star φ * φ) k =
      ∑' m : ℤ, fourierCoeff (star φ : LinfT) m * fourierCoeff φ (k - m) := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_mul (star φ) φ)]
  exact (((Lp.memLp (star φ)).mono_exponent (p := 2) le_top).hasSum_fourierCoeff_mul
    ((Lp.memLp φ).mono_exponent (p := 2) le_top) k).tsum_eq.symm

private lemma exists_neg_pos_fourier_bounds_of_trigPoly {φ : LinfT}
    (hφ : φ ∈ _root_.Submodule.span ℂ (Set.range (fourierLp (T := 1) ∞)))
    (hneg : ∃ m : ℤ, m < 0 ∧ fourierCoeff φ m ≠ 0)
    (hpos : ∃ n : ℤ, 0 < n ∧ fourierCoeff φ n ≠ 0) :
    ∃ M N : ℕ, 1 ≤ M ∧ 1 ≤ N ∧
      (∀ k : ℤ, k < -(M : ℤ) → fourierCoeff φ k = 0) ∧
      (∀ k : ℤ, (N : ℤ) < k → fourierCoeff φ k = 0) ∧
      fourierCoeff φ (-(M : ℤ)) ≠ 0 ∧ fourierCoeff φ (N : ℤ) ≠ 0 := by
  have hfin := finite_support_fourierCoeff_of_mem_span hφ
  let Sneg : Finset ℤ :=
    (hfin.subset (t := {k : ℤ | k < 0 ∧ fourierCoeff φ k ≠ 0}) fun _ hk ↦ hk.2).toFinset
  have hSneg_ne : Sneg.Nonempty := by
    obtain ⟨m, hm1, hm2⟩ := hneg
    exact ⟨m, (Set.Finite.mem_toFinset _).mpr ⟨hm1, hm2⟩⟩
  let m₀ : ℤ := Sneg.min' hSneg_ne
  have hm₀_mem : m₀ ∈ Sneg := Finset.min'_mem Sneg hSneg_ne
  have hm₀_lt : m₀ < 0 := ((Set.Finite.mem_toFinset _).mp hm₀_mem).1
  have hm₀_ne : fourierCoeff φ m₀ ≠ 0 := ((Set.Finite.mem_toFinset _).mp hm₀_mem).2
  have hm₀_min : ∀ k : ℤ, k < m₀ → fourierCoeff φ k = 0 := by
    intro k hk
    by_contra hkne
    have hk_mem : k ∈ Sneg := (Set.Finite.mem_toFinset _).mpr ⟨by omega, hkne⟩
    have hle := Finset.min'_le Sneg k hk_mem
    omega
  let Spos : Finset ℤ :=
    (hfin.subset (t := {k : ℤ | 0 < k ∧ fourierCoeff φ k ≠ 0}) fun _ hk ↦ hk.2).toFinset
  have hSpos_ne : Spos.Nonempty := by
    obtain ⟨n, hn1, hn2⟩ := hpos
    exact ⟨n, (Set.Finite.mem_toFinset _).mpr ⟨hn1, hn2⟩⟩
  let n₀ : ℤ := Spos.max' hSpos_ne
  have hn₀_mem : n₀ ∈ Spos := Finset.max'_mem Spos hSpos_ne
  have hn₀_gt : 0 < n₀ := ((Set.Finite.mem_toFinset _).mp hn₀_mem).1
  have hn₀_ne : fourierCoeff φ n₀ ≠ 0 := ((Set.Finite.mem_toFinset _).mp hn₀_mem).2
  have hn₀_max : ∀ k : ℤ, n₀ < k → fourierCoeff φ k = 0 := by
    intro k hk
    by_contra hkne
    have hk_mem : k ∈ Spos := (Set.Finite.mem_toFinset _).mpr ⟨by omega, hkne⟩
    have hle := Finset.le_max' Spos k hk_mem
    omega
  refine ⟨(-m₀).toNat, n₀.toNat, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact hm₀_min k (by omega)
  · intro k hk
    exact hn₀_max k (by omega)
  · have hM_eq : -(((-m₀).toNat : ℕ) : ℤ) = m₀ := by omega
    rw [hM_eq]
    exact hm₀_ne
  · have hN_eq : ((n₀.toNat : ℕ) : ℤ) = n₀ := by omega
    rw [hN_eq]
    exact hn₀_ne

private lemma fourierCoeff_star_mul_bounds {φ : LinfT} {M N : ℕ}
    (hmin : ∀ k : ℤ, k < -(M : ℤ) → fourierCoeff φ k = 0)
    (hmax : ∀ k : ℤ, (N : ℤ) < k → fourierCoeff φ k = 0)
    (hM_ne : fourierCoeff φ (-(M : ℤ)) ≠ 0) (hN_ne : fourierCoeff φ (N : ℤ) ≠ 0) :
    (∀ k : ℤ, k < -(N : ℤ) → fourierCoeff (star φ : LinfT) k = 0) ∧
      (∀ k : ℤ, (M : ℤ) + (N : ℤ) < k → fourierCoeff (star φ * φ) k = 0) ∧
      fourierCoeff (star φ * φ) ((M : ℤ) + (N : ℤ)) ≠ 0 := by
  have hstar_neg (k : ℤ) (hk : k < -(N : ℤ)) : fourierCoeff (star φ : LinfT) k = 0 := by
    rw [Lp.fourierCoeff_star, hmax (-k) (by omega), star_zero]
  have hstar_pos (k : ℤ) (hk : (M : ℤ) < k) : fourierCoeff (star φ : LinfT) k = 0 := by
    rw [Lp.fourierCoeff_star, hmin (-k) (by omega), star_zero]
  refine ⟨hstar_neg, fun k hk ↦ ?_, ?_⟩
  · rw [fourierCoeff_star_mul_eq_tsum]
    refine (tsum_congr fun m : ℤ ↦ ?_).trans tsum_zero
    by_cases hm : (M : ℤ) < m
    · rw [hstar_pos m hm, zero_mul]
    · rw [hmax (k - m) (by omega), mul_zero]
  · rw [fourierCoeff_star_mul_eq_tsum, tsum_eq_single (M : ℤ)]
    · rw [Lp.fourierCoeff_star, show (M : ℤ) + (N : ℤ) - (M : ℤ) = (N : ℤ) by ring]
      exact mul_ne_zero (by simpa using hM_ne) hN_ne
    · intro m hm
      rcases lt_or_gt_of_ne hm with hm' | hm'
      · rw [hmax ((M : ℤ) + (N : ℤ) - m) (by omega), mul_zero]
      · rw [hstar_pos m hm', zero_mul]

private lemma eq_zero_of_comm_toeplitz_star_mul
    (φ : LinfT) {M N : ℕ} (hM1 : 1 ≤ M) (hN1 : 1 ≤ N)
    (hfc_prod_gt : ∀ k : ℤ, (M : ℤ) + (N : ℤ) < k → fourierCoeff (star φ * φ) k = 0)
    (hfc_prod_top : fourierCoeff (star φ * φ) ((M : ℤ) + (N : ℤ)) ≠ 0)
    (A R₁ D : HardySpace →L[ℂ] HardySpace)
    (hA_eq : A = toeplitz (star φ * φ) - R₁) (hAD : A * D = D * A)
    (hR₁_repr : ∀ v : HardySpace, ∀ i : ℕ, max M N ≤ i → hardyBasis.repr (R₁ v) i = 0)
    (hD_repr : ∀ u : HardySpace, ∀ i : ℕ, max M N ≤ i → hardyBasis.repr (D u) i = 0) :
    D = 0 := by
  let K : ℕ := max M N
  refine _root_.ContinuousLinearMap.ext fun u ↦ ?_
  by_contra hne
  let v : HardySpace := D u
  have hv_ne : v ≠ 0 := hne
  have hM_repr (i : ℕ) (hi : K ≤ i) : ⟪hardyBasis i, toeplitz (star φ * φ) v⟫_ℂ = 0 := by
    have hMv : toeplitz (star φ * φ) v = D (A u) + R₁ v := by
      have h1 : toeplitz (star φ * φ) = A + R₁ :=
        @eq_add_of_sub_eq (HardySpace →L[ℂ] HardySpace) _ _ _ _ hA_eq.symm
      rw [h1, add_apply]
      have h2 : A v = D (A u) := by
        change (A * D) u = (D * A) u
        rw [hAD]
      rw [h2]
    rw [hMv, inner_add_right, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
      hD_repr (A u) i hi, hR₁_repr v i hi, add_zero]
  let S_v : Finset ℕ := (Finset.range K).filter fun j ↦ hardyBasis.repr v j ≠ 0
  have hSv_ne : S_v.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hv_ne
    apply hardyBasis.repr.injective
    ext j
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
    by_cases hj : j < K
    · by_contra hj0
      have hjmem : j ∈ S_v := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj0⟩
      rw [hEmpty] at hjmem
      exact Finset.notMem_empty j hjmem
    · exact hD_repr u j (by omega)
  let d : ℕ := S_v.max' hSv_ne
  have hd_mem : d ∈ S_v := Finset.max'_mem S_v hSv_ne
  have hd_ne : hardyBasis.repr v d ≠ 0 := (Finset.mem_filter.mp hd_mem).2
  have hv_coeff_gt : ∀ j : ℕ, d < j → hardyBasis.repr v j = 0 := by
    intro j hj
    by_cases hjK : j < K
    · by_contra hj0
      have hjmem : j ∈ S_v := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, hj0⟩
      have hle := Finset.le_max' S_v j hjmem
      omega
    · exact hD_repr u j (by omega)
  have hv_sum : v = ∑ j ∈ Finset.range (d + 1), hardyBasis.repr v j • hardyBasis j := by
    conv_lhs => rw [← (hardyBasis.hasSum_repr v).tsum_eq]
    exact tsum_eq_sum fun j hj ↦ by
      rw [hv_coeff_gt j (by simpa [Finset.mem_range] using hj), zero_smul]
  have hi_ge : K ≤ d + M + N := by omega
  have hzero : ⟪hardyBasis (d + M + N), toeplitz (star φ * φ) v⟫_ℂ = 0 :=
    hM_repr (d + M + N) hi_ge
  have hinner (c : ℂ) (j : ℕ) :
      ⟪hardyBasis (d + M + N), (toeplitz (star φ * φ)) (c • hardyBasis j)⟫_ℂ =
        c * fourierCoeff (star φ * φ) ((d + M + N : ℕ) - (j : ℤ)) := by
    rw [map_smul]
    rw [@inner_smul_right ℂ HardySpace _ _ _ (hardyBasis (d + M + N)) _ c]
    rw [inner_hardyBasis_toeplitz_hardyBasis]
  have hcalc : ⟪hardyBasis (d + M + N), toeplitz (star φ * φ) v⟫_ℂ =
      hardyBasis.repr v d * fourierCoeff (star φ * φ) ((M : ℤ) + (N : ℤ)) := by
    conv_lhs => rw [hv_sum, map_sum, inner_sum]
    rw [Finset.sum_eq_single d]
    · refine (hinner (hardyBasis.repr v d) d).trans ?_
      congr 2
      push_cast
      ring
    · intro j hj hjd
      have hjlt : j < d + 1 := Finset.mem_range.mp hj
      refine (hinner (hardyBasis.repr v j) j).trans ?_
      rw [hfc_prod_gt _ (by omega), mul_zero]
    · intro hd'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd'
  rw [hcalc] at hzero
  exact mul_ne_zero hd_ne hfc_prod_top hzero

/-- A trigonometric polynomial Toeplitz operator having both a nonzero negative Fourier mode and
a nonzero positive Fourier mode is binormal if and only if it is normal. -/
theorem isBinormal_toeplitz_iff_isStarNormal_of_trigPoly
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ _root_.Submodule.span ℂ (Set.range (fourierLp (T := 1) ∞)))
    (hneg : ∃ m : ℤ, m < 0 ∧ fourierCoeff φ m ≠ 0)
    (hpos : ∃ n : ℤ, 0 < n ∧ fourierCoeff φ n ≠ 0) :
    PaperLib.ContinuousLinearMap.IsBinormal (toeplitz φ) ↔ IsStarNormal (toeplitz φ) := by
  refine ⟨fun hbin ↦ ?_, fun hnorm ↦ PaperLib.IsStarNormal.isBinormal hnorm⟩
  obtain ⟨M, N, hM1, hN1, hmin, hmax, hM_ne, hN_ne⟩ :=
    exists_neg_pos_fourier_bounds_of_trigPoly hφ hneg hpos
  obtain ⟨hfc_star_neg, hfc_prod_gt, hfc_prod_top⟩ :=
    fourierCoeff_star_mul_bounds hmin hmax hM_ne hN_ne
  let K : ℕ := max M N
  have hhankel₁_basis (j : ℕ) (hj : K ≤ j) : hankel φ (hardyBasis j) = 0 := by
    apply negativeHardyBasis.repr.injective
    ext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
      inner_negativeHardyBasis_hankel_hardyBasis]
    exact hmin (-(i : ℤ) - 1 - j) (by omega)
  have hhankel₂_basis (j : ℕ) (hj : K ≤ j) : hankel (star φ) (hardyBasis j) = 0 := by
    apply negativeHardyBasis.repr.injective
    ext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
      inner_negativeHardyBasis_hankel_hardyBasis]
    exact hfc_star_neg (-(i : ℤ) - 1 - j) (by omega)
  let A : HardySpace →L[ℂ] HardySpace := (toeplitz φ).adjoint * toeplitz φ
  let B : HardySpace →L[ℂ] HardySpace := toeplitz φ * (toeplitz φ).adjoint
  let R₁ : HardySpace →L[ℂ] HardySpace := (hankel φ).adjoint ∘L hankel φ
  let R₂ : HardySpace →L[ℂ] HardySpace := (hankel (star φ)).adjoint ∘L hankel (star φ)
  let D : HardySpace →L[ℂ] HardySpace := R₂ - R₁
  have hA_eq : A = toeplitz (star φ * φ) - R₁ := toeplitz_adjoint_mul_toeplitz φ
  have hB_eq : B = toeplitz (star φ * φ) - R₂ := toeplitz_mul_adjoint_toeplitz φ
  have hB_sub : B = A - D := by
    rw [hA_eq, hB_eq]
    simp only [D]
    abel
  have hAD : A * D = D * A := by
    have hAB : A * B = B * A := hbin.eq
    rw [hB_sub, @mul_sub (HardySpace →L[ℂ] HardySpace) _ A A D,
      @sub_mul (HardySpace →L[ℂ] HardySpace) _ A D A] at hAB
    have hsub := congrArg (fun X ↦ A * A - X) hAB
    rw [@sub_sub_cancel (HardySpace →L[ℂ] HardySpace) _,
      @sub_sub_cancel (HardySpace →L[ℂ] HardySpace) _] at hsub
    exact hsub
  have hR_repr (b : LinfT) (hb : ∀ j : ℕ, K ≤ j → hankel b (hardyBasis j) = 0)
      (v : HardySpace) (i : ℕ) (hi : K ≤ i) :
      hardyBasis.repr (((hankel b).adjoint ∘L hankel b) v) i = 0 := by
    rw [HilbertBasis.repr_apply_apply, _root_.ContinuousLinearMap.comp_apply,
      _root_.ContinuousLinearMap.adjoint_inner_right,
      ← _root_.ContinuousLinearMap.adjoint_inner_left, ← _root_.ContinuousLinearMap.comp_apply]
    change ⟪((hankel b).adjoint ∘L hankel b) (hardyBasis i), v⟫_ℂ = 0
    rw [_root_.ContinuousLinearMap.comp_apply, hb i hi, map_zero, inner_zero_left]
  have hD_repr (u : HardySpace) (i : ℕ) (hi : K ≤ i) : hardyBasis.repr (D u) i = 0 := by
    have h2 : hardyBasis.repr (R₂ u) i = 0 := hR_repr (star φ) hhankel₂_basis u i hi
    have h1 : hardyBasis.repr (R₁ u) i = 0 := hR_repr φ hhankel₁_basis u i hi
    change hardyBasis.repr (R₂ u - R₁ u) i = 0
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, h2, h1, sub_self]
  have hD_zero : D = 0 :=
    eq_zero_of_comm_toeplitz_star_mul φ hM1 hN1 hfc_prod_gt hfc_prod_top A R₁ D
      hA_eq hAD (hR_repr φ hhankel₁_basis) hD_repr
  rw [hD_zero, @sub_zero (HardySpace →L[ℂ] HardySpace) _] at hB_sub
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, _root_.ContinuousLinearMap.star_eq_adjoint]
  exact hB_sub.symm

end ToeplitzBinormality

section BoundedType

/-- An essentially bounded circle symbol `φ ∈ L∞(𝕋)` has *bounded type* (`φ ∈ H^∞ / H^∞`) if
there exist `φ₁, φ₂ ∈ hardyMultiplierAlgebra` with `(φ₂ : L∞) ≠ 0` and `(φ₂ : L∞) * φ = φ₁`. -/
@[expose] def IsBoundedType (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  ∃ φ₁ φ₂ : hardyMultiplierAlgebra,
    (φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ≠ 0 ∧
      (φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) * φ = φ₁

/-- Definitional expansion of `PaperLib.BlockToeplitz.IsBoundedType`. -/
theorem isBoundedType_def (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsBoundedType φ =
      (∃ φ₁ φ₂ : hardyMultiplierAlgebra,
        (φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ≠ 0 ∧
          (φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) * φ = φ₁) := rfl

/-- Characterization of `PaperLib.BlockToeplitz.IsBoundedType`. -/
@[grind =]
theorem isBoundedType_iff (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsBoundedType φ ↔
      ∃ φ₁ φ₂ : hardyMultiplierAlgebra,
        (φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ≠ 0 ∧
          (φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) * φ = φ₁ := Iff.rfl

/-- Every nonzero bounded analytic multiplier in `hardyMultiplierAlgebra` is nonzero almost
everywhere on the circle. -/
theorem ae_ne_zero_of_mem_hardyMultiplierAlgebra
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (ha0 : a ≠ 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, a t ≠ 0 := by
  let f : HardySpace := toeplitz a (hardyBasis 0)
  have hfae : (f : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
    change ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] _
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
    filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
      coeFn_fourierLp (T := 1) 2 0] with t ht h0
    rw [ht, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, smul_eq_mul,
      mul_one]
  have hf0 : f ≠ 0 := fun h0 ↦ ha0 <| Lp.ext <| by
    have hfz : (f : L2T) = 0 := congrArg Subtype.val h0
    filter_upwards [hfae, hfz ▸ Lp.coeFn_zero ℂ 2 μT, Lp.coeFn_zero ℂ ∞ μT] with t ht h2 hinf
    rw [hinf, ← ht, h2]
  filter_upwards [HardySpace.ae_ne_zero hf0, hfae] with t hne heq
  exact heq ▸ hne

private lemma ae_ne_zero_iff_ne_zero_of_mem_hardyMultiplierAlgebra
    {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    (∀ᵐ t ∂AddCircle.haarAddCircle, a t ≠ 0) ↔ a ≠ 0 :=
  ⟨fun h h0 ↦ by
    obtain ⟨t, ht, ht0⟩ := (h.and (h0 ▸ Lp.coeFn_zero ℂ ∞ μT)).exists
    exact ht ht0,
   ae_ne_zero_of_mem_hardyMultiplierAlgebra ha⟩

/-- Almost-everywhere quotient characterization of `PaperLib.BlockToeplitz.IsBoundedType`: `φ` has
bounded type if and only if `φ = φ₁ / φ₂` almost everywhere for `φ₁, φ₂ ∈ hardyMultiplierAlgebra`
with `φ₂` nonzero almost everywhere. -/
theorem isBoundedType_iff_ae_div (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsBoundedType φ ↔
      ∃ φ₁ φ₂ : hardyMultiplierAlgebra,
        (∀ᵐ t ∂AddCircle.haarAddCircle,
          (φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t ≠ 0) ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle,
          φ t = (φ₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t /
            (φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t := by
  rw [isBoundedType_iff]
  refine exists₂_congr fun φ₁ φ₂ ↦ ?_
  rw [← ae_ne_zero_iff_ne_zero_of_mem_hardyMultiplierAlgebra φ₂.property]
  refine and_congr_right fun hne ↦ ⟨fun hmul ↦ ?_, fun hdiv ↦ Lp.ext ?_⟩
  · filter_upwards [hne, hmul ▸ Lp.coeFn_mul (φ₂ : LinfT) φ] with t ht hprod
    rw [Pi.mul_apply] at hprod
    exact eq_div_of_mul_eq ht (by rw [mul_comm, hprod])
  · filter_upwards [hne, hdiv, Lp.coeFn_mul (φ₂ : LinfT) φ] with t ht hd hprod
    rw [hprod, Pi.mul_apply, hd, mul_div_cancel₀ _ ht]

/-- Every analytic multiplier in `hardyMultiplierAlgebra` has bounded type. -/
theorem isBoundedType_of_mem_hardyMultiplierAlgebra
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : φ ∈ hardyMultiplierAlgebra) :
    IsBoundedType φ :=
  ⟨⟨φ, hφ⟩, 1, one_ne_zero, by simp⟩

/-- Every Fourier monomial `fourierLp ∞ k` (`k : ℤ`) has bounded type. -/
theorem isBoundedType_fourierLp (k : ℤ) : IsBoundedType (fourierLp (T := 1) ∞ k) := by
  by_cases hk : 0 ≤ k
  · exact isBoundedType_of_mem_hardyMultiplierAlgebra
      ((fourierLp_mem_hardyMultiplierAlgebra_iff k).mpr hk)
  · have hmem : fourierLp (T := 1) ∞ (-k) ∈ hardyMultiplierAlgebra :=
      (fourierLp_mem_hardyMultiplierAlgebra_iff (-k)).mpr (by omega)
    have hne : fourierLp (T := 1) ∞ (-k) ≠ 0 := by
      intro h0
      have h1 : fourierCoeff (fourierLp (T := 1) ∞ (-k)) (-k) = 0 := by
        rw [h0, fourierCoeff_lp_zero]
      rw [fourierCoeff_fourierLp, ite_eq_left rfl] at h1
      exact one_ne_zero h1
    have hmul : fourierLp (T := 1) ∞ (-k) * fourierLp (T := 1) ∞ k = 1 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-k)) (fourierLp (T := 1) ∞ k),
        coeFn_fourierLp (T := 1) ∞ (-k), coeFn_fourierLp (T := 1) ∞ k,
        Lp.coeFn_one (E := ℂ) (μ := μT)] with t hm h1 h2 ho
      rw [hm, Pi.mul_apply, h1, h2, ho, Pi.one_apply, ← fourier_add, neg_add_cancel, fourier_zero]
    exact ⟨1, ⟨fourierLp (T := 1) ∞ (-k), hmem⟩, hne, hmul⟩

private lemma mul_ne_zero_of_mem_hardyMultiplierAlgebra
    {a b : LinfT} (ha : a ∈ hardyMultiplierAlgebra) (hb : b ∈ hardyMultiplierAlgebra)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : a * b ≠ 0 := by
  have hmul : ∀ᵐ t ∂μT, (a * b) t ≠ 0 := by
    filter_upwards [Lp.coeFn_mul a b, ae_ne_zero_of_mem_hardyMultiplierAlgebra ha ha0,
      ae_ne_zero_of_mem_hardyMultiplierAlgebra hb hb0] with t ht ha' hb'
    rw [ht, Pi.mul_apply]
    exact mul_ne_zero ha' hb'
  exact (ae_ne_zero_iff_ne_zero_of_mem_hardyMultiplierAlgebra (mul_mem ha hb)).mp hmul

/-- Bounded-type symbols are closed under addition. -/
theorem IsBoundedType.add {φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : IsBoundedType φ) (hψ : IsBoundedType ψ) : IsBoundedType (φ + ψ) := by
  obtain ⟨φ₁, φ₂, hφ2ne, hφeq⟩ := (isBoundedType_iff φ).mp hφ
  obtain ⟨ψ₁, ψ₂, hψ2ne, hψeq⟩ := (isBoundedType_iff ψ).mp hψ
  refine ⟨ψ₂ * φ₁ + φ₂ * ψ₁, φ₂ * ψ₂,
    mul_ne_zero_of_mem_hardyMultiplierAlgebra φ₂.property ψ₂.property hφ2ne hψ2ne, ?_⟩
  push_cast
  calc (φ₂ : LinfT) * (ψ₂ : LinfT) * (φ + ψ)
      = (ψ₂ : LinfT) * ((φ₂ : LinfT) * φ) + (φ₂ : LinfT) * ((ψ₂ : LinfT) * ψ) := by ring
    _ = (ψ₂ : LinfT) * φ₁ + (φ₂ : LinfT) * ψ₁ := by rw [hφeq, hψeq]

/-- Bounded-type symbols are closed under multiplication. -/
theorem IsBoundedType.mul {φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : IsBoundedType φ) (hψ : IsBoundedType ψ) : IsBoundedType (φ * ψ) := by
  obtain ⟨φ₁, φ₂, hφ2ne, hφeq⟩ := (isBoundedType_iff φ).mp hφ
  obtain ⟨ψ₁, ψ₂, hψ2ne, hψeq⟩ := (isBoundedType_iff ψ).mp hψ
  refine ⟨φ₁ * ψ₁, φ₂ * ψ₂,
    mul_ne_zero_of_mem_hardyMultiplierAlgebra φ₂.property ψ₂.property hφ2ne hψ2ne, ?_⟩
  push_cast
  calc (φ₂ : LinfT) * (ψ₂ : LinfT) * (φ * ψ)
      = ((φ₂ : LinfT) * φ) * ((ψ₂ : LinfT) * ψ) := by ring
    _ = (φ₁ : LinfT) * (ψ₁ : LinfT) := by rw [hφeq, hψeq]

/-- Bounded-type symbols are closed under complex scalar multiplication. -/
theorem IsBoundedType.smul (c : ℂ) {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : IsBoundedType φ) : IsBoundedType (c • φ) := by
  obtain ⟨φ₁, φ₂, hφ2ne, hφeq⟩ := (isBoundedType_iff φ).mp hφ
  refine ⟨c • φ₁, φ₂, hφ2ne, ?_⟩
  push_cast
  rw [mul_smul_comm, hφeq]

end BoundedType

end BlockToeplitz

/-! ### Section 4: Concrete Positive and Negative Witnesses -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section BinormalWitnesses

private lemma shift2Op_eq_blockOp :
    shift2Op = blockOp (0 : ℂ →L[ℂ] ℂ) 1 0 0 := by
  ext x
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

/-- `ContinuousLinearMap.shift2Op` is binormal on `WithLp 2 (ℂ × ℂ)`. -/
theorem isBinormal_shift2Op : IsBinormal shift2Op := by
  rw [shift2Op_eq_blockOp, isBinormal_blockOp_iff]
  simp

/-- `ContinuousLinearMap.shift2Op` is not normal on `WithLp 2 (ℂ × ℂ)`. -/
theorem not_isStarNormal_shift2Op_block : ¬ IsStarNormal shift2Op := by
  rw [shift2Op_eq_blockOp, isStarNormal_blockOp_iff]
  rintro ⟨h1, -, -⟩
  have h := DFunLike.congr_fun h1 1
  norm_num at h

end BinormalWitnesses

end ContinuousLinearMap

namespace BlockToeplitz

section ToeplitzWitness

/-- **Concrete non-binormal Toeplitz operator**: the trigonometric polynomial Toeplitz operator
`T_{e₁ + 2 e₋₁}` on `H²(𝕋)` is not binormal. -/
theorem not_isBinormal_toeplitz_fourier_add :
    ¬ PaperLib.ContinuousLinearMap.IsBinormal
      (toeplitz (fourierLp (T := 1) ∞ 1 + (2 : ℂ) • fourierLp (T := 1) ∞ (-1))) := by
  let φ : LinfT := fourierLp (T := 1) ∞ 1 + (2 : ℂ) • fourierLp (T := 1) ∞ (-1)
  have hφ : φ ∈ _root_.Submodule.span ℂ (Set.range (fourierLp (T := 1) ∞)) :=
    _root_.Submodule.add_mem _ (_root_.Submodule.subset_span ⟨1, rfl⟩)
      (_root_.Submodule.smul_mem _ 2 (_root_.Submodule.subset_span ⟨-1, rfl⟩))
  have hneg : ∃ m : ℤ, m < 0 ∧ fourierCoeff φ m ≠ 0 := by
    refine ⟨-1, by omega, ?_⟩
    simp only [φ, fourierCoeff_lp_add, fourierCoeff_lp_smul, fourierCoeff_fourierLp]
    norm_num
  have hpos : ∃ n : ℤ, 0 < n ∧ fourierCoeff φ n ≠ 0 := by
    refine ⟨1, by omega, ?_⟩
    simp only [φ, fourierCoeff_lp_add, fourierCoeff_lp_smul, fourierCoeff_fourierLp]
    norm_num
  rw [isBinormal_toeplitz_iff_isStarNormal_of_trigPoly hφ hneg hpos]
  intro hnorm
  have hnorm_eq :=
    (_root_.ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hnorm) (hardyBasis 0)
  have hTneg : toeplitz (fourierLp (T := 1) ∞ (-1)) (hardyBasis 0) = 0 := by
    rw [toeplitz_apply_eq_zero_iff, coe_hardyBasis, Nat.cast_zero,
      fourierLp_smul_fourierBasis, add_zero]
    exact fourierBasis_mem_hardySubmodule_orthogonal 0
  have hT_val : toeplitz φ (hardyBasis 0) = hardyBasis 1 := by
    simp [φ, map_add, map_smul, hTneg, toeplitz_fourierLp_one_hardyBasis]
  have hTadj_val : (toeplitz φ).adjoint (hardyBasis 0) = (2 : ℂ) • hardyBasis 1 := by
    have hstar : star φ = fourierLp (T := 1) ∞ (-1) + (2 : ℂ) • fourierLp (T := 1) ∞ 1 := by
      simp [φ, star_add, star_smul]
    rw [adjoint_toeplitz, hstar, map_add, map_smul, add_apply, smul_apply, hTneg,
      toeplitz_fourierLp_one_hardyBasis, zero_add]
  rw [hT_val, hTadj_val, hardyBasis.orthonormal.1 1, norm_smul, hardyBasis.orthonormal.1 1,
    mul_one] at hnorm_eq
  norm_num at hnorm_eq

end ToeplitzWitness

end BlockToeplitz

end PaperLib
