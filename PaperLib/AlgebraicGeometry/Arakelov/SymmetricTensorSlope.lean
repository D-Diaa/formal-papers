module

public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.DualShortVector
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.FramedLattice
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.KroneckerFrame
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.TensorContraction
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.AdelicSlopeBound
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.SymmetricPowerSlope

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Tensor Slopes and Huayi Chen's Tensor-Product Maximal Slope Theorem

This headline Pillar-I module unifies `DualShortVector`, `FramedLattice`, `KroneckerFrame`,
`TensorContraction`, `AdelicSlopeBound`, and `SymmetricPowerSlope` to establish Huayi Chen's sharp
tensor-product maximal Arakelov slope bound over `Spec ℤ`, iterated tensor-power and symmetric
subbundle maximal slope bounds, twisted jet-target fiber bounds, and concrete sharpness witnesses.

## Main declarations

* `FramedLattice.subspaceCovolume_eq_frameSubspaceCovolume`, `FramedLattice.maxSlope_reindex`,
  `FramedLattice.tensor`, `FramedLattice.tensor_dual`, `FramedLattice.maxSlope_tensor_comm`.
* `FramedLattice.degree_tensor_pureTensorSubspace`, `FramedLattice.slope_tensor`,
  `FramedLattice.add_maxSlope_le_maxSlope_tensor`.
* `Arakelov.SymmetricTensorSlope.prodBasisCoordMap`, `FramedLattice.degree_tensor_le_left`,
  `FramedLattice.maxSlope_tensor_le`, `FramedLattice.maxSlope_tensor_eq_of_card_one_left`,
  `FramedLattice.isSlopeSemistable_tensor_of_card_one_left`.
* `FramedLattice.tensorPower`, `FramedLattice.maxSlope_tensorPower_le`,
  `FramedLattice.maxSlope_tensorPower_tensor_le`, `FramedLattice.symSubbundle`,
  `FramedLattice.maxSlope_symSubbundle_le`, `FramedLattice.maxSlope_symSubbundle_tensor_le`.
* `Arakelov.SymmetricTensorSlope.maxSlope_diagonalUnstable_tensor_self_bounds`,
  `Arakelov.SymmetricTensorSlope.maxSlope_tensorPower_lt_bostNaive`,
  `Arakelov.SymmetricTensorSlope.degree_tensor_trivial_entangledDiagLine`.

## References

* Huayi Chen (2010), *Maximal slope of tensor product of Hermitian vector bundles*, Journal of
  Algebraic Geometry **19**, 575–603 (Theorem 1.1, §3–§4, Corollary 4.2).
* Jean-Benoît Bost (2001), *Algebraic leaves of algebraic foliations over number fields*,
  Publications Mathématiques de l'IHÉS **93**, 161–221 (§4.1).
* Jean-Benoît Bost (1996), *Intrinsic heights of stable varieties and abelian varieties*, Duke
  Mathematical Journal **82**, 21–70 (Appendix A).
* Enrico Bombieri and Walter Gubler (2006), *Heights in Diophantine Geometry*, Cambridge University
  Press (§2.8).
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker
open Matrix Module Submodule

namespace Arakelov.SymmetricTensorSlope

/-! ### 1. Covolume Unification, Reindexing Stability, and Kronecker Tensor Bundle -/

namespace FramedLattice

section CovolumeAndReindex

variable {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']

private lemma nonempty_of_isSlopeSemistable {α : Type*} [Fintype α] [DecidableEq α]
    {E : FramedLattice α} (hss : Submodule.IsSlopeSemistable E.degree ⊤) : Nonempty α := by
  have hpos : 1 ≤ Module.finrank ℚ (⊤ : Submodule ℚ (α → ℚ)) :=
    Submodule.one_le_finrank_iff.mpr (Submodule.isSlopeSemistable_iff.mp hss).1
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hpos
  exact Fintype.card_pos_iff.mp hpos

private lemma maxSlope_eq_slope_of_isSlopeSemistable {α : Type*} [Fintype α] [DecidableEq α]
    {E : FramedLattice α} (hss : Submodule.IsSlopeSemistable E.degree ⊤) :
    E.maxSlope = E.slope :=
  (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
    (Submodule.isSlopeSemistable_iff.mp hss).1).mp hss

/-- Unification of `FramedLattice.subspaceCovolume` with `frameSubspaceCovolume E.frame`. -/
theorem subspaceCovolume_eq_frameSubspaceCovolume (E : FramedLattice ι)
    (U : Submodule ℚ (ι → ℚ)) : E.subspaceCovolume U = frameSubspaceCovolume E.frame U :=
  (frameSubspaceCovolume_eq_of_basis E.frame (canonicalIntBasis U)).symm

/-- Expression of `FramedLattice.degree` directly in terms of `frameSubspaceCovolume E.frame`. -/
theorem degree_eq_neg_log_frameSubspaceCovolume (E : FramedLattice ι)
    (U : Submodule ℚ (ι → ℚ)) : E.degree U = -Real.log (frameSubspaceCovolume E.frame U) := by
  rw [degree, E.subspaceCovolume_eq_frameSubspaceCovolume U]

/-- Reindexing a Euclidean bundle along `Equiv.refl ι` is the identity. -/
theorem reindex_refl (E : FramedLattice ι) : E.reindex (Equiv.refl ι) = E :=
  FramedLattice.ext (Matrix.ext fun _ _ ↦ rfl)

/-- Successive coordinate reindexings compose functorially. -/
theorem reindex_trans (e₁ : ι ≃ ι') (e₂ : ι' ≃ ι'') (E : FramedLattice ι) :
    (E.reindex e₁).reindex e₂ = E.reindex (e₁.trans e₂) :=
  FramedLattice.ext (Matrix.ext fun _ _ ↦ rfl)

/-- Coordinate reindexing along `e : ι ≃ ι'` preserves the Arakelov degree of mapped subspaces. -/
theorem degree_reindex (e : ι ≃ ι') (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) :
    (E.reindex e).degree (U.map (LinearEquiv.funCongrLeft ℚ ℚ e.symm).toLinearMap) = E.degree U :=
  congrArg (fun x ↦ -Real.log x) (E.subspaceCovolume_reindex e U)

/-- Comap form of `degree_reindex` for subspaces `W : Submodule ℚ (ι' → ℚ)`. -/
theorem degree_reindex_comap (e : ι ≃ ι') (E : FramedLattice ι) (W : Submodule ℚ (ι' → ℚ)) :
    (E.reindex e).degree W =
      E.degree (W.comap (LinearEquiv.funCongrLeft ℚ ℚ e.symm).toLinearMap) := by
  set φ : (ι → ℚ) ≃ₗ[ℚ] (ι' → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  conv_lhs => rw [← Submodule.map_comap_eq_self (f := φ.toLinearMap) (q := W)
    (le_top.trans φ.range.ge)]
  exact E.degree_reindex e (W.comap φ.toLinearMap)

/-- Coordinate reindexing along `e : ι ≃ ι'` preserves the Arakelov slope of mapped subspaces. -/
theorem arakelovSlope_reindex (e : ι ≃ ι') (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) :
    Submodule.arakelovSlope (E.reindex e).degree
        (U.map (LinearEquiv.funCongrLeft ℚ ℚ e.symm).toLinearMap) =
      Submodule.arakelovSlope E.degree U := by
  set φ : (ι → ℚ) ≃ₗ[ℚ] (ι' → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  rw [Submodule.arakelovSlope_def, Submodule.arakelovSlope_def, E.degree_reindex e U,
    (U.equivMapOfInjective φ.toLinearMap φ.injective).finrank_eq.symm]

/-- Comap form of `arakelovSlope_reindex` for subspaces `W : Submodule ℚ (ι' → ℚ)`. -/
theorem arakelovSlope_reindex_comap (e : ι ≃ ι') (E : FramedLattice ι)
    (W : Submodule ℚ (ι' → ℚ)) : Submodule.arakelovSlope (E.reindex e).degree W =
      Submodule.arakelovSlope E.degree
        (W.comap (LinearEquiv.funCongrLeft ℚ ℚ e.symm).toLinearMap) := by
  set φ : (ι → ℚ) ≃ₗ[ℚ] (ι' → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  conv_lhs => rw [← Submodule.map_comap_eq_self (f := φ.toLinearMap) (q := W)
    (le_top.trans φ.range.ge)]
  exact E.arakelovSlope_reindex e (W.comap φ.toLinearMap)

/-- Coordinate reindexing preserves the ambient Arakelov slope `E.slope`. -/
theorem slope_reindex (e : ι ≃ ι') (E : FramedLattice ι) : (E.reindex e).slope = E.slope := by
  rw [slope_eq_frameSlope, slope_eq_frameSlope, E.frameSlope_reindex e]

/-- Coordinate reindexing preserves the maximal Arakelov slope `E.maxSlope`. -/
theorem maxSlope_reindex (e : ι ≃ ι') (E : FramedLattice ι) :
    (E.reindex e).maxSlope = E.maxSlope := by
  by_cases hne : Nonempty ι
  · have _ : Nonempty ι := hne
    have _ : Nonempty ι' := e.nonempty_congr.mp hne
    set φ : (ι → ℚ) ≃ₗ[ℚ] (ι' → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
    obtain ⟨W₀, hW₀_ne, _, hW₀_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
      (d := (E.reindex e).degree) (top_ne_bot : (⊤ : Submodule ℚ (ι' → ℚ)) ≠ ⊥)
    obtain ⟨U₀, hU₀_ne, _, hU₀_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
      (d := E.degree) (top_ne_bot : (⊤ : Submodule ℚ (ι → ℚ)) ≠ ⊥)
    refine le_antisymm ?_ ?_
    · change Submodule.maximalArakelovSlope (E.reindex e).degree ⊤ ≤ _
      rw [← hW₀_eq, E.arakelovSlope_reindex_comap e W₀]
      have hcomap_ne : W₀.comap φ.toLinearMap ≠ ⊥ := fun hbot ↦ hW₀_ne (by
        rw [← Submodule.map_comap_eq_self (f := φ.toLinearMap) (q := W₀)
          (le_top.trans φ.range.ge), hbot, Submodule.map_bot])
      exact Submodule.arakelovSlope_le_maximalArakelovSlope (d := E.degree) hcomap_ne le_top
    · change Submodule.maximalArakelovSlope E.degree ⊤ ≤ _
      rw [← hU₀_eq, ← E.arakelovSlope_reindex e U₀]
      have hmap_ne : U₀.map φ.toLinearMap ≠ ⊥ := fun hbot ↦ hU₀_ne (by
        rw [← Submodule.comap_map_eq_of_injective φ.injective U₀, hbot, Submodule.comap_bot,
          LinearEquiv.ker])
      exact Submodule.arakelovSlope_le_maximalArakelovSlope
        (d := (E.reindex e).degree) hmap_ne le_top
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    have hempty' : IsEmpty ι' := e.isEmpty_congr.mp hempty
    have hset₁ : {U : Submodule ℚ (ι' → ℚ) | U ≠ ⊥ ∧ U ≤ ⊤} = ∅ :=
      Set.ext fun U ↦ by simp [Subsingleton.elim U ⊥]
    have hset₂ : {U : Submodule ℚ (ι → ℚ) | U ≠ ⊥ ∧ U ≤ ⊤} = ∅ :=
      Set.ext fun U ↦ by simp [Subsingleton.elim U ⊥]
    change Submodule.maximalArakelovSlope (E.reindex e).degree ⊤ =
      Submodule.maximalArakelovSlope E.degree ⊤
    rw [Submodule.maximalArakelovSlope_def, Submodule.maximalArakelovSlope_def, hset₁, hset₂]
    simp

/-- Coordinate reindexing preserves Arakelov slope-semistability. -/
theorem isSlopeSemistable_reindex_iff (e : ι ≃ ι') (E : FramedLattice ι) :
    Submodule.IsSlopeSemistable (E.reindex e).degree ⊤ ↔
      Submodule.IsSlopeSemistable E.degree ⊤ := by
  by_cases hne : Nonempty ι
  · have _ : Nonempty ι := hne
    have _ : Nonempty ι' := e.nonempty_congr.mp hne
    rw [Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot,
      Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot]
    change (E.reindex e).maxSlope = (E.reindex e).slope ↔ E.maxSlope = E.slope
    rw [E.maxSlope_reindex e, E.slope_reindex e]
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    have hempty' : IsEmpty ι' := e.isEmpty_congr.mp hempty
    simp [Submodule.isSlopeSemistable_iff, Subsingleton.elim (⊤ : Submodule ℚ (ι → ℚ)) ⊥,
      Subsingleton.elim (⊤ : Submodule ℚ (ι' → ℚ)) ⊥]

/-- Coordinate reindexing preserves strict Arakelov slope-stability. -/
theorem isSlopeStable_reindex_iff (e : ι ≃ ι') (E : FramedLattice ι) :
    Submodule.IsSlopeStable (E.reindex e).degree ⊤ ↔ Submodule.IsSlopeStable E.degree ⊤ := by
  set φ : (ι → ℚ) ≃ₗ[ℚ] (ι' → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  have hsl : Submodule.arakelovSlope (E.reindex e).degree ⊤ = Submodule.arakelovSlope E.degree ⊤ :=
    E.slope_reindex e
  rw [Submodule.isSlopeStable_iff, Submodule.isSlopeStable_iff]
  refine ⟨fun ⟨htop', hst'⟩ ↦ ?_, fun ⟨htop, hst⟩ ↦ ?_⟩
  · have htop : (⊤ : Submodule ℚ (ι → ℚ)) ≠ ⊥ := fun hbot ↦ htop' (by
      rw [← φ.range, ← Submodule.map_top, hbot, Submodule.map_bot])
    refine ⟨htop, fun U hU hU_lt ↦ ?_⟩
    have hmap_ne : U.map φ.toLinearMap ≠ ⊥ := fun hbot ↦ hU (by
      rw [← Submodule.comap_map_eq_of_injective φ.injective U, hbot, Submodule.comap_bot,
        LinearEquiv.ker])
    have hmap_lt : U.map φ.toLinearMap < ⊤ := lt_of_le_of_ne le_top fun hEq ↦ hU_lt.ne (by
      rw [← Submodule.comap_map_eq_of_injective φ.injective U, hEq, Submodule.comap_top])
    have hlt := hst' (U.map φ.toLinearMap) hmap_ne hmap_lt
    rwa [E.arakelovSlope_reindex e U, hsl] at hlt
  · have htop' : (⊤ : Submodule ℚ (ι' → ℚ)) ≠ ⊥ := fun hbot ↦ htop (by
      rw [← Submodule.comap_top φ.toLinearMap, hbot, Submodule.comap_bot, LinearEquiv.ker])
    refine ⟨htop', fun W hW hW_lt ↦ ?_⟩
    have hmap_W : (W.comap φ.toLinearMap).map φ.toLinearMap = W :=
      Submodule.map_comap_eq_self (le_top.trans φ.range.ge)
    have hcomap_ne : W.comap φ.toLinearMap ≠ ⊥ := fun hbot ↦ hW (by
      rw [← hmap_W, hbot, Submodule.map_bot])
    have hcomap_lt : W.comap φ.toLinearMap < ⊤ := lt_of_le_of_ne le_top fun hEq ↦ hW_lt.ne (by
      rw [← hmap_W, hEq, Submodule.map_top, LinearEquiv.range])
    have hlt := hst (W.comap φ.toLinearMap) hcomap_ne hcomap_lt
    rwa [← E.arakelovSlope_reindex_comap e W, ← hsl] at hlt

/-- Every rank-`1` Euclidean vector bundle (`Fintype.card ι = 1`) is strictly slope-stable. -/
theorem isSlopeStable_of_card_one (E : FramedLattice ι) (hcard : Fintype.card ι = 1) :
    Submodule.IsSlopeStable E.degree ⊤ :=
  Submodule.isSlopeStable_of_finrank_eq_one (by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, hcard])

/-- Every rank-`1` Euclidean vector bundle (`Fintype.card ι = 1`) is slope-semistable. -/
theorem isSlopeSemistable_of_card_one (E : FramedLattice ι) (hcard : Fintype.card ι = 1) :
    Submodule.IsSlopeSemistable E.degree ⊤ :=
  (E.isSlopeStable_of_card_one hcard).isSlopeSemistable

/-- For a rank-`1` Euclidean vector bundle (`Fintype.card ι = 1`), `E.maxSlope = E.slope`. -/
theorem maxSlope_eq_slope_of_card_one (E : FramedLattice ι) (hcard : Fintype.card ι = 1) :
    E.maxSlope = E.slope :=
  maxSlope_eq_slope_of_isSlopeSemistable (E.isSlopeSemistable_of_card_one hcard)

end CovolumeAndReindex

section TensorBundle

variable {ι₁ ι₂ ι₁' ι₂' : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₁'] [DecidableEq ι₁'] [Fintype ι₂'] [DecidableEq ι₂']

/-- The *tensor product Euclidean vector bundle* `E.tensor F` on `ι₁ × ι₂`, equipped with the
Kronecker metric frame `kroneckerFrame E.frame F.frame = E.frame ⊗ₖ F.frame`. -/
def tensor (E : FramedLattice ι₁) (F : FramedLattice ι₂) : FramedLattice (ι₁ × ι₂) where
  frame := kroneckerFrame E.frame F.frame
  isUnit_det := isUnit_det_kroneckerFrame E.isUnit_det F.isUnit_det

/-- Metric frame of `E.tensor F`. -/
@[simp] theorem tensor_frame (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.tensor F).frame = kroneckerFrame E.frame F.frame := rfl

/-- Frame determinant of `E.tensor F`. -/
theorem tensor_det (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.tensor F).frame.det = E.frame.det ^ Fintype.card ι₂ * F.frame.det ^ Fintype.card ι₁ :=
  det_kroneckerFrame E.frame F.frame

/-- Absolute frame determinant of `E.tensor F`. -/
theorem abs_tensor_det (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    |(E.tensor F).frame.det| = |E.frame.det| ^ Fintype.card ι₂ * |F.frame.det| ^ Fintype.card ι₁ :=
  abs_det_kroneckerFrame E.frame F.frame

/-- Gram matrix of `E.tensor F`: `(E.tensor F).gram = kroneckerFrame E.gram F.gram`. -/
theorem tensor_gram (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.tensor F).gram = kroneckerFrame E.gram F.gram :=
  transpose_mul_kroneckerFrame E.frame F.frame

/-- Contragredient duality commutes with tensor products. -/
theorem tensor_dual (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.tensor F).dual = E.dual.tensor F.dual := by
  ext
  rw [dual_frame, tensor_frame, kroneckerFrame_inv E.isUnit_det F.isUnit_det,
    kroneckerFrame_transpose]
  rfl

/-- Scaling the left factor scales `E.tensor F` uniformly. -/
theorem tensor_scale_left (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.scale c hc).tensor F = (E.tensor F).scale c hc :=
  FramedLattice.ext (Matrix.ext fun _ _ ↦ by
    simp [tensor_frame, scale_frame, kroneckerFrame_apply, mul_assoc])

/-- Scaling the right factor scales `E.tensor F` uniformly. -/
theorem tensor_scale_right (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    E.tensor (F.scale c hc) = (E.tensor F).scale c hc :=
  FramedLattice.ext (Matrix.ext fun _ _ ↦ by
    simp only [tensor_frame, scale_frame, kroneckerFrame_apply, Matrix.smul_apply, smul_eq_mul]
    ring)

/-- Reindexing both tensor factors commutes with `FramedLattice.tensor` via `Equiv.prodCongr`. -/
theorem tensor_reindex (e₁ : ι₁ ≃ ι₁') (e₂ : ι₂ ≃ ι₂') (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) :
    (E.reindex e₁).tensor (F.reindex e₂) = (E.tensor F).reindex (Equiv.prodCongr e₁ e₂) :=
  FramedLattice.ext (Matrix.ext fun _ _ ↦ rfl)

/-- Swapping factors via `Equiv.prodComm ι₂ ι₁` identifies `F.tensor E` with `E.tensor F`. -/
theorem reindex_prodComm_tensor (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (F.tensor E).reindex (Equiv.prodComm ι₂ ι₁) = E.tensor F :=
  FramedLattice.ext (Matrix.ext fun _ _ ↦ by simp [tensor, mul_comm])

/-- Symmetry of ambient Arakelov slope under swapping tensor factors. -/
theorem slope_tensor_comm (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.tensor F).slope = (F.tensor E).slope := by
  rw [← reindex_prodComm_tensor E F, slope_reindex]

/-- Symmetry of maximal Arakelov slope under swapping tensor factors. -/
theorem maxSlope_tensor_comm (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.tensor F).maxSlope = (F.tensor E).maxSlope := by
  rw [← reindex_prodComm_tensor E F, maxSlope_reindex]

end TensorBundle

end FramedLattice

/-- The tensor product of two trivial Euclidean bundles is the trivial Euclidean bundle. -/
@[simp] theorem tensor_trivial_trivial (ι₁ ι₂ : Type*) [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] :
    (trivialFramedLattice ι₁).tensor (trivialFramedLattice ι₂) =
      trivialFramedLattice (ι₁ × ι₂) :=
  FramedLattice.ext (by
    simp [FramedLattice.tensor_frame, trivialFramedLattice_frame, kroneckerFrame_one])

/-! ### 2. Pure-Tensor Subbundles, Exact Slope Additivity, and Maximal Slope Lower Bound -/

/-- If `U₁ ≠ ⊥` and `U₂ ≠ ⊥`, their rational pure-tensor subspace `pureTensorSubspace U₁ U₂` is
nonzero. -/
theorem pureTensorSubspace_ne_bot {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {U₁ : Submodule ℚ (ι₁ → ℚ)} {U₂ : Submodule ℚ (ι₂ → ℚ)} (h₁ : U₁ ≠ ⊥) (h₂ : U₂ ≠ ⊥) :
    pureTensorSubspace U₁ U₂ ≠ ⊥ := by
  rw [← Submodule.one_le_finrank_iff, finrank_pureTensorSubspace]
  exact Nat.mul_pos (Submodule.one_le_finrank_iff.mpr h₁) (Submodule.one_le_finrank_iff.mpr h₂)

namespace FramedLattice

section PureTensorSlopes

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- **Pure-tensor covolume multiplicativity** in `E.tensor F`. -/
theorem subspaceCovolume_tensor_pureTensorSubspace (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) (U₁ : Submodule ℚ (ι₁ → ℚ)) (U₂ : Submodule ℚ (ι₂ → ℚ)) :
    (E.tensor F).subspaceCovolume (pureTensorSubspace U₁ U₂) =
      E.subspaceCovolume U₁ ^ Module.finrank ℚ U₂ *
        F.subspaceCovolume U₂ ^ Module.finrank ℚ U₁ := by
  rw [(E.tensor F).subspaceCovolume_eq_frameSubspaceCovolume,
    E.subspaceCovolume_eq_frameSubspaceCovolume, F.subspaceCovolume_eq_frameSubspaceCovolume,
    tensor_frame]
  exact frameSubspaceCovolume_pureTensorSubspace E.frame F.frame U₁ U₂

/-- **Pure-tensor Arakelov degree formula** in `E.tensor F`. -/
theorem degree_tensor_pureTensorSubspace (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    (U₁ : Submodule ℚ (ι₁ → ℚ)) (U₂ : Submodule ℚ (ι₂ → ℚ)) :
    (E.tensor F).degree (pureTensorSubspace U₁ U₂) =
      (Module.finrank ℚ U₂ : ℝ) * E.degree U₁ + (Module.finrank ℚ U₁ : ℝ) * F.degree U₂ := by
  have hpos₁ := E.subspaceCovolume_pos U₁
  have hpos₂ := F.subspaceCovolume_pos U₂
  rw [degree, E.subspaceCovolume_tensor_pureTensorSubspace F U₁ U₂,
    Real.log_mul (pow_ne_zero _ hpos₁.ne') (pow_ne_zero _ hpos₂.ne'),
    Real.log_pow, Real.log_pow, degree, degree]
  ring

/-- Ambient Arakelov degree of `E.tensor F`: `card ι₂ * E.degree ⊤ + card ι₁ * F.degree ⊤`. -/
theorem degree_tensor_top (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.tensor F).degree ⊤ =
      (Fintype.card ι₂ : ℝ) * E.degree ⊤ + (Fintype.card ι₁ : ℝ) * F.degree ⊤ := by
  rw [← pureTensorSubspace_top_top, E.degree_tensor_pureTensorSubspace F ⊤ ⊤, finrank_top,
    finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]

/-- Exact additivity of `frameSlope` on tensor products of nonempty Euclidean bundles. -/
theorem frameSlope_tensor [Nonempty ι₁] [Nonempty ι₂] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) : (E.tensor F).frameSlope = E.frameSlope + F.frameSlope := by
  have hr₁ : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr₂ : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← slope_eq_frameSlope, ← slope_eq_frameSlope, ← slope_eq_frameSlope,
    slope_eq, ← degree_top, E.degree_tensor_top F, Fintype.card_prod, Nat.cast_mul,
    slope_eq, ← degree_top, slope_eq, ← degree_top]
  field_simp [hr₁, hr₂]

/-- **Ambient Arakelov slope additivity**: `(E.tensor F).slope = E.slope + F.slope`. -/
theorem slope_tensor [Nonempty ι₁] [Nonempty ι₂] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) : (E.tensor F).slope = E.slope + F.slope := by
  rw [slope_eq_frameSlope, slope_eq_frameSlope, slope_eq_frameSlope, E.frameSlope_tensor F]

/-- **Pure-tensor subspace slope additivity** for `U₁ ≠ ⊥` and `U₂ ≠ ⊥`. -/
theorem arakelovSlope_tensor_pureTensorSubspace (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) {U₁ : Submodule ℚ (ι₁ → ℚ)} {U₂ : Submodule ℚ (ι₂ → ℚ)}
    (h₁ : U₁ ≠ ⊥) (h₂ : U₂ ≠ ⊥) :
    Submodule.arakelovSlope (E.tensor F).degree (pureTensorSubspace U₁ U₂) =
      Submodule.arakelovSlope E.degree U₁ + Submodule.arakelovSlope F.degree U₂ := by
  have hr₁_ne : (Module.finrank ℚ U₁ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Submodule.one_le_finrank_iff.mpr h₁))
  have hr₂_ne : (Module.finrank ℚ U₂ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Submodule.one_le_finrank_iff.mpr h₂))
  rw [Submodule.arakelovSlope_def, Submodule.arakelovSlope_def, Submodule.arakelovSlope_def,
    E.degree_tensor_pureTensorSubspace F U₁ U₂, finrank_pureTensorSubspace, Nat.cast_mul]
  field_simp [hr₁_ne, hr₂_ne]

/-- **Pure-Tensor Maximal Slope Lower Bound** (Bost 2001, §4.1, Chen 2010, §3): for Euclidean
bundles `E` and `F` on nonempty index types, `E.maxSlope + F.maxSlope ≤ (E.tensor F).maxSlope`. -/
theorem add_maxSlope_le_maxSlope_tensor [Nonempty ι₁] [Nonempty ι₂]
    (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    E.maxSlope + F.maxSlope ≤ (E.tensor F).maxSlope := by
  set M₁ := Submodule.maximalDestabilizing E.degree (top_ne_bot : (⊤ : Submodule ℚ (ι₁ → ℚ)) ≠ ⊥)
  set M₂ := Submodule.maximalDestabilizing F.degree (top_ne_bot : (⊤ : Submodule ℚ (ι₂ → ℚ)) ≠ ⊥)
  have hM₁_ne : M₁ ≠ ⊥ := Submodule.maximalDestabilizing_ne_bot E.degree top_ne_bot
  have hM₂_ne : M₂ ≠ ⊥ := Submodule.maximalDestabilizing_ne_bot F.degree top_ne_bot
  change Submodule.maximalArakelovSlope E.degree ⊤ + Submodule.maximalArakelovSlope F.degree ⊤ ≤
    Submodule.maximalArakelovSlope (E.tensor F).degree ⊤
  rw [← Submodule.arakelovSlope_maximalDestabilizing E.degree top_ne_bot,
    ← Submodule.arakelovSlope_maximalDestabilizing F.degree top_ne_bot,
    ← E.arakelovSlope_tensor_pureTensorSubspace F hM₁_ne hM₂_ne]
  exact Submodule.arakelovSlope_le_maximalArakelovSlope
    (d := (E.tensor F).degree) (pureTensorSubspace_ne_bot hM₁_ne hM₂_ne) le_top

/-- Degree-to-maximal-slope inequality: `E.degree U ≤ finrank ℚ U * E.maxSlope`. -/
theorem degree_le_finrank_mul_maxSlope (E : FramedLattice ι₁) (U : Submodule ℚ (ι₁ → ℚ)) :
    E.degree U ≤ (Module.finrank ℚ U : ℝ) * E.maxSlope := by
  rcases eq_or_ne U ⊥ with rfl | hU
  · simp
  · have hrk_pos : (0 : ℝ) < (Module.finrank ℚ U : ℝ) := by
      exact_mod_cast Submodule.one_le_finrank_iff.mpr hU
    have hle : Submodule.arakelovSlope E.degree U ≤ E.maxSlope :=
      Submodule.arakelovSlope_le_maximalArakelovSlope (d := E.degree) hU le_top
    rwa [Submodule.arakelovSlope_def, div_le_iff₀ hrk_pos, mul_comm] at hle

end PureTensorSlopes

end FramedLattice

/-! ### 3. Huayi Chen's Main Tensor-Product Maximal Slope Theorem -/

/-- Slicewise `ℚ`-linear coordinate embedding `(Fin r' × ι₂ → ℚ) →ₗ[ℚ] (ι₁ × ι₂ → ℚ)` induced on
the left tensor factor by `b₀ : Module.Basis (Fin r') ℤ U₀.intPoints`. -/
noncomputable def prodBasisCoordMap {ι₁ ι₂ : Type*} (U₀ : Submodule ℚ (ι₁ → ℚ)) {r' : ℕ}
    (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints) : (Fin r' × ι₂ → ℚ) →ₗ[ℚ] (ι₁ × ι₂ → ℚ) where
  toFun ω p := FramedLattice.basisCoordMap U₀ b₀ (fun k ↦ ω (k, p.2)) p.1
  map_add' _ _ := funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_assoc, Finset.mul_sum]

/-- Coordinate evaluation of `prodBasisCoordMap U₀ b₀`. -/
@[simp] theorem prodBasisCoordMap_apply {ι₁ ι₂ : Type*} (U₀ : Submodule ℚ (ι₁ → ℚ)) {r' : ℕ}
    (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints) (ω : Fin r' × ι₂ → ℚ) (p : ι₁ × ι₂) :
    prodBasisCoordMap U₀ b₀ ω p =
      FramedLattice.basisCoordMap U₀ b₀ (fun k ↦ ω (k, p.2)) p.1 := rfl

/-- Slicewise `ℤ`-linear coordinate embedding `(Fin r' × ι₂ → ℤ) →ₗ[ℤ] (ι₁ × ι₂ → ℤ)` induced on
the left tensor factor by `b₀ : Module.Basis (Fin r') ℤ U₀.intPoints`. -/
noncomputable def prodIntBasisCoordMap {ι₁ ι₂ : Type*} {U₀ : Submodule ℚ (ι₁ → ℚ)} {r' : ℕ}
    (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints) : (Fin r' × ι₂ → ℤ) →ₗ[ℤ] (ι₁ × ι₂ → ℤ) where
  toFun z p := ∑ k : Fin r', z (k, p.2) * (b₀ k : ι₁ → ℤ) p.1
  map_add' _ _ := funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_assoc, Finset.mul_sum]

/-- Coordinate evaluation of `prodIntBasisCoordMap b₀`. -/
@[simp] theorem prodIntBasisCoordMap_apply {ι₁ ι₂ : Type*} {U₀ : Submodule ℚ (ι₁ → ℚ)} {r' : ℕ}
    (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints) (z : Fin r' × ι₂ → ℤ) (p : ι₁ × ι₂) :
    prodIntBasisCoordMap b₀ z p = ∑ k : Fin r', z (k, p.2) * (b₀ k : ι₁ → ℤ) p.1 := rfl

/-- Compatibility of `prodIntBasisCoordMap` and `prodBasisCoordMap` under casting to `ℚ`. -/
theorem ratCast_prodIntBasisCoordMap {ι₁ ι₂ : Type*} {U₀ : Submodule ℚ (ι₁ → ℚ)} {r' : ℕ}
    (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints) (z : Fin r' × ι₂ → ℤ) :
    (fun p ↦ (prodIntBasisCoordMap b₀ z p : ℚ)) =
      prodBasisCoordMap U₀ b₀ (fun q ↦ (z q : ℚ)) :=
  funext fun _ ↦ by simp

/-- The product coordinate map `prodBasisCoordMap U₀ b₀` is injective. -/
theorem prodBasisCoordMap_injective {ι₁ : Type*} (ι₂ : Type*) [Finite ι₁]
    (U₀ : Submodule ℚ (ι₁ → ℚ)) {r' : ℕ} (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints) :
    Function.Injective (prodBasisCoordMap (ι₂ := ι₂) U₀ b₀) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ω hω
  ext ⟨k, j⟩
  have hslice : FramedLattice.basisCoordMap U₀ b₀ (fun k' ↦ ω (k', j)) = 0 :=
    funext fun i ↦ congrFun hω (i, j)
  exact congrFun (FramedLattice.basisCoordMap_injective U₀ b₀
    (hslice.trans (map_zero (FramedLattice.basisCoordMap U₀ b₀)).symm)) k

/-- The range of `prodBasisCoordMap U₀ b₀` equals `pureTensorSubspace U₀ ⊤`. -/
theorem range_prodBasisCoordMap {ι₁ : Type*} (ι₂ : Type*) [Finite ι₁]
    (U₀ : Submodule ℚ (ι₁ → ℚ)) {r' : ℕ} (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints) :
    LinearMap.range (prodBasisCoordMap (ι₂ := ι₂) U₀ b₀) =
      pureTensorSubspace U₀ (⊤ : Submodule ℚ (ι₂ → ℚ)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨ω, rfl⟩
    have hdecomp : prodBasisCoordMap (ι₂ := ι₂) U₀ b₀ ω =
        ∑ k : Fin r', fun (i, j) ↦ ((b₀ k : ι₁ → ℤ) i : ℚ) * ω (k, j) := by
      ext ⟨i, j⟩
      simp [Finset.sum_apply, mul_comm]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    exact pureTensor_mem_pureTensorSubspace (u₁ := fun i ↦ ((b₀ k : ι₁ → ℤ) i : ℚ))
      (u₂ := fun j ↦ ω (k, j)) (Submodule.mem_intPoints.mp (b₀ k).2) Submodule.mem_top
  · rintro _ ⟨u₁, hu₁, u₂, _, rfl⟩
    rw [← FramedLattice.range_basisCoordMap U₀ b₀] at hu₁
    obtain ⟨c, rfl⟩ := hu₁
    refine ⟨fun q ↦ c q.1 * u₂ q.2, ?_⟩
    ext ⟨i, j⟩
    simp only [prodBasisCoordMap_apply, FramedLattice.basisCoordMap_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pulling back `W₁ ≤ pureTensorSubspace U₀ ⊤` along `prodBasisCoordMap` preserves `finrank ℚ`. -/
theorem finrank_comap_prodBasisCoordMap {ι₁ ι₂ : Type*} [Finite ι₁]
    (U₀ : Submodule ℚ (ι₁ → ℚ)) {r' : ℕ} (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints)
    {W₁ : Submodule ℚ (ι₁ × ι₂ → ℚ)} (hW₁ : W₁ ≤ pureTensorSubspace U₀ ⊤) :
    Module.finrank ℚ ↥(W₁.comap (prodBasisCoordMap U₀ b₀)) = Module.finrank ℚ W₁ := by
  have hmap : (W₁.comap (prodBasisCoordMap U₀ b₀)).map (prodBasisCoordMap U₀ b₀) = W₁ :=
    Submodule.map_comap_eq_self ((range_prodBasisCoordMap ι₂ U₀ b₀).symm ▸ hW₁)
  have heq := ((W₁.comap (prodBasisCoordMap U₀ b₀)).equivMapOfInjective
    (prodBasisCoordMap U₀ b₀) (prodBasisCoordMap_injective ι₂ U₀ b₀)).finrank_eq
  rwa [hmap] at heq

/-- For every nonzero covector `ξ ≠ 0`, `finrank ℚ (ker (dotIntRat ξ)) < Fintype.card ι₁`. -/
theorem finrank_ker_dotIntRat_lt_card {ι₁ : Type*} [Fintype ι₁] {ξ : ι₁ → ℤ} (hξ : ξ ≠ 0) :
    Module.finrank ℚ (LinearMap.ker (dotIntRat ξ)) < Fintype.card ι₁ := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  have hlt : LinearMap.ker (dotIntRat ξ) < ⊤ := by
    refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    have hmem : (Pi.single i₀ (1 : ℚ) : ι₁ → ℚ) ∈ LinearMap.ker (dotIntRat ξ) :=
      hEq ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, dotIntRat_apply, Finset.sum_eq_single i₀] at hmem
    · simp only [Pi.single_eq_same, mul_one, Int.cast_eq_zero] at hmem
      exact hi₀ hmem
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · exact fun hnot ↦ absurd (Finset.mem_univ i₀) hnot
  simpa [finrank_top, Module.finrank_fintype_fun_eq_card] using
    Submodule.finrank_lt_finrank_of_lt hlt

namespace FramedLattice

section ChenTensorSlopeTheorem

section GeneralLeftFactor

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- **Left-Factor Subbundle Restriction Covolume Theorem** for `W₁ ≤ pureTensorSubspace U₀ ⊤`. -/
theorem subspaceCovolume_restrictSubbundle_tensor_comap
    (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    (U₀ : Submodule ℚ (ι₁ → ℚ)) {r' : ℕ} (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints)
    {W₁ : Submodule ℚ (ι₁ × ι₂ → ℚ)} (hW₁ : W₁ ≤ pureTensorSubspace U₀ ⊤) :
    ((E.restrictSubbundle U₀ b₀).tensor F).subspaceCovolume
        (W₁.comap (prodBasisCoordMap U₀ b₀)) =
      (E.tensor F).subspaceCovolume W₁ := by
  set E₀ : FramedLattice (Fin r') := E.restrictSubbundle U₀ b₀
  set φQ := prodBasisCoordMap (ι₂ := ι₂) U₀ b₀
  set φZ := prodIntBasisCoordMap (ι₂ := ι₂) b₀
  set W₀ : Submodule ℚ (Fin r' × ι₂ → ℚ) := W₁.comap φQ
  have hmap_W₀ : W₀.map φQ = W₁ :=
    Submodule.map_comap_eq_self ((range_prodBasisCoordMap ι₂ U₀ b₀).symm ▸ hW₁)
  have hmem_fwd {z : Fin r' × ι₂ → ℤ} (hz : z ∈ W₀.intPoints) : φZ z ∈ W₁.intPoints := by
    rw [Submodule.mem_intPoints, ratCast_prodIntBasisCoordMap, ← hmap_W₀]
    exact Submodule.mem_map_of_mem (Submodule.mem_intPoints.mp hz)
  have hφZ_inj : Function.Injective φZ := fun z₁ z₂ hz ↦ by
    have hQ : φQ (fun q ↦ (z₁ q : ℚ)) = φQ (fun q ↦ (z₂ q : ℚ)) := by
      rw [← ratCast_prodIntBasisCoordMap, ← ratCast_prodIntBasisCoordMap, hz]
    ext q
    exact_mod_cast congrFun (prodBasisCoordMap_injective ι₂ U₀ b₀ hQ) q
  have hmem_bwd {u : ι₁ × ι₂ → ℤ} (hu : u ∈ W₁.intPoints) : ∃ z ∈ W₀.intPoints, φZ z = u := by
    have huQ : (fun p ↦ (u p : ℚ)) ∈ W₁ := Submodule.mem_intPoints.mp hu
    obtain ⟨ω, hω⟩ : (fun p ↦ (u p : ℚ)) ∈ LinearMap.range φQ :=
      (range_prodBasisCoordMap ι₂ U₀ b₀).symm ▸ hW₁ huQ
    have hslice_mem (j : ι₂) : (fun i ↦ u (i, j)) ∈ U₀.intPoints := by
      rw [Submodule.mem_intPoints, ← range_basisCoordMap U₀ b₀]
      exact ⟨fun k ↦ ω (k, j), funext fun i ↦ congrFun hω (i, j)⟩
    let z : Fin r' × ι₂ → ℤ := fun q ↦ b₀.repr ⟨fun i ↦ u (i, q.2), hslice_mem q.2⟩ q.1
    have hφz : φZ z = u := funext fun ⟨i, j⟩ ↦ by
      simpa only [φZ, prodIntBasisCoordMap_apply, z, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrArg (fun x : U₀.intPoints ↦ (x : ι₁ → ℤ) i)
          (b₀.sum_repr ⟨fun i' ↦ u (i', j), hslice_mem j⟩)
    refine ⟨z, ?_, hφz⟩
    rw [Submodule.mem_intPoints, Submodule.mem_comap, ← ratCast_prodIntBasisCoordMap, hφz]
    exact huQ
  let fInt : W₀.intPoints →ₗ[ℤ] W₁.intPoints :=
    { toFun := fun z ↦ ⟨φZ z.1, hmem_fwd z.2⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add φZ z₁.1 z₂.1)
      map_smul' := fun c z ↦ Subtype.ext (map_smul φZ c z.1) }
  have hfInt_bij : Function.Bijective fInt :=
    ⟨fun z₁ z₂ h ↦ Subtype.ext (hφZ_inj (congrArg Subtype.val h)), fun u ↦ by
      obtain ⟨z, hz, hzu⟩ := hmem_bwd u.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzu⟩⟩
  let eInt : W₀.intPoints ≃ₗ[ℤ] W₁.intPoints := LinearEquiv.ofBijective fInt hfInt_bij
  let c₀ := canonicalIntBasis W₀
  let c₁ := c₀.map eInt
  let B₀ : Matrix (Fin r') ι₁ ℝ := intRowMatrix fun k ↦ (b₀ k : ι₁ → ℤ)
  let K₀ : Matrix (Fin r' × ι₂) (ι₁ × ι₂) ℝ := B₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℝ)
  have hint_prod : intRowMatrix (fun a ↦ (c₁ a : ι₁ × ι₂ → ℤ)) =
      intRowMatrix (fun a ↦ (c₀ a : Fin r' × ι₂ → ℤ)) * K₀ := by
    ext a ⟨i, j⟩
    simp only [intRowMatrix_apply, Matrix.mul_apply, K₀, Matrix.kroneckerMap_apply, B₀,
      Fintype.sum_prod_type]
    have hsum : ∑ k : Fin r', ∑ j' : ι₂,
        ((c₀ a : Fin r' × ι₂ → ℤ) (k, j') : ℝ) *
          (((b₀ k : ι₁ → ℤ) i : ℝ) * (1 : Matrix ι₂ ι₂ ℝ) j' j) =
        ∑ k : Fin r', ((c₀ a : Fin r' × ι₂ → ℤ) (k, j) : ℝ) * ((b₀ k : ι₁ → ℤ) i : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp [hj']
        · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot
    rw [hsum]
    simp [c₁, eInt, fInt, φZ]
  have hgram_pull : K₀ * (E.tensor F).gram * K₀ᵀ = (E₀.tensor F).gram := by
    have hK₀_tr : K₀ᵀ = B₀ᵀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℝ) := by
      dsimp only [K₀]
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
    have hB₀_gram : B₀ * E.gram * B₀ᵀ = E₀.gram := by
      rw [E.gram_restrictSubbundle U₀ b₀, E.frameRowMatrix_mul_transpose]
    rw [E.tensor_gram F, E₀.tensor_gram F, hK₀_tr]
    change (B₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℝ)) * (E.gram ⊗ₖ F.gram) *
        (B₀ᵀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℝ)) = E₀.gram ⊗ₖ F.gram
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hB₀_gram]
  have hsq : ((E₀.tensor F).subspaceCovolume W₀) ^ 2 =
      ((E.tensor F).subspaceCovolume W₁) ^ 2 := by
    rw [(E₀.tensor F).subspaceCovolume_sq W₀ c₀, (E₀.tensor F).frameRowMatrix_mul_transpose,
      (E.tensor F).subspaceCovolume_sq W₁ c₁, (E.tensor F).frameRowMatrix_mul_transpose,
      hint_prod, Matrix.transpose_mul, ← hgram_pull]
    simp only [Matrix.mul_assoc]
  exact (sq_eq_sq₀ ((E₀.tensor F).subspaceCovolume_pos W₀).le
    ((E.tensor F).subspaceCovolume_pos W₁).le).mp hsq

/-- **Left-Factor Subbundle Restriction Degree Theorem** for `W₁ ≤ pureTensorSubspace U₀ ⊤`. -/
theorem degree_restrictSubbundle_tensor_comap
    (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    (U₀ : Submodule ℚ (ι₁ → ℚ)) {r' : ℕ} (b₀ : Module.Basis (Fin r') ℤ U₀.intPoints)
    {W₁ : Submodule ℚ (ι₁ × ι₂ → ℚ)} (hW₁ : W₁ ≤ pureTensorSubspace U₀ ⊤) :
    ((E.restrictSubbundle U₀ b₀).tensor F).degree (W₁.comap (prodBasisCoordMap U₀ b₀)) =
      (E.tensor F).degree W₁ := by
  rw [degree, degree, E.subspaceCovolume_restrictSubbundle_tensor_comap F U₀ b₀ hW₁]

/-- For every nonzero integer covector `ξ ≠ 0`, its contragredient Euclidean norm is positive. -/
theorem dualIntCovectorNorm_pos (E : FramedLattice ι₁) {ξ : ι₁ → ℤ} (hξ : ξ ≠ 0) :
    0 < √(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2) := by
  set y : ι₁ → ℝ := (E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)
  have hy_ne : y ≠ 0 := fun hy0 ↦ hξ (by
    have hback : E.frameᵀ *ᵥ y = fun j ↦ (ξ j : ℝ) := by
      simp [y, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, E.inv_mul_frame]
    rw [hy0, Matrix.mulVec_zero] at hback
    ext j
    exact Int.cast_eq_zero.mp (congrFun hback.symm j))
  rw [Real.sqrt_pos]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (y i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- **Subquotient Arakelov Degree Contraction Inequality** (Bost 2001, §4.1, Chen 2010, §3). -/
theorem degree_tensor_le_add_contractLeft (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    {ξ : ι₁ → ℤ} (hξ : ξ ≠ 0) (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    (E.tensor F).degree W ≤
      (E.tensor F).degree (W ⊓ LinearMap.ker (contractLeft ξ)) +
        F.degree (W.map (contractLeft ξ)) +
        (Module.finrank ℚ (W.map (contractLeft ξ)) : ℝ) *
          Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) := by
  set W₁ := W ⊓ LinearMap.ker (contractLeft ξ)
  set I₁ := W.map (contractLeft ξ)
  set Nξ := √(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)
  have hN_pos : 0 < Nξ := E.dualIntCovectorNorm_pos hξ
  have hcov := frameSubspaceCovolume_map_contractLeft_le E.isUnit_det F.isUnit_det ξ W
  rw [← F.subspaceCovolume_eq_frameSubspaceCovolume I₁,
    ← E.tensor_frame F, ← (E.tensor F).subspaceCovolume_eq_frameSubspaceCovolume W₁,
    ← (E.tensor F).subspaceCovolume_eq_frameSubspaceCovolume W] at hcov
  have hpos_I₁ := F.subspaceCovolume_pos I₁
  have hpos_W₁ := (E.tensor F).subspaceCovolume_pos W₁
  have hpos_W := (E.tensor F).subspaceCovolume_pos W
  have hlog := Real.log_le_log (mul_pos hpos_I₁ hpos_W₁) hcov
  rw [Real.log_mul hpos_I₁.ne' hpos_W₁.ne',
    Real.log_mul (pow_ne_zero _ hN_pos.ne') hpos_W.ne', Real.log_pow] at hlog
  simp only [degree]
  linarith

end GeneralLeftFactor

private lemma degree_tensor_le_left_fin
    {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] (F : FramedLattice ι₂) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (E : FramedLattice (Fin n)) (W : Submodule ℚ (Fin n × ι₂ → ℚ)),
      (E.tensor F).degree W ≤
        (Module.finrank ℚ W : ℝ) *
          (E.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (n : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn E W
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    obtain ⟨ξ, hξ_ne, hξ_log⟩ := E.exists_short_dual_intVector_le_maxSlope
    rw [Fintype.card_fin] at hξ_log
    set W₁ : Submodule ℚ (Fin n × ι₂ → ℚ) := W ⊓ LinearMap.ker (contractLeft ξ)
    set I₁ : Submodule ℚ (ι₂ → ℚ) := W.map (contractLeft ξ)
    set U₀ : Submodule ℚ (Fin n → ℚ) := LinearMap.ker (dotIntRat ξ)
    have hrn := finrank_eq_finrank_inf_ker_add_finrank_map_contractLeft ξ W
    have hW₁_sub : W₁ ≤ pureTensorSubspace U₀ ⊤ := inf_ker_contractLeft_le_pureTensorSubspace ξ W
    have hdeg_step := E.degree_tensor_le_add_contractLeft F hξ_ne W
    have hI₁_deg : F.degree I₁ ≤ (Module.finrank ℚ I₁ : ℝ) * F.maxSlope :=
      F.degree_le_finrank_mul_maxSlope I₁
    have hI₁_term : F.degree I₁ + (Module.finrank ℚ I₁ : ℝ) *
        Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤
          (Module.finrank ℚ I₁ : ℝ) *
            (E.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hξ_log (Nat.cast_nonneg (Module.finrank ℚ I₁))
      linarith
    set r' : ℕ := Module.finrank ℚ U₀
    have hr'_lt : r' < n := by
      simpa [r', U₀, Fintype.card_fin] using finrank_ker_dotIntRat_lt_card hξ_ne
    have hW₁_bound : (E.tensor F).degree W₁ ≤ (Module.finrank ℚ W₁ : ℝ) *
        (E.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      rcases Nat.eq_zero_or_pos r' with hr'0 | hr'_pos
      · have hU₀_bot : U₀ = ⊥ := Submodule.finrank_eq_zero.mp hr'0
        have hW₁_bot : W₁ = ⊥ := by
          rw [hU₀_bot, pureTensorSubspace_bot_left] at hW₁_sub
          exact le_bot_iff.mp hW₁_sub
        rw [hW₁_bot]
        simp
      · have hU₀_ne : U₀ ≠ ⊥ := Submodule.one_le_finrank_iff.mp hr'_pos
        let b₀ : Module.Basis (Fin r') ℤ U₀.intPoints := canonicalIntBasis U₀
        set E₀ : FramedLattice (Fin r') := E.restrictSubbundle U₀ b₀
        set W₀ : Submodule ℚ (Fin r' × ι₂ → ℚ) := W₁.comap (prodBasisCoordMap U₀ b₀)
        have hdeg_eq := E.degree_restrictSubbundle_tensor_comap F U₀ b₀ hW₁_sub
        have hrk_eq := finrank_comap_prodBasisCoordMap U₀ b₀ hW₁_sub
        have hih := ih r' hr'_lt hr'_pos E₀ W₀
        have hms_le := E.maxSlope_restrictSubbundle_le hU₀_ne b₀
        have hlog_le : Real.log (r' : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hr'_lt.le)
        have hcoef_le : E₀.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (r' : ℝ) ≤
            E.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (n : ℝ) := by linarith
        rw [← hdeg_eq, ← hrk_eq]
        exact hih.trans (mul_le_mul_of_nonneg_left hcoef_le (Nat.cast_nonneg _))
    have hrn_cast : (Module.finrank ℚ W : ℝ) =
        (Module.finrank ℚ W₁ : ℝ) + (Module.finrank ℚ I₁ : ℝ) := by exact_mod_cast hrn
    rw [hrn_cast, add_mul]
    linarith

section MainSlopeBounds

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- **Left-Factor Tensor Arakelov Degree Inequality** (Chen 2010, §3–§4). -/
theorem degree_tensor_le_left [Nonempty ι₁] (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    (E.tensor F).degree W ≤ (Module.finrank ℚ W : ℝ) *
      (E.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι₁ : ℝ)) := by
  let e₁ : ι₁ ≃ Fin (Fintype.card ι₁) := Fintype.equivFin ι₁
  let eProd : (ι₁ × ι₂) ≃ (Fin (Fintype.card ι₁) × ι₂) := Equiv.prodCongr e₁ (Equiv.refl ι₂)
  set φ : (ι₁ × ι₂ → ℚ) ≃ₗ[ℚ] (Fin (Fintype.card ι₁) × ι₂ → ℚ) :=
    LinearEquiv.funCongrLeft ℚ ℚ eProd.symm
  have hten_eq : (E.tensor F).reindex eProd = (E.reindex e₁).tensor F := by
    rw [← E.tensor_reindex e₁ (Equiv.refl ι₂) F, F.reindex_refl]
  have hdeg : (E.tensor F).degree W = ((E.reindex e₁).tensor F).degree (W.map φ.toLinearMap) := by
    rw [← hten_eq, (E.tensor F).degree_reindex eProd W]
  have hrk : Module.finrank ℚ (W.map φ.toLinearMap) = Module.finrank ℚ W :=
    (W.equivMapOfInjective φ.toLinearMap φ.injective).finrank_eq.symm
  have hbound := degree_tensor_le_left_fin F (Fintype.card ι₁) Fintype.card_pos
    (E.reindex e₁) (W.map φ.toLinearMap)
  rwa [← hdeg, hrk, E.maxSlope_reindex e₁] at hbound

/-- Nonzero subspace Arakelov slope bound in `E.tensor F` with left-factor defect. -/
theorem arakelovSlope_tensor_le_left [Nonempty ι₁] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) {W : Submodule ℚ (ι₁ × ι₂ → ℚ)} (hW : W ≠ ⊥) :
    Submodule.arakelovSlope (E.tensor F).degree W ≤
      E.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι₁ : ℝ) := by
  have hrk_pos : (0 : ℝ) < (Module.finrank ℚ W : ℝ) := by
    exact_mod_cast Submodule.one_le_finrank_iff.mpr hW
  rw [Submodule.arakelovSlope_def, div_le_iff₀ hrk_pos, mul_comm]
  exact E.degree_tensor_le_left F W

/-- **Asymmetric Left-Factor Maximal Slope Theorem**. -/
theorem maxSlope_tensor_le_left [Nonempty ι₁] [Nonempty ι₂] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) :
    (E.tensor F).maxSlope ≤
      E.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι₁ : ℝ) := by
  obtain ⟨W₀, hW₀_ne, _, hW₀_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
    (d := (E.tensor F).degree) (top_ne_bot : (⊤ : Submodule ℚ (ι₁ × ι₂ → ℚ)) ≠ ⊥)
  change Submodule.maximalArakelovSlope (E.tensor F).degree ⊤ ≤ _
  rw [← hW₀_eq]
  exact E.arakelovSlope_tensor_le_left F hW₀_ne

/-- **Asymmetric Right-Factor Maximal Slope Theorem**. -/
theorem maxSlope_tensor_le_right [Nonempty ι₁] [Nonempty ι₂] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) :
    (E.tensor F).maxSlope ≤
      E.maxSlope + F.maxSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι₂ : ℝ) := by
  rw [E.maxSlope_tensor_comm F]
  linarith [F.maxSlope_tensor_le_left E]

end MainSlopeBounds

/-- **Huayi Chen's Tensor-Product Maximal Slope Theorem** (Chen 2010, Theorem 1.1): for Euclidean
vector bundles `E` and `F` over `Spec ℤ` on nonempty finite index types,
`(E.tensor F).maxSlope ≤ E.maxSlope + F.maxSlope + bostChenBinaryDefect (card ι₁) (card ι₂)`. -/
theorem maxSlope_tensor_le
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    (E.tensor F).maxSlope ≤
      E.maxSlope + F.maxSlope + bostChenBinaryDefect (Fintype.card ι₁) (Fintype.card ι₂) := by
  rcases le_total (Fintype.card ι₁) (Fintype.card ι₂) with hle | hge
  · rw [bostChenBinaryDefect_of_le hle]
    exact E.maxSlope_tensor_le_left F
  · rw [bostChenBinaryDefect_of_ge hge]
    exact E.maxSlope_tensor_le_right F

section SymmetricCorollaries

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Explicit `min`-rank logarithmic form of `FramedLattice.maxSlope_tensor_le`. -/
theorem maxSlope_tensor_le_min [Nonempty ι₁] [Nonempty ι₂] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) :
    (E.tensor F).maxSlope ≤ E.maxSlope + F.maxSlope +
      (1 / 2 : ℝ) * Real.log (min (Fintype.card ι₁) (Fintype.card ι₂) : ℝ) :=
  E.maxSlope_tensor_le F

/-- Symmetric subspace Arakelov degree bound in `E.tensor F` for every subspace `W`. -/
theorem degree_tensor_le [Nonempty ι₁] [Nonempty ι₂] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    (E.tensor F).degree W ≤ (Module.finrank ℚ W : ℝ) *
      (E.maxSlope + F.maxSlope + bostChenBinaryDefect (Fintype.card ι₁) (Fintype.card ι₂)) :=
  ((E.tensor F).degree_le_finrank_mul_maxSlope W).trans
    (mul_le_mul_of_nonneg_left (E.maxSlope_tensor_le F) (Nat.cast_nonneg _))

/-- **Semistable Tensor-Product Maximal Slope Corollary**. -/
theorem maxSlope_tensor_le_of_isSlopeSemistable (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    (hssE : Submodule.IsSlopeSemistable E.degree ⊤)
    (hssF : Submodule.IsSlopeSemistable F.degree ⊤) : (E.tensor F).maxSlope ≤
      E.slope + F.slope + bostChenBinaryDefect (Fintype.card ι₁) (Fintype.card ι₂) := by
  have _ : Nonempty ι₁ := nonempty_of_isSlopeSemistable hssE
  have _ : Nonempty ι₂ := nonempty_of_isSlopeSemistable hssF
  rw [← maxSlope_eq_slope_of_isSlopeSemistable hssE, ← maxSlope_eq_slope_of_isSlopeSemistable hssF]
  exact E.maxSlope_tensor_le F

/-- **Rank-One Left-Factor Exactness (`c(1, r₂) = 0`)**. -/
theorem maxSlope_tensor_eq_of_card_one_left [Nonempty ι₂] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) (hcard : Fintype.card ι₁ = 1) :
    (E.tensor F).maxSlope = E.maxSlope + F.maxSlope := by
  have _ : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm ?_ (E.add_maxSlope_le_maxSlope_tensor F)
  simpa [hcard] using E.maxSlope_tensor_le F

/-- **Rank-One Right-Factor Exactness (`c(r₁, 1) = 0`)**. -/
theorem maxSlope_tensor_eq_of_card_one_right [Nonempty ι₁] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) (hcard : Fintype.card ι₂ = 1) :
    (E.tensor F).maxSlope = E.maxSlope + F.maxSlope := by
  rw [E.maxSlope_tensor_comm F, F.maxSlope_tensor_eq_of_card_one_left E hcard, add_comm]

/-- Tensoring a semistable bundle on the left with a rank-`1` bundle preserves semistability. -/
theorem isSlopeSemistable_tensor_of_card_one_left (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    (hcard : Fintype.card ι₁ = 1) (hssF : Submodule.IsSlopeSemistable F.degree ⊤) :
    Submodule.IsSlopeSemistable (E.tensor F).degree ⊤ := by
  have _ : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty ι₂ := nonempty_of_isSlopeSemistable hssF
  rw [Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot]
  change (E.tensor F).maxSlope = (E.tensor F).slope
  rw [E.maxSlope_tensor_eq_of_card_one_left F hcard, E.maxSlope_eq_slope_of_card_one hcard,
    maxSlope_eq_slope_of_isSlopeSemistable hssF, E.slope_tensor F]

/-- Tensoring a semistable bundle on the right with a rank-`1` bundle preserves semistability. -/
theorem isSlopeSemistable_tensor_of_card_one_right (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    (hssE : Submodule.IsSlopeSemistable E.degree ⊤) (hcard : Fintype.card ι₂ = 1) :
    Submodule.IsSlopeSemistable (E.tensor F).degree ⊤ := by
  rw [← E.reindex_prodComm_tensor F, isSlopeSemistable_reindex_iff]
  exact F.isSlopeSemistable_tensor_of_card_one_left E hcard hssE

end SymmetricCorollaries

end ChenTensorSlopeTheorem

end FramedLattice

/-! ### 4. Iterated Tensor Powers, Symmetric Subbundles, and Twisted Jet-Target Bounds -/

/-- Canonical head-and-tail bijection `(ι × (Fin k → ι)) ≃ (Fin (k + 1) → ι)`. -/
def piFinSuccEquiv (ι : Type*) (k : ℕ) : (ι × (Fin k → ι)) ≃ (Fin (k + 1) → ι) where
  toFun x := Fin.cons x.1 x.2
  invFun f := (f 0, Fin.tail f)
  left_inv x := by simp
  right_inv f := by simp

/-- Forward evaluation of `piFinSuccEquiv`. -/
@[simp] theorem piFinSuccEquiv_apply (ι : Type*) (k : ℕ) (x : ι × (Fin k → ι)) :
    piFinSuccEquiv ι k x = Fin.cons x.1 x.2 := rfl

/-- Inverse evaluation of `piFinSuccEquiv`. -/
@[simp] theorem piFinSuccEquiv_symm_apply (ι : Type*) (k : ℕ) (f : Fin (k + 1) → ι) :
    (piFinSuccEquiv ι k).symm f = (f 0, Fin.tail f) := rfl

/-- The `k`-fold Kronecker tensor-power metric frame on `Fin k → ι`. -/
def tensorPowerFrame {ι : Type*} (M : Matrix ι ι ℝ) (k : ℕ) :
    Matrix (Fin k → ι) (Fin k → ι) ℝ :=
  Matrix.of fun p q ↦ ∏ a : Fin k, M (p a) (q a)

/-- Entrywise evaluation of `tensorPowerFrame M k`. -/
@[simp] theorem tensorPowerFrame_apply {ι : Type*} (M : Matrix ι ι ℝ) (k : ℕ) (p q : Fin k → ι) :
    tensorPowerFrame M k p q = ∏ a : Fin k, M (p a) (q a) := rfl

/-- At `k = 0`, `tensorPowerFrame M 0` is the `1 × 1` identity matrix on `Fin 0 → ι`. -/
@[simp] theorem tensorPowerFrame_zero {ι : Type*} (M : Matrix ι ι ℝ) : tensorPowerFrame M 0 = 1 :=
  Matrix.ext fun p q ↦ by
    rw [Subsingleton.elim p q]
    simp

/-- Recursive Kronecker decomposition of `tensorPowerFrame M (k + 1)` along `piFinSuccEquiv`. -/
theorem tensorPowerFrame_succ {ι : Type*} (M : Matrix ι ι ℝ) (k : ℕ) :
    tensorPowerFrame M (k + 1) =
      (kroneckerFrame M (tensorPowerFrame M k)).submatrix
        (piFinSuccEquiv ι k).symm (piFinSuccEquiv ι k).symm :=
  Matrix.ext fun p q ↦ by
    simp only [tensorPowerFrame_apply, Matrix.submatrix_apply, piFinSuccEquiv_symm_apply,
      kroneckerFrame_apply]
    exact Fin.prod_univ_succ fun a ↦ M (p a) (q a)

/-- Nonsingularity of `tensorPowerFrame M k` for every `k : ℕ` whenever `IsUnit M.det`. -/
theorem isUnit_det_tensorPowerFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) : ∀ k : ℕ, IsUnit (tensorPowerFrame M k).det
  | 0 => by simp
  | k + 1 => by
    rw [tensorPowerFrame_succ M k, Matrix.det_submatrix_equiv_self]
    exact isUnit_det_kroneckerFrame hM (isUnit_det_tensorPowerFrame hM k)

/-- The `S_k`-invariant rational subspace `Sym^k(ℚ^ι) ≤ ((Fin k → ι) → ℚ)` of symmetric rational
`k`-tensors. -/
def rationalSymmetricSubspace (ι : Type*) (k : ℕ) : Submodule ℚ ((Fin k → ι) → ℚ) where
  carrier := { u | ∀ σ : Equiv.Perm (Fin k), (fun f ↦ u (f ∘ σ)) = u }
  add_mem' {_ _} hu hv σ := funext fun f ↦
    congrArg₂ (· + ·) (congrFun (hu σ) f) (congrFun (hv σ) f)
  zero_mem' _ := rfl
  smul_mem' c {_} hu σ := funext fun f ↦ congrArg (c * ·) (congrFun (hu σ) f)

/-- Membership criterion for `rationalSymmetricSubspace ι k`. -/
@[simp] theorem mem_rationalSymmetricSubspace_iff {ι : Type*} {k : ℕ} {u : (Fin k → ι) → ℚ} :
    u ∈ rationalSymmetricSubspace ι k ↔
      ∀ σ : Equiv.Perm (Fin k), (fun f ↦ u (f ∘ σ)) = u := Iff.rfl

/-- At `k = 0`, every rational `0`-tensor is symmetric: `rationalSymmetricSubspace ι 0 = ⊤`. -/
theorem rationalSymmetricSubspace_zero_eq_top (ι : Type*) :
    rationalSymmetricSubspace ι 0 = ⊤ :=
  top_unique fun _ _ σ ↦ funext fun f ↦ by rw [Subsingleton.elim (f ∘ σ) f]

/-- When `ι` is nonempty, `rationalSymmetricSubspace ι k` is nonzero for every `k : ℕ`. -/
theorem rationalSymmetricSubspace_ne_bot {ι : Type*} [Nonempty ι] (k : ℕ) :
    rationalSymmetricSubspace ι k ≠ ⊥ := fun hbot ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmem : (fun _ : (Fin k → ι) ↦ (1 : ℚ)) ∈ rationalSymmetricSubspace ι k := fun _ ↦ rfl
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem (fun _ ↦ i₀))

namespace FramedLattice

section IteratedAndTwistedPowers

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- The `k`-th *iterated tensor power* `E.tensorPower k` of a Euclidean vector bundle `E`. -/
def tensorPower (E : FramedLattice ι) (k : ℕ) : FramedLattice (Fin k → ι) where
  frame := tensorPowerFrame E.frame k
  isUnit_det := isUnit_det_tensorPowerFrame E.isUnit_det k

/-- Metric frame of `E.tensorPower k`. -/
@[simp] theorem tensorPower_frame (E : FramedLattice ι) (k : ℕ) :
    (E.tensorPower k).frame = tensorPowerFrame E.frame k := rfl

/-- The `0`-th tensor power `E.tensorPower 0` is `trivialFramedLattice (Fin 0 → ι)`. -/
@[simp] theorem tensorPower_zero (E : FramedLattice ι) :
    E.tensorPower 0 = trivialFramedLattice (Fin 0 → ι) := by
  ext p q
  rw [Subsingleton.elim p q]
  simp [tensorPower_frame, trivialFramedLattice_frame]

/-- Recursive factorization of `E.tensorPower (k + 1)` via `piFinSuccEquiv`. -/
theorem tensorPower_succ (E : FramedLattice ι) (k : ℕ) :
    E.tensorPower (k + 1) = (E.tensor (E.tensorPower k)).reindex (piFinSuccEquiv ι k) :=
  FramedLattice.ext (by
    rw [tensorPower_frame, tensorPowerFrame_succ]
    rfl)

/-- Identification of `E.tensorPower 1` with `E.reindex (Equiv.funUnique (Fin 1) ι).symm`. -/
theorem tensorPower_one_equiv (E : FramedLattice ι) :
    E.tensorPower 1 = E.reindex (Equiv.funUnique (Fin 1) ι).symm :=
  FramedLattice.ext (Matrix.ext fun _ _ ↦ by simp [tensorPower])

/-- Every tensor power of `trivialFramedLattice α` is `trivialFramedLattice (Fin k → α)`. -/
@[simp] theorem tensorPower_trivial (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    (trivialFramedLattice α).tensorPower k = trivialFramedLattice (Fin k → α) := by
  ext p q
  simp only [tensorPower_frame, tensorPowerFrame_apply, trivialFramedLattice_frame,
    Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hpq
    simp only [hpq, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])

/-- **Tensor-power Arakelov slope linearity**: `(E.tensorPower k).slope = k * E.slope`. -/
theorem slope_tensorPower [Nonempty ι] (E : FramedLattice ι) :
    ∀ k : ℕ, (E.tensorPower k).slope = (k : ℝ) * E.slope
  | 0 => by simp
  | k + 1 => by
    rw [E.tensorPower_succ k, slope_reindex, E.slope_tensor (E.tensorPower k),
      slope_tensorPower E k, Nat.cast_add, Nat.cast_one]
    ring

/-- Ambient Arakelov degree of `E.tensorPower k`: `(card ι) ^ k * (k * E.slope)`. -/
theorem degree_tensorPower_top [Nonempty ι] (E : FramedLattice ι) (k : ℕ) :
    (E.tensorPower k).degree ⊤ = ((Fintype.card ι : ℝ) ^ k) * ((k : ℝ) * E.slope) := by
  have hcard : (Fintype.card (Fin k → ι) : ℝ) = (Fintype.card ι : ℝ) ^ k := by simp
  have hne : (Fintype.card (Fin k → ι) : ℝ) ≠ 0 :=
    hcard ▸ pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsl := E.slope_tensorPower k
  rw [slope_eq, ← degree_top, div_eq_iff hne, hcard, mul_comm] at hsl
  exact hsl

/-- At `k = 0`, `(E.tensorPower 0).maxSlope = 0`. -/
theorem maxSlope_tensorPower_zero (E : FramedLattice ι) : (E.tensorPower 0).maxSlope = 0 := by
  rw [E.tensorPower_zero, maxSlope_trivialFramedLattice]

/-- At `k = 1`, `(E.tensorPower 1).maxSlope = E.maxSlope`. -/
theorem maxSlope_tensorPower_one (E : FramedLattice ι) :
    (E.tensorPower 1).maxSlope = E.maxSlope := by
  rw [E.tensorPower_one_equiv, maxSlope_reindex]

/-- **Sharp Iterated Tensor-Power Maximal Slope Bound** (Chen 2010, Corollary 4.2): for `[Nonempty
ι]` and `1 ≤ k`, `(E.tensorPower k).maxSlope ≤ k * E.maxSlope + tensorPowerDefect (card ι) k`. -/
theorem maxSlope_tensorPower_le [Nonempty ι] (E : FramedLattice ι) {k : ℕ} (hk : 1 ≤ k) :
    (E.tensorPower k).maxSlope ≤
      (k : ℝ) * E.maxSlope + tensorPowerDefect (Fintype.card ι) k := by
  let μ : ℕ → ℝ := fun j ↦ (E.tensorPower j).maxSlope
  have hstep : ∀ j : ℕ, 1 ≤ j →
      μ (j + 1) ≤ μ 1 + μ j + bostChenBinaryDefect (Fintype.card ι) (Fintype.card ι ^ j) := by
    intro j _
    have hcard : Fintype.card (Fin j → ι) = Fintype.card ι ^ j := by simp
    dsimp only [μ]
    rw [E.tensorPower_succ j, maxSlope_reindex, E.maxSlope_tensorPower_one, ← hcard]
    exact E.maxSlope_tensor_le (E.tensorPower j)
  simpa only [μ, E.maxSlope_tensorPower_one] using
    iterated_tensor_power_slope_le Fintype.card_pos μ hstep hk

/-- Semistable tensor-power maximal slope bound for `1 ≤ k`. -/
theorem maxSlope_tensorPower_le_of_isSlopeSemistable (E : FramedLattice ι)
    (hss : Submodule.IsSlopeSemistable E.degree ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (E.tensorPower k).maxSlope ≤
      (k : ℝ) * E.slope + tensorPowerDefect (Fintype.card ι) k := by
  have _ : Nonempty ι := nonempty_of_isSlopeSemistable hss
  rw [← maxSlope_eq_slope_of_isSlopeSemistable hss]
  exact E.maxSlope_tensorPower_le hk

/-- Every tensor power of a rank-`1` Euclidean bundle is slope-semistable with `maxSlope = k *
E.slope`. -/
theorem isSlopeSemistable_tensorPower_of_card_one (E : FramedLattice ι)
    (hcard : Fintype.card ι = 1) (k : ℕ) :
    Submodule.IsSlopeSemistable (E.tensorPower k).degree ⊤ ∧
      (E.tensorPower k).maxSlope = (k : ℝ) * E.slope := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hcard_k : Fintype.card (Fin k → ι) = 1 := by simp [hcard]
  exact ⟨(E.tensorPower k).isSlopeSemistable_of_card_one hcard_k,
    ((E.tensorPower k).maxSlope_eq_slope_of_card_one hcard_k).trans (E.slope_tensorPower k)⟩

/-- Exact vanishing of the `0`-th tensor-power twist:
`((E.tensorPower 0).tensor F).maxSlope = F.maxSlope`. -/
theorem maxSlope_tensorPower_zero_tensor_eq [Nonempty ι₂]
    (E : FramedLattice ι₁) (F : FramedLattice ι₂) :
    ((E.tensorPower 0).tensor F).maxSlope = F.maxSlope := by
  have hcard0 : Fintype.card (Fin 0 → ι₁) = 1 := by simp
  rw [(E.tensorPower 0).maxSlope_tensor_eq_of_card_one_left F hcard0,
    E.maxSlope_tensorPower_zero, zero_add]

/-- Sharp positive-order twisted tensor-power maximal slope bound (`1 ≤ i`). -/
theorem maxSlope_tensorPower_tensor_le_sharp [Nonempty ι₁] [Nonempty ι₂]
    (E : FramedLattice ι₁) (F : FramedLattice ι₂) {i : ℕ} (hi : 1 ≤ i) :
    ((E.tensorPower i).tensor F).maxSlope ≤ (i : ℝ) * E.maxSlope + F.maxSlope +
      tensorPowerDefect (Fintype.card ι₁) i +
        bostChenBinaryDefect (Fintype.card ι₁ ^ i) (Fintype.card ι₂) := by
  have hcard : Fintype.card (Fin i → ι₁) = Fintype.card ι₁ ^ i := by simp
  have hbin := (E.tensorPower i).maxSlope_tensor_le F
  rw [hcard] at hbin
  linarith [E.maxSlope_tensorPower_le hi]

/-- **Twisted Jet-Target Fiber Maximal Slope Bound** (Bost 2001, §4.1.2, Chen 2010, §4): for all
Euclidean vector bundles `E` and `F` on nonempty finite index types and all jet orders `i : ℕ`,
`((E.tensorPower i).tensor F).maxSlope ≤
  i * E.maxSlope + F.maxSlope + (i / 2) * log (card ι₁) + (1 / 2) * log (card ι₂)`. -/
theorem maxSlope_tensorPower_tensor_le [Nonempty ι₁] [Nonempty ι₂]
    (E : FramedLattice ι₁) (F : FramedLattice ι₂) (i : ℕ) :
    ((E.tensorPower i).tensor F).maxSlope ≤ (i : ℝ) * E.maxSlope + F.maxSlope +
      ((i : ℝ) / 2) * Real.log (Fintype.card ι₁ : ℝ) +
        (1 / 2 : ℝ) * Real.log (Fintype.card ι₂ : ℝ) := by
  have hlog₁ : 0 ≤ Real.log (Fintype.card ι₁ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι₁))
  have hlog₂ : 0 ≤ Real.log (Fintype.card ι₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι₂))
  cases i with
  | zero =>
    rw [E.maxSlope_tensorPower_zero_tensor_eq F]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    linarith
  | succ m =>
    have hbin := (E.tensorPower (m + 1)).maxSlope_tensor_le_right F
    have hpow := E.maxSlope_tensorPower_le (Nat.succ_pos m)
    have hdef : tensorPowerDefect (Fintype.card ι₁) (m + 1) ≤
        (((m + 1 : ℕ) : ℝ) / 2) * Real.log (Fintype.card ι₁ : ℝ) := by
      change (((m + 1 : ℕ) - 1 : ℝ) / 2) * Real.log (Fintype.card ι₁ : ℝ) ≤ _
      exact mul_le_mul_of_nonneg_right (by linarith) hlog₁
    linarith

/-- The *Euclidean symmetric `k`-th power subbundle* `E.symSubbundle k`, defined by restricting
`E.tensorPower k` to `rationalSymmetricSubspace ι k` along its canonical saturated `ℤ`-basis. -/
noncomputable def symSubbundle (E : FramedLattice ι) (k : ℕ) :
    FramedLattice (Fin (Module.finrank ℚ (rationalSymmetricSubspace ι k))) :=
  (E.tensorPower k).restrictSubbundle (rationalSymmetricSubspace ι k)
    (canonicalIntBasis (rationalSymmetricSubspace ι k))

/-- At `k = 0`, `(E.symSubbundle 0).maxSlope = 0`. -/
theorem maxSlope_symSubbundle_zero (E : FramedLattice ι) : (E.symSubbundle 0).maxSlope = 0 := by
  have htop_ne : rationalSymmetricSubspace ι 0 ≠ ⊥ :=
    rationalSymmetricSubspace_zero_eq_top ι ▸ top_ne_bot
  rw [symSubbundle, (E.tensorPower 0).maxSlope_restrictSubbundle_eq htop_ne,
    rationalSymmetricSubspace_zero_eq_top]
  exact E.maxSlope_tensorPower_zero

/-- **Symmetric Tensor Subbundle Maximal Slope Theorem**: for `[Nonempty ι]` and `1 ≤ k`,
`(E.symSubbundle k).maxSlope ≤ k * E.maxSlope + tensorPowerDefect (Fintype.card ι) k`. -/
theorem maxSlope_symSubbundle_le [Nonempty ι] (E : FramedLattice ι) {k : ℕ} (hk : 1 ≤ k) :
    (E.symSubbundle k).maxSlope ≤ (k : ℝ) * E.maxSlope + tensorPowerDefect (Fintype.card ι) k :=
  ((E.tensorPower k).maxSlope_restrictSubbundle_le (rationalSymmetricSubspace_ne_bot k)
    (canonicalIntBasis (rationalSymmetricSubspace ι k))).trans (E.maxSlope_tensorPower_le hk)

/-- **Twisted Symmetric Subbundle Maximal Slope Bound** for every jet order `i : ℕ`. -/
theorem maxSlope_symSubbundle_tensor_le [Nonempty ι₁] [Nonempty ι₂]
    (E : FramedLattice ι₁) (F : FramedLattice ι₂) (i : ℕ) :
    ((E.symSubbundle i).tensor F).maxSlope ≤ (i : ℝ) * E.maxSlope + F.maxSlope +
      ((i : ℝ) / 2) * Real.log (Fintype.card ι₁ : ℝ) +
        (1 / 2 : ℝ) * Real.log (Fintype.card ι₂ : ℝ) := by
  have hlog₁ : 0 ≤ Real.log (Fintype.card ι₁ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι₁))
  have hlog₂ : 0 ≤ Real.log (Fintype.card ι₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι₂))
  cases i with
  | zero =>
    have hcard0 : Fintype.card (Fin (Module.finrank ℚ (rationalSymmetricSubspace ι₁ 0))) = 1 := by
      rw [Fintype.card_fin, rationalSymmetricSubspace_zero_eq_top, finrank_top,
        Module.finrank_fintype_fun_eq_card]
      simp
    rw [(E.symSubbundle 0).maxSlope_tensor_eq_of_card_one_left F hcard0,
      E.maxSlope_symSubbundle_zero, zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    linarith
  | succ m =>
    have _ : Nonempty (Fin (Module.finrank ℚ (rationalSymmetricSubspace ι₁ (m + 1)))) :=
      Fin.pos_iff_nonempty.mp (Submodule.one_le_finrank_iff.mpr
        (rationalSymmetricSubspace_ne_bot (m + 1)))
    have hbin := (E.symSubbundle (m + 1)).maxSlope_tensor_le_right F
    have hsym := E.maxSlope_symSubbundle_le (Nat.succ_pos m)
    have hdef : tensorPowerDefect (Fintype.card ι₁) (m + 1) ≤
        (((m + 1 : ℕ) : ℝ) / 2) * Real.log (Fintype.card ι₁ : ℝ) := by
      change (((m + 1 : ℕ) - 1 : ℝ) / 2) * Real.log (Fintype.card ι₁ : ℝ) ≤ _
      exact mul_le_mul_of_nonneg_right (by linarith) hlog₁
    linarith

end IteratedAndTwistedPowers

end FramedLattice

/-! ### 5. Concrete Non-Vacuity, Instability Attainment, and Entanglement Synthesis -/

section ConcreteSharpnessSynthesis

/-- For `[Nonempty ι]` and `t : ℝ`, `isotropicScaledLattice ι t` has Arakelov slope `t`. -/
theorem slope_isotropicScaledLattice (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (t : ℝ) : (isotropicScaledLattice ι t).slope = t := by
  rw [FramedLattice.slope_eq_frameSlope, frameSlope_isotropicScaledLattice]

/-- For `[Nonempty ι]` and `t : ℝ`, `isotropicScaledLattice ι t` is slope-semistable. -/
theorem isSlopeSemistable_isotropicScaledLattice (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (t : ℝ) : Submodule.IsSlopeSemistable (isotropicScaledLattice ι t).degree ⊤ := by
  have heq : isotropicScaledLattice ι t =
      (trivialFramedLattice ι).scale (Real.exp (-t)) (Real.exp_pos (-t)).ne' :=
    FramedLattice.ext (by simp)
  rw [Submodule.isSlopeSemistable_iff]
  refine ⟨top_ne_bot, fun U hU _ ↦ ?_⟩
  change Submodule.arakelovSlope (isotropicScaledLattice ι t).degree U ≤
    (isotropicScaledLattice ι t).slope
  rw [slope_isotropicScaledLattice, heq, (trivialFramedLattice ι).arakelovSlope_scale _ _ hU,
    abs_of_pos (Real.exp_pos (-t)), Real.log_exp]
  have hle := (Submodule.isSlopeSemistable_iff.mp
    (isSlopeSemistable_trivialFramedLattice ι)).2 U hU le_top
  rw [show Submodule.arakelovSlope (trivialFramedLattice ι).degree ⊤ =
    (trivialFramedLattice ι).slope from rfl, slope_trivialFramedLattice] at hle
  linarith

/-- For `[Nonempty ι]` and `t : ℝ`, `isotropicScaledLattice ι t` has maximal Arakelov slope `t`. -/
theorem maxSlope_isotropicScaledLattice (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (t : ℝ) : (isotropicScaledLattice ι t).maxSlope = t :=
  ((Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot).mp
    (isSlopeSemistable_isotropicScaledLattice ι t)).trans (slope_isotropicScaledLattice ι t)

/-- **Rank-1 Zero-Defect Sharpness**:
`((isotropicScaledLattice (Fin 1) s).tensor F).maxSlope = s + F.maxSlope`. -/
theorem maxSlope_isotropicScaledLattice_fin_one_tensor {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [Nonempty ι₂] (s : ℝ) (F : FramedLattice ι₂) :
    ((isotropicScaledLattice (Fin 1) s).tensor F).maxSlope = s + F.maxSlope := by
  rw [(isotropicScaledLattice (Fin 1) s).maxSlope_tensor_eq_of_card_one_left F (Fintype.card_fin 1),
    maxSlope_isotropicScaledLattice]

/-- **Exact Unstable Rank-1 Twist Attainment** on `(isotropicScaledLattice (Fin 1) t).tensor
diagonalUnstableLattice`: `slope = t + 1 / 2` and `maxSlope = t + 1` (`= 2` at `t = 1`). -/
theorem maxSlope_isotropic_tensor_diagonalUnstable (t : ℝ) :
    ((isotropicScaledLattice (Fin 1) t).tensor diagonalUnstableLattice).slope = t + 1 / 2 ∧
      ((isotropicScaledLattice (Fin 1) t).tensor diagonalUnstableLattice).maxSlope = t + 1 :=
  ⟨by rw [FramedLattice.slope_tensor, slope_isotropicScaledLattice, slope_diagonalUnstableLattice],
    by rw [maxSlope_isotropicScaledLattice_fin_one_tensor, maxSlope_diagonalUnstableLattice]⟩

/-- Ambient slope of `diagonalUnstableLattice.tensor diagonalUnstableLattice` is `1`. -/
theorem slope_diagonalUnstable_tensor_self :
    (diagonalUnstableLattice.tensor diagonalUnstableLattice).slope = 1 := by
  rw [FramedLattice.slope_tensor, slope_diagonalUnstableLattice]
  norm_num

/-- **Two-Sided Maximal Slope Sandwich on `diagonalUnstableLattice ⊗ diagonalUnstableLattice`**. -/
theorem maxSlope_diagonalUnstable_tensor_self_bounds :
    2 ≤ (diagonalUnstableLattice.tensor diagonalUnstableLattice).maxSlope ∧
      (diagonalUnstableLattice.tensor diagonalUnstableLattice).maxSlope ≤
        2 + (1 / 2 : ℝ) * Real.log 2 := by
  have hlow := diagonalUnstableLattice.add_maxSlope_le_maxSlope_tensor diagonalUnstableLattice
  have hup := diagonalUnstableLattice.maxSlope_tensor_le diagonalUnstableLattice
  rw [maxSlope_diagonalUnstableLattice] at hlow
  rw [maxSlope_diagonalUnstableLattice, Fintype.card_fin, bostChenBinaryDefect_self,
    Nat.cast_ofNat] at hup
  exact ⟨by linarith, by linarith⟩

/-- `diagonalUnstableLattice.tensor diagonalUnstableLattice` is strictly slope-unstable. -/
theorem not_isSlopeSemistable_diagonalUnstable_tensor_self :
    ¬ Submodule.IsSlopeSemistable
        (diagonalUnstableLattice.tensor diagonalUnstableLattice).degree ⊤ := by
  rw [Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot]
  intro hEq
  have h1 : (diagonalUnstableLattice.tensor diagonalUnstableLattice).maxSlope = 1 :=
    hEq.trans slope_diagonalUnstable_tensor_self
  linarith [maxSlope_diagonalUnstable_tensor_self_bounds.1]

/-- **Failure of Naive `slope` Replacement in Chen's Theorem** on `diagonalUnstableLattice`. -/
theorem slope_add_defect_lt_maxSlope_diagonalUnstable_tensor :
    diagonalUnstableLattice.slope + diagonalUnstableLattice.slope + bostChenBinaryDefect 2 2 <
      (diagonalUnstableLattice.tensor diagonalUnstableLattice).maxSlope := by
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hlow := maxSlope_diagonalUnstable_tensor_self_bounds.1
  rw [slope_diagonalUnstableLattice, bostChenBinaryDefect_self, Nat.cast_ofNat]
  linarith

/-- **Strict Improvement of Chen's Tensor-Power Bound over Bost's Bound** (`r ≥ 2`, `k ≥ 3`). -/
theorem maxSlope_tensorPower_lt_bostNaive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : FramedLattice ι) (hr : 2 ≤ Fintype.card ι) {k : ℕ} (hk : 3 ≤ k) :
    (E.tensorPower k).maxSlope ≤ (k : ℝ) * E.maxSlope + tensorPowerDefect (Fintype.card ι) k ∧
      (E.tensorPower k).maxSlope <
        (k : ℝ) * E.maxSlope + bostNaiveTensorDefect (Fintype.card ι) k := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact ⟨E.maxSlope_tensorPower_le (by omega : 1 ≤ k),
    by linarith [E.maxSlope_tensorPower_le (by omega : 1 ≤ k),
      tensorPowerDefect_lt_bostNaiveTensorDefect hr hk]⟩

/-- Concrete instantiation on the strictly stable $A_2$ hexagonal bundle at `k = 3`. -/
theorem maxSlope_hexagonalLattice_tensorPower_three :
    (hexagonalLattice.tensorPower 3).maxSlope ≤
        (3 / 4 : ℝ) * Real.log (4 / 3) + Real.log 2 ∧
      (hexagonalLattice.tensorPower 3).maxSlope <
        (3 / 4 : ℝ) * Real.log (4 / 3) + (3 / 2 : ℝ) * Real.log 2 := by
  obtain ⟨hle, hlt⟩ := maxSlope_tensorPower_lt_bostNaive hexagonalLattice
    (by simp : 2 ≤ Fintype.card (Fin 2)) (by norm_num : 3 ≤ 3)
  rw [Fintype.card_fin, maxSlope_hexagonalLattice, tensorPowerDefect_two_three] at hle
  rw [Fintype.card_fin] at hlt
  change (hexagonalLattice.tensorPower 3).maxSlope <
    (3 : ℝ) * hexagonalLattice.maxSlope + ((3 : ℝ) * ((3 : ℝ) - 1) / 4) * Real.log (2 : ℝ) at hlt
  rw [maxSlope_hexagonalLattice] at hlt
  refine ⟨by linarith, ?_⟩
  norm_num at hlt ⊢
  linarith

/-- On `(trivialFramedLattice (Fin 2)).tensor (trivialFramedLattice (Fin 2))`, `pureBasisLine`
has Arakelov degree `0`. -/
theorem degree_tensor_trivial_pureBasisLine :
    ((trivialFramedLattice (Fin 2)).tensor (trivialFramedLattice (Fin 2))).degree
      pureBasisLine = 0 := by
  rw [FramedLattice.degree_eq_neg_log_frameSubspaceCovolume, FramedLattice.tensor_frame,
    trivialFramedLattice_frame, frameSubspaceCovolume_pureBasisLine, Real.log_one, neg_zero]

/-- On `(trivialFramedLattice (Fin 2)).tensor (trivialFramedLattice (Fin 2))`,
`entangledDiagLine` has Arakelov degree `-(1 / 2) * Real.log 2`. -/
theorem degree_tensor_trivial_entangledDiagLine :
    ((trivialFramedLattice (Fin 2)).tensor (trivialFramedLattice (Fin 2))).degree
      entangledDiagLine = -(1 / 2 : ℝ) * Real.log 2 := by
  rw [FramedLattice.degree_eq_neg_log_frameSubspaceCovolume, FramedLattice.tensor_frame,
    trivialFramedLattice_frame, frameSubspaceCovolume_entangledDiagLine,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **Entanglement Arakelov Degree Drop** between `entangledDiagLine` and `pureBasisLine`. -/
theorem degree_tensor_trivial_entangledDiagLine_lt_zero :
    ((trivialFramedLattice (Fin 2)).tensor (trivialFramedLattice (Fin 2))).degree
        entangledDiagLine < 0 ∧
      Submodule.arakelovSlope
          ((trivialFramedLattice (Fin 2)).tensor (trivialFramedLattice (Fin 2))).degree
          entangledDiagLine <
        Submodule.arakelovSlope
          ((trivialFramedLattice (Fin 2)).tensor (trivialFramedLattice (Fin 2))).degree
          pureBasisLine := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by linarith [degree_tensor_trivial_entangledDiagLine], ?_⟩
  rw [Submodule.arakelovSlope_def, Submodule.arakelovSlope_def,
    degree_tensor_trivial_entangledDiagLine, degree_tensor_trivial_pureBasisLine,
    finrank_entangledDiagLine, finrank_pureBasisLine, Nat.cast_one, div_one, zero_div]
  linarith

end ConcreteSharpnessSynthesis

end Arakelov.SymmetricTensorSlope
