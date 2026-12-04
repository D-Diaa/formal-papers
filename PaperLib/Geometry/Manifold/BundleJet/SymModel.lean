/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Symmetric Multilinear Jet Models and Higher-Order Symmetry

This module provides the model fibres `PaperLib.Manifold.SymMultilinear 𝕜 E F k` and
`PaperLib.Manifold.SymJetModel 𝕜 E F m` of symmetric continuous multilinear maps up to order `m`,
the symmetrization operator `PaperLib.Manifold.symmetrizeMultilinear` (with operator-norm bound
`≤ 1` over `ℝ` and `ℂ`), the symmetry of `iteratedFDerivWithin` on domains
`s ⊆ closure (interior s)` (and within `range I` for any `ModelWithCorners`), and the Taylor
polynomial realization `PaperLib.Manifold.taylorPoly`.

## Main definitions

- `PaperLib.Manifold.symMultilinearSubmodule`, `PaperLib.Manifold.SymMultilinear`,
  `PaperLib.Manifold.symmetrizeMultilinear`, `PaperLib.Manifold.SymJetModel`,
  `PaperLib.Manifold.symJetInclusion`, `PaperLib.Manifold.symmetrizeJet`,
  `PaperLib.Manifold.evalZeroJet`, `PaperLib.Manifold.taylorPoly`.

## Main results

- `PaperLib.Manifold.isClosed_symMultilinearSubmodule`,
  `PaperLib.Manifold.norm_symmetrizeMultilinear_le_of_norm`,
  `PaperLib.Manifold.norm_symmetrizeMultilinear_le`,
  `PaperLib.Manifold.symmetrizeMultilinear_coe`,
  `PaperLib.Manifold.symmetrizeMultilinear_eq_self_iff`,
  `PaperLib.Manifold.symmetrizeJet_symJetInclusion`.
- `PaperLib.Manifold.iteratedFDerivWithin_symmetric_of_closure_interior`,
  `PaperLib.Manifold.iteratedFDerivWithin_symmetric`, `PaperLib.Manifold.iteratedFDeriv_symmetric`,
  `PaperLib.Manifold.iteratedFDerivWithin_mem_symMultilinear`,
  `PaperLib.Manifold.contDiff_taylorPoly`, `PaperLib.Manifold.iteratedFDeriv_taylorPoly`,
  `PaperLib.Manifold.iteratedFDerivWithin_taylorPoly`.

## References

- D. J. Saunders, *The Geometry of Jet Bundles*, Cambridge University Press, 1989,
  `doi:10.1017/cbo9780511526411`.
- I. Kolář, P. W. Michor, and J. Slovák, *Natural Operations in Differential Geometry*,
  Springer-Verlag, Berlin, 1993, `doi:10.1007/978-3-662-02950-3`.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer-Verlag, New York, 2012,
  `doi:10.1007/978-1-4419-9982-5`.

## Tags

jet bundle, symmetric multilinear map, Schwarz theorem, Taylor polynomial, manifold
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Nat Manifold

namespace PaperLib.Manifold

/-! ### 1. Symmetric continuous multilinear maps and `SymJetModel` -/

section SymMultilinear

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The `𝕜`-submodule of symmetric continuous `k`-multilinear maps from `E` to `F`. -/
@[expose] def symMultilinearSubmodule (k : ℕ) : Submodule 𝕜 (E [×k]→L[𝕜] F) where
  carrier := { f | ∀ σ : Equiv.Perm (Fin k), ∀ v : Fin k → E, f (v ∘ σ) = f v }
  zero_mem' _ _ := rfl
  add_mem' hf hg σ v := by simp [hf σ v, hg σ v]
  smul_mem' c f hf σ v := by simp [hf σ v]

variable {𝕜 E F}

/-- Membership in `symMultilinearSubmodule` is permutation invariance on all argument tuples. -/
@[grind =]
theorem mem_symMultilinearSubmodule_iff {k : ℕ} {f : E [×k]→L[𝕜] F} :
    f ∈ symMultilinearSubmodule 𝕜 E F k ↔
      ∀ σ : Equiv.Perm (Fin k), ∀ v : Fin k → E, f (v ∘ σ) = f v :=
  Iff.rfl

/-- Unfolding lemma for `symMultilinearSubmodule`. -/
theorem symMultilinearSubmodule_def (k : ℕ) :
    (symMultilinearSubmodule 𝕜 E F k : Set (E [×k]→L[𝕜] F)) =
      { f | ∀ σ : Equiv.Perm (Fin k), ∀ v : Fin k → E, f (v ∘ σ) = f v } :=
  rfl

variable (𝕜 E F) in
/-- The submodule of symmetric continuous `k`-multilinear maps is closed in the operator norm. -/
theorem isClosed_symMultilinearSubmodule (k : ℕ) :
    IsClosed (symMultilinearSubmodule 𝕜 E F k : Set (E [×k]→L[𝕜] F)) := by
  have h : (symMultilinearSubmodule 𝕜 E F k : Set (E [×k]→L[𝕜] F)) =
      ⋂ (σ : Equiv.Perm (Fin k)) (v : Fin k → E),
        { f : E [×k]→L[𝕜] F | f (v ∘ σ) = f v } := by
    ext f
    simp [mem_symMultilinearSubmodule_iff]
  rw [h]
  refine isClosed_iInter fun σ ↦ isClosed_iInter fun v ↦ isClosed_eq ?_ ?_
  · exact (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin k ↦ E) F (v ∘ σ)).continuous
  · exact (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin k ↦ E) F v).continuous

variable (𝕜 E F) in
/-- Symmetric continuous `k`-multilinear maps from `E` to `F`, realized as the closed
submodule `symMultilinearSubmodule 𝕜 E F k`. -/
abbrev SymMultilinear (k : ℕ) : Type _ :=
  symMultilinearSubmodule 𝕜 E F k

namespace SymMultilinear

/-- Extensionality for symmetric continuous multilinear maps in terms of pointwise evaluation. -/
@[ext]
theorem ext {k : ℕ} {f g : SymMultilinear 𝕜 E F k}
    (h : ∀ v : Fin k → E, (f : E [×k]→L[𝕜] F) v = (g : E [×k]→L[𝕜] F) v) : f = g :=
  Subtype.ext (ContinuousMultilinearMap.ext h)

/-- Evaluation of a symmetric continuous multilinear map is invariant under permuting inputs. -/
@[simp]
theorem apply_perm {k : ℕ} (f : SymMultilinear 𝕜 E F k) (σ : Equiv.Perm (Fin k))
    (v : Fin k → E) : (f : E [×k]→L[𝕜] F) (v ∘ σ) = (f : E [×k]→L[𝕜] F) v :=
  f.2 σ v

/-- A symmetric continuous `k`-multilinear map space is complete when `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] (k : ℕ) : CompleteSpace (SymMultilinear 𝕜 E F k) :=
  (isClosed_symMultilinearSubmodule 𝕜 E F k).completeSpace_coe

/-- A symmetric continuous `k`-multilinear map space is finite-dimensional when `E` and `F` are. -/
instance instFiniteDimensional [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] (k : ℕ) :
    FiniteDimensional 𝕜 (SymMultilinear 𝕜 E F k) := by
  have : FiniteDimensional 𝕜 (E [×k]→L[𝕜] F) :=
    Module.Finite.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact FiniteDimensional.of_injective (symMultilinearSubmodule 𝕜 E F k).subtype
    Subtype.val_injective

end SymMultilinear

private theorem norm_symmetrize_le_aux {k : ℕ} (f : E [×k]→L[𝕜] F) :
    ‖((k ! : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k), f.domDomCongr σ)‖ ≤
      ‖(k ! : 𝕜)⁻¹‖ * (k ! : ℝ) * ‖f‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _)) fun v ↦ ?_
  calc ‖((k ! : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k), f.domDomCongr σ) v‖
      = ‖(k ! : 𝕜)⁻¹‖ * ‖∑ σ : Equiv.Perm (Fin k), f (v ∘ σ)‖ := by
        rw [smul_apply, sum_apply, norm_smul]
        simp only [ContinuousMultilinearMap.domDomCongr_apply]
        rfl
    _ ≤ ‖(k ! : 𝕜)⁻¹‖ * ∑ σ : Equiv.Perm (Fin k), ‖f (v ∘ σ)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ‖(k ! : 𝕜)⁻¹‖ * ∑ _σ : Equiv.Perm (Fin k), ‖f‖ * ∏ i, ‖v i‖ := by
        gcongr with σ
        simpa only [Function.comp_apply, Equiv.prod_comp σ (fun i ↦ ‖v i‖)] using
          f.le_opNorm (v ∘ σ)
    _ = ‖(k ! : 𝕜)⁻¹‖ * (k ! : ℝ) * ‖f‖ * ∏ i, ‖v i‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring

variable (𝕜 E F) in
/-- Symmetrization of continuous `k`-multilinear maps: `(k!)⁻¹ • ∑ σ, f ∘ σ`, bundled as a
continuous linear map `(E [×k]→L[𝕜] F) →L[𝕜] SymMultilinear 𝕜 E F k`. -/
@[expose] def symmetrizeMultilinear (k : ℕ) : (E [×k]→L[𝕜] F) →L[𝕜] SymMultilinear 𝕜 E F k :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨(k ! : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k), f.domDomCongr σ, fun τ v ↦ by
          simp only [smul_apply, sum_apply, ContinuousMultilinearMap.domDomCongr_apply]
          congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl⟩
      map_add' := fun f g ↦ by
        ext v
        simp [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext v
        simp [Finset.smul_sum, smul_comm c] }
    (‖(k ! : 𝕜)⁻¹‖ * (k ! : ℝ))
    fun f ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound
        (mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _)) fun v ↦ ?_
      calc ‖((k ! : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k), f.domDomCongr σ) v‖
          = ‖(k ! : 𝕜)⁻¹‖ * ‖∑ σ : Equiv.Perm (Fin k), f (v ∘ σ)‖ := by
            rw [smul_apply, sum_apply, norm_smul]
            simp only [ContinuousMultilinearMap.domDomCongr_apply]
            rfl
        _ ≤ ‖(k ! : 𝕜)⁻¹‖ * ∑ σ : Equiv.Perm (Fin k), ‖f (v ∘ σ)‖ := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ ‖(k ! : 𝕜)⁻¹‖ * ∑ _σ : Equiv.Perm (Fin k), ‖f‖ * ∏ i, ‖v i‖ := by
            gcongr with σ
            simpa only [Function.comp_apply, Equiv.prod_comp σ (fun i ↦ ‖v i‖)] using
              f.le_opNorm (v ∘ σ)
        _ = ‖(k ! : 𝕜)⁻¹‖ * (k ! : ℝ) * ‖f‖ * ∏ i, ‖v i‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
            ring

/-- Defining formula for `PaperLib.Manifold.symmetrizeMultilinear`. -/
theorem symmetrizeMultilinear_def (k : ℕ) (f : E [×k]→L[𝕜] F) :
    (symmetrizeMultilinear 𝕜 E F k f : E [×k]→L[𝕜] F) =
      (k ! : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k), f.domDomCongr σ :=
  rfl

/-- Pointwise evaluation of `PaperLib.Manifold.symmetrizeMultilinear`. -/
@[simp, grind =]
theorem symmetrizeMultilinear_apply (k : ℕ) (f : E [×k]→L[𝕜] F) (v : Fin k → E) :
    (symmetrizeMultilinear 𝕜 E F k f : E [×k]→L[𝕜] F) v =
      (k ! : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k), f (v ∘ σ) := by
  simp only [symmetrizeMultilinear_def, smul_apply, sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  rfl

/-- General norm bound for `symmetrizeMultilinear` over any nontrivially normed field. -/
theorem norm_symmetrizeMultilinear_le_of_norm (k : ℕ) (f : E [×k]→L[𝕜] F) :
    ‖symmetrizeMultilinear 𝕜 E F k f‖ ≤ ‖(k ! : 𝕜)⁻¹‖ * (k ! : ℝ) * ‖f‖ := by
  rw [← Submodule.norm_coe]
  exact norm_symmetrize_le_aux f

/-- Over `ℝ` or `ℂ` (`[IsRCLikeNormedField 𝕜]`), symmetrization has operator norm at most `1`. -/
theorem norm_symmetrizeMultilinear_le [IsRCLikeNormedField 𝕜] (k : ℕ) (f : E [×k]→L[𝕜] F) :
    ‖symmetrizeMultilinear 𝕜 E F k f‖ ≤ ‖f‖ := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have hcast : (k ! : 𝕜) = ((k ! : ℝ) : 𝕜) := by norm_cast
  have hnorm : ‖(k ! : 𝕜)‖ = (k ! : ℝ) := by
    rw [hcast, RCLike.norm_ofReal, abs_of_pos (by positivity)]
  have hle := norm_symmetrizeMultilinear_le_of_norm k f
  rwa [norm_inv, hnorm, inv_mul_cancel₀ (by positivity), one_mul] at hle

/-- Symmetrization acts as the identity on symmetric multilinear maps when `(k! : 𝕜) ≠ 0`. -/
theorem symmetrizeMultilinear_coe {k : ℕ} (hk : (k ! : 𝕜) ≠ 0) (f : SymMultilinear 𝕜 E F k) :
    symmetrizeMultilinear 𝕜 E F k (f : E [×k]→L[𝕜] F) = f := by
  ext v
  rw [symmetrizeMultilinear_apply]
  simp only [SymMultilinear.apply_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ hk]

/-- Characterization of symmetric multilinear maps via fixed points of `symmetrizeMultilinear`. -/
theorem symmetrizeMultilinear_eq_self_iff {k : ℕ} (hk : (k ! : 𝕜) ≠ 0) {f : E [×k]→L[𝕜] F} :
    (symmetrizeMultilinear 𝕜 E F k f : E [×k]→L[𝕜] F) = f ↔
      f ∈ symMultilinearSubmodule 𝕜 E F k := by
  refine ⟨fun h ↦ h ▸ (symmetrizeMultilinear 𝕜 E F k f).2, fun hf ↦ ?_⟩
  exact congrArg Subtype.val (symmetrizeMultilinear_coe hk ⟨f, hf⟩)

variable (𝕜 E F) in
/-- Model fibre of symmetric Taylor jets of order at most `m` from `E` to `F`. -/
abbrev SymJetModel (m : ℕ) : Type _ :=
  ∀ k : Fin (m + 1), SymMultilinear 𝕜 E F k

variable (𝕜 E F) in
/-- Canonical continuous linear inclusion of `SymJetModel 𝕜 E F m` into the ambient product of
continuous multilinear maps of orders `0, …, m`. -/
@[expose] def symJetInclusion (m : ℕ) :
    SymJetModel 𝕜 E F m →L[𝕜] (∀ k : Fin (m + 1), E [×k]→L[𝕜] F) :=
  ContinuousLinearMap.pi fun k ↦
    (symMultilinearSubmodule 𝕜 E F k).subtypeL.comp (ContinuousLinearMap.proj k)

@[simp]
theorem symJetInclusion_apply (m : ℕ) (v : SymJetModel 𝕜 E F m) (k : Fin (m + 1)) :
    symJetInclusion 𝕜 E F m v k = (v k : E [×k]→L[𝕜] F) :=
  rfl

variable (𝕜 E F) in
/-- Coordinatewise symmetrization from the ambient order-`≤ m` multilinear product onto
`SymJetModel 𝕜 E F m`. -/
@[expose] def symmetrizeJet (m : ℕ) :
    (∀ k : Fin (m + 1), E [×k]→L[𝕜] F) →L[𝕜] SymJetModel 𝕜 E F m :=
  ContinuousLinearMap.pi fun k ↦
    (symmetrizeMultilinear 𝕜 E F k).comp (ContinuousLinearMap.proj k)

@[simp]
theorem symmetrizeJet_apply (m : ℕ) (v : ∀ k : Fin (m + 1), E [×k]→L[𝕜] F)
    (k : Fin (m + 1)) :
    symmetrizeJet 𝕜 E F m v k = symmetrizeMultilinear 𝕜 E F k (v k) :=
  rfl

@[simp]
theorem symmetrizeJet_symJetInclusion [IsRCLikeNormedField 𝕜] (m : ℕ)
    (v : SymJetModel 𝕜 E F m) :
    symmetrizeJet 𝕜 E F m (symJetInclusion 𝕜 E F m v) = v := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  ext k u
  simp only [symmetrizeJet_apply, symJetInclusion_apply, symmetrizeMultilinear_apply,
    SymMultilinear.apply_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1))]

variable (𝕜 E F) in
/-- Extraction of the order-`0` value in `F` from a symmetric jet in `SymJetModel 𝕜 E F m`. -/
@[expose] def evalZeroJet (m : ℕ) : SymJetModel 𝕜 E F m →L[𝕜] F :=
  (continuousMultilinearCurryFin0 𝕜 E F : (E [×0]→L[𝕜] F) →L[𝕜] F).comp
    ((symMultilinearSubmodule 𝕜 E F 0).subtypeL.comp
      (ContinuousLinearMap.proj (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))))

@[simp]
theorem evalZeroJet_apply (m : ℕ) (v : SymJetModel 𝕜 E F m) :
    evalZeroJet 𝕜 E F m v = (v ⟨0, Nat.zero_lt_succ m⟩ : E [×0]→L[𝕜] F) 0 :=
  rfl

end SymMultilinear

/-! ### 2. Symmetry of higher derivatives and Taylor polynomial realization -/

section SymmetryAndTaylor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem iteratedFDerivWithin_symmetric_on {s : Set E} (hs : UniqueDiffOn 𝕜 s)
    (hclosure : s ⊆ closure (interior s)) {k : ℕ} {f : E → F} (hf : ContDiffOn 𝕜 k f s) :
    ∀ m ≤ k, ∀ z ∈ s, ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E),
      iteratedFDerivWithin 𝕜 m f s z (v ∘ σ) = iteratedFDerivWithin 𝕜 m f s z v := by
  intro m
  induction m with
  | zero =>
    intro _ z _ σ v
    exact congrArg _ (funext fun i ↦ Fin.elim0 i)
  | succ m ih =>
    rcases m with - | n
    · intro _ z _ σ v
      have hsub : Subsingleton (Fin 1) := inferInstance
      exact congrArg _ (funext fun i ↦ congrArg v (hsub.elim (σ i) i))
    · intro hle z hz σ v
      have ih_succ : ∀ y ∈ s, ∀ (τ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → E),
          iteratedFDerivWithin 𝕜 (n + 1) f s y (w ∘ τ) =
            iteratedFDerivWithin 𝕜 (n + 1) f s y w :=
        ih (Nat.le_of_succ_le hle)
      have h_fix_zero : ∀ (τ : Equiv.Perm (Fin (n + 2))), τ 0 = 0 → ∀ w : Fin (n + 2) → E,
          iteratedFDerivWithin 𝕜 (n + 2) f s z (w ∘ τ) =
            iteratedFDerivWithin 𝕜 (n + 2) f s z w := by
        intro τ hτ0 w
        let τ' : Equiv.Perm (Fin (n + 1)) :=
          { toFun := fun i ↦ (τ i.succ).pred (fun h ↦ by
              have : i.succ = 0 := τ.injective (h.trans hτ0.symm)
              exact Fin.succ_ne_zero i this)
            invFun := fun i ↦ (τ.symm i.succ).pred (fun h ↦ by
              have h' := congrArg τ h
              rw [τ.apply_symm_apply, hτ0] at h'
              exact Fin.succ_ne_zero i h')
            left_inv := fun i ↦ by ext; simp
            right_inv := fun i ↦ by ext; simp }
        let L := ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E F τ'
        let g' := iteratedFDerivWithin 𝕜 (n + 1) f s
        have hg'_eq : ∀ y ∈ s, (L ∘ g') y = g' y := fun y hy ↦ by
          ext u
          exact ih_succ y hy τ' u
        have hg'_diff : DifferentiableWithinAt 𝕜 g' s z := by
          have hc : ContDiffWithinAt 𝕜 1 g' s z :=
            (hf z hz).iteratedFDerivWithin_right hs (by norm_cast; omega) hz
          exact hc.differentiableWithinAt one_ne_zero
        have hcomp := (L : (E [×n + 1]→L[𝕜] F) →L[𝕜] (E [×n + 1]→L[𝕜] F)).hasFDerivAt
          |>.comp_hasFDerivWithinAt z hg'_diff.hasFDerivWithinAt
        have hderiv : fderivWithin 𝕜 g' s z =
            (L : (E [×n + 1]→L[𝕜] F) →L[𝕜] (E [×n + 1]→L[𝕜] F)) ∘L
              fderivWithin 𝕜 g' s z := by
          rw [← hcomp.fderivWithin (hs z hz)]
          exact (fderivWithin_congr hg'_eq (hg'_eq z hz)).symm
        have htail : Fin.tail (w ∘ τ) = (Fin.tail w) ∘ τ' := by
          ext i
          simp [τ', Fin.tail]
        calc iteratedFDerivWithin 𝕜 (n + 2) f s z (w ∘ τ)
            = fderivWithin 𝕜 g' s z ((w ∘ τ) 0) (Fin.tail (w ∘ τ)) :=
              iteratedFDerivWithin_succ_apply_left _
          _ = fderivWithin 𝕜 g' s z (w 0) ((Fin.tail w) ∘ τ') := by
              simp [hτ0, htail]
          _ = (L (fderivWithin 𝕜 g' s z (w 0))) (Fin.tail w) := rfl
          _ = fderivWithin 𝕜 g' s z (w 0) (Fin.tail w) := by
              have := congrArg (fun T : E →L[𝕜] (E [×n + 1]→L[𝕜] F) ↦ T (w 0) (Fin.tail w)) hderiv
              exact this.symm
          _ = iteratedFDerivWithin 𝕜 (n + 2) f s z w :=
              (iteratedFDerivWithin_succ_apply_left _).symm
      have h_swap01 : ∀ w : Fin (n + 2) → E,
          iteratedFDerivWithin 𝕜 (n + 2) f s z (w ∘ Equiv.swap 0 1) =
            iteratedFDerivWithin 𝕜 (n + 2) f s z w := by
        intro w
        let g := iteratedFDerivWithin 𝕜 n f s
        let e := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) ↦ E) F).symm
        have hg_c2 : ContDiffWithinAt 𝕜 2 g s z :=
          (hf z hz).iteratedFDerivWithin_right hs (by norm_cast; omega) hz
        have he_comp : fderivWithin 𝕜 (iteratedFDerivWithin 𝕜 (n + 1) f s) s z =
            (e : (E →L[𝕜] E [×n]→L[𝕜] F) →L[𝕜] E [×n + 1]→L[𝕜] F) ∘L
              fderivWithin 𝕜 (fderivWithin 𝕜 g s) s z :=
          e.comp_fderivWithin (hs z hz)
        have hsymm : IsSymmSndFDerivWithinAt 𝕜 g s z :=
          hg_c2.isSymmSndFDerivWithinAt (by simp) hs (hclosure hz) hz
        have hexpand (u : Fin (n + 2) → E) :
            iteratedFDerivWithin 𝕜 (n + 2) f s z u =
              fderivWithin 𝕜 (fderivWithin 𝕜 g s) s z (u 0) (u 1) (Fin.tail (Fin.tail u)) := by
          rw [iteratedFDerivWithin_succ_apply_left, he_comp, ContinuousLinearMap.comp_apply]
          simp [e, Fin.tail]
        have htail2 : Fin.tail (Fin.tail (w ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail w) := by
          ext i
          simp only [Fin.tail, Function.comp_apply]
          have hi0 : i.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have hi1 : i.succ.succ ≠ (1 : Fin (n + 2)) := by
            intro h
            have := congrArg Fin.val h
            simp at this
          rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        rw [hexpand (w ∘ Equiv.swap 0 1), hexpand w, htail2]
        have h01 : (w ∘ Equiv.swap 0 1) 0 = w 1 := by simp
        have h10 : (w ∘ Equiv.swap 0 1) 1 = w 0 := by simp
        rw [h01, h10, hsymm (w 1) (w 0)]
      have h_swap0 : ∀ (i : Fin (n + 2)) (w : Fin (n + 2) → E),
          iteratedFDerivWithin 𝕜 (n + 2) f s z (w ∘ Equiv.swap 0 i) =
            iteratedFDerivWithin 𝕜 (n + 2) f s z w := by
        intro i w
        rcases eq_or_ne i 0 with rfl | hi0
        · simp
        rcases eq_or_ne i 1 with rfl | hi1
        · exact h_swap01 w
        · have hdecomp : Equiv.swap (0 : Fin (n + 2)) i =
              Equiv.swap 1 i * (Equiv.swap 0 1 * Equiv.swap 1 i) := by
            ext j
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
            split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp_all
          have hfix : (Equiv.swap (1 : Fin (n + 2)) i) 0 = 0 :=
            Equiv.swap_apply_of_ne_of_ne (by simp) hi0.symm
          rw [hdecomp, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc,
            ← Function.comp_assoc]
          rw [h_fix_zero _ hfix, h_swap01, h_fix_zero _ hfix]
      let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (σ 0) * σ
      have hτ0 : τ 0 = 0 := by simp [τ]
      have hσ : σ = Equiv.swap 0 (σ 0) * τ := by
        simp [τ, ← mul_assoc]
      rw [hσ, Equiv.Perm.coe_mul, ← Function.comp_assoc, h_fix_zero τ hτ0, h_swap0 (σ 0) v]

/-- Over `ℝ` or `ℂ`, the `k`-th iterated derivative of a function `C^k` within a set `s` satisfying
`UniqueDiffOn 𝕜 s` and `s ⊆ closure (interior s)` is symmetric at every point `z ∈ s`. -/
theorem iteratedFDerivWithin_symmetric_of_closure_interior {s : Set E} (hs : UniqueDiffOn 𝕜 s)
    (hclosure : s ⊆ closure (interior s)) {k : ℕ} {f : E → F} {z : E} (hz : z ∈ s)
    (hf : ContDiffWithinAt 𝕜 k f s z) (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
    iteratedFDerivWithin 𝕜 k f s z (v ∘ σ) = iteratedFDerivWithin 𝕜 k f s z v := by
  obtain ⟨u, huo, hzu, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem hz] at hfu
  rw [← iteratedFDerivWithin_inter_open huo hzu]
  refine iteratedFDerivWithin_symmetric_on (hs.inter huo) ?_ hfu k le_rfl z ⟨hz, hzu⟩ σ v
  intro y hy
  have hy' := huo.inter_closure ⟨hy.2, hclosure hy.1⟩
  rwa [← huo.interior_eq, ← interior_inter, Set.inter_comm u s] at hy'

/-- Over `ℝ` or `ℂ`, the `k`-th iterated derivative within `range I` of a `C^k` map is symmetric
at every point `z ∈ range I`, for any model with corners `I` (including with boundary/corners). -/
theorem iteratedFDerivWithin_symmetric {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {k : ℕ} {f : E → F} {z : E} (hz : z ∈ range I)
    (hf : ContDiffWithinAt 𝕜 k f (range I) z) (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
    iteratedFDerivWithin 𝕜 k f (range I) z (v ∘ σ) = iteratedFDerivWithin 𝕜 k f (range I) z v :=
  iteratedFDerivWithin_symmetric_of_closure_interior I.uniqueDiffOn
    I.range_subset_closure_interior hz hf σ v

/-- Over `ℝ` or `ℂ`, the `k`-th iterated derivative of a `C^k` map is symmetric. -/
theorem iteratedFDeriv_symmetric {k : ℕ} {f : E → F} {z : E} (hf : ContDiffAt 𝕜 k f z)
    (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
    iteratedFDeriv 𝕜 k f z (v ∘ σ) = iteratedFDeriv 𝕜 k f z v := by
  rw [← iteratedFDerivWithin_univ]
  have hz : z ∈ range (𝓘(𝕜, E) : E → E) := by simp
  have hconv : range (𝓘(𝕜, E) : E → E) = univ := ModelWithCorners.range_eq_univ 𝓘(𝕜, E)
  have hf' : ContDiffWithinAt 𝕜 k f (range (𝓘(𝕜, E) : E → E)) z := by
    rw [hconv, contDiffWithinAt_univ]
    exact hf
  simpa only [hconv] using iteratedFDerivWithin_symmetric 𝓘(𝕜, E) hz hf' σ v

/-- Over `ℝ` or `ℂ`, the `k`-th iterated derivative within `range I` of a `C^k` map lies in
`symMultilinearSubmodule 𝕜 E F k`. -/
theorem iteratedFDerivWithin_mem_symMultilinear {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {k : ℕ} {f : E → F} {z : E} (hz : z ∈ range I)
    (hf : ContDiffWithinAt 𝕜 k f (range I) z) :
    iteratedFDerivWithin 𝕜 k f (range I) z ∈ symMultilinearSubmodule 𝕜 E F k :=
  fun σ v ↦ iteratedFDerivWithin_symmetric I hz hf σ v

omit [IsRCLikeNormedField 𝕜] in
/-- Local Taylor polynomial associated to a symmetric jet `v : SymJetModel 𝕜 E F m` centered at
`z₀ : E`: `z ↦ ∑ k, (k!)⁻¹ • v k (fun _ ↦ z - z₀)`. -/
@[expose] def taylorPoly {m : ℕ} (z₀ : E) (v : SymJetModel 𝕜 E F m) (z : E) : F :=
  ∑ k : Fin (m + 1), (k.1 ! : 𝕜)⁻¹ • (v k : E [×k]→L[𝕜] F) fun _ ↦ z - z₀

omit [IsRCLikeNormedField 𝕜] in
/-- Unfolding lemma for `PaperLib.Manifold.taylorPoly`. -/
theorem taylorPoly_def {m : ℕ} (z₀ : E) (v : SymJetModel 𝕜 E F m) (z : E) :
    taylorPoly z₀ v z =
      ∑ k : Fin (m + 1), (k.1 ! : 𝕜)⁻¹ • (v k : E [×k]→L[𝕜] F) fun _ ↦ z - z₀ :=
  rfl

omit [IsRCLikeNormedField 𝕜] in
/-- Every Taylor polynomial `taylorPoly z₀ v` is analytic (`C^ω`) on `E`. -/
theorem contDiff_taylorPoly {m : ℕ} (z₀ : E) (v : SymJetModel 𝕜 E F m) :
    ContDiff 𝕜 ω (taylorPoly z₀ v) := by
  refine ContDiff.sum fun k _ ↦ ContDiff.const_smul _ ?_
  exact (v k : E [×k]→L[𝕜] F).contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const)

private theorem iteratedFDeriv_monomial_term {k : ℕ} (f : SymMultilinear 𝕜 E F k)
    (z₀ : E) (j : ℕ) :
    iteratedFDeriv 𝕜 j (fun z ↦ (k ! : 𝕜)⁻¹ • (f : E [×k]→L[𝕜] F) fun _ ↦ z - z₀) z₀ =
      if h : j = k then h ▸ (f : E [×k]→L[𝕜] F) else 0 := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  let g : E → F := fun z ↦ (k ! : 𝕜)⁻¹ • (f : E [×k]→L[𝕜] F) fun _ ↦ z - z₀
  let q : FormalMultilinearSeries 𝕜 E F :=
    fun r ↦ if h : r = k then (k ! : 𝕜)⁻¹ • (h ▸ (f : E [×k]→L[𝕜] F)) else 0
  have hpow : HasFiniteFPowerSeriesOnBall g q z₀ (k + 1) ⊤ := by
    refine HasFiniteFPowerSeriesOnBall.mk' (fun r hr ↦ ?_) ENNReal.zero_lt_top fun y _ ↦ ?_
    · have : r ≠ k := Nat.ne_of_gt hr
      simp [q, this]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_self k))]
      · simp only [q, ↓reduceDIte, g, add_sub_cancel_left]
        rfl
      · intro r _ hrk
        simp [q, hrk]
  have han : AnalyticOn 𝕜 g univ := by
    intro y _
    let L : E →L[𝕜] (Fin k → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id 𝕜 E
    have hd : AnalyticAt 𝕜 (fun z ↦ L z - fun _ ↦ z₀) y :=
      (L.analyticAt y).sub analyticAt_const
    exact (((f : E [×k]→L[𝕜] F).analyticAt.comp hd).const_smul).analyticWithinAt
  ext w
  rw [hpow.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum han w]
  by_cases hj : j = k
  · subst hj
    simp only [q, ↓reduceDIte, smul_apply]
    have hsum : ∑ σ : Equiv.Perm (Fin j), (f : E [×j]→L[𝕜] F) (fun i ↦ w (σ i)) =
        (j ! : 𝕜) • (f : E [×j]→L[𝕜] F) w := by
      have hterm : ∀ σ : Equiv.Perm (Fin j),
          (f : E [×j]→L[𝕜] F) (fun i ↦ w (σ i)) = (f : E [×j]→L[𝕜] F) w :=
        fun σ ↦ f.apply_perm σ w
      simp [hterm, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜]
    rw [← Finset.smul_sum, hsum, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  · simp [q, hj]

/-- The `j`-th iterated derivative of `taylorPoly z₀ v` at `z₀` recovers `v j`. -/
theorem iteratedFDeriv_taylorPoly {m : ℕ} (z₀ : E) (v : SymJetModel 𝕜 E F m)
    (j : Fin (m + 1)) :
    iteratedFDeriv 𝕜 j.1 (taylorPoly z₀ v) z₀ = (v j : E [×j.1]→L[𝕜] F) := by
  let term : Fin (m + 1) → E → F :=
    fun k z ↦ (k.1 ! : 𝕜)⁻¹ • (v k : E [×k.1]→L[𝕜] F) fun _ ↦ z - z₀
  have hfun : taylorPoly z₀ v = fun z ↦ ∑ k : Fin (m + 1), term k z := by
    ext z
    simp [taylorPoly_def, term]
  have hsum_eq := iteratedFDeriv_fun_sum_apply (𝕜 := 𝕜) (f := term) (u := Finset.univ)
    (n := j.1) (x := z₀) fun k _ ↦ ((v k : E [×k.1]→L[𝕜] F).contDiff.comp
      (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const)).const_smul _ |>.contDiffAt
  rw [hfun, hsum_eq, Finset.sum_eq_single j]
  · simp [term, iteratedFDeriv_monomial_term]
  · intro k _ hkj
    have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne hkj.symm
    simp [term, iteratedFDeriv_monomial_term, hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Within `range I`, the `j`-th iterated derivative of `taylorPoly z₀ v` at `z₀ ∈ range I`
recovers `v j`. -/
theorem iteratedFDerivWithin_taylorPoly {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {m : ℕ} {z₀ : E} (hz₀ : z₀ ∈ range I)
    (v : SymJetModel 𝕜 E F m) (j : Fin (m + 1)) :
    iteratedFDerivWithin 𝕜 j.1 (taylorPoly z₀ v) (range I) z₀ = (v j : E [×j.1]→L[𝕜] F) := by
  rw [iteratedFDerivWithin_eq_iteratedFDeriv I.uniqueDiffOn
    ((contDiff_taylorPoly z₀ v).contDiffAt.of_le le_top) hz₀]
  exact iteratedFDeriv_taylorPoly z₀ v j

end SymmetryAndTaylor

end PaperLib.Manifold
