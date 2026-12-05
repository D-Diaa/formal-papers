/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.ShaleStinespringCore
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.NoncommProd

/-!
# Multi-Mode Orthogonal Bosonic Squeezing Unitaries and Uniform Moment Bounds

Mode-by-mode and finite-subset diagonal bosonic squeezing unitaries on `SymmetricFock.SymFock H`
over a Hilbert basis `b : HilbertBasis ι ℂ H`:

1. **Single-mode squeezer (`modeSqueezer`)**: conjugation of `directSumOneModeSqueezer r` along
   the orthogonal decomposition $H \simeq \mathbb{C} b_i \oplus_2 (\mathrm{span}\{b_i\})^\perp$,
   commutativity on distinct modes (`modeSqueezer_comm`), higher number-domain invariance, exact
   Bogoliubov conjugation on $\mathcal{D}(\mathcal{N}^{1/2})$, and orthogonal coherent overlap.
2. **Finite-subset diagonal squeezer (`diagSqueezerFinset`)**: commuting finite products of
   single-mode squeezers over $S \in \mathrm{Finset}(\iota)$, exact Bogoliubov intertwining with
   `coshFinsetOp` and `sinhFinsetOp` (including antiunitary conjugation `J` intertwining).
3. **Uniform-in-$S$ moment bounds, overlap, and witness**: quantitative polynomial moment bounds
   $\sum_n (n+1)^k \|(U_S \Psi)_n\|^2 \le 2^{k^2+2k}(1+M)^k \sum_n (n+1)^k \|\Psi_n\|^2$
   depending only on $M \ge \sum_{i \in S} s_i^2$, coherent overlaps, $L^2$ distance bounds, and a
   concrete two-mode witness on `EuclideanSpace ℂ (Fin 2)`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Submodule Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal TensorProduct

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u
private abbrev OrthSub {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :=
  ↥(Submodule.span ℂ ({v} : Set E))ᗮ

private abbrev SqDom (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  ↥(numberOpSqrt (H := E)).domain

section UnitSplit
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma inner_self_eq_one_of_norm_eq_one {v : E} (hv : ‖v‖ = 1) : ⟪v, v⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hv]; simp

private lemma mem_orth_singleton_iff (v w : E) :
    w ∈ (Submodule.span ℂ ({v} : Set E))ᗮ ↔ ⟪v, w⟫_ℂ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

private lemma sub_inner_smul_mem_orth {v : E} (hv : ‖v‖ = 1) (x : E) :
    x - ⟪v, x⟫_ℂ • v ∈ (Submodule.span ℂ ({v} : Set E))ᗮ := by
  rw [mem_orth_singleton_iff, inner_sub_right, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hv, mul_one, sub_self]

private def unitSplit (v : E) (hv : ‖v‖ = 1) : E ≃ₗᵢ[ℂ] WithLp 2 (ℂ × OrthSub v) where
  toFun x := WithLp.toLp 2 (⟪v, x⟫_ℂ, ⟨x - ⟪v, x⟫_ℂ • v, sub_inner_smul_mem_orth hv x⟩)
  invFun y := y.fst • v + (y.snd : E)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (inner_add_right _ _ _) <| Subtype.ext <|
    by change _ - _ = (_ - _) + (_ - _); rw [inner_add_right, add_smul]; abel
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (inner_smul_right _ _ _) <|
    Subtype.ext <| by simp [smul_sub, smul_smul]
  left_inv _ := add_sub_cancel _ _
  right_inv y :=
    have hi : ⟪v, y.fst • v + y.snd.1⟫_ℂ = y.fst := by
      rw [inner_add_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hv,
        (mem_orth_singleton_iff v y.snd.1).mp y.snd.2]; simp
    WithLp.ofLp_injective 2 <| Prod.ext hi <| Subtype.ext <| by
      change (y.fst • v + y.snd.1) - _ = y.snd.1; rw [hi, add_sub_cancel_left]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (⟪v, x⟫_ℂ • v)
      (x - ⟪v, x⟫_ℂ • v) (by rw [inner_smul_left,
        (mem_orth_singleton_iff v _).mp (sub_inner_smul_mem_orth hv x), mul_zero])
    rw [add_sub_cancel, ← sq, ← sq, ← sq, norm_smul, hv, mul_one] at hp
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact hp.symm

private lemma unitSplit_apply_self (v : E) (hv : ‖v‖ = 1) :
    unitSplit v hv v = WithLp.toLp 2 ((1 : ℂ), (0 : OrthSub v)) :=
  WithLp.ofLp_injective 2 <| Prod.ext (inner_self_eq_one_of_norm_eq_one hv) <| Subtype.ext <| by
    change v - ⟪v, v⟫_ℂ • v = 0; rw [inner_self_eq_one_of_norm_eq_one hv, one_smul, sub_self]

private lemma unitSplit_apply_orth (v : E) (hv : ‖v‖ = 1) {w : E} (hw : ⟪v, w⟫_ℂ = 0) :
    unitSplit v hv w = WithLp.toLp 2 ((0 : ℂ), ⟨w, (mem_orth_singleton_iff v w).mpr hw⟩) :=
  WithLp.ofLp_injective 2 <| Prod.ext hw <| Subtype.ext <| by
    change w - ⟪v, w⟫_ℂ • v = w; rw [hw, zero_smul, sub_zero]

private def unitSqueezer (v : E) (hv : ‖v‖ = 1) (r : ℝ) : SymFock E ≃ₗᵢ[ℂ] SymFock E :=
  ((symFockCongr (unitSplit v hv)).trans (directSumOneModeSqueezer r)).trans
    (symFockCongr (unitSplit v hv)).symm

private lemma symFockDirectSumTensorEquiv_unitSqueezer (v : E) (hv : ‖v‖ = 1) (r : ℝ)
    (Ψ : SymFock E) :
    symFockDirectSumTensorEquiv (symFockCongr (unitSplit v hv) (unitSqueezer v hv r Ψ)) =
      HilbertTensor.congrIsometry (oneModeSqueezer r)
        (.refl ℂ (SymFock ↥(Submodule.span ℂ ({v} : Set E))ᗮ))
        (symFockDirectSumTensorEquiv (symFockCongr (unitSplit v hv) Ψ)) := by
  let U := symFockCongr (unitSplit v hv)
  have h : U (unitSqueezer v hv r Ψ) = directSumOneModeSqueezer r (U Ψ) := by
    change U (U.symm (directSumOneModeSqueezer r (U Ψ))) = _; exact U.apply_symm_apply _
  rw [h, symFockDirectSumTensorEquiv_directSumOneModeSqueezer]
end UnitSplit

section ProdHelpers
variable {A B C D : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C]
  [InnerProductSpace ℂ C] [NormedAddCommGroup D] [InnerProductSpace ℂ D]

private lemma symFockDirectSumTensorEquiv_expVec_pair (x : WithLp 2 (A × B)) :
    symFockDirectSumTensorEquiv (expVec x) = HilbertTensor.tmul ℂ (expVec x.fst) (expVec x.snd) :=
  symFockDirectSumTensorEquiv_expVec x.fst x.snd

private def prodCongrL2 (U : A ≃ₗᵢ[ℂ] B) (V : C ≃ₗᵢ[ℂ] D) :
    WithLp 2 (A × C) ≃ₗᵢ[ℂ] WithLp 2 (B × D) where
  toFun x := WithLp.toLp 2 (U x.fst, V x.snd)
  invFun y := WithLp.toLp 2 (U.symm y.fst, V.symm y.snd)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  left_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [WithLp.prod_norm_sq_eq_of_L2]

private lemma symFockDirectSumTensorEquiv_prodCongrL2 (U : A ≃ₗᵢ[ℂ] B) (V : C ≃ₗᵢ[ℂ] D) :
    (symFockCongr (prodCongrL2 U V)).trans symFockDirectSumTensorEquiv =
      symFockDirectSumTensorEquiv.trans
        (HilbertTensor.congrIsometry (symFockCongr U) (symFockCongr V)) :=
  LinearIsometryEquiv.ext fun Ψ ↦ DFunLike.congr_fun (hom_ext_expVec fun x ↦ by
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.trans_apply, symFockCongr_expVec,
      symFockDirectSumTensorEquiv_expVec_pair, HilbertTensor.congrIsometry_tmul]
    rfl :
    ((symFockCongr (prodCongrL2 U V)).trans
        symFockDirectSumTensorEquiv).toContinuousLinearEquiv.toContinuousLinearMap =
      (symFockDirectSumTensorEquiv.trans (HilbertTensor.congrIsometry (symFockCongr U)
        (symFockCongr V))).toContinuousLinearEquiv.toContinuousLinearMap) Ψ

private lemma symFockDirectSumTensorEquiv_prodCongrL2_refl_symm (V : C ≃ₗᵢ[ℂ] D)
    (T : HilbertTensor ℂ (SymFock A) (SymFock D)) :
    symFockDirectSumTensorEquiv ((symFockCongr (prodCongrL2 (.refl ℂ A) V)).symm
        (symFockDirectSumTensorEquiv.symm T)) =
      HilbertTensor.congrIsometry (.refl ℂ (SymFock A)) (symFockCongr V).symm T := by
  simpa [LinearIsometryEquiv.trans_apply, symFockCongr_symm, symFockCongr_refl,
    show (prodCongrL2 (.refl ℂ A) V).symm = prodCongrL2 (.refl ℂ A) V.symm from
      LinearIsometryEquiv.ext fun _ ↦ rfl] using LinearIsometryEquiv.ext_iff.mp
    (symFockDirectSumTensorEquiv_prodCongrL2 (.refl ℂ A) V.symm)
    (symFockDirectSumTensorEquiv.symm T)

private lemma congrIsometry_left_right_comm (U : A ≃ₗᵢ[ℂ] B) (V : C ≃ₗᵢ[ℂ] D)
    (Ξ : HilbertTensor ℂ A C) :
    HilbertTensor.congrIsometry (.refl ℂ B) V (HilbertTensor.congrIsometry U (.refl ℂ C) Ξ) =
      HilbertTensor.congrIsometry U (.refl ℂ D) (HilbertTensor.congrIsometry (.refl ℂ A) V Ξ) :=
  LinearIsometryEquiv.ext_iff.mp (HilbertTensor.isometryEquiv_ext fun _ _ ↦ by simp :
    (HilbertTensor.congrIsometry U (.refl ℂ C)).trans (HilbertTensor.congrIsometry (.refl ℂ B) V)
      = (HilbertTensor.congrIsometry (.refl ℂ A) V).trans
        (HilbertTensor.congrIsometry U (.refl ℂ D))) Ξ

private lemma congrIsometry_refl_comp (U : A ≃ₗᵢ[ℂ] B) (V : B ≃ₗᵢ[ℂ] C)
    (Ξ : HilbertTensor ℂ (SymFock ℂ) A) :
    HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) V
        (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) U Ξ) =
      HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) (U.trans V) Ξ := by
  simpa using LinearIsometryEquiv.ext_iff.mp
    (HilbertTensor.congrIsometry_trans (.refl ℂ (SymFock ℂ)) (.refl ℂ (SymFock ℂ)) U V) Ξ

private def swapL2 : WithLp 2 (A × WithLp 2 (B × C)) ≃ₗᵢ[ℂ] WithLp 2 (B × WithLp 2 (A × C)) where
  toFun x := WithLp.toLp 2 (x.snd.fst, WithLp.toLp 2 (x.fst, x.snd.snd))
  invFun y := WithLp.toLp 2 (y.snd.fst, WithLp.toLp 2 (y.fst, y.snd.snd))
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl <| WithLp.ofLp_injective 2 rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl <| WithLp.ofLp_injective 2 rfl
  left_inv _ := WithLp.ofLp_injective 2 <| Prod.ext rfl <| WithLp.ofLp_injective 2 rfl
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext rfl <| WithLp.ofLp_injective 2 rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [WithLp.prod_norm_sq_eq_of_L2]; dsimp; ring

private def tensorSwapFirstTwo :
    HilbertTensor ℂ A (HilbertTensor ℂ B C) ≃ₗᵢ[ℂ] HilbertTensor ℂ B (HilbertTensor ℂ A C) :=
  ((HilbertTensor.assocIsometry ℂ A B C).symm.trans (HilbertTensor.congrIsometry
    (HilbertTensor.commIsometry ℂ A B) (.refl ℂ C))).trans (HilbertTensor.assocIsometry ℂ B A C)

private lemma tensorSwapFirstTwo_tmul (a : A) (b : B) (c : C) :
    tensorSwapFirstTwo (HilbertTensor.tmul ℂ a (HilbertTensor.tmul ℂ b c)) =
      HilbertTensor.tmul ℂ b (HilbertTensor.tmul ℂ a c) := by simp [tensorSwapFirstTwo]
end ProdHelpers

private lemma symFockCongr_prodCongrL2_refl_comm_directSum {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] (V : H₁ ≃ₗᵢ[ℂ] H₂) (r : ℝ) (Ξ : SymFock (WithLp 2 (ℂ × H₁))) :
    symFockCongr (prodCongrL2 (.refl ℂ ℂ) V) (directSumOneModeSqueezer r Ξ) =
      directSumOneModeSqueezer r (symFockCongr (prodCongrL2 (.refl ℂ ℂ) V) Ξ) := by
  have hpr := LinearIsometryEquiv.ext_iff.mp
    (symFockDirectSumTensorEquiv_prodCongrL2 (.refl ℂ ℂ) V)
  simp only [LinearIsometryEquiv.trans_apply, symFockCongr_refl] at hpr
  exact symFockDirectSumTensorEquiv.injective <| by rw [hpr,
    symFockDirectSumTensorEquiv_directSumOneModeSqueezer, congrIsometry_left_right_comm, ← hpr,
    ← symFockDirectSumTensorEquiv_directSumOneModeSqueezer]

private lemma symFockCongr_conj_of_trans_eq {E₁ E₂ E₃ E₄ : Type u} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [NormedAddCommGroup E₄]
    [InnerProductSpace ℂ E₄] (A : E₁ ≃ₗᵢ[ℂ] E₂) (B : E₂ ≃ₗᵢ[ℂ] E₄) (C : E₁ ≃ₗᵢ[ℂ] E₃)
    (D : E₃ ≃ₗᵢ[ℂ] E₄) (h : A.trans B = C.trans D) (T₂ : SymFock E₂ ≃ₗᵢ[ℂ] SymFock E₂)
    (T₄ : SymFock E₄ ≃ₗᵢ[ℂ] SymFock E₄) (hB : ∀ Ξ, symFockCongr B (T₂ Ξ) = T₄ (symFockCongr B Ξ)) :
    ((symFockCongr A).trans T₂).trans (symFockCongr A).symm = ((symFockCongr C).trans
      (((symFockCongr D).trans T₄).trans (symFockCongr D).symm)).trans (symFockCongr C).symm := by
  have hAB (Ξ) : symFockCongr B (symFockCongr A Ξ) = symFockCongr D (symFockCongr C Ξ) :=
    LinearIsometryEquiv.ext_iff.mp (by rw [symFockCongr_trans, symFockCongr_trans, h] :
      (symFockCongr A).trans (symFockCongr B) = (symFockCongr C).trans (symFockCongr D)) Ξ
  refine LinearIsometryEquiv.ext fun Ψ ↦ (symFockCongr A).injective <| (symFockCongr B).injective ?_
  simp only [LinearIsometryEquiv.trans_apply, (symFockCongr A).apply_symm_apply]
  rw [hB, hAB, hAB, (symFockCongr C).apply_symm_apply, (symFockCongr D).apply_symm_apply]

section OrthCongr
variable {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

private def orthCongr (U : E₁ ≃ₗᵢ[ℂ] E₂) (v : E₁) : OrthSub v ≃ₗᵢ[ℂ] OrthSub (U v) where
  toFun y := ⟨U y.1, by rw [mem_orth_singleton_iff, U.inner_map_map,
    (mem_orth_singleton_iff v y.1).mp y.2]⟩
  invFun z := ⟨U.symm z.1, by rw [mem_orth_singleton_iff, ← U.inner_map_map, U.apply_symm_apply,
    (mem_orth_singleton_iff (U v) z.1).mp z.2]⟩
  map_add' _ _ := Subtype.ext (map_add U _ _)
  map_smul' _ _ := Subtype.ext (map_smul U _ _)
  left_inv _ := Subtype.ext (U.symm_apply_apply _)
  right_inv _ := Subtype.ext (U.apply_symm_apply _)
  norm_map' _ := U.norm_map _

private lemma unitSqueezer_symFockCongr (U : E₁ ≃ₗᵢ[ℂ] E₂) (v : E₁) (hv : ‖v‖ = 1) (r : ℝ) :
    (symFockCongr U).symm.trans ((unitSqueezer v hv r).trans (symFockCongr U)) =
      unitSqueezer (U v) (by rw [U.norm_map, hv]) r :=
  have hconj := symFockCongr_conj_of_trans_eq (unitSplit v hv) (prodCongrL2 (.refl ℂ ℂ)
    (orthCongr U v)) U (unitSplit (U v) (by rw [U.norm_map, hv])) (LinearIsometryEquiv.ext
      fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext (U.inner_map_map v x).symm (Subtype.ext <| by
        change U (x - ⟪v, x⟫_ℂ • v) = U x - ⟪U v, U x⟫_ℂ • U v
        rw [map_sub, map_smul, U.inner_map_map]))
    (directSumOneModeSqueezer r) (directSumOneModeSqueezer r)
    (symFockCongr_prodCongrL2_refl_comm_directSum (orthCongr U v) r)
  LinearIsometryEquiv.ext fun Ψ ↦ by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      show unitSqueezer v hv r = _ from hconj]
    simp only [LinearIsometryEquiv.trans_apply, (symFockCongr U).apply_symm_apply]; rfl
end OrthCongr

private lemma tensorSwapFirstTwo_symm_tmul {A B C : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] (a : A) (b : B) (c : C) :
    tensorSwapFirstTwo.symm (HilbertTensor.tmul ℂ b (HilbertTensor.tmul ℂ a c)) =
      HilbertTensor.tmul ℂ a (HilbertTensor.tmul ℂ b c) :=
  tensorSwapFirstTwo.injective <| by
    rw [tensorSwapFirstTwo.apply_symm_apply, tensorSwapFirstTwo_tmul]

private lemma tensorSwapFirstTwo_congrIsometry {A B C : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup B]
    [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (U : B ≃ₗᵢ[ℂ] B) (T : HilbertTensor ℂ A (HilbertTensor ℂ B C)) :
    tensorSwapFirstTwo (HilbertTensor.congrIsometry U (.refl ℂ (HilbertTensor ℂ A C))
        (tensorSwapFirstTwo.symm T)) =
      HilbertTensor.congrIsometry (.refl ℂ A) (HilbertTensor.congrIsometry U (.refl ℂ C)) T := by
  have heq : (tensorSwapFirstTwo.symm.trans
        (HilbertTensor.congrIsometry U (.refl ℂ (HilbertTensor ℂ A C)))).trans
        tensorSwapFirstTwo =
      HilbertTensor.congrIsometry (.refl ℂ A) (HilbertTensor.congrIsometry U (.refl ℂ C)) :=
    HilbertTensor.isometryEquiv_ext_threefold fun a b c ↦ by
      calc ((tensorSwapFirstTwo.symm.trans
            (HilbertTensor.congrIsometry U (.refl ℂ (HilbertTensor ℂ A C)))).trans
            tensorSwapFirstTwo) (HilbertTensor.tmul ℂ a (HilbertTensor.tmul ℂ b c))
          = tensorSwapFirstTwo (HilbertTensor.congrIsometry U (.refl ℂ (HilbertTensor ℂ A C))
              (tensorSwapFirstTwo.symm
                (HilbertTensor.tmul ℂ a (HilbertTensor.tmul ℂ b c)))) := rfl
        _ = tensorSwapFirstTwo (HilbertTensor.congrIsometry U (.refl ℂ (HilbertTensor ℂ A C))
              (HilbertTensor.tmul ℂ b (HilbertTensor.tmul ℂ a c))) :=
            congrArg (fun z ↦ tensorSwapFirstTwo
              (HilbertTensor.congrIsometry U (.refl ℂ (HilbertTensor ℂ A C)) z))
              (tensorSwapFirstTwo_symm_tmul b a c)
        _ = tensorSwapFirstTwo (HilbertTensor.tmul ℂ (U b) (HilbertTensor.tmul ℂ a c)) :=
            congrArg tensorSwapFirstTwo
              ((HilbertTensor.congrIsometry_tmul U (.refl ℂ (HilbertTensor ℂ A C)) b
                (HilbertTensor.tmul ℂ a c)).trans (by simp))
        _ = HilbertTensor.tmul ℂ a (HilbertTensor.tmul ℂ (U b) c) :=
            tensorSwapFirstTwo_tmul (U b) a c
        _ = (HilbertTensor.congrIsometry (.refl ℂ A) (HilbertTensor.congrIsometry U (.refl ℂ C)))
              (HilbertTensor.tmul ℂ a (HilbertTensor.tmul ℂ b c)) := by
            rw [HilbertTensor.congrIsometry_tmul, HilbertTensor.congrIsometry_tmul]; rfl
  exact DFunLike.congr_fun (congrArg
    (fun (e : HilbertTensor ℂ A (HilbertTensor ℂ B C) ≃ₗᵢ[ℂ] _) ↦
      e.toContinuousLinearEquiv.toContinuousLinearMap) heq) T

private def threeFoldSymFockEquiv (A B C : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C]
    [InnerProductSpace ℂ C] :
    SymFock (WithLp 2 (A × WithLp 2 (B × C))) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (SymFock A) (HilbertTensor ℂ (SymFock B) (SymFock C)) :=
  symFockDirectSumTensorEquiv.trans
    (HilbertTensor.congrIsometry (.refl ℂ (SymFock A)) symFockDirectSumTensorEquiv)

private lemma threeFoldSymFockEquiv_expVec {A B C : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] (x : WithLp 2 (A × WithLp 2 (B × C))) :
    threeFoldSymFockEquiv A B C (expVec x) =
      HilbertTensor.tmul ℂ (expVec x.fst)
        (HilbertTensor.tmul ℂ (expVec x.snd.fst) (expVec x.snd.snd)) := by
  rw [threeFoldSymFockEquiv, LinearIsometryEquiv.trans_apply,
    symFockDirectSumTensorEquiv_expVec_pair, HilbertTensor.congrIsometry_tmul,
    LinearIsometryEquiv.coe_refl, id_eq, symFockDirectSumTensorEquiv_expVec_pair]

private lemma threeFoldSymFockEquiv_swapL2 {H'' : Type u} [NormedAddCommGroup H'']
    [InnerProductSpace ℂ H''] (Ξ : SymFock (WithLp 2 (ℂ × WithLp 2 (ℂ × H'')))) :
    threeFoldSymFockEquiv ℂ ℂ H'' (symFockCongr swapL2 Ξ) =
      tensorSwapFirstTwo (threeFoldSymFockEquiv ℂ ℂ H'' Ξ) :=
  DFunLike.congr_fun (hom_ext_expVec fun x ↦ by
    change threeFoldSymFockEquiv ℂ ℂ H'' (symFockCongr swapL2 (expVec x)) =
      tensorSwapFirstTwo (threeFoldSymFockEquiv ℂ ℂ H'' (expVec x))
    rw [symFockCongr_expVec, threeFoldSymFockEquiv_expVec, threeFoldSymFockEquiv_expVec,
      tensorSwapFirstTwo_tmul]; rfl :
    ((symFockCongr swapL2).trans
        (threeFoldSymFockEquiv ℂ ℂ H'')).toContinuousLinearEquiv.toContinuousLinearMap =
      ((threeFoldSymFockEquiv ℂ ℂ H'').trans
        tensorSwapFirstTwo).toContinuousLinearEquiv.toContinuousLinearMap) Ξ

private lemma threeFoldSymFockEquiv_directSumOneModeSqueezer {H'' : Type u}
    [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] (r : ℝ)
    (Ξ : SymFock (WithLp 2 (ℂ × WithLp 2 (ℂ × H'')))) :
    threeFoldSymFockEquiv ℂ ℂ H'' (directSumOneModeSqueezer r Ξ) =
      HilbertTensor.congrIsometry (oneModeSqueezer r)
        (.refl ℂ (HilbertTensor ℂ (SymFock ℂ) (SymFock H'')))
        (threeFoldSymFockEquiv ℂ ℂ H'' Ξ) := by
  rw [threeFoldSymFockEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    symFockDirectSumTensorEquiv_directSumOneModeSqueezer]
  exact DFunLike.congr_fun (congrArg
    (fun (e : HilbertTensor ℂ (SymFock ℂ) (SymFock (WithLp 2 (ℂ × H''))) ≃ₗᵢ[ℂ] _) ↦
      e.toContinuousLinearEquiv.toContinuousLinearMap)
    (HilbertTensor.isometryEquiv_ext fun x y ↦ by simp :
      (HilbertTensor.congrIsometry (oneModeSqueezer r)
          (.refl ℂ (SymFock (WithLp 2 (ℂ × H''))))).trans
        (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) symFockDirectSumTensorEquiv) =
      (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) symFockDirectSumTensorEquiv).trans
        (HilbertTensor.congrIsometry (oneModeSqueezer r)
          (.refl ℂ (HilbertTensor ℂ (SymFock ℂ) (SymFock H'')))))) _

private lemma symFock_swapL2_directSumOneModeSqueezer {H'' : Type u} [NormedAddCommGroup H'']
    [InnerProductSpace ℂ H''] (r : ℝ) :
    ((symFockCongr (swapL2 (A := ℂ) (B := ℂ) (C := H''))).trans
        (directSumOneModeSqueezer r)).trans
          (symFockCongr (swapL2 (A := ℂ) (B := ℂ) (C := H''))).symm =
      (symFockDirectSumTensorEquiv.trans
        (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) (directSumOneModeSqueezer r))).trans
          symFockDirectSumTensorEquiv.symm := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ (threeFoldSymFockEquiv ℂ ℂ H'').injective ?_
  let S := symFockCongr (swapL2 (A := ℂ) (B := ℂ) (C := H''))
  let D₁ := directSumOneModeSqueezer (H' := WithLp 2 (ℂ × H'')) r
  let D₂ := directSumOneModeSqueezer (H' := H'') r
  let T := symFockDirectSumTensorEquiv (H₁ := ℂ) (H₂ := WithLp 2 (ℂ × H''))
  let S₂ := symFockDirectSumTensorEquiv (H₁ := ℂ) (H₂ := H'')
  let M₂ := HilbertTensor.congrIsometry (oneModeSqueezer r) (.refl ℂ (SymFock H''))
  have hts_eq : tensorSwapFirstTwo (A := SymFock ℂ) (B := SymFock ℂ) (C := SymFock H'') =
      tensorSwapFirstTwo.symm :=
    HilbertTensor.isometryEquiv_ext_threefold fun a b c ↦ by
      rw [tensorSwapFirstTwo_tmul, tensorSwapFirstTwo_symm_tmul]
  have hts_self : tensorSwapFirstTwo (threeFoldSymFockEquiv ℂ ℂ H'' Ψ) =
      tensorSwapFirstTwo.symm (threeFoldSymFockEquiv ℂ ℂ H'' Ψ) :=
    DFunLike.congr_fun (congrArg (fun (e : HilbertTensor ℂ (SymFock ℂ)
        (HilbertTensor ℂ (SymFock ℂ) (SymFock H'')) ≃ₗᵢ[ℂ] _) ↦
        e.toContinuousLinearEquiv.toContinuousLinearMap) hts_eq) _
  have hsymm_swap : S.symm = S :=
    (symFockCongr_symm _).trans (congrArg symFockCongr (LinearIsometryEquiv.ext fun _ ↦ rfl))
  have hLHS : threeFoldSymFockEquiv ℂ ℂ H'' (((S.trans D₁).trans S.symm) Ψ) =
      HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) M₂ (threeFoldSymFockEquiv ℂ ℂ H'' Ψ) := by
    have h0 : ((S.trans D₁).trans S.symm) Ψ = S (D₁ (S Ψ)) :=
      congrArg (fun (e : SymFock _ ≃ₗᵢ[ℂ] SymFock _) ↦ e (D₁ (S Ψ))) hsymm_swap
    have h1 := threeFoldSymFockEquiv_swapL2 (D₁ (S Ψ))
    have h2 := congrArg tensorSwapFirstTwo (threeFoldSymFockEquiv_directSumOneModeSqueezer r (S Ψ))
    have h3 := congrArg (fun z ↦ tensorSwapFirstTwo (HilbertTensor.congrIsometry (oneModeSqueezer r)
      (.refl ℂ (HilbertTensor ℂ (SymFock ℂ) (SymFock H''))) z))
      ((threeFoldSymFockEquiv_swapL2 Ψ).trans hts_self)
    have h4 := tensorSwapFirstTwo_congrIsometry (oneModeSqueezer r)
      (threeFoldSymFockEquiv ℂ ℂ H'' Ψ)
    exact (congrArg (threeFoldSymFockEquiv ℂ ℂ H'') h0).trans (h1.trans (h2.trans (h3.trans h4)))
  have hRHS : threeFoldSymFockEquiv ℂ ℂ H'' (((T.trans (HilbertTensor.congrIsometry
        (.refl ℂ (SymFock ℂ)) D₂)).trans T.symm) Ψ) =
      HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) M₂ (threeFoldSymFockEquiv ℂ ℂ H'' Ψ) := by
    have hds : D₂.trans S₂ = S₂.trans M₂ :=
      LinearIsometryEquiv.ext (symFockDirectSumTensorEquiv_directSumOneModeSqueezer r)
    have h1 : threeFoldSymFockEquiv ℂ ℂ H'' (((T.trans (HilbertTensor.congrIsometry
          (.refl ℂ (SymFock ℂ)) D₂)).trans T.symm) Ψ) =
        HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) S₂
          (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) D₂ (T Ψ)) :=
      congrArg (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) S₂) (T.apply_symm_apply _)
    have h3 := congrArg (fun (e : SymFock (WithLp 2 (ℂ × H'')) ≃ₗᵢ[ℂ]
        HilbertTensor ℂ (SymFock ℂ) (SymFock H'')) ↦
      HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) e (T Ψ)) hds
    exact h1.trans ((congrIsometry_refl_comp D₂ S₂ (T Ψ)).trans
      (h3.trans (congrIsometry_refl_comp S₂ M₂ (T Ψ)).symm))
  exact hLHS.trans hRHS.symm

private def prodOrthSplit {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (v' : H') :
    ↥(Submodule.span ℂ ({WithLp.toLp 2 ((0 : ℂ), v')} : Set (WithLp 2 (ℂ × H'))))ᗮ ≃ₗᵢ[ℂ]
      WithLp 2 (ℂ × ↥(Submodule.span ℂ ({v'} : Set H'))ᗮ) where
  toFun x := WithLp.toLp 2 (x.1.fst, ⟨x.1.snd, by
    rw [mem_orth_singleton_iff]
    have hx := (mem_orth_singleton_iff (WithLp.toLp 2 ((0 : ℂ), v')) x.1).mp x.2
    rwa [WithLp.prod_inner_apply, inner_zero_left, zero_add] at hx⟩)
  invFun y := ⟨WithLp.toLp 2 (y.fst, (y.snd : H')), by
    rw [mem_orth_singleton_iff, WithLp.prod_inner_apply, inner_zero_left, zero_add]
    exact (mem_orth_singleton_iff v' y.snd.1).mp y.snd.2⟩
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (Subtype.ext rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (Subtype.ext rfl)
  left_inv _ := Subtype.ext <| WithLp.ofLp_injective 2 rfl
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext rfl (Subtype.ext rfl)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.1.fst‖ ^ 2 + ‖x.1.snd‖ ^ 2 = ‖x.1‖ ^ 2; rw [WithLp.prod_norm_sq_eq_of_L2]

private lemma norm_toLp_zero_unit {H' : Type u} [NormedAddCommGroup H'] (v' : H') (hv' : ‖v'‖ = 1) :
    ‖WithLp.toLp 2 ((0 : ℂ), v')‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, WithLp.prod_norm_sq_eq_of_L2]; simp [hv']

private lemma symFockDirectSumTensorEquiv_unitSqueezer_inr {H' : Type u}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (v' : H') (hv' : ‖v'‖ = 1) (r : ℝ)
    (Ψ : SymFock (WithLp 2 (ℂ × H'))) :
    symFockDirectSumTensorEquiv
        (unitSqueezer (WithLp.toLp 2 ((0 : ℂ), v')) (norm_toLp_zero_unit v' hv') r Ψ) =
      HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) (unitSqueezer v' hv' r)
        (symFockDirectSumTensorEquiv Ψ) := by
  let S₁₂ := prodCongrL2 (.refl ℂ ℂ) (unitSplit v' hv')
  let w := WithLp.toLp 2 ((0 : ℂ), v')
  have hsplit : (unitSplit w (norm_toLp_zero_unit v' hv')).trans
        (prodCongrL2 (.refl ℂ ℂ) (prodOrthSplit v')) = S₁₂.trans swapL2 :=
    LinearIsometryEquiv.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
      (by change ⟪w, x⟫_ℂ = ⟪v', x.snd⟫_ℂ; rw [WithLp.prod_inner_apply]; simp [w])
      (WithLp.ofLp_injective 2 <| Prod.ext
        (by change (x - ⟪w, x⟫_ℂ • w).fst = x.fst; simp [w])
        (Subtype.ext <| by
          have hi : ⟪w, x⟫_ℂ = ⟪v', x.snd⟫_ℂ := by rw [WithLp.prod_inner_apply]; simp [w]
          change (x - ⟪w, x⟫_ℂ • w).snd = x.snd - ⟪v', x.snd⟫_ℂ • v'; rw [hi]; rfl))
  have hinr := symFockCongr_conj_of_trans_eq (unitSplit w (norm_toLp_zero_unit v' hv'))
    (prodCongrL2 (.refl ℂ ℂ) (prodOrthSplit v')) S₁₂
    (swapL2 (A := ℂ) (B := ℂ) (C := ↥(Submodule.span ℂ ({v'} : Set H'))ᗮ)) hsplit
    (directSumOneModeSqueezer r) (directSumOneModeSqueezer r)
    (symFockCongr_prodCongrL2_refl_comm_directSum (prodOrthSplit v') r)
  rw [symFock_swapL2_directSumOneModeSqueezer r] at hinr
  let U := symFockCongr (unitSplit v' hv'); let U₁₂ := symFockCongr S₁₂
  let T := symFockDirectSumTensorEquiv (H₁ := ℂ) (H₂ := H')
  let T' := symFockDirectSumTensorEquiv
    (H₁ := ℂ) (H₂ := WithLp 2 (ℂ × ↥(Submodule.span ℂ ({v'} : Set H'))ᗮ))
  let D := directSumOneModeSqueezer (H' := ↥(Submodule.span ℂ ({v'} : Set H'))ᗮ) r
  have hS1 (Ξ) : T' (U₁₂ Ξ) = HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) U (T Ξ) := by
    simpa [U₁₂, U, symFockCongr_refl] using
      congrArg (fun (e : _ ≃ₗᵢ[ℂ] _) ↦ e Ξ)
        (symFockDirectSumTensorEquiv_prodCongrL2 (.refl ℂ ℂ) (unitSplit v' hv'))
  have h0 : T (unitSqueezer w (norm_toLp_zero_unit v' hv') r Ψ) =
      T (U₁₂.symm (T'.symm (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) D (T' (U₁₂ Ψ))))) :=
    congrArg (fun (e : SymFock (WithLp 2 (ℂ × H')) ≃ₗᵢ[ℂ] _) ↦ T (e Ψ)) hinr
  have h1 := (symFockDirectSumTensorEquiv_prodCongrL2_refl_symm (unitSplit v' hv') _).trans
    (congrArg (fun z ↦ HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) U.symm
      (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) D z)) (hS1 Ψ))
  exact h0.trans (h1.trans ((congrArg (HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) U.symm)
    (congrIsometry_refl_comp U D (T Ψ))).trans (congrIsometry_refl_comp (U.trans D) U.symm (T Ψ))))

section UnitSqueezerOps

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def unitTensorEquiv (v : E) (hv : ‖v‖ = 1) :
    SymFock E ≃ₗᵢ[ℂ] HilbertTensor ℂ (SymFock ℂ) (SymFock (OrthSub v)) :=
  (symFockCongr (unitSplit v hv)).trans symFockDirectSumTensorEquiv

private lemma unitTensorEquiv_expVec_orth (v : E) (hv : ‖v‖ = 1) {u : E} (hu : ⟪v, u⟫_ℂ = 0) :
    unitTensorEquiv v hv (expVec u) = HilbertTensor.tmul ℂ (vacuum : SymFock ℂ)
      (expVec (⟨u, (mem_orth_singleton_iff v u).mpr hu⟩ : OrthSub v)) := by
  simp only [unitTensorEquiv, LinearIsometryEquiv.trans_apply, symFockCongr_expVec,
    unitSplit_apply_orth v hv hu, symFockDirectSumTensorEquiv_expVec, expVec_zero_vec]

private lemma unitSqueezer_tensor_of_orth {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h12 : ⟪v₁, v₂⟫_ℂ = 0) (r₂ : ℝ) (Ψ : SymFock E) :
    let v₂' : OrthSub v₁ := ⟨v₂, (mem_orth_singleton_iff v₁ v₂).mpr h12⟩
    symFockDirectSumTensorEquiv (symFockCongr (unitSplit v₁ hv₁) (unitSqueezer v₂ hv₂ r₂ Ψ)) =
      HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) (unitSqueezer v₂' hv₂ r₂)
        (symFockDirectSumTensorEquiv (symFockCongr (unitSplit v₁ hv₁) Ψ)) := by
  intro v₂'
  have hconj := LinearIsometryEquiv.ext_iff.mp
    (unitSqueezer_symFockCongr (unitSplit v₁ hv₁) v₂ hv₂ r₂) (symFockCongr (unitSplit v₁ hv₁) Ψ)
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] at hconj
  have he {a b : WithLp 2 (ℂ × OrthSub v₁)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a = b) :
      unitSqueezer a ha r₂ = unitSqueezer b hb r₂ := by subst h; rfl
  rw [hconj, he _ _ (unitSplit_apply_orth v₁ hv₁ h12)]
  exact symFockDirectSumTensorEquiv_unitSqueezer_inr v₂' hv₂ r₂ _

private lemma unitSqueezer_comm {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h12 : ⟪v₁, v₂⟫_ℂ = 0) (r₁ r₂ : ℝ) :
    (unitSqueezer v₁ hv₁ r₁).trans (unitSqueezer v₂ hv₂ r₂) =
      (unitSqueezer v₂ hv₂ r₂).trans (unitSqueezer v₁ hv₁ r₁) :=
  LinearIsometryEquiv.ext fun Ψ ↦ (unitTensorEquiv v₁ hv₁).injective <| by
    simp only [unitTensorEquiv, LinearIsometryEquiv.trans_apply]
    rw [unitSqueezer_tensor_of_orth hv₁ hv₂ h12 r₂, symFockDirectSumTensorEquiv_unitSqueezer,
      congrIsometry_left_right_comm, ← unitSqueezer_tensor_of_orth hv₁ hv₂ h12 r₂,
      ← symFockDirectSumTensorEquiv_unitSqueezer]

private lemma unitSqueezer_symm_mem_numberOpSqrt_domain (v : E) (hv : ‖v‖ = 1) (r : ℝ)
    {Ψ : SymFock E} (hΨ : Ψ ∈ (numberOpSqrt (H := E)).domain) :
    (unitSqueezer v hv r).symm Ψ ∈ (numberOpSqrt (H := E)).domain := by
  simp only [unitSqueezer, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, symFockCongr_symm, symFockCongr_mem_numberOpSqrt_domain]
  exact directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain r
    ((symFockCongr_mem_numberOpSqrt_domain _).mpr hΨ)

private abbrev unitDom (v : E) (hv : ‖v‖ = 1) (r : ℝ) (Ψ : SqDom E) : SqDom E :=
  ⟨(unitSqueezer v hv r).symm Ψ.1, unitSqueezer_symm_mem_numberOpSqrt_domain v hv r Ψ.2⟩

private lemma annihilOp_congr_all {v₁ v₂ : E} (hv : v₁ = v₂) {x₁ : SymFock E}
    (hx₁ : x₁ ∈ (annihilOp v₁).domain) (Φ₂ : SqDom E) (hx : x₁ = Φ₂.1) :
    annihilOp v₁ ⟨x₁, hx₁⟩ = annihilOp v₂ Φ₂ := by rcases Φ₂; subst hv hx; rfl

private lemma unitSqueezer_op_conj (v : E) (hv : ‖v‖ = 1) (r : ℝ) (opE : E → SqDom E → SymFock E)
    (opW : WithLp 2 (ℂ × OrthSub v) → SqDom (WithLp 2 (ℂ × OrthSub v)) →
      SymFock (WithLp 2 (ℂ × OrthSub v)))
    (hop : ∀ f (Φ : SqDom E), symFockCongr (unitSplit v hv) (opE f Φ) =
      opW (unitSplit v hv f) ⟨symFockCongr (unitSplit v hv) Φ.1,
        (symFockCongr_mem_numberOpSqrt_domain _).mpr Φ.2⟩)
    {w : E} {w' : WithLp 2 (ℂ × OrthSub v)} (hw : unitSplit v hv w = w') (Ψ : SqDom E)
    (rhs : SymFock E) (hrhs : directSumOneModeSqueezer r (opW w'
      ⟨(directSumOneModeSqueezer r).symm (symFockCongr (unitSplit v hv) Ψ.1),
        directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain r
      ((symFockCongr_mem_numberOpSqrt_domain _).mpr Ψ.2)⟩) = symFockCongr (unitSplit v hv) rhs) :
    unitSqueezer v hv r (opE w (unitDom v hv r Ψ)) = rhs := by
  let U := symFockCongr (unitSplit v hv)
  exact U.injective <| (U.apply_symm_apply _).trans <| (congrArg (directSumOneModeSqueezer r)
    ((hop w _).trans (by subst hw; congr 1; exact Subtype.ext (by
      change U (U.symm _) = _; exact U.apply_symm_apply _)))).trans hrhs

private lemma unitSqueezer_ops_self (v : E) (hv : ‖v‖ = 1) (r : ℝ) (Ψ : SqDom E) :
    unitSqueezer v hv r (annihilOp v (unitDom v hv r Ψ)) =
      ((Real.sqrt (1 + r ^ 2) : ℝ) : ℂ) • annihilOp v Ψ + (r : ℂ) • createOp v Ψ ∧
    unitSqueezer v hv r (createOp v (unitDom v hv r Ψ)) =
      ((Real.sqrt (1 + r ^ 2) : ℝ) : ℂ) • createOp v Ψ + (r : ℂ) • annihilOp v Ψ := by
  let U := symFockCongr (unitSplit v hv)
  let Φ : SqDom _ := ⟨U Ψ.1, (symFockCongr_mem_numberOpSqrt_domain _).mpr Ψ.2⟩
  have hUa : annihilOp (WithLp.toLp 2 ((1 : ℂ), 0)) Φ = U (annihilOp v Ψ) := by
    rw [← unitSplit_apply_self v hv]; exact (symFockCongr_annihilOp _ v Ψ).symm
  have hUc : createOp (WithLp.toLp 2 ((1 : ℂ), 0)) Φ = U (createOp v Ψ) := by
    rw [← unitSplit_apply_self v hv]; exact (symFockCongr_createOp _ v Ψ).symm
  exact ⟨unitSqueezer_op_conj v hv r (annihilOp · ·) (annihilOp · ·) (symFockCongr_annihilOp _)
      (unitSplit_apply_self v hv) Ψ _ ((directSumOneModeSqueezer_annihilOp_inl r Φ).trans
        (by rw [hUa, hUc, map_add, map_smul, map_smul])),
    unitSqueezer_op_conj v hv r (createOp · ·) (createOp · ·) (symFockCongr_createOp _)
      (unitSplit_apply_self v hv) Ψ _ ((directSumOneModeSqueezer_createOp_inl r Φ).trans
        (by rw [hUc, hUa, map_add, map_smul, map_smul]))⟩

private lemma unitSqueezer_ops_orth (v : E) (hv : ‖v‖ = 1) (r : ℝ) {w : E} (hw : ⟪v, w⟫_ℂ = 0)
    (Ψ : SqDom E) : unitSqueezer v hv r (annihilOp w (unitDom v hv r Ψ)) = annihilOp w Ψ ∧
      unitSqueezer v hv r (createOp w (unitDom v hv r Ψ)) = createOp w Ψ := by
  let Φ : SqDom _ := ⟨symFockCongr (unitSplit v hv) Ψ.1,
    (symFockCongr_mem_numberOpSqrt_domain _).mpr Ψ.2⟩
  let w' : OrthSub v := ⟨w, (mem_orth_singleton_iff v w).mpr hw⟩
  exact ⟨unitSqueezer_op_conj v hv r (annihilOp · ·) (annihilOp · ·) (symFockCongr_annihilOp _)
      (unitSplit_apply_orth v hv hw) Ψ _ ((directSumOneModeSqueezer_annihilOp_inr r w' Φ).trans
        (by rw [← unitSplit_apply_orth v hv hw]; dsimp only [Φ, w']
            exact (symFockCongr_annihilOp _ w Ψ).symm)),
    unitSqueezer_op_conj v hv r (createOp · ·) (createOp · ·) (symFockCongr_createOp _)
      (unitSplit_apply_orth v hv hw) Ψ _ ((directSumOneModeSqueezer_createOp_inr r w' Φ).trans
        (by rw [← unitSplit_apply_orth v hv hw]; dsimp only [Φ, w']
            exact (symFockCongr_createOp _ w Ψ).symm))⟩

end UnitSqueezerOps

/-! ### 1. Single-Mode Squeezer `modeSqueezer` -/

section ModeSqueezer

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

/-- Single-mode bosonic squeezing unitary on `SymFock H` along basis mode `b i` with parameter
`r : ℝ`, obtained by conjugating `directSumOneModeSqueezer r` along the orthogonal splitting
`H ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ↥(Submodule.span ℂ {b i})ᗮ)`. -/
def modeSqueezer (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ) : SymFock H ≃ₗᵢ[ℂ] SymFock H :=
  unitSqueezer (b i) (b.orthonormal.1 i) r

/-- Defining conjugation characterization of `modeSqueezer`. -/
theorem modeSqueezer_def (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ) :
    ∃ U : H ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ↥(Submodule.span ℂ ({b i} : Set H))ᗮ),
      (∀ x : H, (U x).fst = ⟪b i, x⟫_ℂ ∧ ((U x).snd : H) = x - ⟪b i, x⟫_ℂ • b i) ∧
      modeSqueezer b i r =
        ((symFockCongr U).trans (directSumOneModeSqueezer r)).trans (symFockCongr U).symm :=
  ⟨unitSplit (b i) (b.orthonormal.1 i), fun _ ↦ ⟨rfl, rfl⟩, rfl⟩

/-- `modeSqueezer b i 0` is the identity unitary on `SymFock H`. -/
@[simp, grind =] theorem modeSqueezer_zero (b : HilbertBasis ι ℂ H) (i : ι) :
    modeSqueezer b i 0 = .refl ℂ (SymFock H) := by
  rw [modeSqueezer, unitSqueezer, directSumOneModeSqueezer_zero, LinearIsometryEquiv.trans_refl,
    LinearIsometryEquiv.self_trans_symm]

/-- Inverse law `(modeSqueezer b i r).symm = modeSqueezer b i (-r)`. -/
@[simp, grind =] theorem modeSqueezer_symm (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ) :
    (modeSqueezer b i r).symm = modeSqueezer b i (-r) := LinearIsometryEquiv.ext fun _ ↦ by
  simp [modeSqueezer, unitSqueezer, directSumOneModeSqueezer_symm]

/-- `modeSqueezer b i r` preserves `numberOpPowDomain k` for every `k : ℕ`. -/
theorem modeSqueezer_mem_numberOpPowDomain (k : ℕ) (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ)
    {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    modeSqueezer b i r Ψ ∈ numberOpPowDomain k := by
  simp only [modeSqueezer, unitSqueezer, LinearIsometryEquiv.trans_apply, symFockCongr_symm,
    symFockCongr_mem_numberOpPowDomain]
  exact directSumOneModeSqueezer_mem_numberOpPowDomain k r
    ((symFockCongr_mem_numberOpPowDomain k _).mpr hΨ)

/-- `modeSqueezer b i r` preserves `(numberOpSqrt (H := H)).domain`. -/
theorem modeSqueezer_mem_numberOpSqrt_domain (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ)
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    modeSqueezer b i r Ψ ∈ (numberOpSqrt (H := H)).domain :=
  (numberOpPowDomain_one_eq_numberOpSqrt (H := H)) ▸ modeSqueezer_mem_numberOpPowDomain 1 b i r
    ((numberOpPowDomain_one_eq_numberOpSqrt (H := H)) ▸ hΨ)

/-- `(modeSqueezer b i r).symm` preserves `(numberOpSqrt (H := H)).domain`. -/
theorem modeSqueezer_symm_mem_numberOpSqrt_domain (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ)
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    (modeSqueezer b i r).symm Ψ ∈ (numberOpSqrt (H := H)).domain :=
  (modeSqueezer_symm b i r).symm ▸ modeSqueezer_mem_numberOpSqrt_domain b i (-r) hΨ

/-- Single-mode squeezers along distinct basis modes commute. -/
theorem modeSqueezer_comm (b : HilbertBasis ι ℂ H) {i j : ι} (hij : i ≠ j) (r₁ r₂ : ℝ) :
    (modeSqueezer b i r₁).trans (modeSqueezer b j r₂) =
      (modeSqueezer b j r₂).trans (modeSqueezer b i r₁) :=
  unitSqueezer_comm (b.orthonormal.1 i) (b.orthonormal.1 j) (b.orthonormal.2 hij) r₁ r₂

/-- **Bogoliubov conjugation of active-mode annihilation** under `modeSqueezer b i r`. -/
theorem modeSqueezer_annihilOp_basis_self (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    modeSqueezer b i r (annihilOp (b i) ⟨(modeSqueezer b i r).symm Ψ.1,
        modeSqueezer_symm_mem_numberOpSqrt_domain b i r Ψ.2⟩) =
      ((Real.sqrt (1 + r ^ 2) : ℝ) : ℂ) • annihilOp (b i) Ψ + (r : ℂ) • createOp (b i) Ψ :=
  (unitSqueezer_ops_self (b i) (b.orthonormal.1 i) r Ψ).1

/-- **Bogoliubov conjugation of active-mode creation** under `modeSqueezer b i r`. -/
theorem modeSqueezer_createOp_basis_self (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    modeSqueezer b i r (createOp (b i) ⟨(modeSqueezer b i r).symm Ψ.1,
        modeSqueezer_symm_mem_numberOpSqrt_domain b i r Ψ.2⟩) =
      ((Real.sqrt (1 + r ^ 2) : ℝ) : ℂ) • createOp (b i) Ψ + (r : ℂ) • annihilOp (b i) Ψ :=
  (unitSqueezer_ops_self (b i) (b.orthonormal.1 i) r Ψ).2

/-- **Invariance of orthogonal annihilation operators** under `modeSqueezer b i r`. -/
theorem modeSqueezer_annihilOp_of_orth (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ) {w : H}
    (hw : ⟪b i, w⟫_ℂ = 0) (Ψ : (numberOpSqrt (H := H)).domain) :
    modeSqueezer b i r (annihilOp w ⟨(modeSqueezer b i r).symm Ψ.1,
        modeSqueezer_symm_mem_numberOpSqrt_domain b i r Ψ.2⟩) = annihilOp w Ψ :=
  (unitSqueezer_ops_orth (b i) (b.orthonormal.1 i) r hw Ψ).1

/-- **Invariance of orthogonal creation operators** under `modeSqueezer b i r`. -/
theorem modeSqueezer_createOp_of_orth (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ) {w : H}
    (hw : ⟪b i, w⟫_ℂ = 0) (Ψ : (numberOpSqrt (H := H)).domain) :
    modeSqueezer b i r (createOp w ⟨(modeSqueezer b i r).symm Ψ.1,
        modeSqueezer_symm_mem_numberOpSqrt_domain b i r Ψ.2⟩) = createOp w Ψ :=
  (unitSqueezer_ops_orth (b i) (b.orthonormal.1 i) r hw Ψ).2

/-- Invariance of annihilation on any basis mode `j ≠ i` under `modeSqueezer b i r`. -/
theorem modeSqueezer_annihilOp_basis_of_ne (b : HilbertBasis ι ℂ H) {i j : ι} (hij : j ≠ i)
    (r : ℝ) (Ψ : (numberOpSqrt (H := H)).domain) :
    modeSqueezer b i r (annihilOp (b j) ⟨(modeSqueezer b i r).symm Ψ.1,
        modeSqueezer_symm_mem_numberOpSqrt_domain b i r Ψ.2⟩) = annihilOp (b j) Ψ :=
  modeSqueezer_annihilOp_of_orth b i r (b.orthonormal.2 hij.symm) Ψ

/-- Invariance of creation on any basis mode `j ≠ i` under `modeSqueezer b i r`. -/
theorem modeSqueezer_createOp_basis_of_ne (b : HilbertBasis ι ℂ H) {i j : ι} (hij : j ≠ i)
    (r : ℝ) (Ψ : (numberOpSqrt (H := H)).domain) :
    modeSqueezer b i r (createOp (b j) ⟨(modeSqueezer b i r).symm Ψ.1,
        modeSqueezer_symm_mem_numberOpSqrt_domain b i r Ψ.2⟩) = createOp (b j) Ψ :=
  modeSqueezer_createOp_of_orth b i r (b.orthonormal.2 hij.symm) Ψ

/-- Exact coherent-vector overlap under `modeSqueezer b i r` when `⟪b i, u⟫_ℂ = 0`. -/
theorem inner_expVec_modeSqueezer_expVec_of_orth (b : HilbertBasis ι ℂ H) (i : ι) (r : ℝ)
    {u : H} (hu : ⟪b i, u⟫_ℂ = 0) :
    ⟪expVec u, modeSqueezer b i r (expVec u)⟫_ℂ =
      (((1 + r ^ 2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((‖expVec u‖ ^ 2 : ℝ) : ℂ) := by
  let Φ₁ := unitTensorEquiv (b i) (b.orthonormal.1 i)
  have hΦ₁_u := unitTensorEquiv_expVec_orth (b i) (b.orthonormal.1 i) hu
  have hΦ₁_sq : Φ₁ (modeSqueezer b i r (expVec u)) =
      HilbertTensor.tmul ℂ (oneModeSqueezer r vacuum)
        (expVec (⟨u, (mem_orth_singleton_iff (b i) u).mpr hu⟩ : OrthSub (b i))) :=
    (symFockDirectSumTensorEquiv_unitSqueezer _ _ r (expVec u)).trans
      ((congrArg _ hΦ₁_u).trans (HilbertTensor.congrIsometry_tmul _ _ _ _))
  rw [← Φ₁.inner_map_map, hΦ₁_u, hΦ₁_sq, HilbertTensor.inner_tmul,
    inner_vacuum_oneModeSqueezer_vacuum, ← one_mul ⟪expVec _, expVec _⟫_ℂ,
    ← inner_vacuum_self (H := ℂ), ← HilbertTensor.inner_tmul, ← hΦ₁_u, Φ₁.inner_map_map,
    inner_self_eq_norm_sq_to_K]; push_cast; rfl

end ModeSqueezer

/-! ### 2. Finite-Subset Diagonal Squeezer `diagSqueezerFinset` -/

section DiagSqueezerFinset

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

private structure ModeIso where equiv : SymFock H ≃ₗᵢ[ℂ] SymFock H

private instance instMonoidModeIso : Monoid (ModeIso (H := H)) where
  one := ⟨.refl ℂ _⟩; mul a b := ⟨b.equiv.trans a.equiv⟩
  one_mul _ := congrArg ModeIso.mk (LinearIsometryEquiv.ext fun _ ↦ rfl)
  mul_one _ := congrArg ModeIso.mk (LinearIsometryEquiv.ext fun _ ↦ rfl)
  mul_assoc _ _ _ := congrArg ModeIso.mk (LinearIsometryEquiv.ext fun _ ↦ rfl)

/-- Finite-subset diagonal bosonic squeezing unitary on `SymFock H` formed by composing the
commuting single-mode squeezers `modeSqueezer b i (s i)` over `i ∈ S`. -/
def diagSqueezerFinset (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ) :
    SymFock H ≃ₗᵢ[ℂ] SymFock H :=
  (S.noncommProd (fun i ↦ ModeIso.mk (modeSqueezer b i (s i))) fun i _ j _ hij ↦
    congrArg ModeIso.mk (modeSqueezer_comm b hij.symm (s j) (s i))).equiv

/-- `diagSqueezerFinset b ∅ s` is the identity unitary on `SymFock H`. -/
@[simp, grind =] theorem diagSqueezerFinset_empty (b : HilbertBasis ι ℂ H) (s : ι → ℝ) :
    diagSqueezerFinset b ∅ s = .refl ℂ (SymFock H) :=
  congrArg ModeIso.equiv (Finset.noncommProd_empty _ _)

/-- Insertion law for `diagSqueezerFinset` when `i ∉ S`. -/
theorem diagSqueezerFinset_insert [DecidableEq ι] (b : HilbertBasis ι ℂ H) {S : Finset ι}
    {i : ι} (hi : i ∉ S) (s : ι → ℝ) :
    diagSqueezerFinset b (insert i S) s =
      (diagSqueezerFinset b S s).trans (modeSqueezer b i (s i)) :=
  congrArg ModeIso.equiv (Finset.noncommProd_insert_of_notMem S i _ _ hi)

/-- Inverse law `(diagSqueezerFinset b S s).symm = diagSqueezerFinset b S (-s)`. -/
theorem diagSqueezerFinset_symm (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ) :
    (diagSqueezerFinset b S s).symm = diagSqueezerFinset b S (-s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact LinearIsometryEquiv.ext fun _ ↦ by simp only [diagSqueezerFinset_empty]; rfl
  | insert i S hi ih =>
    rw [diagSqueezerFinset_insert b hi s, LinearIsometryEquiv.symm_trans, ih, modeSqueezer_symm,
      diagSqueezerFinset_insert b hi (-s)]
    exact (congrArg ModeIso.equiv <| S.noncommProd_commute _ (fun _ _ _ _ h ↦
      congrArg ModeIso.mk (modeSqueezer_comm b h.symm _ _)) _ fun _ hj ↦
      congrArg ModeIso.mk (modeSqueezer_comm b (by rintro rfl; exact hi hj) _ (-s i))).symm

/-- Disjoint union law for `diagSqueezerFinset`. -/
theorem diagSqueezerFinset_union [DecidableEq ι] (b : HilbertBasis ι ℂ H) {S T : Finset ι}
    (hST : Disjoint S T) (s : ι → ℝ) :
    diagSqueezerFinset b (S ∪ T) s =
      (diagSqueezerFinset b T s).trans (diagSqueezerFinset b S s) :=
  congrArg ModeIso.equiv (Finset.noncommProd_union_of_disjoint hST _ _)

/-- `diagSqueezerFinset b S s` preserves `numberOpPowDomain k` for every `k : ℕ`. -/
theorem diagSqueezerFinset_mem_numberOpPowDomain (k : ℕ) (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    diagSqueezerFinset b S s Ψ ∈ numberOpPowDomain k := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hΨ
  | insert i S hi ih =>
    rw [diagSqueezerFinset_insert b hi s, LinearIsometryEquiv.trans_apply]
    exact modeSqueezer_mem_numberOpPowDomain k b i (s i) ih

/-- `diagSqueezerFinset b S s` preserves `(numberOpSqrt (H := H)).domain`. -/
theorem diagSqueezerFinset_mem_numberOpSqrt_domain (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s Ψ ∈ (numberOpSqrt (H := H)).domain :=
  (numberOpPowDomain_one_eq_numberOpSqrt (H := H)) ▸ diagSqueezerFinset_mem_numberOpPowDomain 1 b
    S s ((numberOpPowDomain_one_eq_numberOpSqrt (H := H)) ▸ hΨ)

/-- `(diagSqueezerFinset b S s).symm` preserves `(numberOpSqrt (H := H)).domain`. -/
theorem diagSqueezerFinset_symm_mem_numberOpSqrt_domain (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    (diagSqueezerFinset b S s).symm Ψ ∈ (numberOpSqrt (H := H)).domain :=
  (diagSqueezerFinset_symm b S s).symm ▸ diagSqueezerFinset_mem_numberOpSqrt_domain b S (-s) hΨ

private abbrev diagDom (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ) (Ψ : SqDom H) :
    SqDom H :=
  ⟨(diagSqueezerFinset b S s).symm Ψ.1, diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩

private lemma diagSqueezerFinset_trans_op (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    {S₁ S₂ : Finset ι} {U₂ : SymFock H ≃ₗᵢ[ℂ] SymFock H}
    (hS : diagSqueezerFinset b S₁ s = (diagSqueezerFinset b S₂ s).trans U₂)
    (hU₂ : ∀ {x}, x ∈ (numberOpSqrt (H := H)).domain →
      U₂.symm x ∈ (numberOpSqrt (H := H)).domain) (op : SqDom H → SymFock H)
    (h₂ : ∀ Φ : SqDom H, diagSqueezerFinset b S₂ s (op (diagDom b S₂ s Φ)) = op Φ) (Ψ : SqDom H) :
    diagSqueezerFinset b S₁ s (op (diagDom b S₁ s Ψ)) = U₂ (op ⟨U₂.symm Ψ.1, hU₂ Ψ.2⟩) := by
  have harg : diagDom b S₁ s Ψ = diagDom b S₂ s ⟨U₂.symm Ψ.1, hU₂ Ψ.2⟩ :=
    Subtype.ext <| by dsimp only; rw [hS, LinearIsometryEquiv.symm_trans]; rfl
  rw [harg, hS, LinearIsometryEquiv.trans_apply]; exact congrArg U₂ (h₂ ⟨U₂.symm Ψ.1, hU₂ Ψ.2⟩)

private lemma diagSqueezerFinset_op_of_orth (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    (op : SqDom H → SymFock H) (hop : ∀ i ∈ S, ∀ Ψ : SqDom H, modeSqueezer b i (s i)
      (op ⟨(modeSqueezer b i (s i)).symm Ψ.1,
        modeSqueezer_symm_mem_numberOpSqrt_domain b i (s i) Ψ.2⟩) = op Ψ) (Ψ : SqDom H) :
    diagSqueezerFinset b S s (op (diagDom b S s Ψ)) = op Ψ := by
  classical
  induction S using Finset.induction_on generalizing Ψ with
  | empty => simp only [diagSqueezerFinset_empty, LinearIsometryEquiv.coe_refl, id_eq]; rfl
  | @insert j T hj ih =>
    exact (diagSqueezerFinset_trans_op b s (diagSqueezerFinset_insert b hj s)
      (modeSqueezer_symm_mem_numberOpSqrt_domain b j (s j)) op
      (ih fun k hk ↦ hop k (Finset.mem_insert_of_mem hk)) Ψ).trans
      (hop j (Finset.mem_insert_self j T) Ψ)

/-- Invariance of orthogonal annihilation operators under `diagSqueezerFinset b S s`. -/
theorem diagSqueezerFinset_annihilOp_of_orth (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    {w : H} (hw : ∀ i ∈ S, ⟪b i, w⟫_ℂ = 0) (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (annihilOp w ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) = annihilOp w Ψ :=
  diagSqueezerFinset_op_of_orth b S s (annihilOp w ·)
    (fun i hi ↦ modeSqueezer_annihilOp_of_orth b i (s i) (hw i hi)) Ψ

/-- Invariance of orthogonal creation operators under `diagSqueezerFinset b S s`. -/
theorem diagSqueezerFinset_createOp_of_orth (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    {w : H} (hw : ∀ i ∈ S, ⟪b i, w⟫_ℂ = 0) (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (createOp w ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) = createOp w Ψ :=
  diagSqueezerFinset_op_of_orth b S s (createOp w ·)
    (fun i hi ↦ modeSqueezer_createOp_of_orth b i (s i) (hw i hi)) Ψ

/-- Invariance of annihilation on basis modes `i ∉ S` under `diagSqueezerFinset b S s`. -/
theorem diagSqueezerFinset_annihilOp_of_notMem (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) {i : ι} (hi : i ∉ S) (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (annihilOp (b i) ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) = annihilOp (b i) Ψ :=
  diagSqueezerFinset_annihilOp_of_orth b S s
    (fun _ hj ↦ b.orthonormal.2 (by rintro rfl; exact hi hj)) Ψ

/-- Invariance of creation on basis modes `i ∉ S` under `diagSqueezerFinset b S s`. -/
theorem diagSqueezerFinset_createOp_of_notMem (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    {i : ι} (hi : i ∉ S) (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (createOp (b i) ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) = createOp (b i) Ψ :=
  diagSqueezerFinset_createOp_of_orth b S s
    (fun _ hj ↦ b.orthonormal.2 (by rintro rfl; exact hi hj)) Ψ

/-- **Bogoliubov conjugation of active-mode annihilation** (`i ∈ S`) under
`diagSqueezerFinset b S s`. -/
theorem diagSqueezerFinset_annihilOp_of_mem (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    {i : ι} (hi : i ∈ S) (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (annihilOp (b i) ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) =
      ((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) • annihilOp (b i) Ψ +
        (s i : ℂ) • createOp (b i) Ψ := by
  classical
  exact (diagSqueezerFinset_trans_op b s (by rw [← diagSqueezerFinset_insert b
    (Finset.notMem_erase i S) s, Finset.insert_erase hi])
    (modeSqueezer_symm_mem_numberOpSqrt_domain b i (s i)) (annihilOp (b i) ·)
    (diagSqueezerFinset_annihilOp_of_notMem b (S.erase i) s (Finset.notMem_erase i S))
    Ψ).trans (modeSqueezer_annihilOp_basis_self b i (s i) Ψ)

/-- **Bogoliubov conjugation of active-mode creation** (`i ∈ S`) under
`diagSqueezerFinset b S s`. -/
theorem diagSqueezerFinset_createOp_of_mem (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    {i : ι} (hi : i ∈ S) (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (createOp (b i) ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) =
      ((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) • createOp (b i) Ψ +
        (s i : ℂ) • annihilOp (b i) Ψ := by
  classical
  exact (diagSqueezerFinset_trans_op b s (by rw [← diagSqueezerFinset_insert b
    (Finset.notMem_erase i S) s, Finset.insert_erase hi])
    (modeSqueezer_symm_mem_numberOpSqrt_domain b i (s i)) (createOp (b i) ·)
    (diagSqueezerFinset_createOp_of_notMem b (S.erase i) s (Finset.notMem_erase i S))
    Ψ).trans (modeSqueezer_createOp_basis_self b i (s i) Ψ)

/-- Finite-rank Bogoliubov cosine operator
`1 + ∑ i ∈ S, (√(1 + s i ^ 2) - 1) • |b i⟩⟨b i|` on `H`. -/
def coshFinsetOp (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ) : H →L[ℂ] H :=
  1 + ∑ i ∈ S, ((Real.sqrt (1 + s i ^ 2) - 1 : ℝ) : ℂ) • rankOne ℂ (b i) (b i)

/-- Unfolding lemma for `coshFinsetOp`. -/
theorem coshFinsetOp_def (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ) :
    coshFinsetOp b S s =
      1 + ∑ i ∈ S, ((Real.sqrt (1 + s i ^ 2) - 1 : ℝ) : ℂ) • rankOne ℂ (b i) (b i) := by rfl

private lemma sum_rankOne_basis_apply [DecidableEq ι] (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (c : ι → ℂ) (i : ι) :
    (∑ j ∈ S, (c j • rankOne ℂ (b j) (b j)) (b i)) = if i ∈ S then c i • b i else 0 := by
  rw [Finset.sum_congr rfl fun j _ ↦ show (c j • rankOne ℂ (b j) (b j)) (b i) =
      if j = i then c i • b i else 0 by split_ifs with h <;> [ (subst h; simp [rankOne_apply,
        b.orthonormal.1]); simp [rankOne_apply, b.orthonormal.2 h] ], Finset.sum_ite_eq']

/-- Action of `coshFinsetOp b S s` on basis vectors `b i`. -/
theorem coshFinsetOp_basis [DecidableEq ι] (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    (i : ι) :
    coshFinsetOp b S s (b i) =
      if i ∈ S then ((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) • b i else b i := by
  rw [coshFinsetOp_def, add_apply, one_apply_eq_self, sum_apply, sum_rankOne_basis_apply b S _ i]
  split_ifs <;> [ (nth_rw 1 [← one_smul ℂ (b i)]; rw [← add_smul]; congr 1; push_cast; ring);
    simp ]

private lemma rankOne_self_adjoint [CompleteSpace H] (u : H) :
    (rankOne ℂ u u).adjoint = rankOne ℂ u u :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun _ _ ↦ by
    simp [rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]).symm

/-- Self-adjointness of `coshFinsetOp b S s` on complete `H`. -/
theorem coshFinsetOp_adjoint [CompleteSpace H] (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) : (coshFinsetOp b S s).adjoint = coshFinsetOp b S s := by
  rw [coshFinsetOp_def, map_add, map_sum, ContinuousLinearMap.adjoint_one]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smulₛₗ, Complex.conj_ofReal, rankOne_self_adjoint]

/-- Finite-rank Bogoliubov sine operator `∑ i ∈ S, s i • |b i⟩⟨b i|` on `H`. -/
def sinhFinsetOp (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ) : H →L[ℂ] H :=
  ∑ i ∈ S, (s i : ℂ) • rankOne ℂ (b i) (b i)

/-- Unfolding lemma for `sinhFinsetOp`. -/
theorem sinhFinsetOp_def (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ) :
    sinhFinsetOp b S s = ∑ i ∈ S, (s i : ℂ) • rankOne ℂ (b i) (b i) := by rfl

/-- Action of `sinhFinsetOp b S s` on basis vectors `b i`. -/
theorem sinhFinsetOp_basis [DecidableEq ι] (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    (i : ι) :
    sinhFinsetOp b S s (b i) = if i ∈ S then (s i : ℂ) • b i else 0 := by
  rw [sinhFinsetOp_def, sum_apply, sum_rankOne_basis_apply]

/-- Self-adjointness of `sinhFinsetOp b S s` on complete `H`. -/
theorem sinhFinsetOp_adjoint [CompleteSpace H] (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) : (sinhFinsetOp b S s).adjoint = sinhFinsetOp b S s := by
  rw [sinhFinsetOp_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smulₛₗ, Complex.conj_ofReal, rankOne_self_adjoint]

private lemma annihilOp_add_vec (f₁ f₂ : H) (Ψ : SqDom H) :
    annihilOp (f₁ + f₂) Ψ = annihilOp f₁ Ψ + annihilOp f₂ Ψ :=
  lp.ext <| funext fun n ↦ DFunLike.congr_fun (annihilSector_add_vec n f₁ f₂) (Ψ.1 (n + 1))

private lemma annihilOp_smul_vec (c : ℂ) (f : H) (Ψ : SqDom H) :
    annihilOp (c • f) Ψ = starRingEnd ℂ c • annihilOp f Ψ :=
  lp.ext <| funext fun n ↦ DFunLike.congr_fun (annihilSector_smul_vec n c f) (Ψ.1 (n + 1))

private lemma createOp_add_vec (f₁ f₂ : H) (Ψ : SqDom H) :
    createOp (f₁ + f₂) Ψ = createOp f₁ Ψ + createOp f₂ Ψ := lp.ext <| funext fun n ↦ by
  cases n <;> simp [createOp_apply_zero, createOp_apply_succ, createSector_add_vec]

private lemma createOp_smul_vec (c : ℂ) (f : H) (Ψ : SqDom H) :
    createOp (c • f) Ψ = c • createOp f Ψ := lp.ext <| funext fun n ↦ by
  cases n <;> simp [createOp_apply_zero, createOp_apply_succ, createSector_smul_vec]

private lemma op_sum_smul (op : H → SqDom H → SymFock H) (α : ℂ →+* ℂ)
    (hadd : ∀ f₁ f₂ Ψ, op (f₁ + f₂) Ψ = op f₁ Ψ + op f₂ Ψ)
    (hsmul : ∀ (c : ℂ) f Ψ, op (c • f) Ψ = α c • op f Ψ)
    (T : Finset ι) (c : ι → ℂ) (e : ι → H) (Φ : SqDom H) :
    op (∑ i ∈ T, c i • e i) Φ = ∑ i ∈ T, α (c i) • op (e i) Φ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [show op 0 Φ = 0 by rw [← zero_smul ℂ (0 : H), hsmul, map_zero, zero_smul]]
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, hsmul, ih]

private lemma coshFinsetOp_decomp (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ) (v : H) :
    let w := v - ∑ i ∈ S, ⟪b i, v⟫_ℂ • b i
    (∀ j ∈ S, ⟪b j, w⟫_ℂ = 0) ∧ v = w + ∑ i ∈ S, ⟪b i, v⟫_ℂ • b i ∧ coshFinsetOp b S s v =
      w + ∑ i ∈ S, (((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) * ⟪b i, v⟫_ℂ) • b i := by
  classical
  intro w; refine ⟨fun j hj ↦ ?_, (sub_add_cancel v _).symm, ?_⟩
  · simp only [w, inner_sub_right, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single_of_mem j hj fun _ _ h ↦ by rw [b.orthonormal.2 h.symm, mul_zero],
      inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 j), mul_one, sub_self]
  · rw [coshFinsetOp_def, add_apply, one_apply_eq_self, sum_apply]
    conv_lhs => arg 1; rw [(sub_add_cancel v (∑ i ∈ S, ⟪b i, v⟫_ℂ • b i)).symm]
    rw [add_assoc, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_apply, rankOne_apply, smul_smul, ← add_smul]; congr 1; push_cast; ring

private lemma diagSqueezerFinset_op_eq (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    (op op' : H → SqDom H → SymFock H) (α : ℂ →+* ℂ) (hα : ∀ r : ℝ, α (r : ℂ) = (r : ℂ))
    (hadd : ∀ f₁ f₂ Ψ, op (f₁ + f₂) Ψ = op f₁ Ψ + op f₂ Ψ)
    (hsmul : ∀ (c : ℂ) f Ψ, op (c • f) Ψ = α c • op f Ψ)
    (horth_op : ∀ {w : H}, (∀ i ∈ S, ⟪b i, w⟫_ℂ = 0) → ∀ Ψ : SqDom H,
      diagSqueezerFinset b S s (op w (diagDom b S s Ψ)) = op w Ψ)
    (hmem_op : ∀ {i : ι}, i ∈ S → ∀ Ψ : SqDom H,
      diagSqueezerFinset b S s (op (b i) (diagDom b S s Ψ)) =
        ((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) • op (b i) Ψ + (s i : ℂ) • op' (b i) Ψ)
    (v : H) (Ψ : SqDom H) :
    diagSqueezerFinset b S s (op v (diagDom b S s Ψ)) =
      op (coshFinsetOp b S s v) Ψ + ∑ i ∈ S, ((s i : ℂ) * α ⟪b i, v⟫_ℂ) • op' (b i) Ψ := by
  obtain ⟨hw, hv, hc⟩ := coshFinsetOp_decomp b S s v
  have hL : op v (diagDom b S s Ψ) = op (v - ∑ i ∈ S, ⟪b i, v⟫_ℂ • b i) (diagDom b S s Ψ) +
      ∑ i ∈ S, α ⟪b i, v⟫_ℂ • op (b i) (diagDom b S s Ψ) := by
    conv_lhs => { rw [hv] }; rw [hadd, op_sum_smul op α hadd hsmul]
  have hR : op (coshFinsetOp b S s v) Ψ = op (v - ∑ i ∈ S, ⟪b i, v⟫_ℂ • b i) Ψ +
      ∑ i ∈ S, (((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) * α ⟪b i, v⟫_ℂ) • op (b i) Ψ := by
    conv_lhs => { rw [hc] }; rw [hadd, op_sum_smul op α hadd hsmul]; simp_rw [map_mul, hα]
  rw [hL, hR, map_add, map_sum, horth_op hw Ψ, add_assoc]; congr 1; simp_rw [map_smul]
  rw [Finset.sum_congr rfl fun i hi ↦ congrArg (α ⟪b i, v⟫_ℂ • ·) (hmem_op hi Ψ)]
  simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, mul_comm (α ⟪b _, v⟫_ℂ) _]

/-- **Bogoliubov conjugation of general annihilation operators** `annihilOp v` under
`diagSqueezerFinset b S s`. -/
theorem diagSqueezerFinset_annihilOp_eq (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    (v : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (annihilOp v ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) =
      annihilOp (coshFinsetOp b S s v) Ψ +
        ∑ i ∈ S, ((s i : ℂ) * ⟪v, b i⟫_ℂ) • createOp (b i) Ψ := by
  have h := diagSqueezerFinset_op_eq b S s (annihilOp · ·) (createOp · ·) (starRingEnd ℂ)
    (fun _ ↦ Complex.conj_ofReal _) annihilOp_add_vec annihilOp_smul_vec
    (fun hw Φ ↦ diagSqueezerFinset_annihilOp_of_orth b S s hw Φ)
    (fun hi Φ ↦ diagSqueezerFinset_annihilOp_of_mem b S s hi Φ) v Ψ
  simp only [inner_conj_symm] at h; exact h

/-- **Bogoliubov conjugation of general creation operators** `createOp v` under
`diagSqueezerFinset b S s`. -/
theorem diagSqueezerFinset_createOp_eq (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    (v : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (createOp v ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) =
      createOp (coshFinsetOp b S s v) Ψ +
        ∑ i ∈ S, ((s i : ℂ) * ⟪b i, v⟫_ℂ) • annihilOp (b i) Ψ :=
  diagSqueezerFinset_op_eq b S s (createOp · ·) (annihilOp · ·) (RingHom.id ℂ) (fun _ ↦ rfl)
    createOp_add_vec createOp_smul_vec (fun hw Φ ↦ diagSqueezerFinset_createOp_of_orth b S s hw Φ)
    (fun hi Φ ↦ diagSqueezerFinset_createOp_of_mem b S s hi Φ) v Ψ

private lemma diagSqueezerFinset_op_isConj (b : HilbertBasis ι ℂ H) (S : Finset ι) (s : ι → ℝ)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ i, J (b i) = b i) (op : H → SqDom H → SymFock H)
    (α : ℂ →+* ℂ) (hα : ∀ r : ℝ, α (r : ℂ) = (r : ℂ))
    (hadd : ∀ f₁ f₂ Ψ, op (f₁ + f₂) Ψ = op f₁ Ψ + op f₂ Ψ)
    (hsmul : ∀ (c : ℂ) f Ψ, op (c • f) Ψ = α c • op f Ψ) (v : H) (Ψ : SqDom H) :
    op (J (sinhFinsetOp b S s v)) Ψ = ∑ i ∈ S, ((s i : ℂ) * α ⟪v, b i⟫_ℂ) • op (b i) Ψ := by
  rw [show J (sinhFinsetOp b S s v) = ∑ i ∈ S, ((s i : ℂ) * ⟪v, b i⟫_ℂ) • b i by
      rw [sinhFinsetOp_def, sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_apply, rankOne_apply, smul_smul, map_smulₛₗ, hJ i, map_mul,
          Complex.conj_ofReal, inner_conj_symm],
    op_sum_smul op α hadd hsmul]; simp_rw [map_mul, hα]

/-- Bogoliubov conjugation of `annihilOp v` expressed via `coshFinsetOp` and
`J ∘ sinhFinsetOp` when `J` fixes the basis `b`. -/
theorem diagSqueezerFinset_annihilOp_of_isConjugation (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ i, J (b i) = b i) (v : H)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (annihilOp v ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) =
      annihilOp (coshFinsetOp b S s v) Ψ + createOp (J (sinhFinsetOp b S s v)) Ψ :=
  (diagSqueezerFinset_annihilOp_eq b S s v Ψ).trans <| congrArg (_ + ·) <|
    (diagSqueezerFinset_op_isConj b S s J hJ (createOp · ·) (RingHom.id ℂ) (fun _ ↦ rfl)
      createOp_add_vec createOp_smul_vec v Ψ).symm

/-- Bogoliubov conjugation of `createOp v` expressed via `coshFinsetOp` and
`J ∘ sinhFinsetOp` when `J` fixes the basis `b`. -/
theorem diagSqueezerFinset_createOp_of_isConjugation (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ i, J (b i) = b i) (v : H)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezerFinset b S s (createOp v ⟨(diagSqueezerFinset b S s).symm Ψ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Ψ.2⟩) =
      createOp (coshFinsetOp b S s v) Ψ + annihilOp (J (sinhFinsetOp b S s v)) Ψ :=
  (diagSqueezerFinset_createOp_eq b S s v Ψ).trans <| congrArg (_ + ·) <| by
    simpa only [inner_conj_symm] using (diagSqueezerFinset_op_isConj b S s J hJ (annihilOp · ·)
    (starRingEnd ℂ) (fun _ ↦ Complex.conj_ofReal _) annihilOp_add_vec annihilOp_smul_vec v Ψ).symm

end DiagSqueezerFinset

/-! ### 3. Uniform-in-`S` Moment Bound, Coherent Overlap, and Two-Mode Witness -/

section UniformBounds

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

private def basisTensorMap (b : HilbertBasis ι ℂ H) (n : ℕ) :
    H →ₗ[ℂ] TensorPow H n →ₗ[ℂ] lp (fun _ : ι ↦ TensorPow H n) 2 where
  toFun v := {
    toFun ψ := ⟨fun i ↦ ⟪b i, v⟫_ℂ • ψ, by
      change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hs := (lp.memℓp (b.repr v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] at hs
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, mul_pow] using hs.mul_right _⟩
    map_add' _ _ := lp.ext <| funext fun _ ↦ smul_add ..
    map_smul' _ _ := lp.ext <| funext fun _ ↦ smul_comm .. }
  map_add' _ _ := LinearMap.ext fun _ ↦ lp.ext <| funext fun _ ↦ by
    change ⟪b _, _ + _⟫_ℂ • _ = _; rw [inner_add_right, add_smul]; rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ lp.ext <| funext fun _ ↦ by
    change ⟪b _, _ • _⟫_ℂ • _ = _; rw [inner_smul_right, mul_smul]; rfl

private lemma inner_basisTensorLift (b : HilbertBasis ι ℂ H) (n : ℕ)
    (x y : H ⊗[ℂ] TensorPow H n) :
    ⟪TensorProduct.lift (basisTensorMap b n) x,
      TensorProduct.lift (basisTensorMap b n) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
  | tmul v₁ ψ₁ => induction y using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
    | tmul v₂ ψ₂ =>
      rw [lp.inner_eq_tsum, TensorProduct.inner_tmul, tsum_congr fun i ↦ by
        change ⟪⟪b i, v₁⟫_ℂ • ψ₁, ⟪b i, v₂⟫_ℂ • ψ₂⟫_ℂ = (⟪v₁, b i⟫_ℂ * ⟪b i, v₂⟫_ℂ) * ⟪ψ₁, ψ₂⟫_ℂ
        rw [inner_smul_left, inner_smul_right, inner_conj_symm]; ring,
        tsum_mul_right, b.tsum_inner_mul_inner]

private lemma tsum_ennreal_norm_sq_annihilSector_basis (b : HilbertBasis ι ℂ H) (n : ℕ)
    (ψ : SymSector H (n + 1)) :
    ∑' i : ι, ENNReal.ofReal (‖annihilSector n (b i) ψ‖ ^ 2) =
      ENNReal.ofReal (((n : ℝ) + 1) * ‖ψ‖ ^ 2) := by
  let cb : TensorPow H (n + 1) →L[ℂ] lp (fun _ : ι ↦ TensorPow H n) 2 := TensorPow.liftSucc n
    ((TensorProduct.lift (basisTensorMap b n)).isometryOfInner
      (inner_basisTensorLift b n)).toContinuousLinearMap
  let x := cb (ψ : TensorPow H (n + 1))
  have hcb : ‖x‖ = ‖(ψ : TensorPow H (n + 1))‖ :=
    (TensorPow.denseRange_succIncl (H := H) n).induction_on (p := fun y ↦ ‖cb y‖ = ‖y‖) _
      (isClosed_eq cb.continuous.norm continuous_norm) fun u ↦ by
      simp only [cb, TensorPow.liftSucc_succIncl, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.norm_map]
  have hcoord (i : ι) : x i = TensorPow.contractFirst n (b i) (ψ : TensorPow H (n + 1)) :=
    (TensorPow.denseRange_succIncl (H := H) n).induction_on (p := fun z ↦
      (lp.evalCLM (E := fun _ : ι ↦ TensorPow H n) ℂ 2 i) (cb z) =
        TensorPow.contractFirst n (b i) z) _ (isClosed_eq (by fun_prop) (by fun_prop))
      fun u ↦ by induction u using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | tmul v φ => change cb (TensorPow.succIncl n (v ⊗ₜ[ℂ] φ)) i = _; simp only [cb,
          TensorPow.liftSucc_succIncl, TensorPow.contractFirst_tmul]; rfl
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  have hs := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2 hs
  have hnorm (i : ι) : ‖annihilSector n (b i) ψ‖ ^ 2 = ((n : ℝ) + 1) * ‖x i‖ ^ 2 := by
    change ‖((annihilSector n (b i) ψ : SymSector H n) : TensorPow H n)‖ ^ 2 = _
    rw [annihilSector_def, hcoord, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  rw [← show ∑' i : ι, ‖annihilSector n (b i) ψ‖ ^ 2 = ((n : ℝ) + 1) * ‖ψ‖ ^ 2 from by
      rw [tsum_congr hnorm, tsum_mul_left, ← h2, hcb]; rfl, ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ sq_nonneg _) ((hs.mul_left _).congr fun i ↦ (hnorm i).symm)]

private lemma summable_add_one_pow_of_mem (k : ℕ) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain k) : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2) := by
  have h0 : Summable fun n : ℕ ↦ ‖Ψ n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp Ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((((mem_numberOpPowDomain_iff k Ψ).mp hΨ).add h0).mul_left ((2 : ℝ) ^ k))
  have hb : ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (le_add_of_nonneg_left (by positivity))
    · exact ((pow_le_pow_left₀ (by positivity) (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])
        k).trans_eq (mul_pow 2 (n : ℝ) k)).trans (by gcongr; linarith)
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Ψ n‖)).trans_eq (by ring)

private lemma summable_shift_moment (k : ℕ) {Ξ : SymFock H} (hΞ : Ξ ∈ numberOpPowDomain (k + 1)) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * (((m : ℝ) + 1) * ‖Ξ (m + 1)‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
    rw [← mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) (by push_cast; linarith) _) (sq_nonneg _))
    ((summable_nat_add_iff 1).mpr (summable_add_one_pow_of_mem (k + 1) hΞ))

private lemma annihilOp_diagSqueezerFinset_of_mem (b : HilbertBasis ι ℂ H) (S : Finset ι)
    (s : ι → ℝ) {i : ι} (hi : i ∈ S) (Ψ : SqDom H) :
    annihilOp (b i) ⟨diagSqueezerFinset b S s Ψ.1,
        diagSqueezerFinset_mem_numberOpSqrt_domain b S s Ψ.2⟩ = diagSqueezerFinset b S s
          (((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) • annihilOp (b i) Ψ -
            (s i : ℂ) • createOp (b i) Ψ) := by
  have h := congrArg (diagSqueezerFinset b S s) (diagSqueezerFinset_annihilOp_of_mem b S (-s) hi Ψ)
  simp only [← diagSqueezerFinset_symm, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.symm_symm, Pi.neg_apply, neg_sq, ofReal_neg, neg_smul, ← sub_eq_add_neg]
    at h; exact (annihilOp_congr_all rfl _ _ rfl).trans h

private lemma tsum_ennreal_add_one_pow_annihilOp_basis (k : ℕ) (b : HilbertBasis ι ℂ H)
    {Φ : SymFock H} (hΦ1 : Φ ∈ (numberOpSqrt (H := H)).domain) :
    ∑' i : ι, ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ k * ‖annihilOp (b i) ⟨Φ, hΦ1⟩ m‖ ^ 2) =
      ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ k * (((m : ℝ) + 1) * ‖Φ (m + 1)‖ ^ 2)) := by
  rw [tsum_comm]; refine tsum_congr fun m ↦ ?_
  rw [show (fun i : ι ↦ ENNReal.ofReal (((m : ℝ) + 1) ^ k * ‖annihilOp (b i) ⟨Φ, hΦ1⟩ m‖ ^ 2)) =
      fun i ↦ ENNReal.ofReal (((m : ℝ) + 1) ^ k) * ENNReal.ofReal
        (‖annihilSector m (b i) (Φ (m + 1))‖ ^ 2) from funext fun _ ↦ ENNReal.ofReal_mul
      (by positivity), ENNReal.tsum_mul_left, tsum_ennreal_norm_sq_annihilSector_basis,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma annihilOp_basis_moment_step_le [DecidableEq ι] (k : ℕ) (b : HilbertBasis ι ℂ H)
    (S : Finset ι) (s : ι → ℝ) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∑ i ∈ S, s i ^ 2 ≤ M)
    {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain (k + 1))
    (ih : ∀ {Ξ : SymFock H}, Ξ ∈ numberOpPowDomain k →
      ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖diagSqueezerFinset b S s Ξ n‖ ^ 2 ≤
        (2 : ℝ) ^ (k ^ 2 + 2 * k) * (1 + M) ^ k * ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖Ξ n‖ ^ 2)
    (i : ι) :
    let hΨ1 := numberOpPowDomain_le_numberOpSqrt (Nat.le_add_left 1 k) hΨ
    let hΦ1 := numberOpPowDomain_le_numberOpSqrt (Nat.le_add_left 1 k)
      (diagSqueezerFinset_mem_numberOpPowDomain (k + 1) b S s hΨ)
    ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖annihilOp (b i) ⟨diagSqueezerFinset b S s Ψ, hΦ1⟩ m‖ ^ 2 ≤
      (2 : ℝ) ^ (k ^ 2 + 2 * k + 1) * (1 + M) ^ (k + 1) *
          (∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖annihilOp (b i) ⟨Ψ, hΨ1⟩ m‖ ^ 2) +
        if i ∈ S then (2 : ℝ) ^ (k ^ 2 + 3 * k + 1) * (1 + M) ^ k *
            (∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2) * s i ^ 2 else 0 := by
  intro hΨ1 hΦ1; have han := annihilOp_mem_numberOpPowDomain k (b i) hΨ; by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]; rw [annihilOp_diagSqueezerFinset_of_mem b S s hi ⟨Ψ, hΨ1⟩]
    set X := annihilOp (b i) ⟨Ψ, hΨ1⟩; set Y := createOp (b i) ⟨Ψ, hΨ1⟩
    set c := Real.sqrt (1 + s i ^ 2); have hcr := createOp_mem_numberOpPowDomain k (b i) hΨ
    have hlin := (numberOpPowDomain k).sub_mem ((numberOpPowDomain k).smul_mem (c : ℂ) han)
      ((numberOpPowDomain k).smul_mem (s i : ℂ) hcr)
    have hX := summable_add_one_pow_of_mem k han; have hY := summable_add_one_pow_of_mem k hcr
    have hpt (m : ℕ) : ((m : ℝ) + 1) ^ k * ‖((c : ℂ) • X - (s i : ℂ) • Y) m‖ ^ 2 ≤
        2 * (1 + M) * (((m : ℝ) + 1) ^ k * ‖X m‖ ^ 2) +
          2 * s i ^ 2 * (((m : ℝ) + 1) ^ k * ‖Y m‖ ^ 2) := by
      have hn : ‖((c : ℂ) • X - (s i : ℂ) • Y) m‖ ≤ c * ‖X m‖ + |s i| * ‖Y m‖ := by
        simpa only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ c)]
          using norm_sub_le ((c : ℂ) • X m) ((s i : ℂ) • Y m)
      have hsq : ‖((c : ℂ) • X - (s i : ℂ) • Y) m‖ ^ 2 ≤
          2 * (1 + M) * ‖X m‖ ^ 2 + 2 * s i ^ 2 * ‖Y m‖ ^ 2 := by
        have hc2 : c ^ 2 = 1 + s i ^ 2 := Real.sq_sqrt (by positivity)
        have hsi : s i ^ 2 ≤ M := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (s j)) hi).trans hM
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (c * ‖X m‖ - |s i| * ‖Y m‖),
          sq_abs (s i), sq_nonneg ‖X m‖]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
    have h1 := (Summable.tsum_le_tsum hpt (summable_add_one_pow_of_mem k hlin)
      ((hX.mul_left (2 * (1 + M))).add (hY.mul_left (2 * s i ^ 2)))).trans_eq <| by
      rw [(hX.mul_left _).tsum_add (hY.mul_left _), tsum_mul_left, tsum_mul_left]
    have hcr_le : ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Y m‖ ^ 2 ≤
        (2 : ℝ) ^ k * ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 := by
      rw [hY.tsum_eq_zero_add, show Y 0 = 0 from rfl, norm_zero, zero_pow two_ne_zero, mul_zero,
        zero_add, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hY)
        ((summable_add_one_pow_of_mem (k + 1) hΨ).mul_left _)
      have h1 : (((n + 1 : ℕ) : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) + 1) ^ k :=
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k).trans_eq (mul_pow ..)
      have h2 : ‖Y (n + 1)‖ ^ 2 ≤ ((n : ℝ) + 1) * ‖Ψ n‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) (((createSector n (b i)).le_opNorm (Ψ n)).trans
          (mul_le_mul_of_nonneg_right (norm_createSector_le n (b i)) (norm_nonneg _))) 2
        rwa [b.orthonormal.1 i, mul_one, mul_pow, Real.sq_sqrt (by positivity)] at h
      exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq (by rw [pow_succ]; ring)
    refine (ih hlin).trans <| (mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hcr_le (by positivity)))) (by positivity)).trans_eq ?_
    rw [pow_succ (2 : ℝ) (k ^ 2 + 2 * k), pow_succ (1 + M) k, show k ^ 2 + 3 * k + 1 =
      (k ^ 2 + 2 * k) + (k + 1) by omega, pow_add, show k + 1 = 1 + k by omega, pow_add]; ring
  · simp only [hi, ↓reduceIte, add_zero]
    have heq : annihilOp (b i) ⟨diagSqueezerFinset b S s Ψ, hΦ1⟩ =
        diagSqueezerFinset b S s (annihilOp (b i) ⟨Ψ, hΨ1⟩) :=
      (diagSqueezerFinset_annihilOp_of_notMem b S s hi ⟨_, hΦ1⟩).symm.trans <|
        congrArg (diagSqueezerFinset b S s) <| annihilOp_congr_all rfl _ ⟨Ψ, hΨ1⟩
          ((diagSqueezerFinset b S s).symm_apply_apply Ψ)
    refine (congrArg (fun ξ : SymFock H ↦ ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖ξ m‖ ^ 2)
      heq).trans_le ((ih han).trans <| (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (tsum_nonneg fun _ ↦ by positivity) (by linarith : (1 : ℝ) ≤ 2 * (1 + M)))
      (by positivity)).trans_eq ?_)
    rw [pow_succ (2 : ℝ) (k ^ 2 + 2 * k), pow_succ (1 + M) k]; ring

/-- **Uniform-in-`S` polynomial moment bound**: for all `k : ℕ`, `S : Finset ι`, `s : ι → ℝ` with
`∑ i ∈ S, s i ^ 2 ≤ M` (`0 ≤ M`), and `Ψ ∈ numberOpPowDomain k`,
`∑' n, (n + 1)^k ‖(diagSqueezerFinset b S s Ψ)_n‖² ≤ 2^(k²+2k) (1+M)^k ∑' n, (n+1)^k ‖Ψ_n‖²`,
independently of `S.card`. -/
theorem tsum_add_one_pow_mul_norm_sq_diagSqueezerFinset_le (k : ℕ) (b : HilbertBasis ι ℂ H)
    (S : Finset ι) (s : ι → ℝ) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∑ i ∈ S, s i ^ 2 ≤ M)
    {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖diagSqueezerFinset b S s Ψ n‖ ^ 2 ≤
      (2 : ℝ) ^ (k ^ 2 + 2 * k) * (1 + M) ^ k * ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2 := by
  classical
  induction k generalizing Ψ with
  | zero =>
    have hn (X : SymFock H) : ∑' n : ℕ, ‖X n‖ ^ 2 = ‖X‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) X).symm
    simp only [zero_pow two_ne_zero, mul_zero, add_zero, pow_zero, one_mul, hn,
      LinearIsometryEquiv.norm_map, le_refl]
  | succ k ih =>
    let Φ := diagSqueezerFinset b S s Ψ; let R := ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2
    have hΦ := diagSqueezerFinset_mem_numberOpPowDomain (k + 1) b S s hΨ
    have hΨk := numberOpPowDomain_antitone (Nat.le_succ k) hΨ
    have hsΨ1 := summable_add_one_pow_of_mem (k + 1) hΨ
    have hsΦ0 := summable_add_one_pow_of_mem k (numberOpPowDomain_antitone (Nat.le_succ k) hΦ)
    have hs_diff : Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + 1) ^ k * ‖Φ n‖ ^ 2) :=
      ((summable_add_one_pow_of_mem (k + 1) hΦ).sub hsΦ0).congr fun n ↦ by rw [pow_succ]; ring
    have hsplit : ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Φ n‖ ^ 2 = (∑' n : ℕ, ((n : ℝ) + 1) ^ k *
        ‖Φ n‖ ^ 2) + ∑' m : ℕ, (↑(m + 1) : ℝ) * ((↑(m + 1) : ℝ) + 1) ^ k * ‖Φ (m + 1)‖ ^ 2 := by
      rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (k + 1) * ‖Φ n‖ ^ 2) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ k *
          ‖Φ n‖ ^ 2 + (n : ℝ) * ((n : ℝ) + 1) ^ k * ‖Φ n‖ ^ 2 from funext fun n ↦ by
        rw [pow_succ]; ring, hsΦ0.tsum_add hs_diff, hs_diff.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]; rfl
    have hE0 : ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖Φ n‖ ^ 2 ≤ (2 : ℝ) ^ (k ^ 2 + 2 * k) *
        (1 + M) ^ (k + 1) * R := (ih hΨk).trans <| mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)) (by positivity)) (Summable.tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
      (sq_nonneg _)) (summable_add_one_pow_of_mem k hΨk) hsΨ1) (by positivity) (by positivity)
    have hshift : ∑' m : ℕ, (↑(m + 1) : ℝ) * ((↑(m + 1) : ℝ) + 1) ^ k * ‖Φ (m + 1)‖ ^ 2 ≤
        (2 : ℝ) ^ k * ∑' m : ℕ, ((m : ℝ) + 1) ^ k * (((m : ℝ) + 1) * ‖Φ (m + 1)‖ ^ 2) := by
      rw [← tsum_mul_left]; refine Summable.tsum_le_tsum (fun m ↦ ?_)
        ((summable_nat_add_iff 1).mpr hs_diff) ((summable_shift_moment k hΦ).mul_left _)
      have hp := (pow_le_pow_left₀ (by positivity) (by linarith : ((m : ℝ) + 1 + 1) ≤
        2 * ((m : ℝ) + 1)) k).trans_eq (mul_pow 2 ((m : ℝ) + 1) k)
      push_cast; rw [show (2 : ℝ) ^ k * (((m : ℝ) + 1) ^ k * (((m : ℝ) + 1) * ‖Φ (m + 1)‖ ^ 2)) =
        ((m : ℝ) + 1) * ((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ k) * ‖Φ (m + 1)‖ ^ 2 by ring]; gcongr
    have hTΦ : ∑' m : ℕ, ((m : ℝ) + 1) ^ k * (((m : ℝ) + 1) * ‖Φ (m + 1)‖ ^ 2) ≤ ((2 : ℝ) ^
        (k ^ 2 + 2 * k + 1) + (2 : ℝ) ^ (k ^ 2 + 3 * k + 1)) * (1 + M) ^ (k + 1) * R := by
      let h11 := Nat.le_add_left 1 k
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ by positivity) (summable_shift_moment k hΦ),
        ← tsum_ennreal_add_one_pow_annihilOp_basis k b (numberOpPowDomain_le_numberOpSqrt h11 hΦ)]
      let C := (2 : ℝ) ^ (k ^ 2 + 3 * k + 1) * (1 + M) ^ k * R
      have hof (i : ι) {Ξ} (hΞ : Ξ ∈ numberOpPowDomain (k + 1)) := ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ by positivity)
        (summable_add_one_pow_of_mem k (annihilOp_mem_numberOpPowDomain k (b i) hΞ))
      have hsum_le := (tsum_le_tsum fun i : ι ↦ by
        have hst :=
          ENNReal.ofReal_le_ofReal (annihilOp_basis_moment_step_le k b S s hM_nn hM hΨ ih i)
        rw [ENNReal.ofReal_add (by positivity) (by split_ifs <;> positivity),
          ENNReal.ofReal_mul (by positivity)] at hst
        simpa only [hof i hΦ, hof i hΨ] using hst).trans_eq tsum_add
      rw [ENNReal.tsum_mul_left, tsum_ennreal_add_one_pow_annihilOp_basis k b
          (numberOpPowDomain_le_numberOpSqrt h11 hΨ), ← ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ by positivity) (summable_shift_moment k hΨ),
        show (∑' i : ι, ENNReal.ofReal (if i ∈ S then C * s i ^ 2 else 0)) =
          ENNReal.ofReal (C * ∑ i ∈ S, s i ^ 2) from by
            rw [tsum_eq_sum (s := S) fun _ hi ↦ by simp [hi], ← ENNReal.ofReal_sum_of_nonneg
              fun _ _ ↦ by positivity, Finset.mul_sum]
            exact congrArg ENNReal.ofReal <| Finset.sum_congr rfl fun _ hi ↦ by simp [hi]]
        at hsum_le
      have hΨ_sub : ∑' m : ℕ, ((m : ℝ) + 1) ^ k * (((m : ℝ) + 1) * ‖Ψ (m + 1)‖ ^ 2) ≤ R := by
        dsimp only [R]; rw [hsΨ1.tsum_eq_zero_add]; exact le_add_of_nonneg_of_le (by positivity) <|
          Summable.tsum_le_tsum (fun m ↦ by rw [← mul_assoc, ← pow_succ]; gcongr; linarith)
          (summable_shift_moment k hΨ) ((summable_nat_add_iff 1).mpr hsΨ1)
      have h_tail : ENNReal.ofReal (C * ∑ i ∈ S, s i ^ 2) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 3 * k + 1) * (1 + M) ^ (k + 1) * R) :=
        ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_left (hM.trans
          (le_add_of_nonneg_left zero_le_one)) (by positivity)).trans_eq
          (by dsimp [C]; rw [pow_succ (1 + M) k]; ring)
      refine hsum_le.trans <| (add_le_add (mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal hΨ_sub) (by positivity)) h_tail).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]; congr 1; ring
    have hexp : (2 : ℝ) ^ (k ^ 2 + 2 * k) + (2 : ℝ) ^ k * ((2 : ℝ) ^ (k ^ 2 + 2 * k + 1) +
          (2 : ℝ) ^ (k ^ 2 + 3 * k + 1)) ≤ (2 : ℝ) ^ ((k + 1) ^ 2 + 2 * (k + 1)) := by
      have hp {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) h
      have h4 : (4 : ℝ) * (2 : ℝ) ^ (k ^ 2 + 4 * k + 1) = (2 : ℝ) ^ ((k + 1) ^ 2 + 2 * (k + 1)) :=
        by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]; congr 1; ring
      rw [mul_add, ← pow_add, ← pow_add]; linarith [hp (by omega : k ^ 2 + 2 * k ≤ k ^ 2 + 4 * k +
        1), hp (by omega : k + (k ^ 2 + 2 * k + 1) ≤ k ^ 2 + 4 * k + 1), hp (by omega : k + (k ^ 2 +
        3 * k + 1) ≤ k ^ 2 + 4 * k + 1), (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2 + 4 * k + 1))]
    exact hsplit.trans_le <| ((add_le_add hE0 (hshift.trans (mul_le_mul_of_nonneg_left hTΦ
      (by positivity)))).trans_eq (by ring)).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp (by positivity)) (by positivity)

private lemma exists_tensor_right_diagSqueezerFinset (b : HilbertBasis ι ℂ H) (i : ι)
    (T : Finset ι) (hi : i ∉ T) (s : ι → ℝ) :
    ∃ V : SymFock (OrthSub (b i)) ≃ₗᵢ[ℂ] SymFock (OrthSub (b i)),
      ∀ Ξ : SymFock H, unitTensorEquiv (b i) (b.orthonormal.1 i) (diagSqueezerFinset b T s Ξ) =
        HilbertTensor.congrIsometry (.refl ℂ (SymFock ℂ)) V
          (unitTensorEquiv (b i) (b.orthonormal.1 i) Ξ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨.refl ℂ _, fun Ξ ↦ by simp [diagSqueezerFinset_empty]⟩
  | insert j T' hj ih =>
    obtain ⟨V₁, hV₁⟩ := ih fun h ↦ hi (Finset.mem_insert_of_mem h)
    have hji : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_insert_self j T')
    refine ⟨V₁.trans (unitSqueezer ⟨b j, (mem_orth_singleton_iff _ _).mpr
      (b.orthonormal.2 hji.symm)⟩ (b.orthonormal.1 j) (s j)), fun Ξ ↦ ?_⟩
    rw [diagSqueezerFinset_insert b hj s, LinearIsometryEquiv.trans_apply]
    exact (unitSqueezer_tensor_of_orth (b.orthonormal.1 i) (b.orthonormal.1 j)
      (b.orthonormal.2 hji.symm) (s j) _).trans ((congrArg _ (hV₁ Ξ)).trans
      (congrIsometry_refl_comp V₁ _ _))

/-- **Exact coherent-vector overlap under `diagSqueezerFinset`** when `u` is orthogonal to all
active basis modes `i ∈ T`. -/
theorem inner_expVec_diagSqueezerFinset_expVec_of_disjoint (b : HilbertBasis ι ℂ H)
    (T : Finset ι) (s : ι → ℝ) {u : H} (hu : ∀ i ∈ T, ⟪b i, u⟫_ℂ = 0) :
    ⟪expVec u, diagSqueezerFinset b T s (expVec u)⟫_ℂ =
      ((∏ i ∈ T, (1 + s i ^ 2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((‖expVec u‖ ^ 2 : ℝ) : ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [diagSqueezerFinset_empty, inner_self_eq_norm_sq_to_K]
  | insert i T' hi ih =>
    have hui : ⟪b i, u⟫_ℂ = 0 := hu i (Finset.mem_insert_self i T')
    let Φ₁ := unitTensorEquiv (b i) (b.orthonormal.1 i)
    let u' : OrthSub (b i) := ⟨u, (mem_orth_singleton_iff _ u).mpr hui⟩
    obtain ⟨V, hV⟩ := exists_tensor_right_diagSqueezerFinset b i T' hi s
    have hΦ₁_u := unitTensorEquiv_expVec_orth (b i) (b.orthonormal.1 i) hui
    have hΦ₁_T : Φ₁ (diagSqueezerFinset b T' s (expVec u)) =
        HilbertTensor.tmul ℂ (vacuum : SymFock ℂ) (V (expVec u')) :=
      (hV (expVec u)).trans ((congrArg _ hΦ₁_u).trans (HilbertTensor.congrIsometry_tmul _ _ _ _))
    have hΦ₁_ins : Φ₁ (diagSqueezerFinset b (insert i T') s (expVec u)) =
        HilbertTensor.tmul ℂ (oneModeSqueezer (s i) vacuum) (V (expVec u')) := by
      rw [diagSqueezerFinset_insert b hi s, LinearIsometryEquiv.trans_apply]
      exact (symFockDirectSumTensorEquiv_unitSqueezer (b i) (b.orthonormal.1 i) (s i) _).trans
        ((congrArg _ hΦ₁_T).trans (HilbertTensor.congrIsometry_tmul _ _ _ _))
    rw [← Φ₁.inner_map_map, hΦ₁_u, hΦ₁_ins, HilbertTensor.inner_tmul,
      inner_vacuum_oneModeSqueezer_vacuum, ← one_mul ⟪expVec u', V (expVec u')⟫_ℂ,
      ← inner_vacuum_self (H := ℂ), ← HilbertTensor.inner_tmul, ← hΦ₁_u, ← hΦ₁_T,
      Φ₁.inner_map_map, ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj), Finset.prod_insert hi]
    push_cast; ring

/-- **Uniform-in-`T` coherent-vector approximation bound**: if `⟪b i, u⟫_ℂ = 0` for all `i ∈ T`,
then `‖diagSqueezerFinset b T s (expVec u) - expVec u‖ ^ 2 ≤ (∑ i ∈ T, s i ^ 2) * ‖expVec u‖ ^ 2`.
-/
theorem norm_sq_diagSqueezerFinset_sub_expVec_le (b : HilbertBasis ι ℂ H) (T : Finset ι)
    (s : ι → ℝ) {u : H} (hu : ∀ i ∈ T, ⟪b i, u⟫_ℂ = 0) :
    ‖diagSqueezerFinset b T s (expVec u) - expVec u‖ ^ 2 ≤
      (∑ i ∈ T, s i ^ 2) * ‖expVec u‖ ^ 2 := by
  have h1 (x : ℝ) : (1 + x ^ 2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg x]) (by norm_num)
  have hprod : 2 * (1 - ∏ i ∈ T, (1 + s i ^ 2 : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ∑ i ∈ T, s i ^ 2 := by
    clear u hu; classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T' hi ih =>
      have hp1 : ∏ j ∈ T', (1 + s j ^ 2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun j _ ↦ h1 (s j)
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      nlinarith [(norm_sq_oneModeSqueezer_vacuum_sub_vacuum_eq (s i)) ▸
        norm_sq_oneModeSqueezer_vacuum_sub_vacuum (s i),
        mul_le_of_le_one_left (sub_nonneg.mpr hp1) (h1 (s i))]
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map,
    ← inner_conj_symm (diagSqueezerFinset b T s (expVec u)) (expVec u),
    inner_expVec_diagSqueezerFinset_expVec_of_disjoint b T s hu, RCLike.re_eq_complex_re,
    ← Complex.ofReal_mul, Complex.conj_ofReal, Complex.ofReal_re]
  nlinarith [sq_nonneg ‖expVec u‖]

/-- Concrete two-mode non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`. -/
theorem modeSqueezer_fin2_witness :
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
    let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    (modeSqueezer b 0 1).trans (modeSqueezer b 1 2) =
        (modeSqueezer b 1 2).trans (modeSqueezer b 0 1) ∧
      ⟪(vacuum : SymFock (EuclideanSpace ℂ (Fin 2))),
          diagSqueezerFinset b ({0, 1} : Finset (Fin 2)) s vacuum⟫_ℂ =
        (((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (5 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ∧
      ⟪expVec (b 0), diagSqueezerFinset b ({1} : Finset (Fin 2)) s (expVec (b 0))⟫_ℂ =
        (((5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp 1 : ℝ) : ℂ) ∧
      diagSqueezerFinset b ({0, 1} : Finset (Fin 2)) s vacuum ≠ vacuum ∧
      annihilOp (b 0) ⟨diagSqueezerFinset b ({0, 1} : Finset (Fin 2)) s vacuum,
          diagSqueezerFinset_mem_numberOpSqrt_domain b _ s vacuum_mem_numberOpSqrt_domain⟩ =
        -diagSqueezerFinset b ({0, 1} : Finset (Fin 2)) s
          (createOp (b 0) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩) ∧
      coshFinsetOp b ({0, 1} : Finset (Fin 2)) s (b 0) = ((Real.sqrt 2 : ℝ) : ℂ) • b 0 ∧
      sinhFinsetOp b ({0, 1} : Finset (Fin 2)) s (b 1) = (2 : ℂ) • b 1 := by
  intro b s
  have hvac : ⟪(vacuum : SymFock (EuclideanSpace ℂ (Fin 2))),
      diagSqueezerFinset b ({0, 1} : Finset (Fin 2)) s vacuum⟫_ℂ =
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (5 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
    simpa [show 1 + s 0 ^ 2 = 2 by norm_num [s], show 1 + s 1 ^ 2 = 5 by norm_num [s],
      expVec_zero_vec, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), norm_vacuum] using
      inner_expVec_diagSqueezerFinset_expVec_of_disjoint b ({0, 1} : Finset (Fin 2)) s
        (u := 0) (fun _ _ ↦ inner_zero_right _)
  refine ⟨modeSqueezer_comm b (by decide : (0 : Fin 2) ≠ 1) 1 2, hvac, ?_, ?_, ?_,
    by rw [coshFinsetOp_basis]; simp [s]; norm_num, by rw [sinhFinsetOp_basis]; simp [s]⟩
  · simpa [show 1 + s 1 ^ 2 = 5 by norm_num [s], norm_expVec, b.orthonormal.1 0,
      ← Real.exp_nat_mul, Complex.ofReal_mul] using
      inner_expVec_diagSqueezerFinset_expVec_of_disjoint b ({1} : Finset (Fin 2)) s (u := b 0)
        fun _ hj ↦ (Finset.mem_singleton.mp hj) ▸ b.orthonormal.2 (by decide)
  · intro heq; rw [heq, inner_vacuum_self] at hvac
    have hlt {x : ℝ} (hx : 1 < x) : x ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
    nlinarith [Complex.ofReal_injective hvac.symm, hlt one_lt_two, hlt (by norm_num : (1 : ℝ) < 5),
      Real.rpow_nonneg zero_le_two (-(1 / 4 : ℝ)),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (-(1 / 4 : ℝ))]
  · have ha := (congrArg (annihilOp (b 0)) (Subtype.ext rfl)).trans
      (annihilOp_diagSqueezerFinset_of_mem b ({0, 1} : Finset (Fin 2)) s (by decide)
        ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩)
    simp only [show annihilOp (b 0) (⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ : SqDom _) = 0 from
      (congrArg (annihilOp (b 0)) (Subtype.ext rfl)).trans (annihilOp_vacuum (b 0)),
      smul_zero, zero_sub, map_neg, s, ↓reduceIte, ofReal_one, one_smul] at ha
    exact ha.trans <| congrArg (fun x ↦ -diagSqueezerFinset b _ s (createOp (b 0) x))
      (Subtype.ext rfl)

end UniformBounds

end SymmetricFock

end
