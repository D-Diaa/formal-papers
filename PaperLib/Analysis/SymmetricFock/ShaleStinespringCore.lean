/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.SymmetricFock.SqueezedVacuum

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Shale–Stinespring Core Infrastructure: Functorial Fock Equivalences and Tensor Squeezing

Core Hilbert-tensor and bosonic squeezing infrastructure on `SymmetricFock.SymFock`:

1. **Functorial Fock equivalence (`symFockCongr`)**: lifts `U : H₁ ≃ₗᵢ[ℂ] H₂` across independent
   universes to `SymFock H₁ ≃ₗᵢ[ℂ] SymFock H₂`, preserving `expVec`, `vacuum`, `numberOpPowDomain`,
   annihilation, creation, and Weyl operators.
2. **Direct-sum exponential factorization (`symFockDirectSumTensorEquiv`)**: canonical unitary
   `SymFock (WithLp 2 (H₁ × H₂)) ≃ₗᵢ[ℂ] HilbertTensor ℂ (SymFock H₁) (SymFock H₂)`, sector-sum
   support, single-mode tensor squeezer `directSumOneModeSqueezer`, `numberOpPowDomain` invariance
   and moment bounds, exact Bogoliubov intertwining on `numberOpSqrt.domain`, and a concrete
   two-mode witness on `WithLp 2 (ℂ × ℂ)`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Submodule Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal TensorProduct

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u v w

/-! ### 1. Functorial Fock Equivalence `symFockCongr` -/

section TensorPowCongr

private def tensorPowCongrCLM {H₁ : Type u} {H₂ : Type v} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) : ∀ n : ℕ, TensorPow H₁ n →L[ℂ] TensorPow H₂ n
  | 0 =>
    (TensorPow.zeroEquiv (H := H₂)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (TensorPow.zeroEquiv (H := H₁)).toContinuousLinearEquiv.toContinuousLinearMap
  | m + 1 =>
    TensorPow.liftSucc m ((TensorPow.succIncl m).toContinuousLinearMap ∘L
      TensorProduct.mapL T (tensorPowCongrCLM T m))

private lemma tensorPowCongrCLM_purePow {H₁ : Type u} {H₂ : Type v} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (n : ℕ) (f : H₁) :
    tensorPowCongrCLM T n (TensorPow.purePow n f) = TensorPow.purePow n (T f) := by
  induction n with
  | zero => simp [tensorPowCongrCLM, TensorPow.purePow_zero]
  | succ m ih =>
    rw [TensorPow.purePow_succ, tensorPowCongrCLM, TensorPow.liftSucc_succIncl, comp_apply,
      TensorProduct.mapL_tmul, ih, LinearIsometry.coe_toContinuousLinearMap,
      TensorPow.purePow_succ]

private lemma norm_tensorPowCongrCLM_le {H₁ : Type u} {H₂ : Type v} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (n : ℕ) : ‖tensorPowCongrCLM T n‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero =>
    rw [tensorPowCongrCLM, pow_zero]
    exact (opNorm_comp_le _ _).trans <| (mul_le_mul
      (TensorPow.zeroEquiv (H := H₂)).symm.toLinearIsometry.norm_toContinuousLinearMap_le
      (TensorPow.zeroEquiv (H := H₁)).toLinearIsometry.norm_toContinuousLinearMap_le
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  | succ m ih =>
    refine (TensorPow.norm_liftSucc_le m _).trans <| (opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
      (TensorProduct.norm_mapL_le T (tensorPowCongrCLM T m)) (by positivity) zero_le_one).trans ?_
    rw [one_mul, pow_succ']; exact mul_le_mul_of_nonneg_left ih (norm_nonneg T)

private lemma norm_tensorPowCongrCLM_iso_le {A : Type u} {B : Type v} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B] (n : ℕ)
    (V : A ≃ₗᵢ[ℂ] B) : ‖tensorPowCongrCLM V.toLinearIsometry.toContinuousLinearMap n‖ ≤ 1 :=
  (norm_tensorPowCongrCLM_le _ n).trans <|
    (pow_le_pow_left₀ (norm_nonneg _) V.toLinearIsometry.norm_toContinuousLinearMap_le n).trans_eq
      (one_pow n)

private lemma tensorPowCongrCLM_id {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (n : ℕ) : tensorPowCongrCLM (.id ℂ H₁) n = .id ℂ (TensorPow H₁ n) := by
  induction n with
  | zero => ext x; simp [tensorPowCongrCLM]
  | succ m ih =>
    refine ContinuousLinearMap.ext fun z ↦ (TensorPow.denseRange_succIncl (H := H₁) m).induction_on
      z (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | tmul v ψ => simp [tensorPowCongrCLM, ih]

private lemma tensorPowCongrCLM_comp {H₁ : Type u} {H₂ : Type v} {H₃ : Type w}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    (S : H₂ →L[ℂ] H₃) (T : H₁ →L[ℂ] H₂) (n : ℕ) :
    tensorPowCongrCLM (S ∘L T) n = tensorPowCongrCLM S n ∘L tensorPowCongrCLM T n := by
  induction n with
  | zero => ext x; simp [tensorPowCongrCLM]
  | succ m ih =>
    refine ContinuousLinearMap.ext fun z ↦ (TensorPow.denseRange_succIncl (H := H₁) m).induction_on
      z (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | tmul v ψ =>
      simp only [tensorPowCongrCLM, TensorPow.liftSucc_succIncl, comp_apply,
        TensorProduct.mapL_tmul, LinearIsometry.coe_toContinuousLinearMap, ih]

private lemma tensorPowCongrCLM_equiv_comp {X : Type u} {Y : Type v} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (n : ℕ)
    (V : Y ≃ₗᵢ[ℂ] X) (W : X ≃ₗᵢ[ℂ] Y) (hVW : ∀ x, V (W x) = x) (ψ : TensorPow X n) :
    tensorPowCongrCLM V.toLinearIsometry.toContinuousLinearMap n
      (tensorPowCongrCLM W.toLinearIsometry.toContinuousLinearMap n ψ) = ψ := by
  have hid : V.toLinearIsometry.toContinuousLinearMap ∘L
      W.toLinearIsometry.toContinuousLinearMap = .id ℂ X := by ext x; exact hVW x
  rw [← comp_apply, ← tensorPowCongrCLM_comp, hid, tensorPowCongrCLM_id, id_apply]

end TensorPowCongr

namespace TensorPow

open PaperLib.SymmetricFock.TensorPow

variable {H₁ : Type u} {H₂ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Functorial unitary equivalence `TensorPow H₁ n ≃ₗᵢ[ℂ] TensorPow H₂ n` induced by
`U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
def congr (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) : TensorPow H₁ n ≃ₗᵢ[ℂ] TensorPow H₂ n :=
  let S := tensorPowCongrCLM U.toLinearIsometry.toContinuousLinearMap n
  let T := tensorPowCongrCLM U.symm.toLinearIsometry.toContinuousLinearMap n
  { toFun := S, invFun := T, map_add' := map_add S, map_smul' := map_smul S
    left_inv := tensorPowCongrCLM_equiv_comp n U.symm U U.symm_apply_apply
    right_inv := tensorPowCongrCLM_equiv_comp n U U.symm U.apply_symm_apply
    norm_map' := fun ψ ↦ le_antisymm
      ((S.le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg ψ)
        (norm_tensorPowCongrCLM_iso_le n U)))
      ((congrArg norm (tensorPowCongrCLM_equiv_comp n U.symm U U.symm_apply_apply ψ).symm).trans_le
        ((T.le_opNorm (S ψ)).trans (mul_le_of_le_one_left (norm_nonneg _)
          (norm_tensorPowCongrCLM_iso_le n U.symm)))) }

private lemma congr_symm (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (TensorPow.congr n U).symm = TensorPow.congr n U.symm := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Action of `TensorPow.congr n U` on pure tensor powers `purePow n f`. -/
@[simp, grind =] theorem congr_purePow (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : H₁) :
    TensorPow.congr n U (purePow n f) = purePow n (U f) := by
  have h : TensorPow.congr n U (purePow n f) =
      tensorPowCongrCLM U.toLinearIsometry.toContinuousLinearMap n (purePow n f) := rfl
  rw [h]; exact tensorPowCongrCLM_purePow _ n f

end TensorPow

section SymFockCongr

variable {H₁ : Type u} {H₂ : Type v} {H₃ : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

private lemma tensorPowCongr_mem_symSubmodule (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {x : TensorPow H₁ n} (hx : x ∈ symSubmodule H₁ n) :
    TensorPow.congr n U x ∈ symSubmodule H₂ n := by
  let L := (TensorPow.congr n U).toContinuousLinearEquiv.toContinuousLinearMap
  have hspan : (Submodule.span ℂ (Set.range (TensorPow.purePow (H := H₁) n)) :
      Set (TensorPow H₁ n)) ⊆ L ⁻¹' (symSubmodule H₂ n : Set (TensorPow H₂ n)) := fun y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨f, rfl⟩
      change TensorPow.congr n U (TensorPow.purePow n f) ∈ symSubmodule H₂ n
      rw [TensorPow.congr_purePow]; exact purePow_mem_symSubmodule n (U f)
    · change L 0 ∈ symSubmodule H₂ n; rw [map_zero]; exact (symSubmodule H₂ n).zero_mem
    · intro a b _ _ ha hb
      change L (a + b) ∈ symSubmodule H₂ n; rw [map_add]; exact (symSubmodule H₂ n).add_mem ha hb
    · intro c a _ ha
      change L (c • a) ∈ symSubmodule H₂ n; rw [map_smul]; exact (symSubmodule H₂ n).smul_mem c ha
  change x ∈ (symSubmodule H₁ n : Set (TensorPow H₁ n)) at hx
  rw [symSubmodule_def, Submodule.topologicalClosure_coe] at hx
  exact closure_minimal hspan ((instIsClosedSymSubmodule n).preimage L.continuous) hx

/-- Functorial unitary equivalence on symmetric $n$-particle sectors
`SymSector H₁ n ≃ₗᵢ[ℂ] SymSector H₂ n` induced by `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
def symSectorCongr (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) : SymSector H₁ n ≃ₗᵢ[ℂ] SymSector H₂ n where
  toFun ψ := ⟨TensorPow.congr n U ψ.1, tensorPowCongr_mem_symSubmodule n U ψ.2⟩
  invFun φ := ⟨TensorPow.congr n U.symm φ.1, tensorPowCongr_mem_symSubmodule n U.symm φ.2⟩
  map_add' _ _ := Subtype.ext (map_add (TensorPow.congr n U) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (TensorPow.congr n U) _ _)
  left_inv ψ := Subtype.ext <| by
    simpa [TensorPow.congr_symm] using (TensorPow.congr n U).symm_apply_apply ψ.1
  right_inv φ := Subtype.ext <| by
    simpa [TensorPow.congr_symm] using (TensorPow.congr n U).apply_symm_apply φ.1
  norm_map' ψ := (TensorPow.congr n U).norm_map ψ.1

/-- Action of `symSectorCongr n U` on symmetric pure powers `symPow n f`. -/
@[simp, grind =] theorem symSectorCongr_symPow (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : H₁) :
    symSectorCongr n U (symPow n f) = symPow n (U f) := by
  ext; exact TensorPow.congr_purePow n U f

/-- `symSectorCongr n` maps the identity equivalence to the identity equivalence. -/
@[simp, grind =] theorem symSectorCongr_refl (n : ℕ) :
    symSectorCongr n (.refl ℂ H₁) = .refl ℂ (SymSector H₁ n) := by
  have h : (symSectorCongr n (.refl ℂ H₁)).toContinuousLinearEquiv.toContinuousLinearMap =
      .id ℂ (SymSector H₁ n) := ext_symSector_clm (H := H₁) (n := n) fun f ↦ by simp
  exact LinearIsometryEquiv.ext fun x ↦ by simpa using DFunLike.congr_fun h x

/-- Inverse law `(symSectorCongr n U).symm = symSectorCongr n U.symm`. -/
@[simp, grind =] theorem symSectorCongr_symm (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (symSectorCongr n U).symm = symSectorCongr n U.symm := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Functorial composition law for `symSectorCongr`. -/
theorem symSectorCongr_trans (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) (V : H₂ ≃ₗᵢ[ℂ] H₃) :
    (symSectorCongr n U).trans (symSectorCongr n V) = symSectorCongr n (U.trans V) := by
  have h : ((symSectorCongr n U).trans
        (symSectorCongr n V)).toContinuousLinearEquiv.toContinuousLinearMap =
      (symSectorCongr n (U.trans V)).toContinuousLinearEquiv.toContinuousLinearMap :=
    ext_symSector_clm (H := H₁) (n := n) fun f ↦ by simp
  exact LinearIsometryEquiv.ext fun x ↦ by simpa using DFunLike.congr_fun h x

private lemma symSectorCongr_annihilSector (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : H₁)
    (ψ : SymSector H₁ (n + 1)) :
    symSectorCongr n U (annihilSector n f ψ) =
      annihilSector n (U f) (symSectorCongr (n + 1) U ψ) :=
  DFunLike.congr_fun (ext_symSector_clm (H := H₁) (n := n + 1) fun g ↦ by
    simp [annihilSector_symPow] :
      (symSectorCongr n U).toContinuousLinearEquiv.toContinuousLinearMap ∘L annihilSector n f =
        annihilSector n (U f) ∘L
          (symSectorCongr (n + 1) U).toContinuousLinearEquiv.toContinuousLinearMap) ψ

private lemma symSectorCongr_createSector (n : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : H₁)
    (ψ : SymSector H₁ n) :
    symSectorCongr (n + 1) U (createSector n f ψ) =
      createSector n (U f) (symSectorCongr n U ψ) := by
  refine eq_of_inner_symPow_right fun g ↦ ?_
  have hg : symPow (n + 1) g = symSectorCongr (n + 1) U (symPow (n + 1) (U.symm g)) := by simp
  rw [hg, (symSectorCongr (n + 1) U).inner_map_map, inner_createSector_left,
    ← (symSectorCongr n U).inner_map_map, symSectorCongr_annihilSector, symSectorCongr_symPow,
    U.apply_symm_apply, ← inner_createSector_left]

private lemma memℓp_symSectorCongr (U : H₁ ≃ₗᵢ[ℂ] H₂) (Ψ : SymFock H₁) :
    Memℓp (fun n : ℕ ↦ symSectorCongr n U (Ψ n)) 2 := by
  have h1 := lp.memℓp Ψ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h1 ⊢
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h1

/-- Functorial unitary equivalence
$\Gamma(U) : \mathcal{F}_s(H_1) \simeq_{\ell^2} \mathcal{F}_s(H_2)$
induced by `U : H₁ ≃ₗᵢ[ℂ] H₂` across independent universes. -/
def symFockCongr (U : H₁ ≃ₗᵢ[ℂ] H₂) : SymFock H₁ ≃ₗᵢ[ℂ] SymFock H₂ where
  toFun Ψ := ⟨fun n ↦ symSectorCongr n U (Ψ n), memℓp_symSectorCongr U Ψ⟩
  invFun Φ := ⟨fun n ↦ symSectorCongr n U.symm (Φ n), memℓp_symSectorCongr U.symm Φ⟩
  map_add' _ _ := lp.ext <| funext fun n ↦ map_add (symSectorCongr n U) _ _
  map_smul' _ _ := lp.ext <| funext fun n ↦ map_smul (symSectorCongr n U) _ _
  left_inv Ψ := lp.ext <| funext fun n ↦ (symSectorCongr n U).left_inv (Ψ n)
  right_inv Φ := lp.ext <| funext fun n ↦ (symSectorCongr n U).right_inv (Φ n)
  norm_map' Ψ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    let Φ : SymFock H₂ := ⟨fun n ↦ symSectorCongr n U (Ψ n), memℓp_symSectorCongr U Ψ⟩
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Φ
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Ψ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    change ‖Φ‖ ^ 2 = ‖Ψ‖ ^ 2; rw [h1, h2]; exact tsum_congr fun n ↦ by simp [Φ]

/-- Sectorwise evaluation of `symFockCongr U`. -/
@[simp, grind =] theorem symFockCongr_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (Ψ : SymFock H₁) (n : ℕ) :
    symFockCongr U Ψ n = symSectorCongr n U (Ψ n) := by rfl

/-- `symFockCongr` preserves the identity equivalence. -/
@[simp, grind =] theorem symFockCongr_refl :
    symFockCongr (.refl ℂ H₁) = .refl ℂ (SymFock H₁) :=
  LinearIsometryEquiv.ext fun _ ↦ lp.ext <| funext fun _ ↦ by simp

/-- Inverse law `(symFockCongr U).symm = symFockCongr U.symm`. -/
@[simp, grind =] theorem symFockCongr_symm (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (symFockCongr U).symm = symFockCongr U.symm :=
  LinearIsometryEquiv.ext fun _ ↦ lp.ext <| funext fun _ ↦ rfl

/-- Functorial composition law for `symFockCongr`. -/
theorem symFockCongr_trans (U : H₁ ≃ₗᵢ[ℂ] H₂) (V : H₂ ≃ₗᵢ[ℂ] H₃) :
    (symFockCongr U).trans (symFockCongr V) = symFockCongr (U.trans V) :=
  LinearIsometryEquiv.ext fun _ ↦ lp.ext <| funext fun _ ↦ by simp [← symSectorCongr_trans]

/-- `symFockCongr U` maps coherent vectors to coherent vectors: `Γ(U) ε(f) = ε(U f)`. -/
@[simp, grind =] theorem symFockCongr_expVec (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : H₁) :
    symFockCongr U (expVec f) = expVec (U f) :=
  lp.ext <| funext fun n ↦ by rw [symFockCongr_apply, expVec_apply, expVec_apply, map_smul,
    symSectorCongr_symPow]

/-- `symFockCongr U` preserves the Fock vacuum. -/
@[simp, grind =] theorem symFockCongr_vacuum (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    symFockCongr U vacuum = vacuum := by
  rw [← expVec_zero_vec, ← expVec_zero_vec, symFockCongr_expVec, map_zero]

/-- `symFockCongr U` preserves `numberOpPowDomain k` for every `k : ℕ`. -/
theorem symFockCongr_mem_numberOpPowDomain (k : ℕ) (U : H₁ ≃ₗᵢ[ℂ] H₂) {Ψ : SymFock H₁} :
    symFockCongr U Ψ ∈ numberOpPowDomain k ↔ Ψ ∈ numberOpPowDomain k := by
  simp only [mem_numberOpPowDomain_iff, symFockCongr_apply, LinearIsometryEquiv.norm_map]

/-- `symFockCongr U` preserves `(numberOpSqrt).domain`. -/
theorem symFockCongr_mem_numberOpSqrt_domain (U : H₁ ≃ₗᵢ[ℂ] H₂) {Ψ : SymFock H₁} :
    symFockCongr U Ψ ∈ (numberOpSqrt (H := H₂)).domain ↔ Ψ ∈ (numberOpSqrt (H := H₁)).domain := by
  rw [← numberOpPowDomain_one_eq_numberOpSqrt, ← numberOpPowDomain_one_eq_numberOpSqrt]
  exact symFockCongr_mem_numberOpPowDomain 1 U

/-- `symFockCongr U` intertwines annihilation operators:
`Γ(U) (a(f) Ψ) = a(U f) (Γ(U) Ψ)`. -/
theorem symFockCongr_annihilOp (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : H₁)
    (Ψ : (numberOpSqrt (H := H₁)).domain) :
    symFockCongr U (annihilOp f Ψ) =
      annihilOp (U f) ⟨symFockCongr U Ψ.1, (symFockCongr_mem_numberOpSqrt_domain U).mpr Ψ.2⟩ :=
  lp.ext <| funext fun n ↦ symSectorCongr_annihilSector n U f (Ψ.1 (n + 1))

/-- `symFockCongr U` intertwines creation operators:
`Γ(U) (a^*(f) Ψ) = a^*(U f) (Γ(U) Ψ)`. -/
theorem symFockCongr_createOp (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : H₁)
    (Ψ : (numberOpSqrt (H := H₁)).domain) :
    symFockCongr U (createOp f Ψ) =
      createOp (U f) ⟨symFockCongr U Ψ.1, (symFockCongr_mem_numberOpSqrt_domain U).mpr Ψ.2⟩ :=
  lp.ext <| funext fun n ↦ match n with
    | 0 => map_zero (symSectorCongr 0 U)
    | m + 1 => symSectorCongr_createSector m U f (Ψ.1 m)

/-- `symFockCongr U` intertwines Weyl operators: `Γ(U) (W(f) Ψ) = W(U f) (Γ(U) Ψ)`. -/
theorem symFockCongr_weylOp (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : H₁) (Ψ : SymFock H₁) :
    symFockCongr U (weylOp f Ψ) = weylOp (U f) (symFockCongr U Ψ) :=
  DFunLike.congr_fun (hom_ext_expVec fun g ↦ by simp [weylOp_expVec] :
    (symFockCongr U).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (weylOp f).toContinuousLinearEquiv.toContinuousLinearMap =
      (weylOp (U f)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (symFockCongr U).toContinuousLinearEquiv.toContinuousLinearMap) Ψ

end SymFockCongr

/-! ### 2. Direct-Sum Exponential Factorization and Single-Mode Tensor Squeezers -/

section DirectSumTensor

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma expCombo_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : E →₀ ℂ) : expCombo c = ∑ g ∈ c.support, c g • expVec g := by
  rw [show expCombo c = ((expComboDom c : (numberOpSqrt (H := E)).domain) : SymFock E) from
      rfl, expComboDom_eq_sum, Submodule.coe_sum]
  rfl

private def directSumExpLinear :
    (WithLp 2 (H₁ × H₂) →₀ ℂ) →ₗ[ℂ] HilbertTensor ℂ (SymFock H₁) (SymFock H₂) :=
  Finsupp.linearCombination ℂ fun u : WithLp 2 (H₁ × H₂) ↦
    HilbertTensor.tmul ℂ (expVec u.ofLp.1) (expVec u.ofLp.2)

private lemma directSumExpLinear_eq_sum (c : WithLp 2 (H₁ × H₂) →₀ ℂ) :
    directSumExpLinear c =
      ∑ u ∈ c.support, c u • HilbertTensor.tmul ℂ (expVec u.ofLp.1) (expVec u.ofLp.2) := by
  rw [directSumExpLinear, Finsupp.linearCombination_apply, Finsupp.sum]

private lemma norm_directSumExpLinear_eq (c : WithLp 2 (H₁ × H₂) →₀ ℂ) :
    ‖directSumExpLinear c‖ = ‖expCombo c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
    ← inner_self_eq_ofReal_norm_sq, ← inner_self_eq_ofReal_norm_sq,
    directSumExpLinear_eq_sum, expCombo_eq_sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_; rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right, HilbertTensor.inner_tmul, inner_expVec,
    ← Complex.exp_add, WithLp.prod_inner_apply]

private lemma denseRange_directSumExpLinear :
    DenseRange (directSumExpLinear (H₁ := H₁) (H₂ := H₂)) := by
  let K : Submodule ℂ (HilbertTensor ℂ (SymFock H₁) (SymFock H₂)) :=
    (LinearMap.range (directSumExpLinear (H₁ := H₁) (H₂ := H₂))).topologicalClosure
  have hK_top : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro z hz
    have htmul : ∀ (u₁ : H₁) (u₂ : H₂),
        ⟪z, HilbertTensor.tmul ℂ (expVec u₁) (expVec u₂)⟫_ℂ = 0 := fun u₁ u₂ ↦ by
      have hmem : HilbertTensor.tmul ℂ (expVec u₁) (expVec u₂) ∈ K :=
        Submodule.le_topologicalClosure _
          ⟨Finsupp.single (WithLp.toLp 2 (u₁, u₂)) 1, by simp [directSumExpLinear_eq_sum]⟩
      simpa [inner_conj_symm] using (Submodule.mem_orthogonal' K z).mp hz _ hmem
    refine HilbertTensor.ext_inner_tmul_right fun x₁ x₂ ↦ ?_
    have hleft : ∀ u₂ : H₂, ⟪z, HilbertTensor.tmul ℂ x₁ (expVec u₂)⟫_ℂ = 0 := fun u₂ ↦ by
      simpa using DFunLike.congr_fun
        (hom_ext_expVec fun u₁ ↦ by simpa using htmul u₁ u₂ :
          (innerSL ℂ z).comp (HilbertTensor.tmulLeft ℂ (expVec u₂)) = 0) x₁
    simpa using DFunLike.congr_fun
      (hom_ext_expVec fun u₂ ↦ by simpa using hleft u₂ :
        (innerSL ℂ z).comp (HilbertTensor.tmulRight ℂ x₁) = 0) x₂
  change Dense (Set.range (directSumExpLinear (H₁ := H₁) (H₂ := H₂)))
  rw [show Set.range (directSumExpLinear (H₁ := H₁) (H₂ := H₂)) =
      (LinearMap.range (directSumExpLinear (H₁ := H₁) (H₂ := H₂)) : Set _) from rfl,
    dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  dsimp only [K] at hK_top; exact hK_top ▸ Submodule.top_coe

/-- Canonical unitary exponential factorization
`SymFock (WithLp 2 (H₁ × H₂)) ≃ₗᵢ[ℂ] HilbertTensor ℂ (SymFock H₁) (SymFock H₂)`
sending `expVec (u₁, u₂)` to `expVec u₁ ⊗̂ expVec u₂`, across independent universes. -/
def symFockDirectSumTensorEquiv :
    SymFock (WithLp 2 (H₁ × H₂)) ≃ₗᵢ[ℂ] HilbertTensor ℂ (SymFock H₁) (SymFock H₂) :=
  (LinearEquiv.refl ℂ (WithLp 2 (H₁ × H₂) →₀ ℂ)).extendOfIsometry
    expCombo directSumExpLinear denseRange_expCombo denseRange_directSumExpLinear
    norm_directSumExpLinear_eq

/-- Action of `symFockDirectSumTensorEquiv` on coherent vectors. -/
@[simp, grind =] theorem symFockDirectSumTensorEquiv_expVec (u₁ : H₁) (u₂ : H₂) :
    symFockDirectSumTensorEquiv (expVec (WithLp.toLp 2 (u₁, u₂))) =
      HilbertTensor.tmul ℂ (expVec u₁) (expVec u₂) := by
  have h := LinearEquiv.extendOfIsometry_eq
    (LinearEquiv.refl ℂ (WithLp 2 (H₁ × H₂) →₀ ℂ))
    expCombo directSumExpLinear denseRange_expCombo denseRange_directSumExpLinear
    norm_directSumExpLinear_eq (Finsupp.single (WithLp.toLp 2 (u₁, u₂)) 1)
  have hexp : expCombo (Finsupp.single (WithLp.toLp 2 (u₁, u₂)) (1 : ℂ)) =
      expVec (WithLp.toLp 2 (u₁, u₂)) := by simp [expCombo_eq_sum]
  have hlin : directSumExpLinear (Finsupp.single (WithLp.toLp 2 (u₁, u₂)) (1 : ℂ)) =
      HilbertTensor.tmul ℂ (expVec u₁) (expVec u₂) := by simp [directSumExpLinear_eq_sum]
  change (LinearEquiv.refl ℂ _).extendOfIsometry expCombo directSumExpLinear denseRange_expCombo
    denseRange_directSumExpLinear norm_directSumExpLinear_eq (expVec _) = _
  rw [hexp, LinearEquiv.refl_apply, hlin] at h; exact h

private lemma symFockDirectSumTensorEquiv_expVec_gen (u : WithLp 2 (H₁ × H₂)) :
    symFockDirectSumTensorEquiv (expVec u) =
      HilbertTensor.tmul ℂ (expVec u.ofLp.1) (expVec u.ofLp.2) := by
  rw [show u = WithLp.toLp 2 (u.ofLp.1, u.ofLp.2) from rfl, symFockDirectSumTensorEquiv_expVec]

/-- `symFockDirectSumTensorEquiv` maps the vacuum to `vacuum ⊗̂ vacuum`. -/
@[simp, grind =] theorem symFockDirectSumTensorEquiv_vacuum :
    symFockDirectSumTensorEquiv (vacuum : SymFock (WithLp 2 (H₁ × H₂))) =
      HilbertTensor.tmul ℂ vacuum vacuum := by
  rw [← expVec_zero_vec, show (0 : WithLp 2 (H₁ × H₂)) = WithLp.toLp 2 ((0 : H₁), (0 : H₂)) from
      WithLp.ofLp_injective 2 rfl,
    symFockDirectSumTensorEquiv_expVec, expVec_zero_vec, expVec_zero_vec]

/-- Intertwining of `weylOp (f₁, 0)` under `symFockDirectSumTensorEquiv`. -/
theorem symFockDirectSumTensorEquiv_weylOp_inl (f₁ : H₁) (Ψ : SymFock (WithLp 2 (H₁ × H₂))) :
    symFockDirectSumTensorEquiv (weylOp (WithLp.toLp 2 (f₁, (0 : H₂))) Ψ) =
      HilbertTensor.mapL (weylOp f₁).toContinuousLinearEquiv.toContinuousLinearMap
        (.id ℂ (SymFock H₂)) (symFockDirectSumTensorEquiv Ψ) :=
  DFunLike.congr_fun (hom_ext_expVec fun g ↦ by
    simp only [comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, weylOp_expVec, map_smul,
      symFockDirectSumTensorEquiv_expVec_gen, HilbertTensor.mapL_tmul, id_apply,
      HilbertTensor.smul_tmul']
    rw [show ‖WithLp.toLp 2 (f₁, (0 : H₂))‖ ^ 2 = ‖f₁‖ ^ 2 by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp,
      show ⟪WithLp.toLp 2 (f₁, (0 : H₂)), g⟫_ℂ = ⟪f₁, g.ofLp.1⟫_ℂ by
        rw [WithLp.prod_inner_apply]; simp,
      WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_zero] :
    symFockDirectSumTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (weylOp (WithLp.toLp 2 (f₁, (0 : H₂)))).toContinuousLinearEquiv.toContinuousLinearMap =
      HilbertTensor.mapL (weylOp f₁).toContinuousLinearEquiv.toContinuousLinearMap
        (.id ℂ (SymFock H₂)) ∘L
        symFockDirectSumTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap) Ψ

/-- Intertwining of `weylOp (0, f₂)` under `symFockDirectSumTensorEquiv`. -/
theorem symFockDirectSumTensorEquiv_weylOp_inr (f₂ : H₂) (Ψ : SymFock (WithLp 2 (H₁ × H₂))) :
    symFockDirectSumTensorEquiv (weylOp (WithLp.toLp 2 ((0 : H₁), f₂)) Ψ) =
      HilbertTensor.mapL (.id ℂ (SymFock H₁))
        (weylOp f₂).toContinuousLinearEquiv.toContinuousLinearMap
        (symFockDirectSumTensorEquiv Ψ) :=
  DFunLike.congr_fun (hom_ext_expVec fun g ↦ by
    simp only [comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, weylOp_expVec, map_smul,
      symFockDirectSumTensorEquiv_expVec_gen, HilbertTensor.mapL_tmul, id_apply,
      HilbertTensor.tmul_smul]
    rw [show ‖WithLp.toLp 2 ((0 : H₁), f₂)‖ ^ 2 = ‖f₂‖ ^ 2 by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp,
      show ⟪WithLp.toLp 2 ((0 : H₁), f₂), g⟫_ℂ = ⟪f₂, g.ofLp.2⟫_ℂ by
        rw [WithLp.prod_inner_apply]; simp,
      WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_zero] :
    symFockDirectSumTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (weylOp (WithLp.toLp 2 ((0 : H₁), f₂))).toContinuousLinearEquiv.toContinuousLinearMap =
      HilbertTensor.mapL (.id ℂ (SymFock H₁))
        (weylOp f₂).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        symFockDirectSumTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap) Ψ

/-- Orthogonal projection onto the $n$-particle sector inside `SymFock E`:
`sectorProjIncl n Ψ = sectorIncl n (Ψ n)`. -/
def sectorProjIncl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) :
    SymFock E →L[ℂ] SymFock E :=
  (sectorIncl n).toContinuousLinearMap ∘L lp.evalCLM (E := fun k : ℕ ↦ SymSector E k) ℂ 2 n

/-- Evaluation of `sectorProjIncl n`. -/
@[simp, grind =] theorem sectorProjIncl_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (n : ℕ) (Ψ : SymFock E) :
    sectorProjIncl n Ψ = sectorIncl n (Ψ n) := by rfl

private lemma eq_zero_of_summable_norm_of_hasSum_real_pow {a : ℕ → ℂ}
    (ha_sum : Summable (fun k : ℕ ↦ ‖a k‖))
    (hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0) (m : ℕ) : a m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htsum : ∀ t : ℝ, t ≠ 0 → ∑' j : ℕ, a (j + m) * (t : ℂ) ^ j = 0 := fun t ht ↦ by
      have hsp := (hasSum_nat_add_iff' m).mpr (hsum t)
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
        sub_zero] at hsp
      have hpow_ne : ((t : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht)
      have hmul := (hsp.mul_right (((t : ℂ) ^ m)⁻¹)).congr_fun fun j ↦ by
        rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
      rw [zero_mul] at hmul; exact hmul.tsum_eq
    have htail : Summable (fun j : ℕ ↦ ‖a (j + 1 + m)‖) :=
      ((summable_nat_add_iff (m + 1)).mpr ha_sum).congr fun j ↦
        congrArg (fun k ↦ ‖a k‖) (by omega)
    let C : ℝ := ∑' j : ℕ, ‖a (j + 1 + m)‖
    have hle : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖a m‖ ≤ t * C := fun t ht0 ht1 ↦ by
      have h0 := htsum t ht0.ne'
      have hsj : Summable (fun j : ℕ ↦ a (j + m) * (t : ℂ) ^ j) :=
        Summable.of_norm_bounded ((summable_nat_add_iff m).mpr ha_sum) fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
      rw [hsj.tsum_eq_zero_add] at h0; simp only [Nat.zero_add, pow_zero, mul_one] at h0
      have hbd : ∀ j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ ≤ t * ‖a (j + 1 + m)‖ := fun j ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ',
          mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)) ht0.le
      have hss := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd (htail.mul_left t)
      calc ‖a m‖ = ‖∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := by
            rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
        _ ≤ ∑' j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := norm_tsum_le_tsum_norm hss
        _ ≤ ∑' j : ℕ, t * ‖a (j + 1 + m)‖ := Summable.tsum_le_tsum hbd hss (htail.mul_left t)
        _ = t * C := tsum_mul_left
    have htend : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) * C) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const C
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds htend
      fun k : ℕ ↦ hle (((k : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))

private lemma symFockDirectSumTensorEquiv_symm_tmul_sectorIncl_eq_zero (n₁ n₂ : ℕ)
    (ψ₁ : SymSector H₁ n₁) (ψ₂ : SymSector H₂ n₂) {m : ℕ} (hm : m ≠ n₁ + n₂) :
    symFockDirectSumTensorEquiv.symm
        (HilbertTensor.tmul ℂ (sectorIncl n₁ ψ₁) (sectorIncl n₂ ψ₂)) m = 0 := by
  let Ψ := symFockDirectSumTensorEquiv.symm
    (HilbertTensor.tmul ℂ (sectorIncl n₁ ψ₁) (sectorIncl n₂ ψ₂))
  change Ψ m = 0; refine eq_of_inner_symPow_right fun x ↦ ?_; rw [inner_zero_left]
  let c₁ : ℂ := (((Real.sqrt (n₁.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪symPow n₁ x.ofLp.1, ψ₁⟫_ℂ
  let c₂ : ℂ := (((Real.sqrt (n₂.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪symPow n₂ x.ofLp.2, ψ₂⟫_ℂ
  let a : ℕ → ℂ := fun k ↦ if k = n₁ + n₂ then
    (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪symPow k x, Ψ k⟫_ℂ - c₁ * c₂
    else (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪symPow k x, Ψ k⟫_ℂ
  have hinner_t : ∀ t : ℝ, HasSum (fun k : ℕ ↦
      (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪symPow k x, Ψ k⟫_ℂ * (t : ℂ) ^ k)
      (c₁ * c₂ * (t : ℂ) ^ (n₁ + n₂)) := fun t ↦ by
    have hhs := (lp.summable_inner (𝕜 := ℂ) (expVec ((t : ℂ) • x)) Ψ).hasSum
    have heq : ⟪expVec ((t : ℂ) • x), Ψ⟫_ℂ = c₁ * c₂ * (t : ℂ) ^ (n₁ + n₂) := by
      rw [show Ψ = symFockDirectSumTensorEquiv.symm
          (HilbertTensor.tmul ℂ (sectorIncl n₁ ψ₁) (sectorIncl n₂ ψ₂)) from rfl,
        ← symFockDirectSumTensorEquiv.inner_map_map,
        symFockDirectSumTensorEquiv.apply_symm_apply, symFockDirectSumTensorEquiv_expVec_gen,
        HilbertTensor.inner_tmul, inner_sectorIncl_right, inner_sectorIncl_right,
        WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, expVec_apply, expVec_apply,
        symPow_smul, symPow_smul, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, map_pow, map_pow,
        Complex.conj_ofReal]
      dsimp only [c₁, c₂]; rw [pow_add]; ring
    rw [← lp.inner_eq_tsum, heq] at hhs
    refine hhs.congr_fun fun k ↦ ?_
    rw [expVec_apply, symPow_smul, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
      map_pow, Complex.conj_ofReal]; ring
  have hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0 := fun t ↦ by
    have hsingle : HasSum (fun k : ℕ ↦ if k = n₁ + n₂ then c₁ * c₂ * (t : ℂ) ^ k else 0)
        (c₁ * c₂ * (t : ℂ) ^ (n₁ + n₂)) :=
      (hasSum_ite_eq (n₁ + n₂) (c₁ * c₂ * (t : ℂ) ^ (n₁ + n₂))).congr_fun fun k ↦ by
        split_ifs with hk
        · subst hk; rfl
        · rfl
    have h0 := (hinner_t t).sub hsingle; rw [sub_self] at h0
    refine h0.congr_fun fun k ↦ ?_; dsimp only [a]
    split_ifs with hk
    · subst hk; ring
    · simp only [sub_zero]
  have ha_sum : Summable (fun k : ℕ ↦ ‖a k‖) := by
    have h1 : Summable (fun k : ℕ ↦
        ‖(((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪symPow k x, Ψ k⟫_ℂ‖) :=
      ((lp.summable_inner (𝕜 := ℂ) (expVec x) Ψ).norm).congr fun k ↦ by
        rw [expVec_apply, inner_smul_left, Complex.conj_ofReal]
    refine (h1.add (hasSum_ite_eq (n₁ + n₂) ‖c₁ * c₂‖).summable).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp only [a]; split_ifs with hk
    · exact (norm_sub_le _ _).trans (by simp [hk])
    · exact le_add_of_nonneg_right (by positivity)
  have ham := eq_zero_of_summable_norm_of_hasSum_real_pow ha_sum hsum m
  dsimp only [a] at ham; simp only [hm, ↓reduceIte] at ham
  have hne : (((Real.sqrt (m.factorial : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne'
  rw [← inner_conj_symm, (mul_eq_zero.mp ham).resolve_left hne, map_zero]

/-- **Sector-sum support property**: `symFockDirectSumTensorEquiv.symm` sends
`SymSector n₁ ⊗̂ SymSector n₂` strictly into `SymSector (n₁ + n₂)`. -/
theorem symFockDirectSumTensorEquiv_symm_mapL_sectorProjIncl_eq_zero (n₁ n₂ : ℕ)
    (Ξ : HilbertTensor ℂ (SymFock H₁) (SymFock H₂)) {m : ℕ} (hm : m ≠ n₁ + n₂) :
    symFockDirectSumTensorEquiv.symm
        (HilbertTensor.mapL (sectorProjIncl n₁) (sectorProjIncl n₂) Ξ) m = 0 :=
  DFunLike.congr_fun (HilbertTensor.hom_ext fun Φ₁ Φ₂ ↦ by
    simp only [comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, HilbertTensor.mapL_tmul, sectorProjIncl_apply,
      lp.evalCLM_apply, zero_apply]
    exact symFockDirectSumTensorEquiv_symm_tmul_sectorIncl_eq_zero n₁ n₂ (Φ₁ n₁) (Φ₂ n₂) hm :
    lp.evalCLM (E := fun k ↦ SymSector (WithLp 2 (H₁ × H₂)) k) ℂ 2 m ∘L
      symFockDirectSumTensorEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      HilbertTensor.mapL (sectorProjIncl n₁) (sectorProjIncl n₂) = 0) Ξ

end DirectSumTensor

section DirectSumSqueezer

variable {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Single-mode squeezing unitary on `SymFock (WithLp 2 (ℂ × H'))`,
acting as `oneModeSqueezer s` on the first mode and the identity on `SymFock H'`. -/
def directSumOneModeSqueezer (s : ℝ) :
    SymFock (WithLp 2 (ℂ × H')) ≃ₗᵢ[ℂ] SymFock (WithLp 2 (ℂ × H')) :=
  (symFockDirectSumTensorEquiv.trans
    (HilbertTensor.congrIsometry (oneModeSqueezer s) (.refl ℂ (SymFock H')))).trans
      symFockDirectSumTensorEquiv.symm

/-- Unfolding lemma for `directSumOneModeSqueezer`. -/
theorem directSumOneModeSqueezer_def (s : ℝ) :
    directSumOneModeSqueezer (H' := H') s =
      (symFockDirectSumTensorEquiv.trans
        (HilbertTensor.congrIsometry (oneModeSqueezer s) (.refl ℂ (SymFock H')))).trans
          symFockDirectSumTensorEquiv.symm := by rfl

/-- Intertwining of `directSumOneModeSqueezer s` under `symFockDirectSumTensorEquiv`. -/
@[simp, grind =] theorem symFockDirectSumTensorEquiv_directSumOneModeSqueezer (s : ℝ)
    (Ψ : SymFock (WithLp 2 (ℂ × H'))) :
    symFockDirectSumTensorEquiv (directSumOneModeSqueezer s Ψ) =
      HilbertTensor.congrIsometry (oneModeSqueezer s) (.refl ℂ (SymFock H'))
        (symFockDirectSumTensorEquiv Ψ) := symFockDirectSumTensorEquiv.apply_symm_apply _

/-- `directSumOneModeSqueezer 0` is the identity unitary. -/
@[simp, grind =] theorem directSumOneModeSqueezer_zero :
    directSumOneModeSqueezer (H' := H') 0 = .refl ℂ (SymFock (WithLp 2 (ℂ × H'))) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ symFockDirectSumTensorEquiv.injective ?_
  rw [symFockDirectSumTensorEquiv_directSumOneModeSqueezer, oneModeSqueezer_zero,
    HilbertTensor.congrIsometry_refl_refl]; rfl

/-- Inverse law `(directSumOneModeSqueezer s).symm = directSumOneModeSqueezer (-s)`. -/
@[simp, grind =] theorem directSumOneModeSqueezer_symm (s : ℝ) :
    (directSumOneModeSqueezer (H' := H') s).symm = directSumOneModeSqueezer (-s) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ symFockDirectSumTensorEquiv.injective ?_
  rw [symFockDirectSumTensorEquiv_directSumOneModeSqueezer]
  have hL : (directSumOneModeSqueezer (H' := H') s).symm Ψ =
      symFockDirectSumTensorEquiv.symm ((HilbertTensor.congrIsometry (oneModeSqueezer s)
        (.refl ℂ (SymFock H'))).symm (symFockDirectSumTensorEquiv Ψ)) := rfl
  rw [hL, symFockDirectSumTensorEquiv.apply_symm_apply, HilbertTensor.congrIsometry_symm,
    oneModeSqueezer_symm]; rfl

private def sliceVec (b₂ : ∀ n₂ : ℕ, Σ ι₂ : Type u, HilbertBasis ι₂ ℂ (SymSector H' n₂))
    (Φ : SymFock (WithLp 2 (ℂ × H'))) (n₂ : ℕ) (j : (b₂ n₂).1) : SymFock ℂ :=
  (HilbertTensor.tmulLeft ℂ (sectorIncl n₂ ((b₂ n₂).2 j))).adjoint
    (symFockDirectSumTensorEquiv Φ)

private def sliceNormSq (b₂ : ∀ n₂ : ℕ, Σ ι₂ : Type u, HilbertBasis ι₂ ℂ (SymSector H' n₂))
    (Φ : SymFock (WithLp 2 (ℂ × H'))) (n₂ : ℕ) (j : (b₂ n₂).1) (n₁ : ℕ) : ℝ :=
  ‖sliceVec b₂ Φ n₂ j n₁‖ ^ 2

private lemma sliceNormSq_nonneg
    (b₂ : ∀ n₂ : ℕ, Σ ι₂ : Type u, HilbertBasis ι₂ ℂ (SymSector H' n₂))
    (Φ : SymFock (WithLp 2 (ℂ × H'))) (n₂ : ℕ) (j : (b₂ n₂).1) (n₁ : ℕ) :
    0 ≤ sliceNormSq b₂ Φ n₂ j n₁ := sq_nonneg _

private lemma inner_oneModeBasis_sliceVec
    (b₂ : ∀ n₂ : ℕ, Σ ι₂ : Type u, HilbertBasis ι₂ ℂ (SymSector H' n₂))
    (Φ : SymFock (WithLp 2 (ℂ × H'))) (n₁ n₂ : ℕ) (j : (b₂ n₂).1) :
    ⟪oneModeBasis n₁, sliceVec b₂ Φ n₂ j⟫_ℂ =
      ⟪HilbertTensor.tmul ℂ (oneModeBasis n₁) (sectorIncl n₂ ((b₂ n₂).2 j)),
        symFockDirectSumTensorEquiv Φ⟫_ℂ := by
  rw [sliceVec, ContinuousLinearMap.adjoint_inner_right, HilbertTensor.tmulLeft_apply]

private lemma sliceVec_directSumOneModeSqueezer
    (b₂ : ∀ n₂ : ℕ, Σ ι₂ : Type u, HilbertBasis ι₂ ℂ (SymSector H' n₂))
    (s : ℝ) (Φ : SymFock (WithLp 2 (ℂ × H'))) (n₂ : ℕ) (j : (b₂ n₂).1) :
    sliceVec b₂ (directSumOneModeSqueezer s Φ) n₂ j =
      oneModeSqueezer s (sliceVec b₂ Φ n₂ j) := by
  apply oneModeBasis.repr.injective; refine lp.ext <| funext fun n₁ ↦ ?_
  rw [oneModeBasis.repr_apply_apply, oneModeBasis.repr_apply_apply, inner_oneModeBasis_sliceVec,
    symFockDirectSumTensorEquiv_directSumOneModeSqueezer]
  have hinv : HilbertTensor.tmul ℂ (oneModeBasis n₁) (sectorIncl n₂ ((b₂ n₂).2 j)) =
      HilbertTensor.congrIsometry (oneModeSqueezer s) (.refl ℂ (SymFock H'))
        (HilbertTensor.tmul ℂ ((oneModeSqueezer s).symm (oneModeBasis n₁))
          (sectorIncl n₂ ((b₂ n₂).2 j))) := by
    rw [HilbertTensor.congrIsometry_tmul, (oneModeSqueezer s).apply_symm_apply,
      LinearIsometryEquiv.coe_refl, id_eq]
  nth_rw 1 [hinv]
  rw [(HilbertTensor.congrIsometry (oneModeSqueezer s) (.refl ℂ (SymFock H'))).inner_map_map,
    ← HilbertTensor.tmulLeft_apply, ← ContinuousLinearMap.adjoint_inner_right, ← sliceVec,
    LinearIsometryEquiv.inner_map_eq_flip, (oneModeSqueezer s).symm_symm]

private lemma inner_tmul_sectorProjIncl_sectorIncl {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (n₁ n₂ m : ℕ) (ψ₁ : SymSector E₁ n₁) (ψ₂ : SymSector E₂ n₂)
    (Φ : SymFock (WithLp 2 (E₁ × E₂))) :
    ⟪HilbertTensor.tmul ℂ (sectorIncl n₁ ψ₁) (sectorIncl n₂ ψ₂),
      symFockDirectSumTensorEquiv (sectorIncl m (Φ m))⟫_ℂ =
      if m = n₁ + n₂ then
        ⟪HilbertTensor.tmul ℂ (sectorIncl n₁ ψ₁) (sectorIncl n₂ ψ₂),
          symFockDirectSumTensorEquiv Φ⟫_ℂ
      else 0 := by
  set e := HilbertTensor.tmul ℂ (sectorIncl n₁ ψ₁) (sectorIncl n₂ ψ₂)
  have heP : HilbertTensor.mapL (sectorProjIncl n₁) (sectorProjIncl n₂) e = e := by
    rw [HilbertTensor.mapL_tmul, sectorProjIncl_apply, sectorProjIncl_apply,
      sectorIncl_apply_same, sectorIncl_apply_same]
  have hzero : ∀ r : ℕ, r ≠ n₁ + n₂ → symFockDirectSumTensorEquiv.symm e r = 0 := fun r hr ↦ by
    rw [← heP]; exact symFockDirectSumTensorEquiv_symm_mapL_sectorProjIncl_eq_zero n₁ n₂ e hr
  have hpull : ⟪e, symFockDirectSumTensorEquiv (sectorIncl m (Φ m))⟫_ℂ =
      ⟪symFockDirectSumTensorEquiv.symm e m, Φ m⟫_ℂ := by
    have hf := symFockDirectSumTensorEquiv.inner_map_eq_flip (sectorIncl m (Φ m)) e
    rw [← inner_conj_symm, hf, inner_conj_symm, inner_sectorIncl_right]
  split_ifs with hm
  · rw [hpull]
    have hsum := lp.inner_eq_tsum (𝕜 := ℂ) (symFockDirectSumTensorEquiv.symm e) Φ
    rw [tsum_eq_single m (fun r hr ↦ by
      rw [hzero r fun h ↦ hr (h.trans hm.symm), inner_zero_left])] at hsum
    have hflip : ⟪symFockDirectSumTensorEquiv.symm e, Φ⟫_ℂ =
        ⟪e, symFockDirectSumTensorEquiv Φ⟫_ℂ := by
      rw [← inner_conj_symm, ← symFockDirectSumTensorEquiv.inner_map_eq_flip Φ e, inner_conj_symm]
    exact hsum.symm.trans hflip
  · rw [hpull, hzero m hm, inner_zero_left]

private lemma symFockDirectSumTensorEquiv_sectorIncl_parseval
    (b₂ : ∀ n₂ : ℕ, Σ ι₂ : Type u, HilbertBasis ι₂ ℂ (SymSector H' n₂))
    (Φ : SymFock (WithLp 2 (ℂ × H'))) (m : ℕ) :
    ENNReal.ofReal (‖Φ m‖ ^ 2) = ∑' (n₂ : ℕ), ∑' (j : (b₂ n₂).1),
      if n₂ ≤ m then ENNReal.ofReal (sliceNormSq b₂ Φ n₂ j (m - n₂)) else 0 := by
  set ψm := sectorIncl m (Φ m)
  set Ξm := symFockDirectSumTensorEquiv ψm
  let ιT := Σ n₂ : ℕ, (b₂ n₂).1 × ℕ
  let eT : ιT → HilbertTensor ℂ (SymFock ℂ) (SymFock H') := fun ⟨n₂, j, n₁⟩ ↦
    HilbertTensor.tmul ℂ (oneModeBasis n₁) (sectorIncl n₂ ((b₂ n₂).2 j))
  have horth : Orthonormal ℂ eT := by
    refine ⟨fun ⟨n₂, j, n₁⟩ ↦ ?_, fun ⟨n₂, j, n₁⟩ ⟨n₂', j', n₁'⟩ hne ↦ ?_⟩
    · simp only [eT, HilbertTensor.norm_tmul, oneModeBasis.orthonormal.1 n₁, norm_sectorIncl,
        (b₂ n₂).2.orthonormal.1 j, mul_one]
    · simp only [eT, HilbertTensor.inner_tmul]
      by_cases h1 : n₁ = n₁'
      · subst h1
        have h11 : ⟪oneModeBasis n₁, oneModeBasis n₁⟫_ℂ = 1 := by
          simp [inner_self_eq_norm_sq_to_K, oneModeBasis.orthonormal.1 n₁]
        rw [h11, one_mul]
        by_cases h2 : n₂ = n₂'
        · subst h2; rw [inner_sectorIncl_left, sectorIncl_apply_same]
          exact (b₂ n₂).2.orthonormal.2 fun hj ↦ hne (by subst hj; rfl)
        · have h0 : ((sectorIncl n₂' ((b₂ n₂').2 j') : SymFock H') n₂) = 0 :=
            sectorIncl_apply_of_ne h2 _
          rw [inner_sectorIncl_left, h0, inner_zero_right]
      · rw [oneModeBasis.orthonormal.2 h1, zero_mul]
  have hbot : (Submodule.span ℂ (Set.range eT))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    refine HilbertTensor.ext_inner_tmul_right fun x y ↦ ?_; rw [inner_zero_left]
    have hsec : ∀ (n₁ n₂ : ℕ) (φ : SymSector H' n₂),
        ⟪z, HilbertTensor.tmul ℂ (oneModeBasis n₁) (sectorIncl n₂ φ)⟫_ℂ = 0 := fun n₁ n₂ φ ↦ by
      let T := ((innerSL ℂ z).comp (HilbertTensor.tmulRight ℂ (oneModeBasis n₁))).comp
        (sectorIncl n₂).toContinuousLinearMap
      have h0 : ∀ j, T ((b₂ n₂).2 j) = 0 := fun j ↦ by
        rw [comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          HilbertTensor.tmulRight_apply, innerSL_apply_apply, ← inner_conj_symm]
        rw [Submodule.mem_orthogonal] at hz
        rw [hz _ (Submodule.subset_span ⟨⟨n₂, j, n₁⟩, rfl⟩), map_zero]
      have hsum := T.hasSum ((b₂ n₂).2.hasSum_repr φ)
      simp only [map_smul, h0, smul_zero] at hsum
      have hT0 : T φ = 0 := hsum.unique hasSum_zero
      simpa [T] using hT0
    have hbasis1 : ∀ (n₁ : ℕ) (w : SymFock H'),
        ⟪z, HilbertTensor.tmul ℂ (oneModeBasis n₁) w⟫_ℂ = 0 := fun n₁ w ↦ by
      have hsum := ((innerSL ℂ z).comp (HilbertTensor.tmulRight ℂ (oneModeBasis n₁))).hasSum
        (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) w)
      simp only [comp_apply, HilbertTensor.tmulRight_apply, innerSL_apply_apply] at hsum
      rw [show (fun n₂ ↦ ⟪z, HilbertTensor.tmul ℂ (oneModeBasis n₁)
          (lp.single 2 n₂ (w n₂))⟫_ℂ) = fun _ ↦ 0 from funext fun n₂ ↦ hsec n₁ n₂ (w n₂)]
        at hsum
      exact hsum.unique hasSum_zero
    have hsum := ((innerSL ℂ z).comp (HilbertTensor.tmulLeft ℂ y)).hasSum
      (oneModeBasis.hasSum_repr x)
    simp only [comp_apply, HilbertTensor.tmulLeft_apply, innerSL_apply_apply, map_smul,
      hbasis1, smul_zero] at hsum
    exact hsum.unique hasSum_zero
  let B := HilbertBasis.mkOfOrthogonalEqBot horth hbot
  have hB : ∀ k : ιT, B k = eT k := fun k ↦ HilbertBasis.coe_mkOfOrthogonalEqBot horth hbot ▸ rfl
  have hnorm_sq : ‖Φ m‖ ^ 2 = ∑' k : ιT, ‖⟪eT k, Ξm⟫_ℂ‖ ^ 2 := by
    have h1 : ‖Φ m‖ = ‖B.repr Ξm‖ := by
      rw [B.repr.norm_map]; dsimp only [Ξm, ψm]
      rw [symFockDirectSumTensorEquiv.norm_map, norm_sectorIncl]
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (B.repr Ξm)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
    rw [h1, hlp]; exact tsum_congr fun k ↦ by rw [HilbertBasis.repr_apply_apply, hB k]
  have hs : Summable (fun k : ιT ↦ ‖⟪eT k, Ξm⟫_ℂ‖ ^ 2) := by
    have hlp := (lp.memℓp (B.repr Ξm)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
    exact hlp.congr fun k ↦ by rw [HilbertBasis.repr_apply_apply, hB k]
  rw [hnorm_sq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, tsum_sigma']
  refine tsum_congr fun n₂ ↦ ?_; rw [tsum_prod']; refine tsum_congr fun j ↦ ?_
  have hinner_k : ∀ n₁ : ℕ, ⟪eT ⟨n₂, j, n₁⟩, Ξm⟫_ℂ =
      if m = n₁ + n₂ then ⟪eT ⟨n₂, j, n₁⟩, symFockDirectSumTensorEquiv Φ⟫_ℂ else 0 := fun n₁ ↦ by
    simpa only [eT, Ξm, ψm, oneModeBasis_apply] using
      inner_tmul_sectorProjIncl_sectorIncl n₁ n₂ m (symPow n₁ 1) ((b₂ n₂).2 j) Φ
  split_ifs with hn₂
  · rw [tsum_eq_single (m - n₂) (fun n₁ hn₁ ↦ by
      rw [hinner_k n₁, ite_eq_right (by omega), norm_zero, zero_pow two_ne_zero,
        ENNReal.ofReal_zero])]
    rw [hinner_k (m - n₂), ite_eq_left (by omega)]
    simp only [sliceNormSq, norm_apply_eq_norm_inner_oneModeBasis (sliceVec b₂ Φ n₂ j) (m - n₂),
      inner_oneModeBasis_sliceVec, eT]
  · exact tsum_eq_zero_iff.mpr fun n₁ ↦ by
      rw [hinner_k n₁, ite_eq_right (by omega), norm_zero, zero_pow two_ne_zero,
        ENNReal.ofReal_zero]

private lemma add_one_pow_le_two_pow (k n : ℕ) :
    ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, zero_add, one_pow]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ k := pow_nonneg (le_refl 0) k
    nlinarith
  · have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
    calc ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hle k
      _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
      _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by gcongr; linarith

private lemma summable_norm_sq_fock {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Φ : SymFock E) : Summable (fun n : ℕ ↦ ‖Φ n‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp Φ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma summable_add_one_pow_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (k : ℕ) {Φ : SymFock E} (hΦ : Φ ∈ numberOpPowDomain k) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ‖Φ n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((((mem_numberOpPowDomain_iff k Φ).mp hΦ).add (summable_norm_sq_fock Φ)).mul_left
      ((2 : ℝ) ^ k))
  nlinarith [mul_le_mul_of_nonneg_right (add_one_pow_le_two_pow k n) (sq_nonneg ‖Φ n‖)]

private lemma summable_ofReal_tsum_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hne : (∑' x : α, ENNReal.ofReal (f x)) ≠ ∞) : Summable f := by
  let g : α → ℝ≥0 := fun x ↦ Real.toNNReal (f x)
  have hg : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.mp <| by
    simpa [g, ENNReal.ofReal] using hne
  exact (NNReal.summable_coe.mpr hg).congr fun x ↦ Real.coe_toNNReal (f x) (hf x)

private lemma ennreal_tsum_add_one_pow_oneModeSqueezer_le (k : ℕ) (s : ℝ)
    {χ : SymFock ℂ} (hχ : χ ∈ numberOpPowDomain k) :
    ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ k * ‖oneModeSqueezer s χ n‖ ^ 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2) * (Real.sqrt (1 + s ^ 2) + |s|) ^ (2 * k)) *
        ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ k * ‖χ n‖ ^ 2) := by
  have h1 := summable_add_one_pow_of_mem k (oneModeSqueezer_mem_numberOpPowDomain k s hχ)
  have h2 := summable_add_one_pow_of_mem k hχ
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h1,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h2,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (tsum_add_one_pow_mul_norm_sq_oneModeSqueezer_le k s hχ)

private lemma ennreal_tsum_norm_sq_oneModeSqueezer (s : ℝ) (χ : SymFock ℂ) :
    ∑' n : ℕ, ENNReal.ofReal (‖oneModeSqueezer s χ n‖ ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal (‖χ n‖ ^ 2) := by
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (oneModeSqueezer s χ)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) χ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h1 h2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_norm_sq_fock _),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_norm_sq_fock _)]
  exact congrArg ENNReal.ofReal (h1.symm.trans h2)

private lemma directSum_moment_ennreal (k : ℕ) (s : ℝ) (Ψ : SymFock (WithLp 2 (ℂ × H')))
    (hΨ : Ψ ∈ numberOpPowDomain k) :
    ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ k * ‖directSumOneModeSqueezer s Ψ m‖ ^ 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * (Real.sqrt (1 + s ^ 2) + |s|) ^ (2 * k) *
        ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Ψ m‖ ^ 2) := by
  cases k with
  | zero =>
    have hL := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (directSumOneModeSqueezer s Ψ)
    have hR := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Ψ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hL hR
    have h1 : (2 : ℝ) ^ (0 ^ 2 + 2 * 0) * (Real.sqrt (1 + s ^ 2) + |s|) ^ (2 * 0) = 1 := by
      norm_num
    simp only [pow_zero, one_mul, h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_norm_sq_fock _),
      hL.symm.trans hR]
  | succ k' =>
    let k := k' + 1; let c : ℝ := Real.sqrt (1 + s ^ 2) + |s|
    have hc1 : 1 ≤ c := by
      have : 1 ≤ Real.sqrt (1 + s ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg s])
      linarith [abs_nonneg s]
    have hpow_add : ∀ n₁ n₂ : ℕ, ((n₁ : ℝ) + n₂ + 1) ^ k ≤
        (2 : ℝ) ^ k * (((n₁ : ℝ) + 1) ^ k + (n₂ : ℝ) ^ k) := fun n₁ n₂ ↦ by
      have hle : (n₁ : ℝ) + n₂ + 1 ≤ 2 * max ((n₁ : ℝ) + 1) (n₂ : ℝ) := by
        rcases le_total ((n₁ : ℝ) + 1) (n₂ : ℝ) with h | h <;>
          [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
      refine ((pow_le_pow_left₀ (by positivity) hle k).trans_eq (mul_pow 2 _ k)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_total ((n₁ : ℝ) + 1) (n₂ : ℝ) with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n₁ : ℝ) + 1) k]
      · rw [max_eq_left h]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n₂) k]
    let b₂ : ∀ n₂ : ℕ, Σ ι₂ : Type u, HilbertBasis ι₂ ℂ (SymSector H' n₂) := fun n₂ ↦
      ⟨(exists_hilbertBasis ℂ (SymSector H' n₂)).choose,
        (exists_hilbertBasis ℂ (SymSector H' n₂)).choose_spec.choose⟩
    have hrewrite : ∀ Φ : SymFock (WithLp 2 (ℂ × H')),
        ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ k * ‖Φ m‖ ^ 2) =
          ∑' n₂ : ℕ, ∑' j : (b₂ n₂).1, ∑' n₁ : ℕ,
            ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k * sliceNormSq b₂ Φ n₂ j n₁) := fun Φ ↦ by
      have h1 : ∀ m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ k * ‖Φ m‖ ^ 2) =
          ∑' n₂ : ℕ, ∑' j : (b₂ n₂).1, if n₂ ≤ m then
            ENNReal.ofReal (((m : ℝ) + 1) ^ k * sliceNormSq b₂ Φ n₂ j (m - n₂)) else 0 :=
        fun m ↦ by
          rw [ENNReal.ofReal_mul (by positivity),
            symFockDirectSumTensorEquiv_sectorIncl_parseval b₂, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun n₂ ↦ ?_
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun j ↦ ?_
          split_ifs <;> [rw [← ENNReal.ofReal_mul (by positivity)]; rw [mul_zero]]
      rw [tsum_congr h1, tsum_comm]; refine tsum_congr fun n₂ ↦ ?_
      rw [tsum_comm]; refine tsum_congr fun j ↦ ?_
      let f : ℕ → ℝ≥0∞ := fun m ↦ if n₂ ≤ m then
        ENNReal.ofReal (((m : ℝ) + 1) ^ k * sliceNormSq b₂ Φ n₂ j (m - n₂)) else 0
      refine (Function.Injective.tsum_eq (f := f) (g := fun n₁ : ℕ ↦ n₁ + n₂)
        (fun _ _ h ↦ Nat.add_right_cancel h) fun m hm ↦ by
          simp only [Function.mem_support, ne_eq, f] at hm
          by_contra hcon
          exact hm (ite_eq_right fun hle ↦ hcon ⟨m - n₂, Nat.sub_add_cancel hle⟩)).symm.trans
        (tsum_congr fun n₁ ↦ by
          dsimp only [f]
          rw [ite_eq_left (Nat.le_add_left n₂ n₁), Nat.add_sub_cancel, Nat.cast_add,
            add_right_comm])
    have hΨ_enn : ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ k * ‖Ψ m‖ ^ 2) =
        ENNReal.ofReal (∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Ψ m‖ ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_add_one_pow_of_mem k hΨ)).symm
    have hslice_mem : ∀ (n₂ : ℕ) (j : (b₂ n₂).1),
        sliceVec b₂ Ψ n₂ j ∈ numberOpPowDomain k := fun n₂ j ↦ by
      rw [mem_numberOpPowDomain_iff]
      let g : ∀ n₂' : ℕ, (b₂ n₂').1 → ℝ≥0∞ := fun n₂' j' ↦
        ∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + n₂' + 1) ^ k * sliceNormSq b₂ Ψ n₂' j' n₁)
      have hle_enn : (∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + 1) ^ k * sliceNormSq b₂ Ψ n₂ j n₁)) ≤
          ENNReal.ofReal (∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Ψ m‖ ^ 2) := calc
        _ ≤ g n₂ j := tsum_le_tsum fun n₁ ↦ ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by linarith) k) (sliceNormSq_nonneg ..)
        _ ≤ ∑' j' : (b₂ n₂).1, g n₂ j' := le_tsum (f := g n₂) j
        _ ≤ ∑' n₂' : ℕ, ∑' j' : (b₂ n₂').1, g n₂' j' := le_tsum (f := fun n₂' ↦ ∑' j', g n₂' j') n₂
        _ = ENNReal.ofReal (∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Ψ m‖ ^ 2) :=
            (hrewrite Ψ).symm.trans hΨ_enn
      have hsum1 := summable_ofReal_tsum_ne_top
        (fun n₁ ↦ mul_nonneg (by positivity) (sliceNormSq_nonneg b₂ Ψ n₂ j n₁))
        (hle_enn.trans_lt ENNReal.ofReal_lt_top).ne
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n₁ ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n₁) (by linarith) k)
          (sliceNormSq_nonneg ..)) hsum1
    have hterm : ∀ (n₂ : ℕ) (j : (b₂ n₂).1),
        (∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k *
          sliceNormSq b₂ (directSumOneModeSqueezer s Ψ) n₂ j n₁)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k)) *
            ∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k * sliceNormSq b₂ Ψ n₂ j n₁) :=
      fun n₂ j ↦ by
        let χ := sliceVec b₂ Ψ n₂ j
        have hsn : ∀ Φ n₁, sliceNormSq b₂ Φ n₂ j n₁ = ‖sliceVec b₂ Φ n₂ j n₁‖ ^ 2 := fun _ _ ↦ rfl
        have hsq : ∀ n₁, sliceNormSq b₂ (directSumOneModeSqueezer s Ψ) n₂ j n₁ =
            ‖oneModeSqueezer s χ n₁‖ ^ 2 := fun n₁ ↦ by
          rw [hsn, sliceVec_directSumOneModeSqueezer]
        simp_rw [hsq]
        let S := ∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k * sliceNormSq b₂ Ψ n₂ j n₁)
        have h1 : ∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + 1) ^ k * ‖χ n₁‖ ^ 2) ≤ S :=
          tsum_le_tsum fun n₁ ↦ ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) k) (sq_nonneg _)
        have h2 : ENNReal.ofReal ((n₂ : ℝ) ^ k) * ∑' n₁ : ℕ, ENNReal.ofReal (‖χ n₁‖ ^ 2) ≤ S := by
          rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun n₁ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg n₂) (by linarith) k) (sq_nonneg _)
        have hc2k : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (c ^ (2 * k)) :=
          ENNReal.ofReal_le_ofReal (one_le_pow₀ hc1)
        have hcoeff : ENNReal.ofReal ((2 : ℝ) ^ k) *
            (ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2) * c ^ (2 * k)) + ENNReal.ofReal (c ^ (2 * k))) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := one_le_pow₀ (by norm_num)
          have hk_le : k ^ 2 + k + 1 ≤ k ^ 2 + 2 * k := by dsimp [k]; omega
          calc (2 : ℝ) ^ k * ((2 : ℝ) ^ (k ^ 2) * c ^ (2 * k) + c ^ (2 * k))
              ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (k ^ 2) * c ^ (2 * k) +
                  (2 : ℝ) ^ (k ^ 2) * c ^ (2 * k)) := by
                gcongr; exact le_mul_of_one_le_left (by positivity) h12
            _ = (2 : ℝ) ^ (k ^ 2 + k + 1) * c ^ (2 * k) := by rw [pow_add, pow_add, pow_one]; ring
            _ ≤ (2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k) := by gcongr; norm_num
        calc ∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k * ‖oneModeSqueezer s χ n₁‖ ^ 2)
            ≤ ∑' n₁ : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) *
                (ENNReal.ofReal (((n₁ : ℝ) + 1) ^ k * ‖oneModeSqueezer s χ n₁‖ ^ 2) +
                  ENNReal.ofReal ((n₂ : ℝ) ^ k) * ENNReal.ofReal (‖oneModeSqueezer s χ n₁‖ ^ 2)) :=
              tsum_le_tsum fun n₁ ↦ by
                rw [← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal <|
                  (mul_le_mul_of_nonneg_right (hpow_add n₁ n₂) (sq_nonneg _)).trans_eq (by ring)
          _ = ENNReal.ofReal ((2 : ℝ) ^ k) *
                ((∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + 1) ^ k * ‖oneModeSqueezer s χ n₁‖ ^ 2)) +
                  ENNReal.ofReal ((n₂ : ℝ) ^ k) *
                    ∑' n₁ : ℕ, ENNReal.ofReal (‖oneModeSqueezer s χ n₁‖ ^ 2)) := by
              rw [ENNReal.tsum_mul_left, CompleteLattice.summable.tsum_add CompleteLattice.summable,
                ENNReal.tsum_mul_left]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ k) *
                (ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2) * c ^ (2 * k)) * S +
                  ENNReal.ofReal (c ^ (2 * k)) * S) := by
              rw [ennreal_tsum_norm_sq_oneModeSqueezer]
              refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
              · exact (ennreal_tsum_add_one_pow_oneModeSqueezer_le k s (hslice_mem n₂ j)).trans
                  (mul_le_mul' le_rfl h1)
              · exact h2.trans <| by simpa using mul_le_mul' hc2k (le_refl S)
          _ = (ENNReal.ofReal ((2 : ℝ) ^ k) *
                (ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2) * c ^ (2 * k)) +
                  ENNReal.ofReal (c ^ (2 * k)))) * S := by ring
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k)) * S :=
              mul_le_mul' hcoeff le_rfl
    calc ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ k * ‖directSumOneModeSqueezer s Ψ m‖ ^ 2)
        = ∑' n₂ : ℕ, ∑' j : (b₂ n₂).1, ∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k *
            sliceNormSq b₂ (directSumOneModeSqueezer s Ψ) n₂ j n₁) :=
          hrewrite (directSumOneModeSqueezer s Ψ)
      _ ≤ ∑' n₂ : ℕ, ∑' j : (b₂ n₂).1, ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k)) *
            ∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k * sliceNormSq b₂ Ψ n₂ j n₁) :=
          tsum_le_tsum fun n₂ ↦ tsum_le_tsum fun j ↦ hterm n₂ j
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k)) *
            ENNReal.ofReal (∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Ψ m‖ ^ 2) := by
          have hpull1 : ∀ n₂ : ℕ, (∑' j : (b₂ n₂).1,
              ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k)) * ∑' n₁ : ℕ,
                ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k * sliceNormSq b₂ Ψ n₂ j n₁)) =
              ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k)) * ∑' j : (b₂ n₂).1,
                ∑' n₁ : ℕ, ENNReal.ofReal (((n₁ : ℝ) + n₂ + 1) ^ k * sliceNormSq b₂ Ψ n₂ j n₁) :=
            fun _ ↦ ENNReal.tsum_mul_left
          rw [tsum_congr hpull1, ENNReal.tsum_mul_left, ← hrewrite Ψ, hΨ_enn]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k ^ 2 + 2 * k) * c ^ (2 * k) *
            ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Ψ m‖ ^ 2) := (ENNReal.ofReal_mul (by positivity)).symm

/-- **Higher number-domain invariance for `directSumOneModeSqueezer`**:
`directSumOneModeSqueezer s` preserves `numberOpPowDomain k` for every `k : ℕ` and `s : ℝ`. -/
theorem directSumOneModeSqueezer_mem_numberOpPowDomain (k : ℕ) (s : ℝ)
    {Ψ : SymFock (WithLp 2 (ℂ × H'))} (hΨ : Ψ ∈ numberOpPowDomain k) :
    directSumOneModeSqueezer s Ψ ∈ numberOpPowDomain k := by
  rw [mem_numberOpPowDomain_iff]
  have hs := summable_ofReal_tsum_ne_top (fun _ ↦ by positivity)
    ((directSum_moment_ennreal k s Ψ hΨ).trans_lt ENNReal.ofReal_lt_top).ne
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) k) (sq_nonneg _)) hs

/-- `directSumOneModeSqueezer s` preserves `(numberOpSqrt).domain`. -/
theorem directSumOneModeSqueezer_mem_numberOpSqrt_domain (s : ℝ)
    {Ψ : SymFock (WithLp 2 (ℂ × H'))} (hΨ : Ψ ∈ (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain) :
    directSumOneModeSqueezer s Ψ ∈ (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain := by
  rw [← numberOpPowDomain_one_eq_numberOpSqrt] at hΨ ⊢
  exact directSumOneModeSqueezer_mem_numberOpPowDomain 1 s hΨ

/-- `(directSumOneModeSqueezer s).symm` preserves `(numberOpSqrt).domain`. -/
theorem directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain (s : ℝ)
    {Ψ : SymFock (WithLp 2 (ℂ × H'))} (hΨ : Ψ ∈ (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain) :
    (directSumOneModeSqueezer s).symm Ψ ∈ (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain := by
  rw [directSumOneModeSqueezer_symm]; exact directSumOneModeSqueezer_mem_numberOpSqrt_domain (-s) hΨ

/-- **Quantitative shifted polynomial moment bound for `directSumOneModeSqueezer`**:
`∑' m, (m + 1)^k ‖(U_s Ψ)_m‖² ≤ 2^(k² + 2k) (√(1 + s²) + |s|)^(2k) ∑' m, (m + 1)^k ‖Ψ_m‖²`. -/
theorem tsum_add_one_pow_mul_norm_sq_directSumOneModeSqueezer_le (k : ℕ) (s : ℝ)
    {Ψ : SymFock (WithLp 2 (ℂ × H'))} (hΨ : Ψ ∈ numberOpPowDomain k) :
    ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖directSumOneModeSqueezer s Ψ m‖ ^ 2 ≤
      (2 : ℝ) ^ (k ^ 2 + 2 * k) * (Real.sqrt (1 + s ^ 2) + |s|) ^ (2 * k) *
        ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Ψ m‖ ^ 2 := by
  have henn := directSum_moment_ennreal k s Ψ hΨ
  have hs_L := summable_ofReal_tsum_ne_top (fun _ ↦ by positivity)
    (henn.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_L] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn

private def aDom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E)
    (Ψ : (numberOpSqrt (H := E)).domain) : (annihilOp v).domain :=
  ⟨Ψ.1, by rw [annihilOp_domain]; exact Ψ.2⟩

private def cDom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E)
    (Ψ : (numberOpSqrt (H := E)).domain) : (createOp v).domain :=
  ⟨Ψ.1, by rw [createOp_domain]; exact Ψ.2⟩

private lemma inner_aDom_eq_cDom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) (Ψ Φ : (numberOpSqrt (H := E)).domain) :
    ⟪annihilOp v (aDom v Ψ), Φ.1⟫_ℂ = ⟪Ψ.1, createOp v (cDom v Φ)⟫_ℂ :=
  inner_annihilOp_eq_inner_createOp v Ψ Φ

private lemma annihilOp_smul_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (f : E) (Ψ : (numberOpSqrt (H := E)).domain) :
    annihilOp (c • f) Ψ = starRingEnd ℂ c • annihilOp f Ψ := lp.ext <| funext fun n ↦ by
  change annihilSector n (c • f) _ = starRingEnd ℂ c • annihilSector n f _
  rw [annihilSector_smul_vec, smul_apply]

private lemma createOp_smul_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (f : E) (Ψ : (numberOpSqrt (H := E)).domain) :
    createOp (c • f) Ψ = c • createOp f Ψ := lp.ext <| funext fun n ↦ by
  rcases n with _ | m
  · simp [createOp_apply_zero]
  · rw [lp.coeFn_smul, Pi.smul_apply, createOp_apply_succ, createOp_apply_succ,
      createSector_smul_vec, smul_apply]

private lemma createOp_eq_antiFieldOp_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : E) (Ψ : (numberOpSqrt (H := E)).domain) :
    createOp f Ψ =
      (1 / 2 : ℂ) • (antiFieldOp f Ψ - Complex.I • antiFieldOp (Complex.I • f) Ψ) := by
  rw [antiFieldOp_apply f Ψ, antiFieldOp_apply (Complex.I • f) Ψ, createOp_smul_vec,
    annihilOp_smul_vec, Complex.conj_I, neg_smul, sub_neg_eq_add, smul_add, smul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  module

private lemma annihilOp_eq_createOp_sub_antiFieldOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : E) (Ψ : (numberOpSqrt (H := E)).domain) :
    annihilOp f Ψ = createOp f Ψ - antiFieldOp f Ψ := by
  rw [antiFieldOp_apply f Ψ]; abel

private lemma clm_antiFieldOp_of_weyl_line {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (L : SymFock E₁ →L[ℂ] SymFock E₂) (v₁ : E₁) (v₂ : E₂)
    (Φ₁ : (numberOpSqrt (H := E₁)).domain) (Φ₂ : (numberOpSqrt (H := E₂)).domain)
    (h : ∀ t : ℝ, L (weylOp ((t : ℂ) • v₁) Φ₁.1) = weylOp ((t : ℂ) • v₂) Φ₂.1) :
    L (antiFieldOp v₁ Φ₁) = antiFieldOp v₂ Φ₂ := by
  have hL : HasDerivAt (fun t : ℝ ↦ L (weylOp ((t : ℂ) • v₁) Φ₁.1)) (L (antiFieldOp v₁ Φ₁)) 0 :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_weylOp_line_zero v₁ Φ₁)
  rw [funext h] at hL; exact hL.unique (hasDerivAt_weylOp_line_zero v₂ Φ₂)

private lemma clm_create_annihil_of_antiField {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (L : SymFock E₁ →L[ℂ] SymFock E₂) {f₁ : E₁} {f₂ : E₂}
    {Φ₁ : (numberOpSqrt (H := E₁)).domain} {Φ₂ : (numberOpSqrt (H := E₂)).domain}
    (h1 : L (antiFieldOp f₁ Φ₁) = antiFieldOp f₂ Φ₂)
    (hI : L (antiFieldOp (Complex.I • f₁) Φ₁) = antiFieldOp (Complex.I • f₂) Φ₂) :
    L (createOp f₁ Φ₁) = createOp f₂ Φ₂ ∧ L (annihilOp f₁ Φ₁) = annihilOp f₂ Φ₂ := by
  have hcr : L (createOp f₁ Φ₁) = createOp f₂ Φ₂ := by
    rw [createOp_eq_antiFieldOp_sub f₁ Φ₁, createOp_eq_antiFieldOp_sub f₂ Φ₂, map_smul, map_sub,
      map_smul, h1, hI]
  exact ⟨hcr, by
    rw [annihilOp_eq_createOp_sub_antiFieldOp f₁ Φ₁, annihilOp_eq_createOp_sub_antiFieldOp f₂ Φ₂,
      map_sub, hcr, h1]⟩

private lemma congrIsometry_mapL_id_left_comm {A B : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : A ≃ₗᵢ[ℂ] A) (T : B →L[ℂ] B) (Ξ : HilbertTensor ℂ A B) :
    HilbertTensor.congrIsometry U (.refl ℂ B) (HilbertTensor.mapL (.id ℂ A) T Ξ) =
      HilbertTensor.mapL (.id ℂ A) T (HilbertTensor.congrIsometry U (.refl ℂ B) Ξ) :=
  DFunLike.congr_fun (HilbertTensor.hom_ext fun x y ↦ by simp :
    (HilbertTensor.congrIsometry U (.refl ℂ B)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        HilbertTensor.mapL (.id ℂ A) T =
      HilbertTensor.mapL (.id ℂ A) T ∘L
        (HilbertTensor.congrIsometry U (.refl ℂ B)).toContinuousLinearEquiv.toContinuousLinearMap)
    Ξ

private lemma directSumOneModeSqueezer_ops_inr (s : ℝ) (f₂ : H')
    (Ψ : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain) :
    let Ψ' : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain :=
      ⟨(directSumOneModeSqueezer s).symm Ψ.1,
        directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩
    directSumOneModeSqueezer s (createOp (WithLp.toLp 2 ((0 : ℂ), f₂)) Ψ') =
        createOp (WithLp.toLp 2 ((0 : ℂ), f₂)) Ψ ∧
      directSumOneModeSqueezer s (annihilOp (WithLp.toLp 2 ((0 : ℂ), f₂)) Ψ') =
        annihilOp (WithLp.toLp 2 ((0 : ℂ), f₂)) Ψ := by
  intro Ψ'
  have hweyl : ∀ (g : H') (t : ℝ),
      directSumOneModeSqueezer s (weylOp ((t : ℂ) • WithLp.toLp 2 ((0 : ℂ), g)) Ψ'.1) =
        weylOp ((t : ℂ) • WithLp.toLp 2 ((0 : ℂ), g)) Ψ.1 := fun g t ↦ by
    apply symFockDirectSumTensorEquiv.injective
    have hsm : (t : ℂ) • WithLp.toLp 2 ((0 : ℂ), g) = WithLp.toLp 2 ((0 : ℂ), (t : ℂ) • g) :=
      WithLp.ofLp_injective 2 <| Prod.ext (by simp) rfl
    rw [symFockDirectSumTensorEquiv_directSumOneModeSqueezer, hsm,
      symFockDirectSumTensorEquiv_weylOp_inr, symFockDirectSumTensorEquiv_weylOp_inr,
      congrIsometry_mapL_id_left_comm, ← symFockDirectSumTensorEquiv_directSumOneModeSqueezer,
      (directSumOneModeSqueezer s).apply_symm_apply Ψ.1]
  let S := (directSumOneModeSqueezer (H' := H') s).toContinuousLinearEquiv.toContinuousLinearMap
  have h1 := clm_antiFieldOp_of_weyl_line S
    (WithLp.toLp 2 ((0 : ℂ), f₂)) (WithLp.toLp 2 ((0 : ℂ), f₂)) Ψ' Ψ (hweyl f₂)
  have hI := clm_antiFieldOp_of_weyl_line S
    (Complex.I • WithLp.toLp 2 ((0 : ℂ), f₂)) (Complex.I • WithLp.toLp 2 ((0 : ℂ), f₂)) Ψ' Ψ
    fun t ↦ by
      have hsm : Complex.I • WithLp.toLp 2 ((0 : ℂ), f₂) =
          WithLp.toLp 2 ((0 : ℂ), Complex.I • f₂) :=
        WithLp.ofLp_injective 2 <| Prod.ext (by simp) rfl
      rw [hsm]; exact hweyl (Complex.I • f₂) t
  exact clm_create_annihil_of_antiField S h1 hI

/-- **Bogoliubov invariance of orthogonal creation operators** under `directSumOneModeSqueezer`. -/
theorem directSumOneModeSqueezer_createOp_inr (s : ℝ) (f₂ : H')
    (Ψ : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain) :
    directSumOneModeSqueezer s (createOp (WithLp.toLp 2 ((0 : ℂ), f₂))
      ⟨(directSumOneModeSqueezer s).symm Ψ.1,
        directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩) =
      createOp (WithLp.toLp 2 ((0 : ℂ), f₂)) Ψ :=
  (directSumOneModeSqueezer_ops_inr s f₂ Ψ).1

/-- **Bogoliubov invariance of orthogonal annihilation operators** under
`directSumOneModeSqueezer`. -/
theorem directSumOneModeSqueezer_annihilOp_inr (s : ℝ) (f₂ : H')
    (Ψ : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain) :
    directSumOneModeSqueezer s (annihilOp (WithLp.toLp 2 ((0 : ℂ), f₂))
      ⟨(directSumOneModeSqueezer s).symm Ψ.1,
        directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩) =
      annihilOp (WithLp.toLp 2 ((0 : ℂ), f₂)) Ψ :=
  (directSumOneModeSqueezer_ops_inr s f₂ Ψ).2

private lemma symFockDirectSumTensorEquiv_ops_inl_tmul (u₂ : H')
    (Φ : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain)
    (Φ₁ : (numberOpSqrt (H := ℂ)).domain)
    (hΦ : symFockDirectSumTensorEquiv Φ.1 = HilbertTensor.tmul ℂ Φ₁.1 (expVec u₂)) :
    symFockDirectSumTensorEquiv
        (createOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) (cDom _ Φ)) =
      HilbertTensor.tmul ℂ (createOp (1 : ℂ) (cDom (1 : ℂ) Φ₁)) (expVec u₂) ∧
    symFockDirectSumTensorEquiv
        (annihilOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) (aDom _ Φ)) =
      HilbertTensor.tmul ℂ (annihilOp (1 : ℂ) (aDom (1 : ℂ) Φ₁)) (expVec u₂) := by
  let L : SymFock (WithLp 2 (ℂ × H')) →L[ℂ] HilbertTensor ℂ (SymFock ℂ) (SymFock H') :=
    symFockDirectSumTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let R : SymFock ℂ →L[ℂ] HilbertTensor ℂ (SymFock ℂ) (SymFock H') :=
    HilbertTensor.tmulLeft ℂ (expVec u₂)
  have hanti : ∀ f₁ : ℂ, L (antiFieldOp (WithLp.toLp 2 (f₁, (0 : H'))) Φ) =
      R (antiFieldOp f₁ Φ₁) := fun f₁ ↦ by
    have hd_L := ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_weylOp_line_zero (WithLp.toLp 2 (f₁, (0 : H'))) Φ))
    have hd_R := ((R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_weylOp_line_zero f₁ Φ₁))
    have hfun : (fun t : ℝ ↦ L (weylOp ((t : ℂ) • WithLp.toLp 2 (f₁, (0 : H'))) Φ.1)) =
        fun t : ℝ ↦ R (weylOp ((t : ℂ) • f₁) Φ₁.1) := funext fun t ↦ by
      have hsm : (t : ℂ) • WithLp.toLp 2 (f₁, (0 : H')) =
          WithLp.toLp 2 ((t : ℂ) • f₁, (0 : H')) :=
        WithLp.ofLp_injective 2 <| Prod.ext rfl (by simp)
      dsimp only [L, R]
      rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        HilbertTensor.tmulLeft_apply, hsm, symFockDirectSumTensorEquiv_weylOp_inl, hΦ,
        HilbertTensor.mapL_tmul, id_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change HasDerivAt (fun t : ℝ ↦ L (weylOp ((t : ℂ) • WithLp.toLp 2 (f₁, (0 : H'))) Φ.1))
      (L (antiFieldOp (WithLp.toLp 2 (f₁, (0 : H'))) Φ)) 0 at hd_L
    change HasDerivAt (fun t : ℝ ↦ R (weylOp ((t : ℂ) • f₁) Φ₁.1))
      (R (antiFieldOp f₁ Φ₁)) 0 at hd_R
    rw [hfun] at hd_L; exact hd_L.unique hd_R
  have h1 := hanti 1
  have hI := hanti Complex.I
  have hsm1 : WithLp.toLp 2 (Complex.I, (0 : H')) =
      Complex.I • WithLp.toLp 2 ((1 : ℂ), (0 : H')) :=
    WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  have hI1 : (Complex.I : ℂ) • (1 : ℂ) = Complex.I := by simp
  rw [hsm1] at hI
  have hcr : L (createOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) (cDom _ Φ)) =
      R (createOp (1 : ℂ) (cDom (1 : ℂ) Φ₁)) := by
    change L (createOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) Φ) = R (createOp (1 : ℂ) Φ₁)
    rw [createOp_eq_antiFieldOp_sub _ Φ, createOp_eq_antiFieldOp_sub (1 : ℂ) Φ₁, hI1,
      map_smul, map_sub, map_smul, map_smul, map_sub, map_smul, h1, hI]
  have han : L (annihilOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) (aDom _ Φ)) =
      R (annihilOp (1 : ℂ) (aDom (1 : ℂ) Φ₁)) := by
    change L (annihilOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) Φ) = R (annihilOp (1 : ℂ) Φ₁)
    rw [annihilOp_eq_createOp_sub_antiFieldOp _ Φ, annihilOp_eq_createOp_sub_antiFieldOp (1 : ℂ) Φ₁,
      map_sub, map_sub]
    change L (createOp _ (cDom _ Φ)) - L (antiFieldOp _ Φ) =
      R (createOp 1 (cDom 1 Φ₁)) - R (antiFieldOp 1 Φ₁)
    rw [hcr, h1]
  have hL : ∀ x, L x = symFockDirectSumTensorEquiv x := fun _ ↦ rfl
  have hR : ∀ x, R x = HilbertTensor.tmul ℂ x (expVec u₂) := fun x ↦ by
    dsimp only [R]; rw [HilbertTensor.tmulLeft_apply]
  rw [hL, hR] at hcr han
  exact ⟨hcr, han⟩

private lemma directSumOneModeSqueezer_ops_inl_expVec (s : ℝ) (v₁ : ℂ) (u₂ : H')
    (Gdom : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain)
    (hG : Gdom.1 = directSumOneModeSqueezer (-s) (expVec (WithLp.toLp 2 (v₁, u₂)))) :
    let v_inl := WithLp.toLp 2 ((1 : ℂ), (0 : H'))
    let e : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain :=
      ⟨expVec (WithLp.toLp 2 (v₁, u₂)), expVec_mem_numberOpSqrt_domain _⟩
    directSumOneModeSqueezer s (annihilOp v_inl (aDom v_inl Gdom)) =
        ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp v_inl (aDom v_inl e) +
          (s : ℂ) • createOp v_inl (cDom v_inl e) ∧
      directSumOneModeSqueezer s (createOp v_inl (cDom v_inl Gdom)) =
        ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp v_inl (cDom v_inl e) +
          (s : ℂ) • annihilOp v_inl (aDom v_inl e) := by
  intro v_inl e
  let G₁ : (numberOpSqrt (H := ℂ)).domain :=
    ⟨oneModeSqueezer (-s) (expVec v₁),
      oneModeSqueezer_mem_numberOpSqrt_domain (-s) (expVec_mem_numberOpSqrt_domain v₁)⟩
  have hG_img : symFockDirectSumTensorEquiv Gdom.1 =
      HilbertTensor.tmul ℂ G₁.1 (expVec u₂) := by
    rw [hG, symFockDirectSumTensorEquiv_directSumOneModeSqueezer,
      symFockDirectSumTensorEquiv_expVec, HilbertTensor.congrIsometry_tmul,
      LinearIsometryEquiv.coe_refl, id_eq]
  have hGs := symFockDirectSumTensorEquiv_ops_inl_tmul u₂ Gdom G₁ hG_img
  let e₁ : (numberOpSqrt (H := ℂ)).domain := ⟨expVec v₁, expVec_mem_numberOpSqrt_domain v₁⟩
  have hG0 := symFockDirectSumTensorEquiv_ops_inl_tmul u₂ e e₁
    (symFockDirectSumTensorEquiv_expVec v₁ u₂)
  have ha1 : oneModeSqueezer s (annihilOp (1 : ℂ) (aDom (1 : ℂ) G₁)) =
      ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) (aDom (1 : ℂ) e₁) +
        (s : ℂ) • createOp (1 : ℂ) (cDom (1 : ℂ) e₁) := by
    have hsym : (⟨(oneModeSqueezer s).symm e₁.1,
        oneModeSqueezer_symm_mem_numberOpSqrt_domain s e₁.2⟩ : (annihilOp (1 : ℂ)).domain) =
        aDom (1 : ℂ) G₁ := Subtype.ext <| by
      change (oneModeSqueezer s).symm e₁.1 = G₁.1; simp [e₁, G₁, oneModeSqueezer_symm]
    have h := oneModeSqueezer_annihilOp_one s e₁; rw [hsym] at h; exact h
  have hc1 : oneModeSqueezer s (createOp (1 : ℂ) (cDom (1 : ℂ) G₁)) =
      ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp (1 : ℂ) (cDom (1 : ℂ) e₁) +
        (s : ℂ) • annihilOp (1 : ℂ) (aDom (1 : ℂ) e₁) := by
    have hsym : (⟨(oneModeSqueezer s).symm e₁.1,
        oneModeSqueezer_symm_mem_numberOpSqrt_domain s e₁.2⟩ : (createOp (1 : ℂ)).domain) =
        cDom (1 : ℂ) G₁ := Subtype.ext <| by
      change (oneModeSqueezer s).symm e₁.1 = G₁.1; simp [e₁, G₁, oneModeSqueezer_symm]
    have h := oneModeSqueezer_createOp_one s e₁; rw [hsym] at h; exact h
  refine ⟨symFockDirectSumTensorEquiv.injective ?_, symFockDirectSumTensorEquiv.injective ?_⟩
  · rw [symFockDirectSumTensorEquiv_directSumOneModeSqueezer, hGs.2,
      HilbertTensor.congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq, ha1,
      HilbertTensor.add_tmul, HilbertTensor.smul_tmul', HilbertTensor.smul_tmul',
      map_add, map_smul, map_smul, hG0.2, hG0.1]
  · rw [symFockDirectSumTensorEquiv_directSumOneModeSqueezer, hGs.1,
      HilbertTensor.congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq, hc1,
      HilbertTensor.add_tmul, HilbertTensor.smul_tmul', HilbertTensor.smul_tmul',
      map_add, map_smul, map_smul, hG0.1, hG0.2]

private lemma directSumOneModeSqueezer_ops_inl (s : ℝ)
    (Ψ : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain) :
    let v_inl := WithLp.toLp 2 ((1 : ℂ), (0 : H'))
    let Ψ' : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain :=
      ⟨(directSumOneModeSqueezer s).symm Ψ.1,
        directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩
    directSumOneModeSqueezer s (annihilOp v_inl (aDom v_inl Ψ')) =
        ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp v_inl (aDom v_inl Ψ) +
          (s : ℂ) • createOp v_inl (cDom v_inl Ψ) ∧
      directSumOneModeSqueezer s (createOp v_inl (cDom v_inl Ψ')) =
        ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp v_inl (cDom v_inl Ψ) +
          (s : ℂ) • annihilOp v_inl (aDom v_inl Ψ) := by
  intro v_inl Ψ'
  refine ⟨eq_of_forall_inner_expVec_right fun u ↦ ?_, eq_of_forall_inner_expVec_right fun u ↦ ?_⟩
  · let e : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain :=
      ⟨expVec (WithLp.toLp 2 (u.ofLp.1, u.ofLp.2)), expVec_mem_numberOpSqrt_domain _⟩
    let Gdom : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain :=
      ⟨directSumOneModeSqueezer (-s) e.1, directSumOneModeSqueezer_mem_numberOpSqrt_domain (-s) e.2⟩
    have hcG := (directSumOneModeSqueezer_ops_inl_expVec s u.ofLp.1 u.ofLp.2 Gdom rfl).2
    have h4 : ⟪Ψ.1, createOp v_inl (cDom v_inl e)⟫_ℂ = ⟪annihilOp v_inl (aDom v_inl Ψ), e.1⟫_ℂ :=
      (inner_aDom_eq_cDom v_inl Ψ e).symm
    have h5 : ⟪Ψ.1, annihilOp v_inl (aDom v_inl e)⟫_ℂ = ⟪createOp v_inl (cDom v_inl Ψ), e.1⟫_ℂ := by
      rw [← inner_conj_symm Ψ.1, inner_aDom_eq_cDom v_inl e Ψ, inner_conj_symm]
    calc ⟪directSumOneModeSqueezer s (annihilOp v_inl (aDom v_inl Ψ')), expVec u⟫_ℂ
        = ⟪annihilOp v_inl (aDom v_inl Ψ'), Gdom.1⟫_ℂ := by
            rw [(directSumOneModeSqueezer s).inner_map_eq_flip, directSumOneModeSqueezer_symm]
      _ = ⟪Ψ'.1, createOp v_inl (cDom v_inl Gdom)⟫_ℂ := inner_aDom_eq_cDom v_inl Ψ' Gdom
      _ = ⟪Ψ.1, directSumOneModeSqueezer s (createOp v_inl (cDom v_inl Gdom))⟫_ℂ := by
            dsimp only [Ψ']
            rw [← inner_conj_symm Ψ.1 (directSumOneModeSqueezer s _),
              (directSumOneModeSqueezer s).inner_map_eq_flip, inner_conj_symm]
      _ = ⟪((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp v_inl (aDom v_inl Ψ) +
            (s : ℂ) • createOp v_inl (cDom v_inl Ψ), expVec u⟫_ℂ := by
            rw [hcG, inner_add_right, inner_smul_right, inner_smul_right, h4, h5, inner_add_left,
              inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  · let e : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain :=
      ⟨expVec (WithLp.toLp 2 (u.ofLp.1, u.ofLp.2)), expVec_mem_numberOpSqrt_domain _⟩
    let Gdom : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain :=
      ⟨directSumOneModeSqueezer (-s) e.1, directSumOneModeSqueezer_mem_numberOpSqrt_domain (-s) e.2⟩
    have haG := (directSumOneModeSqueezer_ops_inl_expVec s u.ofLp.1 u.ofLp.2 Gdom rfl).1
    have h4 : ⟪Ψ.1, annihilOp v_inl (aDom v_inl e)⟫_ℂ = ⟪createOp v_inl (cDom v_inl Ψ), e.1⟫_ℂ := by
      rw [← inner_conj_symm Ψ.1, inner_aDom_eq_cDom v_inl e Ψ, inner_conj_symm]
    have h5 : ⟪Ψ.1, createOp v_inl (cDom v_inl e)⟫_ℂ = ⟪annihilOp v_inl (aDom v_inl Ψ), e.1⟫_ℂ :=
      (inner_aDom_eq_cDom v_inl Ψ e).symm
    calc ⟪directSumOneModeSqueezer s (createOp v_inl (cDom v_inl Ψ')), expVec u⟫_ℂ
        = ⟪createOp v_inl (cDom v_inl Ψ'), Gdom.1⟫_ℂ := by
            rw [(directSumOneModeSqueezer s).inner_map_eq_flip, directSumOneModeSqueezer_symm]
      _ = ⟪Ψ'.1, annihilOp v_inl (aDom v_inl Gdom)⟫_ℂ := by
            rw [← inner_conj_symm (createOp v_inl (cDom v_inl Ψ')),
              ← inner_aDom_eq_cDom v_inl Gdom Ψ', inner_conj_symm]
      _ = ⟪Ψ.1, directSumOneModeSqueezer s (annihilOp v_inl (aDom v_inl Gdom))⟫_ℂ := by
            dsimp only [Ψ']
            rw [← inner_conj_symm Ψ.1 (directSumOneModeSqueezer s _),
              (directSumOneModeSqueezer s).inner_map_eq_flip, inner_conj_symm]
      _ = ⟪((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • createOp v_inl (cDom v_inl Ψ) +
            (s : ℂ) • annihilOp v_inl (aDom v_inl Ψ), expVec u⟫_ℂ := by
            rw [haG, inner_add_right, inner_smul_right, inner_smul_right, h4, h5, inner_add_left,
              inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]

/-- **Bogoliubov conjugation of the active-mode annihilation operator** under
`directSumOneModeSqueezer`:
`U_s a(1, 0) U_s⁻¹ Ψ = √(1 + s²) a(1, 0) Ψ + s a^*(1, 0) Ψ`. -/
theorem directSumOneModeSqueezer_annihilOp_inl (s : ℝ)
    (Ψ : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain) :
    directSumOneModeSqueezer s (annihilOp (WithLp.toLp 2 ((1 : ℂ), (0 : H')))
      ⟨(directSumOneModeSqueezer s).symm Ψ.1,
        directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩) =
      ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
          annihilOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) Ψ +
        (s : ℂ) • createOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) Ψ :=
  (directSumOneModeSqueezer_ops_inl s Ψ).1

/-- **Bogoliubov conjugation of the active-mode creation operator** under
`directSumOneModeSqueezer`:
`U_s a^*(1, 0) U_s⁻¹ Ψ = √(1 + s²) a^*(1, 0) Ψ + s a(1, 0) Ψ`. -/
theorem directSumOneModeSqueezer_createOp_inl (s : ℝ)
    (Ψ : (numberOpSqrt (H := WithLp 2 (ℂ × H'))).domain) :
    directSumOneModeSqueezer s (createOp (WithLp.toLp 2 ((1 : ℂ), (0 : H')))
      ⟨(directSumOneModeSqueezer s).symm Ψ.1,
        directSumOneModeSqueezer_symm_mem_numberOpSqrt_domain s Ψ.2⟩) =
      ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
          createOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) Ψ +
        (s : ℂ) • annihilOp (WithLp.toLp 2 ((1 : ℂ), (0 : H'))) Ψ :=
  (directSumOneModeSqueezer_ops_inl s Ψ).2

end DirectSumSqueezer

section Witness

/-- Concrete non-vacuity witness for `directSumOneModeSqueezer` on `WithLp 2 (ℂ × ℂ)`:
at `s = 0` it fixes the vacuum, while at `s = 1` it acts nontrivially on both the vacuum and
coherent vectors orthogonal to the active mode with exact overlaps `2^(-1/4)` and `2^(-1/4) e`. -/
theorem directSumOneModeSqueezer_complex_witness :
    directSumOneModeSqueezer (H' := ℂ) 0 vacuum = vacuum ∧
      ⟪(vacuum : SymFock (WithLp 2 (ℂ × ℂ))),
          directSumOneModeSqueezer (H' := ℂ) 1 vacuum⟫_ℂ =
        (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ∧
      directSumOneModeSqueezer (H' := ℂ) 1 vacuum ≠ vacuum ∧
      ⟪expVec (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))),
          directSumOneModeSqueezer (H' := ℂ) 1
            (expVec (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))))⟫_ℂ =
        (((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp 1 : ℝ) : ℂ) ∧
      directSumOneModeSqueezer (H' := ℂ) 1
          (expVec (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)))) ≠
        expVec (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))) := by
  have hvac_inn : ⟪(vacuum : SymFock (WithLp 2 (ℂ × ℂ))),
      directSumOneModeSqueezer (H' := ℂ) 1 vacuum⟫_ℂ =
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
    rw [← symFockDirectSumTensorEquiv.inner_map_map, symFockDirectSumTensorEquiv_vacuum,
      symFockDirectSumTensorEquiv_directSumOneModeSqueezer, symFockDirectSumTensorEquiv_vacuum,
      HilbertTensor.congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq,
      HilbertTensor.inner_tmul, inner_vacuum_oneModeSqueezer_vacuum, inner_vacuum_self]; norm_num
  have hcoh_inn : ⟪expVec (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))),
      directSumOneModeSqueezer (H' := ℂ) 1
        (expVec (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))))⟫_ℂ =
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp 1 : ℝ) : ℂ) := by
    rw [← symFockDirectSumTensorEquiv.inner_map_map,
      symFockDirectSumTensorEquiv_directSumOneModeSqueezer, symFockDirectSumTensorEquiv_expVec,
      HilbertTensor.congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq, expVec_zero_vec,
      HilbertTensor.inner_tmul, inner_vacuum_oneModeSqueezer_vacuum, inner_expVec]; norm_num
  have hlt1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨by simp, hvac_inn, fun h ↦ ?_, hcoh_inn, fun h ↦ ?_⟩
  · rw [h, inner_vacuum_self] at hvac_inn
    have : (2 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := Complex.ofReal_injective hvac_inn.symm; linarith
  · rw [h, inner_expVec, WithLp.prod_inner_apply] at hcoh_inn; norm_num at hcoh_inn; linarith

end Witness

end SymmetricFock

end
