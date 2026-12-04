/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.KostantTriangular.TriangularSubalgebras
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.SerreWeylAut
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Serre

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flatness Intersection Lemma and Graded Positive Kostant Subrings

For an index set `B` with decidable equality and generalized Cartan matrix `A : Matrix B B ℤ`,
this module establishes the flatness intersection lemma for tensor squares inside `V ⊗[ℚ] V`
and constructs the `(B →₀ ℕ)`-graded integral positive Kostant subrings
`posKostantSubring A` and `posKostantExclSubring A i`.

## Main declarations

* `AlgebraicGeometry.Parahoric.tensorSubmoduleMap`,
  `AlgebraicGeometry.Parahoric.tensorSquare_inf_ratTensorSubspace`: flatness intersection lemma
  `(M ⊗_ℤ M) ∩ (W₁ ⊗_ℚ W₂) = (M ∩ W₁) ⊗_ℤ (M ∩ W₂)` inside `V ⊗[ℚ] V`.
* `AlgebraicGeometry.Parahoric.posKostantSubring`,
  `AlgebraicGeometry.Parahoric.posKostantExclSubring`: the positive Kostant subrings.
* `AlgebraicGeometry.Parahoric.posKostantDeg`,
  `AlgebraicGeometry.Parahoric.posKostantExclDeg`,
  `AlgebraicGeometry.Parahoric.isInternal_posKostantDeg`,
  `AlgebraicGeometry.Parahoric.isInternal_posKostantExclDeg`: internal `(B →₀ ℕ)`-gradings.
* `AlgebraicGeometry.Parahoric.posKostantExclDegIncl`,
  `AlgebraicGeometry.Parahoric.serreUEAProj`: canonical inclusion and UEA degree projection.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra

/-! ### 1. Flatness Intersection Lemma -/

section FlatIntersection

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Canonical `ℤ`-linear map from `M₁ ⊗[ℤ] M₂` into `V ⊗[ℚ] V` for `ℤ`-submodules
`M₁, M₂ ≤ V.restrictScalars ℤ`. -/
noncomputable def tensorSubmoduleMap (M₁ M₂ : Submodule ℤ V) :
    M₁ ⊗[ℤ] M₂ →ₗ[ℤ] V ⊗[ℚ] V :=
  (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ V V).symm.toLinearMap.comp
    (TensorProduct.map M₁.subtype M₂.subtype)

/-- Evaluation of `tensorSubmoduleMap` on a pure tensor. -/
@[simp]
theorem tensorSubmoduleMap_tmul (M₁ M₂ : Submodule ℤ V) (x : M₁) (y : M₂) :
    tensorSubmoduleMap M₁ M₂ (x ⊗ₜ[ℤ] y) = (x : V) ⊗ₜ[ℚ] (y : V) := by
  rw [tensorSubmoduleMap]
  rfl

/-- `tensorSubmoduleMap` is injective for any `ℤ`-submodules of a `ℚ`-vector space. -/
theorem tensorSubmoduleMap_injective (M₁ M₂ : Submodule ℤ V) :
    Function.Injective (tensorSubmoduleMap M₁ M₂) := by
  have : HasUniqueDiv V := .of_module_rat V
  have : HasUniqueDiv M₁ :=
    Function.Injective.hasUniqueDiv M₁.subtype.toAddMonoidHom Subtype.val_injective
  have : HasUniqueDiv M₂ :=
    Function.Injective.hasUniqueDiv M₂.subtype.toAddMonoidHom Subtype.val_injective
  refine (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ V V).symm.injective.comp ?_
  exact TensorProduct.map_injective_of_flat_flat' M₁.subtype M₂.subtype
    Subtype.val_injective Subtype.val_injective

/-- **Flatness intersection lemma**: inside `V ⊗[ℚ] V`, for a `ℤ`-submodule `M` and
`ℚ`-subspaces `W₁, W₂`, `(M ⊗_ℤ M) ∩ (W₁ ⊗_ℚ W₂) = (M ∩ W₁) ⊗_ℤ (M ∩ W₂)`. -/
theorem tensorSquare_inf_ratTensorSubspace (M : Submodule ℤ V) (W₁ W₂ : Submodule ℚ V) :
    LinearMap.range (tensorSubmoduleMap M M) ⊓
        (LinearMap.range (TensorProduct.map W₁.subtype W₂.subtype)).restrictScalars ℤ =
      LinearMap.range
        (tensorSubmoduleMap (M ⊓ W₁.restrictScalars ℤ) (M ⊓ W₂.restrictScalars ℤ)) := by
  apply le_antisymm
  · rintro z ⟨⟨t, rfl⟩, ⟨w, hwz⟩⟩
    let M₁' : Submodule ℤ M := (W₁.restrictScalars ℤ).comap M.subtype
    let M₂' : Submodule ℤ M := (W₂.restrictScalars ℤ).comap M.subtype
    let q₁ : M →ₗ[ℤ] V ⧸ W₁ := (W₁.mkQ.restrictScalars ℤ).comp M.subtype
    let q₂ : M →ₗ[ℤ] V ⧸ W₂ := (W₂.mkQ.restrictScalars ℤ).comp M.subtype
    have hker₁ : M₁' = LinearMap.ker q₁ := by
      ext ⟨x, hx⟩
      simp [M₁', q₁, Submodule.Quotient.mk_eq_zero]
    have hker₂ : M₂' = LinearMap.ker q₂ := by
      ext ⟨x, hx⟩
      simp [M₂', q₂, Submodule.Quotient.mk_eq_zero]
    let f₁ : (M ⧸ M₁') →ₗ[ℤ] V ⧸ W₁ := M₁'.liftQ q₁ hker₁.le
    let f₂ : (M ⧸ M₂') →ₗ[ℤ] V ⧸ W₂ := M₂'.liftQ q₂ hker₂.le
    have hf₁_inj : Function.Injective f₁ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ hker₁.ge]
    have hf₂_inj : Function.Injective f₂ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ hker₂.ge]
    have : HasUniqueDiv V := .of_module_rat V
    have : HasUniqueDiv (V ⧸ W₁) := .of_module_rat (V ⧸ W₁)
    have : HasUniqueDiv (V ⧸ W₂) := .of_module_rat (V ⧸ W₂)
    have : HasUniqueDiv M :=
      Function.Injective.hasUniqueDiv M.subtype.toAddMonoidHom Subtype.val_injective
    have : HasUniqueDiv M₁' :=
      Function.Injective.hasUniqueDiv M₁'.subtype.toAddMonoidHom Subtype.val_injective
    have : HasUniqueDiv (M ⧸ M₁') :=
      Function.Injective.hasUniqueDiv f₁.toAddMonoidHom hf₁_inj
    have : HasUniqueDiv (M ⧸ M₂') :=
      Function.Injective.hasUniqueDiv f₂.toAddMonoidHom hf₂_inj
    let vmap₁ : ((M ⧸ M₁') ⊗[ℤ] M) →ₗ[ℤ] (V ⧸ W₁) ⊗[ℚ] V :=
      (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (V ⧸ W₁) V).symm.toLinearMap.comp
        (TensorProduct.map f₁ M.subtype)
    have hvmap₁_inj : Function.Injective vmap₁ :=
      (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (V ⧸ W₁) V).symm.injective.comp
        (TensorProduct.map_injective_of_flat_flat' f₁ M.subtype hf₁_inj Subtype.val_injective)
    have hkill₁ : vmap₁ ((M₁'.mkQ.rTensor M) t) = 0 := by
      have hcomm : ∀ z : M ⊗[ℤ] M,
          vmap₁ ((M₁'.mkQ.rTensor M) z) =
            (W₁.mkQ.rTensor V) (tensorSubmoduleMap M M z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul x y =>
          simp [vmap₁, f₁, q₁, Submodule.mkQ_apply]
          rfl
        | add _ _ h1 h2 => simp only [map_add, h1, h2]
      rw [hcomm, ← hwz]
      clear hwz
      induction w using TensorProduct.inductionOn with
      | tmul w₁ w₂ =>
        have h0 : (Submodule.Quotient.mk (w₁ : V) : V ⧸ W₁) = 0 := by
          simp [Submodule.Quotient.mk_eq_zero]
        simp [h0]
      | add _ _ h1 h2 => simp [h1, h2]
    have ht_ker₁ : (M₁'.mkQ.rTensor M) t = 0 := hvmap₁_inj (hkill₁.trans (map_zero vmap₁).symm)
    have ht_range₁ : t ∈ LinearMap.range (M₁'.subtype.rTensor M) := by
      rw [← rTensor_mkQ M M₁', LinearMap.mem_ker]
      exact ht_ker₁
    obtain ⟨t₁, rfl⟩ := ht_range₁
    let vmap₂ : (M₁' ⊗[ℤ] (M ⧸ M₂')) →ₗ[ℤ] V ⊗[ℚ] (V ⧸ W₂) :=
      (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ V (V ⧸ W₂)).symm.toLinearMap.comp
        (TensorProduct.map (M.subtype.comp M₁'.subtype) f₂)
    have hvmap₂_inj : Function.Injective vmap₂ :=
      (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ V (V ⧸ W₂)).symm.injective.comp
        (TensorProduct.map_injective_of_flat_flat' _ f₂
          (Subtype.val_injective.comp Subtype.val_injective) hf₂_inj)
    have hkill₂ : vmap₂ ((M₂'.mkQ.lTensor M₁') t₁) = 0 := by
      have hcomm : ∀ z : M₁' ⊗[ℤ] M,
          vmap₂ ((M₂'.mkQ.lTensor M₁') z) =
            (W₂.mkQ.lTensor V) (tensorSubmoduleMap M M ((M₁'.subtype.rTensor M) z)) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul x y =>
          simp [vmap₂, f₂, q₂, Submodule.mkQ_apply]
          rfl
        | add _ _ h1 h2 => simp only [map_add, h1, h2]
      rw [hcomm, ← hwz]
      clear hwz
      induction w using TensorProduct.inductionOn with
      | tmul w₁ w₂ =>
        have h0 : (Submodule.Quotient.mk (w₂ : V) : V ⧸ W₂) = 0 := by
          simp [Submodule.Quotient.mk_eq_zero]
        simp [h0]
      | add _ _ h1 h2 => simp [h1, h2]
    have ht_ker₂ : (M₂'.mkQ.lTensor M₁') t₁ = 0 := hvmap₂_inj (hkill₂.trans (map_zero vmap₂).symm)
    have ht_range₂ : t₁ ∈ LinearMap.range (M₂'.subtype.lTensor M₁') := by
      rw [← lTensor_mkQ M₁' M₂', LinearMap.mem_ker]
      exact ht_ker₂
    obtain ⟨t₂, rfl⟩ := ht_range₂
    let e₁ : M₁' →ₗ[ℤ] ↥(M ⊓ W₁.restrictScalars ℤ) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let e₂ : M₂' →ₗ[ℤ] ↥(M ⊓ W₂.restrictScalars ℤ) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨TensorProduct.map e₁ e₂ t₂, ?_⟩
    clear hwz hkill₁ ht_ker₁ hkill₂ ht_ker₂
    induction t₂ using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  · rintro z ⟨t, rfl⟩
    let i₁ : ↥(M ⊓ W₁.restrictScalars ℤ) →ₗ[ℤ] M :=
      { toFun := fun x ↦ ⟨x.1, x.2.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let i₂ : ↥(M ⊓ W₂.restrictScalars ℤ) →ₗ[ℤ] M :=
      { toFun := fun x ↦ ⟨x.1, x.2.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨⟨TensorProduct.map i₁ i₂ t, ?_⟩, ?_⟩
    · induction t using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add _ _ h1 h2 => simp only [map_add, h1, h2]
    · induction t using TensorProduct.inductionOn with
      | tmul x y =>
        exact ⟨⟨x.1, x.2.2⟩ ⊗ₜ[ℚ] ⟨y.1, y.2.2⟩, rfl⟩
      | add _ _ h1 h2 =>
        rw [map_add]
        exact Submodule.add_mem _ h1 h2

end FlatIntersection

/-! ### 2. Graded Positive Kostant Subrings -/

section PositiveKostantSubring

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- The positive Kostant subring `serreKostantForm A ∩ U(serreNPlus A)` inside `SerreUEA A`. -/
noncomputable def posKostantSubring : Subring (SerreUEA A) :=
  TauCeti.serreKostantForm A ⊓
    (TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ (serreNPlus A)).toSubring

/-- Membership in `posKostantSubring A`. -/
@[simp]
theorem mem_posKostantSubring_iff {u : SerreUEA A} :
    u ∈ posKostantSubring A ↔
      u ∈ TauCeti.serreKostantForm A ∧
        u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ (serreNPlus A) :=
  Iff.rfl

/-- The positive Kostant subring excluding simple root `i`:
`serreKostantForm A ∩ U(serreNPlusExcluding A i)` inside `SerreUEA A`. -/
noncomputable def posKostantExclSubring (i : B) : Subring (SerreUEA A) :=
  TauCeti.serreKostantForm A ⊓
    (TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ
      (serreNPlusExcluding A i)).toSubring

/-- Membership in `posKostantExclSubring A i`. -/
@[simp]
theorem mem_posKostantExclSubring_iff (i : B) {u : SerreUEA A} :
    u ∈ posKostantExclSubring A i ↔
      u ∈ TauCeti.serreKostantForm A ∧
        u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ
          (serreNPlusExcluding A i) :=
  Iff.rfl

/-- Every element of `posKostantExclSubring A i` lies in `posKostantSubring A`. -/
theorem posKostantExclSubring_le (i : B) :
    posKostantExclSubring A i ≤ posKostantSubring A := by
  intro u ⟨huK, huE⟩
  refine ⟨huK, ?_⟩
  rw [envelopingSubalgebra_eq_adjoin] at huE ⊢
  exact Algebra.adjoin_mono
    (Set.image_mono (serreNPlusExcluding_le_serreNPlus A i)) huE

/-- The degree-`β` piece (`β : B →₀ ℕ`) of `posKostantSubring A`. -/
noncomputable def posKostantDeg (β : B →₀ ℕ) : Submodule ℤ (posKostantSubring A) :=
  Submodule.comap (posKostantSubring A).subtype.toAddMonoidHom.toIntLinearMap
    ((serreUEADeg A (natToIntRootDeg β)).restrictScalars ℤ)

/-- Membership in `posKostantDeg A β`. -/
@[simp]
theorem mem_posKostantDeg_iff (β : B →₀ ℕ) (x : posKostantSubring A) :
    x ∈ posKostantDeg A β ↔ (x : SerreUEA A) ∈ serreUEADeg A (natToIntRootDeg β) :=
  Iff.rfl

/-- The degree-`β` piece (`β : B →₀ ℕ`) of `posKostantExclSubring A i`. -/
noncomputable def posKostantExclDeg (i : B) (β : B →₀ ℕ) :
    Submodule ℤ (posKostantExclSubring A i) :=
  Submodule.comap (posKostantExclSubring A i).subtype.toAddMonoidHom.toIntLinearMap
    ((serreUEADeg A (natToIntRootDeg β)).restrictScalars ℤ)

/-- Membership in `posKostantExclDeg A i β`. -/
@[simp]
theorem mem_posKostantExclDeg_iff (i : B) (β : B →₀ ℕ) (x : posKostantExclSubring A i) :
    x ∈ posKostantExclDeg A i β ↔ (x : SerreUEA A) ∈ serreUEADeg A (natToIntRootDeg β) :=
  Iff.rfl

/-- Canonical inclusion of `posKostantExclDeg A i β` into `posKostantDeg A β`. -/
noncomputable def posKostantExclDegIncl (i : B) (β : B →₀ ℕ) :
    posKostantExclDeg A i β →ₗ[ℤ] posKostantDeg A β where
  toFun x := ⟨⟨(x.1 : SerreUEA A), posKostantExclSubring_le A i x.1.2⟩, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercion of `posKostantExclDegIncl`. -/
@[simp]
theorem coe_posKostantExclDegIncl (i : B) (β : B →₀ ℕ) (x : posKostantExclDeg A i β) :
    ((posKostantExclDegIncl A i β x : posKostantDeg A β) : SerreUEA A) = (x : SerreUEA A) := by
  rw [posKostantExclDegIncl]
  rfl

/-- `posKostantExclDegIncl` is injective. -/
theorem posKostantExclDegIncl_injective (i : B) (β : B →₀ ℕ) :
    Function.Injective (posKostantExclDegIncl A i β) := by
  intro x y h
  ext
  exact congrArg (fun z : posKostantDeg A β ↦ (z : SerreUEA A)) h

/-- Projection of `SerreUEA A` onto `serreUEADeg A γ`. -/
noncomputable def serreUEAProj (γ : B →₀ ℤ) : SerreUEA A →ₗ[ℚ] SerreUEA A :=
  { toFun := fun u ↦ (DirectSum.decompose (serreUEADeg A) u γ : SerreUEA A)
    map_add' := fun a b ↦ by
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    map_smul' := fun r a ↦ by
      rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, RingHom.id_apply] }

/-- Evaluation of `serreUEAProj A γ`. -/
theorem serreUEAProj_apply (γ : B →₀ ℤ) (u : SerreUEA A) :
    serreUEAProj A γ u = (DirectSum.decompose (serreUEADeg A) u γ : SerreUEA A) := by
  rw [serreUEAProj]
  rfl

/-- `serreUEAProj A γ` fixes elements of `serreUEADeg A γ`. -/
@[simp]
theorem serreUEAProj_of_mem {γ : B →₀ ℤ} {u : SerreUEA A} (hu : u ∈ serreUEADeg A γ) :
    serreUEAProj A γ u = u := by
  simp [serreUEAProj, DirectSum.decompose_of_mem_same (serreUEADeg A) hu]

/-- `serreUEAProj A γ` vanishes on `serreUEADeg A δ` when `δ ≠ γ`. -/
theorem serreUEAProj_of_mem_ne {γ δ : B →₀ ℤ} {u : SerreUEA A} (hu : u ∈ serreUEADeg A δ)
    (hne : δ ≠ γ) :
    serreUEAProj A γ u = 0 := by
  simp [serreUEAProj, DirectSum.decompose_of_mem_ne (serreUEADeg A) hu hne]

/-- The image of `serreUEAProj A γ` lies in `serreUEADeg A γ`. -/
theorem serreUEAProj_mem {γ : B →₀ ℤ} (u : SerreUEA A) :
    serreUEAProj A γ u ∈ serreUEADeg A γ :=
  (DirectSum.decompose (serreUEADeg A) u γ).property

private theorem serreUEAProj_mul_mem {S : Set (SerreUEA A)}
    (h0 : (0 : SerreUEA A) ∈ S) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {a b : SerreUEA A} (ha : ∀ γ, serreUEAProj A γ a ∈ S) (hb : ∀ γ, serreUEAProj A γ b ∈ S)
    (γ : B →₀ ℤ) :
    serreUEAProj A γ (a * b) ∈ S := by
  classical
  have hsum : serreUEAProj A γ (a * b) =
      ∑ γ₁ ∈ (DirectSum.decompose (serreUEADeg A) a).support,
        ∑ γ₂ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
          if γ₁ + γ₂ = γ then serreUEAProj A γ₁ a * serreUEAProj A γ₂ b else 0 := by
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose (serreUEADeg A) a,
        ← DirectSum.sum_support_decompose (serreUEADeg A) b,
        Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    have hmul' : (DirectSum.decompose (serreUEADeg A) a γ₁ : SerreUEA A) *
        (DirectSum.decompose (serreUEADeg A) b γ₂ : SerreUEA A) ∈ serreUEADeg A (γ₁ + γ₂) :=
      SetLike.GradedMul.mul_mem (DirectSum.decompose (serreUEADeg A) a γ₁).property
        (DirectSum.decompose (serreUEADeg A) b γ₂).property
    split_ifs with hEq
    · subst hEq; exact serreUEAProj_of_mem A hmul'
    · exact serreUEAProj_of_mem_ne A hmul' hEq
  rw [hsum]
  refine Finset.sum_induction _ (· ∈ S) (fun _ _ ha hb ↦ hadd _ ha _ hb) h0 fun γ₁ _ ↦
    Finset.sum_induction _ (· ∈ S) (fun _ _ ha hb ↦ hadd _ ha _ hb) h0 fun γ₂ _ ↦ ?_
  split_ifs
  · exact hmul _ (ha γ₁) _ (hb γ₂)
  · exact h0

/-- `TauCeti.serreKostantForm A` is `serreUEADeg A`-homogeneous. -/
theorem isHomogeneous_serreKostantForm :
    ∀ u ∈ TauCeti.serreKostantForm A, ∀ γ : B →₀ ℤ,
      serreUEAProj A γ u ∈ TauCeti.serreKostantForm A := by
  classical
  let H : Subring (SerreUEA A) :=
    { carrier := {u | ∀ γ : B →₀ ℤ, serreUEAProj A γ u ∈ TauCeti.serreKostantForm A}
      zero_mem' := fun γ ↦ by simp [(TauCeti.serreKostantForm A).zero_mem]
      one_mem' := fun γ ↦ by
        by_cases h0 : (0 : B →₀ ℤ) = γ
        · subst h0
          rw [serreUEAProj_of_mem A (SetLike.one_mem_graded (serreUEADeg A))]
          exact (TauCeti.serreKostantForm A).one_mem
        · rw [serreUEAProj_of_mem_ne A (SetLike.one_mem_graded (serreUEADeg A)) h0]
          exact (TauCeti.serreKostantForm A).zero_mem
      neg_mem' := fun {a} ha γ ↦ by
        rw [map_neg]; exact (TauCeti.serreKostantForm A).neg_mem (ha γ)
      add_mem' := fun {a b} ha hb γ ↦ by
        rw [map_add]; exact (TauCeti.serreKostantForm A).add_mem (ha γ) (hb γ)
      mul_mem' := fun {a b} ha hb γ ↦
        serreUEAProj_mul_mem A (TauCeti.serreKostantForm A).zero_mem
          (fun _ hx _ hy ↦ (TauCeti.serreKostantForm A).add_mem hx hy)
          (fun _ hx _ hy ↦ (TauCeti.serreKostantForm A).mul_mem hx hy) ha hb γ }
  have hle : TauCeti.serreKostantForm A ≤ H := by
    rw [TauCeti.serreKostantForm_def, TauCeti.UniversalEnvelopingAlgebra.kostantForm_le_iff]
    refine ⟨?_, ?_⟩
    · rintro (i | i) n γ
      · simp only [TauCeti.serreRootGenerator_inl]
        by_cases hEq : n • Finsupp.single i (1 : ℤ) = γ
        · subst hEq
          rw [serreUEAProj_of_mem A (dividedPower_serreE_mem_serreUEADeg A i n)]
          exact TauCeti.dividedPower_serreE_mem A i n
        · rw [serreUEAProj_of_mem_ne A (dividedPower_serreE_mem_serreUEADeg A i n) hEq]
          exact (TauCeti.serreKostantForm A).zero_mem
      · simp only [TauCeti.serreRootGenerator_inr]
        by_cases hEq : n • (-Finsupp.single i (1 : ℤ)) = γ
        · subst hEq
          rw [serreUEAProj_of_mem A (dividedPower_serreF_mem_serreUEADeg A i n)]
          exact TauCeti.dividedPower_serreF_mem A i n
        · rw [serreUEAProj_of_mem_ne A (dividedPower_serreF_mem_serreUEADeg A i n) hEq]
          exact (TauCeti.serreKostantForm A).zero_mem
    · intro i n γ
      by_cases h0 : (0 : B →₀ ℤ) = γ
      · subst h0
        rw [serreUEAProj_of_mem A (ringChoose_serreH_mem_serreUEADeg A i n)]
        exact TauCeti.ringChoose_serreH_mem A i n
      · rw [serreUEAProj_of_mem_ne A (ringChoose_serreH_mem_serreUEADeg A i n) h0]
        exact (TauCeti.serreKostantForm A).zero_mem
  exact fun u hu γ ↦ hle hu γ

/-- Enveloping subalgebra of a `serreLieDeg A`-homogeneous Lie subalgebra is
`serreUEADeg A`-homogeneous. -/
theorem isHomogeneous_envelopingSubalgebra_of_lieHomog
    (W : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A))
    (hW : ∀ x ∈ W, ∀ γ : B →₀ ℤ,
      (DirectSum.decompose (serreLieDeg A) x γ : Matrix.ToLieAlgebra ℚ A) ∈ W) :
    ∀ u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W, ∀ γ : B →₀ ℤ,
      serreUEAProj A γ u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W := by
  classical
  let E := TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W
  let H : Subalgebra ℚ (SerreUEA A) :=
    { carrier := {u | ∀ γ : B →₀ ℤ, serreUEAProj A γ u ∈ E}
      mul_mem' := fun {a b} ha hb γ ↦
        serreUEAProj_mul_mem A E.zero_mem (fun _ hx _ hy ↦ E.add_mem hx hy)
          (fun _ hx _ hy ↦ E.mul_mem hx hy) ha hb γ
      one_mem' := fun γ ↦ by
        by_cases h0 : (0 : B →₀ ℤ) = γ
        · subst h0; rw [serreUEAProj_of_mem A (SetLike.one_mem_graded _)]; exact E.one_mem
        · rw [serreUEAProj_of_mem_ne A (SetLike.one_mem_graded _) h0]; exact E.zero_mem
      add_mem' := fun {a b} ha hb γ ↦ by rw [map_add]; exact E.add_mem (ha γ) (hb γ)
      zero_mem' := fun γ ↦ by simp [E.zero_mem]
      algebraMap_mem' := fun r γ ↦ by
        by_cases h0 : (0 : B →₀ ℤ) = γ
        · subst h0
          rw [serreUEAProj_of_mem A (SetLike.algebraMap_mem_graded (serreUEADeg A) r)]
          exact E.algebraMap_mem r
        · rw [serreUEAProj_of_mem_ne A (SetLike.algebraMap_mem_graded (serreUEADeg A) r) h0]
          exact E.zero_mem }
  have hle : E ≤ H := by
    change TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W ≤ H
    rw [envelopingSubalgebra_eq_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩ γ
    have hsum : UniversalEnvelopingAlgebra.ι ℚ x =
        ∑ δ ∈ (DirectSum.decompose (serreLieDeg A) x).support,
          UniversalEnvelopingAlgebra.ι ℚ
            (DirectSum.decompose (serreLieDeg A) x δ : Matrix.ToLieAlgebra ℚ A) := by
      conv_lhs =>
        rw [← DirectSum.sum_support_decompose (serreLieDeg A) x, map_sum]
    rw [hsum, map_sum]
    refine E.sum_mem fun δ _ ↦ ?_
    have hmem : UniversalEnvelopingAlgebra.ι ℚ
        (DirectSum.decompose (serreLieDeg A) x δ : Matrix.ToLieAlgebra ℚ A) ∈ serreUEADeg A δ :=
      ι_mem_serreUEADeg A (DirectSum.decompose (serreLieDeg A) x δ).property
    by_cases hEq : δ = γ
    · subst hEq
      rw [serreUEAProj_of_mem A hmem]
      change UniversalEnvelopingAlgebra.ι ℚ _ ∈ E
      dsimp only [E]
      rw [envelopingSubalgebra_eq_adjoin]
      exact Algebra.subset_adjoin ⟨_, hW x hx δ, rfl⟩
    · rw [serreUEAProj_of_mem_ne A hmem hEq]
      exact E.zero_mem
  exact fun u hu γ ↦ hle hu γ

/-- `serreNPlus A` is `serreLieDeg A`-homogeneous. -/
theorem lie_decompose_mem_serreNPlus {x : Matrix.ToLieAlgebra ℚ A} (hx : x ∈ serreNPlus A)
    (γ : B →₀ ℤ) :
    (DirectSum.decompose (serreLieDeg A) x γ : Matrix.ToLieAlgebra ℚ A) ∈ serreNPlus A := by
  rw [← LieSubalgebra.mem_toSubmodule, serreNPlus_toSubmodule_eq_iSup] at hx ⊢
  by_cases hpos : IsPositiveRootDeg γ
  · exact Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem hpos
      (DirectSum.decompose (serreLieDeg A) x γ).property)
  · have h0 : ∀ y ∈ ⨆ δ : {δ : B →₀ ℤ // IsPositiveRootDeg δ}, serreLieDeg A δ.1,
        (DirectSum.decompose (serreLieDeg A) y γ : Matrix.ToLieAlgebra ℚ A) = 0 := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem δ z hz =>
        have hne : δ.1 ≠ γ := fun h ↦ hpos (h ▸ δ.2)
        rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) hz hne]
      | zero => simp
      | add _ _ _ _ h1 h2 =>
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, h1, h2, add_zero]
    rw [iSup_subtype] at h0
    rw [h0 x hx]
    exact zero_mem _

/-- `serreNPlusExcluding A i` is `serreLieDeg A`-homogeneous. -/
theorem lie_decompose_mem_serreNPlusExcluding (i : B) {x : Matrix.ToLieAlgebra ℚ A}
    (hx : x ∈ serreNPlusExcluding A i) (γ : B →₀ ℤ) :
    (DirectSum.decompose (serreLieDeg A) x γ : Matrix.ToLieAlgebra ℚ A) ∈
      serreNPlusExcluding A i := by
  rw [← LieSubalgebra.mem_toSubmodule, serreNPlusExcluding_toSubmodule_eq_iSup] at hx ⊢
  by_cases hpos : IsPositiveRootDegExcluding i γ
  · exact Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem hpos
      (DirectSum.decompose (serreLieDeg A) x γ).property)
  · have h0 : ∀ y ∈ ⨆ δ : {δ : B →₀ ℤ // IsPositiveRootDegExcluding i δ}, serreLieDeg A δ.1,
        (DirectSum.decompose (serreLieDeg A) y γ : Matrix.ToLieAlgebra ℚ A) = 0 := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem δ z hz =>
        have hne : δ.1 ≠ γ := fun h ↦ hpos (h ▸ δ.2)
        rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) hz hne]
      | zero => simp
      | add _ _ _ _ h1 h2 =>
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, h1, h2, add_zero]
    rw [iSup_subtype] at h0
    rw [h0 x hx]
    exact zero_mem _

/-- `envelopingSubalgebra ℚ (serreNPlus A)` is supported on nonnegative root degrees. -/
theorem envelopingSubalgebra_serreNPlus_le_iSup :
    (TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ (serreNPlus A)).toSubmodule ≤
      ⨆ β : B →₀ ℕ, serreUEADeg A (natToIntRootDeg β) := by
  change (TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ (serreNPlus A) :
      Set (SerreUEA A)) ⊆
    (⨆ β : B →₀ ℕ, serreUEADeg A (natToIntRootDeg β) : Submodule ℚ (SerreUEA A))
  rw [envelopingSubalgebra_eq_adjoin]
  intro u hu
  induction hu using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' : x ∈ (serreNPlus A).toSubmodule := hx
    rw [serreNPlus_toSubmodule_eq_iSup] at hx'
    clear hx
    induction hx' using Submodule.iSup_induction' with
    | mem γ z hz =>
      induction hz using Submodule.iSup_induction' with
      | mem hγ z hz =>
        obtain ⟨δ, _, rfl⟩ := (isPositiveRootDeg_iff_exists_nat γ).mp hγ
        exact Submodule.mem_iSup_of_mem δ (ι_mem_serreUEADeg A hz)
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | algebraMap r =>
    exact Submodule.mem_iSup_of_mem 0
      (by simpa only [natToIntRootDeg_zero] using SetLike.algebraMap_mem_graded (serreUEADeg A) r)
  | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul a b ha hu_b h1 h2 =>
    clear ha hu_b
    induction h1 using Submodule.iSup_induction' with
    | mem β₁ x hx =>
      induction h2 using Submodule.iSup_induction' with
      | mem β₂ y hy =>
        exact Submodule.mem_iSup_of_mem (β₁ + β₂)
          (by simpa only [natToIntRootDeg_add] using SetLike.mul_mem_graded hx hy)
      | zero => simp
      | add _ _ _ _ ha1 ha2 => rw [mul_add]; exact Submodule.add_mem _ ha1 ha2
    | zero => simp
    | add _ _ _ _ ha1 ha2 => rw [add_mul]; exact Submodule.add_mem _ ha1 ha2

/-- `serreUEAProj A γ` kills elements of `U(serreNPlus A)` when `γ` is not nonnegative. -/
theorem serreUEAProj_eq_zero_of_not_nat {u : SerreUEA A}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ (serreNPlus A))
    {γ : B →₀ ℤ} (hγ : ∀ β : B →₀ ℕ, natToIntRootDeg β ≠ γ) :
    serreUEAProj A γ u = 0 := by
  have hu' : u ∈ ⨆ β : B →₀ ℕ, serreUEADeg A (natToIntRootDeg β) :=
    envelopingSubalgebra_serreNPlus_le_iSup A hu
  clear hu
  induction hu' using Submodule.iSup_induction' with
  | mem β x hx => exact serreUEAProj_of_mem_ne A hx (hγ β)
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]

private theorem isInternal_of_homog_subring {S : Subring (SerreUEA A)}
    (hhomog : ∀ u ∈ S, ∀ γ : B →₀ ℤ, serreUEAProj A γ u ∈ S)
    (hsupp : ∀ u ∈ S, ∀ γ : B →₀ ℤ, (∀ β : B →₀ ℕ, natToIntRootDeg β ≠ γ) →
      serreUEAProj A γ u = 0) :
    DirectSum.IsInternal (fun β : B →₀ ℕ ↦
      Submodule.comap S.subtype.toAddMonoidHom.toIntLinearMap
        ((serreUEADeg A (natToIntRootDeg β)).restrictScalars ℤ)) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum β hβ
    have hsum' : (∑ δ ∈ s, (v δ : SerreUEA A)) = 0 := by
      simpa using congrArg S.subtype hsum
    have hproj := congrArg (serreUEAProj A (natToIntRootDeg β)) hsum'
    rw [map_sum, map_zero, Finset.sum_eq_single β] at hproj
    · have hmem : (v β : SerreUEA A) ∈ serreUEADeg A (natToIntRootDeg β) := hv β hβ
      rw [serreUEAProj_of_mem A hmem] at hproj
      exact Subtype.ext hproj
    · intro δ hδ hδβ
      exact serreUEAProj_of_mem_ne A (hv δ hδ) fun heq ↦ hδβ (natToIntRootDeg_injective heq)
    · intro habs; exact absurd hβ habs
  · rw [eq_top_iff]
    intro x _
    let f : (B →₀ ℤ) → S := fun γ ↦ ⟨serreUEAProj A γ x, hhomog x x.2 γ⟩
    have hdecomp : (x : SerreUEA A) =
        ∑ γ ∈ (DirectSum.decompose (serreUEADeg A) (x : SerreUEA A)).support,
          serreUEAProj A γ x :=
      (DirectSum.sum_support_decompose (serreUEADeg A) (x : SerreUEA A)).symm
    have hsplit : (x : SerreUEA A) =
        ∑ β ∈ (DirectSum.decompose (serreUEADeg A) (x : SerreUEA A)).support.preimage
            natToIntRootDeg (natToIntRootDeg_injective.injOn),
          serreUEAProj A (natToIntRootDeg β) x := by
      conv_lhs => rw [hdecomp]
      symm
      refine Finset.sum_preimage natToIntRootDeg _
        natToIntRootDeg_injective.injOn (serreUEAProj A · x) fun γ _ hnot ↦ ?_
      exact hsupp x x.2 γ fun β hβ ↦ hnot ⟨β, hβ⟩
    have hx_eq : x = ∑ β ∈ (DirectSum.decompose (serreUEADeg A) (x : SerreUEA A)).support.preimage
        natToIntRootDeg (natToIntRootDeg_injective.injOn), f (natToIntRootDeg β) := by
      ext
      simpa [f] using hsplit
    rw [hx_eq]
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    exact Submodule.mem_iSup_of_mem β (serreUEAProj_mem A x)

/-- `posKostantSubring A` is the internal direct sum of `posKostantDeg A`. -/
theorem isInternal_posKostantDeg : DirectSum.IsInternal (posKostantDeg A) := by
  refine isInternal_of_homog_subring A (fun u ⟨huK, huE⟩ γ ↦ ⟨?_, ?_⟩) (fun u ⟨_, huE⟩ γ hγ ↦ ?_)
  · exact isHomogeneous_serreKostantForm A u huK γ
  · exact isHomogeneous_envelopingSubalgebra_of_lieHomog A (serreNPlus A)
      (fun _ hx ↦ lie_decompose_mem_serreNPlus A hx) u huE γ
  · exact serreUEAProj_eq_zero_of_not_nat A huE hγ

/-- `posKostantExclSubring A i` is the internal direct sum of `posKostantExclDeg A i`. -/
theorem isInternal_posKostantExclDeg (i : B) : DirectSum.IsInternal (posKostantExclDeg A i) := by
  refine isInternal_of_homog_subring A (fun u ⟨huK, huE⟩ γ ↦ ⟨?_, ?_⟩) (fun u ⟨_, huE⟩ γ hγ ↦ ?_)
  · exact isHomogeneous_serreKostantForm A u huK γ
  · exact isHomogeneous_envelopingSubalgebra_of_lieHomog A (serreNPlusExcluding A i)
      (fun _ hx ↦ lie_decompose_mem_serreNPlusExcluding A i hx) u huE γ
  · refine serreUEAProj_eq_zero_of_not_nat A ?_ hγ
    rw [envelopingSubalgebra_eq_adjoin] at huE ⊢
    exact Algebra.adjoin_mono (Set.image_mono (serreNPlusExcluding_le_serreNPlus A i)) huE

/-- `posKostantDeg A` makes `posKostantSubring A` a `(B →₀ ℕ)`-graded monoid. -/
noncomputable instance instGradedMonoidPosKostantDeg :
    SetLike.GradedMonoid (posKostantDeg A) where
  one_mem := by
    rw [mem_posKostantDeg_iff, natToIntRootDeg_zero]
    exact SetLike.one_mem_graded (serreUEADeg A)
  mul_mem := fun {_ _ _ _} hx hy ↦ by
    rw [mem_posKostantDeg_iff, natToIntRootDeg_add]
    exact SetLike.mul_mem_graded hx hy

/-- `posKostantExclDeg A i` makes `posKostantExclSubring A i` a `(B →₀ ℕ)`-graded monoid. -/
noncomputable instance instGradedMonoidPosKostantExclDeg (i : B) :
    SetLike.GradedMonoid (posKostantExclDeg A i) where
  one_mem := by
    rw [mem_posKostantExclDeg_iff, natToIntRootDeg_zero]
    exact SetLike.one_mem_graded (serreUEADeg A)
  mul_mem := fun {_ _ _ _} hx hy ↦ by
    rw [mem_posKostantExclDeg_iff, natToIntRootDeg_add]
    exact SetLike.mul_mem_graded hx hy

end PositiveKostantSubring

end AlgebraicGeometry.Parahoric
