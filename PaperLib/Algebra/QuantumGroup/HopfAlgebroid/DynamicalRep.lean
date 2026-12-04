/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.QuantumGroup.HopfAlgebroid.Algebroid
public import PaperLib.Algebra.QuantumGroup.HopfAlgebroid.DiffOpAlgebra
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Dynamical Representations and Intertwiners of $\mathcal{H}$-Hopf Algebroids

This file establishes the dynamical tensor-product morphism
`DiffOpAlgebra.tensorHom : 𝒟_{H, V} ⊗̃ 𝒟_{H, U} →_H 𝒟_{H, V ⊗_R U}`, defines dynamical
representations (`DynamicalRep`), dynamical intertwiners (`DynamicalIntertwiner`), and Type I /
Type II dynamical intertwiners (`TypeIIntertwiner`, `TypeIIIntertwiner`), proves automatic
$M$-linearity and left moment-map intertwining for dynamical intertwiners, and provides concrete
nontrivial positive and negative witnesses.

## Main declarations

* `HopfAlgebroid.DiffOpAlgebra.pairMap`, `HopfAlgebroid.DiffOpAlgebra.tensorOp`,
  `HopfAlgebroid.DiffOpAlgebra.tensorHom`: the canonical $\mathcal{H}$-algebra morphism
  $\mathcal{D}_{H, V} \widetilde{\otimes} \mathcal{D}_{H, U} \to_{\mathcal{H}}
  \mathcal{D}_{H, V \otimes_R U}$ implementing the dynamical tensor product of operators.
* `HopfAlgebroid.DynamicalRep`: dynamical representation of an $\mathcal{H}$-algebra $A$ on a
  weight-graded module $V$, defined as an $\mathcal{H}$-algebra morphism $A \to_{\mathcal{H}}
  \mathcal{D}_{H, V}$.
* `HopfAlgebroid.DynamicalRep.trivial`, `HopfAlgebroid.DynamicalRep.tensor`: the trivial
  dynamical representation on $R$ and the dynamical tensor product of two dynamical representations
  of an $\mathcal{H}$-Hopf algebroid.
* `HopfAlgebroid.DynamicalIntertwiner`, `HopfAlgebroid.TypeIIntertwiner`,
  `HopfAlgebroid.TypeIIIntertwiner`: dynamical intertwiners and Type I / Type II vertex operators,
  together with `DynamicalIntertwiner.map_smul_M` and `DynamicalIntertwiner.intertwines_μL`.
* `HopfAlgebroid.exists_nontrivial_hHopfAlgebroid`, `HopfAlgebroid.exists_not_hAlgebra_shift`,
  `HopfAlgebroid.exists_nontrivial_dynamicalRep_and_intertwiners`,
  `HopfAlgebroid.exists_not_dynamicalIntertwiner`: concrete nontrivial positive and sharpness
  witnesses.
-/

open scoped DirectSum TensorProduct

@[expose] public section

namespace HopfAlgebroid

namespace DiffOpAlgebra

/-! ### Dynamical Tensor Product $\mathcal{D}_{H, V} \widetilde{\otimes} \mathcal{D}_{H, U}
\to_{\mathcal{H}} \mathcal{D}_{H, V \otimes_R U}$ -/

section DynamicalTensorOps

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]
  {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U]

/-- The shifted pairing `pairMap T δ (l ⊗ₜ v) (k ⊗ₜ u) = (T_δ(l) * k) ⊗ₜ (v ⊗ₜ u)`. -/
noncomputable def pairMap (T : Multiplicative W →* (M ≃ₐ[R] M)) (δ : W) :
    (M ⊗[R] V) →ₗ[R] (M ⊗[R] U) →ₗ[R] (M ⊗[R] (V ⊗[R] U)) :=
  TensorProduct.lift
    (LinearMap.mk₂ R
      (fun (l : M) (v : V) ↦
        TensorProduct.lift
          (LinearMap.mk₂ R
            (fun (k : M) (u : U) ↦ (shift T δ l * k) ⊗ₜ[R] (v ⊗ₜ[R] u))
            (fun k₁ k₂ u ↦ by rw [mul_add, TensorProduct.add_tmul])
            (fun r k u ↦ by rw [mul_smul_comm, TensorProduct.smul_tmul'])
            (fun k u₁ u₂ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
            (fun r k u ↦ by rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul])))
      (fun l₁ l₂ v ↦ by
        apply LinearMap.ext; intro y
        induction y using TensorProduct.inductionOn with
        | tmul k u => simp [map_add, add_mul, TensorProduct.add_tmul]
        | add y₁ y₂ h₁ h₂ =>
          simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂])
      (fun r l v ↦ by
        apply LinearMap.ext; intro y
        induction y using TensorProduct.inductionOn with
        | tmul k u => simp [map_smul, TensorProduct.smul_tmul']
        | add y₁ y₂ h₁ h₂ =>
          simp only [LinearMap.smul_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂])
      (fun l v₁ v₂ ↦ by
        apply LinearMap.ext; intro y
        induction y using TensorProduct.inductionOn with
        | tmul k u => simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
        | add y₁ y₂ h₁ h₂ =>
          simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂])
      (fun r l v ↦ by
        apply LinearMap.ext; intro y
        induction y using TensorProduct.inductionOn with
        | tmul k u =>
          change (shift T δ l * k) ⊗ₜ[R] ((r • v) ⊗ₜ[R] u) =
            r • ((shift T δ l * k) ⊗ₜ[R] (v ⊗ₜ[R] u))
          rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
        | add y₁ y₂ h₁ h₂ =>
          simp only [LinearMap.smul_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]))

omit [DecidableEq W] [WeightGraded R W V] [WeightGraded R W U] in
@[simp, grind =]
theorem pairMap_tmul (δ : W) (l k : M) (v : V) (u : U) :
    pairMap (R := R) (W := W) (M := M) (V := V) (U := U) T δ (l ⊗ₜ[R] v) (k ⊗ₜ[R] u) =
      (shift T δ l * k) ⊗ₜ[R] (v ⊗ₜ[R] u) := rfl

omit [DecidableEq W] [WeightGraded R W V] [WeightGraded R W U] in
theorem pairMap_smul_left (δ : W) (f : M) (x : M ⊗[R] V) (y : M ⊗[R] U) :
    pairMap T δ (f • x) y = shift T δ f • pairMap T δ x y := by
  induction x using TensorProduct.inductionOn with
  | tmul l v =>
    induction y using TensorProduct.inductionOn with
    | tmul k u =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, pairMap_tmul, map_mul, mul_assoc, pairMap_tmul,
        TensorProduct.smul_tmul', smul_eq_mul]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ =>
    rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, h₁, h₂]

omit [DecidableEq W] [WeightGraded R W V] [WeightGraded R W U] in
theorem pairMap_smul_right (δ : W) (f : M) (x : M ⊗[R] V) (y : M ⊗[R] U) :
    pairMap T δ x (f • y) = f • pairMap T δ x y := by
  induction x using TensorProduct.inductionOn with
  | tmul l v =>
    induction y using TensorProduct.inductionOn with
    | tmul k u =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, pairMap_tmul, mul_left_comm, pairMap_tmul,
        TensorProduct.smul_tmul', smul_eq_mul]
    | add y₁ y₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, h₁, h₂]

omit [DecidableEq W] [WeightGraded R W V] [WeightGraded R W U] in
theorem shiftMap_pairMap (η δ : W) (x : M ⊗[R] V) (y : M ⊗[R] U) :
    shiftMap T (V ⊗[R] U) η (pairMap T δ x y) =
      pairMap T δ (shiftMap T V η x) (shiftMap T U η y) := by
  induction x using TensorProduct.inductionOn with
  | tmul l v =>
    induction y using TensorProduct.inductionOn with
    | tmul k u =>
      simp only [pairMap_tmul, shiftMap_tmul, map_mul, ← shift_add_apply, add_comm η δ]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

theorem pairMap_mem_weightSpace (δ ω₁ ω₂ : W) {x : M ⊗[R] V} {y : M ⊗[R] U}
    (hx : x ∈ weightSpace R W M V ω₁) (hy : y ∈ weightSpace R W M U ω₂) :
    pairMap T δ x y ∈ weightSpace R W M (V ⊗[R] U) (ω₁ + ω₂) := by
  refine Submodule.span_induction
    (p := fun x _ ↦ pairMap T δ x y ∈ weightSpace R W M (V ⊗[R] U) (ω₁ + ω₂)) ?_ ?_ ?_ ?_
    (show x ∈ Submodule.span M _ from hx)
  · rintro _ ⟨v, hv, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ ↦ pairMap T δ ((1 : M) ⊗ₜ[R] v) y ∈
        weightSpace R W M (V ⊗[R] U) (ω₁ + ω₂)) ?_ ?_ ?_ ?_
      (show y ∈ Submodule.span M _ from hy)
    · rintro _ ⟨u, hu, rfl⟩
      rw [pairMap_tmul, map_one, mul_one]
      exact tmul_mem_weightSpace 1 (WeightGraded.tmul_mem_tensorWeight hv hu)
    · rw [map_zero]; exact zero_mem _
    · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
    · intro f y _ h; rw [pairMap_smul_right]; exact Submodule.smul_mem _ f h
  · simp
  · intro x₁ x₂ _ _ h₁ h₂; rw [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂
  · intro f x _ h; rw [pairMap_smul_left]; exact Submodule.smul_mem _ _ h

/-- The dynamical tensor product of two weight-shifting operators `L₁` and `L₂` with right-factor
weight shift parameter `δ`. -/
noncomputable def tensorOp (T : Multiplicative W →* (M ≃ₐ[R] M)) {δ₁ δ₂ : W} (δ : W)
    (L₁ : HomShift R W M V δ₁) (L₂ : HomShift R W M U δ₂) :
    HomShift R W M (V ⊗[R] U) (δ₁ + δ₂) :=
  let evalU (v : V) : U →ₗ[R] (M ⊗[R] (V ⊗[R] U)) :=
    (DirectSum.toModule R W (M ⊗[R] (V ⊗[R] U)) fun ω₂ ↦
      { toFun := fun u₂ ↦
          pairMap T (ω₂ + δ) (L₁.toLinearMap ((1 : M) ⊗ₜ[R] v))
            (L₂.toLinearMap ((1 : M) ⊗ₜ[R] u₂.1))
        map_add' := fun a b ↦ by
          rw [Submodule.coe_add, TensorProduct.tmul_add, map_add, map_add]
        map_smul' := fun r a ↦ by
          have hr : (1 : M) ⊗ₜ[R] (r • a : WeightGraded.weight (R := R) (W := W) (V := U) ω₂).1 =
              algebraMap R M r • ((1 : M) ⊗ₜ[R] a.1) := by
            rw [Submodule.coe_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
          change pairMap T (ω₂ + δ) (L₁.toLinearMap ((1 : M) ⊗ₜ[R] v))
              (L₂.toLinearMap ((1 : M) ⊗ₜ[R] (r • a).1)) =
            r • pairMap T (ω₂ + δ) (L₁.toLinearMap ((1 : M) ⊗ₜ[R] v))
              (L₂.toLinearMap ((1 : M) ⊗ₜ[R] a.1))
          rw [hr, map_smul, pairMap_smul_right, algebraMap_smul] }).comp
      (WeightGraded.decompose R W U).toLinearMap
  have hevalU : ∀ (v : V) {ω₂ : W} {u : U},
      u ∈ WeightGraded.weight (R := R) (W := W) (V := U) ω₂ →
      evalU v u = pairMap T (ω₂ + δ) (L₁.toLinearMap ((1 : M) ⊗ₜ[R] v))
        (L₂.toLinearMap ((1 : M) ⊗ₜ[R] u)) := by
    intro v ω₂ u hu
    simp only [evalU, LinearMap.comp_apply, LinearEquiv.coe_coe, WeightGraded.decompose_of_mem hu,
      DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
  let liftVU : (V ⊗[R] U) →ₗ[R] (M ⊗[R] (V ⊗[R] U)) :=
    TensorProduct.lift
      (LinearMap.mk₂ R
        (fun (v : V) (u : U) ↦ evalU v u)
        (fun v₁ v₂ u ↦ by
          refine WeightGraded.induction_on R W
            (P := fun u ↦ evalU (v₁ + v₂) u = evalU v₁ u + evalU v₂ u)
            (by simp) ?_ (fun u₁ u₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; abel_nf) u
          intro ω₂ u hu
          rw [hevalU _ hu, hevalU _ hu, hevalU _ hu, TensorProduct.tmul_add, map_add, map_add,
            LinearMap.add_apply])
        (fun r v u ↦ by
          refine WeightGraded.induction_on R W
            (P := fun u ↦ evalU (r • v) u = r • evalU v u)
            (by simp) ?_ (fun u₁ u₂ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂]) u
          intro ω₂ u hu
          have hr : (1 : M) ⊗ₜ[R] (r • v) = algebraMap R M r • ((1 : M) ⊗ₜ[R] v) := by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
              Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
          rw [hevalU _ hu, hevalU _ hu, hr, map_smul, pairMap_smul_left, AlgEquiv.commutes,
            algebraMap_smul])
        (fun v u₁ u₂ ↦ map_add (evalU v) u₁ u₂)
        (fun r v u ↦ map_smul (evalU v) r u))
  let toR : (M ⊗[R] (V ⊗[R] U)) →ₗ[R] (M ⊗[R] (V ⊗[R] U)) :=
    TensorProduct.lift
      (LinearMap.mk₂ R
        (fun (g : M) (vu : V ⊗[R] U) ↦ g • liftVU vu)
        (fun g₁ g₂ vu ↦ add_smul g₁ g₂ _)
        (fun r g vu ↦ by rw [Algebra.smul_def, mul_smul, algebraMap_smul])
        (fun g vu₁ vu₂ ↦ by rw [map_add, smul_add])
        (fun r g vu ↦ by rw [map_smul, smul_comm]))
  have htmul : ∀ (g : M) {v : V} {ω₂ : W} {u : U},
      u ∈ WeightGraded.weight (R := R) (W := W) (V := U) ω₂ →
      toR (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
        g • pairMap T (ω₂ + δ) (L₁.toLinearMap ((1 : M) ⊗ₜ[R] v))
          (L₂.toLinearMap ((1 : M) ⊗ₜ[R] u)) := by
    intro g v ω₂ u hu
    simp only [toR, liftVU, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    rw [hevalU v hu]
  have hsmul : ∀ (h : M) (x : M ⊗[R] (V ⊗[R] U)), toR (h • x) = h • toR x := by
    intro h x
    induction x using TensorProduct.inductionOn with
    | tmul g vu =>
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      simp only [toR, TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_smul]
    | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  { toLinearMap :=
      { toFun := toR
        map_add' := map_add toR
        map_smul' := hsmul }
    maps_weight := fun ω x hx ↦ by
      refine Submodule.span_induction
        (p := fun y _ ↦ toR y ∈ weightSpace R W M (V ⊗[R] U) (ω + (δ₁ + δ₂))) ?_ ?_ ?_ ?_
        (show x ∈ Submodule.span M _ from hx)
      · rintro _ ⟨vu, hvu, rfl⟩
        refine Submodule.span_induction
          (p := fun z _ ↦ toR ((1 : M) ⊗ₜ[R] z) ∈
            weightSpace R W M (V ⊗[R] U) (ω + (δ₁ + δ₂))) ?_ ?_ ?_ ?_
          (show vu ∈ Submodule.span R _ from hvu)
        · rintro _ ⟨ω₁, ω₂, v, u, rfl, hv, hu, rfl⟩
          rw [htmul 1 hu, one_smul]
          have hmem := pairMap_mem_weightSpace (T := T) (ω₂ + δ) (ω₁ + δ₁) (ω₂ + δ₂)
            (L₁.maps_weight ω₁ _ (tmul_mem_weightSpace 1 hv))
            (L₂.maps_weight ω₂ _ (tmul_mem_weightSpace 1 hu))
          have hEq : (ω₁ + δ₁) + (ω₂ + δ₂) = (ω₁ + ω₂) + (δ₁ + δ₂) := by abel
          exact hEq ▸ hmem
        · rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
        · intro a b _ _ ha hb; rw [TensorProduct.tmul_add, map_add]; exact add_mem ha hb
        · intro r a _ ha
          rw [TensorProduct.tmul_smul, map_smul, ← algebraMap_smul M r]
          exact Submodule.smul_mem _ _ ha
      · rw [map_zero]; exact zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro h a _ ha; rw [hsmul]; exact Submodule.smul_mem _ h ha }

theorem tensorOp_tmul {δ₁ δ₂ : W} (δ : W)
    (L₁ : HomShift R W M V δ₁) (L₂ : HomShift R W M U δ₂)
    (g : M) (v : V) {ω₂ : W} {u : U}
    (hu : u ∈ WeightGraded.weight (R := R) (W := W) (V := U) ω₂) :
    (tensorOp T δ L₁ L₂).toLinearMap (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
      g • pairMap T (ω₂ + δ) (L₁.toLinearMap ((1 : M) ⊗ₜ[R] v))
        (L₂.toLinearMap ((1 : M) ⊗ₜ[R] u)) := by
  change (tensorOp T δ L₁ L₂).toLinearMap.toFun (g ⊗ₜ[R] (v ⊗ₜ[R] u)) = _
  dsimp only [tensorOp]
  simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, WeightGraded.decompose_of_mem hu, DirectSum.toModule_lof,
    LinearMap.coe_mk, AddHom.coe_mk]

private theorem tensorOp_pairMap {δ₁ δ₂ : W} (δ η ω₂ : W)
    (L₁ : HomShift R W M V δ₁) (L₂ : HomShift R W M U δ₂)
    (x : M ⊗[R] V) {y : M ⊗[R] U} (hy : y ∈ weightSpace R W M U ω₂) :
    (tensorOp T δ L₁ L₂).toLinearMap (pairMap T η x y) =
      pairMap T (ω₂ + δ) (L₁.toLinearMap (shiftMap T V (η - (ω₂ + δ)) x))
        (L₂.toLinearMap y) := by
  induction x using TensorProduct.inductionOn with
  | tmul l v =>
    refine Submodule.span_induction
      (p := fun y _ ↦ (tensorOp T δ L₁ L₂).toLinearMap (pairMap T η (l ⊗ₜ[R] v) y) =
        pairMap T (ω₂ + δ) (L₁.toLinearMap (shiftMap T V (η - (ω₂ + δ)) (l ⊗ₜ[R] v)))
          (L₂.toLinearMap y)) ?_ ?_ ?_ ?_ (show y ∈ Submodule.span M _ from hy)
    · rintro _ ⟨u, hu, rfl⟩
      rw [pairMap_tmul, mul_one, tensorOp_tmul δ L₁ L₂ _ v hu, shiftMap_tmul]
      have hl : shift T (η - (ω₂ + δ)) l ⊗ₜ[R] v =
          shift T (η - (ω₂ + δ)) l • ((1 : M) ⊗ₜ[R] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hl, map_smul, pairMap_smul_left, ← shift_add_apply, add_sub_cancel]
    · simp
    · intro y₁ y₂ _ _ h₁ h₂; simp only [map_add, h₁, h₂]
    · intro f y _ h; simp only [pairMap_smul_right, map_smul, h]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

end DynamicalTensorOps

section FieldTensor

variable {R : Type*} [CommRing R] {M : Type*} [Field M] [Algebra R M]
  {V : Type*} [AddCommGroup V] [Module R V]
  {U : Type*} [AddCommGroup U] [Module R U]

/-- Over a base field `M`, nontriviality of `M ⊗[R] V` and `M ⊗[R] U` implies nontriviality of
`M ⊗[R] (V ⊗[R] U)`. -/
instance instNontrivialTensor [Nontrivial (M ⊗[R] V)] [Nontrivial (M ⊗[R] U)] :
    Nontrivial (M ⊗[R] (V ⊗[R] U)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M ⊗[R] V)
  obtain ⟨y, hy⟩ := exists_ne (0 : M ⊗[R] U)
  let bV := Module.Basis.ofVectorSpace M (M ⊗[R] V)
  let bU := Module.Basis.ofVectorSpace M (M ⊗[R] U)
  obtain ⟨i, hi⟩ : ∃ i, bV.repr x i ≠ 0 := by
    by_contra h; push Not at h
    exact hx (bV.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
  obtain ⟨j, hj⟩ : ∃ j, bU.repr y j ≠ 0 := by
    by_contra h; push Not at h
    exact hy (bU.repr.injective (Finsupp.ext fun j ↦ by simpa using h j))
  let ψ : (M ⊗[R] (V ⊗[R] U)) →ₗ[R] M :=
    TensorProduct.lift
      (LinearMap.mk₂ R
        (fun (g : M) (vu : V ⊗[R] U) ↦
          TensorProduct.lift
            (LinearMap.mk₂ R
              (fun (v : V) (u : U) ↦ g * bV.coord i ((1 : M) ⊗ₜ[R] v) *
                bU.coord j ((1 : M) ⊗ₜ[R] u))
              (fun v₁ v₂ u ↦ by rw [TensorProduct.tmul_add, map_add, mul_add, add_mul])
              (fun r v u ↦ by
                have hr : (1 : M) ⊗ₜ[R] (r • v) = algebraMap R M r • ((1 : M) ⊗ₜ[R] v) := by
                  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
                    Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
                rw [hr, LinearMap.map_smul, smul_eq_mul, Algebra.smul_def]
                ring)
              (fun v u₁ u₂ ↦ by rw [TensorProduct.tmul_add, map_add, mul_add])
              (fun r v u ↦ by
                have hr : (1 : M) ⊗ₜ[R] (r • u) = algebraMap R M r • ((1 : M) ⊗ₜ[R] u) := by
                  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
                    Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
                rw [hr, LinearMap.map_smul, smul_eq_mul, Algebra.smul_def]
                ring))
            vu)
        (fun g₁ g₂ vu ↦ by
          induction vu using TensorProduct.inductionOn with
          | tmul v u => simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]; ring
          | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring)
        (fun r g vu ↦ by
          induction vu using TensorProduct.inductionOn with
          | tmul v u =>
            simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, Algebra.smul_def]
            ring
          | add a b ha hb => rw [map_add, map_add, smul_add, ha, hb])
        (fun g vu₁ vu₂ ↦ map_add _ vu₁ vu₂)
        (fun r g vu ↦ map_smul _ r vu))
  let pair0 : (M ⊗[R] V) →ₗ[R] (M ⊗[R] U) →ₗ[R] (M ⊗[R] (V ⊗[R] U)) :=
    pairMap (R := R) (W := Unit) (M := M) (V := V) (U := U) 1 0
  have hψ : ∀ (a : M ⊗[R] V) (b : M ⊗[R] U),
      ψ (pair0 a b) = bV.coord i a * bU.coord j b := by
    intro a b
    induction a using TensorProduct.inductionOn with
    | tmul l v =>
      induction b using TensorProduct.inductionOn with
      | tmul k u =>
        simp only [pair0, pairMap_tmul, shift_zero, AlgEquiv.one_apply, ψ, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply]
        have hl : l ⊗ₜ[R] v = l • ((1 : M) ⊗ₜ[R] v) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hk : k ⊗ₜ[R] u = k • ((1 : M) ⊗ₜ[R] u) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hl, hk, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, map_add, mul_add, h₁, h₂]
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, add_mul, h₁, h₂]
  refine ⟨⟨pair0 x y, 0, fun h0 ↦ ?_⟩⟩
  have hval : ψ (pair0 x y) = 0 := by rw [h0, map_zero]
  rw [hψ, Module.Basis.coord_apply, Module.Basis.coord_apply] at hval
  exact mul_ne_zero hi hj hval

end FieldTensor

/-- `R`-bilinear pairing on `(α, γ)`- and `(γ, β)`-graded difference operators inducing the
dynamical tensor product `𝒟_{H, V} ⊗̃ 𝒟_{H, U} → 𝒟_{H, V ⊗_R U}`. -/
noncomputable def tensorBilin (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
    (U : Type*) [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)]
    (α γ β : W) :
    GradeR R W M T (DiffOpAlgebra R W M T V) α γ →ₗ[R]
      GradeL R W M T (DiffOpAlgebra R W M T U) γ β →ₗ[R]
        DiffOpAlgebra R W M T (V ⊗[R] U) :=
  LinearMap.mk₂ R
    (fun (X : GradeR R W M T (DiffOpAlgebra R W M T V) α γ)
         (Y : GradeL R W M T (DiffOpAlgebra R W M T U) γ β) ↦
      single (T := T) α β (HomShift.cast (by abel)
        (tensorOp T (γ - β) (X.val.coeff α γ) (Y.val.coeff γ β))))
    (fun X₁ X₂ Y ↦ by
      rw [← single_add]; congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul g vu =>
        induction vu using TensorProduct.inductionOn with
        | tmul v u =>
          refine WeightGraded.induction_on R W
            (P := fun u ↦ (tensorOp T (γ - β) ((X₁ + X₂).val.coeff α γ)
              (Y.val.coeff γ β)).toLinearMap (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
              (tensorOp T (γ - β) (X₁.val.coeff α γ) (Y.val.coeff γ β)).toLinearMap
                (g ⊗ₜ[R] (v ⊗ₜ[R] u)) +
              (tensorOp T (γ - β) (X₂.val.coeff α γ) (Y.val.coeff γ β)).toLinearMap
                (g ⊗ₜ[R] (v ⊗ₜ[R] u)))
            (by simp) ?_
            (fun u₁ u₂ h₁ h₂ ↦ by
              simp only [TensorProduct.tmul_add, map_add, h₁, h₂]; abel_nf) u
          intro ω₂ u hu
          simp only [tensorOp_tmul _ _ _ g v hu]
          have hcoeff : (X₁ + X₂).val.coeff α γ = X₁.val.coeff α γ + X₂.val.coeff α γ := rfl
          rw [hcoeff, HomShift.toLinearMap_add, LinearMap.add_apply, map_add,
            LinearMap.add_apply, smul_add]
        | add a b ha hb =>
          simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_add,
            LinearMap.add_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
          rw [ha, hb]
      | add a b ha hb =>
        simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_add,
          LinearMap.add_apply, map_add] at ha hb ⊢
        rw [ha, hb])
    (fun r X Y ↦ by
      rw [← single_smul]; congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul g vu =>
        induction vu using TensorProduct.inductionOn with
        | tmul v u =>
          refine WeightGraded.induction_on R W
            (P := fun u ↦ (tensorOp T (γ - β) ((r • X).val.coeff α γ)
              (Y.val.coeff γ β)).toLinearMap (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
              algebraMap R M r •
                (tensorOp T (γ - β) (X.val.coeff α γ) (Y.val.coeff γ β)).toLinearMap
                  (g ⊗ₜ[R] (v ⊗ₜ[R] u)))
            (by simp) ?_
            (fun u₁ u₂ h₁ h₂ ↦ by
              simp only [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]) u
          intro ω₂ u hu
          simp only [tensorOp_tmul _ _ _ g v hu]
          have hcoeff : (r • X).val.coeff α γ = r • X.val.coeff α γ := rfl
          rw [hcoeff, HomShift.toLinearMap_smul_R, LinearMap.smul_apply, pairMap_smul_left,
            AlgEquiv.commutes, smul_comm]
        | add a b ha hb =>
          simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_R,
            LinearMap.smul_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
          rw [ha, hb]
      | add a b ha hb =>
        simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_R,
          LinearMap.smul_apply, map_add] at ha hb ⊢
        rw [ha, hb])
    (fun X Y₁ Y₂ ↦ by
      rw [← single_add]; congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul g vu =>
        induction vu using TensorProduct.inductionOn with
        | tmul v u =>
          refine WeightGraded.induction_on R W
            (P := fun u ↦ (tensorOp T (γ - β) (X.val.coeff α γ)
              ((Y₁ + Y₂).val.coeff γ β)).toLinearMap (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
              (tensorOp T (γ - β) (X.val.coeff α γ) (Y₁.val.coeff γ β)).toLinearMap
                (g ⊗ₜ[R] (v ⊗ₜ[R] u)) +
              (tensorOp T (γ - β) (X.val.coeff α γ) (Y₂.val.coeff γ β)).toLinearMap
                (g ⊗ₜ[R] (v ⊗ₜ[R] u)))
            (by simp) ?_
            (fun u₁ u₂ h₁ h₂ ↦ by
              simp only [TensorProduct.tmul_add, map_add, h₁, h₂]; abel_nf) u
          intro ω₂ u hu
          simp only [tensorOp_tmul _ _ _ g v hu]
          have hcoeff : (Y₁ + Y₂).val.coeff γ β = Y₁.val.coeff γ β + Y₂.val.coeff γ β := rfl
          rw [hcoeff, HomShift.toLinearMap_add, LinearMap.add_apply, map_add, smul_add]
        | add a b ha hb =>
          simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_add,
            LinearMap.add_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
          rw [ha, hb]
      | add a b ha hb =>
        simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_add,
          LinearMap.add_apply, map_add] at ha hb ⊢
        rw [ha, hb])
    (fun r X Y ↦ by
      rw [← single_smul]; congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul g vu =>
        induction vu using TensorProduct.inductionOn with
        | tmul v u =>
          refine WeightGraded.induction_on R W
            (P := fun u ↦ (tensorOp T (γ - β) (X.val.coeff α γ)
              ((r • Y).val.coeff γ β)).toLinearMap (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
              algebraMap R M r •
                (tensorOp T (γ - β) (X.val.coeff α γ) (Y.val.coeff γ β)).toLinearMap
                  (g ⊗ₜ[R] (v ⊗ₜ[R] u)))
            (by simp) ?_
            (fun u₁ u₂ h₁ h₂ ↦ by
              simp only [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]) u
          intro ω₂ u hu
          simp only [tensorOp_tmul _ _ _ g v hu]
          have hcoeff : (r • Y).val.coeff γ β = r • Y.val.coeff γ β := rfl
          rw [hcoeff, HomShift.toLinearMap_smul_R, LinearMap.smul_apply, pairMap_smul_right,
            smul_comm]
        | add a b ha hb =>
          simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_R,
            LinearMap.smul_apply, TensorProduct.tmul_add, map_add] at ha hb ⊢
          rw [ha, hb]
      | add a b ha hb =>
        simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_R,
          LinearMap.smul_apply, map_add] at ha hb ⊢
        rw [ha, hb])

/-- Middle `M`-linearity (`μ_r` vs `μ_l` balancing) of `tensorBilin`. -/
theorem tensorLinear_balanced {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
    {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)]
    (α γ β : W) (f : M) (X : GradeR R W M T (DiffOpAlgebra R W M T V) α γ)
    (Y : GradeL R W M T (DiffOpAlgebra R W M T U) γ β) :
    tensorBilin R W M T V U α γ β (f • X) Y = tensorBilin R W M T V U α γ β X (f • Y) := by
  have hXmem : X.val ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α γ := X.property
  have hYmem : Y.val ∈ grade (R := R) (W := W) (M := M) (T := T) (V := U) γ β := Y.property
  obtain ⟨L₁, hL₁⟩ := (mem_grade_iff α γ X.val).mp hXmem
  obtain ⟨L₂, hL₂⟩ := (mem_grade_iff γ β Y.val).mp hYmem
  have hsmulX : (f • X).val = μR (R := R) (W := W) (M := M) (T := T) (V := V) f * X.val := rfl
  have hsmulY : (f • Y).val = μL (R := R) (W := W) (M := M) (T := T) (V := U) f * Y.val := rfl
  have hcX : (f • X).val.coeff α γ = f • L₁ := by
    have hmul : (f • X).val = single (T := T) α γ (f • L₁) := by
      rw [hsmulX, hL₁, μR_apply, single_mul_single]
      apply single_eq_single_of_eq (zero_add α) (zero_add γ)
      ext w; simp
    rw [hmul, coeff_single_same]
  have hcY : (f • Y).val.coeff γ β =
      HomShift.cast (zero_add (γ - β)) ((HomShift.μLEnd T f).comp L₂) := by
    have hmul : (f • Y).val =
        single (T := T) γ β (HomShift.cast (zero_add (γ - β)) ((HomShift.μLEnd T f).comp L₂)) := by
      rw [hsmulY, hL₂, μL_apply, single_mul_single]
      apply single_eq_single_of_eq (zero_add γ) (zero_add β)
      ext w; simp
    rw [hmul, coeff_single_same]
  have hX0 : X.val.coeff α γ = L₁ := by rw [hL₁, coeff_single_same]
  have hY0 : Y.val.coeff γ β = L₂ := by rw [hL₂, coeff_single_same]
  dsimp only [tensorBilin]
  simp only [LinearMap.mk₂_apply, hcX, hcY, hX0, hY0]
  congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
  induction z using TensorProduct.inductionOn with
  | tmul g vu =>
    induction vu using TensorProduct.inductionOn with
    | tmul v u =>
      refine WeightGraded.induction_on R W
        (P := fun u ↦ (tensorOp T (γ - β) (f • L₁) L₂).toLinearMap (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
          (tensorOp T (γ - β) L₁
            (HomShift.cast (zero_add (γ - β)) ((HomShift.μLEnd T f).comp L₂))).toLinearMap
            (g ⊗ₜ[R] (v ⊗ₜ[R] u)))
        (by simp) ?_
        (fun u₁ u₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]) u
      intro ω₂ u hu
      simp only [tensorOp_tmul _ _ _ g v hu, HomShift.toLinearMap_cast,
        HomShift.toLinearMap_smul_M, LinearMap.smul_apply, HomShift.toLinearMap_comp,
        LinearMap.comp_apply, pairMap_smul_left]
      rw [HomShift.μLEnd_apply_of_mem T f (L₂.maps_weight ω₂ _ (tmul_mem_weightSpace 1 hu)),
        pairMap_smul_right]
    | add a b ha hb =>
      simp only [HomShift.toLinearMap_cast, TensorProduct.tmul_add, map_add] at ha hb ⊢
      rw [ha, hb]
  | add a b ha hb =>
    simp only [HomShift.toLinearMap_cast, map_add] at ha hb ⊢
    rw [ha, hb]

/-- Underlying `R`-linear map of the dynamical tensor-product morphism
`𝒟_{H, V} ⊗̃ 𝒟_{H, U} →ₗ[R] 𝒟_{H, V ⊗_R U}`. -/
noncomputable def tensorLinear (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
    (U : Type*) [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)] :
    HTensor R W M T (DiffOpAlgebra R W M T V) (DiffOpAlgebra R W M T U) →ₗ[R]
      DiffOpAlgebra R W M T (V ⊗[R] U) :=
  HTensor.liftLinear (tensorBilin R W M T V U) (tensorLinear_balanced T)

/-- Evaluation of `tensorLinear` on a matrix tensor generator `tmul`. -/
theorem tensorLinear_tmul {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
    {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)]
    {α γ β : W} (L₁ : HomShift R W M V (α - γ)) (L₂ : HomShift R W M U (γ - β)) :
    tensorLinear R W M T V U
      (HTensor.tmul (single_mem_grade (T := T) α γ L₁) (single_mem_grade (T := T) γ β L₂)) =
      single (T := T) α β (HomShift.cast (by abel) (tensorOp T (γ - β) L₁ L₂)) := by
  simp only [tensorLinear, tensorBilin, HTensor.liftLinear_tmul, LinearMap.mk₂_apply,
    coeff_single_same]

/-- The canonical dynamical tensor-product `H`-algebra morphism
`𝒟_{H, V} ⊗̃ 𝒟_{H, U} →_H 𝒟_{H, V ⊗_R U}`. -/
noncomputable def tensorHom (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [Field M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
    (U : Type*) [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)] :
    HAlgebraHom R W M T
      (HTensor R W M T (DiffOpAlgebra R W M T V) (DiffOpAlgebra R W M T U))
      (DiffOpAlgebra R W M T (V ⊗[R] U)) :=
  have hlm_one : tensorLinear R W M T V U
      (1 : HTensor R W M T (DiffOpAlgebra R W M T V) (DiffOpAlgebra R W M T U)) =
      (1 : DiffOpAlgebra R W M T (V ⊗[R] U)) := by
    change tensorLinear R W M T V U
      (HTensor.tmul (single_mem_grade (0 : W) (0 : W) _)
        (single_mem_grade (0 : W) (0 : W) _)) = single (T := T) (0 : W) (0 : W) _
    rw [tensorLinear_tmul]; congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
    induction z using TensorProduct.inductionOn with
    | tmul g vu =>
      induction vu using TensorProduct.inductionOn with
      | tmul v u =>
        refine WeightGraded.induction_on R W
          (P := fun u ↦ (tensorOp T ((0 : W) - 0)
              (HomShift.cast (sub_zero 0).symm (HomShift.id (R := R) (W := W) (M := M) (V := V)))
              (HomShift.cast (sub_zero 0).symm
                (HomShift.id (R := R) (W := W) (M := M) (V := U)))).toLinearMap
              (g ⊗ₜ[R] (v ⊗ₜ[R] u)) = g ⊗ₜ[R] (v ⊗ₜ[R] u))
          (by simp) ?_
          (fun u₁ u₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]) u
        intro ω₂ u hu
        simp only [tensorOp_tmul _ _ _ g v hu, HomShift.toLinearMap_cast, HomShift.toLinearMap_id,
          LinearMap.id_apply, pairMap_tmul, map_one, mul_one, TensorProduct.smul_tmul', smul_eq_mul]
      | add a b ha hb =>
        simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_id, LinearMap.id_apply,
          TensorProduct.tmul_add, map_add] at ha hb ⊢
        rw [ha, hb]
    | add a b ha hb =>
      simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_id, LinearMap.id_apply,
        map_add] at ha hb ⊢
      rw [ha, hb]
  have hlm_mul : ∀ x y : HTensor R W M T (DiffOpAlgebra R W M T V) (DiffOpAlgebra R W M T U),
      tensorLinear R W M T V U (x * y) =
        tensorLinear R W M T V U x * tensorLinear R W M T V U y := by
    intro x y
    induction x using HTensor.induction_on with
    | h0 => simp
    | hadd x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
    | htmul α₁ γ₁ β₁ X₁ Y₁ hX₁ hY₁ =>
      have hX₁' : X₁ ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α₁ γ₁ := hX₁
      have hY₁' : Y₁ ∈ grade (R := R) (W := W) (M := M) (T := T) (V := U) γ₁ β₁ := hY₁
      obtain ⟨L₁, rfl⟩ := (mem_grade_iff α₁ γ₁ X₁).mp hX₁'
      obtain ⟨K₁, rfl⟩ := (mem_grade_iff γ₁ β₁ Y₁).mp hY₁'
      induction y using HTensor.induction_on with
      | h0 => simp
      | hadd y₁ y₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
      | htmul α₂ γ₂ β₂ X₂ Y₂ hX₂ hY₂ =>
        have hX₂' : X₂ ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α₂ γ₂ := hX₂
        have hY₂' : Y₂ ∈ grade (R := R) (W := W) (M := M) (T := T) (V := U) γ₂ β₂ := hY₂
        obtain ⟨L₂, rfl⟩ := (mem_grade_iff α₂ γ₂ X₂).mp hX₂'
        obtain ⟨K₂, rfl⟩ := (mem_grade_iff γ₂ β₂ Y₂).mp hY₂'
        rw [HTensor.tmul_mul_tmul, tensorLinear_tmul T L₁ K₁, tensorLinear_tmul T L₂ K₂]
        simp_rw [single_mul_single, tensorLinear_tmul]
        congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
        induction z using TensorProduct.inductionOn with
        | tmul g vu =>
          induction vu using TensorProduct.inductionOn with
          | tmul v u =>
            refine WeightGraded.induction_on R W
              (P := fun u ↦ (tensorOp T ((γ₁ + γ₂) - (β₁ + β₂))
                  (HomShift.cast (by abel) (L₁.comp (HomShift.shiftConj T (-γ₁) L₂)))
                  (HomShift.cast (by abel)
                    (K₁.comp (HomShift.shiftConj T (-β₁) K₂)))).toLinearMap
                  (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
                (tensorOp T (γ₁ - β₁) L₁ K₁).toLinearMap
                  (shiftMap T (V ⊗[R] U) (-β₁)
                    ((tensorOp T (γ₂ - β₂) L₂ K₂).toLinearMap
                      (shiftMap T (V ⊗[R] U) (-(-β₁)) (g ⊗ₜ[R] (v ⊗ₜ[R] u))))))
              (by simp) ?_
              (fun u₁ u₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]) u
            intro ω₂ u hu
            simp only [tensorOp_tmul _ _ _ g v hu, HomShift.toLinearMap_cast,
              HomShift.toLinearMap_comp, LinearMap.comp_apply, HomShift.shiftConj_apply,
              shiftMap_tmul, neg_neg, map_one]
            rw [tensorOp_tmul (γ₂ - β₂) L₂ K₂ (shift T β₁ g) v hu, shiftMap_smul, map_smul,
              ← shift_add_apply, neg_add_cancel, shift_zero, AlgEquiv.one_apply, shiftMap_pairMap]
            have hK2mem : shiftMap T U (-β₁) (K₂.toLinearMap ((1 : M) ⊗ₜ[R] u)) ∈
                weightSpace R W M U (ω₂ + (γ₂ - β₂)) :=
              shiftMap_mem_weightSpace (-β₁) _
                (K₂.maps_weight ω₂ _ (tmul_mem_weightSpace 1 hu))
            rw [tensorOp_pairMap (γ₁ - β₁) (ω₂ + (γ₂ - β₂)) (ω₂ + (γ₂ - β₂)) L₁ K₁ _ hK2mem]
            have hshift1 : (ω₂ + (γ₂ - β₂)) + (γ₁ - β₁) = ω₂ + ((γ₁ + γ₂) - (β₁ + β₂)) := by
              abel
            have hshift2 : (ω₂ + (γ₂ - β₂)) - ((ω₂ + (γ₂ - β₂)) + (γ₁ - β₁)) = β₁ - γ₁ := by
              abel
            rw [hshift2, hshift1, ← shiftMap_add]
            have hshift3 : (β₁ - γ₁) + (-β₁) = -γ₁ := by abel
            rw [hshift3]
          | add a b ha hb =>
            simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_comp,
              LinearMap.comp_apply, HomShift.shiftConj_apply, TensorProduct.tmul_add,
              map_add] at ha hb ⊢
            rw [ha, hb]
        | add a b ha hb =>
          simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_comp,
            LinearMap.comp_apply, HomShift.shiftConj_apply, map_add] at ha hb ⊢
          rw [ha, hb]
  { toAlgHom :=
      { toFun := tensorLinear R W M T V U
        map_one' := hlm_one
        map_mul' := hlm_mul
        map_zero' := map_zero _
        map_add' := map_add _
        commutes' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hlm_one] }
    map_grade' := fun {α β x} hx ↦ by
      induction hx using HTensor.induction_on_grade with
      | h0 => change tensorLinear R W M T V U 0 ∈ grade α β; rw [map_zero]; exact zero_mem _
      | hadd x₁ x₂ _ _ h₁ h₂ =>
        change tensorLinear R W M T V U (x₁ + x₂) ∈ grade α β
        rw [map_add]; exact add_mem h₁ h₂
      | htmul γ X Y hX hY =>
        obtain ⟨L₁, rfl⟩ := (mem_grade_iff α γ X).mp hX
        obtain ⟨L₂, rfl⟩ := (mem_grade_iff γ β Y).mp hY
        change tensorLinear R W M T V U (HTensor.tmul _ _) ∈ grade α β
        rw [tensorLinear_tmul T L₁ L₂]
        exact single_mem_grade α β _
    map_μL' := fun f ↦ by
      change tensorLinear R W M T V U
        (HTensor.tmul (single_mem_grade (0 : W) (0 : W) _)
          (single_mem_grade (0 : W) (0 : W) _)) = μL f
      rw [tensorLinear_tmul, μL_apply]; congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul g vu =>
        induction vu using TensorProduct.inductionOn with
        | tmul v u =>
          refine WeightGraded.induction_on R W
            (P := fun v ↦ (tensorOp T ((0 : W) - 0)
                (HomShift.cast (sub_zero 0).symm (HomShift.μLEnd T f))
                (HomShift.cast (sub_zero 0).symm
                  (HomShift.id (R := R) (W := W) (M := M) (V := U)))).toLinearMap
                (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
              (HomShift.μLEnd T f).toLinearMap (g ⊗ₜ[R] (v ⊗ₜ[R] u)))
            (by simp) ?_
            (fun v₁ v₂ h₁ h₂ ↦ by
              simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]) v
          intro ω₁ v hv
          refine WeightGraded.induction_on R W
            (P := fun u ↦ (tensorOp T ((0 : W) - 0)
                (HomShift.cast (sub_zero 0).symm (HomShift.μLEnd T f))
                (HomShift.cast (sub_zero 0).symm
                  (HomShift.id (R := R) (W := W) (M := M) (V := U)))).toLinearMap
                (g ⊗ₜ[R] (v ⊗ₜ[R] u)) =
              (HomShift.μLEnd T f).toLinearMap (g ⊗ₜ[R] (v ⊗ₜ[R] u)))
            (by simp) ?_
            (fun u₁ u₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]) u
          intro ω₂ u hu
          have hvu : v ⊗ₜ[R] u ∈ WeightGraded.weight (R := R) (W := W) (V := V ⊗[R] U) (ω₁ + ω₂) :=
            WeightGraded.tmul_mem_tensorWeight hv hu
          simp only [tensorOp_tmul _ _ _ g v hu, HomShift.toLinearMap_cast, HomShift.toLinearMap_id,
            LinearMap.id_apply, HomShift.μLEnd_tmul T f 1 hv, HomShift.μLEnd_tmul T f g hvu,
            pairMap_tmul, mul_one, sub_zero, add_zero, ← shift_add_apply, add_comm ω₂ ω₁,
            TensorProduct.smul_tmul', smul_eq_mul, mul_comm g]
        | add a b ha hb =>
          simp only [HomShift.toLinearMap_cast, TensorProduct.tmul_add, map_add] at ha hb ⊢
          rw [ha, hb]
      | add a b ha hb =>
        simp only [HomShift.toLinearMap_cast, map_add] at ha hb ⊢
        rw [ha, hb]
    map_μR' := fun f ↦ by
      change tensorLinear R W M T V U
        (HTensor.tmul (single_mem_grade (0 : W) (0 : W) _)
          (single_mem_grade (0 : W) (0 : W) _)) = μR f
      rw [tensorLinear_tmul, μR_apply]; congr 1; apply HomShift.ext; apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul g vu =>
        induction vu using TensorProduct.inductionOn with
        | tmul v u =>
          refine WeightGraded.induction_on R W
            (P := fun u ↦ (tensorOp T ((0 : W) - 0)
                (HomShift.cast (sub_zero 0).symm
                  (HomShift.id (R := R) (W := W) (M := M) (V := V)))
                (HomShift.cast (sub_zero 0).symm (f • HomShift.id))).toLinearMap
                (g ⊗ₜ[R] (v ⊗ₜ[R] u)) = f • (g ⊗ₜ[R] (v ⊗ₜ[R] u)))
            (by simp) ?_
            (fun u₁ u₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]) u
          intro ω₂ u hu
          simp only [tensorOp_tmul _ _ _ g v hu, HomShift.toLinearMap_cast, HomShift.toLinearMap_id,
            HomShift.toLinearMap_smul_M, LinearMap.id_apply, LinearMap.smul_apply,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one, pairMap_tmul, map_one, one_mul,
            mul_comm g f]
        | add a b ha hb =>
          simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_M,
            HomShift.toLinearMap_id, LinearMap.smul_apply, LinearMap.id_apply,
            TensorProduct.tmul_add, map_add] at ha hb ⊢
          rw [ha, hb]
      | add a b ha hb =>
        simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_M, HomShift.toLinearMap_id,
          LinearMap.smul_apply, LinearMap.id_apply, map_add] at ha hb ⊢
        rw [ha, hb] }

section TensorHomLemmas

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
  {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)]

@[simp, grind =]
theorem tensorHom_tmul {α γ β : W}
    (L₁ : HomShift R W M V (α - γ)) (L₂ : HomShift R W M U (γ - β)) :
    tensorHom R W M T V U
      (HTensor.tmul (single_mem_grade (T := T) α γ L₁) (single_mem_grade (T := T) γ β L₂)) =
      single (T := T) α β (HomShift.cast (by abel) (tensorOp T (γ - β) L₁ L₂)) := by
  change (tensorHom R W M T V U).toAlgHom _ = _
  dsimp only [tensorHom]
  exact tensorLinear_tmul T L₁ L₂

end TensorHomLemmas

end DiffOpAlgebra

/-! ### Dynamical Representations and Intertwiners -/

/-- A dynamical representation of an $\mathcal{H}$-algebra $A$ on a weight-graded $R$-module $V$
is an $\mathcal{H}$-algebra morphism $\pi \colon A \to_{\mathcal{H}} \mathcal{D}_{H, V}$. -/
abbrev DynamicalRep (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [Field M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)] :=
  HAlgebraHom R W M T A (DiffOpAlgebra R W M T V)

namespace DynamicalRep

section Action

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]

/-- The induced $R$-algebra homomorphism $A \to_{\mathrm{Alg}} \mathrm{End}_R(M \otimes_R V)$
obtained by composing a dynamical representation with `DiffOpAlgebra.evalHom`. -/
noncomputable def toEnd (π : DynamicalRep R W M T A V) : A →ₐ[R] Module.End R (M ⊗[R] V) :=
  DiffOpAlgebra.evalHom.comp π.toAlgHom

/-- Action of an element $a \in A$ on $x \in M \otimes_R V$ under a dynamical representation
$\pi$. -/
noncomputable def act (π : DynamicalRep R W M T A V) (a : A) (x : M ⊗[R] V) : M ⊗[R] V :=
  π.toEnd a x

@[simp, grind =]
theorem act_one (π : DynamicalRep R W M T A V) (x : M ⊗[R] V) : π.act 1 x = x := by
  simp [act, toEnd]

@[simp, grind =]
theorem act_mul (π : DynamicalRep R W M T A V) (a b : A) (x : M ⊗[R] V) :
    π.act (a * b) x = π.act a (π.act b x) := by
  simp [act, toEnd]

@[simp, grind =]
theorem act_zero (π : DynamicalRep R W M T A V) (x : M ⊗[R] V) : π.act 0 x = 0 := by
  simp [act, toEnd]

@[simp, grind =]
theorem act_add (π : DynamicalRep R W M T A V) (a b : A) (x : M ⊗[R] V) :
    π.act (a + b) x = π.act a x + π.act b x := by
  simp [act, toEnd]

@[simp, grind =]
theorem act_smul (π : DynamicalRep R W M T A V) (r : R) (a : A) (x : M ⊗[R] V) :
    π.act (r • a) x = r • π.act a x := by
  simp [act, toEnd]

@[simp, grind =]
theorem act_map_zero (π : DynamicalRep R W M T A V) (a : A) : π.act a 0 = 0 :=
  map_zero (π.toEnd a)

@[simp, grind =]
theorem act_map_add (π : DynamicalRep R W M T A V) (a : A) (x y : M ⊗[R] V) :
    π.act a (x + y) = π.act a x + π.act a y :=
  map_add (π.toEnd a) x y

@[simp, grind =]
theorem act_map_neg (π : DynamicalRep R W M T A V) (a : A) (x : M ⊗[R] V) :
    π.act a (-x) = -(π.act a x) :=
  map_neg (π.toEnd a) x

@[simp, grind =]
theorem act_map_sub (π : DynamicalRep R W M T A V) (a : A) (x y : M ⊗[R] V) :
    π.act a (x - y) = π.act a x - π.act a y :=
  map_sub (π.toEnd a) x y

@[simp, grind =]
theorem act_map_smul (π : DynamicalRep R W M T A V) (a : A) (r : R) (x : M ⊗[R] V) :
    π.act a (r • x) = r • π.act a x :=
  map_smul (π.toEnd a) r x

@[simp, grind =]
theorem act_μR (π : DynamicalRep R W M T A V) (f : M) (x : M ⊗[R] V) :
    π.act (HAlgebra.μR T f) x = f • x := by
  change DiffOpAlgebra.evalHom (π (HAlgebra.μR T f)) x = f • x
  rw [π.map_μR]
  change DiffOpAlgebra.evalHom (DiffOpAlgebra.μR f) x = f • x
  rw [DiffOpAlgebra.μR_apply, DiffOpAlgebra.evalHom_single]
  simp

@[simp, grind =]
theorem act_μL (π : DynamicalRep R W M T A V) (f : M) (x : M ⊗[R] V) :
    π.act (HAlgebra.μL T f) x = (DiffOpAlgebra.HomShift.μLEnd T f).toLinearMap x := by
  change DiffOpAlgebra.evalHom (π (HAlgebra.μL T f)) x = _
  rw [π.map_μL]
  change DiffOpAlgebra.evalHom (DiffOpAlgebra.μL f) x = _
  rw [DiffOpAlgebra.μL_apply, DiffOpAlgebra.evalHom_single]
  simp

end Action

section Monoidal

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A] [HHopfAlgebroid R W M T A]

/-- The trivial dynamical representation of an $\mathcal{H}$-Hopf algebroid $A$ on $R$
(concentrated in weight $0$), given by $\mathcal{D} \to_{\mathcal{H}} \mathcal{D}_{H, R}$
composed with the counit $\varepsilon \colon A \to_{\mathcal{H}} \mathcal{D}$. -/
noncomputable def trivial : DynamicalRep R W M T A R :=
  (DiffOpAlgebra.ofShiftAlgebra R W M T).comp (HHopfAlgebroid.counit (R := R) (W := W) (M := M)
    (T := T) (A := A))

/-- The dynamical tensor product of two dynamical representations of an $\mathcal{H}$-Hopf
algebroid $A$, given by the composite
$A \xrightarrow{\Delta} A \widetilde{\otimes} A \xrightarrow{\pi_V \widetilde{\otimes} \pi_U}
\mathcal{D}_{H, V} \widetilde{\otimes} \mathcal{D}_{H, U} \to_{\mathcal{H}}
\mathcal{D}_{H, V \otimes_R U}$. -/
noncomputable def tensor {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]
    [Nontrivial (M ⊗[R] V)] {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U]
    [Nontrivial (M ⊗[R] U)]
    (πV : DynamicalRep R W M T A V) (πU : DynamicalRep R W M T A U) :
    DynamicalRep R W M T A (V ⊗[R] U) :=
  (DiffOpAlgebra.tensorHom R W M T V U).comp
    ((HTensor.map πV πU).comp (HHopfAlgebroid.comul (R := R) (W := W) (M := M) (T := T) (A := A)))

end Monoidal

end DynamicalRep

/-- An intertwiner between two dynamical representations $\pi_V$ and $\pi_U$ of an
$\mathcal{H}$-algebra $A$ is an $R$-linear map $\Phi \colon M \otimes_R V \to M \otimes_R U$
commuting with the action of every element of $A$. -/
structure DynamicalIntertwiner {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
    {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
    {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
    {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)]
    (πV : DynamicalRep R W M T A V) (πU : DynamicalRep R W M T A U) where
  /-- The underlying $R$-linear map $M \otimes_R V \to M \otimes_R U$. -/
  toLinearMap : (M ⊗[R] V) →ₗ[R] (M ⊗[R] U)
  /-- Compatibility with the dynamical action of $A$. -/
  intertwines' : ∀ (a : A) (x : M ⊗[R] V), toLinearMap (πV.act a x) = πU.act a (toLinearMap x)

namespace DynamicalIntertwiner

section Basic

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
  {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)]
  {Z : Type*} [AddCommGroup Z] [Module R Z] [WeightGraded R W Z] [Nontrivial (M ⊗[R] Z)]
  {πV : DynamicalRep R W M T A V} {πU : DynamicalRep R W M T A U} {πZ : DynamicalRep R W M T A Z}

instance : FunLike (DynamicalIntertwiner πV πU) (M ⊗[R] V) (M ⊗[R] U) where
  coe Φ := Φ.toLinearMap
  coe_injective Φ Ψ h := by
    cases Φ; cases Ψ; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (DynamicalIntertwiner πV πU) R (M ⊗[R] V) (M ⊗[R] U) where
  map_add Φ := Φ.toLinearMap.map_add
  map_smulₛₗ Φ := Φ.toLinearMap.map_smul

@[ext]
theorem ext {Φ Ψ : DynamicalIntertwiner πV πU} (h : ∀ x, Φ x = Ψ x) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

@[simp, grind =]
theorem coe_toLinearMap (Φ : DynamicalIntertwiner πV πU) (x : M ⊗[R] V) :
    Φ.toLinearMap x = Φ x := rfl

theorem intertwines (Φ : DynamicalIntertwiner πV πU) (a : A) (x : M ⊗[R] V) :
    Φ (πV.act a x) = πU.act a (Φ x) :=
  Φ.intertwines' a x

/-- Every dynamical intertwiner is automatically $M$-linear, obtained by evaluating the
intertwining condition on right moment-map elements $\mu_r(f)$. -/
@[simp, grind =]
theorem map_smul_M (Φ : DynamicalIntertwiner πV πU) (f : M) (x : M ⊗[R] V) :
    Φ (f • x) = f • Φ x := by
  have h := Φ.intertwines (HAlgebra.μR T f) x
  simpa only [DynamicalRep.act_μR] using h

/-- Every dynamical intertwiner commutes with the left moment-map operator $\mu_l(f)$, so it
intertwines weight-shifted multiplication by $M$. -/
theorem intertwines_μL (Φ : DynamicalIntertwiner πV πU) (f : M) (x : M ⊗[R] V) :
    Φ ((DiffOpAlgebra.HomShift.μLEnd T f).toLinearMap x) =
      (DiffOpAlgebra.HomShift.μLEnd T f).toLinearMap (Φ x) := by
  have h := Φ.intertwines (HAlgebra.μL T f) x
  simpa only [DynamicalRep.act_μL] using h

/-- The identity dynamical intertwiner on a dynamical representation. -/
def id (πV : DynamicalRep R W M T A V) : DynamicalIntertwiner πV πV where
  toLinearMap := LinearMap.id
  intertwines' _ _ := rfl

@[simp, grind =]
theorem id_apply (πV : DynamicalRep R W M T A V) (x : M ⊗[R] V) : id πV x = x := rfl

/-- Composition of dynamical intertwiners. -/
def comp (Ψ : DynamicalIntertwiner πU πZ) (Φ : DynamicalIntertwiner πV πU) :
    DynamicalIntertwiner πV πZ where
  toLinearMap := Ψ.toLinearMap.comp Φ.toLinearMap
  intertwines' a x := by
    simp only [LinearMap.comp_apply, coe_toLinearMap]
    rw [Φ.intertwines, Ψ.intertwines]

@[simp, grind =]
theorem comp_apply (Ψ : DynamicalIntertwiner πU πZ) (Φ : DynamicalIntertwiner πV πU)
    (x : M ⊗[R] V) : (Ψ.comp Φ) x = Ψ (Φ x) := rfl

instance : Zero (DynamicalIntertwiner πV πU) :=
  ⟨{ toLinearMap := 0, intertwines' := fun _ _ ↦ by simp }⟩

instance : Add (DynamicalIntertwiner πV πU) :=
  ⟨fun Φ Ψ ↦
    { toLinearMap := Φ.toLinearMap + Ψ.toLinearMap
      intertwines' := fun a x ↦ by
        simp only [LinearMap.add_apply, coe_toLinearMap, Φ.intertwines, Ψ.intertwines,
          DynamicalRep.act_map_add] }⟩

instance : Neg (DynamicalIntertwiner πV πU) :=
  ⟨fun Φ ↦
    { toLinearMap := -Φ.toLinearMap
      intertwines' := fun a x ↦ by
        simp only [LinearMap.neg_apply, coe_toLinearMap, Φ.intertwines,
          DynamicalRep.act_map_neg] }⟩

instance : Sub (DynamicalIntertwiner πV πU) :=
  ⟨fun Φ Ψ ↦
    { toLinearMap := Φ.toLinearMap - Ψ.toLinearMap
      intertwines' := fun a x ↦ by
        simp only [LinearMap.sub_apply, coe_toLinearMap, Φ.intertwines, Ψ.intertwines,
          DynamicalRep.act_map_sub] }⟩

instance : SMul R (DynamicalIntertwiner πV πU) :=
  ⟨fun r Φ ↦
    { toLinearMap := r • Φ.toLinearMap
      intertwines' := fun a x ↦ by
        simp only [LinearMap.smul_apply, coe_toLinearMap, Φ.intertwines,
          DynamicalRep.act_map_smul] }⟩

@[simp, grind =] theorem zero_apply (x : M ⊗[R] V) :
    (0 : DynamicalIntertwiner πV πU) x = 0 := rfl

@[simp, grind =] theorem add_apply (Φ Ψ : DynamicalIntertwiner πV πU) (x : M ⊗[R] V) :
    (Φ + Ψ) x = Φ x + Ψ x := rfl

@[simp, grind =] theorem neg_apply (Φ : DynamicalIntertwiner πV πU) (x : M ⊗[R] V) :
    (-Φ) x = -(Φ x) := rfl

@[simp, grind =] theorem sub_apply (Φ Ψ : DynamicalIntertwiner πV πU) (x : M ⊗[R] V) :
    (Φ - Ψ) x = Φ x - Ψ x := rfl

@[simp, grind =] theorem smul_apply (r : R) (Φ : DynamicalIntertwiner πV πU) (x : M ⊗[R] V) :
    (r • Φ) x = r • Φ x := rfl

instance : AddCommGroup (DynamicalIntertwiner πV πU) where
  add_assoc _ _ _ := by ext x; exact add_assoc _ _ _
  zero_add _ := by ext x; exact zero_add _
  add_zero _ := by ext x; exact add_zero _
  sub_eq_add_neg _ _ := by ext x; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext x; exact neg_add_cancel _
  add_comm _ _ := by ext x; exact add_comm _ _

instance : Module R (DynamicalIntertwiner πV πU) where
  one_smul _ := by ext x; exact one_smul R _
  mul_smul r s _ := by ext x; exact mul_smul r s _
  smul_zero r := by ext x; exact smul_zero r
  smul_add r _ _ := by ext x; exact smul_add r _ _
  add_smul r s _ := by ext x; exact add_smul r s _
  zero_smul _ := by ext x; exact zero_smul R _

end Basic

end DynamicalIntertwiner

/-- A Type I dynamical intertwiner (vertex operator) $\Phi \colon V \to W_1 \otimes_R W_2$
between dynamical representations of an $\mathcal{H}$-Hopf algebroid $A$. -/
abbrev TypeIIntertwiner {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
    {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A] [HHopfAlgebroid R W M T A]
    {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
    {W₁ : Type*} [AddCommGroup W₁] [Module R W₁] [WeightGraded R W W₁] [Nontrivial (M ⊗[R] W₁)]
    {W₂ : Type*} [AddCommGroup W₂] [Module R W₂] [WeightGraded R W W₂] [Nontrivial (M ⊗[R] W₂)]
    (πV : DynamicalRep R W M T A V) (πW₁ : DynamicalRep R W M T A W₁)
    (πW₂ : DynamicalRep R W M T A W₂) :=
  DynamicalIntertwiner (V := V) (U := W₁ ⊗[R] W₂) πV (DynamicalRep.tensor πW₁ πW₂)

/-- A Type II dynamical intertwiner (dual vertex operator) $\Psi \colon W_1 \otimes_R W_2 \to U$
between dynamical representations of an $\mathcal{H}$-Hopf algebroid $A$. -/
abbrev TypeIIIntertwiner {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
    {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A] [HHopfAlgebroid R W M T A]
    {W₁ : Type*} [AddCommGroup W₁] [Module R W₁] [WeightGraded R W W₁] [Nontrivial (M ⊗[R] W₁)]
    {W₂ : Type*} [AddCommGroup W₂] [Module R W₂] [WeightGraded R W W₂] [Nontrivial (M ⊗[R] W₂)]
    {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)]
    (πW₁ : DynamicalRep R W M T A W₁) (πW₂ : DynamicalRep R W M T A W₂)
    (πU : DynamicalRep R W M T A U) :=
  DynamicalIntertwiner (V := W₁ ⊗[R] W₂) (U := U) (DynamicalRep.tensor πW₁ πW₂) πU

/-- Composing a Type I intertwiner $\Phi \colon V \to W_1 \otimes_R W_2$ with a Type II intertwiner
$\Psi \colon W_1 \otimes_R W_2 \to U$ yields a dynamical intertwiner $V \to U$. -/
noncomputable def compTypeITypeII {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
    {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A] [HHopfAlgebroid R W M T A]
    {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] [Nontrivial (M ⊗[R] V)]
    {W₁ : Type*} [AddCommGroup W₁] [Module R W₁] [WeightGraded R W W₁] [Nontrivial (M ⊗[R] W₁)]
    {W₂ : Type*} [AddCommGroup W₂] [Module R W₂] [WeightGraded R W W₂] [Nontrivial (M ⊗[R] W₂)]
    {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U] [Nontrivial (M ⊗[R] U)]
    {πV : DynamicalRep R W M T A V} {πW₁ : DynamicalRep R W M T A W₁}
    {πW₂ : DynamicalRep R W M T A W₂} {πU : DynamicalRep R W M T A U}
    (Φ : TypeIIntertwiner πV πW₁ πW₂) (Ψ : TypeIIIntertwiner πW₁ πW₂ πU) :
    DynamicalIntertwiner πV πU :=
  Ψ.comp Φ

/-! ### Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- The nontrivial $\mathbb{Z}$-action on $\mathbb{C}$ over $\mathbb{R}$ sending an integer $n$
to complex conjugation raised to the $n$-th power. -/
noncomputable def conjShift : Multiplicative ℤ →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun n := Complex.conjAe ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, zpow_add]

@[simp]
theorem shift_conjShift_one : shift conjShift (1 : ℤ) = Complex.conjAe := by
  change Complex.conjAe ^ (1 : ℤ) = Complex.conjAe
  exact zpow_one _

private theorem neg_I_ne_I : (-Complex.I : ℂ) ≠ Complex.I := by
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    calc (2 : ℂ) * Complex.I = Complex.I + Complex.I := two_mul _
      _ = -Complex.I + Complex.I := congrArg (· + Complex.I) h.symm
      _ = 0 := neg_add_cancel _
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- There exists a concrete nontrivial $\mathcal{H}$-Hopf algebroid over $(R, W, M) =
(\mathbb{R}, \mathbb{Z}, \mathbb{C})$ with a genuinely nontrivial shift action $T_1 \ne 1$. -/
theorem exists_nontrivial_hHopfAlgebroid :
    ∃ (T : Multiplicative ℤ →* (ℂ ≃ₐ[ℝ] ℂ)),
      shift T (1 : ℤ) ≠ 1 ∧ Nonempty (HHopfAlgebroid ℝ ℤ ℂ T (ShiftAlgebra ℝ ℤ ℂ T)) := by
  refine ⟨conjShift, ?_, ⟨inferInstance⟩⟩
  intro h
  have hI := congrArg (fun e : ℂ ≃ₐ[ℝ] ℂ ↦ e Complex.I) h
  simp only [shift_conjShift_one, AlgEquiv.one_apply, Complex.conjAe_coe, Complex.conj_I] at hI
  exact neg_I_ne_I hI

/-- Sharpness of the Etingof–Varchenko shift law: for a nontrivial shift action $T_1 \ne 1$, a
commutative $\mathbb{C}$-algebra cannot satisfy the $\mathcal{H}$-algebra shift law on a nonzero
homogeneous element of degree $(1, 1)$. -/
theorem exists_not_hAlgebra_shift :
    ∃ (T : Multiplicative ℤ →* (ℂ ≃ₐ[ℝ] ℂ)) (f : ℂ),
      shift T (1 : ℤ) f ≠ f ∧
      ∀ (A : Type) [CommRing A] [Algebra ℝ A] [HAlgebra ℝ ℤ ℂ T A] (a : A),
        a ∈ HAlgebra.grade (R := ℝ) (W := ℤ) (M := ℂ) (T := T) (A := A) (1 : ℤ) (1 : ℤ) →
        (HAlgebra.μL (R := ℝ) (W := ℤ) (M := ℂ) (T := T) (A := A) f -
          HAlgebra.μL (R := ℝ) (W := ℤ) (M := ℂ) (T := T) (A := A)
            (shift T (1 : ℤ) f)) * a = 0 := by
  refine ⟨conjShift, Complex.I, ?_, ?_⟩
  · simp only [shift_conjShift_one, Complex.conjAe_coe, Complex.conj_I]
    exact neg_I_ne_I
  · intro A _ _ _ a ha
    rw [sub_mul,
      HAlgebra.μL_mul_eq (R := ℝ) (W := ℤ) (M := ℂ) (T := conjShift) (A := A) ha Complex.I,
      mul_comm a, sub_self]

/-- There exist a nontrivial dynamical representation $\pi_{\mathrm{triv}}$ of the shift
$\mathcal{H}$-Hopf algebroid $\mathcal{D}(\mathbb{R}, \mathbb{Z}, \mathbb{C}, T_{\mathrm{conj}})$,
together with nonzero Type I and Type II dynamical intertwiners whose composition is the identity
intertwiner. -/
theorem exists_nontrivial_dynamicalRep_and_intertwiners :
    let π := DynamicalRep.trivial (R := ℝ) (W := ℤ) (M := ℂ) (T := conjShift)
      (A := ShiftAlgebra ℝ ℤ ℂ conjShift)
    ∃ (Φ : TypeIIntertwiner π π π) (Ψ : TypeIIIntertwiner π π π),
      Φ ≠ 0 ∧ Ψ ≠ 0 ∧ compTypeITypeII Φ Ψ = DynamicalIntertwiner.id π := by
  intro π
  let e : (ℂ ⊗[ℝ] ℝ) ≃ₗ[ℝ] (ℂ ⊗[ℝ] (ℝ ⊗[ℝ] ℝ)) :=
    TensorProduct.congr (LinearEquiv.refl ℝ ℂ) (TensorProduct.rid ℝ ℝ).symm
  have he_tmul : ∀ (z : ℂ) (r : ℝ), e (z ⊗ₜ[ℝ] r) = z ⊗ₜ[ℝ] (r ⊗ₜ[ℝ] (1 : ℝ)) := fun _ _ ↦ rfl
  have hact_triv : ∀ (α : ℤ) (f : ℂ) (z : ℂ) (r : ℝ),
      π.act (ShiftAlgebra.single α f) (z ⊗ₜ[ℝ] r) =
        (f * shift conjShift (-α) z) ⊗ₜ[ℝ] r := by
    intro α f z r
    change DiffOpAlgebra.evalHom
      (DiffOpAlgebra.ofShiftAlgebra ℝ ℤ ℂ conjShift (ShiftAlgebra.single α f)) (z ⊗ₜ[ℝ] r) = _
    rw [DiffOpAlgebra.ofShiftAlgebra_single, DiffOpAlgebra.evalHom_single]
    simp only [DiffOpAlgebra.shiftMap_tmul, DiffOpAlgebra.HomShift.toLinearMap_cast,
      DiffOpAlgebra.HomShift.toLinearMap_smul_M, DiffOpAlgebra.HomShift.toLinearMap_id,
      LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul]
  have hact_tens : ∀ (α : ℤ) (f : ℂ) (z : ℂ) (r₁ r₂ : ℝ),
      (DynamicalRep.tensor π π).act (ShiftAlgebra.single α f) (z ⊗ₜ[ℝ] (r₁ ⊗ₜ[ℝ] r₂)) =
        (f * shift conjShift (-α) z) ⊗ₜ[ℝ] (r₁ ⊗ₜ[ℝ] r₂) := by
    intro α f z r₁ r₂
    have h1 : (ShiftAlgebra.single (R := ℝ) (T := conjShift) α f) ∈
        HAlgebra.grade conjShift α α := ShiftAlgebra.single_mem_grade α f
    have h2 : (ShiftAlgebra.single (R := ℝ) (T := conjShift) α (1 : ℂ)) ∈
        HAlgebra.grade conjShift α α := ShiftAlgebra.single_mem_grade α 1
    change DiffOpAlgebra.evalHom
      (DiffOpAlgebra.tensorHom ℝ ℤ ℂ conjShift ℝ ℝ
        (HTensor.map π π
          (HHopfAlgebroid.comul (R := ℝ) (W := ℤ) (M := ℂ) (T := conjShift)
            (ShiftAlgebra.single α f))))
      (z ⊗ₜ[ℝ] (r₁ ⊗ₜ[ℝ] r₂)) = _
    have hcomul : HHopfAlgebroid.comul (R := ℝ) (W := ℤ) (M := ℂ) (T := conjShift)
        (ShiftAlgebra.single α f) = HTensor.tmul h2 h1 := by
      change (HTensor.leftUnitEquiv ℝ ℤ ℂ conjShift
        (ShiftAlgebra ℝ ℤ ℂ conjShift)).toHAlgebraHom (ShiftAlgebra.single α f) = _
      exact HTensor.leftUnitEquiv_of_mem h1
    rw [hcomul, HTensor.map_tmul π π h2 h1]
    have hπ1 : π (ShiftAlgebra.single α f) =
        DiffOpAlgebra.single (T := conjShift) α α (DiffOpAlgebra.HomShift.cast (sub_self α).symm
          (f • DiffOpAlgebra.HomShift.id)) := by
      change DiffOpAlgebra.ofShiftAlgebra ℝ ℤ ℂ conjShift (ShiftAlgebra.single α f) = _
      exact DiffOpAlgebra.ofShiftAlgebra_single α f
    have hπ2 : π (ShiftAlgebra.single α (1 : ℂ)) =
        DiffOpAlgebra.single (T := conjShift) α α (DiffOpAlgebra.HomShift.cast (sub_self α).symm
          ((1 : ℂ) • DiffOpAlgebra.HomShift.id)) := by
      change DiffOpAlgebra.ofShiftAlgebra ℝ ℤ ℂ conjShift (ShiftAlgebra.single α 1) = _
      exact DiffOpAlgebra.ofShiftAlgebra_single α 1
    have htmul_eq :
        HTensor.tmul (π.map_grade h2) (π.map_grade h1) =
          HTensor.tmul
            (DiffOpAlgebra.single_mem_grade (T := conjShift) α α
              (DiffOpAlgebra.HomShift.cast (sub_self α).symm
                ((1 : ℂ) • DiffOpAlgebra.HomShift.id)))
            (DiffOpAlgebra.single_mem_grade (T := conjShift) α α
              (DiffOpAlgebra.HomShift.cast (sub_self α).symm (f • DiffOpAlgebra.HomShift.id))) := by
      simp_rw [hπ2, hπ1]
    rw [htmul_eq, DiffOpAlgebra.tensorHom_tmul, DiffOpAlgebra.evalHom_single]
    have hr₂ : r₂ ∈ WeightGraded.weight (R := ℝ) (W := ℤ) (V := ℝ) (0 : ℤ) :=
      WeightGraded.mem_weight_trivial_zero r₂
    simp only [DiffOpAlgebra.shiftMap_tmul, DiffOpAlgebra.HomShift.toLinearMap_cast,
      DiffOpAlgebra.tensorOp_tmul _ _ _ _ r₁ hr₂, DiffOpAlgebra.HomShift.toLinearMap_smul_M,
      DiffOpAlgebra.HomShift.toLinearMap_id, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, one_mul, sub_self, add_zero,
      DiffOpAlgebra.pairMap_tmul, shift_zero, AlgEquiv.one_apply, mul_comm (shift conjShift (-α) z)]
  have hinter_e : ∀ (a : ShiftAlgebra ℝ ℤ ℂ conjShift) (x : ℂ ⊗[ℝ] ℝ),
      e (π.act a x) = (DynamicalRep.tensor π π).act a (e x) := by
    intro a x
    refine ShiftAlgebra.induction_on
      (P := fun a ↦ e (π.act a x) = (DynamicalRep.tensor π π).act a (e x))
      (by simp) ?_ (fun a₁ a₂ h₁ h₂ ↦ by simp only [DynamicalRep.act_add, map_add, h₁, h₂]) a
    intro α f
    induction x using TensorProduct.inductionOn with
    | tmul z r => rw [hact_triv, he_tmul, he_tmul, hact_tens]
    | add x₁ x₂ h₁ h₂ => simp only [DynamicalRep.act_map_add, map_add, h₁, h₂]
  let Φ : TypeIIntertwiner π π π :=
    { toLinearMap := e.toLinearMap
      intertwines' := hinter_e }
  let Ψ : TypeIIIntertwiner π π π :=
    { toLinearMap := e.symm.toLinearMap
      intertwines' := fun a y ↦ by
        have h := congrArg e.symm (hinter_e a (e.symm y))
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at h
        exact h.symm }
  have hcomp : compTypeITypeII Φ Ψ = DynamicalIntertwiner.id π := by
    ext x
    exact e.symm_apply_apply x
  have hid_ne : DynamicalIntertwiner.id π ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := exists_ne (0 : ℂ ⊗[ℝ] ℝ)
    have hx0 := congrArg (fun f : DynamicalIntertwiner π π ↦ f x) h0
    exact hx hx0
  refine ⟨Φ, Ψ, ?_, ?_, hcomp⟩
  · intro hΦ
    apply hid_ne
    rw [← hcomp]
    ext x
    change Ψ (Φ x) = 0
    rw [hΦ]; simp
  · intro hΨ
    apply hid_ne
    rw [← hcomp]
    ext x
    change Ψ (Φ x) = 0
    rw [hΨ]; rfl

/-- Not every $\mathbb{R}$-linear endomorphism of $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R}$
is a dynamical intertwiner: complex conjugation on the first tensor factor fails
$\mathbb{C}$-linearity and hence fails to intertwine the right moment map $\mu_r(i)$. -/
theorem exists_not_dynamicalIntertwiner :
    let π := DynamicalRep.trivial (R := ℝ) (W := ℤ) (M := ℂ) (T := conjShift)
      (A := ShiftAlgebra ℝ ℤ ℂ conjShift)
    ∃ (f : (ℂ ⊗[ℝ] ℝ) →ₗ[ℝ] (ℂ ⊗[ℝ] ℝ)),
      ¬ ∃ Φ : DynamicalIntertwiner π π, Φ.toLinearMap = f := by
  intro π
  let f : (ℂ ⊗[ℝ] ℝ) →ₗ[ℝ] (ℂ ⊗[ℝ] ℝ) :=
    TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id
  refine ⟨f, ?_⟩
  rintro ⟨Φ, hΦ⟩
  have hsmul := Φ.map_smul_M Complex.I ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ))
  have hL : Φ (Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ))) = (-Complex.I) ⊗ₜ[ℝ] (1 : ℝ) := by
    change Φ.toLinearMap _ = _
    rw [hΦ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp [f]
  have hR : Complex.I • Φ ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) = Complex.I ⊗ₜ[ℝ] (1 : ℝ) := by
    change Complex.I • Φ.toLinearMap _ = _
    rw [hΦ]
    simp [f, TensorProduct.smul_tmul']
  rw [hL, hR] at hsmul
  have hrid := congrArg (TensorProduct.rid ℝ ℂ) hsmul
  simp only [TensorProduct.rid_tmul, one_smul] at hrid
  exact neg_I_ne_I hrid

end Witnesses

end HopfAlgebroid
