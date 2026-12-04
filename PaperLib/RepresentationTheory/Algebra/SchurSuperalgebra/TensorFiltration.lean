/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tensor Product Filtrations and Subquotient Factor Isomorphisms

This module develops product filtration submodules `F_R(N, M) ≤ D ⊗[R] Dᵒ` on tensor products of
modules over commutative semirings, canonical factor comparison maps from tensor products of
subquotients into filtration quotients over commutative rings, and induced subquotient `R`-linear
equivalences for direct-summand submodules admitting `R`-linear left inverses as well as
arbitrary nested subspaces over fields. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule`: product filtration submodule
  `F_R(N, M) = LinearMap.range (TensorProduct.map N.subtype M.subtype)`.
* `PaperLib.SchurSuperalgebra.tensorFiltrationInnerMap`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap`: inner quotient map and canonical
  `R`-linear factor comparison map from `(N₂ ⧸ N₁.comap N₂.subtype) ⊗[R] (M₂ ⧸ M₁.comap M₂.subtype)`
  into `(D ⊗[R] Do) ⧸ (F_R(N₁, M₂) ⊔ F_R(N₂, M₁))`.
* `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientToMapEquiv`: canonical `R`-linear
  isomorphism identifying the filtration subquotient of `F_R(N₂, M₂)` with its quotient image.
* `PaperLib.SchurSuperalgebra.tensorFiltrationFactorEquivOfLeftInverse`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientEquivOfLeftInverse`: induced subquotient
  `R`-linear equivalences when `N₂ ↪ D` and `M₂ ↪ Do` admit `R`-linear left inverses.
* `PaperLib.SchurSuperalgebra.tensorFiltrationFactorEquiv`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientEquiv`: unconditional `K`-linear
  equivalences over any field `K`.

## Main results

* `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_eq_map₂`,
  `PaperLib.SchurSuperalgebra.tmul_mem_tensorFiltrationSubmodule`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_bot_left`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_bot_right`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_top`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_mono`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_sup_le`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_stable`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_stable_left`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule_stable_right`: bilinear generation,
  pure-tensor membership, boundary laws, monotonicity, and endomorphism stability of product
  filtration submodules.
* `PaperLib.SchurSuperalgebra.eq_tensorFiltrationFactorMap_of_tmul`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap_range`: uniqueness on pure quotient
  tensors and image characterization of the factor comparison map.
* `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap_injective_of_leftInverse`,
  `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap_injective`: injectivity of the factor
  comparison map under linear left inverses over a commutative ring and unconditionally over a
  field.

A concrete `ℤ × ℤ` example in the module further exhibits proper nested direct-summand submodules
with a nontrivial filtration subquotient factor.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  Section 3, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. XVI, Sections
  1–3, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

tensor product, filtration, subquotient, submodule, Schur superalgebra
-/

public section

open scoped TensorProduct

namespace PaperLib.SchurSuperalgebra

section TensorFiltrationSemiring

variable {R : Type*} [CommSemiring R] {D Do : Type*} [AddCommMonoid D] [Module R D]
  [AddCommMonoid Do] [Module R Do]

/-- Product filtration submodule `F_R(N, M) ≤ D ⊗[R] Do`, defined as the range of
`N ⊗[R] M → D ⊗[R] Do` under the tensor product of canonical inclusions. -/
@[expose] def tensorFiltrationSubmodule (N : Submodule R D) (M : Submodule R Do) :
    Submodule R (D ⊗[R] Do) :=
  LinearMap.range (TensorProduct.map N.subtype M.subtype)

/-- Definitional unfolding of `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule` as the range
of the tensor product of submodule inclusions. -/
theorem tensorFiltrationSubmodule_def (N : Submodule R D) (M : Submodule R Do) :
    tensorFiltrationSubmodule N M = LinearMap.range (TensorProduct.map N.subtype M.subtype) := rfl

/-- `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule` agrees with `Submodule.map₂` of
`TensorProduct.mk`. -/
theorem tensorFiltrationSubmodule_eq_map₂ (N : Submodule R D) (M : Submodule R Do) :
    tensorFiltrationSubmodule N M = Submodule.map₂ (TensorProduct.mk R D Do) N M :=
  TensorProduct.range_mapIncl N M

/-- Any pure tensor `x.1 ⊗ₜ[R] y.1` with `x : N` and `y : M` belongs to
`PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule N M`. -/
theorem tmul_mem_tensorFiltrationSubmodule {N : Submodule R D} {M : Submodule R Do}
    (x : N) (y : M) : x.1 ⊗ₜ[R] y.1 ∈ tensorFiltrationSubmodule N M :=
  ⟨x ⊗ₜ[R] y, rfl⟩

/-- The product filtration submodule vanishes when its left factor is `⊥`. -/
@[simp]
theorem tensorFiltrationSubmodule_bot_left (M : Submodule R Do) :
    tensorFiltrationSubmodule (⊥ : Submodule R D) M = ⊥ := by
  rw [tensorFiltrationSubmodule_eq_map₂, Submodule.map₂_bot_left]

/-- The product filtration submodule vanishes when its right factor is `⊥`. -/
@[simp]
theorem tensorFiltrationSubmodule_bot_right (N : Submodule R D) :
    tensorFiltrationSubmodule N (⊥ : Submodule R Do) = ⊥ := by
  rw [tensorFiltrationSubmodule_eq_map₂, Submodule.map₂_bot_right]

variable (R D Do) in
/-- The product filtration submodule equals `⊤` when both factors are `⊤`. -/
@[simp]
theorem tensorFiltrationSubmodule_top :
    tensorFiltrationSubmodule (⊤ : Submodule R D) (⊤ : Submodule R Do) = ⊤ := by
  rw [tensorFiltrationSubmodule_eq_map₂, TensorProduct.map₂_mk_top_top_eq_top]

/-- Monotonicity of `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule` in both submodule
arguments. -/
@[gcongr]
theorem tensorFiltrationSubmodule_mono {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do}
    (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    tensorFiltrationSubmodule N₁ M₁ ≤ tensorFiltrationSubmodule N₂ M₂ :=
  TensorProduct.range_mapIncl_mono hN hM

/-- For nested submodules `N₁ ≤ N₂` and `M₁ ≤ M₂`, the join `F_R(N₁, M₂) ⊔ F_R(N₂, M₁)` is
contained in `F_R(N₂, M₂)`. -/
theorem tensorFiltrationSubmodule_sup_le {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do}
    (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁ ≤
      tensorFiltrationSubmodule N₂ M₂ :=
  sup_le (tensorFiltrationSubmodule_mono hN le_rfl) (tensorFiltrationSubmodule_mono le_rfl hM)

/-- Joint stability of `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule` under tensor
products `f ⊗ₘ g` of `R`-linear endomorphisms preserving the left and right submodule factors. -/
theorem tensorFiltrationSubmodule_stable {N : Submodule R D} {M : Submodule R Do}
    {f : D →ₗ[R] D} {g : Do →ₗ[R] Do} (hf : ∀ x ∈ N, f x ∈ N) (hg : ∀ y ∈ M, g y ∈ M)
    {z : D ⊗[R] Do} (hz : z ∈ tensorFiltrationSubmodule N M) :
    TensorProduct.map f g z ∈ tensorFiltrationSubmodule N M := by
  rcases hz with ⟨w, rfl⟩
  refine ⟨TensorProduct.map (f.restrict hf) (g.restrict hg) w, ?_⟩
  have hcomp : (TensorProduct.map N.subtype M.subtype).comp
      (TensorProduct.map (f.restrict hf) (g.restrict hg)) =
      (TensorProduct.map f g).comp (TensorProduct.map N.subtype M.subtype) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact LinearMap.congr_fun hcomp w

/-- Stability of `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule` under `R`-linear
endomorphisms preserving the left submodule factor. -/
theorem tensorFiltrationSubmodule_stable_left {N : Submodule R D} (M : Submodule R Do)
    {f : D →ₗ[R] D} (hf : ∀ x ∈ N, f x ∈ N) {z : D ⊗[R] Do}
    (hz : z ∈ tensorFiltrationSubmodule N M) :
    TensorProduct.map f LinearMap.id z ∈ tensorFiltrationSubmodule N M :=
  tensorFiltrationSubmodule_stable hf (fun _ hy ↦ hy) hz

/-- Stability of `PaperLib.SchurSuperalgebra.tensorFiltrationSubmodule` under `R`-linear
endomorphisms preserving the right submodule factor. -/
theorem tensorFiltrationSubmodule_stable_right (N : Submodule R D) {M : Submodule R Do}
    {g : Do →ₗ[R] Do} (hg : ∀ y ∈ M, g y ∈ M) {z : D ⊗[R] Do}
    (hz : z ∈ tensorFiltrationSubmodule N M) :
    TensorProduct.map LinearMap.id g z ∈ tensorFiltrationSubmodule N M :=
  tensorFiltrationSubmodule_stable (fun _ hx ↦ hx) hg hz

end TensorFiltrationSemiring

section TensorFiltrationRingLeftInverse

private lemma mkQ_comp_leftInverse_apply_of_le {R : Type*} [CommRing R] {D : Type*}
    [AddCommGroup D] [Module R D] {N₁ N₂ : Submodule R D} (hN : N₁ ≤ N₂) {rN : D →ₗ[R] N₂}
    (hrN : rN.comp N₂.subtype = LinearMap.id) (x : N₁) :
    (N₁.comap N₂.subtype).mkQ (rN x.1) = 0 := by
  have hrNx : rN x.1 = ⟨x.1, hN x.2⟩ := LinearMap.congr_fun hrN ⟨x.1, hN x.2⟩
  rw [hrNx, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact x.2

end TensorFiltrationRingLeftInverse

section TensorFiltrationRing

variable {R : Type*} [CommRing R] {D Do : Type*} [AddCommGroup D] [Module R D]
  [AddCommGroup Do] [Module R Do]

/-- Auxiliary `R`-linear map sending `ȳ ∈ M₂ ⧸ (M₁ ∩ M₂)` to the class of `x ⊗ₜ y` in
`(D ⊗[R] Do) ⧸ (F_R(N₁, M₂) ⊔ F_R(N₂, M₁))`. -/
@[expose] def tensorFiltrationInnerMap (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) (x : N₂) :
    (M₂ ⧸ M₁.comap M₂.subtype) →ₗ[R]
      (D ⊗[R] Do) ⧸ (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁) :=
  (M₁.comap M₂.subtype).liftQ
    ((tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ.comp
      ((TensorProduct.mk R D Do x.1).comp M₂.subtype))
    (fun ⟨y, _⟩ hy₁ ↦ by
      rw [Submodule.mem_comap] at hy₁
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_right ⟨x ⊗ₜ[R] ⟨y, hy₁⟩, rfl⟩)

/-- Definitional unfolding of `PaperLib.SchurSuperalgebra.tensorFiltrationInnerMap`. -/
theorem tensorFiltrationInnerMap_def (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) (x : N₂) :
    tensorFiltrationInnerMap N₁ N₂ M₁ M₂ x =
      (M₁.comap M₂.subtype).liftQ
        ((tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ.comp
          ((TensorProduct.mk R D Do x.1).comp M₂.subtype))
        (fun ⟨y, _⟩ hy₁ ↦ by
          rw [Submodule.mem_comap] at hy₁
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact Submodule.mem_sup_right ⟨x ⊗ₜ[R] ⟨y, hy₁⟩, rfl⟩) := rfl

/-- Evaluation of `PaperLib.SchurSuperalgebra.tensorFiltrationInnerMap` on a quotient class
`ȳ ∈ M₂ ⧸ (M₁ ∩ M₂)`. -/
@[simp, grind =]
theorem tensorFiltrationInnerMap_mk (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) (x : N₂)
    (y : M₂) :
    tensorFiltrationInnerMap N₁ N₂ M₁ M₂ x (Submodule.Quotient.mk y) =
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ (x.1 ⊗ₜ[R] y.1) :=
  rfl

/-- Canonical `R`-linear map from `(N₂ ⧸ (N₁ ∩ N₂)) ⊗[R] (M₂ ⧸ (M₁ ∩ M₂))` to the filtration
quotient `(D ⊗[R] Do) ⧸ (F_R(N₁, M₂) ⊔ F_R(N₂, M₁))`. -/
@[expose] def tensorFiltrationFactorMap (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) :
    (N₂ ⧸ N₁.comap N₂.subtype) ⊗[R] (M₂ ⧸ M₁.comap M₂.subtype) →ₗ[R]
      (D ⊗[R] Do) ⧸ (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁) :=
  TensorProduct.lift <|
    (N₁.comap N₂.subtype).liftQ {
      toFun := tensorFiltrationInnerMap N₁ N₂ M₁ M₂
      map_add' := fun x₁ x₂ ↦ by ext y; simp [TensorProduct.add_tmul]
      map_smul' := fun c x ↦ by
        ext y
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          tensorFiltrationInnerMap_mk, Submodule.coe_smul_of_tower]
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul'] }
      (fun ⟨x, _⟩ hx₁ ↦ by
        rw [Submodule.mem_comap] at hx₁; rw [LinearMap.mem_ker]; ext y
        simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.mkQ_apply, tensorFiltrationInnerMap_mk, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_left ⟨⟨x, hx₁⟩ ⊗ₜ[R] y, rfl⟩)

/-- Definitional unfolding of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap`. -/
theorem tensorFiltrationFactorMap_def (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) :
    tensorFiltrationFactorMap N₁ N₂ M₁ M₂ =
      TensorProduct.lift
        ((N₁.comap N₂.subtype).liftQ {
          toFun := tensorFiltrationInnerMap N₁ N₂ M₁ M₂
          map_add' := fun x₁ x₂ ↦ by ext y; simp [TensorProduct.add_tmul]
          map_smul' := fun c x ↦ by
            ext y
            simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
              tensorFiltrationInnerMap_mk, Submodule.coe_smul_of_tower]
            rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul'] }
          (fun ⟨x, _⟩ hx₁ ↦ by
            rw [Submodule.mem_comap] at hx₁; rw [LinearMap.mem_ker]; ext y
            simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
              Submodule.mkQ_apply, tensorFiltrationInnerMap_mk, Submodule.Quotient.mk_eq_zero]
            exact Submodule.mem_sup_left ⟨⟨x, hx₁⟩ ⊗ₜ[R] y, rfl⟩)) := rfl

/-- Evaluation of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap` on a pure tensor of
quotient classes `x̄ ⊗ₜ ȳ`. -/
@[simp, grind =]
theorem tensorFiltrationFactorMap_tmul (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) (x : N₂)
    (y : M₂) :
    tensorFiltrationFactorMap N₁ N₂ M₁ M₂
      (Submodule.Quotient.mk x ⊗ₜ[R] Submodule.Quotient.mk y) =
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ (x.1 ⊗ₜ[R] y.1) :=
  rfl

/-- Uniqueness of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap`: any `R`-linear map out of
`(N₂ ⧸ (N₁ ∩ N₂)) ⊗[R] (M₂ ⧸ (M₁ ∩ M₂))` sending every pure quotient tensor `x̄ ⊗ₜ ȳ` to the
class of `x ⊗ₜ y` modulo `F_R(N₁, M₂) ⊔ F_R(N₂, M₁)` coincides with
`PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap`. -/
theorem eq_tensorFiltrationFactorMap_of_tmul (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do)
    {L : (N₂ ⧸ N₁.comap N₂.subtype) ⊗[R] (M₂ ⧸ M₁.comap M₂.subtype) →ₗ[R]
      (D ⊗[R] Do) ⧸ (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁)}
    (hL : ∀ (x : N₂) (y : M₂), L (Submodule.Quotient.mk x ⊗ₜ[R] Submodule.Quotient.mk y) =
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ (x.1 ⊗ₜ[R] y.1)) :
    L = tensorFiltrationFactorMap N₁ N₂ M₁ M₂ :=
  TensorProduct.ext' fun qx qy ↦
    Submodule.Quotient.induction_on _ qx fun x ↦
      Submodule.Quotient.induction_on _ qy fun y ↦ hL x y

/-- Range of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap` as the quotient image of
`F_R(N₂, M₂)`. -/
theorem tensorFiltrationFactorMap_range (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) :
    LinearMap.range (tensorFiltrationFactorMap N₁ N₂ M₁ M₂) =
      (tensorFiltrationSubmodule N₂ M₂).map
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ := by
  have hcomp : (tensorFiltrationFactorMap N₁ N₂ M₁ M₂).comp
      (TensorProduct.map (N₁.comap N₂.subtype).mkQ (M₁.comap M₂.subtype).mkQ) =
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ.comp
        (TensorProduct.map N₂.subtype M₂.subtype) := TensorProduct.ext' fun _ _ ↦ rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine TensorProduct.inductionOn
      (motive := fun z ↦ tensorFiltrationFactorMap N₁ N₂ M₁ M₂ z ∈
        (tensorFiltrationSubmodule N₂ M₂).map
          (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ)
      z ?_ (fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hz₁ hz₂)
    intro qx qy
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (N₁.comap N₂.subtype) qx
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (M₁.comap M₂.subtype) qy
    exact ⟨x.1 ⊗ₜ[R] y.1, ⟨x ⊗ₜ[R] y, rfl⟩, rfl⟩
  · rintro _ ⟨w, ⟨z, rfl⟩, rfl⟩
    exact ⟨TensorProduct.map (N₁.comap N₂.subtype).mkQ (M₁.comap M₂.subtype).mkQ z,
      LinearMap.congr_fun hcomp z⟩

/-- Over a commutative ring `R`, when `N₁ ≤ N₂`, `M₁ ≤ M₂`, and the inclusions `N₂ ↪ D` and
`M₂ ↪ Do` admit `R`-linear left inverses, `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap`
is injective. -/
theorem tensorFiltrationFactorMap_injective_of_leftInverse
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) :
    Function.Injective (tensorFiltrationFactorMap N₁ N₂ M₁ M₂) := by
  obtain ⟨rN, hrN⟩ := hrN
  obtain ⟨rM, hrM⟩ := hrM
  -- Step 1: project `D` and `Do` onto the subquotients via the retractions `rN` and `rM`
  let pN : D →ₗ[R] N₂ ⧸ N₁.comap N₂.subtype := (N₁.comap N₂.subtype).mkQ.comp rN
  let pM : Do →ₗ[R] M₂ ⧸ M₁.comap M₂.subtype := (M₁.comap M₂.subtype).mkQ.comp rM
  have hpN : ∀ x : N₁, pN x.1 = 0 := mkQ_comp_leftInverse_apply_of_le hN hrN
  have hpM : ∀ y : M₁, pM y.1 = 0 := mkQ_comp_leftInverse_apply_of_le hM hrM
  -- Step 2: descend `pN ⊗ₘ pM` across `F_R(N₁, M₂) ⊔ F_R(N₂, M₁)`
  let ψ := (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).liftQ
    (TensorProduct.map pN pM) (sup_le (by
      rintro _ ⟨z, rfl⟩
      have h0 : (TensorProduct.map pN pM).comp (TensorProduct.map N₁.subtype M₂.subtype) = 0 :=
        TensorProduct.ext' fun x y ↦ by simp [hpN x]
      exact LinearMap.congr_fun h0 z) (by
      rintro _ ⟨z, rfl⟩
      have h0 : (TensorProduct.map pN pM).comp (TensorProduct.map N₂.subtype M₁.subtype) = 0 :=
        TensorProduct.ext' fun x y ↦ by simp [hpM y]
      exact LinearMap.congr_fun h0 z))
  -- Step 3: verify `ψ` is a left inverse to `tensorFiltrationFactorMap N₁ N₂ M₁ M₂`
  have hleft : ψ.comp (tensorFiltrationFactorMap N₁ N₂ M₁ M₂) = LinearMap.id := by
    apply TensorProduct.ext'; intro qx qy
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (N₁.comap N₂.subtype) qx
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (M₁.comap M₂.subtype) qy
    have hx : rN x.1 = x := LinearMap.congr_fun hrN x
    have hy : rM y.1 = y := LinearMap.congr_fun hrM y
    simp [ψ, pN, pM, hx, hy]
  exact Function.LeftInverse.injective (LinearMap.congr_fun hleft)

/-- Over a commutative ring `R`, when `N₁ ≤ N₂`, `M₁ ≤ M₂`, and the inclusions `N₂ ↪ D` and
`M₂ ↪ Do` admit `R`-linear left inverses, `PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap`
induces an `R`-linear isomorphism onto the filtration subquotient. -/
@[expose] noncomputable def tensorFiltrationFactorEquivOfLeftInverse
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) :
    (N₂ ⧸ N₁.comap N₂.subtype) ⊗[R] (M₂ ⧸ M₁.comap M₂.subtype) ≃ₗ[R]
      (tensorFiltrationSubmodule N₂ M₂).map
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ :=
  (LinearEquiv.ofInjective (tensorFiltrationFactorMap N₁ N₂ M₁ M₂)
    (tensorFiltrationFactorMap_injective_of_leftInverse hN hM hrN hrM)).trans
      (LinearEquiv.ofEq _ _ (tensorFiltrationFactorMap_range N₁ N₂ M₁ M₂))

/-- Definitional unfolding of
`PaperLib.SchurSuperalgebra.tensorFiltrationFactorEquivOfLeftInverse`. -/
theorem tensorFiltrationFactorEquivOfLeftInverse_def
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) :
    tensorFiltrationFactorEquivOfLeftInverse hN hM hrN hrM =
      (LinearEquiv.ofInjective (tensorFiltrationFactorMap N₁ N₂ M₁ M₂)
        (tensorFiltrationFactorMap_injective_of_leftInverse hN hM hrN hrM)).trans
          (LinearEquiv.ofEq _ _ (tensorFiltrationFactorMap_range N₁ N₂ M₁ M₂)) := rfl

/-- Evaluation of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorEquivOfLeftInverse` on a pure
tensor of quotient classes `x̄ ⊗ₜ ȳ`, coerced into the ambient quotient module. -/
@[simp]
theorem tensorFiltrationFactorEquivOfLeftInverse_coe_tmul
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) (x : N₂) (y : M₂) :
    ((tensorFiltrationFactorEquivOfLeftInverse hN hM hrN hrM
      (Submodule.Quotient.mk x ⊗ₜ[R] Submodule.Quotient.mk y) :
      (tensorFiltrationSubmodule N₂ M₂).map
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ) :
      (D ⊗[R] Do) ⧸ (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁)) =
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ (x.1 ⊗ₜ[R] y.1) :=
  rfl

/-- Inverse of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorEquivOfLeftInverse` on the
quotient class of a pure tensor `x ⊗ₜ y` for `x : N₂`, `y : M₂`. -/
@[simp]
theorem tensorFiltrationFactorEquivOfLeftInverse_symm_mk
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) (x : N₂) (y : M₂)
    (hxy : Submodule.Quotient.mk (x.1 ⊗ₜ[R] y.1) ∈ (tensorFiltrationSubmodule N₂ M₂).map
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ) :
    (tensorFiltrationFactorEquivOfLeftInverse hN hM hrN hrM).symm
      ⟨Submodule.Quotient.mk (x.1 ⊗ₜ[R] y.1), hxy⟩ =
      Submodule.Quotient.mk x ⊗ₜ[R] Submodule.Quotient.mk y :=
  (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext rfl)

/-- Canonical `R`-linear isomorphism identifying the filtration subquotient
`F_R(N₂, M₂) ⧸ ((F_R(N₁, M₂) ⊔ F_R(N₂, M₁)) ∩ F_R(N₂, M₂))` with the quotient image of
`F_R(N₂, M₂)` modulo `F_R(N₁, M₂) ⊔ F_R(N₂, M₁)`. -/
@[expose] noncomputable def tensorFiltrationSubquotientToMapEquiv
    (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) :
    (tensorFiltrationSubmodule N₂ M₂ ⧸
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).comap
        (tensorFiltrationSubmodule N₂ M₂).subtype) ≃ₗ[R]
      (tensorFiltrationSubmodule N₂ M₂).map
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ :=
  (LinearEquiv.ofInjective
    (((tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).comap
      (tensorFiltrationSubmodule N₂ M₂).subtype).liftQ
      ((tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ.comp
        (tensorFiltrationSubmodule N₂ M₂).subtype)
      (by rw [LinearMap.ker_comp, Submodule.ker_mkQ]))
    (LinearMap.ker_eq_bot.mp <| Submodule.ker_liftQ_eq_bot' _ _
      (by rw [LinearMap.ker_comp, Submodule.ker_mkQ]))).trans
    (LinearEquiv.ofEq _
      ((tensorFiltrationSubmodule N₂ M₂).map
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ)
      (by rw [Submodule.range_liftQ, LinearMap.range_comp, Submodule.range_subtype]))

/-- Definitional unfolding of `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientToMapEquiv`. -/
theorem tensorFiltrationSubquotientToMapEquiv_def
    (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) :
    tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂ =
      (LinearEquiv.ofInjective
        (((tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).comap
          (tensorFiltrationSubmodule N₂ M₂).subtype).liftQ
          ((tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ.comp
            (tensorFiltrationSubmodule N₂ M₂).subtype)
          (by rw [LinearMap.ker_comp, Submodule.ker_mkQ]))
        (LinearMap.ker_eq_bot.mp <| Submodule.ker_liftQ_eq_bot' _ _
          (by rw [LinearMap.ker_comp, Submodule.ker_mkQ]))).trans
        (LinearEquiv.ofEq _
          ((tensorFiltrationSubmodule N₂ M₂).map
            (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ)
          (by rw [Submodule.range_liftQ, LinearMap.range_comp, Submodule.range_subtype])) := rfl

/-- Evaluation of `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientToMapEquiv` on a quotient
class `z̄` for `z : tensorFiltrationSubmodule N₂ M₂`, coerced into the ambient quotient module. -/
@[simp]
theorem tensorFiltrationSubquotientToMapEquiv_coe_mk
    (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) (z : tensorFiltrationSubmodule N₂ M₂) :
    ((tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂ (Submodule.Quotient.mk z) :
      (tensorFiltrationSubmodule N₂ M₂).map
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ) :
      (D ⊗[R] Do) ⧸ (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁)) =
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ z.1 := rfl

/-- Inverse of `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientToMapEquiv` on the quotient
image class of `z : tensorFiltrationSubmodule N₂ M₂`. -/
@[simp]
theorem tensorFiltrationSubquotientToMapEquiv_symm_mk
    (N₁ N₂ : Submodule R D) (M₁ M₂ : Submodule R Do) (z : tensorFiltrationSubmodule N₂ M₂)
    (hz : Submodule.Quotient.mk z.1 ∈ (tensorFiltrationSubmodule N₂ M₂).map
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ) :
    (tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂).symm ⟨Submodule.Quotient.mk z.1, hz⟩ =
      Submodule.Quotient.mk z :=
  (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext rfl)

/-- Over a commutative ring `R`, when `N₁ ≤ N₂`, `M₁ ≤ M₂`, and the inclusions `N₂ ↪ D` and
`M₂ ↪ Do` admit `R`-linear left inverses, `(N₂ ⧸ (N₁ ∩ N₂)) ⊗[R] (M₂ ⧸ (M₁ ∩ M₂))` is canonically
`R`-linearly isomorphic to the filtration subquotient
`F_R(N₂, M₂) ⧸ ((F_R(N₁, M₂) ⊔ F_R(N₂, M₁)) ∩ F_R(N₂, M₂))`. -/
@[expose] noncomputable def tensorFiltrationSubquotientEquivOfLeftInverse
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) :
    (N₂ ⧸ N₁.comap N₂.subtype) ⊗[R] (M₂ ⧸ M₁.comap M₂.subtype) ≃ₗ[R]
      (tensorFiltrationSubmodule N₂ M₂ ⧸
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).comap
          (tensorFiltrationSubmodule N₂ M₂).subtype) :=
  (tensorFiltrationFactorEquivOfLeftInverse hN hM hrN hrM).trans
    (tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂).symm

/-- Definitional unfolding of
`PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientEquivOfLeftInverse`. -/
theorem tensorFiltrationSubquotientEquivOfLeftInverse_def
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) :
    tensorFiltrationSubquotientEquivOfLeftInverse hN hM hrN hrM =
      (tensorFiltrationFactorEquivOfLeftInverse hN hM hrN hrM).trans
        (tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂).symm := rfl

/-- Evaluation of `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientEquivOfLeftInverse` on a
pure tensor of quotient classes `x̄ ⊗ₜ ȳ`. -/
@[simp]
theorem tensorFiltrationSubquotientEquivOfLeftInverse_tmul
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) (x : N₂) (y : M₂) :
    tensorFiltrationSubquotientEquivOfLeftInverse hN hM hrN hrM
      (Submodule.Quotient.mk x ⊗ₜ[R] Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨x.1 ⊗ₜ[R] y.1, tmul_mem_tensorFiltrationSubmodule x y⟩ := by
  apply (tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂).injective
  rw [tensorFiltrationSubquotientEquivOfLeftInverse_def, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact Subtype.ext rfl

/-- Inverse of `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientEquivOfLeftInverse` on the
subquotient class of a pure tensor `x ⊗ₜ y` for `x : N₂`, `y : M₂`. -/
@[simp]
theorem tensorFiltrationSubquotientEquivOfLeftInverse_symm_mk
    {N₁ N₂ : Submodule R D} {M₁ M₂ : Submodule R Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (hrN : ∃ rN : D →ₗ[R] N₂, rN.comp N₂.subtype = LinearMap.id)
    (hrM : ∃ rM : Do →ₗ[R] M₂, rM.comp M₂.subtype = LinearMap.id) (x : N₂) (y : M₂)
    (hxy : x.1 ⊗ₜ[R] y.1 ∈ tensorFiltrationSubmodule N₂ M₂) :
    (tensorFiltrationSubquotientEquivOfLeftInverse hN hM hrN hrM).symm
      (Submodule.Quotient.mk ⟨x.1 ⊗ₜ[R] y.1, hxy⟩) =
      Submodule.Quotient.mk x ⊗ₜ[R] Submodule.Quotient.mk y :=
  (LinearEquiv.symm_apply_eq _).mpr
    (tensorFiltrationSubquotientEquivOfLeftInverse_tmul hN hM hrN hrM x y).symm

end TensorFiltrationRing

section TensorFiltrationField

variable {K : Type*} [Field K] {D Do : Type*} [AddCommGroup D] [Module K D]
  [AddCommGroup Do] [Module K Do]

/-- Over a field `K`, when `N₁ ≤ N₂` and `M₁ ≤ M₂`,
`PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap` is injective. -/
theorem tensorFiltrationFactorMap_injective {N₁ N₂ : Submodule K D} {M₁ M₂ : Submodule K Do}
    (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    Function.Injective (tensorFiltrationFactorMap N₁ N₂ M₁ M₂) :=
  tensorFiltrationFactorMap_injective_of_leftInverse hN hM
    (N₂.subtype.exists_leftInverse_of_injective N₂.ker_subtype)
    (M₂.subtype.exists_leftInverse_of_injective M₂.ker_subtype)

/-- Over a field `K`, when `N₁ ≤ N₂` and `M₁ ≤ M₂`,
`PaperLib.SchurSuperalgebra.tensorFiltrationFactorMap` induces a `K`-linear isomorphism onto the
filtration subquotient. -/
@[expose] noncomputable def tensorFiltrationFactorEquiv {N₁ N₂ : Submodule K D}
    {M₁ M₂ : Submodule K Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    (N₂ ⧸ N₁.comap N₂.subtype) ⊗[K] (M₂ ⧸ M₁.comap M₂.subtype) ≃ₗ[K]
      (tensorFiltrationSubmodule N₂ M₂).map
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ :=
  (LinearEquiv.ofInjective (tensorFiltrationFactorMap N₁ N₂ M₁ M₂)
    (tensorFiltrationFactorMap_injective hN hM)).trans
      (LinearEquiv.ofEq _ _ (tensorFiltrationFactorMap_range N₁ N₂ M₁ M₂))

/-- Definitional unfolding of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorEquiv`. -/
theorem tensorFiltrationFactorEquiv_def {N₁ N₂ : Submodule K D} {M₁ M₂ : Submodule K Do}
    (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    tensorFiltrationFactorEquiv hN hM =
      (LinearEquiv.ofInjective (tensorFiltrationFactorMap N₁ N₂ M₁ M₂)
        (tensorFiltrationFactorMap_injective hN hM)).trans
          (LinearEquiv.ofEq _ _ (tensorFiltrationFactorMap_range N₁ N₂ M₁ M₂)) := rfl

/-- Evaluation of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorEquiv` on a pure tensor of
quotient classes `x̄ ⊗ₜ ȳ`, coerced into the ambient quotient module. -/
@[simp]
theorem tensorFiltrationFactorEquiv_coe_tmul {N₁ N₂ : Submodule K D} {M₁ M₂ : Submodule K Do}
    (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) (x : N₂) (y : M₂) :
    ((tensorFiltrationFactorEquiv hN hM
      (Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y) :
      (tensorFiltrationSubmodule N₂ M₂).map
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ) :
      (D ⊗[K] Do) ⧸ (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁)) =
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ (x.1 ⊗ₜ[K] y.1) :=
  rfl

/-- Inverse of `PaperLib.SchurSuperalgebra.tensorFiltrationFactorEquiv` on the quotient class of a
pure tensor `x ⊗ₜ y` for `x : N₂`, `y : M₂`. -/
@[simp]
theorem tensorFiltrationFactorEquiv_symm_mk {N₁ N₂ : Submodule K D} {M₁ M₂ : Submodule K Do}
    (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) (x : N₂) (y : M₂)
    (hxy : Submodule.Quotient.mk (x.1 ⊗ₜ[K] y.1) ∈ (tensorFiltrationSubmodule N₂ M₂).map
      (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).mkQ) :
    (tensorFiltrationFactorEquiv hN hM).symm ⟨Submodule.Quotient.mk (x.1 ⊗ₜ[K] y.1), hxy⟩ =
      Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y :=
  (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext rfl)

/-- Over a field `K`, when `N₁ ≤ N₂` and `M₁ ≤ M₂`,
`(N₂ ⧸ (N₁ ∩ N₂)) ⊗[K] (M₂ ⧸ (M₁ ∩ M₂))` is canonically `K`-linearly isomorphic to the filtration
subquotient `F_K(N₂, M₂) ⧸ ((F_K(N₁, M₂) ⊔ F_K(N₂, M₁)) ∩ F_K(N₂, M₂))`. -/
@[expose] noncomputable def tensorFiltrationSubquotientEquiv
    {N₁ N₂ : Submodule K D} {M₁ M₂ : Submodule K Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    (N₂ ⧸ N₁.comap N₂.subtype) ⊗[K] (M₂ ⧸ M₁.comap M₂.subtype) ≃ₗ[K]
      (tensorFiltrationSubmodule N₂ M₂ ⧸
        (tensorFiltrationSubmodule N₁ M₂ ⊔ tensorFiltrationSubmodule N₂ M₁).comap
          (tensorFiltrationSubmodule N₂ M₂).subtype) :=
  (tensorFiltrationFactorEquiv hN hM).trans
    (tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂).symm

/-- Definitional unfolding of `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientEquiv`. -/
theorem tensorFiltrationSubquotientEquiv_def
    {N₁ N₂ : Submodule K D} {M₁ M₂ : Submodule K Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    tensorFiltrationSubquotientEquiv hN hM =
      (tensorFiltrationFactorEquiv hN hM).trans
        (tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂).symm := rfl

/-- Evaluation of `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientEquiv` on a pure tensor
of quotient classes `x̄ ⊗ₜ ȳ`. -/
@[simp]
theorem tensorFiltrationSubquotientEquiv_tmul
    {N₁ N₂ : Submodule K D} {M₁ M₂ : Submodule K Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (x : N₂) (y : M₂) :
    tensorFiltrationSubquotientEquiv hN hM
      (Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨x.1 ⊗ₜ[K] y.1, tmul_mem_tensorFiltrationSubmodule x y⟩ := by
  apply (tensorFiltrationSubquotientToMapEquiv N₁ N₂ M₁ M₂).injective
  rw [tensorFiltrationSubquotientEquiv_def, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact Subtype.ext rfl

/-- Inverse of `PaperLib.SchurSuperalgebra.tensorFiltrationSubquotientEquiv` on the subquotient
class of a pure tensor `x ⊗ₜ y` for `x : N₂`, `y : M₂`. -/
@[simp]
theorem tensorFiltrationSubquotientEquiv_symm_mk
    {N₁ N₂ : Submodule K D} {M₁ M₂ : Submodule K Do} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂)
    (x : N₂) (y : M₂) (hxy : x.1 ⊗ₜ[K] y.1 ∈ tensorFiltrationSubmodule N₂ M₂) :
    (tensorFiltrationSubquotientEquiv hN hM).symm
      (Submodule.Quotient.mk ⟨x.1 ⊗ₜ[K] y.1, hxy⟩) =
      Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y :=
  (LinearEquiv.symm_apply_eq _).mpr
    (tensorFiltrationSubquotientEquiv_tmul hN hM x y).symm

end TensorFiltrationField

section Examples

private def prodLiftInt (f g : ℤ × ℤ →ₗ[ℤ] ℤ) : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  TensorProduct.lift (((LinearMap.lsmul ℤ ℤ).comp f).compl₂ g)

private lemma tensorFiltrationSubmodule_le_ker_prodLiftInt_of_left
    {f g : ℤ × ℤ →ₗ[ℤ] ℤ} {N : Submodule ℤ (ℤ × ℤ)} (M : Submodule ℤ (ℤ × ℤ))
    (hf : ∀ x ∈ N, f x = 0) :
    tensorFiltrationSubmodule N M ≤ LinearMap.ker (prodLiftInt f g) := by
  rintro _ ⟨w, rfl⟩
  have h0 : (prodLiftInt f g).comp (TensorProduct.map N.subtype M.subtype) = 0 :=
    TensorProduct.ext' fun ⟨x, hx⟩ y ↦ by
      change f x * g y.1 = 0
      rw [hf x hx, zero_mul]
  exact LinearMap.congr_fun h0 w

private lemma tensorFiltrationSubmodule_le_ker_prodLiftInt_of_right
    {f g : ℤ × ℤ →ₗ[ℤ] ℤ} (N : Submodule ℤ (ℤ × ℤ)) {M : Submodule ℤ (ℤ × ℤ)}
    (hg : ∀ y ∈ M, g y = 0) :
    tensorFiltrationSubmodule N M ≤ LinearMap.ker (prodLiftInt f g) := by
  rintro _ ⟨w, rfl⟩
  have h0 : (prodLiftInt f g).comp (TensorProduct.map N.subtype M.subtype) = 0 :=
    TensorProduct.ext' fun x ⟨y, hy⟩ ↦ by
      change f x.1 * g y = 0
      rw [hg y hy, mul_zero]
  exact LinearMap.congr_fun h0 w

-- Concrete non-degenerate example on `ℤ × ℤ` exhibiting nested submodules `⊥ < N₁ < N₂ = ⊤`
-- whose product filtration step `F_ℤ(N₁, N₁)` is strictly between `⊥` and `⊤` and whose filtration
-- subquotient factor is nontrivial and isomorphic to
-- `(N₂ ⧸ (N₁ ∩ N₂)) ⊗[ℤ] (N₂ ⧸ (N₁ ∩ N₂))`.
example :
    ∃ N₁ N₂ : Submodule ℤ (ℤ × ℤ),
      N₁ ≠ ⊥ ∧ N₁ < N₂ ∧
        tensorFiltrationSubmodule N₁ N₁ ≠ ⊥ ∧
        tensorFiltrationSubmodule N₁ N₁ ≠ ⊤ ∧
        Nontrivial ((tensorFiltrationSubmodule N₂ N₂).map
          (tensorFiltrationSubmodule N₁ N₂ ⊔ tensorFiltrationSubmodule N₂ N₁).mkQ) ∧
        Nonempty (((N₂ ⧸ N₁.comap N₂.subtype) ⊗[ℤ] (N₂ ⧸ N₁.comap N₂.subtype)) ≃ₗ[ℤ]
          (tensorFiltrationSubmodule N₂ N₂).map
            (tensorFiltrationSubmodule N₁ N₂ ⊔ tensorFiltrationSubmodule N₂ N₁).mkQ) := by
  -- Step 1: set `N₁ = ker snd` and `N₂ = ⊤`, verifying strict nesting `⊥ < N₁ < N₂`
  let N₁ : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let N₂ : Submodule ℤ (ℤ × ℤ) := ⊤
  have hN₁_ne_bot : N₁ ≠ ⊥ := fun h ↦ by
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) := h ▸ rfl
    simp at hmem
  have hN₁_lt : N₁ < N₂ := lt_of_le_of_ne le_top fun h ↦ by
    have hmem : ((0 : ℤ), (1 : ℤ)) ∈ N₁ := h.symm ▸ Submodule.mem_top
    exact one_ne_zero hmem
  -- Step 2: separate `F_ℤ(N₁, N₁)` from `⊥` using `φ₁ = fst ⊗ fst`
  let φ₁ := prodLiftInt (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)
  let φ₂ := prodLiftInt (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
  have hF_ne_bot : tensorFiltrationSubmodule N₁ N₁ ≠ ⊥ := fun h ↦ by
    have hz : ((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)) ∈ tensorFiltrationSubmodule N₁ N₁ :=
      ⟨⟨(1, 0), rfl⟩ ⊗ₜ[ℤ] ⟨(1, 0), rfl⟩, rfl⟩
    rw [h, Submodule.mem_bot] at hz
    have hval := congr_arg φ₁ hz
    rw [map_zero] at hval
    exact one_ne_zero hval
  -- Step 3: show `F_ℤ(N₁, N₂) ⊔ F_ℤ(N₂, N₁) ≤ ker φ₂` to separate `F_ℤ(N₁, N₁)` from `⊤`
  have hker₂ : tensorFiltrationSubmodule N₁ N₂ ⊔ tensorFiltrationSubmodule N₂ N₁ ≤
      LinearMap.ker φ₂ :=
    sup_le
      (tensorFiltrationSubmodule_le_ker_prodLiftInt_of_left N₂ fun _ hx ↦ hx)
      (tensorFiltrationSubmodule_le_ker_prodLiftInt_of_right N₂ fun _ hy ↦ hy)
  have hF_ne_top : tensorFiltrationSubmodule N₁ N₁ ≠ ⊤ := fun h ↦ by
    have htop : ((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)) ∈ tensorFiltrationSubmodule N₁ N₁ :=
      h.symm ▸ Submodule.mem_top
    have hz : ((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)) ∈
        tensorFiltrationSubmodule N₁ N₂ ⊔ tensorFiltrationSubmodule N₂ N₁ :=
      Submodule.mem_sup_left (tensorFiltrationSubmodule_mono le_rfl le_top htop)
    exact one_ne_zero (hker₂ hz)
  -- Step 4: exhibit nontriviality of the subquotient factor and invoke the retraction equivalence
  have hnt : Nontrivial ((tensorFiltrationSubmodule N₂ N₂).map
      (tensorFiltrationSubmodule N₁ N₂ ⊔ tensorFiltrationSubmodule N₂ N₁).mkQ) := by
    refine ⟨0, ⟨(tensorFiltrationSubmodule N₁ N₂ ⊔ tensorFiltrationSubmodule N₂ N₁).mkQ
      (((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))),
      ⟨((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)),
        ⟨⟨(0, 1), trivial⟩ ⊗ₜ[ℤ] ⟨(0, 1), trivial⟩, rfl⟩, rfl⟩⟩, fun h ↦ ?_⟩
    have hzero : (tensorFiltrationSubmodule N₁ N₂ ⊔ tensorFiltrationSubmodule N₂ N₁).mkQ
        (((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))) = 0 := (congr_arg Subtype.val h).symm
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    exact one_ne_zero (hker₂ hzero)
  have hr₂ : ∃ rN : ℤ × ℤ →ₗ[ℤ] N₂, rN.comp N₂.subtype = LinearMap.id :=
    ⟨(Submodule.topEquiv (R := ℤ) (M := ℤ × ℤ)).symm.toLinearMap,
      LinearMap.ext fun _ ↦ Subtype.ext rfl⟩
  exact ⟨N₁, N₂, hN₁_ne_bot, hN₁_lt, hF_ne_bot, hF_ne_top, hnt,
    ⟨tensorFiltrationFactorEquivOfLeftInverse hN₁_lt.le hN₁_lt.le hr₂ hr₂⟩⟩

end Examples

end PaperLib.SchurSuperalgebra
