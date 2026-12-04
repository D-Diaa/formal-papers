/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.AlgebraicGeometry.Modules.Connection.Higgs

/-!
# Tensor Products, Symmetric-Group Equivariance, and Exterior Powers of Higgs Modules

Building on `PaperLib.AlgebraicGeometry.Modules.Connection.Higgs`, this module develops the
representation theory and monoidal structure of `AlgebraicGeometry.HiggsModule A Ω E` over a
commutative ring `A` and `A`-module `Ω`:

1. **Homomorphisms, isomorphisms, invariant submodules, and quotients**: `HiggsModule.IsHom`,
   bundled `HiggsModule.Hom` and `HiggsModule.Iso`, `HiggsModule.IsInvariantSubmodule`,
   `HiggsModule.restrict`, and `HiggsModule.quotient`.
2. **Binary tensor product and nilpotence subadditivity**: `HiggsModule.tensor`,
   `HiggsModule.tensorMap`, `HiggsModule.tensorComm`, `HiggsModule.tensorAssoc`, and
   `HasNilpotenceLevel.tensor`.
3. **Iterated `k`-fold tensor power and `𝔖_k`-equivariance**: `HiggsModule.tensorPower` on
   `⨂[A] _ : Fin k, E`, `HiggsModule.isHom_tensorPower_reindex`, and
   `HasNilpotenceLevel.tensorPower` (`k * N`).
4. **Antisymmetric tensor power and rational projector**: `HiggsModule.antisymmetricSubmodule`,
   `HiggsModule.antisymmetricTensorPower`, and over a `ℚ`-algebra, the Higgs-equivariant
   idempotent `HiggsModule.antisymmetrizer`.
5. **Algebraic separation witnesses over `ℚ`**: strict nilpotence jump `1 → 2` on
   `jordanFinTwoHiggsModule.tensor jordanFinTwoHiggsModule`, nonzero antisymmetric `2`-tensor,
   and a `ℚ`-linear map failing `IsHom`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `AlgebraicGeometry.HiggsModule.IsHom`, `AlgebraicGeometry.HiggsModule.Hom`,
  `AlgebraicGeometry.HiggsModule.Iso`, `AlgebraicGeometry.HiggsModule.IsInvariantSubmodule`,
  `AlgebraicGeometry.HiggsModule.restrict`, `AlgebraicGeometry.HiggsModule.quotient`:
  morphisms, isomorphisms, invariant submodules, restrictions, and quotients of Higgs modules.
* `AlgebraicGeometry.HiggsModule.tensor`, `AlgebraicGeometry.HiggsModule.tensorMap`,
  `AlgebraicGeometry.HiggsModule.tensorComm`, `AlgebraicGeometry.HiggsModule.tensorAssoc`:
  symmetric monoidal binary tensor product structure on Higgs modules.
* `AlgebraicGeometry.HiggsModule.tensorPowerFactor`, `AlgebraicGeometry.HiggsModule.tensorPower`,
  `AlgebraicGeometry.HiggsModule.tensorPowerReindexIso`: `k`-fold tensor power Higgs module and
  `𝔖_k`-reindexing automorphisms.
* `AlgebraicGeometry.HiggsModule.antisymmetricSubmodule`,
  `AlgebraicGeometry.HiggsModule.antisymmetricTensorPower`,
  `AlgebraicGeometry.HiggsModule.antisymmetrizer`: antisymmetric tensor powers and the rational
  antisymmetrization projector.
* `AlgebraicGeometry.HiggsModule.jordanFinTwoHiggsModule`,
  `AlgebraicGeometry.HiggsModule.jordanFinTwoAntisymWitness`,
  `AlgebraicGeometry.HiggsModule.swapFinTwoLinearMap`: concrete rank-`2` separation witnesses over
  `ℚ`.

## Main results

* `AlgebraicGeometry.HiggsModule.IsHom.hasNilpotenceLevel_of_surjective`,
  `AlgebraicGeometry.HiggsModule.IsHom.hasNilpotenceLevel_of_injective`,
  `AlgebraicGeometry.HiggsModule.HasNilpotenceLevel.restrict`,
  `AlgebraicGeometry.HiggsModule.HasNilpotenceLevel.quotient`: transfer and reflection of
  nilpotence levels along morphisms, submodules, and quotients.
* `AlgebraicGeometry.HiggsModule.HasNilpotenceLevel.tensor`,
  `AlgebraicGeometry.HiggsModule.IsNilpotentHiggs.tensor`,
  `AlgebraicGeometry.HiggsModule.isHom_tensorPower_reindex`,
  `AlgebraicGeometry.HiggsModule.HasNilpotenceLevel.tensorPower`,
  `AlgebraicGeometry.HiggsModule.HasNilpotenceLevel.antisymmetricTensorPower`: nilpotence
  subadditivity and `𝔖_k`-equivariance on tensor and antisymmetric powers.
* `AlgebraicGeometry.HiggsModule.isHom_antisymmetrizer`,
  `AlgebraicGeometry.HiggsModule.reindex_antisymmetrizer`,
  `AlgebraicGeometry.HiggsModule.antisymmetrizer_comp_antisymmetrizer`,
  `AlgebraicGeometry.HiggsModule.range_antisymmetrizer`: Higgs equivariance, idempotence, and
  image identification of the rational antisymmetrization projector.
* `AlgebraicGeometry.HiggsModule.not_hasNilpotenceLevel_one_tensor_jordanFinTwoHiggsModule`,
  `AlgebraicGeometry.HiggsModule.jordanFinTwoAntisymWitness_ne_zero`,
  `AlgebraicGeometry.HiggsModule.not_isHom_swapFinTwoLinearMap`: sharpness and separation
  witnesses over `ℚ`.

## References

* C. T. Simpson, *Higgs bundles and local systems*, Publications mathématiques de l'IHÉS **75**
  (1992), 5–95, doi:10.1007/BF02699491.
* D. Huybrechts and M. Lehn, *The Geometry of Moduli Spaces of Sheaves*, 2nd ed., Cambridge
  University Press (2010), doi:10.1017/CBO9780511711985.
* P. Deligne, *Équations Différentielles à Points Singuliers Réguliers*, Lecture Notes in
  Mathematics 163, Springer (1970), doi:10.1007/BFb0061194.

## Tags

Higgs module, tensor product, nilpotence level, symmetric group, antisymmetric tensor,
antisymmetrizer
-/

public section

open scoped TensorProduct

namespace AlgebraicGeometry
namespace HiggsModule

/-! ### Higgs module homomorphisms, isomorphisms, and invariant submodules -/

section MorphismsAndSubmodules

variable {A Ω E E₁ E₂ E₃ : Type*} [CommRing A] [AddCommGroup Ω] [Module A Ω]
  [AddCommGroup E] [Module A E] [AddCommGroup E₁] [Module A E₁]
  [AddCommGroup E₂] [Module A E₂] [AddCommGroup E₃] [Module A E₃]

/-- An `A`-linear map `f : E₁ →ₗ[A] E₂` is a Higgs module homomorphism from `H₁` to `H₂`
if `f ∘ₗ H₁ ω = H₂ ω ∘ₗ f` for every `ω : Ω`. -/
@[expose] def IsHom (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂)
    (f : E₁ →ₗ[A] E₂) : Prop :=
  ∀ ω : Ω, f.comp (H₁ ω) = (H₂ ω).comp f

/-- Definitional unfolding of `HiggsModule.IsHom`. -/
theorem isHom_def (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂)
    (f : E₁ →ₗ[A] E₂) :
    H₁.IsHom H₂ f = (∀ ω : Ω, f.comp (H₁ ω) = (H₂ ω).comp f) := rfl

/-- Characterization of `HiggsModule.IsHom` as composition commutation for every `ω : Ω`. -/
@[grind =] theorem isHom_iff (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂)
    (f : E₁ →ₗ[A] E₂) :
    H₁.IsHom H₂ f ↔ ∀ ω : Ω, f.comp (H₁ ω) = (H₂ ω).comp f := Iff.rfl

/-- Elementwise characterization of `HiggsModule.IsHom`. -/
theorem isHom_iff_apply (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂)
    (f : E₁ →ₗ[A] E₂) :
    H₁.IsHom H₂ f ↔ ∀ (ω : Ω) (e : E₁), f (H₁ ω e) = H₂ ω (f e) := by
  simp only [isHom_iff, LinearMap.ext_iff, LinearMap.comp_apply]

/-- The identity linear map is a Higgs module homomorphism from any `H` to itself. -/
theorem IsHom.id (H : HiggsModule A Ω E) : H.IsHom H LinearMap.id := fun _ ↦ by simp

/-- Composition of Higgs module homomorphisms is a Higgs module homomorphism. -/
theorem IsHom.comp {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {H₃ : HiggsModule A Ω E₃} {g : E₂ →ₗ[A] E₃} {f : E₁ →ₗ[A] E₂}
    (hg : H₂.IsHom H₃ g) (hf : H₁.IsHom H₂ f) : H₁.IsHom H₃ (g.comp f) := fun ω ↦ by
  rw [LinearMap.comp_assoc, hf ω, ← LinearMap.comp_assoc, hg ω, LinearMap.comp_assoc]

/-- Sum of two Higgs module homomorphisms `H₁ → H₂` is a Higgs module homomorphism. -/
theorem IsHom.add {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {f g : E₁ →ₗ[A] E₂} (hf : H₁.IsHom H₂ f) (hg : H₁.IsHom H₂ g) :
    H₁.IsHom H₂ (f + g) := fun ω ↦ by
  rw [LinearMap.add_comp, LinearMap.comp_add, hf ω, hg ω]

/-- Scalar multiple of a Higgs module homomorphism by `a : A` is a Higgs homomorphism. -/
theorem IsHom.smul {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂} (a : A)
    {f : E₁ →ₗ[A] E₂} (hf : H₁.IsHom H₂ f) : H₁.IsHom H₂ (a • f) := fun ω ↦ by
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hf ω]

/-- Integer scalar multiple of a Higgs module homomorphism is a Higgs module homomorphism. -/
theorem IsHom.zsmul {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂} (n : ℤ)
    {f : E₁ →ₗ[A] E₂} (hf : H₁.IsHom H₂ f) : H₁.IsHom H₂ (n • f) := fun ω ↦
  LinearMap.ext fun x ↦ by simp [LinearMap.comp_apply, (isHom_iff_apply H₁ H₂ f).mp hf ω x]

/-- Finite sum of Higgs module homomorphisms is a Higgs module homomorphism. -/
theorem IsHom.sum {ι : Type*} (s : Finset ι) {H₁ : HiggsModule A Ω E₁}
    {H₂ : HiggsModule A Ω E₂} (f : ι → E₁ →ₗ[A] E₂)
    (hf : ∀ i ∈ s, H₁.IsHom H₂ (f i)) : H₁.IsHom H₂ (∑ i ∈ s, f i) := fun ω ↦
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (isHom_iff_apply H₁ H₂ (f i)).mp (hf i hi) ω x

/-- Transport `H.ofLinearEquiv e` makes `e.toLinearMap` a Higgs module homomorphism. -/
theorem IsHom.ofLinearEquiv (H : HiggsModule A Ω E₁) (e : E₁ ≃ₗ[A] E₂) :
    H.IsHom (H.ofLinearEquiv e) e.toLinearMap := fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- Inverse transport `H.ofLinearEquiv e` makes `e.symm.toLinearMap` a Higgs homomorphism. -/
theorem IsHom.symm_ofLinearEquiv (H : HiggsModule A Ω E₁) (e : E₁ ≃ₗ[A] E₂) :
    (H.ofLinearEquiv e).IsHom H e.symm.toLinearMap := fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- Iterated powers of a Higgs module homomorphism intertwine powers of the Higgs operators. -/
theorem IsHom.pow_comp {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {f : E₁ →ₗ[A] E₂} (hf : H₁.IsHom H₂ f) (ω : Ω) (k : ℕ) :
    f.comp (H₁ ω ^ k) = (H₂ ω ^ k).comp f := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hf ω, LinearMap.comp_assoc,
      ih, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← pow_succ']

/-- A surjective Higgs module homomorphism transfers `HasNilpotenceLevel N` to the target. -/
theorem IsHom.hasNilpotenceLevel_of_surjective {H₁ : HiggsModule A Ω E₁}
    {H₂ : HiggsModule A Ω E₂} {f : E₁ →ₗ[A] E₂} (hf : H₁.IsHom H₂ f)
    (hsurj : Function.Surjective f) {N : ℕ} (hN : H₁.HasNilpotenceLevel N) :
    H₂.HasNilpotenceLevel N := fun ω ↦ LinearMap.ext fun y ↦ by
  obtain ⟨x, rfl⟩ := hsurj y
  have hpow := LinearMap.congr_fun (hf.pow_comp ω (N + 1)) x
  simp only [LinearMap.comp_apply, hN ω, LinearMap.zero_apply, map_zero] at hpow
  exact hpow.symm

/-- An injective Higgs module homomorphism reflects `HasNilpotenceLevel N` to the source. -/
theorem IsHom.hasNilpotenceLevel_of_injective {H₁ : HiggsModule A Ω E₁}
    {H₂ : HiggsModule A Ω E₂} {f : E₁ →ₗ[A] E₂} (hf : H₁.IsHom H₂ f)
    (hinj : Function.Injective f) {N : ℕ} (hN : H₂.HasNilpotenceLevel N) :
    H₁.HasNilpotenceLevel N := fun ω ↦ LinearMap.ext fun x ↦ hinj <| by
  have hpow := LinearMap.congr_fun (hf.pow_comp ω (N + 1)) x
  simp only [LinearMap.comp_apply, hN ω, LinearMap.zero_apply] at hpow
  simpa using hpow

/-- Bundled homomorphism between Higgs modules `H₁` and `H₂` over `(A, Ω)`. -/
structure Hom (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂) where
  /-- The underlying `A`-linear map `E₁ →ₗ[A] E₂`. -/
  toLinearMap : E₁ →ₗ[A] E₂
  /-- Intertwining property `toLinearMap ∘ₗ H₁ ω = H₂ ω ∘ₗ toLinearMap`. -/
  isHom_toLinearMap' : H₁.IsHom H₂ toLinearMap

namespace Hom

/-- Function-like coercion for `HiggsModule.Hom`. -/
instance instFunLike {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂} :
    FunLike (Hom H₁ H₂) E₁ E₂ where
  coe φ := φ.toLinearMap
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr; exact DFunLike.coe_injective h

/-- `A`-linear map class instance for `HiggsModule.Hom`. -/
instance instLinearMapClass {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂} :
    LinearMapClass (Hom H₁ H₂) A E₁ E₂ where
  map_add φ := φ.toLinearMap.map_add'
  map_smulₛₗ φ := φ.toLinearMap.map_smul'

/-- Two Higgs module homomorphisms are equal iff they agree pointwise on `E₁`. -/
@[ext] theorem ext {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {φ₁ φ₂ : Hom H₁ H₂} (h : ∀ x : E₁, φ₁ x = φ₂ x) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

/-- Function coercion of a `HiggsModule.Hom` built from `Hom.mk`. -/
@[simp, grind =] theorem coe_mk {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (f : E₁ →ₗ[A] E₂) (hf : H₁.IsHom H₂ f) : ⇑(⟨f, hf⟩ : Hom H₁ H₂) = f := rfl

/-- Function coercion of `φ.toLinearMap` equals `⇑φ`. -/
@[simp, grind =] theorem coe_toLinearMap {H₁ : HiggsModule A Ω E₁}
    {H₂ : HiggsModule A Ω E₂} (φ : Hom H₁ H₂) : ⇑φ.toLinearMap = φ := rfl

/-- The underlying linear map of a `HiggsModule.Hom` satisfies `HiggsModule.IsHom`. -/
theorem isHom_toLinearMap {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (φ : Hom H₁ H₂) : H₁.IsHom H₂ φ.toLinearMap := φ.isHom_toLinearMap'

/-- A `HiggsModule.Hom` intertwines the Higgs field operators. -/
@[simp, grind =] theorem map_theta {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (φ : Hom H₁ H₂) (ω : Ω) (x : E₁) : φ (H₁ ω x) = H₂ ω (φ x) :=
  (isHom_iff_apply H₁ H₂ φ.toLinearMap).mp φ.isHom_toLinearMap' ω x

/-- Identity Higgs module homomorphism on `H`. -/
@[expose] protected def id (H : HiggsModule A Ω E) : Hom H H := ⟨LinearMap.id, IsHom.id H⟩

/-- Evaluation of the identity Higgs module homomorphism. -/
@[simp, grind =] theorem id_apply (H : HiggsModule A Ω E) (x : E) : Hom.id H x = x := rfl

/-- Composition of Higgs module homomorphisms. -/
@[expose] def comp {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {H₃ : HiggsModule A Ω E₃} (ψ : Hom H₂ H₃) (φ : Hom H₁ H₂) : Hom H₁ H₃ :=
  ⟨ψ.toLinearMap.comp φ.toLinearMap, ψ.isHom_toLinearMap'.comp φ.isHom_toLinearMap'⟩

/-- Evaluation of a composite Higgs module homomorphism. -/
@[simp, grind =] theorem comp_apply {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {H₃ : HiggsModule A Ω E₃} (ψ : Hom H₂ H₃) (φ : Hom H₁ H₂) (x : E₁) :
    (ψ.comp φ) x = ψ (φ x) := rfl

/-- Right identity law for composition of Higgs module homomorphisms. -/
@[simp] theorem comp_id {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (φ : Hom H₁ H₂) : φ.comp (Hom.id H₁) = φ := by ext x; rfl

/-- Left identity law for composition of Higgs module homomorphisms. -/
@[simp] theorem id_comp {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (φ : Hom H₁ H₂) : (Hom.id H₂).comp φ = φ := by ext x; rfl

/-- Associativity of composition of Higgs module homomorphisms. -/
theorem comp_assoc {E₄ : Type*} [AddCommGroup E₄] [Module A E₄]
    {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {H₃ : HiggsModule A Ω E₃} {H₄ : HiggsModule A Ω E₄}
    (χ : Hom H₃ H₄) (ψ : Hom H₂ H₃) (φ : Hom H₁ H₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext x; rfl

end Hom

/-- Bundled isomorphism between Higgs modules `H₁` and `H₂` over `(A, Ω)`. -/
structure Iso (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂) where
  /-- The underlying `A`-linear equivalence `E₁ ≃ₗ[A] E₂`. -/
  toLinearEquiv : E₁ ≃ₗ[A] E₂
  /-- Intertwining property of `toLinearEquiv` with `H₁` and `H₂`. -/
  isHom_toLinearMap' : H₁.IsHom H₂ toLinearEquiv.toLinearMap

namespace Iso

/-- Equivalence-like coercion for `HiggsModule.Iso`. -/
instance instEquivLike {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂} :
    EquivLike (Iso H₁ H₂) E₁ E₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `A`-linear equivalence class instance for `HiggsModule.Iso`. -/
instance instLinearEquivClass {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂} :
    LinearEquivClass (Iso H₁ H₂) A E₁ E₂ where
  map_add e := e.toLinearEquiv.map_add'
  map_smulₛₗ e := e.toLinearEquiv.map_smul'

/-- Two Higgs module isomorphisms are equal iff they agree pointwise on `E₁`. -/
@[ext] theorem ext {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {e₁ e₂ : Iso H₁ H₂} (h : ∀ x : E₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Function coercion of `e.toLinearEquiv` equals `⇑e`. -/
@[simp, grind =] theorem coe_toLinearEquiv {H₁ : HiggsModule A Ω E₁}
    {H₂ : HiggsModule A Ω E₂} (e : Iso H₁ H₂) : ⇑e.toLinearEquiv = e := rfl

/-- The underlying linear equivalence of `HiggsModule.Iso` satisfies `HiggsModule.IsHom`. -/
theorem isHom_toLinearMap {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (e : Iso H₁ H₂) : H₁.IsHom H₂ e.toLinearEquiv.toLinearMap := e.isHom_toLinearMap'

/-- Forget an isomorphism to a bundled Higgs module homomorphism `Hom H₁ H₂`. -/
@[expose] def toHom {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (e : Iso H₁ H₂) : Hom H₁ H₂ := ⟨e.toLinearEquiv.toLinearMap, e.isHom_toLinearMap'⟩

/-- Evaluation of `e.toHom` agrees with `e`. -/
@[simp, grind =] theorem toHom_apply {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (e : Iso H₁ H₂) (x : E₁) : e.toHom x = e x := rfl

/-- Reflexivity isomorphism on a Higgs module `H`. -/
@[expose] protected def refl (H : HiggsModule A Ω E) : Iso H H := ⟨LinearEquiv.refl A E, IsHom.id H⟩

/-- Underlying linear equivalence of `Iso.refl H`. -/
@[simp, grind =] theorem toLinearEquiv_refl (H : HiggsModule A Ω E) :
    (Iso.refl H).toLinearEquiv = LinearEquiv.refl A E := rfl

/-- Evaluation of `Iso.refl H`. -/
@[simp, grind =] theorem refl_apply (H : HiggsModule A Ω E) (x : E) : Iso.refl H x = x := rfl

/-- Inverse of a Higgs module isomorphism. -/
@[expose] def symm {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (e : Iso H₁ H₂) : Iso H₂ H₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  isHom_toLinearMap' ω := LinearMap.ext fun y ↦ by
    apply e.toLinearEquiv.injective
    have h := (isHom_iff_apply H₁ H₂ e.toLinearEquiv.toLinearMap).mp e.isHom_toLinearMap'
      ω (e.toLinearEquiv.symm y)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
    simp [h]

/-- Underlying linear equivalence of `e.symm`. -/
@[simp, grind =] theorem toLinearEquiv_symm {H₁ : HiggsModule A Ω E₁}
    {H₂ : HiggsModule A Ω E₂} (e : Iso H₁ H₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := rfl

/-- Left inverse cancellation for `HiggsModule.Iso.symm`. -/
@[simp] theorem symm_apply_apply {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (e : Iso H₁ H₂) (x : E₁) : e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

/-- Right inverse cancellation for `HiggsModule.Iso.symm`. -/
@[simp] theorem apply_symm_apply {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (e : Iso H₁ H₂) (y : E₂) : e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- Transitivity (composition) of Higgs module isomorphisms. -/
@[expose] def trans {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {H₃ : HiggsModule A Ω E₃} (e₁ : Iso H₁ H₂) (e₂ : Iso H₂ H₃) : Iso H₁ H₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv,
    e₂.isHom_toLinearMap'.comp e₁.isHom_toLinearMap'⟩

/-- Underlying linear equivalence of `e₁.trans e₂`. -/
@[simp, grind =] theorem toLinearEquiv_trans {H₁ : HiggsModule A Ω E₁}
    {H₂ : HiggsModule A Ω E₂} {H₃ : HiggsModule A Ω E₃}
    (e₁ : Iso H₁ H₂) (e₂ : Iso H₂ H₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := rfl

/-- Evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {H₃ : HiggsModule A Ω E₃} (e₁ : Iso H₁ H₂) (e₂ : Iso H₂ H₃) (x : E₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Canonical Higgs isomorphism `H ≃ H.ofLinearEquiv e` induced by `e : E₁ ≃ₗ[A] E₂`. -/
@[expose] def ofLinearEquiv (H : HiggsModule A Ω E₁) (e : E₁ ≃ₗ[A] E₂) :
    Iso H (H.ofLinearEquiv e) := ⟨e, IsHom.ofLinearEquiv H e⟩

/-- Underlying linear equivalence of `Iso.ofLinearEquiv H e`. -/
@[simp, grind =] theorem ofLinearEquiv_toLinearEquiv (H : HiggsModule A Ω E₁)
    (e : E₁ ≃ₗ[A] E₂) : (Iso.ofLinearEquiv H e).toLinearEquiv = e := rfl

/-- Isomorphic Higgs modules have the same nilpotence levels. -/
theorem hasNilpotenceLevel_iff {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (e : Iso H₁ H₂) (N : ℕ) : H₁.HasNilpotenceLevel N ↔ H₂.HasNilpotenceLevel N :=
  ⟨fun h ↦ e.isHom_toLinearMap.hasNilpotenceLevel_of_surjective e.toLinearEquiv.surjective h,
    fun h ↦ e.isHom_toLinearMap.hasNilpotenceLevel_of_injective e.toLinearEquiv.injective h⟩

/-- Isomorphic Higgs modules are simultaneously nilpotent. -/
theorem isNilpotentHiggs_iff {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (e : Iso H₁ H₂) : H₁.IsNilpotentHiggs ↔ H₂.IsNilpotentHiggs :=
  exists_congr fun N ↦ e.hasNilpotenceLevel_iff N

end Iso

/-- An `A`-submodule `S : Submodule A E` is Higgs-invariant for `H` if `H ω x ∈ S` for every
`ω : Ω` and `x ∈ S`. -/
@[expose] def IsInvariantSubmodule (H : HiggsModule A Ω E) (S : Submodule A E) : Prop :=
  ∀ ω : Ω, ∀ x ∈ S, H ω x ∈ S

/-- Definitional unfolding of `HiggsModule.IsInvariantSubmodule`. -/
theorem isInvariantSubmodule_def (H : HiggsModule A Ω E) (S : Submodule A E) :
    H.IsInvariantSubmodule S = (∀ ω : Ω, ∀ x ∈ S, H ω x ∈ S) := rfl

/-- Characterization of `HiggsModule.IsInvariantSubmodule`. -/
@[grind =] theorem isInvariantSubmodule_iff (H : HiggsModule A Ω E) (S : Submodule A E) :
    H.IsInvariantSubmodule S ↔ ∀ ω : Ω, ∀ x ∈ S, H ω x ∈ S := Iff.rfl

/-- The zero submodule `⊥` is invariant under every `HiggsModule`. -/
theorem isInvariantSubmodule_bot (H : HiggsModule A Ω E) : H.IsInvariantSubmodule ⊥ :=
  fun _ x hx ↦ by simp only [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The whole module `⊤` is invariant under every `HiggsModule`. -/
theorem isInvariantSubmodule_top (H : HiggsModule A Ω E) : H.IsInvariantSubmodule ⊤ :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Intersection of two Higgs-invariant submodules is Higgs-invariant. -/
theorem IsInvariantSubmodule.inf {H : HiggsModule A Ω E} {S₁ S₂ : Submodule A E}
    (h₁ : H.IsInvariantSubmodule S₁) (h₂ : H.IsInvariantSubmodule S₂) :
    H.IsInvariantSubmodule (S₁ ⊓ S₂) := fun ω x hx ↦ ⟨h₁ ω x hx.1, h₂ ω x hx.2⟩

/-- Sum of two Higgs-invariant submodules is Higgs-invariant. -/
theorem IsInvariantSubmodule.sup {H : HiggsModule A Ω E} {S₁ S₂ : Submodule A E}
    (h₁ : H.IsInvariantSubmodule S₁) (h₂ : H.IsInvariantSubmodule S₂) :
    H.IsInvariantSubmodule (S₁ ⊔ S₂) := fun ω x hx ↦ by
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx; rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (h₁ ω x₁ hx₁))
    (Submodule.mem_sup_right (h₂ ω x₂ hx₂))

/-- The kernel of any Higgs module homomorphism is a Higgs-invariant submodule. -/
theorem IsHom.isInvariantSubmodule_ker {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {f : E₁ →ₗ[A] E₂} (hf : H₁.IsHom H₂ f) :
    H₁.IsInvariantSubmodule (LinearMap.ker f) := fun ω x hx ↦ by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [(isHom_iff_apply H₁ H₂ f).mp hf ω x, hx, map_zero]

/-- The range of any Higgs module homomorphism is a Higgs-invariant submodule. -/
theorem IsHom.isInvariantSubmodule_range {H₁ : HiggsModule A Ω E₁}
    {H₂ : HiggsModule A Ω E₂} {f : E₁ →ₗ[A] E₂} (hf : H₁.IsHom H₂ f) :
    H₂.IsInvariantSubmodule (LinearMap.range f) := fun ω y hy ↦ by
  obtain ⟨x, rfl⟩ := hy; exact ⟨H₁ ω x, (isHom_iff_apply H₁ H₂ f).mp hf ω x⟩

/-- Restriction of a `HiggsModule A Ω E` to a Higgs-invariant submodule `S`. -/
@[expose] def restrict (H : HiggsModule A Ω E) {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) : HiggsModule A Ω S where
  theta :=
    { toFun := fun ω ↦ (H ω).restrict (hS ω)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by simp }
  commute_theta ω₁ ω₂ := by
    rw [commute_iff_eq]; refine LinearMap.ext fun x ↦ Subtype.ext ?_
    simpa [Module.End.mul_eq_comp] using LinearMap.congr_fun (H.commute ω₁ ω₂).eq (x : E)

/-- Evaluation formula for `HiggsModule.restrict`. -/
@[simp, grind =] theorem restrict_apply (H : HiggsModule A Ω E) {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) (ω : Ω) (x : S) :
    ((H.restrict hS ω x : S) : E) = H ω (x : E) := rfl

/-- The subtype inclusion `S.subtype : S →ₗ[A] E` is a Higgs module homomorphism. -/
theorem isHom_subtype_restrict (H : HiggsModule A Ω E) {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) : (H.restrict hS).IsHom H S.subtype :=
  fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Bundled inclusion homomorphism `H.restrict hS → H`. -/
@[expose] def restrictSubtypeHom (H : HiggsModule A Ω E) {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) : Hom (H.restrict hS) H :=
  ⟨S.subtype, isHom_subtype_restrict H hS⟩

/-- Restriction to a Higgs-invariant submodule preserves `HasNilpotenceLevel N`. -/
theorem HasNilpotenceLevel.restrict {H : HiggsModule A Ω E} {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) {N : ℕ} (hN : H.HasNilpotenceLevel N) :
    (H.restrict hS).HasNilpotenceLevel N :=
  (isHom_subtype_restrict H hS).hasNilpotenceLevel_of_injective Subtype.coe_injective hN

/-- Restriction to a Higgs-invariant submodule preserves nilpotence. -/
theorem IsNilpotentHiggs.restrict {H : HiggsModule A Ω E} {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) (h : H.IsNilpotentHiggs) :
    (H.restrict hS).IsNilpotentHiggs := let ⟨N, hN⟩ := h; ⟨N, hN.restrict hS⟩

/-- Induced `HiggsModule A Ω (E ⧸ S)` on the quotient by a Higgs-invariant submodule `S`. -/
@[expose] def quotient (H : HiggsModule A Ω E) {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) : HiggsModule A Ω (E ⧸ S) where
  theta :=
    { toFun := fun ω ↦ S.mapQ S (H ω) fun x hx ↦ hS ω x hx
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q; simp [Submodule.mapQ_apply]
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q; simp [Submodule.mapQ_apply] }
  commute_theta ω₁ ω₂ := by
    rw [commute_iff_eq]; refine LinearMap.ext fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
    have hc := LinearMap.congr_fun (H.commute ω₁ ω₂).eq x
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply] at hc
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg S.mkQ hc

/-- Evaluation formula for `HiggsModule.quotient` on cosets `Submodule.Quotient.mk x`. -/
@[simp, grind =] theorem quotient_apply_mkQ (H : HiggsModule A Ω E) {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) (ω : Ω) (x : E) :
    H.quotient hS ω (Submodule.Quotient.mk x) = Submodule.Quotient.mk (H ω x) := rfl

/-- The quotient projection `S.mkQ : E →ₗ[A] E ⧸ S` is a Higgs module homomorphism. -/
theorem isHom_mkQ_quotient (H : HiggsModule A Ω E) {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) : H.IsHom (H.quotient hS) S.mkQ :=
  fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Bundled quotient homomorphism `H → H.quotient hS`. -/
@[expose] def quotientMkQHom (H : HiggsModule A Ω E) {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) : Hom H (H.quotient hS) :=
  ⟨S.mkQ, isHom_mkQ_quotient H hS⟩

/-- Passing to a quotient by a Higgs-invariant submodule preserves `HasNilpotenceLevel N`. -/
theorem HasNilpotenceLevel.quotient {H : HiggsModule A Ω E} {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) {N : ℕ} (hN : H.HasNilpotenceLevel N) :
    (H.quotient hS).HasNilpotenceLevel N :=
  (isHom_mkQ_quotient H hS).hasNilpotenceLevel_of_surjective (Submodule.mkQ_surjective S) hN

/-- Passing to a quotient by a Higgs-invariant submodule preserves nilpotence. -/
theorem IsNilpotentHiggs.quotient {H : HiggsModule A Ω E} {S : Submodule A E}
    (hS : H.IsInvariantSubmodule S) (h : H.IsNilpotentHiggs) :
    (H.quotient hS).IsNilpotentHiggs := let ⟨N, hN⟩ := h; ⟨N, hN.quotient hS⟩

end MorphismsAndSubmodules

/-! ### Binary tensor product of Higgs modules -/

section BinaryTensor

variable {A Ω E₁ E₂ E₃ E₁' E₂' : Type*} [CommRing A] [AddCommGroup Ω] [Module A Ω]
  [AddCommGroup E₁] [Module A E₁] [AddCommGroup E₂] [Module A E₂]
  [AddCommGroup E₃] [Module A E₃] [AddCommGroup E₁'] [Module A E₁']
  [AddCommGroup E₂'] [Module A E₂']

private theorem commute_rTensor_lTensor (f : Module.End A E₁) (g : Module.End A E₂) :
    Commute (f.rTensor E₂ : Module.End A (E₁ ⊗[A] E₂))
      (g.lTensor E₁ : Module.End A (E₁ ⊗[A] E₂)) := by
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

private theorem rTensor_pow (f : Module.End A E₁) (n : ℕ) :
    (f.rTensor E₂ : Module.End A (E₁ ⊗[A] E₂)) ^ n = (f ^ n).rTensor E₂ := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih, ← LinearMap.rTensor_comp,
      ← Module.End.mul_eq_comp]

private theorem lTensor_pow (g : Module.End A E₂) (n : ℕ) :
    (g.lTensor E₁ : Module.End A (E₁ ⊗[A] E₂)) ^ n = (g ^ n).lTensor E₁ := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih, ← LinearMap.lTensor_comp,
      ← Module.End.mul_eq_comp]

/-- Binary tensor product `H₁.tensor H₂` on `E₁ ⊗[A] E₂`, acting via the Leibniz / Hopf
coproduct rule `(H₁ ω).rTensor E₂ + (H₂ ω).lTensor E₁`. -/
@[expose] def tensor (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂) :
    HiggsModule A Ω (E₁ ⊗[A] E₂) where
  theta := (LinearMap.rTensorHom E₂).comp H₁.theta + (LinearMap.lTensorHom E₁).comp H₂.theta
  commute_theta ω₁ ω₂ := by
    have hr : Commute ((H₁ ω₁).rTensor E₂ : Module.End A (E₁ ⊗[A] E₂))
        ((H₁ ω₂).rTensor E₂) := by
      rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← Module.End.mul_eq_comp,
        ← Module.End.mul_eq_comp, (H₁.commute ω₁ ω₂).eq]
    have hl : Commute ((H₂ ω₁).lTensor E₁ : Module.End A (E₁ ⊗[A] E₂))
        ((H₂ ω₂).lTensor E₁) := by
      rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ← Module.End.mul_eq_comp,
        ← Module.End.mul_eq_comp, (H₂.commute ω₁ ω₂).eq]
    change Commute
      ((H₁ ω₁).rTensor E₂ + (H₂ ω₁).lTensor E₁ : Module.End A (E₁ ⊗[A] E₂))
      ((H₁ ω₂).rTensor E₂ + (H₂ ω₂).lTensor E₁)
    exact (hr.add_right (commute_rTensor_lTensor (H₁ ω₁) (H₂ ω₂))).add_left
      ((commute_rTensor_lTensor (H₁ ω₂) (H₂ ω₁)).symm.add_right hl)

/-- Operator formula for `HiggsModule.tensor`. -/
theorem tensor_apply (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂) (ω : Ω) :
    H₁.tensor H₂ ω = (H₁ ω).rTensor E₂ + (H₂ ω).lTensor E₁ := rfl

/-- Evaluation of `H₁.tensor H₂` on a pure tensor `x ⊗ₜ[A] y`. -/
@[simp, grind =] theorem tensor_apply_tmul (H₁ : HiggsModule A Ω E₁)
    (H₂ : HiggsModule A Ω E₂) (ω : Ω) (x : E₁) (y : E₂) :
    H₁.tensor H₂ ω (x ⊗ₜ[A] y) = H₁ ω x ⊗ₜ[A] y + x ⊗ₜ[A] H₂ ω y := rfl

/-- Tensor product of Higgs module homomorphisms satisfies `HiggsModule.IsHom`. -/
theorem isHom_tensorMap {H₁ : HiggsModule A Ω E₁} {H₁' : HiggsModule A Ω E₁'}
    {H₂ : HiggsModule A Ω E₂} {H₂' : HiggsModule A Ω E₂'} {f : E₁ →ₗ[A] E₁'}
    {g : E₂ →ₗ[A] E₂'} (hf : H₁.IsHom H₁' f) (hg : H₂.IsHom H₂' g) :
    (H₁.tensor H₂).IsHom (H₁'.tensor H₂') (TensorProduct.map f g) := fun ω ↦ by
  apply TensorProduct.ext'; intro x y
  simp only [LinearMap.comp_apply, tensor_apply_tmul, map_add, TensorProduct.map_tmul]
  rw [(isHom_iff_apply H₁ H₁' f).mp hf ω x, (isHom_iff_apply H₂ H₂' g).mp hg ω y]

/-- Functorial action of `HiggsModule.tensor` on bundled Higgs module homomorphisms. -/
@[expose] def tensorMap {H₁ : HiggsModule A Ω E₁} {H₁' : HiggsModule A Ω E₁'}
    {H₂ : HiggsModule A Ω E₂} {H₂' : HiggsModule A Ω E₂'}
    (φ : Hom H₁ H₁') (ψ : Hom H₂ H₂') : Hom (H₁.tensor H₂) (H₁'.tensor H₂') :=
  ⟨TensorProduct.map φ.toLinearMap ψ.toLinearMap,
    isHom_tensorMap φ.isHom_toLinearMap' ψ.isHom_toLinearMap'⟩

/-- Evaluation of `HiggsModule.tensorMap` on a pure tensor `x ⊗ₜ[A] y`. -/
@[simp, grind =] theorem tensorMap_apply_tmul {H₁ : HiggsModule A Ω E₁}
    {H₁' : HiggsModule A Ω E₁'} {H₂ : HiggsModule A Ω E₂} {H₂' : HiggsModule A Ω E₂'}
    (φ : Hom H₁ H₁') (ψ : Hom H₂ H₂') (x : E₁) (y : E₂) :
    tensorMap φ ψ (x ⊗ₜ[A] y) = φ x ⊗ₜ[A] ψ y := rfl

/-- Symmetry isomorphism `H₁.tensor H₂ ≃ H₂.tensor H₁` induced by `TensorProduct.comm`. -/
@[expose] def tensorComm (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂) :
    Iso (H₁.tensor H₂) (H₂.tensor H₁) where
  toLinearEquiv := TensorProduct.comm A E₁ E₂
  isHom_toLinearMap' ω := TensorProduct.ext' fun x y ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensor_apply_tmul, map_add,
      TensorProduct.comm_tmul]
    exact add_comm _ _

/-- Underlying linear equivalence of `HiggsModule.tensorComm`. -/
@[simp, grind =] theorem tensorComm_toLinearEquiv (H₁ : HiggsModule A Ω E₁)
    (H₂ : HiggsModule A Ω E₂) :
    (tensorComm H₁ H₂).toLinearEquiv = TensorProduct.comm A E₁ E₂ := rfl

/-- Evaluation of `HiggsModule.tensorComm` on a pure tensor `x ⊗ₜ[A] y`. -/
@[simp, grind =] theorem tensorComm_apply_tmul (H₁ : HiggsModule A Ω E₁)
    (H₂ : HiggsModule A Ω E₂) (x : E₁) (y : E₂) :
    tensorComm H₁ H₂ (x ⊗ₜ[A] y) = y ⊗ₜ[A] x := rfl

/-- Associativity isomorphism `(H₁.tensor H₂).tensor H₃ ≃ H₁.tensor (H₂.tensor H₃)`
induced by `TensorProduct.assoc`. -/
@[expose] def tensorAssoc (H₁ : HiggsModule A Ω E₁) (H₂ : HiggsModule A Ω E₂)
    (H₃ : HiggsModule A Ω E₃) :
    Iso ((H₁.tensor H₂).tensor H₃) (H₁.tensor (H₂.tensor H₃)) where
  toLinearEquiv := TensorProduct.assoc A E₁ E₂ E₃
  isHom_toLinearMap' ω := by
    apply TensorProduct.ext_threefold; intro x y z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensor_apply_tmul, map_add,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
    abel

/-- Underlying linear equivalence of `HiggsModule.tensorAssoc`. -/
@[simp, grind =] theorem tensorAssoc_toLinearEquiv (H₁ : HiggsModule A Ω E₁)
    (H₂ : HiggsModule A Ω E₂) (H₃ : HiggsModule A Ω E₃) :
    (tensorAssoc H₁ H₂ H₃).toLinearEquiv = TensorProduct.assoc A E₁ E₂ E₃ := rfl

/-- Evaluation of `HiggsModule.tensorAssoc` on `(x ⊗ₜ[A] y) ⊗ₜ[A] z`. -/
@[simp, grind =] theorem tensorAssoc_apply_tmul (H₁ : HiggsModule A Ω E₁)
    (H₂ : HiggsModule A Ω E₂) (H₃ : HiggsModule A Ω E₃) (x : E₁) (y : E₂) (z : E₃) :
    tensorAssoc H₁ H₂ H₃ ((x ⊗ₜ[A] y) ⊗ₜ[A] z) = x ⊗ₜ[A] (y ⊗ₜ[A] z) := rfl

private theorem commute_add_pow_eq_zero {R : Type*} [Ring R] {x y : R} (hxy : Commute x y)
    {N₁ N₂ : ℕ} (hx : x ^ (N₁ + 1) = 0) (hy : y ^ (N₂ + 1) = 0) :
    (x + y) ^ (N₁ + N₂ + 1) = 0 := by
  rw [hxy.add_pow (N₁ + N₂ + 1)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  by_cases hle : N₁ + 1 ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [pow_add, hx, mul_zero, zero_mul, zero_mul]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show N₂ + 1 ≤ N₁ + N₂ + 1 - m by omega)
    rw [hk, pow_add, hy, mul_zero, mul_zero, zero_mul]

/-- Subadditivity of nilpotence levels under binary tensor products: if `H₁` has level `N₁`
and `H₂` has level `N₂`, then `H₁.tensor H₂` has level `N₁ + N₂`. -/
theorem HasNilpotenceLevel.tensor {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    {N₁ N₂ : ℕ} (h₁ : H₁.HasNilpotenceLevel N₁) (h₂ : H₂.HasNilpotenceLevel N₂) :
    (H₁.tensor H₂).HasNilpotenceLevel (N₁ + N₂) := fun ω ↦ by
  rw [tensor_apply]
  have hf : ((H₁ ω).rTensor E₂ : Module.End A (E₁ ⊗[A] E₂)) ^ (N₁ + 1) = 0 := by
    rw [rTensor_pow, h₁ ω, LinearMap.rTensor_zero]
  have hg : ((H₂ ω).lTensor E₁ : Module.End A (E₁ ⊗[A] E₂)) ^ (N₂ + 1) = 0 := by
    rw [lTensor_pow, h₂ ω, LinearMap.lTensor_zero]
  exact commute_add_pow_eq_zero (commute_rTensor_lTensor (H₁ ω) (H₂ ω)) hf hg

/-- Binary tensor product of nilpotent Higgs modules is nilpotent. -/
theorem IsNilpotentHiggs.tensor {H₁ : HiggsModule A Ω E₁} {H₂ : HiggsModule A Ω E₂}
    (h₁ : H₁.IsNilpotentHiggs) (h₂ : H₂.IsNilpotentHiggs) :
    (H₁.tensor H₂).IsNilpotentHiggs :=
  let ⟨N₁, hN₁⟩ := h₁; let ⟨N₂, hN₂⟩ := h₂
  ⟨N₁ + N₂, hN₁.tensor hN₂⟩

end BinaryTensor

/-! ### Iterated `k`-fold tensor power and `𝔖_k`-equivariance -/

section TensorPower

variable {A Ω E : Type*} [CommRing A] [AddCommGroup Ω] [Module A Ω]
  [AddCommGroup E] [Module A E]

/-- Insertion of an endomorphism `f : Module.End A E` into the `j`-th slot of the `k`-fold
tensor power `⨂[A] _ : Fin k, E`, as an `A`-linear map. -/
@[expose] def tensorPowerFactor (k : ℕ) (j : Fin k) :
    Module.End A E →ₗ[A] Module.End A (⨂[A] _ : Fin k, E) where
  toFun f := PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j f)
  map_add' f g := PiTensorProduct.map_update_add (fun _ ↦ (LinearMap.id : E →ₗ[A] E)) j f g
  map_smul' a f := PiTensorProduct.map_update_smul (fun _ ↦ (LinearMap.id : E →ₗ[A] E)) j a f

/-- Evaluation of `tensorPowerFactor` on a pure tensor `PiTensorProduct.tprod A v`. -/
@[simp, grind =] theorem tensorPowerFactor_apply_tprod (k : ℕ) (j : Fin k)
    (f : Module.End A E) (v : Fin k → E) :
    tensorPowerFactor k j f (PiTensorProduct.tprod A v) =
      PiTensorProduct.tprod A (Function.update v j (f (v j))) := by
  change PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j f)
    (PiTensorProduct.tprod A v) = _
  rw [PiTensorProduct.map_tprod]; congr 1; ext i; by_cases hi : i = j <;> simp [hi]

private theorem tensorPowerFactor_comp (k : ℕ) (j : Fin k) (f g : Module.End A E) :
    (tensorPowerFactor k j f).comp (tensorPowerFactor k j g) =
      tensorPowerFactor k j (f.comp g) := by
  apply PiTensorProduct.ext; ext v; simp [Function.update_idem]

private theorem tensorPowerFactor_pow (k : ℕ) (j : Fin k) (f : Module.End A E) (n : ℕ) :
    tensorPowerFactor k j f ^ n = tensorPowerFactor k j (f ^ n) := by
  induction n with
  | zero => apply PiTensorProduct.ext; ext v; simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih, tensorPowerFactor_comp,
      ← Module.End.mul_eq_comp]

private theorem commute_tensorPowerFactor_of_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    (f g : Module.End A E) :
    Commute (tensorPowerFactor k i f) (tensorPowerFactor k j g) := by
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  apply PiTensorProduct.ext; ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    tensorPowerFactor_apply_tprod]
  congr 1; ext m
  by_cases hmi : m = i <;> by_cases hmj : m = j
  · subst hmi; exact absurd hmj hij
  · subst hmi; simp [hij]
  · subst hmj; simp [hij.symm]
  · simp [hmi, hmj]

/-- The `k`-fold tensor power of a Higgs module `H : HiggsModule A Ω E` on `⨂[A] _ : Fin k, E`,
acting on pure tensors by `ω ↦ ∑ j : Fin k, ⨂ₜ[A] Function.update v j (H ω (v j))`. -/
@[expose] def tensorPower (H : HiggsModule A Ω E) (k : ℕ) :
    HiggsModule A Ω (⨂[A] _ : Fin k, E) where
  theta := ∑ j : Fin k, (tensorPowerFactor k j).comp H.theta
  commute_theta ω₁ ω₂ := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    refine Commute.sum_left Finset.univ _ _ fun i _ ↦
      Commute.sum_right Finset.univ _ _ fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        tensorPowerFactor_comp, tensorPowerFactor_comp,
        ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
      exact congrArg (tensorPowerFactor k i) (H.commute ω₁ ω₂).eq
    · exact commute_tensorPowerFactor_of_ne hij (H ω₁) (H ω₂)

/-- Operator decomposition of `HiggsModule.tensorPower` into factor insertions. -/
theorem tensorPower_apply (H : HiggsModule A Ω E) (k : ℕ) (ω : Ω) :
    H.tensorPower k ω = ∑ j : Fin k, tensorPowerFactor k j (H ω) := by
  change (∑ j : Fin k, (tensorPowerFactor k j).comp H.theta) ω = _
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]; rfl

/-- Evaluation of `H.tensorPower k` on a pure tensor `PiTensorProduct.tprod A v`. -/
@[simp, grind =] theorem tensorPower_apply_tprod (H : HiggsModule A Ω E) (k : ℕ)
    (ω : Ω) (v : Fin k → E) :
    H.tensorPower k ω (PiTensorProduct.tprod A v) =
      ∑ j : Fin k, PiTensorProduct.tprod A (Function.update v j (H ω (v j))) := by
  simp [tensorPower_apply]

/-- `𝔖_k`-equivariance of `H.tensorPower k`: for every permutation `σ : Equiv.Perm (Fin k)`,
`PiTensorProduct.reindex A (fun _ ↦ E) σ` is a Higgs module homomorphism. -/
theorem isHom_tensorPower_reindex (H : HiggsModule A Ω E) (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (H.tensorPower k).IsHom (H.tensorPower k)
      (PiTensorProduct.reindex A (fun _ ↦ E) σ).toLinearMap := fun ω ↦ by
  apply PiTensorProduct.ext; ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, tensorPower_apply_tprod, map_sum,
    PiTensorProduct.reindex_tprod]
  refine Fintype.sum_equiv σ
    (fun j ↦ PiTensorProduct.tprod A (fun i ↦ Function.update v j (H ω (v j)) (σ.symm i)))
    (fun j ↦ PiTensorProduct.tprod A
      (Function.update (fun i ↦ v (σ.symm i)) j (H ω (v (σ.symm j)))))
    fun j ↦ ?_
  congr 1; ext i
  by_cases hi : i = σ j
  · subst hi; rw [σ.symm_apply_apply]; simp
  · have hsi : σ.symm i ≠ j := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
    simp [hi, hsi]

/-- Bundled `𝔖_k`-symmetry isomorphism on `H.tensorPower k` induced by `σ`. -/
@[expose] def tensorPowerReindexIso (H : HiggsModule A Ω E) (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    Iso (H.tensorPower k) (H.tensorPower k) :=
  ⟨PiTensorProduct.reindex A (fun _ ↦ E) σ, H.isHom_tensorPower_reindex k σ⟩

/-- Underlying linear equivalence of `H.tensorPowerReindexIso k σ`. -/
@[simp, grind =] theorem tensorPowerReindexIso_toLinearEquiv (H : HiggsModule A Ω E)
    (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (H.tensorPowerReindexIso k σ).toLinearEquiv = PiTensorProduct.reindex A (fun _ ↦ E) σ := rfl

private theorem sum_commute_pow_eq_zero {ι R : Type*} [Ring R] (s : Finset ι)
    (T : ι → R) (hcomm : ∀ i j, Commute (T i) (T j)) {N : ℕ}
    (hnil : ∀ i ∈ s, T i ^ (N + 1) = 0) : (∑ i ∈ s, T i) ^ (s.card * N + 1) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hT : Commute (T a) (∑ i ∈ s', T i) := Commute.sum_right s' _ _ fun j _ ↦ hcomm a j
    have ha0 : T a ^ (N + 1) = 0 := hnil a (Finset.mem_insert_self a s')
    have hs0 : (∑ i ∈ s', T i) ^ (s'.card * N + 1) = 0 :=
      ih fun j hj ↦ hnil j (Finset.mem_insert_of_mem hj)
    rw [show (s'.card + 1) * N + 1 = N + s'.card * N + 1 by ring]
    exact commute_add_pow_eq_zero hT ha0 hs0

/-- The `0`-th tensor power `H.tensorPower 0` acts trivially and has nilpotence level `0`. -/
theorem hasNilpotenceLevel_zero_tensorPower_zero (H : HiggsModule A Ω E) :
    (H.tensorPower 0).HasNilpotenceLevel 0 := fun ω ↦ by simp [tensorPower_apply]

/-- Nilpotence-level bound for tensor powers: if `H` has nilpotence level `N`, then
`H.tensorPower k` has nilpotence level `k * N`. -/
theorem HasNilpotenceLevel.tensorPower {H : HiggsModule A Ω E} {N : ℕ}
    (hN : H.HasNilpotenceLevel N) (k : ℕ) : (H.tensorPower k).HasNilpotenceLevel (k * N) :=
  fun ω ↦ by
  rw [tensorPower_apply]
  have hcomm : ∀ i j : Fin k,
      Commute (tensorPowerFactor k i (H ω)) (tensorPowerFactor k j (H ω)) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [commute_iff_eq]
    · exact commute_tensorPowerFactor_of_ne hij (H ω) (H ω)
  have hnil : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      (tensorPowerFactor k i (H ω)) ^ (N + 1) = 0 := fun i _ ↦ by
    rw [tensorPowerFactor_pow, hN ω, map_zero]
  simpa using sum_commute_pow_eq_zero Finset.univ _ hcomm hnil

/-- Every `k`-fold tensor power of a nilpotent Higgs module is nilpotent. -/
theorem IsNilpotentHiggs.tensorPower {H : HiggsModule A Ω E} (h : H.IsNilpotentHiggs) (k : ℕ) :
    (H.tensorPower k).IsNilpotentHiggs := let ⟨N, hN⟩ := h; ⟨k * N, hN.tensorPower k⟩

end TensorPower

/-! ### Antisymmetric tensor power and antisymmetrization projector -/

section Antisymmetric

variable (A E : Type*) [CommRing A] [AddCommGroup E] [Module A E]

/-- The `A`-submodule of `𝔖_k`-antisymmetric tensors in `⨂[A] _ : Fin k, E`, consisting of
tensors `t` satisfying `PiTensorProduct.reindex A (fun _ ↦ E) σ t = (σ.sign : ℤ) • t`
for every permutation `σ : Equiv.Perm (Fin k)`. -/
@[expose] def antisymmetricSubmodule (k : ℕ) : Submodule A (⨂[A] _ : Fin k, E) where
  carrier := {t | ∀ σ : Equiv.Perm (Fin k),
    PiTensorProduct.reindex A (fun _ ↦ E) σ t = (Equiv.Perm.sign σ : ℤ) • t}
  add_mem' {t₁ t₂} h₁ h₂ σ := by rw [map_add, h₁ σ, h₂ σ, zsmul_add]
  zero_mem' σ := by rw [map_zero, zsmul_zero]
  smul_mem' a {t} ht σ := by rw [map_smul, ht σ, smul_comm]

variable {A E}

/-- Membership characterization for `HiggsModule.antisymmetricSubmodule`. -/
@[simp, grind =] theorem mem_antisymmetricSubmodule {k : ℕ} {t : ⨂[A] _ : Fin k, E} :
    t ∈ antisymmetricSubmodule A E k ↔
      ∀ σ : Equiv.Perm (Fin k),
        PiTensorProduct.reindex A (fun _ ↦ E) σ t = (Equiv.Perm.sign σ : ℤ) • t := Iff.rfl

/-- `antisymmetricSubmodule A E k` is invariant under `H.tensorPower k`. -/
theorem isInvariantSubmodule_antisymmetricSubmodule {Ω : Type*} [AddCommGroup Ω] [Module A Ω]
    (H : HiggsModule A Ω E) (k : ℕ) :
    (H.tensorPower k).IsInvariantSubmodule (antisymmetricSubmodule A E k) := by
  intro ω t ht σ
  have hhom := (isHom_iff_apply (H.tensorPower k) (H.tensorPower k)
    (PiTensorProduct.reindex A (fun _ ↦ E) σ).toLinearMap).mp
    (H.isHom_tensorPower_reindex k σ) ω t
  simp only [LinearEquiv.coe_toLinearMap] at hhom
  rw [hhom, ht σ, map_zsmul]

/-- The induced Higgs module `HiggsModule.antisymmetricTensorPower H k` on the
`𝔖_k`-antisymmetric submodule `antisymmetricSubmodule A E k`. -/
@[expose] def antisymmetricTensorPower {Ω : Type*} [AddCommGroup Ω] [Module A Ω]
    (H : HiggsModule A Ω E) (k : ℕ) : HiggsModule A Ω (antisymmetricSubmodule A E k) :=
  (H.tensorPower k).restrict (H.isInvariantSubmodule_antisymmetricSubmodule k)

/-- If `H` has nilpotence level `N`, then `H.antisymmetricTensorPower k` has level `k * N`. -/
theorem HasNilpotenceLevel.antisymmetricTensorPower {Ω : Type*} [AddCommGroup Ω] [Module A Ω]
    {H : HiggsModule A Ω E} {N : ℕ} (hN : H.HasNilpotenceLevel N) (k : ℕ) :
    (H.antisymmetricTensorPower k).HasNilpotenceLevel (k * N) := (hN.tensorPower k).restrict _

/-- Every antisymmetric tensor power of a nilpotent Higgs module is nilpotent. -/
theorem IsNilpotentHiggs.antisymmetricTensorPower {Ω : Type*} [AddCommGroup Ω] [Module A Ω]
    {H : HiggsModule A Ω E} (h : H.IsNilpotentHiggs) (k : ℕ) :
    (H.antisymmetricTensorPower k).IsNilpotentHiggs :=
  let ⟨N, hN⟩ := h; ⟨k * N, hN.antisymmetricTensorPower k⟩

private theorem reindex_reindex_perm (k : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    (PiTensorProduct.reindex A (fun _ ↦ E) τ).toLinearMap.comp
      (PiTensorProduct.reindex A (fun _ ↦ E) σ).toLinearMap =
      (PiTensorProduct.reindex A (fun _ ↦ E) (τ * σ)).toLinearMap := by
  apply PiTensorProduct.ext; ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
  congr 1

section RatAlgebra

variable (A E) [Algebra ℚ A]

/-- Rational antisymmetrization projector on `⨂[A] _ : Fin k, E` over a `ℚ`-algebra `A`,
given by `(k!)⁻¹ • ∑ σ : Equiv.Perm (Fin k), (σ.sign : ℤ) • reindex σ`. -/
@[expose] noncomputable def antisymmetrizer (k : ℕ) :
    (⨂[A] _ : Fin k, E) →ₗ[A] (⨂[A] _ : Fin k, E) :=
  (k.factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin k),
    (Equiv.Perm.sign σ : ℤ) • (PiTensorProduct.reindex A (fun _ ↦ E) σ).toLinearMap

/-- Evaluation formula for `HiggsModule.antisymmetrizer`. -/
theorem antisymmetrizer_apply (k : ℕ) (t : ⨂[A] _ : Fin k, E) :
    antisymmetrizer A E k t =
      (k.factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.reindex A (fun _ ↦ E) σ t := by
  simp [antisymmetrizer]

variable {A E}

/-- Over any commutative `ℚ`-algebra `A`, `antisymmetrizer A E k` is a Higgs module
endomorphism of `H.tensorPower k`. -/
theorem isHom_antisymmetrizer {Ω : Type*} [AddCommGroup Ω] [Module A Ω]
    (H : HiggsModule A Ω E) (k : ℕ) :
    (H.tensorPower k).IsHom (H.tensorPower k) (antisymmetrizer A E k) := by
  have hsum : (H.tensorPower k).IsHom (H.tensorPower k)
      (∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) • (PiTensorProduct.reindex A (fun _ ↦ E) σ).toLinearMap) :=
    IsHom.sum Finset.univ _ fun σ _ ↦ (H.isHom_tensorPower_reindex k σ).zsmul _
  intro ω; refine LinearMap.ext fun t ↦ ?_
  simp only [antisymmetrizer, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [(isHom_iff_apply (H.tensorPower k) (H.tensorPower k) _).mp hsum ω t,
    LinearMap.map_smul_of_tower]

/-- Left composition of `antisymmetrizer A E k` with `PiTensorProduct.reindex _ _ τ` scales
by `(Equiv.Perm.sign τ : ℤ)`. -/
theorem reindex_antisymmetrizer (k : ℕ) (τ : Equiv.Perm (Fin k))
    (t : ⨂[A] _ : Fin k, E) :
    PiTensorProduct.reindex A (fun _ ↦ E) τ (antisymmetrizer A E k t) =
      (Equiv.Perm.sign τ : ℤ) • antisymmetrizer A E k t := by
  rw [antisymmetrizer_apply, ← LinearEquiv.coe_toLinearMap, LinearMap.map_smul_of_tower,
    LinearEquiv.coe_toLinearMap]
  conv_rhs => rw [smul_comm (Equiv.Perm.sign τ : ℤ) (k.factorial : ℚ)⁻¹]
  congr 1; rw [map_sum]
  have hrhs : (Equiv.Perm.sign τ : ℤ) • ∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.reindex A (fun _ ↦ E) σ t =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℤ) •
        ((Equiv.Perm.sign σ : ℤ) • PiTensorProduct.reindex A (fun _ ↦ E) σ t) := by
    simp only [← Int.cast_smul_eq_zsmul A, Finset.smul_sum]
  rw [hrhs]
  refine Fintype.sum_equiv (Equiv.mulLeft τ)
    (fun σ ↦ PiTensorProduct.reindex A (fun _ ↦ E) τ
      ((Equiv.Perm.sign σ : ℤ) • PiTensorProduct.reindex A (fun _ ↦ E) σ t))
    (fun ρ ↦ (Equiv.Perm.sign τ : ℤ) • (Equiv.Perm.sign ρ : ℤ) •
      PiTensorProduct.reindex A (fun _ ↦ E) ρ t) fun σ ↦ ?_
  have hcomp := LinearMap.congr_fun (reindex_reindex_perm k σ τ) t
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomp
  simp only [map_zsmul, Equiv.coe_mulLeft, hcomp, smul_smul, map_mul, Units.val_mul]
  rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- The image of `antisymmetrizer A E k` lies in `antisymmetricSubmodule A E k`. -/
theorem antisymmetrizer_mem_antisymmetricSubmodule (k : ℕ) (t : ⨂[A] _ : Fin k, E) :
    antisymmetrizer A E k t ∈ antisymmetricSubmodule A E k :=
  fun τ ↦ reindex_antisymmetrizer k τ t

/-- `antisymmetrizer A E k` acts as the identity on `antisymmetricSubmodule A E k`. -/
theorem antisymmetrizer_apply_of_mem_antisymmetricSubmodule {k : ℕ}
    {t : ⨂[A] _ : Fin k, E} (ht : t ∈ antisymmetricSubmodule A E k) :
    antisymmetrizer A E k t = t := by
  rw [antisymmetrizer_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.reindex A (fun _ ↦ E) σ t =
      (k.factorial : ℕ) • t := by
    calc
      ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : ℤ) • PiTensorProduct.reindex A (fun _ ↦ E) σ t
          = ∑ σ : Equiv.Perm (Fin k),
              ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) • t :=
            Finset.sum_congr rfl fun σ _ ↦ by rw [ht σ, smul_smul]
      _ = ∑ _σ : Equiv.Perm (Fin k), t := Finset.sum_congr rfl fun σ _ ↦ by
            rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      _ = (k.factorial : ℕ) • t := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

/-- Idempotence of `antisymmetrizer A E k`. -/
@[simp] theorem antisymmetrizer_comp_antisymmetrizer (k : ℕ) :
    (antisymmetrizer A E k).comp (antisymmetrizer A E k) = antisymmetrizer A E k :=
  LinearMap.ext fun t ↦ antisymmetrizer_apply_of_mem_antisymmetricSubmodule
    (antisymmetrizer_mem_antisymmetricSubmodule k t)

/-- Pointwise idempotence of `antisymmetrizer A E k`. -/
@[simp] theorem antisymmetrizer_apply_antisymmetrizer (k : ℕ) (t : ⨂[A] _ : Fin k, E) :
    antisymmetrizer A E k (antisymmetrizer A E k t) = antisymmetrizer A E k t :=
  antisymmetrizer_apply_of_mem_antisymmetricSubmodule
    (antisymmetrizer_mem_antisymmetricSubmodule k t)

/-- The range of `antisymmetrizer A E k` equals `antisymmetricSubmodule A E k`. -/
@[simp] theorem range_antisymmetrizer (k : ℕ) :
    LinearMap.range (antisymmetrizer A E k) = antisymmetricSubmodule A E k := by
  ext t
  refine ⟨?_, fun ht ↦ ⟨t, antisymmetrizer_apply_of_mem_antisymmetricSubmodule ht⟩⟩
  rintro ⟨s, rfl⟩; exact antisymmetrizer_mem_antisymmetricSubmodule k s

end RatAlgebra

end Antisymmetric

/-! ### Algebraic separation witnesses over `ℚ` -/

section Witnesses

/-- Rank-`2` Jordan Higgs module over `ℚ` on `Fin 2 → ℚ`, transporting
`HiggsModule.jordanHiggsModule 1` along `(LinearEquiv.finTwoArrow ℚ ℚ).symm`. -/
@[expose] def jordanFinTwoHiggsModule : HiggsModule ℚ ℚ (Fin 2 → ℚ) :=
  (jordanHiggsModule (1 : ℚ)).ofLinearEquiv (LinearEquiv.finTwoArrow ℚ ℚ).symm

/-- `jordanFinTwoHiggsModule` has nilpotence level `1`. -/
theorem hasNilpotenceLevel_one_jordanFinTwoHiggsModule :
    jordanFinTwoHiggsModule.HasNilpotenceLevel 1 :=
  (hasNilpotenceLevel_ofLinearEquiv_iff _ _ 1).mpr (hasNilpotenceLevel_one_jordanHiggsModule 1)

/-- The tensor square `jordanFinTwoHiggsModule.tensor jordanFinTwoHiggsModule` has level `2`. -/
theorem hasNilpotenceLevel_two_tensor_jordanFinTwoHiggsModule :
    (jordanFinTwoHiggsModule.tensor jordanFinTwoHiggsModule).HasNilpotenceLevel 2 :=
  hasNilpotenceLevel_one_jordanFinTwoHiggsModule.tensor
    hasNilpotenceLevel_one_jordanFinTwoHiggsModule

private noncomputable def coordOneOneFunctional :
    ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) →ₗ[ℚ] ℚ :=
  TensorProduct.lift <| LinearMap.mk₂ ℚ (fun u v : Fin 2 → ℚ ↦ u 1 * v 1)
    (fun u₁ u₂ v ↦ by simp [add_mul]) (fun a u v ↦ by simp [smul_eq_mul, mul_assoc])
    (fun u v₁ v₂ ↦ by simp [mul_add]) (fun a u v ↦ by simp [smul_eq_mul]; ring)

/-- The tensor square of two level-`1` Jordan Higgs modules on `Fin 2 → ℚ` strictly jumps
to level `2`: it does NOT have nilpotence level `1`. -/
theorem not_hasNilpotenceLevel_one_tensor_jordanFinTwoHiggsModule :
    ¬ (jordanFinTwoHiggsModule.tensor jordanFinTwoHiggsModule).HasNilpotenceLevel 1 := by
  intro h1
  let e₀ : Fin 2 → ℚ := ![1, 0]; let e₁ : Fin 2 → ℚ := ![0, 1]
  have he₀ : jordanFinTwoHiggsModule 1 e₀ = e₁ := by
    ext i; fin_cases i <;> simp [jordanFinTwoHiggsModule, e₀, e₁]
  have he₁ : jordanFinTwoHiggsModule 1 e₁ = 0 := by
    ext i; fin_cases i <;> simp [jordanFinTwoHiggsModule, e₁]
  let H2 := jordanFinTwoHiggsModule.tensor jordanFinTwoHiggsModule
  have hsq : ((H2 1 ^ 2) (e₀ ⊗ₜ[ℚ] e₀)) = (2 : ℚ) • (e₁ ⊗ₜ[ℚ] e₁) := by
    rw [pow_two, mul_apply_eq_comp]
    have hstep1 : H2 1 (e₀ ⊗ₜ[ℚ] e₀) = e₁ ⊗ₜ[ℚ] e₀ + e₀ ⊗ₜ[ℚ] e₁ := by
      simp [H2, tensor_apply_tmul, he₀]
    rw [hstep1, map_add, tensor_apply_tmul, tensor_apply_tmul, he₀, he₁,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero, two_smul]
  have hval := congrArg coordOneOneFunctional hsq
  rw [h1 1, LinearMap.zero_apply, map_zero, map_smul] at hval
  have hc : coordOneOneFunctional (e₁ ⊗ₜ[ℚ] e₁) = 1 := by
    simp [coordOneOneFunctional, e₁]
  rw [hc, smul_eq_mul, mul_one] at hval; norm_num at hval

/-- Explicit antisymmetric `2`-tensor `e₀ ⊗ e₁ - e₁ ⊗ e₀` in
`⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ)`. -/
@[expose] noncomputable def jordanFinTwoAntisymWitness : ⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ) :=
  (2 : ℚ) • antisymmetrizer ℚ (Fin 2 → ℚ) 2
    (PiTensorProduct.tprod ℚ (fun i : Fin 2 ↦ Pi.single i (1 : ℚ)))

/-- `jordanFinTwoAntisymWitness` belongs to `antisymmetricSubmodule ℚ (Fin 2 → ℚ) 2`. -/
theorem jordanFinTwoAntisymWitness_mem_antisymmetricSubmodule :
    jordanFinTwoAntisymWitness ∈ antisymmetricSubmodule ℚ (Fin 2 → ℚ) 2 :=
  Submodule.smul_mem _ _ (antisymmetrizer_mem_antisymmetricSubmodule 2 _)

private noncomputable def detFinTwoFunctional :
    (⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ)) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift
    { toFun := fun v ↦ v 0 0 * v 1 1 - v 0 1 * v 1 0
      map_update_add' := fun {_} v i x y ↦ by fin_cases i <;> simp <;> ring
      map_update_smul' := fun {_} v i r x ↦ by fin_cases i <;> simp [smul_eq_mul] <;> ring }

/-- `jordanFinTwoAntisymWitness` is nonzero in `⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ)`. -/
theorem jordanFinTwoAntisymWitness_ne_zero : jordanFinTwoAntisymWitness ≠ 0 := by
  intro h0
  have hdet : detFinTwoFunctional jordanFinTwoAntisymWitness = 0 := by rw [h0, map_zero]
  rw [jordanFinTwoAntisymWitness, map_smul, antisymmetrizer_apply, map_smul, map_sum] at hdet
  have hsum : ∑ σ : Equiv.Perm (Fin 2),
      detFinTwoFunctional ((Equiv.Perm.sign σ : ℤ) •
        PiTensorProduct.reindex ℚ (fun _ ↦ (Fin 2 → ℚ)) σ
          (PiTensorProduct.tprod ℚ (fun i : Fin 2 ↦ Pi.single i (1 : ℚ)))) = 2 := by
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by decide
    rw [hperm, Finset.sum_pair (by decide)]
    simp [detFinTwoFunctional, Equiv.Perm.one_def]; norm_num
  rw [hsum] at hdet; norm_num at hdet

/-- Coordinate swap linear map `(x₀, x₁) ↦ (x₁, x₀)` on `Fin 2 → ℚ`. -/
@[expose] def swapFinTwoLinearMap : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := v ∘ Equiv.swap 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `swapFinTwoLinearMap` is a concrete `ℚ`-linear map failing `HiggsModule.IsHom` for
`jordanFinTwoHiggsModule` (while `LinearMap.id` satisfies `IsHom`). -/
theorem not_isHom_swapFinTwoLinearMap :
    ¬ jordanFinTwoHiggsModule.IsHom jordanFinTwoHiggsModule swapFinTwoLinearMap := by
  intro hhom
  let e₀ : Fin 2 → ℚ := ![1, 0]
  have h0 := congrArg (fun v : Fin 2 → ℚ ↦ v 0) ((isHom_iff_apply _ _ _).mp hhom 1 e₀)
  simp [jordanFinTwoHiggsModule, swapFinTwoLinearMap, e₀] at h0

end Witnesses

end HiggsModule
end AlgebraicGeometry
