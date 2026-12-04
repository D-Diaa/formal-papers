/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Deformation.ArtinianThickening
public import PaperLib.AlgebraicGeometry.Deformation.OrdinarySerreTateCoord.FormalRMTorus

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Canonical Serre–Tate Formal Torus, Homomorphism Lifting, and Witt-Tower Canonical Lifts

Extends `PaperLib.AlgebraicGeometry.Deformation.OrdinarySerreTateCoord` by establishing:
1. Canonical formal torus group identifications (`bilinQParamTensorAddEquiv`,
   `bilinQParamPadicTensorAddEquiv`, `bilinQParamTensorCommGrpNatIso`) with
   $\mathrm{Hom}(T_p A_0 \otimes T_p A_0^\vee, \widehat{\mathbb{G}}_m)$ and Baer-sum `CommGroup`
   structure on ordinary Barsotti–Tate extensions.
2. Homomorphisms `OrdinaryAbelianHom` (`etaleMap`, `dualMap`), Cartier duality, relative
   Frobenius `(id_Y, p • id_X)` and Verschiebung `(p • id_Y, id_X)`, Katz's lifting equation
   `LiftsAbelianHom`, and Schlessinger conditions `H0`–`H2`, `H4` for `endoLiftingFunctor`.
3. Integer-scalar / quadratic CM lifting equations, Deuring–Katz–Deligne rigidity, quasi-canonical
   $p^r$-torsion loci, canonical lift characterizations (`canonicalLift_characterizations`), and
   Witt-tower semilinear Frobenius canonical lift uniqueness (`wittTower_canonicalLift_unique`).

## References

* N. M. Katz, *Serre–Tate local moduli*, LNM 868, Springer, 1981, pp. 138–202, §§2–3.
* P. Deligne, *Cristaux ordinaires et coordonnées canoniques*, LNM 868, Springer, 1981, pp. 80–137.
* W. Messing, *The Crystals Associated to Barsotti–Tate Groups*, LNM 264, Springer, 1972, Ch. V.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

open CategoryTheory IsLocalRing PaperLib TauCeti TauCeti.Deformation
open PaperLib.AlgebraicGeometry.RMRosatiSerreTate
open scoped DualNumber TensorProduct WittVector.ConstantCoeff

namespace PaperLib.AlgebraicGeometry.Deformation

universe u v w₁ w₂ w₃ w₄

/-! ### 1. Canonical Formal Torus Structure on `BilinQParam` and Extensions -/

section FormalTorusStructure

variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

section BilinQParamTensor

variable {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂}
  [AddCommGroup Y] [AddCommGroup X]

/-- Pointwise integer-power evaluation on `BilinQParam A Y X`. -/
@[simp, grind =]
theorem bilinQParam_zpow_apply (q : BilinQParam A Y X) (m : ℤ) (y : Y) (x : X) :
    (q ^ m) y x = (q y x) ^ m := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, BilinQParam.pow_apply]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, BilinQParam.inv_apply, BilinQParam.pow_apply]

private noncomputable def bilinQParamToTensorHom (q : BilinQParam A Y X) :
    (Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A) :=
  (TensorProduct.lift (R := ℤ)
    { toFun := fun y ↦ (q.toAddHom y).toIntLinearMap
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ by
        change q.toAddHom (y₁ + y₂) x = q.toAddHom y₁ x + q.toAddHom y₂ x
        rw [map_add, AddMonoidHom.add_apply]
      map_smul' := fun n y ↦ LinearMap.ext fun x ↦ by
        change q.toAddHom (n • y) x = n • q.toAddHom y x
        rw [map_zsmul, AddMonoidHom.zsmul_apply] }).toAddMonoidHom

private theorem bilinQParamToTensorHom_tmul (q : BilinQParam A Y X) (y : Y) (x : X) :
    bilinQParamToTensorHom q (y ⊗ₜ[ℤ] x) = Additive.ofMul (q y x) := by
  let b : Y →ₗ[ℤ] (X →ₗ[ℤ] Additive (PrincipalUnits A)) :=
    { toFun := fun y ↦ (q.toAddHom y).toIntLinearMap
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ by
        change q.toAddHom (y₁ + y₂) x = q.toAddHom y₁ x + q.toAddHom y₂ x
        rw [map_add, AddMonoidHom.add_apply]
      map_smul' := fun n y ↦ LinearMap.ext fun x ↦ by
        change q.toAddHom (n • y) x = n • q.toAddHom y x
        rw [map_zsmul, AddMonoidHom.zsmul_apply] }
  change TensorProduct.lift b (y ⊗ₜ[ℤ] x) = Additive.ofMul (q y x)
  rw [TensorProduct.lift.tmul]; exact q.toAddHom_apply y x

end BilinQParamTensor

section BilinQParamTensorEquiv

variable {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂}

/-- Canonical additive equivalence identifying `Additive (BilinQParam A Y X)` with the formal torus
homomorphism group `(Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A)`. -/
noncomputable def bilinQParamTensorAddEquiv (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    Additive (BilinQParam A Y X) ≃+ ((Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A)) where
  toFun q := bilinQParamToTensorHom (Additive.toMul q)
  map_add' q₁ q₂ := by
    apply AddMonoidHom.toIntLinearMap_injective
    refine TensorProduct.ext' fun y x ↦ ?_
    change bilinQParamToTensorHom (Additive.toMul (q₁ + q₂)) (y ⊗ₜ[ℤ] x) =
      bilinQParamToTensorHom (Additive.toMul q₁) (y ⊗ₜ[ℤ] x) +
        bilinQParamToTensorHom (Additive.toMul q₂) (y ⊗ₜ[ℤ] x)
    rw [bilinQParamToTensorHom_tmul, bilinQParamToTensorHom_tmul, bilinQParamToTensorHom_tmul,
      toMul_add, BilinQParam.mul_apply, ofMul_mul]
  invFun φ := Additive.ofMul
    { toFun := fun y x ↦ Additive.toMul (φ (y ⊗ₜ[ℤ] x))
      map_add_left' := fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add, toMul_add]
      map_add_right' := fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add, toMul_add] }
  left_inv q := Additive.toMul.injective <| BilinQParam.ext fun y x ↦ by
    change Additive.toMul (bilinQParamToTensorHom (Additive.toMul q) (y ⊗ₜ[ℤ] x)) = _
    rw [bilinQParamToTensorHom_tmul, toMul_ofMul]
  right_inv φ := by
    apply AddMonoidHom.toIntLinearMap_injective
    refine TensorProduct.ext' fun y x ↦ ?_
    change bilinQParamToTensorHom _ (y ⊗ₜ[ℤ] x) = φ (y ⊗ₜ[ℤ] x)
    rw [bilinQParamToTensorHom_tmul]
    exact ofMul_toMul (φ (y ⊗ₜ[ℤ] x))

@[simp, grind =]
theorem bilinQParamTensorAddEquiv_apply_tmul [AddCommGroup Y] [AddCommGroup X]
    (q : BilinQParam A Y X) (y : Y) (x : X) :
    bilinQParamTensorAddEquiv A Y X (Additive.ofMul q) (y ⊗ₜ[ℤ] x) = Additive.ofMul (q y x) :=
  bilinQParamToTensorHom_tmul q y x

@[simp, grind =]
theorem bilinQParamTensorAddEquiv_symm_apply [AddCommGroup Y] [AddCommGroup X]
    (φ : (Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A)) (y : Y) (x : X) :
    Additive.toMul ((bilinQParamTensorAddEquiv A Y X).symm φ) y x =
      Additive.toMul (φ (y ⊗ₜ[ℤ] x)) := by rfl

/-- Naturality of `bilinQParamTensorAddEquiv` along morphisms `f : A ⟶ B`. -/
theorem bilinQParamTensorAddEquiv_naturality [AddCommGroup Y] [AddCommGroup X]
    {B : ArtinLocalAlg W k} (f : A ⟶ B) (q : BilinQParam A Y X) :
    bilinQParamTensorAddEquiv B Y X (Additive.ofMul (q.map f)) =
      (principalUnitsMap f).toAdditive.comp
        (bilinQParamTensorAddEquiv A Y X (Additive.ofMul q)) := by
  apply AddMonoidHom.toIntLinearMap_injective
  refine TensorProduct.ext' fun y x ↦ ?_
  change bilinQParamTensorAddEquiv B Y X (Additive.ofMul (q.map f)) (y ⊗ₜ[ℤ] x) =
    (principalUnitsMap f).toAdditive
      (bilinQParamTensorAddEquiv A Y X (Additive.ofMul q) (y ⊗ₜ[ℤ] x))
  rw [bilinQParamTensorAddEquiv_apply_tmul, bilinQParamTensorAddEquiv_apply_tmul,
    BilinQParam.map_apply]
  rfl

/-- Multiplicative group isomorphism between `BilinQParam A Y X` and the formal torus group
`Multiplicative ((Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A))`. -/
@[expose] noncomputable def bilinQParamTensorMulEquiv (A : ArtinLocalAlg W k)
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] :
    BilinQParam A Y X ≃* Multiplicative ((Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A)) where
  toFun q := Multiplicative.ofAdd (bilinQParamTensorAddEquiv A Y X (Additive.ofMul q))
  invFun φ := Additive.toMul ((bilinQParamTensorAddEquiv A Y X).symm (Multiplicative.toAdd φ))
  left_inv q := by simp
  right_inv φ := by simp
  map_mul' q₁ q₂ := Multiplicative.toAdd.injective (by simp)

/-- Multiplicative pushforward of `BilinQParam` along `f : A ⟶ B` as a `MonoidHom`. -/
def bilinQParamMapHom [AddCommGroup Y] [AddCommGroup X] {B : ArtinLocalAlg W k} (f : A ⟶ B) :
    BilinQParam A Y X →* BilinQParam B Y X where
  toFun q := q.map f
  map_one' := BilinQParam.ext fun _ _ ↦ by simp
  map_mul' _ _ := BilinQParam.ext fun _ _ ↦ by simp

@[simp, grind =]
theorem bilinQParamMapHom_apply [AddCommGroup Y] [AddCommGroup X] {B : ArtinLocalAlg W k}
    (f : A ⟶ B) (q : BilinQParam A Y X) : bilinQParamMapHom f q = q.map f := by rfl

end BilinQParamTensorEquiv

variable (W k) in
/-- Group-valued formal torus functor `A ↦ BilinQParam A Y X` on `ArtinLocalAlg W k`. -/
@[expose] def bilinQParamCommGrpFunctor (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    ArtinLocalAlg W k ⥤ CommGrpCat.{max v w₁ w₂} where
  obj A := CommGrpCat.of (BilinQParam A Y X)
  map f := CommGrpCat.ofHom (bilinQParamMapHom f)
  map_id _ := by ext q : 2; exact BilinQParam.ext fun _ _ ↦ by simp
  map_comp _ _ := by ext q : 2; exact BilinQParam.ext fun _ _ ↦ by simp

variable (W k) in
/-- Group-valued tensor formal torus functor
`A ↦ Multiplicative ((Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A))` on `ArtinLocalAlg W k`. -/
@[expose] noncomputable def tensorFormalTorusCommGrpFunctor (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    ArtinLocalAlg W k ⥤ CommGrpCat.{max v w₁ w₂} where
  obj A := CommGrpCat.of (Multiplicative ((Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A)))
  map f := CommGrpCat.ofHom
    { toFun := fun φ ↦ Multiplicative.ofAdd
        ((principalUnitsMap f).toAdditive.comp (Multiplicative.toAdd φ))
      map_one' := Multiplicative.toAdd.injective (AddMonoidHom.ext fun _ ↦ by simp)
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (AddMonoidHom.ext fun _ ↦ by simp) }
  map_id _ := by
    ext φ : 2
    exact Multiplicative.toAdd.injective (AddMonoidHom.ext fun z ↦ by dsimp; simp)
  map_comp f g := by
    ext φ : 2
    exact Multiplicative.toAdd.injective (AddMonoidHom.ext fun z ↦ by dsimp; simp; rfl)

variable (W k) in
/-- **Canonical Formal Torus Group Isomorphism**: natural isomorphism in `CommGrpCat`
identifying `bilinQParamCommGrpFunctor W k Y X` with `tensorFormalTorusCommGrpFunctor W k Y X`. -/
@[expose] noncomputable def bilinQParamTensorCommGrpNatIso (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    bilinQParamCommGrpFunctor W k Y X ≅ tensorFormalTorusCommGrpFunctor W k Y X :=
  NatIso.ofComponents
    (fun A ↦ (bilinQParamTensorMulEquiv A Y X).toCommGrpIso)
    (fun {A B} f ↦ by
      ext q : 2
      exact Multiplicative.toAdd.injective (bilinQParamTensorAddEquiv_naturality f q))

section PadicTensorBridge

variable (p : ℕ) [Fact p.Prime] [CharP k p]

private noncomputable def bilinQParamPadicEquiv (A : ArtinLocalAlg W k)
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    BilinQParam A Y X ≃
      (((ordinaryBTGroup p Y X).EtaleTate ⊗[ℤ_[p]] (ordinaryBTGroup p Y X).DualEtaleTate) →ₗ[ℤ_[p]]
        SerreTate.FormalGmAdd A) :=
  (extensionHomEquivBilinQParam p A Y X).symm.trans
    (TensorProduct.lift.equiv (RingHom.id ℤ_[p]) (ordinaryBTGroup p Y X).EtaleTate
      (ordinaryBTGroup p Y X).DualEtaleTate (SerreTate.FormalGmAdd A)).toEquiv

private theorem bilinQParamPadicEquiv_tmul (A : ArtinLocalAlg W k)
    {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (q : BilinQParam A Y X) (y : Y) (x : X) :
    (bilinQParamPadicEquiv p A Y X q
      ((⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ : (ordinaryBTGroup p Y X).EtaleTate) ⊗ₜ[ℤ_[p]]
        (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩ : (ordinaryBTGroup p Y X).DualEtaleTate))).toFormalGm = q y x := by
  let u : (ordinaryBTGroup p Y X).EtaleTate := ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩
  let v : (ordinaryBTGroup p Y X).DualEtaleTate := ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩
  change (TensorProduct.lift ((extensionHomEquivBilinQParam p A Y X).symm q)
    (u ⊗ₜ[ℤ_[p]] v)).toFormalGm = q y x
  rw [TensorProduct.lift.tmul]
  have he := extensionHomEquivBilinQParam_apply p A Y X
    ((extensionHomEquivBilinQParam p A Y X).symm q) y x
  rw [(extensionHomEquivBilinQParam p A Y X).apply_symm_apply] at he
  exact he.symm

/-- Canonical `ℤ_[p]`-linear tensor identification bridging `BilinQParam A Y X` directly to
`PaperLib.SerreTate`'s formal torus
`Hom_{ℤ_[p]}(T_p(G_0^{ét}) ⊗_{ℤ_[p]} T_p((G_0^∨)^{ét}), 𝔾̂_m(A))`. -/
noncomputable def bilinQParamPadicTensorAddEquiv (A : ArtinLocalAlg W k)
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    Additive (BilinQParam A Y X) ≃+
      (((ordinaryBTGroup p Y X).EtaleTate ⊗[ℤ_[p]] (ordinaryBTGroup p Y X).DualEtaleTate) →ₗ[ℤ_[p]]
        SerreTate.FormalGmAdd A) where
  toFun q := bilinQParamPadicEquiv p A Y X (Additive.toMul q)
  invFun ψ := Additive.ofMul ((bilinQParamPadicEquiv p A Y X).symm ψ)
  left_inv q := Additive.toMul.injective ((bilinQParamPadicEquiv p A Y X).left_inv _)
  right_inv ψ := (bilinQParamPadicEquiv p A Y X).right_inv ψ
  map_add' q₁ q₂ := by
    let p₁ : BilinQParam A Y X := Additive.toMul q₁
    let p₂ : BilinQParam A Y X := Additive.toMul q₂
    let eL := TensorProduct.lift.equiv (RingHom.id ℤ_[p])
      (ordinaryBTGroup p Y X).EtaleTate (ordinaryBTGroup p Y X).DualEtaleTate
      (SerreTate.FormalGmAdd A)
    apply eL.symm.injective
    apply (extensionHomEquivBilinQParam p A Y X).injective
    refine BilinQParam.ext fun y x ↦ ?_
    rw [extensionHomEquivBilinQParam_apply, extensionHomEquivBilinQParam_apply]
    change (bilinQParamPadicEquiv p A Y X (p₁ * p₂)
        ((⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ : (ordinaryBTGroup p Y X).EtaleTate) ⊗ₜ[ℤ_[p]]
          (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩ : (ordinaryBTGroup p Y X).DualEtaleTate))).toFormalGm =
      ((bilinQParamPadicEquiv p A Y X p₁ + bilinQParamPadicEquiv p A Y X p₂)
        ((⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ : (ordinaryBTGroup p Y X).EtaleTate) ⊗ₜ[ℤ_[p]]
          (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩ : (ordinaryBTGroup p Y X).DualEtaleTate))).toFormalGm
    rw [bilinQParamPadicEquiv_tmul, LinearMap.add_apply, SerreTate.FormalGmAdd.toFormalGm_add,
      bilinQParamPadicEquiv_tmul, bilinQParamPadicEquiv_tmul, BilinQParam.mul_apply]

@[simp, grind =]
theorem bilinQParamPadicTensorAddEquiv_apply_tmul (A : ArtinLocalAlg W k)
    {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (q : BilinQParam A Y X) (y : Y) (x : X) :
    (bilinQParamPadicTensorAddEquiv p A Y X (Additive.ofMul q)
      ((⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ : (ordinaryBTGroup p Y X).EtaleTate) ⊗ₜ[ℤ_[p]]
        (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩ : (ordinaryBTGroup p Y X).DualEtaleTate))).toFormalGm = q y x :=
  bilinQParamPadicEquiv_tmul p A q y x

/-- Canonical formal torus bijection identifying ordinary Barsotti–Tate extensions with
$\mathrm{Hom}_{\mathbb{Z}}(Y \otimes_{\mathbb{Z}} X, \widehat{\mathbb{G}}_m(A))$. -/
noncomputable def ordinaryBTExtensionTensorEquiv (A : ArtinLocalAlg W k)
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    OrdinaryBarsottiTateExtension p A Y X ≃ ((Y ⊗[ℤ] X) →+ Additive (PrincipalUnits A)) :=
  (serreTateBilinearQParamArtinEquiv p A Y X).trans <|
    Additive.ofMul.trans (bilinQParamTensorAddEquiv A Y X).toEquiv

@[simp, grind =]
theorem ordinaryBTExtensionTensorEquiv_apply_tmul (A : ArtinLocalAlg W k)
    {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (ext : OrdinaryBarsottiTateExtension p A Y X) (y : Y) (x : X) :
    ordinaryBTExtensionTensorEquiv p A Y X ext (y ⊗ₜ[ℤ] x) =
      Additive.ofMul (ext.qPairing y x) := by
  change bilinQParamTensorAddEquiv A Y X
    (Additive.ofMul (serreTateBilinearQParamArtinEquiv p A Y X ext)) (y ⊗ₜ[ℤ] x) = _
  rw [bilinQParamTensorAddEquiv_apply_tmul, serreTateBilinearQParamArtinEquiv_apply]

/-- Naturality of `ordinaryBTExtensionTensorEquiv` under base change `f : A ⟶ B`. -/
theorem ordinaryBTExtensionTensorEquiv_naturality {A B : ArtinLocalAlg W k} (f : A ⟶ B)
    {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (ext : OrdinaryBarsottiTateExtension p A Y X) :
    ordinaryBTExtensionTensorEquiv p B Y X (ext.map f) =
      (principalUnitsMap f).toAdditive.comp (ordinaryBTExtensionTensorEquiv p A Y X ext) := by
  apply AddMonoidHom.toIntLinearMap_injective
  refine TensorProduct.ext' fun y x ↦ ?_
  change ordinaryBTExtensionTensorEquiv p B Y X (ext.map f) (y ⊗ₜ[ℤ] x) =
    (principalUnitsMap f).toAdditive (ordinaryBTExtensionTensorEquiv p A Y X ext (y ⊗ₜ[ℤ] x))
  rw [ordinaryBTExtensionTensorEquiv_apply_tmul, ordinaryBTExtensionTensorEquiv_apply_tmul,
    OrdinaryBarsottiTateExtension.map_qPairing]
  rfl

/-- Canonical scoped Baer-sum `CommGroup` structure on `OrdinaryBarsottiTateExtension p A Y X`
transported from `BilinQParam A Y X` along the Serre–Tate equivalence. -/
noncomputable scoped instance instCommGroupOrdinaryBTExtension (A : ArtinLocalAlg W k)
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    CommGroup (OrdinaryBarsottiTateExtension p A Y X) :=
  (serreTateBilinearQParamArtinEquiv p A Y X).commGroup

/-- Under the Baer-sum group structure, `1` is `OrdinaryBarsottiTateExtension.canonicalLift`. -/
theorem ordinaryBTExtension_one_eq_canonicalLift (A : ArtinLocalAlg W k)
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    (1 : OrdinaryBarsottiTateExtension p A Y X) =
      OrdinaryBarsottiTateExtension.canonicalLift p A Y X := by
  apply (serreTateBilinearQParamArtinEquiv p A Y X).injective
  rw [serreTateBilinearQParamArtinEquiv_canonicalLift]
  exact (serreTateBilinearQParamArtinEquiv p A Y X).apply_symm_apply 1

end PadicTensorBridge

end FormalTorusStructure

/-! ### 2. Homomorphisms of Ordinary Abelian Varieties, Functoriality, and Cartier Duality -/

section HomomorphismFunctoriality

/-- A homomorphism $\alpha : A_0 \to B_0$ of ordinary abelian varieties (or Barsotti–Tate groups)
recorded on étale and dual-étale $p$-divisible lattices: a covariant map `etaleMap : Y₁ →+ Y₂`
and a contravariant dual map `dualMap : X₂ →+ X₁`. -/
@[ext]
structure OrdinaryAbelianHom (Y₁ : Type w₁) (X₁ : Type w₂) (Y₂ : Type w₃) (X₂ : Type w₄)
    [AddCommGroup Y₁] [AddCommGroup X₁] [AddCommGroup Y₂] [AddCommGroup X₂] where
  /-- Induced covariant map on étale Tate lattices. -/
  etaleMap : Y₁ →+ Y₂
  /-- Induced contravariant map on dual-étale Tate lattices. -/
  dualMap : X₂ →+ X₁

namespace OrdinaryAbelianHom

section Ops

variable {Y₁ : Type w₁} {X₁ : Type w₂} {Y₂ : Type w₃} {X₂ : Type w₄}
  [AddCommGroup Y₁] [AddCommGroup X₁] [AddCommGroup Y₂] [AddCommGroup X₂]

/-- Identity homomorphism on `(Y, X)`. -/
def id (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] :
    OrdinaryAbelianHom Y X Y X where
  etaleMap := AddMonoidHom.id Y
  dualMap := AddMonoidHom.id X

/-- Composition `β.comp α` of homomorphisms of ordinary abelian varieties. -/
def comp {Y₃ X₃ : Type*} [AddCommGroup Y₃] [AddCommGroup X₃]
    (β : OrdinaryAbelianHom Y₂ X₂ Y₃ X₃) (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    OrdinaryAbelianHom Y₁ X₁ Y₃ X₃ where
  etaleMap := β.etaleMap.comp α.etaleMap
  dualMap := α.dualMap.comp β.dualMap

/-- Cartier dual homomorphism $\alpha^\vee : (X_2, Y_2) \to (X_1, Y_1)$. -/
def dual (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) : OrdinaryAbelianHom X₂ Y₂ X₁ Y₁ where
  etaleMap := α.dualMap
  dualMap := α.etaleMap

/-- Scalar endomorphism pair `(a • id_Y, b • id_X)` for integers `a, b : ℤ`. -/
@[expose] def scalarPair (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] (a b : ℤ) :
    OrdinaryAbelianHom Y X Y X where
  etaleMap := a • AddMonoidHom.id Y
  dualMap := b • AddMonoidHom.id X

/-- Relative Frobenius homomorphism `(id_Y, p • id_X)` on `(Y, X)`, acting as `id` on `G₀^ét`
and `[p]` on `G₀°` (so `LiftsAbelianHom (frobenius p Y X) q₁ q₂ ↔ q₂ = q₁ ^ p`). -/
@[expose] def frobenius (p : ℕ) (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] :
    OrdinaryAbelianHom Y X Y X := scalarPair Y X 1 (p : ℤ)

/-- Verschiebung homomorphism `(p • id_Y, id_X)`, Cartier dual to relative Frobenius, acting as
`[p]` on `G₀^ét` and `id` on `G₀°` (so `LiftsAbelianHom (verschiebung p Y X) q₁ q₂ ↔ q₂ ^ p = q₁`).
-/
@[expose] def verschiebung (p : ℕ) (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] :
    OrdinaryAbelianHom Y X Y X := scalarPair Y X (p : ℤ) 1

@[simp, grind =] theorem id_etaleMap (Y : Type w₁) (X : Type w₂) [AddCommGroup Y]
    [AddCommGroup X] : (id Y X).etaleMap = AddMonoidHom.id Y := by rfl
@[simp, grind =] theorem id_dualMap (Y : Type w₁) (X : Type w₂) [AddCommGroup Y]
    [AddCommGroup X] : (id Y X).dualMap = AddMonoidHom.id X := by rfl
@[simp, grind =] theorem comp_etaleMap {Y₃ X₃ : Type*} [AddCommGroup Y₃] [AddCommGroup X₃]
    (β : OrdinaryAbelianHom Y₂ X₂ Y₃ X₃) (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    (β.comp α).etaleMap = β.etaleMap.comp α.etaleMap := by rfl
@[simp, grind =] theorem comp_dualMap {Y₃ X₃ : Type*} [AddCommGroup Y₃] [AddCommGroup X₃]
    (β : OrdinaryAbelianHom Y₂ X₂ Y₃ X₃) (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    (β.comp α).dualMap = α.dualMap.comp β.dualMap := by rfl
@[simp, grind =] theorem dual_etaleMap (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    α.dual.etaleMap = α.dualMap := by rfl
@[simp, grind =] theorem dual_dualMap (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    α.dual.dualMap = α.etaleMap := by rfl
@[simp, grind =] theorem dual_dual (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    α.dual.dual = α := by rfl
@[simp, grind =] theorem dual_id (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] :
    (id Y X).dual = id X Y := by rfl
@[simp, grind =] theorem dual_comp {Y₃ X₃ : Type*} [AddCommGroup Y₃] [AddCommGroup X₃]
    (β : OrdinaryAbelianHom Y₂ X₂ Y₃ X₃) (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    (β.comp α).dual = α.dual.comp β.dual := by rfl
@[simp, grind =] theorem comp_id (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    α.comp (id Y₁ X₁) = α := by rfl
@[simp, grind =] theorem id_comp (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    (id Y₂ X₂).comp α = α := by rfl
theorem comp_assoc {Y₃ X₃ Y₄ X₄ : Type*} [AddCommGroup Y₃] [AddCommGroup X₃]
    [AddCommGroup Y₄] [AddCommGroup X₄] (γ : OrdinaryAbelianHom Y₃ X₃ Y₄ X₄)
    (β : OrdinaryAbelianHom Y₂ X₂ Y₃ X₃) (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by rfl
@[simp, grind =] theorem dual_frobenius (p : ℕ) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] : (frobenius p Y X).dual = verschiebung p X Y := by rfl
@[simp, grind =] theorem dual_verschiebung (p : ℕ) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] : (verschiebung p Y X).dual = frobenius p X Y := by rfl

end Ops

section PadicHom

variable (p : ℕ) [Fact p.Prime] {Y₁ X₁ Y₂ X₂ : Type w₁}
  [AddCommGroup Y₁] [AddCommGroup X₁] [AddCommGroup Y₂] [AddCommGroup X₂]
  [Module.Free ℤ Y₁] [Module.Finite ℤ Y₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁]
  [Module.Free ℤ Y₂] [Module.Finite ℤ Y₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]

/-- `ℤ_[p]`-linear extension of `α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂` to a morphism of
`SerreTate.OrdinaryBTGroup`s. -/
noncomputable def toSerreTateHom (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    SerreTate.OrdinaryBTHom (ordinaryBTGroup p Y₁ X₁) (ordinaryBTGroup p Y₂ X₂) where
  etaleMap :=
    let fY : Y₁ →+ (ordinaryBTGroup p Y₂ X₂).EtaleTate :=
      { toFun := fun y ↦ (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] α.etaleMap y⟩ : ULift (ℤ_[p] ⊗[ℤ] Y₂))
        map_zero' := ULift.ext (by rw [map_zero, TensorProduct.tmul_zero]; rfl)
        map_add' := fun _ _ ↦ ULift.ext (by rw [map_add, TensorProduct.tmul_add]; rfl) }
    (liftPadicTensorMap p Y₁ (ordinaryBTGroup p Y₂ X₂).EtaleTate fY).comp
      (ULift.moduleEquiv (R := ℤ_[p]) (M := ℤ_[p] ⊗[ℤ] Y₁)).toLinearMap
  dualMap :=
    let fX : X₂ →+ (ordinaryBTGroup p Y₁ X₁).DualEtaleTate :=
      { toFun := fun x ↦ (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] α.dualMap x⟩ : ULift (ℤ_[p] ⊗[ℤ] X₁))
        map_zero' := ULift.ext (by rw [map_zero, TensorProduct.tmul_zero]; rfl)
        map_add' := fun _ _ ↦ ULift.ext (by rw [map_add, TensorProduct.tmul_add]; rfl) }
    (liftPadicTensorMap p X₂ (ordinaryBTGroup p Y₁ X₁).DualEtaleTate fX).comp
      (ULift.moduleEquiv (R := ℤ_[p]) (M := ℤ_[p] ⊗[ℤ] X₂)).toLinearMap

@[simp, grind =]
theorem toSerreTateHom_etaleMap_tmul (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) (y : Y₁) :
    (α.toSerreTateHom p).etaleMap (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ : (ordinaryBTGroup p Y₁ X₁).EtaleTate) =
      (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] α.etaleMap y⟩ : (ordinaryBTGroup p Y₂ X₂).EtaleTate) := by
  change liftPadicTensorMap p Y₁ (ordinaryBTGroup p Y₂ X₂).EtaleTate _ ((1 : ℤ_[p]) ⊗ₜ[ℤ] y) = _
  rw [liftPadicTensorMap_apply_tmul, one_smul]; rfl

@[simp, grind =]
theorem toSerreTateHom_dualMap_tmul (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) (x : X₂) :
    (α.toSerreTateHom p).dualMap
        (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩ : (ordinaryBTGroup p Y₂ X₂).DualEtaleTate) =
      (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] α.dualMap x⟩ : (ordinaryBTGroup p Y₁ X₁).DualEtaleTate) := by
  change liftPadicTensorMap p X₂ (ordinaryBTGroup p Y₁ X₁).DualEtaleTate _
      ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) = _
  rw [liftPadicTensorMap_apply_tmul, one_smul]; rfl

end PadicHom

end OrdinaryAbelianHom

section PullbackAndLifting

variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]
variable {A : ArtinLocalAlg W k}
variable {Y₁ : Type w₁} {X₁ : Type w₂} {Y₂ : Type w₃} {X₂ : Type w₄}
  [AddCommGroup Y₁] [AddCommGroup X₁] [AddCommGroup Y₂] [AddCommGroup X₂]

/-- Left functorial pullback `q ↦ ((y, x) ↦ q (f y) x)` as a multiplicative homomorphism. -/
def bilinQParamPullbackLeft (f : Y₁ →+ Y₂) :
    BilinQParam A Y₂ X₂ →* BilinQParam A Y₁ X₂ where
  toFun q :=
    { toFun := fun y x ↦ q (f y) x
      map_add_left' := fun _ _ _ ↦ by rw [map_add, q.map_add_left]
      map_add_right' := fun _ _ _ ↦ q.map_add_right _ _ _ }
  map_one' := BilinQParam.ext fun _ _ ↦ rfl
  map_mul' _ _ := BilinQParam.ext fun _ _ ↦ rfl

/-- Right functorial pullback `q ↦ ((y, x) ↦ q y (g x))` as a multiplicative homomorphism. -/
def bilinQParamPullbackRight (g : X₂ →+ X₁) :
    BilinQParam A Y₁ X₁ →* BilinQParam A Y₁ X₂ where
  toFun q :=
    { toFun := fun y x ↦ q y (g x)
      map_add_left' := fun _ _ _ ↦ q.map_add_left _ _ _
      map_add_right' := fun _ _ _ ↦ by rw [map_add, q.map_add_right] }
  map_one' := BilinQParam.ext fun _ _ ↦ rfl
  map_mul' _ _ := BilinQParam.ext fun _ _ ↦ rfl

@[simp, grind =] theorem bilinQParamPullbackLeft_apply (f : Y₁ →+ Y₂) (q : BilinQParam A Y₂ X₂)
    (y : Y₁) (x : X₂) : bilinQParamPullbackLeft f q y x = q (f y) x := by rfl

@[simp, grind =] theorem bilinQParamPullbackRight_apply (g : X₂ →+ X₁) (q : BilinQParam A Y₁ X₁)
    (y : Y₁) (x : X₂) : bilinQParamPullbackRight g q y x = q y (g x) := by rfl

theorem transpose_bilinQParamPullbackLeft (f : Y₁ →+ Y₂) (q : BilinQParam A Y₂ X₂) :
    (bilinQParamPullbackLeft f q).transpose = bilinQParamPullbackRight f q.transpose :=
  BilinQParam.ext fun _ _ ↦ by simp

theorem transpose_bilinQParamPullbackRight (g : X₂ →+ X₁) (q : BilinQParam A Y₁ X₁) :
    (bilinQParamPullbackRight g q).transpose = bilinQParamPullbackLeft g q.transpose :=
  BilinQParam.ext fun _ _ ↦ by simp

/-- **Katz's Homomorphism Lifting Equation**: $\alpha = (f_Y, f_X^\vee)$ lifts from `q₁` to `q₂`
over `A` iff $q_2(f_Y(y), x) = q_1(y, f_X^\vee(x))$ for all $y \in Y_1, x \in X_2$. -/
@[expose] def LiftsAbelianHom (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂)
    (q₁ : BilinQParam A Y₁ X₁) (q₂ : BilinQParam A Y₂ X₂) : Prop :=
  ∀ (y : Y₁) (x : X₂), q₂ (α.etaleMap y) x = q₁ y (α.dualMap x)

theorem liftsAbelianHom_iff_pullback (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂)
    (q₁ : BilinQParam A Y₁ X₁) (q₂ : BilinQParam A Y₂ X₂) :
    LiftsAbelianHom α q₁ q₂ ↔
      bilinQParamPullbackLeft α.etaleMap q₂ = bilinQParamPullbackRight α.dualMap q₁ :=
  ⟨fun h ↦ BilinQParam.ext h, fun h y x ↦ congrArg (fun r : BilinQParam A Y₁ X₂ ↦ r y x) h⟩

theorem liftsAbelianHom_id (q : BilinQParam A Y₁ X₁) :
    LiftsAbelianHom (OrdinaryAbelianHom.id Y₁ X₁) q q := fun _ _ ↦ rfl

theorem liftsAbelianHom_one (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂) :
    LiftsAbelianHom α (1 : BilinQParam A Y₁ X₁) (1 : BilinQParam A Y₂ X₂) := fun _ _ ↦ rfl

theorem liftsAbelianHom_comp {Y₃ X₃ : Type*} [AddCommGroup Y₃] [AddCommGroup X₃]
    {α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂} {β : OrdinaryAbelianHom Y₂ X₂ Y₃ X₃}
    {q₁ : BilinQParam A Y₁ X₁} {q₂ : BilinQParam A Y₂ X₂} {q₃ : BilinQParam A Y₃ X₃}
    (hα : LiftsAbelianHom α q₁ q₂) (hβ : LiftsAbelianHom β q₂ q₃) :
    LiftsAbelianHom (β.comp α) q₁ q₃ := fun y x ↦ (hβ (α.etaleMap y) x).trans (hα y (β.dualMap x))

/-- **Cartier Duality Compatibility**: $\alpha$ lifts from `q₁` to `q₂` iff $\alpha^\vee$ lifts
from `q₂.transpose` to `q₁.transpose`. -/
theorem liftsAbelianHom_dual_iff (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂)
    (q₁ : BilinQParam A Y₁ X₁) (q₂ : BilinQParam A Y₂ X₂) :
    LiftsAbelianHom α.dual q₂.transpose q₁.transpose ↔ LiftsAbelianHom α q₁ q₂ :=
  ⟨fun h y x ↦ by
    have hxy := h x y
    simp only [BilinQParam.transpose_apply, OrdinaryAbelianHom.dual_etaleMap,
      OrdinaryAbelianHom.dual_dualMap] at hxy
    exact hxy.symm,
   fun h x y ↦ by
    simp only [BilinQParam.transpose_apply, OrdinaryAbelianHom.dual_etaleMap,
      OrdinaryAbelianHom.dual_dualMap]
    exact (h y x).symm⟩

theorem LiftsAbelianHom.map {B : ArtinLocalAlg W k} (φ : A ⟶ B)
    {α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂} {q₁ : BilinQParam A Y₁ X₁} {q₂ : BilinQParam A Y₂ X₂}
    (h : LiftsAbelianHom α q₁ q₂) : LiftsAbelianHom α (q₁.map φ) (q₂.map φ) := fun y x ↦ by
  simp only [BilinQParam.map_apply, h y x]

theorem LiftsAbelianHom.mul {α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂}
    {q₁ q₁' : BilinQParam A Y₁ X₁} {q₂ q₂' : BilinQParam A Y₂ X₂}
    (h : LiftsAbelianHom α q₁ q₂) (h' : LiftsAbelianHom α q₁' q₂') :
    LiftsAbelianHom α (q₁ * q₁') (q₂ * q₂') := fun y x ↦ by
  simp only [BilinQParam.mul_apply, h y x, h' y x]

theorem LiftsAbelianHom.inv {α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂}
    {q₁ : BilinQParam A Y₁ X₁} {q₂ : BilinQParam A Y₂ X₂} (h : LiftsAbelianHom α q₁ q₂) :
    LiftsAbelianHom α q₁⁻¹ q₂⁻¹ := fun y x ↦ by simp only [BilinQParam.inv_apply, h y x]

theorem liftsAbelianHom_self_iff_liftsEndo (α : OrdinaryAbelianHom Y₁ X₁ Y₁ X₁)
    (q : BilinQParam A Y₁ X₁) :
    LiftsAbelianHom α q q ↔ LiftsEndo q α.etaleMap α.dualMap := by rw [liftsEndo_def]; rfl

end PullbackAndLifting

section SerreTateLiftingBridge

variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

private theorem padicLinearMap_ext (p : ℕ) [Fact p.Prime] {Y : Type w₁} [AddCommGroup Y]
    {P : Type*} [AddCommGroup P] [Module ℤ_[p] P]
    {f g : ULift.{w₂} (ℤ_[p] ⊗[ℤ] Y) →ₗ[ℤ_[p]] P}
    (h : ∀ y : Y, f ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ = g ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩) : f = g := by
  let e := (ULift.moduleEquiv (R := ℤ_[p]) (M := ℤ_[p] ⊗[ℤ] Y)).symm.toLinearMap
  have hfg : f.comp e = g.comp e := by
    apply LinearMap.restrictScalars_injective ℤ
    refine TensorProduct.ext' fun a y ↦ ?_
    change f ⟨a ⊗ₜ[ℤ] y⟩ = g ⟨a ⊗ₜ[ℤ] y⟩
    have hsmul : (⟨a ⊗ₜ[ℤ] y⟩ : ULift.{w₂} (ℤ_[p] ⊗[ℤ] Y)) = a • ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ :=
      ULift.ext (by
        change a ⊗ₜ[ℤ] y = a • ((1 : ℤ_[p]) ⊗ₜ[ℤ] y)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])
    rw [hsmul, map_smul, map_smul, h y]
  exact LinearMap.ext fun ⟨z⟩ ↦ LinearMap.congr_fun hfg z

/-- Under `serreTateBilinearQParamArtinEquiv`, `LiftsAbelianHom α` on connected–étale extensions
is equivalent to Katz's extension-level morphism lifting `Nonempty (SerreTate.ExtHomLift ...)`. -/
theorem liftsAbelianHom_serreTate_iff (p : ℕ) [Fact p.Prime] [CharP k p]
    {A : ArtinLocalAlg W k} {Y₁ X₁ Y₂ X₂ : Type w₁}
    [AddCommGroup Y₁] [AddCommGroup X₁] [AddCommGroup Y₂] [AddCommGroup X₂]
    [Module.Free ℤ Y₁] [Module.Finite ℤ Y₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁]
    [Module.Free ℤ Y₂] [Module.Finite ℤ Y₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
    (α : OrdinaryAbelianHom Y₁ X₁ Y₂ X₂)
    (E₁ : SerreTate.ConnectedEtaleExtension (ordinaryBTGroup p Y₁ X₁) A)
    (E₂ : SerreTate.ConnectedEtaleExtension (ordinaryBTGroup p Y₂ X₂) A) :
    LiftsAbelianHom α
        (serreTateBilinearQParamArtinEquiv p A Y₁ X₁ (.ofConnectedEtaleExtension E₁))
        (serreTateBilinearQParamArtinEquiv p A Y₂ X₂ (.ofConnectedEtaleExtension E₂)) ↔
      Nonempty (SerreTate.ExtHomLift (α.toSerreTateHom p) E₁ E₂) := by
  rw [SerreTate.nonempty_extHomLift_iff_qPairing_eq]
  constructor
  · intro h u v
    rw [SerreTate.qPairing_mk, SerreTate.qPairing_mk]
    let φL : (ordinaryBTGroup p Y₁ X₁).EtaleTate →ₗ[ℤ_[p]]
        ((ordinaryBTGroup p Y₂ X₂).DualEtaleTate →ₗ[ℤ_[p]] SerreTate.FormalGmAdd A) :=
      E₂.extensionHom.comp (α.toSerreTateHom p).etaleMap
    let φR : (ordinaryBTGroup p Y₁ X₁).EtaleTate →ₗ[ℤ_[p]]
        ((ordinaryBTGroup p Y₂ X₂).DualEtaleTate →ₗ[ℤ_[p]] SerreTate.FormalGmAdd A) :=
      { toFun := fun t ↦ (E₁.extensionHom t).comp (α.toSerreTateHom p).dualMap
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
    have hEq : φL = φR :=
      padicLinearMap_ext p fun y ↦ padicLinearMap_ext p fun x ↦ SerreTate.FormalGmAdd.ext <| by
        let tY : (ordinaryBTGroup p Y₁ X₁).EtaleTate := ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩
        let tX : (ordinaryBTGroup p Y₂ X₂).DualEtaleTate := ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩
        change (E₂.extensionHom ((α.toSerreTateHom p).etaleMap tY) tX).toFormalGm =
          (E₁.extensionHom tY ((α.toSerreTateHom p).dualMap tX)).toFormalGm
        rw [OrdinaryAbelianHom.toSerreTateHom_etaleMap_tmul,
          OrdinaryAbelianHom.toSerreTateHom_dualMap_tmul]
        simpa [serreTateBilinearQParamArtinEquiv_apply,
          OrdinaryBarsottiTateExtension.qPairing_ofConnectedEtaleExtension] using h y x
    exact congrArg (fun f ↦ (f u v).toFormalGm) hEq
  · intro h y x
    rw [serreTateBilinearQParamArtinEquiv_apply, serreTateBilinearQParamArtinEquiv_apply,
      OrdinaryBarsottiTateExtension.qPairing_ofConnectedEtaleExtension,
      OrdinaryBarsottiTateExtension.qPairing_ofConnectedEtaleExtension]
    let tY : (ordinaryBTGroup p Y₁ X₁).EtaleTate := ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩
    let tX : (ordinaryBTGroup p Y₂ X₂).DualEtaleTate := ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩
    have h1 := h tY tX
    rw [SerreTate.qPairing_mk, SerreTate.qPairing_mk] at h1
    rw [OrdinaryAbelianHom.toSerreTateHom_etaleMap_tmul,
      OrdinaryAbelianHom.toSerreTateHom_dualMap_tmul] at h1
    exact h1

end SerreTateLiftingBridge

end HomomorphismFunctoriality

/-! ### 3. CM and Endomorphism Lifting Equations, Rigidity, and Canonical Lift Equivalences -/

section EndomorphismAndCMLifting

variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

section EndoSubgroupAndFunctor

variable {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]

/-- Subgroup of `BilinQParam A Y X` of deformations lifting all endomorphisms in `S`. -/
def endoLiftingSubgroup (A : ArtinLocalAlg W k) (S : Set (OrdinaryAbelianHom Y X Y X)) :
    Subgroup (BilinQParam A Y X) where
  carrier := { q | ∀ α ∈ S, LiftsAbelianHom α q q }
  one_mem' α _ := liftsAbelianHom_one α
  mul_mem' h₁ h₂ α hα := (h₁ α hα).mul (h₂ α hα)
  inv_mem' h α hα := (h α hα).inv

theorem mem_endoLiftingSubgroup_iff {A : ArtinLocalAlg W k}
    {S : Set (OrdinaryAbelianHom Y X Y X)} {q : BilinQParam A Y X} :
    q ∈ endoLiftingSubgroup A S ↔ ∀ α ∈ S, LiftsAbelianHom α q q := Iff.rfl

variable (W k) in
/-- Formal deformation subfunctor parametrizing deformations lifting every endomorphism in `S`. -/
@[expose] def endoLiftingFunctor (S : Set (OrdinaryAbelianHom Y X Y X)) :
    ArtinLocalAlg W k ⥤ Type (max v w₁ w₂) where
  obj A := { q : BilinQParam A Y X // ∀ α ∈ S, LiftsAbelianHom α q q }
  map f := TypeCat.ofHom fun q ↦ ⟨q.1.map f, fun α hα ↦ (q.2 α hα).map f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (BilinQParam.ext fun _ _ ↦ by simp)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (BilinQParam.ext fun _ _ ↦ by simp)

@[simp, grind =]
theorem endoLiftingFunctor_map_apply {S : Set (OrdinaryAbelianHom Y X Y X)}
    {A B : ArtinLocalAlg W k} (f : A ⟶ B) (q : (endoLiftingFunctor W k S).obj A) :
    (endoLiftingFunctor W k S).map f q = ⟨q.1.map f, fun α hα ↦ (q.2 α hα).map f⟩ := rfl

private theorem liftsAbelianHom_of_pullback_map {A' A'' A : ArtinLocalAlg W k}
    {f : A' ⟶ A} {g : A'' ⟶ A} (hg : Function.Surjective g.hom.left.hom)
    {α : OrdinaryAbelianHom Y X Y X}
    {q : BilinQParam (ArtinLocalAlg.pullback f g hg) Y X}
    (h1 : LiftsAbelianHom α (q.map (ArtinLocalAlg.pullbackFst f g hg))
      (q.map (ArtinLocalAlg.pullbackFst f g hg)))
    (h2 : LiftsAbelianHom α (q.map (ArtinLocalAlg.pullbackSnd f g hg))
      (q.map (ArtinLocalAlg.pullbackSnd f g hg))) :
    LiftsAbelianHom α q q := fun y x ↦
  (principalUnitsPullbackEquiv f g hg).injective <| Subtype.ext <| Prod.ext
    (by rw [principalUnitsPullbackEquiv_apply_fst, principalUnitsPullbackEquiv_apply_fst,
      ← BilinQParam.map_apply, ← BilinQParam.map_apply]; exact h1 y x)
    (by rw [principalUnitsPullbackEquiv_apply_snd, principalUnitsPullbackEquiv_apply_snd,
      ← BilinQParam.map_apply, ← BilinQParam.map_apply]; exact h2 y x)

/-- Bijectivity of the Schlessinger pullback comparison map for `endoLiftingFunctor W k S`. -/
theorem bijective_schlessingerPullbackMap_endoLifting (S : Set (OrdinaryAbelianHom Y X Y X))
    {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (endoLiftingFunctor W k S) f g hg) := by
  have hB := bijective_schlessingerPullbackMap_bilinQParam (W := W) (k := k) Y X f g hg
  refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (hB.1 (Subtype.ext (Prod.ext
      (congrArg (fun z ↦ z.1.1.1) hq) (congrArg (fun z ↦ z.1.2.1) hq)))),
    fun ⟨⟨q', q''⟩, hq⟩ ↦ ?_⟩
  obtain ⟨(q : BilinQParam (ArtinLocalAlg.pullback f g hg) Y X), hq_eq⟩ :=
    hB.2 ⟨(q'.1, q''.1), congrArg Subtype.val hq⟩
  have h1' : q.map (ArtinLocalAlg.pullbackFst f g hg) = q'.1 :=
    (schlessingerPullbackMap_apply_fst (bilinQParamFunctor W k Y X) f g hg q).symm.trans
      (congrArg (·.1.1) hq_eq)
  have h2' : q.map (ArtinLocalAlg.pullbackSnd f g hg) = q''.1 :=
    (schlessingerPullbackMap_apply_snd (bilinQParamFunctor W k Y X) f g hg q).symm.trans
      (congrArg (·.1.2) hq_eq)
  exact ⟨⟨q, fun α hα ↦ liftsAbelianHom_of_pullback_map hg (h1' ▸ q'.2 α hα) (h2' ▸ q''.2 α hα)⟩,
    Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) hq_eq))
      (Subtype.ext (congrArg (fun z ↦ z.1.2) hq_eq)))⟩

theorem hasSchlessingerH0_endoLifting (S : Set (OrdinaryAbelianHom Y X Y X)) :
    HasSchlessingerH0 (endoLiftingFunctor W k S) :=
  ⟨⟨{ default := ⟨1, fun α _ ↦ liftsAbelianHom_one α⟩
      uniq := fun q ↦ Subtype.ext (Subsingleton.elim q.1 1) }⟩⟩

theorem hasSchlessingerH1_endoLifting (S : Set (OrdinaryAbelianHom Y X Y X)) :
    HasSchlessingerH1 (endoLiftingFunctor W k S) :=
  ⟨fun f g hg ↦ (bijective_schlessingerPullbackMap_endoLifting S f g hg.surjective).surjective⟩

theorem hasSchlessingerH2_endoLifting (S : Set (OrdinaryAbelianHom Y X Y X)) :
    HasSchlessingerH2 (endoLiftingFunctor W k S) :=
  ⟨fun A' ↦ bijective_schlessingerPullbackMap_endoLifting S (ArtinLocalAlg.toResidue A')
    (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k))
    (ArtinLocalAlg.toResidue_surjective _)⟩

theorem hasSchlessingerH4_endoLifting (S : Set (OrdinaryAbelianHom Y X Y X)) :
    HasSchlessingerH4 (endoLiftingFunctor W k S) :=
  ⟨fun f hf ↦ bijective_schlessingerPullbackMap_endoLifting S f f hf.surjective⟩

end EndoSubgroupAndFunctor

section CMRigidityAndCanonicalLift

variable {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂}
  [AddCommGroup Y] [AddCommGroup X]

private theorem principalUnit_eq_one_of_zpow_coprime (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {c : ℤ} (hndvd : ¬ (p : ℤ) ∣ c) {z : PrincipalUnits A} (hz : z ^ c = 1) : z = 1 := by
  obtain ⟨N, hN⟩ := exists_pow_prime_pow_eq_one_principalUnits p A
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨u, v, huv⟩ := ((hp_prime.coprime_iff_not_dvd.mpr hndvd).symm).pow_right (n := N)
  have h2 : z ^ ((p : ℤ) ^ N) = 1 := by
    rw [← Int.natCast_pow, zpow_natCast]
    exact Subtype.ext (by rw [Subgroup.coe_pow]; exact hN N le_rfl z.1 z.2)
  calc
    z = z ^ (1 : ℤ) := (zpow_one z).symm
    _ = z ^ (u * c + v * (p : ℤ) ^ N) := by rw [huv]
    _ = (z ^ c) ^ u * (z ^ ((p : ℤ) ^ N)) ^ v := by
      rw [zpow_add, mul_comm u, zpow_mul, mul_comm v, zpow_mul]
    _ = 1 := by rw [hz, h2, one_zpow, one_zpow, one_mul]

/-- **Scalar / CM Lifting Equation**: an endomorphism acting by integer scalars `(a, b)` on
`(Y, X)` lifts to `q` iff `q ^ (a - b) = 1`. -/
theorem liftsAbelianHom_scalarPair_iff (a b : ℤ) (q : BilinQParam A Y X) :
    LiftsAbelianHom (OrdinaryAbelianHom.scalarPair Y X a b) q q ↔ q ^ (a - b) = 1 := by
  constructor
  · intro h
    refine BilinQParam.ext fun y x ↦ ?_
    rw [bilinQParam_zpow_apply, BilinQParam.one_apply, zpow_sub]
    have hyx := h y x
    simp only [OrdinaryAbelianHom.scalarPair, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      BilinQParam.map_zsmul_left, BilinQParam.map_zsmul_right] at hyx
    rw [hyx, mul_inv_cancel]
  · intro h y x
    have hyx := congrArg (fun r : BilinQParam A Y X ↦ r y x) h
    rw [bilinQParam_zpow_apply, BilinQParam.one_apply, zpow_sub, mul_inv_eq_one] at hyx
    simpa [OrdinaryAbelianHom.scalarPair] using hyx

/-- **Deuring–Katz–Deligne CM Rigidity Theorem**: over residue characteristic `p`, if an
endomorphism acts by integers `(a, b)` on `(Y, X)` with `¬ (p : ℤ) ∣ (a - b)`, then `q = 1` is
the UNIQUE deformation over `A` to which it lifts. -/
theorem eq_one_of_liftsAbelianHom_coprime_sub (p : ℕ) [Fact p.Prime] [CharP k p]
    {a b : ℤ} (hndvd : ¬ (p : ℤ) ∣ (a - b)) (q : BilinQParam A Y X) :
    LiftsAbelianHom (OrdinaryAbelianHom.scalarPair Y X a b) q q ↔ q = 1 := by
  rw [liftsAbelianHom_scalarPair_iff]
  refine ⟨fun hab ↦ BilinQParam.ext fun y x ↦
    principalUnit_eq_one_of_zpow_coprime p hndvd ?_, by rintro rfl; exact one_zpow _⟩
  have h' := congrArg (fun r : BilinQParam A Y X ↦ r y x) hab
  rwa [bilinQParam_zpow_apply, BilinQParam.one_apply] at h'

/-- **Quasi-Canonical Torsion Characterization**: if `a - b = (p : ℤ) ^ r * c` with
`¬ (p : ℤ) ∣ c`, then `scalarPair Y X a b` lifts to `q` iff `q ^ (p ^ r) = 1`. -/
theorem liftsAbelianHom_scalarPair_pow_iff (p : ℕ) [Fact p.Prime] [CharP k p]
    {a b c : ℤ} {r : ℕ} (hfac : a - b = (p : ℤ) ^ r * c) (hndvd : ¬ (p : ℤ) ∣ c)
    (q : BilinQParam A Y X) :
    LiftsAbelianHom (OrdinaryAbelianHom.scalarPair Y X a b) q q ↔ q ^ (p ^ r) = 1 := by
  rw [liftsAbelianHom_scalarPair_iff, hfac]
  refine ⟨fun h ↦ BilinQParam.ext fun y x ↦ ?_,
    fun h ↦ by rw [zpow_mul, ← Int.natCast_pow, zpow_natCast, h, one_zpow]⟩
  rw [BilinQParam.pow_apply, BilinQParam.one_apply]
  refine principalUnit_eq_one_of_zpow_coprime p hndvd ?_
  have h' := congrArg (fun w : BilinQParam A Y X ↦ w y x) h
  rwa [bilinQParam_zpow_apply, BilinQParam.one_apply, zpow_mul,
    ← Int.natCast_pow, zpow_natCast] at h'

/-- **Quadratic CM Integer-Scalar Lifting Criterion**: for an integer scalar pair
`(a • id_Y, (t - a) • id_X)` with `a, t : ℤ` (modelling a quadratic CM endomorphism acting by
`a` on `Y` and its conjugate `t - a` on `X`), lifting is equivalent to `q ^ (2 * a - t) = 1`,
and forces `q = 1` whenever `¬ (p : ℤ) ∣ (2 * a - t)`. -/
theorem liftsAbelianHom_quadraticCM_iff (p : ℕ) [Fact p.Prime] [CharP k p]
    (a t : ℤ) (q : BilinQParam A Y X) :
    (LiftsAbelianHom (OrdinaryAbelianHom.scalarPair Y X a (t - a)) q q ↔
        q ^ (2 * a - t) = 1) ∧
      (¬ (p : ℤ) ∣ (2 * a - t) →
        (LiftsAbelianHom (OrdinaryAbelianHom.scalarPair Y X a (t - a)) q q ↔ q = 1)) := by
  have hsub : a - (t - a) = 2 * a - t := by ring
  exact ⟨by rw [liftsAbelianHom_scalarPair_iff, hsub],
    fun hndvd ↦ eq_one_of_liftsAbelianHom_coprime_sub p (hsub.symm ▸ hndvd) q⟩

/-- **Off-Diagonal Relative Frobenius Lifting Equation**: `F_p = (id_Y, p • id_X)` lifts from
`q₁` to `q₂` iff `q₂ = frobAction p q₁` (`= q₁ ^ p`). -/
theorem liftsAbelianHom_frobenius_iff (p : ℕ) (q₁ q₂ : BilinQParam A Y X) :
    LiftsAbelianHom (OrdinaryAbelianHom.frobenius p Y X) q₁ q₂ ↔ q₂ = frobAction p q₁ :=
  ⟨fun h ↦ BilinQParam.ext fun y x ↦ by
      simpa [OrdinaryAbelianHom.frobenius, OrdinaryAbelianHom.scalarPair, frobAction_apply]
        using h y x,
    fun h y x ↦ by
      simpa [OrdinaryAbelianHom.frobenius, OrdinaryAbelianHom.scalarPair, frobAction_apply]
        using congrArg (fun r : BilinQParam A Y X ↦ r y x) h⟩

/-- Relative Frobenius `F_p` canonically lifts from `q` to the Frobenius quotient `frobAction p q`
(`q ↦ q ^ p`). -/
theorem liftsAbelianHom_frobenius_frobAction (p : ℕ) (q : BilinQParam A Y X) :
    LiftsAbelianHom (OrdinaryAbelianHom.frobenius p Y X) q (frobAction p q) :=
  (liftsAbelianHom_frobenius_iff p q (frobAction p q)).mpr rfl

/-- **Off-Diagonal Verschiebung Lifting Equation**: `V_p = (p • id_Y, id_X)` lifts from `q₁` to
`q₂` iff `frobAction p q₂ = q₁` (`q₂ ^ p = q₁`). -/
theorem liftsAbelianHom_verschiebung_iff (p : ℕ) (q₁ q₂ : BilinQParam A Y X) :
    LiftsAbelianHom (OrdinaryAbelianHom.verschiebung p Y X) q₁ q₂ ↔ frobAction p q₂ = q₁ :=
  ⟨fun h ↦ BilinQParam.ext fun y x ↦ by
      simpa [OrdinaryAbelianHom.verschiebung, OrdinaryAbelianHom.scalarPair, frobAction_apply]
        using h y x,
    fun h y x ↦ by
      simpa [OrdinaryAbelianHom.verschiebung, OrdinaryAbelianHom.scalarPair, frobAction_apply]
        using congrArg (fun r : BilinQParam A Y X ↦ r y x) h⟩

/-- Lifting Frobenius `(id_Y, p • id_X)` and Verschiebung `(p • id_Y, id_X)` as self-endomorphisms
of `q` are both equivalent to `frobAction p q = q`. -/
theorem liftsAbelianHom_frobenius_iff_verschiebung (p : ℕ) (q : BilinQParam A Y X) :
    (LiftsAbelianHom (OrdinaryAbelianHom.frobenius p Y X) q q ↔ frobAction p q = q) ∧
      (LiftsAbelianHom (OrdinaryAbelianHom.verschiebung p Y X) q q ↔ frobAction p q = q) :=
  ⟨(liftsAbelianHom_frobenius_iff p q q).trans eq_comm, liftsAbelianHom_verschiebung_iff p q q⟩

/-- **Canonical Lift Characterization Theorem**: over residue characteristic `p`, `q = 1` is
equivalent to equality with `canonicalLift`, lifting Frobenius, lifting Verschiebung, being fixed
by `frobAction p`, lifting all endomorphisms, and splitting of every extension representative. -/
theorem canonicalLift_characterizations (p : ℕ) [Fact p.Prime] [CharP k p]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (ext : OrdinaryBarsottiTateExtension p A Y X) :
    let q := serreTateBilinearQParamArtinEquiv p A Y X ext
    (q = 1 ↔ ext = OrdinaryBarsottiTateExtension.canonicalLift p A Y X) ∧
      (q = 1 ↔ LiftsAbelianHom (OrdinaryAbelianHom.frobenius p Y X) q q) ∧
      (q = 1 ↔ LiftsAbelianHom (OrdinaryAbelianHom.verschiebung p Y X) q q) ∧
      (q = 1 ↔ frobAction p q = q) ∧
      (q = 1 ↔ ∀ α : OrdinaryAbelianHom Y X Y X, LiftsAbelianHom α q q) ∧
      (q = 1 ↔ ∀ E : SerreTate.ConnectedEtaleExtension (ordinaryBTGroup p Y X) A,
        OrdinaryBarsottiTateExtension.ofConnectedEtaleExtension E = ext → E.IsSplit) := by
  intro q
  have hFV := liftsAbelianHom_frobenius_iff_verschiebung p q
  refine ⟨?_, by rw [hFV.1, frobAction_eq_self_iff], by rw [hFV.2, frobAction_eq_self_iff],
    (frobAction_eq_self_iff p q).symm, ?_, ?_⟩
  · exact ⟨fun hq ↦ (serreTateBilinearQParamArtinEquiv p A Y X).injective <| by
        rw [serreTateBilinearQParamArtinEquiv_canonicalLift]; exact hq,
      by rintro rfl; exact serreTateBilinearQParamArtinEquiv_canonicalLift p A Y X⟩
  · exact ⟨fun hq α ↦ hq ▸ liftsAbelianHom_one α, fun hall ↦
      (frobAction_eq_self_iff p q).mp (hFV.1.mp (hall (OrdinaryAbelianHom.frobenius p Y X)))⟩
  · constructor
    · intro hq E hE
      rw [SerreTate.ConnectedEtaleExtension.isSplit_iff_extensionHom_eq_zero]
      apply (extensionHomEquivBilinQParam p A Y X).injective
      refine BilinQParam.ext fun y x ↦ ?_
      rw [extensionHomEquivBilinQParam_apply, extensionHomEquivBilinQParam_apply]
      have hqE : (E.extensionHom ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩).toFormalGm =
          q y x := by
        rw [← OrdinaryBarsottiTateExtension.qPairing_ofConnectedEtaleExtension, hE,
          ← serreTateBilinearQParamArtinEquiv_apply]
      rw [hqE, hq, BilinQParam.one_apply]; rfl
    · intro hsplit
      obtain ⟨E, hE⟩ := OrdinaryBarsottiTateExtension.ofConnectedEtaleExtension_surjective ext
      have h0 : E.extensionHom = 0 :=
        (SerreTate.ConnectedEtaleExtension.isSplit_iff_extensionHom_eq_zero E).mp (hsplit E hE)
      refine BilinQParam.ext fun y x ↦ ?_
      change serreTateBilinearQParamArtinEquiv p A Y X ext y x = 1
      rw [serreTateBilinearQParamArtinEquiv_apply, ← hE,
        OrdinaryBarsottiTateExtension.qPairing_ofConnectedEtaleExtension, h0]; rfl

end CMRigidityAndCanonicalLift

end EndomorphismAndCMLifting

/-! ### 4. Witt Jet Tower Deformations, Semilinear Witt Frobenius, and Canonical Lift over $W(k)$ -/

section WittTowerCanonicalLift

variable (k : Type v) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

private theorem mem_maximalIdeal_witt_frobenius_iff (w : WittVector p k) :
    WittVector.frobeniusEquiv p k w ∈ maximalIdeal (WittVector p k) ↔
      w ∈ maximalIdeal (WittVector p k) := by
  rw [← WittVector.ker_constantCoeff_eq_maximalIdeal, RingHom.mem_ker, RingHom.mem_ker]
  change (WittVector.frobenius w).coeff 0 = 0 ↔ w.coeff 0 = 0
  rw [WittVector.coeff_frobenius_charP]
  exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero

private theorem map_frobeniusEquiv_maximalIdeal_pow (n : ℕ) :
    maximalIdeal (WittVector p k) ^ (n + 1) =
      Ideal.map (WittVector.frobeniusEquiv p k).toRingHom
        (maximalIdeal (WittVector p k) ^ (n + 1)) := by
  have h1 : Ideal.map (WittVector.frobeniusEquiv p k).toRingHom (maximalIdeal (WittVector p k)) =
      maximalIdeal (WittVector p k) := by
    let e := WittVector.frobeniusEquiv p k
    ext z
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    refine ⟨by rintro ⟨w, hw, rfl⟩; exact (mem_maximalIdeal_witt_frobenius_iff k p w).mpr hw,
      fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    rw [← mem_maximalIdeal_witt_frobenius_iff k p (e.symm z)]
    change e (e.symm z) ∈ maximalIdeal (WittVector p k)
    rwa [e.apply_symm_apply]
  rw [Ideal.map_pow, h1]

/-- Semilinear Witt Frobenius ring automorphism `σ_n : W_{n+1}(k) ≃+* W_{n+1}(k)`. -/
noncomputable def wittJetFrobEquiv (n : ℕ) :
    (ArtinLocalAlg.wittJet k p n).obj.left ≃+* (ArtinLocalAlg.wittJet k p n).obj.left :=
  Ideal.quotientEquiv (maximalIdeal (WittVector p k) ^ (n + 1))
    (maximalIdeal (WittVector p k) ^ (n + 1))
    (WittVector.frobeniusEquiv p k) (map_frobeniusEquiv_maximalIdeal_pow k p n)

@[simp, grind =]
theorem wittJetFrobEquiv_mk (n : ℕ) (w : WittVector p k) :
    wittJetFrobEquiv k p n (Ideal.Quotient.mk (maximalIdeal (WittVector p k) ^ (n + 1)) w) =
      Ideal.Quotient.mk (maximalIdeal (WittVector p k) ^ (n + 1)) (WittVector.frobenius w) := by
  rfl

/-- Over `k = ZMod p`, `wittJetFrobEquiv (ZMod p) p n` is the identity. -/
theorem wittJetFrobEquiv_zmodp (n : ℕ) (x : (ArtinLocalAlg.wittJet (ZMod p) p n).obj.left) :
    wittJetFrobEquiv (ZMod p) p n x = x := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [wittJetFrobEquiv_mk, WittVector.frobenius_zmodp]

theorem augmentation_wittJetFrobEquiv (n : ℕ) (x : (ArtinLocalAlg.wittJet k p n).obj.left) :
    (ArtinLocalAlg.wittJet k p n).augmentation (wittJetFrobEquiv k p n x) =
      ((ArtinLocalAlg.wittJet k p n).augmentation x) ^ p := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [wittJetFrobEquiv_mk, ArtinLocalAlg.augmentation_wittJet_mk,
    ArtinLocalAlg.augmentation_wittJet_mk, WittVector.coeff_frobenius_charP]

/-- Semilinear Witt Frobenius group automorphism on `PrincipalUnits (wittJet k p n)`. -/
@[expose] noncomputable def wittJetFrobPrincipalUnits (n : ℕ) :
    PrincipalUnits (ArtinLocalAlg.wittJet k p n) ≃*
      PrincipalUnits (ArtinLocalAlg.wittJet k p n) where
  toFun u :=
    ⟨Units.map (wittJetFrobEquiv k p n).toRingHom.toMonoidHom u.1,
      mem_principalUnits_iff.mpr <| by
        change (ArtinLocalAlg.wittJet k p n).augmentation (wittJetFrobEquiv k p n u.1.1) = 1
        rw [augmentation_wittJetFrobEquiv, mem_principalUnits_iff.mp u.2, one_pow]⟩
  invFun u :=
    ⟨Units.map (wittJetFrobEquiv k p n).symm.toRingHom.toMonoidHom u.1,
      mem_principalUnits_iff.mpr <| by
        set c : k := (ArtinLocalAlg.wittJet k p n).augmentation
          ((wittJetFrobEquiv k p n).symm u.1.1)
        have hc : c ^ p = 1 := by
          rw [← augmentation_wittJetFrobEquiv, RingEquiv.apply_symm_apply]
          exact mem_principalUnits_iff.mp u.2
        have hsub : (c - 1) ^ p = 0 := by rw [sub_pow_char, one_pow, hc, sub_self]
        exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp hsub)⟩
  left_inv u := Subtype.ext <| Units.ext <| (wittJetFrobEquiv k p n).symm_apply_apply u.1.1
  right_inv u := Subtype.ext <| Units.ext <| (wittJetFrobEquiv k p n).apply_symm_apply u.1.1
  map_mul' _ _ := Subtype.ext <| Units.ext <| map_mul _ _ _

/-- Semilinear Witt Frobenius action `σ_n^*` on bilinear Serre–Tate parameters over
`ArtinLocalAlg.wittJet k p n`. -/
noncomputable def wittJetFrobBilinQParam (n : ℕ) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] (q : BilinQParam (ArtinLocalAlg.wittJet k p n) Y X) :
    BilinQParam (ArtinLocalAlg.wittJet k p n) Y X where
  toFun y x := wittJetFrobPrincipalUnits k p n (q y x)
  map_add_left' _ _ _ := by rw [q.map_add_left, map_mul]
  map_add_right' _ _ _ := by rw [q.map_add_right, map_mul]

@[simp, grind =] theorem wittJetFrobBilinQParam_apply (n : ℕ) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] (q : BilinQParam (ArtinLocalAlg.wittJet k p n) Y X)
    (y : Y) (x : X) :
    wittJetFrobBilinQParam k p n q y x = wittJetFrobPrincipalUnits k p n (q y x) := by rfl

@[simp, grind =] theorem wittJetFrobBilinQParam_one (n : ℕ) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] :
    wittJetFrobBilinQParam k p n (1 : BilinQParam (ArtinLocalAlg.wittJet k p n) Y X) = 1 :=
  BilinQParam.ext fun _ _ ↦ map_one _

theorem wittJetFrobBilinQParam_pow (n m : ℕ) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] (q : BilinQParam (ArtinLocalAlg.wittJet k p n) Y X) :
    wittJetFrobBilinQParam k p n (q ^ m) = (wittJetFrobBilinQParam k p n q) ^ m :=
  BilinQParam.ext fun _ _ ↦ by
    simp only [wittJetFrobBilinQParam_apply, BilinQParam.pow_apply, map_pow]

theorem wittJetFrobBilinQParam_injective (n : ℕ) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] :
    Function.Injective (wittJetFrobBilinQParam k p n (Y := Y) (X := X)) := fun _ _ h ↦
  BilinQParam.ext fun y x ↦ (wittJetFrobPrincipalUnits k p n).injective <|
    congrArg (fun r : BilinQParam (ArtinLocalAlg.wittJet k p n) Y X ↦ r y x) h

/-- **Semilinear Frobenius Lifting on Witt Jets**: relative Frobenius `F_p` lifts from `q` to its
Witt-Frobenius twist `σ_n^*(q)` over `W_{n+1}(k)` iff `σ_n^*(q) = q ^ p`. -/
theorem liftsAbelianHom_frobenius_wittJetFrob_iff (n : ℕ) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] (q : BilinQParam (ArtinLocalAlg.wittJet k p n) Y X) :
    LiftsAbelianHom (OrdinaryAbelianHom.frobenius p Y X) q (wittJetFrobBilinQParam k p n q) ↔
      wittJetFrobBilinQParam k p n q = q ^ p := by
  rw [liftsAbelianHom_frobenius_iff]
  have hfrob : frobAction p q = q ^ p :=
    BilinQParam.ext fun y x ↦ by rw [frobAction_apply, BilinQParam.pow_apply]
  rw [hfrob]

/-- **Witt-Frobenius Fixed-Point Uniqueness**: over `W_{n+1}(k)` for a perfect field `k` of
characteristic `p`, `σ_n^*(q) = q ^ p` iff `q = 1`. -/
theorem wittJetFrobBilinQParam_eq_pow_iff (n : ℕ) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] (q : BilinQParam (ArtinLocalAlg.wittJet k p n) Y X) :
    wittJetFrobBilinQParam k p n q = q ^ p ↔ q = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rw [wittJetFrobBilinQParam_one, one_pow]⟩
  have hiter : ∀ m : ℕ, (wittJetFrobBilinQParam k p n)^[m] q = q ^ (p ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, wittJetFrobBilinQParam_pow, h, ← pow_mul,
        mul_comm, ← pow_succ]
  have hone : ∀ m : ℕ, (wittJetFrobBilinQParam k p n)^[m]
      (1 : BilinQParam (ArtinLocalAlg.wittJet k p n) Y X) = 1 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, wittJetFrobBilinQParam_one]
  obtain ⟨N, hN⟩ := exists_pow_prime_pow_eq_one_principalUnits p (ArtinLocalAlg.wittJet k p n)
  have hqN : q ^ (p ^ N) = 1 := BilinQParam.ext fun y x ↦ Subtype.ext <| by
    rw [BilinQParam.pow_apply, BilinQParam.one_apply, Subgroup.coe_pow]
    exact hN N le_rfl (q y x).1 (q y x).2
  exact (wittJetFrobBilinQParam_injective k p n).iterate N (by rw [hiter N, hqN, hone N])

/-- A levelwise family of bilinear Serre–Tate `q`-parameters over the $p$-typical Witt jet tower
`(ArtinLocalAlg.wittJet k p n)_{n ≥ 0}`. -/
@[ext]
structure WittTowerQParam (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] where
  /-- The Serre–Tate parameter at jet level `n`, over `W(k) / m^{n+1}`. -/
  level : ∀ n : ℕ, BilinQParam (ArtinLocalAlg.wittJet k p n) Y X

end WittTowerCanonicalLift

namespace WittTowerQParam

/-- Compatibility predicate across `ArtinLocalAlg.wittJetTransition`. -/
@[expose] def IsCompatible {k : Type v} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    (T : WittTowerQParam k p Y X) : Prop :=
  ∀ n : ℕ, (T.level (n + 1)).map (ArtinLocalAlg.wittJetTransition k p n) = T.level n

/-- The canonical lift tower over `W(k)` with `q_n = 1` at every Witt jet level `n`. -/
@[expose] noncomputable def canonical (k : Type v) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] :
    WittTowerQParam k p Y X where
  level _ := 1

theorem isCompatible_canonical (k : Type v) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X] :
    (canonical k p Y X).IsCompatible :=
  fun _ ↦ BilinQParam.ext fun _ _ ↦ by simp [canonical]

section WittTowerQParamSection

variable {k : Type v} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Levelwise Frobenius quotient action `q_n ↦ q_n ^ p` on Witt-tower deformations. -/
@[expose] noncomputable def frobAction {Y : Type w₁} {X : Type w₂} [AddCommGroup Y]
    [AddCommGroup X] (T : WittTowerQParam k p Y X) : WittTowerQParam k p Y X where
  level n := PaperLib.AlgebraicGeometry.Deformation.frobAction p (T.level n)

theorem IsCompatible.frobAction {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    {T : WittTowerQParam k p Y X} (hT : T.IsCompatible) :
    T.frobAction.IsCompatible := fun n ↦ by
  change (PaperLib.AlgebraicGeometry.Deformation.frobAction p (T.level (n + 1))).map
      (ArtinLocalAlg.wittJetTransition k p n) =
    PaperLib.AlgebraicGeometry.Deformation.frobAction p (T.level n)
  rw [← frobAction_map, hT n]

/-- **Canonical Lift Uniqueness over the Witt Tower $W(k)$**: equality with `canonical k p Y X`
is equivalent to semilinear Frobenius lifting `T.level n → σ_n^*(T.level n)` at every level, to
`σ_n^*(T.level n) = (T.level n) ^ p` at every level, and to lifting all endomorphisms at every
level. -/
theorem wittTower_canonicalLift_unique {Y : Type w₁} {X : Type w₂} [AddCommGroup Y]
    [AddCommGroup X] (T : WittTowerQParam k p Y X) :
    (T = canonical k p Y X ↔
        ∀ n, LiftsAbelianHom (OrdinaryAbelianHom.frobenius p Y X) (T.level n)
          (wittJetFrobBilinQParam k p n (T.level n))) ∧
      (T = canonical k p Y X ↔
        ∀ n, wittJetFrobBilinQParam k p n (T.level n) = (T.level n) ^ p) ∧
      (T = canonical k p Y X ↔
        ∀ (n : ℕ) (α : OrdinaryAbelianHom Y X Y X), LiftsAbelianHom α (T.level n) (T.level n)) := by
  have h2 : T = canonical k p Y X ↔
      ∀ n, wittJetFrobBilinQParam k p n (T.level n) = (T.level n) ^ p :=
    ⟨by rintro rfl n; change wittJetFrobBilinQParam k p n 1 = 1 ^ p; simp, fun h ↦ by
      ext n y x
      rw [(wittJetFrobBilinQParam_eq_pow_iff k p n (T.level n)).mp (h n)]; rfl⟩
  refine ⟨h2.trans (forall_congr' fun n ↦
      (liftsAbelianHom_frobenius_wittJetFrob_iff k p n (T.level n)).symm), h2,
    ⟨by rintro rfl _ α; exact liftsAbelianHom_one α, fun h ↦ by
      ext n y x
      have hq : T.level n = 1 := (frobAction_eq_self_iff p (T.level n)).mp
        ((liftsAbelianHom_frobenius_iff_verschiebung p (T.level n)).1.mp
          (h n (OrdinaryAbelianHom.frobenius p Y X)))
      rw [hq]; rfl⟩⟩

end WittTowerQParamSection

end WittTowerQParam

/-! ### 5. Concrete Ground Witnesses and Sharpness Counterexamples -/

section ConcreteGroundExamples

private noncomputable def zmod3DualUnit :
    PrincipalUnits (ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)) :=
  Additive.toMul (principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3))

private theorem zmod3DualUnit_ne_one : zmod3DualUnit ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun u ↦ principalUnitsDualNumbersAddEquiv (Additive.ofMul u)) h
  change principalUnitsDualNumbersAddEquiv (principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3)) =
    principalUnitsDualNumbersAddEquiv (Additive.ofMul 1) at h1
  rw [AddEquiv.apply_symm_apply, ofMul_one, map_zero] at h1
  exact one_ne_zero h1

private theorem zmod3DualUnit_pow_three : zmod3DualUnit ^ 3 = 1 :=
  Additive.ofMul.injective <| by
    change (3 : ℕ) • principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3) = 0
    rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]

/-- **Ground Example 1 ($g = 1$ ordinary elliptic curve over $\mathbb{F}_3[\varepsilon]$)**:
canonical lift `q = 1` lifts Frobenius; non-canonical lift `q = 1 + ε` has `q ≠ 1`, `q ^ 3 = 1`,
fails Frobenius liftability and unit-difference CM `(2, 1)`, yet lifts conductor-`3` `(4, 1)`
(sharpness of coprimality in Deuring–Katz–Deligne CM rigidity). -/
theorem exists_elliptic_dualNumbers_serreTate_canonical_and_sharp_cm :
    let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
    LiftsAbelianHom (OrdinaryAbelianHom.frobenius 3 ℤ ℤ)
        (1 : BilinQParam A ℤ ℤ) (1 : BilinQParam A ℤ ℤ) ∧
      ∃ q : BilinQParam A ℤ ℤ,
        q ≠ 1 ∧ q ^ 3 = 1 ∧
        ¬ LiftsAbelianHom (OrdinaryAbelianHom.frobenius 3 ℤ ℤ) q q ∧
        ¬ LiftsAbelianHom (OrdinaryAbelianHom.scalarPair ℤ ℤ 2 1) q q ∧
        LiftsAbelianHom (OrdinaryAbelianHom.scalarPair ℤ ℤ 4 1) q q := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
  let q : BilinQParam A ℤ ℤ :=
    { toFun := fun y x ↦ zmod3DualUnit ^ (y * x)
      map_add_left' := fun _ _ _ ↦ by simp [add_mul, zpow_add]
      map_add_right' := fun _ _ _ ↦ by simp [mul_add, zpow_add] }
  have hq_ne : q ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun r : BilinQParam A ℤ ℤ ↦ r 1 1) h
    change zmod3DualUnit ^ ((1 : ℤ) * 1) = 1 at h11
    exact zmod3DualUnit_ne_one (by simpa using h11)
  have hq3 : q ^ 3 = 1 := BilinQParam.ext fun y x ↦ by
    rw [BilinQParam.pow_apply, BilinQParam.one_apply]
    change (zmod3DualUnit ^ (y * x)) ^ 3 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zmod3DualUnit_pow_three,
      one_zpow]
  refine ⟨liftsAbelianHom_one _, q, hq_ne, hq3,
    fun h ↦ hq_ne ((frobAction_eq_self_iff 3 q).mp
      ((liftsAbelianHom_frobenius_iff_verschiebung 3 q).1.mp h)),
    fun h ↦ hq_ne ((eq_one_of_liftsAbelianHom_coprime_sub 3
      (by decide : ¬ (3 : ℤ) ∣ (2 - 1)) q).mp h),
    (liftsAbelianHom_scalarPair_pow_iff 3 (r := 1) (c := 1) (by decide) (by decide) q).mpr
      (by simpa using hq3)⟩

/-- **Ground Example 2 (Mixed-characteristic $g = 1$ elliptic curve over $W_2(\mathbb{F}_3)$)**:
exhibits the unique semilinear Frobenius-lifting canonical Witt tower over $W(\mathbb{F}_3)$
together with an explicit non-canonical lift `q₁ ≠ 1` over `wittJet (ZMod 3) 3 1` reducing to `1`
modulo `3` that satisfies `q₁ ^ 3 = 1`, fails semilinear Frobenius liftability, and fails
`σ₁^*(q₁) = q₁ ^ 3`. -/
theorem exists_wittJet_zmod3_mixed_char_noncanonical_and_canonical :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let A₁ := ArtinLocalAlg.wittJet (ZMod 3) 3 1
    (WittTowerQParam.canonical (ZMod 3) 3 ℤ ℤ).IsCompatible ∧
      (∃! T : WittTowerQParam (ZMod 3) 3 ℤ ℤ,
        ∀ n, LiftsAbelianHom (OrdinaryAbelianHom.frobenius 3 ℤ ℤ) (T.level n)
          (wittJetFrobBilinQParam (ZMod 3) 3 n (T.level n))) ∧
      ∃ q₁ : BilinQParam A₁ ℤ ℤ,
        q₁ ≠ 1 ∧
        q₁.map (ArtinLocalAlg.wittJetTransition (ZMod 3) 3 0) = 1 ∧
        q₁ ^ 3 = 1 ∧
        ¬ LiftsAbelianHom (OrdinaryAbelianHom.frobenius 3 ℤ ℤ) q₁
            (wittJetFrobBilinQParam (ZMod 3) 3 1 q₁) ∧
        wittJetFrobBilinQParam (ZMod 3) 3 1 q₁ ≠ q₁ ^ 3 := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  let A₁ := ArtinLocalAlg.wittJet (ZMod 3) 3 1
  have hirr : Irreducible (3 : WittVector 3 (ZMod 3)) :=
    WittVector.irreducible (p := 3) (k := ZMod 3)
  have hmax : maximalIdeal (WittVector 3 (ZMod 3)) = Ideal.span {(3 : WittVector 3 (ZMod 3))} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr
  have h3_mem : (3 : WittVector 3 (ZMod 3)) ∈ maximalIdeal (WittVector 3 (ZMod 3)) := by
    rw [hmax]; exact Ideal.subset_span rfl
  have h3_not_sq : (3 : WittVector 3 (ZMod 3)) ∉ maximalIdeal (WittVector 3 (ZMod 3)) ^ 2 := by
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h0 : (3 : WittVector 3 (ZMod 3)) * (1 - 3 * c) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_two, ← hc, sub_self]
    exact hirr.not_isUnit (isUnit_iff_exists_inv.mpr
      ⟨c, (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hirr.ne_zero)).symm⟩)
  let m3 : A₁.obj.left :=
    Ideal.Quotient.mk (maximalIdeal (WittVector 3 (ZMod 3)) ^ 2) (3 : WittVector 3 (ZMod 3))
  have hm3_ne : m3 ≠ 0 := fun h0 ↦ h3_not_sq (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hm3_max : m3 ∈ maximalIdeal A₁.obj.left := by
    rw [← ArtinLocalAlg.augmentation_eq_zero_iff]
    change (ArtinLocalAlg.wittJet (ZMod 3) 3 1).augmentation m3 = 0
    rw [ArtinLocalAlg.augmentation_wittJet_mk]
    change WittVector.constantCoeff (3 : WittVector 3 (ZMod 3)) = 0
    rw [map_ofNat]; exact ZMod.natCast_self 3
  have hm3_sq : m3 ^ 2 = 0 := by
    change Ideal.Quotient.mk (maximalIdeal (WittVector 3 (ZMod 3)) ^ 2)
      ((3 : WittVector 3 (ZMod 3)) ^ 2) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_two, pow_two]; exact Ideal.mul_mem_mul h3_mem h3_mem
  let u3 : PrincipalUnits A₁ := principalUnitOfMaximalIdeal ⟨m3, hm3_max⟩
  have hu3_val : (u3.1 : A₁.obj.left) = 1 + m3 := coe_principalUnitOfMaximalIdeal ⟨m3, hm3_max⟩
  have hu3_ne : u3 ≠ 1 := fun h1 ↦ by
    have hval : (u3.1 : A₁.obj.left) = 1 := congrArg (fun u : PrincipalUnits A₁ ↦ u.1.1) h1
    rw [hu3_val] at hval; exact hm3_ne (add_left_cancel (hval.trans (add_zero 1).symm))
  have hu3_pow : u3 ^ 3 = 1 := Subtype.ext <| Units.ext <| by
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, hu3_val]
    have h3m : (3 : A₁.obj.left) * m3 = 0 := by
      rw [show (3 : A₁.obj.left) = m3 from rfl, ← pow_two, hm3_sq]
    calc (1 + m3) ^ 3 = 1 + 3 * m3 + 3 * m3 ^ 2 + m3 ^ 2 * m3 := by ring
      _ = 1 := by rw [h3m, hm3_sq]; ring
  let q₁ : BilinQParam A₁ ℤ ℤ :=
    { toFun := fun y x ↦ u3 ^ (y * x)
      map_add_left' := fun _ _ _ ↦ by simp [add_mul, zpow_add]
      map_add_right' := fun _ _ _ ↦ by simp [mul_add, zpow_add] }
  have hq₁_ne : q₁ ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun r : BilinQParam A₁ ℤ ℤ ↦ r 1 1) h
    change u3 ^ ((1 : ℤ) * 1) = 1 at h11; exact hu3_ne (by simpa using h11)
  have hq₁_pow : q₁ ^ 3 = 1 := BilinQParam.ext fun y x ↦ by
    rw [BilinQParam.pow_apply, BilinQParam.one_apply]; change (u3 ^ (y * x)) ^ 3 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu3_pow, one_zpow]
  have hq₁_red : q₁.map (ArtinLocalAlg.wittJetTransition (ZMod 3) 3 0) = 1 := by
    refine BilinQParam.ext fun y x ↦ Subtype.ext <| Units.ext ?_
    rw [BilinQParam.map_apply, BilinQParam.one_apply, coe_principalUnitsMap_apply]
    have hu_red : (ArtinLocalAlg.wittJetTransition (ZMod 3) 3 0).hom.left.hom (u3.1 : A₁.obj.left) =
        1 := by
      rw [hu3_val, map_add, map_one]
      have hm0 : (ArtinLocalAlg.wittJetTransition (ZMod 3) 3 0).hom.left.hom m3 = 0 := by
        rw [ArtinLocalAlg.wittJetTransition_hom_left_hom_mk]
        change Ideal.Quotient.mk (maximalIdeal (WittVector 3 (ZMod 3)) ^ 1)
          (3 : WittVector 3 (ZMod 3)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]; exact h3_mem
      rw [hm0, add_zero]
    have hu_map : principalUnitsMap (ArtinLocalAlg.wittJetTransition (ZMod 3) 3 0) u3 = 1 :=
      Subtype.ext (Units.ext ((coe_principalUnitsMap_apply _ u3).trans hu_red))
    have hq_map :
        principalUnitsMap (ArtinLocalAlg.wittJetTransition (ZMod 3) 3 0) (q₁ y x) = 1 := by
      change principalUnitsMap _ (u3 ^ (y * x)) = 1; rw [map_zpow, hu_map, one_zpow]
    exact (coe_principalUnitsMap_apply _ (q₁ y x)).symm.trans
      (congrArg (fun u : PrincipalUnits _ ↦ u.1.1) hq_map)
  have hneq : wittJetFrobBilinQParam (ZMod 3) 3 1 q₁ ≠ q₁ ^ 3 :=
    fun h ↦ hq₁_ne ((wittJetFrobBilinQParam_eq_pow_iff (ZMod 3) 3 1 q₁).mp h)
  refine ⟨WittTowerQParam.isCompatible_canonical (ZMod 3) 3,
    ⟨WittTowerQParam.canonical (ZMod 3) 3 ℤ ℤ,
      ((WittTowerQParam.wittTower_canonicalLift_unique
        (WittTowerQParam.canonical (ZMod 3) 3 ℤ ℤ)).1).mp rfl,
      fun T hT ↦ ((WittTowerQParam.wittTower_canonicalLift_unique T).1).mpr hT⟩,
    q₁, hq₁_ne, hq₁_red, hq₁_pow,
    fun h ↦ hneq ((liftsAbelianHom_frobenius_wittJetFrob_iff (ZMod 3) 3 1 q₁).mp h), hneq⟩

/-- **Ground Example 3 ($g = 2$ ordinary abelian surface homomorphism lifting & duality)**:
over `ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)`, exhibits an asymmetric `q`-parameter `q₂` on
`(ℤ × ℤ, ℤ × ℤ)` (`q₂.transpose ≠ q₂`) and a homomorphism `α : (ℤ, ℤ) → (ℤ × ℤ, ℤ × ℤ)` lifting
from a nontrivial `g = 1` parameter `q₁` to `q₂`, together with its Cartier dual `α.dual`. -/
theorem exists_abelianSurface_homLift_and_cartierDual_asymmetric :
    let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
    ∃ (α : OrdinaryAbelianHom ℤ ℤ (ℤ × ℤ) (ℤ × ℤ))
      (q₁ : BilinQParam A ℤ ℤ) (q₂ : BilinQParam A (ℤ × ℤ) (ℤ × ℤ)),
      q₁ ≠ 1 ∧ q₂.transpose ≠ q₂ ∧
      LiftsAbelianHom α q₁ q₂ ∧
      LiftsAbelianHom α.dual q₂.transpose q₁.transpose := by
  let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
  let α : OrdinaryAbelianHom ℤ ℤ (ℤ × ℤ) (ℤ × ℤ) :=
    { etaleMap := AddMonoidHom.inl ℤ ℤ, dualMap := AddMonoidHom.fst ℤ ℤ }
  let q₁ : BilinQParam A ℤ ℤ :=
    { toFun := fun y x ↦ zmod3DualUnit ^ (y * x)
      map_add_left' := fun _ _ _ ↦ by simp [add_mul, zpow_add]
      map_add_right' := fun _ _ _ ↦ by simp [mul_add, zpow_add] }
  let q₂ : BilinQParam A (ℤ × ℤ) (ℤ × ℤ) :=
    { toFun := fun y x ↦ zmod3DualUnit ^ (y.1 * x.1 + y.2 * x.1)
      map_add_left' := fun y₁ y₂ x ↦ by
        simp only [Prod.fst_add, Prod.snd_add, ← zpow_add]; congr 1; ring
      map_add_right' := fun y x₁ x₂ ↦ by
        simp only [Prod.fst_add, ← zpow_add]; congr 1; ring }
  have hq₁_ne : q₁ ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun r : BilinQParam A ℤ ℤ ↦ r 1 1) h
    change zmod3DualUnit ^ ((1 : ℤ) * 1) = 1 at h11
    exact zmod3DualUnit_ne_one (by simpa using h11)
  have hq₂_asym : q₂.transpose ≠ q₂ := fun h ↦ by
    have h01 := congrArg (fun r : BilinQParam A (ℤ × ℤ) (ℤ × ℤ) ↦ r (0, 1) (1, 0)) h
    rw [BilinQParam.transpose_apply] at h01
    change zmod3DualUnit ^ ((1 : ℤ) * 0 + 0 * 0) = zmod3DualUnit ^ ((0 : ℤ) * 1 + 1 * 1) at h01
    simp only [mul_zero, add_zero, zero_add, mul_one, zpow_zero, zpow_one] at h01
    exact zmod3DualUnit_ne_one h01.symm
  have hlift : LiftsAbelianHom α q₁ q₂ := fun y x ↦ by
    change zmod3DualUnit ^ (y * x.1 + 0 * x.1) = zmod3DualUnit ^ (y * x.1); simp
  exact ⟨α, q₁, q₂, hq₁_ne, hq₂_asym, hlift, (liftsAbelianHom_dual_iff α q₁ q₂).mpr hlift⟩

end ConcreteGroundExamples

end PaperLib.AlgebraicGeometry.Deformation
