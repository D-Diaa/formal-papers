module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CartierDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtale
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtaleBT
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtaleSplit
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FrobeniusVerschiebung
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.InductiveSystem
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.StandardGroups
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Tate Modules, Character Lattices, and Lattice Duality Pairings

This module develops the Tate module `T_p(G) = Hom(ℚ_p / ℤ_p, G)` and character lattice
`X^*(G) = Hom(G, μ_{p^∞})` (with duals `Hom(G, ℚ_p / ℤ_p)` and `Hom(μ_{p^∞}, G)`) for
Barsotti-Tate groups, computes endomorphism rings and free `ℤ_[p]`-module structures for
`μ_{p^∞}^d` and `(ℚ_p / ℤ_p)^r` over connected bases, and proves perfectness and Serre-duality
compatibility of the canonical bilinear pairings.

## Main definitions

- `PaperLib.BarsottiTate.tateModule`, `PaperLib.BarsottiTate.characterLattice`,
  `PaperLib.BarsottiTate.cotypeModule`, `PaperLib.BarsottiTate.cocharacterLattice`
- `PaperLib.BarsottiTate.characterLatticeEquivTateModuleSerreDual`,
  `PaperLib.BarsottiTate.tateModuleEquivCharacterLatticeSerreDual`
- `PaperLib.BarsottiTate.endMultiplicativeEquivPadicInt`,
  `PaperLib.BarsottiTate.endConstantEtaleEquivPadicInt`
- `PaperLib.BarsottiTate.characterPairing`, `PaperLib.BarsottiTate.tatePairing`
- `PaperLib.BarsottiTate.characterLatticeEquivPiMultiplicativeBT`,
  `PaperLib.BarsottiTate.cocharacterLatticeEquivPiMultiplicativeBT`,
  `PaperLib.BarsottiTate.tateModuleEquivPiConstantEtaleBT`,
  `PaperLib.BarsottiTate.cotypeModuleEquivPiConstantEtaleBT`

## Main results

- `PaperLib.BarsottiTate.tateModuleEquivEtaleBTOfPerfectField`,
  `PaperLib.BarsottiTate.characterLatticeEquivConnectedBTOfPerfectField`
- `PaperLib.BarsottiTate.characterPairing_eq_tatePairing_serreDual`,
  `PaperLib.BarsottiTate.tatePairing_eq_characterPairing_serreDual`
- `PaperLib.BarsottiTate.characterPairing_isPerfect_multiplicativeBT`,
  `PaperLib.BarsottiTate.tatePairing_isPerfect_constantEtaleBT`

## References

- J. Tate (1967), *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, LNM 264, Springer, Ch. I-II.

All declarations are proved unconditionally under standard Lean axioms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

public section

namespace PaperLib.BarsottiTate

/-! ### Section 1: Tate Module `T_p(G)` and Character Lattice `X^*(G)` -/

section TateAndCharacterModules

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- The **Tate module** `T_p(G) = Hom(ℚ_p / ℤ_p, G)` of a Barsotti-Tate group `G` over `R`. -/
abbrev tateModule {h : ℕ} (G : BarsottiTateGroup R p h) : Type u :=
  BarsottiTateHom (constantEtaleBT R p 1) G

/-- The **character lattice** `X^*(G) = Hom(G, μ_{p^∞})` of a Barsotti-Tate group `G` over `R`. -/
abbrev characterLattice {h : ℕ} (G : BarsottiTateGroup R p h) : Type u :=
  BarsottiTateHom G (multiplicativeBT R p 1)

/-- The **cotype module** `Hom(G, ℚ_p / ℤ_p)` of a Barsotti-Tate group `G` over `R`. -/
abbrev cotypeModule {h : ℕ} (G : BarsottiTateGroup R p h) : Type u :=
  BarsottiTateHom G (constantEtaleBT R p 1)

/-- The **cocharacter lattice** `X_*(G) = Hom(μ_{p^∞}, G)` of a Barsotti-Tate group `G` over `R`. -/
abbrev cocharacterLattice {h : ℕ} (G : BarsottiTateGroup R p h) : Type u :=
  BarsottiTateHom (multiplicativeBT R p 1) G

private noncomputable def postCompLinearMap {h₁ h₂ h₃ : ℕ} (W : BarsottiTateGroup R p h₁)
    {G : BarsottiTateGroup R p h₂} {H : BarsottiTateGroup R p h₃} (f : BarsottiTateHom G H) :
    BarsottiTateHom W G →ₗ[ℤ_[p]] BarsottiTateHom W H :=
  ⟨⟨fun u ↦ u.comp f, fun u v ↦ BarsottiTateHom.add_comp u v f⟩,
    fun a u ↦ BarsottiTateHom.padicInt_smul_comp a u f⟩

private noncomputable def preCompLinearMap {h₁ h₂ h₃ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (W : BarsottiTateGroup R p h₃) (f : BarsottiTateHom G H) :
    BarsottiTateHom H W →ₗ[ℤ_[p]] BarsottiTateHom G W :=
  ⟨⟨fun u ↦ f.comp u, fun u v ↦ BarsottiTateHom.comp_add f u v⟩,
    fun a u ↦ BarsottiTateHom.comp_padicInt_smul f a u⟩

private noncomputable def postCompLinearEquiv {h₁ h₂ h₃ : ℕ} (W : BarsottiTateGroup R p h₁)
    {G : BarsottiTateGroup R p h₂} {H : BarsottiTateGroup R p h₃} (e : BarsottiTateIso G H) :
    BarsottiTateHom W G ≃ₗ[ℤ_[p]] BarsottiTateHom W H :=
  { postCompLinearMap W e.hom with
    invFun := (·.comp e.inv)
    left_inv := fun u ↦ by
      change (u.comp e.hom).comp e.inv = u
      rw [BarsottiTateHom.comp_assoc, e.hom_inv_id, BarsottiTateHom.comp_id]
    right_inv := fun u ↦ by
      change (u.comp e.inv).comp e.hom = u
      rw [BarsottiTateHom.comp_assoc, e.inv_hom_id, BarsottiTateHom.comp_id] }

private noncomputable def preCompLinearEquiv {h₁ h₂ h₃ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (W : BarsottiTateGroup R p h₃) (e : BarsottiTateIso G H) :
    BarsottiTateHom H W ≃ₗ[ℤ_[p]] BarsottiTateHom G W :=
  { preCompLinearMap W e.hom with
    invFun := e.inv.comp
    left_inv := fun u ↦ by
      change e.inv.comp (e.hom.comp u) = u
      rw [← BarsottiTateHom.comp_assoc, e.inv_hom_id, BarsottiTateHom.id_comp]
    right_inv := fun u ↦ by
      change e.hom.comp (e.inv.comp u) = u
      rw [← BarsottiTateHom.comp_assoc, e.hom_inv_id, BarsottiTateHom.id_comp] }

private noncomputable def btProdFst {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) : BarsottiTateHom (G.prod H) G :=
  ⟨fun n ↦ prodFst (G.level n) (H.level n), fun n ↦ (prodMap_fst (G.incl n) (H.incl n)).symm⟩

private noncomputable def btProdSnd {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) : BarsottiTateHom (G.prod H) H :=
  ⟨fun n ↦ prodSnd (G.level n) (H.level n), fun n ↦ (prodMap_snd (G.incl n) (H.incl n)).symm⟩

private noncomputable def btProdLift {h₁ h₂ h₃ : ℕ} {W : BarsottiTateGroup R p h₃}
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (f : BarsottiTateHom W G) (g : BarsottiTateHom W H) : BarsottiTateHom W (G.prod H) :=
  ⟨fun n ↦ prodLift (f.app n) (g.app n), fun n ↦ prod_hom_ext
    (by change (prodLift _ _ ≫ prodMap _ _) ≫ prodFst _ _ = (W.incl n ≫ prodLift _ _) ≫ prodFst _ _
        rw [Category.assoc, prodMap_fst, ← Category.assoc, prodLift_fst, Category.assoc,
          prodLift_fst, f.comm_incl])
    (by change (prodLift _ _ ≫ prodMap _ _) ≫ prodSnd _ _ = (W.incl n ≫ prodLift _ _) ≫ prodSnd _ _
        rw [Category.assoc, prodMap_snd, ← Category.assoc, prodLift_snd, Category.assoc,
          prodLift_snd, g.comm_incl])⟩

private noncomputable def btProdInl {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) : BarsottiTateHom G (G.prod H) :=
  btProdLift (BarsottiTateHom.id G) 0

private noncomputable def btProdInr {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) : BarsottiTateHom H (G.prod H) :=
  btProdLift 0 (BarsottiTateHom.id H)

private lemma btProdInl_comp_fst {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    (btProdInl G H).comp (btProdFst G H) = BarsottiTateHom.id G :=
  BarsottiTateHom.ext fun _ ↦ prodLift_fst (𝟙 _) (zeroHom _ _)

private lemma btProdInl_comp_snd {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    (btProdInl G H).comp (btProdSnd G H) = 0 :=
  BarsottiTateHom.ext fun _ ↦ prodLift_snd (𝟙 _) (zeroHom _ _)

private lemma btProdInr_comp_fst {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    (btProdInr G H).comp (btProdFst G H) = 0 :=
  BarsottiTateHom.ext fun _ ↦ prodLift_fst (zeroHom _ _) (𝟙 _)

private lemma btProdInr_comp_snd {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    (btProdInr G H).comp (btProdSnd G H) = BarsottiTateHom.id H :=
  BarsottiTateHom.ext fun _ ↦ prodLift_snd (zeroHom _ _) (𝟙 _)

private lemma btProdInl_comp_fst_add_btProdInr_comp_snd {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    (btProdFst G H).comp (btProdInl G H) + (btProdSnd G H).comp (btProdInr G H) =
      BarsottiTateHom.id (G.prod H) := by
  apply BarsottiTateHom.ext; intro n; apply prod_hom_ext <;>
  · apply toCommGrp_map_injective
    change (toCommGrp R).map (addHom (prodFst _ _ ≫ prodLift (𝟙 _) (zeroHom _ _))
      (prodSnd _ _ ≫ prodLift (zeroHom _ _) (𝟙 _)) ≫ _) = (toCommGrp R).map (𝟙 _ ≫ _)
    rw [Functor.map_comp, toCommGrp_map_addHom, Preadditive.add_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    simp [Category.assoc, prodLift_fst, prodLift_snd, comp_zeroHom, toCommGrp_map_zeroHom]

private noncomputable def homProdRightEquiv {h₁ h₂ h₃ : ℕ}
    (W : BarsottiTateGroup R p h₃) (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    BarsottiTateHom W (G.prod H) ≃ₗ[ℤ_[p]] BarsottiTateHom W G × BarsottiTateHom W H :=
  { LinearMap.prod (postCompLinearMap W (btProdFst G H)) (postCompLinearMap W (btProdSnd G H)) with
    invFun := fun p ↦ p.1.comp (btProdInl G H) + p.2.comp (btProdInr G H)
    left_inv := fun u ↦ by
      change (u.comp (btProdFst G H)).comp (btProdInl G H) +
          (u.comp (btProdSnd G H)).comp (btProdInr G H) = u
      rw [BarsottiTateHom.comp_assoc, BarsottiTateHom.comp_assoc, ← BarsottiTateHom.comp_add,
        btProdInl_comp_fst_add_btProdInr_comp_snd, BarsottiTateHom.comp_id]
    right_inv := fun ⟨f, g⟩ ↦ Prod.ext
      (by change (f.comp (btProdInl G H) + g.comp (btProdInr G H)).comp (btProdFst G H) = f
          rw [BarsottiTateHom.add_comp, BarsottiTateHom.comp_assoc, BarsottiTateHom.comp_assoc,
            btProdInl_comp_fst, btProdInr_comp_fst, BarsottiTateHom.comp_id,
            BarsottiTateHom.comp_zero, add_zero])
      (by change (f.comp (btProdInl G H) + g.comp (btProdInr G H)).comp (btProdSnd G H) = g
          rw [BarsottiTateHom.add_comp, BarsottiTateHom.comp_assoc, BarsottiTateHom.comp_assoc,
            btProdInl_comp_snd, btProdInr_comp_snd, BarsottiTateHom.comp_id,
            BarsottiTateHom.comp_zero, zero_add]) }

private noncomputable def homProdLeftEquiv {h₁ h₂ h₃ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) (W : BarsottiTateGroup R p h₃) :
    BarsottiTateHom (G.prod H) W ≃ₗ[ℤ_[p]] BarsottiTateHom G W × BarsottiTateHom H W :=
  { LinearMap.prod (preCompLinearMap W (btProdInl G H)) (preCompLinearMap W (btProdInr G H)) with
    invFun := fun p ↦ (btProdFst G H).comp p.1 + (btProdSnd G H).comp p.2
    left_inv := fun u ↦ by
      change (btProdFst G H).comp ((btProdInl G H).comp u) +
          (btProdSnd G H).comp ((btProdInr G H).comp u) = u
      rw [← BarsottiTateHom.comp_assoc, ← BarsottiTateHom.comp_assoc, ← BarsottiTateHom.add_comp,
        btProdInl_comp_fst_add_btProdInr_comp_snd, BarsottiTateHom.id_comp]
    right_inv := fun ⟨f, g⟩ ↦ Prod.ext
      (by change (btProdInl G H).comp ((btProdFst G H).comp f + (btProdSnd G H).comp g) = f
          rw [BarsottiTateHom.comp_add, ← BarsottiTateHom.comp_assoc, ← BarsottiTateHom.comp_assoc,
            btProdInl_comp_fst, btProdInl_comp_snd, BarsottiTateHom.id_comp,
            BarsottiTateHom.zero_comp, add_zero])
      (by change (btProdInr G H).comp ((btProdFst G H).comp f + (btProdSnd G H).comp g) = g
          rw [BarsottiTateHom.comp_add, ← BarsottiTateHom.comp_assoc, ← BarsottiTateHom.comp_assoc,
            btProdInr_comp_fst, btProdInr_comp_snd, BarsottiTateHom.id_comp,
            BarsottiTateHom.zero_comp, zero_add]) }

/-- Covariant `ℤ_[p]`-linear map `T_p(f) : T_p(G) → T_p(H)` induced by `f : G ⟶ H`. -/
noncomputable def tateModuleMap {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) :
    tateModule G →ₗ[ℤ_[p]] tateModule H :=
  postCompLinearMap (constantEtaleBT R p 1) f

/-- `ℤ_[p]`-linear equivalence `T_p(G) ≃ T_p(H)` induced by an isomorphism `G ≅ H`. -/
noncomputable def tateModuleIso {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H) :
    tateModule G ≃ₗ[ℤ_[p]] tateModule H :=
  postCompLinearEquiv (constantEtaleBT R p 1) e

/-- Canonical product equivalence `T_p(G × H) ≃ T_p(G) × T_p(H)`. -/
noncomputable def tateModuleProdEquiv {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    tateModule (G.prod H) ≃ₗ[ℤ_[p]] tateModule G × tateModule H :=
  homProdRightEquiv (constantEtaleBT R p 1) G H

/-- Contravariant `ℤ_[p]`-linear map `X^*(f) : X^*(H) → X^*(G)` induced by `f : G ⟶ H`. -/
noncomputable def characterLatticeMap {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) :
    characterLattice H →ₗ[ℤ_[p]] characterLattice G :=
  preCompLinearMap (multiplicativeBT R p 1) f

/-- `ℤ_[p]`-linear equivalence `X^*(H) ≃ X^*(G)` induced by an isomorphism `G ≅ H`. -/
noncomputable def characterLatticeIso {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H) :
    characterLattice H ≃ₗ[ℤ_[p]] characterLattice G :=
  preCompLinearEquiv (multiplicativeBT R p 1) e

/-- Canonical product equivalence `X^*(G × H) ≃ X^*(G) × X^*(H)`. -/
noncomputable def characterLatticeProdEquiv {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    characterLattice (G.prod H) ≃ₗ[ℤ_[p]] characterLattice G × characterLattice H :=
  homProdLeftEquiv G H (multiplicativeBT R p 1)

/-- Contravariant `ℤ_[p]`-linear map `Hom(H, ℚ_p/ℤ_p) → Hom(G, ℚ_p/ℤ_p)` induced by `f : G ⟶ H`. -/
noncomputable def cotypeModuleMap {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) :
    cotypeModule H →ₗ[ℤ_[p]] cotypeModule G :=
  preCompLinearMap (constantEtaleBT R p 1) f

/-- `ℤ_[p]`-linear equivalence `Hom(H, ℚ_p / ℤ_p) ≃ Hom(G, ℚ_p / ℤ_p)` induced by `G ≅ H`. -/
noncomputable def cotypeModuleIso {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H) :
    cotypeModule H ≃ₗ[ℤ_[p]] cotypeModule G :=
  preCompLinearEquiv (constantEtaleBT R p 1) e

/-- Covariant `ℤ_[p]`-linear map `X_*(G) → X_*(H)` induced by `f : G ⟶ H`. -/
noncomputable def cocharacterLatticeMap {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) :
    cocharacterLattice G →ₗ[ℤ_[p]] cocharacterLattice H :=
  postCompLinearMap (multiplicativeBT R p 1) f

/-- `ℤ_[p]`-linear equivalence `X_*(G) ≃ X_*(H)` induced by an isomorphism `G ≅ H`. -/
noncomputable def cocharacterLatticeIso {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H) :
    cocharacterLattice G ≃ₗ[ℤ_[p]] cocharacterLattice H :=
  postCompLinearEquiv (multiplicativeBT R p 1) e

@[simp] theorem tateModuleMap_apply {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) (u : tateModule G) :
    tateModuleMap f u = u.comp f := by
  rfl

@[simp] theorem characterLatticeMap_apply {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) (χ : characterLattice H) :
    characterLatticeMap f χ = f.comp χ := by
  rfl

@[simp] theorem cotypeModuleMap_apply {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) (φ : cotypeModule H) :
    cotypeModuleMap f φ = f.comp φ := by
  rfl

@[simp] theorem cocharacterLatticeMap_apply {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) (c : cocharacterLattice G) :
    cocharacterLatticeMap f c = c.comp f := by
  rfl

private noncomputable def serreDualHomEquiv {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    BarsottiTateHom G H ≃ₗ[ℤ_[p]] BarsottiTateHom (serreDual H) (serreDual G) :=
  LinearEquiv.ofBijective ⟨⟨serreDualMap, serreDualMap_add⟩, serreDualMap_padicInt_smul⟩
    ⟨fun _ _ hfg ↦ BarsottiTateHom.ext fun n ↦ cartierDualMap_injective (congrArg (·.app n) hfg),
    fun u ↦ by
      let fapp : ∀ n, G.level n ⟶ H.level n := fun n ↦
        ((cartierDuality R).fullyFaithfulFunctor.preimage (u.app n)).unop
      have hfapp : ∀ n, cartierDualMap (fapp n) = u.app n := fun n ↦
        (cartierDuality R).fullyFaithfulFunctor.map_preimage (u.app n)
      refine ⟨⟨fapp, fun n ↦ ?_⟩, BarsottiTateHom.ext fun n ↦ hfapp n⟩
      apply cartierDualMap_injective
      rw [cartierDualMap_comp, cartierDualMap_comp, hfapp n, hfapp (n + 1)]
      let u' : ∀ k, cartierDualObj (H.level k) ⟶ cartierDualObj (G.level k) := fun k ↦ u.app k
      have hcomm : u' (1 +
        n) ≫ cartierDualMap (G.incl n ≫ eqToHom (congrArg G.level (Nat.add_comm n 1))) =
          cartierDualMap (H.incl n ≫ eqToHom (congrArg H.level (Nat.add_comm n 1))) ≫ u' n := by
        have h0 := u.comm_proj 1 n
        change u' (1 + n) ≫ cartierDualMap (inclAdd G.incl n 1 ≫ eqToHom _) =
          cartierDualMap (inclAdd H.incl n 1 ≫ eqToHom _) ≫ u' n at h0
        simpa only [inclAdd_one] using h0
      rw [cartierDualMap_comp, cartierDualMap_comp, cartierDualMap_eqToHom,
        cartierDualMap_eqToHom] at hcomm
      have heq : ∀ {a b : ℕ} (hab : a = b),
          u' a ≫ eqToHom (congrArg (fun k ↦ cartierDualObj (G.level k)) hab) =
            eqToHom (congrArg (fun k ↦ cartierDualObj (H.level k)) hab) ≫ u' b := by
        rintro a _ rfl; simp
      rw [← Category.assoc, heq (Nat.add_comm 1 n), Category.assoc, Category.assoc] at hcomm
      exact ((cancel_epi (eqToHom (congrArg (fun k ↦ cartierDualObj (H.level k))
        (Nat.add_comm 1 n)))).mp hcomm).symm⟩

/-- Canonical Serre-duality `ℤ_[p]`-linear equivalence `X^*(G) ≃ₗ[ℤ_[p]] T_p(G^D)`. -/
noncomputable def characterLatticeEquivTateModuleSerreDual {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    characterLattice G ≃ₗ[ℤ_[p]] tateModule (serreDual G) :=
  (serreDualHomEquiv G (multiplicativeBT R p 1)).trans
    (preCompLinearEquiv (serreDual G) (multiplicativeSerreDualIso R p 1)).symm

/-- Canonical Serre-duality `ℤ_[p]`-linear equivalence `T_p(G) ≃ₗ[ℤ_[p]] X^*(G^D)`. -/
noncomputable def tateModuleEquivCharacterLatticeSerreDual {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    tateModule G ≃ₗ[ℤ_[p]] characterLattice (serreDual G) :=
  (serreDualHomEquiv (constantEtaleBT R p 1) G).trans
    (postCompLinearEquiv (serreDual G) (constantEtaleSerreDualIso R p 1))

/-- Canonical Serre-duality `ℤ_[p]`-linear equivalence
`Hom(G, ℚ_p / ℤ_p) ≃ₗ[ℤ_[p]] X_*(G^D)`. -/
noncomputable def cotypeModuleEquivCocharacterLatticeSerreDual {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    cotypeModule G ≃ₗ[ℤ_[p]] cocharacterLattice (serreDual G) :=
  (serreDualHomEquiv G (constantEtaleBT R p 1)).trans
    (preCompLinearEquiv (serreDual G) (constantEtaleSerreDualIso R p 1)).symm

/-- Canonical Serre-duality `ℤ_[p]`-linear equivalence
`X_*(G) ≃ₗ[ℤ_[p]] Hom(G^D, ℚ_p / ℤ_p)`. -/
noncomputable def cocharacterLatticeEquivCotypeModuleSerreDual {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    cocharacterLattice G ≃ₗ[ℤ_[p]] cotypeModule (serreDual G) :=
  (serreDualHomEquiv (multiplicativeBT R p 1) G).trans
    (postCompLinearEquiv (serreDual G) (multiplicativeSerreDualIso R p 1))

/-- Naturality of `characterLatticeEquivTateModuleSerreDual` with respect to morphisms `f : G ⟶ H`.
-/
theorem characterLatticeEquivTateModuleSerreDual_naturality {h₁ h₂ : ℕ}
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (f : BarsottiTateHom G H) (χ : characterLattice H) :
    characterLatticeEquivTateModuleSerreDual G (characterLatticeMap f χ) =
      tateModuleMap (serreDualMap f) (characterLatticeEquivTateModuleSerreDual H χ) := by
  change (multiplicativeSerreDualIso R p 1).inv.comp (serreDualMap (f.comp χ)) =
    ((multiplicativeSerreDualIso R p 1).inv.comp (serreDualMap χ)).comp (serreDualMap f)
  rw [serreDualMap_comp, BarsottiTateHom.comp_assoc]

/-- Naturality of `tateModuleEquivCharacterLatticeSerreDual` with respect to morphisms `f : G ⟶ H`.
-/
theorem tateModuleEquivCharacterLatticeSerreDual_naturality {h₁ h₂ : ℕ}
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (f : BarsottiTateHom G H) (u : tateModule G) :
    tateModuleEquivCharacterLatticeSerreDual H (tateModuleMap f u) =
      characterLatticeMap (serreDualMap f) (tateModuleEquivCharacterLatticeSerreDual G u) := by
  change (serreDualMap (u.comp f)).comp (constantEtaleSerreDualIso R p 1).hom =
    (serreDualMap f).comp ((serreDualMap u).comp (constantEtaleSerreDualIso R p 1).hom)
  rw [serreDualMap_comp, BarsottiTateHom.comp_assoc]

/-- Over any field `k`, a connected Barsotti-Tate group `G` has trivial Tate module. -/
theorem subsingleton_tateModule_of_isConnected_field {k : Type u} [Field k] {h : ℕ}
    {G : BarsottiTateGroup k p h} (hG : G.IsConnected) : Subsingleton (tateModule G) := by
  rw [BarsottiTateGroup.isConnected_def] at hG
  refine ⟨fun f g ↦ ?_⟩
  have hf : f = 0 := BarsottiTateHom.ext fun n ↦ by
    have := hG n
    exact hom_eq_zero_of_etale_to_connected (etale_constantEtaleBT_level k p 1 n) (f.app n)
  have hg : g = 0 := BarsottiTateHom.ext fun n ↦ by
    have := hG n
    exact hom_eq_zero_of_etale_to_connected (etale_constantEtaleBT_level k p 1 n) (g.app n)
  rw [hf, hg]

/-- Over a field `k` of characteristic `p`, an étale Barsotti-Tate group `G` has trivial
character lattice. -/
theorem subsingleton_characterLattice_of_isEtale_field {k : Type u} [Field k] [CharP k p]
    {h : ℕ} {G : BarsottiTateGroup k p h} (hG : G.IsEtale) :
    Subsingleton (characterLattice G) := by
  have hmult : (serreDual G).IsMultiplicative :=
    (BarsottiTateGroup.isMultiplicative_serreDual_iff G).mpr hG
  have hconn : (serreDual G).IsConnected := by
    have : CharP (IsLocalRing.ResidueField k) p :=
      charP_of_injective_ringHom (IsLocalRing.residue k).injective p
    exact hmult.isConnected
  exact (characterLatticeEquivTateModuleSerreDual G).toEquiv.subsingleton_congr.mpr
    (subsingleton_tateModule_of_isConnected_field hconn)

/-- Over any perfect field `k`, projection onto the étale quotient induces a canonical
`ℤ_[p]`-linear equivalence `T_p(G) ≃ₗ[ℤ_[p]] T_p(G^{et})`. -/
noncomputable def tateModuleEquivEtaleBTOfPerfectField {k : Type u} [Field k] [PerfectField k]
    {h : ℕ} (G : BarsottiTateGroup k p h) :
    tateModule G ≃ₗ[ℤ_[p]] tateModule (etaleBT G) :=
  let hsub := subsingleton_tateModule_of_isConnected_field (isConnected_connectedBT G)
  (tateModuleIso (connectedEtaleBTSplitIso G).symm).trans
    ((tateModuleProdEquiv (connectedBT G) (etaleBT G)).trans
      { toFun := Prod.snd, invFun := fun y ↦ (0, y), map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl, left_inv := fun q ↦ Prod.ext (hsub.elim 0 q.1) rfl
        right_inv := fun _ ↦ rfl })

/-- Over any perfect field `k` of characteristic `p`, restriction along the connected component
inclusion induces a canonical `ℤ_[p]`-linear equivalence `X^*(G) ≃ₗ[ℤ_[p]] X^*(G^0)`. -/
noncomputable def characterLatticeEquivConnectedBTOfPerfectField {k : Type u} [Field k]
    [PerfectField k] [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) :
    characterLattice G ≃ₗ[ℤ_[p]] characterLattice (connectedBT G) :=
  let hsub := subsingleton_characterLattice_of_isEtale_field (isEtale_etaleBT G)
  (characterLatticeIso (connectedEtaleBTSplitIso G)).trans
    ((characterLatticeProdEquiv (connectedBT G) (etaleBT G)).trans
      { toFun := Prod.fst, invFun := fun x ↦ (x, 0), map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl, left_inv := fun q ↦ Prod.ext rfl (hsub.elim 0 q.2)
        right_inv := fun _ ↦ rfl })

end TateAndCharacterModules

/-! ### Section 2: Endomorphism Rings, Free Ranks, and Lattice Duality Pairing -/

section EndomorphismRingsAndPairings

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]

local instance instNeZeroPowPrimeTMD (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

private abbrev pPowGrp (r n : ℕ) : Type u :=
  ULift.{u} (Multiplicative (Fin r → ZMod (p ^ n)))

private noncomputable abbrev pPowFG (r n : ℕ) : FGCommGrpCat.{u} :=
  have : Group.FG (pPowGrp.{u} (p := p) r n) := Monoid.fg_of_finite
  FGCommGrpCat.of (pPowGrp.{u} (p := p) r n)

private lemma multiplicativeBT_level_eq_pPowFG (d n : ℕ) :
    (multiplicativeBT R p d).level n =
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R (pPowFG.{u} (p := p) d n) :=
  multiplicativeBT_level_eq R p d n

private noncomputable def diagLevelHom {G H : FGCommGrpCat.{u}} [Finite G] [Finite H] (f : G ⟶ H) :
    DiagonalizableGroup.finiteLocallyFreeGroupScheme R H ⟶
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R G :=
  (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).preimage
    (eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H) ≫
      DiagonalizableGroup.groupSchemeMap R f ≫
      eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm)

private lemma mulBy_eq_nsmulHom_id (G : FiniteGroupScheme R) (k : ℕ) :
    mulBy G k = nsmulHom k (𝟙 G) :=
  toCommGrp_map_injective (by simp)

private lemma forgetToGrp_map_diagLevelHom {G H : FGCommGrpCat.{u}} [Finite G] [Finite H]
    (f : G ⟶ H) :
    (forgetToGrp R).map (diagLevelHom (R := R) f) =
      eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H) ≫
        DiagonalizableGroup.groupSchemeMap R f ≫
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm :=
  (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_preimage _

private lemma diagLevelHom_id (G : FGCommGrpCat.{u}) [Finite G] :
    diagLevelHom (R := R) (𝟙 G) = 𝟙 (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G) := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  rw [forgetToGrp_map_diagLevelHom, CategoryTheory.Functor.map_id,
    DiagonalizableGroup.groupSchemeMap_id]; simp

private lemma diagLevelHom_comp {G H K : FGCommGrpCat.{u}} [Finite G] [Finite H] [Finite K]
    (f : G ⟶ H) (g : H ⟶ K) :
    diagLevelHom (R := R) (f ≫ g) = diagLevelHom (R := R) g ≫ diagLevelHom (R := R) f := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  rw [CategoryTheory.Functor.map_comp, forgetToGrp_map_diagLevelHom, forgetToGrp_map_diagLevelHom,
    forgetToGrp_map_diagLevelHom, DiagonalizableGroup.groupSchemeMap_comp]; simp [Category.assoc]

private lemma diagLevelHom_injective [Nontrivial R] {G H : FGCommGrpCat.{u}} [Finite G]
    [Finite H] : Function.Injective (diagLevelHom (R := R) (G := G) (H := H)) := by
  intro f₁ f₂ h
  have h1 := congrArg (forgetToGrp R).map h
  rw [forgetToGrp_map_diagLevelHom, forgetToGrp_map_diagLevelHom] at h1
  exact DiagonalizableGroup.groupSchemeMap_injective R (by
    simpa [Category.assoc] using congrArg (fun m ↦
      eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H).symm ≫ m ≫
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G)) h1)

private lemma diagLevelHom_surjective [ConnectedSpace (PrimeSpectrum R)] {G H : FGCommGrpCat.{u}}
    [Finite G] [Finite H] :
    Function.Surjective (diagLevelHom (R := R) (G := G) (H := H)) := by
  intro φ
  let ψ : (DiagonalizableGroup.schemeFunctor R).obj (op H) ⟶
      (DiagonalizableGroup.schemeFunctor R).obj (op G) :=
    eqToHom (DiagonalizableGroup.schemeFunctor_obj R (op H)) ≫
      eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H).symm ≫
      (forgetToGrp R).map φ ≫
      eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G) ≫
      eqToHom (DiagonalizableGroup.schemeFunctor_obj R (op G)).symm
  let f : G ⟶ H := ((DiagonalizableGroup.fullyFaithfulSchemeFunctor R).preimage ψ).unop
  refine ⟨f, (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective ?_⟩
  rw [forgetToGrp_map_diagLevelHom]
  have hmap := (DiagonalizableGroup.fullyFaithfulSchemeFunctor R).map_preimage ψ
  rw [DiagonalizableGroup.schemeFunctor_map] at hmap
  have hgs : DiagonalizableGroup.groupSchemeMap R f =
      eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H).symm ≫
        (forgetToGrp R).map φ ≫
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G) := by
    simpa [f, ψ, Category.assoc] using congrArg (fun m ↦
      eqToHom (DiagonalizableGroup.schemeFunctor_obj R (op H)).symm ≫ m ≫
        eqToHom (DiagonalizableGroup.schemeFunctor_obj R (op G))) hmap
  rw [hgs]; simp [Category.assoc]

open scoped CategoryTheory.Obj CategoryTheory.MonObj in
private lemma hopfSpec_map_diag_eq {G H : FGCommGrpCat.{u}} (f : G ⟶ H) :
    ((hopfSpec (CommRingCat.of R)).map (DiagonalizableGroup.coordinateMap R f).hom.op).hom.hom =
      AlgebraicGeometry.Spec.mapMulEquiv
        (WithConv.toConv (MonoidAlgebra.mapDomainBialgHom R f.hom.hom).toAlgHom) := by
  have hmap : (DiagonalizableGroup.coordinateMap R f).hom.hom.toAlgHom =
      (MonoidAlgebra.mapDomainBialgHom R f.hom.hom).toAlgHom :=
    congrArg BialgHom.toAlgHom (DiagonalizableGroup.toBialgHom_coordinateMap R f)
  apply Over.OverMorphism.ext
  rw [CommHopfAlgCat.mapMulEquiv_left, ← hmap]
  exact TauCeti.algSpec_map_left_ofAlgHom R
    (DiagonalizableGroup.coordinateMap R f).hom.hom.toAlgHom

open scoped CategoryTheory.Obj CategoryTheory.MonObj in
private lemma diagLevelHom_mul_eq_addHom {G H : FGCommGrpCat.{u}} [Finite G] [Finite H]
    (f g : G ⟶ H) :
    diagLevelHom (R := R) (FGCommGrpCat.ofHom (f.hom.hom * g.hom.hom) : G ⟶ H) =
      addHom (diagLevelHom (R := R) f) (diagLevelHom (R := R) g) := by
  let eqG1 := DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G
  let eqG2 := DiagonalizableGroup.groupScheme_def R G
  let eqH1 := DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H
  let eqH2 := DiagonalizableGroup.groupScheme_def R H
  apply toCommGrp_map_injective; ext : 1
  rw [toCommGrp_map_addHom, CommGrp.add_hom_hom_hom, toCommGrp_map_hom_hom_hom,
    toCommGrp_map_hom_hom_hom, toCommGrp_map_hom_hom_hom, forgetToGrp_map_diagLevelHom,
    forgetToGrp_map_diagLevelHom, forgetToGrp_map_diagLevelHom,
    DiagonalizableGroup.groupSchemeMap_def, DiagonalizableGroup.groupSchemeMap_def,
    DiagonalizableGroup.groupSchemeMap_def]
  let αG := (eqToHom eqG1 ≫ eqToHom eqG2).hom.hom
  let αH := (eqToHom eqH1 ≫ eqToHom eqH2).hom.hom
  have hmonoG : Mono αG := Functor.map_mono (Grp.forget _) (eqToHom eqG1 ≫ eqToHom eqG2)
  have hmonG : CategoryTheory.IsMonHom αG := (eqToHom eqG1 ≫ eqToHom eqG2).hom.isMonHom_hom
  let mOf : (G ⟶ H) → _ := fun u ↦ (eqToHom eqH1 ≫ (eqToHom eqH2 ≫
    (hopfSpec (CommRingCat.of R)).map (DiagonalizableGroup.coordinateMap R u).hom.op ≫
    eqToHom eqG2.symm) ≫ eqToHom eqG1.symm).hom.hom
  have hconj : ∀ u : G ⟶ H, mOf u ≫ αG =
      αH ≫ ((hopfSpec (CommRingCat.of R)).map
        (DiagonalizableGroup.coordinateMap R u).hom.op).hom.hom := fun u ↦ by
    have heq : (eqToHom eqH1 ≫ (eqToHom eqH2 ≫
        (hopfSpec (CommRingCat.of R)).map (DiagonalizableGroup.coordinateMap R u).hom.op ≫
        eqToHom eqG2.symm) ≫ eqToHom eqG1.symm) ≫ (eqToHom eqG1 ≫ eqToHom eqG2) =
        (eqToHom eqH1 ≫ eqToHom eqH2) ≫
          (hopfSpec (CommRingCat.of R)).map (DiagonalizableGroup.coordinateMap R u).hom.op := by
      simp [Category.assoc]
    exact congrArg (fun m ↦ m.hom.hom) heq
  apply (cancel_mono αG).mp
  change mOf (FGCommGrpCat.ofHom (f.hom.hom * g.hom.hom)) ≫ αG = (mOf f * mOf g) ≫ αG
  rw [hconj, MonObj.mul_comp, hconj, hconj, ← MonObj.comp_mul]; congr 1
  rw [hopfSpec_map_diag_eq, hopfSpec_map_diag_eq, hopfSpec_map_diag_eq]
  change AlgebraicGeometry.Spec.mapMulEquiv
      (WithConv.toConv (MonoidAlgebra.mapDomainBialgHom R (f.hom.hom * g.hom.hom)).toAlgHom) =
    AlgebraicGeometry.Spec.mapMulEquiv
      (WithConv.toConv (MonoidAlgebra.mapDomainBialgHom R f.hom.hom).toAlgHom) *
    AlgebraicGeometry.Spec.mapMulEquiv
      (WithConv.toConv (MonoidAlgebra.mapDomainBialgHom R g.hom.hom).toAlgHom)
  rw [← map_mul]; congr 1; apply WithConv.ofConv_injective
  exact congrArg BialgHom.toAlgHom (MonoidAlgebra.mapDomainBialgHom_mul (R :=
    R) f.hom.hom g.hom.hom)

private lemma diagLevelHom_one_eq_zeroHom {G H : FGCommGrpCat.{u}} [Finite G] [Finite H] :
    diagLevelHom (R := R) (FGCommGrpCat.ofHom (1 : G →* H) : G ⟶ H) =
      zeroHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme R H)
        (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G) := by
  have hadd := diagLevelHom_mul_eq_addHom (R := R)
    (FGCommGrpCat.ofHom (1 : G →* H) : G ⟶ H) (FGCommGrpCat.ofHom (1 : G →* H) : G ⟶ H)
  rw [show (FGCommGrpCat.ofHom ((1 : G →* H) * (1 : G →* H)) : G ⟶ H) =
    FGCommGrpCat.ofHom (1 : G →* H) by rw [one_mul]] at hadd
  apply toCommGrp_map_injective; rw [toCommGrp_map_zeroHom]
  have h2 := congrArg (toCommGrp R).map hadd; rw [toCommGrp_map_addHom] at h2
  simpa using (congrArg (fun x ↦ x - (toCommGrp R).map
    (diagLevelHom (R := R) (FGCommGrpCat.ofHom (1 : G →* H) : G ⟶ H))) h2).symm

private lemma diagLevelHom_powMonoidHom (G : FGCommGrpCat.{u}) [Finite G] (k : ℕ) :
    diagLevelHom (R := R) (FGCommGrpCat.ofHom (powMonoidHom k) : G ⟶ G) =
      mulBy (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G) k := by
  induction k with
  | zero =>
    rw [show (FGCommGrpCat.ofHom (powMonoidHom 0) : G ⟶ G) = FGCommGrpCat.ofHom (1 : G →* G) by
        apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro g; exact pow_zero g,
      diagLevelHom_one_eq_zeroHom, mulBy_eq_nsmulHom_id]
    apply toCommGrp_map_injective; simp
  | succ k ih =>
    rw [show (FGCommGrpCat.ofHom (powMonoidHom (k + 1)) : G ⟶ G) =
        FGCommGrpCat.ofHom ((FGCommGrpCat.ofHom (powMonoidHom k) : G ⟶ G).hom.hom *
          (𝟙 G : G ⟶ G).hom.hom) by
        apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro g; exact pow_succ g k,
      diagLevelHom_mul_eq_addHom, ih, diagLevelHom_id, mulBy_eq_nsmulHom_id, mulBy_eq_nsmulHom_id]
    apply toCommGrp_map_injective; simp [succ_nsmul]

private lemma multiplicativeBT_end_app_eq_nsmul [ConnectedSpace (PrimeSpectrum R)]
    (f : BarsottiTateHom (multiplicativeBT R p 1) (multiplicativeBT R p 1)) (n : ℕ) :
    ∃ c : ZMod (p ^ n), f.app n = nsmulHom c.val (𝟙 ((multiplicativeBT R p 1).level n)) := by
  have hlevel := multiplicativeBT_level_eq_pPowFG (R := R) (p := p) 1 n
  let φ := eqToHom hlevel.symm ≫ f.app n ≫ eqToHom hlevel
  obtain ⟨g, hg⟩ := diagLevelHom_surjective (R := R) φ
  let x1 : pPowGrp.{u} (p := p) 1 n := ULift.up (Multiplicative.ofAdd (fun _ ↦ (1 : ZMod (p ^ n))))
  let c : ZMod (p ^ n) := Multiplicative.toAdd (g.hom.hom x1).down 0
  have hgeq : g = (FGCommGrpCat.ofHom (powMonoidHom c.val) :
      pPowFG.{u} (p := p) 1 n ⟶ pPowFG.{u} (p := p) 1 n) := by
    apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro x
    change g.hom.hom x = x ^ c.val
    have hpow1 : ∀ y : pPowGrp.{u} (p := p) 1 n, y = x1 ^ (Multiplicative.toAdd y.down 0).val :=
      fun y ↦ by
        apply ULift.ext; apply Multiplicative.toAdd.injective; ext i; fin_cases i
        change Multiplicative.toAdd y.down 0 = (Multiplicative.toAdd y.down 0).val • (1 : ZMod _)
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [hpow1 x, map_pow]
    rw [hpow1 (g.hom.hom x1), ← pow_mul, mul_comm, pow_mul, ← hpow1 x]
  refine ⟨c, ?_⟩
  have hφ : φ = mulBy _ c.val := by
    rw [← hg, hgeq]; exact diagLevelHom_powMonoidHom (R := R) (pPowFG.{u} (p := p) 1 n) c.val
  rw [show f.app n = eqToHom hlevel ≫ φ ≫ eqToHom hlevel.symm by simp [φ, Category.assoc], hφ,
    mulBy_eq_nsmulHom_id, nsmulHom_comp, comp_nsmulHom, Category.id_comp, eqToHom_trans,
    eqToHom_refl]

private lemma nsmulHom_id_multiplicativeBT_eq_iff [Nontrivial R] (n : ℕ) (a b : ZMod (p ^ n)) :
    nsmulHom a.val (𝟙 ((multiplicativeBT R p 1).level n)) =
      nsmulHom b.val (𝟙 ((multiplicativeBT R p 1).level n)) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hlevel := multiplicativeBT_level_eq_pPowFG (R := R) (p := p) 1 n
  have h1 : mulBy (DiagonalizableGroup.finiteLocallyFreeGroupScheme R (pPowFG.{u} (p := p) 1 n))
      a.val = mulBy _ b.val := by
    rw [mulBy_eq_nsmulHom_id, mulBy_eq_nsmulHom_id]
    simpa [nsmulHom_comp, comp_nsmulHom] using
      congrArg (fun m ↦ eqToHom hlevel.symm ≫ m ≫ eqToHom hlevel) h
  rw [← diagLevelHom_powMonoidHom, ← diagLevelHom_powMonoidHom] at h1
  have h2 := diagLevelHom_injective (R := R) h1
  let x1 : pPowGrp.{u} (p := p) 1 n := ULift.up (Multiplicative.ofAdd (fun _ ↦ (1 : ZMod (p ^ n))))
  have h4 := congrArg (fun m : pPowFG.{u} (p := p) 1 n ⟶ pPowFG.{u} (p := p) 1 n ↦
    Multiplicative.toAdd (m.hom.hom x1).down 0) h2
  change a.val • (1 : ZMod (p ^ n)) = b.val • (1 : ZMod (p ^ n)) at h4
  simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h4

private lemma scalarEnd_multiplicativeBT_bijective [ConnectedSpace (PrimeSpectrum R)] :
    Function.Bijective (fun a : ℤ_[p] ↦ a • BarsottiTateHom.id (multiplicativeBT R p 1)) := by
  have hnt : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ?_⟩
  · rw [← PadicInt.ext_of_toZModPow]; intro n
    have hn := congrArg (fun f ↦ f.app n) hab
    rw [BarsottiTateHom.padicInt_smul_app, BarsottiTateHom.padicInt_smul_app,
      BarsottiTateHom.id_app] at hn
    exact (nsmulHom_id_multiplicativeBT_eq_iff (R := R) (p := p) n _ _).mp hn
  · choose c hc using multiplicativeBT_end_app_eq_nsmul (R := R) (p := p) f
    have hcompat : ∀ n, (p : ℤ) ^ n ∣ ((c (n + 1)).val : ℤ) - ((c n).val : ℤ) := fun n ↦ by
      have hcomm := f.comm_incl n
      rw [hc n, hc (n + 1), nsmulHom_comp, comp_nsmulHom, Category.id_comp, Category.comp_id]
        at hcomm
      have hmono : Mono ((multiplicativeBT R p 1).incl n) := (multiplicativeBT R p 1).mono_incl n
      have heq_nsmul : nsmulHom (c n).val (𝟙 ((multiplicativeBT R p 1).level n)) =
          nsmulHom (c (n + 1)).val (𝟙 ((multiplicativeBT R p 1).level n)) := by
        apply (cancel_mono ((multiplicativeBT R p 1).incl n)).mp
        rw [nsmulHom_comp, Category.id_comp, hcomm, nsmulHom_comp, Category.id_comp]
      have hmod : nsmulHom (c (n + 1)).val (𝟙 ((multiplicativeBT R p 1).level n)) =
          nsmulHom ((c (n + 1)).val : ZMod (p ^ n)).val (𝟙 _) := by
        conv_lhs => rw [show (c (n + 1)).val = ((c (n + 1)).val : ZMod (p ^ n)).val +
            p ^ n * ((c (n +
              1)).val / p ^ n) by rw [ZMod.val_natCast]; exact (Nat.mod_add_div _ _).symm]
        apply toCommGrp_map_injective
        rw [toCommGrp_map_nsmulHom, add_nsmul, mul_nsmul, ← toCommGrp_map_nsmulHom,
          CategoryTheory.Functor.map_id, ← toCommGrp_map_mulBy,
          (multiplicativeBT R p 1).mulBy_pow_level_eq_zero n, toCommGrp_map_zeroHom, smul_zero,
          add_zero]
      rw [hmod] at heq_nsmul
      have hz' : (((c (n + 1)).val : ℤ) : ZMod (p ^ n)) = (((c n).val : ℤ) : ZMod (p ^ n)) := by
        simpa using ((nsmulHom_id_multiplicativeBT_eq_iff (R := R) (p :=
          p) n _ _).mp heq_nsmul).symm
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz'
      simpa using hz'
    let a : ℤ_[p] := PadicInt.ofIntSeq (fun n ↦ ((c n).val : ℤ))
      (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n ↦ ((c n).val : ℤ)) p hcompat)
    refine ⟨a, BarsottiTateHom.ext fun n ↦ ?_⟩
    rw [BarsottiTateHom.padicInt_smul_app, BarsottiTateHom.id_app, hc n,
      show PadicInt.toZModPow n a = c n by
        simpa [a, ZMod.natCast_zmod_val] using
          PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun n ↦ ((c n).val : ℤ)) p hcompat n]

/-- Over any ring `R` with connected spectrum, `End(μ_{p^∞}) ≃ₗ[ℤ_[p]] ℤ_[p]` canonically via the
scalar action `a ↦ a • id`. -/
noncomputable def endMultiplicativeEquivPadicInt [ConnectedSpace (PrimeSpectrum R)] :
    BarsottiTateHom (multiplicativeBT R p 1) (multiplicativeBT R p 1) ≃ₗ[ℤ_[p]] ℤ_[p] :=
  (LinearEquiv.ofBijective
    { toFun := fun a : ℤ_[p] ↦ a • BarsottiTateHom.id (multiplicativeBT R p 1)
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun a b ↦ mul_smul a b _ }
    (scalarEnd_multiplicativeBT_bijective (R := R) (p := p))).symm

/-- Over any ring `R` with connected spectrum, `End(ℚ_p / ℤ_p) ≃ₗ[ℤ_[p]] ℤ_[p]` canonically via
the scalar action `a ↦ a • id`. -/
noncomputable def endConstantEtaleEquivPadicInt [ConnectedSpace (PrimeSpectrum R)] :
    BarsottiTateHom (constantEtaleBT R p 1) (constantEtaleBT R p 1) ≃ₗ[ℤ_[p]] ℤ_[p] :=
  (serreDualHomEquiv (constantEtaleBT R p 1) (constantEtaleBT R p 1)).trans
    (((preCompLinearEquiv (serreDual (constantEtaleBT R p 1))
        (constantEtaleSerreDualIso R p 1)).symm.trans
      (postCompLinearEquiv (multiplicativeBT R p 1) (constantEtaleSerreDualIso R p 1))).trans
      (endMultiplicativeEquivPadicInt (R := R) (p := p)))

private lemma endMultiplicativeEquivPadicInt_smul_id [ConnectedSpace (PrimeSpectrum R)]
    (a : ℤ_[p]) :
    endMultiplicativeEquivPadicInt (R := R) (p := p)
      (a • BarsottiTateHom.id (multiplicativeBT R p 1)) = a :=
  (endMultiplicativeEquivPadicInt (R := R) (p := p)).apply_symm_apply a

private lemma endMultiplicativeEquivPadicInt_symm_apply [ConnectedSpace (PrimeSpectrum R)]
    (a : ℤ_[p]) :
    (endMultiplicativeEquivPadicInt (R := R) (p := p)).symm a =
      a • BarsottiTateHom.id (multiplicativeBT R p 1) := rfl

private lemma endConstantEtaleEquivPadicInt_smul_id [ConnectedSpace (PrimeSpectrum R)]
    (a : ℤ_[p]) :
    endConstantEtaleEquivPadicInt (R := R) (p := p)
      (a • BarsottiTateHom.id (constantEtaleBT R p 1)) = a := by
  change endMultiplicativeEquivPadicInt (R := R) (p := p)
    (((constantEtaleSerreDualIso R p 1).inv.comp
      (serreDualMap (a • BarsottiTateHom.id (constantEtaleBT R p 1)))).comp
      (constantEtaleSerreDualIso R p 1).hom) = a
  rw [serreDualMap_padicInt_smul, serreDualMap_id, BarsottiTateHom.comp_padicInt_smul,
    BarsottiTateHom.padicInt_smul_comp, BarsottiTateHom.comp_id,
    (constantEtaleSerreDualIso R p 1).inv_hom_id, endMultiplicativeEquivPadicInt_smul_id]

private lemma endConstantEtaleEquivPadicInt_symm_apply [ConnectedSpace (PrimeSpectrum R)]
    (a : ℤ_[p]) :
    (endConstantEtaleEquivPadicInt (R := R) (p := p)).symm a =
      a • BarsottiTateHom.id (constantEtaleBT R p 1) :=
  (endConstantEtaleEquivPadicInt (R := R) (p := p)).injective (by
    rw [LinearEquiv.apply_symm_apply, endConstantEtaleEquivPadicInt_smul_id])

/-- Canonical `ℤ_[p]`-bilinear pairing `X^*(G) × X_*(G) → ℤ_[p]` given by composition
`(χ, c) ↦ c ∘ χ ∈ End(μ_{p^∞}) ≃ ℤ_[p]`. -/
noncomputable def characterPairing [ConnectedSpace (PrimeSpectrum R)] {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    characterLattice G →ₗ[ℤ_[p]] cocharacterLattice G →ₗ[ℤ_[p]] ℤ_[p] where
  toFun χ :=
    { toFun := fun c ↦ endMultiplicativeEquivPadicInt (R := R) (p := p) (c.comp χ)
      map_add' := fun _ _ ↦ by rw [BarsottiTateHom.add_comp, map_add]
      map_smul' := fun _ _ ↦ by rw [BarsottiTateHom.padicInt_smul_comp, map_smul]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    change endMultiplicativeEquivPadicInt (BarsottiTateHom.comp _ _) = _
    rw [BarsottiTateHom.comp_add, map_add]; rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    change endMultiplicativeEquivPadicInt (BarsottiTateHom.comp _ _) = _
    rw [BarsottiTateHom.comp_padicInt_smul, map_smul]; rfl

@[simp] theorem characterPairing_apply [ConnectedSpace (PrimeSpectrum R)] {h : ℕ}
    (G : BarsottiTateGroup R p h) (χ : characterLattice G) (c : cocharacterLattice G) :
    characterPairing G χ c = endMultiplicativeEquivPadicInt (R := R) (p := p) (c.comp χ) := by
  rfl

/-- Canonical `ℤ_[p]`-bilinear pairing `T_p(G) × Hom(G, ℚ_p / ℤ_p) → ℤ_[p]` given by composition
`(u, φ) ↦ u ∘ φ ∈ End(ℚ_p / ℤ_p) ≃ ℤ_[p]`. -/
noncomputable def tatePairing [ConnectedSpace (PrimeSpectrum R)] {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    tateModule G →ₗ[ℤ_[p]] cotypeModule G →ₗ[ℤ_[p]] ℤ_[p] where
  toFun u :=
    { toFun := fun φ ↦ endConstantEtaleEquivPadicInt (R := R) (p := p) (u.comp φ)
      map_add' := fun _ _ ↦ by rw [BarsottiTateHom.comp_add, map_add]
      map_smul' := fun _ _ ↦ by rw [BarsottiTateHom.comp_padicInt_smul, map_smul]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    change endConstantEtaleEquivPadicInt (BarsottiTateHom.comp _ _) = _
    rw [BarsottiTateHom.add_comp, map_add]; rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    change endConstantEtaleEquivPadicInt (BarsottiTateHom.comp _ _) = _
    rw [BarsottiTateHom.padicInt_smul_comp, map_smul]; rfl

@[simp] theorem tatePairing_apply [ConnectedSpace (PrimeSpectrum R)] {h : ℕ}
    (G : BarsottiTateGroup R p h) (u : tateModule G) (φ : cotypeModule G) :
    tatePairing G u φ = endConstantEtaleEquivPadicInt (R := R) (p := p) (u.comp φ) := by
  rfl

/-- Compatibility of `characterPairing` with `tatePairing` under Serre duality. -/
theorem characterPairing_eq_tatePairing_serreDual [ConnectedSpace (PrimeSpectrum R)] {h : ℕ}
    (G : BarsottiTateGroup R p h) (χ : characterLattice G) (c : cocharacterLattice G) :
    characterPairing G χ c =
      tatePairing (serreDual G)
        (characterLatticeEquivTateModuleSerreDual G χ)
        (cocharacterLatticeEquivCotypeModuleSerreDual G c) := by
  set a : ℤ_[p] := endMultiplicativeEquivPadicInt (R := R) (p := p) (c.comp χ)
  have hcomp : c.comp χ = a • BarsottiTateHom.id (multiplicativeBT R p 1) := by
    rw [← endMultiplicativeEquivPadicInt_symm_apply (R := R) (p := p) a]
    exact ((endMultiplicativeEquivPadicInt (R := R) (p := p)).symm_apply_apply (c.comp χ)).symm
  have hRHS : (characterLatticeEquivTateModuleSerreDual G χ).comp
      (cocharacterLatticeEquivCotypeModuleSerreDual G c) =
      a • BarsottiTateHom.id (constantEtaleBT R p 1) := by
    change ((multiplicativeSerreDualIso R p 1).inv.comp (serreDualMap χ)).comp
        ((serreDualMap c).comp (multiplicativeSerreDualIso R p 1).hom) = _
    rw [BarsottiTateHom.comp_assoc, ← BarsottiTateHom.comp_assoc (serreDualMap χ),
      ← serreDualMap_comp, hcomp, serreDualMap_padicInt_smul, serreDualMap_id,
      BarsottiTateHom.padicInt_smul_comp, BarsottiTateHom.id_comp,
      BarsottiTateHom.comp_padicInt_smul, (multiplicativeSerreDualIso R p 1).inv_hom_id]
  rw [tatePairing_apply, hRHS, endConstantEtaleEquivPadicInt_smul_id]; rfl

/-- Compatibility of `tatePairing` with `characterPairing` under Serre duality. -/
theorem tatePairing_eq_characterPairing_serreDual [ConnectedSpace (PrimeSpectrum R)] {h : ℕ}
    (G : BarsottiTateGroup R p h) (u : tateModule G) (φ : cotypeModule G) :
    tatePairing G u φ =
      characterPairing (serreDual G)
        (tateModuleEquivCharacterLatticeSerreDual G u)
        (cotypeModuleEquivCocharacterLatticeSerreDual G φ) := by
  set a : ℤ_[p] := endConstantEtaleEquivPadicInt (R := R) (p := p) (u.comp φ)
  have hcomp : u.comp φ = a • BarsottiTateHom.id (constantEtaleBT R p 1) := by
    rw [← endConstantEtaleEquivPadicInt_symm_apply (R := R) (p := p) a]
    exact ((endConstantEtaleEquivPadicInt (R := R) (p := p)).symm_apply_apply (u.comp φ)).symm
  have hRHS : (cotypeModuleEquivCocharacterLatticeSerreDual G φ).comp
      (tateModuleEquivCharacterLatticeSerreDual G u) =
      a • BarsottiTateHom.id (multiplicativeBT R p 1) := by
    change ((constantEtaleSerreDualIso R p 1).inv.comp (serreDualMap φ)).comp
        ((serreDualMap u).comp (constantEtaleSerreDualIso R p 1).hom) = _
    rw [BarsottiTateHom.comp_assoc, ← BarsottiTateHom.comp_assoc (serreDualMap φ),
      ← serreDualMap_comp, hcomp, serreDualMap_padicInt_smul, serreDualMap_id,
      BarsottiTateHom.padicInt_smul_comp, BarsottiTateHom.id_comp,
      BarsottiTateHom.comp_padicInt_smul, (constantEtaleSerreDualIso R p 1).inv_hom_id]
  rw [characterPairing_apply, hRHS, endMultiplicativeEquivPadicInt_smul_id]; rfl

private noncomputable def dualEquivOfEquiv {M N : Type u} [AddCommGroup M] [Module ℤ_[p] M]
    [AddCommGroup N] [Module ℤ_[p] N] (e : M ≃ₗ[ℤ_[p]] N) :
    Module.Dual ℤ_[p] N ≃ₗ[ℤ_[p]] Module.Dual ℤ_[p] M :=
  { toFun := (·.comp e.toLinearMap), invFun := (·.comp e.symm.toLinearMap)
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
    left_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp
    right_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp }

/-- Transport of perfectness of `characterPairing` along an isomorphism `G ≅ H`. -/
theorem characterPairing_isPerfect_of_iso [ConnectedSpace (PrimeSpectrum R)] {h₁ h₂ : ℕ}
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H)
    (hG : Function.Bijective (characterPairing G)) :
    Function.Bijective (characterPairing H) := by
  let eDual := dualEquivOfEquiv (p := p) (cocharacterLatticeIso e)
  have hcomm : (eDual ∘ characterPairing H) = (characterPairing G ∘ characterLatticeIso e) := by
    funext χ; refine LinearMap.ext fun c ↦ ?_
    change characterPairing H χ (c.comp e.hom) = characterPairing G (e.hom.comp χ) c
    rw [characterPairing_apply, characterPairing_apply, BarsottiTateHom.comp_assoc]
  have h1 : Function.Bijective (eDual ∘ characterPairing H) := by
    rw [hcomm]; exact hG.comp (characterLatticeIso e).bijective
  exact (Function.Bijective.of_comp_iff' eDual.bijective _).mp h1

/-- Transport of perfectness of `tatePairing` along an isomorphism `G ≅ H`. -/
theorem tatePairing_isPerfect_of_iso [ConnectedSpace (PrimeSpectrum R)] {h₁ h₂ : ℕ}
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H)
    (hG : Function.Bijective (tatePairing G)) :
    Function.Bijective (tatePairing H) := by
  let eDual := dualEquivOfEquiv (p := p) (cotypeModuleIso e.symm)
  have hcomm : (eDual ∘ tatePairing H) = (tatePairing G ∘ tateModuleIso e.symm) := by
    funext u; refine LinearMap.ext fun q ↦ ?_
    change tatePairing H u (e.symm.hom.comp q) = tatePairing G (u.comp e.symm.hom) q
    rw [tatePairing_apply, tatePairing_apply, BarsottiTateHom.comp_assoc]
  have h1 : Function.Bijective (eDual ∘ tatePairing H) := by
    rw [hcomm]; exact hG.comp (tateModuleIso e.symm).bijective
  exact (Function.Bijective.of_comp_iff' eDual.bijective _).mp h1

/-- Perfectness of `characterPairing G` is equivalent to perfectness of
`tatePairing (serreDual G)`. -/
theorem characterPairing_isPerfect_iff_tatePairing_serreDual [ConnectedSpace (PrimeSpectrum R)]
    {h : ℕ} (G : BarsottiTateGroup R p h) :
    Function.Bijective (characterPairing G) ↔ Function.Bijective (tatePairing (serreDual G)) := by
  let eDual := dualEquivOfEquiv (p := p) (cocharacterLatticeEquivCotypeModuleSerreDual G)
  have hcomm : (characterPairing G : _ → _) =
      eDual ∘ tatePairing (serreDual G) ∘ characterLatticeEquivTateModuleSerreDual G := by
    funext χ; exact LinearMap.ext fun c ↦ characterPairing_eq_tatePairing_serreDual G χ c
  rw [hcomm, Function.Bijective.of_comp_iff' eDual.bijective,
    Function.Bijective.of_comp_iff _ (characterLatticeEquivTateModuleSerreDual G).bijective]

/-- Perfectness of `tatePairing G` is equivalent to perfectness of
`characterPairing (serreDual G)`. -/
theorem tatePairing_isPerfect_iff_characterPairing_serreDual [ConnectedSpace (PrimeSpectrum R)]
    {h : ℕ} (G : BarsottiTateGroup R p h) :
    Function.Bijective (tatePairing G) ↔ Function.Bijective (characterPairing (serreDual G)) := by
  let eDual := dualEquivOfEquiv (p := p) (cotypeModuleEquivCocharacterLatticeSerreDual G)
  have hcomm : (tatePairing G : _ → _) =
      eDual ∘ characterPairing (serreDual G) ∘ tateModuleEquivCharacterLatticeSerreDual G := by
    funext u; exact LinearMap.ext fun q ↦ tatePairing_eq_characterPairing_serreDual G u q
  rw [hcomm, Function.Bijective.of_comp_iff' eDual.bijective,
    Function.Bijective.of_comp_iff _ (tateModuleEquivCharacterLatticeSerreDual G).bijective]

private lemma diagLevelHom_surjective_of_mono [Nontrivial R] {A B : FGCommGrpCat.{u}}
    [Finite A] [Finite B] (f : A ⟶ B) (hmono : Mono (diagLevelHom (R := R) f)) :
    Function.Surjective f.hom.hom := by
  classical
  have : Group.FG (B ⧸ f.hom.hom.range) := Monoid.fg_of_finite
  let Q : FGCommGrpCat.{u} := FGCommGrpCat.of (B ⧸ f.hom.hom.range)
  have : Finite Q := inferInstanceAs (Finite (B ⧸ f.hom.hom.range))
  let q : B ⟶ Q := FGCommGrpCat.ofHom (QuotientGroup.mk' f.hom.hom.range)
  let z : B ⟶ Q := FGCommGrpCat.ofHom (1 : B →* Q)
  have hcomp : f ≫ q = f ≫ z := by
    apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro a
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  have hdiag : diagLevelHom (R := R) q ≫ diagLevelHom (R := R) f =
      diagLevelHom (R := R) z ≫ diagLevelHom (R := R) f := by
    rw [← diagLevelHom_comp, ← diagLevelHom_comp, hcomp]
  have hqz : q = z := diagLevelHom_injective (R := R) ((cancel_mono _).mp hdiag)
  intro b
  exact (QuotientGroup.eq_one_iff b).mp (congrArg (fun m : B ⟶ Q ↦ m.hom.hom b) hqz)

private lemma diagLevelHom_injective_of_epi [Nontrivial R] {A B : FGCommGrpCat.{u}}
    [Finite A] [Finite B] (f : A ⟶ B) (hepi : Epi (diagLevelHom (R := R) f)) :
    Function.Injective f.hom.hom := by
  classical
  have : Group.FG f.hom.hom.ker := Monoid.fg_of_finite
  let K : FGCommGrpCat.{u} := FGCommGrpCat.of f.hom.hom.ker
  have : Finite K := inferInstanceAs (Finite f.hom.hom.ker)
  let j : K ⟶ A := FGCommGrpCat.ofHom f.hom.hom.ker.subtype
  let z : K ⟶ A := FGCommGrpCat.ofHom (1 : K →* A)
  have hcomp : j ≫ f = z ≫ f := by
    apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro ⟨x, hx⟩
    exact hx.trans (map_one f.hom.hom).symm
  have hdiag : diagLevelHom (R := R) f ≫ diagLevelHom (R := R) j =
      diagLevelHom (R := R) f ≫ diagLevelHom (R := R) z := by
    rw [← diagLevelHom_comp, ← diagLevelHom_comp, hcomp]
  have hjz : j = z := diagLevelHom_injective (R := R) ((cancel_epi _).mp hdiag)
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  exact congrArg (fun m : K ⟶ A ↦ m.hom.hom ⟨x, hx⟩) hjz

private lemma multBT_tower_data [ConnectedSpace (PrimeSpectrum R)] (d : ℕ) :
    ∃ (π : ∀ n, pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d n)
      (ι : ∀ n, pPowFG.{u} (p := p) d n ⟶ pPowFG.{u} (p := p) d (n + 1)),
      (∀ n, (multiplicativeBT R p d).incl n =
        eqToHom (multiplicativeBT_level_eq_pPowFG (R := R) (p := p) d n) ≫
          diagLevelHom (R := R) (π n) ≫
          eqToHom (multiplicativeBT_level_eq_pPowFG (R := R) (p := p) d (n + 1)).symm) ∧
      (∀ n, Function.Surjective (π n).hom.hom) ∧
      (∀ n, Function.Injective (ι n).hom.hom) ∧
      (∀ n (x : pPowGrp.{u} (p := p) d (n + 1)), (ι n).hom.hom ((π n).hom.hom x) = x ^ p) := by
  have hnt : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  let G := multiplicativeBT R p d
  let hl := fun n ↦ multiplicativeBT_level_eq_pPowFG (R := R) (p := p) d n
  choose π hπ using fun n ↦ diagLevelHom_surjective (R := R)
    (eqToHom (hl n).symm ≫ G.incl n ≫ eqToHom (hl (n + 1)))
  choose ι hι using fun n ↦ diagLevelHom_surjective (R := R)
    (eqToHom (hl (n + 1)).symm ≫ eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫
      G.proj 1 n ≫ eqToHom (hl n))
  refine ⟨π, ι, fun n ↦ by
      rw [hπ n]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id]; rfl,
    fun n ↦ diagLevelHom_surjective_of_mono (R := R) (π n)
      (by rw [hπ n]; have : Mono (G.incl n) := G.mono_incl n; infer_instance),
    fun n ↦ diagLevelHom_injective_of_epi (R := R) (ι n)
      (by rw [hι n]; have : Epi (G.proj 1 n) := G.epi_proj 1 n; infer_instance),
    fun n x ↦ ?_⟩
  have hcomp : diagLevelHom (R := R) (π n ≫ ι n) =
      diagLevelHom (R := R) (FGCommGrpCat.ofHom (powMonoidHom p) :
        pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d (n + 1)) := by
    rw [diagLevelHom_comp, hι n, hπ n,
      diagLevelHom_powMonoidHom (R := R) (pPowFG.{u} (p := p) d (n + 1)) p]
    have hpc := G.proj_comp_inclAdd 1 n; rw [inclAdd_one, pow_one] at hpc
    have heq1 : G.proj 1 n ≫ G.incl n =
        mulBy (G.level (1 + n)) p ≫ eqToHom (congrArg G.level (Nat.add_comm 1 n)) := by
      simpa [Category.assoc] using
        congrArg (fun m ↦ m ≫ eqToHom (congrArg G.level (Nat.add_comm 1 n))) hpc
    have hmul : ∀ {A B : FiniteGroupScheme R} (h : A = B),
        eqToHom h ≫ mulBy B p ≫ eqToHom h.symm = mulBy A p := by
      rintro A _ rfl; simp
    calc (eqToHom (hl (n + 1)).symm ≫ eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫
            G.proj 1 n ≫ eqToHom (hl n)) ≫
          (eqToHom (hl n).symm ≫ G.incl n ≫ eqToHom (hl (n + 1)))
        = eqToHom (hl (n + 1)).symm ≫ (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫
            mulBy (G.level (1 + n)) p ≫ eqToHom (congrArg G.level (Nat.add_comm 1 n))) ≫
            eqToHom (hl (n + 1)) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (G.proj 1 n), heq1]; simp only [Category.assoc]
      _ = mulBy _ p := by
        rw [hmul (congrArg G.level (Nat.add_comm n 1)), hmul (hl (n + 1)).symm]
  exact congrArg (fun m : pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d (n + 1) ↦
    m.hom.hom x) (diagLevelHom_injective (R := R) hcomp)

omit [Fact p.Prime] in
private lemma pPowGrp_pow_eq_one (d n : ℕ) (x : pPowGrp.{u} (p := p) d n) : x ^ (p ^ n) = 1 := by
  apply ULift.ext; apply Multiplicative.toAdd.injective; ext i
  change (p ^ n : ℕ) • Multiplicative.toAdd x.down i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

omit [Fact p.Prime] in
private lemma pPowGrp_zero_eq (d : ℕ) (x y : pPowGrp.{u} (p := p) d 0) : x = y := by
  apply ULift.ext; apply Multiplicative.toAdd.injective; ext i
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

private def pPowCoord (d n : ℕ) (k : Fin d) :
    pPowGrp.{u} (p := p) d n →* Multiplicative (ZMod (p ^ n)) :=
  ⟨⟨fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x.down k), rfl⟩, fun _ _ ↦ rfl⟩

private def pPowRed (d n : ℕ) : pPowGrp.{u} (p := p) d (n + 1) →* pPowGrp.{u} (p := p) d n :=
  ⟨⟨fun x ↦ ULift.up (Multiplicative.ofAdd fun i ↦
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) (Multiplicative.toAdd x.down i)),
    by
      apply ULift.ext; apply Multiplicative.toAdd.injective; ext i
      exact map_zero (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)))⟩,
    fun x y ↦ by
      apply ULift.ext; apply Multiplicative.toAdd.injective; ext i
      exact map_add (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)))
        (Multiplicative.toAdd x.down i) (Multiplicative.toAdd y.down i)⟩

private noncomputable def multBT_compatibleBasis (d : ℕ)
    (π : ∀ n, pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d n)
    (hπ : ∀ n, Function.Surjective (π n).hom.hom) : ∀ n, Fin d → pPowGrp.{u} (p := p) d n
  | 0, _ => 1
  | 1, i => ULift.up (Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ 1))))
  | n + 2, i => (hπ (n + 1) (multBT_compatibleBasis d π hπ (n + 1) i)).choose

private lemma multBT_compatibleBasis_map (d : ℕ)
    (π : ∀ n, pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d n)
    (hπ : ∀ n, Function.Surjective (π n).hom.hom) (n : ℕ) (i : Fin d) :
    (π n).hom.hom (multBT_compatibleBasis (p := p) d π hπ (n + 1) i) =
      multBT_compatibleBasis (p := p) d π hπ n i := by
  cases n with
  | zero => exact pPowGrp_zero_eq (p := p) d _ _
  | succ m => exact (hπ (m + 1) (multBT_compatibleBasis (p := p) d π hπ (m + 1) i)).choose_spec

private noncomputable def multBT_basisHom (d : ℕ)
    (π : ∀ n, pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d n)
    (hπ : ∀ n, Function.Surjective (π n).hom.hom) (n : ℕ) :
    pPowFG.{u} (p := p) d n ⟶ pPowFG.{u} (p := p) d n :=
  FGCommGrpCat.ofHom
    ({ toFun := fun x : pPowGrp.{u} (p := p) d n ↦ ∏ i : Fin d,
         multBT_compatibleBasis (p := p) d π hπ n i ^ (Multiplicative.toAdd x.down i).val
       map_one' := Finset.prod_eq_one fun i _ ↦ by
         change multBT_compatibleBasis (p := p) d π hπ n i ^ (0 : ZMod (p ^ n)).val = 1
         rw [ZMod.val_zero, pow_zero]
       map_mul' := fun x y ↦ by
         rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
         rw [← pow_add]
         set a := Multiplicative.toAdd x.down i; set b := Multiplicative.toAdd y.down i
         have hmod : a.val + b.val = (a + b).val + p ^ n * ((a.val + b.val) / p ^ n) := by
           rw [ZMod.val_add]; exact (Nat.mod_add_div _ _).symm
         change multBT_compatibleBasis (p := p) d π hπ n i ^ (a + b).val =
           multBT_compatibleBasis (p := p) d π hπ n i ^ (a.val + b.val)
         rw [hmod, pow_add, pow_mul, pPowGrp_pow_eq_one, one_pow, mul_one] } :
      pPowGrp.{u} (p := p) d n →* pPowGrp.{u} (p := p) d n)

private lemma multBT_basisHom_apply (d : ℕ)
    (π : ∀ n, pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d n)
    (hπ : ∀ n, Function.Surjective (π n).hom.hom) (n : ℕ) (x : pPowGrp.{u} (p := p) d n) :
    (multBT_basisHom (p := p) d π hπ n).hom.hom x =
      ∏ i : Fin d, multBT_compatibleBasis (p := p) d π hπ n i ^
        (Multiplicative.toAdd x.down i).val := rfl

private lemma multBT_basisHom_comm_red (d : ℕ)
    (π : ∀ n, pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d n)
    (hπ : ∀ n, Function.Surjective (π n).hom.hom) (n : ℕ) (x : pPowGrp.{u} (p := p) d (n + 1)) :
    (π n).hom.hom ((multBT_basisHom (p := p) d π hπ (n + 1)).hom.hom x) =
      (multBT_basisHom (p := p) d π hπ n).hom.hom (pPowRed (p := p) d n x) := by
  rw [multBT_basisHom_apply, multBT_basisHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, multBT_compatibleBasis_map]; set a := Multiplicative.toAdd x.down i
  have hcast : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) a).val =
      a.val % p ^ n := by
    have h1 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) a =
        (a.val : ZMod (p ^ n)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]; rw [map_natCast]
    rw [h1, ZMod.val_natCast]
  change multBT_compatibleBasis (p := p) d π hπ n i ^ a.val =
    multBT_compatibleBasis (p := p) d π hπ n i ^
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) a).val
  rw [hcast]; conv_lhs =>
    rw [(Nat.mod_add_div a.val (p ^ n)).symm, pow_add, pow_mul, pPowGrp_pow_eq_one, one_pow,
      mul_one]

private lemma multBT_basisHom_bijective (d : ℕ)
    (π : ∀ n, pPowFG.{u} (p := p) d (n + 1) ⟶ pPowFG.{u} (p := p) d n)
    (ι : ∀ n, pPowFG.{u} (p := p) d n ⟶ pPowFG.{u} (p := p) d (n + 1))
    (hπ : ∀ n, Function.Surjective (π n).hom.hom)
    (hι : ∀ n, Function.Injective (ι n).hom.hom)
    (hιπ : ∀ n x, (ι n).hom.hom ((π n).hom.hom x) = x ^ p) (n : ℕ) :
    Function.Bijective (multBT_basisHom (p := p) d π hπ n).hom.hom := by
  suffices hinj : ∀ k, Function.Injective (multBT_basisHom (p := p) d π hπ k).hom.hom by
    exact Finite.injective_iff_bijective.mp (hinj n)
  have hcoord1 : ∀ (c : Fin d → ℕ) (j : Fin d),
      Multiplicative.toAdd (pPowCoord (p := p) d 1 j (∏ i : Fin d,
          multBT_compatibleBasis (p := p) d π hπ 1 i ^ c i)) = (c j : ZMod (p ^ 1)) := fun c j ↦ by
    rw [map_prod, toAdd_prod]
    have ht : ∀ i : Fin d, Multiplicative.toAdd (pPowCoord (p := p) d 1 j
        (multBT_compatibleBasis (p := p) d π hπ 1 i ^ c i)) =
        if i = j then (c i : ZMod (p ^ 1)) else 0 := fun i ↦ by
      rw [map_pow, toAdd_pow]
      change c i • ((Pi.single (M := fun _ : Fin d ↦ ZMod (p ^ 1)) i (1 : ZMod (p ^ 1))) j) = _
      by_cases hij : i = j <;> simp [hij, nsmul_eq_mul]
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  intro k
  induction k with
  | zero => intro x y _; exact pPowGrp_zero_eq (p := p) d x y
  | succ k ih =>
    rw [injective_iff_map_eq_one]; intro x hx
    cases k with
    | zero =>
      apply ULift.ext; apply Multiplicative.toAdd.injective; ext j
      have hj := congrArg (fun y ↦ Multiplicative.toAdd (pPowCoord (p := p) d 1 j y)) hx
      rw [multBT_basisHom_apply, hcoord1, ZMod.natCast_zmod_val] at hj; exact hj
    | succ m =>
      have hred : pPowRed (p := p) d (m + 1) x = 1 := by
        apply ih; rw [← multBT_basisHom_comm_red, hx, map_one, map_one]
      have hdvd : ∀ i : Fin d, p ^ (m + 1) ∣ (Multiplicative.toAdd x.down i).val := fun i ↦ by
        have hi := congrArg (fun z : pPowGrp.{u} (p := p) d (m + 1) ↦
          Multiplicative.toAdd z.down i) hred
        change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1)))
          (Multiplicative.toAdd x.down i) = 0 at hi
        rwa [← ZMod.natCast_zmod_val (Multiplicative.toAdd x.down i), map_natCast,
          ZMod.natCast_eq_zero_iff] at hi
      let q : Fin d → ℕ := fun i ↦ (Multiplicative.toAdd x.down i).val / p ^ (m + 1)
      have hq_mul : ∀ i, (Multiplicative.toAdd x.down i).val = p ^ (m + 1) * q i := fun i ↦
        (Nat.mul_div_cancel' (hdvd i)).symm
      have hq_lt : ∀ i, q i < p := fun i ↦ by
        have hlt : (Multiplicative.toAdd x.down i).val < p ^ (m + 2) := ZMod.val_lt _
        rw [hq_mul i, pow_succ] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
      have hdown : ∀ (t : ℕ) (c : Fin d → ℕ),
          (∏ i : Fin d, multBT_compatibleBasis (p := p) d π hπ (t + 1) i ^ c i) ^ (p ^ t) = 1 →
          (∏ i : Fin d, multBT_compatibleBasis (p := p) d π hπ 1 i ^ c i) = 1 := by
        intro t
        induction t with
        | zero => intro c hc; simpa using hc
        | succ t iht =>
          intro c hc
          have h1 : ((π (t + 1)).hom.hom
              (∏ i : Fin d, multBT_compatibleBasis (p := p) d π hπ (t + 2) i ^ c i)) ^
              (p ^ t) = 1 := by
            apply hι (t + 1); rw [map_pow, hιπ, ← pow_mul, mul_comm p, ← pow_succ, hc, map_one]
          rw [map_prod] at h1; refine iht c ?_
          convert h1 using 2
          exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, multBT_compatibleBasis_map]
      have hz_pow : (∏ i : Fin d,
          multBT_compatibleBasis (p := p) d π hπ (m + 2) i ^ q i) ^ (p ^ (m + 1)) = 1 := by
        rw [← Finset.prod_pow, ← hx, multBT_basisHom_apply]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm (q i), ← hq_mul i]
      have hbase := hdown (m + 1) q hz_pow
      apply ULift.ext; apply Multiplicative.toAdd.injective; ext i
      have hi1 := congrArg (fun y ↦ Multiplicative.toAdd (pPowCoord (p := p) d 1 i y)) hbase
      rw [hcoord1, map_one] at hi1
      have hq0 : q i = 0 := by
        have hd : p ∣ q i := by
          rw [pow_one] at hi1; exact (ZMod.natCast_eq_zero_iff (q i) p).mp hi1
        exact Nat.eq_zero_of_dvd_of_lt hd (hq_lt i)
      have hval0 : (Multiplicative.toAdd x.down i).val = 0 := by rw [hq_mul i, hq0, mul_zero]
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x.down i), hval0, Nat.cast_zero]; rfl

private lemma multBT_coordSplitting [ConnectedSpace (PrimeSpectrum R)] (d : ℕ) :
    ∃ (incl : Fin d → BarsottiTateHom (multiplicativeBT R p 1) (multiplicativeBT R p d))
      (proj : Fin d → BarsottiTateHom (multiplicativeBT R p d) (multiplicativeBT R p 1)),
      (∀ i j, (incl i).comp (proj j) =
        if i = j then BarsottiTateHom.id (multiplicativeBT R p 1) else 0) ∧
      (∑ i : Fin d, (proj i).comp (incl i) = BarsottiTateHom.id (multiplicativeBT R p d)) := by
  classical
  obtain ⟨πd, ιd, hπd_eq, hπd_surj, hιd_inj, hιπd⟩ := multBT_tower_data (R := R) (p := p) d
  obtain ⟨π1, ι1, hπ1_eq, hπ1_surj, hι1_inj, hιπ1⟩ := multBT_tower_data (R := R) (p := p) 1
  let ed : ∀ n, pPowGrp.{u} (p := p) d n ≃* pPowGrp.{u} (p := p) d n := fun n ↦
    MulEquiv.ofBijective (multBT_basisHom (p := p) d πd hπd_surj n).hom.hom
      (multBT_basisHom_bijective (p := p) d πd ιd hπd_surj hιd_inj hιπd n)
  let e1 : ∀ n, pPowGrp.{u} (p := p) 1 n ≃* pPowGrp.{u} (p := p) 1 n := fun n ↦
    MulEquiv.ofBijective (multBT_basisHom (p := p) 1 π1 hπ1_surj n).hom.hom
      (multBT_basisHom_bijective (p := p) 1 π1 ι1 hπ1_surj hι1_inj hιπ1 n)
  let cProj : Fin d → ∀ n, pPowGrp.{u} (p := p) d n →* pPowGrp.{u} (p := p) 1 n := fun i n ↦
    ⟨⟨fun x ↦ ULift.up (Multiplicative.ofAdd (fun _ ↦ Multiplicative.toAdd x.down i)), rfl⟩,
      fun _ _ ↦ rfl⟩
  let cIncl : Fin d → ∀ n, pPowGrp.{u} (p := p) 1 n →* pPowGrp.{u} (p := p) d n := fun i n ↦
    ⟨⟨fun x ↦ ULift.up (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd x.down 0))),
      by apply ULift.ext; apply Multiplicative.toAdd.injective; ext j; simp⟩,
      fun x y ↦ by apply ULift.ext; apply Multiplicative.toAdd.injective; ext j
                   by_cases hj : j = i <;> simp [hj]⟩
  let qGrp : Fin d → ∀ n, pPowFG.{u} (p := p) d n ⟶ pPowFG.{u} (p := p) 1 n := fun i n ↦
    FGCommGrpCat.ofHom (((e1 n).toMonoidHom.comp (cProj i n)).comp (ed n).symm.toMonoidHom)
  let jGrp : Fin d → ∀ n, pPowFG.{u} (p := p) 1 n ⟶ pPowFG.{u} (p := p) d n := fun i n ↦
    FGCommGrpCat.ofHom (((ed n).toMonoidHom.comp (cIncl i n)).comp (e1 n).symm.toMonoidHom)
  have hq_comm : ∀ i n, qGrp i (n + 1) ≫ π1 n = πd n ≫ qGrp i n := fun i n ↦ by
    apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro x
    obtain ⟨y, rfl⟩ := (ed (n + 1)).surjective x
    change (π1 n).hom.hom (e1 (n + 1) (cProj i (n + 1) ((ed (n + 1)).symm (ed (n + 1) y))))
      = e1 n (cProj i n ((ed n).symm ((πd n).hom.hom (ed (n + 1) y))))
    rw [MulEquiv.symm_apply_apply,
      show (πd n).hom.hom (ed (n + 1) y) = ed n (pPowRed (p := p) d n y) from
        multBT_basisHom_comm_red (p := p) d πd hπd_surj n y, MulEquiv.symm_apply_apply]
    exact multBT_basisHom_comm_red (p := p) 1 π1 hπ1_surj n (cProj i (n + 1) y)
  have hj_comm : ∀ i n, jGrp i (n + 1) ≫ πd n = π1 n ≫ jGrp i n := fun i n ↦ by
    apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro x
    obtain ⟨y, rfl⟩ := (e1 (n + 1)).surjective x
    change (πd n).hom.hom (ed (n + 1) (cIncl i (n + 1) ((e1 (n + 1)).symm (e1 (n + 1) y))))
      = ed n (cIncl i n ((e1 n).symm ((π1 n).hom.hom (e1 (n + 1) y))))
    rw [MulEquiv.symm_apply_apply,
      show (π1 n).hom.hom (e1 (n + 1) y) = e1 n (pPowRed (p := p) 1 n y) from
        multBT_basisHom_comm_red (p := p) 1 π1 hπ1_surj n y, MulEquiv.symm_apply_apply,
      show (πd n).hom.hom (ed (n + 1) (cIncl i (n + 1) y)) =
        ed n (pPowRed (p := p) d n (cIncl i (n + 1) y)) from
        multBT_basisHom_comm_red (p := p) d πd hπd_surj n (cIncl i (n + 1) y)]
    congr 1; apply ULift.ext; apply Multiplicative.toAdd.injective; ext k
    by_cases hk : k = i <;> simp [pPowRed, cIncl, Pi.single_apply, hk]
  let hld := fun n ↦ multiplicativeBT_level_eq_pPowFG (R := R) (p := p) d n
  let hl1 := fun n ↦ multiplicativeBT_level_eq_pPowFG (R := R) (p := p) 1 n
  let incl : Fin d → BarsottiTateHom (multiplicativeBT R p 1) (multiplicativeBT R p d) := fun i ↦
    ⟨fun n ↦ eqToHom (hl1 n) ≫ diagLevelHom (R := R) (qGrp i n) ≫ eqToHom (hld n).symm,
      fun n ↦ by
        rw [hπd_eq n, hπ1_eq n]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (diagLevelHom (R := R) (qGrp i n)), ← diagLevelHom_comp,
          ← Category.assoc (diagLevelHom (R := R) (π1 n)), ← diagLevelHom_comp, hq_comm i n]⟩
  let proj : Fin d → BarsottiTateHom (multiplicativeBT R p d) (multiplicativeBT R p 1) := fun i ↦
    ⟨fun n ↦ eqToHom (hld n) ≫ diagLevelHom (R := R) (jGrp i n) ≫ eqToHom (hl1 n).symm,
      fun n ↦ by
        rw [hπd_eq n, hπ1_eq n]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (diagLevelHom (R := R) (jGrp i n)), ← diagLevelHom_comp,
          ← Category.assoc (diagLevelHom (R := R) (πd n)), ← diagLevelHom_comp, hj_comm i n]⟩
  refine ⟨incl, proj, fun i j ↦ BarsottiTateHom.ext fun n ↦ ?_, BarsottiTateHom.ext fun n ↦ ?_⟩
  · rw [BarsottiTateHom.comp_app]
    change (eqToHom (hl1 n) ≫ diagLevelHom (R := R) (qGrp i n) ≫ eqToHom (hld n).symm) ≫
        (eqToHom (hld n) ≫ diagLevelHom (R := R) (jGrp j n) ≫ eqToHom (hl1 n).symm) = _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (diagLevelHom (R := R) (qGrp i n)), ← diagLevelHom_comp]
    by_cases hij : i = j
    · subst hij
      have hid : jGrp i n ≫ qGrp i n = 𝟙 (pPowFG.{u} (p := p) 1 n) := by
        apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro x
        obtain ⟨y, rfl⟩ := (e1 n).surjective x
        change e1 n (cProj i n ((ed n).symm (ed n (cIncl i n ((e1 n).symm (e1 n y)))))) = e1 n y
        rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]; apply congrArg (e1 n)
        apply ULift.ext; apply Multiplicative.toAdd.injective; ext k; fin_cases k
        simp [cProj, cIncl]
      rw [hid, diagLevelHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), BarsottiTateHom.id_app]
    · have hzero : jGrp j n ≫ qGrp i n =
          FGCommGrpCat.ofHom (1 : pPowFG.{u} (p := p) 1 n →* pPowFG.{u} (p := p) 1 n) := by
        apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro x
        obtain ⟨y, rfl⟩ := (e1 n).surjective x
        change e1 n (cProj i n ((ed n).symm (ed n (cIncl j n ((e1 n).symm (e1 n y)))))) = 1
        rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
          show cProj i n (cIncl j n y) = 1 by
            apply ULift.ext; apply Multiplicative.toAdd.injective; ext k; fin_cases k
            simp [cProj, cIncl, hij], map_one]
      rw [hzero, diagLevelHom_one_eq_zeroHom (R := R) (G := pPowFG.{u} (p := p) 1 n)
        (H := pPowFG.{u} (p := p) 1 n), zeroHom_comp, comp_zeroHom,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij), BarsottiTateHom.zero_app]
  · let fGrp : Fin d → (pPowFG.{u} (p := p) d n ⟶ pPowFG.{u} (p := p) d n) :=
      fun i ↦ qGrp i n ≫ jGrp i n
    let prodMap : Finset (Fin d) → (pPowFG.{u} (p := p) d n ⟶ pPowFG.{u} (p := p) d n) :=
      fun s ↦ FGCommGrpCat.ofHom (∏ i ∈ s, (fGrp i).hom.hom)
    have hsum_app : ∀ s : Finset (Fin d), (∑ i ∈ s, (proj i).comp (incl i)).app n =
        eqToHom (hld n) ≫ diagLevelHom (R := R) (prodMap s) ≫ eqToHom (hld n).symm := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, BarsottiTateHom.zero_app,
          show prodMap ∅ = FGCommGrpCat.ofHom (1 : pPowFG.{u} (p := p) d n →* _) from
            FGCommGrpCat.hom_ext (Finset.prod_empty (f := fun i : Fin d ↦ (fGrp i).hom.hom)),
          diagLevelHom_one_eq_zeroHom (R := R) (G := pPowFG.{u} (p := p) d n)
            (H := pPowFG.{u} (p := p) d n), zeroHom_comp, comp_zeroHom]
      | cons a s ha ih =>
        rw [Finset.sum_cons, BarsottiTateHom.add_app, ih,
          show prodMap (Finset.cons a s ha) =
            FGCommGrpCat.ofHom ((fGrp a).hom.hom * (prodMap s).hom.hom) from
            FGCommGrpCat.hom_ext (Finset.prod_cons ha),
          diagLevelHom_mul_eq_addHom (R := R) (fGrp a) (prodMap s)]
        have hcomp_a : ((proj a).comp (incl a)).app n =
            eqToHom (hld n) ≫ diagLevelHom (R := R) (fGrp a) ≫ eqToHom (hld n).symm := by
          rw [BarsottiTateHom.comp_app]
          change (eqToHom (hld n) ≫ diagLevelHom (R := R) (jGrp a n) ≫ eqToHom (hl1 n).symm) ≫
              (eqToHom (hl1 n) ≫ diagLevelHom (R := R) (qGrp a n) ≫ eqToHom (hld n).symm) = _
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (diagLevelHom (R := R) (jGrp a n)), ← diagLevelHom_comp]
        rw [hcomp_a]; apply toCommGrp_map_injective
        simp only [toCommGrp_map_addHom, Functor.map_comp, Preadditive.comp_add,
          Preadditive.add_comp]
    rw [hsum_app Finset.univ, BarsottiTateHom.id_app]
    have hpe : ∀ (s : Finset (Fin d)) (z : pPowGrp.{u} (p := p) d n),
        (∏ i ∈ s, (fGrp i).hom.hom) z = ∏ i ∈ s, (fGrp i).hom.hom z := fun s z ↦ by
      induction s using Finset.cons_induction with
      | empty => rw [Finset.prod_empty, Finset.prod_empty]; rfl
      | cons a s ha ih => rw [Finset.prod_cons ha, MonoidHom.mul_apply, Finset.prod_cons ha, ih]
    have hprod_id : prodMap Finset.univ = 𝟙 (pPowFG.{u} (p := p) d n) := by
      apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro x
      obtain ⟨y, rfl⟩ := (ed n).surjective x
      change (∏ i : Fin d, (fGrp i).hom.hom) (ed n y) = ed n y; rw [hpe]
      have hterm : ∀ i : Fin d, (fGrp i).hom.hom (ed n y) = ed n (cIncl i n (cProj i n y)) :=
        fun i ↦ by
          change ed n (cIncl i n ((e1 n).symm (e1 n (cProj i n ((ed n).symm (ed n y)))))) = _
          rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
      simp_rw [hterm, ← map_prod]; apply congrArg (ed n)
      apply ULift.ext; apply Multiplicative.toAdd.injective; ext k
      have hk := congrArg Multiplicative.toAdd
        (map_prod (pPowCoord (p := p) d n k) (fun i ↦ cIncl i n (cProj i n y)) Finset.univ)
      rw [toAdd_prod] at hk; change Multiplicative.toAdd (pPowCoord (p := p) d n k _) = _; rw [hk]
      have htk : ∀ i : Fin d, Multiplicative.toAdd (pPowCoord (p := p) d n k
          (cIncl i n (cProj i n y))) = if k = i then Multiplicative.toAdd y.down i else 0 :=
        fun i ↦ by
          change (Pi.single (M := fun _ : Fin d ↦ ZMod (p ^ n)) i (Multiplicative.toAdd y.down i))
            k = _
          simp [Pi.single_apply]
      simp [htk]
    rw [hprod_id, diagLevelHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

private lemma multBT_pairing_proj_incl [ConnectedSpace (PrimeSpectrum R)] (d : ℕ) (i j : Fin d) :
    characterPairing (multiplicativeBT R p d)
        ((multBT_coordSplitting (R := R) (p := p) d).choose_spec.choose j)
        ((multBT_coordSplitting (R := R) (p := p) d).choose i) =
      if i = j then 1 else 0 := by
  rw [characterPairing_apply, (multBT_coordSplitting (R := R) (p := p) d).choose_spec.choose_spec.1]
  split_ifs
  · rw [← one_smul ℤ_[p] (BarsottiTateHom.id _), endMultiplicativeEquivPadicInt_smul_id]
  · exact map_zero _

private lemma btHom_sum_comp {h₁ h₂ h₃ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} {K : BarsottiTateGroup R p h₃} {ι : Type*} (s : Finset ι)
    (f : ι → BarsottiTateHom G H) (g : BarsottiTateHom H K) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [BarsottiTateHom.zero_comp]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, BarsottiTateHom.add_comp, ih]

private lemma btHom_comp_sum {h₁ h₂ h₃ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} {K : BarsottiTateGroup R p h₃} {ι : Type*} (s : Finset ι)
    (f : BarsottiTateHom G H) (g : ι → BarsottiTateHom H K) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [BarsottiTateHom.comp_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, BarsottiTateHom.comp_add, ih]

/-- Over any ring `R` with connected spectrum, the character lattice `X^*(μ_{p^∞}^d)` is
`ℤ_[p]`-linearly equivalent to `Fin d → ℤ_[p]`. -/
noncomputable def characterLatticeEquivPiMultiplicativeBT [ConnectedSpace (PrimeSpectrum R)]
    (d : ℕ) : characterLattice (multiplicativeBT R p d) ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
  let incl := (multBT_coordSplitting (R := R) (p := p) d).choose
  let proj := (multBT_coordSplitting (R := R) (p := p) d).choose_spec.choose
  { toFun := fun χ i ↦ characterPairing (multiplicativeBT R p d) χ (incl i)
    invFun := fun v ↦ ∑ i : Fin d, v i • proj i
    map_add' := fun _ _ ↦ funext fun _ ↦ by rw [map_add]; rfl
    map_smul' := fun _ _ ↦ funext fun _ ↦ by rw [map_smul]; rfl
    right_inv := fun v ↦ funext fun i ↦ by
      dsimp only [incl, proj]; rw [map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, multBT_pairing_proj_incl, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    left_inv := fun χ ↦ by
      have h1 : ∀ i : Fin d,
          (characterPairing (multiplicativeBT R p d) χ (incl i)) • proj i =
            ((proj i).comp (incl i)).comp χ := fun i ↦ by
        have hc : (incl i).comp χ =
            (characterPairing (multiplicativeBT R p d) χ (incl i)) • BarsottiTateHom.id _ := by
          rw [characterPairing_apply, ← endMultiplicativeEquivPadicInt_symm_apply]
          exact ((endMultiplicativeEquivPadicInt (R := R) (p := p)).symm_apply_apply _).symm
        rw [BarsottiTateHom.comp_assoc, hc, BarsottiTateHom.comp_padicInt_smul,
          BarsottiTateHom.comp_id]
      simp_rw [h1]; rw [← btHom_sum_comp,
        (multBT_coordSplitting (R := R) (p := p) d).choose_spec.choose_spec.2,
        BarsottiTateHom.id_comp] }

/-- Over any ring `R` with connected spectrum, the cocharacter lattice `X_*(μ_{p^∞}^d)` is
`ℤ_[p]`-linearly equivalent to `Fin d → ℤ_[p]`. -/
noncomputable def cocharacterLatticeEquivPiMultiplicativeBT [ConnectedSpace (PrimeSpectrum R)]
    (d : ℕ) : cocharacterLattice (multiplicativeBT R p d) ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
  let incl := (multBT_coordSplitting (R := R) (p := p) d).choose
  let proj := (multBT_coordSplitting (R := R) (p := p) d).choose_spec.choose
  { toFun := fun c i ↦ characterPairing (multiplicativeBT R p d) (proj i) c
    invFun := fun w ↦ ∑ i : Fin d, w i • incl i
    map_add' := fun _ _ ↦ funext fun _ ↦ by rw [map_add]; rfl
    map_smul' := fun _ _ ↦ funext fun _ ↦ by rw [map_smul]; rfl
    right_inv := fun w ↦ funext fun i ↦ by
      dsimp only [incl, proj]; rw [map_sum]
      simp only [map_smul, multBT_pairing_proj_incl, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    left_inv := fun c ↦ by
      have h1 : ∀ i : Fin d,
          (characterPairing (multiplicativeBT R p d) (proj i) c) • incl i =
            c.comp ((proj i).comp (incl i)) := fun i ↦ by
        have hc : c.comp (proj i) =
            (characterPairing (multiplicativeBT R p d) (proj i) c) • BarsottiTateHom.id _ := by
          rw [characterPairing_apply, ← endMultiplicativeEquivPadicInt_symm_apply]
          exact ((endMultiplicativeEquivPadicInt (R := R) (p := p)).symm_apply_apply _).symm
        rw [← BarsottiTateHom.comp_assoc, hc, BarsottiTateHom.padicInt_smul_comp,
          BarsottiTateHom.id_comp]
      simp_rw [h1]; rw [← btHom_comp_sum,
        (multBT_coordSplitting (R := R) (p := p) d).choose_spec.choose_spec.2,
        BarsottiTateHom.comp_id] }

/-- Over any ring `R` with connected spectrum, the Tate module `T_p((ℚ_p / ℤ_p)^r)` is
`ℤ_[p]`-linearly equivalent to `Fin r → ℤ_[p]`. -/
noncomputable def tateModuleEquivPiConstantEtaleBT [ConnectedSpace (PrimeSpectrum R)] (r : ℕ) :
    tateModule (constantEtaleBT R p r) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
  (tateModuleEquivCharacterLatticeSerreDual (constantEtaleBT R p r)).trans
    ((characterLatticeIso (constantEtaleSerreDualIso R p r).symm).trans
      (characterLatticeEquivPiMultiplicativeBT (R := R) (p := p) r))

/-- Over any ring `R` with connected spectrum, the cotype module `Hom((ℚ_p / ℤ_p)^r, ℚ_p / ℤ_p)`
is `ℤ_[p]`-linearly equivalent to `Fin r → ℤ_[p]`. -/
noncomputable def cotypeModuleEquivPiConstantEtaleBT [ConnectedSpace (PrimeSpectrum R)] (r : ℕ) :
    cotypeModule (constantEtaleBT R p r) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
  (cotypeModuleEquivCocharacterLatticeSerreDual (constantEtaleBT R p r)).trans
    ((cocharacterLatticeIso (constantEtaleSerreDualIso R p r)).trans
      (cocharacterLatticeEquivPiMultiplicativeBT (R := R) (p := p) r))

/-- Over any ring `R` with connected spectrum, the canonical bilinear pairing
`X^*(μ_{p^∞}^d) × X_*(μ_{p^∞}^d) → ℤ_[p]` is perfect. -/
theorem characterPairing_isPerfect_multiplicativeBT [ConnectedSpace (PrimeSpectrum R)] (d : ℕ) :
    Function.Bijective (characterPairing (multiplicativeBT R p d)) := by
  let eX := characterLatticeEquivPiMultiplicativeBT (R := R) (p := p) d
  let eC := cocharacterLatticeEquivPiMultiplicativeBT (R := R) (p := p) d
  let incl := (multBT_coordSplitting (R := R) (p := p) d).choose
  let proj := (multBT_coordSplitting (R := R) (p := p) d).choose_spec.choose
  refine Function.bijective_iff_has_inverse.mpr ⟨fun φ ↦ eX.symm (fun i ↦ φ (incl i)),
    fun χ ↦ eX.symm_apply_apply χ, fun φ ↦ LinearMap.ext fun c ↦ ?_⟩
  have hc : c = ∑ i : Fin d, eC c i • incl i := (eC.symm_apply_apply c).symm
  have hχ : eX.symm (fun i ↦ φ (incl i)) = ∑ j : Fin d, φ (incl j) • proj j := rfl
  rw [hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only; rw [map_smul, map_smul, hχ, map_sum, LinearMap.sum_apply]
  dsimp only [incl, proj]
  simp only [map_smul, LinearMap.smul_apply, multBT_pairing_proj_incl, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Canonical `ℤ_[p]`-linear isomorphism `X^*(μ_{p^∞}^d) ≃ₗ[ℤ_[p]] Dual(X_*(μ_{p^∞}^d))` induced
by `characterPairing`. -/
noncomputable def characterPairingEquivDualMultiplicativeBT [ConnectedSpace (PrimeSpectrum R)]
    (d : ℕ) :
    characterLattice (multiplicativeBT R p d) ≃ₗ[ℤ_[p]]
      Module.Dual ℤ_[p] (cocharacterLattice (multiplicativeBT R p d)) :=
  LinearEquiv.ofBijective (characterPairing (multiplicativeBT R p d))
    (characterPairing_isPerfect_multiplicativeBT (R := R) (p := p) d)

/-- Over any ring `R` with connected spectrum, the canonical bilinear pairing
`T_p((ℚ_p / ℤ_p)^r) × Hom((ℚ_p / ℤ_p)^r, ℚ_p / ℤ_p) → ℤ_[p]` is perfect. -/
theorem tatePairing_isPerfect_constantEtaleBT [ConnectedSpace (PrimeSpectrum R)] (r : ℕ) :
    Function.Bijective (tatePairing (constantEtaleBT R p r)) := by
  rw [tatePairing_isPerfect_iff_characterPairing_serreDual]
  exact characterPairing_isPerfect_of_iso (constantEtaleSerreDualIso R p r).symm
    (characterPairing_isPerfect_multiplicativeBT (R := R) (p := p) r)

/-- Canonical `ℤ_[p]`-linear isomorphism
`T_p((ℚ_p / ℤ_p)^r) ≃ₗ[ℤ_[p]] Dual(Hom((ℚ_p / ℤ_p)^r, ℚ_p / ℤ_p))` induced by `tatePairing`. -/
noncomputable def tatePairingEquivDualConstantEtaleBT [ConnectedSpace (PrimeSpectrum R)] (r : ℕ) :
    tateModule (constantEtaleBT R p r) ≃ₗ[ℤ_[p]]
      Module.Dual ℤ_[p] (cotypeModule (constantEtaleBT R p r)) :=
  LinearEquiv.ofBijective (tatePairing (constantEtaleBT R p r))
    (tatePairing_isPerfect_constantEtaleBT (R := R) (p := p) r)

end EndomorphismRingsAndPairings

end PaperLib.BarsottiTate
