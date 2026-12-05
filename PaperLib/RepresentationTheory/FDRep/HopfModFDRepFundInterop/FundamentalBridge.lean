module

public import PaperLib.Algebra.FreeAlgebra.HopfModTaftNicholsInterop.TaftNicholsBridge
public import PaperLib.CategoryTheory.Monoidal.Hopf.LeftDualPairing
public import PaperLib.RepresentationTheory.FDRep.Closed
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.FDRep.Pivotal

import PaperLib.Algebra.HopfAlgebra.Nichols.Basic
import PaperLib.Algebra.HopfAlgebra.Taft.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Bialgebra.Module.TensorProduct
import TauCeti.Algebra.Category.FGModuleCat.Rigid
import TauCeti.Algebra.Category.FiniteHopfModuleCat.Basic
import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal
import TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid
import TauCeti.Algebra.HopfAlgebra.InverseAntipode
import TauCeti.Algebra.HopfAlgebra.Module.LeftDual
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.CategoryTheory.Action.Rigid
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Fundamental Interoperability Bridge between `FiniteHopfModuleCat` and `FDRep`
This module connects `TauCeti.FiniteHopfModuleCat`, Mathlib's `FDRep`, rigid left-dual pairing
and internal-`Hom` structures (`LeftDualPairing`, `FDRep.Closed`), and the Taft / Nichols /
Sweedler Hopf-algebra families (`TaftNicholsBridge`, `SweedlerFour`) under standard Lean axioms:
1. **Equivalence Naturality, Dimensions, and Characters (`ofFDRep` / `toFDRep`)**:
   Establishes forward and inverse naturality of `FDRep.ofFDRepUnitIso` and `fdRepCounitIso`,
   both triangle identities for `equivalenceFDRep`, and `Module.finrank` / `FDRep.character`
   preservation in `ofFDRep_toFDRep_unitIso_naturality`.
2. **Bialgebra Restriction Bridge (`TaftHopf`, `NicholsHopf`, `FDRep`)**:
   Constructs monoidal pullback functors `resFiniteHopfModule` / `resBialgFiniteHopfModule` along
   arbitrary algebra and bialgebra homomorphisms, pairs `groupProjBialgHom` and `groupInclBialgHom`
   with `ofFDRep` / `toFDRep` to link `FDRep k (Multiplicative (ZMod n))` with
   `FiniteHopfModuleCat k (TaftHopf k n q hq)` (`ofFDRepLinearEquiv_taftBasisElem_simp`), and
   develops the corresponding group-like `ZMod 2` restriction bridge for `NicholsHopf k m`.
3. **Left-Dual and Internal-`Hom` Intertwining**:
   Builds canonical isomorphisms `toFDRepLeftDualIso` and `ofFDRepLeftDualIso` using
   `MonoidAlgebra.antipode_bijective` and `MonoidAlgebra.antipode_single`, proves mate naturality,
   character inversion, and internal-`Hom` comparison with `monoidalClosedOfLeftDuals` and
   `FDRep.leftDualTensorIsoIhom` in `finiteHopfModule_leftDual_fdRep_intertwine`.
4. **Four-Dimensional Sweedler–Taft Rational Witness**:
   Exhibits `sweedlerFourDimTaft_hopfModule_witness` over `ℚ`, linking `TaftHopf ℚ 2 (-1) hq`
   with `SweedlerFour ℚ`, `taftRegularFiniteHopfModule`, rigid/closed structure, non-involutive
   antipode, cyclic `FDRep ℚ (Multiplicative (ZMod 2))` character separation, and non-commutativity.
-/

public noncomputable section

open scoped MonoidAlgebra TensorProduct Coalgebra Bialgebra PaperLib.Action
open CategoryTheory MonoidalCategory
open HopfAlgebra (TaftHopf NicholsHopf SweedlerFour)
open TauCeti (FiniteHopfModuleCat)
open TauCeti.BialgebraModule
open TauCeti.FiniteHopfModuleCat
open PaperLib.CategoryTheory.Monoidal.Hopf.LeftDual

namespace Algebra.FiniteHopfTaftNicholsInterop

universe u v w

/-! ### 1. Equivalence Naturality, Triangle Laws, Dimensions, and Characters -/

section EquivalenceNaturality

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- Inverse naturality square for `FDRep.ofFDRepUnitIso`. -/
theorem ofFDRepUnitIso_inv_naturality {V W : FDRep k G} (f : V ⟶ W) :
    (toFDRep k G).map ((ofFDRep k G).map f) ≫ (FDRep.ofFDRepUnitIso W).inv =
      (FDRep.ofFDRepUnitIso V).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, FDRep.ofFDRepUnitIso_hom_naturality, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- Inverse naturality square for `fdRepCounitIso`. -/
theorem fdRepCounitIso_inv_naturality {M N : FiniteHopfModuleCat k k[G]} (f : M ⟶ N) :
    (fdRepCounitIso M).inv ≫ (ofFDRep k G).map ((toFDRep k G).map f) =
      f ≫ (fdRepCounitIso N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← fdRepCounitIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Second triangle identity for `equivalenceFDRep`: `(ofFDRepUnitIso (toFDRep M)).hom` composed
with `(toFDRep).map (fdRepCounitIso M).hom` is the identity on `(toFDRep k G).obj M`. -/
theorem ofFDRepUnitIso_hom_comp_toFDRep_fdRepCounitIso_hom
    (M : FiniteHopfModuleCat k k[G]) :
    (FDRep.ofFDRepUnitIso ((toFDRep k G).obj M)).hom ≫
        (toFDRep k G).map (fdRepCounitIso M).hom =
      𝟙 ((toFDRep k G).obj M) := by
  ext x
  simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
    Action.id_hom, FGModuleCat.hom_hom_id, LinearMap.id_apply]
  rw [toFDRep_map_hom_hom_hom_apply, FDRep.ofFDRepUnitIso_hom_hom_hom_hom_apply,
    fdRepCounitIso_hom_hom_hom_apply, LinearEquiv.apply_symm_apply]

/-- `ofFDRep k G` preserves `Module.finrank` over `k`. -/
@[scoped simp]
theorem ofFDRep_finrank_eq (V : FDRep k G) :
    Module.finrank k ((ofFDRep k G).obj V) = Module.finrank k V :=
  (FDRep.ofFDRepLinearEquiv V).finrank_eq

/-- `toFDRep k G` preserves `Module.finrank` over `k`. -/
@[scoped simp]
theorem toFDRep_finrank_eq (M : FiniteHopfModuleCat k k[G]) :
    Module.finrank k ((toFDRep k G).obj M) = Module.finrank k M :=
  rfl

/-- Applying `toFDRep` after `ofFDRep` preserves `FDRep.character`. -/
@[scoped simp]
theorem toFDRep_ofFDRep_character_eq (V : FDRep k G) :
    ((toFDRep k G).obj ((ofFDRep k G).obj V)).character = V.character :=
  (FDRep.char_iso (FDRep.ofFDRepUnitIso V)).symm

/-- Trace formula for the character of `(toFDRep k G).obj M`. -/
theorem toFDRep_character_eq_trace (M : FiniteHopfModuleCat k k[G]) (g : G) :
    ((toFDRep k G).obj M).character g =
      LinearMap.trace k M (Algebra.lsmul k k M (MonoidAlgebra.single g (1 : k))) :=
  rfl

/-- Isomorphic `k[G]`-modules in `FiniteHopfModuleCat` induce equal characters under `toFDRep`. -/
theorem toFDRep_character_iso {M N : FiniteHopfModuleCat k k[G]} (e : M ≅ N) :
    ((toFDRep k G).obj M).character = ((toFDRep k G).obj N).character :=
  FDRep.char_iso ((toFDRep k G).mapIso e)

/-- Representations with isomorphic `ofFDRep` images have equal characters. -/
theorem ofFDRep_character_iso {V W : FDRep k G}
    (e : (ofFDRep k G).obj V ≅ (ofFDRep k G).obj W) : V.character = W.character := by
  rw [← toFDRep_ofFDRep_character_eq V, ← toFDRep_ofFDRep_character_eq W]
  exact toFDRep_character_iso e

/-- **Required declaration 1**: Unified naturality, equivalence triangle compatibility, and
dimension/character preservation for `ofFDRep`, `toFDRep`, `FDRep.ofFDRepUnitIso`,
`fdRepCounitIso`, and `equivalenceFDRep`. -/
theorem ofFDRep_toFDRep_unitIso_naturality :
    (∀ {V W : FDRep k G} (f : V ⟶ W),
      f ≫ (FDRep.ofFDRepUnitIso W).hom =
        (FDRep.ofFDRepUnitIso V).hom ≫ (toFDRep k G).map ((ofFDRep k G).map f) ∧
      (toFDRep k G).map ((ofFDRep k G).map f) ≫ (FDRep.ofFDRepUnitIso W).inv =
        (FDRep.ofFDRepUnitIso V).inv ≫ f) ∧
    (∀ {M N : FiniteHopfModuleCat k k[G]} (f : M ⟶ N),
      (ofFDRep k G).map ((toFDRep k G).map f) ≫ (fdRepCounitIso N).hom =
        (fdRepCounitIso M).hom ≫ f ∧
      (fdRepCounitIso M).inv ≫ (ofFDRep k G).map ((toFDRep k G).map f) =
        f ≫ (fdRepCounitIso N).inv) ∧
    (∀ V : FDRep k G,
      (equivalenceFDRep k G).unitIso.hom.app V = (FDRep.ofFDRepUnitIso V).hom ∧
      (equivalenceFDRep k G).unitIso.inv.app V = (FDRep.ofFDRepUnitIso V).inv ∧
      (ofFDRep k G).map (FDRep.ofFDRepUnitIso V).hom ≫
        (fdRepCounitIso ((ofFDRep k G).obj V)).hom = 𝟙 ((ofFDRep k G).obj V) ∧
      Module.finrank k ((ofFDRep k G).obj V) = Module.finrank k V ∧
      ((toFDRep k G).obj ((ofFDRep k G).obj V)).character = V.character) ∧
    (∀ M : FiniteHopfModuleCat k k[G],
      (equivalenceFDRep k G).counitIso.hom.app M = (fdRepCounitIso M).hom ∧
      (equivalenceFDRep k G).counitIso.inv.app M = (fdRepCounitIso M).inv ∧
      (FDRep.ofFDRepUnitIso ((toFDRep k G).obj M)).hom ≫
        (toFDRep k G).map (fdRepCounitIso M).hom = 𝟙 ((toFDRep k G).obj M) ∧
      Module.finrank k ((toFDRep k G).obj M) = Module.finrank k M) :=
  ⟨fun f ↦ ⟨FDRep.ofFDRepUnitIso_hom_naturality f, ofFDRepUnitIso_inv_naturality f⟩,
   fun f ↦ ⟨fdRepCounitIso_hom_naturality f, fdRepCounitIso_inv_naturality f⟩,
   fun V ↦ ⟨equivalenceFDRep_unitIso_hom_app k G V, equivalenceFDRep_unitIso_inv_app k G V,
     FDRep.ofFDRep_map_ofFDRepUnitIso_hom_comp_fdRepCounitIso_hom V,
     ofFDRep_finrank_eq V, toFDRep_ofFDRep_character_eq V⟩,
   fun M ↦ ⟨equivalenceFDRep_counitIso_hom_app k G M, equivalenceFDRep_counitIso_inv_app k G M,
     ofFDRepUnitIso_hom_comp_toFDRep_fdRepCounitIso_hom M, toFDRep_finrank_eq M⟩⟩

end EquivalenceNaturality

/-! ### 2. Pullback Restriction Functors along Algebra and Bialgebra Homomorphisms -/

section RestrictionWrapper

/-- Diamond-free carrier wrapper equipping a `B`-module `M` with the restricted `A`-action along a
`k`-algebra homomorphism `φ : A →ₐ[k] B`. -/
@[ext]
structure ResModule {k : Type u} {A : Type v} {B : Type w} [CommSemiring k] [Semiring A]
    [Semiring B] [Algebra k A] [Algebra k B] (_φ : A →ₐ[k] B) (M : Type u) : Type u where
  /-- Construct a restricted module element from an element of `M`. -/
  of ::
  /-- Extract the underlying element of `M`. -/
  val : M

section ResInstances

variable {k : Type u} {A : Type v} {B : Type w} [CommSemiring k] [Semiring A] [Semiring B]
  [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (M : Type u)
instance [AddCommGroup M] : AddCommGroup (ResModule φ M) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  add_assoc _ _ _ := ResModule.ext (add_assoc _ _ _); zero_add _ := ResModule.ext (zero_add _)
  add_zero _ := ResModule.ext (add_zero _); add_comm _ _ := ResModule.ext (add_comm _ _)
  neg_add_cancel _ := ResModule.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ResModule.ext (sub_eq_add_neg _ _)
  nsmul n x := ⟨n • x.val⟩; nsmul_zero _ := ResModule.ext (zero_smul ℕ _)
  nsmul_succ _ _ := ResModule.ext (succ_nsmul _ _)
  zsmul z x := ⟨z • x.val⟩; zsmul_zero' _ := ResModule.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := ResModule.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ResModule.ext (SubNegMonoid.zsmul_neg' _ _)

instance [AddCommGroup M] [Module B M] : Module A (ResModule φ M) where
  smul a x := ⟨φ a • x.val⟩
  one_smul x := ResModule.ext (by change φ 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul a b x :=
    ResModule.ext (by change φ (a * b) • x.val = φ a • (φ b • x.val); rw [map_mul, mul_smul])
  smul_zero a := ResModule.ext (by change φ a • (0 : M) = 0; rw [smul_zero])
  smul_add a x y :=
    ResModule.ext (by change φ a • (x.val + y.val) = φ a • x.val + φ a • y.val; rw [smul_add])
  add_smul a b x :=
    ResModule.ext (by change φ (a + b) • x.val = φ a • x.val + φ b • x.val; rw [map_add, add_smul])
  zero_smul x := ResModule.ext (by change φ 0 • x.val = 0; rw [map_zero, zero_smul])

instance [AddCommGroup M] [Module B M] : Module k (ResModule φ M) :=
  Module.compHom (ResModule φ M) (algebraMap k A)

instance [AddCommGroup M] [Module B M] :
    IsScalarTower k A (ResModule φ M) :=
  IsScalarTower.of_compHom k A (ResModule φ M)

/-- Underlying `k`-linear equivalence `ResModule φ M ≃ₗ[k] M`. -/
@[expose]
def resModuleLinearEquiv [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] :
    ResModule φ M ≃ₗ[k] M where
  toFun x := x.val; invFun m := ⟨m⟩; left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' r x := by
    change φ (algebraMap k A r) • x.val = r • x.val; rw [AlgHom.commutes, algebraMap_smul]

instance [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [Module.Finite k M] :
    Module.Finite k (ResModule φ M) :=
  Module.Finite.equiv (resModuleLinearEquiv φ M).symm

end ResInstances

end RestrictionWrapper

section RestrictionFunctor

variable {k : Type u} [Field k] {A : Type v} {B : Type w} [Ring A] [Algebra k A]
  [Ring B] [Algebra k B]

/-- Pullback restriction functor `FiniteHopfModuleCat k B ⥤ FiniteHopfModuleCat k A` along a
`k`-algebra homomorphism `φ : A →ₐ[k] B`. -/
@[expose]
def resFiniteHopfModule (φ : A →ₐ[k] B) :
    FiniteHopfModuleCat k B ⥤ FiniteHopfModuleCat k A where
  obj M := FiniteHopfModuleCat.of (k := k) (H := A) (ResModule φ M)
  map {M N} f := FiniteHopfModuleCat.ofHom
    ({ toFun := fun x ↦ ⟨f.hom.hom x.val⟩
       map_add' := fun _ _ ↦ ResModule.ext (map_add f.hom.hom _ _)
       map_smul' := fun a x ↦ ResModule.ext (f.hom.hom.map_smul (φ a) x.val) } :
      ResModule φ M →ₗ[A] ResModule φ N)

/-- Canonical `k`-linear equivalence `(resFiniteHopfModule φ).obj M ≃ₗ[k] M`. -/
@[expose]
def resFiniteHopfModuleEquiv (φ : A →ₐ[k] B) (M : FiniteHopfModuleCat k B) :
    (resFiniteHopfModule φ).obj M ≃ₗ[k] M :=
  resModuleLinearEquiv φ M

/-- Definitional forward evaluation of `resFiniteHopfModuleEquiv`. -/
theorem resFiniteHopfModuleEquiv_apply (φ : A →ₐ[k] B) (M : FiniteHopfModuleCat k B)
    (x : (resFiniteHopfModule φ).obj M) :
    resFiniteHopfModuleEquiv φ M x = x.val :=
  rfl

/-- Definitional inverse evaluation of `resFiniteHopfModuleEquiv`. -/
@[simp]
theorem resFiniteHopfModuleEquiv_symm_apply (φ : A →ₐ[k] B) (M : FiniteHopfModuleCat k B)
    (m : M) :
    (resFiniteHopfModuleEquiv φ M).symm m = ResModule.of m :=
  rfl

/-- Action of `a : A` under `resFiniteHopfModuleEquiv`. -/
theorem resFiniteHopfModuleEquiv_smul (φ : A →ₐ[k] B) (M : FiniteHopfModuleCat k B) (a : A)
    (x : (resFiniteHopfModule φ).obj M) :
    resFiniteHopfModuleEquiv φ M (a • x) = φ a • resFiniteHopfModuleEquiv φ M x :=
  rfl

/-- Evaluation of `(resFiniteHopfModule φ).map f` under `resFiniteHopfModuleEquiv`. -/
@[simp]
theorem resFiniteHopfModuleEquiv_map (φ : A →ₐ[k] B) {M N : FiniteHopfModuleCat k B} (f : M ⟶ N)
    (x : (resFiniteHopfModule φ).obj M) :
    resFiniteHopfModuleEquiv φ N (((resFiniteHopfModule φ).map f).hom.hom x) =
      f.hom.hom (resFiniteHopfModuleEquiv φ M x) :=
  rfl

/-- Dimension preservation for `resFiniteHopfModule`. -/
@[simp]
theorem resFiniteHopfModule_finrank_eq (φ : A →ₐ[k] B) (M : FiniteHopfModuleCat k B) :
    Module.finrank k ((resFiniteHopfModule φ).obj M) = Module.finrank k M :=
  (resFiniteHopfModuleEquiv φ M).finrank_eq

/-- Identity comparison for `resFiniteHopfModule (AlgHom.id k A)`. -/
def resFiniteHopfModuleIdIso :
    resFiniteHopfModule (AlgHom.id k A) ≅ 𝟭 (FiniteHopfModuleCat k A) :=
  NatIso.ofComponents
    (fun M ↦ LinearEquiv.toFiniteHopfModuleCatIso
      ({ toFun := fun x ↦ x.val, invFun := fun m ↦ ⟨m⟩, left_inv := fun _ ↦ rfl,
         right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (resFiniteHopfModule (AlgHom.id k A)).obj M ≃ₗ[A] M))
    fun _ ↦ by ext x; simp [hom_hom_comp, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom]; rfl

/-- Composition comparison for `resFiniteHopfModule` along composable algebra homomorphisms. -/
def resFiniteHopfModuleCompIso {C : Type*} [Ring C] [Algebra k C]
    (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C) :
    resFiniteHopfModule ψ ⋙ resFiniteHopfModule φ ≅ resFiniteHopfModule (ψ.comp φ) :=
  NatIso.ofComponents
    (fun M ↦ LinearEquiv.toFiniteHopfModuleCatIso
      ({ toFun := fun x ↦ ⟨x.val.val⟩, invFun := fun x ↦ ⟨⟨x.val⟩⟩, left_inv := fun _ ↦ rfl,
         right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (resFiniteHopfModule ψ ⋙ resFiniteHopfModule φ).obj M ≃ₗ[A]
          (resFiniteHopfModule (ψ.comp φ)).obj M))
    fun _ ↦ by ext x; simp [hom_hom_comp, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom]; rfl

/-- Natural isomorphism between `resFiniteHopfModule` functors along equal algebra maps. -/
def resFiniteHopfModuleCongr {φ ψ : A →ₐ[k] B} (h : φ = ψ) :
    resFiniteHopfModule φ ≅ resFiniteHopfModule ψ :=
  NatIso.ofComponents
    (fun M ↦ LinearEquiv.toFiniteHopfModuleCatIso
      ({ toFun := fun x ↦ ⟨x.val⟩, invFun := fun x ↦ ⟨x.val⟩, left_inv := fun _ ↦ rfl,
         right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ ResModule.ext (by subst h; rfl) } :
        (resFiniteHopfModule φ).obj M ≃ₗ[A] (resFiniteHopfModule ψ).obj M))
    fun _ ↦ by ext x; simp [hom_hom_comp, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom]; rfl

end RestrictionFunctor

section MonoidalBialgRestriction

variable {k : Type u} [Field k] {A : Type v} {B : Type w} [Ring A] [Bialgebra k A]
  [Ring B] [Bialgebra k B]
/-- Pullback restriction functor `FiniteHopfModuleCat k B ⥤ FiniteHopfModuleCat k A` along a
bialgebra homomorphism `φ : A →ₐc[k] B`. -/
abbrev resBialgFiniteHopfModule (φ : A →ₐc[k] B) :
    FiniteHopfModuleCat k B ⥤ FiniteHopfModuleCat k A :=
  resFiniteHopfModule (φ : A →ₐ[k] B)

/-- Underlying `k`-linear equivalence `(resBialgFiniteHopfModule φ).obj M ≃ₗ[k] M`. -/
abbrev resBialgEquiv (φ : A →ₐc[k] B) (M : FiniteHopfModuleCat k B) :
    (resBialgFiniteHopfModule φ).obj M ≃ₗ[k] M :=
  resFiniteHopfModuleEquiv (φ : A →ₐ[k] B) M

/-- Unit comparison `A`-linear equivalence for `resBialgFiniteHopfModule φ`. -/
@[expose]
def resBialgUnitEquiv (φ : A →ₐc[k] B) :
    (𝟙_ (FiniteHopfModuleCat k A) : FiniteHopfModuleCat k A) ≃ₗ[A]
      (resBialgFiniteHopfModule φ).obj (𝟙_ (FiniteHopfModuleCat k B)) :=
  let e : (𝟙_ (FiniteHopfModuleCat k A) : FiniteHopfModuleCat k A) ≃ₗ[k]
      (resBialgFiniteHopfModule φ).obj (𝟙_ (FiniteHopfModuleCat k B)) :=
    (trivialEquiv k A).trans <|
      (trivialEquiv k B).symm.trans (resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))).symm
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun a r ↦ (resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))).injective <|
      (trivialEquiv k B).injective <| by
        have hL : trivialEquiv k B (resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B)) (e (a • r))) =
            Coalgebra.counit (R := k) a * trivialEquiv k A r := by
          change trivialEquiv k B (resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))
            ((resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))).symm
              ((trivialEquiv k B).symm (trivialEquiv k A (a • r))))) = _
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, trivialEquiv_smul]
        have hR : trivialEquiv k B (resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))
            ((RingHom.id A) a • e r)) = Coalgebra.counit (R := k) (φ a) * trivialEquiv k A r := by
          rw [RingHom.id_apply, resFiniteHopfModuleEquiv_smul, trivialEquiv_smul]
          congr 1
          change trivialEquiv k B (resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))
            ((resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))).symm
              ((trivialEquiv k B).symm (trivialEquiv k A r)))) = _
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact hL.trans ((congrArg (· * trivialEquiv k A r)
          (CoalgHomClass.counit_comp_apply φ a).symm).trans hR.symm) }

/-- Evaluation of `resBialgUnitEquiv` under `trivialEquiv`. -/
@[simp]
theorem trivialEquiv_resBialgUnitEquiv (φ : A →ₐc[k] B)
    (r : (𝟙_ (FiniteHopfModuleCat k A) : FiniteHopfModuleCat k A)) :
    trivialEquiv k B (resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B)) (resBialgUnitEquiv φ r)) =
      trivialEquiv k A r := by
  change trivialEquiv k B (resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))
    ((resBialgEquiv φ (𝟙_ (FiniteHopfModuleCat k B))).symm
      ((trivialEquiv k B).symm (trivialEquiv k A r)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Tensor comparison `A`-linear equivalence for `resBialgFiniteHopfModule φ`. -/
@[expose]
def resBialgTensorEquiv (φ : A →ₐc[k] B) (M N : FiniteHopfModuleCat k B) :
    ((resBialgFiniteHopfModule φ).obj M ⊗ (resBialgFiniteHopfModule φ).obj N :
        FiniteHopfModuleCat k A) ≃ₗ[A]
      (resBialgFiniteHopfModule φ).obj (M ⊗ N) :=
  let e : ((resBialgFiniteHopfModule φ).obj M ⊗ (resBialgFiniteHopfModule φ).obj N :
      FiniteHopfModuleCat k A) ≃ₗ[k] (resBialgFiniteHopfModule φ).obj (M ⊗ N) :=
    (tensorEquiv k A _ _).trans <|
      (_root_.TensorProduct.congr (resBialgEquiv φ M) (resBialgEquiv φ N)).trans <|
        (tensorEquiv k B M N).symm.trans (resBialgEquiv φ (M ⊗ N)).symm
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun a z ↦ (resBialgEquiv φ (M ⊗ N)).injective <|
      (tensorEquiv k B M N).injective <| by
        have hL : tensorEquiv k B M N (resBialgEquiv φ (M ⊗ N) (e (a • z))) =
            _root_.TensorProduct.congr (resBialgEquiv φ M) (resBialgEquiv φ N)
              (tensorAction k A _ _ a (tensorEquiv k A _ _ z)) := by
          change tensorEquiv k B M N (resBialgEquiv φ (M ⊗ N) ((resBialgEquiv φ (M ⊗ N)).symm
            ((tensorEquiv k B M N).symm (_root_.TensorProduct.congr (resBialgEquiv φ M)
              (resBialgEquiv φ N) (tensorEquiv k A _ _ (a • z)))))) = _
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, tensorEquiv_smul]
        have hR : tensorEquiv k B M N (resBialgEquiv φ (M ⊗ N) ((RingHom.id A) a • e z)) =
            tensorAction k B M N (φ a) (_root_.TensorProduct.congr (resBialgEquiv φ M)
              (resBialgEquiv φ N) (tensorEquiv k A _ _ z)) := by
          rw [RingHom.id_apply, resFiniteHopfModuleEquiv_smul, tensorEquiv_smul]
          congr 1
          change tensorEquiv k B M N (resBialgEquiv φ (M ⊗ N) ((resBialgEquiv φ (M ⊗ N)).symm
            ((tensorEquiv k B M N).symm (_root_.TensorProduct.congr (resBialgEquiv φ M)
              (resBialgEquiv φ N) (tensorEquiv k A _ _ z))))) = _
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        refine hL.trans (Eq.trans ?_ hR.symm)
        rw [tensorAction_apply, tensorAction_apply, ← CoalgHomClass.map_comp_comul_apply φ a]
        induction Coalgebra.comul (R := k) a using _root_.TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
        | tmul a₁ a₂ =>
          induction (tensorEquiv k A _ _ z) using _root_.TensorProduct.inductionOn with
          | add u v hu hv => simp only [map_add, hu, hv]
          | tmul x y =>
            simp only [_root_.TensorProduct.map_tmul, _root_.TensorProduct.congr_tmul,
              tensorPairAction_tmul, resFiniteHopfModuleEquiv_smul]
            rfl }

/-- Evaluation of `resBialgTensorEquiv` on pure tensors under `tensorEquiv`. -/
theorem tensorEquiv_resBialgTensorEquiv_tmul (φ : A →ₐc[k] B) (M N : FiniteHopfModuleCat k B)
    (m : (resBialgFiniteHopfModule φ).obj M) (n : (resBialgFiniteHopfModule φ).obj N) :
    tensorEquiv k B M N (resBialgEquiv φ (M ⊗ N) (resBialgTensorEquiv φ M N (tmul k A m n))) =
      resBialgEquiv φ M m ⊗ₜ[k] resBialgEquiv φ N n := by
  change tensorEquiv k B M N (resBialgEquiv φ (M ⊗ N) ((resBialgEquiv φ (M ⊗ N)).symm
    ((tensorEquiv k B M N).symm (_root_.TensorProduct.congr (resBialgEquiv φ M)
      (resBialgEquiv φ N) (tensorEquiv k A _ _ (tmul k A m n)))))) = _
  simp only [LinearEquiv.apply_symm_apply, tensorEquiv_tmul, _root_.TensorProduct.congr_tmul]

/-- Evaluation of `resBialgTensorEquiv` on pure tensors under `resBialgEquiv`. -/
@[simp]
theorem resBialgEquiv_resBialgTensorEquiv_tmul (φ : A →ₐc[k] B) (M N : FiniteHopfModuleCat k B)
    (m : (resBialgFiniteHopfModule φ).obj M) (n : (resBialgFiniteHopfModule φ).obj N) :
    resBialgEquiv φ (M ⊗ N) (resBialgTensorEquiv φ M N (tmul k A m n)) =
      tmul k B (resBialgEquiv φ M m) (resBialgEquiv φ N n) := by
  apply (tensorEquiv k B M N).injective
  rw [tensorEquiv_resBialgTensorEquiv_tmul, tensorEquiv_tmul]

/-- Bialgebra pullback `resBialgFiniteHopfModule φ` is a monoidal functor whose unit and tensor
comparisons are the underlying `k`-vector space identities. -/
instance instMonoidalResBialgFiniteHopfModule (φ : A →ₐc[k] B) :
    (resBialgFiniteHopfModule φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (resBialgUnitEquiv φ).toFiniteHopfModuleCatIso
      μIso := fun M N ↦ (resBialgTensorEquiv φ M N).toFiniteHopfModuleCatIso
      μIso_hom_natural_left := fun {M₁ M₂} f N ↦ by
        ext x y; apply (resBialgEquiv φ _).injective
        simp only [hom_hom_comp, LinearMap.comp_apply, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom,
          LinearEquiv.coe_coe, whiskerRight_tmul, resFiniteHopfModuleEquiv_map,
          resBialgEquiv_resBialgTensorEquiv_tmul]
      μIso_hom_natural_right := fun M {N₁ N₂} f ↦ by
        ext x y; apply (resBialgEquiv φ _).injective
        simp only [hom_hom_comp, LinearMap.comp_apply, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom,
          LinearEquiv.coe_coe, whiskerLeft_tmul, resFiniteHopfModuleEquiv_map,
          resBialgEquiv_resBialgTensorEquiv_tmul]
      associativity := fun M N P ↦ by
        ext t p; apply (resBialgEquiv φ _).injective
        simp only [hom_hom_comp, LinearMap.comp_apply, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom,
          LinearEquiv.coe_coe, whiskerRight_tmul, resFiniteHopfModuleEquiv_map]
        induction t using Tensor.inductionOn with
        | hadd a b ha hb => simp only [map_add, add_tmul] at ha hb ⊢; rw [ha, hb]
        | htmul m n =>
          let m' : (resBialgFiniteHopfModule φ).obj M := m
          let n' : (resBialgFiniteHopfModule φ).obj N := n
          have hL : (α_ M N P).hom.hom.hom (resBialgEquiv φ ((M ⊗ N) ⊗ P)
              (resBialgTensorEquiv φ (M ⊗ N) P
                (tmul k A (resBialgTensorEquiv φ M N (tmul k A m' n')) p))) =
              tmul k B (resBialgEquiv φ M m')
                (tmul k B (resBialgEquiv φ N n') (resBialgEquiv φ P p)) := by
            rw [resBialgEquiv_resBialgTensorEquiv_tmul, resBialgEquiv_resBialgTensorEquiv_tmul,
              associator_hom_tmul]
          have hR : resBialgEquiv φ (M ⊗ (N ⊗ P)) (resBialgTensorEquiv φ M (N ⊗ P)
              (((resBialgFiniteHopfModule φ).obj M ◁
                (resBialgTensorEquiv φ N P).toFiniteHopfModuleCatIso.hom).hom.hom
                  ((α_ ((resBialgFiniteHopfModule φ).obj M) ((resBialgFiniteHopfModule φ).obj N)
                    ((resBialgFiniteHopfModule φ).obj P)).hom.hom.hom
                      (tmul k A (tmul k A m' n') p)))) =
              tmul k B (resBialgEquiv φ M m')
                (tmul k B (resBialgEquiv φ N n') (resBialgEquiv φ P p)) := by
            rw [associator_hom_tmul]
            have hw := whiskerLeft_tmul (k := k) (H := A) (M := (resBialgFiniteHopfModule φ).obj M)
              (resBialgTensorEquiv φ N P).toFiniteHopfModuleCatIso.hom m' (tmul k A n' p)
            exact (congrArg (fun u ↦ resBialgEquiv φ (M ⊗ (N ⊗ P))
                (resBialgTensorEquiv φ M (N ⊗ P) u)) hw).trans <| by
              rw [LinearEquiv.toFiniteHopfModuleCatIso_hom_hom, LinearEquiv.coe_coe,
                resBialgEquiv_resBialgTensorEquiv_tmul, resBialgEquiv_resBialgTensorEquiv_tmul]; rfl
          exact hL.trans hR.symm
      left_unitality := fun M ↦ by
        ext r m; apply (resBialgEquiv φ M).injective
        simp only [hom_hom_comp, LinearMap.comp_apply, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom,
          LinearEquiv.coe_coe, whiskerRight_tmul, leftUnitor_hom_tmul, resFiniteHopfModuleEquiv_map,
          resBialgEquiv_resBialgTensorEquiv_tmul, trivialEquiv_resBialgUnitEquiv, map_smul]
      right_unitality := fun M ↦ by
        ext m r; apply (resBialgEquiv φ M).injective
        simp only [hom_hom_comp, LinearMap.comp_apply, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom,
          LinearEquiv.coe_coe, whiskerLeft_tmul, rightUnitor_hom_tmul, resFiniteHopfModuleEquiv_map,
          resBialgEquiv_resBialgTensorEquiv_tmul, trivialEquiv_resBialgUnitEquiv, map_smul] }

/-- Tensor comparison `μ` of `resBialgFiniteHopfModule φ` equals `resBialgTensorEquiv`. -/
@[simp]
theorem resBialgFiniteHopfModule_μ_hom_hom (φ : A →ₐc[k] B) (M N : FiniteHopfModuleCat k B) :
    (Functor.LaxMonoidal.μ (resBialgFiniteHopfModule φ) M N).hom.hom =
      (resBialgTensorEquiv φ M N).toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_hom_hom _

/-- Evaluation of the tensor comparison `μ` of `resBialgFiniteHopfModule φ` on pure tensors. -/
theorem resBialgFiniteHopfModule_μ_tmul (φ : A →ₐc[k] B) (M N : FiniteHopfModuleCat k B)
    (m : (resBialgFiniteHopfModule φ).obj M) (n : (resBialgFiniteHopfModule φ).obj N) :
    resBialgEquiv φ (M ⊗ N)
        ((Functor.LaxMonoidal.μ (resBialgFiniteHopfModule φ) M N).hom.hom (tmul k A m n)) =
      tmul k B (resBialgEquiv φ M m) (resBialgEquiv φ N n) := by
  rw [resBialgFiniteHopfModule_μ_hom_hom]
  exact resBialgEquiv_resBialgTensorEquiv_tmul φ M N m n

end MonoidalBialgRestriction

section TaftFDRepBridge

variable {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k} (hq : IsPrimitiveRoot q n)

/-- Pullback functor from finite `TaftHopf k n q hq`-modules to cyclic representations in
`FDRep k (Multiplicative (ZMod n))` via `TaftHopf.groupInclBialgHom`. -/
abbrev taftToFDRep :
    FiniteHopfModuleCat k (TaftHopf k n q hq) ⥤ FDRep k (Multiplicative (ZMod n)) :=
  resBialgFiniteHopfModule (TaftHopf.groupInclBialgHom (hq := hq)) ⋙
    toFDRep k (Multiplicative (ZMod n))

/-- Inflation functor from cyclic representations `FDRep k (Multiplicative (ZMod n))` to
finite `TaftHopf k n q hq`-modules via `TaftHopf.groupProjBialgHom`. -/
abbrev fdRepToTaft :
    FDRep k (Multiplicative (ZMod n)) ⥤ FiniteHopfModuleCat k (TaftHopf k n q hq) :=
  ofFDRep k (Multiplicative (ZMod n)) ⋙
    resBialgFiniteHopfModule (TaftHopf.groupProjBialgHom (hq := hq))

/-- Canonical `k`-linear equivalence `(fdRepToTaft hq).obj V ≃ₗ[k] V`. -/
@[expose]
def fdRepToTaftLinearEquiv (V : FDRep k (Multiplicative (ZMod n))) :
    (fdRepToTaft hq).obj V ≃ₗ[k] V :=
  (resBialgEquiv (TaftHopf.groupProjBialgHom (hq := hq)) _).trans (FDRep.ofFDRepLinearEquiv V)

/-- **Required declaration 2**: Clean `@[simp]` evaluation rule intertwining
`FDRep.ofFDRepLinearEquiv` on `(ofFDRep k (Multiplicative (ZMod n))).obj V` with
`TaftHopf.groupProjBialgHom (hq := hq) (TaftHopf.basisElem i j)` via `(fdRepToTaft hq).obj V`. -/
@[simp]
theorem ofFDRepLinearEquiv_taftBasisElem_simp (V : FDRep k (Multiplicative (ZMod n)))
    (i : ZMod n) (j : Fin n)
    (x : (resBialgFiniteHopfModule (TaftHopf.groupProjBialgHom (hq := hq))).obj
      ((ofFDRep k (Multiplicative (ZMod n))).obj V)) :
    FDRep.ofFDRepLinearEquiv V
        (resBialgEquiv (TaftHopf.groupProjBialgHom (hq := hq)) _
          ((TaftHopf.basisElem (hq := hq) i j : TaftHopf k n q hq) • x)) =
      if j.val = 0 then
        V.ρ (Multiplicative.ofAdd i)
          (FDRep.ofFDRepLinearEquiv V (resBialgEquiv (TaftHopf.groupProjBialgHom (hq := hq)) _ x))
      else 0 := by
  have hsmul : resBialgEquiv (TaftHopf.groupProjBialgHom (hq := hq)) _
      ((TaftHopf.basisElem (hq := hq) i j : TaftHopf k n q hq) • x) =
      TaftHopf.groupProjBialgHom (hq := hq) (TaftHopf.basisElem i j) •
        resBialgEquiv (TaftHopf.groupProjBialgHom (hq := hq)) _ x := rfl
  rw [hsmul, TaftHopf.groupProjBialgHom_basisElem]
  split_ifs with hj
  · exact FDRep.ofFDRepLinearEquiv_single_smul V (Multiplicative.ofAdd i) _
  · rw [zero_smul, map_zero]

/-- Unbundled evaluation formula directly expressing `FDRep.ofFDRepLinearEquiv` on
`TaftHopf.groupProjBialgHom (hq := hq) (TaftHopf.basisElem i j) • v`. -/
theorem ofFDRepLinearEquiv_groupProj_basisElem (V : FDRep k (Multiplicative (ZMod n)))
    (i : ZMod n) (j : Fin n) (v : (ofFDRep k (Multiplicative (ZMod n))).obj V) :
    FDRep.ofFDRepLinearEquiv V
        (TaftHopf.groupProjBialgHom (hq := hq) (TaftHopf.basisElem i j) • v) =
      if j.val = 0 then V.ρ (Multiplicative.ofAdd i) (FDRep.ofFDRepLinearEquiv V v) else 0 := by
  rw [TaftHopf.groupProjBialgHom_basisElem]
  split_ifs with hj
  · exact FDRep.ofFDRepLinearEquiv_single_smul V (Multiplicative.ofAdd i) v
  · rw [zero_smul, map_zero]

/-- Action of `TaftHopf.g` on `(fdRepToTaft hq).obj V` under `fdRepToTaftLinearEquiv`. -/
theorem fdRepToTaftLinearEquiv_g_smul (V : FDRep k (Multiplicative (ZMod n)))
    (x : (fdRepToTaft hq).obj V) :
    fdRepToTaftLinearEquiv hq V ((TaftHopf.g : TaftHopf k n q hq) • x) =
      V.ρ (Multiplicative.ofAdd (1 : ZMod n)) (fdRepToTaftLinearEquiv hq V x) := by
  dsimp only [fdRepToTaftLinearEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  change FDRep.ofFDRepLinearEquiv V
      (TaftHopf.groupProjBialgHom (hq := hq) TaftHopf.g •
        resBialgEquiv (TaftHopf.groupProjBialgHom (hq := hq)) _ x) = _
  rw [TaftHopf.groupProjBialgHom_g]
  exact FDRep.ofFDRepLinearEquiv_single_smul V _ _

/-- Action of `TaftHopf.x` on `(fdRepToTaft hq).obj V` vanishes identically. -/
theorem fdRepToTaftLinearEquiv_x_smul (V : FDRep k (Multiplicative (ZMod n)))
    (x : (fdRepToTaft hq).obj V) :
    fdRepToTaftLinearEquiv hq V ((TaftHopf.x : TaftHopf k n q hq) • x) = 0 := by
  dsimp only [fdRepToTaftLinearEquiv]
  rw [LinearEquiv.trans_apply]
  change FDRep.ofFDRepLinearEquiv V
      (TaftHopf.groupProjBialgHom (hq := hq) TaftHopf.x •
        resBialgEquiv (TaftHopf.groupProjBialgHom (hq := hq)) _ x) = 0
  rw [TaftHopf.groupProjBialgHom_x, zero_smul, map_zero]

/-- Round-trip retraction natural isomorphism
`fdRepToTaft hq ⋙ taftToFDRep hq ≅ 𝟭 (FDRep k (Multiplicative (ZMod n)))`. -/
def taftToFDRepCompFdRepToTaftIso :
    fdRepToTaft hq ⋙ taftToFDRep hq ≅ 𝟭 (FDRep k (Multiplicative (ZMod n))) :=
  NatIso.ofComponents
    (fun V ↦ Action.mkIso
      ((resBialgEquiv (TaftHopf.groupInclBialgHom (hq := hq)) _).trans
        (fdRepToTaftLinearEquiv hq V)).toFGModuleCatIso
      fun m ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective m
        change fdRepToTaftLinearEquiv hq V
            ((TaftHopf.groupInclBialgHom (hq := hq)
              (MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k))) • x.val) =
          V.ρ (Multiplicative.ofAdd i) (fdRepToTaftLinearEquiv hq V x.val)
        rw [TaftHopf.groupInclBialgHom_single, one_smul]
        simp [fdRepToTaftLinearEquiv])
    fun f ↦ by
      ext x
      exact ofFDRepLinearEquiv_ofFDRep_map_apply f x.val.val

/-- Dimension preservation for `taftToFDRep hq`. -/
theorem taftToFDRep_finrank_eq (M : FiniteHopfModuleCat k (TaftHopf k n q hq)) :
    Module.finrank k ((taftToFDRep hq).obj M) = Module.finrank k M :=
  resFiniteHopfModule_finrank_eq _ M

/-- Dimension preservation for `fdRepToTaft hq`. -/
theorem fdRepToTaft_finrank_eq (V : FDRep k (Multiplicative (ZMod n))) :
    Module.finrank k ((fdRepToTaft hq).obj V) = Module.finrank k V :=
  (fdRepToTaftLinearEquiv hq V).finrank_eq

/-- Character preservation under the round-trip `fdRepToTaft hq ⋙ taftToFDRep hq`. -/
theorem taftToFDRep_fdRepToTaft_character_eq (V : FDRep k (Multiplicative (ZMod n))) :
    ((taftToFDRep hq).obj ((fdRepToTaft hq).obj V)).character = V.character :=
  FDRep.char_iso ((taftToFDRepCompFdRepToTaftIso hq).app V)

/-- Action of `Multiplicative.ofAdd i` on `(taftToFDRep hq).obj (taftCharFiniteHopfModule hq r)`.
-/
theorem taftToFDRep_taftChar_ρ (r i : ZMod n)
    (v : (taftToFDRep hq).obj (taftCharFiniteHopfModule hq r)) :
    ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq r)).ρ (Multiplicative.ofAdd i) v =
      q ^ (i.val * r.val) • v := by
  let e : (taftToFDRep hq).obj (taftCharFiniteHopfModule hq r) ≃ₗ[k]
      taftCharFiniteHopfModule hq r :=
    (LinearEquiv.refl k _).trans
      (resBialgEquiv (TaftHopf.groupInclBialgHom (hq := hq)) (taftCharFiniteHopfModule hq r))
  apply e.injective
  rw [map_smul]
  change (TaftHopf.groupInclBialgHom (hq := hq)
      (MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k)) • v.val) =
    q ^ (i.val * r.val) • v.val
  rw [TaftHopf.groupInclBialgHom_single, one_smul, taftChar_basisElem_smul]; simp

/-- Character formula for `(taftToFDRep hq).obj (taftCharFiniteHopfModule hq r)`. -/
theorem taftToFDRep_char_taftChar (r i : ZMod n) :
    ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq r)).character (Multiplicative.ofAdd i) =
      q ^ (i.val * r.val) := by
  let V := (taftToFDRep hq).obj (taftCharFiniteHopfModule hq r)
  have hρ : V.ρ (Multiplicative.ofAdd i) = q ^ (i.val * r.val) • LinearMap.id :=
    LinearMap.ext fun v ↦ taftToFDRep_taftChar_ρ hq r i v
  rw [FDRep.character, hρ, map_smul, LinearMap.trace_id,
    show Module.finrank k V = 1 by rw [taftToFDRep_finrank_eq, taftCharFiniteHopfModule_finrank],
    Nat.cast_one, smul_eq_mul, mul_one]

/-- Character formula for `(taftToFDRep hq).obj (taftRegularFiniteHopfModule hq)`. -/
theorem taftToFDRep_char_taftRegular (i : ZMod n) :
    ((taftToFDRep hq).obj (taftRegularFiniteHopfModule hq)).character (Multiplicative.ofAdd i) =
      if i = 0 then (n ^ 2 : k) else 0 := by
  let M := taftRegularFiniteHopfModule hq
  let e : (taftToFDRep hq).obj M ≃ₗ[k] TaftHopf k n q hq :=
    (LinearEquiv.refl k _).trans
      ((resFiniteHopfModuleEquiv (TaftHopf.groupInclBialgHom (hq := hq)).toAlgHom M).trans
        (taftRegularLinearEquiv hq))
  let b : Module.Basis (ZMod n × Fin n) k ((taftToFDRep hq).obj M) := TaftHopf.basis.map e.symm
  have hb_apply (p : ZMod n × Fin n) :
      ((taftToFDRep hq).obj M).ρ (Multiplicative.ofAdd i) (b p) = b (p.1 + i, p.2) := by
    apply e.injective
    have hL : e (((taftToFDRep hq).obj M).ρ (Multiplicative.ofAdd i) (b p)) =
        TaftHopf.groupInclBialgHom (hq := hq)
          (MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k)) *
          TaftHopf.basisElem p.1 p.2 := by
      have hbp : b p = e.symm (TaftHopf.basisElem p.1 p.2) := by
        rw [Module.Basis.map_apply, TaftHopf.basis_apply]
      rw [hbp]
      change taftRegularLinearEquiv hq (TaftHopf.groupInclBialgHom (hq := hq)
          (MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k)) •
          (taftRegularLinearEquiv hq).symm (TaftHopf.basisElem p.1 p.2)) = _
      rw [taftRegularLinearEquiv_apply, map_smul, ← taftRegularLinearEquiv_apply,
        LinearEquiv.apply_symm_apply, smul_eq_mul]
    have hR : e (b (p.1 + i, p.2)) = TaftHopf.basisElem (p.1 + i) p.2 := by simp [b, e]
    rw [hL, hR, TaftHopf.groupInclBialgHom_single, one_smul, TaftHopf.basisElem_mul_basisElem,
      dite_eq_left (by simp [p.2.isLt])]
    simp [add_comm]
  rw [FDRep.character, LinearMap.trace_eq_matrix_trace k b]
  change ∑ p : ZMod n × Fin n, LinearMap.toMatrix b b
      (((taftToFDRep hq).obj M).ρ (Multiplicative.ofAdd i)) p p = _
  simp only [LinearMap.toMatrix_apply, hb_apply, b.repr_self]
  by_cases hi : i = 0
  · subst hi
    simp only [add_zero, Finsupp.single_eq_same, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : (p.1 + i, p.2) ≠ p := fun h ↦ hi (by simpa using (Prod.mk.inj h).1)
    simp [hne]

end TaftFDRepBridge

section NicholsZMod2Bridge

/-- Canonical `R`-bialgebra inclusion `R[Multiplicative (ZMod 2)] →ₐc[R] NicholsHopf R m`
sending the generator `ofAdd 1` to the group-like involution `NicholsHopf.g`. -/
def nicholsGroupInclBialgHom (R : Type u) [CommRing R] (m : ℕ) :
    MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐc[R] NicholsHopf R m :=
  BialgHom.ofAlgHom
    (MonoidAlgebra.lift R (NicholsHopf R m) (Multiplicative (ZMod 2))
      { toFun := fun t ↦ if Multiplicative.toAdd t = 0 then 1 else NicholsHopf.g
        map_one' := by simp
        map_mul' := fun t₁ t₂ ↦ by
          have ha : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases ha (Multiplicative.toAdd t₁) with h1 | h1 <;>
            rcases ha (Multiplicative.toAdd t₂) with h2 | h2 <;>
            simp [toAdd_mul, h1, h2, show (1 + 1 : ZMod 2) = 0 by decide] })
    (by
      apply MonoidAlgebra.algHom_ext
      · intro t; have ht : t = 1 ∨ t = Multiplicative.ofAdd 1 := by revert t; decide
        rcases ht with rfl | rfl <;> simp
      · ext)
    (by
      apply MonoidAlgebra.algHom_ext
      · intro t; have ht : t = 1 ∨ t = Multiplicative.ofAdd 1 := by revert t; decide
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, MonoidAlgebra.comul_single,
          MonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk, OneHom.coe_mk]
        rcases ht with rfl | rfl
        · simp [Algebra.TensorProduct.one_def]
        · simp [NicholsHopf.comul_g]
      · ext)

/-- Evaluation of `nicholsGroupInclBialgHom` on `MonoidAlgebra.single (Multiplicative.ofAdd i) r`.
-/
@[simp]
theorem nicholsGroupInclBialgHom_single (R : Type u) [CommRing R] (m : ℕ) (i : ZMod 2) (r : R) :
    nicholsGroupInclBialgHom R m (MonoidAlgebra.single (Multiplicative.ofAdd i) r) =
      r • if i = 0 then (1 : NicholsHopf R m) else NicholsHopf.g := by
  change (MonoidAlgebra.lift R (NicholsHopf R m) (Multiplicative (ZMod 2)) _)
      (MonoidAlgebra.single (Multiplicative.ofAdd i) r) = _
  simp

private theorem nicholsGroupProj_hG (R : Type u) [CommRing R] :
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R) *
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R) = 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
    show (1 : ZMod 2) + 1 = 0 by decide]
  exact (MonoidAlgebra.one_def).symm

/-- Canonical `R`-bialgebra projection `NicholsHopf R m →ₐc[R] R[Multiplicative (ZMod 2)]`
sending `g ↦ single (ofAdd 1) 1` and `x i ↦ 0`. -/
def nicholsGroupProjBialgHom (R : Type u) [CommRing R] (m : ℕ) :
    NicholsHopf R m →ₐc[R] MonoidAlgebra R (Multiplicative (ZMod 2)) :=
  BialgHom.ofAlgHom
    (NicholsHopf.liftAlgHom
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R))
      (fun _ ↦ 0) (nicholsGroupProj_hG R)
      (fun _ ↦ mul_zero _) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (NicholsHopf.algHom_ext (by simp) (fun _ ↦ by simp))
    (NicholsHopf.algHom_ext (by simp [Algebra.TensorProduct.map_tmul]) (fun _ ↦ by simp))

/-- `nicholsGroupProjBialgHom` sends `NicholsHopf.g` to `single (ofAdd 1) 1`. -/
@[simp]
theorem nicholsGroupProjBialgHom_g (R : Type u) [CommRing R] (m : ℕ) :
    nicholsGroupProjBialgHom R m (NicholsHopf.g : NicholsHopf R m) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R) :=
  NicholsHopf.liftAlgHom_g _ _ (nicholsGroupProj_hG R)
    (fun _ ↦ mul_zero _) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- `nicholsGroupProjBialgHom` annihilates every `NicholsHopf.x i`. -/
@[simp]
theorem nicholsGroupProjBialgHom_x (R : Type u) [CommRing R] (m : ℕ) (i : Fin m) :
    nicholsGroupProjBialgHom R m (NicholsHopf.x i : NicholsHopf R m) = 0 :=
  NicholsHopf.liftAlgHom_x _ _ (nicholsGroupProj_hG R)
    (fun _ ↦ mul_zero _) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp) i

/-- `nicholsGroupProjBialgHom` evaluates `NicholsHopf.basisElem b S`. -/
@[simp]
theorem nicholsGroupProjBialgHom_basisElem (R : Type u) [CommRing R] (m : ℕ)
    (b : Bool) (S : Finset (Fin m)) :
    nicholsGroupProjBialgHom R m (NicholsHopf.basisElem b S : NicholsHopf R m) =
      if S = ∅ then
        if b then MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R) else 1
      else 0 := by
  rw [NicholsHopf.basisElem_eq_mul_listProd, map_mul]
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp only [Finset.sort_empty, List.map_nil, List.prod_nil, ↓reduceIte]; cases b <;> simp
  · have hS : S ≠ ∅ := Finset.Nonempty.ne_empty ⟨i, hi⟩
    have hzero : ((S.sort (· ≤ ·)).map
        (fun j : Fin m ↦ nicholsGroupProjBialgHom R m (NicholsHopf.x j))).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨i, (Finset.mem_sort (· ≤ ·)).2 hi,
        nicholsGroupProjBialgHom_x R m i⟩)
    have hmap : nicholsGroupProjBialgHom R m ((S.sort (· ≤ ·)).map NicholsHopf.x).prod = 0 := by
      simpa only [map_list_prod, List.map_map, Function.comp_def] using hzero
    rw [hmap, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]

/-- `nicholsGroupProjBialgHom` retracts `nicholsGroupInclBialgHom`. -/
@[simp]
theorem nicholsGroupProjBialgHom_comp_nicholsGroupInclBialgHom (R : Type u) [CommRing R] (m : ℕ) :
    (nicholsGroupProjBialgHom R m).comp (nicholsGroupInclBialgHom R m) =
      BialgHom.id R (MonoidAlgebra R (Multiplicative (ZMod 2))) := by
  apply MonoidAlgebra.bialgHom_ext
  · intro t
    have ht : t = 1 ∨ t = Multiplicative.ofAdd 1 := by revert t; decide
    rcases ht with rfl | rfl
    · rw [← MonoidAlgebra.one_def]; simp
    · simp
  · ext

/-- Pullback functor from finite `NicholsHopf k m`-modules to `FDRep k (Multiplicative (ZMod 2))`
via the group-like inclusion `nicholsGroupInclBialgHom`. -/
abbrev nicholsToFDRep (k : Type u) [Field k] (m : ℕ) :
    FiniteHopfModuleCat k (NicholsHopf k m) ⥤ FDRep k (Multiplicative (ZMod 2)) :=
  resBialgFiniteHopfModule (nicholsGroupInclBialgHom k m) ⋙ toFDRep k (Multiplicative (ZMod 2))

/-- Inflation functor from `FDRep k (Multiplicative (ZMod 2))` to
`FiniteHopfModuleCat k (NicholsHopf k m)` via `nicholsGroupProjBialgHom`. -/
abbrev fdRepToNichols (k : Type u) [Field k] (m : ℕ) :
    FDRep k (Multiplicative (ZMod 2)) ⥤ FiniteHopfModuleCat k (NicholsHopf k m) :=
  ofFDRep k (Multiplicative (ZMod 2)) ⋙ resBialgFiniteHopfModule (nicholsGroupProjBialgHom k m)

/-- Round-trip retraction natural isomorphism
`fdRepToNichols k m ⋙ nicholsToFDRep k m ≅ 𝟭 (FDRep k (Multiplicative (ZMod 2)))`. -/
def nicholsToFDRepCompFdRepToNicholsIso (k : Type u) [Field k] (m : ℕ) :
    fdRepToNichols k m ⋙ nicholsToFDRep k m ≅ 𝟭 (FDRep k (Multiplicative (ZMod 2))) :=
  NatIso.ofComponents
    (fun V ↦ Action.mkIso
      ((resBialgEquiv (nicholsGroupInclBialgHom k m) _).trans
        ((resBialgEquiv (nicholsGroupProjBialgHom k m) _).trans
          (FDRep.ofFDRepLinearEquiv V))).toFGModuleCatIso
      fun t ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective t
        have hi : i = 0 ∨ i = 1 := by revert i; decide
        change FDRep.ofFDRepLinearEquiv V
            ((nicholsGroupInclBialgHom k m
              (MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k))) • x.val).val =
          V.ρ (Multiplicative.ofAdd i) (FDRep.ofFDRepLinearEquiv V x.val.val)
        rw [nicholsGroupInclBialgHom_single, one_smul]
        rcases hi with rfl | rfl
        · simp [one_smul]
        · change FDRep.ofFDRepLinearEquiv V
              (nicholsGroupProjBialgHom k m (NicholsHopf.g : NicholsHopf k m) • x.val.val) = _
          rw [nicholsGroupProjBialgHom_g]
          exact FDRep.ofFDRepLinearEquiv_single_smul V (Multiplicative.ofAdd 1) x.val.val)
    fun f ↦ by
      ext x
      exact ofFDRepLinearEquiv_ofFDRep_map_apply f x.val.val

/-- Group-like character of `nicholsRegularFiniteHopfModule k m` under `nicholsToFDRep k m`. -/
theorem nicholsToFDRep_char_regular (k : Type u) [Field k] (m : ℕ) (i : ZMod 2) :
    ((nicholsToFDRep k m).obj (nicholsRegularFiniteHopfModule k m)).character
        (Multiplicative.ofAdd i) =
      if i = 0 then (2 ^ (m + 1) : k) else 0 := by
  let M := nicholsRegularFiniteHopfModule k m
  let e : (nicholsToFDRep k m).obj M ≃ₗ[k] NicholsHopf k m :=
    (LinearEquiv.refl k _).trans
      ((resFiniteHopfModuleEquiv (nicholsGroupInclBialgHom k m).toAlgHom M).trans
        (nicholsRegularLinearEquiv k m))
  let b : Module.Basis (Bool × Finset (Fin m)) k ((nicholsToFDRep k m).obj M) :=
    NicholsHopf.basis.map e.symm
  have hb_apply (p : Bool × Finset (Fin m)) :
      ((nicholsToFDRep k m).obj M).ρ (Multiplicative.ofAdd i) (b p) =
        b (if i = 0 then p.1 else !p.1, p.2) := by
    apply e.injective
    have hL : e (((nicholsToFDRep k m).obj M).ρ (Multiplicative.ofAdd i) (b p)) =
        nicholsGroupInclBialgHom k m (MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k)) *
          NicholsHopf.basisElem p.1 p.2 := by
      have hbp : b p = e.symm (NicholsHopf.basisElem p.1 p.2) := by
        rw [Module.Basis.map_apply, NicholsHopf.basis_apply]
      rw [hbp]
      change nicholsRegularLinearEquiv k m (nicholsGroupInclBialgHom k m
          (MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k)) •
          (nicholsRegularLinearEquiv k m).symm (NicholsHopf.basisElem p.1 p.2)) = _
      rw [nicholsRegularLinearEquiv_apply, map_smul, ← nicholsRegularLinearEquiv_apply,
        LinearEquiv.apply_symm_apply, smul_eq_mul]
    have hR : e (b (if i = 0 then p.1 else !p.1, p.2)) =
        NicholsHopf.basisElem (if i = 0 then p.1 else !p.1) p.2 := by simp [b, e]
    rw [hL, hR, nicholsGroupInclBialgHom_single, one_smul]
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, NicholsHopf.g_mul_basisElem]
  rw [FDRep.character, LinearMap.trace_eq_matrix_trace k b]
  change ∑ p : Bool × Finset (Fin m), LinearMap.toMatrix b b
      (((nicholsToFDRep k m).obj M).ρ (Multiplicative.ofAdd i)) p p = _
  simp only [LinearMap.toMatrix_apply, hb_apply, b.repr_self]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, Prod.mk.eta, Finsupp.single_eq_same, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : ((!p.1), p.2) ≠ p := fun h ↦ by
      have hb : (!p.1) = p.1 := congrArg Prod.fst h; cases hp : p.1 <;> simp [hp] at hb
    simp [hne]

end NicholsZMod2Bridge

/-! ### 3. Left-Dual and Internal-`Hom` Intertwining between `FiniteHopfModuleCat` and `FDRep` -/

section LeftDualFDRepIntertwine

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- Inverse antipode on group elements: `S⁻¹(single g 1) = single g⁻¹ 1`. -/
@[scoped simp]
theorem monoidAlgebra_inverseAntipode_single_one
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G])) (g : G) :
    TauCeti.HopfAlgebra.inverseAntipode hS (MonoidAlgebra.single g (1 : k)) =
      MonoidAlgebra.single g⁻¹ (1 : k) := by
  have happ : HopfAlgebra.antipode k (MonoidAlgebra.single g⁻¹ (1 : k)) =
      MonoidAlgebra.single g (1 : k) := by
    rw [MonoidAlgebra.antipode_single, inv_inv, HopfAlgebra.antipode_one]
  calc TauCeti.HopfAlgebra.inverseAntipode hS (MonoidAlgebra.single g (1 : k))
      = TauCeti.HopfAlgebra.inverseAntipode hS
          (HopfAlgebra.antipode k (MonoidAlgebra.single g⁻¹ (1 : k))) := by rw [happ]
    _ = MonoidAlgebra.single g⁻¹ (1 : k) := TauCeti.HopfAlgebra.inverseAntipode_antipode hS _

/-- Inverse antipode on group-algebra basis elements: `S⁻¹(single g r) = single g⁻¹ r`. -/
theorem monoidAlgebra_inverseAntipode_single
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G])) (g : G) (r : k) :
    TauCeti.HopfAlgebra.inverseAntipode hS (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g⁻¹ r := by
  have hsingle : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : k) := by
    simp [MonoidAlgebra.smul_single]
  rw [hsingle, map_smul, monoidAlgebra_inverseAntipode_single_one]
  simp [MonoidAlgebra.smul_single]

/-- Canonical isomorphism `(toFDRep k G).obj (leftDual hS M) ≅ ᘁ((toFDRep k G).obj M)` in
`FDRep k G`, realized on underlying spaces by `leftDualToDualLinearEquiv hS M`. -/
@[expose]
def toFDRepLeftDualIso
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M : FiniteHopfModuleCat k k[G]) :
    (toFDRep k G).obj (leftDual hS M) ≅ ᘁ((toFDRep k G).obj M) :=
  Action.mkIso (leftDualToDualLinearEquiv hS M).toFGModuleCatIso fun g ↦
    FGModuleCat.hom_ext <| LinearMap.ext fun (φ : leftDual hS M) ↦ by
      have hρ : ((ᘁ((toFDRep k G).obj M) : FDRep k G).ρ g) =
          Representation.dual ((toFDRep k G).obj M).ρ g :=
        FDRep.leftDual_ρ ((toFDRep k G).obj M) g
      change (leftDualToDualLinearEquiv hS M (MonoidAlgebra.single g (1 : k) • φ) :
          Module.Dual k M) =
        ((ᘁ((toFDRep k G).obj M) : FDRep k G).ρ g) (leftDualToDualLinearEquiv hS M φ)
      rw [hρ]
      refine LinearMap.ext fun (m : M) ↦ ?_
      rw [leftDualToDualLinearEquiv_smul_apply, monoidAlgebra_inverseAntipode_single_one]
      rfl

/-- Forward evaluation of `toFDRepLeftDualIso`. -/
theorem toFDRepLeftDualIso_hom_apply
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M : FiniteHopfModuleCat k k[G]) (φ : (toFDRep k G).obj (leftDual hS M)) :
    (toFDRepLeftDualIso hS M).hom.hom.hom.hom φ =
      leftDualToDualLinearEquiv hS M (φ : leftDual hS M) :=
  rfl

/-- Inverse evaluation of `toFDRepLeftDualIso`. -/
theorem toFDRepLeftDualIso_inv_apply
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M : FiniteHopfModuleCat k k[G]) (ψ : (ᘁ((toFDRep k G).obj M) : FDRep k G)) :
    (toFDRepLeftDualIso hS M).inv.hom.hom.hom ψ =
      (leftDualToDualLinearEquiv hS M).symm (show Module.Dual k M from ψ) :=
  rfl

/-- Canonical isomorphism `leftDual hS ((ofFDRep k G).obj V) ≅ (ofFDRep k G).obj (ᘁV)` in
`FiniteHopfModuleCat k k[G]`. -/
@[expose]
def ofFDRepLeftDualIso
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (V : FDRep k G) :
    leftDual hS ((ofFDRep k G).obj V) ≅ (ofFDRep k G).obj (ᘁV) :=
  let e : leftDual hS ((ofFDRep k G).obj V) ≃ₗ[k] (ofFDRep k G).obj (ᘁV) :=
    (leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V)).trans <|
      (FDRep.ofFDRepLinearEquiv V).symm.dualMap.trans (FDRep.ofFDRepLinearEquiv (ᘁV)).symm
  LinearEquiv.toFiniteHopfModuleCatIso
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun r φ ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [add_smul, map_add, ha, hb]
        | single g c =>
          have hsingle : MonoidAlgebra.single g c =
              algebraMap k k[G] c * MonoidAlgebra.single g (1 : k) := by
            simp [Algebra.algebraMap_eq_smul_one]
          rw [hsingle, mul_smul, algebraMap_smul, map_smul, RingHom.id_apply, mul_smul,
            algebraMap_smul]
          congr 1
          apply (FDRep.ofFDRepLinearEquiv (ᘁV)).injective
          have hL : (FDRep.ofFDRepLinearEquiv (ᘁV) (e (MonoidAlgebra.single g (1 : k) • φ)) :
              Module.Dual k V) = (FDRep.ofFDRepLinearEquiv V).symm.dualMap
                (leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V)
                  (MonoidAlgebra.single g (1 : k) • φ)) :=
            (FDRep.ofFDRepLinearEquiv (ᘁV)).apply_symm_apply _
          have hR : (FDRep.ofFDRepLinearEquiv (ᘁV) (MonoidAlgebra.single g (1 : k) • e φ) :
              Module.Dual k V) = ((ᘁV).ρ g) ((FDRep.ofFDRepLinearEquiv V).symm.dualMap
                (leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V) φ)) := by
            rw [FDRep.ofFDRepLinearEquiv_single_smul]
            exact congrArg ((ᘁV).ρ g) ((FDRep.ofFDRepLinearEquiv (ᘁV)).apply_symm_apply _)
          change (FDRep.ofFDRepLinearEquiv (ᘁV) (e (MonoidAlgebra.single g (1 : k) • φ)) :
              Module.Dual k V) = (FDRep.ofFDRepLinearEquiv (ᘁV)
                (MonoidAlgebra.single g (1 : k) • e φ) : Module.Dual k V)
          rw [hL, hR]
          refine LinearMap.ext fun (v : V) ↦ ?_
          rw [LinearEquiv.dualMap_apply, leftDualToDualLinearEquiv_smul_apply,
            monoidAlgebra_inverseAntipode_single_one, FDRep.leftDual_ρ, Representation.dual_apply]
          change (leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V) φ)
              (MonoidAlgebra.single g⁻¹ (1 : k) • (FDRep.ofFDRepLinearEquiv V).symm v) =
            ((FDRep.ofFDRepLinearEquiv V).symm.dualMap
              (leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V) φ)) (V.ρ g⁻¹ v)
          rw [LinearEquiv.dualMap_apply, ← FDRep.ofFDRepLinearEquiv_symm_ρ_apply] }

/-- Elementwise action of `(ofFDRepLeftDualIso hS V).hom` under `FDRep.ofFDRepLinearEquiv`. -/
theorem ofFDRepLinearEquiv_ofFDRepLeftDualIso_hom_apply
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (V : FDRep k G) (φ : leftDual hS ((ofFDRep k G).obj V)) (v : V) :
    (show Module.Dual k V from
        FDRep.ofFDRepLinearEquiv (ᘁV) ((ofFDRepLeftDualIso hS V).hom.hom.hom φ)) v =
      leftDualEquiv k k[G] ((ofFDRep k G).obj V) hS φ ((FDRep.ofFDRepLinearEquiv V).symm v) := by
  dsimp only [ofFDRepLeftDualIso]; rw [LinearEquiv.toFiniteHopfModuleCatIso_hom_hom]
  have h1 : (show Module.Dual k V from FDRep.ofFDRepLinearEquiv (ᘁV)
      ((FDRep.ofFDRepLinearEquiv (ᘁV)).symm ((FDRep.ofFDRepLinearEquiv V).symm.dualMap
        (leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V) φ)))) =
      (FDRep.ofFDRepLinearEquiv V).symm.dualMap
        (leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V) φ) :=
    (FDRep.ofFDRepLinearEquiv (ᘁV)).apply_symm_apply _
  change (show Module.Dual k V from FDRep.ofFDRepLinearEquiv (ᘁV)
      ((FDRep.ofFDRepLinearEquiv (ᘁV)).symm ((FDRep.ofFDRepLinearEquiv V).symm.dualMap
        (leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V) φ)))) v = _
  rw [h1]; exact leftDualToDualLinearEquiv_apply hS _ φ _

/-- Elementwise action of `(ofFDRepLeftDualIso hS V).inv` under `leftDualEquiv`. -/
@[simp]
theorem leftDualEquiv_ofFDRepLeftDualIso_inv_apply
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (V : FDRep k G) (ψ : (ofFDRep k G).obj (ᘁV)) (x : (ofFDRep k G).obj V) :
    leftDualEquiv k k[G] ((ofFDRep k G).obj V) hS ((ofFDRepLeftDualIso hS V).inv.hom.hom ψ) x =
      (show Module.Dual k V from FDRep.ofFDRepLinearEquiv (ᘁV) ψ)
        (FDRep.ofFDRepLinearEquiv V x) := by
  dsimp only [ofFDRepLeftDualIso]
  rw [LinearEquiv.toFiniteHopfModuleCatIso_inv_hom, ← leftDualToDualLinearEquiv_apply]
  let d : Module.Dual k V := FDRep.ofFDRepLinearEquiv (ᘁV) ψ
  change leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V)
      ((leftDualToDualLinearEquiv hS ((ofFDRep k G).obj V)).symm
        ((FDRep.ofFDRepLinearEquiv V).symm.dualMap.symm d)) x = d (FDRep.ofFDRepLinearEquiv V x)
  rw [leftDualToDualLinearEquiv_symm_apply_apply, LinearEquiv.dualMap_symm,
    LinearEquiv.dualMap_apply, LinearEquiv.symm_symm]

/-- Under `monoidAlgebraRigidCategory k G`, `ofFDRepLeftDualIso` agrees with the inverse of
TauCeti's monoidal left-dual comparison `(ofFDRep k G).mapLeftDualIso V`. -/
theorem ofFDRepLeftDualIso_eq_mapLeftDualIso_symm (V : FDRep k G) :
    let := monoidAlgebraRigidCategory k G
    ofFDRepLeftDualIso MonoidAlgebra.antipode_bijective V =
      ((ofFDRep k G).mapLeftDualIso V).symm := by
  let := monoidAlgebraRigidCategory k G
  have hinv : (ofFDRepLeftDualIso MonoidAlgebra.antipode_bijective V).inv =
      ((ofFDRep k G).mapLeftDualIso V).hom := by
    refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun ψ ↦
      (leftDualEquiv k k[G] ((ofFDRep k G).obj V) MonoidAlgebra.antipode_bijective).injective
        (LinearMap.ext fun x ↦ ?_))
    rw [leftDualEquiv_ofFDRepLeftDualIso_inv_apply]
    exact (FDRep.leftDualEquiv_ofFDRep_mapLeftDualIso_hom_apply (k := k) (G := G) V ψ x).symm
  exact (Iso.symm_symm_eq _).symm.trans (congrArg Iso.symm (Iso.ext hinv))

private theorem fdRep_leftAdjointMate_hom {V W : FDRep k G} (f : V ⟶ W) :
    (ᘁf).hom.hom.hom = f.hom.hom.hom.dualMap := by
  have hact : (ᘁf).hom = ᘁ(f.hom) := by
    change ((λ_ (HasLeftDual.leftDual W)).inv ≫
        (η_ (HasLeftDual.leftDual V) V ▷ HasLeftDual.leftDual W) ≫
        ((HasLeftDual.leftDual V ◁ f) ▷ HasLeftDual.leftDual W) ≫
        (α_ (HasLeftDual.leftDual V) W (HasLeftDual.leftDual W)).hom ≫
        (HasLeftDual.leftDual V ◁ ε_ (HasLeftDual.leftDual W) W) ≫
        (ρ_ (HasLeftDual.leftDual V)).hom).hom =
      (λ_ (HasLeftDual.leftDual W.V)).inv ≫
        (η_ (HasLeftDual.leftDual V.V) V.V ▷ HasLeftDual.leftDual W.V) ≫
        ((HasLeftDual.leftDual V.V ◁ f.hom) ▷ HasLeftDual.leftDual W.V) ≫
        (α_ (HasLeftDual.leftDual V.V) W.V (HasLeftDual.leftDual W.V)).hom ≫
        (HasLeftDual.leftDual V.V ◁ ε_ (HasLeftDual.leftDual W.V) W.V) ≫
        (ρ_ (HasLeftDual.leftDual V.V)).hom
    simp only [Action.comp_hom, Action.leftUnitor_inv_hom, Action.rightUnitor_hom_hom,
      Action.associator_hom_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
      Action.leftCoevaluation_hom, Action.leftEvaluation_hom]
    rfl
  rw [hact]
  exact FGModuleCat.leftAdjointMate_hom f.hom

/-- Naturality of `toFDRepLeftDualIso` with respect to `leftDualMate`. -/
theorem toFDRepLeftDualIso_hom_naturality_leftDualMate
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    {M N : FiniteHopfModuleCat k k[G]} (f : M ⟶ N) :
    (toFDRep k G).map (leftDualMate hS f) ≫ (toFDRepLeftDualIso hS M).hom =
      (toFDRepLeftDualIso hS N).hom ≫ ᘁ((toFDRep k G).map f) := by
  refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun (φ : leftDual hS N) ↦ ?_))
  have hm := fdRep_leftAdjointMate_hom ((toFDRep k G).map f)
  change (leftDualToDualLinearEquiv hS M ((leftDualMate hS f).hom.hom φ) : Module.Dual k M) =
    (show Module.Dual k M from
      (ᘁ((toFDRep k G).map f)).hom.hom.hom (leftDualToDualLinearEquiv hS N φ))
  rw [hm]
  refine LinearMap.ext fun (m : M) ↦ ?_
  rw [leftDualToDualLinearEquiv_apply, leftDualEquiv_leftDualMate_apply]
  exact (leftDualToDualLinearEquiv_apply hS N φ (f.hom.hom m)).symm

/-- Naturality of `toFDRepLeftDualIso` with respect to categorical left adjoint mates `ᘁf`. -/
theorem toFDRepLeftDualIso_hom_naturality
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    {M N : FiniteHopfModuleCat k k[G]} (f : M ⟶ N) :
    let := rigidCategory hS
    (toFDRep k G).map (ᘁf) ≫ (toFDRepLeftDualIso hS M).hom =
      (toFDRepLeftDualIso hS N).hom ≫ ᘁ((toFDRep k G).map f) := by
  have h := leftDualMate_eq_leftAdjointMate hS f
  dsimp only at h ⊢; rw [← h]
  exact toFDRepLeftDualIso_hom_naturality_leftDualMate hS f

private theorem ofFDRep_map_hom_symm {V W : FDRep k G} (f : V ⟶ W) (m : V) :
    ((ofFDRep k G).map f).hom.hom ((FDRep.ofFDRepLinearEquiv V).symm m) =
      (FDRep.ofFDRepLinearEquiv W).symm (f.hom.hom.hom m) := by
  apply (FDRep.ofFDRepLinearEquiv W).injective
  rw [ofFDRepLinearEquiv_ofFDRep_map_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Naturality of `ofFDRepLeftDualIso` with respect to `leftDualMate`. -/
theorem ofFDRepLeftDualIso_hom_naturality_leftDualMate
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    {V W : FDRep k G} (f : V ⟶ W) :
    leftDualMate hS ((ofFDRep k G).map f) ≫ (ofFDRepLeftDualIso hS V).hom =
      (ofFDRepLeftDualIso hS W).hom ≫ (ofFDRep k G).map (ᘁf) := by
  refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  apply (FDRep.ofFDRepLinearEquiv (ᘁV)).injective
  have hm := fdRep_leftAdjointMate_hom f
  change (show Module.Dual k V from FDRep.ofFDRepLinearEquiv (ᘁV)
      ((ofFDRepLeftDualIso hS V).hom.hom.hom ((leftDualMate hS ((ofFDRep k G).map f)).hom.hom φ))) =
    (show Module.Dual k V from FDRep.ofFDRepLinearEquiv (ᘁV)
      (((ofFDRep k G).map (ᘁf)).hom.hom ((ofFDRepLeftDualIso hS W).hom.hom.hom φ)))
  refine LinearMap.ext fun (m : V) ↦ ?_
  rw [ofFDRepLinearEquiv_ofFDRepLeftDualIso_hom_apply, leftDualEquiv_leftDualMate_apply,
    ofFDRep_map_hom_symm, ofFDRepLinearEquiv_ofFDRep_map_apply]
  have hR : (show Module.Dual k V from (ᘁf).hom.hom.hom
      (FDRep.ofFDRepLinearEquiv (ᘁW) ((ofFDRepLeftDualIso hS W).hom.hom.hom φ))) m =
      (show Module.Dual k W from
        FDRep.ofFDRepLinearEquiv (ᘁW) ((ofFDRepLeftDualIso hS W).hom.hom.hom φ))
        (f.hom.hom.hom m) := by
    rw [hm]; rfl
  exact (ofFDRepLinearEquiv_ofFDRepLeftDualIso_hom_apply hS W φ (f.hom.hom.hom m)).symm.trans
    hR.symm

/-- Naturality of `ofFDRepLeftDualIso` with respect to categorical left adjoint mates `ᘁf`. -/
theorem ofFDRepLeftDualIso_hom_naturality
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    {V W : FDRep k G} (f : V ⟶ W) :
    let := rigidCategory hS;
    (ᘁ((ofFDRep k G).map f)) ≫ (ofFDRepLeftDualIso hS V).hom =
      (ofFDRepLeftDualIso hS W).hom ≫ (ofFDRep k G).map (ᘁf) := by
  have h := leftDualMate_eq_leftAdjointMate hS ((ofFDRep k G).map f)
  dsimp only at h ⊢; rw [← h]
  exact ofFDRepLeftDualIso_hom_naturality_leftDualMate hS f

/-- **Character inversion for left duals**:
`((toFDRep k G).obj (leftDual hS M)).character g = ((toFDRep k G).obj M).character g⁻¹`. -/
@[scoped simp]
theorem toFDRep_leftDual_character
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M : FiniteHopfModuleCat k k[G]) (g : G) :
    ((toFDRep k G).obj (leftDual hS M)).character g = ((toFDRep k G).obj M).character g⁻¹ := by
  refine (congrFun (FDRep.char_iso (toFDRepLeftDualIso hS M)) g).trans ?_
  rw [FDRep.character, FDRep.leftDual_ρ]
  exact Representation.char_dual ((toFDRep k G).obj M).ρ g

/-- Character inversion for `leftDual hS ((ofFDRep k G).obj V)`. -/
theorem ofFDRep_leftDual_character
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (V : FDRep k G) (g : G) :
    ((toFDRep k G).obj (leftDual hS ((ofFDRep k G).obj V))).character g = V.character g⁻¹ := by
  rw [toFDRep_leftDual_character, toFDRep_ofFDRep_character_eq]

/-- Internal-`Hom` comparison isomorphism in `FDRep k G`:
`(toFDRep k G).obj (M ⟶[FiniteHopfModuleCat k k[G]] N) ≅ (toFDRep M ⟶[FDRep k G] toFDRep N)`. -/
def toFDRepIhomIso
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M N : FiniteHopfModuleCat k k[G]) :
    let := monoidalClosedOfLeftDuals hS
    (toFDRep k G).obj (M ⟶[FiniteHopfModuleCat k k[G]] N) ≅
      ((toFDRep k G).obj M ⟶[FDRep k G] (toFDRep k G).obj N) :=
  let := monoidalClosedOfLeftDuals hS
  (toFDRep k G).mapIso (ihomObjIsoLeftDualTensor hS M N) ≪≫
    (Functor.Monoidal.μIso (toFDRep k G) (leftDual hS M) N).symm ≪≫
    tensorIso (toFDRepLeftDualIso hS M) (Iso.refl ((toFDRep k G).obj N)) ≪≫
    FDRep.leftDualTensorIsoIhom ((toFDRep k G).obj M) ((toFDRep k G).obj N)

/-- Internal-`Hom` comparison isomorphism in `FiniteHopfModuleCat k k[G]`:
`(ofFDRep k G).obj (V ⟶[FDRep k G] W) ≅ ((ofFDRep k G).obj V ⟶[FiniteHopfModuleCat k k[G]] _)`. -/
def ofFDRepIhomIso
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (V W : FDRep k G) :
    let := monoidalClosedOfLeftDuals hS
    (ofFDRep k G).obj (V ⟶[FDRep k G] W) ≅
      ((ofFDRep k G).obj V ⟶[FiniteHopfModuleCat k k[G]] (ofFDRep k G).obj W) :=
  let := monoidalClosedOfLeftDuals hS
  (ofFDRep k G).mapIso (FDRep.leftDualTensorIsoIhom V W).symm ≪≫
    (Functor.Monoidal.μIso (ofFDRep k G) (ᘁV) W).symm ≪≫
    tensorIso (ofFDRepLeftDualIso hS V).symm (Iso.refl ((ofFDRep k G).obj W)) ≪≫
    (ihomObjIsoLeftDualTensor hS ((ofFDRep k G).obj V) ((ofFDRep k G).obj W)).symm

/-- Character formula for the internal-`Hom` object `(M ⟶[FiniteHopfModuleCat k k[G]] N)` viewed
in `FDRep k G`: `char(M ⟶ N)(g) = char(M)(g⁻¹) * char(N)(g)`. -/
theorem toFDRep_ihom_character
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M N : FiniteHopfModuleCat k k[G]) (g : G) :
    let := monoidalClosedOfLeftDuals hS
    ((toFDRep k G).obj (M ⟶[FiniteHopfModuleCat k k[G]] N)).character g =
      ((toFDRep k G).obj M).character g⁻¹ * ((toFDRep k G).obj N).character g := by
  let := monoidalClosedOfLeftDuals hS
  exact (congrFun (FDRep.char_iso (toFDRepIhomIso hS M N)) g).trans
    (FDRep.char_ihom ((toFDRep k G).obj M) ((toFDRep k G).obj N) g)

/-- Dimension of `(toFDRep k G).obj (M ⟶[FiniteHopfModuleCat k k[G]] N)` equals
`Module.finrank k M * Module.finrank k N`. -/
theorem toFDRep_ihom_finrank
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M N : FiniteHopfModuleCat k k[G]) :
    let := monoidalClosedOfLeftDuals hS
    Module.finrank k ((toFDRep k G).obj (M ⟶[FiniteHopfModuleCat k k[G]] N)) =
      Module.finrank k M * Module.finrank k N := by
  let := monoidalClosedOfLeftDuals hS
  exact finrank_ihom_finiteHopfModule hS M N

private theorem toFDRepIhomIso_step2
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M : FiniteHopfModuleCat k k[G]) {N₁ N₂ : FiniteHopfModuleCat k k[G]} (f : N₁ ⟶ N₂) :
    (toFDRep k G).map (leftDual hS M ◁ f) ≫
        (Functor.Monoidal.μIso (toFDRep k G) (leftDual hS M) N₂).inv =
      (Functor.Monoidal.μIso (toFDRep k G) (leftDual hS M) N₁).inv ≫
        ((toFDRep k G).obj (leftDual hS M) ◁ (toFDRep k G).map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, Functor.Monoidal.μIso_hom,
    Functor.LaxMonoidal.μ_natural_right, ← Category.assoc, ← Functor.Monoidal.μIso_hom,
    Iso.inv_hom_id, Category.id_comp]

private theorem toFDRepIhomIso_step3
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M : FiniteHopfModuleCat k k[G]) {N₁ N₂ : FiniteHopfModuleCat k k[G]} (f : N₁ ⟶ N₂) :
    ((toFDRep k G).obj (leftDual hS M) ◁ (toFDRep k G).map f) ≫
        (tensorIso (toFDRepLeftDualIso hS M) (Iso.refl ((toFDRep k G).obj N₂))).hom =
      (tensorIso (toFDRepLeftDualIso hS M) (Iso.refl ((toFDRep k G).obj N₁))).hom ≫
        ((ᘁ((toFDRep k G).obj M)) ◁ (toFDRep k G).map f) := by
  simp only [tensorIso_hom, Iso.refl_hom, tensorHom_id]
  exact whisker_exchange (toFDRepLeftDualIso hS M).hom ((toFDRep k G).map f)

/-- Naturality of `toFDRepIhomIso` in the target finite Hopf module `N`. -/
theorem toFDRepIhomIso_naturality_right
    (hS : Function.Bijective (HopfAlgebra.antipode k : k[G] →ₗ[k] k[G]))
    (M : FiniteHopfModuleCat k k[G]) {N₁ N₂ : FiniteHopfModuleCat k k[G]} (f : N₁ ⟶ N₂) :
    let := monoidalClosedOfLeftDuals hS
    (toFDRep k G).map ((ihom M).map f) ≫ (toFDRepIhomIso hS M N₂).hom =
      (toFDRepIhomIso hS M N₁).hom ≫ (ihom ((toFDRep k G).obj M)).map ((toFDRep k G).map f) := by
  let := monoidalClosedOfLeftDuals hS; let := rigidCategory hS
  have h1 : (toFDRep k G).map ((ihom M).map f) ≫
      (toFDRep k G).map (ihomObjIsoLeftDualTensor hS M N₂).hom =
      (toFDRep k G).map (ihomObjIsoLeftDualTensor hS M N₁).hom ≫
        (toFDRep k G).map (leftDual hS M ◁ f) := by
    rw [← (toFDRep k G).map_comp, ← (toFDRep k G).map_comp,
      ihomObjIsoLeftDualTensor_def, ihomObjIsoLeftDualTensor_def]
    exact congrArg (toFDRep k G).map ((TauCeti.ihomIsoTensorLeft (ᘁM) M).hom.naturality f)
  have h2 := toFDRepIhomIso_step2 hS M f; have h3 := toFDRepIhomIso_step3 hS M f
  have h4 := FDRep.leftDualTensorIsoIhom_naturality_right ((toFDRep k G).obj M)
    ((toFDRep k G).map f)
  simp only [toFDRepIhomIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- Compatibility of `leftDualEvaluation` under `ofFDRep` and `ofFDRepLeftDualIso`. -/
theorem ofFDRep_leftDualEvaluation_compat (V : FDRep k G) (x : (ofFDRep k G).obj V)
    (φ : leftDual (MonoidAlgebra.antipode_bijective (k := k) (G := G)) ((ofFDRep k G).obj V)) :
    trivialEquiv k k[G]
        ((leftDualEvaluation (MonoidAlgebra.antipode_bijective (k := k) (G := G))
          ((ofFDRep k G).obj V)).hom.hom (tmul k k[G] x φ)) =
      (ε_ (ᘁV) V).hom.hom.hom
        (FDRep.ofFDRepLinearEquiv V x ⊗ₜ[k]
          (FDRep.ofFDRepLinearEquiv (ᘁV)
            ((ofFDRepLeftDualIso (MonoidAlgebra.antipode_bijective (k := k) (G := G))
              V).hom.hom.hom φ))) := by
  rw [leftDualEvaluation_tmul, LinearEquiv.apply_symm_apply, Action.leftEvaluation_hom]
  have hfg := FGModuleCat.leftEvaluation_apply V.V (FDRep.ofFDRepLinearEquiv V x)
    (FDRep.ofFDRepLinearEquiv (ᘁV)
      ((ofFDRepLeftDualIso (MonoidAlgebra.antipode_bijective (k := k) (G := G)) V).hom.hom.hom φ))
  have happ := ofFDRepLinearEquiv_ofFDRepLeftDualIso_hom_apply
    (MonoidAlgebra.antipode_bijective (k := k) (G := G)) V φ (FDRep.ofFDRepLinearEquiv V x)
  rw [LinearEquiv.symm_apply_apply] at happ
  exact happ.symm.trans hfg.symm

/-- **Required declaration 3**: Main left-dual and internal-`Hom` intertwining theorem between
`FiniteHopfModuleCat k k[G]` and `FDRep k G`. -/
theorem finiteHopfModule_leftDual_fdRep_intertwine :
    (∀ (M : FiniteHopfModuleCat k k[G]),
      Nonempty ((toFDRep k G).obj
          (leftDual (MonoidAlgebra.antipode_bijective (k := k) (G := G)) M) ≅
        ᘁ((toFDRep k G).obj M)) ∧
      (∀ g : G,
        ((toFDRep k G).obj
          (leftDual (MonoidAlgebra.antipode_bijective (k := k) (G := G)) M)).character g =
          ((toFDRep k G).obj M).character g⁻¹)) ∧
    (∀ (V : FDRep k G),
      Nonempty (leftDual (MonoidAlgebra.antipode_bijective (k := k) (G := G))
          ((ofFDRep k G).obj V) ≅
        (ofFDRep k G).obj (ᘁV)) ∧
      (∀ (x : (ofFDRep k G).obj V)
         (φ : leftDual (MonoidAlgebra.antipode_bijective (k := k) (G := G))
           ((ofFDRep k G).obj V)),
        trivialEquiv k k[G]
            ((leftDualEvaluation (MonoidAlgebra.antipode_bijective (k := k) (G := G))
              ((ofFDRep k G).obj V)).hom.hom (tmul k k[G] x φ)) =
          (ε_ (ᘁV) V).hom.hom.hom
            (FDRep.ofFDRepLinearEquiv V x ⊗ₜ[k]
              (FDRep.ofFDRepLinearEquiv (ᘁV)
                ((ofFDRepLeftDualIso (MonoidAlgebra.antipode_bijective (k := k) (G := G))
                  V).hom.hom.hom φ))))) ∧
    (∀ {M N : FiniteHopfModuleCat k k[G]} (f : M ⟶ N),
      (toFDRep k G).map (leftDualMate (MonoidAlgebra.antipode_bijective (k := k) (G := G)) f) ≫
          (toFDRepLeftDualIso (MonoidAlgebra.antipode_bijective (k := k) (G := G)) M).hom =
        (toFDRepLeftDualIso (MonoidAlgebra.antipode_bijective (k := k) (G := G)) N).hom ≫
          ᘁ((toFDRep k G).map f)) ∧
    (∀ {V W : FDRep k G} (f : V ⟶ W),
      leftDualMate (MonoidAlgebra.antipode_bijective (k := k) (G := G)) ((ofFDRep k G).map f) ≫
          (ofFDRepLeftDualIso (MonoidAlgebra.antipode_bijective (k := k) (G := G)) V).hom =
        (ofFDRepLeftDualIso (MonoidAlgebra.antipode_bijective (k := k) (G := G)) W).hom ≫
          (ofFDRep k G).map (ᘁf)) ∧
    (∀ (M N : FiniteHopfModuleCat k k[G]),
      let := monoidalClosedOfLeftDuals (MonoidAlgebra.antipode_bijective (k := k) (G := G))
      Nonempty ((toFDRep k G).obj (M ⟶[FiniteHopfModuleCat k k[G]] N) ≅
        ((toFDRep k G).obj M ⟶[FDRep k G] (toFDRep k G).obj N)) ∧
      (∀ g : G,
        ((toFDRep k G).obj (M ⟶[FiniteHopfModuleCat k k[G]] N)).character g =
          ((toFDRep k G).obj M).character g⁻¹ * ((toFDRep k G).obj N).character g) ∧
      Module.finrank k ((toFDRep k G).obj (M ⟶[FiniteHopfModuleCat k k[G]] N)) =
        Module.finrank k M * Module.finrank k N) :=
  ⟨fun M ↦ ⟨⟨toFDRepLeftDualIso _ M⟩, fun g ↦ toFDRep_leftDual_character _ M g⟩,
   fun V ↦ ⟨⟨ofFDRepLeftDualIso _ V⟩, fun x φ ↦ ofFDRep_leftDualEvaluation_compat V x φ⟩,
   fun f ↦ toFDRepLeftDualIso_hom_naturality_leftDualMate _ f,
   fun f ↦ ofFDRepLeftDualIso_hom_naturality_leftDualMate _ f,
   fun M N ↦
     let := monoidalClosedOfLeftDuals (MonoidAlgebra.antipode_bijective (k := k) (G := G))
     ⟨⟨toFDRepIhomIso _ M N⟩, fun g ↦ toFDRep_ihom_character _ M N g, toFDRep_ihom_finrank _ M N⟩⟩

end LeftDualFDRepIntertwine

/-! ### 4. Four-Dimensional Sweedler–Taft Rational Witness -/

section SweedlerTaftWitness

/-- **Required declaration 4**: Concrete 4-dimensional non-vacuity and separation witness over
`ℚ`, linking `TaftHopf ℚ 2 (-1) hq ≃ₐc[ℚ] SweedlerFour ℚ`, `taftRegularFiniteHopfModule hq`,
`leftDual`, `monoidalClosedOfLeftDuals` (`finrank = 4`, `leftDual finrank = 4`, `ihom finrank = 16`,
non-degenerate `leftDualEvaluation`, zigzag identities, non-involutive antipode), cyclic
`FDRep ℚ (Multiplicative (ZMod 2))` character separation of `taftCharFiniteHopfModule hq 0` vs `1`
via `ofFDRep`/`toFDRep`, and non-commutativity `x * g ≠ g * x`. -/
theorem sweedlerFourDimTaft_hopfModule_witness
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    let e := TaftHopf.sweedlerFourBialgEquiv hq
    let M := taftRegularFiniteHopfModule hq
    ∃ hS : Function.Bijective
        (HopfAlgebra.antipode ℚ : TaftHopf ℚ 2 (-1) hq →ₗ[ℚ] TaftHopf ℚ 2 (-1) hq),
      e (TaftHopf.g : TaftHopf ℚ 2 (-1) hq) = SweedlerFour.g ∧
      e (TaftHopf.x : TaftHopf ℚ 2 (-1) hq) = SweedlerFour.x ∧
      ((HopfAlgebra.antipode ℚ : TaftHopf ℚ 2 (-1) hq →ₗ[ℚ] TaftHopf ℚ 2 (-1) hq) ∘ₗ
        HopfAlgebra.antipode ℚ ≠ LinearMap.id) ∧
      Nontrivial M ∧
      Module.finrank ℚ M = 4 ∧
      Module.finrank ℚ (leftDual hS M) = 4 ∧
      (let := monoidalClosedOfLeftDuals hS;
        Module.finrank ℚ (M ⟶[FiniteHopfModuleCat ℚ (TaftHopf ℚ 2 (-1) hq)] M) = 16) ∧
      (∀ m : M, m ≠ 0 → ∃ φ : leftDual hS M,
        (leftDualEvaluation hS M).hom.hom (tmul ℚ (TaftHopf ℚ 2 (-1) hq) m φ) ≠ 0) ∧
      (∀ φ : leftDual hS M, φ ≠ 0 → ∃ m : M,
        (leftDualEvaluation hS M).hom.hom (tmul ℚ (TaftHopf ℚ 2 (-1) hq) m φ) ≠ 0) ∧
      leftDualEvaluation hS M ≠ 0 ∧
      ((leftDualCoevaluation hS M ▷ leftDual hS M) ≫
          (α_ (leftDual hS M) M (leftDual hS M)).hom ≫
          (leftDual hS M ◁ leftDualEvaluation hS M) =
        (λ_ (leftDual hS M)).hom ≫ (ρ_ (leftDual hS M)).inv) ∧
      ((M ◁ leftDualCoevaluation hS M) ≫
          (α_ M (leftDual hS M) M).inv ≫
          (leftDualEvaluation hS M ▷ M) =
        (ρ_ M).hom ≫ (λ_ M).inv) ∧
      ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 0)).character
        (Multiplicative.ofAdd 1) = 1 ∧
      ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 1)).character
        (Multiplicative.ofAdd 1) = -1 ∧
      ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 0)).character ≠
        ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 1)).character ∧
      IsEmpty ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 0) ≅
        (taftToFDRep hq).obj (taftCharFiniteHopfModule hq 1)) ∧
      IsEmpty ((fdRepToTaft hq).obj ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 0)) ≅
        (fdRepToTaft hq).obj ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 1))) ∧
      ((taftToFDRep hq).obj M).character 1 = 4 ∧
      ((taftToFDRep hq).obj M).character (Multiplicative.ofAdd 1) = 0 ∧
      (TaftHopf.x : TaftHopf ℚ 2 (-1) hq) * TaftHopf.g ≠ TaftHopf.g * TaftHopf.x := by
  intro e M
  have hS : Function.Bijective
      (HopfAlgebra.antipode ℚ : TaftHopf ℚ 2 (-1) hq →ₗ[ℚ] TaftHopf ℚ 2 (-1) hq) :=
    taftHopf_antipode_bijective hq
  have hS2 : ((HopfAlgebra.antipode ℚ : TaftHopf ℚ 2 (-1) hq →ₗ[ℚ] TaftHopf ℚ 2 (-1) hq) ∘ₗ
      HopfAlgebra.antipode ℚ ≠ LinearMap.id) := fun h ↦ by
    have hx := congrArg (fun a : TaftHopf ℚ 2 (-1) hq ↦ a.coeff (0, ⟨1, by decide⟩))
      (LinearMap.congr_fun h (TaftHopf.x : TaftHopf ℚ 2 (-1) hq))
    rw [LinearMap.comp_apply, TaftHopf.antipode_sq_x, neg_one_smul, LinearMap.id_apply,
      TaftHopf.neg_coeff, TaftHopf.x_eq_basisElem (by decide : 1 < 2),
      TaftHopf.basisElem_coeff_self] at hx
    norm_num at hx
  have hnt : Nontrivial M := (taftRegularEquiv hq).symm.injective.nontrivial
  have hm4 : Module.finrank ℚ M = 4 := by simpa [M] using taftRegularFiniteHopfModule_finrank hq
  have hihom16 : (let := monoidalClosedOfLeftDuals hS;
      Module.finrank ℚ (M ⟶[FiniteHopfModuleCat ℚ (TaftHopf ℚ 2 (-1) hq)] M) = 16) := by
    intro inst; have h := finrank_ihom_finiteHopfModule hS M M; dsimp only at h; rw [h, hm4]
  have hchar0 : ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 0)).character
      (Multiplicative.ofAdd 1) = 1 := by rw [taftToFDRep_char_taftChar]; simp
  have hchar1 : ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 1)).character
      (Multiplicative.ofAdd 1) = -1 := by
    rw [taftToFDRep_char_taftChar]; norm_num [show (1 : ZMod 2).val = 1 by decide]
  have hcharNe : ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 0)).character ≠
      ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 1)).character := fun h ↦ by
    have hv := congrFun h (Multiplicative.ofAdd 1); rw [hchar0, hchar1] at hv; norm_num at hv
  have hnonIsoTaft : IsEmpty
      ((fdRepToTaft hq).obj ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 0)) ≅
        (fdRepToTaft hq).obj ((taftToFDRep hq).obj (taftCharFiniteHopfModule hq 1))) :=
    ⟨fun iso ↦ hcharNe <| by
      have h := FDRep.char_iso ((taftToFDRep hq).mapIso iso)
      rwa [taftToFDRep_fdRepToTaft_character_eq, taftToFDRep_fdRepToTaft_character_eq] at h⟩
  have hreg1 : ((taftToFDRep hq).obj M).character 1 = 4 := by
    change ((taftToFDRep hq).obj M).character (Multiplicative.ofAdd (0 : ZMod 2)) = 4
    rw [taftToFDRep_char_taftRegular]; norm_num
  have hregG : ((taftToFDRep hq).obj M).character (Multiplicative.ofAdd 1) = 0 := by
    rw [taftToFDRep_char_taftRegular]; simp
  exact ⟨hS, TaftHopf.sweedlerFourBialgEquiv_g hq, TaftHopf.sweedlerFourBialgEquiv_x hq,
    hS2, hnt, hm4, by rw [leftDual_finrank_eq, hm4], hihom16,
    fun _ hm ↦ leftDualEvaluation_left_nondegenerate hS M hm,
    fun _ hφ ↦ leftDualEvaluation_right_nondegenerate hS M hφ,
    leftDualEvaluation_ne_zero hS M, leftDualEvaluation_coevaluation_zigzag_simp hS M,
    coevaluation_leftDualEvaluation_zigzag_simp hS M, hchar0, hchar1, hcharNe,
    ⟨fun iso ↦ hcharNe (FDRep.char_iso iso)⟩, hnonIsoTaft, hreg1, hregG,
    TaftHopf.x_mul_g_ne_g_mul_x_rat_two hq⟩

end SweedlerTaftWitness

end Algebra.FiniteHopfTaftNicholsInterop
