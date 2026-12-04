module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Basic

/-!
# Euler-Spliced Abelian Categories and Basic Injectives

This module constructs the ungraded abelian category `EulerSplicedModule R S` of quasi-coherent
Euler-spliced modules `(N, V, β : N → S⁻¹ R ⊗_ℚ V)` with `S`-torsion kernel and cokernel over a
commutative `ℚ`-algebra `R` and multiplicative submonoid `S : Submonoid R`, together with its
sphere unit `S⁰`, basic geometric/free injectives `f(V)`, and `S`-torsion skyscraper injectives
`(E, 0, 0)`.

All objects and morphisms are ungraded (matching ungraded commutative `ℚ`-algebras `R`), and all
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.EulerSplicedModule`: ungraded quasi-coherent
  Euler-spliced modules `(N, V, β)` over `(R, S)`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.EulerSplicedHom`: morphisms of Euler-spliced
  modules.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedSphere`: the sphere unit `S⁰`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedFreeInj`: basic geometric injective
  `f(V)`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedTorsion`: `S`-torsion skyscraper
  object.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedAbelian`: `Abelian` instance.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSpliced_mono_iff`,
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSpliced_epi_iff`,
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSpliced_shortExact_iff`: componentwise
  monomorphism, epimorphism, and short-exactness characterizations.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedFreeInj_injective`: `f(V)` is
  injective.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedTorsion_injective_of_extends`:
  `S`-torsion
  injectives.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

public section

/-! ### Section 1: Category and Abelian Structure of `EulerSplicedModule R S` -/

/-- An ungraded Euler-spliced quasi-coherent module over a commutative `ℚ`-algebra `R` and
multiplicative submonoid `S : Submonoid R`: a triple `(N, V, β)` consisting of an `R`-module `N`,
a `ℚ`-vector space `V`, and an `R`-linear splicing map `β : N → S⁻¹ R ⊗_ℚ V` whose kernel and
cokernel are `S`-torsion (equivalently `S⁻¹ β : S⁻¹ N ≃ S⁻¹ R ⊗_ℚ V`). -/
structure EulerSplicedModule (R : Type u) [CommRing R] [Algebra ℚ R] (S : Submonoid R) :
    Type (u + 1) where
  /-- The underlying Borel `R`-module `N`. -/
  borelMod : Type u
  [borelAddCommGroup : AddCommGroup borelMod]
  [borelModule : Module R borelMod]
  [borelRatModule : Module ℚ borelMod]
  [borelScalarTower : IsScalarTower ℚ R borelMod]
  /-- The geometric fixed-point `ℚ`-vector space `V`. -/
  geomFixed : Type u
  [geomAddCommGroup : AddCommGroup geomFixed]
  [geomModule : Module ℚ geomFixed]
  /-- The `R`-linear splicing map `β : N → S⁻¹ R ⊗_ℚ V`. -/
  splicing : borelMod →ₗ[R] (Localization S ⊗[ℚ] geomFixed)
  /-- Quasi-coherence (injectivity after inverting `S`): `ker β` is `S`-torsion. -/
  ker_torsion : ∀ x : borelMod, splicing x = 0 → ∃ s ∈ S, s • x = 0
  /-- Quasi-coherence (surjectivity after inverting `S`): `coker β` is `S`-torsion. -/
  coker_torsion : ∀ y : Localization S ⊗[ℚ] geomFixed,
    ∃ s ∈ S, ∃ x : borelMod, splicing x = s • y

attribute [instance] EulerSplicedModule.borelAddCommGroup EulerSplicedModule.borelModule
  EulerSplicedModule.borelRatModule EulerSplicedModule.borelScalarTower
  EulerSplicedModule.geomAddCommGroup EulerSplicedModule.geomModule

/-- A morphism of Euler-spliced modules `(f_N, f_V)` commuting with the splicing maps. -/
@[ext]
structure EulerSplicedHom {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    (X Y : EulerSplicedModule R S) : Type u where
  /-- The `R`-linear map on Borel modules `X.N →ₗ[R] Y.N`. -/
  borelHom : X.borelMod →ₗ[R] Y.borelMod
  /-- The `ℚ`-linear map on geometric fixed points `X.V →ₗ[ℚ] Y.V`. -/
  geomHom : X.geomFixed →ₗ[ℚ] Y.geomFixed
  /-- Commutativity with the splicing maps. -/
  comm : ∀ x : X.borelMod,
    Y.splicing (borelHom x) = LinearMap.lTensor (Localization S) geomHom (X.splicing x)

theorem lTensor_loc_smul {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V W : Type u} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (g : V →ₗ[ℚ] W) (r : R) (y : Localization S ⊗[ℚ] V) :
    LinearMap.lTensor (Localization S) g (r • y) = r • LinearMap.lTensor (Localization S) g y := by
  induction y using TensorProduct.inductionOn with
  | tmul t v =>
    change LinearMap.lTensor (Localization S) g ((r • t) ⊗ₜ[ℚ] v) = r • (t ⊗ₜ[ℚ] g v)
    simp [TensorProduct.smul_tmul']
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

/-- Left tensor product of a `ℚ`-linear map by `Localization S`, viewed as an `R`-linear map. -/
@[expose] noncomputable def lTensorR {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V W : Type u} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (g : V →ₗ[ℚ] W) : (Localization S ⊗[ℚ] V) →ₗ[R] (Localization S ⊗[ℚ] W) where
  toFun := LinearMap.lTensor (Localization S) g
  map_add' := map_add _
  map_smul' r y := lTensor_loc_smul g r y

theorem lTensorR_apply {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V W : Type u} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (g : V →ₗ[ℚ] W) (y : Localization S ⊗[ℚ] V) :
    lTensorR g y = LinearMap.lTensor (Localization S) g y := rfl

theorem eulerSpliced_comm_eq_comp {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X.borelMod →ₗ[R] Y.borelMod)
    (g : X.geomFixed →ₗ[ℚ] Y.geomFixed)
    (h : Y.splicing.comp f = (lTensorR g).comp X.splicing) (x : X.borelMod) :
    Y.splicing (f x) = LinearMap.lTensor (Localization S) g (X.splicing x) :=
  LinearMap.congr_fun h x

/-- Category structure on `EulerSplicedModule R S`. -/
instance instCategoryEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R} :
    Category.{u, u + 1} (EulerSplicedModule R S) where
  Hom X Y := EulerSplicedHom X Y
  id X := { borelHom := LinearMap.id, geomHom := LinearMap.id, comm := fun _ ↦ by simp }
  comp f g :=
    { borelHom := g.borelHom.comp f.borelHom, geomHom := g.geomHom.comp f.geomHom
      comm := fun x ↦ by simp only [LinearMap.comp_apply, g.comm, f.comm, LinearMap.lTensor_comp] }
  id_comp _ := by apply EulerSplicedHom.ext <;> rfl
  comp_id _ := by apply EulerSplicedHom.ext <;> rfl
  assoc _ _ _ := by apply EulerSplicedHom.ext <;> rfl

@[ext] theorem eulerSplicedHom_ext {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} {f g : X ⟶ Y}
    (hb : f.borelHom = g.borelHom) (hg : f.geomHom = g.geomHom) : f = g :=
  EulerSplicedHom.ext hb hg

@[simp] theorem eulerSpliced_id_borelHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X : EulerSplicedModule R S) : (𝟙 X : X ⟶ X).borelHom = LinearMap.id := rfl

@[simp] theorem eulerSpliced_id_geomHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X : EulerSplicedModule R S) : (𝟙 X : X ⟶ X).geomHom = LinearMap.id := rfl

@[simp] theorem eulerSpliced_comp_borelHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y Z : EulerSplicedModule R S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).borelHom = g.borelHom.comp f.borelHom := rfl

@[simp] theorem eulerSpliced_comp_geomHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y Z : EulerSplicedModule R S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).geomHom = g.geomHom.comp f.geomHom := rfl

/-- Componentwise additive commutative group structure on morphisms of Euler-spliced modules. -/
instance instAddCommGroupEulerSplicedHom {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    (X Y : EulerSplicedModule R S) : AddCommGroup (X ⟶ Y) :=
  let _ : Zero (X ⟶ Y) := ⟨{ borelHom := 0, geomHom := 0, comm := fun _ ↦ by simp }⟩
  let _ : Add (X ⟶ Y) := ⟨fun f g ↦
    { borelHom := f.borelHom + g.borelHom, geomHom := f.geomHom + g.geomHom
      comm := fun x ↦ by
        simp only [LinearMap.add_apply, map_add, f.comm, g.comm, LinearMap.lTensor_add] }⟩
  let _ : Neg (X ⟶ Y) := ⟨fun f ↦
    { borelHom := -f.borelHom, geomHom := -f.geomHom
      comm := fun x ↦ by
        simp only [LinearMap.neg_apply, map_neg, f.comm]
        rw [show LinearMap.lTensor (Localization S) (-f.geomHom) =
          -LinearMap.lTensor (Localization S) f.geomHom from by ext; simp]; rfl }⟩
  let _ : Sub (X ⟶ Y) := ⟨fun f g ↦
    { borelHom := f.borelHom - g.borelHom, geomHom := f.geomHom - g.geomHom
      comm := fun x ↦ by
        simp only [LinearMap.sub_apply, map_sub, f.comm, g.comm]
        rw [show LinearMap.lTensor (Localization S) (f.geomHom - g.geomHom) =
          LinearMap.lTensor (Localization S) f.geomHom -
            LinearMap.lTensor (Localization S) g.geomHom from by ext; simp]; rfl }⟩
  let _ : SMul ℕ (X ⟶ Y) := ⟨fun n f ↦
    { borelHom := n • f.borelHom, geomHom := n • f.geomHom
      comm := fun x ↦ by
        simp only [LinearMap.smul_apply, map_nsmul, f.comm]
        rw [show LinearMap.lTensor (Localization S) (n • f.geomHom) =
          n • LinearMap.lTensor (Localization S) f.geomHom from by
            ext t v; exact map_nsmul (TensorProduct.mk ℚ _ _ t) n (f.geomHom v)]; rfl }⟩
  let _ : SMul ℤ (X ⟶ Y) := ⟨fun n f ↦
    { borelHom := n • f.borelHom, geomHom := n • f.geomHom
      comm := fun x ↦ by
        simp only [LinearMap.smul_apply, map_zsmul, f.comm]
        rw [show LinearMap.lTensor (Localization S) (n • f.geomHom) =
          n • LinearMap.lTensor (Localization S) f.geomHom from by
            ext t v; exact map_zsmul (TensorProduct.mk ℚ _ _ t) n (f.geomHom v)]; rfl }⟩
  Function.Injective.addCommGroup (fun f : X ⟶ Y ↦ (f.borelHom, f.geomHom))
    (fun _ _ h ↦ eulerSplicedHom_ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem eulerSpliced_zero_borelHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X Y : EulerSplicedModule R S) : (0 : X ⟶ Y).borelHom = 0 := rfl

@[simp] theorem eulerSpliced_zero_geomHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X Y : EulerSplicedModule R S) : (0 : X ⟶ Y).geomHom = 0 := rfl

@[simp] theorem eulerSpliced_add_borelHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f g : X ⟶ Y) :
    (f + g).borelHom = f.borelHom + g.borelHom := rfl

@[simp] theorem eulerSpliced_add_geomHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f g : X ⟶ Y) :
    (f + g).geomHom = f.geomHom + g.geomHom := rfl

@[simp] theorem eulerSpliced_neg_borelHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f : X ⟶ Y) :
    (-f).borelHom = -f.borelHom := rfl

@[simp] theorem eulerSpliced_neg_geomHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f : X ⟶ Y) :
    (-f).geomHom = -f.geomHom := rfl

@[simp] theorem eulerSpliced_sub_borelHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f g : X ⟶ Y) :
    (f - g).borelHom = f.borelHom - g.borelHom := rfl

@[simp] theorem eulerSpliced_sub_geomHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f g : X ⟶ Y) :
    (f - g).geomHom = f.geomHom - g.geomHom := rfl

/-- Preadditive structure on `EulerSplicedModule R S`. -/
instance instPreadditiveEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : Preadditive (EulerSplicedModule R S) where
  add_comp _ _ _ _ _ _ := eulerSplicedHom_ext (by ext; simp) (by ext; simp)
  comp_add _ _ _ _ _ _ := eulerSplicedHom_ext (by ext; simp) (by ext; simp)

/-- The zero object `(0, 0, 0)` of `EulerSplicedModule R S`. -/
def eulerSplicedZeroObj (R : Type u) [CommRing R] [Algebra ℚ R] (S : Submonoid R) :
    EulerSplicedModule R S where
  borelMod := PUnit.{u + 1}
  geomFixed := PUnit.{u + 1}
  splicing := 0
  ker_torsion _ _ := ⟨1, S.one_mem, by simp⟩
  coker_torsion _ := ⟨1, S.one_mem, PUnit.unit, Subsingleton.elim _ _⟩

@[simp] theorem eulerSplicedZeroObj_splicing (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) : (eulerSplicedZeroObj R S).splicing = 0 := by
  unfold eulerSplicedZeroObj; rfl

/-- `EulerSplicedModule R S` has a zero object. -/
instance instHasZeroObjectEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : HasZeroObject (EulerSplicedModule R S) :=
  ⟨eulerSplicedZeroObj R S,
    fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ eulerSplicedHom_ext
      (LinearMap.ext fun x ↦ by cases x; exact map_zero f.borelHom)
      (LinearMap.ext fun x ↦ by cases x; exact map_zero f.geomHom)⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ eulerSplicedHom_ext
      (LinearMap.ext fun x ↦ by cases f.borelHom x; rfl)
      (LinearMap.ext fun x ↦ by cases f.geomHom x; rfl)⟩⟩⟩

private theorem lTensor_prod_eq {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V W : Type u} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    (∀ z : Localization S ⊗[ℚ] V, LinearMap.lTensor (Localization S) (LinearMap.fst ℚ V W)
      (LinearMap.lTensor (Localization S) (LinearMap.inl ℚ V W) z) = z) ∧
    (∀ z : Localization S ⊗[ℚ] W, LinearMap.lTensor (Localization S) (LinearMap.fst ℚ V W)
      (LinearMap.lTensor (Localization S) (LinearMap.inr ℚ V W) z) = 0) ∧
    (∀ z : Localization S ⊗[ℚ] V, LinearMap.lTensor (Localization S) (LinearMap.snd ℚ V W)
      (LinearMap.lTensor (Localization S) (LinearMap.inl ℚ V W) z) = 0) ∧
    (∀ z : Localization S ⊗[ℚ] W, LinearMap.lTensor (Localization S) (LinearMap.snd ℚ V W)
      (LinearMap.lTensor (Localization S) (LinearMap.inr ℚ V W) z) = z) ∧
    (∀ z : Localization S ⊗[ℚ] (V × W),
      LinearMap.lTensor (Localization S) (LinearMap.inl ℚ V W)
          (LinearMap.lTensor (Localization S) (LinearMap.fst ℚ V W) z) +
        LinearMap.lTensor (Localization S) (LinearMap.inr ℚ V W)
          (LinearMap.lTensor (Localization S) (LinearMap.snd ℚ V W) z) = z) :=
  ⟨fun z ↦ LinearMap.congr_fun (show (LinearMap.lTensor (Localization S) (LinearMap.fst ℚ V W)).comp
      (LinearMap.lTensor (Localization S) (LinearMap.inl ℚ V W)) = LinearMap.id from by
        ext; rfl) z,
   fun z ↦ LinearMap.congr_fun (show (LinearMap.lTensor (Localization S) (LinearMap.fst ℚ V W)).comp
      (LinearMap.lTensor (Localization S) (LinearMap.inr ℚ V W)) = 0 from by ext; simp) z,
   fun z ↦ LinearMap.congr_fun (show (LinearMap.lTensor (Localization S) (LinearMap.snd ℚ V W)).comp
      (LinearMap.lTensor (Localization S) (LinearMap.inl ℚ V W)) = 0 from by ext; simp) z,
   fun z ↦ LinearMap.congr_fun (show (LinearMap.lTensor (Localization S) (LinearMap.snd ℚ V W)).comp
      (LinearMap.lTensor (Localization S) (LinearMap.inr ℚ V W)) = LinearMap.id from by
        ext; rfl) z,
   fun z ↦ LinearMap.congr_fun (show (LinearMap.lTensor (Localization S) (LinearMap.inl ℚ V W)).comp
        (LinearMap.lTensor (Localization S) (LinearMap.fst ℚ V W)) +
      (LinearMap.lTensor (Localization S) (LinearMap.inr ℚ V W)).comp
        (LinearMap.lTensor (Localization S) (LinearMap.snd ℚ V W)) = LinearMap.id from
      TensorProduct.ext' fun t ⟨v, w⟩ ↦ by
        change t ⊗ₜ[ℚ] (v, (0 : W)) + t ⊗ₜ[ℚ] ((0 : V), w) = t ⊗ₜ[ℚ] (v, w)
        rw [← TensorProduct.tmul_add]; simp) z⟩

/-- Binary product / biproduct `(X.N × Y.N, X.V × Y.V, β_X ⊕ β_Y)` in `EulerSplicedModule R S`. -/
noncomputable def eulerSplicedProdObj {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    (X Y : EulerSplicedModule R S) : EulerSplicedModule R S where
  borelMod := X.borelMod × Y.borelMod
  geomFixed := X.geomFixed × Y.geomFixed
  splicing :=
    ((lTensorR (LinearMap.inl ℚ X.geomFixed Y.geomFixed)).comp X.splicing).comp
        (LinearMap.fst R X.borelMod Y.borelMod) +
      ((lTensorR (LinearMap.inr ℚ X.geomFixed Y.geomFixed)).comp Y.splicing).comp
        (LinearMap.snd R X.borelMod Y.borelMod)
  ker_torsion := fun ⟨x, y⟩ h ↦ by
    have hp := lTensor_prod_eq (S := S) (V := X.geomFixed) (W := Y.geomFixed)
    have hx0 : X.splicing x = 0 := by
      have := congrArg (LinearMap.lTensor (Localization S) (LinearMap.fst ℚ _ _)) h
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, lTensorR_apply, map_add, map_zero, hp.1, hp.2.1, add_zero] using this
    have hy0 : Y.splicing y = 0 := by
      have := congrArg (LinearMap.lTensor (Localization S) (LinearMap.snd ℚ _ _)) h
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, lTensorR_apply, map_add, map_zero, hp.2.2.1, hp.2.2.2.1,
        zero_add] using this
    obtain ⟨s₁, hs₁, hxs₁⟩ := X.ker_torsion x hx0
    obtain ⟨s₂, hs₂, hys₂⟩ := Y.ker_torsion y hy0
    exact ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, Prod.ext
      (by simp [mul_comm s₁ s₂, mul_smul, hxs₁]) (by simp [mul_smul, hys₂])⟩
  coker_torsion := fun z ↦ by
    have hp := lTensor_prod_eq (S := S) (V := X.geomFixed) (W := Y.geomFixed)
    obtain ⟨s₁, hs₁, x, hx⟩ := X.coker_torsion (lTensorR (LinearMap.fst ℚ _ _) z)
    obtain ⟨s₂, hs₂, y, hy⟩ := Y.coker_torsion (lTensorR (LinearMap.snd ℚ _ _) z)
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, (s₂ • x, s₁ • y), ?_⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      lTensorR_apply, map_smul, hx, hy, smul_smul, mul_comm s₂ s₁, ← smul_add, hp.2.2.2.2]

private noncomputable def eulerSplicedProdLimitCone {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X Y : EulerSplicedModule R S) : LimitCone (pair X Y) :=
  let hp := lTensor_prod_eq (S := S) (V := X.geomFixed) (W := Y.geomFixed)
  { cone := BinaryFan.mk (P := eulerSplicedProdObj X Y)
      { borelHom := LinearMap.fst R _ _, geomHom := LinearMap.fst ℚ _ _
        comm := fun ⟨x, y⟩ ↦ by
          change X.splicing x = LinearMap.lTensor (Localization S) (LinearMap.fst ℚ _ _)
            (LinearMap.lTensor (Localization S) (LinearMap.inl ℚ _ _) (X.splicing x) +
             LinearMap.lTensor (Localization S) (LinearMap.inr ℚ _ _) (Y.splicing y))
          rw [map_add, hp.1, hp.2.1, add_zero] }
      { borelHom := LinearMap.snd R _ _, geomHom := LinearMap.snd ℚ _ _
        comm := fun ⟨x, y⟩ ↦ by
          change Y.splicing y = LinearMap.lTensor (Localization S) (LinearMap.snd ℚ _ _)
            (LinearMap.lTensor (Localization S) (LinearMap.inl ℚ _ _) (X.splicing x) +
             LinearMap.lTensor (Localization S) (LinearMap.inr ℚ _ _) (Y.splicing y))
          rw [map_add, hp.2.2.1, hp.2.2.2.1, zero_add] }
    isLimit := BinaryFan.IsLimit.mk _
      (fun {W} f g ↦
        { borelHom := f.borelHom.prod g.borelHom, geomHom := f.geomHom.prod g.geomHom
          comm := fun w ↦ by
            change lTensorR (LinearMap.inl ℚ _ _) (X.splicing (f.borelHom w)) +
                lTensorR (LinearMap.inr ℚ _ _) (Y.splicing (g.borelHom w)) =
              LinearMap.lTensor (Localization S) (f.geomHom.prod g.geomHom) (W.splicing w)
            rw [lTensorR_apply, lTensorR_apply, f.comm, g.comm]
            exact LinearMap.congr_fun
              (show (LinearMap.lTensor (Localization S)
                  (LinearMap.inl ℚ X.geomFixed Y.geomFixed)).comp
                  (LinearMap.lTensor (Localization S) f.geomHom) +
                (LinearMap.lTensor (Localization S)
                  (LinearMap.inr ℚ X.geomFixed Y.geomFixed)).comp
                  (LinearMap.lTensor (Localization S) g.geomHom) =
                LinearMap.lTensor (Localization S) (f.geomHom.prod g.geomHom) from
                TensorProduct.ext' fun t v ↦ by
                  change t ⊗ₜ[ℚ] (f.geomHom v, 0) + t ⊗ₜ[ℚ] (0, g.geomHom v) =
                    t ⊗ₜ[ℚ] (f.geomHom v, g.geomHom v)
                  rw [← TensorProduct.tmul_add]; simp) (W.splicing w) })
      (fun _ _ ↦ eulerSplicedHom_ext rfl rfl) (fun _ _ ↦ eulerSplicedHom_ext rfl rfl)
      (fun _ _ _ hm₁ hm₂ ↦ eulerSplicedHom_ext
        (LinearMap.ext fun x ↦ Prod.ext
          (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hm₁) x)
          (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hm₂) x))
        (LinearMap.ext fun x ↦ Prod.ext
          (LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hm₁) x)
          (LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hm₂) x))) }

/-- `EulerSplicedModule R S` has binary products. -/
instance instHasBinaryProductsEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : HasBinaryProducts (EulerSplicedModule R S) where
  has_limit F :=
    have : HasLimit (pair (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩)) :=
      HasLimit.mk (eulerSplicedProdLimitCone _ _)
    hasLimit_of_iso (diagramIsoPair F).symm

/-- `EulerSplicedModule R S` has finite products. -/
instance instHasFiniteProductsEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : HasFiniteProducts (EulerSplicedModule R S) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- `EulerSplicedModule R S` has binary biproducts. -/
instance instHasBinaryBiproductsEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : HasBinaryBiproducts (EulerSplicedModule R S) :=
  HasBinaryBiproducts.of_hasBinaryProducts

private theorem lTensor_ker_eq_range {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V W : Type u} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] (g : V →ₗ[ℚ] W) :
    LinearMap.ker (LinearMap.lTensor (Localization S) g) =
      LinearMap.range (LinearMap.lTensor (Localization S) (LinearMap.ker g).subtype) :=
  LinearMap.exact_iff.mp (Module.Flat.lTensor_exact (Localization S)
    (LinearMap.exact_subtype_ker_map g))

private noncomputable def liftMonoMap {A : Type v} {M₁ M₂ M₃ : Type u} [CommRing A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (hf : Function.Injective f) (g : M₃ →ₗ[A] M₂)
    (hmem : ∀ x, g x ∈ LinearMap.range f) : M₃ →ₗ[A] M₁ where
  toFun x := (hmem x).choose
  map_add' x y := hf ((hmem (x + y)).choose_spec.trans (by
    rw [map_add, map_add, (hmem x).choose_spec, (hmem y).choose_spec]))
  map_smul' a x := hf ((hmem (a • x)).choose_spec.trans (by
    rw [RingHom.id_apply, map_smul, map_smul, (hmem x).choose_spec]))

private theorem liftMonoMap_spec {A : Type v} {M₁ M₂ M₃ : Type u} [CommRing A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (hf : Function.Injective f) (g : M₃ →ₗ[A] M₂)
    (hmem : ∀ x, g x ∈ LinearMap.range f) (x : M₃) : f (liftMonoMap f hf g hmem x) = g x :=
  (hmem x).choose_spec

private noncomputable def descEpiMap {A : Type v} {M₁ M₂ M₃ : Type u} [CommRing A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (hf : Function.Surjective f) (g : M₁ →ₗ[A] M₃)
    (hker : ∀ x, f x = 0 → g x = 0) : M₂ →ₗ[A] M₃ where
  toFun y := g (hf y).choose
  map_add' y₁ y₂ := by
    rw [← map_add]; apply sub_eq_zero.mp; rw [← map_sub]
    exact hker _ (by
      rw [map_sub, map_add, (hf _).choose_spec, (hf _).choose_spec, (hf _).choose_spec, sub_self])
  map_smul' a y := by
    rw [RingHom.id_apply, ← map_smul]; apply sub_eq_zero.mp; rw [← map_sub]
    exact hker _ (by rw [map_sub, map_smul, (hf _).choose_spec, (hf _).choose_spec, sub_self])

private theorem descEpiMap_spec {A : Type v} {M₁ M₂ M₃ : Type u} [CommRing A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (hf : Function.Surjective f) (g : M₁ →ₗ[A] M₃)
    (hker : ∀ x, f x = 0 → g x = 0) (x : M₁) : descEpiMap f hf g hker (f x) = g x := by
  change g (hf (f x)).choose = g x
  apply sub_eq_zero.mp; rw [← map_sub]
  exact hker _ (by rw [map_sub, (hf _).choose_spec, sub_self])

private theorem ker_splicing_mem {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y) (x : LinearMap.ker f.borelHom) :
    (X.splicing.comp (LinearMap.ker f.borelHom).subtype) x ∈
      LinearMap.range (lTensorR (S := S) (LinearMap.ker f.geomHom).subtype) := by
  have : X.splicing x.1 ∈
      LinearMap.range (LinearMap.lTensor (Localization S) (LinearMap.ker f.geomHom).subtype) := by
    rw [← lTensor_ker_eq_range, LinearMap.mem_ker, ← f.comm, LinearMap.mem_ker.mp x.2, map_zero]
  exact this

private noncomputable def kerSplicingMap {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y) :
    LinearMap.ker f.borelHom →ₗ[R] (Localization S ⊗[ℚ] LinearMap.ker f.geomHom) :=
  liftMonoMap (lTensorR (S := S) (LinearMap.ker f.geomHom).subtype)
    (Module.Flat.lTensor_preserves_injective_linearMap
      (LinearMap.ker f.geomHom).subtype Subtype.val_injective)
    (X.splicing.comp (LinearMap.ker f.borelHom).subtype) (ker_splicing_mem f)

private theorem kerSplicingMap_spec {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y) (x : LinearMap.ker f.borelHom) :
    LinearMap.lTensor (Localization S) (LinearMap.ker f.geomHom).subtype (kerSplicingMap f x) =
      X.splicing x.1 :=
  liftMonoMap_spec (lTensorR (S := S) (LinearMap.ker f.geomHom).subtype) _ _ (ker_splicing_mem f) x

/-- The kernel object `(ker f_N, ker f_V, β_X|_{ker f_N})` in `EulerSplicedModule R S`. -/
noncomputable def eulerSplicedKerObj {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f : X ⟶ Y) : EulerSplicedModule R S where
  borelMod := LinearMap.ker f.borelHom
  geomFixed := LinearMap.ker f.geomHom
  splicing := kerSplicingMap f
  ker_torsion := fun x hx ↦ by
    obtain ⟨s, hs, hsx⟩ := X.ker_torsion x.1 (by rw [← kerSplicingMap_spec f x, hx, map_zero])
    exact ⟨s, hs, Subtype.ext hsx⟩
  coker_torsion := fun y ↦ by
    let incl := LinearMap.lTensor (Localization S) (LinearMap.ker f.geomHom).subtype
    obtain ⟨s₁, hs₁, x, hx⟩ := X.coker_torsion (incl y)
    have hfx0 : Y.splicing (f.borelHom x) = 0 := by
      rw [f.comm, hx, lTensor_loc_smul]
      rw [show LinearMap.lTensor (Localization S) f.geomHom (incl y) = 0 from by
        rw [← LinearMap.mem_ker, lTensor_ker_eq_range]; exact ⟨y, rfl⟩, smul_zero]
    obtain ⟨s₂, hs₂, hs₂fx⟩ := Y.ker_torsion (f.borelHom x) hfx0
    have hmem : s₂ • x ∈ LinearMap.ker f.borelHom := by rw [LinearMap.mem_ker, map_smul, hs₂fx]
    refine ⟨s₂ * s₁, S.mul_mem hs₂ hs₁, ⟨s₂ • x, hmem⟩,
      Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.ker f.geomHom).subtype
        Subtype.val_injective ?_⟩
    change incl (kerSplicingMap f ⟨s₂ • x, hmem⟩) = incl ((s₂ * s₁) • y)
    rw [kerSplicingMap_spec, lTensor_loc_smul, map_smul, hx, smul_smul]

/-- The canonical kernel inclusion `eulerSplicedKerObj f ⟶ X`. -/
noncomputable def eulerSplicedKerIncl {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f : X ⟶ Y) :
    eulerSplicedKerObj f ⟶ X where
  borelHom := (LinearMap.ker f.borelHom).subtype
  geomHom := (LinearMap.ker f.geomHom).subtype
  comm x := (kerSplicingMap_spec f x).symm

/-- `EulerSplicedModule R S` has kernels. -/
instance instHasKernelsEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : HasKernels (EulerSplicedModule R S) where
  has_limit {X Y} f := HasLimit.mk
    { cone := KernelFork.ofι (eulerSplicedKerIncl f) (eulerSplicedHom_ext
        (LinearMap.ext fun (x : LinearMap.ker f.borelHom) ↦ LinearMap.mem_ker.mp x.2)
        (LinearMap.ext fun (x : LinearMap.ker f.geomHom) ↦ LinearMap.mem_ker.mp x.2))
      isLimit := KernelFork.IsLimit.ofι _ _
        (fun {W} g hg ↦
          have hgb : ∀ w, g.borelHom w ∈ LinearMap.ker f.borelHom := fun w ↦ by
            simpa using LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hg) w
          have hgg : ∀ w, g.geomHom w ∈ LinearMap.ker f.geomHom := fun w ↦ by
            simpa using LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hg) w
          { borelHom := LinearMap.codRestrict (LinearMap.ker f.borelHom) g.borelHom hgb
            geomHom := LinearMap.codRestrict (LinearMap.ker f.geomHom) g.geomHom hgg
            comm := fun w ↦ Module.Flat.lTensor_preserves_injective_linearMap
              (LinearMap.ker f.geomHom).subtype Subtype.val_injective (by
                change LinearMap.lTensor (Localization S) (LinearMap.ker f.geomHom).subtype
                    (kerSplicingMap f ⟨g.borelHom w, hgb w⟩) = _
                rw [kerSplicingMap_spec, g.comm]
                exact LinearMap.congr_fun (LinearMap.lTensor_comp (Localization S)
                  (LinearMap.ker f.geomHom).subtype
                  (LinearMap.codRestrict (LinearMap.ker f.geomHom) g.geomHom hgg))
                  (W.splicing w)) })
        (fun _ _ ↦ eulerSplicedHom_ext rfl rfl)
        (fun _ _ _ hm ↦ eulerSplicedHom_ext
          (LinearMap.ext fun w ↦
            Subtype.ext (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hm) w))
          (LinearMap.ext fun w ↦
            Subtype.ext (LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hm) w))) }

/-- The cokernel object `(coker f_N, coker f_V, β̄_Y)` in `EulerSplicedModule R S`. -/
noncomputable def eulerSplicedCokerObj {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f : X ⟶ Y) : EulerSplicedModule R S where
  borelMod := Y.borelMod ⧸ LinearMap.range f.borelHom
  geomFixed := Y.geomFixed ⧸ LinearMap.range f.geomHom
  splicing := Submodule.liftQ (LinearMap.range f.borelHom)
    ((lTensorR (LinearMap.range f.geomHom).mkQ).comp Y.splicing)
    (by
      intro y hy
      rcases hy with ⟨x, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, lTensorR_apply, f.comm]
      have hcomp : (LinearMap.lTensor (Localization S) (LinearMap.range f.geomHom).mkQ).comp
          (LinearMap.lTensor (Localization S) f.geomHom) = 0 := by
        ext t v
        change t ⊗ₜ[ℚ] Submodule.Quotient.mk (f.geomHom v) = 0
        rw [(Submodule.Quotient.mk_eq_zero (LinearMap.range f.geomHom)).mpr ⟨v, rfl⟩,
          TensorProduct.tmul_zero]
      exact LinearMap.congr_fun hcomp (X.splicing x))
  ker_torsion := fun q hq ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      have hex := Module.Flat.lTensor_exact (Localization S)
        (LinearMap.exact_map_mkQ_range f.geomHom)
      obtain ⟨z, hz⟩ : Y.splicing y ∈
          LinearMap.range (LinearMap.lTensor (Localization S) f.geomHom) := by
        rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker]; exact hq
      obtain ⟨s₁, hs₁, x, hx⟩ := X.coker_torsion z
      obtain ⟨s₂, hs₂, hs₂diff⟩ := Y.ker_torsion (s₁ • y - f.borelHom x) (by
        rw [map_sub, map_smul, f.comm, hx, lTensor_loc_smul, hz, sub_self])
      refine ⟨s₂ * s₁, S.mul_mem hs₂ hs₁, ?_⟩
      change Submodule.Quotient.mk ((s₂ * s₁) • y) = 0
      rw [Submodule.Quotient.mk_eq_zero, mul_smul]
      exact ⟨s₂ • x, by rw [map_smul]; exact (sub_eq_zero.mp (by rwa [smul_sub] at hs₂diff)).symm⟩
  coker_torsion := fun z ↦ by
    obtain ⟨z', rfl⟩ := LinearMap.lTensor_surjective (Localization S)
      (Submodule.mkQ_surjective (LinearMap.range f.geomHom)) z
    obtain ⟨s, hs, y, hy⟩ := Y.coker_torsion z'
    exact ⟨s, hs, Submodule.Quotient.mk y, by
      change LinearMap.lTensor (Localization S) (LinearMap.range f.geomHom).mkQ (Y.splicing y) = _
      rw [hy, lTensor_loc_smul]⟩

/-- The canonical cokernel projection `Y ⟶ eulerSplicedCokerObj f`. -/
noncomputable def eulerSplicedCokerProj {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S} (f : X ⟶ Y) :
    Y ⟶ eulerSplicedCokerObj f where
  borelHom := (LinearMap.range f.borelHom).mkQ
  geomHom := (LinearMap.range f.geomHom).mkQ
  comm _ := rfl

/-- `EulerSplicedModule R S` has cokernels. -/
instance instHasCokernelsEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : HasCokernels (EulerSplicedModule R S) where
  has_colimit {X Y} f := HasColimit.mk
    { cocone := CokernelCofork.ofπ (eulerSplicedCokerProj f) (eulerSplicedHom_ext
        (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
        (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩))
      isColimit := CokernelCofork.IsColimit.ofπ _ _
        (fun {W} g hg ↦
          have hgb : LinearMap.range f.borelHom ≤ LinearMap.ker g.borelHom := by
            rintro _ ⟨x, rfl⟩
            simpa using LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hg) x
          have hgg : LinearMap.range f.geomHom ≤ LinearMap.ker g.geomHom := by
            rintro _ ⟨x, rfl⟩
            simpa using LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hg) x
          { borelHom := Submodule.liftQ (LinearMap.range f.borelHom) g.borelHom hgb
            geomHom := Submodule.liftQ (LinearMap.range f.geomHom) g.geomHom hgg
            comm := fun q ↦ by
              induction q using Submodule.Quotient.induction_on with
              | H y =>
                change W.splicing (g.borelHom y) =
                  LinearMap.lTensor (Localization S) (Submodule.liftQ _ g.geomHom hgg)
                    (LinearMap.lTensor (Localization S) (LinearMap.range f.geomHom).mkQ
                      (Y.splicing y))
                rw [g.comm, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl })
        (fun _ _ ↦ eulerSplicedHom_ext rfl rfl)
        (fun _ _ _ hm ↦ eulerSplicedHom_ext
          (LinearMap.ext fun q ↦ by
            induction q using Submodule.Quotient.induction_on with
            | H y => exact LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hm) y)
          (LinearMap.ext fun q ↦ by
            induction q using Submodule.Quotient.induction_on with
            | H y => exact LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hm) y)) }

/-- A monomorphism in `EulerSplicedModule R S` has injective Borel and geometric components. -/
theorem eulerSpliced_mono_injective {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.borelHom ∧ Function.Injective f.geomHom := by
  have h0 : eulerSplicedKerIncl f = 0 := (cancel_mono f).mp (by
    rw [zero_comp]
    exact eulerSplicedHom_ext
      (LinearMap.ext fun (x : LinearMap.ker f.borelHom) ↦ LinearMap.mem_ker.mp x.2)
      (LinearMap.ext fun (x : LinearMap.ker f.geomHom) ↦ LinearMap.mem_ker.mp x.2))
  exact ⟨(LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun x hx ↦
      LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom h0)
        (⟨x, hx⟩ : LinearMap.ker f.borelHom)),
    (LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun v hv ↦
      LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom h0)
        (⟨v, hv⟩ : LinearMap.ker f.geomHom))⟩

/-- A morphism with injective Borel and geometric components is a monomorphism. -/
theorem eulerSpliced_mono_of_injective {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y)
    (hb : Function.Injective f.borelHom) (hg : Function.Injective f.geomHom) : Mono f :=
  ⟨fun {_} _ _ h ↦ eulerSplicedHom_ext
    (LinearMap.ext fun z ↦ hb (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom h) z))
    (LinearMap.ext fun v ↦ hg (LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom h) v))⟩

/-- A morphism in `EulerSplicedModule R S` is a monomorphism if and only if both its Borel and
geometric components are injective. -/
theorem eulerSpliced_mono_iff {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.borelHom ∧ Function.Injective f.geomHom :=
  ⟨fun _ ↦ eulerSpliced_mono_injective f, fun ⟨hb, hg⟩ ↦ eulerSpliced_mono_of_injective f hb hg⟩

/-- An epimorphism in `EulerSplicedModule R S` has surjective Borel and geometric components. -/
theorem eulerSpliced_epi_surjective {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.borelHom ∧ Function.Surjective f.geomHom := by
  have h0 : eulerSplicedCokerProj f = 0 := (cancel_epi f).mp (by
    rw [comp_zero]
    exact eulerSplicedHom_ext
      (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
      (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩))
  exact ⟨fun y ↦ (Submodule.Quotient.mk_eq_zero _).mp
      (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom h0) y),
    fun v ↦ (Submodule.Quotient.mk_eq_zero _).mp
      (LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom h0) v)⟩

/-- A morphism with surjective Borel and geometric components is an epimorphism. -/
theorem eulerSpliced_epi_of_surjective {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y)
    (hb : Function.Surjective f.borelHom) (hg : Function.Surjective f.geomHom) : Epi f :=
  ⟨fun {_} _ _ h ↦ eulerSplicedHom_ext
    (LinearMap.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hb y
      exact LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom h) x)
    (LinearMap.ext fun v ↦ by
      obtain ⟨u, rfl⟩ := hg v
      exact LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom h) u)⟩

/-- A morphism in `EulerSplicedModule R S` is an epimorphism if and only if both its Borel and
geometric components are surjective. -/
theorem eulerSpliced_epi_iff {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {X Y : EulerSplicedModule R S} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.borelHom ∧ Function.Surjective f.geomHom :=
  ⟨fun _ ↦ eulerSpliced_epi_surjective f, fun ⟨hb, hg⟩ ↦ eulerSpliced_epi_of_surjective f hb hg⟩

/-- Every monomorphism in `EulerSplicedModule R S` is normal. -/
instance instIsNormalMonoCategoryEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : IsNormalMonoCategory (EulerSplicedModule R S) where
  normalMonoOfMono {X Y} f _ := by
    obtain ⟨hb, hg⟩ := eulerSpliced_mono_injective f
    refine ⟨NormalMono.mk (eulerSplicedCokerObj f) (eulerSplicedCokerProj f)
      (eulerSplicedHom_ext
        (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
        (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩))
      (KernelFork.IsLimit.ofι f _ (fun {W} g hgf ↦
        have hgb : ∀ w, g.borelHom w ∈ LinearMap.range f.borelHom := fun w ↦
          (Submodule.Quotient.mk_eq_zero _).mp
            (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hgf) w)
        have hgg : ∀ w, g.geomHom w ∈ LinearMap.range f.geomHom := fun w ↦
          (Submodule.Quotient.mk_eq_zero _).mp
            (LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hgf) w)
        { borelHom := liftMonoMap f.borelHom hb g.borelHom hgb
          geomHom := liftMonoMap f.geomHom hg g.geomHom hgg
          comm := fun w ↦ Module.Flat.lTensor_preserves_injective_linearMap f.geomHom hg (by
            rw [← f.comm, liftMonoMap_spec, g.comm, ← LinearMap.comp_apply,
              ← LinearMap.lTensor_comp]
            congr 1; congr 1; ext v
            exact (liftMonoMap_spec f.geomHom hg g.geomHom hgg v).symm) })
        (fun g hgf ↦ eulerSplicedHom_ext
          (LinearMap.ext fun w ↦ liftMonoMap_spec f.borelHom hb g.borelHom _ w)
          (LinearMap.ext fun w ↦ liftMonoMap_spec f.geomHom hg g.geomHom _ w))
        (fun g hgf m hm ↦ eulerSplicedHom_ext
          (LinearMap.ext fun w ↦ hb (by
            change f.borelHom (m.borelHom w) = f.borelHom (liftMonoMap f.borelHom hb g.borelHom _ w)
            rw [liftMonoMap_spec]
            exact LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hm) w))
          (LinearMap.ext fun w ↦ hg (by
            change f.geomHom (m.geomHom w) = f.geomHom (liftMonoMap f.geomHom hg g.geomHom _ w)
            rw [liftMonoMap_spec]
            exact LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hm) w))))⟩

/-- Every epimorphism in `EulerSplicedModule R S` is normal. -/
instance instIsNormalEpiCategoryEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : IsNormalEpiCategory (EulerSplicedModule R S) where
  normalEpiOfEpi {X Y} f _ := by
    obtain ⟨hb, hg⟩ := eulerSpliced_epi_surjective f
    refine ⟨NormalEpi.mk (eulerSplicedKerObj f) (eulerSplicedKerIncl f)
      (eulerSplicedHom_ext
        (LinearMap.ext fun (x : LinearMap.ker f.borelHom) ↦ LinearMap.mem_ker.mp x.2)
        (LinearMap.ext fun (x : LinearMap.ker f.geomHom) ↦ LinearMap.mem_ker.mp x.2))
      (CokernelCofork.IsColimit.ofπ f _ (fun {W} g hfg ↦
        have hkb : ∀ x, f.borelHom x = 0 → g.borelHom x = 0 := fun x hx ↦
          LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hfg)
            (⟨x, hx⟩ : LinearMap.ker f.borelHom)
        have hkg : ∀ v, f.geomHom v = 0 → g.geomHom v = 0 := fun v hv ↦
          LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hfg)
            (⟨v, hv⟩ : LinearMap.ker f.geomHom)
        { borelHom := descEpiMap f.borelHom hb g.borelHom hkb
          geomHom := descEpiMap f.geomHom hg g.geomHom hkg
          comm := fun y ↦ by
            obtain ⟨x, rfl⟩ := hb y
            rw [descEpiMap_spec, f.comm, g.comm, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
            congr 1; congr 1; ext v
            exact (descEpiMap_spec f.geomHom hg g.geomHom hkg v).symm })
        (fun g hfg ↦ eulerSplicedHom_ext
          (LinearMap.ext fun x ↦ descEpiMap_spec f.borelHom hb g.borelHom
            (fun z hz ↦ LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hfg)
              (⟨z, hz⟩ : LinearMap.ker f.borelHom)) x)
          (LinearMap.ext fun v ↦ descEpiMap_spec f.geomHom hg g.geomHom
            (fun z hz ↦ LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hfg)
              (⟨z, hz⟩ : LinearMap.ker f.geomHom)) v))
        (fun g hfg m hm ↦ eulerSplicedHom_ext
          (LinearMap.ext fun y ↦ by
            obtain ⟨x, rfl⟩ := hb y
            exact (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hm) x).trans
              (descEpiMap_spec f.borelHom hb g.borelHom
                (fun z hz ↦ LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hfg)
                  (⟨z, hz⟩ : LinearMap.ker f.borelHom)) x).symm)
          (LinearMap.ext fun v ↦ by
            obtain ⟨u, rfl⟩ := hg v
            exact (LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hm) u).trans
              (descEpiMap_spec f.geomHom hg g.geomHom
                (fun z hz ↦ LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hfg)
                  (⟨z, hz⟩ : LinearMap.ker f.geomHom)) u).symm)))⟩

/-- `EulerSplicedModule R S` is an abelian category. -/
noncomputable instance eulerSplicedAbelian {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : Abelian (EulerSplicedModule R S) := Abelian.mk

/-- A short complex in `EulerSplicedModule R S` is short exact whenever its Borel and geometric
components are short exact. -/
theorem eulerSpliced_shortExact {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    (C : ShortComplex (EulerSplicedModule R S))
    (hfb : Function.Injective C.f.borelHom) (hfg : Function.Injective C.f.geomHom)
    (hgb : Function.Surjective C.g.borelHom) (hgg : Function.Surjective C.g.geomHom)
    (hexb : ∀ y, C.g.borelHom y = 0 → y ∈ LinearMap.range C.f.borelHom)
    (hexg : ∀ v, C.g.geomHom v = 0 → v ∈ LinearMap.range C.f.geomHom) : C.ShortExact := by
  have hM : Mono C.f := eulerSpliced_mono_of_injective C.f hfb hfg
  have hE : Epi C.g := eulerSpliced_epi_of_surjective C.g hgb hgg
  refine ShortComplex.ShortExact.mk' (C.exact_of_f_is_kernel ?_) hM hE
  exact KernelFork.IsLimit.ofι C.f C.zero
    (fun {W} h hhg ↦
      have hhb : ∀ w, h.borelHom w ∈ LinearMap.range C.f.borelHom := fun w ↦
        hexb _ (LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hhg) w)
      have hhg' : ∀ w, h.geomHom w ∈ LinearMap.range C.f.geomHom := fun w ↦
        hexg _ (LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hhg) w)
      { borelHom := liftMonoMap C.f.borelHom hfb h.borelHom hhb
        geomHom := liftMonoMap C.f.geomHom hfg h.geomHom hhg'
        comm := fun w ↦ Module.Flat.lTensor_preserves_injective_linearMap C.f.geomHom hfg (by
          rw [← C.f.comm, liftMonoMap_spec, h.comm, ← LinearMap.comp_apply,
            ← LinearMap.lTensor_comp]
          congr 1; congr 1; ext v
          exact (liftMonoMap_spec C.f.geomHom hfg h.geomHom hhg' v).symm) })
    (fun h hhg ↦ eulerSplicedHom_ext
      (LinearMap.ext fun w ↦ liftMonoMap_spec C.f.borelHom hfb h.borelHom _ w)
      (LinearMap.ext fun w ↦ liftMonoMap_spec C.f.geomHom hfg h.geomHom _ w))
    (fun h hhg m hm ↦ eulerSplicedHom_ext
      (LinearMap.ext fun w ↦ hfb (by
        change C.f.borelHom (m.borelHom w) =
          C.f.borelHom (liftMonoMap C.f.borelHom hfb h.borelHom _ w)
        rw [liftMonoMap_spec]
        exact LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hm) w))
      (LinearMap.ext fun w ↦ hfg (by
        change C.f.geomHom (m.geomHom w) =
          C.f.geomHom (liftMonoMap C.f.geomHom hfg h.geomHom _ w)
        rw [liftMonoMap_spec]
        exact LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hm) w)))

/-- A short complex in `EulerSplicedModule R S` is short exact if and only if both its Borel and
geometric components are short exact. -/
theorem eulerSpliced_shortExact_iff {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    (C : ShortComplex (EulerSplicedModule R S)) :
    C.ShortExact ↔
      Function.Injective C.f.borelHom ∧ Function.Injective C.f.geomHom ∧
      Function.Surjective C.g.borelHom ∧ Function.Surjective C.g.geomHom ∧
      (∀ y, C.g.borelHom y = 0 → y ∈ LinearMap.range C.f.borelHom) ∧
      (∀ v, C.g.geomHom v = 0 → v ∈ LinearMap.range C.f.geomHom) := by
  refine ⟨fun h ↦ ?_, fun ⟨hfb, hfg, hgb, hgg, hexb, hexg⟩ ↦
    eulerSpliced_shortExact C hfb hfg hgb hgg hexb hexg⟩
  have := h.mono_f
  have := h.epi_g
  obtain ⟨hfb, hfg⟩ := eulerSpliced_mono_injective C.f
  obtain ⟨hgb, hgg⟩ := eulerSpliced_epi_surjective C.g
  have hK := h.fIsKernel
  let fork : KernelFork C.g := KernelFork.ofι (eulerSplicedKerIncl C.g) (eulerSplicedHom_ext
    (LinearMap.ext fun (x : LinearMap.ker C.g.borelHom) ↦ LinearMap.mem_ker.mp x.2)
    (LinearMap.ext fun (x : LinearMap.ker C.g.geomHom) ↦ LinearMap.mem_ker.mp x.2))
  let m : eulerSplicedKerObj C.g ⟶ C.X₁ := hK.lift fork
  have hm : m ≫ C.f = eulerSplicedKerIncl C.g := hK.fac fork WalkingParallelPair.zero
  refine ⟨hfb, hfg, hgb, hgg, fun y hy ↦ ?_, fun v hv ↦ ?_⟩
  · refine ⟨m.borelHom ⟨y, hy⟩, ?_⟩
    exact LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hm)
      (⟨y, hy⟩ : LinearMap.ker C.g.borelHom)
  · refine ⟨m.geomHom ⟨v, hv⟩, ?_⟩
    exact LinearMap.congr_fun (congrArg EulerSplicedHom.geomHom hm)
      (⟨v, hv⟩ : LinearMap.ker C.g.geomHom)

/-- Canonical `ℚ`-linear equivalence `S⁻¹ R ⊗_ℚ ULift ℚ ≃ₗ[ℚ] S⁻¹ R`. -/
noncomputable def sphereRidEquiv (R : Type u) [CommRing R] [Algebra ℚ R] (S : Submonoid R) :
    (Localization S ⊗[ℚ] ULift.{u} ℚ) ≃ₗ[ℚ] Localization S :=
  (TensorProduct.congr (LinearEquiv.refl ℚ (Localization S))
    (ULift.moduleEquiv (R := ℚ) (M := ℚ))).trans (TensorProduct.rid ℚ (Localization S))

@[simp] theorem sphereRidEquiv_tmul (R : Type u) [CommRing R] [Algebra ℚ R] (S : Submonoid R)
    (t : Localization S) (q : ULift.{u} ℚ) :
    sphereRidEquiv R S (t ⊗ₜ[ℚ] q) = q.down • t := by
  simp [sphereRidEquiv]

@[simp] theorem sphereRidEquiv_symm_apply (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (t : Localization S) :
    (sphereRidEquiv R S).symm t = t ⊗ₜ[ℚ] ULift.up (1 : ℚ) := by
  simp [sphereRidEquiv]

/-- The sphere splicing map `r ↦ ι(r) ⊗ 1 : R →ₗ[R] S⁻¹ R ⊗_ℚ ULift ℚ`. -/
@[expose] noncomputable def sphereSplicingMap (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) : R →ₗ[R] (Localization S ⊗[ℚ] ULift.{u} ℚ) where
  toFun r := algebraMap R (Localization S) r ⊗ₜ[ℚ] ULift.up (1 : ℚ)
  map_add' _ _ := by rw [map_add, TensorProduct.add_tmul]
  map_smul' r a := by
    simp only [RingHom.id_apply, smul_eq_mul, map_mul]
    rw [← algebraMap_smul (Localization S) r, TensorProduct.smul_tmul']; rfl

@[simp] theorem sphereSplicingMap_apply (R : Type u) [CommRing R] [Algebra ℚ R] (S : Submonoid R)
    (r : R) :
    sphereSplicingMap R S r = algebraMap R (Localization S) r ⊗ₜ[ℚ] ULift.up (1 : ℚ) := rfl

/-- The sphere unit object `S⁰ = (R, ULift ℚ, ι : R → S⁻¹ R ⊗_ℚ ULift ℚ)` of
`EulerSplicedModule R S`. -/
@[expose] noncomputable def eulerSplicedSphere (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) : EulerSplicedModule R S where
  borelMod := R
  geomFixed := ULift.{u} ℚ
  splicing := sphereSplicingMap R S
  ker_torsion := fun r hr ↦ by
    rw [sphereSplicingMap_apply] at hr
    have h0 : algebraMap R (Localization S) r = 0 := by
      simpa using congrArg (sphereRidEquiv R S) hr
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff S (Localization S) r).mp h0
    exact ⟨s.1, s.2, by simpa [smul_eq_mul] using hs⟩
  coker_torsion := fun y ↦ by
    set t := sphereRidEquiv R S y
    have hy : y = t ⊗ₜ[ℚ] ULift.up (1 : ℚ) := by
      rw [← sphereRidEquiv_symm_apply R S t, LinearEquiv.symm_apply_apply]
    obtain ⟨⟨r, s⟩, hsr⟩ := IsLocalization.surj S t
    refine ⟨s.1, s.2, r, ?_⟩
    rw [sphereSplicingMap_apply, hy, ← algebraMap_smul (Localization S) s.1,
      TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hsr]

@[simp] theorem eulerSplicedSphere_splicing (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) : (eulerSplicedSphere R S).splicing = sphereSplicingMap R S := rfl

/-- The basic geometric/free injective object `f(V) = (S⁻¹ R ⊗_ℚ V, V, id)`. -/
@[expose] noncomputable def eulerSplicedFreeInj (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (V : Type u) [AddCommGroup V] [Module ℚ V] : EulerSplicedModule R S where
  borelMod := Localization S ⊗[ℚ] V
  geomFixed := V
  splicing := LinearMap.id
  ker_torsion x hx := ⟨1, S.one_mem, by simpa using hx⟩
  coker_torsion y := ⟨1, S.one_mem, y, by simp⟩

@[simp] theorem eulerSplicedFreeInj_splicing (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (V : Type u) [AddCommGroup V] [Module ℚ V] :
    (eulerSplicedFreeInj R S V).splicing = LinearMap.id := rfl

/-- Every basic geometric object `f(V) = eulerSplicedFreeInj R S V` is injective in
`EulerSplicedModule R S`. -/
theorem eulerSplicedFreeInj_injective (R : Type u) [CommRing R] [Algebra ℚ R] (S : Submonoid R)
    (V : Type u) [AddCommGroup V] [Module ℚ V] : Injective (eulerSplicedFreeInj R S V) where
  factors {X Y} f i _ := by
    have hg : Function.Injective i.geomHom := (eulerSpliced_mono_injective i).2
    obtain ⟨r, hr⟩ :=
      LinearMap.exists_leftInverse_of_injective i.geomHom (LinearMap.ker_eq_bot.mpr hg)
    let g : Y.geomFixed →ₗ[ℚ] V := f.geomHom.comp r
    have hgi : g.comp i.geomHom = f.geomHom := LinearMap.ext fun v ↦ by
      change f.geomHom (r (i.geomHom v)) = f.geomHom v
      rw [show r (i.geomHom v) = v from LinearMap.congr_fun hr v]
    refine ⟨{ borelHom := (lTensorR g).comp Y.splicing, geomHom := g, comm := fun _ ↦ rfl }, ?_⟩
    refine eulerSplicedHom_ext (LinearMap.ext fun x ↦ ?_) hgi
    change LinearMap.lTensor (Localization S) g (Y.splicing (i.borelHom x)) = f.borelHom x
    rw [i.comm, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hgi]
    exact (f.comm x).symm

/-- An `S`-torsion skyscraper object `(T, 0, 0)` in `EulerSplicedModule R S`. -/
@[expose] def eulerSplicedTorsion (R : Type u) [CommRing R] [Algebra ℚ R] (S : Submonoid R)
    (T : Type u) [AddCommGroup T] [Module R T] [Module ℚ T] [IsScalarTower ℚ R T]
    (hT : ∀ x : T, ∃ s ∈ S, s • x = 0) : EulerSplicedModule R S where
  borelMod := T
  geomFixed := PUnit.{u + 1}
  splicing := 0
  ker_torsion x _ := hT x
  coker_torsion _ := ⟨1, S.one_mem, 0, Subsingleton.elim _ _⟩

@[simp] theorem eulerSplicedTorsion_splicing (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (T : Type u) [AddCommGroup T] [Module R T] [Module ℚ T]
    [IsScalarTower ℚ R T] (hT : ∀ x : T, ∃ s ∈ S, s • x = 0) :
    (eulerSplicedTorsion R S T hT).splicing = 0 := rfl

/-- Every `S`-torsion skyscraper `(E, 0, 0)` whose underlying `R`-module satisfies the injective
extension property is injective in `EulerSplicedModule R S`. -/
theorem eulerSplicedTorsion_injective_of_extends {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (E : Type u) [AddCommGroup E] [Module R E] [Module ℚ E]
    [IsScalarTower ℚ R E] (hE : ∀ x : E, ∃ s ∈ S, s • x = 0)
    (hext : ∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (i : M →ₗ[R] N), Function.Injective i → ∀ f : M →ₗ[R] E,
      ∃ g : N →ₗ[R] E, ∀ x, g (i x) = f x) :
    Injective (eulerSplicedTorsion R S E hE) where
  factors {X Y} f i _ := by
    have hb : Function.Injective i.borelHom := (eulerSpliced_mono_injective i).1
    obtain ⟨g, hg⟩ := hext i.borelHom hb f.borelHom
    refine ⟨{ borelHom := g, geomHom := 0, comm := fun y ↦ (by
      change (0 : Localization S ⊗[ℚ] PUnit.{u + 1}) =
        LinearMap.lTensor (Localization S) (0 : Y.geomFixed →ₗ[ℚ] PUnit.{u + 1}) (Y.splicing y)
      induction Y.splicing y using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ _ _ => simp) }, ?_⟩
    refine eulerSplicedHom_ext (LinearMap.ext hg) (LinearMap.ext fun _ ↦ ?_)
    change (0 : PUnit.{u + 1}) = _; exact Subsingleton.elim _ _

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
