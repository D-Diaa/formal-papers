module

public import PaperLib.Algebra.KTheory.Devissage.Core
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

/-!
# Serre Subcategories, Abelian Full Subcategories, and Universal Exact Quotients

For an abelian category `C` and a Serre class `P : ObjectProperty C` (`[P.IsSerreClass]`), this
module establishes the induced abelian full subcategory structure on `P.FullSubcategory`, the
morphism characterizations in `SerreQuotient P`, the universal exact factorization theorem for
exact additive functors annihilating `P`, the induced factorization on abelian Grothendieck groups,
and the concrete Serre class of torsion modules over a commutative ring (Gabriel 1962, Ch. III;
Quillen 1973, §5; Srinivas 1996, Ch. 4; Weibel 2013, Ch. II, §6 and Ch. V, §§4–5).

## Main declarations

* `Algebra.KTheory.SerreQuotientTheory.isExtensionClosed_of_isSerreClass`,
  `Algebra.KTheory.SerreQuotientTheory.prop_biprod_of_isSerreClass`,
  `Algebra.KTheory.SerreQuotientTheory.prop_kernel_of_source`,
  `Algebra.KTheory.SerreQuotientTheory.prop_cokernel_of_target`,
  `Algebra.KTheory.SerreQuotientTheory.prop_image_of_source`,
  `Algebra.KTheory.SerreQuotientTheory.prop_image_of_target`,
  `Algebra.KTheory.SerreQuotientTheory.isClosedUnderBinaryProducts_of_isSerreClass`,
  `Algebra.KTheory.SerreQuotientTheory.isClosedUnderFiniteProducts_of_isSerreClass`: closure
  properties of a Serre class under extensions, binary biproducts, finite products, kernels,
  cokernels, and images.
* `Algebra.KTheory.SerreQuotientTheory.abelianOfIsSerreClass`,
  `Algebra.KTheory.SerreQuotientTheory.preservesFiniteLimits_inclusion`,
  `Algebra.KTheory.SerreQuotientTheory.preservesFiniteColimits_inclusion`,
  `Algebra.KTheory.SerreQuotientTheory.isConflationExact_inclusion`,
  `Algebra.KTheory.SerreQuotientTheory.reflectsConflations_inclusion`,
  `Algebra.KTheory.SerreQuotientTheory.fullSubcategory_exactStructure_eq_abelian`,
  `Algebra.KTheory.SerreQuotientTheory.isZero_comp_serreQuotientFunctor`: the induced abelian
  structure on `P.FullSubcategory`, exactness and conflation reflection of `P.ι`, agreement of the
  induced extension-closed exact structure with the canonical abelian exact structure, and
  vanishing of `P.ι ⋙ serreQuotientFunctor P`.
* `Algebra.KTheory.SerreQuotientTheory.serreQuotientFunctor_map_eq_zero_iff`,
  `Algebra.KTheory.SerreQuotientTheory.serreQuotientFunctor_map_eq_zero_iff_coimage`,
  `Algebra.KTheory.SerreQuotientTheory.serreQuotientFunctor_mono_iff`,
  `Algebra.KTheory.SerreQuotientTheory.serreQuotientFunctor_epi_iff`,
  `Algebra.KTheory.SerreQuotientTheory.serreQuotientFunctor_isIso_iff_kernel_and_cokernel`,
  `Algebra.KTheory.SerreQuotientTheory.serreQuotientFunctor_isIso_iff_of_mono`,
  `Algebra.KTheory.SerreQuotientTheory.serreQuotientFunctor_isIso_iff_of_epi`: characterizations of
  zero morphisms, monomorphisms, epimorphisms, and isomorphisms under `serreQuotientFunctor P`.
* `Algebra.KTheory.SerreQuotientTheory.mono_map_iff_isZero_kernel`,
  `Algebra.KTheory.SerreQuotientTheory.epi_map_iff_isZero_cokernel`,
  `Algebra.KTheory.SerreQuotientTheory.isIso_map_iff_isZero_kernel_and_cokernel`,
  `Algebra.KTheory.SerreQuotientTheory.isoModSerre_isInvertedBy_iff_kills_serreClass`,
  `Algebra.KTheory.SerreQuotientTheory.mem_essImage_whiskeringLeft_iff_kills_serreClass`,
  `Algebra.KTheory.SerreQuotientTheory.exact_factorization_tfae`,
  `Algebra.KTheory.SerreQuotientTheory.descExactFunctor`,
  `Algebra.KTheory.SerreQuotientTheory.descExactFunctorCompIso`,
  `Algebra.KTheory.SerreQuotientTheory.isConflationExact_descExactFunctor`,
  `Algebra.KTheory.SerreQuotientTheory.descExactFunctorIsoUnique`: universal exact factorization
  for exact functors annihilating `P`.
* `Algebra.KTheory.SerreQuotientTheory.serreSubcatInclusionK0Map`,
  `Algebra.KTheory.SerreQuotientTheory.serreQuotientK0Map_comp_inclusion_eq_zero`,
  `Algebra.KTheory.SerreQuotientTheory.serreQuotientK0Map_surjective`,
  `Algebra.KTheory.SerreQuotientTheory.descExactFunctorK0Map`,
  `Algebra.KTheory.SerreQuotientTheory.descExactFunctorK0Map_comp_serreQuotientK0Map`,
  `Algebra.KTheory.SerreQuotientTheory.descExactFunctorK0Map_unique`: Grothendieck group
  exactness relation and unique universal factorization through `K₀(SerreQuotient P)`.
* `Algebra.KTheory.SerreQuotientTheory.torsionModuleProp`,
  `Algebra.KTheory.SerreQuotientTheory.instIsSerreClassTorsionModuleProp`,
  `Algebra.KTheory.SerreQuotientTheory.torsionModuleProp_zmod_two`,
  `Algebra.KTheory.SerreQuotientTheory.isZero_serreQuotient_zmod_two`,
  `Algebra.KTheory.SerreQuotientTheory.not_torsionModuleProp_int`,
  `Algebra.KTheory.SerreQuotientTheory.not_isZero_serreQuotient_int`,
  `Algebra.KTheory.SerreQuotientTheory.mulTwoIntHom`,
  `Algebra.KTheory.SerreQuotientTheory.not_isIso_mulTwoIntHom`,
  `Algebra.KTheory.SerreQuotientTheory.isIso_serreQuotient_mulTwoIntHom`: the torsion Serre class
  in `ModuleCat R` and concrete non-trivial witnesses over `ℤ`.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.SerreQuotientTheory

open CategoryTheory CategoryTheory.Limits ZeroObject Algebra.KTheory
open scoped nonZeroDivisors

universe w w' w'' v v' u u'

section AbelianFullSubcategory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every Serre class `P` in an abelian category `C` is extension-closed for the canonical abelian
exact structure `TauCeti.ExactStructure.abelian C`. -/
theorem isExtensionClosed_of_isSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    (TauCeti.ExactStructure.abelian C).IsExtensionClosed P :=
  (TauCeti.ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance

/-- Every Serre class `P` in an abelian category `C` is closed under binary biproducts `X ⊞ Y`. -/
theorem prop_biprod_of_isSerreClass (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (hX : P X) (hY : P Y) : P (X ⊞ Y) :=
  (isExtensionClosed_of_isSerreClass P).prop_biprod hX hY

/-- In a Serre class `P`, the kernel of any morphism `f : X ⟶ Y` out of an object satisfying `P`
again satisfies `P`, because `kernel.ι f : kernel f ⟶ X` is a monomorphism. -/
theorem prop_kernel_of_source (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) (hX : P X) : P (kernel f) :=
  P.prop_of_mono (kernel.ι f) hX

/-- In a Serre class `P`, the cokernel of any morphism `f : X ⟶ Y` into an object satisfying `P`
again satisfies `P`, because `cokernel.π f : Y ⟶ cokernel f` is an epimorphism. -/
theorem prop_cokernel_of_target (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) (hY : P Y) : P (cokernel f) :=
  P.prop_of_epi (cokernel.π f) hY

/-- In a Serre class `P`, the categorical image of any morphism `f : X ⟶ Y` out of an object
satisfying `P` satisfies `P`, via `Abelian.factorThruImage f : X ⟶ Abelian.image f`. -/
theorem prop_image_of_source (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) (hX : P X) : P (Abelian.image f) :=
  P.prop_of_epi (Abelian.factorThruImage f) hX

/-- In a Serre class `P`, the categorical image of any morphism `f : X ⟶ Y` into an object
satisfying `P` satisfies `P`, via `Abelian.image.ι f : Abelian.image f ⟶ Y`. -/
theorem prop_image_of_target (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) (hY : P Y) : P (Abelian.image f) :=
  P.prop_of_mono (Abelian.image.ι f) hY

/-- Every Serre class `P` in an abelian category `C` is closed under binary products. -/
theorem isClosedUnderBinaryProducts_of_isSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    P.IsClosedUnderBinaryProducts :=
  (isExtensionClosed_of_isSerreClass P).isClosedUnderBinaryProducts

local instance instClosedUnderBinaryProductsSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    P.IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_isSerreClass P

/-- Every Serre class `P` in an abelian category `C` is closed under all finite products. -/
theorem isClosedUnderFiniteProducts_of_isSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    P.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

local instance instClosedUnderFiniteProductsSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    P.IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_isSerreClass P

/-- **Induced abelian category structure** on the full subcategory `P.FullSubcategory` of objects
belonging to a Serre class `P` in an abelian category `C`. -/
@[expose, instance_reducible]
def abelianOfIsSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    Abelian P.FullSubcategory :=
  inferInstance

attribute [local instance] abelianOfIsSerreClass

/-- The full inclusion functor `P.ι : P.FullSubcategory ⥤ C` of a Serre class preserves all finite
limits. -/
theorem preservesFiniteLimits_inclusion (P : ObjectProperty C) [P.IsSerreClass] :
    PreservesFiniteLimits P.ι :=
  ((Functor.preservesFiniteLimits_tfae P.ι).out 3 4).mp fun _ _ f ↦ P.preservesKernels_ι f

/-- The full inclusion functor `P.ι : P.FullSubcategory ⥤ C` of a Serre class preserves all finite
colimits. -/
theorem preservesFiniteColimits_inclusion (P : ObjectProperty C) [P.IsSerreClass] :
    PreservesFiniteColimits P.ι :=
  ((Functor.preservesFiniteColimits_tfae P.ι).out 3 4).mp fun _ _ f ↦ P.preservesCokernels_ι f

attribute [local instance] preservesFiniteLimits_inclusion preservesFiniteColimits_inclusion

/-- The full inclusion `P.ι : P.FullSubcategory ⥤ C` is conflation-exact with respect to the
canonical abelian exact structures on `P.FullSubcategory` and `C`. -/
theorem isConflationExact_inclusion (P : ObjectProperty C) [P.IsSerreClass] :
    (@TauCeti.ExactStructure.abelian P.FullSubcategory _
      (abelianOfIsSerreClass P)).IsConflationExact (TauCeti.ExactStructure.abelian C) P.ι :=
  TauCeti.ExactStructure.isConflationExact_abelian P.ι

/-- The full inclusion `P.ι : P.FullSubcategory ⥤ C` reflects conflations between the canonical
abelian exact structures on `P.FullSubcategory` and `C`. -/
theorem reflectsConflations_inclusion (P : ObjectProperty C) [P.IsSerreClass] :
    (@TauCeti.ExactStructure.abelian P.FullSubcategory _
      (abelianOfIsSerreClass P)).ReflectsConflations (TauCeti.ExactStructure.abelian C) P.ι :=
  TauCeti.ExactStructure.reflectsConflations_abelian_of_faithful P.ι

/-- The Quillen exact structure induced on `P.FullSubcategory` as an extension-closed full
subcategory of `C` coincides with the canonical abelian exact structure of `abelianOfIsSerreClass`.
-/
theorem fullSubcategory_exactStructure_eq_abelian (P : ObjectProperty C) [P.IsSerreClass] :
    (TauCeti.ExactStructure.abelian C).fullSubcategory P (isExtensionClosed_of_isSerreClass P) =
      @TauCeti.ExactStructure.abelian P.FullSubcategory _ (abelianOfIsSerreClass P) := by
  apply TauCeti.ExactStructure.ext
  intro S
  rw [TauCeti.ExactStructure.fullSubcategory_conflation_iff]
  exact TauCeti.ExactStructure.conflation_map_iff
    (isConflationExact_inclusion P) (reflectsConflations_inclusion P) S

/-- Every object `X : P.FullSubcategory` maps to a zero object under the composite functor
`P.ι ⋙ serreQuotientFunctor P`. -/
theorem isZero_comp_serreQuotientFunctor (P : ObjectProperty C) [P.IsSerreClass]
    (X : P.FullSubcategory) :
    IsZero ((P.ι ⋙ serreQuotientFunctor P).obj X) :=
  (serreQuotientFunctor_isZero_iff P X.obj).mpr X.property

end AbelianFullSubcategory

section MorphismCharacterizations

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism `f : X ⟶ Y` in `C` maps to `0` under `serreQuotientFunctor P` if and only if its
categorical image `Abelian.image f` belongs to `P`. -/
theorem serreQuotientFunctor_map_eq_zero_iff (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) :
    (serreQuotientFunctor P).map f = 0 ↔ P (Abelian.image f) :=
  ObjectProperty.SerreClassLocalization.map_eq_zero_iff (serreQuotientFunctor P) P f

/-- A morphism `f : X ⟶ Y` in `C` maps to `0` under `serreQuotientFunctor P` if and only if its
categorical coimage `Abelian.coimage f` belongs to `P`. -/
theorem serreQuotientFunctor_map_eq_zero_iff_coimage (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) :
    (serreQuotientFunctor P).map f = 0 ↔ P (Abelian.coimage f) := by
  rw [serreQuotientFunctor_map_eq_zero_iff]
  exact (P.prop_iff_of_iso (Abelian.coimageIsoImage f)).symm

/-- A morphism `f : X ⟶ Y` in `C` maps to a monomorphism in `SerreQuotient P` if and only if
`kernel f` belongs to `P`. -/
theorem serreQuotientFunctor_mono_iff (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) :
    Mono ((serreQuotientFunctor P).map f) ↔ P (kernel f) :=
  (ObjectProperty.SerreClassLocalization.mono_map_iff (serreQuotientFunctor P) P f).trans
    (P.monoModSerre_iff f)

/-- A morphism `f : X ⟶ Y` in `C` maps to an epimorphism in `SerreQuotient P` if and only if
`cokernel f` belongs to `P`. -/
theorem serreQuotientFunctor_epi_iff (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) :
    Epi ((serreQuotientFunctor P).map f) ↔ P (cokernel f) :=
  (ObjectProperty.SerreClassLocalization.epi_map_iff (serreQuotientFunctor P) P f).trans
    (P.epiModSerre_iff f)

/-- A morphism `f : X ⟶ Y` in `C` maps to an isomorphism in `SerreQuotient P` if and only if both
`kernel f` and `cokernel f` belong to `P`. -/
theorem serreQuotientFunctor_isIso_iff_kernel_and_cokernel (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) :
    IsIso ((serreQuotientFunctor P).map f) ↔ P (kernel f) ∧ P (cokernel f) := by
  rw [isIso_iff_mono_and_epi, serreQuotientFunctor_mono_iff, serreQuotientFunctor_epi_iff]

/-- A monomorphism `f : X ⟶ Y` in `C` maps to an isomorphism in `SerreQuotient P` if and only if
`cokernel f` belongs to `P`. -/
theorem serreQuotientFunctor_isIso_iff_of_mono (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) [Mono f] :
    IsIso ((serreQuotientFunctor P).map f) ↔ P (cokernel f) := by
  rw [serreQuotientFunctor_isIso_iff, P.isoModSerre_iff_of_mono, P.epiModSerre_iff]

/-- An epimorphism `f : X ⟶ Y` in `C` maps to an isomorphism in `SerreQuotient P` if and only if
`kernel f` belongs to `P`. -/
theorem serreQuotientFunctor_isIso_iff_of_epi (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) [Epi f] :
    IsIso ((serreQuotientFunctor P).map f) ↔ P (kernel f) := by
  rw [serreQuotientFunctor_isIso_iff, P.isoModSerre_iff_of_epi, P.monoModSerre_iff]

end MorphismCharacterizations

section UniversalExactFactorization

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {E : Type u'} [Category.{v'} E] [Abelian E]

/-- Under a finite-limit-preserving additive functor `G : C ⥤ E` between abelian categories,
`G.map f` is a monomorphism if and only if `G.obj (kernel f)` is a zero object, via the canonical
isomorphism `G.obj (kernel f) ≅ kernel (G.map f)`. -/
theorem mono_map_iff_isZero_kernel (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    {X Y : C} (f : X ⟶ Y) :
    Mono (G.map f) ↔ IsZero (G.obj (kernel f)) :=
  (Preadditive.mono_iff_isZero_kernel (G.map f)).trans (PreservesKernel.iso G f).isZero_iff.symm

/-- Under a finite-colimit-preserving additive functor `G : C ⥤ E` between abelian categories,
`G.map f` is an epimorphism if and only if `G.obj (cokernel f)` is a zero object, via the canonical
isomorphism `G.obj (cokernel f) ≅ cokernel (G.map f)`. -/
theorem epi_map_iff_isZero_cokernel (G : C ⥤ E) [G.Additive] [PreservesFiniteColimits G]
    {X Y : C} (f : X ⟶ Y) :
    Epi (G.map f) ↔ IsZero (G.obj (cokernel f)) :=
  (Preadditive.epi_iff_isZero_cokernel (G.map f)).trans (PreservesCokernel.iso G f).isZero_iff.symm

/-- Under an exact additive functor `G : C ⥤ E` between abelian categories, `G.map f` is an
isomorphism if and only if both `G.obj (kernel f)` and `G.obj (cokernel f)` are zero objects. -/
theorem isIso_map_iff_isZero_kernel_and_cokernel (G : C ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X Y : C} (f : X ⟶ Y) :
    IsIso (G.map f) ↔ IsZero (G.obj (kernel f)) ∧ IsZero (G.obj (cokernel f)) :=
  (isIso_iff_mono_and_epi (G.map f)).trans
    (and_congr (mono_map_iff_isZero_kernel G f) (epi_map_iff_isZero_cokernel G f))

/-- An exact additive functor `G : C ⥤ E` inverts every isomorphism modulo `P` if and only if `G`
annihilates every object satisfying `P`. -/
theorem isoModSerre_isInvertedBy_iff_kills_serreClass (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    P.isoModSerre.IsInvertedBy G ↔ ∀ X : C, P X → IsZero (G.obj X) := by
  constructor
  · intro hinv X hX
    let z : (0 : C) ⟶ X := 0
    have hz : P.isoModSerre z :=
      (P.isoModSerre_iff_of_mono z).mpr ((P.prop_iff_of_iso cokernelZeroIsoTarget).mpr hX)
    have hiso : IsIso (G.map z) := hinv z hz
    exact (asIso (G.map z)).isZero_iff.mp (G.map_isZero (Limits.isZero_zero C))
  · intro hkill X Y f hf
    rw [isIso_map_iff_isZero_kernel_and_cokernel G f]
    exact ⟨hkill (kernel f) hf.1, hkill (cokernel f) hf.2⟩

/-- **Canonical descended exact functor** `SerreQuotient P ⥤ E` induced by an exact additive
functor `G : C ⥤ E` that annihilates all objects in `P`. -/
@[expose]
def descExactFunctor (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) :
    SerreQuotient P ⥤ E :=
  Localization.lift G ((isoModSerre_isInvertedBy_iff_kills_serreClass P G).mpr hG)
    (serreQuotientFunctor P)

/-- Canonical natural isomorphism `serreQuotientFunctor P ⋙ descExactFunctor P G hG ≅ G`. -/
def descExactFunctorCompIso (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) :
    serreQuotientFunctor P ⋙ descExactFunctor P G hG ≅ G :=
  Localization.fac G ((isoModSerre_isInvertedBy_iff_kills_serreClass P G).mpr hG)
    (serreQuotientFunctor P)

/-- Additivity of the descended functor `descExactFunctor P G hG`. -/
instance instAdditiveDescExactFunctor (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) :
    (descExactFunctor P G hG).Additive :=
  (Localization.functor_additive_iff (serreQuotientFunctor P) P.isoModSerre
    (descExactFunctor P G hG)).mpr
    (Functor.additive_of_iso (descExactFunctorCompIso P G hG).symm)

/-- Preservation of finite limits by `descExactFunctor P G hG`. -/
instance instPreservesFiniteLimitsDescExactFunctor (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) :
    PreservesFiniteLimits (descExactFunctor P G hG) :=
  (ObjectProperty.SerreClassLocalization.preservesFiniteLimits_comp_iff
    (serreQuotientFunctor P) P (descExactFunctor P G hG)).mp
    (preservesFiniteLimits_of_natIso (descExactFunctorCompIso P G hG).symm)

/-- Preservation of finite colimits by `descExactFunctor P G hG`. -/
instance instPreservesFiniteColimitsDescExactFunctor (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) :
    PreservesFiniteColimits (descExactFunctor P G hG) :=
  (ObjectProperty.SerreClassLocalization.preservesFiniteColimits_comp_iff
    (serreQuotientFunctor P) P (descExactFunctor P G hG)).mp
    (preservesFiniteColimits_of_natIso (descExactFunctorCompIso P G hG).symm)

/-- `descExactFunctor P G hG` is conflation-exact between the canonical abelian exact structures on
`SerreQuotient P` and `E`. -/
theorem isConflationExact_descExactFunctor (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) :
    (TauCeti.ExactStructure.abelian (SerreQuotient P)).IsConflationExact
      (TauCeti.ExactStructure.abelian E) (descExactFunctor P G hG) :=
  TauCeti.ExactStructure.isConflationExact_abelian (descExactFunctor P G hG)

/-- **Essential uniqueness of the descended exact functor**: any functor `H : SerreQuotient P ⥤ E`
equipped with a natural isomorphism `e : serreQuotientFunctor P ⋙ H ≅ G` admits a unique natural
isomorphism `α : H ≅ descExactFunctor P G hG` compatible with `e` and `descExactFunctorCompIso`. -/
theorem descExactFunctorIsoUnique (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X))
    (H : SerreQuotient P ⥤ E) (e : serreQuotientFunctor P ⋙ H ≅ G) :
    ∃ α : H ≅ descExactFunctor P G hG,
      Functor.whiskerLeft (serreQuotientFunctor P) α.hom =
        e.hom ≫ (descExactFunctorCompIso P G hG).inv ∧
      ∀ β : H ⟶ descExactFunctor P G hG,
        Functor.whiskerLeft (serreQuotientFunctor P) β =
          e.hom ≫ (descExactFunctorCompIso P G hG).inv → β = α.hom := by
  let ff := Localization.fullyFaithfulWhiskeringLeft (serreQuotientFunctor P) P.isoModSerre E
  let τ : serreQuotientFunctor P ⋙ H ≅ serreQuotientFunctor P ⋙ descExactFunctor P G hG :=
    e ≪≫ (descExactFunctorCompIso P G hG).symm
  refine ⟨ff.preimageIso τ, ff.map_preimage τ.hom, ?_⟩
  intro β hβ
  exact ff.map_injective (hβ.trans (ff.map_preimage τ.hom).symm)

/-- An exact additive functor `G : C ⥤ E` lies in the essential image of precomposition
`ObjectProperty.SerreClassLocalization.whiskeringLeft (serreQuotientFunctor P) P E` on exact
functor categories if and only if `G` annihilates every object in `P`. -/
theorem mem_essImage_whiskeringLeft_iff_kills_serreClass (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (ObjectProperty.SerreClassLocalization.whiskeringLeft
      (serreQuotientFunctor P) P E).essImage (ExactFunctor.of G) ↔
      ∀ X : C, P X → IsZero (G.obj X) := by
  have hess := congr_fun
    (ObjectProperty.SerreClassLocalization.essImage_whiskeringLeft (serreQuotientFunctor P) P E)
    (ExactFunctor.of G)
  rw [hess]
  exact isoModSerre_isInvertedBy_iff_kills_serreClass P G

/-- **Universal Exact Factorization Theorem for the Gabriel–Serre Quotient**: for an exact additive
functor `G : C ⥤ E` between abelian categories and a Serre class `P` in `C`, the following four
statements are equivalent:
1. `G` sends every object of `P` to a zero object in `E`;
2. `G` inverts all morphisms in `P.isoModSerre`;
3. `ExactFunctor.of G` belongs to the essential image of precomposition by `serreQuotientFunctor P`
   on exact functor categories `(SerreQuotient P ⥤ₑ E) ⥤ (C ⥤ₑ E)`;
4. `G` factors up to natural isomorphism as `serreQuotientFunctor P ⋙ H` for an additive functor
   `H : SerreQuotient P ⥤ E` preserving finite limits and finite colimits. -/
theorem exact_factorization_tfae (P : ObjectProperty C) [P.IsSerreClass]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    List.TFAE
      [∀ X : C, P X → IsZero (G.obj X),
       P.isoModSerre.IsInvertedBy G,
       (ObjectProperty.SerreClassLocalization.whiskeringLeft
         (serreQuotientFunctor P) P E).essImage (ExactFunctor.of G),
       ∃ (H : SerreQuotient P ⥤ E) (_ : H.Additive)
         (_ : PreservesFiniteLimits H) (_ : PreservesFiniteColimits H),
         Nonempty (serreQuotientFunctor P ⋙ H ≅ G)] := by
  tfae_have 1 ↔ 2 := (isoModSerre_isInvertedBy_iff_kills_serreClass P G).symm
  tfae_have 1 ↔ 3 := (mem_essImage_whiskeringLeft_iff_kills_serreClass P G).symm
  tfae_have 1 → 4 := fun hkill ↦
    ⟨descExactFunctor P G hkill, inferInstance, inferInstance, inferInstance,
      ⟨descExactFunctorCompIso P G hkill⟩⟩
  tfae_have 4 → 1 := by
    rintro ⟨H, hAdd, _, _, ⟨e⟩⟩ X hX
    have hz : IsZero ((serreQuotientFunctor P).obj X) :=
      (serreQuotientFunctor_isZero_iff P X).mpr hX
    have hHz : IsZero (H.obj ((serreQuotientFunctor P).obj X)) := H.map_isZero hz
    exact (e.app X).isZero_iff.mp hHz
  tfae_finish

end UniversalExactFactorization

section GrothendieckGroupFactorization

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {E : Type u'} [Category.{v'} E] [Abelian E]

attribute [local instance] abelianOfIsSerreClass
  preservesFiniteLimits_inclusion preservesFiniteColimits_inclusion

/-- Group homomorphism `(ι_P)_* : K₀(P.FullSubcategory) →+ K₀(C)` induced on abelian Grothendieck
groups by the exact inclusion of a Serre class `P` in an essentially small abelian category `C`. -/
def serreSubcatInclusionK0Map (P : ObjectProperty C) [P.IsSerreClass] [EssentiallySmall.{w} C] :
    TauCeti.AbelianK0.{w} P.FullSubcategory →+ TauCeti.AbelianK0.{w} C :=
  TauCeti.AbelianK0.map P.ι

/-- Evaluating `serreSubcatInclusionK0Map P` on a generator `[X]`. -/
@[simp]
theorem serreSubcatInclusionK0Map_of (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w} C] (X : P.FullSubcategory) :
    serreSubcatInclusionK0Map P (TauCeti.AbelianK0.of X) = TauCeti.AbelianK0.of X.obj :=
  TauCeti.AbelianK0.map_of P.ι X

/-- The composite `(Q_P)_* ∘ (ι_P)_* : K₀(P.FullSubcategory) →+ K₀(SerreQuotient P)` vanishes
identically. -/
theorem serreQuotientK0Map_comp_inclusion_eq_zero (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} (SerreQuotient P)] :
    (serreQuotientK0Map P).comp (serreSubcatInclusionK0Map P) = 0 := by
  apply TauCeti.AbelianK0.hom_ext
  intro X
  rw [AddMonoidHom.comp_apply, serreSubcatInclusionK0Map_of, AddMonoidHom.zero_apply]
  exact serreQuotientK0Map_of_eq_zero_of_prop P X.property

/-- The Grothendieck group localization homomorphism `(Q_P)_* : K₀(C) →+ K₀(SerreQuotient P)` is
surjective because `serreQuotientFunctor P` is essentially surjective on objects. -/
theorem serreQuotientK0Map_surjective (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} (SerreQuotient P)] :
    Function.Surjective (serreQuotientK0Map P) := by
  have hess : (serreQuotientFunctor P).EssSurj :=
    Localization.essSurj (serreQuotientFunctor P) P.isoModSerre
  apply TauCeti.AbelianK0.surjective_of_forall_of_mem_range
  intro Y
  refine ⟨TauCeti.AbelianK0.of ((serreQuotientFunctor P).objPreimage Y), ?_⟩
  rw [serreQuotientK0Map_of]
  exact TauCeti.AbelianK0.of_congr ((serreQuotientFunctor P).objObjPreimageIso Y)

/-- **Induced Grothendieck group homomorphism** `K₀(SerreQuotient P) →+ K₀(E)` associated to an
exact additive functor `G : C ⥤ E` annihilating all objects in `P`. -/
def descExactFunctorK0Map (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w'} (SerreQuotient P)] [EssentiallySmall.{w''} E]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) :
    TauCeti.AbelianK0.{w'} (SerreQuotient P) →+ TauCeti.AbelianK0.{w''} E :=
  TauCeti.AbelianK0.map (descExactFunctor P G hG)

/-- Evaluating `descExactFunctorK0Map P G hG` on a generator `[Y]`. -/
@[simp]
theorem descExactFunctorK0Map_of (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w'} (SerreQuotient P)] [EssentiallySmall.{w''} E]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) (Y : SerreQuotient P) :
    descExactFunctorK0Map P G hG (TauCeti.AbelianK0.of Y) =
      TauCeti.AbelianK0.of ((descExactFunctor P G hG).obj Y) :=
  TauCeti.AbelianK0.map_of (descExactFunctor P G hG) Y

/-- `descExactFunctorK0Map P G hG` factors `AbelianK0.map G` across `serreQuotientK0Map P`. -/
theorem descExactFunctorK0Map_comp_serreQuotientK0Map (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} (SerreQuotient P)] [EssentiallySmall.{w''} E]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X)) :
    (descExactFunctorK0Map P G hG).comp (serreQuotientK0Map P) = TauCeti.AbelianK0.map G := by
  apply TauCeti.AbelianK0.hom_ext
  intro X
  rw [AddMonoidHom.comp_apply, serreQuotientK0Map_of, descExactFunctorK0Map_of,
    TauCeti.AbelianK0.map_of]
  exact TauCeti.AbelianK0.of_congr ((descExactFunctorCompIso P G hG).app X)

/-- `descExactFunctorK0Map P G hG` is the **unique** group homomorphism
`K₀(SerreQuotient P) →+ K₀(E)` whose precomposition with `serreQuotientK0Map P` equals
`AbelianK0.map G`. -/
theorem descExactFunctorK0Map_unique (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} (SerreQuotient P)] [EssentiallySmall.{w''} E]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (hG : ∀ X : C, P X → IsZero (G.obj X))
    (φ : TauCeti.AbelianK0.{w'} (SerreQuotient P) →+ TauCeti.AbelianK0.{w''} E)
    (hφ : φ.comp (serreQuotientK0Map P) = TauCeti.AbelianK0.map G) :
    φ = descExactFunctorK0Map P G hG := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := serreQuotientK0Map_surjective P y
  have h₁ := DFunLike.congr_fun hφ x
  have h₂ := DFunLike.congr_fun (descExactFunctorK0Map_comp_serreQuotientK0Map P G hG) x
  exact h₁.trans h₂.symm

end GrothendieckGroupFactorization

section TorsionSerreClass

/-- **Torsion object property** in `ModuleCat.{v} R` over a commutative ring `R`, selecting those
`R`-modules `M` for which every element is annihilated by a non-zero-divisor in `R⁰`. -/
@[expose]
def torsionModuleProp (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.IsTorsion R M

/-- Unfolding characterization of `torsionModuleProp R M`. -/
@[simp]
theorem torsionModuleProp_iff {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    torsionModuleProp R M ↔ Module.IsTorsion R M := by
  exact Iff.rfl

/-- Over an integral domain `R`, an `R`-module `M` satisfies `torsionModuleProp R` if and only if
every element of `M` is annihilated by a nonzero scalar in `R`. -/
theorem torsionModuleProp_iff_exists_ne_zero_smul {R : Type u} [CommRing R] [IsDomain R]
    (M : ModuleCat.{v} R) :
    torsionModuleProp R M ↔ ∀ x : M, ∃ r : R, r ≠ 0 ∧ r • x = 0 := by
  rw [torsionModuleProp_iff]
  constructor
  · intro hM x
    obtain ⟨a, ha⟩ := @hM x
    exact ⟨(a : R), nonZeroDivisors.ne_zero a.property, ha⟩
  · intro hM x
    obtain ⟨r, hr, hrx⟩ := hM x
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, hrx⟩

/-- `torsionModuleProp R` contains the canonical zero module. -/
instance instContainsZeroTorsionModuleProp (R : Type u) [CommRing R] :
    (torsionModuleProp.{v, u} R).ContainsZero where
  exists_zero := by
    refine ⟨0, Limits.isZero_zero (ModuleCat.{v} R), ?_⟩
    intro x
    refine ⟨1, ?_⟩
    have hid : (𝟙 (0 : ModuleCat.{v} R)) = 0 :=
      (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _
    have hx : x = 0 := ConcreteCategory.congr_hom hid x
    rw [hx, smul_zero]

/-- `torsionModuleProp R` is closed under categorical subobjects (injective `R`-linear maps). -/
instance instClosedUnderSubobjectsTorsionModuleProp (R : Type u) [CommRing R] :
    (torsionModuleProp.{v, u} R).IsClosedUnderSubobjects where
  prop_of_mono {M N} f hf hN x := by
    have hinj : Function.Injective f := (ModuleCat.mono_iff_injective f).mp hf
    obtain ⟨a, ha⟩ := @hN (f x)
    refine ⟨a, hinj ?_⟩
    have hmap : f (a • x) = a • f x := f.hom.map_smul_of_tower a x
    rw [hmap, ha, map_zero]

/-- `torsionModuleProp R` is closed under categorical quotients (surjective `R`-linear maps). -/
instance instClosedUnderQuotientsTorsionModuleProp (R : Type u) [CommRing R] :
    (torsionModuleProp.{v, u} R).IsClosedUnderQuotients where
  prop_of_epi {M N} f hf hM y := by
    have hsurj : Function.Surjective f := (ModuleCat.epi_iff_surjective f).mp hf
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨a, ha⟩ := @hM x
    refine ⟨a, ?_⟩
    have hmap : f (a • x) = a • f x := f.hom.map_smul_of_tower a x
    rw [← hmap, ha, map_zero]

/-- `torsionModuleProp R` is closed under short exact extensions in `ModuleCat.{v} R`. -/
instance instClosedUnderExtensionsTorsionModuleProp (R : Type u) [CommRing R] :
    (torsionModuleProp.{v, u} R).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ x₂ := by
    obtain ⟨b, hb⟩ := @h₃ (S.g x₂)
    have hgb : S.g ((b : R) • x₂) = 0 := by
      rw [LinearMap.map_smul, ← Submonoid.smul_def, hb]
    obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact ((b : R) • x₂) hgb
    obtain ⟨a, ha⟩ := @h₁ x₁
    refine ⟨a * b, ?_⟩
    rw [mul_smul, Submonoid.smul_def b, ← hx₁]
    have hfa : S.f (a • x₁) = a • S.f x₁ := S.f.hom.map_smul_of_tower a x₁
    rw [← hfa, ha, map_zero]

/-- **Torsion modules form a Serre class**: for every commutative ring `R` (and in particular every
commutative integral domain), `torsionModuleProp R` is a Serre class in `ModuleCat.{v} R`. -/
instance instIsSerreClassTorsionModuleProp (R : Type u) [CommRing R] :
    (torsionModuleProp.{v, u} R).IsSerreClass where

/-- The cyclic `ℤ`-module `ℤ / 2ℤ` belongs to `torsionModuleProp ℤ`. -/
theorem torsionModuleProp_zmod_two :
    torsionModuleProp ℤ (ModuleCat.of ℤ (ZMod 2)) := by
  rw [torsionModuleProp_iff_exists_ne_zero_smul]
  intro x
  refine ⟨2, by decide, ?_⟩
  change (2 : ℤ) • x = (0 : ZMod 2)
  fin_cases x
  · decide
  · decide

/-- Because `ℤ / 2ℤ` is torsion over `ℤ`, its image in the Gabriel–Serre quotient
`SerreQuotient (torsionModuleProp ℤ)` is a zero object. -/
theorem isZero_serreQuotient_zmod_two :
    IsZero ((serreQuotientFunctor (torsionModuleProp ℤ)).obj (ModuleCat.of ℤ (ZMod 2))) :=
  (serreQuotientFunctor_isZero_iff (torsionModuleProp ℤ) (ModuleCat.of ℤ (ZMod 2))).mpr
    torsionModuleProp_zmod_two

/-- The regular rank-one module `ℤ` does **not** belong to `torsionModuleProp ℤ`. -/
theorem not_torsionModuleProp_int :
    ¬ torsionModuleProp ℤ (ModuleCat.of ℤ ℤ) := by
  rw [torsionModuleProp_iff_exists_ne_zero_smul]
  intro h
  obtain ⟨r, hr_ne, hr_eq⟩ := h (1 : ℤ)
  have hr_zero : r = 0 := by
    simpa using hr_eq
  exact hr_ne hr_zero

/-- Because `ℤ` is torsion-free and nonzero, its image in `SerreQuotient (torsionModuleProp ℤ)` is
not a zero object. -/
theorem not_isZero_serreQuotient_int :
    ¬ IsZero ((serreQuotientFunctor (torsionModuleProp ℤ)).obj (ModuleCat.of ℤ ℤ)) :=
  mt (serreQuotientFunctor_isZero_iff (torsionModuleProp ℤ) (ModuleCat.of ℤ ℤ)).mp
    not_torsionModuleProp_int

/-- Endomorphism `μ₂ : ℤ ⟶ ℤ` in `ModuleCat ℤ` given by multiplication by `2`. -/
def mulTwoIntHom : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ (2 : ℤ))

/-- Multiplication by `2` on `ℤ` is not an isomorphism in `ModuleCat ℤ` because `1` is not in its
image. -/
theorem not_isIso_mulTwoIntHom : ¬ IsIso mulTwoIntHom := by
  intro hiso
  have hepi : Epi mulTwoIntHom := inferInstance
  have hsurj : Function.Surjective mulTwoIntHom :=
    (ModuleCat.epi_iff_surjective mulTwoIntHom).mp hepi
  obtain ⟨k, hk⟩ := hsurj (1 : ℤ)
  have hk' : (2 : ℤ) * k = 1 := hk
  omega

/-- Multiplication by `2` on `ℤ` becomes an isomorphism in `SerreQuotient (torsionModuleProp ℤ)`
because it is injective and its cokernel is annihilated by `2 ∈ ℤ⁰`. -/
theorem isIso_serreQuotient_mulTwoIntHom :
    IsIso ((serreQuotientFunctor (torsionModuleProp ℤ)).map mulTwoIntHom) := by
  have hmono : Mono mulTwoIntHom := by
    rw [ModuleCat.mono_iff_injective]
    change ∀ a b : ℤ, (2 : ℤ) * a = (2 : ℤ) * b → a = b
    intro a b hab
    omega
  rw [serreQuotientFunctor_isIso_iff_of_mono]
  rw [torsionModuleProp_iff_exists_ne_zero_smul]
  intro y
  have hsurj : Function.Surjective (cokernel.π mulTwoIntHom) :=
    (ModuleCat.epi_iff_surjective (cokernel.π mulTwoIntHom)).mp inferInstance
  obtain ⟨n, rfl⟩ := hsurj y
  refine ⟨2, by decide, ?_⟩
  rw [two_smul, ← map_add]
  have hmul : n + n = mulTwoIntHom n := (two_mul (n : ℤ)).symm
  rw [hmul]
  exact ConcreteCategory.congr_hom (cokernel.condition mulTwoIntHom) n

end TorsionSerreClass

end PaperLib.Algebra.KTheory.SerreQuotientTheory
