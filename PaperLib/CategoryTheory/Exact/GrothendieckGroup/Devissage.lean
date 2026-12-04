module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Filtration.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian

import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Finite Subobject Filtrations, Serre Closure, and Quillen's Dévissage Theorem

This module develops finite subobject filtrations relative to an object property `P` in an abelian
category `A`, bridges inductive `FiniteFiltration P` witnesses with Mathlib's functorial
`CategoryTheory.Filtration X (Fin (m + 1))` diagrams in `MonoOver X`, characterizes the filtrable
closure `hasFiniteFiltration P` as the smallest Serre subcategory of `A` containing `P`, proves
refinement invariance and short-exact additivity of filtration classes in
`TauCeti.AbelianK0 P.FullSubcategory`, establishes Quillen's relative and global dévissage theorems
for abelian Grothendieck groups, and formalizes the nilpotent annihilator specialization on
finitely generated `ℤ/4ℤ`-modules (`FGModuleCat.{0} (ZMod 4)`), separating abelian dévissage from
Serre subcategories and from split `K₀`.

## Main definitions

* `PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration`,
  `PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration`: inductive finite `P`-filtrations
  and the object property of filtrable objects, with `ofIso`, `single`, and `length`.
* `PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration.toFiltration`,
  `PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration.ofFiltrationOfExistsIso`,
  `PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration.ofFiltration`: explicit bridge between
  inductive `FiniteFiltration P` witnesses and finite `CategoryTheory.Filtration X (Fin (m + 1))`
  diagrams in `MonoOver X`.
* `PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration.filtrationClass`,
  `PaperLib.AbelianK0.devissageClass`: refinement-invariant, short-exact-additive dévissage class
  in `TauCeti.AbelianK0 P.FullSubcategory`.
* `PaperLib.AbelianK0.devissageSubcategoryEquiv`, `PaperLib.AbelianK0.devissageEquiv`: Quillen's
  relative and global dévissage isomorphisms `K₀ᵃᵇ(P) ≃+ K₀ᵃᵇ(Filt(P))` and `K₀ᵃᵇ(P) ≃+ K₀ᵃᵇ(A)`.
* `PaperLib.CategoryTheory.ObjectProperty.twoTorsionProp`: finitely generated `ℤ/4ℤ`-modules
  annihilated by `2`.

## Main results

* `PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration_iff_exists_filtration_iso`,
  `PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration_iff_exists_filtration`: equivalence
  between `hasFiniteFiltration P` and finite `CategoryTheory.Filtration` diagrams.
* `PaperLib.CategoryTheory.ObjectProperty.instIsSerreClassHasFiniteFiltration`,
  `PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration_le_iff`: Serre closure of subobject-
  and quotient-closed properties and its minimality among Serre subcategories.
* `PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration.filtrationClass_eq`,
  `PaperLib.AbelianK0.devissageClass_shortExact`,
  `PaperLib.AbelianK0.bijective_map_ι_of_forall_hasFiniteFiltration`: refinement invariance,
  short-exact additivity, and Quillen's dévissage bijection.
* `PaperLib.CategoryTheory.ObjectProperty.bijective_abelianK0_map_twoTorsionProp`,
  `PaperLib.CategoryTheory.ObjectProperty.not_surjective_splitK0_map_twoTorsionProp`: nilpotent
  annihilator dévissage on `FGModuleCat.{0} (ZMod 4)` and separation from Serre subcategories and
  `SplitK0`.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics 341, Springer, 1973,
  85–147, DOI `10.1007/bfb0067053`.
* Charles A. Weibel, *The K-Book: An Introduction to Algebraic K-theory*, AMS, 2013.
* Pierre Gabriel, *Des catégories abéliennes*, Bull. Soc. Math. France 90 (1962), 323–448,
  DOI `10.24033/bsmf.1583`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace PaperLib.CategoryTheory.ObjectProperty

section AbelianSubcategoryInstances

variable {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A)

/-- An object property in an abelian category containing zero objects and closed under binary
products is closed under all finite products. -/
scoped instance instIsClosedUnderFiniteProductsOfBinary [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] :
    P.IsClosedUnderFiniteProducts := by
  have := _root_.CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  exact _root_.CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- An object property in an abelian category containing zero objects and closed under kernels and
binary products is closed under all finite limits, so `P.ι` preserves finite limits. -/
scoped instance instIsClosedUnderFiniteLimitsOfKernels [P.ContainsZero] [P.IsClosedUnderKernels]
    [P.IsClosedUnderBinaryProducts] : P.IsClosedUnderFiniteLimits := by
  have := _root_.CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  have : HasEqualizers P.FullSubcategory := Preadditive.hasEqualizers_of_hasKernels
  have := preservesBinaryBiproducts_of_preservesBinaryProducts P.ι
  have : ∀ ⦃X Y : P.FullSubcategory⦄ (f : X ⟶ Y), PreservesLimit (parallelPair f 0) P.ι :=
    P.preservesKernels_ι
  have : PreservesFiniteLimits P.ι := Functor.preservesFiniteLimits_of_preservesKernels P.ι
  have : HasFiniteLimits P.FullSubcategory := hasFiniteLimits_of_hasEqualizers_and_finite_products
  exact ⟨fun J _ _ => P.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι J⟩

/-- An object property in an abelian category containing zero objects and closed under cokernels and
binary products is closed under all finite colimits, so `P.ι` preserves finite colimits. -/
scoped instance instIsClosedUnderFiniteColimitsOfCokernels [P.ContainsZero]
    [P.IsClosedUnderCokernels] [P.IsClosedUnderBinaryProducts] :
    P.IsClosedUnderFiniteColimits := by
  have := _root_.CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := P.FullSubcategory)
  have : HasCoequalizers P.FullSubcategory := Preadditive.hasCoequalizers_of_hasCokernels
  have := preservesBinaryBiproducts_of_preservesBinaryProducts P.ι
  have : ∀ ⦃X Y : P.FullSubcategory⦄ (f : X ⟶ Y), PreservesColimit (parallelPair f 0) P.ι :=
    P.preservesCokernels_ι
  have : PreservesFiniteColimits P.ι := Functor.preservesFiniteColimits_of_preservesCokernels P.ι
  have : HasFiniteColimits P.FullSubcategory :=
    hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  exact ⟨fun J _ _ => P.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι J⟩

/-- Every Serre class in an abelian category is closed under binary products. -/
scoped instance instIsClosedUnderBinaryProductsOfIsSerreClass [P.IsSerreClass] :
    P.IsClosedUnderBinaryProducts :=
  P.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY => P.prop_biprod hX hY

/-- Every full subcategory of an essentially small category is essentially small. -/
scoped instance instEssentiallySmallFullSubcategoryOfAmbient {C : Type u} [Category.{v} C]
    [_root_.CategoryTheory.EssentiallySmall.{w} C] (R : ObjectProperty C) :
    _root_.CategoryTheory.EssentiallySmall.{w} R.FullSubcategory := by
  have : LocallySmall.{w} C := locallySmall_of_essentiallySmall C
  infer_instance

/-- The inclusion functor between full subcategories closed under finite limits preserves finite
limits. -/
scoped instance instPreservesFiniteLimitsIotaOfLE {P Q : ObjectProperty A}
    [P.IsClosedUnderFiniteLimits] [Q.IsClosedUnderFiniteLimits] (hPQ : P ≤ Q) :
    PreservesFiniteLimits (_root_.CategoryTheory.ObjectProperty.ιOfLE hPQ) := by
  have : PreservesFiniteLimits (_root_.CategoryTheory.ObjectProperty.ιOfLE hPQ ⋙ Q.ι) :=
    preservesFiniteLimits_of_natIso
      (_root_.CategoryTheory.ObjectProperty.ιOfLECompιIso hPQ).symm
  exact preservesFiniteLimits_of_reflects_of_preserves
    (_root_.CategoryTheory.ObjectProperty.ιOfLE hPQ) Q.ι

/-- The inclusion functor between full subcategories closed under finite colimits preserves finite
colimits. -/
scoped instance instPreservesFiniteColimitsIotaOfLE {P Q : ObjectProperty A}
    [P.IsClosedUnderFiniteColimits] [Q.IsClosedUnderFiniteColimits] (hPQ : P ≤ Q) :
    PreservesFiniteColimits (_root_.CategoryTheory.ObjectProperty.ιOfLE hPQ) := by
  have : PreservesFiniteColimits (_root_.CategoryTheory.ObjectProperty.ιOfLE hPQ ⋙ Q.ι) :=
    preservesFiniteColimits_of_natIso
      (_root_.CategoryTheory.ObjectProperty.ιOfLECompιIso hPQ).symm
  exact preservesFiniteColimits_of_reflects_of_preserves
    (_root_.CategoryTheory.ObjectProperty.ιOfLE hPQ) Q.ι

end AbelianSubcategoryInstances

section FiniteFiltration

variable {A : Type u} [Category.{v} A] [Abelian A]

private lemma shortExact_conjIso {S : ShortComplex A} (hS : S.ShortExact) {Y : A} (e : S.X₂ ≅ Y) :
    (ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp [S.zero])).ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (Iso.refl S.X₁) e (Iso.refl S.X₃) (by simp) (by simp)) hS

private lemma comp_cokernel_π_image_ι {X Y : A} (g : X ⟶ Y) :
    g ≫ cokernel.π (Abelian.image.ι g) = 0 :=
  calc g ≫ cokernel.π (Abelian.image.ι g)
    _ = (Abelian.factorThruImage g ≫ Abelian.image.ι g) ≫ cokernel.π (Abelian.image.ι g) := by
        rw [Abelian.image.fac]
    _ = Abelian.factorThruImage g ≫ Abelian.image.ι g ≫ cokernel.π (Abelian.image.ι g) :=
        Category.assoc _ _ _
    _ = 0 := by rw [cokernel.condition, comp_zero]

/-- Inductive witness of a finite `P`-filtration of an object `X : A` in an abelian category, built
from zero objects and short exact extensions whose quotient lies in `P`. -/
inductive FiniteFiltration (P : ObjectProperty A) : A → Type (max u v)
  /-- Any zero object admits the trivial zero-step filtration. -/
  | zero {X : A} (hX : IsZero X) : FiniteFiltration P X
  /-- Given a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`, a finite `P`-filtration of `S.X₁`,
  and a proof `P S.X₃`, extend to a finite `P`-filtration of `S.X₂`. -/
  | snoc {S : ShortComplex A} (hS : S.ShortExact) (F₁ : FiniteFiltration P S.X₁)
      (h₃ : P S.X₃) : FiniteFiltration P S.X₂

namespace FiniteFiltration

variable {P : ObjectProperty A}

/-- Transport a finite `P`-filtration along an isomorphism `e : X ≅ Y`. -/
noncomputable def ofIso {X Y : A} (e : X ≅ Y) : FiniteFiltration P X → FiniteFiltration P Y
  | .zero hX => .zero (hX.of_iso e.symm)
  | .snoc hS F₁ h₃ => .snoc (shortExact_conjIso hS e) F₁ h₃

/-- Construct a one-step finite `P`-filtration of any object `X` satisfying `P`, via the split
short exact sequence `0 ⟶ 0 ⟶ X ⟶ X ⟶ 0`. -/
noncomputable def single {X : A} (hX : P X) : FiniteFiltration P X :=
  .snoc (S := ShortComplex.mk (0 : (0 : A) ⟶ X) (𝟙 X) (by simp))
    (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero A) inferInstance).shortExact
    (.zero (isZero_zero A)) hX

/-- The step count (number of extension steps) of a finite `P`-filtration. -/
def length : ∀ {X : A}, FiniteFiltration P X → ℕ
  | _, .zero _ => 0
  | _, .snoc _ F₁ _ => F₁.length + 1

@[simp, grind =]
lemma length_zero {X : A} (hX : IsZero X) : (zero (P := P) hX).length = 0 := (rfl)

@[simp, grind =]
lemma length_snoc {S : ShortComplex A} (hS : S.ShortExact) (F₁ : FiniteFiltration P S.X₁)
    (h₃ : P S.X₃) : (snoc hS F₁ h₃).length = F₁.length + 1 := (rfl)

@[simp, grind =]
lemma length_ofIso {X Y : A} (e : X ≅ Y) (F : FiniteFiltration P X) :
    (F.ofIso e).length = F.length := by
  cases F <;> rfl

@[simp, grind =]
lemma length_single {X : A} (hX : P X) : (single hX).length = 1 := (rfl)

end FiniteFiltration

/-- The object property consisting of objects `X : A` that admit at least one finite
`P`-filtration. -/
def hasFiniteFiltration (P : ObjectProperty A) : ObjectProperty A :=
  fun X ↦ Nonempty (FiniteFiltration P X)

/-- Definitional unfolding of `PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration`. -/
lemma hasFiniteFiltration_def (P : ObjectProperty A) :
    hasFiniteFiltration P = fun X ↦ Nonempty (FiniteFiltration P X) := (rfl)

/-- An object belongs to `hasFiniteFiltration P` iff it admits a finite `P`-filtration. -/
@[simp, grind =]
lemma mem_hasFiniteFiltration_iff (P : ObjectProperty A) (X : A) :
    hasFiniteFiltration P X ↔ Nonempty (FiniteFiltration P X) := Iff.rfl

/-- Every object satisfying `P` admits a one-step finite `P`-filtration (`P ≤ Filt(P)`). -/
theorem le_hasFiniteFiltration (P : ObjectProperty A) : P ≤ hasFiniteFiltration P :=
  fun _ hX ↦ ⟨.single hX⟩

/-- `hasFiniteFiltration P` contains zero objects for any object property `P`. -/
instance instContainsZeroHasFiniteFiltration (P : ObjectProperty A) :
    (hasFiniteFiltration P).ContainsZero where
  exists_zero := ⟨0, isZero_zero A, ⟨.zero (isZero_zero A)⟩⟩

/-- `hasFiniteFiltration P` is closed under isomorphisms for any object property `P`. -/
instance instIsClosedUnderIsomorphismsHasFiniteFiltration (P : ObjectProperty A) :
    (hasFiniteFiltration P).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨F⟩ ↦ ⟨F.ofIso e⟩

private theorem hasFiniteFiltration_X₂_aux {P : ObjectProperty A} {Z : A}
    (F₃ : FiniteFiltration P Z) :
    ∀ {S : ShortComplex A} (_ : S.ShortExact) (_ : S.X₃ ≅ Z),
      hasFiniteFiltration P S.X₁ → hasFiniteFiltration P S.X₂ := by
  induction F₃ with
  | zero hZ =>
      rintro S hS e ⟨F₁⟩
      have : IsIso S.f := hS.isIso_f_iff.mpr (hZ.of_iso e)
      exact ⟨F₁.ofIso (asIso S.f)⟩
  | @snoc T hT _ hT₃ ih =>
      intro S hS e h₁
      have hTe := shortExact_conjIso hT e.symm
      obtain ⟨_, c, _, _, hc, _, hS_outer, hS_inner, -, -⟩ :=
        (TauCeti.ExactStructure.abelian A).exists_conflation_comp'
          ((TauCeti.ExactStructure.abelian_conflation _).mpr hTe)
          ((TauCeti.ExactStructure.abelian_conflation
            (ShortComplex.mk S.f S.g S.zero)).mpr hS)
      obtain ⟨FB₁⟩ := ih ((TauCeti.ExactStructure.abelian_conflation _).mp hS_inner)
        (Iso.refl T.X₁) h₁
      exact ⟨.snoc (S := ShortComplex.mk c (S.g ≫ e.hom ≫ T.g) hc)
        ((TauCeti.ExactStructure.abelian_conflation _).mp hS_outer) FB₁ hT₃⟩

/-- `hasFiniteFiltration P` is closed under extensions for any object property `P`. -/
instance instIsClosedUnderExtensionsHasFiniteFiltration (P : ObjectProperty A) :
    (hasFiniteFiltration P).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ := fun ⟨F₃⟩ ↦
    hasFiniteFiltration_X₂_aux F₃ hS (Iso.refl _) h₁

private noncomputable def isLimitZeroKernelFork {Z X W : A} (hZ : IsZero Z) (g : X ⟶ W) [Mono g] :
    IsLimit (KernelFork.ofι (0 : Z ⟶ X) (zero_comp : (0 : Z ⟶ X) ≫ g = 0)) :=
  KernelFork.IsLimit.ofι _ _ (fun _ _ => 0)
    (fun _ hk => by rw [zero_comp]; exact ((cancel_mono g).1 (by simpa using hk)).symm)
    (fun _ _ _ _ => hZ.eq_of_tgt _ _)

/-- The `3 × 3` diagram step comparing two short exact sequences `S` and `T` with common middle
object `S.X₂`: letting `φ = S.f ≫ v : S.X₁ ⟶ T.X₃`, `ker φ` embeds into `T.X₁` with cokernel `Q'`,
giving short exact sequences `0 ⟶ ker φ ⟶ S.X₁ ⟶ im φ ⟶ 0`, `0 ⟶ ker φ ⟶ T.X₁ ⟶ Q' ⟶ 0`, and
`0 ⟶ Q' ⟶ S.X₃ ⟶ coker(im φ ↪ T.X₃) ⟶ 0`. -/
private theorem nine_lemma_step {S T : ShortComplex A} (hS : S.ShortExact)
    {u : T.X₁ ⟶ S.X₂} {v : S.X₂ ⟶ T.X₃} {huv : u ≫ v = 0}
    (hT : (ShortComplex.mk u v huv).ShortExact) :
    let φ : S.X₁ ⟶ T.X₃ := S.f ≫ v
    ∃ (i' : kernel φ ⟶ T.X₁) (ubar : cokernel i' ⟶ S.X₃)
      (qB : S.X₃ ⟶ cokernel (Abelian.image.ι φ))
      (h_im_zero : kernel.ι φ ≫ Abelian.factorThruImage φ = 0)
      (hz : ubar ≫ qB = 0),
      (ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ) h_im_zero).ShortExact ∧
      (ShortComplex.mk i' (cokernel.π i') (cokernel.condition i')).ShortExact ∧
      (ShortComplex.mk ubar qB hz).ShortExact := by
  intro φ
  have hi : Mono S.f := hS.mono_f
  have hp : Epi S.g := hS.epi_g
  let T' : ShortComplex A := ShortComplex.mk u v huv
  have hu : Mono T'.f := hT.mono_f
  have hv : Epi T'.g := hT.epi_g
  let i' : kernel φ ⟶ T.X₁ :=
    hT.exact.lift (kernel.ι φ ≫ S.f) (by
      change (kernel.ι φ ≫ S.f) ≫ v = 0; rw [Category.assoc]; exact kernel.condition φ)
  have hi'u : i' ≫ u = kernel.ι φ ≫ S.f := hT.exact.lift_f _ _
  have hi'_mono : Mono i' := mono_of_mono_fac hi'u
  have h_im_zero : kernel.ι φ ≫ Abelian.factorThruImage φ = 0 := by
    rw [← cancel_mono (Abelian.image.ι φ), Category.assoc, Abelian.image.fac, zero_comp]
    exact kernel.condition φ
  have hS_im : (ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ) h_im_zero).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun k hk => kernel.lift φ k (by rw [← Abelian.image.fac φ, ← Category.assoc, hk, zero_comp]))
      (fun _ _ => by simp)
      (fun _ _ _ hm => by apply Fork.IsLimit.hom_ext (kernelIsKernel φ); simpa using hm)))
      inferInstance inferInstance
  have hS_X' : (ShortComplex.mk i' (cokernel.π i') (cokernel.condition i')).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i') hi'_mono inferInstance
  let ubar : cokernel i' ⟶ S.X₃ :=
    cokernel.desc i' (u ≫ S.g) (by rw [← Category.assoc, hi'u, Category.assoc, S.zero, comp_zero])
  have hubar : cokernel.π i' ≫ ubar = u ≫ S.g := cokernel.π_desc _ _ _
  have hv_cond : S.f ≫ v ≫ cokernel.π (Abelian.image.ι φ) = 0 := by
    rw [← Category.assoc]; exact comp_cokernel_π_image_ι φ
  let qB : S.X₃ ⟶ cokernel (Abelian.image.ι φ) :=
    hS.exact.desc (v ≫ cokernel.π (Abelian.image.ι φ)) hv_cond
  have hqB : S.g ≫ qB = v ≫ cokernel.π (Abelian.image.ι φ) := hS.exact.g_desc _ _
  have hz : ubar ≫ qB = 0 := by
    rw [← cancel_epi (cokernel.π i'), ← Category.assoc, hubar, Category.assoc, hqB,
      ← Category.assoc, huv, zero_comp, comp_zero]
  let snake : ShortComplex.SnakeInput A :=
    { L₀ := ShortComplex.mk (0 : (0 : A) ⟶ 0) (0 : (0 : A) ⟶ 0) (by simp)
      L₁ := ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ) h_im_zero
      L₂ := T'
      L₃ := ShortComplex.mk ubar qB hz
      v₀₁ := 0
      v₁₂ := { τ₁ := i', τ₂ := S.f, τ₃ := Abelian.image.ι φ,
               comm₁₂ := hi'u, comm₂₃ := (Abelian.image.fac φ).symm }
      v₂₃ := { τ₁ := cokernel.π i', τ₂ := S.g, τ₃ := cokernel.π (Abelian.image.ι φ),
               comm₁₂ := hubar, comm₂₃ := hqB }
      w₀₂ := by simp
      w₁₃ := by ext; exacts [cokernel.condition i', S.zero, cokernel.condition (Abelian.image.ι φ)]
      h₀ := by
        apply ShortComplex.isLimitOfIsLimitπ <;> apply (KernelFork.isLimitMapConeEquiv _ _).2
        exacts [isLimitZeroKernelFork (isZero_zero A) i',
          isLimitZeroKernelFork (isZero_zero A) S.f,
          isLimitZeroKernelFork (isZero_zero A) (Abelian.image.ι φ)]
      h₃ := by
        apply ShortComplex.isColimitOfIsColimitπ <;>
          apply (CokernelCofork.isColimitMapCoconeEquiv _ _).2
        exacts [cokernelIsCokernel i', hS.gIsCokernel, cokernelIsCokernel (Abelian.image.ι φ)]
      L₁_exact := hS_im.exact
      epi_L₁_g := by dsimp; infer_instance
      L₂_exact := hT.exact
      mono_L₂_f := hu }
  have h0 : snake.L₂'.f = 0 := (isZero_zero A).eq_of_src _ _
  exact ⟨i', ubar, qB, h_im_zero, hz, hS_im, hS_X',
    ShortComplex.ShortExact.mk' snake.L₃_exact
      ((snake.L₂'.exact_iff_mono h0).1 snake.L₂'_exact) snake.epi_L₃_g⟩

section SerreClosure

variable (P : ObjectProperty A) [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]

private theorem hasFiniteFiltration_outer_of_shortExact {X : A} (F : FiniteFiltration P X) :
    ∀ {S : ShortComplex A} (_ : S.ShortExact) (_ : S.X₂ ≅ X),
      hasFiniteFiltration P S.X₁ ∧ hasFiniteFiltration P S.X₃ := by
  induction F with
  | zero hZ =>
      intro S hS e
      have hX₂ : IsZero S.X₂ := hZ.of_iso e
      have := hS.mono_f
      have := hS.epi_g
      exact ⟨⟨.zero (IsZero.of_mono S.f hX₂)⟩, ⟨.zero (IsZero.of_epi S.g hX₂)⟩⟩
  | @snoc T hT _ hT₃ ih =>
      intro S hS e
      have hTe := shortExact_conjIso hT e.symm
      obtain ⟨_, _, _, _, _, hS_im, hS_X', hS_Q⟩ := nine_lemma_step hS (T := T) hTe
      obtain ⟨⟨FK⟩, ⟨FQ'⟩⟩ := ih hS_X' (Iso.refl T.X₁)
      let φ : S.X₁ ⟶ T.X₃ := S.f ≫ e.hom ≫ T.g
      exact ⟨⟨.snoc hS_im FK (P.prop_of_mono (Abelian.image.ι φ) hT₃)⟩,
        ⟨.snoc hS_Q FQ' (P.prop_of_epi (cokernel.π (Abelian.image.ι φ)) hT₃)⟩⟩

/-- When `P` is closed under subobjects and quotients, `hasFiniteFiltration P` is closed under
subobjects. -/
instance instIsClosedUnderSubobjectsHasFiniteFiltration :
    (hasFiniteFiltration P).IsClosedUnderSubobjects where
  prop_of_mono {_ Y} f _ := fun ⟨FY⟩ ↦
    (hasFiniteFiltration_outer_of_shortExact P FY
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance)
      (Iso.refl Y)).1

/-- When `P` is closed under subobjects and quotients, `hasFiniteFiltration P` is closed under
quotients. -/
instance instIsClosedUnderQuotientsHasFiniteFiltration :
    (hasFiniteFiltration P).IsClosedUnderQuotients where
  prop_of_epi {X _} f _ := fun ⟨FX⟩ ↦
    (hasFiniteFiltration_outer_of_shortExact P FX
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f) inferInstance inferInstance)
      (Iso.refl X)).2

/-- **Serre closure via finite filtrations.** If `P` is closed under subobjects and quotients in an
abelian category `A`, then `hasFiniteFiltration P` is a Serre subcategory of `A`. -/
instance instIsSerreClassHasFiniteFiltration : (hasFiniteFiltration P).IsSerreClass where

private theorem prop_of_finiteFiltration_of_le {Q S : ObjectProperty A} [S.IsSerreClass]
    (h : Q ≤ S) {X : A} (F : FiniteFiltration Q X) : S X := by
  induction F with
  | zero hZ => exact S.prop_of_isZero hZ
  | snoc hE _ h₃ ih => exact S.prop_X₂_of_shortExact hE ih (h _ h₃)

/-- **Minimality of `hasFiniteFiltration Q` among Serre subcategories**: for every Serre class `S`
in `A`, `hasFiniteFiltration Q ≤ S` if and only if `Q ≤ S`. -/
theorem hasFiniteFiltration_le_iff {Q S : ObjectProperty A} [S.IsSerreClass] :
    hasFiniteFiltration Q ≤ S ↔ Q ≤ S :=
  ⟨fun h ↦ (le_hasFiniteFiltration Q).trans h,
    fun h _ ⟨F⟩ ↦ prop_of_finiteFiltration_of_le h F⟩

end SerreClosure

end FiniteFiltration

section CategoryFiltrationBridge

variable {A : Type u} [Category.{v} A]

namespace FiniteFiltration

private lemma monoOver_arrow_of_eq {X : A} {M N : MonoOver X} (h : M = N) :
    M.arrow = eqToHom (congrArg (fun K : MonoOver X ↦ K.obj.left) h) ≫ N.arrow := by
  subst h
  simp

private noncomputable def snocFiltrationObj {X₁ X₂ : A} (f : X₁ ⟶ X₂) [Mono f] {n : ℕ}
    (G : CategoryTheory.Filtration X₁ (Fin (n + 1))) (k : Fin (n + 2)) : MonoOver X₂ :=
  Fin.lastCases (MonoOver.mk (𝟙 X₂)) (fun i ↦ (MonoOver.map f).obj (G.toMonoOver.obj i)) k

private lemma snocFiltrationObj_last {X₁ X₂ : A} (f : X₁ ⟶ X₂) [Mono f] {n : ℕ}
    (G : CategoryTheory.Filtration X₁ (Fin (n + 1))) :
    snocFiltrationObj f G (Fin.last (n + 1)) = MonoOver.mk (𝟙 X₂) :=
  Fin.lastCases_last

private lemma snocFiltrationObj_castSucc {X₁ X₂ : A} (f : X₁ ⟶ X₂) [Mono f] {n : ℕ}
    (G : CategoryTheory.Filtration X₁ (Fin (n + 1))) (i : Fin (n + 1)) :
    snocFiltrationObj f G i.castSucc = (MonoOver.map f).obj (G.toMonoOver.obj i) :=
  Fin.lastCases_castSucc i

private noncomputable def snocFiltration {X₁ X₂ : A} (f : X₁ ⟶ X₂) [Mono f] {n : ℕ}
    (G : CategoryTheory.Filtration X₁ (Fin (n + 1))) :
    CategoryTheory.Filtration X₂ (Fin (n + 2)) where
  toMonoOver :=
    { obj := snocFiltrationObj f G
      map := fun {a b} h ↦
        if hb : b.val < n + 1 then
          have ha : a.val < n + 1 := Nat.lt_of_le_of_lt (leOfHom h) hb
          let ia : Fin (n + 1) := a.castLT ha
          let ib : Fin (n + 1) := b.castLT hb
          eqToHom (by rw [← Fin.castSucc_castLT a ha, snocFiltrationObj_castSucc]) ≫
            (MonoOver.map f).map (G.toMonoOver.map (homOfLE (show ia ≤ ib from leOfHom h))) ≫
            eqToHom (by rw [← Fin.castSucc_castLT b hb, snocFiltrationObj_castSucc])
        else
          have hbl : b = Fin.last (n + 1) := Fin.eq_last_of_not_lt hb
          have hlast : snocFiltrationObj f G b = MonoOver.mk (𝟙 X₂) :=
            hbl ▸ snocFiltrationObj_last f G
          MonoOver.homMk (g := MonoOver.mk (𝟙 X₂)) (snocFiltrationObj f G a).arrow
            (Category.comp_id _) ≫ eqToHom hlast.symm
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }

private lemma filtration_ι_naturality {X : A} {I : Type*} [Category I]
    (G : CategoryTheory.Filtration X I) {i j : I} (h : i ⟶ j) :
    G.diagram.map h ≫ G.ι.app j = G.ι.app i := by
  simpa using G.ι.naturality h

private lemma mono_filtration_diagram_map {X : A} {I : Type*} [Category I]
    (G : CategoryTheory.Filtration X I) {i j : I} (h : i ⟶ j) :
    Mono (G.diagram.map h) :=
  mono_of_mono_fac (filtration_ι_naturality G h)

private noncomputable def initFiltration {X : A} {m : ℕ}
    (G : CategoryTheory.Filtration X (Fin (m + 2))) :
    CategoryTheory.Filtration (G.obj (Fin.last m).castSucc) (Fin (m + 1)) where
  toMonoOver :=
    { obj := fun i ↦
        have : Mono (G.diagram.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr i.le_last))) :=
          mono_filtration_diagram_map G _
        MonoOver.mk (G.diagram.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr i.le_last)))
      map := fun {i j} h ↦
        MonoOver.homMk
          (G.diagram.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr (leOfHom h))) :
            G.obj i.castSucc ⟶ G.obj j.castSucc)
          (by
            change G.diagram.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr (leOfHom h))) ≫
              G.diagram.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr j.le_last)) =
              G.diagram.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr i.le_last))
            rw [← Functor.map_comp]
            rfl)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }

variable [Abelian A] {P : ObjectProperty A}

/-- The functorial `CategoryTheory.Filtration X (Fin (F.length + 1))` associated to a finite
`P`-filtration `F : FiniteFiltration P X`. -/
noncomputable def toFiltration :
    ∀ {X : A} (F : FiniteFiltration P X), CategoryTheory.Filtration X (Fin (F.length + 1))
  | X, .zero _ =>
      ⟨{ obj := fun _ ↦ MonoOver.mk (𝟙 X)
         map := fun _ ↦ 𝟙 (MonoOver.mk (𝟙 X)) }⟩
  | _, @snoc _ _ _ _ S hS F₁ _ =>
      have : Mono S.f := hS.mono_f
      snocFiltration S.f F₁.toFiltration

/-- The initial term `F.toFiltration.obj 0` of the filtration associated to a finite
`P`-filtration is a zero object. -/
theorem isZero_toFiltration_obj_zero {X : A} (F : FiniteFiltration P X) :
    IsZero (F.toFiltration.obj 0) := by
  induction F with
  | zero hX => exact hX
  | @snoc S hS F₁ h₃ ih =>
      have : Mono S.f := hS.mono_f
      have h0 : (0 : Fin (F₁.length + 2)) = (0 : Fin (F₁.length + 1)).castSucc := rfl
      change IsZero ((snocFiltrationObj S.f F₁.toFiltration 0).obj.left)
      rw [h0, snocFiltrationObj_castSucc]
      exact ih

/-- The top term `F.toFiltration.obj (Fin.last F.length)` equals the ambient object `X`. -/
@[grind =]
lemma toFiltration_obj_last {X : A} (F : FiniteFiltration P X) :
    F.toFiltration.obj (Fin.last F.length) = X := by
  cases F with
  | zero _ => rfl
  | @snoc S hS F₁ _ =>
      have : Mono S.f := hS.mono_f
      change (snocFiltrationObj S.f F₁.toFiltration (Fin.last (F₁.length + 1))).obj.left = S.X₂
      rw [snocFiltrationObj_last]
      rfl

/-- The top inclusion `F.toFiltration.ι.app (Fin.last F.length)` equals `eqToHom ... ≫ 𝟙 X`. -/
lemma toFiltration_ι_app_last {X : A} (F : FiniteFiltration P X) :
    F.toFiltration.ι.app (Fin.last F.length) =
      eqToHom (toFiltration_obj_last F) ≫ 𝟙 X := by
  cases F with
  | zero _ =>
      exact (Category.id_comp _).symm
  | @snoc S hS F₁ h₃ =>
      have : Mono S.f := hS.mono_f
      have hlast : (snoc hS F₁ h₃).toFiltration.toMonoOver.obj (Fin.last (snoc hS F₁ h₃).length) =
          MonoOver.mk (𝟙 S.X₂) := snocFiltrationObj_last S.f F₁.toFiltration
      exact monoOver_arrow_of_eq hlast

/-- The top inclusion `F.toFiltration.ι.app (Fin.last F.length)` is an isomorphism. -/
theorem isIso_toFiltration_ι_last {X : A} (F : FiniteFiltration P X) :
    IsIso (F.toFiltration.ι.app (Fin.last F.length)) := by
  rw [toFiltration_ι_app_last]
  infer_instance

/-- Each step cokernel of `F.toFiltration` is isomorphic to an object satisfying `P`. -/
theorem exists_iso_cokernel_toFiltration_step {X : A} (F : FiniteFiltration P X)
    (i : Fin F.length) :
    ∃ Q : A, P Q ∧
      Nonempty (cokernel (F.toFiltration.diagram.map (homOfLE i.castSucc_le_succ)) ≅ Q) := by
  induction F with
  | zero _ => exact Fin.elim0 i
  | @snoc S hS F₁ h₃ ih =>
      have : Mono S.f := hS.mono_f
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · refine ⟨S.X₃, h₃, ?_⟩
        let G : CategoryTheory.Filtration S.X₂ (Fin (F₁.length + 2)) :=
          snocFiltration S.f F₁.toFiltration
        have hobj_dom : G.toMonoOver.obj (Fin.last F₁.length).castSucc =
            (MonoOver.map S.f).obj (F₁.toFiltration.toMonoOver.obj (Fin.last F₁.length)) :=
          snocFiltrationObj_castSucc S.f F₁.toFiltration (Fin.last F₁.length)
        have hobj_cod : G.toMonoOver.obj (Fin.last F₁.length).succ = MonoOver.mk (𝟙 S.X₂) := by
          change snocFiltrationObj S.f F₁.toFiltration (Fin.last F₁.length).succ = _
          rw [Fin.succ_last, snocFiltrationObj_last]
        have hstep_dom : G.obj (Fin.last F₁.length).castSucc =
            F₁.toFiltration.obj (Fin.last F₁.length) :=
          congrArg (fun K : MonoOver S.X₂ ↦ K.obj.left) hobj_dom
        have hstep_cod : G.obj (Fin.last F₁.length).succ = S.X₂ :=
          congrArg (fun K : MonoOver S.X₂ ↦ K.obj.left) hobj_cod
        have hcomm :
            G.diagram.map (homOfLE (Fin.last F₁.length).castSucc_le_succ) ≫
              (eqToIso hstep_cod).hom =
              (eqToIso (hstep_dom.trans (toFiltration_obj_last F₁))).hom ≫ S.f := by
          have hnat := filtration_ι_naturality G (homOfLE (Fin.last F₁.length).castSucc_le_succ)
          have hι_last : G.ι.app (Fin.last F₁.length).succ = (eqToIso hstep_cod).hom := by
            simpa [CategoryTheory.Filtration.ι] using monoOver_arrow_of_eq hobj_cod
          have hι₁ : F₁.toFiltration.ι.app (Fin.last F₁.length) =
              eqToHom (toFiltration_obj_last F₁) := by
            simpa using toFiltration_ι_app_last F₁
          have hι_cast : G.ι.app (Fin.last F₁.length).castSucc =
              (eqToIso (hstep_dom.trans (toFiltration_obj_last F₁))).hom ≫ S.f := by
            have hcast : G.ι.app (Fin.last F₁.length).castSucc =
                eqToHom hstep_dom ≫ F₁.toFiltration.ι.app (Fin.last F₁.length) ≫ S.f :=
              monoOver_arrow_of_eq hobj_dom
            rw [hcast, hι₁, eqToHom_trans_assoc]
            rfl
          rw [← hι_last, hnat, hι_cast]
        exact ⟨(cokernel.mapIso _ S.f
            (eqToIso (hstep_dom.trans (toFiltration_obj_last F₁))) (eqToIso hstep_cod) hcomm).trans
          (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel S.f) hS.gIsCokernel)⟩
      · obtain ⟨Q, hQ, ⟨e⟩⟩ := ih j
        refine ⟨Q, hQ, ?_⟩
        let G : CategoryTheory.Filtration S.X₂ (Fin (F₁.length + 2)) :=
          snocFiltration S.f F₁.toFiltration
        have hobj_dom : G.toMonoOver.obj j.castSucc.castSucc =
            (MonoOver.map S.f).obj (F₁.toFiltration.toMonoOver.obj j.castSucc) :=
          snocFiltrationObj_castSucc S.f F₁.toFiltration j.castSucc
        have hobj_cod : G.toMonoOver.obj j.castSucc.succ =
            (MonoOver.map S.f).obj (F₁.toFiltration.toMonoOver.obj j.succ) := by
          change snocFiltrationObj S.f F₁.toFiltration j.castSucc.succ = _
          rw [Fin.succ_castSucc, snocFiltrationObj_castSucc]
        have hdom : G.obj j.castSucc.castSucc = F₁.toFiltration.obj j.castSucc :=
          congrArg (fun K : MonoOver S.X₂ ↦ K.obj.left) hobj_dom
        have hcod : G.obj j.castSucc.succ = F₁.toFiltration.obj j.succ :=
          congrArg (fun K : MonoOver S.X₂ ↦ K.obj.left) hobj_cod
        have hcomm :
            G.diagram.map (homOfLE j.castSucc.castSucc_le_succ) ≫ (eqToIso hcod).hom =
              (eqToIso hdom).hom ≫ F₁.toFiltration.diagram.map (homOfLE j.castSucc_le_succ) := by
          have hι_dom : G.ι.app j.castSucc.castSucc =
              eqToHom hdom ≫ F₁.toFiltration.ι.app j.castSucc ≫ S.f :=
            monoOver_arrow_of_eq hobj_dom
          have hι_cod : G.ι.app j.castSucc.succ =
              eqToHom hcod ≫ F₁.toFiltration.ι.app j.succ ≫ S.f :=
            monoOver_arrow_of_eq hobj_cod
          have hnat₁ := filtration_ι_naturality F₁.toFiltration (homOfLE j.castSucc_le_succ)
          have hnat₂ := filtration_ι_naturality G (homOfLE j.castSucc.castSucc_le_succ)
          have hmono : Mono (F₁.toFiltration.ι.app j.succ ≫ S.f) := mono_comp _ _
          apply (cancel_mono (F₁.toFiltration.ι.app j.succ ≫ S.f)).mp
          calc
            (G.diagram.map (homOfLE j.castSucc.castSucc_le_succ) ≫ (eqToIso hcod).hom) ≫
                (F₁.toFiltration.ι.app j.succ ≫ S.f)
              = G.diagram.map (homOfLE j.castSucc.castSucc_le_succ) ≫
                  G.ι.app j.castSucc.succ := by
                rw [Category.assoc, hι_cod]; rfl
            _ = G.ι.app j.castSucc.castSucc := hnat₂
            _ = (eqToIso hdom).hom ≫ F₁.toFiltration.ι.app j.castSucc ≫ S.f := hι_dom
            _ = (eqToIso hdom).hom ≫
                (F₁.toFiltration.diagram.map (homOfLE j.castSucc_le_succ) ≫
                  F₁.toFiltration.ι.app j.succ) ≫ S.f := by rw [hnat₁]
            _ = ((eqToIso hdom).hom ≫ F₁.toFiltration.diagram.map (homOfLE j.castSucc_le_succ)) ≫
                (F₁.toFiltration.ι.app j.succ ≫ S.f) := by simp [Category.assoc]
        exact ⟨(cokernel.mapIso _ _ (eqToIso hdom) (eqToIso hcod) hcomm).trans e⟩

/-- When `P` is closed under isomorphisms, every step cokernel of `F.toFiltration` satisfies `P`. -/
theorem prop_cokernel_toFiltration_step [P.IsClosedUnderIsomorphisms] {X : A}
    (F : FiniteFiltration P X) (i : Fin F.length) :
    P (cokernel (F.toFiltration.diagram.map (homOfLE i.castSucc_le_succ))) := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_iso_cokernel_toFiltration_step F i
  exact P.prop_of_iso e.symm hQ

private noncomputable def ofFiltrationOfExistsIsoAux :
    ∀ {m : ℕ} {X : A} (G : CategoryTheory.Filtration X (Fin (m + 1))),
      IsZero (G.obj 0) →
      IsIso (G.ι.app (Fin.last m)) →
      (∀ i : Fin m, ∃ Q : A, P Q ∧
        Nonempty (cokernel (G.diagram.map (homOfLE i.castSucc_le_succ)) ≅ Q)) →
      FiniteFiltration P X
  | 0, _, G, h0, hm, _ =>
      have : IsZero (G.obj (Fin.last 0)) := h0
      .zero (this.of_iso (asIso (G.ι.app (Fin.last 0))).symm)
  | m + 1, _, G, h0, hm, hstep =>
      let f : G.obj (Fin.last m).castSucc ⟶ G.obj (Fin.last m).succ :=
        G.diagram.map (homOfLE (Fin.last m).castSucc_le_succ)
      have hf : Mono f := mono_filtration_diagram_map G _
      let G' : CategoryTheory.Filtration (G.obj (Fin.last m).castSucc) (Fin (m + 1)) :=
        initFiltration G
      have h0' : IsZero (G'.obj 0) := h0
      have hm' : IsIso (G'.ι.app (Fin.last m)) := by
        change IsIso (G.diagram.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr (le_refl _))))
        rw [show homOfLE (Fin.castSucc_le_castSucc_iff.mpr (le_refl (Fin.last m))) =
            𝟙 (Fin.last m).castSucc from rfl, _root_.CategoryTheory.Functor.map_id]
        infer_instance
      have hstep' : ∀ i : Fin m, ∃ Q : A, P Q ∧
          Nonempty (cokernel (G'.diagram.map (homOfLE i.castSucc_le_succ)) ≅ Q) := fun i ↦ by
        obtain ⟨Q, hQ, ⟨e⟩⟩ := hstep i.castSucc
        refine ⟨Q, hQ, ?_⟩
        have hcod : G'.obj i.succ = G.obj i.castSucc.succ :=
          congrArg G.obj (Fin.succ_castSucc i).symm
        have hmap : G'.diagram.map (homOfLE i.castSucc_le_succ) ≫ (eqToIso hcod).hom =
            (Iso.refl _).hom ≫ G.diagram.map (homOfLE i.castSucc.castSucc_le_succ) := by
          change G.diagram.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr i.castSucc_le_succ)) ≫
            eqToHom (congrArg G.diagram.obj (Fin.succ_castSucc i).symm) =
            𝟙 _ ≫ G.diagram.map (homOfLE i.castSucc.castSucc_le_succ)
          rw [Category.id_comp, ← eqToHom_map, ← Functor.map_comp]
          · congr 1
          · exact (Fin.succ_castSucc i).symm
        exact ⟨(cokernel.mapIso _ _ (Iso.refl _) (eqToIso hcod) hmap).trans e⟩
      let F₁ : FiniteFiltration P (G.obj (Fin.last m).castSucc) :=
        ofFiltrationOfExistsIsoAux G' h0' hm' hstep'
      let Q : A := (hstep (Fin.last m)).choose
      have hQ : P Q := (hstep (Fin.last m)).choose_spec.1
      let eQ : cokernel f ≅ Q := Classical.choice (hstep (Fin.last m)).choose_spec.2
      let S_cok : ShortComplex A := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
      have hS_cok : S_cok.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) hf inferInstance
      let S : ShortComplex A := ShortComplex.mk f (cokernel.π f ≫ eQ.hom) (by
        rw [← Category.assoc, cokernel.condition, zero_comp])
      have hS : S.ShortExact :=
        ShortComplex.shortExact_of_iso
          (ShortComplex.isoMk (S₁ := S_cok) (S₂ := S) (Iso.refl _) (Iso.refl _) eQ
            (by simp [S_cok, S]) (by simp [S_cok, S])) hS_cok
      let eTop : G.obj (Fin.last m).succ ≅ _ :=
        eqToIso (congrArg G.obj (Fin.succ_last m)) ≪≫ asIso (G.ι.app (Fin.last (m + 1)))
      (FiniteFiltration.snoc hS F₁ hQ).ofIso eTop

/-- Construct a finite `P`-filtration of length `m` from a functorial
`CategoryTheory.Filtration X (Fin (m + 1))` whose initial term is zero, whose top inclusion is an
isomorphism, and whose successive step cokernels are isomorphic to objects satisfying `P`. -/
noncomputable def ofFiltrationOfExistsIso {m : ℕ} {X : A}
    (G : CategoryTheory.Filtration X (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m)))
    (hstep : ∀ i : Fin m, ∃ Q : A, P Q ∧
      Nonempty (cokernel (G.diagram.map (homOfLE i.castSucc_le_succ)) ≅ Q)) :
    FiniteFiltration P X :=
  ofFiltrationOfExistsIsoAux G h0 hm hstep

/-- The filtration constructed by `ofFiltrationOfExistsIso` from a `Fin (m + 1)`-indexed diagram
has length `m`. -/
@[simp, grind =]
lemma length_ofFiltrationOfExistsIso {m : ℕ} {X : A}
    (G : CategoryTheory.Filtration X (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m)))
    (hstep : ∀ i : Fin m, ∃ Q : A, P Q ∧
      Nonempty (cokernel (G.diagram.map (homOfLE i.castSucc_le_succ)) ≅ Q)) :
    (ofFiltrationOfExistsIso G h0 hm hstep).length = m := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
      simp only [ofFiltrationOfExistsIso, ofFiltrationOfExistsIsoAux, length_ofIso, length_snoc]
      exact congrArg (· + 1) (ih _ _ _ _)

/-- Construct a finite `P`-filtration of length `m` from a functorial
`CategoryTheory.Filtration X (Fin (m + 1))` whose initial term is zero, whose top inclusion is an
isomorphism, and whose successive step cokernels satisfy `P`. -/
noncomputable def ofFiltration {m : ℕ} {X : A}
    (G : CategoryTheory.Filtration X (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m)))
    (hstep : ∀ i : Fin m, P (cokernel (G.diagram.map (homOfLE i.castSucc_le_succ)))) :
    FiniteFiltration P X :=
  ofFiltrationOfExistsIso G h0 hm fun i ↦ ⟨_, hstep i, ⟨Iso.refl _⟩⟩

/-- The filtration constructed by `ofFiltration` from a `Fin (m + 1)`-indexed diagram has
length `m`. -/
@[simp, grind =]
lemma length_ofFiltration {m : ℕ} {X : A}
    (G : CategoryTheory.Filtration X (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m)))
    (hstep : ∀ i : Fin m, P (cokernel (G.diagram.map (homOfLE i.castSucc_le_succ)))) :
    (ofFiltration G h0 hm hstep).length = m :=
  length_ofFiltrationOfExistsIso G h0 hm _

end FiniteFiltration

variable [Abelian A]

/-- **Bridge between `hasFiniteFiltration` and `CategoryTheory.Filtration` (general `P`).**
An object `X` admits a finite `P`-filtration if and only if there exists a finite functorial
filtration `G : CategoryTheory.Filtration X (Fin (m + 1))` starting at a zero object, exhausting
`X` via an isomorphism at `Fin.last m`, with each step cokernel isomorphic to an object of `P`. -/
theorem hasFiniteFiltration_iff_exists_filtration_iso (P : ObjectProperty A) (X : A) :
    hasFiniteFiltration P X ↔
      ∃ (m : ℕ) (G : CategoryTheory.Filtration X (Fin (m + 1))),
        IsZero (G.obj 0) ∧ IsIso (G.ι.app (Fin.last m)) ∧
          ∀ i : Fin m, ∃ Q : A, P Q ∧
            Nonempty (cokernel (G.diagram.map (homOfLE i.castSucc_le_succ)) ≅ Q) :=
  ⟨fun ⟨F⟩ ↦ ⟨F.length, F.toFiltration, F.isZero_toFiltration_obj_zero,
      F.isIso_toFiltration_ι_last, F.exists_iso_cokernel_toFiltration_step⟩,
    fun ⟨_, G, h0, hm, hstep⟩ ↦ ⟨FiniteFiltration.ofFiltrationOfExistsIso G h0 hm hstep⟩⟩

/-- **Bridge between `hasFiniteFiltration` and Mathlib's `CategoryTheory.Filtration`
(isomorphism-closed `P`).** When `P` is closed under isomorphisms, an object `X` admits a finite
`P`-filtration if and only if there exists a finite functorial filtration
`G : CategoryTheory.Filtration X (Fin (m + 1))` starting at a zero object, exhausting `X` via an
isomorphism at `Fin.last m`, with every step cokernel satisfying `P`. -/
theorem hasFiniteFiltration_iff_exists_filtration (P : ObjectProperty A)
    [P.IsClosedUnderIsomorphisms] (X : A) :
    hasFiniteFiltration P X ↔
      ∃ (m : ℕ) (G : CategoryTheory.Filtration X (Fin (m + 1))),
        IsZero (G.obj 0) ∧ IsIso (G.ι.app (Fin.last m)) ∧
          ∀ i : Fin m, P (cokernel (G.diagram.map (homOfLE i.castSucc_le_succ))) :=
  ⟨fun ⟨F⟩ ↦ ⟨F.length, F.toFiltration, F.isZero_toFiltration_obj_zero,
      F.isIso_toFiltration_ι_last, F.prop_cokernel_toFiltration_step⟩,
    fun ⟨_, G, h0, hm, hstep⟩ ↦ ⟨FiniteFiltration.ofFiltration G h0 hm hstep⟩⟩

end CategoryFiltrationBridge

end PaperLib.CategoryTheory.ObjectProperty

namespace PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration

section FiltrationClass

variable {A : Type u} [Category.{v} A] [Abelian A] [_root_.CategoryTheory.EssentiallySmall.{w} A]
  {P : ObjectProperty A} [P.ContainsZero] [P.IsClosedUnderSubobjects]
  [P.IsClosedUnderQuotients] [P.IsClosedUnderBinaryProducts]

/-- The class of a finite `P`-filtration in `TauCeti.AbelianK0 P.FullSubcategory`, computed
recursively as the sum of the classes of its `P`-quotients. -/
noncomputable def filtrationClass :
    ∀ {X : A}, FiniteFiltration P X → TauCeti.AbelianK0 P.FullSubcategory
  | _, .zero _ => 0
  | _, .snoc _ F₁ h₃ => F₁.filtrationClass + TauCeti.AbelianK0.of ⟨_, h₃⟩

@[simp, grind =]
lemma filtrationClass_zero {X : A} (hX : IsZero X) :
    (zero (P := P) hX).filtrationClass = (0 : TauCeti.AbelianK0 P.FullSubcategory) := (rfl)

@[simp, grind =]
lemma filtrationClass_snoc {S : ShortComplex A} (hS : S.ShortExact)
    (F₁ : FiniteFiltration P S.X₁) (h₃ : P S.X₃) :
    (snoc hS F₁ h₃).filtrationClass =
      F₁.filtrationClass + TauCeti.AbelianK0.of ⟨S.X₃, h₃⟩ := (rfl)

@[simp, grind =]
lemma filtrationClass_single {X : A} (hX : P X) :
    (single hX).filtrationClass = TauCeti.AbelianK0.of ⟨X, hX⟩ := by
  simp [single]

private lemma of_shortExact_fullSubcategory {Q : ObjectProperty A} [Q.ContainsZero]
    [Q.IsClosedUnderSubobjects] [Q.IsClosedUnderQuotients] [Q.IsClosedUnderBinaryProducts]
    {S : ShortComplex A} (hS : S.ShortExact) (h₁ : Q S.X₁) (h₂ : Q S.X₂) (h₃ : Q S.X₃) :
    (TauCeti.AbelianK0.of (⟨S.X₂, h₂⟩ : Q.FullSubcategory) :
        TauCeti.AbelianK0 Q.FullSubcategory) =
      TauCeti.AbelianK0.of ⟨S.X₁, h₁⟩ + TauCeti.AbelianK0.of ⟨S.X₃, h₃⟩ :=
  TauCeti.AbelianK0.of_shortExact (ShortExact.reflects_shortExact_of_faithful Q.ι
    (S := ShortComplex.mk (X₁ := ⟨S.X₁, h₁⟩) (X₂ := ⟨S.X₂, h₂⟩) (X₃ := ⟨S.X₃, h₃⟩)
      (Q.homMk S.f) (Q.homMk S.g) (by ext; exact S.zero)) hS)

private theorem exists_filtrationClass_eq_add_aux {X : A} (F : FiniteFiltration P X) :
    ∀ {S : ShortComplex A} (_ : S.ShortExact) (_ : S.X₂ ≅ X),
      ∃ (F₁ : FiniteFiltration P S.X₁) (F₃ : FiniteFiltration P S.X₃),
        F.filtrationClass = F₁.filtrationClass + F₃.filtrationClass := by
  induction F with
  | zero hZ =>
      intro S hS e
      have hX₂ : IsZero S.X₂ := hZ.of_iso e
      have := hS.mono_f
      have := hS.epi_g
      exact ⟨.zero (IsZero.of_mono S.f hX₂), .zero (IsZero.of_epi S.g hX₂), by simp⟩
  | @snoc T hT _ hT₃ ih =>
      intro S hS e
      have hTe := shortExact_conjIso hT e.symm
      obtain ⟨_, _, _, _, _, hS_im, hS_X', hS_Q⟩ := nine_lemma_step hS (T := T) hTe
      obtain ⟨FK, FQ', hsum⟩ := ih hS_X' (Iso.refl T.X₁)
      let φ : S.X₁ ⟶ T.X₃ := S.f ≫ e.hom ≫ T.g
      have hI : P (Abelian.image φ) := P.prop_of_mono (Abelian.image.ι φ) hT₃
      have hC : P (cokernel (Abelian.image.ι φ)) :=
        P.prop_of_epi (cokernel.π (Abelian.image.ι φ)) hT₃
      have hB_split := of_shortExact_fullSubcategory
        (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (Abelian.image.ι φ))
          inferInstance inferInstance) hI hT₃ hC
      refine ⟨.snoc hS_im FK hI, .snoc hS_Q FQ' hC, ?_⟩
      rw [filtrationClass_snoc, filtrationClass_snoc, filtrationClass_snoc, hsum, hB_split]
      abel

/-- **Induced filtrations and short-exact additivity.** Given any short exact sequence `S` in `A`
and any finite `P`-filtration `F` of `S.X₂`, there exist finite `P`-filtrations `F₁` of `S.X₁` and
`F₃` of `S.X₃` whose filtration classes sum to `F.filtrationClass`. -/
theorem exists_filtrationClass_eq_add_of_shortExact {S : ShortComplex A} (hS : S.ShortExact)
    (F : FiniteFiltration P S.X₂) :
    ∃ (F₁ : FiniteFiltration P S.X₁) (F₃ : FiniteFiltration P S.X₃),
      F.filtrationClass = F₁.filtrationClass + F₃.filtrationClass :=
  exists_filtrationClass_eq_add_aux F hS (Iso.refl S.X₂)

/-- Every finite `P`-filtration of an object `X` already belonging to `P` has filtration class
`[⟨X, hX⟩]` in `TauCeti.AbelianK0 P.FullSubcategory`. -/
theorem filtrationClass_eq_of_mem {X : A} (hX : P X) (F : FiniteFiltration P X) :
    F.filtrationClass = TauCeti.AbelianK0.of ⟨X, hX⟩ := by
  induction F with
  | zero hZ =>
      rw [filtrationClass_zero, TauCeti.AbelianK0.of_eq_zero_of_isZero
        (IsZero.of_full_of_faithful_of_isZero P.ι ⟨_, hX⟩ hZ)]
  | @snoc S hS _ h₃ ih =>
      have h₁ : P S.X₁ := P.prop_X₁_of_shortExact hS hX
      rw [filtrationClass_snoc, ih h₁, ← of_shortExact_fullSubcategory hS h₁ hX h₃]

/-- **Refinement and isomorphism invariance of filtration classes.** Any two finite
`P`-filtrations of isomorphic objects in `A` have equal filtration classes in
`TauCeti.AbelianK0 P.FullSubcategory`. -/
theorem filtrationClass_eq_of_iso {X Y : A} (e : Y ≅ X) (F₁ : FiniteFiltration P X)
    (F₂ : FiniteFiltration P Y) : F₁.filtrationClass = F₂.filtrationClass := by
  induction F₂ generalizing X with
  | zero hZ =>
      have hZX : IsZero X := hZ.of_iso e.symm
      rw [filtrationClass_zero, filtrationClass_eq_of_mem (P.prop_of_isZero hZX) F₁]
      exact TauCeti.AbelianK0.of_eq_zero_of_isZero
        (IsZero.of_full_of_faithful_of_isZero P.ι _ hZX)
  | @snoc S hS _ h₃ ih =>
      have hSe := shortExact_conjIso hS e
      obtain ⟨H₁, H₃, hsum⟩ := exists_filtrationClass_eq_add_of_shortExact hSe F₁
      rw [hsum, filtrationClass_snoc, ih (Iso.refl S.X₁) H₁, filtrationClass_eq_of_mem h₃ H₃]

/-- Any two finite `P`-filtrations of the same object `X` have the same filtration class. -/
theorem filtrationClass_eq {X : A} (F₁ F₂ : FiniteFiltration P X) :
    F₁.filtrationClass = F₂.filtrationClass :=
  filtrationClass_eq_of_iso (Iso.refl X) F₁ F₂

@[simp]
lemma filtrationClass_ofIso {X Y : A} (e : X ≅ Y) (F : FiniteFiltration P X) :
    (F.ofIso e).filtrationClass = F.filtrationClass :=
  filtrationClass_eq_of_iso e (F.ofIso e) F

end FiltrationClass

end PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration

namespace PaperLib.AbelianK0

open PaperLib.CategoryTheory.ObjectProperty

section Devissage

variable {A : Type u} [Category.{v} A] [Abelian A] [_root_.CategoryTheory.EssentiallySmall.{w} A]
  (P : ObjectProperty A) [P.ContainsZero] [P.IsClosedUnderSubobjects]
  [P.IsClosedUnderQuotients] [P.IsClosedUnderBinaryProducts]

/-- The well-defined dévissage class of an object in `(hasFiniteFiltration P).FullSubcategory`,
computed as the filtration class of any finite `P`-filtration of its underlying object. -/
noncomputable def devissageClass (X : (hasFiniteFiltration P).FullSubcategory) :
    TauCeti.AbelianK0 P.FullSubcategory :=
  ((mem_hasFiniteFiltration_iff P X.obj).mp X.property).some.filtrationClass

/-- Defining characterization of `PaperLib.AbelianK0.devissageClass`. -/
lemma devissageClass_def (X : (hasFiniteFiltration P).FullSubcategory) :
    devissageClass P X =
      ((mem_hasFiniteFiltration_iff P X.obj).mp X.property).some.filtrationClass := (rfl)

/-- Every finite `P`-filtration of `X.obj` computes `devissageClass P X`. -/
theorem devissageClass_eq_filtrationClass (X : (hasFiniteFiltration P).FullSubcategory)
    (F : FiniteFiltration P X.obj) :
    devissageClass P X = F.filtrationClass :=
  FiniteFiltration.filtrationClass_eq _ F

/-- For an object `X` satisfying `P`, `devissageClass P ⟨X, hfilt⟩` equals `[⟨X, hX⟩]` in
`TauCeti.AbelianK0 P.FullSubcategory`. -/
@[simp, grind =]
theorem devissageClass_of_mem {X : A} (hX : P X) (hfilt : hasFiniteFiltration P X) :
    devissageClass P ⟨X, hfilt⟩ = TauCeti.AbelianK0.of ⟨X, hX⟩ := by
  rw [devissageClass_eq_filtrationClass P _ (.single hX), FiniteFiltration.filtrationClass_single]

/-- `devissageClass` is constant on isomorphism classes in
`(hasFiniteFiltration P).FullSubcategory`. -/
theorem devissageClass_congr {X Y : (hasFiniteFiltration P).FullSubcategory} (e : X ≅ Y) :
    devissageClass P X = devissageClass P Y :=
  FiniteFiltration.filtrationClass_eq_of_iso ((hasFiniteFiltration P).ι.mapIso e).symm _ _

/-- `devissageClass` is additive on short exact sequences in
`(hasFiniteFiltration P).FullSubcategory`. -/
theorem devissageClass_shortExact {S : ShortComplex (hasFiniteFiltration P).FullSubcategory}
    (hS : S.ShortExact) :
    devissageClass P S.X₂ = devissageClass P S.X₁ + devissageClass P S.X₃ := by
  obtain ⟨F₁, F₃, hsum⟩ := FiniteFiltration.exists_filtrationClass_eq_add_of_shortExact
    (hS.map_of_exact (hasFiniteFiltration P).ι)
    ((mem_hasFiniteFiltration_iff P S.X₂.obj).mp S.X₂.property).some
  rw [devissageClass_def, hsum, ← devissageClass_eq_filtrationClass P S.X₁ F₁,
    ← devissageClass_eq_filtrationClass P S.X₃ F₃]

private noncomputable def devissageInvariant :
    TauCeti.AbelianK0.AdditiveInvariant (hasFiniteFiltration P).FullSubcategory
      (TauCeti.AbelianK0 P.FullSubcategory) where
  obj := devissageClass P
  map_shortExact _ hS := devissageClass_shortExact P hS

private theorem map_ιOfLE_filtrationClass_eq_of {X : A} (F : FiniteFiltration P X) :
    TauCeti.AbelianK0.map
        (_root_.CategoryTheory.ObjectProperty.ιOfLE (le_hasFiniteFiltration P))
        F.filtrationClass =
      TauCeti.AbelianK0.of (⟨X, ⟨F⟩⟩ : (hasFiniteFiltration P).FullSubcategory) := by
  induction F with
  | @zero Z hZ =>
      have hZ' : IsZero (⟨Z, ⟨.zero hZ⟩⟩ : (hasFiniteFiltration P).FullSubcategory) :=
        IsZero.of_full_of_faithful_of_isZero (hasFiniteFiltration P).ι _ hZ
      rw [FiniteFiltration.filtrationClass_zero, map_zero,
        TauCeti.AbelianK0.of_eq_zero_of_isZero hZ']
  | @snoc S hS F₁ h₃ ih =>
      have hS' := ShortExact.reflects_shortExact_of_faithful (hasFiniteFiltration P).ι
        (S := ShortComplex.mk (X₁ := ⟨S.X₁, ⟨F₁⟩⟩) (X₂ := ⟨S.X₂, ⟨.snoc hS F₁ h₃⟩⟩)
          (X₃ := ⟨S.X₃, le_hasFiniteFiltration P S.X₃ h₃⟩)
          ((hasFiniteFiltration P).homMk S.f) ((hasFiniteFiltration P).homMk S.g)
          (by ext; exact S.zero)) hS
      rw [FiniteFiltration.filtrationClass_snoc, map_add, ih, TauCeti.AbelianK0.map_of]
      exact (TauCeti.AbelianK0.of_shortExact hS').symm

/-- **Quillen's relative dévissage theorem for abelian Grothendieck groups.** The exact inclusion
`j : P.FullSubcategory ⥤ (hasFiniteFiltration P).FullSubcategory` induces an isomorphism of abelian
Grothendieck groups whose inverse sends `[X]` to `devissageClass P X`. -/
noncomputable def devissageSubcategoryEquiv :
    TauCeti.AbelianK0 P.FullSubcategory ≃+
      TauCeti.AbelianK0 (hasFiniteFiltration P).FullSubcategory where
  toFun :=
    TauCeti.AbelianK0.map (_root_.CategoryTheory.ObjectProperty.ιOfLE (le_hasFiniteFiltration P))
  invFun := TauCeti.AbelianK0.lift (devissageInvariant P)
  map_add' := map_add _
  left_inv x := DFunLike.congr_fun (TauCeti.AbelianK0.hom_ext
      (f := (TauCeti.AbelianK0.lift (devissageInvariant P)).comp
        (TauCeti.AbelianK0.map
          (_root_.CategoryTheory.ObjectProperty.ιOfLE (le_hasFiniteFiltration P))))
      (g := AddMonoidHom.id _) fun Y ↦ by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, TauCeti.AbelianK0.map_of,
      TauCeti.AbelianK0.lift_of, devissageInvariant, AddMonoidHom.id_apply]
    exact devissageClass_of_mem P Y.property _) x
  right_inv x := DFunLike.congr_fun (TauCeti.AbelianK0.hom_ext
      (f := (TauCeti.AbelianK0.map
          (_root_.CategoryTheory.ObjectProperty.ιOfLE (le_hasFiniteFiltration P))).comp
        (TauCeti.AbelianK0.lift (devissageInvariant P)))
      (g := AddMonoidHom.id _) fun Y ↦ by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, TauCeti.AbelianK0.lift_of,
      devissageInvariant, devissageClass_def, AddMonoidHom.id_apply]
    exact map_ιOfLE_filtrationClass_eq_of P _) x

/-- Evaluation of `devissageSubcategoryEquiv P` on a generator `TauCeti.AbelianK0.of X`. -/
@[simp]
lemma devissageSubcategoryEquiv_of (X : P.FullSubcategory) :
    devissageSubcategoryEquiv P (TauCeti.AbelianK0.of X) =
      TauCeti.AbelianK0.of (⟨X.obj, le_hasFiniteFiltration P X.obj X.property⟩ :
        (hasFiniteFiltration P).FullSubcategory) :=
  TauCeti.AbelianK0.map_of _ X

/-- Evaluation of `(devissageSubcategoryEquiv P).symm` on a generator `TauCeti.AbelianK0.of X`. -/
@[simp]
lemma devissageSubcategoryEquiv_symm_of (X : (hasFiniteFiltration P).FullSubcategory) :
    (devissageSubcategoryEquiv P).symm (TauCeti.AbelianK0.of X) = devissageClass P X :=
  TauCeti.AbelianK0.lift_of _ X

/-- The underlying additive homomorphism of `devissageSubcategoryEquiv P` is the map induced by
`CategoryTheory.ObjectProperty.ιOfLE (le_hasFiniteFiltration P)`. -/
@[simp]
lemma devissageSubcategoryEquiv_toAddMonoidHom :
    ((devissageSubcategoryEquiv P :
        TauCeti.AbelianK0 P.FullSubcategory ≃+
          TauCeti.AbelianK0 (hasFiniteFiltration P).FullSubcategory) :
      TauCeti.AbelianK0 P.FullSubcategory →+
        TauCeti.AbelianK0 (hasFiniteFiltration P).FullSubcategory) =
      TauCeti.AbelianK0.map
        (_root_.CategoryTheory.ObjectProperty.ιOfLE (le_hasFiniteFiltration P)) := (rfl)

private noncomputable def ambientDevissageInvariant
    (hfilt : ∀ X : A, hasFiniteFiltration P X) :
    TauCeti.AbelianK0.AdditiveInvariant A (TauCeti.AbelianK0 P.FullSubcategory) where
  obj X := devissageClass P ⟨X, hfilt X⟩
  map_shortExact {S} hS :=
    devissageClass_shortExact P
      (ShortExact.reflects_shortExact_of_faithful (hasFiniteFiltration P).ι
        (S := ShortComplex.mk (X₁ := ⟨S.X₁, hfilt S.X₁⟩) (X₂ := ⟨S.X₂, hfilt S.X₂⟩)
          (X₃ := ⟨S.X₃, hfilt S.X₃⟩) ((hasFiniteFiltration P).homMk S.f)
          ((hasFiniteFiltration P).homMk S.g) (by ext; exact S.zero)) hS)

/-- **Quillen's global dévissage theorem for abelian Grothendieck groups.** When every object of
`A` admits a finite `P`-filtration, the exact inclusion `P.ι : P.FullSubcategory ⥤ A` induces an
isomorphism `TauCeti.AbelianK0 P.FullSubcategory ≃+ TauCeti.AbelianK0 A` whose inverse sends `[X]`
to `devissageClass P ⟨X, hfilt X⟩`. -/
noncomputable def devissageEquiv (hfilt : ∀ X : A, hasFiniteFiltration P X) :
    TauCeti.AbelianK0 P.FullSubcategory ≃+ TauCeti.AbelianK0 A where
  toFun := TauCeti.AbelianK0.map P.ι
  invFun := TauCeti.AbelianK0.lift (ambientDevissageInvariant P hfilt)
  map_add' := map_add _
  left_inv x := DFunLike.congr_fun (TauCeti.AbelianK0.hom_ext
      (f := (TauCeti.AbelianK0.lift (ambientDevissageInvariant P hfilt)).comp
        (TauCeti.AbelianK0.map P.ι))
      (g := AddMonoidHom.id _) fun Y ↦ by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, TauCeti.AbelianK0.map_of,
      _root_.CategoryTheory.ObjectProperty.ι_obj, TauCeti.AbelianK0.lift_of,
      ambientDevissageInvariant, AddMonoidHom.id_apply]
    exact devissageClass_of_mem P Y.property (hfilt Y.obj)) x
  right_inv x := DFunLike.congr_fun (TauCeti.AbelianK0.hom_ext
      (f := (TauCeti.AbelianK0.map P.ι).comp
        (TauCeti.AbelianK0.lift (ambientDevissageInvariant P hfilt)))
      (g := AddMonoidHom.id _) fun X ↦ by
    have hcomp : TauCeti.AbelianK0.map P.ι =
        (TauCeti.AbelianK0.map (hasFiniteFiltration P).ι).comp
          (TauCeti.AbelianK0.map
            (_root_.CategoryTheory.ObjectProperty.ιOfLE (le_hasFiniteFiltration P))) :=
      TauCeti.AbelianK0.hom_ext fun Y => by simp
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, TauCeti.AbelianK0.lift_of,
      ambientDevissageInvariant, devissageClass_def, AddMonoidHom.id_apply]
    rw [hcomp, AddMonoidHom.coe_comp, Function.comp_apply, map_ιOfLE_filtrationClass_eq_of,
      TauCeti.AbelianK0.map_of]
    rfl) x

/-- Evaluation of `devissageEquiv P hfilt` on a generator `TauCeti.AbelianK0.of X`. -/
@[simp]
lemma devissageEquiv_of (hfilt : ∀ X : A, hasFiniteFiltration P X) (X : P.FullSubcategory) :
    devissageEquiv P hfilt (TauCeti.AbelianK0.of X) = TauCeti.AbelianK0.of X.obj :=
  TauCeti.AbelianK0.map_of P.ι X

/-- Evaluation of `(devissageEquiv P hfilt).symm` on a generator `TauCeti.AbelianK0.of X`. -/
@[simp]
lemma devissageEquiv_symm_of (hfilt : ∀ X : A, hasFiniteFiltration P X) (X : A) :
    (devissageEquiv P hfilt).symm (TauCeti.AbelianK0.of X) = devissageClass P ⟨X, hfilt X⟩ :=
  TauCeti.AbelianK0.lift_of _ X

/-- The underlying additive homomorphism of `devissageEquiv P hfilt` is
`TauCeti.AbelianK0.map P.ι`. -/
@[simp]
lemma devissageEquiv_toAddMonoidHom (hfilt : ∀ X : A, hasFiniteFiltration P X) :
    ((devissageEquiv P hfilt : TauCeti.AbelianK0 P.FullSubcategory ≃+ TauCeti.AbelianK0 A) :
        TauCeti.AbelianK0 P.FullSubcategory →+ TauCeti.AbelianK0 A) =
      TauCeti.AbelianK0.map P.ι := (rfl)

/-- If every object of `A` admits a finite `P`-filtration, then `TauCeti.AbelianK0.map P.ι` is
bijective. -/
theorem bijective_map_ι_of_forall_hasFiniteFiltration
    (hfilt : ∀ X : A, hasFiniteFiltration P X) :
    Function.Bijective
      (TauCeti.AbelianK0.map P.ι : TauCeti.AbelianK0 P.FullSubcategory →+ TauCeti.AbelianK0 A) :=
  show Function.Bijective (devissageEquiv P hfilt).toAddMonoidHom from
    (devissageEquiv P hfilt).bijective

end Devissage

end PaperLib.AbelianK0

namespace PaperLib.CategoryTheory.ObjectProperty

section NilpotentDevissage

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The object property on `FGModuleCat.{0} (ZMod 4)` consisting of finitely generated
`ℤ/4ℤ`-modules annihilated by `2 : ZMod 4`. -/
def twoTorsionProp : ObjectProperty (FGModuleCat.{0} (ZMod 4)) :=
  fun M ↦ ∀ m : M, (2 : ZMod 4) • m = 0

/-- Definitional unfolding of `PaperLib.CategoryTheory.ObjectProperty.twoTorsionProp`. -/
lemma twoTorsionProp_def :
    twoTorsionProp = fun (M : FGModuleCat.{0} (ZMod 4)) ↦ ∀ m : M, (2 : ZMod 4) • m = 0 := (rfl)

/-- Membership characterization of `twoTorsionProp`. -/
@[grind =]
lemma mem_twoTorsionProp_iff (M : FGModuleCat.{0} (ZMod 4)) :
    twoTorsionProp M ↔ ∀ m : M, (2 : ZMod 4) • m = 0 := Iff.rfl

/-- `twoTorsionProp` contains zero objects in `FGModuleCat.{0} (ZMod 4)`. -/
instance instContainsZeroTwoTorsionProp : twoTorsionProp.ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero _, fun _ ↦ by
      have : Subsingleton ((0 : FGModuleCat.{0} (ZMod 4)) : Type) :=
        ModuleCat.subsingleton_of_isZero
          (Functor.map_isZero (forget₂ (FGModuleCat.{0} (ZMod 4)) (ModuleCat.{0} (ZMod 4)))
            (isZero_zero _))
      exact Subsingleton.elim _ _⟩

/-- `twoTorsionProp` is closed under subobjects in `FGModuleCat.{0} (ZMod 4)`. -/
instance instIsClosedUnderSubobjectsTwoTorsionProp : twoTorsionProp.IsClosedUnderSubobjects where
  prop_of_mono {_ _} f _ hY x := by
    let F := forget₂ (FGModuleCat.{0} (ZMod 4)) (ModuleCat.{0} (ZMod 4))
    refine ((ModuleCat.mono_iff_injective (F.map f)).mp inferInstance) ?_
    rw [map_smul, map_zero]
    exact hY (f.hom.hom x)

/-- `twoTorsionProp` is closed under quotients in `FGModuleCat.{0} (ZMod 4)`. -/
instance instIsClosedUnderQuotientsTwoTorsionProp : twoTorsionProp.IsClosedUnderQuotients where
  prop_of_epi {_ _} f _ hX y := by
    let F := forget₂ (FGModuleCat.{0} (ZMod 4)) (ModuleCat.{0} (ZMod 4))
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (F.map f)).mp inferInstance y
    rw [← map_smul, hX x, map_zero]

/-- `twoTorsionProp` is closed under binary products in `FGModuleCat.{0} (ZMod 4)`. -/
instance instIsClosedUnderBinaryProductsTwoTorsionProp :
    twoTorsionProp.IsClosedUnderBinaryProducts :=
  twoTorsionProp.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY m ↦ by
    let e := FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd X Y)
    exact e.injective (by rw [map_smul, map_zero]; exact Prod.ext (hX (e m).1) (hY (e m).2))

private lemma twoTorsionProp_image_and_cokernel (M : FGModuleCat.{0} (ZMod 4)) :
    let f : M ⟶ M := (2 : ZMod 4) • 𝟙 M
    twoTorsionProp (Abelian.image f) ∧ twoTorsionProp (cokernel (Abelian.image.ι f)) ∧
      (ShortComplex.mk (Abelian.image.ι f) (cokernel.π (Abelian.image.ι f))
        (cokernel.condition _)).ShortExact := by
  intro f
  let F := forget₂ (FGModuleCat.{0} (ZMod 4)) (ModuleCat.{0} (ZMod 4))
  refine ⟨?_, ?_,
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance⟩
  · intro x
    have hsurj : Function.Surjective (Abelian.factorThruImage f).hom.hom :=
      (ModuleCat.epi_iff_surjective (F.map (Abelian.factorThruImage f))).mp inferInstance
    have hinj : Function.Injective (Abelian.image.ι f).hom.hom :=
      (ModuleCat.mono_iff_injective (F.map (Abelian.image.ι f))).mp inferInstance
    obtain ⟨m, rfl⟩ := hsurj x
    apply hinj
    rw [map_smul, map_zero]
    have hfac := congrArg (fun (g : M ⟶ M) => g.hom.hom m) (Abelian.image.fac f)
    dsimp [f] at hfac
    rw [hfac, FGModuleCat.hom_hom_smul, FGModuleCat.hom_hom_id, LinearMap.smul_apply,
      LinearMap.id_apply, ← mul_smul]
    have h22 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h22, zero_smul]
  · intro y
    have hsurj : Function.Surjective (cokernel.π (Abelian.image.ι f)).hom.hom :=
      (ModuleCat.epi_iff_surjective (F.map (cokernel.π (Abelian.image.ι f)))).mp inferInstance
    obtain ⟨m, rfl⟩ := hsurj y
    rw [← map_smul]
    have hcond := congrArg (fun (g : M ⟶ cokernel (Abelian.image.ι f)) => g.hom.hom m)
      (comp_cokernel_π_image_ι f)
    simpa [f] using hcond

/-- Every finitely generated `ℤ/4ℤ`-module admits a finite `twoTorsionProp`-filtration via
`0 ⟶ 2M ⟶ M ⟶ M / 2M ⟶ 0`. -/
theorem forall_hasFiniteFiltration_twoTorsionProp (M : FGModuleCat.{0} (ZMod 4)) :
    hasFiniteFiltration twoTorsionProp M := by
  obtain ⟨hI, hC, hS⟩ := twoTorsionProp_image_and_cokernel M
  exact ⟨.snoc hS (.single hI) hC⟩

/-- `twoTorsionProp` is not closed under extensions in `FGModuleCat.{0} (ZMod 4)`. -/
theorem not_isClosedUnderExtensions_twoTorsionProp :
    ¬ twoTorsionProp.IsClosedUnderExtensions := by
  intro _
  let M : FGModuleCat.{0} (ZMod 4) := FGModuleCat.of (ZMod 4) (ZMod 4)
  obtain ⟨hI, hC, hS⟩ := twoTorsionProp_image_and_cokernel M
  exact absurd (twoTorsionProp.prop_X₂_of_shortExact hS hI hC (1 : ZMod 4)) (by decide)

/-- `twoTorsionProp` is not a Serre subcategory of `FGModuleCat.{0} (ZMod 4)`. -/
theorem not_isSerreClass_twoTorsionProp : ¬ twoTorsionProp.IsSerreClass :=
  fun _ ↦ not_isClosedUnderExtensions_twoTorsionProp inferInstance

private noncomputable def cardTwoValInvariant :
    TauCeti.AbelianK0.AdditiveInvariant (FGModuleCat.{0} (ZMod 4)) ℤ where
  obj M := (multiplicity 2 (Nat.card M) : ℤ)
  map_shortExact {S} hS := by
    have : Finite S.X₁ := Module.finite_of_finite (ZMod 4)
    have : Finite S.X₂ := Module.finite_of_finite (ZMod 4)
    have : Finite S.X₃ := Module.finite_of_finite (ZMod 4)
    let F := forget₂ (FGModuleCat.{0} (ZMod 4)) (ModuleCat.{0} (ZMod 4))
    have hSF : (S.map F).ShortExact := hS.map_of_exact F
    have hinj : Function.Injective S.f.hom.hom :=
      (ModuleCat.mono_iff_injective (S.map F).f).mp hSF.mono_f
    have hsurj : Function.Surjective S.g.hom.hom :=
      (ModuleCat.epi_iff_surjective (S.map F).g).mp hSF.epi_g
    have hex_pt :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp hSF.exact
    have hex : LinearMap.range S.f.hom.hom = LinearMap.ker S.g.hom.hom :=
      Submodule.ext fun y ↦ (hex_pt y).symm
    have hcard1 : Nat.card (LinearMap.range S.f.hom.hom) = Nat.card S.X₁ :=
      Nat.card_congr (LinearEquiv.ofInjective S.f.hom.hom hinj).symm.toEquiv
    have hcard3 : Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom.hom) = Nat.card S.X₃ :=
      Nat.card_congr (S.g.hom.hom.quotKerEquivOfSurjective hsurj).toEquiv
    have hprod : Nat.card S.X₂ =
        Nat.card (LinearMap.ker S.g.hom.hom) * Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom.hom) :=
      Submodule.card_eq_card_quotient_mul_card (LinearMap.ker S.g.hom.hom)
    rw [hcard3, ← hex, hcard1] at hprod
    rw [hprod, Nat.multiplicity_mul Nat.card_pos.ne' Nat.card_pos.ne']
    omega

/-- The abelian Grothendieck group `TauCeti.AbelianK0 (FGModuleCat.{0} (ZMod 4))` is nontrivial. -/
scoped instance instNontrivialAbelianK0FGModuleCatZModFour :
    Nontrivial (TauCeti.AbelianK0 (FGModuleCat.{0} (ZMod 4))) := by
  let M : FGModuleCat.{0} (ZMod 4) := FGModuleCat.of (ZMod 4) (ZMod 4)
  refine ⟨⟨TauCeti.AbelianK0.of M, 0, fun h ↦ ?_⟩⟩
  have hval := congrArg (TauCeti.AbelianK0.lift cardTwoValInvariant) h
  rw [TauCeti.AbelianK0.lift_of, map_zero] at hval
  change (multiplicity 2 (Nat.card (ZMod 4)) : ℤ) = 0 at hval
  have h4 : multiplicity 2 (Nat.card (ZMod 4)) = 2 := by
    rw [Nat.card_zmod, show (4 : ℕ) = 2 * 2 from rfl,
      Nat.multiplicity_mul (by omega) (by omega), Nat.multiplicity_self (by omega)]
  omega

/-- The abelian Grothendieck group `TauCeti.AbelianK0 twoTorsionProp.FullSubcategory` is
nontrivial. -/
instance instNontrivialAbelianK0TwoTorsionProp :
    Nontrivial (TauCeti.AbelianK0 twoTorsionProp.FullSubcategory) :=
  (PaperLib.AbelianK0.devissageEquiv twoTorsionProp
    forall_hasFiniteFiltration_twoTorsionProp).symm.injective.nontrivial

/-- By Quillen's dévissage theorem, the inclusion of `2`-torsion modules induces a bijection on
abelian Grothendieck groups over `ℤ/4ℤ`. -/
theorem bijective_abelianK0_map_twoTorsionProp :
    Function.Bijective (TauCeti.AbelianK0.map twoTorsionProp.ι) :=
  PaperLib.AbelianK0.bijective_map_ι_of_forall_hasFiniteFiltration twoTorsionProp
    forall_hasFiniteFiltration_twoTorsionProp

private def twoRange {M : Type} [AddCommGroup M] [Module (ZMod 4) M] : Submodule (ZMod 4) M :=
  LinearMap.range ((2 : ZMod 4) • LinearMap.id)

private noncomputable def twoRangeLinearEquiv {M N : Type} [AddCommGroup M] [Module (ZMod 4) M]
    [AddCommGroup N] [Module (ZMod 4) N] (e : M ≃ₗ[ZMod 4] N) :
    twoRange (M := M) ≃ₗ[ZMod 4] twoRange (M := N) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (e.toLinearMap.comp (Submodule.subtype _)) fun x ↦ by
      rcases x.2 with ⟨m, hm⟩
      exact ⟨e m, by change (2 : ZMod 4) • e m = e x.1; rw [← e.map_smul]; exact congrArg e hm⟩)
    ⟨fun _ _ hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)),
      fun ⟨n, m', hm'⟩ ↦
        ⟨⟨(2 : ZMod 4) • e.symm m', ⟨e.symm m', rfl⟩⟩, Subtype.ext <| by
          change e ((2 : ZMod 4) • e.symm m') = n
          rw [e.map_smul, e.apply_symm_apply]
          exact hm'⟩⟩

private noncomputable def twoRangeProdEquiv (M N : Type) [AddCommGroup M] [Module (ZMod 4) M]
    [AddCommGroup N] [Module (ZMod 4) N] :
    twoRange (M := M × N) ≃ (twoRange (M := M) × twoRange (M := N)) where
  toFun x := ⟨⟨x.1.1, by rcases x.2 with ⟨p, hp⟩; exact ⟨p.1, by simpa using congrArg (·.1) hp⟩⟩,
    ⟨x.1.2, by rcases x.2 with ⟨p, hp⟩; exact ⟨p.2, by simpa using congrArg (·.2) hp⟩⟩⟩
  invFun y := ⟨(y.1.1, y.2.1), by
    rcases y.1.2, y.2.2 with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨(m, n), Prod.ext (by simpa using hm) (by simpa using hn)⟩⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private noncomputable def twoRangeTwoValSplitInvariant :
    TauCeti.SplitK0.AdditiveInvariant (FGModuleCat.{0} (ZMod 4)) ℤ where
  obj M := (multiplicity 2 (Nat.card (twoRange (M := M))) : ℤ)
  map_iso {_ _} e :=
    congrArg (fun n : ℕ ↦ (multiplicity 2 n : ℤ))
      (Nat.card_congr (twoRangeLinearEquiv (FGModuleCat.isoToLinearEquiv e)).toEquiv)
  map_biprod X Y := by
    have : Finite X := Module.finite_of_finite (ZMod 4)
    have : Finite Y := Module.finite_of_finite (ZMod 4)
    have h1 := Nat.card_congr
      (twoRangeLinearEquiv (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd X Y))).toEquiv
    have h2 := Nat.card_congr (twoRangeProdEquiv X Y)
    rw [h1, h2, Nat.card_prod, Nat.multiplicity_mul Nat.card_pos.ne' Nat.card_pos.ne']
    omega

/-- By contrast with `TauCeti.AbelianK0`, the split comparison
`TauCeti.SplitK0.map twoTorsionProp.ι` is not surjective. -/
theorem not_surjective_splitK0_map_twoTorsionProp :
    ¬ Function.Surjective (TauCeti.SplitK0.map twoTorsionProp.ι) := by
  intro hsurj
  let M : FGModuleCat.{0} (ZMod 4) := FGModuleCat.of (ZMod 4) (ZMod 4)
  obtain ⟨x, hx⟩ := hsurj (TauCeti.SplitK0.of M)
  let φ := TauCeti.SplitK0.lift twoRangeTwoValSplitInvariant
  have hvanish : φ.comp (TauCeti.SplitK0.map twoTorsionProp.ι) = 0 := by
    refine TauCeti.SplitK0.hom_ext fun N ↦ ?_
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, TauCeti.SplitK0.map_of,
      _root_.CategoryTheory.ObjectProperty.ι_obj, AddMonoidHom.zero_apply, φ,
      TauCeti.SplitK0.lift_of, twoRangeTwoValSplitInvariant]
    have : Subsingleton (twoRange (M := N.obj)) :=
      ⟨fun ⟨a, m₁, hm₁⟩ ⟨b, m₂, hm₂⟩ ↦ Subtype.ext <|
        (hm₁.symm.trans (N.property m₁)).trans (hm₂.symm.trans (N.property m₂)).symm⟩
    rw [Nat.card_unique, multiplicity_one_right, Nat.cast_zero]
  have hzero : φ (TauCeti.SplitK0.of M) = 0 := by
    rw [← hx]
    exact DFunLike.congr_fun hvanish x
  have hone : φ (TauCeti.SplitK0.of M) = 1 := by
    dsimp only [φ]
    rw [TauCeti.SplitK0.lift_of]
    dsimp only [twoRangeTwoValSplitInvariant, M, FGModuleCat.of_carrier]
    let eZMod2 : twoRange (M := ZMod 4) ≃ ZMod 2 :=
      { toFun := fun z ↦ if z.1 = 2 then 1 else 0
        invFun := fun b ↦ if b = 1 then ⟨2, ⟨1, by decide⟩⟩ else ⟨0, ⟨0, by decide⟩⟩
        left_inv := fun ⟨z, y, hy⟩ ↦ by
          change (2 : ZMod 4) • y = z at hy; subst hy; fin_cases y <;> rfl
        right_inv := fun b ↦ by fin_cases b <;> rfl }
    rw [Nat.card_congr eZMod2, Nat.card_zmod, Nat.multiplicity_self (by omega), Nat.cast_one]
  omega

private theorem nontrivial_fgModuleCat_zmod4 : Nontrivial (FGModuleCat.{0} (ZMod 4)) := by
  let M : FGModuleCat.{0} (ZMod 4) := FGModuleCat.of (ZMod 4) (ZMod 4)
  refine ⟨⟨0, M, fun h ↦ ?_⟩⟩
  have h0 : twoTorsionProp 0 := twoTorsionProp.prop_zero
  rw [h] at h0
  exact absurd (h0 (1 : ZMod 4)) (by decide)

/-- Active `[Nontrivial]` witness of an object satisfying `hasFiniteFiltration`. -/
theorem exists_nontrivial_hasFiniteFiltration :
    ∃ (_ : Nontrivial (FGModuleCat.{0} (ZMod 4))) (X : FGModuleCat.{0} (ZMod 4)),
      hasFiniteFiltration twoTorsionProp X :=
  ⟨nontrivial_fgModuleCat_zmod4, FGModuleCat.of (ZMod 4) (ZMod 4),
    forall_hasFiniteFiltration_twoTorsionProp _⟩

/-- Negative `[Nontrivial]` witness of an object not satisfying `hasFiniteFiltration` for the zero
Serre property on `FGModuleCat.{0} (ZMod 4)`. -/
theorem exists_nontrivial_not_hasFiniteFiltration :
    ∃ (_ : Nontrivial (FGModuleCat.{0} (ZMod 4))) (P : ObjectProperty (FGModuleCat.{0} (ZMod 4)))
      (X : FGModuleCat.{0} (ZMod 4)), ¬ hasFiniteFiltration P X := by
  let Z : ObjectProperty (FGModuleCat.{0} (ZMod 4)) := IsZero
  let M : FGModuleCat.{0} (ZMod 4) := FGModuleCat.of (ZMod 4) (ZMod 4)
  refine ⟨nontrivial_fgModuleCat_zmod4, Z, M, fun hM ↦ ?_⟩
  have hZM : IsZero M := (hasFiniteFiltration_le_iff (Q := Z) (S := Z)).mpr le_rfl M hM
  have hid : (𝟙 M : M ⟶ M) = 0 := hZM.eq_of_src _ _
  exact absurd (congrArg (fun (g : M ⟶ M) => g.hom.hom (1 : ZMod 4)) hid) (by decide)

end NilpotentDevissage

end PaperLib.CategoryTheory.ObjectProperty
