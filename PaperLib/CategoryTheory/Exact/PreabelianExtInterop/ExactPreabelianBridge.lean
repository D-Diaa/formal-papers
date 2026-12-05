module

public import PaperLib.CategoryTheory.Abelian.Preabelian.Exactness
public import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy
public import TauCeti.CategoryTheory.Exact.Functor
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic

import PaperLib.CategoryTheory.Exact.NineLemma
import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
import PaperLib.CategoryTheory.Abelian.Preabelian.Strictness
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.BaseChange
import TauCeti.CategoryTheory.Exact.Bicartesian
import TauCeti.CategoryTheory.Exact.Biproduct
import TauCeti.CategoryTheory.Exact.ExactStructure
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Exact.Opposite
import TauCeti.CategoryTheory.Exact.Split
import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

/-!
# Bridge Between Quillen Exact Structures, Preabelian Exactness, and Yoneda `Ext¹`

Interoperability bridge between Quillen exact structures (`TauCeti.ExactStructure`, `Extension`,
`Ext1`) and Yakovlev preabelian exactness, kernel/cokernel comparison maps, and bimorphisms
(`PaperLib.CategoryTheory.Preabelian.IsPreabelianExact`, `kernelMapOfCommSq`,
`cokernelMapOfCommSq`, `bimorphisms`), together with `3 × 3` splicing identities. Verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

All public declarations below live in `namespace PaperLib.CategoryTheory.YonedaExtKanInterop`:

- `conflationKernelIso`, `extensionKernelIso`, `pullbackExtensionKernelIso`,
  `pullbackExtensionPullbackCompIso`: canonical kernel isomorphisms for conflations, extensions,
  and pullback extensions.
- `extensionOp`, `conflationCokernelIso`, `extensionCokernelIso`,
  `pushoutExtensionCokernelIso`, `pushoutExtensionPushoutCompIso`,
  `extensionOpPushoutPullbackKernelIso`: opposite extensions and canonical cokernel/dual kernel
  isomorphisms for conflations, extensions, and pushout extensions.
- `conflationExtension`: underlying extension attached to a conflation.

## Main results

All public declarations below live in `namespace PaperLib.CategoryTheory.YonedaExtKanInterop`:

- **Exactness (`subsec:yeki-pa-exactness`)**: `conflation_isPreabelianExact`,
  `conflation_isPreabelianCoexact`, `isKernelCokernelPair_isPreabelianExact`,
  `extension_isPreabelianExact`, `conflation_isPreabelianExact_op`,
  `isKernelCokernelPair_iff_isPreabelianExact_of_normal`,
  `conflation_iff_isPreabelianExact_of_isInflation_normalEpi`,
  `conflation_iff_isPreabelianExact_of_isDeflation_normalMono`, base/cobase change, biproduct, and
  conflation-exact functor preservation.
- **Kernels & cokernels (`subsec:yeki-pa-pullback-kernel`, `subsec:yeki-pa-pushout-cokernel`)**:
  `conflationHom_kernelMap_iso_of_isIso₁`, `pullbackExtension_kernelMap_iso`,
  `conflationHom_cokernelMap_iso_of_isIso₃`, `pushoutExtension_cokernelMap_iso`,
  `pushoutExtensionCokernelIso_compat_g`, `pushoutExtension_cokernelMap_op`,
  `pullbackExtension_kernelMap_op`, `pullbackExtensionOp_kernelIso_conj`.
- **Bimorphisms, `3 × 3`, & witnesses (`subsec:yeki-pa-bimorphisms`–`subsec:yeki-pa-witnesses`)**:
  `bimorphism_isInflation_iff_isIso`, `bimorphism_isDeflation_iff_isIso`,
  `bimorphism_f_iff_isZero_right`, `bimorphism_g_iff_isZero_left`, `bimorphism_zeroExt_criterion`,
  `bimorphism_ext1_pushout_bijective_of_isInflation`,
  `bimorphism_ext1_pullback_bijective_of_isDeflation`, `threeByThree_row₃_isPreabelianExact`,
  `threeByThree_row₁_isPreabelianExact`, `threeByThree_row₂_isPreabelianExact`,
  `threeByThree_kernelMap_splice`, `threeByThree_cokernelMap_splice`,
  `threeByThree_ext1_splice_row`, `threeByThree_ext1_splice_col`,
  `torsionFreeInt_twoMul_not_isInflation_not_isDeflation`.

## References

* T. Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69,
  doi:10.1016/j.exmath.2009.04.004.
* F. Richman and E. A. Walker, *Ext in pre-Abelian categories*, Pacific Journal of Mathematics
  **71** (1977), 521–535, doi:10.2140/pjm.1977.71.521.
* W. Rump, *Almost abelian categories*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques **42** (2001), 163–225.
* W. Rump, *On the maximal exact structure of an additive category*, Fundamenta Mathematicae **214**
  (2011), 77–87, doi:10.4064/fm214-1-5.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.
-/

public section

noncomputable section

namespace PaperLib.CategoryTheory.YonedaExtKanInterop

open PaperLib
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite
open PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.Preabelian
open TauCeti

universe v v' u u'

/-! ### 1. Exact Structures, Kernel--Cokernel Pairs, and Yakovlev Exactness -/

section ExactnessBridge

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The first map of a kernel--cokernel pair is a normal monomorphism. -/
theorem isKernelCokernelPair_nonempty_normalMono {S : ShortComplex C}
    (hS : IsKernelCokernelPair S) : Nonempty (NormalMono S.f) :=
  ⟨{ Z := S.X₃, g := S.g, w := S.zero, isLimit := hS.fIsKernel }⟩

/-- The second map of a kernel--cokernel pair is a normal epimorphism. -/
theorem isKernelCokernelPair_nonempty_normalEpi {S : ShortComplex C}
    (hS : IsKernelCokernelPair S) : Nonempty (NormalEpi S.g) :=
  ⟨{ W := S.X₁, g := S.f, w := S.zero, isColimit := hS.gIsCokernel }⟩

section AdditiveNormal

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-- Every `E`-inflation is a normal monomorphism. -/
theorem isInflation_nonempty_normalMono (E : ExactStructure C) {X Y : C} {i : X ⟶ Y}
    (hi : E.IsInflation i) : Nonempty (NormalMono i) := by
  obtain ⟨_, _, _, hS⟩ := (ConflationClass.isInflation_iff E.toConflationClass i).mp hi
  exact isKernelCokernelPair_nonempty_normalMono (E.isKernelCokernelPair _ hS)

/-- Every `E`-deflation is a normal epimorphism. -/
theorem isDeflation_nonempty_normalEpi (E : ExactStructure C) {Y Z : C} {p : Y ⟶ Z}
    (hp : E.IsDeflation p) : Nonempty (NormalEpi p) := by
  obtain ⟨_, _, _, hS⟩ := (ConflationClass.isDeflation_iff E.toConflationClass p).mp hp
  exact isKernelCokernelPair_nonempty_normalEpi (E.isKernelCokernelPair _ hS)

end AdditiveNormal

variable [Preabelian.IsPreabelian C]

/-- Every kernel--cokernel pair in a preabelian category is preabelian-exact. -/
theorem isKernelCokernelPair_isPreabelianExact {S : ShortComplex C}
    (hS : IsKernelCokernelPair S) : Preabelian.IsPreabelianExact S.f S.g :=
  Preabelian.isPreabelianExact_of_epi_comp_kernel (𝟙 S.X₁) S.f S.zero hS.fIsKernel
    (Category.id_comp S.f)

/-- Every kernel--cokernel pair in a preabelian category is preabelian-coexact. -/
theorem isKernelCokernelPair_isPreabelianCoexact {S : ShortComplex C}
    (hS : IsKernelCokernelPair S) : Preabelian.IsPreabelianCoexact S.f S.g :=
  (Preabelian.isPreabelianExact_iff_isPreabelianCoexact S.f S.g).mp
    (isKernelCokernelPair_isPreabelianExact hS)

/-- In a preabelian category, every `E`-conflation satisfies `IsPreabelianExact S.f S.g`. -/
theorem conflation_isPreabelianExact (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) : Preabelian.IsPreabelianExact S.f S.g :=
  isKernelCokernelPair_isPreabelianExact (E.isKernelCokernelPair S hS)

/-- In a preabelian category, every `E`-conflation satisfies `IsPreabelianCoexact S.f S.g`. -/
theorem conflation_isPreabelianCoexact (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) : Preabelian.IsPreabelianCoexact S.f S.g :=
  isKernelCokernelPair_isPreabelianCoexact (E.isKernelCokernelPair S hS)

/-- Every `E`-extension in a preabelian category is preabelian-exact. -/
theorem extension_isPreabelianExact {E : ExactStructure C} {Z X : C} (e : E.Extension Z X) :
    Preabelian.IsPreabelianExact e.f e.g := conflation_isPreabelianExact E e.conflation

/-- Opposite duality: an `E`-conflation `S` yields preabelian exactness of `(S.g.op, S.f.op)`. -/
theorem conflation_isPreabelianExact_op (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) : Preabelian.IsPreabelianExact S.g.op S.f.op :=
  (Preabelian.isPreabelianExact_op_iff S.f S.g).mpr (conflation_isPreabelianExact E hS)

private theorem isIso_kernelMap_of_isIso {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'}
    {α : A ⟶ A'} {β : B ⟶ B'} (h : g ≫ β = α ≫ f) [IsIso α] [IsIso β] :
    IsIso (Preabelian.kernelMapOfCommSq h) := by
  have h' : f ≫ inv β = inv α ≫ g := by
    rw [← cancel_epi α, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  exact ⟨Preabelian.kernelMapOfCommSq h', by rw [← cancel_mono (kernel.ι g)]; simp,
    by rw [← cancel_mono (kernel.ι f)]; simp⟩

private theorem isIso_cokernelMap_of_isIso {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'}
    {α : A ⟶ A'} {β : B ⟶ B'} (h : g ≫ β = α ≫ f) [IsIso α] [IsIso β] :
    IsIso (Preabelian.cokernelMapOfCommSq h) := by
  have h' : f ≫ inv β = inv α ≫ g := by
    rw [← cancel_epi α, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  exact ⟨Preabelian.cokernelMapOfCommSq h', by rw [← cancel_epi (cokernel.π g)]; simp,
    by rw [← cancel_epi (cokernel.π f)]; simp⟩

/-- Preabelian exactness is invariant under isomorphisms of short complexes. -/
theorem isPreabelianExact_of_iso {S₁ S₂ : ShortComplex C} (e : S₁ ≅ S₂)
    (h₁ : Preabelian.IsPreabelianExact S₁.f S₁.g) : Preabelian.IsPreabelianExact S₂.f S₂.g := by
  have : IsIso e.hom.τ₁ := (ShortComplex.π₁.mapIso e).isIso_hom
  have : IsIso e.hom.τ₂ := (ShortComplex.π₂.mapIso e).isIso_hom
  have : IsIso e.hom.τ₃ := (ShortComplex.π₃.mapIso e).isIso_hom
  have hk := isIso_kernelMap_of_isIso e.hom.comm₂₃.symm
  have hc := isIso_cokernelMap_of_isIso e.hom.comm₁₂.symm
  let eK := asIso (Preabelian.kernelMapOfCommSq e.hom.comm₂₃.symm)
  let eC := asIso (Preabelian.cokernelMapOfCommSq e.hom.comm₁₂.symm)
  have hsq : cokernel.π S₁.f ≫ eC.hom = e.hom.τ₂ ≫ cokernel.π S₂.f :=
    Preabelian.π_comp_cokernelMapOfCommSq e.hom.comm₁₂.symm
  have him := isIso_kernelMap_of_isIso hsq
  let eIm := asIso (Preabelian.kernelMapOfCommSq hsq)
  have heK : eK.hom ≫ kernel.ι S₂.g = kernel.ι S₁.g ≫ e.hom.τ₂ :=
    Preabelian.kernelMapOfCommSq_comp_ι e.hom.comm₂₃.symm
  have heIm : eIm.hom ≫ Abelian.image.ι S₂.f = Abelian.image.ι S₁.f ≫ e.hom.τ₂ :=
    Preabelian.kernelMapOfCommSq_comp_ι hsq
  obtain ⟨iso, hiso⟩ := (Preabelian.isPreabelianExact_iff_exists_iso S₁.f S₁.g).mp h₁
  refine (Preabelian.isPreabelianExact_iff_exists_iso S₂.f S₂.g).mpr ⟨eIm.symm ≪≫ iso ≪≫ eK, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [heK, reassoc_of% hiso, ← heIm, Iso.inv_hom_id_assoc]

/-- Preabelian exactness is invariant under isomorphism of short complexes (bidirectional). -/
theorem isPreabelianExact_iff_of_iso {S₁ S₂ : ShortComplex C} (e : S₁ ≅ S₂) :
    Preabelian.IsPreabelianExact S₁.f S₁.g ↔ Preabelian.IsPreabelianExact S₂.f S₂.g :=
  ⟨isPreabelianExact_of_iso e, isPreabelianExact_of_iso e.symm⟩

/-- Under normality of `S.f` and `S.g`, kernel--cokernel pairs match Yakovlev exactness. -/
theorem isKernelCokernelPair_iff_isPreabelianExact_of_normal (S : ShortComplex C)
    (hf : Nonempty (NormalMono S.f)) (hg : Nonempty (NormalEpi S.g)) :
    IsKernelCokernelPair S ↔ Preabelian.IsPreabelianExact S.f S.g := by
  refine ⟨isKernelCokernelPair_isPreabelianExact, fun hex ↦ ?_⟩
  obtain ⟨_, ⟨hl⟩⟩ := (Preabelian.isPreabelianExact_iff_isLimit_of_normalMono S.g hf).mp hex
  obtain ⟨_, ⟨hc⟩⟩ := (Preabelian.isPreabelianCoexact_iff_isColimit_of_normalEpi S.f hg).mp
    ((Preabelian.isPreabelianExact_iff_isPreabelianCoexact S.f S.g).mp hex)
  exact ⟨⟨hl⟩, ⟨hc⟩⟩

/-- When `S.f` is an inflation and `S.g` is a normal epi, `E.Conflation S ↔ IsPreabelianExact`. -/
theorem conflation_iff_isPreabelianExact_of_isInflation_normalEpi (E : ExactStructure C)
    (S : ShortComplex C) (hf : E.IsInflation S.f) (hg : Nonempty (NormalEpi S.g)) :
    E.Conflation S ↔ Preabelian.IsPreabelianExact S.f S.g :=
  ⟨conflation_isPreabelianExact E, fun hex ↦ E.conflation_of_isKernelCokernelPair_of_isInflation
    ((isKernelCokernelPair_iff_isPreabelianExact_of_normal S
      (isInflation_nonempty_normalMono E hf) hg).mpr hex) hf⟩

/-- When `S.g` is a deflation and `S.f` is a normal mono, `E.Conflation S ↔ IsPreabelianExact`. -/
theorem conflation_iff_isPreabelianExact_of_isDeflation_normalMono (E : ExactStructure C)
    (S : ShortComplex C) (hg : E.IsDeflation S.g) (hf : Nonempty (NormalMono S.f)) :
    E.Conflation S ↔ Preabelian.IsPreabelianExact S.f S.g :=
  ⟨conflation_isPreabelianExact E, fun hex ↦ E.conflation_of_isKernelCokernelPair_of_isDeflation
    ((isKernelCokernelPair_iff_isPreabelianExact_of_normal S
      hf (isDeflation_nonempty_normalEpi E hg)).mpr hex) hg⟩

/-- The base change of an `E`-conflation along a pullback square is preabelian-exact. -/
theorem baseChange_isPreabelianExact (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) {Z' Q : C} {u : Z' ⟶ S.X₃} {v : Q ⟶ S.X₂} {w : Q ⟶ Z'}
    (sq : IsPullback v w S.g u) :
    Preabelian.IsPreabelianExact (baseChange S sq).f (baseChange S sq).g :=
  conflation_isPreabelianExact E (E.conflation_baseChange hS sq)

/-- The pullback of an `E`-extension along any morphism is preabelian-exact. -/
theorem pullbackExtension_isPreabelianExact {E : ExactStructure C} {Z Z' X : C}
    (e : E.Extension Z X) (u : Z' ⟶ Z) :
    Preabelian.IsPreabelianExact (e.pullback u).f (e.pullback u).g :=
  extension_isPreabelianExact (e.pullback u)

/-- The cobase change of an `E`-conflation along a pushout square is preabelian-exact. -/
theorem cobaseChange_isPreabelianExact (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) {X' Q : C} {u : S.X₁ ⟶ X'} {v : S.X₂ ⟶ Q} {w : X' ⟶ Q}
    (sq : IsPushout S.f u v w) :
    Preabelian.IsPreabelianExact (cobaseChange S sq).f (cobaseChange S sq).g :=
  conflation_isPreabelianExact E (E.conflation_cobaseChange hS sq)

/-- The pushout of an `E`-extension along any morphism is preabelian-exact. -/
theorem pushoutExtension_isPreabelianExact {E : ExactStructure C} {Z X X' : C}
    (e : E.Extension Z X) (v : X ⟶ X') :
    Preabelian.IsPreabelianExact (e.pushout v).f (e.pushout v).g :=
  extension_isPreabelianExact (e.pushout v)

/-- The binary biproduct of two `E`-conflations is preabelian-exact. -/
theorem biprod_isPreabelianExact (E : ExactStructure C) {S₁ S₂ : ShortComplex C}
    (hS₁ : E.Conflation S₁) (hS₂ : E.Conflation S₂) :
    Preabelian.IsPreabelianExact (S₁.biprod S₂).f (S₁.biprod S₂).g :=
  conflation_isPreabelianExact E (E.conflation_biprod hS₁ hS₂)

/-- An additive conflation-exact functor maps `E`-conflations to preabelian-exact pairs. -/
theorem conflationExact_map_isPreabelianExact {D : Type u'} [Category.{v'} D] [Preadditive D]
    [Preabelian.IsPreabelian D] {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D}
    [F.Additive] (hF : E.IsConflationExact E' F) {S : ShortComplex C} (hS : E.Conflation S) :
    Preabelian.IsPreabelianExact (F.map S.f) (F.map S.g) :=
  conflation_isPreabelianExact E' (hF.map_conflation hS)

/-- An additive conflation-exact functor maps `E`-conflations to preabelian-coexact pairs. -/
theorem conflationExact_map_isPreabelianCoexact {D : Type u'} [Category.{v'} D] [Preadditive D]
    [Preabelian.IsPreabelian D] {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D}
    [F.Additive] (hF : E.IsConflationExact E' F) {S : ShortComplex C} (hS : E.Conflation S) :
    Preabelian.IsPreabelianCoexact (F.map S.f) (F.map S.g) :=
  conflation_isPreabelianCoexact E' (hF.map_conflation hS)

end ExactnessBridge

/-! ### 2. Pullback Extensions, Induced Kernel Maps, and Conflation Morphisms -/

section PullbackKernelBridge

variable {C : Type u} [Category.{v} C] [Preadditive C] [Preabelian.IsPreabelian C]

/-- Canonical isomorphism `S.X₁ ≅ kernel S.g` for an `E`-conflation `S`. -/
def conflationKernelIso (E : ExactStructure C) {S : ShortComplex C} (hS : E.Conflation S) :
    S.X₁ ≅ kernel S.g :=
  IsLimit.conePointUniqueUpToIso (E.isKernelCokernelPair S hS).fIsKernel (limit.isLimit _)

@[reassoc (attr := simp)] theorem conflationKernelIso_hom_comp_ι (E : ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    (conflationKernelIso E hS).hom ≫ kernel.ι S.g = S.f :=
  IsLimit.conePointUniqueUpToIso_hom_comp (E.isKernelCokernelPair S hS).fIsKernel
    (limit.isLimit _) WalkingParallelPair.zero

@[reassoc (attr := simp)] theorem conflationKernelIso_inv_comp_f (E : ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    (conflationKernelIso E hS).inv ≫ S.f = kernel.ι S.g := by
  rw [← conflationKernelIso_hom_comp_ι E hS, Iso.inv_hom_id_assoc]

/-- Canonical isomorphism `X ≅ kernel e.g` for an extension `e : E.Extension Z X`. -/
def extensionKernelIso {E : ExactStructure C} {Z X : C} (e : E.Extension Z X) : X ≅ kernel e.g :=
  conflationKernelIso E e.conflation

@[reassoc (attr := simp)] theorem extensionKernelIso_hom_comp_ι {E : ExactStructure C} {Z X : C}
    (e : E.Extension Z X) : (extensionKernelIso e).hom ≫ kernel.ι e.g = e.f :=
  conflationKernelIso_hom_comp_ι E e.conflation

@[reassoc (attr := simp)] theorem extensionKernelIso_inv_comp_f {E : ExactStructure C} {Z X : C}
    (e : E.Extension Z X) : (extensionKernelIso e).inv ≫ e.f = kernel.ι e.g :=
  conflationKernelIso_inv_comp_f E e.conflation

/-- A morphism of conflations `φ : S ⟶ T` with `IsIso φ.τ₁` induces an iso on kernels. -/
theorem conflationHom_kernelMap_iso_of_isIso₁ (E : ExactStructure C) {S T : ShortComplex C}
    (φ : S ⟶ T) (hS : E.Conflation S) (hT : E.Conflation T) [IsIso φ.τ₁] :
    IsIso (Preabelian.kernelMapOfCommSq φ.comm₂₃.symm) :=
  Preabelian.isIso_kernelMapOfCommSq_of_isPullback (E.isPullback_of_conflation_of_isIso₁ φ hS hT)

@[reassoc] theorem conflationHom_kernelMap_comp_iso (E : ExactStructure C) {S T : ShortComplex C}
    (φ : S ⟶ T) (hS : E.Conflation S) (hT : E.Conflation T) :
    (conflationKernelIso E hS).hom ≫ Preabelian.kernelMapOfCommSq φ.comm₂₃.symm =
      φ.τ₁ ≫ (conflationKernelIso E hT).hom := by
  rw [← cancel_mono (kernel.ι T.g)]; simp [Category.assoc, φ.comm₁₂]

/-- For `e : E.Extension Z X` and `u : Z' ⟶ Z`, `kernel (e.pullback u).g ⟶ kernel e.g` is iso. -/
theorem pullbackExtension_kernelMap_iso {E : ExactStructure C} {Z Z' X : C}
    (e : E.Extension Z X) (u : Z' ⟶ Z) :
    IsIso (Preabelian.kernelMapOfCommSq (e.pullbackFst_g u).symm) :=
  Preabelian.isIso_kernelMapOfCommSq_of_isPullback (e.isPullback u)

/-- Canonical isomorphism `kernel (e.pullback u).g ≅ kernel e.g`. -/
def pullbackExtensionKernelIso {E : ExactStructure C} {Z Z' X : C} (e : E.Extension Z X)
    (u : Z' ⟶ Z) : kernel (e.pullback u).g ≅ kernel e.g :=
  have := pullbackExtension_kernelMap_iso e u
  asIso (Preabelian.kernelMapOfCommSq (e.pullbackFst_g u).symm)

theorem pullbackExtensionKernelIso_hom {E : ExactStructure C} {Z Z' X : C}
    (e : E.Extension Z X) (u : Z' ⟶ Z) :
    (pullbackExtensionKernelIso e u).hom = Preabelian.kernelMapOfCommSq (e.pullbackFst_g u).symm :=
  by dsimp [pullbackExtensionKernelIso]

@[reassoc (attr := simp)] theorem pullbackExtensionKernelIso_hom_comp_ι {E : ExactStructure C}
    {Z Z' X : C} (e : E.Extension Z X) (u : Z' ⟶ Z) :
    (pullbackExtensionKernelIso e u).hom ≫ kernel.ι e.g =
      kernel.ι (e.pullback u).g ≫ e.pullbackFst u :=
  Preabelian.kernelMapOfCommSq_comp_ι (e.pullbackFst_g u).symm

@[reassoc (attr := simp)] theorem pullbackExtensionKernelIso_inv_comp_ι {E : ExactStructure C}
    {Z Z' X : C} (e : E.Extension Z X) (u : Z' ⟶ Z) :
    (pullbackExtensionKernelIso e u).inv ≫ kernel.ι (e.pullback u).g ≫ e.pullbackFst u =
      kernel.ι e.g := by
  rw [← pullbackExtensionKernelIso_hom_comp_ι, Iso.inv_hom_id_assoc]

@[reassoc] theorem extensionKernelIso_pullback_comp_pullbackExtensionKernelIso
    {E : ExactStructure C} {Z Z' X : C} (e : E.Extension Z X) (u : Z' ⟶ Z) :
    (extensionKernelIso (e.pullback u)).hom ≫ (pullbackExtensionKernelIso e u).hom =
      (extensionKernelIso e).hom := by rw [← cancel_mono (kernel.ι e.g), Category.assoc]; simp

theorem pullbackExtensionKernelIso_hom_eq {E : ExactStructure C} {Z Z' X : C}
    (e : E.Extension Z X) (u : Z' ⟶ Z) :
    (pullbackExtensionKernelIso e u).hom =
      (extensionKernelIso (e.pullback u)).inv ≫ (extensionKernelIso e).hom := by
  rw [Iso.eq_inv_comp]; exact extensionKernelIso_pullback_comp_pullbackExtensionKernelIso e u

/-- Pulling back an `E`-extension along `𝟙 Z` yields an isomorphism on middle objects. -/
theorem pullbackExtension_pullbackFst_id_isIso {E : ExactStructure C} {Z X : C}
    (e : E.Extension Z X) : IsIso (e.pullbackFst (𝟙 Z)) :=
  ⟨(e.isPullback (𝟙 Z)).lift (𝟙 e.obj) e.g (by simp),
    (e.isPullback (𝟙 Z)).hom_ext (by simp) (by simp [ExactStructure.Extension.pullbackFst_g]),
    by simp⟩

/-- Functoriality on `𝟙 Z` for `Preabelian.kernelMapOfCommSq` of a pullback extension. -/
theorem pullbackExtension_kernelMap_id {E : ExactStructure C} {Z X : C} (e : E.Extension Z X) :
    let ψ : e.obj ⟶ (e.pullback (𝟙 Z)).obj := (e.isPullback (𝟙 Z)).lift (𝟙 e.obj) e.g (by simp)
    (extensionKernelIso (e.pullback (𝟙 Z))).hom ≫
        Preabelian.kernelMapOfCommSq (e.pullbackFst_g (𝟙 Z)).symm = (extensionKernelIso e).hom ∧
      Preabelian.kernelMapOfCommSq (show e.g ≫ 𝟙 Z = ψ ≫ (e.pullback (𝟙 Z)).g by simp [ψ]) ≫
        Preabelian.kernelMapOfCommSq (e.pullbackFst_g (𝟙 Z)).symm = 𝟙 (kernel e.g) := by
  intro ψ; refine ⟨extensionKernelIso_pullback_comp_pullbackExtensionKernelIso e (𝟙 Z), ?_⟩
  rw [← cancel_mono (kernel.ι e.g)]; simp [ψ, (e.isPullback (𝟙 Z)).lift_fst _ _ _]

private def pullbackCompObjIso {E : ExactStructure C} {Z Z' Z'' X : C} (e : E.Extension Z X)
    (u : Z' ⟶ Z) (u' : Z'' ⟶ Z') :
    ((e.pullback u).pullback u').obj ≅ (e.pullback (u' ≫ u)).obj :=
  let φ := (e.isPullback (u' ≫ u)).lift ((e.pullback u).pullbackFst u' ≫ e.pullbackFst u)
    ((e.pullback u).pullback u').g (by rw [Category.assoc,
      ExactStructure.Extension.pullbackFst_g, ExactStructure.Extension.pullbackFst_g_assoc])
  have h₁ : ((e.pullback u).pullback u').f ≫ φ = (e.pullback (u' ≫ u)).f := by
    apply (e.isPullback (u' ≫ u)).hom_ext <;> simp [φ]
  have := ExactStructure.Extension.isIso_of_f_comp_eq_of_comp_g_eq φ h₁ (by simp [φ]); asIso φ

/-- Canonical kernel iso `kernel ((e.pullback u).pullback u').g ≅ kernel (e.pullback (u' ≫ u)).g`.
-/
def pullbackExtensionPullbackCompIso {E : ExactStructure C} {Z Z' Z'' X : C}
    (e : E.Extension Z X) (u : Z' ⟶ Z) (u' : Z'' ⟶ Z') :
    kernel ((e.pullback u).pullback u').g ≅ kernel (e.pullback (u' ≫ u)).g :=
  have hsq : ((e.pullback u).pullback u').g ≫ 𝟙 Z'' =
      (pullbackCompObjIso e u u').hom ≫ (e.pullback (u' ≫ u)).g := by simp [pullbackCompObjIso]
  have := isIso_kernelMap_of_isIso hsq; asIso (Preabelian.kernelMapOfCommSq hsq)

/-- Functoriality on `u' ≫ u` for `Preabelian.kernelMapOfCommSq`. -/
theorem pullbackExtension_kernelMap_comp {E : ExactStructure C} {Z Z' Z'' X : C}
    (e : E.Extension Z X) (u : Z' ⟶ Z) (u' : Z'' ⟶ Z') :
    Preabelian.kernelMapOfCommSq ((e.pullback u).pullbackFst_g u').symm ≫
        Preabelian.kernelMapOfCommSq (e.pullbackFst_g u).symm =
      Preabelian.kernelMapOfCommSq (show ((e.pullback u).pullback u').g ≫ (u' ≫ u) =
          ((e.pullback u).pullbackFst u' ≫ e.pullbackFst u) ≫ e.g by
        rw [Category.assoc]; symm; rw [ExactStructure.Extension.pullbackFst_g,
          ExactStructure.Extension.pullbackFst_g_assoc]) :=
  Preabelian.kernelMapOfCommSq_comp _ _ _

/-- Functoriality on `u' ≫ u` for `pullbackExtensionKernelIso`. -/
theorem pullbackExtensionKernelIso_comp {E : ExactStructure C} {Z Z' Z'' X : C}
    (e : E.Extension Z X) (u : Z' ⟶ Z) (u' : Z'' ⟶ Z') :
    pullbackExtensionKernelIso (e.pullback u) u' ≪≫ pullbackExtensionKernelIso e u =
      pullbackExtensionPullbackCompIso e u u' ≪≫ pullbackExtensionKernelIso e (u' ≫ u) := by
  ext1; rw [← cancel_mono (kernel.ι e.g)]
  have hfst : (pullbackCompObjIso e u u').hom ≫ e.pullbackFst (u' ≫ u) =
      (e.pullback u).pullbackFst u' ≫ e.pullbackFst u := by
    dsimp [pullbackCompObjIso]; exact (e.isPullback (u' ≫ u)).lift_fst _ _ _
  simp [pullbackExtensionPullbackCompIso, Category.assoc, hfst]

end PullbackKernelBridge

/-! ### 3. Pushout Extensions, Induced Cokernel Maps, and Opposite Duality -/

section OppositeExtension

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The opposite extension `E.op.Extension (op X) (op Z)` attached to `e : E.Extension Z X`. -/
abbrev extensionOp {E : ExactStructure C} {Z X : C} (e : E.Extension Z X) :
    E.op.Extension (op X) (op Z) where
  obj := op e.obj; f := e.g.op; g := e.f.op
  zero := by rw [← op_comp, e.zero, op_zero]
  conflation := (E.op_conflation_op_iff e.shortComplex).mpr e.conflation

end OppositeExtension

section PushoutCokernelBridge

variable {C : Type u} [Category.{v} C] [Preadditive C] [Preabelian.IsPreabelian C]

/-- Canonical isomorphism `cokernel S.f ≅ S.X₃` for an `E`-conflation `S`. -/
def conflationCokernelIso (E : ExactStructure C) {S : ShortComplex C} (hS : E.Conflation S) :
    cokernel S.f ≅ S.X₃ :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (E.isKernelCokernelPair S hS).gIsCokernel

@[reassoc (attr := simp)] theorem π_comp_conflationCokernelIso_hom (E : ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    cokernel.π S.f ≫ (conflationCokernelIso E hS).hom = S.g :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (E.isKernelCokernelPair S hS).gIsCokernel WalkingParallelPair.one

@[reassoc (attr := simp)] theorem g_comp_conflationCokernelIso_inv (E : ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S) :
    S.g ≫ (conflationCokernelIso E hS).inv = cokernel.π S.f := by
  rw [← π_comp_conflationCokernelIso_hom E hS, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Canonical isomorphism `cokernel e.f ≅ Z` for an extension `e : E.Extension Z X`. -/
def extensionCokernelIso {E : ExactStructure C} {Z X : C} (e : E.Extension Z X) :
    cokernel e.f ≅ Z := conflationCokernelIso E e.conflation

@[reassoc (attr := simp)] theorem π_comp_extensionCokernelIso_hom {E : ExactStructure C} {Z X : C}
    (e : E.Extension Z X) : cokernel.π e.f ≫ (extensionCokernelIso e).hom = e.g :=
  π_comp_conflationCokernelIso_hom E e.conflation

@[reassoc (attr := simp)] theorem g_comp_extensionCokernelIso_inv {E : ExactStructure C} {Z X : C}
    (e : E.Extension Z X) : e.g ≫ (extensionCokernelIso e).inv = cokernel.π e.f :=
  g_comp_conflationCokernelIso_inv E e.conflation

/-- A morphism of conflations `φ : S ⟶ T` with `IsIso φ.τ₃` induces an iso on cokernels. -/
theorem conflationHom_cokernelMap_iso_of_isIso₃ (E : ExactStructure C) {S T : ShortComplex C}
    (φ : S ⟶ T) (hS : E.Conflation S) (hT : E.Conflation T) [IsIso φ.τ₃] :
    IsIso (Preabelian.cokernelMapOfCommSq φ.comm₁₂.symm) :=
  Preabelian.isIso_cokernelMapOfCommSq_of_isPushout (E.isPushout_of_conflation_of_isIso₃ φ hS hT)

@[reassoc] theorem conflationHom_cokernelMap_comp_iso (E : ExactStructure C) {S T : ShortComplex C}
    (φ : S ⟶ T) (hS : E.Conflation S) (hT : E.Conflation T) :
    Preabelian.cokernelMapOfCommSq φ.comm₁₂.symm ≫ (conflationCokernelIso E hT).hom =
      (conflationCokernelIso E hS).hom ≫ φ.τ₃ := by
  rw [← cancel_epi (cokernel.π S.f)]; simp [φ.comm₂₃]

/-- For `e : E.Extension Z X` and `v : X ⟶ X'`, `cokernel e.f ⟶ cokernel (e.pushout v).f` is
iso. -/
theorem pushoutExtension_cokernelMap_iso {E : ExactStructure C} {Z X X' : C}
    (e : E.Extension Z X) (v : X ⟶ X') :
    IsIso (Preabelian.cokernelMapOfCommSq (e.f_pushoutInl v)) :=
  Preabelian.isIso_cokernelMapOfCommSq_of_isPushout (e.isPushout v)

/-- Canonical isomorphism `cokernel e.f ≅ cokernel (e.pushout v).f`. -/
def pushoutExtensionCokernelIso {E : ExactStructure C} {Z X X' : C} (e : E.Extension Z X)
    (v : X ⟶ X') : cokernel e.f ≅ cokernel (e.pushout v).f :=
  have := pushoutExtension_cokernelMap_iso e v
  asIso (Preabelian.cokernelMapOfCommSq (e.f_pushoutInl v))

theorem pushoutExtensionCokernelIso_hom {E : ExactStructure C} {Z X X' : C}
    (e : E.Extension Z X) (v : X ⟶ X') :
    (pushoutExtensionCokernelIso e v).hom = Preabelian.cokernelMapOfCommSq (e.f_pushoutInl v) := by
  dsimp [pushoutExtensionCokernelIso]

@[reassoc (attr := simp)] theorem π_comp_pushoutExtensionCokernelIso_hom {E : ExactStructure C}
    {Z X X' : C} (e : E.Extension Z X) (v : X ⟶ X') :
    cokernel.π e.f ≫ (pushoutExtensionCokernelIso e v).hom =
      e.pushoutInl v ≫ cokernel.π (e.pushout v).f :=
  Preabelian.π_comp_cokernelMapOfCommSq (e.f_pushoutInl v)

@[reassoc (attr := simp)] theorem π_comp_pushoutExtensionCokernelIso_inv {E : ExactStructure C}
    {Z X X' : C} (e : E.Extension Z X) (v : X ⟶ X') :
    e.pushoutInl v ≫ cokernel.π (e.pushout v).f ≫ (pushoutExtensionCokernelIso e v).inv =
      cokernel.π e.f := by
  rw [← π_comp_pushoutExtensionCokernelIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc] theorem pushoutExtensionCokernelIso_comp_extensionCokernelIso {E : ExactStructure C}
    {Z X X' : C} (e : E.Extension Z X) (v : X ⟶ X') :
    (pushoutExtensionCokernelIso e v).hom ≫ (extensionCokernelIso (e.pushout v)).hom =
      (extensionCokernelIso e).hom := by rw [← cancel_epi (cokernel.π e.f)]; simp

theorem pushoutExtensionCokernelIso_hom_eq {E : ExactStructure C} {Z X X' : C}
    (e : E.Extension Z X) (v : X ⟶ X') :
    (pushoutExtensionCokernelIso e v).hom =
      (extensionCokernelIso e).hom ≫ (extensionCokernelIso (e.pushout v)).inv := by
  rw [Iso.eq_comp_inv]; exact pushoutExtensionCokernelIso_comp_extensionCokernelIso e v

/-- Direct compatibility of `pushoutExtensionCokernelIso e v` with `e.g` and `(e.pushout v).g`. -/
theorem pushoutExtensionCokernelIso_compat_g {E : ExactStructure C} {Z X X' : C}
    (e : E.Extension Z X) (v : X ⟶ X') :
    e.g ≫ (extensionCokernelIso (e.pushout v)).inv =
        cokernel.π e.f ≫ (pushoutExtensionCokernelIso e v).hom ∧
      e.pushoutInl v ≫ (e.pushout v).g = e.g := by
  refine ⟨?_, e.pushoutInl_pushout_g v⟩
  rw [← π_comp_extensionCokernelIso_hom, Category.assoc,
    ← pushoutExtensionCokernelIso_comp_extensionCokernelIso e v, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Pushing out an `E`-extension along `𝟙 X` yields an isomorphism on middle objects. -/
theorem pushoutExtension_pushoutInl_id_isIso {E : ExactStructure C} {Z X : C}
    (e : E.Extension Z X) : IsIso (e.pushoutInl (𝟙 X)) := by
  let ψ := (e.isPushout (𝟙 X)).desc (𝟙 e.obj) e.f (by simp)
  have hinl : e.pushoutInl (𝟙 X) ≫ ψ = 𝟙 e.obj := (e.isPushout (𝟙 X)).inl_desc _ _ _
  have hinr : (e.pushout (𝟙 X)).f ≫ ψ = e.f := (e.isPushout (𝟙 X)).inr_desc _ _ _
  refine ⟨ψ, hinl, (e.isPushout (𝟙 X)).hom_ext (by simp [reassoc_of% hinl]) ?_⟩
  rw [reassoc_of% hinr, Category.comp_id, ExactStructure.Extension.f_pushoutInl, Category.id_comp]

/-- Functoriality on `𝟙 X` for `Preabelian.cokernelMapOfCommSq` of a pushout extension. -/
theorem pushoutExtension_cokernelMap_id {E : ExactStructure C} {Z X : C} (e : E.Extension Z X) :
    let ψ : (e.pushout (𝟙 X)).obj ⟶ e.obj := (e.isPushout (𝟙 X)).desc (𝟙 e.obj) e.f (by simp)
    Preabelian.cokernelMapOfCommSq (e.f_pushoutInl (𝟙 X)) ≫
        (extensionCokernelIso (e.pushout (𝟙 X))).hom = (extensionCokernelIso e).hom ∧
      Preabelian.cokernelMapOfCommSq (e.f_pushoutInl (𝟙 X)) ≫
        Preabelian.cokernelMapOfCommSq (show (e.pushout (𝟙 X)).f ≫ ψ = 𝟙 X ≫ e.f by
          rw [Category.id_comp]; exact (e.isPushout (𝟙 X)).inr_desc _ _ _) = 𝟙 (cokernel e.f) := by
  intro ψ; refine ⟨pushoutExtensionCokernelIso_comp_extensionCokernelIso e (𝟙 X), ?_⟩
  have h1 : e.pushoutInl (𝟙 X) ≫ ψ = 𝟙 e.obj := (e.isPushout (𝟙 X)).inl_desc _ _ _
  rw [← cancel_epi (cokernel.π e.f)]; simp only [Category.comp_id,
    Preabelian.π_comp_cokernelMapOfCommSq_assoc, Preabelian.π_comp_cokernelMapOfCommSq]
  rw [reassoc_of% h1]

private def pushoutCompObjIso {E : ExactStructure C} {Z X X' X'' : C} (e : E.Extension Z X)
    (v : X ⟶ X') (v' : X' ⟶ X'') :
    (e.pushout (v ≫ v')).obj ≅ ((e.pushout v).pushout v').obj :=
  let φ := (e.isPushout (v ≫ v')).desc (e.pushoutInl v ≫ (e.pushout v).pushoutInl v')
    ((e.pushout v).pushout v').f (by rw [← Category.assoc, ExactStructure.Extension.f_pushoutInl,
      Category.assoc, ExactStructure.Extension.f_pushoutInl, Category.assoc])
  have h₂ : φ ≫ ((e.pushout v).pushout v').g = (e.pushout (v ≫ v')).g := by
    apply (e.isPushout (v ≫ v')).hom_ext <;> simp [φ]
  have := ExactStructure.Extension.isIso_of_f_comp_eq_of_comp_g_eq φ (by simp [φ]) h₂; asIso φ

/-- Canonical cokernel iso `cokernel (e.pushout (v ≫ v')).f ≅ cokernel ((e.pushout v).pushout
v').f`. -/
def pushoutExtensionPushoutCompIso {E : ExactStructure C} {Z X X' X'' : C}
    (e : E.Extension Z X) (v : X ⟶ X') (v' : X' ⟶ X'') :
    cokernel (e.pushout (v ≫ v')).f ≅ cokernel ((e.pushout v).pushout v').f :=
  have hsq : (e.pushout (v ≫ v')).f ≫ (pushoutCompObjIso e v v').hom =
      𝟙 X'' ≫ ((e.pushout v).pushout v').f := by simp [pushoutCompObjIso]
  have := isIso_cokernelMap_of_isIso hsq; asIso (Preabelian.cokernelMapOfCommSq hsq)

/-- Functoriality on `v ≫ v'` for `Preabelian.cokernelMapOfCommSq`. -/
theorem pushoutExtension_cokernelMap_comp {E : ExactStructure C} {Z X X' X'' : C}
    (e : E.Extension Z X) (v : X ⟶ X') (v' : X' ⟶ X'') :
    Preabelian.cokernelMapOfCommSq (e.f_pushoutInl v) ≫
        Preabelian.cokernelMapOfCommSq ((e.pushout v).f_pushoutInl v') =
      Preabelian.cokernelMapOfCommSq (show e.f ≫ (e.pushoutInl v ≫ (e.pushout v).pushoutInl v') =
          (v ≫ v') ≫ ((e.pushout v).pushout v').f by
        rw [← Category.assoc, ExactStructure.Extension.f_pushoutInl, Category.assoc,
          ExactStructure.Extension.f_pushoutInl, Category.assoc]) :=
  Preabelian.cokernelMapOfCommSq_comp _ _ _

/-- Functoriality on `v ≫ v'` for `pushoutExtensionCokernelIso`. -/
theorem pushoutExtensionCokernelIso_comp {E : ExactStructure C} {Z X X' X'' : C}
    (e : E.Extension Z X) (v : X ⟶ X') (v' : X' ⟶ X'') :
    pushoutExtensionCokernelIso e v ≪≫ pushoutExtensionCokernelIso (e.pushout v) v' =
      pushoutExtensionCokernelIso e (v ≫ v') ≪≫ pushoutExtensionPushoutCompIso e v v' := by
  ext1; rw [← cancel_epi (cokernel.π e.f)]
  have hinl : e.pushoutInl (v ≫ v') ≫ (pushoutCompObjIso e v v').hom =
      e.pushoutInl v ≫ (e.pushout v).pushoutInl v' := by
    dsimp [pushoutCompObjIso]; exact (e.isPushout (v ≫ v')).inl_desc _ _ _
  simp only [Iso.trans_hom, pushoutExtensionCokernelIso_hom, pushoutExtensionPushoutCompIso,
    asIso_hom, Preabelian.π_comp_cokernelMapOfCommSq_assoc, Preabelian.π_comp_cokernelMapOfCommSq]
  rw [reassoc_of% hinl]

/-- Opposite duality between `pushoutExtensionCokernelIso` and `Preabelian.kernelMapOfCommSq`. -/
theorem pushoutExtension_cokernelMap_op {E : ExactStructure C} {Z X X' : C}
    (e : E.Extension Z X) (v : X ⟶ X') :
    Preabelian.kernelMapOfCommSq (show (e.pushout v).f.op ≫ v.op =
        (e.pushoutInl v).op ≫ e.f.op by rw [← op_comp, ← op_comp, e.f_pushoutInl v]) =
      (Preabelian.kernelOpIso (e.pushout v).f).hom ≫
        (pushoutExtensionCokernelIso e v).hom.op ≫ (Preabelian.kernelOpIso e.f).inv :=
  Preabelian.kernelMapOfCommSq_op (e.f_pushoutInl v)

/-- Opposite duality between `pullbackExtensionKernelIso` and `Preabelian.cokernelMapOfCommSq`. -/
theorem pullbackExtension_kernelMap_op {E : ExactStructure C} {Z Z' X : C}
    (e : E.Extension Z X) (u : Z' ⟶ Z) :
    Preabelian.cokernelMapOfCommSq (show e.g.op ≫ (e.pullbackFst u).op =
        u.op ≫ (e.pullback u).g.op by rw [← op_comp, ← op_comp, (e.pullbackFst_g u).symm]) =
      (Preabelian.cokernelOpIso e.g).hom ≫ (pullbackExtensionKernelIso e u).hom.op ≫
        (Preabelian.cokernelOpIso (e.pullback u).g).inv :=
  Preabelian.cokernelMapOfCommSq_op (e.pullbackFst_g u).symm

/-- Canonical kernel iso `kernel (e.pushout v).f.op ≅ kernel ((extensionOp e).pullback v.op).g`. -/
def extensionOpPushoutPullbackKernelIso {E : ExactStructure C} {Z X X' : C}
    (e : E.Extension Z X) (v : X ⟶ X') :
    kernel (e.pushout v).f.op ≅ kernel ((extensionOp e).pullback v.op).g :=
  let eOp := extensionOp e
  let φ : (extensionOp (e.pushout v)).obj ⟶ (eOp.pullback v.op).obj :=
    (eOp.isPullback v.op).lift (e.pushoutInl v).op (e.pushout v).f.op
      (by dsimp [eOp, extensionOp]; rw [← op_comp, ← op_comp, e.f_pushoutInl v])
  have h₁ : (extensionOp (e.pushout v)).f ≫ φ = (eOp.pullback v.op).f := by
    apply (eOp.isPullback v.op).hom_ext
    · rw [Category.assoc, (eOp.isPullback v.op).lift_fst,
        ExactStructure.Extension.pullback_f_pullbackFst]
      exact congrArg Quiver.Hom.op (e.pushoutInl_pushout_g v)
    · rw [Category.assoc, (eOp.isPullback v.op).lift_snd, ExactStructure.Extension.zero,
        ExactStructure.Extension.zero]
  have hsnd : φ ≫ (eOp.pullback v.op).g = (e.pushout v).f.op :=
    (eOp.isPullback v.op).lift_snd _ _ _
  have _ : IsIso φ := ExactStructure.Extension.isIso_of_f_comp_eq_of_comp_g_eq φ h₁ hsnd
  have hsq : (e.pushout v).f.op ≫ 𝟙 (op X') = φ ≫ (eOp.pullback v.op).g := by simpa using hsnd.symm
  have := isIso_kernelMap_of_isIso hsq; asIso (Preabelian.kernelMapOfCommSq hsq)

/-- Opposite conjugation identifying pullback kernel iso of `extensionOp e` with pushout cokernel.
-/
theorem pullbackExtensionOp_kernelIso_conj {E : ExactStructure C} {Z X X' : C}
    (e : E.Extension Z X) (v : X ⟶ X') :
    (extensionOpPushoutPullbackKernelIso e v).hom ≫
        (pullbackExtensionKernelIso (extensionOp e) v.op).hom =
      (Preabelian.kernelOpIso (e.pushout v).f).hom ≫
        (pushoutExtensionCokernelIso e v).hom.op ≫ (Preabelian.kernelOpIso e.f).inv := by
  rw [← pushoutExtension_cokernelMap_op e v, ← cancel_mono (kernel.ι e.f.op)]
  have hfst : ((extensionOp e).isPullback v.op).lift (e.pushoutInl v).op (e.pushout v).f.op
      (by dsimp [extensionOp]; rw [← op_comp, ← op_comp, e.f_pushoutInl v]) ≫
      (extensionOp e).pullbackFst v.op = (e.pushoutInl v).op :=
    ((extensionOp e).isPullback v.op).lift_fst _ _ _
  simp only [extensionOpPushoutPullbackKernelIso, pullbackExtensionKernelIso, asIso_hom,
    Category.assoc, Preabelian.kernelMapOfCommSq_comp_ι]
  rw [Preabelian.kernelMapOfCommSq_comp_ι_assoc, hfst]

end PushoutCokernelBridge

/-! ### 4. Bimorphisms, Exact Structures, and Zero-`Ext¹` Criteria -/

section BimorphismBridge

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A bimorphism is an `E`-inflation if and only if it is an isomorphism. -/
theorem bimorphism_isInflation_iff_isIso (E : ExactStructure C) {X Y : C} {f : X ⟶ Y}
    (hf : Preabelian.bimorphisms C f) : E.IsInflation f ↔ IsIso f := by
  have ⟨_, _⟩ := (Preabelian.bimorphisms_iff f).mp hf
  exact ⟨fun hi ↦ isIso_of_regularMono_of_epi f hi.isRegularMono.getStruct,
    fun _ ↦ E.inflations.of_isIso f⟩

/-- A bimorphism is an `E`-deflation if and only if it is an isomorphism. -/
theorem bimorphism_isDeflation_iff_isIso (E : ExactStructure C) {Y Z : C} {f : Y ⟶ Z}
    (hf : Preabelian.bimorphisms C f) : E.IsDeflation f ↔ IsIso f := by
  have ⟨_, _⟩ := (Preabelian.bimorphisms_iff f).mp hf
  exact ⟨fun hp ↦ isIso_of_regularEpi_of_mono f hp.isRegularEpi.getStruct,
    fun _ ↦ E.deflations.of_isIso f⟩

/-- For `e : E.Extension Z X`, `e.f` is a bimorphism if and only if `Z` is a zero object. -/
theorem bimorphism_f_iff_isZero_right {E : ExactStructure C} {Z X : C} (e : E.Extension Z X) :
    Preabelian.bimorphisms C e.f ↔ IsZero Z := by
  rw [Preabelian.bimorphisms_iff]; refine ⟨fun hf ↦ ?_, fun hZ ↦ ?_⟩
  · have : IsIso e.f := (bimorphism_isInflation_iff_isIso E
      ((Preabelian.bimorphisms_iff e.f).mpr hf)).mp (E.isInflation_f e.conflation)
    have hg : e.g = 0 := (cancel_epi e.f).mp (by rw [e.zero, comp_zero])
    have : Epi e.g := e.isKernelCokernelPair.epi_g
    exact (IsZero.iff_id_eq_zero Z).mpr ((cancel_epi e.g).mp (by rw [hg, zero_comp, comp_zero]))
  · have : IsIso e.f :=
      KernelFork.IsLimit.isIso_ι _ e.isKernelCokernelPair.fIsKernel (hZ.eq_of_tgt e.g 0)
    exact ⟨inferInstance, inferInstance⟩

/-- For `e : E.Extension Z X`, `e.g` is a bimorphism if and only if `X` is a zero object. -/
theorem bimorphism_g_iff_isZero_left {E : ExactStructure C} {Z X : C} (e : E.Extension Z X) :
    Preabelian.bimorphisms C e.g ↔ IsZero X := by
  rw [Preabelian.bimorphisms_iff]; refine ⟨fun hg ↦ ?_, fun hX ↦ ?_⟩
  · have : IsIso e.g := (bimorphism_isDeflation_iff_isIso E
      ((Preabelian.bimorphisms_iff e.g).mpr hg)).mp (E.isDeflation_g e.conflation)
    have hf : e.f = 0 := (cancel_mono e.g).mp (by rw [e.zero, zero_comp])
    have : Mono e.f := e.isKernelCokernelPair.mono_f
    exact (IsZero.iff_id_eq_zero X).mpr ((cancel_mono e.f).mp (by rw [hf, comp_zero, zero_comp]))
  · have : IsIso e.g :=
      CokernelCofork.IsColimit.isIso_π _ e.isKernelCokernelPair.gIsCokernel (hX.eq_of_src e.f 0)
    exact ⟨inferInstance, inferInstance⟩

/-- `E.Ext1 Z W` is a subsingleton whenever `Z` is a zero object. -/
theorem subsingleton_ext1_of_isZero_left (E : ExactStructure C) {Z : C} (hZ : IsZero Z) (W : C) :
    Subsingleton (E.Ext1 Z W) :=
  ⟨fun ξ₁ ξ₂ ↦ by
    have hz (ξ : E.Ext1 Z W) : ξ = 0 := by rw [← ExactStructure.Ext1.pullback_id ξ,
      (IsZero.iff_id_eq_zero Z).mp hZ, ExactStructure.Ext1.pullback_zero]
    rw [hz ξ₁, hz ξ₂]⟩

/-- `E.Ext1 W X` is a subsingleton whenever `X` is a zero object. -/
theorem subsingleton_ext1_of_isZero_right (E : ExactStructure C) {X : C} (hX : IsZero X) (W : C) :
    Subsingleton (E.Ext1 W X) :=
  ⟨fun ξ₁ ξ₂ ↦ by
    have hz (ξ : E.Ext1 W X) : ξ = 0 := by rw [← ExactStructure.Ext1.pushout_id ξ,
      (IsZero.iff_id_eq_zero X).mp hX, ExactStructure.Ext1.pushout_zero]
    rw [hz ξ₁, hz ξ₂]⟩

/-- If `e.f` or `e.g` is a bimorphism, `Ext1.mk e = 0` and `Ext¹(Z,-)` or `Ext¹(-,X)` vanishes. -/
theorem bimorphism_zeroExt_criterion {E : ExactStructure C} {Z X : C} (e : E.Extension Z X)
    (h : Preabelian.bimorphisms C e.f ∨ Preabelian.bimorphisms C e.g) :
    ExactStructure.Ext1.mk e = 0 ∧
      ((∀ W : C, Subsingleton (E.Ext1 Z W)) ∨ (∀ W : C, Subsingleton (E.Ext1 W X))) := by
  rcases h with hf | hg
  · have : IsIso e.f := (bimorphism_isInflation_iff_isIso E hf).mp (E.isInflation_f e.conflation)
    exact ⟨(ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono e).mpr inferInstance,
      Or.inl (subsingleton_ext1_of_isZero_left E ((bimorphism_f_iff_isZero_right e).mp hf))⟩
  · have : IsIso e.g := (bimorphism_isDeflation_iff_isIso E hg).mp (E.isDeflation_g e.conflation)
    exact ⟨(ExactStructure.Ext1.mk_eq_zero_iff_isSplitEpi e).mpr inferInstance,
      Or.inr (subsingleton_ext1_of_isZero_right E ((bimorphism_g_iff_isZero_left e).mp hg))⟩

/-- Pushout along an isomorphism induces a bijection on `E.Ext1`. -/
theorem ext1_pushout_bijective_of_isIso (E : ExactStructure C) {Z X X' : C} (v : X ⟶ X')
    [IsIso v] : Function.Bijective (fun ξ : E.Ext1 Z X ↦ ξ.pushout v) :=
  ⟨fun _ _ h ↦ by simpa [ExactStructure.Ext1.pushout_pushout, ExactStructure.Ext1.pushout_id]
      using congrArg (fun θ : E.Ext1 Z X' ↦ θ.pushout (inv v)) h,
    fun η ↦ ⟨η.pushout (inv v), by simp [ExactStructure.Ext1.pushout_pushout,
      ExactStructure.Ext1.pushout_id]⟩⟩

/-- Pullback along an isomorphism induces a bijection on `E.Ext1`. -/
theorem ext1_pullback_bijective_of_isIso (E : ExactStructure C) {Z' Z X : C} (u : Z' ⟶ Z)
    [IsIso u] : Function.Bijective (fun ξ : E.Ext1 Z X ↦ ξ.pullback u) :=
  ⟨fun _ _ h ↦ by simpa [ExactStructure.Ext1.pullback_pullback, ExactStructure.Ext1.pullback_id]
      using congrArg (fun θ : E.Ext1 Z' X ↦ θ.pullback (inv u)) h,
    fun η ↦ ⟨η.pullback (inv u), by simp [ExactStructure.Ext1.pullback_pullback,
      ExactStructure.Ext1.pullback_id]⟩⟩

/-- Cobase change along a bimorphic `E`-inflation is bijective on `Ext¹`. -/
theorem bimorphism_ext1_pushout_bijective_of_isInflation (E : ExactStructure C) {Z X X' : C}
    {v : X ⟶ X'} (hb : Preabelian.bimorphisms C v) (hv : E.IsInflation v) :
    Function.Bijective (fun ξ : E.Ext1 Z X ↦ ξ.pushout v) :=
  have : IsIso v := (bimorphism_isInflation_iff_isIso E hb).mp hv
  ext1_pushout_bijective_of_isIso E v

/-- Base change along a bimorphic `E`-deflation is bijective on `Ext¹`. -/
theorem bimorphism_ext1_pullback_bijective_of_isDeflation (E : ExactStructure C) {Z' Z X : C}
    {u : Z' ⟶ Z} (hb : Preabelian.bimorphisms C u) (hu : E.IsDeflation u) :
    Function.Bijective (fun ξ : E.Ext1 Z X ↦ ξ.pullback u) :=
  have : IsIso u := (bimorphism_isDeflation_iff_isIso E hb).mp hu
  ext1_pullback_bijective_of_isIso E u

/-- Cobase change along `-𝟙 X` equals base change along `-𝟙 Z` on `E.Ext1 Z X`. -/
theorem ext1_pushout_neg_id_eq_pullback_neg_id {E : ExactStructure C} {Z X : C}
    (ξ : E.Ext1 Z X) : ξ.pushout (-𝟙 X) = ξ.pullback (-𝟙 Z) := by
  rw [← ExactStructure.Ext1.neg_eq_pushout, ← ExactStructure.Ext1.neg_eq_pullback]

end BimorphismBridge

/-! ### 5. `3 × 3` Preabelian Exactness, Kernel/Cokernel Splicing, and `Ext¹` Splicing -/

section ThreeByThreeSplicing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Preabelian.IsPreabelian C]

/-- Bottom row of a `3 × 3` diagram of conflations (except row 3) is preabelian-exact. -/
theorem threeByThree_row₃_isPreabelianExact (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hC₁ : E.Conflation (G.map ShortComplex.π₁))
    (hC₂ : E.Conflation (G.map ShortComplex.π₂)) (hC₃ : E.Conflation (G.map ShortComplex.π₃))
    (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂) :
    Preabelian.IsPreabelianExact G.X₃.f G.X₃.g :=
  conflation_isPreabelianExact E
    (_root_.CategoryTheory.Exact.nine_lemma_row₃ E hC₁ hC₂ hC₃ hR₁ hR₂)

/-- Top row of a `3 × 3` diagram of conflations (except row 1) is preabelian-exact. -/
theorem threeByThree_row₁_isPreabelianExact (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hC₁ : E.Conflation (G.map ShortComplex.π₁))
    (hC₂ : E.Conflation (G.map ShortComplex.π₂)) (hC₃ : E.Conflation (G.map ShortComplex.π₃))
    (hR₂ : E.Conflation G.X₂) (hR₃ : E.Conflation G.X₃) :
    Preabelian.IsPreabelianExact G.X₁.f G.X₁.g :=
  conflation_isPreabelianExact E
    (_root_.CategoryTheory.Exact.nine_lemma_row₁ E hC₁ hC₂ hC₃ hR₂ hR₃)

/-- Middle row of a `3 × 3` diagram of conflations (except row 2) is preabelian-exact. -/
theorem threeByThree_row₂_isPreabelianExact (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hC₁ : E.Conflation (G.map ShortComplex.π₁))
    (hC₂ : E.Conflation (G.map ShortComplex.π₂)) (hC₃ : E.Conflation (G.map ShortComplex.π₃))
    (hR₁ : E.Conflation G.X₁) (hR₃ : E.Conflation G.X₃) :
    Preabelian.IsPreabelianExact G.X₂.f G.X₂.g :=
  conflation_isPreabelianExact E
    (_root_.CategoryTheory.Exact.nine_lemma_row₂ E hC₁ hC₂ hC₃ hR₁ hR₃)

/-- Rightmost column of a `3 × 3` diagram of conflations (except col 3) is preabelian-exact. -/
theorem threeByThree_col₃_isPreabelianExact (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂)
    (hR₃ : E.Conflation G.X₃) (hC₁ : E.Conflation (G.map ShortComplex.π₁))
    (hC₂ : E.Conflation (G.map ShortComplex.π₂)) :
    Preabelian.IsPreabelianExact G.f.τ₃ G.g.τ₃ :=
  conflation_isPreabelianExact E
    (_root_.CategoryTheory.Exact.nine_lemma_col₃ E hR₁ hR₂ hR₃ hC₁ hC₂)

/-- Leftmost column of a `3 × 3` diagram of conflations (except col 1) is preabelian-exact. -/
theorem threeByThree_col₁_isPreabelianExact (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂)
    (hR₃ : E.Conflation G.X₃) (hC₂ : E.Conflation (G.map ShortComplex.π₂))
    (hC₃ : E.Conflation (G.map ShortComplex.π₃)) :
    Preabelian.IsPreabelianExact G.f.τ₁ G.g.τ₁ :=
  conflation_isPreabelianExact E
    (_root_.CategoryTheory.Exact.nine_lemma_col₁ E hR₁ hR₂ hR₃ hC₂ hC₃)

/-- Middle column of a `3 × 3` diagram of conflations (except col 2) is preabelian-exact. -/
theorem threeByThree_col₂_isPreabelianExact (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂)
    (hR₃ : E.Conflation G.X₃) (hC₁ : E.Conflation (G.map ShortComplex.π₁))
    (hC₃ : E.Conflation (G.map ShortComplex.π₃)) :
    Preabelian.IsPreabelianExact G.f.τ₂ G.g.τ₂ :=
  conflation_isPreabelianExact E
    (_root_.CategoryTheory.Exact.nine_lemma_col₂ E hR₁ hR₂ hR₃ hC₁ hC₃)

/-- Induced kernel maps across `3 × 3` vertical second legs compose to zero. -/
@[reassoc] theorem threeByThree_kernelMap_comp_zero (G : ShortComplex (ShortComplex C)) :
    Preabelian.kernelMapOfCommSq G.g.comm₁₂ ≫ Preabelian.kernelMapOfCommSq G.g.comm₂₃ = 0 := by
  rw [← cancel_mono (kernel.ι G.g.τ₃)]; simp [Category.assoc]

/-- Induced cokernel maps across `3 × 3` vertical first legs compose to zero. -/
@[reassoc] theorem threeByThree_cokernelMap_comp_zero (G : ShortComplex (ShortComplex C)) :
    Preabelian.cokernelMapOfCommSq G.f.comm₁₂ ≫ Preabelian.cokernelMapOfCommSq G.f.comm₂₃ = 0 := by
  rw [← cancel_epi (cokernel.π G.f.τ₁)]; simp

/-- Kernel splicing identity in a `3 × 3` grid. -/
theorem threeByThree_kernelMap_splice (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₂ : E.Conflation (G.map ShortComplex.π₂))
    (hC₃ : E.Conflation (G.map ShortComplex.π₃)) (hR₂ : E.Conflation G.X₂)
    (hR₃ : E.Conflation G.X₃) :
    let κ₁ := conflationKernelIso E hC₁; let κ₂ := conflationKernelIso E hC₂
    let κ₃ := conflationKernelIso E hC₃; let k₁ := Preabelian.kernelMapOfCommSq G.g.comm₁₂
    let k₂ := Preabelian.kernelMapOfCommSq G.g.comm₂₃
    k₁ ≫ k₂ = 0 ∧ κ₁.hom ≫ k₁ = G.X₁.f ≫ κ₂.hom ∧ κ₂.hom ≫ k₂ = G.X₁.g ≫ κ₃.hom ∧
      Preabelian.IsPreabelianExact k₁ k₂ ∧
      E.Conflation (ShortComplex.mk k₁ k₂ (threeByThree_kernelMap_comp_zero G)) := by
  intro κ₁ κ₂ κ₃ k₁ k₂; have hzero := threeByThree_kernelMap_comp_zero G
  have hk₁ : κ₁.hom ≫ kernel.ι G.g.τ₁ = G.f.τ₁ := conflationKernelIso_hom_comp_ι E hC₁
  have hk₂ : κ₂.hom ≫ kernel.ι G.g.τ₂ = G.f.τ₂ := conflationKernelIso_hom_comp_ι E hC₂
  have hk₃ : κ₃.hom ≫ kernel.ι G.g.τ₃ = G.f.τ₃ := conflationKernelIso_hom_comp_ι E hC₃
  have hint₁ : κ₁.hom ≫ k₁ = G.X₁.f ≫ κ₂.hom := by
    rw [← cancel_mono (kernel.ι G.g.τ₂), Category.assoc, Preabelian.kernelMapOfCommSq_comp_ι,
      ← Category.assoc, hk₁, G.f.comm₁₂, Category.assoc, hk₂]
  have hint₂ : κ₂.hom ≫ k₂ = G.X₁.g ≫ κ₃.hom := by
    rw [← cancel_mono (kernel.ι G.g.τ₃), Category.assoc, Preabelian.kernelMapOfCommSq_comp_ι,
      ← Category.assoc, hk₂, G.f.comm₂₃, Category.assoc, hk₃]
  let e : G.X₁ ≅ ShortComplex.mk k₁ k₂ hzero := ShortComplex.isoMk κ₁ κ₂ κ₃ hint₁ hint₂
  have hKconf :=
    E.conflation_of_iso e (_root_.CategoryTheory.Exact.nine_lemma_row₁ E hC₁ hC₂ hC₃ hR₂ hR₃)
  exact ⟨hzero, hint₁, hint₂, conflation_isPreabelianExact E hKconf, hKconf⟩

/-- Cokernel splicing identity in a `3 × 3` grid. -/
theorem threeByThree_cokernelMap_splice (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₂ : E.Conflation (G.map ShortComplex.π₂))
    (hC₃ : E.Conflation (G.map ShortComplex.π₃)) (hR₁ : E.Conflation G.X₁)
    (hR₂ : E.Conflation G.X₂) :
    let γ₁ := conflationCokernelIso E hC₁; let γ₂ := conflationCokernelIso E hC₂
    let γ₃ := conflationCokernelIso E hC₃; let c₁ := Preabelian.cokernelMapOfCommSq G.f.comm₁₂
    let c₂ := Preabelian.cokernelMapOfCommSq G.f.comm₂₃
    c₁ ≫ c₂ = 0 ∧ c₁ ≫ γ₂.hom = γ₁.hom ≫ G.X₃.f ∧ c₂ ≫ γ₃.hom = γ₂.hom ≫ G.X₃.g ∧
      Preabelian.IsPreabelianExact c₁ c₂ ∧
      E.Conflation (ShortComplex.mk c₁ c₂ (threeByThree_cokernelMap_comp_zero G)) := by
  intro γ₁ γ₂ γ₃ c₁ c₂; have hzero := threeByThree_cokernelMap_comp_zero G
  have hg₁ : cokernel.π G.f.τ₁ ≫ γ₁.hom = G.g.τ₁ := π_comp_conflationCokernelIso_hom E hC₁
  have hg₂ : cokernel.π G.f.τ₂ ≫ γ₂.hom = G.g.τ₂ := π_comp_conflationCokernelIso_hom E hC₂
  have hg₃ : cokernel.π G.f.τ₃ ≫ γ₃.hom = G.g.τ₃ := π_comp_conflationCokernelIso_hom E hC₃
  have hint₁ : c₁ ≫ γ₂.hom = γ₁.hom ≫ G.X₃.f := by
    rw [← cancel_epi (cokernel.π G.f.τ₁), ← Category.assoc, Preabelian.π_comp_cokernelMapOfCommSq,
      Category.assoc, hg₂, ← Category.assoc, hg₁, G.g.comm₁₂]
  have hint₂ : c₂ ≫ γ₃.hom = γ₂.hom ≫ G.X₃.g := by
    rw [← cancel_epi (cokernel.π G.f.τ₂), ← Category.assoc, Preabelian.π_comp_cokernelMapOfCommSq,
      Category.assoc, hg₃, ← Category.assoc, hg₂, G.g.comm₂₃]
  let e : ShortComplex.mk c₁ c₂ hzero ≅ G.X₃ := ShortComplex.isoMk γ₁ γ₂ γ₃ hint₁.symm hint₂.symm
  have hCconf := E.conflation_of_iso e.symm
    (_root_.CategoryTheory.Exact.nine_lemma_row₃ E hC₁ hC₂ hC₃ hR₁ hR₂)
  exact ⟨hzero, hint₁, hint₂, conflation_isPreabelianExact E hCconf, hCconf⟩

end ThreeByThreeSplicing

section ThreeByThreeExtSplicing

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Extension attached to an `E`-conflation `S`. -/
abbrev conflationExtension (E : ExactStructure C) {S : ShortComplex C} (hS : E.Conflation S) :
    E.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, S.zero, hS⟩

/-- Row `Ext¹` splicing identities for a `3 × 3` diagram whose three rows are `E`-conflations. -/
theorem threeByThree_ext1_splice_row (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂) (hR₃ : E.Conflation G.X₃) :
    let r₁ := conflationExtension E hR₁; let r₂ := conflationExtension E hR₂
    let r₃ := conflationExtension E hR₃
    (ExactStructure.Ext1.mk r₁).pushout G.f.τ₁ = (ExactStructure.Ext1.mk r₂).pullback G.f.τ₃ ∧
    (ExactStructure.Ext1.mk r₂).pushout G.g.τ₁ = (ExactStructure.Ext1.mk r₃).pullback G.g.τ₃ ∧
    ((ExactStructure.Ext1.mk r₂).pullback G.f.τ₃).pushout G.g.τ₁ = 0 ∧
    ((ExactStructure.Ext1.mk r₂).pushout G.g.τ₁).pullback G.f.τ₃ = 0 := by
  intro r₁ r₂ r₃
  have h12 : (ExactStructure.Ext1.mk r₁).pushout G.f.τ₁ =
      (ExactStructure.Ext1.mk r₂).pullback G.f.τ₃ :=
    ExactStructure.Ext1.pushout_mk_eq_pullback_mk G.f.τ₂ G.f.comm₁₂.symm G.f.comm₂₃
  have h23 : (ExactStructure.Ext1.mk r₂).pushout G.g.τ₁ =
      (ExactStructure.Ext1.mk r₃).pullback G.g.τ₃ :=
    ExactStructure.Ext1.pushout_mk_eq_pullback_mk G.g.τ₂ G.g.comm₁₂.symm G.g.comm₂₃
  have hz₁ : G.f.τ₁ ≫ G.g.τ₁ = 0 := congrArg (·.τ₁) G.zero
  have hz₃ : G.f.τ₃ ≫ G.g.τ₃ = 0 := congrArg (·.τ₃) G.zero
  exact ⟨h12, h23,
    by rw [← h12, ExactStructure.Ext1.pushout_pushout, hz₁, ExactStructure.Ext1.pushout_zero],
    by rw [h23, ExactStructure.Ext1.pullback_pullback, hz₃, ExactStructure.Ext1.pullback_zero]⟩

/-- Column `Ext¹` splicing identities for a `3 × 3` diagram whose columns are `E`-conflations. -/
theorem threeByThree_ext1_splice_col (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₂ : E.Conflation (G.map ShortComplex.π₂))
    (hC₃ : E.Conflation (G.map ShortComplex.π₃)) :
    let c₁ := conflationExtension E hC₁; let c₂ := conflationExtension E hC₂
    let c₃ := conflationExtension E hC₃
    (ExactStructure.Ext1.mk c₁).pushout G.X₁.f = (ExactStructure.Ext1.mk c₂).pullback G.X₃.f ∧
    (ExactStructure.Ext1.mk c₂).pushout G.X₁.g = (ExactStructure.Ext1.mk c₃).pullback G.X₃.g ∧
    ((ExactStructure.Ext1.mk c₂).pullback G.X₃.f).pushout G.X₁.g = 0 ∧
    ((ExactStructure.Ext1.mk c₂).pushout G.X₁.g).pullback G.X₃.f = 0 := by
  intro c₁ c₂ c₃
  have h12 : (ExactStructure.Ext1.mk c₁).pushout G.X₁.f =
      (ExactStructure.Ext1.mk c₂).pullback G.X₃.f :=
    ExactStructure.Ext1.pushout_mk_eq_pullback_mk G.X₂.f G.f.comm₁₂ G.g.comm₁₂.symm
  have h23 : (ExactStructure.Ext1.mk c₂).pushout G.X₁.g =
      (ExactStructure.Ext1.mk c₃).pullback G.X₃.g :=
    ExactStructure.Ext1.pushout_mk_eq_pullback_mk G.X₂.g G.f.comm₂₃ G.g.comm₂₃.symm
  exact ⟨h12, h23,
    by rw [← h12, ExactStructure.Ext1.pushout_pushout, G.X₁.zero,
      ExactStructure.Ext1.pushout_zero],
    by rw [h23, ExactStructure.Ext1.pullback_pullback, G.X₃.zero,
      ExactStructure.Ext1.pullback_zero]⟩

end ThreeByThreeExtSplicing

/-! ### 6. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- In `Preabelian.TorsionFreeAb`, `2 • 𝟙 Preabelian.torsionFreeInt` is a bimorphism. -/
theorem torsionFreeInt_twoMul_bimorphism :
    Preabelian.bimorphisms Preabelian.TorsionFreeAb (2 • 𝟙 Preabelian.torsionFreeInt) := by
  rw [Preabelian.bimorphisms_iff]
  refine ⟨Preadditive.mono_of_cancel_zero _ fun {T} u hu ↦ ?_,
    Preadditive.epi_of_cancel_zero _ fun {T} v hv ↦ ?_⟩
  · have h2 : 2 • u = 0 := by simpa [Preadditive.comp_nsmul] using hu
    have : IsAddTorsionFree Preabelian.torsionFreeInt.obj := Preabelian.torsionFreeInt.property
    ext1; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact (nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp
      (congrArg (fun φ : T ⟶ Preabelian.torsionFreeInt ↦ φ.hom x) h2)
  · have h2 : 2 • v = 0 := by simpa [Preadditive.nsmul_comp] using hv
    have : IsAddTorsionFree T.obj := T.property
    ext1; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact (nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp
      (congrArg (fun φ : Preabelian.torsionFreeInt ⟶ T ↦ φ.hom x) h2)

/-- In `Preabelian.TorsionFreeAb`, `2 • 𝟙 Preabelian.torsionFreeInt` is not an isomorphism. -/
theorem torsionFreeInt_twoMul_not_isIso : ¬ IsIso (2 • 𝟙 Preabelian.torsionFreeInt) := by
  intro hIso
  let f : Preabelian.torsionFreeInt ⟶ Preabelian.torsionFreeInt :=
    2 • 𝟙 Preabelian.torsionFreeInt
  let k : ℤ := (inv f).hom.hom (1 : ℤ)
  have h1 : f.hom.hom k = (1 : ℤ) := congrArg
    (fun φ : Preabelian.torsionFreeInt ⟶ Preabelian.torsionFreeInt ↦ φ.hom.hom (1 : ℤ))
    (IsIso.inv_hom_id f)
  have h2 : f.hom.hom k = k + k := by
    change ((2 : ℕ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) k = k + k; simp [two_mul]
  have h3 : k + k = 1 := h2.symm.trans h1; omega

/-- Sharpness witness in `Preabelian.TorsionFreeAb`: `2 • 𝟙 Preabelian.torsionFreeInt` is a
non-invertible bimorphism, hence neither an inflation nor a deflation in any exact structure. -/
theorem torsionFreeInt_twoMul_not_isInflation_not_isDeflation :
    Nontrivial (Preabelian.torsionFreeInt ⟶ Preabelian.torsionFreeInt) ∧
    IsEmpty (Abelian Preabelian.TorsionFreeAb) ∧
    Nonempty (ExactStructure Preabelian.TorsionFreeAb) ∧
    Preabelian.bimorphisms Preabelian.TorsionFreeAb (2 • 𝟙 Preabelian.torsionFreeInt) ∧
    ¬ IsIso (2 • 𝟙 Preabelian.torsionFreeInt) ∧
    ∀ E : ExactStructure Preabelian.TorsionFreeAb,
      ¬ E.IsInflation (2 • 𝟙 Preabelian.torsionFreeInt) ∧
      ¬ E.IsDeflation (2 • 𝟙 Preabelian.torsionFreeInt) := by
  have hbm := torsionFreeInt_twoMul_bimorphism; have hniso := torsionFreeInt_twoMul_not_isIso
  exact ⟨Preabelian.torsionFreeInt_nontrivial, Preabelian.isEmpty_abelian_torsionFreeAb,
    ⟨ExactStructure.split Preabelian.TorsionFreeAb⟩, hbm, hniso, fun E ↦
    ⟨fun hi ↦ hniso ((bimorphism_isInflation_iff_isIso E hbm).mp hi),
      fun hp ↦ hniso ((bimorphism_isDeflation_iff_isIso E hbm).mp hp)⟩⟩

private lemma ext1_ne_zero_of_not_split {S : ShortComplex (ModuleCat.{0} ℤ)}
    (hS : (ExactStructure.abelian (ModuleCat.{0} ℤ)).Conflation S)
    (hn : ¬ (ExactStructure.split (ModuleCat.{0} ℤ)).Conflation S) :
    ExactStructure.Ext1.mk (conflationExtension _ hS) ≠ 0 := by
  intro hz; rw [ExactStructure.Ext1.mk_eq_zero_iff_isSplitEpi] at hz
  exact hn ((ExactStructure.split_conflation S).mpr
    ⟨((ExactStructure.abelian (ModuleCat.{0} ℤ)).isKernelCokernelPair S hS).splittingOfSection
      (section_ S.g) (IsSplitEpi.id _)⟩)

/-- Concrete non-split `3 × 3` splicing witness realized by
`_root_.CategoryTheory.Exact.intSubgroupNineLemmaGrid 2 2` in `ModuleCat.{0} ℤ`. -/
private theorem intSubgroupTwoTwo_nineLemma_splice_witness :
    ∃ G : ShortComplex (ShortComplex (ModuleCat.{0} ℤ)),
      let E := ExactStructure.abelian (ModuleCat.{0} ℤ)
      let Espl := ExactStructure.split (ModuleCat.{0} ℤ)
      ∃ (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₂ : E.Conflation (G.map ShortComplex.π₂))
        (hC₃ : E.Conflation (G.map ShortComplex.π₃)) (hR₁ : E.Conflation G.X₁)
        (hR₂ : E.Conflation G.X₂) (hR₃ : E.Conflation G.X₃),
        Nontrivial (ModuleCat.{0} ℤ) ∧ ¬ Espl.Conflation (G.map ShortComplex.π₁) ∧
        ¬ Espl.Conflation (G.map ShortComplex.π₂) ∧ ¬ Espl.Conflation G.X₂ ∧
          ¬ Espl.Conflation G.X₃ ∧ Preabelian.IsPreabelianExact G.X₃.f G.X₃.g ∧
        Preabelian.kernelMapOfCommSq G.g.comm₁₂ ≫ Preabelian.kernelMapOfCommSq G.g.comm₂₃ = 0 ∧
        Preabelian.IsPreabelianExact (Preabelian.kernelMapOfCommSq G.g.comm₁₂)
          (Preabelian.kernelMapOfCommSq G.g.comm₂₃) ∧
        Preabelian.cokernelMapOfCommSq G.f.comm₁₂ ≫ Preabelian.cokernelMapOfCommSq G.f.comm₂₃ = 0 ∧
        Preabelian.IsPreabelianExact (Preabelian.cokernelMapOfCommSq G.f.comm₁₂)
          (Preabelian.cokernelMapOfCommSq G.f.comm₂₃) ∧
        (ExactStructure.Ext1.mk (conflationExtension E hR₁)).pushout G.f.τ₁ =
          (ExactStructure.Ext1.mk (conflationExtension E hR₂)).pullback G.f.τ₃ ∧
        (ExactStructure.Ext1.mk (conflationExtension E hR₂)).pushout G.g.τ₁ =
          (ExactStructure.Ext1.mk (conflationExtension E hR₃)).pullback G.g.τ₃ ∧
        ((ExactStructure.Ext1.mk (conflationExtension E hR₂)).pullback G.f.τ₃).pushout
          G.g.τ₁ = 0 ∧
        (ExactStructure.Ext1.mk (conflationExtension E hC₁)).pushout G.X₁.f =
          (ExactStructure.Ext1.mk (conflationExtension E hC₂)).pullback G.X₃.f ∧
        (ExactStructure.Ext1.mk (conflationExtension E hC₂)).pushout G.X₁.g =
          (ExactStructure.Ext1.mk (conflationExtension E hC₃)).pullback G.X₃.g ∧
        ExactStructure.Ext1.mk (conflationExtension E hR₂) ≠ 0 ∧
        ExactStructure.Ext1.mk (conflationExtension E hR₃) ≠ 0 ∧
        ExactStructure.Ext1.mk (conflationExtension E hC₁) ≠ 0 ∧
        ExactStructure.Ext1.mk (conflationExtension E hC₂) ≠ 0 := by
  let G := _root_.CategoryTheory.Exact.intSubgroupNineLemmaGrid 2 2
  obtain ⟨hn, hG, hR₁, hR₂, hR₃, hnC₁, hnC₂, hnR₂, _⟩ :=
    _root_.CategoryTheory.Exact.intSubgroupNineLemmaGrid_nonSplit
      (m := 2) (k := 2) (by decide) (by decide)
  rw [_root_.CategoryTheory.Exact.shortComplex_conflation_iff] at hG
  obtain ⟨_, _, _, _, _, hnR₃⟩ :=
    _root_.CategoryTheory.Exact.intSubgroupNineLemmaGrid_two_two_nonSplit_X₃
  obtain ⟨hC₁, hC₂, hC₃⟩ := hG
  obtain ⟨hkz, _, _, hkex, _⟩ := threeByThree_kernelMap_splice _ hC₁ hC₂ hC₃ hR₂ hR₃
  obtain ⟨hcz, _, _, hcex, _⟩ := threeByThree_cokernelMap_splice _ hC₁ hC₂ hC₃ hR₁ hR₂
  obtain ⟨h12, h23, hsp, _⟩ := threeByThree_ext1_splice_row _ hR₁ hR₂ hR₃
  obtain ⟨hc12, hc23, _, _⟩ := threeByThree_ext1_splice_col _ hC₁ hC₂ hC₃
  exact ⟨G, hC₁, hC₂, hC₃, hR₁, hR₂, hR₃, hn, hnC₁, hnC₂, hnR₂, hnR₃,
    conflation_isPreabelianExact _ hR₃, hkz, hkex, hcz, hcex, h12, h23, hsp, hc12, hc23,
    ext1_ne_zero_of_not_split hR₂ hnR₂, ext1_ne_zero_of_not_split hR₃ hnR₃,
    ext1_ne_zero_of_not_split hC₁ hnC₁, ext1_ne_zero_of_not_split hC₂ hnC₂⟩

end Witnesses

end PaperLib.CategoryTheory.YonedaExtKanInterop
