module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Abelian Composition Exact Sequences and Finite-Length Endomorphisms

For composable morphisms `u : A ⟶ B` and `v : B ⟶ D` with composite `u ≫ v : A ⟶ D` in an abelian
category `C`, this module constructs the canonical comparison morphisms among kernels, cokernels,
and images, establishes exactness of the six-term kernel–cokernel sequence
`0 ⟶ ker u ⟶ ker (u ≫ v) ⟶ ker v ⟶ coker u ⟶ coker (u ≫ v) ⟶ coker v ⟶ 0`, proves the third
isomorphism theorem identifying `im v / im (u ≫ v)` (`cokernel (imageCompι u v)`) with
`ker (coker (u ≫ v) ⟶ coker v)` (`kernel (cokernelCompπ u v)`), and derives both the canonical and
isomorphism-transported four-term subquotient exact sequences together with their short-exact image
factorizations. It then proves endomorphism invertibility criteria on Artinian, Noetherian, and
finite-length objects in `C`, specializes them to finite-dimensional vector spaces in
`ModuleCat K`, and provides concrete non-vacuity and sharpness witnesses over `ModuleCat ℚ` and
`ModuleCat ℤ`.

## Main definitions

- `PaperLib.CategoryTheory.Abelian.kernelCompι`, `PaperLib.CategoryTheory.Abelian.kernelCompMap`,
  `PaperLib.CategoryTheory.Abelian.kernelToCokernel`,
  `PaperLib.CategoryTheory.Abelian.cokernelCompMap`,
  `PaperLib.CategoryTheory.Abelian.cokernelCompπ`,
  `PaperLib.CategoryTheory.Abelian.imageCompι`: canonical kernel, cokernel, and image comparison
  morphisms for a composable pair `(u, v)`, together with monomorphism and epimorphism instances.
- `PaperLib.CategoryTheory.Abelian.imageToKernelCokernelCompπ`,
  `PaperLib.CategoryTheory.Abelian.cokernelImageCompιIsoKernelCokernelCompπ`,
  `PaperLib.CategoryTheory.Abelian.quotientKernelToKernel`,
  `PaperLib.CategoryTheory.Abelian.cokernelToQuotientImage`: third-isomorphism identification
  `coker (imageCompι u v) ≅ ker (cokernelCompπ u v)` and canonical subquotient comparison maps.
- `PaperLib.CategoryTheory.Abelian.quotientKernelToIso`,
  `PaperLib.CategoryTheory.Abelian.isoToQuotientImage`: isomorphism-transported subquotient
  comparison morphisms.

## Main results

- `PaperLib.CategoryTheory.Abelian.exact_kernelCompι_kernelCompMap`,
  `PaperLib.CategoryTheory.Abelian.exact_kernelCompMap_kernelToCokernel`,
  `PaperLib.CategoryTheory.Abelian.exact_kernelToCokernel_cokernelCompMap`,
  `PaperLib.CategoryTheory.Abelian.exact_cokernelCompMap_cokernelCompπ`: interior
  `ShortComplex.Exact` theorems for the six-term composition sequence.
- `PaperLib.CategoryTheory.Abelian.π_cokernelImageCompιIsoKernelCokernelCompπ_hom_ι`,
  `PaperLib.CategoryTheory.Abelian.exact_quotientKernelToKernel_kernelToCokernel`,
  `PaperLib.CategoryTheory.Abelian.exact_kernelToCokernel_cokernelToQuotientImage`: explicit
  third-isomorphism characterization and four-term subquotient exact sequence.
- `PaperLib.CategoryTheory.Abelian.exact_quotientKernelToIso_of_eq`,
  `PaperLib.CategoryTheory.Abelian.exact_isoToQuotientImage_of_eq`,
  `PaperLib.CategoryTheory.Abelian.shortExact_quotientKernelToIso_factorThruImage`,
  `PaperLib.CategoryTheory.Abelian.shortExact_image_ι_isoToQuotientImage`,
  `PaperLib.CategoryTheory.Abelian.isIso_iff_isZero_quotientKernel_and_quotientImage`: transported
  four-term subquotient exactness, short-exact image factorizations through `Limits.image ω`, and
  invertibility criterion.
- `PaperLib.CategoryTheory.Abelian.isNoetherianObject_iff_isArtinianObject_op`,
  `PaperLib.CategoryTheory.Abelian.isArtinianObject_iff_isNoetherianObject_op`,
  `PaperLib.CategoryTheory.Abelian.isIso_of_isArtinianObject_of_mono`,
  `PaperLib.CategoryTheory.Abelian.isIso_of_isArtinianObject_of_isZero_kernel`,
  `PaperLib.CategoryTheory.Abelian.isIso_of_isNoetherianObject_of_epi`,
  `PaperLib.CategoryTheory.Abelian.isIso_of_isNoetherianObject_of_isZero_cokernel`,
  `PaperLib.CategoryTheory.Abelian.isIso_iff_isZero_kernel_of_isArtinianObject`,
  `PaperLib.CategoryTheory.Abelian.isIso_iff_isZero_cokernel_of_isNoetherianObject`,
  `PaperLib.CategoryTheory.Abelian.isIso_iff_isZero_kernel_and_cokernel`,
  `PaperLib.CategoryTheory.Abelian.moduleCat_isIso_iff_isZero_kernel_and_cokernel`: opposite
  chain-condition duality and endomorphism invertibility criteria for Artinian, Noetherian,
  finite-length, and finite-dimensional objects.
- `PaperLib.CategoryTheory.Abelian.ratShearEndomorphism_isIso`,
  `PaperLib.CategoryTheory.Abelian.mulTwoIntEndomorphism_sharpness`: concrete endomorphism
  invertibility and hypothesis sharpness results in `ModuleCat ℚ` and `ModuleCat ℤ`.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer, 1971, doi:10.1007/978-1-4612-9839-7.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
- Alexander Grothendieck, *Sur quelques points d'algèbre homologique, I*, Tohoku Mathematical
  Journal, 1957, doi:10.2748/tmj/1178244839.
- Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332, Springer, 2005, doi:10.1007/3-540-27950-4.
-/

public section

universe v u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Preadditive

namespace PaperLib.CategoryTheory.Abelian

/-! ### Canonical Comparison Morphisms for Composable Pairs -/

section ComparisonMorphisms

variable {C : Type u} [Category.{v} C] [Abelian C] {A B D : C}

/-- The canonical monomorphism `kernel u ⟶ kernel (u ≫ v)` factoring `kernel.ι u` through
`kernel.ι (u ≫ v)` for composable morphisms `u : A ⟶ B` and `v : B ⟶ D`. -/
noncomputable def kernelCompι (u : A ⟶ B) (v : B ⟶ D) : kernel u ⟶ kernel (u ≫ v) :=
  kernel.lift (u ≫ v) (kernel.ι u) (by simp)

private lemma kernelCompι_def (u : A ⟶ B) (v : B ⟶ D) :
    kernelCompι u v = kernel.lift (u ≫ v) (kernel.ι u) (by simp) :=
  rfl

/-- Composing `kernelCompι u v` with `kernel.ι (u ≫ v)` recovers `kernel.ι u`. -/
@[reassoc (attr := simp), grind =]
theorem kernelCompι_ι (u : A ⟶ B) (v : B ⟶ D) :
    kernelCompι u v ≫ kernel.ι (u ≫ v) = kernel.ι u :=
  kernel.lift_ι _ _ _

/-- `kernelCompι u v : kernel u ⟶ kernel (u ≫ v)` is a monomorphism. -/
instance instMonoKernelCompι (u : A ⟶ B) (v : B ⟶ D) : Mono (kernelCompι u v) :=
  mono_of_mono_fac (kernelCompι_ι u v)

/-- The canonical morphism `kernel (u ≫ v) ⟶ kernel v` induced by `kernel.ι (u ≫ v) ≫ u`. -/
@[expose]
noncomputable def kernelCompMap (u : A ⟶ B) (v : B ⟶ D) : kernel (u ≫ v) ⟶ kernel v :=
  kernel.lift v (kernel.ι (u ≫ v) ≫ u) (by simp)

/-- Definitional formula for `kernelCompMap`. -/
theorem kernelCompMap_def (u : A ⟶ B) (v : B ⟶ D) :
    kernelCompMap u v = kernel.lift v (kernel.ι (u ≫ v) ≫ u) (by simp) :=
  rfl

/-- Composing `kernelCompMap u v` with `kernel.ι v` recovers `kernel.ι (u ≫ v) ≫ u`. -/
@[reassoc (attr := simp), grind =]
theorem kernelCompMap_ι (u : A ⟶ B) (v : B ⟶ D) :
    kernelCompMap u v ≫ kernel.ι v = kernel.ι (u ≫ v) ≫ u :=
  kernel.lift_ι _ _ _

/-- The canonical connecting morphism `kernel v ⟶ cokernel u` given by `kernel.ι v ≫ cokernel.π u`
for composable morphisms `u : A ⟶ B` and `v : B ⟶ D`. -/
@[expose]
noncomputable def kernelToCokernel (u : A ⟶ B) (v : B ⟶ D) : kernel v ⟶ cokernel u :=
  kernel.ι v ≫ cokernel.π u

/-- Definitional formula for `kernelToCokernel`. -/
theorem kernelToCokernel_def (u : A ⟶ B) (v : B ⟶ D) :
    kernelToCokernel u v = kernel.ι v ≫ cokernel.π u :=
  rfl

/-- The canonical morphism `cokernel u ⟶ cokernel (u ≫ v)` induced by `v ≫ cokernel.π (u ≫ v)`. -/
@[expose]
noncomputable def cokernelCompMap (u : A ⟶ B) (v : B ⟶ D) : cokernel u ⟶ cokernel (u ≫ v) :=
  cokernel.desc u (v ≫ cokernel.π (u ≫ v)) (by simp [← Category.assoc])

/-- Definitional formula for `cokernelCompMap`. -/
theorem cokernelCompMap_def (u : A ⟶ B) (v : B ⟶ D) :
    cokernelCompMap u v = cokernel.desc u (v ≫ cokernel.π (u ≫ v)) (by simp [← Category.assoc]) :=
  rfl

/-- Precomposing `cokernelCompMap u v` with `cokernel.π u` yields `v ≫ cokernel.π (u ≫ v)`. -/
@[reassoc (attr := simp), grind =]
theorem π_cokernelCompMap (u : A ⟶ B) (v : B ⟶ D) :
    cokernel.π u ≫ cokernelCompMap u v = v ≫ cokernel.π (u ≫ v) :=
  cokernel.π_desc _ _ _

/-- The canonical epimorphism `cokernel (u ≫ v) ⟶ cokernel v` factoring `cokernel.π v` through
`cokernel.π (u ≫ v)`. -/
noncomputable def cokernelCompπ (u : A ⟶ B) (v : B ⟶ D) : cokernel (u ≫ v) ⟶ cokernel v :=
  cokernel.desc (u ≫ v) (cokernel.π v) (by simp)

private lemma cokernelCompπ_def (u : A ⟶ B) (v : B ⟶ D) :
    cokernelCompπ u v = cokernel.desc (u ≫ v) (cokernel.π v) (by simp) :=
  rfl

/-- Precomposing `cokernelCompπ u v` with `cokernel.π (u ≫ v)` recovers `cokernel.π v`. -/
@[reassoc (attr := simp), grind =]
theorem π_cokernelCompπ (u : A ⟶ B) (v : B ⟶ D) :
    cokernel.π (u ≫ v) ≫ cokernelCompπ u v = cokernel.π v :=
  cokernel.π_desc _ _ _

/-- `cokernelCompπ u v : cokernel (u ≫ v) ⟶ cokernel v` is an epimorphism. -/
instance instEpiCokernelCompπ (u : A ⟶ B) (v : B ⟶ D) : Epi (cokernelCompπ u v) :=
  epi_of_epi_fac (π_cokernelCompπ u v)

/-- The canonical monomorphism `Limits.image (u ≫ v) ⟶ Limits.image v` factoring
`Limits.image.ι (u ≫ v)` through `Limits.image.ι v`. -/
noncomputable def imageCompι (u : A ⟶ B) (v : B ⟶ D) :
    Limits.image (u ≫ v) ⟶ Limits.image v :=
  Limits.image.lift
    { I := Limits.image v
      m := Limits.image.ι v
      e := u ≫ Limits.factorThruImage v
      fac := by simp }

private lemma imageCompι_def (u : A ⟶ B) (v : B ⟶ D) :
    imageCompι u v =
      Limits.image.lift
        { I := Limits.image v
          m := Limits.image.ι v
          e := u ≫ Limits.factorThruImage v
          fac := by simp } :=
  rfl

/-- Composing `imageCompι u v` with `Limits.image.ι v` recovers `Limits.image.ι (u ≫ v)`. -/
@[reassoc (attr := simp), grind =]
theorem imageCompι_ι (u : A ⟶ B) (v : B ⟶ D) :
    imageCompι u v ≫ Limits.image.ι v = Limits.image.ι (u ≫ v) :=
  Limits.image.lift_fac _

/-- `Limits.factorThruImage (u ≫ v)` composed with `imageCompι u v` equals
`u ≫ Limits.factorThruImage v`. -/
@[reassoc (attr := simp), grind =]
theorem factorThruImage_imageCompι (u : A ⟶ B) (v : B ⟶ D) :
    Limits.factorThruImage (u ≫ v) ≫ imageCompι u v = u ≫ Limits.factorThruImage v := by
  rw [← cancel_mono (Limits.image.ι v), Category.assoc, imageCompι_ι, Limits.image.fac,
    Category.assoc, Limits.image.fac]

/-- `imageCompι u v : Limits.image (u ≫ v) ⟶ Limits.image v` is a monomorphism. -/
instance instMonoImageCompι (u : A ⟶ B) (v : B ⟶ D) : Mono (imageCompι u v) :=
  mono_of_mono_fac (imageCompι_ι u v)

end ComparisonMorphisms

/-! ### Six-Term Kernel–Cokernel Exact Sequence -/

section SixTermExactSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {A B D : C}

/-- `kernelCompι u v` composed with `kernelCompMap u v` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem kernelCompι_kernelCompMap (u : A ⟶ B) (v : B ⟶ D) :
    kernelCompι u v ≫ kernelCompMap u v = 0 := by
  rw [← cancel_mono (kernel.ι v), Category.assoc, kernelCompMap_ι, kernelCompι_ι_assoc,
    kernel.condition, zero_comp]

/-- `kernelCompMap u v` composed with `kernelToCokernel u v` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem kernelCompMap_kernelToCokernel (u : A ⟶ B) (v : B ⟶ D) :
    kernelCompMap u v ≫ kernelToCokernel u v = 0 := by
  rw [kernelToCokernel_def, kernelCompMap_ι_assoc, cokernel.condition, comp_zero]

/-- `kernelToCokernel u v` composed with `cokernelCompMap u v` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem kernelToCokernel_cokernelCompMap (u : A ⟶ B) (v : B ⟶ D) :
    kernelToCokernel u v ≫ cokernelCompMap u v = 0 := by
  rw [kernelToCokernel_def, Category.assoc, π_cokernelCompMap, kernel.condition_assoc, zero_comp]

/-- `cokernelCompMap u v` composed with `cokernelCompπ u v` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem cokernelCompMap_cokernelCompπ (u : A ⟶ B) (v : B ⟶ D) :
    cokernelCompMap u v ≫ cokernelCompπ u v = 0 := by
  rw [← cancel_epi (cokernel.π u), π_cokernelCompMap_assoc, π_cokernelCompπ, cokernel.condition,
    comp_zero]

/-- Exactness of the six-term composition sequence at `kernel (u ≫ v)`:
`kernel u ⟶ kernel (u ≫ v) ⟶ kernel v` is exact. -/
theorem exact_kernelCompι_kernelCompMap (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (kernelCompι u v) (kernelCompMap u v)
      (kernelCompι_kernelCompMap u v)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((kernelCokernelCompSequence_exact u v).exact 0)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · rw [← cancel_mono (kernel.ι (u ≫ v))]
    simp [ComposableArrows.Precomp.map]
  · rw [← cancel_mono (kernel.ι v)]
    simp [ComposableArrows.Precomp.map]

/-- Exactness of the six-term composition sequence at `kernel v`:
`kernel (u ≫ v) ⟶ kernel v ⟶ cokernel u` is exact. -/
theorem exact_kernelCompMap_kernelToCokernel (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (kernelCompMap u v) (kernelToCokernel u v)
      (kernelCompMap_kernelToCokernel u v)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((kernelCokernelCompSequence_exact u v).exact 1)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    { hom := -𝟙 (cokernel u), inv := -𝟙 (cokernel u) } ?_ ?_
  · rw [← cancel_mono (kernel.ι v)]
    simp [ComposableArrows.Precomp.map]
  · simp [ComposableArrows.Precomp.map, kernelCokernelCompSequence.δ_fac, kernelToCokernel_def]

/-- Exactness of the six-term composition sequence at `cokernel u`:
`kernel v ⟶ cokernel u ⟶ cokernel (u ≫ v)` is exact. -/
theorem exact_kernelToCokernel_cokernelCompMap (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (kernelToCokernel u v) (cokernelCompMap u v)
      (kernelToCokernel_cokernelCompMap u v)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((kernelCokernelCompSequence_exact u v).exact 2)
  refine ShortComplex.isoMk { hom := -𝟙 (kernel v), inv := -𝟙 (kernel v) }
    (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp [ComposableArrows.Precomp.map, kernelCokernelCompSequence.δ_fac, kernelToCokernel_def]
  · rw [← cancel_epi (cokernel.π u)]
    simp [ComposableArrows.Precomp.map]

/-- Exactness of the six-term composition sequence at `cokernel (u ≫ v)`:
`cokernel u ⟶ cokernel (u ≫ v) ⟶ cokernel v` is exact. -/
theorem exact_cokernelCompMap_cokernelCompπ (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (cokernelCompMap u v) (cokernelCompπ u v)
      (cokernelCompMap_cokernelCompπ u v)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((kernelCokernelCompSequence_exact u v).exact 3)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · rw [← cancel_epi (cokernel.π u)]
    simp [ComposableArrows.Precomp.map]
  · rw [← cancel_epi (cokernel.π (u ≫ v))]
    simp [ComposableArrows.Precomp.map]

end SixTermExactSequence

/-! ### Third Isomorphism Identification and Four-Term Subquotient Sequence -/

section SubquotientSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {A B D : C}

/-- The canonical epimorphism `Limits.image v ⟶ kernel (cokernelCompπ u v)` induced by
`Limits.image.ι v ≫ cokernel.π (u ≫ v)`. -/
noncomputable def imageToKernelCokernelCompπ (u : A ⟶ B) (v : B ⟶ D) :
    Limits.image v ⟶ kernel (cokernelCompπ u v) :=
  kernel.lift (cokernelCompπ u v) (Limits.image.ι v ≫ cokernel.π (u ≫ v))
    (by rw [Category.assoc, π_cokernelCompπ, Limits.image_ι_comp_eq_zero (cokernel.condition v)])

private lemma imageToKernelCokernelCompπ_def (u : A ⟶ B) (v : B ⟶ D) :
    imageToKernelCokernelCompπ u v =
      kernel.lift (cokernelCompπ u v) (Limits.image.ι v ≫ cokernel.π (u ≫ v))
        (by rw [Category.assoc, π_cokernelCompπ,
          Limits.image_ι_comp_eq_zero (cokernel.condition v)]) :=
  rfl

/-- Composing `imageToKernelCokernelCompπ u v` with `kernel.ι (cokernelCompπ u v)` yields
`Limits.image.ι v ≫ cokernel.π (u ≫ v)`. -/
@[reassoc (attr := simp), grind =]
theorem imageToKernelCokernelCompπ_ι (u : A ⟶ B) (v : B ⟶ D) :
    imageToKernelCokernelCompπ u v ≫ kernel.ι (cokernelCompπ u v) =
      Limits.image.ι v ≫ cokernel.π (u ≫ v) :=
  kernel.lift_ι _ _ _

/-- `imageCompι u v` composed with `imageToKernelCokernelCompπ u v` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem imageCompι_imageToKernelCokernelCompπ (u : A ⟶ B) (v : B ⟶ D) :
    imageCompι u v ≫ imageToKernelCokernelCompπ u v = 0 := by
  rw [← cancel_mono (kernel.ι (cokernelCompπ u v)), Category.assoc, imageToKernelCokernelCompπ_ι,
    imageCompι_ι_assoc, Limits.image_ι_comp_eq_zero (cokernel.condition (u ≫ v)), zero_comp]

/-- `imageToKernelCokernelCompπ u v` is an epimorphism. -/
instance instEpiImageToKernelCokernelCompπ (u : A ⟶ B) (v : B ⟶ D) :
    Epi (imageToKernelCokernelCompπ u v) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro T q
  obtain ⟨T', π, hπ, d, hd⟩ :=
    surjective_up_to_refinements_of_epi (cokernel.π (u ≫ v)) (q ≫ kernel.ι (cokernelCompπ u v))
  have hd_zero : d ≫ cokernel.π v = 0 := by
    rw [← π_cokernelCompπ u v, ← Category.assoc, ← hd, Category.assoc, Category.assoc,
      kernel.condition, comp_zero, comp_zero]
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (ShortComplex.exact_cokernel v).isLimitImage' d hd_zero
  refine ⟨T', π, hπ, l, ?_⟩
  rw [← cancel_mono (kernel.ι (cokernelCompπ u v)), Category.assoc, Category.assoc,
    imageToKernelCokernelCompπ_ι, ← Category.assoc l,
    show l ≫ Limits.image.ι v = d from hl, hd]

/-- Short exactness of `0 ⟶ Limits.image (u ≫ v) ⟶ Limits.image v ⟶ kernel (cokernelCompπ u v) ⟶ 0`,
exhibiting `kernel (cokernelCompπ u v)` as the cokernel of `imageCompι u v`. -/
theorem shortExact_imageCompι_imageToKernelCokernelCompπ (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (imageCompι u v) (imageToKernelCokernelCompπ u v)
      (imageCompι_imageToKernelCokernelCompπ u v)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  have hx_zero : (x ≫ Limits.image.ι v) ≫ cokernel.π (u ≫ v) = 0 := by
    rw [Category.assoc, ← imageToKernelCokernelCompπ_ι, ← Category.assoc, hx, zero_comp]
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (ShortComplex.exact_cokernel (u ≫ v)).isLimitImage'
    (x ≫ Limits.image.ι v) hx_zero
  refine ⟨T, 𝟙 T, inferInstance, l, ?_⟩
  rw [Category.id_comp, ← cancel_mono (Limits.image.ι v), Category.assoc, imageCompι_ι]
  exact (show l ≫ Limits.image.ι (u ≫ v) = x ≫ Limits.image.ι v from hl).symm

/-- Third-isomorphism identification `cokernel (imageCompι u v) ≅ kernel (cokernelCompπ u v)`,
canonically identifying `im v / im (u ≫ v)` with `ker (coker (u ≫ v) ⟶ coker v)`. -/
noncomputable def cokernelImageCompιIsoKernelCokernelCompπ (u : A ⟶ B) (v : B ⟶ D) :
    cokernel (imageCompι u v) ≅ kernel (cokernelCompπ u v) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (imageCompι u v))
    (shortExact_imageCompι_imageToKernelCokernelCompπ u v).gIsCokernel

private lemma cokernelImageCompιIsoKernelCokernelCompπ_def (u : A ⟶ B) (v : B ⟶ D) :
    cokernelImageCompιIsoKernelCokernelCompπ u v =
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (imageCompι u v))
        (shortExact_imageCompι_imageToKernelCokernelCompπ u v).gIsCokernel :=
  rfl

/-- Precomposing `(cokernelImageCompιIsoKernelCokernelCompπ u v).hom` with
`cokernel.π (imageCompι u v)` gives `imageToKernelCokernelCompπ u v`. -/
@[reassoc (attr := simp), grind =]
theorem π_cokernelImageCompιIsoKernelCokernelCompπ_hom (u : A ⟶ B) (v : B ⟶ D) :
    cokernel.π (imageCompι u v) ≫ (cokernelImageCompιIsoKernelCokernelCompπ u v).hom =
      imageToKernelCokernelCompπ u v :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (imageCompι u v))
    (shortExact_imageCompι_imageToKernelCokernelCompπ u v).gIsCokernel WalkingParallelPair.one

/-- Composing `imageToKernelCokernelCompπ u v` with
`(cokernelImageCompιIsoKernelCokernelCompπ u v).inv` recovers `cokernel.π (imageCompι u v)`. -/
@[reassoc (attr := simp), grind =]
theorem imageToKernelCokernelCompπ_iso_inv (u : A ⟶ B) (v : B ⟶ D) :
    imageToKernelCokernelCompπ u v ≫ (cokernelImageCompιIsoKernelCokernelCompπ u v).inv =
      cokernel.π (imageCompι u v) :=
  IsColimit.comp_coconePointUniqueUpToIso_inv (cokernelIsCokernel (imageCompι u v))
    (shortExact_imageCompι_imageToKernelCokernelCompπ u v).gIsCokernel WalkingParallelPair.one

/-- Explicit characterization of `(cokernelImageCompιIsoKernelCokernelCompπ u v).hom` followed by
`kernel.ι (cokernelCompπ u v)` on `cokernel.π (imageCompι u v)`. -/
@[reassoc]
theorem π_cokernelImageCompιIsoKernelCokernelCompπ_hom_ι (u : A ⟶ B) (v : B ⟶ D) :
    cokernel.π (imageCompι u v) ≫ (cokernelImageCompιIsoKernelCokernelCompπ u v).hom ≫
        kernel.ι (cokernelCompπ u v) =
      Limits.image.ι v ≫ cokernel.π (u ≫ v) := by
  simp

/-- The canonical monomorphism `cokernel (kernelCompι u v) ⟶ kernel v` descending
`kernelCompMap u v` from `kernel (u ≫ v)` to `ker (u ≫ v) / ker u`. -/
@[expose]
noncomputable def quotientKernelToKernel (u : A ⟶ B) (v : B ⟶ D) :
    cokernel (kernelCompι u v) ⟶ kernel v :=
  cokernel.desc (kernelCompι u v) (kernelCompMap u v) (kernelCompι_kernelCompMap u v)

/-- Definitional formula for `quotientKernelToKernel`. -/
theorem quotientKernelToKernel_def (u : A ⟶ B) (v : B ⟶ D) :
    quotientKernelToKernel u v =
      cokernel.desc (kernelCompι u v) (kernelCompMap u v) (kernelCompι_kernelCompMap u v) :=
  rfl

/-- Precomposing `quotientKernelToKernel u v` with `cokernel.π (kernelCompι u v)` recovers
`kernelCompMap u v`. -/
@[reassoc (attr := simp), grind =]
theorem π_quotientKernelToKernel (u : A ⟶ B) (v : B ⟶ D) :
    cokernel.π (kernelCompι u v) ≫ quotientKernelToKernel u v = kernelCompMap u v :=
  cokernel.π_desc _ _ _

/-- `quotientKernelToKernel u v : cokernel (kernelCompι u v) ⟶ kernel v` is a monomorphism. -/
instance instMonoQuotientKernelToKernel (u : A ⟶ B) (v : B ⟶ D) :
    Mono (quotientKernelToKernel u v) :=
  (exact_kernelCompι_kernelCompMap u v).mono_cokernelDesc

/-- The canonical epimorphism `cokernel u ⟶ cokernel (imageCompι u v)` lifting `cokernelCompMap u v`
into `kernel (cokernelCompπ u v)` and transporting across
`(cokernelImageCompιIsoKernelCokernelCompπ u v).inv`. -/
@[expose]
noncomputable def cokernelToQuotientImage (u : A ⟶ B) (v : B ⟶ D) :
    cokernel u ⟶ cokernel (imageCompι u v) :=
  kernel.lift (cokernelCompπ u v) (cokernelCompMap u v) (cokernelCompMap_cokernelCompπ u v) ≫
    (cokernelImageCompιIsoKernelCokernelCompπ u v).inv

/-- Definitional formula for `cokernelToQuotientImage`. -/
theorem cokernelToQuotientImage_def (u : A ⟶ B) (v : B ⟶ D) :
    cokernelToQuotientImage u v =
      kernel.lift (cokernelCompπ u v) (cokernelCompMap u v) (cokernelCompMap_cokernelCompπ u v) ≫
        (cokernelImageCompιIsoKernelCokernelCompπ u v).inv :=
  rfl

/-- Composing `cokernelToQuotientImage u v` with
`(cokernelImageCompιIsoKernelCokernelCompπ u v).hom` and `kernel.ι (cokernelCompπ u v)` recovers
`cokernelCompMap u v`. -/
@[reassoc]
theorem cokernelToQuotientImage_hom_ι (u : A ⟶ B) (v : B ⟶ D) :
    cokernelToQuotientImage u v ≫ (cokernelImageCompιIsoKernelCokernelCompπ u v).hom ≫
        kernel.ι (cokernelCompπ u v) =
      cokernelCompMap u v := by
  rw [cokernelToQuotientImage_def, Category.assoc, Iso.inv_hom_id_assoc, kernel.lift_ι]

/-- Precomposing `cokernelToQuotientImage u v` with `cokernel.π u` yields
`Limits.factorThruImage v ≫ cokernel.π (imageCompι u v)`. -/
@[reassoc (attr := simp), grind =]
theorem π_cokernelToQuotientImage (u : A ⟶ B) (v : B ⟶ D) :
    cokernel.π u ≫ cokernelToQuotientImage u v =
      Limits.factorThruImage v ≫ cokernel.π (imageCompι u v) := by
  have : Mono ((cokernelImageCompιIsoKernelCokernelCompπ u v).hom ≫
      kernel.ι (cokernelCompπ u v)) := mono_comp _ _
  rw [← cancel_mono ((cokernelImageCompιIsoKernelCokernelCompπ u v).hom ≫
      kernel.ι (cokernelCompπ u v))]
  simp only [Category.assoc, cokernelToQuotientImage_hom_ι, π_cokernelCompMap,
    π_cokernelImageCompιIsoKernelCokernelCompπ_hom_assoc, imageToKernelCokernelCompπ_ι,
    Limits.image.fac_assoc]

/-- `cokernelToQuotientImage u v : cokernel u ⟶ cokernel (imageCompι u v)` is an epimorphism. -/
instance instEpiCokernelToQuotientImage (u : A ⟶ B) (v : B ⟶ D) :
    Epi (cokernelToQuotientImage u v) := by
  have : Epi (kernel.lift (cokernelCompπ u v) (cokernelCompMap u v)
      (cokernelCompMap_cokernelCompπ u v)) :=
    (exact_cokernelCompMap_cokernelCompπ u v).epi_kernelLift
  rw [cokernelToQuotientImage_def]
  exact epi_comp _ _

/-- `quotientKernelToKernel u v` composed with `kernelToCokernel u v` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem quotientKernelToKernel_kernelToCokernel (u : A ⟶ B) (v : B ⟶ D) :
    quotientKernelToKernel u v ≫ kernelToCokernel u v = 0 := by
  rw [← cancel_epi (cokernel.π (kernelCompι u v)), π_quotientKernelToKernel_assoc,
    kernelCompMap_kernelToCokernel, comp_zero]

/-- `kernelToCokernel u v` composed with `cokernelToQuotientImage u v` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem kernelToCokernel_cokernelToQuotientImage (u : A ⟶ B) (v : B ⟶ D) :
    kernelToCokernel u v ≫ cokernelToQuotientImage u v = 0 := by
  have : Mono ((cokernelImageCompιIsoKernelCokernelCompπ u v).hom ≫
      kernel.ι (cokernelCompπ u v)) := mono_comp _ _
  rw [← cancel_mono ((cokernelImageCompιIsoKernelCokernelCompπ u v).hom ≫
      kernel.ι (cokernelCompπ u v)),
    Category.assoc, cokernelToQuotientImage_hom_ι, kernelToCokernel_cokernelCompMap, zero_comp]

/-- Exactness of the four-term subquotient sequence at `kernel v`:
`cokernel (kernelCompι u v) ⟶ kernel v ⟶ cokernel u` is exact. -/
theorem exact_quotientKernelToKernel_kernelToCokernel (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (quotientKernelToKernel u v) (kernelToCokernel u v)
      (quotientKernelToKernel_kernelToCokernel u v)).Exact := by
  let φ : ShortComplex.mk (kernelCompMap u v) (kernelToCokernel u v)
      (kernelCompMap_kernelToCokernel u v) ⟶
    ShortComplex.mk (quotientKernelToKernel u v) (kernelToCokernel u v)
      (quotientKernelToKernel_kernelToCokernel u v) :=
    { τ₁ := cokernel.π (kernelCompι u v)
      τ₂ := 𝟙 (kernel v)
      τ₃ := 𝟙 (cokernel u) }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (exact_kernelCompMap_kernelToCokernel u v)

/-- Exactness of the four-term subquotient sequence at `cokernel u`:
`kernel v ⟶ cokernel u ⟶ cokernel (imageCompι u v)` is exact. -/
theorem exact_kernelToCokernel_cokernelToQuotientImage (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (kernelToCokernel u v) (cokernelToQuotientImage u v)
      (kernelToCokernel_cokernelToQuotientImage u v)).Exact := by
  let φ : ShortComplex.mk (kernelToCokernel u v) (cokernelToQuotientImage u v)
      (kernelToCokernel_cokernelToQuotientImage u v) ⟶
    ShortComplex.mk (kernelToCokernel u v) (cokernelCompMap u v)
      (kernelToCokernel_cokernelCompMap u v) :=
    { τ₁ := 𝟙 (kernel v)
      τ₂ := 𝟙 (cokernel u)
      τ₃ := (cokernelImageCompιIsoKernelCokernelCompπ u v).hom ≫ kernel.ι (cokernelCompπ u v)
      comm₂₃ := by simpa using (cokernelToQuotientImage_hom_ι u v).symm }
  have : Mono φ.τ₃ := mono_comp _ _
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (exact_kernelToCokernel_cokernelCompMap u v)

end SubquotientSequence

/-! ### Transported Four-Term Subquotient Sequence and Short-Exact Image Factorization -/

section TransportedSubquotient

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category, if `α : X₁ ⟶ X₂` is a monomorphism and `(α, ω)` is exact at `X₂`, then
`0 ⟶ X₁ ⟶ X₂ ⟶ Limits.image ω ⟶ 0` is short exact. -/
theorem shortExact_factorThruImage_of_exact {X₁ X₂ X₃ : C} {α : X₁ ⟶ X₂} [Mono α] {ω : X₂ ⟶ X₃}
    (hαω : α ≫ ω = 0) (hex : (ShortComplex.mk α ω hαω).Exact) :
    (ShortComplex.mk α (Limits.factorThruImage ω)
      (Limits.comp_factorThruImage_eq_zero hαω)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  let φ : ShortComplex.mk α (Limits.factorThruImage ω)
      (Limits.comp_factorThruImage_eq_zero hαω) ⟶ ShortComplex.mk α ω hαω :=
    { τ₁ := 𝟙 X₁
      τ₂ := 𝟙 X₂
      τ₃ := Limits.image.ι ω }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hex

/-- In an abelian category, if `β : X₃ ⟶ X₄` is an epimorphism and `(ω, β)` is exact at `X₃`, then
`0 ⟶ Limits.image ω ⟶ X₃ ⟶ X₄ ⟶ 0` is short exact. -/
theorem shortExact_image_ι_of_exact {X₂ X₃ X₄ : C} {ω : X₂ ⟶ X₃} {β : X₃ ⟶ X₄} [Epi β]
    (hωβ : ω ≫ β = 0) (hex : (ShortComplex.mk ω β hωβ).Exact) :
    (ShortComplex.mk (Limits.image.ι ω) β (Limits.image_ι_comp_eq_zero hωβ)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  let φ : ShortComplex.mk ω β hωβ ⟶
      ShortComplex.mk (Limits.image.ι ω) β (Limits.image_ι_comp_eq_zero hωβ) :=
    { τ₁ := Limits.factorThruImage ω
      τ₂ := 𝟙 X₃
      τ₃ := 𝟙 X₄ }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hex

section IsoTransport

variable {A B D K' Q' : C}

/-- Transported subquotient monomorphism `cokernel (kernelCompι u v) ⟶ K'` obtained by composing
`quotientKernelToKernel u v` with `eK.inv` for an isomorphism `eK : K' ≅ kernel v`. -/
@[expose]
noncomputable def quotientKernelToIso (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v) :
    cokernel (kernelCompι u v) ⟶ K' :=
  quotientKernelToKernel u v ≫ eK.inv

/-- Definitional formula for `quotientKernelToIso`. -/
theorem quotientKernelToIso_def (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v) :
    quotientKernelToIso u v eK = quotientKernelToKernel u v ≫ eK.inv :=
  rfl

/-- Composing `quotientKernelToIso u v eK` with `eK.hom` recovers `quotientKernelToKernel u v`. -/
@[reassoc (attr := simp), grind =]
theorem quotientKernelToIso_hom (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v) :
    quotientKernelToIso u v eK ≫ eK.hom = quotientKernelToKernel u v := by
  simp [quotientKernelToIso_def]

/-- Precomposing `quotientKernelToIso u v eK` with `cokernel.π (kernelCompι u v)` yields
`kernelCompMap u v ≫ eK.inv`. -/
@[reassoc (attr := simp), grind =]
theorem π_quotientKernelToIso (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v) :
    cokernel.π (kernelCompι u v) ≫ quotientKernelToIso u v eK = kernelCompMap u v ≫ eK.inv := by
  simp [quotientKernelToIso_def]

/-- `quotientKernelToIso u v eK` is a monomorphism. -/
instance instMonoQuotientKernelToIso (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v) :
    Mono (quotientKernelToIso u v eK) := by
  rw [quotientKernelToIso_def]
  exact mono_comp _ _

/-- Transported subquotient epimorphism `Q' ⟶ cokernel (imageCompι u v)` obtained by precomposing
`cokernelToQuotientImage u v` with `eQ.inv` for an isomorphism `eQ : cokernel u ≅ Q'`. -/
@[expose]
noncomputable def isoToQuotientImage (u : A ⟶ B) (v : B ⟶ D) (eQ : cokernel u ≅ Q') :
    Q' ⟶ cokernel (imageCompι u v) :=
  eQ.inv ≫ cokernelToQuotientImage u v

/-- Definitional formula for `isoToQuotientImage`. -/
theorem isoToQuotientImage_def (u : A ⟶ B) (v : B ⟶ D) (eQ : cokernel u ≅ Q') :
    isoToQuotientImage u v eQ = eQ.inv ≫ cokernelToQuotientImage u v :=
  rfl

/-- Precomposing `isoToQuotientImage u v eQ` with `eQ.hom` recovers
`cokernelToQuotientImage u v`. -/
@[reassoc (attr := simp), grind =]
theorem hom_isoToQuotientImage (u : A ⟶ B) (v : B ⟶ D) (eQ : cokernel u ≅ Q') :
    eQ.hom ≫ isoToQuotientImage u v eQ = cokernelToQuotientImage u v := by
  simp [isoToQuotientImage_def]

/-- `isoToQuotientImage u v eQ` is an epimorphism. -/
instance instEpiIsoToQuotientImage (u : A ⟶ B) (v : B ⟶ D) (eQ : cokernel u ≅ Q') :
    Epi (isoToQuotientImage u v eQ) := by
  rw [isoToQuotientImage_def]
  exact epi_comp _ _

/-- Given `ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom`, the composite
`quotientKernelToIso u v eK ≫ ω` vanishes. -/
@[reassoc]
theorem quotientKernelToIso_comp_eq_zero (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v)
    (eQ : cokernel u ≅ Q') {ω : K' ⟶ Q'} (hω : ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom) :
    quotientKernelToIso u v eK ≫ ω = 0 := by
  rw [hω, quotientKernelToIso_hom_assoc, quotientKernelToKernel_kernelToCokernel_assoc, zero_comp]

/-- Given `ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom`, the composite
`ω ≫ isoToQuotientImage u v eQ` vanishes. -/
@[reassoc]
theorem comp_isoToQuotientImage_eq_zero (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v)
    (eQ : cokernel u ≅ Q') {ω : K' ⟶ Q'} (hω : ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom) :
    ω ≫ isoToQuotientImage u v eQ = 0 := by
  rw [hω, Category.assoc, Category.assoc, hom_isoToQuotientImage,
    kernelToCokernel_cokernelToQuotientImage, comp_zero]

/-- Transported exactness at `K'` in the four-term subquotient sequence: for
`eK : K' ≅ kernel v`, `eQ : cokernel u ≅ Q'`, and `ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom`,
`cokernel (kernelCompι u v) ⟶ K' ⟶ Q'` is exact. -/
theorem exact_quotientKernelToIso_of_eq (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v)
    (eQ : cokernel u ≅ Q') {ω : K' ⟶ Q'} (hω : ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom) :
    (ShortComplex.mk (quotientKernelToIso u v eK) ω
      (quotientKernelToIso_comp_eq_zero u v eK eQ hω)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (exact_quotientKernelToKernel_kernelToCokernel u v)
  refine ShortComplex.isoMk (Iso.refl _) eK.symm eQ ?_ ?_
  · simp [quotientKernelToIso_def]
  · simp [hω]

/-- Transported exactness at `Q'` in the four-term subquotient sequence: for
`eK : K' ≅ kernel v`, `eQ : cokernel u ≅ Q'`, and `ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom`,
`K' ⟶ Q' ⟶ cokernel (imageCompι u v)` is exact. -/
theorem exact_isoToQuotientImage_of_eq (u : A ⟶ B) (v : B ⟶ D) (eK : K' ≅ kernel v)
    (eQ : cokernel u ≅ Q') {ω : K' ⟶ Q'} (hω : ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom) :
    (ShortComplex.mk ω (isoToQuotientImage u v eQ)
      (comp_isoToQuotientImage_eq_zero u v eK eQ hω)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (exact_kernelToCokernel_cokernelToQuotientImage u v)
  refine ShortComplex.isoMk eK.symm eQ (Iso.refl _) ?_ ?_
  · simp [hω]
  · simp [isoToQuotientImage_def]

/-- Left short exact sequence `0 ⟶ cokernel (kernelCompι u v) ⟶ K' ⟶ Limits.image ω ⟶ 0` factoring
the transported four-term subquotient sequence through `Limits.image ω`. -/
theorem shortExact_quotientKernelToIso_factorThruImage (u : A ⟶ B) (v : B ⟶ D)
    (eK : K' ≅ kernel v) (eQ : cokernel u ≅ Q') {ω : K' ⟶ Q'}
    (hω : ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom) :
    (ShortComplex.mk (quotientKernelToIso u v eK) (Limits.factorThruImage ω)
      (Limits.comp_factorThruImage_eq_zero
        (quotientKernelToIso_comp_eq_zero u v eK eQ hω))).ShortExact :=
  shortExact_factorThruImage_of_exact (quotientKernelToIso_comp_eq_zero u v eK eQ hω)
    (exact_quotientKernelToIso_of_eq u v eK eQ hω)

/-- Right short exact sequence `0 ⟶ Limits.image ω ⟶ Q' ⟶ cokernel (imageCompι u v) ⟶ 0` factoring
the transported four-term subquotient sequence through `Limits.image ω`. -/
theorem shortExact_image_ι_isoToQuotientImage (u : A ⟶ B) (v : B ⟶ D)
    (eK : K' ≅ kernel v) (eQ : cokernel u ≅ Q') {ω : K' ⟶ Q'}
    (hω : ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom) :
    (ShortComplex.mk (Limits.image.ι ω) (isoToQuotientImage u v eQ)
      (Limits.image_ι_comp_eq_zero (comp_isoToQuotientImage_eq_zero u v eK eQ hω))).ShortExact :=
  shortExact_image_ι_of_exact (comp_isoToQuotientImage_eq_zero u v eK eQ hω)
    (exact_isoToQuotientImage_of_eq u v eK eQ hω)

/-- In the transported four-term subquotient exact sequence, `ω : K' ⟶ Q'` is an isomorphism if and
only if both outer subquotients `cokernel (kernelCompι u v)` and `cokernel (imageCompι u v)` are
zero objects. -/
theorem isIso_iff_isZero_quotientKernel_and_quotientImage (u : A ⟶ B) (v : B ⟶ D)
    (eK : K' ≅ kernel v) (eQ : cokernel u ≅ Q') {ω : K' ⟶ Q'}
    (hω : ω = eK.hom ≫ kernelToCokernel u v ≫ eQ.hom) :
    IsIso ω ↔ IsZero (cokernel (kernelCompι u v)) ∧ IsZero (cokernel (imageCompι u v)) := by
  have hL := (shortExact_quotientKernelToIso_factorThruImage u v eK eQ hω).isIso_g_iff
  have hR := (shortExact_image_ι_isoToQuotientImage u v eK eQ hω).isIso_f_iff
  dsimp only at hL hR
  rw [← hL, ← hR]
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · have : Mono (Limits.factorThruImage ω) := by
      have : Mono (Limits.factorThruImage ω ≫ Limits.image.ι ω) := by
        rw [Limits.image.fac]; infer_instance
      exact mono_of_mono _ (Limits.image.ι ω)
    have : Epi (Limits.image.ι ω) := by
      have : Epi (Limits.factorThruImage ω ≫ Limits.image.ι ω) := by
        rw [Limits.image.fac]; infer_instance
      exact epi_of_epi (Limits.factorThruImage ω) _
    exact ⟨isIso_of_mono_of_epi _, isIso_of_mono_of_epi _⟩
  · rw [← Limits.image.fac ω]
    exact IsIso.comp_isIso

end IsoTransport

end TransportedSubquotient

/-! ### Endomorphisms of Artinian, Noetherian, and Finite-Length Objects -/

section EndPow

variable {C : Type u} [Category.{v} C]

private def endPow {M : C} (f : M ⟶ M) : ℕ → (M ⟶ M)
  | 0 => 𝟙 M
  | n + 1 => f ≫ endPow f n

private lemma mono_endPow {M : C} (f : M ⟶ M) [Mono f] : ∀ n : ℕ, Mono (endPow f n)
  | 0 => inferInstanceAs (Mono (𝟙 M))
  | n + 1 =>
    have := mono_endPow f n
    mono_comp f (endPow f n)

end EndPow

section EndomorphismCriteria

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category, an object `M` is Noetherian if and only if `Opposite.op M` is Artinian
in `Cᵒᵖ`. -/
theorem isNoetherianObject_iff_isArtinianObject_op (M : C) :
    IsNoetherianObject M ↔ IsArtinianObject (Opposite.op M) := by
  simp only [IsNoetherianObject, IsArtinianObject, ObjectProperty.is_iff, isNoetherianObject,
    isArtinianObject]
  let e := subobjectIsoSubobjectOp M
  exact ⟨fun _ ↦ (wellFoundedGT_dual_iff _).mp e.symm.strictMono.wellFoundedGT,
    fun h ↦ by
      have : WellFoundedGT (Subobject (Opposite.op M))ᵒᵈ := (wellFoundedGT_dual_iff _).mpr h
      exact e.strictMono.wellFoundedGT⟩

/-- In an abelian category, an object `M` is Artinian if and only if `Opposite.op M` is Noetherian
in `Cᵒᵖ`. -/
theorem isArtinianObject_iff_isNoetherianObject_op (M : C) :
    IsArtinianObject M ↔ IsNoetherianObject (Opposite.op M) := by
  simp only [IsArtinianObject, IsNoetherianObject, ObjectProperty.is_iff, isArtinianObject,
    isNoetherianObject]
  let e := subobjectIsoSubobjectOp M
  exact ⟨fun _ ↦ (wellFoundedGT_dual_iff _).mpr e.symm.strictMono.wellFoundedLT,
    fun h ↦ by
      have : WellFoundedLT (Subobject (Opposite.op M))ᵒᵈ := h
      exact e.strictMono.wellFoundedLT⟩

/-- Every monomorphic endomorphism `f : M ⟶ M` of an Artinian object `M` in an abelian category is
an isomorphism. -/
theorem isIso_of_isArtinianObject_of_mono {M : C} [IsArtinianObject M] (f : M ⟶ M) [Mono f] :
    IsIso f := by
  have hmono : ∀ n : ℕ, Mono (endPow f n) := mono_endPow f
  let chain : ℕ →o (Subobject M)ᵒᵈ :=
    { toFun := fun n ↦ OrderDual.toDual (Subobject.mk (endPow f n))
      monotone' := monotone_nat_of_le_succ fun n ↦
        Subobject.mk_le_mk_of_comm f rfl }
  obtain ⟨n, hn⟩ := antitone_chain_condition_of_isArtinianObject chain
  have heq : Subobject.mk (endPow f n) = Subobject.mk (f ≫ endPow f n) :=
    OrderDual.ofDual_inj.mpr (hn (n + 1) (Nat.le_succ n))
  have hr : (Subobject.ofMkLEMk (endPow f n) (f ≫ endPow f n) heq.le ≫ f) ≫ endPow f n =
      𝟙 M ≫ endPow f n := by
    rw [Category.assoc, Subobject.ofMkLEMk_comp, Category.id_comp]
  have : Epi f := epi_of_epi_fac ((cancel_mono (endPow f n)).mp hr)
  exact isIso_of_mono_of_epi f

/-- Every endomorphism `f : M ⟶ M` with zero kernel on an Artinian object `M` in an abelian
category is an isomorphism. -/
theorem isIso_of_isArtinianObject_of_isZero_kernel {M : C} [IsArtinianObject M] {f : M ⟶ M}
    (h : IsZero (kernel f)) : IsIso f := by
  have : Mono f := mono_of_kernel_ι_eq_zero f (h.eq_of_src _ _)
  exact isIso_of_isArtinianObject_of_mono f

/-- Every epimorphic endomorphism `f : M ⟶ M` of a Noetherian object `M` in an abelian category is
an isomorphism. -/
theorem isIso_of_isNoetherianObject_of_epi {M : C} [IsNoetherianObject M] (f : M ⟶ M) [Epi f] :
    IsIso f := by
  have : IsArtinianObject (Opposite.op M) :=
    (isNoetherianObject_iff_isArtinianObject_op M).mp inferInstance
  have : IsIso f.op := isIso_of_isArtinianObject_of_mono f.op
  exact isIso_of_op f

/-- Every endomorphism `f : M ⟶ M` with zero cokernel on a Noetherian object `M` in an abelian
category is an isomorphism. -/
theorem isIso_of_isNoetherianObject_of_isZero_cokernel {M : C} [IsNoetherianObject M] {f : M ⟶ M}
    (h : IsZero (cokernel f)) : IsIso f := by
  have : Epi f := epi_of_cokernel_π_eq_zero f (h.eq_of_tgt _ _)
  exact isIso_of_isNoetherianObject_of_epi f

/-- An endomorphism `f : M ⟶ M` of an Artinian object `M` in an abelian category is an isomorphism
if and only if `kernel f` is a zero object. -/
theorem isIso_iff_isZero_kernel_of_isArtinianObject {M : C} [IsArtinianObject M] (f : M ⟶ M) :
    IsIso f ↔ IsZero (kernel f) := by
  refine ⟨fun _ ↦ ?_, isIso_of_isArtinianObject_of_isZero_kernel⟩
  have h0 : kernel.ι f = 0 := by rw [← cancel_mono f, kernel.condition, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι f), Category.id_comp, zero_comp, h0]

/-- An endomorphism `f : M ⟶ M` of a Noetherian object `M` in an abelian category is an isomorphism
if and only if `cokernel f` is a zero object. -/
theorem isIso_iff_isZero_cokernel_of_isNoetherianObject {M : C} [IsNoetherianObject M]
    (f : M ⟶ M) : IsIso f ↔ IsZero (cokernel f) := by
  refine ⟨fun _ ↦ ?_, isIso_of_isNoetherianObject_of_isZero_cokernel⟩
  have h0 : cokernel.π f = 0 := by rw [← cancel_epi f, cokernel.condition, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π f), Category.comp_id, comp_zero, h0]

/-- On an object `M` of finite length (`[IsArtinianObject M] [IsNoetherianObject M]`) in an abelian
category, an endomorphism `f : M ⟶ M` is an isomorphism if and only if `kernel f` is zero, and if
and only if `cokernel f` is zero. -/
theorem isIso_iff_isZero_kernel_and_cokernel {M : C} [IsArtinianObject M] [IsNoetherianObject M]
    (f : M ⟶ M) : (IsIso f ↔ IsZero (kernel f)) ∧ (IsIso f ↔ IsZero (cokernel f)) :=
  ⟨isIso_iff_isZero_kernel_of_isArtinianObject f,
    isIso_iff_isZero_cokernel_of_isNoetherianObject f⟩

/-- On an object `M` of finite length (`[IsArtinianObject M] [IsNoetherianObject M]`) in an abelian
category, `kernel f` is zero if and only if `cokernel f` is zero for any endomorphism
`f : M ⟶ M`. -/
theorem isZero_kernel_iff_isZero_cokernel {M : C} [IsArtinianObject M] [IsNoetherianObject M]
    (f : M ⟶ M) : IsZero (kernel f) ↔ IsZero (cokernel f) :=
  (isIso_iff_isZero_kernel_of_isArtinianObject f).symm.trans
    (isIso_iff_isZero_cokernel_of_isNoetherianObject f)

end EndomorphismCriteria

/-! ### Finite-Dimensional Vector Space Specialization and Concrete Witnesses -/

section ModuleCatSpecializationAndWitnesses

private lemma isArtinianObject_moduleCat_of_isArtinian {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] [IsArtinian R M] :
    IsArtinianObject (ModuleCat.of R M) := by
  rw [IsArtinianObject, ObjectProperty.is_iff, isArtinianObject]
  exact (ModuleCat.subobjectModule (ModuleCat.of R M)).strictMono.wellFoundedLT

private lemma isNoetherianObject_moduleCat_of_isNoetherian {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] [IsNoetherian R M] :
    IsNoetherianObject (ModuleCat.of R M) := by
  rw [IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject]
  have : WellFoundedGT (Submodule R M) := isNoetherian_iff.mp inferInstance
  exact (ModuleCat.subobjectModule (ModuleCat.of R M)).strictMono.wellFoundedGT

/-- For a finite-dimensional vector space `V` over a field `K`, an endomorphism
`f : ModuleCat.of K V ⟶ ModuleCat.of K V` in `ModuleCat K` is an isomorphism if and only if
`kernel f` is zero, and if and only if `cokernel f` is zero. -/
theorem moduleCat_isIso_iff_isZero_kernel_and_cokernel {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f : ModuleCat.of K V ⟶ ModuleCat.of K V) :
    (IsIso f ↔ IsZero (kernel f)) ∧ (IsIso f ↔ IsZero (cokernel f)) := by
  have : IsArtinianObject (ModuleCat.of K V) := isArtinianObject_moduleCat_of_isArtinian
  have : IsNoetherianObject (ModuleCat.of K V) := isNoetherianObject_moduleCat_of_isNoetherian
  exact isIso_iff_isZero_kernel_and_cokernel f

/-- First projection endomorphism `((a, b), (c, d)) ↦ ((a, b), (0, 0))` on the four-dimensional
rational vector space `ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ))`. -/
@[expose]
def ratFourProj01 :
    ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ)) ⟶ ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ)) :=
  ModuleCat.ofHom ((LinearMap.inl ℚ (ℚ × ℚ) (ℚ × ℚ)).comp (LinearMap.fst ℚ (ℚ × ℚ) (ℚ × ℚ)))

/-- Definitional formula for `ratFourProj01`. -/
theorem ratFourProj01_def :
    ratFourProj01 =
      ModuleCat.ofHom ((LinearMap.inl ℚ (ℚ × ℚ) (ℚ × ℚ)).comp (LinearMap.fst ℚ (ℚ × ℚ) (ℚ × ℚ))) :=
  rfl

/-- Second projection endomorphism `((a, b), (c, d)) ↦ ((a, 0), (c, 0))` on the four-dimensional
rational vector space `ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ))`. -/
@[expose]
def ratFourProj02 :
    ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ)) ⟶ ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ)) :=
  ModuleCat.ofHom
    (LinearMap.prodMap ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))
      ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)))

/-- Definitional formula for `ratFourProj02`. -/
theorem ratFourProj02_def :
    ratFourProj02 =
      ModuleCat.ofHom
        (LinearMap.prodMap ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))
          ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))) :=
  rfl

/-- Non-vacuity witness in `ModuleCat ℚ`: for `(ratFourProj01, ratFourProj02)` on
`((ℚ × ℚ) × (ℚ × ℚ))`, the composite `ratFourProj01 ≫ ratFourProj02`, the connecting morphism
`kernelToCokernel`, and both outer subquotients `cokernel (kernelCompι _ _)` and
`cokernel (imageCompι _ _)` are simultaneously non-trivial. -/
private theorem ratFourSubquotientWitness_nonvacuous :
    ratFourProj01 ≫ ratFourProj02 ≠ 0 ∧
      kernelToCokernel ratFourProj01 ratFourProj02 ≠ 0 ∧
      ¬ IsZero (cokernel (kernelCompι ratFourProj01 ratFourProj02)) ∧
      ¬ IsZero (cokernel (imageCompι ratFourProj01 ratFourProj02)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcomp
    have hval := ConcreteCategory.congr_hom hcomp (((1 : ℚ), 0), (0, 0))
    simp [ratFourProj01_def, ratFourProj02_def] at hval
  · intro hδ
    let v₃ : (ℚ × ℚ) × (ℚ × ℚ) := ((0, 0), (0, 1))
    let k : ModuleCat.of ℚ ℚ ⟶ kernel ratFourProj02 :=
      kernel.lift ratFourProj02 (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v₃)) (by
        ext1; ext <;> simp [v₃, ratFourProj02_def])
    have hk0 : k ≫ kernel.ι ratFourProj02 ≫ cokernel.π ratFourProj01 = 0 := by
      rw [← kernelToCokernel_def, hδ, comp_zero]
    obtain ⟨T', π, hπ, a, ha⟩ :=
      (ShortComplex.exact_cokernel ratFourProj01).exact_up_to_refinements
        (k ≫ kernel.ι ratFourProj02) hk0
    obtain ⟨t, ht⟩ := ((ModuleCat.epi_iff_surjective π).mp hπ) (1 : ℚ)
    have hfun := congr_arg (fun p : (ℚ × ℚ) × (ℚ × ℚ) ↦ p.2.2) (ConcreteCategory.congr_hom ha t)
    have hk_ι : k ≫ kernel.ι ratFourProj02 =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v₃) := kernel.lift_ι _ _ _
    rw [hk_ι] at hfun
    simp [v₃, ht, ratFourProj01_def] at hfun
  · intro hzero
    have hepi : Epi (kernelCompι ratFourProj01 ratFourProj02) :=
      epi_of_cokernel_π_eq_zero _ (hzero.eq_of_tgt _ _)
    let v₁ : (ℚ × ℚ) × (ℚ × ℚ) := ((0, 1), (0, 0))
    let k₁ : ModuleCat.of ℚ ℚ ⟶ kernel (ratFourProj01 ≫ ratFourProj02) :=
      kernel.lift (ratFourProj01 ≫ ratFourProj02)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v₁)) (by
          ext1; ext <;> simp [v₁, ratFourProj01_def, ratFourProj02_def])
    obtain ⟨x, hx⟩ := ((ModuleCat.epi_iff_surjective _).mp hepi) (k₁ (1 : ℚ))
    have hcond : (kernel.ι ratFourProj01 ≫ ratFourProj01) x = 0 := by
      rw [kernel.condition]; rfl
    have hx_val : kernel.ι ratFourProj01 x = v₁ := by
      have hlift : k₁ ≫ kernel.ι (ratFourProj01 ≫ ratFourProj02) =
          ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v₁) := kernel.lift_ι _ _ _
      calc
        kernel.ι ratFourProj01 x
            = (kernelCompι ratFourProj01 ratFourProj02 ≫
                kernel.ι (ratFourProj01 ≫ ratFourProj02)) x := by rw [kernelCompι_ι]
        _ = kernel.ι (ratFourProj01 ≫ ratFourProj02) (k₁ (1 : ℚ)) := by
            rw [ModuleCat.comp_apply, hx]
        _ = v₁ := by simpa [v₁] using ConcreteCategory.congr_hom hlift (1 : ℚ)
    rw [ModuleCat.comp_apply, hx_val] at hcond
    have h1 := congr_arg (fun p : (ℚ × ℚ) × (ℚ × ℚ) ↦ p.1.2) hcond
    simp [v₁, ratFourProj01_def] at h1
  · intro hzero
    have hkzero : IsZero (kernel (cokernelCompπ ratFourProj01 ratFourProj02)) :=
      hzero.of_iso (cokernelImageCompιIsoKernelCokernelCompπ ratFourProj01 ratFourProj02).symm
    have hmono : Mono (cokernelCompπ ratFourProj01 ratFourProj02) :=
      mono_of_kernel_ι_eq_zero _ (hkzero.eq_of_src _ _)
    let v₂ : (ℚ × ℚ) × (ℚ × ℚ) := ((0, 0), (1, 0))
    let m : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ)) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v₂)
    have hm_zero : m ≫ cokernel.π ratFourProj02 = 0 := by
      have hm_eq : m ≫ ratFourProj02 = m := by
        ext1; ext <;> simp [m, v₂, ratFourProj02_def]
      rw [← hm_eq, Category.assoc, cokernel.condition, comp_zero]
    have hm_comp_zero : m ≫ cokernel.π (ratFourProj01 ≫ ratFourProj02) = 0 := by
      rw [← cancel_mono (cokernelCompπ ratFourProj01 ratFourProj02), Category.assoc,
        π_cokernelCompπ, zero_comp, hm_zero]
    obtain ⟨T', π, hπ, a, ha⟩ :=
      (ShortComplex.exact_cokernel (ratFourProj01 ≫ ratFourProj02)).exact_up_to_refinements m
        hm_comp_zero
    obtain ⟨t, ht⟩ := ((ModuleCat.epi_iff_surjective π).mp hπ) (1 : ℚ)
    have hfun := congr_arg (fun p : (ℚ × ℚ) × (ℚ × ℚ) ↦ p.2.1) (ConcreteCategory.congr_hom ha t)
    simp [m, v₂, ht, ratFourProj01_def, ratFourProj02_def] at hfun

/-- Unipotent shear endomorphism `(x, y) ↦ (x + y, y)` on `ModuleCat.of ℚ (ℚ × ℚ)`. -/
@[expose]
def ratShearEndomorphism :
    ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) :=
  ModuleCat.ofHom
    ((LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.snd ℚ ℚ ℚ))

/-- Definitional formula for `ratShearEndomorphism`. -/
theorem ratShearEndomorphism_def :
    ratShearEndomorphism =
      ModuleCat.ofHom
        ((LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.snd ℚ ℚ ℚ)) :=
  rfl

/-- Concrete finite-dimensional endomorphism witness: `ratShearEndomorphism` on
`ModuleCat.of ℚ (ℚ × ℚ)` is non-scalar, has zero kernel and zero cokernel, and is an isomorphism by
`moduleCat_isIso_iff_isZero_kernel_and_cokernel`. -/
theorem ratShearEndomorphism_isIso :
    IsZero (kernel ratShearEndomorphism) ∧
      IsIso ratShearEndomorphism ∧
      IsZero (cokernel ratShearEndomorphism) := by
  have hinj : Function.Injective ratShearEndomorphism := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have h' : (x₁ + y₁, y₁) = (x₂ + y₂, y₂) := by simpa [ratShearEndomorphism_def] using h
    obtain ⟨hxy, rfl⟩ := Prod.mk.inj h'
    exact Prod.ext (add_right_cancel hxy) rfl
  have : Mono ratShearEndomorphism := (ModuleCat.mono_iff_injective _).mpr hinj
  have hker : IsZero (kernel ratShearEndomorphism) := by
    have h0 : kernel.ι ratShearEndomorphism = 0 := by
      rw [← cancel_mono ratShearEndomorphism, kernel.condition, zero_comp]
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι ratShearEndomorphism), Category.id_comp,
      zero_comp, h0]
  have hiff := moduleCat_isIso_iff_isZero_kernel_and_cokernel ratShearEndomorphism
  have hiso : IsIso ratShearEndomorphism := hiff.1.mpr hker
  exact ⟨hker, hiso, hiff.2.mp hiso⟩

/-- Multiplication-by-`2` endomorphism `x ↦ 2 • x` on `ModuleCat.of ℤ ℤ`. -/
@[expose]
def mulTwoIntEndomorphism : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (2 • LinearMap.id)

/-- Definitional formula for `mulTwoIntEndomorphism`. -/
theorem mulTwoIntEndomorphism_def :
    mulTwoIntEndomorphism = ModuleCat.ofHom (2 • LinearMap.id) :=
  rfl

/-- Sharpness counterexample in `ModuleCat ℤ`: `ModuleCat.of ℤ ℤ` is a Noetherian object (which is
not Artinian), and `mulTwoIntEndomorphism` is a monomorphism with `IsZero (kernel _)` that is not an
isomorphism, witnessing that `IsArtinianObject` cannot be replaced by `IsNoetherianObject` in
`isIso_of_isArtinianObject_of_mono` or `isIso_of_isArtinianObject_of_isZero_kernel`. -/
theorem mulTwoIntEndomorphism_sharpness :
    IsNoetherianObject (ModuleCat.of ℤ ℤ) ∧
      ¬ IsArtinianObject (ModuleCat.of ℤ ℤ) ∧
      Mono mulTwoIntEndomorphism ∧
      IsZero (kernel mulTwoIntEndomorphism) ∧
      ¬ IsIso mulTwoIntEndomorphism := by
  have hnoeth : IsNoetherianObject (ModuleCat.of ℤ ℤ) :=
    isNoetherianObject_moduleCat_of_isNoetherian
  have hinj : Function.Injective mulTwoIntEndomorphism := by
    intro a b h
    dsimp [mulTwoIntEndomorphism] at h
    simpa [zsmul_eq_mul] using h
  have hmono : Mono mulTwoIntEndomorphism := (ModuleCat.mono_iff_injective _).mpr hinj
  have hker : IsZero (kernel mulTwoIntEndomorphism) := by
    have h0 : kernel.ι mulTwoIntEndomorphism = 0 := by
      rw [← cancel_mono mulTwoIntEndomorphism, kernel.condition, zero_comp]
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι mulTwoIntEndomorphism), Category.id_comp,
      zero_comp, h0]
  have hnot_iso : ¬ IsIso mulTwoIntEndomorphism := by
    intro hiso
    have hsurj : Function.Surjective mulTwoIntEndomorphism :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨k, hk⟩ := hsurj (1 : ℤ)
    have hk' : (2 : ℤ) * k = 1 := by
      dsimp [mulTwoIntEndomorphism] at hk
      simpa [zsmul_eq_mul] using hk
    omega
  have hnot_art : ¬ IsArtinianObject (ModuleCat.of ℤ ℤ) := fun _ ↦
    hnot_iso (isIso_of_isArtinianObject_of_mono mulTwoIntEndomorphism)
  exact ⟨hnoeth, hnot_art, hmono, hker, hnot_iso⟩

end ModuleCatSpecializationAndWitnesses

end PaperLib.CategoryTheory.Abelian
