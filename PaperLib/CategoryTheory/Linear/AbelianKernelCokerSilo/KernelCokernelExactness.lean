/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import PaperLib.AlgebraicGeometry.DerivedCategory.PointLike
public import PaperLib.AlgebraicGeometry.VanishingCycles.AbelianComposition

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import PaperLib.AlgebraicGeometry.DerivedCategory.IntegralTransform
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Abelian Kernel–Cokernel Composition Unification and Point-Like Endomorphisms

Under standard Lean axioms, this module unifies the six-term kernel–cokernel composition exact
sequence in an abelian category `C` (`PaperLib.CategoryTheory.Abelian.kernelCompι`,
`kernelCompMap`, `kernelToCokernel`, `cokernelCompMap`, `cokernelCompπ`) with
isomorphism-composition invariance, naturality under commutative squares, and the structure of
endomorphism rings of heart-level point-like objects `E`
(`IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)`).

## Main definitions

* **Canonical isomorphisms from zero composites and commutative squares**:
  `PaperLib.CategoryTheory.Linear.kernelIsoOfCompEqZero`,
  `PaperLib.CategoryTheory.Linear.cokernelIsoOfCompEqZero`,
  `PaperLib.CategoryTheory.Linear.kernelIsoOfCommSq`,
  `PaperLib.CategoryTheory.Linear.cokernelIsoOfCommSq`.
* **Heart-level point-like endomorphism algebra**:
  `PaperLib.CategoryTheory.Linear.heartPointLikeEndAlgEquiv`.
* **Non-split skyscraper self-extension over `ℚ[X]`**:
  `PaperLib.CategoryTheory.Linear.affineOriginSelfExtMid`,
  `PaperLib.CategoryTheory.Linear.affineOriginSelfExtIn`,
  `PaperLib.CategoryTheory.Linear.affineOriginSelfExtOut`.

## Main results

* **Six-term exactness & short-exact specializations**:
  `PaperLib.CategoryTheory.Linear.kernelCompMap_kernelToCokernel_exact`,
  `PaperLib.CategoryTheory.Linear.shortExact_kernelCompIota_kernelCompMap_of_epi`,
  `PaperLib.CategoryTheory.Linear.shortExact_cokernelCompMap_cokernelCompPi_of_mono`,
  `PaperLib.CategoryTheory.Linear.kernelToCokernel_eq_zero_iff_epi_kernelCompMap`,
  `PaperLib.CategoryTheory.Linear.kernelToCokernel_eq_zero_iff_mono_cokernelCompMap`,
  `PaperLib.CategoryTheory.Linear.isIso_kernelToCokernel_iff_isZero_subquotients`,
  `PaperLib.CategoryTheory.Linear.kernelComp_exact_of_comp_eq_zero`.
* **Isomorphism-composition invariance & square naturality**:
  `PaperLib.CategoryTheory.Linear.kernelComp_iso_comp_invariance_simp`,
  `PaperLib.CategoryTheory.Linear.kernelComp_comp_iso_invariance`,
  `PaperLib.CategoryTheory.Linear.kernelCompIota_naturality_of_iso`,
  `PaperLib.CategoryTheory.Linear.kernelCompMap_naturality_of_iso`,
  `PaperLib.CategoryTheory.Linear.kernelToCokernel_naturality_of_iso`,
  `PaperLib.CategoryTheory.Linear.cokernelCompMap_naturality_of_iso`,
  `PaperLib.CategoryTheory.Linear.cokernelCompPi_naturality_of_iso`,
  `PaperLib.CategoryTheory.Linear.kernelComp_square_iso_comm`.
* **Heart-level point-like endomorphism rings**:
  `PaperLib.CategoryTheory.Linear.isPointLike_singleFunctor_zero_iff`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_eq_zero_or_isIso`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_indecomposable`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_isIso_iff_ne_zero`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_isZero_kernel_iff_ne_zero`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_isZero_cokernel_iff_ne_zero`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_isIso_iff_isZero_kernel_and_cokernel`.
* **Heart-level composition dichotomy**:
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_sixTerm_nonzero`,
  `PaperLib.CategoryTheory.Linear.kernelToCokernel_zero_zero_isIso`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_kernelToCokernel_zero_zero_isIso`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_kernelToCokernel_isIso_iff`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_subquotients_isZero_iff`,
  `PaperLib.CategoryTheory.Linear.heartPointLike_end_comp_exact_shortComplex_iff`.
* **Non-split self-extension & biproduct sharpness**:
  `PaperLib.CategoryTheory.Linear.affineOriginSelfExt_shortExact`,
  `PaperLib.CategoryTheory.Linear.affineOriginSelfExt_not_split`,
  `PaperLib.CategoryTheory.Linear.biproductSkyscraper_end_dichotomy_sharpness`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.
* Peter Freyd, *Abelian Categories: An Introduction to the Theory of Functors*, Harper & Row,
  New York, 1964.
* Daniel Huybrechts, *Fourier-Mukai Transforms in Algebraic Geometry*, Oxford Mathematical
  Monographs, Oxford University Press, 2006, doi:10.1093/acprof:oso/9780199296866.001.0001.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open PaperLib.CategoryTheory.Abelian
open scoped Polynomial TensorProduct

namespace PaperLib.CategoryTheory.Linear

universe w' w v u

/-! ### 1. Six-Term Kernel–Cokernel Exactness and Boundary Short-Exact Specializations -/

section SixTermSpecializations

variable {C : Type u} [Category.{v} C] [Abelian C] {A B D : C}

private lemma isZero_kernel_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : IsZero (kernel f) := by
  have h0 : kernel.ι f = 0 := by rw [← cancel_mono f, kernel.condition, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι f), Category.id_comp, zero_comp, h0]

private lemma isZero_cokernel_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : IsZero (cokernel f) := by
  have h0 : cokernel.π f = 0 := by rw [← cancel_epi f, cokernel.condition, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π f), Category.comp_id, comp_zero, h0]

private lemma isIso_kernel_ι_zero {X Y : C} : IsIso (kernel.ι (0 : X ⟶ Y)) :=
  KernelFork.IsLimit.isIso_ι
    (KernelFork.ofι (kernel.ι (0 : X ⟶ Y)) (kernel.condition _)) (kernelIsKernel _) rfl

private lemma isIso_cokernel_π_zero {X Y : C} : IsIso (cokernel.π (0 : X ⟶ Y)) :=
  CokernelCofork.IsColimit.isIso_π
    (CokernelCofork.ofπ (cokernel.π (0 : X ⟶ Y)) (cokernel.condition _)) (cokernelIsCokernel _) rfl

/-- Packaged six-term kernel–cokernel composition exactness in an abelian category: all four
interior `ShortComplex.Exact` statements together with `Mono (kernelCompι u v)` and
`Epi (cokernelCompπ u v)`. -/
theorem kernelCompMap_kernelToCokernel_exact (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (kernelCompι u v) (kernelCompMap u v)
        (kernelCompι_kernelCompMap u v)).Exact ∧
      (ShortComplex.mk (kernelCompMap u v) (kernelToCokernel u v)
        (kernelCompMap_kernelToCokernel u v)).Exact ∧
      (ShortComplex.mk (kernelToCokernel u v) (cokernelCompMap u v)
        (kernelToCokernel_cokernelCompMap u v)).Exact ∧
      (ShortComplex.mk (cokernelCompMap u v) (cokernelCompπ u v)
        (cokernelCompMap_cokernelCompπ u v)).Exact ∧
      Mono (kernelCompι u v) ∧
      Epi (cokernelCompπ u v) :=
  ⟨exact_kernelCompι_kernelCompMap u v,
    exact_kernelCompMap_kernelToCokernel u v,
    exact_kernelToCokernel_cokernelCompMap u v,
    exact_cokernelCompMap_cokernelCompπ u v,
    inferInstance,
    inferInstance⟩

/-- In the six-term kernel–cokernel sequence, the connecting morphism `kernelToCokernel u v`
vanishes if and only if `kernelCompMap u v : kernel (u ≫ v) ⟶ kernel v` is an epimorphism. -/
theorem kernelToCokernel_eq_zero_iff_epi_kernelCompMap (u : A ⟶ B) (v : B ⟶ D) :
    kernelToCokernel u v = 0 ↔ Epi (kernelCompMap u v) :=
  (exact_kernelCompMap_kernelToCokernel u v).epi_f_iff.symm

/-- In the six-term kernel–cokernel sequence, the connecting morphism `kernelToCokernel u v`
vanishes if and only if `cokernelCompMap u v : cokernel u ⟶ cokernel (u ≫ v)` is a
monomorphism. -/
theorem kernelToCokernel_eq_zero_iff_mono_cokernelCompMap (u : A ⟶ B) (v : B ⟶ D) :
    kernelToCokernel u v = 0 ↔ Mono (cokernelCompMap u v) :=
  (exact_kernelToCokernel_cokernelCompMap u v).mono_g_iff.symm

/-- Epimorphy of `kernelCompMap u v` is equivalent to monomorphy of `cokernelCompMap u v`. -/
theorem epi_kernelCompMap_iff_mono_cokernelCompMap (u : A ⟶ B) (v : B ⟶ D) :
    Epi (kernelCompMap u v) ↔ Mono (cokernelCompMap u v) :=
  (kernelToCokernel_eq_zero_iff_epi_kernelCompMap u v).symm.trans
    (kernelToCokernel_eq_zero_iff_mono_cokernelCompMap u v)

/-- The left three-term kernel complex `0 ⟶ kernel u ⟶ kernel (u ≫ v) ⟶ kernel v ⟶ 0` is short
exact if and only if `kernelToCokernel u v = 0`. -/
theorem shortExact_kernelCompIota_kernelCompMap_iff (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (kernelCompι u v) (kernelCompMap u v)
        (kernelCompι_kernelCompMap u v)).ShortExact ↔
      kernelToCokernel u v = 0 := by
  constructor
  · intro hSE
    have := hSE.epi_g
    exact (kernelToCokernel_eq_zero_iff_epi_kernelCompMap u v).mpr inferInstance
  · intro h0
    have : Epi (kernelCompMap u v) :=
      (kernelToCokernel_eq_zero_iff_epi_kernelCompMap u v).mp h0
    exact ShortComplex.ShortExact.mk' (exact_kernelCompι_kernelCompMap u v) inferInstance this

/-- When `u` is an epimorphism, `0 ⟶ kernel u ⟶ kernel (u ≫ v) ⟶ kernel v ⟶ 0` is short exact. -/
theorem shortExact_kernelCompIota_kernelCompMap_of_epi (u : A ⟶ B) (v : B ⟶ D) [Epi u] :
    (ShortComplex.mk (kernelCompι u v) (kernelCompMap u v)
      (kernelCompι_kernelCompMap u v)).ShortExact := by
  refine (shortExact_kernelCompIota_kernelCompMap_iff u v).mpr ?_
  rw [kernelToCokernel_def, (isZero_cokernel_of_epi u).eq_of_tgt (cokernel.π u) 0, comp_zero]

/-- The right three-term cokernel complex `0 ⟶ cokernel u ⟶ cokernel (u ≫ v) ⟶ cokernel v ⟶ 0`
is short exact if and only if `kernelToCokernel u v = 0`. -/
theorem shortExact_cokernelCompMap_cokernelCompPi_iff (u : A ⟶ B) (v : B ⟶ D) :
    (ShortComplex.mk (cokernelCompMap u v) (cokernelCompπ u v)
        (cokernelCompMap_cokernelCompπ u v)).ShortExact ↔
      kernelToCokernel u v = 0 := by
  constructor
  · intro hSE
    have := hSE.mono_f
    exact (kernelToCokernel_eq_zero_iff_mono_cokernelCompMap u v).mpr inferInstance
  · intro h0
    have : Mono (cokernelCompMap u v) :=
      (kernelToCokernel_eq_zero_iff_mono_cokernelCompMap u v).mp h0
    exact ShortComplex.ShortExact.mk' (exact_cokernelCompMap_cokernelCompπ u v) this inferInstance

/-- When `v` is a monomorphism, `0 ⟶ cokernel u ⟶ cokernel (u ≫ v) ⟶ cokernel v ⟶ 0` is short
exact. -/
theorem shortExact_cokernelCompMap_cokernelCompPi_of_mono (u : A ⟶ B) (v : B ⟶ D) [Mono v] :
    (ShortComplex.mk (cokernelCompMap u v) (cokernelCompπ u v)
      (cokernelCompMap_cokernelCompπ u v)).ShortExact := by
  refine (shortExact_cokernelCompMap_cokernelCompPi_iff u v).mpr ?_
  rw [kernelToCokernel_def, (isZero_kernel_of_mono v).eq_of_src (kernel.ι v) 0, zero_comp]

/-- `kernelToCokernel u v : kernel v ⟶ cokernel u` is an isomorphism if and only if both
subquotients `cokernel (kernelCompι u v)` and `cokernel (imageCompι u v)` are zero objects. -/
theorem isIso_kernelToCokernel_iff_isZero_subquotients (u : A ⟶ B) (v : B ⟶ D) :
    IsIso (kernelToCokernel u v) ↔
      IsZero (cokernel (kernelCompι u v)) ∧ IsZero (cokernel (imageCompι u v)) :=
  isIso_iff_isZero_quotientKernel_and_quotientImage u v
    (Iso.refl (kernel v)) (Iso.refl (cokernel u)) (by simp)

/-- Equivalent subquotient characterization replacing `cokernel (imageCompι u v)` by
`kernel (cokernelCompπ u v)`. -/
theorem isIso_kernelToCokernel_iff_isZero_cokernel_kernelCompIota_and_kernel_cokernelCompPi
    (u : A ⟶ B) (v : B ⟶ D) :
    IsIso (kernelToCokernel u v) ↔
      IsZero (cokernel (kernelCompι u v)) ∧ IsZero (kernel (cokernelCompπ u v)) := by
  rw [isIso_kernelToCokernel_iff_isZero_subquotients]
  exact and_congr_right fun _ ↦
    (cokernelImageCompιIsoKernelCokernelCompπ u v).isZero_iff

/-- Whenever `u = 0` and `v = 0` are composable zero morphisms, `kernelToCokernel u v` is an
isomorphism. -/
theorem kernelToCokernel_zero_zero_isIso {u : A ⟶ B} {v : B ⟶ D} (hu : u = 0) (hv : v = 0) :
    IsIso (kernelToCokernel u v) := by
  subst hu hv
  rw [kernelToCokernel_def]
  have : IsIso (kernel.ι (0 : B ⟶ D)) := isIso_kernel_ι_zero
  have : IsIso (cokernel.π (0 : A ⟶ B)) := isIso_cokernel_π_zero
  exact IsIso.comp_isIso

/-- Canonical isomorphism `kernel (u ≫ v) ≅ A` when `u ≫ v = 0`. -/
noncomputable def kernelIsoOfCompEqZero {u : A ⟶ B} {v : B ⟶ D} (h : u ≫ v = 0) :
    kernel (u ≫ v) ≅ A :=
  have : IsIso (kernel.ι (u ≫ v)) :=
    KernelFork.IsLimit.isIso_ι
      (KernelFork.ofι (kernel.ι (u ≫ v)) (kernel.condition _)) (kernelIsKernel (u ≫ v)) h
  asIso (kernel.ι (u ≫ v))

/-- The forward morphism of `kernelIsoOfCompEqZero h` is `kernel.ι (u ≫ v)`. -/
@[simp, grind =]
theorem kernelIsoOfCompEqZero_hom {u : A ⟶ B} {v : B ⟶ D} (h : u ≫ v = 0) :
    (kernelIsoOfCompEqZero h).hom = kernel.ι (u ≫ v) := by
  rfl

/-- Canonical isomorphism `cokernel (u ≫ v) ≅ D` when `u ≫ v = 0`. -/
noncomputable def cokernelIsoOfCompEqZero {u : A ⟶ B} {v : B ⟶ D} (h : u ≫ v = 0) :
    cokernel (u ≫ v) ≅ D :=
  have : IsIso (cokernel.π (u ≫ v)) :=
    CokernelCofork.IsColimit.isIso_π
      (CokernelCofork.ofπ (cokernel.π (u ≫ v)) (cokernel.condition _))
      (cokernelIsCokernel (u ≫ v)) h
  (asIso (cokernel.π (u ≫ v))).symm

/-- The inverse morphism of `cokernelIsoOfCompEqZero h` is `cokernel.π (u ≫ v)`. -/
@[simp, grind =]
theorem cokernelIsoOfCompEqZero_inv {u : A ⟶ B} {v : B ⟶ D} (h : u ≫ v = 0) :
    (cokernelIsoOfCompEqZero h).inv = cokernel.π (u ≫ v) := by
  rfl

/-- When `u ≫ v = 0`, `kernel (u ≫ v) ≅ A` (via `kernel.ι (u ≫ v)`), `cokernel (u ≫ v) ≅ D` (via
`cokernel.π (u ≫ v)`), and exactness of `ShortComplex.mk u v h` is equivalent to the vanishing of
`kernelToCokernel u v`. -/
theorem kernelComp_exact_of_comp_eq_zero {u : A ⟶ B} {v : B ⟶ D} (h : u ≫ v = 0) :
    IsIso (kernel.ι (u ≫ v)) ∧
      IsIso (cokernel.π (u ≫ v)) ∧
      Nonempty (kernel (u ≫ v) ≅ A) ∧
      Nonempty (cokernel (u ≫ v) ≅ D) ∧
      ((ShortComplex.mk u v h).Exact ↔ kernelToCokernel u v = 0) :=
  ⟨(kernelIsoOfCompEqZero h).isIso_hom,
    (cokernelIsoOfCompEqZero h).isIso_inv,
    ⟨kernelIsoOfCompEqZero h⟩,
    ⟨cokernelIsoOfCompEqZero h⟩,
    (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero (ShortComplex.mk u v h)).trans
      (by simp [kernelToCokernel_def])⟩

/-- When `u ≫ v = 0`, `ShortComplex.mk u v h` is exact if and only if `kernelCompMap u v` is an
epimorphism. -/
theorem exact_iff_epi_kernelCompMap_of_comp_eq_zero {u : A ⟶ B} {v : B ⟶ D} (h : u ≫ v = 0) :
    (ShortComplex.mk u v h).Exact ↔ Epi (kernelCompMap u v) :=
  (kernelComp_exact_of_comp_eq_zero h).2.2.2.2.trans
    (kernelToCokernel_eq_zero_iff_epi_kernelCompMap u v)

/-- When `u ≫ v = 0`, `ShortComplex.mk u v h` is exact if and only if `cokernelCompMap u v` is a
monomorphism. -/
theorem exact_iff_mono_cokernelCompMap_of_comp_eq_zero {u : A ⟶ B} {v : B ⟶ D} (h : u ≫ v = 0) :
    (ShortComplex.mk u v h).Exact ↔ Mono (cokernelCompMap u v) :=
  (kernelComp_exact_of_comp_eq_zero h).2.2.2.2.trans
    (kernelToCokernel_eq_zero_iff_mono_cokernelCompMap u v)

end SixTermSpecializations

/-! ### 2. Isomorphism-Composition Invariance and Naturality Under Commutative Squares -/

section IsoInvarianceAndNaturality

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Left isomorphism invariance: when `[IsIso u]`, `kernel u` and `cokernel u` are zero,
`kernelCompMap u v` and `cokernelCompπ u v` are isomorphisms, and `kernelCompι u v`,
`kernelToCokernel u v`, and `cokernelCompMap u v` all vanish. -/
theorem kernelComp_iso_comp_invariance_simp {A B D : C} (u : A ⟶ B) (v : B ⟶ D) [IsIso u] :
    IsZero (kernel u) ∧
      IsZero (cokernel u) ∧
      IsIso (kernelCompMap u v) ∧
      IsIso (cokernelCompπ u v) ∧
      kernelCompι u v = 0 ∧
      kernelToCokernel u v = 0 ∧
      cokernelCompMap u v = 0 := by
  have hk : IsZero (kernel u) := isZero_kernel_of_mono u
  have hc : IsZero (cokernel u) := isZero_cokernel_of_epi u
  have hκι : kernelCompι u v = 0 := hk.eq_of_src _ _
  have hδ : kernelToCokernel u v = 0 := by
    rw [kernelToCokernel_def, hc.eq_of_tgt (cokernel.π u) 0, comp_zero]
  have hcm : cokernelCompMap u v = 0 := hc.eq_of_src _ _
  have hMonoK : Mono (kernelCompMap u v) :=
    (exact_kernelCompι_kernelCompMap u v).mono_g_iff.mpr hκι
  have hEpiK : Epi (kernelCompMap u v) :=
    (kernelToCokernel_eq_zero_iff_epi_kernelCompMap u v).mp hδ
  have hMonoC : Mono (cokernelCompπ u v) :=
    (exact_cokernelCompMap_cokernelCompπ u v).mono_g_iff.mpr hcm
  exact ⟨hk, hc, isIso_of_mono_of_epi _, isIso_of_mono_of_epi _, hκι, hδ, hcm⟩

/-- Right isomorphism invariance: when `[IsIso v]`, `kernel v` and `cokernel v` are zero,
`kernelCompι u v` and `cokernelCompMap u v` are isomorphisms, and `kernelCompMap u v`,
`kernelToCokernel u v`, and `cokernelCompπ u v` all vanish. -/
theorem kernelComp_comp_iso_invariance {A B D : C} (u : A ⟶ B) (v : B ⟶ D) [IsIso v] :
    IsZero (kernel v) ∧
      IsZero (cokernel v) ∧
      IsIso (kernelCompι u v) ∧
      IsIso (cokernelCompMap u v) ∧
      kernelCompMap u v = 0 ∧
      kernelToCokernel u v = 0 ∧
      cokernelCompπ u v = 0 := by
  have hk : IsZero (kernel v) := isZero_kernel_of_mono v
  have hc : IsZero (cokernel v) := isZero_cokernel_of_epi v
  have hkm : kernelCompMap u v = 0 := hk.eq_of_tgt _ _
  have hδ : kernelToCokernel u v = 0 := by
    rw [kernelToCokernel_def, hk.eq_of_src (kernel.ι v) 0, zero_comp]
  have hcπ : cokernelCompπ u v = 0 := hc.eq_of_tgt _ _
  have hEpiKI : Epi (kernelCompι u v) :=
    (exact_kernelCompι_kernelCompMap u v).epi_f_iff.mpr hkm
  have hMonoCM : Mono (cokernelCompMap u v) :=
    (kernelToCokernel_eq_zero_iff_mono_cokernelCompMap u v).mp hδ
  have hEpiCM : Epi (cokernelCompMap u v) :=
    (exact_cokernelCompMap_cokernelCompπ u v).epi_f_iff.mpr hcπ
  exact ⟨hk, hc, isIso_of_mono_of_epi _, isIso_of_mono_of_epi _, hkm, hδ, hcπ⟩

section CommSqNaturality

variable {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}

/-- Canonical isomorphism `kernel f ≅ kernel f'` induced by a commutative square
`eX.hom ≫ f' = f ≫ eY.hom`. -/
noncomputable def kernelIsoOfCommSq (eX : X ≅ X') (eY : Y ≅ Y') (hf : eX.hom ≫ f' = f ≫ eY.hom) :
    kernel f ≅ kernel f' where
  hom := kernel.lift f' (kernel.ι f ≫ eX.hom) <| by
    rw [Category.assoc, hf, kernel.condition_assoc, zero_comp]
  inv := kernel.lift f (kernel.ι f' ≫ eX.inv) <| by
    rw [Category.assoc, ← cancel_mono eY.hom, Category.assoc, Category.assoc, ← hf,
      ← Category.assoc eX.inv, eX.inv_hom_id, Category.id_comp, kernel.condition, zero_comp]
  hom_inv_id := by
    rw [← cancel_mono (kernel.ι f), Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
      Category.assoc, eX.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (kernel.ι f'), Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
      Category.assoc, eX.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Composing `(kernelIsoOfCommSq eX eY hf).hom` with `kernel.ι f'` gives `kernel.ι f ≫ eX.hom`. -/
@[reassoc (attr := simp), grind =]
theorem kernelIsoOfCommSq_hom_iota (eX : X ≅ X') (eY : Y ≅ Y') (hf : eX.hom ≫ f' = f ≫ eY.hom) :
    (kernelIsoOfCommSq eX eY hf).hom ≫ kernel.ι f' = kernel.ι f ≫ eX.hom := by
  exact kernel.lift_ι _ _ _

/-- Composing `(kernelIsoOfCommSq eX eY hf).inv` with `kernel.ι f` gives `kernel.ι f' ≫ eX.inv`. -/
@[reassoc (attr := simp), grind =]
theorem kernelIsoOfCommSq_inv_iota (eX : X ≅ X') (eY : Y ≅ Y') (hf : eX.hom ≫ f' = f ≫ eY.hom) :
    (kernelIsoOfCommSq eX eY hf).inv ≫ kernel.ι f = kernel.ι f' ≫ eX.inv := by
  exact kernel.lift_ι _ _ _

/-- Canonical isomorphism `cokernel f ≅ cokernel f'` induced by a commutative square
`eX.hom ≫ f' = f ≫ eY.hom`. -/
noncomputable def cokernelIsoOfCommSq (eX : X ≅ X') (eY : Y ≅ Y') (hf : eX.hom ≫ f' = f ≫ eY.hom) :
    cokernel f ≅ cokernel f' where
  hom := cokernel.desc f (eY.hom ≫ cokernel.π f') <| by
    rw [← reassoc_of% hf, cokernel.condition, comp_zero]
  inv := cokernel.desc f' (eY.inv ≫ cokernel.π f) <| by
    rw [← cancel_epi eX.hom, comp_zero, ← Category.assoc, ← Category.assoc, hf,
      Category.assoc, Category.assoc, eY.hom_inv_id_assoc, cokernel.condition]
  hom_inv_id := by
    rw [← cancel_epi (cokernel.π f), cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
      eY.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi (cokernel.π f'), cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
      eY.inv_hom_id_assoc, Category.comp_id]

/-- Precomposing `(cokernelIsoOfCommSq eX eY hf).hom` with `cokernel.π f` gives
`eY.hom ≫ cokernel.π f'`. -/
@[reassoc (attr := simp), grind =]
theorem cokernelIsoOfCommSq_pi_hom (eX : X ≅ X') (eY : Y ≅ Y') (hf : eX.hom ≫ f' = f ≫ eY.hom) :
    cokernel.π f ≫ (cokernelIsoOfCommSq eX eY hf).hom = eY.hom ≫ cokernel.π f' := by
  exact cokernel.π_desc _ _ _

/-- Precomposing `(cokernelIsoOfCommSq eX eY hf).inv` with `cokernel.π f'` gives
`eY.inv ≫ cokernel.π f`. -/
@[reassoc (attr := simp), grind =]
theorem cokernelIsoOfCommSq_pi_inv (eX : X ≅ X') (eY : Y ≅ Y') (hf : eX.hom ≫ f' = f ≫ eY.hom) :
    cokernel.π f' ≫ (cokernelIsoOfCommSq eX eY hf).inv = eY.inv ≫ cokernel.π f := by
  exact cokernel.π_desc _ _ _

end CommSqNaturality

section LadderNaturality

variable {A B D A' B' D' : C} {u : A ⟶ B} {v : B ⟶ D} {u' : A' ⟶ B'} {v' : B' ⟶ D'}

/-- Naturality of `kernelCompι` under a commutative ladder of isomorphisms `(eA, eB, eD)`. -/
theorem kernelCompIota_naturality_of_iso (eA : A ≅ A') (eB : B ≅ B') (eD : D ≅ D')
    (hu : eA.hom ≫ u' = u ≫ eB.hom) (hv : eB.hom ≫ v' = v ≫ eD.hom) :
    kernelCompι u v ≫
        (kernelIsoOfCommSq eA eD
          (by rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc])).hom =
      (kernelIsoOfCommSq eA eB hu).hom ≫ kernelCompι u' v' := by
  rw [← cancel_mono (kernel.ι (u' ≫ v'))]
  simp

/-- Naturality of `kernelCompMap` under a commutative ladder of isomorphisms `(eA, eB, eD)`. -/
theorem kernelCompMap_naturality_of_iso (eA : A ≅ A') (eB : B ≅ B') (eD : D ≅ D')
    (hu : eA.hom ≫ u' = u ≫ eB.hom) (hv : eB.hom ≫ v' = v ≫ eD.hom) :
    kernelCompMap u v ≫ (kernelIsoOfCommSq eB eD hv).hom =
      (kernelIsoOfCommSq eA eD
          (by rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc])).hom ≫
        kernelCompMap u' v' := by
  rw [← cancel_mono (kernel.ι v')]
  simp [hu]

/-- Naturality of `kernelToCokernel` under a commutative ladder of isomorphisms `(eA, eB, eD)`. -/
theorem kernelToCokernel_naturality_of_iso (eA : A ≅ A') (eB : B ≅ B') (eD : D ≅ D')
    (hu : eA.hom ≫ u' = u ≫ eB.hom) (hv : eB.hom ≫ v' = v ≫ eD.hom) :
    kernelToCokernel u v ≫ (cokernelIsoOfCommSq eA eB hu).hom =
      (kernelIsoOfCommSq eB eD hv).hom ≫ kernelToCokernel u' v' := by
  rw [kernelToCokernel_def, kernelToCokernel_def, Category.assoc,
    cokernelIsoOfCommSq_pi_hom, kernelIsoOfCommSq_hom_iota_assoc]

/-- Naturality of `cokernelCompMap` under a commutative ladder of isomorphisms `(eA, eB, eD)`. -/
theorem cokernelCompMap_naturality_of_iso (eA : A ≅ A') (eB : B ≅ B') (eD : D ≅ D')
    (hu : eA.hom ≫ u' = u ≫ eB.hom) (hv : eB.hom ≫ v' = v ≫ eD.hom) :
    cokernelCompMap u v ≫
        (cokernelIsoOfCommSq eA eD
          (by rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc])).hom =
      (cokernelIsoOfCommSq eA eB hu).hom ≫ cokernelCompMap u' v' := by
  rw [← cancel_epi (cokernel.π u)]
  simp [reassoc_of% hv]

/-- Naturality of `cokernelCompπ` under a commutative ladder of isomorphisms `(eA, eB, eD)`. -/
theorem cokernelCompPi_naturality_of_iso (eA : A ≅ A') (eB : B ≅ B') (eD : D ≅ D')
    (hu : eA.hom ≫ u' = u ≫ eB.hom) (hv : eB.hom ≫ v' = v ≫ eD.hom) :
    cokernelCompπ u v ≫ (cokernelIsoOfCommSq eB eD hv).hom =
      (cokernelIsoOfCommSq eA eD
          (by rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc])).hom ≫
        cokernelCompπ u' v' := by
  rw [← cancel_epi (cokernel.π (u ≫ v))]
  simp

/-- Packaged functoriality of the entire six-term kernel–cokernel composition sequence under a
commutative ladder of isomorphisms `(eA, eB, eD)`. -/
theorem kernelComp_square_iso_comm (eA : A ≅ A') (eB : B ≅ B') (eD : D ≅ D')
    (hu : eA.hom ≫ u' = u ≫ eB.hom) (hv : eB.hom ≫ v' = v ≫ eD.hom) :
    (kernelCompι u v ≫
        (kernelIsoOfCommSq eA eD
          (by rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc])).hom =
        (kernelIsoOfCommSq eA eB hu).hom ≫ kernelCompι u' v') ∧
      (kernelCompMap u v ≫ (kernelIsoOfCommSq eB eD hv).hom =
        (kernelIsoOfCommSq eA eD
          (by rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc])).hom ≫
          kernelCompMap u' v') ∧
      (kernelToCokernel u v ≫ (cokernelIsoOfCommSq eA eB hu).hom =
        (kernelIsoOfCommSq eB eD hv).hom ≫ kernelToCokernel u' v') ∧
      (cokernelCompMap u v ≫
        (cokernelIsoOfCommSq eA eD
          (by rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc])).hom =
        (cokernelIsoOfCommSq eA eB hu).hom ≫ cokernelCompMap u' v') ∧
      (cokernelCompπ u v ≫ (cokernelIsoOfCommSq eB eD hv).hom =
        (cokernelIsoOfCommSq eA eD
          (by rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc])).hom ≫
          cokernelCompπ u' v') :=
  ⟨kernelCompIota_naturality_of_iso eA eB eD hu hv,
    kernelCompMap_naturality_of_iso eA eB eD hu hv,
    kernelToCokernel_naturality_of_iso eA eB eD hu hv,
    cokernelCompMap_naturality_of_iso eA eB eD hu hv,
    cokernelCompPi_naturality_of_iso eA eB eD hu hv⟩

end LadderNaturality

end IsoInvarianceAndNaturality

/-! ### 3. Heart-Level Endomorphism Rings of Point-Like Objects -/

section HeartPointLikeEndomorphisms

section RingBase

variable (k : Type w') [Ring k] {A : Type u} [Category.{v} A] [Abelian A]
  [CategoryTheory.Linear k A] [HasDerivedCategory.{w} A]

/-- Over a ring `k`, a heart object `(DerivedCategory.singleFunctor A 0).obj E` is `k`-point-like
in `DerivedCategory A` if and only if the scalar endomorphism map `c ↦ c • 𝟙 E` on `E` is
bijective. -/
theorem isPointLike_singleFunctor_zero_iff (E : A) :
    IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E) ↔
      Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  constructor
  · intro hE
    exact ((DerivedCategory.singleFunctor A 0).bijective_toSpanSingleton_id_obj_iff k E).mp hE.1
  · intro hE
    refine ⟨((DerivedCategory.singleFunctor A 0).bijective_toSpanSingleton_id_obj_iff k E).mpr hE,
      fun m hm ↦ subsingleton_of_forall_eq 0 fun f ↦ ?_⟩
    have : (DerivedCategory.TStructure.t (C := A)).IsGE
        (((DerivedCategory.singleFunctor A 0).obj E)⟦m⟧) (-m) :=
      DerivedCategory.TStructure.t.isGE_shift ((DerivedCategory.singleFunctor A 0).obj E)
        0 m (-m) (by lia)
    exact (DerivedCategory.TStructure.t (C := A)).zero f 0 (-m) (by lia)

/-- Over a nontrivial ring `k`, any object `E : A` whose degree-`0` complex is `k`-point-like is
not a zero object. -/
theorem heartPointLike_not_isZero [Nontrivial k] {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) : ¬ IsZero E :=
  not_isZero_of_injective_toSpanSingleton_id
    ((isPointLike_singleFunctor_zero_iff k E).mp hE).injective

/-- Over a nontrivial ring `k`, the self-biproduct `E ⊞ E` is never heart-level `k`-point-like. -/
theorem heartPointLike_not_isPointLike_biprod_self [Nontrivial k] (E : A) [HasBinaryBiproduct E E] :
    ¬ IsPointLike k ((DerivedCategory.singleFunctor A 0).obj (E ⊞ E)) := by
  intro hEE
  by_cases hE0 : IsZero E
  · have hZ : IsZero (E ⊞ E) := by
      rw [IsZero.iff_id_eq_zero]
      exact biprod.hom_ext _ _ (hE0.eq_of_tgt _ _) (hE0.eq_of_tgt _ _)
    exact not_bijective_toSpanSingleton_id_of_isZero k hZ
      ((isPointLike_singleFunctor_zero_iff k (E ⊞ E)).mp hEE)
  · exact not_bijective_toSpanSingleton_id_biprod_self k hE0
      ((isPointLike_singleFunctor_zero_iff k (E ⊞ E)).mp hEE)

end RingBase

section CommRingEnd

variable {k : Type w'} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A]
  [CategoryTheory.Linear k A] [HasDerivedCategory.{w} A]

/-- For a heart-level `k`-point-like object `E : A` over a commutative ring `k`, the endomorphism
`k`-algebra `CategoryTheory.End E` is canonically isomorphic to `k`. -/
noncomputable def heartPointLikeEndAlgEquiv {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) :
    CategoryTheory.End E ≃ₐ[k] k :=
  scalarEndAlgEquiv ((isPointLike_singleFunctor_zero_iff k E).mp hE)

/-- Every endomorphism `f : End E` acts as `(heartPointLikeEndAlgEquiv hE f) • 𝟙 E`. -/
@[simp, grind =]
theorem heartPointLikeEndAlgEquiv_smul_id {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (f : CategoryTheory.End E) :
    heartPointLikeEndAlgEquiv hE f • 𝟙 E = f.asHom := by
  exact scalarEndAlgEquiv_smul_id ((isPointLike_singleFunctor_zero_iff k E).mp hE) f

/-- The inverse of `heartPointLikeEndAlgEquiv hE` is `algebraMap k (End E)`. -/
@[simp, grind =]
theorem heartPointLikeEndAlgEquiv_symm_apply {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (c : k) :
    (heartPointLikeEndAlgEquiv hE).symm c = algebraMap k (CategoryTheory.End E) c := by
  exact scalarEndAlgEquiv_symm_apply ((isPointLike_singleFunctor_zero_iff k E).mp hE) c

/-- Characterization `heartPointLikeEndAlgEquiv hE f = c ↔ f.asHom = c • 𝟙 E`. -/
theorem heartPointLikeEndAlgEquiv_apply_eq_iff {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E))
    (f : CategoryTheory.End E) (c : k) :
    heartPointLikeEndAlgEquiv hE f = c ↔ f.asHom = c • 𝟙 E := by
  exact scalarEndAlgEquiv_apply_eq_iff ((isPointLike_singleFunctor_zero_iff k E).mp hE) f c

/-- Evaluating `heartPointLikeEndAlgEquiv hE` on `End.of (c • 𝟙 E)` recovers `c`. -/
@[grind =]
theorem heartPointLikeEndAlgEquiv_of_smul {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (c : k) :
    heartPointLikeEndAlgEquiv hE (CategoryTheory.End.of (c • 𝟙 E)) = c := by
  exact (heartPointLikeEndAlgEquiv_apply_eq_iff hE _ c).mpr rfl

end CommRingEnd

section DivisionRingCriteria

variable {k : Type w'} [DivisionRing k] {A : Type u} [Category.{v} A] [Abelian A]
  [CategoryTheory.Linear k A] [HasDerivedCategory.{w} A]

/-- Over a division ring `k`, every endomorphism `f : E ⟶ E` of a heart-level `k`-point-like
object `E : A` is either zero or an isomorphism. -/
theorem heartPointLike_end_eq_zero_or_isIso {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (f : E ⟶ E) :
    f = 0 ∨ IsIso f := by
  have hBij := (isPointLike_singleFunctor_zero_iff k E).mp hE
  obtain ⟨c, rfl⟩ := hBij.surjective f
  rw [LinearMap.toSpanSingleton_apply]
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · refine Or.inr ⟨⟨c⁻¹ • 𝟙 E, ?_, ?_⟩⟩
    · rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_inv_cancel₀ hc,
        one_smul]
    · rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hc,
        one_smul]

/-- Over a division ring `k`, any heart-level `k`-point-like object `E : A` is indecomposable. -/
theorem heartPointLike_indecomposable {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) : Indecomposable E :=
  indecomposable_of_bijective_toSpanSingleton_id_of_isDomain
    ((isPointLike_singleFunctor_zero_iff k E).mp hE)

/-- Over a division ring `k`, an endomorphism `f : E ⟶ E` of a heart-level `k`-point-like object
is an isomorphism if and only if `f ≠ 0`. -/
theorem heartPointLike_end_isIso_iff_ne_zero {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (f : E ⟶ E) :
    IsIso f ↔ f ≠ 0 := by
  refine ⟨fun _ hf ↦ heartPointLike_not_isZero k hE ?_,
    fun hf ↦ (heartPointLike_end_eq_zero_or_isIso hE f).resolve_left hf⟩
  rw [IsZero.iff_id_eq_zero]
  exact (IsIso.hom_inv_id f).symm.trans ((congrArg (· ≫ inv f) hf).trans zero_comp)

/-- Over a division ring `k`, `kernel f` of an endomorphism `f : E ⟶ E` of a heart-level
`k`-point-like object is zero if and only if `f ≠ 0`. -/
theorem heartPointLike_end_isZero_kernel_iff_ne_zero {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (f : E ⟶ E) :
    IsZero (kernel f) ↔ f ≠ 0 := by
  constructor
  · intro hk hf
    subst hf
    have : IsIso (kernel.ι (0 : E ⟶ E)) := isIso_kernel_ι_zero
    exact heartPointLike_not_isZero k hE (hk.of_iso (asIso (kernel.ι (0 : E ⟶ E))).symm)
  · intro hf
    have : IsIso f := (heartPointLike_end_isIso_iff_ne_zero hE f).mpr hf
    exact isZero_kernel_of_mono f

/-- Over a division ring `k`, `cokernel f` of an endomorphism `f : E ⟶ E` of a heart-level
`k`-point-like object is zero if and only if `f ≠ 0`. -/
theorem heartPointLike_end_isZero_cokernel_iff_ne_zero {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (f : E ⟶ E) :
    IsZero (cokernel f) ↔ f ≠ 0 := by
  constructor
  · intro hc hf
    subst hf
    have : IsIso (cokernel.π (0 : E ⟶ E)) := isIso_cokernel_π_zero
    exact heartPointLike_not_isZero k hE (hc.of_iso (asIso (cokernel.π (0 : E ⟶ E))))
  · intro hf
    have : IsIso f := (heartPointLike_end_isIso_iff_ne_zero hE f).mpr hf
    exact isZero_cokernel_of_epi f

/-- Over a division ring `k`, an endomorphism `f : E ⟶ E` of a heart-level `k`-point-like object
is a monomorphism if and only if `f ≠ 0`. -/
theorem heartPointLike_end_mono_iff_ne_zero {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (f : E ⟶ E) :
    Mono f ↔ f ≠ 0 :=
  ⟨fun _ ↦ (heartPointLike_end_isZero_kernel_iff_ne_zero hE f).mp (isZero_kernel_of_mono f),
    fun hf ↦ by
      have : IsIso f := (heartPointLike_end_isIso_iff_ne_zero hE f).mpr hf
      infer_instance⟩

/-- Over a division ring `k`, an endomorphism `f : E ⟶ E` of a heart-level `k`-point-like object
is an epimorphism if and only if `f ≠ 0`. -/
theorem heartPointLike_end_epi_iff_ne_zero {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (f : E ⟶ E) :
    Epi f ↔ f ≠ 0 :=
  ⟨fun _ ↦ (heartPointLike_end_isZero_cokernel_iff_ne_zero hE f).mp (isZero_cokernel_of_epi f),
    fun hf ↦ by
      have : IsIso f := (heartPointLike_end_isIso_iff_ne_zero hE f).mpr hf
      infer_instance⟩

/-- Unconditional heart-level point-like analogue of `AbelianComposition`'s Artinian/Noetherian
invertibility criterion: `(IsIso f ↔ IsZero (kernel f)) ∧ (IsIso f ↔ IsZero (cokernel f))`. -/
theorem heartPointLike_end_isIso_iff_isZero_kernel_and_cokernel {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (f : E ⟶ E) :
    (IsIso f ↔ IsZero (kernel f)) ∧ (IsIso f ↔ IsZero (cokernel f)) :=
  ⟨(heartPointLike_end_isIso_iff_ne_zero hE f).trans
      (heartPointLike_end_isZero_kernel_iff_ne_zero hE f).symm,
    (heartPointLike_end_isIso_iff_ne_zero hE f).trans
      (heartPointLike_end_isZero_cokernel_iff_ne_zero hE f).symm⟩

end DivisionRingCriteria

end HeartPointLikeEndomorphisms

/-! ### 4. Six-Term Composition Dichotomy on Heart-Level Point-Like Endomorphisms -/

section HeartPointLikeCompositionDichotomy

variable {k : Type w'} [DivisionRing k] {A : Type u} [Category.{v} A] [Abelian A]
  [CategoryTheory.Linear k A] [HasDerivedCategory.{w} A]

/-- When `u ≠ 0` and `v ≠ 0` are endomorphisms of a heart-level `k`-point-like object `E`, their
composite `u ≫ v` is nonzero and an isomorphism, all six kernel/cokernel terms in the six-term
sequence are zero objects, and `kernelToCokernel u v = 0`. -/
theorem heartPointLike_end_sixTerm_nonzero {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E))
    {u v : E ⟶ E} (hu : u ≠ 0) (hv : v ≠ 0) :
    u ≫ v ≠ 0 ∧
      IsIso (u ≫ v) ∧
      IsZero (kernel u) ∧
      IsZero (kernel (u ≫ v)) ∧
      IsZero (kernel v) ∧
      IsZero (cokernel u) ∧
      IsZero (cokernel (u ≫ v)) ∧
      IsZero (cokernel v) ∧
      kernelToCokernel u v = 0 := by
  have hisoU : IsIso u := (heartPointLike_end_isIso_iff_ne_zero hE u).mpr hu
  have hisoV : IsIso v := (heartPointLike_end_isIso_iff_ne_zero hE v).mpr hv
  have hisoUV : IsIso (u ≫ v) := IsIso.comp_isIso
  have huv : u ≫ v ≠ 0 := (heartPointLike_end_isIso_iff_ne_zero hE (u ≫ v)).mp hisoUV
  have hL := kernelComp_iso_comp_invariance_simp u v
  exact ⟨huv, hisoUV, hL.1, isZero_kernel_of_mono (u ≫ v), isZero_kernel_of_mono v,
    hL.2.1, isZero_cokernel_of_epi (u ≫ v), isZero_cokernel_of_epi v, hL.2.2.2.2.2.1⟩

/-- When `u = 0` and `v = 0` are endomorphisms of a heart-level `k`-point-like object `E`,
`kernelToCokernel u v` is an isomorphism and `E` is nonzero. -/
theorem heartPointLike_end_kernelToCokernel_zero_zero_isIso {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E))
    {u v : E ⟶ E} (hu : u = 0) (hv : v = 0) :
    IsIso (kernelToCokernel u v) ∧ ¬ IsZero E :=
  ⟨kernelToCokernel_zero_zero_isIso hu hv, heartPointLike_not_isZero k hE⟩

/-- Sharp dichotomy for `kernelToCokernel u v` on endomorphisms of a heart-level `k`-point-like
object: `kernelToCokernel u v` is an isomorphism if and only if `(u = 0 ↔ v = 0)`. -/
theorem heartPointLike_end_kernelToCokernel_isIso_iff {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (u v : E ⟶ E) :
    IsIso (kernelToCokernel u v) ↔ (u = 0 ↔ v = 0) := by
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · exact iff_of_true (kernelToCokernel_zero_zero_isIso hu hv) (iff_of_true hu hv)
  · refine iff_of_false (fun hiso ↦ ?_) (fun h ↦ hv (h.mp hu))
    have hk : IsZero (kernel v) := (heartPointLike_end_isZero_kernel_iff_ne_zero hE v).mpr hv
    have hc : IsZero (cokernel u) := hk.of_iso (asIso (kernelToCokernel u v)).symm
    exact (heartPointLike_end_isZero_cokernel_iff_ne_zero hE u).mp hc hu
  · refine iff_of_false (fun hiso ↦ ?_) (fun h ↦ hu (h.mpr hv))
    have hc : IsZero (cokernel u) := (heartPointLike_end_isZero_cokernel_iff_ne_zero hE u).mpr hu
    have hk : IsZero (kernel v) := hc.of_iso (asIso (kernelToCokernel u v))
    exact (heartPointLike_end_isZero_kernel_iff_ne_zero hE v).mp hk hv
  · refine iff_of_true ?_ (iff_of_false hu hv)
    have hk : IsZero (kernel v) := (heartPointLike_end_isZero_kernel_iff_ne_zero hE v).mpr hv
    have hc : IsZero (cokernel u) := (heartPointLike_end_isZero_cokernel_iff_ne_zero hE u).mpr hu
    exact ⟨⟨0, hk.eq_of_src _ _, hc.eq_of_tgt _ _⟩⟩

/-- On a heart-level `k`-point-like object, `kernelToCokernel u v` either vanishes or is an
isomorphism. -/
theorem heartPointLike_end_kernelToCokernel_eq_zero_or_isIso {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (u v : E ⟶ E) :
    kernelToCokernel u v = 0 ∨ IsIso (kernelToCokernel u v) := by
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · exact Or.inr (kernelToCokernel_zero_zero_isIso hu hv)
  · have hk : IsZero (kernel v) := (heartPointLike_end_isZero_kernel_iff_ne_zero hE v).mpr hv
    exact Or.inl (by rw [kernelToCokernel_def, hk.eq_of_src (kernel.ι v) 0, zero_comp])
  · have hc : IsZero (cokernel u) := (heartPointLike_end_isZero_cokernel_iff_ne_zero hE u).mpr hu
    exact Or.inl (by rw [kernelToCokernel_def, hc.eq_of_tgt (cokernel.π u) 0, comp_zero])
  · exact Or.inl (heartPointLike_end_sixTerm_nonzero hE hu hv).2.2.2.2.2.2.2.2

/-- Exact characterization of when `kernelToCokernel u v = 0` on endomorphisms of a heart-level
`k`-point-like object: `kernelToCokernel u v = 0 ↔ (u ≠ 0 ∨ v ≠ 0)`. -/
theorem heartPointLike_end_kernelToCokernel_eq_zero_iff {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (u v : E ⟶ E) :
    kernelToCokernel u v = 0 ↔ (u ≠ 0 ∨ v ≠ 0) := by
  constructor
  · intro hz
    by_contra! h0
    have hiso : IsIso (kernelToCokernel u v) := kernelToCokernel_zero_zero_isIso h0.1 h0.2
    have hk : IsZero (kernel v) := by
      rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (kernelToCokernel u v)]
      exact (congrArg (· ≫ inv (kernelToCokernel u v)) hz).trans zero_comp
    exact heartPointLike_not_isZero k hE <| by
      rw [h0.2] at hk
      have : IsIso (kernel.ι (0 : E ⟶ E)) := isIso_kernel_ι_zero
      exact hk.of_iso (asIso (kernel.ι (0 : E ⟶ E))).symm
  · intro huv
    rcases huv with hu | hv
    · have hc : IsZero (cokernel u) := (heartPointLike_end_isZero_cokernel_iff_ne_zero hE u).mpr hu
      rw [kernelToCokernel_def, hc.eq_of_tgt (cokernel.π u) 0, comp_zero]
    · have hk : IsZero (kernel v) := (heartPointLike_end_isZero_kernel_iff_ne_zero hE v).mpr hv
      rw [kernelToCokernel_def, hk.eq_of_src (kernel.ι v) 0, zero_comp]

/-- Both outer subquotients `cokernel (kernelCompι u v)` and `cokernel (imageCompι u v)` vanish
simultaneously for endomorphisms `u, v : E ⟶ E` of a heart-level `k`-point-like object if and only
if `(u = 0 ↔ v = 0)`. -/
theorem heartPointLike_end_subquotients_isZero_iff {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E)) (u v : E ⟶ E) :
    (IsZero (cokernel (kernelCompι u v)) ∧ IsZero (cokernel (imageCompι u v))) ↔
      (u = 0 ↔ v = 0) :=
  (isIso_kernelToCokernel_iff_isZero_subquotients u v).symm.trans
    (heartPointLike_end_kernelToCokernel_isIso_iff hE u v)

/-- For composable endomorphisms `u, v : E ⟶ E` of a heart-level `k`-point-like object with
`u ≫ v = 0`, the short complex `E ⟶ E ⟶ E` is exact if and only if `u ≠ 0 ∨ v ≠ 0`. -/
theorem heartPointLike_end_comp_exact_shortComplex_iff {E : A}
    (hE : IsPointLike k ((DerivedCategory.singleFunctor A 0).obj E))
    {u v : E ⟶ E} (h : u ≫ v = 0) :
    (ShortComplex.mk u v h).Exact ↔ (u ≠ 0 ∨ v ≠ 0) :=
  (kernelComp_exact_of_comp_eq_zero h).2.2.2.2.trans
    (heartPointLike_end_kernelToCokernel_eq_zero_iff hE u v)

end HeartPointLikeCompositionDichotomy

/-! ### 5. Concrete Skyscraper Module and Pontryagin Convolution Witnesses -/

section ConcreteSkyscraperWitnesses

private theorem ker_aeval_zero_rat :
    RingHom.ker (Polynomial.aeval (0 : ℚ) : Polynomial ℚ →ₐ[ℚ] ℚ) =
      Ideal.span {(Polynomial.X : ℚ[X])} := by
  ext p
  rw [RingHom.mem_ker, Polynomial.coe_aeval_eq_eval, Ideal.mem_span_singleton,
    ← Polynomial.IsRoot.def]
  simpa only [map_zero, sub_zero] using (Polynomial.dvd_iff_isRoot (a := (0 : ℚ))).symm

/-- The canonical self-extension middle object `ℚ[X]/(X²)` over `Polynomial ℚ`. -/
@[expose] noncomputable def affineOriginSelfExtMid : ModuleCat.{0} (Polynomial ℚ) :=
  ModuleCat.of (Polynomial ℚ) (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2})

/-- Inclusion `S₀ ⟶ ℚ[X]/(X²)` given by multiplication by `X`. -/
noncomputable def affineOriginSelfExtIn :
    ModuleCat.affinePointSkyscraper (Polynomial.aeval (0 : ℚ)) ⟶ affineOriginSelfExtMid :=
  let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
  let I₂ : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}
  ModuleCat.ofHom <| Submodule.liftQ (RingHom.ker x₀)
    ((Submodule.mkQ I₂).comp (LinearMap.mulLeft ℚ[X] Polynomial.X)) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (ker_aeval_zero_rat ▸ hp)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.mulLeft_apply,
        ← mul_assoc, ← sq, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

/-- Quotient projection `ℚ[X]/(X²) ⟶ S₀`. -/
noncomputable def affineOriginSelfExtOut :
    affineOriginSelfExtMid ⟶ ModuleCat.affinePointSkyscraper (Polynomial.aeval (0 : ℚ)) :=
  let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
  let I₂ : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}
  have hle : I₂ ≤ RingHom.ker x₀ :=
    ker_aeval_zero_rat ▸ Ideal.span_singleton_le_span_singleton.mpr ⟨Polynomial.X, sq Polynomial.X⟩
  ModuleCat.ofHom (Submodule.factor hle)

/-- Composition vanishing for the canonical self-extension `0 ⟶ S₀ ⟶ ℚ[X]/(X²) ⟶ S₀ ⟶ 0`. -/
@[reassoc (attr := simp), grind =]
theorem affineOriginSelfExtIn_comp_out :
    affineOriginSelfExtIn ≫ affineOriginSelfExtOut = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun q ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (ker_aeval_zero_rat ▸ Ideal.mem_span_singleton.mpr (dvd_mul_right Polynomial.X p))

/-- Exactness of the canonical self-extension `0 ⟶ S₀ ⟶ ℚ[X]/(X²) ⟶ S₀ ⟶ 0` over `ℚ[X]`. -/
theorem affineOriginSelfExt_shortExact :
    (ShortComplex.mk affineOriginSelfExtIn affineOriginSelfExtOut
      affineOriginSelfExtIn_comp_out).ShortExact := by
  let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
  let I₂ : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}
  have hle : I₂ ≤ RingHom.ker x₀ :=
    ker_aeval_zero_rat ▸ Ideal.span_singleton_le_span_singleton.mpr ⟨Polynomial.X, sq Polynomial.X⟩
  have hinj : Function.Injective affineOriginSelfExtIn := by
    intro a b hab
    rw [← sub_eq_zero, ← map_sub] at hab
    rw [← sub_eq_zero]
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (a - b)
    rw [← hp] at hab ⊢
    change Ideal.Quotient.mk I₂ (Polynomial.X * p) = 0 at hab
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, sq] at hab
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker_aeval_zero_rat ▸
      Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hab))
  have hexact :
      LinearMap.range affineOriginSelfExtIn.hom = LinearMap.ker affineOriginSelfExtOut.hom := by
    ext q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (∃ a, affineOriginSelfExtIn.hom a = Ideal.Quotient.mk I₂ p) ↔
      Ideal.Quotient.mk (RingHom.ker x₀) p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hmem := ker_aeval_zero_rat ▸ hle (Ideal.Quotient.eq.mp ha)
      exact ker_aeval_zero_rat ▸ Ideal.mem_span_singleton.mpr
        ((dvd_sub_right (dvd_mul_right Polynomial.X r)).mp (Ideal.mem_span_singleton.mp hmem))
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp (ker_aeval_zero_rat ▸ hp)
      exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  exact
    { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hexact
      mono_f := (ModuleCat.mono_iff_injective _).mpr hinj
      epi_g := (ModuleCat.epi_iff_surjective _).mpr fun q ↦
        let ⟨p, hp⟩ := Ideal.Quotient.mk_surjective q
        ⟨Ideal.Quotient.mk I₂ p, hp⟩ }

private theorem affineOriginSelfExt_singleδ_ne_zero
    [HasDerivedCategory.{w} (ModuleCat.{0} (Polynomial ℚ))] :
    affineOriginSelfExt_shortExact.singleδ ≠ 0 := by
  let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
  let I₂ : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}
  intro h0
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ affineOriginSelfExt_shortExact.singleTriangle
    affineOriginSelfExt_shortExact.singleTriangle_distinguished (𝟙 _)
    (by rw [Category.id_comp]; exact h0)
  obtain ⟨sec, rfl⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective s
  have hid : sec ≫ affineOriginSelfExtOut = 𝟙 _ :=
    (DerivedCategory.singleFunctor _ 0).map_injective
      (by simpa [← Functor.map_comp] using hs.symm)
  let oneQ : ℚ[X] ⧸ RingHom.ker x₀ := Ideal.Quotient.mk _ 1
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (sec.hom oneQ)
  have hsec1 : affineOriginSelfExtOut.hom (sec.hom oneQ) = oneQ :=
    congrArg (fun h : ModuleCat.affinePointSkyscraper x₀ ⟶
      ModuleCat.affinePointSkyscraper x₀ ↦ h.hom oneQ) hid
  rw [← hq] at hsec1
  have hq1 := Ideal.mem_span_singleton.mp (ker_aeval_zero_rat ▸ Ideal.Quotient.eq.mp hsec1)
  have ht1 : (Polynomial.X : ℚ[X]) • oneQ = 0 := by
    change Ideal.Quotient.mk (RingHom.ker x₀) (Polynomial.X * 1) = 0
    rw [mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (ker_aeval_zero_rat ▸ Ideal.mem_span_singleton_self Polynomial.X)
  have hts : Ideal.Quotient.mk I₂ (Polynomial.X * q) = 0 :=
    (congrArg ((Polynomial.X : ℚ[X]) • ·) hq).trans <|
      (sec.hom.map_smul Polynomial.X oneQ).symm.trans
        ((congrArg sec.hom ht1).trans sec.hom.map_zero)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, sq] at hts
  obtain ⟨r, hr⟩ := (dvd_sub_right ((mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hts)).mp hq1
  simpa using congrArg (Polynomial.eval 0) hr

/-- The self-extension `0 ⟶ S₀ ⟶ ℚ[X]/(X²) ⟶ S₀ ⟶ 0` does not split (`affineOriginSelfExtOut`
is not a split epimorphism, and its connecting class `singleδ` in `D(Mod-ℚ[X])` is nonzero). -/
theorem affineOriginSelfExt_not_split :
    let := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
    ¬ IsSplitEpi affineOriginSelfExtOut ∧
      affineOriginSelfExt_shortExact.singleδ ≠ 0 := by
  let := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
  refine ⟨fun hSplit ↦ affineOriginSelfExt_singleδ_ne_zero (by
    have hTri : IsSplitEpi ((DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).map
        affineOriginSelfExtOut) :=
      ⟨⟨(DerivedCategory.singleFunctor _ 0).map (section_ affineOriginSelfExtOut), by
        rw [← Functor.map_comp, IsSplitEpi.id, CategoryTheory.Functor.map_id]⟩⟩
    have hComp := comp_distTriang_mor_zero₂₃ _
      affineOriginSelfExt_shortExact.singleTriangle_distinguished
    dsimp [ShortComplex.ShortExact.singleTriangle] at hComp
    rw [← cancel_epi ((DerivedCategory.singleFunctor _ 0).map affineOriginSelfExtOut), hComp,
      comp_zero]), affineOriginSelfExt_singleδ_ne_zero⟩

/-- Concrete non-degenerate unification witness over `𝔸¹_ℚ = Spec ℚ[X]` at the origin
`x₀ := Polynomial.aeval (0 : ℚ)`:
* `S₀ := ModuleCat.affinePointSkyscraper x₀` is nonzero and `IsPointLike ℚ` in `D(Mod-ℚ[X])`;
* the Pontryagin convolution `F` satisfies `Nontrivial ((F.obj S₀).obj S₀)` and
  `Nonempty (F ≅ F.flip)`;
* on the non-split self-extension `0 ⟶ S₀ --u--> ℚ[X]/(X²) --v--> S₀ ⟶ 0`, `(kernelCompMap u v,
  kernelToCokernel u v)` is exact, `u ≫ v = 0`, `Mono u`, `Epi v`, `¬ IsZero (kernel (u ≫ v))`, and
  `¬ IsZero (cokernel (u ≫ v))`;
* on `End S₀`, `kernelToCokernel 0 0` is an isomorphism while `kernelToCokernel (𝟙 S₀) 0` is not. -/
private theorem skyscraperAbelian_kernelConv_witness :
    let := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
    let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
    let S₀ : ModuleCat.{0} (Polynomial ℚ) := ModuleCat.affinePointSkyscraper x₀
    let F := AlgebraicGeometry.pontryaginConvolution
      (𝟭 (ModuleCat.{0} (Polynomial ℚ)))
      (𝟭 (ModuleCat.{0} (Polynomial ℚ)))
      (𝟭 (ModuleCat.{0} (Polynomial ℚ)))
    let u : S₀ ⟶ affineOriginSelfExtMid := affineOriginSelfExtIn
    let v : affineOriginSelfExtMid ⟶ S₀ := affineOriginSelfExtOut
    ¬ IsZero S₀ ∧
      Nontrivial ((F.obj S₀).obj S₀) ∧
      Nonempty (F ≅ F.flip) ∧
      IsPointLike ℚ (ModuleCat.affinePointSkyscraperComplex x₀) ∧
      u ≫ v = 0 ∧
      Mono u ∧
      Epi v ∧
      ¬ IsSplitEpi v ∧
      (ShortComplex.mk (kernelCompMap u v) (kernelToCokernel u v)
        (kernelCompMap_kernelToCokernel u v)).Exact ∧
      ¬ IsZero (kernel (u ≫ v)) ∧
      ¬ IsZero (cokernel (u ≫ v)) ∧
      IsIso (kernelToCokernel (0 : S₀ ⟶ S₀) (0 : S₀ ⟶ S₀)) ∧
      ¬ IsIso (kernelToCokernel (𝟙 S₀) (0 : S₀ ⟶ S₀)) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
  let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
  let S₀ : ModuleCat.{0} (Polynomial ℚ) := ModuleCat.affinePointSkyscraper x₀
  let F := AlgebraicGeometry.pontryaginConvolution
    (𝟭 (ModuleCat.{0} (Polynomial ℚ)))
    (𝟭 (ModuleCat.{0} (Polynomial ℚ)))
    (𝟭 (ModuleCat.{0} (Polynomial ℚ)))
  let u : S₀ ⟶ affineOriginSelfExtMid := affineOriginSelfExtIn
  let v : affineOriginSelfExtMid ⟶ S₀ := affineOriginSelfExtOut
  have hPL : IsPointLike ℚ (ModuleCat.affinePointSkyscraperComplex x₀) :=
    DerivedCategory.isPointLike_affinePointSkyscraperComplex x₀
  have hPL0 :
      IsPointLike ℚ ((DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).obj S₀) :=
    hPL
  have hS0 : ¬ IsZero S₀ := heartPointLike_not_isZero ℚ hPL0
  have hNontriv : Nontrivial ((F.obj S₀).obj S₀) := by
    let R := Polynomial ℚ
    let Q₀ := R ⧸ RingHom.ker x₀
    let mulQ : Q₀ ⊗[R] Q₀ →ₗ[R] Q₀ := LinearMap.mul' R Q₀
    have h1ne0 : (1 : Q₀) ≠ 0 := by
      intro h1
      have hmem : (1 : R) ∈ RingHom.ker x₀ := Ideal.Quotient.eq_zero_iff_mem.mp h1
      have h10 : (1 : ℚ) = 0 := by simpa using RingHom.mem_ker.mp hmem
      exact one_ne_zero h10
    have htne0 : (1 : Q₀) ⊗ₜ[R] (1 : Q₀) ≠ 0 := fun h0 ↦ h1ne0 <| by
      have hmul := congrArg mulQ h0
      simpa [mulQ] using hmul
    exact ⟨⟨(1 : Q₀) ⊗ₜ[R] (1 : Q₀), 0, htne0⟩⟩
  have hFlip : Nonempty (F ≅ F.flip) :=
    ⟨AlgebraicGeometry.pontryaginConvolutionCommIso (𝟭 _) (𝟭 _) (𝟭 _) (𝟭 _)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)⟩
  have hSE := affineOriginSelfExt_shortExact
  have huv : u ≫ v = 0 := affineOriginSelfExtIn_comp_out
  have hMonoU : Mono u := hSE.mono_f
  have hEpiV : Epi v := hSE.epi_g
  have hNotSplit : ¬ IsSplitEpi v := affineOriginSelfExt_not_split.1
  have hExact := (kernelCompMap_kernelToCokernel_exact u v).2.1
  have hKerNZ : ¬ IsZero (kernel (u ≫ v)) :=
    fun hz ↦ hS0 (hz.of_iso (kernelIsoOfCompEqZero huv).symm)
  have hCokNZ : ¬ IsZero (cokernel (u ≫ v)) :=
    fun hz ↦ hS0 (hz.of_iso (cokernelIsoOfCompEqZero huv).symm)
  have hIso00 : IsIso (kernelToCokernel (0 : S₀ ⟶ S₀) (0 : S₀ ⟶ S₀)) :=
    kernelToCokernel_zero_zero_isIso rfl rfl
  have hNotIso10 : ¬ IsIso (kernelToCokernel (𝟙 S₀) (0 : S₀ ⟶ S₀)) := by
    rw [heartPointLike_end_kernelToCokernel_isIso_iff hPL0]
    intro hiff
    exact hS0 ((IsZero.iff_id_eq_zero S₀).mpr (hiff.mpr rfl))
  exact ⟨hS0, hNontriv, hFlip, hPL, huv, hMonoU, hEpiV, hNotSplit, hExact, hKerNZ, hCokNZ,
    hIso00, hNotIso10⟩

/-- Sharpness counterexample on `S₀ ⊞ S₀`: unlike heart-level point-like objects, the direct sum
`S₀ ⊞ S₀` is not point-like (and not indecomposable), admits a nonzero non-isomorphism projection
`p₁ := biprod.fst ≫ biprod.inl` violating `f = 0 ∨ IsIso f`, and yields a nonzero
non-isomorphism `kernelToCokernel p₁ 0` violating `kernelToCokernel u v = 0 ∨ IsIso _`. -/
theorem biproductSkyscraper_end_dichotomy_sharpness :
    let := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
    let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
    let S₀ : ModuleCat.{0} (Polynomial ℚ) := ModuleCat.affinePointSkyscraper x₀
    let B : ModuleCat.{0} (Polynomial ℚ) := S₀ ⊞ S₀
    let p₁ : B ⟶ B := biprod.fst ≫ biprod.inl
    ¬ IsPointLike ℚ ((DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).obj B) ∧
      ¬ Indecomposable B ∧
      p₁ ≠ 0 ∧
      ¬ IsIso p₁ ∧
      kernelToCokernel p₁ (0 : B ⟶ B) ≠ 0 ∧
      ¬ IsIso (kernelToCokernel p₁ (0 : B ⟶ B)) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} (Polynomial ℚ))
  let x₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (0 : ℚ)
  let S₀ : ModuleCat.{0} (Polynomial ℚ) := ModuleCat.affinePointSkyscraper x₀
  let B : ModuleCat.{0} (Polynomial ℚ) := S₀ ⊞ S₀
  let p₁ : B ⟶ B := biprod.fst ≫ biprod.inl
  have hS0 : ¬ IsZero S₀ :=
    heartPointLike_not_isZero ℚ (DerivedCategory.isPointLike_affinePointSkyscraperComplex x₀)
  have hp1_idem : p₁ ≫ p₁ = p₁ := by
    simp only [p₁, Category.assoc, biprod.inl_fst_assoc]
  have hp1_ne_zero : p₁ ≠ 0 := fun h0 ↦ hS0 <| by
    rw [IsZero.iff_id_eq_zero]
    have h1 := congrArg (fun g : B ⟶ B ↦ biprod.inl ≫ g ≫ biprod.fst) h0
    simpa [p₁] using h1
  have hp1_ne_id : p₁ ≠ 𝟙 B := fun hid ↦ hS0 <| by
    rw [IsZero.iff_id_eq_zero]
    have h1 := congrArg (fun g : B ⟶ B ↦ biprod.inr ≫ g ≫ biprod.snd) hid
    simpa [p₁, B] using h1.symm
  have hNotPL : ¬ IsPointLike ℚ
      ((DerivedCategory.singleFunctor (ModuleCat.{0} (Polynomial ℚ)) 0).obj B) :=
    heartPointLike_not_isPointLike_biprod_self ℚ S₀
  have hNotIndec : ¬ Indecomposable B := fun hIndec ↦ by
    rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hIndec hp1_idem with h0 | hid
    · exact hp1_ne_zero h0
    · exact hp1_ne_id hid
  have hp1_not_iso : ¬ IsIso p₁ := fun _ ↦
    hp1_ne_id (by rw [← cancel_mono p₁, hp1_idem, Category.id_comp])
  have hNotEpi : ¬ Epi p₁ := fun _ ↦ hS0 <| by
    rw [IsZero.iff_id_eq_zero]
    have h0 : p₁ ≫ biprod.snd = 0 := by simp [p₁]
    have h1 : (biprod.snd : B ⟶ S₀) = 0 := (cancel_epi p₁).mp (by simpa using h0)
    simpa using congrArg (fun g : B ⟶ S₀ ↦ biprod.inr ≫ g) h1
  have hk_ne_zero : kernelToCokernel p₁ (0 : B ⟶ B) ≠ 0 := fun h0 ↦ hNotEpi <| by
    have : IsIso (kernel.ι (0 : B ⟶ B)) := isIso_kernel_ι_zero
    have hc0 : cokernel.π p₁ = 0 := by
      rw [← cancel_epi (kernel.ι (0 : B ⟶ B)), ← kernelToCokernel_def, h0, comp_zero]
    exact epi_of_cokernel_π_eq_zero p₁ hc0
  have hk_not_iso : ¬ IsIso (kernelToCokernel p₁ (0 : B ⟶ B)) := fun hiso ↦ hp1_ne_zero <| by
    have : IsIso (kernel.ι (0 : B ⟶ B)) := isIso_kernel_ι_zero
    have heq : cokernel.π p₁ = inv (kernel.ι (0 : B ⟶ B)) ≫ kernelToCokernel p₁ (0 : B ⟶ B) := by
      rw [kernelToCokernel_def, IsIso.inv_hom_id_assoc]
    have : IsIso (cokernel.π p₁) := heq ▸ IsIso.comp_isIso
    rw [← cancel_mono (cokernel.π p₁), cokernel.condition, zero_comp]
  exact ⟨hNotPL, hNotIndec, hp1_ne_zero, hp1_not_iso, hk_ne_zero, hk_not_iso⟩

end ConcreteSkyscraperWitnesses

end PaperLib.CategoryTheory.Linear
