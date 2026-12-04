/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Smoothness of Laurent Polynomial Algebras

For any commutative ring `R`, the univariate Laurent polynomial algebra `LaurentPolynomial R`
is the principal localization of `Polynomial R` away from `Polynomial.X`. Consequently,
`LaurentPolynomial R` is standard smooth of relative dimension `1` (and in particular smooth)
over `R`, and for any smooth `R`-algebra `A`, `LaurentPolynomial A` is smooth over `R`.

## Main declarations

* `PaperLib.isStandardSmoothOfRelativeDimension_laurentPolynomial`: `LaurentPolynomial R` is
  standard smooth of relative dimension `1` over `R`.
* `PaperLib.isStandardSmooth_laurentPolynomial`: `LaurentPolynomial R` is standard smooth over `R`.
* `PaperLib.smooth_laurentPolynomial`: `LaurentPolynomial R` is smooth over `R`.
* `PaperLib.smooth_laurentPolynomial_of_smooth`: for any smooth `R`-algebra `A`,
  `LaurentPolynomial A` is smooth over `R`.
* `PaperLib.instSmoothLaurentPolynomial`: scoped `Algebra.Smooth R (LaurentPolynomial A)`
  instance under `open scoped PaperLib`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des
  schémas et des morphismes de schémas, Quatrième partie*, Publ. Math. IHÉS **32** (1967),
  DOI: `10.1007/bf02732123`.
* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Springer-Verlag, Berlin, 1990, DOI: `10.1007/978-3-642-51438-8`.
-/

public section

namespace PaperLib

universe u v

/-- For any commutative ring `R`, `LaurentPolynomial R` is standard smooth of relative dimension `1`
over `R`, realized as the localization of `Polynomial R` away from `Polynomial.X`. -/
theorem isStandardSmoothOfRelativeDimension_laurentPolynomial (R : Type u) [CommRing R] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R (LaurentPolynomial R) := by
  have hpoly : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (MvPolynomial.uniqueAlgEquiv R (Fin 1))
  have hloc : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial R) (LaurentPolynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (Polynomial.X : Polynomial R)
  have htower : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
        Polynomial.toLaurent_C, ← LaurentPolynomial.C_eq_algebraMap]
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := 1) (m := 0)
    R (Polynomial R) (LaurentPolynomial R)

/-- For any commutative ring `R`, `LaurentPolynomial R` is standard smooth over `R`. -/
theorem isStandardSmooth_laurentPolynomial (R : Type u) [CommRing R] :
    Algebra.IsStandardSmooth R (LaurentPolynomial R) :=
  (isStandardSmoothOfRelativeDimension_laurentPolynomial R).isStandardSmooth

/-- For any commutative ring `R`, `LaurentPolynomial R` is smooth over `R`. -/
theorem smooth_laurentPolynomial (R : Type u) [CommRing R] :
    Algebra.Smooth R (LaurentPolynomial R) := by
  let _ : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
        Polynomial.toLaurent_C, ← LaurentPolynomial.C_eq_algebraMap]
  have hloc : Algebra.Smooth (Polynomial R) (LaurentPolynomial R) :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial R)
  have hpoly : Algebra.Smooth R (Polynomial R) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp R (Polynomial R) (LaurentPolynomial R)

/-- If `A` is a smooth `R`-algebra, then `LaurentPolynomial A` is smooth over `R`. -/
theorem smooth_laurentPolynomial_of_smooth (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] :
    Algebra.Smooth R (LaurentPolynomial A) := by
  have hA : Algebra.Smooth A (LaurentPolynomial A) := smooth_laurentPolynomial A
  exact Algebra.Smooth.comp R A (LaurentPolynomial A)

/-- Scoped smoothness instance for `LaurentPolynomial A` over `R` when `A` is smooth over `R`. -/
scoped instance instSmoothLaurentPolynomial (R : Type u) (A : Type v) [CommRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] :
    Algebra.Smooth R (LaurentPolynomial A) :=
  smooth_laurentPolynomial_of_smooth R A

end PaperLib
