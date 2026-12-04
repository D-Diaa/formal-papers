module

public import PaperLib.Algebra.Algebra.CyclicQuotient
public import PaperLib.RingTheory.Homological.HochschildCohomology.BimoduleCohomology
public import PaperLib.RingTheory.CyclicCohomology.ConnesPeriodicity
public import TauCeti.RingTheory.CyclicCohomology.Derivation
public import TauCeti.RingTheory.CyclicCohomology.ExactSequence
public import TauCeti.RingTheory.CyclicCohomology.OddPairing.Invariance
public import TauCeti.RingTheory.CyclicCohomology.Reduced
public import TauCeti.RingTheory.HochschildCohomology.Dual

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Idempotent
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RingTheory.CyclicCohomology.EvenPairing.Invariance

/-!
# Hochschild, Dual-Bimodule, Reduced, and Connes SBI Cyclic Bicomplex Bridge

This module unifies the cohomological bridges connecting algebraic Hochschild cohomology with
coefficients in a bimodule, the scalar Hochschild complex with dual-bimodule coefficients, the
cyclic quotient `A ⧸ [A, A]_R`, trace-derivation cyclic `1`-cocycles, reduced cyclic cohomology,
Connes' low-degree `I–B–S` sequence in the cyclic bicomplex, and conjugation/homotopy/Morita
invariance of Connes' even and odd cyclic pairings.

## Main declarations

* `RingTheory.CyclicBicomplexInterop.dualBimoduleCocycle_equiv_hochschild`,
  `RingTheory.CyclicBicomplexInterop.dualBimoduleCohomologyEquivHochschild`,
  `RingTheory.CyclicBicomplexInterop.dualBimoduleCohomologyZeroEquiv`:
  canonical isomorphisms between
  `PaperLib.HochschildCohomology.BimoduleCohomology R A (A →ₗ[R] M) n`
  (under `TauCeti.DualBimodule`) and `TauCeti.hochschildCohomology R A M n`.
* `RingTheory.CyclicBicomplexInterop.traceZeroCocycle_of_commutatorVanishing`,
  `RingTheory.CyclicBicomplexInterop.cyclicCohomologyZeroEquivCyclicQuotientHom`,
  `RingTheory.CyclicBicomplexInterop.traceDerivationCocycleOfCommutatorVanishing`:
  identification of cyclic `0`-cocycles and `HC⁰(A; M)` with linear functionals on
  `TauCeti.cyclicQuotient R A`, plus annihilation of inner derivations on `HC¹(A; M)`.
* `RingTheory.CyclicBicomplexInterop.reducedCyclicToTotal`,
  `RingTheory.CyclicBicomplexInterop.reducedCyclic_bicomplex_embedding`:
  embedding of `TauCeti.reducedCyclicCochainComplex` into `TauCeti.cyclicTotalComplex`,
  annihilation by scalar restriction, and bicomplex quasi-isomorphism kernel compatibility.
* `RingTheory.CyclicBicomplexInterop.connesPeriodicity_lowDegree_exact`,
  `RingTheory.CyclicBicomplexInterop.lowDegree_bicomplex_comparison`:
  low-degree Connes `I–B–S` exactness over any commutative ring with `IsUnit (2 : R)` and
  comparison with total bicomplex cohomology operators.
* `RingTheory.CyclicBicomplexInterop.cyclicCupPairing_idempotent_invariance`,
  `RingTheory.CyclicBicomplexInterop.cyclicCupPairing_matrix_morita_invariance`,
  `RingTheory.CyclicBicomplexInterop.cyclicOddPairing_conj_elementary_invariance`:
  periodicity, unit conjugation, polynomial homotopy, matrix Morita, and elementary-subgroup
  invariance of Connes' even and odd cyclic pairings.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press, 1994, Chapter III.
* J.-L. Loday, *Cyclic Homology*, Grundlehren math. Wiss. 301, Springer, 1992.
-/

public section

noncomputable section

namespace RingTheory.CyclicBicomplexInterop

open CategoryTheory MulOpposite TauCeti PaperLib.HochschildCohomology
open scoped BigOperators Polynomial

universe w u v u' v'

/-! ### Dual-Bimodule ↔ Scalar Hochschild Bridge -/

section DualBimoduleBridge

open scoped TauCeti.DualBimodule

variable (R : Type w) (A : Type u) (M : Type v) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Canonical `R`-linear isomorphism identifying Hochschild `n`-cocycles with coefficients in the
dual bimodule `A →ₗ[R] M` with scalar Hochschild `n`-cocycles `hochschildCocycles R A M n`. -/
@[nolint defsWithUnderscore]
def dualBimoduleCocycle_equiv_hochschild (n : ℕ) :
    BimoduleCocycles R A (A →ₗ[R] M) n ≃ₗ[R] hochschildCocycles R A M n :=
  LinearEquiv.ofSubmodules
    (multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm
    (BimoduleCocycles R A (A →ₗ[R] M) n)
    (hochschildCocycles R A M n) (by
      ext φ
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_bimoduleCocycles_iff,
        mem_hochschildCocycles_iff]
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        rw [hochschildCoboundary_multilinearCurryFirstEquiv_symm, hψ, map_zero]
      · intro hφ
        refine ⟨multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M φ, ?_,
          (multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm_apply_apply φ⟩
        rw [← multilinearCurryFirstEquiv_hochschildCoboundary, hφ, map_zero])

variable {R A M}

/-- Applying `dualBimoduleCocycle_equiv_hochschild` uncurries the first argument. -/
@[simp]
theorem dualBimoduleCocycle_equiv_hochschild_apply {n : ℕ}
    (ψ : BimoduleCocycles R A (A →ₗ[R] M) n) :
    (dualBimoduleCocycle_equiv_hochschild R A M n ψ :
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) =
      (multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm ψ.1 := by
  rw [dualBimoduleCocycle_equiv_hochschild, LinearEquiv.ofSubmodules_apply]

/-- Applying `(dualBimoduleCocycle_equiv_hochschild).symm` curries the first argument. -/
@[simp]
theorem dualBimoduleCocycle_equiv_hochschild_symm_apply {n : ℕ}
    (φ : hochschildCocycles R A M n) :
    ((dualBimoduleCocycle_equiv_hochschild R A M n).symm φ :
        MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (A →ₗ[R] M)) =
      multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M φ.1 := by
  rw [dualBimoduleCocycle_equiv_hochschild, LinearEquiv.ofSubmodules_symm_apply]
  rfl

variable (R A M)

/-- Currying identifies the dual-bimodule coboundaries with scalar Hochschild coboundaries. -/
def dualBimoduleCoboundariesEquivHochschild (n : ℕ) :
    BimoduleCoboundaries R A (A →ₗ[R] M) n ≃ₗ[R] hochschildCoboundaries R A M n :=
  LinearEquiv.ofSubmodules
    (multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm
    (BimoduleCoboundaries R A (A →ₗ[R] M) n)
    (hochschildCoboundaries R A M n) (by
      cases n with
      | zero => simp
      | succ n =>
        ext φ
        simp only [Submodule.mem_map, LinearEquiv.coe_coe,
          mem_bimoduleCoboundaries_succ_iff, mem_hochschildCoboundaries_succ_iff]
        constructor
        · rintro ⟨ψ, ⟨χ, rfl⟩, rfl⟩
          exact ⟨(multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm χ,
            hochschildCoboundary_multilinearCurryFirstEquiv_symm χ⟩
        · rintro ⟨χ, rfl⟩
          refine ⟨hochschildBimoduleCoboundary R A (A →ₗ[R] M) n
              (multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M χ),
            ⟨_, rfl⟩, ?_⟩
          rw [← multilinearCurryFirstEquiv_hochschildCoboundary,
            LinearEquiv.symm_apply_apply])

variable {R A M}

/-- Dual-bimodule coboundary membership agrees with scalar Hochschild coboundary membership under
uncurrying. -/
theorem mem_bimoduleCoboundaries_dual_iff {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (A →ₗ[R] M)) :
    ψ ∈ BimoduleCoboundaries R A (A →ₗ[R] M) n ↔
      (multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm ψ ∈
        hochschildCoboundaries R A M n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [mem_bimoduleCoboundaries_succ_iff, mem_hochschildCoboundaries_succ_iff]
    constructor
    · rintro ⟨χ, rfl⟩
      exact ⟨(multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm χ,
        hochschildCoboundary_multilinearCurryFirstEquiv_symm χ⟩
    · rintro ⟨χ, hχ⟩
      refine ⟨multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M χ, ?_⟩
      rw [← multilinearCurryFirstEquiv_hochschildCoboundary, hχ,
        LinearEquiv.apply_symm_apply]

variable (R A M)

/-- Canonical isomorphism of cochain complexes `BimoduleComplex R A (A →ₗ[R] M) ≅
hochschildCochainComplex R A M` induced by `TauCeti.multilinearCurryFirstEquiv`. -/
def dualBimoduleComplexIso :
    BimoduleComplex R A (A →ₗ[R] M) ≅ hochschildCochainComplex R A M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (bimoduleComplexXIso R A (A →ₗ[R] M) n) ≪≫
      ((multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm.toModuleIso) ≪≫
      (hochschildCochainComplexXIso R A M n).symm)
    (fun n m hnm ↦ by
      obtain rfl : n + 1 = m := hnm
      refine ModuleCat.hom_ext (LinearMap.ext fun ψ ↦ ?_)
      apply (ModuleCat.mono_iff_injective (hochschildCochainComplexXIso R A M (n + 1)).hom).1
        inferInstance
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.trans_hom, Iso.symm_hom,
        LinearEquiv.toModuleIso_hom, hochschildCochainComplex_d_apply, Iso.inv_hom_id_apply,
        ModuleCat.hom_ofHom, LinearEquiv.coe_coe]
      rw [bimoduleComplex_d_apply]
      exact hochschildCoboundary_multilinearCurryFirstEquiv_symm _)

/-- Component formula for `dualBimoduleComplexIso`. -/
@[reassoc, elementwise]
theorem dualBimoduleComplexIso_hom_f (n : ℕ) :
    (dualBimoduleComplexIso R A M).hom.f n ≫ (hochschildCochainComplexXIso R A M n).hom =
      (bimoduleComplexXIso R A (A →ₗ[R] M) n).hom ≫
        ModuleCat.ofHom
          (multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ A) M).symm.toLinearMap := by
  simp [dualBimoduleComplexIso]

private def dualBimoduleCohomologyToHochschild (n : ℕ) :
    BimoduleCohomology R A (A →ₗ[R] M) n →ₗ[R] hochschildCohomology R A M n :=
  BimoduleCohomology.desc n
    ((hochschildCohomology.mk R A M n) ∘ₗ
      (dualBimoduleCocycle_equiv_hochschild R A M n).toLinearMap)
    fun ψ hψ ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hochschildCohomology.mk_eq_zero_iff,
        dualBimoduleCocycle_equiv_hochschild_apply]
      exact (mem_bimoduleCoboundaries_dual_iff ψ.1).1 hψ

private def hochschildToDualBimoduleCohomology (n : ℕ) :
    hochschildCohomology R A M n →ₗ[R] BimoduleCohomology R A (A →ₗ[R] M) n :=
  hochschildCohomology.desc n
    ((BimoduleCohomology.mk R A (A →ₗ[R] M) n) ∘ₗ
      (dualBimoduleCocycle_equiv_hochschild R A M n).symm.toLinearMap)
    fun φ hφ ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, BimoduleCohomology.mk_eq_zero_iff,
        dualBimoduleCocycle_equiv_hochschild_symm_apply, mem_bimoduleCoboundaries_dual_iff,
        LinearEquiv.symm_apply_apply]
      exact hφ

/-- Canonical `R`-linear isomorphism `HHⁿ(A, Hom_R(A, M)) ≃ₗ[R] hochschildCohomology R A M n`
between bimodule Hochschild cohomology with dual-bimodule coefficients and scalar Hochschild
cohomology. -/
def dualBimoduleCohomologyEquivHochschild (n : ℕ) :
    BimoduleCohomology R A (A →ₗ[R] M) n ≃ₗ[R] hochschildCohomology R A M n :=
  LinearEquiv.ofLinearMap
    (dualBimoduleCohomologyToHochschild R A M n)
    (hochschildToDualBimoduleCohomology R A M n)
    (hochschildCohomology.linearMap_ext (LinearMap.ext fun φ ↦ by
      simp [dualBimoduleCohomologyToHochschild, hochschildToDualBimoduleCohomology]))
    (BimoduleCohomology.linearMap_ext (LinearMap.ext fun ψ ↦ by
      simp [dualBimoduleCohomologyToHochschild, hochschildToDualBimoduleCohomology]))

/-- Evaluating `dualBimoduleCohomologyEquivHochschild` on a cocycle class sends it to the class
of the uncurried cocycle. -/
@[simp]
theorem dualBimoduleCohomologyEquivHochschild_mk (n : ℕ)
    (ψ : BimoduleCocycles R A (A →ₗ[R] M) n) :
    dualBimoduleCohomologyEquivHochschild R A M n
        (BimoduleCohomology.mk R A (A →ₗ[R] M) n ψ) =
      hochschildCohomology.mk R A M n (dualBimoduleCocycle_equiv_hochschild R A M n ψ) :=
  BimoduleCohomology.desc_mk n _ _ ψ

/-- Evaluating `(dualBimoduleCohomologyEquivHochschild).symm` on a scalar cocycle class sends it
to the class of the curried dual-bimodule cocycle. -/
@[simp]
theorem dualBimoduleCohomologyEquivHochschild_symm_mk (n : ℕ)
    (φ : hochschildCocycles R A M n) :
    (dualBimoduleCohomologyEquivHochschild R A M n).symm
        (hochschildCohomology.mk R A M n φ) =
      BimoduleCohomology.mk R A (A →ₗ[R] M) n
        ((dualBimoduleCocycle_equiv_hochschild R A M n).symm φ) :=
  hochschildCohomology.desc_mk n _ _ φ

end DualBimoduleBridge

/-! ### Traces, Commutators, `cyclicQuotient`, and Derivation Cyclic 1-Cocycles -/

section TraceAndQuotient

variable (R : Type w) (A : Type u) (M : Type v) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]

/-- Construct a cyclic `0`-cocycle from an `R`-linear map `τ : A →ₗ[R] M` whose kernel contains
`TauCeti.commutatorSubmodule R A`. -/
@[nolint defsWithUnderscore]
def traceZeroCocycle_of_commutatorVanishing (τ : A →ₗ[R] M)
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) : cyclicCocycles R A M 0 :=
  ⟨⟨MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1) τ, by simp⟩, by
    rw [mem_cyclicCocycles_zero_iff]
    intro x y
    simpa using (commutatorSubmodule_le_ker_iff τ).1 hτ x y⟩

variable {R A M}

/-- Pointwise evaluation of `traceZeroCocycle_of_commutatorVanishing`. -/
@[simp]
theorem coe_traceZeroCocycle_of_commutatorVanishing (τ : A →ₗ[R] M)
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) (a : Fin 1 → A) :
    ((traceZeroCocycle_of_commutatorVanishing R A M τ hτ : cyclicCochains R A M 0) :
        MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) a = τ (a 0) := by
  simp [traceZeroCocycle_of_commutatorVanishing]

/-- A cyclic `0`-cochain is a cyclic `0`-cocycle iff the commutator submodule lies in the kernel
of its underlying linear functional. -/
theorem mem_cyclicCocycles_zero_iff_commutatorSubmodule_le_ker
    (φ : cyclicCochains R A M 0) :
    φ ∈ cyclicCocycles R A M 0 ↔
      commutatorSubmodule R A ≤
        LinearMap.ker ((MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).symm φ.1)
          := by
  rw [mem_cyclicCocycles_zero_iff, commutatorSubmodule_le_ker_iff]
  rfl

variable (R A M)

/-- Canonical `R`-linear isomorphism identifying cyclic `0`-cocycles with `R`-linear maps out of
`TauCeti.cyclicQuotient R A`. -/
def cyclicZeroCocycleEquivCyclicQuotientHom :
    cyclicCocycles R A M 0 ≃ₗ[R] (cyclicQuotient R A →ₗ[R] M) :=
  LinearEquiv.ofLinearMap
    { toFun := fun φ ↦ cyclicQuotientLift
        ((MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).symm φ.1.1)
        ((commutatorSubmodule_le_ker_iff _).1
          ((mem_cyclicCocycles_zero_iff_commutatorSubmodule_le_ker φ.1).1 φ.2))
      map_add' := fun _ _ ↦ cyclicQuotient_hom_ext fun _ ↦ by
        simp [cyclicQuotientLift_mk]
      map_smul' := fun _ _ ↦ cyclicQuotient_hom_ext fun _ ↦ by
        simp [cyclicQuotientLift_mk] }
    { toFun := fun g ↦ traceZeroCocycle_of_commutatorVanishing R A M
        (g.comp (cyclicQuotientMk R A))
        ((commutatorSubmodule_le_ker_iff _).2 fun x y ↦
          congrArg g (cyclicQuotientMk_mul_comm x y))
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (MultilinearMap.ext fun _ ↦ by
        simp))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (MultilinearMap.ext fun _ ↦ by
        simp)) }
    (LinearMap.ext fun g ↦ cyclicQuotient_hom_ext fun x ↦ by
      change cyclicQuotientLift _ _ (cyclicQuotientMk R A x) = g (cyclicQuotientMk R A x)
      rw [cyclicQuotientLift_mk]
      rfl)
    (LinearMap.ext fun φ ↦ Subtype.ext (Subtype.ext (MultilinearMap.ext fun a ↦ by
      have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (by ext; omega)
      conv_rhs => rw [ha]
      simp)))

variable {R A M}

/-- Applying `cyclicZeroCocycleEquivCyclicQuotientHom` to
`traceZeroCocycle_of_commutatorVanishing` recovers `TauCeti.cyclicQuotientLift`. -/
@[simp]
theorem cyclicZeroCocycleEquivCyclicQuotientHom_traceZero (τ : A →ₗ[R] M)
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) :
    cyclicZeroCocycleEquivCyclicQuotientHom R A M
        (traceZeroCocycle_of_commutatorVanishing R A M τ hτ) =
      cyclicQuotientLift τ ((commutatorSubmodule_le_ker_iff τ).1 hτ) :=
  cyclicQuotient_hom_ext fun x ↦ by
    change cyclicQuotientLift _ _ (cyclicQuotientMk R A x) = _
    simp

/-- Evaluating `(cyclicZeroCocycleEquivCyclicQuotientHom).symm g` on a `1`-tuple returns
`g (cyclicQuotientMk R A (a 0))`. -/
@[simp]
theorem coe_cyclicZeroCocycleEquivCyclicQuotientHom_symm (g : cyclicQuotient R A →ₗ[R] M)
    (a : Fin 1 → A) :
    (((cyclicZeroCocycleEquivCyclicQuotientHom R A M).symm g : cyclicCochains R A M 0) :
        MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) a =
      g (cyclicQuotientMk R A (a 0)) := by
  change ((traceZeroCocycle_of_commutatorVanishing R A M
    (g.comp (cyclicQuotientMk R A))
    ((commutatorSubmodule_le_ker_iff _).2 fun x y ↦
      congrArg g (cyclicQuotientMk_mul_comm x y)) : cyclicCochains R A M 0) :
      MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) a = _
  rw [coe_traceZeroCocycle_of_commutatorVanishing]
  rfl

end TraceAndQuotient

section TraceCohomologyAndDerivations

open scoped TauCeti.DualBimodule

variable (R : Type w) (A : Type u) (M : Type v) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Degree-zero cyclic cohomology `HC⁰(A; M)` is canonically `R`-linearly isomorphic to
`(cyclicQuotient R A →ₗ[R] M)`. -/
def cyclicCohomologyZeroEquivCyclicQuotientHom :
    cyclicCohomology R A M 0 ≃ₗ[R] (cyclicQuotient R A →ₗ[R] M) :=
  (cyclicCohomology.zeroEquiv R A M).symm.trans
    (cyclicZeroCocycleEquivCyclicQuotientHom R A M)

/-- Degree-zero scalar Hochschild cohomology `hochschildCohomology R A M 0` is canonically
`R`-linearly isomorphic to `(cyclicQuotient R A →ₗ[R] M)`. -/
def hochschildCohomologyZeroEquivCyclicQuotientHom :
    hochschildCohomology R A M 0 ≃ₗ[R] (cyclicQuotient R A →ₗ[R] M) :=
  ((asIso (cyclicCohomology.toHochschild R A M 0)).toLinearEquiv.symm).trans
    (cyclicCohomologyZeroEquivCyclicQuotientHom R A M)

/-- Degree-zero dual-bimodule Hochschild cohomology `HH⁰(A, Hom_R(A, M))` is canonically
`R`-linearly isomorphic to `(cyclicQuotient R A →ₗ[R] M)`. -/
def dualBimoduleCohomologyZeroEquiv :
    BimoduleCohomology R A (A →ₗ[R] M) 0 ≃ₗ[R] (cyclicQuotient R A →ₗ[R] M) :=
  (dualBimoduleCohomologyEquivHochschild R A M 0).trans
    (hochschildCohomologyZeroEquivCyclicQuotientHom R A M)

variable {R A M}

/-- `cyclicCohomologyZeroEquivCyclicQuotientHom` sends the class of
`traceZeroCocycle_of_commutatorVanishing τ hτ` to `cyclicQuotientLift`. -/
@[simp]
theorem cyclicCohomologyZeroEquivCyclicQuotientHom_mk_trace (τ : A →ₗ[R] M)
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) :
    cyclicCohomologyZeroEquivCyclicQuotientHom R A M
        (cyclicCohomology.mk R A M 0 (traceZeroCocycle_of_commutatorVanishing R A M τ hτ)) =
      cyclicQuotientLift τ ((commutatorSubmodule_le_ker_iff τ).1 hτ) := by
  rw [cyclicCohomologyZeroEquivCyclicQuotientHom, LinearEquiv.trans_apply,
    ← cyclicCohomology.zeroEquiv_apply, LinearEquiv.symm_apply_apply]
  exact cyclicZeroCocycleEquivCyclicQuotientHom_traceZero τ hτ

/-- The inverse of `cyclicCohomologyZeroEquivCyclicQuotientHom` lifts
`g : cyclicQuotient R A →ₗ[R] M` to the cyclic class of `g ∘ cyclicQuotientMk R A`. -/
@[simp]
theorem cyclicCohomologyZeroEquivCyclicQuotientHom_symm_apply
    (g : cyclicQuotient R A →ₗ[R] M) :
    (cyclicCohomologyZeroEquivCyclicQuotientHom R A M).symm g =
      cyclicCohomology.mk R A M 0
        (traceZeroCocycle_of_commutatorVanishing R A M (g.comp (cyclicQuotientMk R A))
          ((commutatorSubmodule_le_ker_iff _).2 fun x y ↦
            congrArg g (cyclicQuotientMk_mul_comm x y))) := by
  rw [cyclicCohomologyZeroEquivCyclicQuotientHom, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, cyclicCohomology.zeroEquiv_apply]
  congr 1

/-- Under `hochschildCohomologyZeroEquivCyclicQuotientHom`, the SBI map
`toHochschild R A M 0 : HC⁰(A; M) ⟶ HH⁰(A, Hom_R(A, M))` agrees with
`cyclicCohomologyZeroEquivCyclicQuotientHom`. -/
@[simp]
theorem hochschildCohomologyZeroEquivCyclicQuotientHom_toHochschild
    (c : cyclicCohomology R A M 0) :
    hochschildCohomologyZeroEquivCyclicQuotientHom R A M
        (cyclicCohomology.toHochschild R A M 0 c) =
      cyclicCohomologyZeroEquivCyclicQuotientHom R A M c := by
  rw [hochschildCohomologyZeroEquivCyclicQuotientHom, LinearEquiv.trans_apply]
  congr 1
  exact (asIso (cyclicCohomology.toHochschild R A M 0)).toLinearEquiv.symm_apply_apply c

/-- Evaluating `dualBimoduleCohomologyZeroEquiv` on the class of a `0`-cocycle `ψ` descends
`ψ.val 0 : A →ₗ[R] M` to `cyclicQuotient R A →ₗ[R] M`. -/
@[simp]
theorem dualBimoduleCohomologyZeroEquiv_mk
    (ψ : BimoduleCocycles R A (A →ₗ[R] M) 0) :
    dualBimoduleCohomologyZeroEquiv R A M
        (BimoduleCohomology.mk R A (A →ₗ[R] M) 0 ψ) =
      cyclicQuotientLift (ψ.val 0) (fun x y ↦ by
        have hz : hochschildBimoduleCoboundary R A (A →ₗ[R] M) 0 ψ.val = 0 :=
          (mem_bimoduleCocycles_iff).1 ψ.2
        have hc : ψ.val =
          MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (ψ.val 0) :=
          MultilinearMap.ext fun v ↦ congrArg ψ.val (funext fun i ↦ Fin.elim0 i)
        rw [hc, hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff] at hz
        have hxy := congrArg (fun f : A →ₗ[R] M ↦ f y) (hz x)
        simpa [DualBimodule.smul_linearMap_apply, DualBimodule.op_smul_linearMap_apply]
          using hxy.symm) := by
  have hcur : (dualBimoduleCocycle_equiv_hochschild R A M 0 ψ :
      MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) =
      MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1) (ψ.val 0) := by
    ext a
    simp only [dualBimoduleCocycle_equiv_hochschild_apply,
      multilinearCurryFirstEquiv_symm_apply, MultilinearMap.ofSubsingleton_apply_apply]
    rw [show Fin.tail a = 0 from funext fun i ↦ Fin.elim0 i]
  have htr : commutatorSubmodule R A ≤ LinearMap.ker (ψ.val 0) := by
    rw [commutatorSubmodule_le_ker_iff]
    intro x y
    have h0 := (mem_hochschildCocycles_zero_iff).1
      (dualBimoduleCocycle_equiv_hochschild R A M 0 ψ).2 x y
    simpa [hcur] using h0
  have hto : cyclicCohomology.toHochschild R A M 0
      (cyclicCohomology.mk R A M 0 (traceZeroCocycle_of_commutatorVanishing R A M (ψ.val 0) htr)) =
      hochschildCohomology.mk R A M 0 (dualBimoduleCocycle_equiv_hochschild R A M 0 ψ) := by
    rw [cyclicCohomology.toHochschild_mk]
    congr 1
    apply Subtype.ext
    exact hcur.symm
  rw [dualBimoduleCohomologyZeroEquiv, LinearEquiv.trans_apply,
    dualBimoduleCohomologyEquivHochschild_mk, ← hto,
    hochschildCohomologyZeroEquivCyclicQuotientHom_toHochschild,
    cyclicCohomologyZeroEquivCyclicQuotientHom_mk_trace]

variable (R A M)

/-- Every inner derivation `D ∈ PaperLib.HochschildCohomology.innerDerivations R A` takes
values in the kernel of any commutator-vanishing linear map `τ : A →ₗ[R] M`. -/
theorem map_apply_eq_zero_of_mem_innerDerivations {τ : A →ₗ[R] M}
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) {D : derivationLieAlgebra R A}
    (hD : D ∈ innerDerivations R A) (x : A) : τ ((D : Module.End R A) x) = 0 := by
  obtain ⟨z, hz⟩ := (mem_innerDerivations_iff).1 hD
  rw [hz x, map_sub, sub_eq_zero]
  exact (commutatorSubmodule_le_ker_iff τ).1 hτ x z

/-- Construct the cyclic `1`-cocycle `(a₀, a₁) ↦ τ(a₀ δ(a₁))` from a commutator-vanishing linear
map `τ` and a derivation `δ` preserving `LinearMap.ker τ` (`τ ∘ δ = 0`). -/
def traceDerivationCocycleOfCommutatorVanishing (τ : A →ₗ[R] M)
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) (δ : derivationLieAlgebra R A)
    (hδ : ∀ x : A, τ ((δ : Module.End R A) x) = 0) : cyclicCocycles R A M 1 :=
  traceDerivationCocycle ((commutatorSubmodule_le_ker_iff τ).1 hτ) hδ

variable {R A M}

/-- Underlying cochain evaluation for `traceDerivationCocycleOfCommutatorVanishing`. -/
@[simp]
theorem coe_traceDerivationCocycleOfCommutatorVanishing (τ : A →ₗ[R] M)
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) (δ : derivationLieAlgebra R A)
    (hδ : ∀ x : A, τ ((δ : Module.End R A) x) = 0) (a : Fin 2 → A) :
    ((traceDerivationCocycleOfCommutatorVanishing R A M τ hτ δ hδ : cyclicCochains R A M 1) :
        MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) M) a =
      τ (a 0 * (δ : Module.End R A) (a 1)) := by
  rw [traceDerivationCocycleOfCommutatorVanishing, coe_traceDerivationCocycle,
    traceDerivationCochain_apply]

/-- Every inner derivation `D ∈ innerDerivations R A` induces the zero class in `HC¹(A; M)` under
`traceDerivationCocycleOfCommutatorVanishing`. -/
theorem cyclicCohomology_mk_traceDerivationCocycle_eq_zero_of_mem_innerDerivations
    {τ : A →ₗ[R] M} (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ)
    {D : derivationLieAlgebra R A} (hD : D ∈ innerDerivations R A) :
    cyclicCohomology.mk R A M 1
        (traceDerivationCocycleOfCommutatorVanishing R A M τ hτ D
          (map_apply_eq_zero_of_mem_innerDerivations R A M hτ hD)) = 0 := by
  obtain ⟨z, hz⟩ := (mem_innerDerivations_iff).1 hD
  have hDeq : D = innerDerivation R (-z) := by
    ext a
    rw [hz a, coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, neg_mul, mul_neg]
    abel
  subst hDeq
  exact cyclicCohomology.mk_traceDerivationCocycle_innerDerivation
    ((commutatorSubmodule_le_ker_iff τ).1 hτ) (-z)

/-- Any Hochschild `1`-coboundary `ψ ∈ BimoduleCoboundaries R A A 1` induces the zero cyclic
cohomology class in `HC¹(A; M)` via `cocycleOneToDerivation`. -/
theorem cyclicCohomology_mk_traceDerivationCocycle_of_bimoduleCoboundary
    {τ : A →ₗ[R] M} (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ)
    {ψ : BimoduleCocycles R A A 1} (hψ : ψ.1 ∈ BimoduleCoboundaries R A A 1) :
    cyclicCohomology.mk R A M 1
        (traceDerivationCocycleOfCommutatorVanishing R A M τ hτ
          (cocycleOneToDerivation R A ψ)
          (map_apply_eq_zero_of_mem_innerDerivations R A M hτ (by
            have h1 : BimoduleCohomology.mk R A A 1 ψ = 0 :=
              (BimoduleCohomology.mk_eq_zero_iff R A A 1 ψ).2 hψ
            have h2 := congrArg (BimoduleCohomology.oneEquivDerQuotIDer R A) h1
            rw [BimoduleCohomology.oneEquivDerQuotIDer_mk_cocycle, map_zero] at h2
            exact (Submodule.Quotient.mk_eq_zero _).1 h2))) = 0 := by
  refine cyclicCohomology_mk_traceDerivationCocycle_eq_zero_of_mem_innerDerivations hτ ?_
  have h1 : BimoduleCohomology.mk R A A 1 ψ = 0 :=
    (BimoduleCohomology.mk_eq_zero_iff R A A 1 ψ).2 hψ
  have h2 := congrArg (BimoduleCohomology.oneEquivDerQuotIDer R A) h1
  rw [BimoduleCohomology.oneEquivDerQuotIDer_mk_cocycle, map_zero] at h2
  exact (Submodule.Quotient.mk_eq_zero _).1 h2

/-- Under currying of the first argument into the dual bimodule `A →ₗ[R] M`, the trace-derivation
`1`-cocycle `(a₀, a₁) ↦ τ(a₀ δ(a₁))` corresponds to `a ↦ (δ a) • τ`. -/
theorem traceDerivationCocycle_curry_apply {τ : A →ₗ[R] M}
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) {δ : derivationLieAlgebra R A}
    (hδ : ∀ x : A, τ ((δ : Module.End R A) x) = 0) (a : Fin 1 → A) :
    ((dualBimoduleCocycle_equiv_hochschild R A M 1).symm
        ⟨_, mem_hochschildCocycles_of_mem_cyclicCocycles
          (traceDerivationCocycleOfCommutatorVanishing R A M τ hτ δ hδ).2⟩).1 a =
      ((δ : Module.End R A) (a 0)) • τ := by
  ext x
  rw [dualBimoduleCocycle_equiv_hochschild_symm_apply, multilinearCurryFirstEquiv_apply_apply,
    DualBimodule.smul_linearMap_apply]
  exact coe_traceDerivationCocycleOfCommutatorVanishing τ hτ δ hδ (Fin.cons x a)

/-- Naturality of `traceDerivationCocycleOfCommutatorVanishing` under pullback along a nonunital
algebra homomorphism intertwining two derivations. -/
theorem cyclicCohomology_map_traceDerivationCocycle {B : Type u} [Ring B] [Algebra R B]
    (f : B →ₙₐ[R] A) (τ : A →ₗ[R] M) (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ)
    {δ : derivationLieAlgebra R A} {δ' : derivationLieAlgebra R B}
    (hf : ∀ b : B, f ((δ' : Module.End R B) b) = (δ : Module.End R A) (f b))
    (hδ : ∀ x : A, τ ((δ : Module.End R A) x) = 0) :
    cyclicCohomology.map M f 1
        (cyclicCohomology.mk R A M 1
          (traceDerivationCocycleOfCommutatorVanishing R A M τ hτ δ hδ)) =
      cyclicCohomology.mk R B M 1
        (traceDerivationCocycleOfCommutatorVanishing R B M (τ ∘ₗ (f : B →ₗ[R] A))
          ((commutatorSubmodule_le_ker_iff _).2 fun x y ↦ by
            change τ (f (x * y)) = τ (f (y * x))
            rw [f.map_mul, f.map_mul]
            exact (commutatorSubmodule_le_ker_iff τ).1 hτ (f x) (f y))
          δ' (fun b ↦ by
            change τ (f ((δ' : Module.End R B) b)) = 0
            rw [hf b]
            exact hδ (f b))) := by
  rw [cyclicCohomology.map_mk]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  simp only [coe_cyclicCochainsMap_apply, traceDerivationCocycleOfCommutatorVanishing,
    coe_traceDerivationCocycle]
  exact traceDerivationCochain_compLinearMap τ f hf

end TraceCohomologyAndDerivations

/-! ### Reduced Cyclic Cohomology ↔ Total Cyclic Bicomplex Embedding -/

section ReducedBicomplexEmbedding

variable (R : Type w) (A : Type u) (M : Type v) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Inclusion of reduced cyclic `n`-cochains into column zero of the total cyclic bicomplex. -/
def reducedCyclicCochainsToTotal (n : ℕ) :
    reducedCyclicCochains R A M n →ₗ[R] cyclicTotalCochains R A M n :=
  cyclicCochainsToTotal R A M n ∘ₗ (reducedCyclicCochains R A M n).subtype

variable {R A M}

/-- Explicit row-wise formula for `reducedCyclicCochainsToTotal`. -/
@[simp]
theorem coe_reducedCyclicCochainsToTotal_apply {n : ℕ} (φ : reducedCyclicCochains R A M n) :
    (reducedCyclicCochainsToTotal R A M n φ :
        ∀ q : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M) =
      Pi.single n (φ : cyclicCochains R A M n).1 := by
  exact coe_cyclicCochainsToTotal_apply (φ : cyclicCochains R A M n)

variable (R A M)

/-- `reducedCyclicCochainsToTotal R A M n` is injective in every degree `n`. -/
theorem reducedCyclicCochainsToTotal_injective (n : ℕ) :
    Function.Injective (reducedCyclicCochainsToTotal R A M n) :=
  (cyclicCochainsToTotal_injective R A M n).comp Subtype.coe_injective

/-- Row-wise scalar restriction on total cochains `Tot^m(A; M) →ₗ[R] Tot^m(R; M)`. -/
def scalarCyclicTotalRestriction (m : ℕ) :
    cyclicTotalCochains R A M m →ₗ[R] cyclicTotalCochains R R M m where
  toFun x := ⟨fun q ↦ (x.1 q).compLinearMap fun _ ↦ (Algebra.ofId R A).toLinearMap, by
    rw [mem_cyclicTotalCochains_iff]
    intro q hq
    simp [coe_cyclicTotalCochains_apply_of_lt x hq]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ MultilinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ MultilinearMap.ext fun _ ↦ rfl)

/-- Component formula for `scalarCyclicTotalRestriction`. -/
@[simp]
theorem coe_scalarCyclicTotalRestriction_apply {m : ℕ} (x : cyclicTotalCochains R A M m)
    (q : ℕ) (a : Fin (q + 1) → R) :
    ((scalarCyclicTotalRestriction R A M m x :
        ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin (k + 1) ↦ R) M) q) a =
      x.1 q (fun i ↦ algebraMap R A (a i)) := by
  rfl

/-- Scalar restriction kills the image of `reducedCyclicCochainsToTotal`. -/
@[simp]
theorem scalarCyclicTotalRestriction_reducedCyclicCochainsToTotal {n : ℕ}
    (φ : reducedCyclicCochains R A M n) :
    scalarCyclicTotalRestriction R A M n (reducedCyclicCochainsToTotal R A M n φ) = 0 := by
  apply Subtype.ext
  funext q
  apply MultilinearMap.ext
  intro a
  rw [coe_scalarCyclicTotalRestriction_apply, coe_reducedCyclicCochainsToTotal_apply]
  rcases eq_or_ne q n with rfl | hqn
  · rw [Pi.single_eq_same]
    exact (mem_reducedCyclicCochains_iff_forall (R := R) (A := A) (M := M)).1 φ.2 a
  · rw [Pi.single_eq_of_ne hqn]
    rfl

/-- Composite cochain complex morphism `reducedCyclicCochainComplex R A M ⟶
cyclicTotalComplex R A M` obtained by embedding reduced cyclic cochains into column zero of the
cyclic bicomplex. -/
def reducedCyclicToTotal :
    reducedCyclicCochainComplex R A M ⟶ cyclicTotalComplex R A M :=
  reducedCyclicCochainComplexι R A M ≫ cyclicCochainComplexToTotal R A M

/-- Component formula for `reducedCyclicToTotal` under the term identifications. -/
@[reassoc, elementwise]
theorem reducedCyclicToTotal_f (n : ℕ) :
    (reducedCyclicToTotal R A M).f n ≫ (cyclicTotalComplexXIso R A M n).hom =
      (reducedCyclicCochainComplexXIso R A M n).hom ≫
        ModuleCat.ofHom (reducedCyclicCochainsToTotal R A M n) := by
  rw [reducedCyclicToTotal, HomologicalComplex.comp_f, Category.assoc,
    cyclicCochainComplexToTotal_f, reducedCyclicCochainComplexι_f_assoc]
  rfl

/-- Every degree-`n` component of `reducedCyclicToTotal` is injective. -/
theorem reducedCyclicToTotal_f_injective (n : ℕ) :
    Function.Injective ((reducedCyclicToTotal R A M).f n) := by
  intro x y hxy
  apply (ModuleCat.mono_iff_injective (reducedCyclicCochainComplexXIso R A M n).hom).1
    inferInstance
  apply (reducedCyclicCochainsToTotal_injective R A M n)
  have h1 := congrArg (cyclicTotalComplexXIso R A M n).hom hxy
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, reducedCyclicToTotal_f] at h1
  exact h1

end ReducedBicomplexEmbedding

section ReducedBicomplexSameUniverse

variable (R A : Type u) (M : Type v) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

private lemma scalarCyclicTotalRestriction_comm (m : ℕ) (x : cyclicTotalCochains R A M m) :
    cyclicTotalDifferential R R M m (scalarCyclicTotalRestriction R A M m x) =
      scalarCyclicTotalRestriction R A M (m + 1) (cyclicTotalDifferential R A M m x) := by
  have hh (p q : ℕ) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M) :
      cyclicBicomplexHorizontal R R M p q
          (ψ.compLinearMap fun _ ↦ (Algebra.ofId R A).toLinearMap) =
        (cyclicBicomplexHorizontal R A M p q ψ).compLinearMap
          fun _ ↦ (Algebra.ofId R A).toLinearMap := by
    rcases Nat.even_or_odd p with hp | hp
    · apply MultilinearMap.ext; intro a
      simp [hp, cyclicBicomplexHorizontal_of_even, cyclicOperator_apply, Function.comp_def]
    · apply MultilinearMap.ext; intro a
      simp [hp, cyclicBicomplexHorizontal_of_odd, cyclicNorm_apply, Function.comp_def]
  have hv (p q : ℕ) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M) :
      cyclicBicomplexVertical R R M p q
          (ψ.compLinearMap fun _ ↦ (Algebra.ofId R A).toLinearMap) =
        (cyclicBicomplexVertical R A M p q ψ).compLinearMap
          fun _ ↦ (Algebra.ofId R A).toLinearMap := by
    have hf : ∀ (a : Fin (q + 2) → R) (i : Fin (q + 2)),
        hochschildFace i (fun k ↦ algebraMap R A (a k)) =
          fun k ↦ algebraMap R A (hochschildFace i a k) := by
      intro a i
      exact (comp_hochschildFace (Algebra.ofId R A).toNonUnitalAlgHom i a).symm
    rcases Nat.even_or_odd p with hp | hp
    · rw [cyclicBicomplexVertical_of_even hp, cyclicBicomplexVertical_of_even hp]
      exact hochschildCoboundary_compLinearMap (Algebra.ofId R A).toNonUnitalAlgHom ψ
    · rw [cyclicBicomplexVertical_of_odd hp, cyclicBicomplexVertical_of_odd hp]
      apply MultilinearMap.ext; intro a
      simp only [LinearMap.neg_apply, neg_apply, MultilinearMap.compLinearMap_apply,
        barCoboundary_apply, ← hochschildFace_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      exact (hf a j.castSucc).symm
  apply Subtype.ext
  funext q
  apply MultilinearMap.ext
  intro a
  cases q with
  | zero =>
    have h0 : (scalarCyclicTotalRestriction R A M m x).1 0 =
        (x.1 0).compLinearMap fun _ ↦ (Algebra.ofId R A).toLinearMap := rfl
    rw [cyclicTotalDifferential_apply_zero, h0, coe_scalarCyclicTotalRestriction_apply,
      cyclicTotalDifferential_apply_zero]
    exact DFunLike.congr_fun (hh m 0 (x.1 0)) a
  | succ q =>
    simp only [cyclicTotalDifferential_apply_succ, add_apply,
      coe_scalarCyclicTotalRestriction_apply]
    have h1 := DFunLike.congr_fun (hv (m - q) q (x.1 q)) a
    have h2 := DFunLike.congr_fun (hh (m - (q + 1)) (q + 1) (x.1 (q + 1))) a
    exact congrArg₂ (· + ·) h1 h2

/-- Scalar restriction cochain map `cyclicTotalComplex R A M ⟶ cyclicTotalComplex R R M`. -/
def scalarCyclicTotalRestrictionComplex :
    cyclicTotalComplex R A M ⟶ cyclicTotalComplex R R M where
  f m := (cyclicTotalComplexXIso R A M m).hom ≫
    ModuleCat.ofHom (scalarCyclicTotalRestriction R A M m) ≫
    (cyclicTotalComplexXIso R R M m).inv
  comm' := by
    rintro m _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    apply (ModuleCat.mono_iff_injective (cyclicTotalComplexXIso R R M (m + 1)).hom).1
      inferInstance
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, cyclicTotalComplex_d_apply,
      Iso.inv_hom_id_apply, ModuleCat.hom_ofHom]
    exact scalarCyclicTotalRestriction_comm R A M m ((cyclicTotalComplexXIso R A M m).hom x)

/-- Embedding the reduced cyclic complex into the total complex and restricting to the ground
ring yields zero. -/
@[reassoc (attr := simp)]
theorem reducedCyclicToTotal_comp_scalarCyclicTotalRestrictionComplex :
    reducedCyclicToTotal R A M ≫ scalarCyclicTotalRestrictionComplex R A M = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  apply (ModuleCat.mono_iff_injective (cyclicTotalComplexXIso R R M n).hom).1 inferInstance
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero,
    scalarCyclicTotalRestrictionComplex]
  rw [Iso.inv_hom_id_apply, ModuleCat.ofHom_apply, ← ModuleCat.comp_apply,
    reducedCyclicToTotal_f, ModuleCat.comp_apply, ModuleCat.ofHom_apply]
  exact scalarCyclicTotalRestriction_reducedCyclicCochainsToTotal R A M _

end ReducedBicomplexSameUniverse

section ReducedBicomplexCohomology

variable (R : Type w) (A : Type u) (M : Type v) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Cohomology map `HC̃ⁿ(A; M) ⟶ Hⁿ(Tot(A; M))` factoring through `reducedCyclicCohomology.toCyclic`
and `cyclicCochainComplexToTotal`. -/
def reducedCyclicToTotalCohomology (n : ℕ) :
    reducedCyclicCohomology R A M n ⟶ (cyclicTotalComplex R A M).homology n :=
  reducedCyclicCohomology.toCyclic R A M n ≫
    HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n

/-- Definitional formula for `reducedCyclicToTotalCohomology`. -/
theorem reducedCyclicToTotalCohomology_def (n : ℕ) :
    reducedCyclicToTotalCohomology R A M n =
      reducedCyclicCohomology.toCyclic R A M n ≫
        HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n :=
  (rfl)

/-- On cohomology, `reducedCyclicToTotal` factors as `homologyMap (reducedCyclicCochainComplexι)`
followed by `homologyMap (cyclicCochainComplexToTotal R A M)`. -/
theorem homologyMap_reducedCyclicToTotal_eq (n : ℕ) :
    HomologicalComplex.homologyMap (reducedCyclicToTotal R A M) n =
      HomologicalComplex.homologyMap (reducedCyclicCochainComplexι R A M) n ≫
        HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n := by
  rw [reducedCyclicToTotal, HomologicalComplex.homologyMap_comp]

/-- Action of `reducedCyclicToTotalCohomology R A M n` on a reduced cyclic cocycle class. -/
@[simp]
theorem reducedCyclicToTotalCohomology_mk {n : ℕ}
    (φ : reducedCyclicCocycles R A M n) :
    reducedCyclicToTotalCohomology R A M n (reducedCyclicCohomology.mk R A M n φ) =
      cyclicTotalHomologyMk R A M n
        ⟨cyclicCochainsToTotal R A M n φ.1.1,
          cyclicCochainsToTotal_mem_ker
            ⟨φ.1.1, coe_mem_cyclicCocycles_iff_mem_reducedCyclicCocycles.2 φ.2⟩⟩ := by
  rw [reducedCyclicToTotalCohomology_def, ModuleCat.comp_apply,
    reducedCyclicCohomology.toCyclic_mk, homologyMap_cyclicCochainComplexToTotal_mk]

/-- Composing `reducedCyclicToTotalCohomology R A M n` with the projection onto column zero
recovers `reducedCyclicCohomology.toCyclic ≫ cyclicCohomology.toHochschild`. -/
@[reassoc]
theorem reducedCyclicToTotalCohomology_comp_toHochschild (n : ℕ) :
    reducedCyclicToTotalCohomology R A M n ≫
        HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R A M) n =
      reducedCyclicCohomology.toCyclic R A M n ≫ cyclicCohomology.toHochschild R A M n := by
  rw [reducedCyclicToTotalCohomology_def, Category.assoc,
    homologyMap_cyclicCochainComplexToTotal_comp_homologyMap_cyclicTotalComplexToHochschild]

/-- **Reduced cyclic cohomology bicomplex embedding theorem:** whenever `1, …, n` are units in `R`,
`cyclicCochainComplexToTotal` induces an isomorphism in degree `n`, so `reducedCyclicToTotal` and
`reducedCyclicToTotalCohomology` share the same injectivity and kernel as
`reducedCyclicCohomology.toCyclic`, and a reduced cocycle vanishes in total bicomplex cohomology
iff it is a cyclic coboundary in `cyclicCochains`. -/
theorem reducedCyclic_bicomplex_embedding (n : ℕ) (hR : ∀ q < n, IsUnit ((q : R) + 1)) :
    HomologicalComplex.homologyMap (reducedCyclicToTotal R A M) n =
        HomologicalComplex.homologyMap (reducedCyclicCochainComplexι R A M) n ≫
          HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n ∧
      IsIso (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n) ∧
      (Function.Injective (reducedCyclicToTotalCohomology R A M n) ↔
        Function.Injective (reducedCyclicCohomology.toCyclic R A M n)) ∧
      (∀ φ : reducedCyclicCocycles R A M n,
        reducedCyclicToTotalCohomology R A M n (reducedCyclicCohomology.mk R A M n φ) = 0 ↔
          (φ.1 : cyclicCochains R A M n) ∈ cyclicCoboundaries R A M n) := by
  have hiso : IsIso (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_cyclicCochainComplexToTotal R A M n hR)
  have hbij : Function.Bijective
      (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n) :=
    (ConcreteCategory.isIso_iff_bijective _).1 hiso
  refine ⟨homologyMap_reducedCyclicToTotal_eq R A M n, hiso, ?_, fun φ ↦ ?_⟩
  · constructor
    · intro h x y hxy
      exact h (by simp [reducedCyclicToTotalCohomology_def, hxy])
    · intro h x y hxy
      exact h (hbij.1 (by simpa [reducedCyclicToTotalCohomology_def] using hxy))
  · rw [reducedCyclicToTotalCohomology_def, ModuleCat.comp_apply,
      reducedCyclicCohomology.toCyclic_mk]
    rw [show (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n)
          (cyclicCohomology.mk R A M n
            ⟨φ.1.1, coe_mem_cyclicCocycles_iff_mem_reducedCyclicCocycles.2 φ.2⟩) = 0 ↔
        cyclicCohomology.mk R A M n
            ⟨φ.1.1, coe_mem_cyclicCocycles_iff_mem_reducedCyclicCocycles.2 φ.2⟩ = 0 from
      ⟨fun h ↦ hbij.1 (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩,
      cyclicCohomology.mk_eq_zero_iff]

/-- Over any `ℚ`-algebra `R`, `reducedCyclic_bicomplex_embedding` holds in every degree `n`. -/
theorem reducedCyclic_bicomplex_embedding_of_rat [Algebra ℚ R] (n : ℕ) :
    HomologicalComplex.homologyMap (reducedCyclicToTotal R A M) n =
        HomologicalComplex.homologyMap (reducedCyclicCochainComplexι R A M) n ≫
          HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n ∧
      IsIso (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n) ∧
      (Function.Injective (reducedCyclicToTotalCohomology R A M n) ↔
        Function.Injective (reducedCyclicCohomology.toCyclic R A M n)) ∧
      (∀ φ : reducedCyclicCocycles R A M n,
        reducedCyclicToTotalCohomology R A M n (reducedCyclicCohomology.mk R A M n φ) = 0 ↔
          (φ.1 : cyclicCochains R A M n) ∈ cyclicCoboundaries R A M n) :=
  reducedCyclic_bicomplex_embedding R A M n fun q _ ↦ by
    simpa using (Nat.cast_add_one_ne_zero (R := ℚ) q).isUnit.map (algebraMap ℚ R)

/-- For the ground ring `A = R`, the reduced-to-total homology map vanishes in every degree. -/
theorem homologyMap_reducedCyclicToTotal_self_eq_zero (n : ℕ) :
    HomologicalComplex.homologyMap (reducedCyclicToTotal R R M) n = 0 :=
  (isZero_reducedCyclicCohomology_self R M n).eq_of_src _ _

/-- For a zero algebra (`Subsingleton A`), the reduced-to-total homology map vanishes. -/
theorem homologyMap_reducedCyclicToTotal_of_subsingleton_eq_zero [Subsingleton A] (n : ℕ) :
    HomologicalComplex.homologyMap (reducedCyclicToTotal R A M) n = 0 :=
  (isZero_reducedCyclicCohomology_of_subsingleton R A M n).eq_of_src _ _

end ReducedBicomplexCohomology

/-! ### Low-Degree Connes `I–B–S` Exactness & Bicomplex Comparison -/

section ConnesSBILowDegree

open scoped TauCeti.DualBimodule

variable (R : Type w) (A : Type u) (M : Type v) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- In degree `0`, `HC⁰(A; M)` is isomorphic to `HH⁰(A, Hom_R(A, M))` via
`toHochschild` and `dualBimoduleCohomologyEquivHochschild`. -/
def cyclicCohomologyZeroEquivDualBimoduleCohomology :
    cyclicCohomology R A M 0 ≃ₗ[R] BimoduleCohomology R A (A →ₗ[R] M) 0 :=
  (asIso (cyclicCohomology.toHochschild R A M 0)).toLinearEquiv.trans
    (dualBimoduleCohomologyEquivHochschild R A M 0).symm

/-- In degree `1`, the composite `HC¹(A; M) → HH¹(A, Hom_R(A, M))` with
`(dualBimoduleCohomologyEquivHochschild).symm` is injective over any commutative ring `R`. -/
theorem injective_dualBimodule_toHochschild_one :
    Function.Injective
      ((dualBimoduleCohomologyEquivHochschild R A M 1).symm.toLinearMap ∘ₗ
        (cyclicCohomology.toHochschild R A M 1).hom) :=
  (dualBimoduleCohomologyEquivHochschild R A M 1).symm.injective.comp
    (cyclicCohomology.injective_toHochschild_one R A M)

/-- Unconditional exactness of `HC¹(A; M) →I HH¹(A, Hom_R(A, M)) →B HC⁰(A; M)` over any
commutative ring `R`. -/
theorem exact_toHochschild_connesB_zero :
    Function.Exact (cyclicCohomology.toHochschild R A M 1)
      (hochschildCohomology.connesB R A M 0) :=
  cyclicCohomology.exact_toHochschild_connesB (R := R) (A := A) (M := M) 0 fun q hq ↦ by
    obtain rfl : q = 0 := Nat.le_zero.1 hq
    simp

/-- Exactness of `HH¹(A, Hom_R(A, M)) →B HC⁰(A; M) →S₀ HC²(A; M)` whenever `2` is a unit
in `R`. -/
theorem exact_connesB_periodicityZero (h2 : IsUnit (2 : R)) :
    Function.Exact (hochschildCohomology.connesB R A M 0)
      (cyclicCohomology.periodicityZero R A M) := by
  rw [cyclicCohomology.periodicityZero_def]
  exact cyclicCohomology.exact_connesB_periodicityOfIsUnit R A M 0
    (fun q hq ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
      · simp
      · simpa [one_add_one_eq_two] using h2) (Or.inl rfl)

/-- Exactness of `HC⁰(A; M) →S₀ HC²(A; M) →I HH²(A, Hom_R(A, M))` whenever `2` is a unit
in `R`. -/
theorem exact_periodicityZero_toHochschild (h2 : IsUnit (2 : R)) :
    Function.Exact (cyclicCohomology.periodicityZero R A M)
      (cyclicCohomology.toHochschild R A M 2) := by
  rw [cyclicCohomology.periodicityZero_def]
  exact cyclicCohomology.exact_periodicityOfIsUnit_toHochschild R A M 0
    (fun q hq ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
      · simp
      · simpa [one_add_one_eq_two] using h2) (Or.inl rfl)

/-- Exactness of `HC²(A; M) →I HH²(A, Hom_R(A, M)) →B HC¹(A; M)` whenever `2` is a unit in `R`. -/
theorem exact_toHochschild_connesB_one (h2 : IsUnit (2 : R)) :
    Function.Exact (cyclicCohomology.toHochschild R A M 2)
      (hochschildCohomology.connesB R A M 1) :=
  cyclicCohomology.exact_toHochschild_connesB (R := R) (A := A) (M := M) 1 fun q hq ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
    · simp
    · simpa [one_add_one_eq_two] using h2

/-- **Low-degree Connes `I–B–S` exactness theorem:** over any commutative ring `R` in which
`2` is a unit, the initial segment
`0 → HC⁰ →I₀ HH⁰ → 0 → HC¹ →I₁ HH¹ →B₀ HC⁰ →S₀ HC² →I₂ HH² →B₁ HC¹`
is exact at every term (`I₀` is an isomorphism, `I₁` is injective, and exactness holds at
`HH¹`, `HC⁰`, `HC²`, and `HH²`). -/
theorem connesPeriodicity_lowDegree_exact (h2 : IsUnit (2 : R)) :
    IsIso (cyclicCohomology.toHochschild R A M 0) ∧
      Function.Injective (cyclicCohomology.toHochschild R A M 1) ∧
      Function.Exact (cyclicCohomology.toHochschild R A M 1)
        (hochschildCohomology.connesB R A M 0) ∧
      Function.Exact (hochschildCohomology.connesB R A M 0)
        (cyclicCohomology.periodicityZero R A M) ∧
      Function.Exact (cyclicCohomology.periodicityZero R A M)
        (cyclicCohomology.toHochschild R A M 2) ∧
      Function.Exact (cyclicCohomology.toHochschild R A M 2)
        (hochschildCohomology.connesB R A M 1) :=
  ⟨inferInstance,
    cyclicCohomology.injective_toHochschild_one R A M,
    exact_toHochschild_connesB_zero R A M,
    exact_connesB_periodicityZero R A M h2,
    exact_periodicityZero_toHochschild R A M h2,
    exact_toHochschild_connesB_one R A M h2⟩

/-- **Low-degree bicomplex comparison:** `toHochschild`, `connesB`, and `periodicityZero`
intertwine `cyclicTotalComplexToHochschild`, `cyclicTotalHomologyConnesB`, and
`cyclicTotalHomologyPeriodicity` (with the factor `-2` in degree `0`), and `ι_k` is an
isomorphism for `k ≤ 2` whenever `IsUnit (2 : R)`. -/
theorem lowDegree_bicomplex_comparison (k : ℕ) (hk : k ≤ 2) (h2 : IsUnit (2 : R)) :
    IsIso (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) k) ∧
      HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) k ≫
          HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R A M) k =
        cyclicCohomology.toHochschild R A M k ∧
      hochschildCohomology.connesB R A M k ≫
          HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) k =
        cyclicTotalHomologyConnesB R A M k ∧
      (2 : R) • (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) 0 ≫
          cyclicTotalHomologyPeriodicity R A M 0) =
        -(cyclicCohomology.periodicityZero R A M ≫
          HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) 2) := by
  have hiso : IsIso (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_cyclicCochainComplexToTotal R A M k fun q hq ↦ by
        have hq1 : q ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq1 with rfl | rfl
        · simp
        · simpa [one_add_one_eq_two] using h2)
  refine ⟨hiso,
    homologyMap_cyclicCochainComplexToTotal_comp_homologyMap_cyclicTotalComplexToHochschild
      R A M k,
    (cyclicTotalHomologyConnesB_def R A M k).symm, ?_⟩
  simpa [cyclicCohomology.periodicityZero_def] using
    cyclicCohomology.smul_homologyMap_comp_cyclicTotalHomologyPeriodicity
      R A M 0 (Or.inl rfl)

/-- Naturality of `periodicityZero` with `cyclicCohomology.matrixExtension`. -/
theorem periodicityZero_matrixExtension_apply (ι : Type*) [Fintype ι] [DecidableEq ι]
    (c : cyclicCohomology R A M 0) :
    cyclicCohomology.matrixExtension M ι 2 (cyclicCohomology.periodicityZero R A M c) =
      cyclicCohomology.periodicityZero R (Matrix ι ι A) M
        (cyclicCohomology.matrixExtension M ι 0 c) := by
  rw [cyclicCohomology.periodicityZero_def, cyclicCohomology.periodicityZero_def]
  exact cyclicCohomology.matrixExtension_periodicity R A M ι 0 (Or.inl rfl) c

/-- Explicit triple-product evaluation of `S₀` on a commutator-vanishing trace `τ`. -/
theorem periodicityZero_trace_apply (τ : A →ₗ[R] M)
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) :
    cyclicCohomology.periodicityZero R A M
        (cyclicCohomology.mk R A M 0 (traceZeroCocycle_of_commutatorVanishing R A M τ hτ)) =
      cyclicCohomology.mk R A M 2
        (connesPeriodicityCocycles R A M 0
          (traceZeroCocycle_of_commutatorVanishing R A M τ hτ)) :=
  cyclicCohomology.periodicityZero_mk R A M _

/-- Pointwise evaluation of the `2`-cocycle `S₀(τ)` on `(a₀, a₁, a₂)` returns
`τ(a₀ * a₁ * a₂)`. -/
theorem connesPeriodicityCocycles_zero_trace_apply (τ : A →ₗ[R] M)
    (hτ : commutatorSubmodule R A ≤ LinearMap.ker τ) (a : Fin 3 → A) :
    ((connesPeriodicityCocycles R A M 0
        (traceZeroCocycle_of_commutatorVanishing R A M τ hτ) : cyclicCochains R A M 2) :
        MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) M) a =
      τ (a 0 * a 1 * a 2) :=
  connesPeriodicityCocycles_zero_apply _ a

end ConnesSBILowDegree

/-! ### Idempotent & Unitary Conjugation Invariance of Cyclic Pairings -/

section CyclicPairingInvariance

section EvenPairing

variable (R : Type w) (A : Type u) (M : Type v) [Field R] [CharZero R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Iterated Connes periodicity `S^{k} : HC^{2m}(A; M) ⟶ HC^{2(m+k)}(A; M)`. -/
def evenPeriodicityIter (m : ℕ) :
    (k : ℕ) → cyclicCohomology R A M (2 * m) ⟶ cyclicCohomology R A M (2 * (m + k))
  | 0 => 𝟙 _
  | k + 1 =>
    evenPeriodicityIter m k ≫
      cyclicCohomology.periodicityOfIsUnit R A M (2 * (m + k))
        (cyclicCohomology.even_eq_zero_or_isUnit R (m + k))

variable {R A M}

/-- Zero iterations of `evenPeriodicityIter` give the identity. -/
@[simp]
theorem evenPeriodicityIter_zero (m : ℕ) :
    evenPeriodicityIter R A M m 0 = 𝟙 (cyclicCohomology R A M (2 * m)) := by
  rfl

/-- Stepping `evenPeriodicityIter` composes with `cyclicCohomology.periodicityOfIsUnit`. -/
@[simp]
theorem evenPeriodicityIter_succ (m k : ℕ) :
    evenPeriodicityIter R A M m (k + 1) =
      evenPeriodicityIter R A M m k ≫
        cyclicCohomology.periodicityOfIsUnit R A M (2 * (m + k))
          (cyclicCohomology.even_eq_zero_or_isUnit R (m + k)) := by
  rfl

/-- Iterated Connes periodicity preserves Connes' even pairing with any idempotent `e`. -/
@[simp]
theorem evenPairing_evenPeriodicityIter (e : A) (he : IsIdempotentElem e) (m k : ℕ)
    (c : cyclicCohomology R A M (2 * m)) :
    cyclicCohomology.evenPairing e he (m + k) (evenPeriodicityIter R A M m k c) =
      cyclicCohomology.evenPairing e he m c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [evenPeriodicityIter_succ, ModuleCat.comp_apply]
    exact (cyclicCohomology.evenPairing_periodicity e he (m + k)
      (cyclicCohomology.even_eq_zero_or_isUnit R (m + k))
      (evenPeriodicityIter R A M m k c)).trans ih

/-- **Idempotent, periodicity, conjugation, and polynomial homotopy invariance of Connes' even
cup pairing:** over a characteristic-zero field `R`, `evenPairing` is invariant under unit
conjugation `u * e * u⁻¹`, Connes' periodicity operator `S` (and all iterates `S^k`), and
polynomial paths of idempotents `p(s) ↔ p(t)`. -/
theorem cyclicCupPairing_idempotent_invariance (e : A) (he : IsIdempotentElem e) (u : Aˣ)
    (m : ℕ) (c : cyclicCohomology R A M (2 * m)) :
    (IsIdempotentElem (↑u * e * ↑u⁻¹) ∧
      ∀ hue : IsIdempotentElem (↑u * e * ↑u⁻¹),
        cyclicCohomology.evenPairing (↑u * e * ↑u⁻¹) hue m c =
          cyclicCohomology.evenPairing e he m c) ∧
      cyclicCohomology.evenPairing e he (m + 1)
          (cyclicCohomology.periodicityOfIsUnit R A M (2 * m)
            (cyclicCohomology.even_eq_zero_or_isUnit R m) c) =
        cyclicCohomology.evenPairing e he m c ∧
      (∀ k : ℕ,
        cyclicCohomology.evenPairing e he (m + k) (evenPeriodicityIter R A M m k c) =
          cyclicCohomology.evenPairing e he m c) ∧
      (∀ (p : A[X]) (_hp : IsIdempotentElem p) (s t : R)
        (hs : IsIdempotentElem (p.eval (algebraMap R A s)))
        (ht : IsIdempotentElem (p.eval (algebraMap R A t))),
        cyclicCohomology.evenPairing (p.eval (algebraMap R A s)) hs m c =
          cyclicCohomology.evenPairing (p.eval (algebraMap R A t)) ht m c) := by
  refine ⟨⟨IsIdempotentElem.mul_mul_of_mul_eq_one he u.inv_mul, fun hue ↦
      congrArg (fun L : cyclicCohomology R A M (2 * m) →ₗ[R] M ↦ L c)
        (cyclicCohomology.evenPairing_units_conj (R := R) (M := M) u he hue m)⟩,
    ?_, fun k ↦ evenPairing_evenPeriodicityIter e he m k c, ?_⟩
  · exact cyclicCohomology.evenPairing_periodicity e he m
      (cyclicCohomology.even_eq_zero_or_isUnit R m) c
  · intro p hp s t hs ht
    exact congrArg (fun L : cyclicCohomology R A M (2 * m) →ₗ[R] M ↦ L c)
      (cyclicCohomology.evenPairing_eval_algebraMap_eq (R := R) (M := M) hp s t hs ht m)

/-- **Matrix Morita invariance of Connes' even pairing:** direct-sum additivity on `fromBlocks`,
Murray–von Neumann equivalence `e = a * b, f = b * a`, and periodicity invariance on
`matrixExtension`. -/
theorem cyclicCupPairing_matrix_morita_invariance {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {e : Matrix ι ι A} {f : Matrix κ κ A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (m : ℕ) (c : cyclicCohomology R A M (2 * m)) :
    cyclicCohomology.evenPairing (Matrix.fromBlocks e 0 0 f)
          (he.fromBlocks_zero₁₂_zero₂₁ hf) m
          (cyclicCohomology.matrixExtension M (ι ⊕ κ) (2 * m) c) =
        cyclicCohomology.evenPairing e he m (cyclicCohomology.matrixExtension M ι (2 * m) c) +
          cyclicCohomology.evenPairing f hf m (cyclicCohomology.matrixExtension M κ (2 * m) c) ∧
      (∀ {a : Matrix ι κ A} {b : Matrix κ ι A}, a * b = e → b * a = f →
        cyclicCohomology.evenPairing e he m (cyclicCohomology.matrixExtension M ι (2 * m) c) =
          cyclicCohomology.evenPairing f hf m (cyclicCohomology.matrixExtension M κ (2 * m) c)) ∧
      cyclicCohomology.evenPairing e he (m + 1)
          (cyclicCohomology.matrixExtension M ι (2 * (m + 1))
            (cyclicCohomology.periodicityOfIsUnit R A M (2 * m)
              (cyclicCohomology.even_eq_zero_or_isUnit R m) c)) =
        cyclicCohomology.evenPairing e he m (cyclicCohomology.matrixExtension M ι (2 * m) c) := by
  refine ⟨cyclicCohomology.evenPairing_fromBlocks_matrixExtension he hf m c,
    fun {a} {b} hab hba ↦
      cyclicCohomology.evenPairing_matrixExtension_eq_of_mul_eq he hf hab hba m c, ?_⟩
  rw [show cyclicCohomology.matrixExtension M ι (2 * (m + 1))
      (cyclicCohomology.periodicityOfIsUnit R A M (2 * m)
        (cyclicCohomology.even_eq_zero_or_isUnit R m) c) =
      cyclicCohomology.periodicityOfIsUnit R (Matrix ι ι A) M (2 * m)
        (cyclicCohomology.even_eq_zero_or_isUnit R m)
        (cyclicCohomology.matrixExtension M ι (2 * m) c) from
    cyclicCohomology.matrixExtension_periodicity R A M ι (2 * m)
      (cyclicCohomology.even_eq_zero_or_isUnit R m) c]
  exact cyclicCohomology.evenPairing_periodicity e he m
    (cyclicCohomology.even_eq_zero_or_isUnit R m)
    (cyclicCohomology.matrixExtension M ι (2 * m) c)

/-- Naturality of Connes' even pairing under unital algebra homomorphisms `f : A →ₐ[R] B`. -/
theorem cyclicCupPairing_map_naturality {B : Type u} [Ring B] [Algebra R B] (f : A →ₐ[R] B)
    (e : A) (he : IsIdempotentElem e) (m : ℕ) (c : cyclicCohomology R B M (2 * m)) :
    cyclicCohomology.evenPairing (f e) (he.map f) m c =
      cyclicCohomology.evenPairing e he m
        (cyclicCohomology.map M (f : A →ₙₐ[R] B) (2 * m) c) := by
  obtain ⟨φ, rfl⟩ := cyclicCohomology.mk_surjective R B M (2 * m) c
  simp only [cyclicCohomology.map_mk, cyclicCohomology.evenPairing_mk,
    coe_cyclicCochainsMap_apply, MultilinearMap.compLinearMap_apply]
  rfl

end EvenPairing

section OddPairing

variable {A : Type u} {M : Type v} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]

/-- **Conjugation, stabilization, elementary-subgroup, and functorial invariance of Connes' odd
pairing:** bridges `oddPairing` unit conjugation, `matrixExtension`, block stabilization,
`TauCeti.elementarySubgroup` invariance, and `cyclicCohomology.map` functoriality. -/
theorem cyclicOddPairing_conj_elementary_invariance {B : Type u} [Ring B] [Algebra ℂ B]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : A →ₐ[ℂ] B) (g u : Aˣ) (v : GL ι A) {e : GL ι A} (he : e ∈ elementarySubgroup ι A)
    {w : (Matrix (ι ⊕ κ) (ι ⊕ κ) A)ˣ} (hw : (w : Matrix (ι ⊕ κ) (ι ⊕ κ) A) =
      Matrix.fromBlocks (v : Matrix ι ι A) 0 0 1)
    (m : ℕ) (c : cyclicCohomology ℂ A M (2 * m + 1)) (cB : cyclicCohomology ℂ B M (2 * m + 1)) :
    cyclicCohomology.oddPairing (g * u * g⁻¹) m c = cyclicCohomology.oddPairing u m c ∧
      cyclicCohomology.oddPairing (v * e) m
          (cyclicCohomology.matrixExtension M ι (2 * m + 1) c) =
        cyclicCohomology.oddPairing v m
          (cyclicCohomology.matrixExtension M ι (2 * m + 1) c) ∧
      cyclicCohomology.oddPairing w m
          (cyclicCohomology.matrixExtension M (ι ⊕ κ) (2 * m + 1) c) =
        cyclicCohomology.oddPairing v m
          (cyclicCohomology.matrixExtension M ι (2 * m + 1) c) ∧
      cyclicCohomology.oddPairing (Units.map (f : A →* B) u) m cB =
        cyclicCohomology.oddPairing u m
          (cyclicCohomology.map M (f : A →ₙₐ[ℂ] B) (2 * m + 1) cB) :=
  ⟨congrArg (fun L : cyclicCohomology ℂ A M (2 * m + 1) →ₗ[ℂ] M ↦ L c)
      (cyclicCohomology.oddPairing_conj g u m),
    congrArg (fun L : cyclicCohomology ℂ (Matrix ι ι A) M (2 * m + 1) →ₗ[ℂ] M ↦
        L (cyclicCohomology.matrixExtension M ι (2 * m + 1) c))
      (cyclicCohomology.oddPairing_mul_of_mem_elementarySubgroup v he m),
    cyclicCohomology.oddPairing_matrixExtension_of_val_eq_fromBlocks_one hw m c,
    cyclicCohomology.oddPairing_map f u m cB⟩

end OddPairing

end CyclicPairingInvariance

/-! ### Non-Vacuity Witnesses -/

section Witnesses

open scoped TauCeti.DualBimodule

/-- **Non-vacuity witness 1 (`cyclicQuotient` and `HH⁰` dual bimodule):** on
`A = Matrix (Fin 2) (Fin 2) ℚ`, the matrix trace descends to a nonzero element of
`cyclicQuotient ℚ A →ₗ[ℚ] ℚ` and induces nonzero classes in `HC⁰`, `HH⁰(A, A*)`, and
`BimoduleCohomology ℚ A (A →ₗ[ℚ] ℚ) 0`. -/
theorem dualBimoduleCohomology_zero_fin_two_rat_ne_zero :
    ∃ (cC : cyclicCohomology ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ 0)
      (cB : BimoduleCohomology ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ) 0),
      cC ≠ 0 ∧ cB ≠ 0 ∧
        cyclicCohomologyZeroEquivCyclicQuotientHom ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ cC
          (cyclicQuotientMk ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) = 2 ∧
        dualBimoduleCohomologyZeroEquiv ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ cB
          (cyclicQuotientMk ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) = 2 := by
  have htr : commutatorSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) ≤
      LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ) :=
    (commutatorSubmodule_le_ker_iff _).2 Matrix.trace_mul_comm
  let φ0 := traceZeroCocycle_of_commutatorVanishing ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
    (Matrix.traceLinearMap (Fin 2) ℚ ℚ) htr
  let cC := cyclicCohomology.mk ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ 0 φ0
  let cB := (cyclicCohomologyZeroEquivDualBimoduleCohomology ℚ
    (Matrix (Fin 2) (Fin 2) ℚ) ℚ) cC
  have hcC_val :
      cyclicCohomologyZeroEquivCyclicQuotientHom ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ cC
        (cyclicQuotientMk ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) = 2 := by
    simp only [cC, φ0, cyclicCohomologyZeroEquivCyclicQuotientHom_mk_trace,
      cyclicQuotientLift_mk, Matrix.traceLinearMap_apply, Matrix.trace_one]
    norm_num
  have hcB_val :
      dualBimoduleCohomologyZeroEquiv ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ cB
        (cyclicQuotientMk ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) = 2 := by
    have heq : dualBimoduleCohomologyZeroEquiv ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ cB =
        cyclicCohomologyZeroEquivCyclicQuotientHom ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ cC := by
      simp only [cB, dualBimoduleCohomologyZeroEquiv,
        cyclicCohomologyZeroEquivDualBimoduleCohomology, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply]
      exact hochschildCohomologyZeroEquivCyclicQuotientHom_toHochschild cC
    rw [heq]
    exact hcC_val
  refine ⟨cC, cB, ?_, ?_, hcC_val, hcB_val⟩
  · intro h0
    rw [h0, map_zero, LinearMap.zero_apply] at hcC_val
    norm_num at hcC_val
  · intro h0
    rw [h0, map_zero, LinearMap.zero_apply] at hcB_val
    norm_num at hcB_val

/-- **Non-vacuity witness 2 (`traceDerivationCocycle` in `HC¹`):** on `ℚ[X₀, X₁]`, the trace
extracting the `X₀ X₁`-coefficient and the Euler derivation `X₀ ∂₀ - X₁ ∂₁` satisfy `τ ∘ δ = 0`
and produce a nonzero class in `HC¹(MvPolynomial (Fin 2) ℚ; ℚ)`. -/
theorem traceDerivationCocycle_mvPolynomial_rat_ne_zero :
    ∃ c : cyclicCohomology ℚ (MvPolynomial (Fin 2) ℚ) ℚ 1, c ≠ 0 := by
  let m₁₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let τ : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ := MvPolynomial.lcoeff ℚ m₁₁
  have hτ : commutatorSubmodule ℚ (MvPolynomial (Fin 2) ℚ) ≤ LinearMap.ker τ :=
    (commutatorSubmodule_le_ker_iff τ).2 fun x y ↦ by rw [mul_comm]
  let D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.X (R := ℚ) (0 : Fin 2) • MvPolynomial.pderiv (R := ℚ) (0 : Fin 2) -
      MvPolynomial.X (R := ℚ) (1 : Fin 2) • MvPolynomial.pderiv (R := ℚ) (1 : Fin 2)
  let δ : derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ) :=
    derivationEquivDerivationLieAlgebra D
  have hδ : ∀ p : MvPolynomial (Fin 2) ℚ, τ ((δ : Module.End ℚ _) p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq, add_zero]
    | monomial d r =>
      have hDm : D (MvPolynomial.monomial d r) =
          ((d 0 : ℚ) - (d 1 : ℚ)) • MvPolynomial.monomial d r := by
        simp only [D, sub_apply, smul_apply, smul_eq_mul, MvPolynomial.pderiv_monomial]
        have h0 : MvPolynomial.X (0 : Fin 2) *
            MvPolynomial.monomial (d - Finsupp.single 0 1) (r * ↑(d 0)) =
            (d 0 : ℚ) • MvPolynomial.monomial d r := by
          by_cases hd0 : d 0 = 0
          · simp [hd0]
          · have hd0' : Finsupp.single (0 : Fin 2) 1 + (d - Finsupp.single 0 1) = d := by
              ext i; fin_cases i <;> simp [Nat.add_sub_of_le (Nat.pos_of_ne_zero hd0)]
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hd0',
              MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
        have h1 : MvPolynomial.X (1 : Fin 2) *
            MvPolynomial.monomial (d - Finsupp.single 1 1) (r * ↑(d 1)) =
            (d 1 : ℚ) • MvPolynomial.monomial d r := by
          by_cases hd1 : d 1 = 0
          · simp [hd1]
          · have hd1' : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
              ext i; fin_cases i <;> simp [Nat.add_sub_of_le (Nat.pos_of_ne_zero hd1)]
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hd1',
              MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
        rw [h0, h1, sub_smul]
      rw [show (δ : Module.End ℚ _) (MvPolynomial.monomial d r) = D (MvPolynomial.monomial d r) from
        derivationEquivDerivationLieAlgebra_apply D (MvPolynomial.monomial d r)]
      rw [hDm, map_smul, smul_eq_mul]
      by_cases hdm : d = m₁₁
      · subst hdm
        have h01 : (m₁₁ 0 : ℚ) - (m₁₁ 1 : ℚ) = 0 := by simp [m₁₁]
        rw [h01, zero_mul]
      · have hτ0 : τ (MvPolynomial.monomial d r) = 0 := by
          simp [τ, MvPolynomial.coeff_monomial, hdm]
        rw [hτ0, mul_zero]
  let φ := traceDerivationCocycleOfCommutatorVanishing ℚ (MvPolynomial (Fin 2) ℚ) ℚ τ hτ δ hδ
  refine ⟨cyclicCohomology.mk ℚ (MvPolynomial (Fin 2) ℚ) ℚ 1 φ, fun h0 ↦ ?_⟩
  rw [cyclicCohomology.mk_eq_zero_iff, mem_cyclicCoboundaries_succ_iff] at h0
  obtain ⟨ψ, hψ⟩ := h0
  have heval := congrArg
    (fun η : cyclicCochains ℚ (MvPolynomial (Fin 2) ℚ) ℚ 1 ↦
      (η : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ MvPolynomial (Fin 2) ℚ) ℚ)
        ![MvPolynomial.X (R := ℚ) (0 : Fin 2), MvPolynomial.X (R := ℚ) (1 : Fin 2)]) hψ
  simp only [coe_cyclicHochschildCoboundary_apply, hochschildCoboundary_zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at heval
  rw [mul_comm (MvPolynomial.X (R := ℚ) (1 : Fin 2)) (MvPolynomial.X (R := ℚ) (0 : Fin 2)),
    sub_self] at heval
  have hne : ((φ : cyclicCochains ℚ (MvPolynomial (Fin 2) ℚ) ℚ 1) :
      MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ MvPolynomial (Fin 2) ℚ) ℚ)
      ![MvPolynomial.X (R := ℚ) (0 : Fin 2), MvPolynomial.X (R := ℚ) (1 : Fin 2)] = -1 := by
    simp only [φ, coe_traceDerivationCocycleOfCommutatorVanishing,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (δ : Module.End ℚ _) (MvPolynomial.X (R := ℚ) (1 : Fin 2)) =
        D (MvPolynomial.X (R := ℚ) (1 : Fin 2)) from
      derivationEquivDerivationLieAlgebra_apply D _]
    have hD1 : D (MvPolynomial.X (R := ℚ) (1 : Fin 2)) = -MvPolynomial.X (R := ℚ) (1 : Fin 2) := by
      simp [D, sub_apply, smul_apply, MvPolynomial.pderiv_X]
    rw [hD1, mul_neg, map_neg]
    have hX : MvPolynomial.X (R := ℚ) (0 : Fin 2) * MvPolynomial.X (R := ℚ) (1 : Fin 2) =
        MvPolynomial.monomial m₁₁ (1 : ℚ) := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, m₁₁]
    rw [hX]
    simp [τ]
  rw [hne] at heval
  norm_num at heval

/-- **Non-vacuity witness 3 (reduced cyclic bicomplex embedding):** on `A = ℚ × ℚ`, the trace
`(x, y) ↦ x - y` defines a nonzero class in `reducedCyclicCohomology ℚ (ℚ × ℚ) ℚ 0` whose
image under `reducedCyclicCohomology.toCyclic` and `reducedCyclicToTotalCohomology` is nonzero. -/
theorem reducedCyclic_bicomplex_rat_prod_ne_zero :
    ∃ c : reducedCyclicCohomology ℚ (ℚ × ℚ) ℚ 0,
      c ≠ 0 ∧
      reducedCyclicCohomology.toCyclic ℚ (ℚ × ℚ) ℚ 0 c ≠ 0 ∧
      reducedCyclicToTotalCohomology ℚ (ℚ × ℚ) ℚ 0 c ≠ 0 := by
  let τ : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
  have hτ : commutatorSubmodule ℚ (ℚ × ℚ) ≤ LinearMap.ker τ :=
    (commutatorSubmodule_le_ker_iff τ).2 fun x y ↦ by rw [mul_comm]
  let φ0 := traceZeroCocycle_of_commutatorVanishing ℚ (ℚ × ℚ) ℚ τ hτ
  have hred : φ0.1 ∈ reducedCyclicCochains ℚ (ℚ × ℚ) ℚ 0 := by
    rw [mem_reducedCyclicCochains_iff_forall]
    intro a
    simp [φ0, τ, Algebra.algebraMap_eq_smul_one]
  let ψ : reducedCyclicCocycles ℚ (ℚ × ℚ) ℚ 0 :=
    ⟨⟨φ0.1, hred⟩, coe_mem_cyclicCocycles_iff_mem_reducedCyclicCocycles.1 φ0.2⟩
  let c := reducedCyclicCohomology.mk ℚ (ℚ × ℚ) ℚ 0 ψ
  have hcTot : reducedCyclicToTotalCohomology ℚ (ℚ × ℚ) ℚ 0 c ≠ 0 := by
    intro h0
    have hmem := ((reducedCyclic_bicomplex_embedding ℚ (ℚ × ℚ) ℚ 0
      (fun q hq ↦ absurd hq (Nat.not_lt_zero q))).2.2.2 ψ).1 h0
    rw [cyclicCoboundaries_zero, Submodule.mem_bot] at hmem
    have heval := congrArg
      (fun η : cyclicCochains ℚ (ℚ × ℚ) ℚ 0 ↦
        (η : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 1 ↦ ℚ × ℚ) ℚ) (fun _ ↦ (1, 0))) hmem
    simp [ψ, φ0, τ] at heval
  refine ⟨c, ?_, ?_, hcTot⟩
  · intro h0
    apply hcTot
    rw [h0, map_zero]
  · intro h0
    apply hcTot
    rw [reducedCyclicToTotalCohomology_def, ModuleCat.comp_apply, h0, map_zero]

/-- **Non-vacuity witness 4 (`evenPairing` with `periodicityZero` on `M₂(ℚ)`):** pairing the
idempotent `Matrix.single 0 0 1` with `S₀([tr])` yields `1 ≠ 0`. -/
theorem cyclicCupPairing_matrix_fin_two_rat_witness :
    ∃ (e : Matrix (Fin 2) (Fin 2) ℚ) (he : IsIdempotentElem e)
      (c : cyclicCohomology ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ 0),
      cyclicCohomology.evenPairing e he 1
        (cyclicCohomology.periodicityZero ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ c) = 1 := by
  let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    simp [e]
  have htr : commutatorSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) ≤
      LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ) :=
    (commutatorSubmodule_le_ker_iff _).2 Matrix.trace_mul_comm
  let c := cyclicCohomology.mk ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ 0
    (traceZeroCocycle_of_commutatorVanishing ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ) htr)
  refine ⟨e, he, c, ?_⟩
  rw [cyclicCohomology.periodicityZero_def,
    cyclicCohomology.evenPairing_periodicity e he 0 (Or.inl rfl) c]
  rw [cyclicCohomology.evenPairing_mk]
  simp [e]

end Witnesses

end RingTheory.CyclicBicomplexInterop
