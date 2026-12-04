/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein

import Mathlib.Algebra.Field.ZMod

/-!
# Lens Space Cohomology, Bockstein Derivations, Cyclic Fourier Blocks, and Steenrod Sign Factors

This module develops unit pullback scaling factors for weighted lens spaces
(`AlgebraicTopology.stdLensWeights`, `AlgebraicTopology.lensPullbackScaleUnit`,
`AlgebraicTopology.lensPullbackScale`), graded Bockstein operators, differentials, and cellular lens
space bases (`AlgebraicTopology.BocksteinOperator`, `AlgebraicTopology.IsBocksteinDifferential`,
`AlgebraicTopology.IsLensCellularBasis`), bridges `TauCeti`'s singular cohomology connecting
morphism (`TopCat.singularCohomologyBockstein`) to reduced Bockstein differentials
(`TopCat.singularCohomologyReducedBockstein`,
`TopCat.isBocksteinDifferential_singularCohomologyReducedBockstein`), constructs the canonical
graded commutative lens space cohomology algebra `AlgebraicTopology.LensCohomology` with its
Koszul-signed graded Leibniz derivation, and formalizes cyclic coordinate shifts, barycentric
diagonal projections, real Discrete Fourier Transform rotation blocks, and Steenrod's invertible
prime sign-factorial coefficient (`AlgebraicTopology.steenrodNu`), all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `AlgebraicTopology.stdLensWeights`, `AlgebraicTopology.lensPullbackScaleUnit`,
  `AlgebraicTopology.lensPullbackScale`: unit weights and pullback scaling factors.
- `AlgebraicTopology.BocksteinOperator`, `AlgebraicTopology.IsBocksteinDifferential`,
  `AlgebraicTopology.IsLensCellularBasis`: Bockstein operators, cochain differentials, and
  cellular lens space bases.
- `TopCat.singularCohomologyReducedBockstein`,
  `TopCat.singularCohomologyReducedBocksteinOperator`: reduced singular Bockstein operator
  `g_* ∘ δ_n` on `X.singularCohomology R k Q` for any short exact coefficient sequence
  `0 ⟶ M ⟶ M ⟶ Q ⟶ 0`.
- `AlgebraicTopology.LensCohomology`, `AlgebraicTopology.LensCohomology.ofRing`,
  `AlgebraicTopology.LensCohomology.toRing`, `AlgebraicTopology.LensCohomology.omega`: canonical
  graded commutative lens space cohomology `R`-algebra (`DirectSum.GCommRing` and
  `DirectSum.GAlgebra`) and its cellular generators.
- `AlgebraicTopology.cyclicShiftLinear`, `AlgebraicTopology.diagEmbed`,
  `AlgebraicTopology.diagSubmodule`, `AlgebraicTopology.coordSumLinear`,
  `AlgebraicTopology.zeroSumSubmodule`, `AlgebraicTopology.barycenterLinear`,
  `AlgebraicTopology.diagProjLinear`: cyclic coordinate shift, diagonal/zero-sum submodules, and
  barycentric diagonal projection.
- `AlgebraicTopology.dftConst`, `AlgebraicTopology.dftCos`, `AlgebraicTopology.dftSin`: real
  Discrete Fourier Transform entries.
- `AlgebraicTopology.steenrodNu`, `AlgebraicTopology.steenrodNuLinearEquiv`,
  `AlgebraicTopology.negSteenrodNuLinearEquiv`: Steenrod's prime sign-factorial factor and
  `(ZMod p)`-linear automorphisms.

## Main results

- `AlgebraicTopology.lensPullbackScaleUnit_mul_prod`,
  `AlgebraicTopology.lensPullbackScale_mul_prod`: inverse identities for pullback scaling factors
  and unit weights.
- `TopCat.singularCohomologyReducedBockstein_comp`,
  `TopCat.isBocksteinDifferential_singularCohomologyReducedBockstein`: exactness gives
  `β_{n+1} ∘ β_n = 0` for reduced singular Bockstein operators.
- `AlgebraicTopology.LensCohomology.instGCommRing`,
  `AlgebraicTopology.LensCohomology.instGAlgebra`,
  `AlgebraicTopology.LensCohomology.instIsBocksteinDifferential`,
  `AlgebraicTopology.LensCohomology.bockstein_gMul`,
  `AlgebraicTopology.LensCohomology.instIsLensCellularBasis`: graded commutative `R`-algebra
  structure, Koszul-signed graded Leibniz derivation rule, and cellular basis structure on
  `LensCohomology R`, together with positive and negative witnesses.
- `AlgebraicTopology.coordSumLinear_cyclicShiftLinear`,
  `AlgebraicTopology.barycenterLinear_diagEmbed`, `AlgebraicTopology.diagProjLinear_idempotent`,
  `AlgebraicTopology.sub_diagProjLinear_mem_zeroSumSubmodule`: cyclic invariance and idempotent
  barycentric decomposition.
- `AlgebraicTopology.dftConst_sq_sum`, `AlgebraicTopology.dftCos_sq_add_dftSin_sq`,
  `AlgebraicTopology.dftCos_succ`, `AlgebraicTopology.dftSin_succ`: real DFT `ℓ²`-norms and `2 × 2`
  orthogonal rotation laws.
- `AlgebraicTopology.steenrodNu_ne_zero`: nonvanishing of Steenrod's sign-factorial factor in
  `ZMod p` for prime `p`.

## References

- N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, `doi:10.1515/9781400881673`, `ISBN 978-0-691-07924-0`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, `ISBN 0-521-79540-0`.
- J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. **67** (1958), no. 1, 150–171,
  `doi:10.2307/1969932`.
- E. H. Spanier, *Algebraic Topology*, Springer-Verlag, 1990 (orig. 1966).

## Tags

lens space, Bockstein, cohomology algebra, Koszul sign, cyclic shift, real DFT, Steenrod operations
-/

public section

namespace AlgebraicTopology

/-! ### Weighted lens space unit tuples and pullback scaling factors -/

section StandardLensWeights

variable (R : Type*) [Monoid R]

/-- The standard unit weight tuple `ℓ_std : Fin n → Rˣ` assigning `1` to every coordinate. -/
@[expose] def stdLensWeights (n : ℕ) : Fin n → Rˣ := fun _ ↦ 1

/-- Definitional unfolding of `stdLensWeights`. -/
theorem stdLensWeights_def (n : ℕ) : stdLensWeights R n = fun _ ↦ (1 : Rˣ) := rfl

/-- Every coordinate of `stdLensWeights R n` equals `1`. -/
@[simp, grind =] theorem stdLensWeights_apply (n : ℕ) (j : Fin n) : stdLensWeights R n j = 1 := rfl

end StandardLensWeights

section LensPullbackScale

variable {R : Type*} [CommMonoid R]

/-- The unit pullback scaling factor `∏ j : Fin n, (ℓ j)⁻¹` in `Rˣ` associated with a tuple of
units `ℓ : Fin n → Rˣ`. -/
@[expose] def lensPullbackScaleUnit {n : ℕ} (ℓ : Fin n → Rˣ) : Rˣ := ∏ j : Fin n, (ℓ j)⁻¹

/-- Definitional unfolding of `lensPullbackScaleUnit`. -/
theorem lensPullbackScaleUnit_def {n : ℕ} (ℓ : Fin n → Rˣ) :
    lensPullbackScaleUnit ℓ = ∏ j : Fin n, (ℓ j)⁻¹ := rfl

/-- The underlying pullback scaling factor `∏ j : Fin n, ↑((ℓ j)⁻¹)` in `R`. -/
@[expose] def lensPullbackScale {n : ℕ} (ℓ : Fin n → Rˣ) : R := ∏ j : Fin n, ((ℓ j)⁻¹ : Rˣ).val

/-- Definitional unfolding of `lensPullbackScale`. -/
theorem lensPullbackScale_def {n : ℕ} (ℓ : Fin n → Rˣ) :
    lensPullbackScale ℓ = ∏ j : Fin n, ((ℓ j)⁻¹ : Rˣ).val := rfl

/-- Coercing `lensPullbackScaleUnit ℓ` to `R` yields `lensPullbackScale ℓ`. -/
@[simp, grind =] theorem coe_lensPullbackScaleUnit {n : ℕ} (ℓ : Fin n → Rˣ) :
    ((lensPullbackScaleUnit ℓ : Rˣ) : R) = lensPullbackScale ℓ :=
  map_prod (Units.coeHom R) (fun j ↦ (ℓ j)⁻¹) Finset.univ

variable (R) in
/-- On the standard weight tuple `stdLensWeights R n`, `lensPullbackScaleUnit` equals `1`. -/
@[simp, grind =] theorem lensPullbackScaleUnit_stdLensWeights (n : ℕ) :
    lensPullbackScaleUnit (stdLensWeights R n) = (1 : Rˣ) := by simp [lensPullbackScaleUnit_def]

variable (R) in
/-- On the standard weight tuple `stdLensWeights R n`, `lensPullbackScale` equals `1`. -/
@[simp, grind =] theorem lensPullbackScale_stdLensWeights (n : ℕ) :
    lensPullbackScale (stdLensWeights R n) = (1 : R) := by simp [lensPullbackScale_def]

/-- Right inverse identity in `Rˣ`: `lensPullbackScaleUnit ℓ * ∏ j, ℓ j = 1`. -/
theorem lensPullbackScaleUnit_mul_prod {n : ℕ} (ℓ : Fin n → Rˣ) :
    lensPullbackScaleUnit ℓ * (∏ j : Fin n, ℓ j) = 1 := by
  rw [lensPullbackScaleUnit_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ inv_mul_cancel (ℓ j)

/-- Left inverse identity in `Rˣ`: `(∏ j, ℓ j) * lensPullbackScaleUnit ℓ = 1`. -/
theorem prod_mul_lensPullbackScaleUnit {n : ℕ} (ℓ : Fin n → Rˣ) :
    (∏ j : Fin n, ℓ j) * lensPullbackScaleUnit ℓ = 1 := by
  rw [mul_comm, lensPullbackScaleUnit_mul_prod]

/-- Right inverse identity in `R`: `lensPullbackScale ℓ * ∏ j, (ℓ j : R) = 1`. -/
theorem lensPullbackScale_mul_prod {n : ℕ} (ℓ : Fin n → Rˣ) :
    lensPullbackScale ℓ * (∏ j : Fin n, (ℓ j : R)) = 1 := by
  rw [lensPullbackScale_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ Units.inv_mul (ℓ j)

/-- Left inverse identity in `R`: `(∏ j, (ℓ j : R)) * lensPullbackScale ℓ = 1`. -/
theorem prod_mul_lensPullbackScale {n : ℕ} (ℓ : Fin n → Rˣ) :
    (∏ j : Fin n, (ℓ j : R)) * lensPullbackScale ℓ = 1 := by
  rw [mul_comm, lensPullbackScale_mul_prod]

end LensPullbackScale

/-! ### Graded Bockstein operators, differentials, and cellular lens space bases -/

/-- A Bockstein operator on an `ℕ`-graded `R`-module `A` consists of `R`-linear maps
`β_k : A k →ₗ[R] A (k + 1)` for all `k : ℕ`. -/
class BocksteinOperator (R : Type*) [Semiring R] (A : ℕ → Type*)
    [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)] where
  /-- The degree-`k` `R`-linear Bockstein homomorphism `β_k : A k →ₗ[R] A (k + 1)`. -/
  bockstein (k : ℕ) : A k →ₗ[R] A (k + 1)

/-- `IsBocksteinDifferential R A` asserts that the `BocksteinOperator` on `A` satisfies the cochain
differential identity `β_{k+1} ∘ β_k = 0` in every degree `k : ℕ`. -/
class IsBocksteinDifferential (R : Type*) [Semiring R] (A : ℕ → Type*)
    [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)] [BocksteinOperator R A] : Prop where
  /-- Cochain differential identity `β_{k+1} ∘ β_k = 0` for all `k : ℕ`. -/
  bockstein_comp_bockstein (k : ℕ) :
    (BocksteinOperator.bockstein (R := R) (A := A) (k + 1)).comp
      (BocksteinOperator.bockstein (R := R) (A := A) k) = 0

/-- Characterization of `IsBocksteinDifferential` by `β_{k+1} ∘ β_k = 0` for all `k : ℕ`. -/
theorem isBocksteinDifferential_iff (R : Type*) [Semiring R] (A : ℕ → Type*)
    [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)] [BocksteinOperator R A] :
    IsBocksteinDifferential R A ↔
      ∀ k : ℕ,
        (BocksteinOperator.bockstein (R := R) (A := A) (k + 1)).comp
          (BocksteinOperator.bockstein (R := R) (A := A) k) = 0 :=
  ⟨fun h ↦ h.bockstein_comp_bockstein, fun h ↦ ⟨h⟩⟩

namespace IsBocksteinDifferential

attribute [simp, grind =] IsBocksteinDifferential.bockstein_comp_bockstein

/-- Applying a Bockstein differential twice to any homogeneous class `x : A k` yields `0`. -/
@[simp, grind =] theorem bockstein_bockstein_apply (R : Type*) [Semiring R] {A : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]
    [BocksteinOperator R A] [IsBocksteinDifferential R A] (k : ℕ) (x : A k) :
    BocksteinOperator.bockstein (R := R) (k + 1)
      (BocksteinOperator.bockstein (R := R) k x) = 0 :=
  DFunLike.congr_fun (bockstein_comp_bockstein (R := R) (A := A) k) x

end IsBocksteinDifferential

/-- On an `ℕ`-graded `R`-module `A` with graded multiplication (`GradedMonoid.GMul A`) and a
`BocksteinOperator R A`, a homogeneous family `ω : ∀ k, A k` is a *cellular lens space basis* if
`β` is a Bockstein differential and for all `i, j : ℕ`: `β_{2i+1}(ω_{2i+1}) = ω_{2i+2}`,
`β_{2i}(ω_{2i}) = 0`, `ω_{2i} ⌣ ω_{2j} = ω_{2i+2j}`, and `ω_{2i} ⌣ ω_1 = ω_{2i+1}`. -/
class IsLensCellularBasis (R : Type*) [Semiring R] {A : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)] [GradedMonoid.GMul A]
    [BocksteinOperator R A] (ω : ∀ k : ℕ, A k) : Prop extends
    IsBocksteinDifferential R A where
  /-- On odd-degree cellular generators, `β_{2i+1}(ω_{2i+1}) = ω_{2i+2}`. -/
  bockstein_omega_odd (i : ℕ) :
    BocksteinOperator.bockstein (R := R) (2 * i + 1) (ω (2 * i + 1)) = ω (2 * i + 2)
  /-- On even-degree cellular generators, `β_{2i}(ω_{2i}) = 0`. -/
  bockstein_omega_even (i : ℕ) :
    BocksteinOperator.bockstein (R := R) (2 * i) (ω (2 * i)) = 0
  /-- Graded multiplication on even-degree generators satisfies `ω_{2i} ⌣ ω_{2j} = ω_{2i+2j}`. -/
  gMul_omega_even (i j : ℕ) :
    GradedMonoid.GMul.mul (ω (2 * i)) (ω (2 * j)) = ω (2 * i + 2 * j)
  /-- Odd-degree generators factor as `ω_{2i} ⌣ ω_1 = ω_{2i+1}`. -/
  gMul_omega_odd (i : ℕ) :
    GradedMonoid.GMul.mul (ω (2 * i)) (ω 1) = ω (2 * i + 1)

/-- Characterization of `IsLensCellularBasis` by its Bockstein and cup-product laws. -/
theorem isLensCellularBasis_iff (R : Type*) [Semiring R] {A : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)] [GradedMonoid.GMul A]
    [BocksteinOperator R A] (ω : ∀ k : ℕ, A k) :
    IsLensCellularBasis R ω ↔
      (∀ i : ℕ,
        BocksteinOperator.bockstein (R := R) (2 * i + 1) (ω (2 * i + 1)) = ω (2 * i + 2)) ∧
      (∀ i : ℕ, BocksteinOperator.bockstein (R := R) (2 * i) (ω (2 * i)) = 0) ∧
      (∀ i j : ℕ, GradedMonoid.GMul.mul (ω (2 * i)) (ω (2 * j)) = ω (2 * i + 2 * j)) ∧
      (∀ i : ℕ, GradedMonoid.GMul.mul (ω (2 * i)) (ω 1) = ω (2 * i + 1)) ∧
      (∀ k : ℕ,
        (BocksteinOperator.bockstein (R := R) (A := A) (k + 1)).comp
          (BocksteinOperator.bockstein (R := R) (A := A) k) = 0) :=
  ⟨fun h ↦ ⟨h.bockstein_omega_odd, h.bockstein_omega_even, h.gMul_omega_even, h.gMul_omega_odd,
    h.bockstein_comp_bockstein⟩,
    fun ⟨ho, he, hme, hmo, hd⟩ ↦
      { bockstein_comp_bockstein := hd, bockstein_omega_odd := ho,
        bockstein_omega_even := he, gMul_omega_even := hme, gMul_omega_odd := hmo }⟩

namespace IsLensCellularBasis

/-- For any cellular lens space basis `ω`, `β_1(ω_1) = ω_2`. -/
theorem bockstein_omega_one (R : Type*) [Semiring R] {A : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)] [GradedMonoid.GMul A]
    [BocksteinOperator R A] (ω : ∀ k : ℕ, A k) [IsLensCellularBasis R ω] :
    BocksteinOperator.bockstein (R := R) 1 (ω 1) = ω 2 := bockstein_omega_odd (R := R) (ω := ω) 0

/-- For any cellular lens space basis `ω`, `ω_{2i} ⌣ ω_2 = ω_{2i+2}`. -/
theorem gMul_omega_even_succ (R : Type*) [Semiring R] {A : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)] [GradedMonoid.GMul A]
    [BocksteinOperator R A] (ω : ∀ k : ℕ, A k) [IsLensCellularBasis R ω] (i : ℕ) :
    GradedMonoid.GMul.mul (ω (2 * i)) (ω 2) = ω (2 * i + 2) := gMul_omega_even (R := R) (ω := ω) i 1

end IsLensCellularBasis

end AlgebraicTopology

/-! ### `TauCeti` singular cohomology reduced Bockstein bridge -/

namespace TopCat

open CategoryTheory Limits

section SingularReducedBockstein

universe w v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (X : TopCat.{w}) (R : C) [Projective R] (k : Type*) [Ring k] [Linear k C]

/-- For a short exact sequence `0 ⟶ M ⟶f M ⟶g Q ⟶ 0` of coefficients in a `k`-linear abelian
category `C` with coproducts (for instance `C = ModuleCat.{w} k` over any commutative ring `k`),
the reduced singular Bockstein morphism `β_n = g_* ∘ δ_n` on `Hⁿ(X; Q)` in `ModuleCat.{v} k`. -/
@[expose] noncomputable def singularCohomologyReducedBockstein {M Q : C} {f : M ⟶ M} {g : M ⟶ Q}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact) (n : ℕ) :
    X.singularCohomology R k Q n ⟶ X.singularCohomology R k Q (n + 1) :=
  X.singularCohomologyBockstein R k hS n (n + 1) rfl ≫
    HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj X).chainComplex R).linearYonedaObjMap k g) (n + 1)

/-- Definitional unfolding of `singularCohomologyReducedBockstein`. -/
theorem singularCohomologyReducedBockstein_def {M Q : C} {f : M ⟶ M} {g : M ⟶ Q}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact) (n : ℕ) :
    X.singularCohomologyReducedBockstein R k hS n =
      X.singularCohomologyBockstein R k hS n (n + 1) rfl ≫
        HomologicalComplex.homologyMap
          (((TopCat.toSSet.obj X).chainComplex R).linearYonedaObjMap k g) (n + 1) := rfl

/-- Exactness `δ_{n+1} ∘ g_* = 0` (`TopCat.comp_singularCohomologyBockstein`) implies that two
successive reduced singular Bockstein morphisms compose to `0`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyReducedBockstein_comp {M Q : C} {f : M ⟶ M} {g : M ⟶ Q}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact) (n : ℕ) :
    X.singularCohomologyReducedBockstein R k hS n ≫
      X.singularCohomologyReducedBockstein R k hS (n + 1) = 0 := by
  simp only [singularCohomologyReducedBockstein_def, Category.assoc]
  have hmid :
      HomologicalComplex.homologyMap
          (((TopCat.toSSet.obj X).chainComplex R).linearYonedaObjMap k g) (n + 1) ≫
        X.singularCohomologyBockstein R k hS (n + 1) (n + 2) rfl = 0 :=
    X.comp_singularCohomologyBockstein R k hS (n + 1) (n + 2) rfl
  rw [reassoc_of% hmid, zero_comp, comp_zero]

/-- The `AlgebraicTopology.BocksteinOperator` on `fun n ↦ X.singularCohomology R k Q n` induced by
`TopCat.singularCohomologyReducedBockstein`. -/
@[expose, instance_reducible] noncomputable def singularCohomologyReducedBocksteinOperator
    {M Q : C} {f : M ⟶ M} {g : M ⟶ Q} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) :
    AlgebraicTopology.BocksteinOperator k (fun n ↦ X.singularCohomology R k Q n) :=
  ⟨fun n ↦ (X.singularCohomologyReducedBockstein R k hS n).hom⟩

/-- The degree-`n` Bockstein map of `singularCohomologyReducedBocksteinOperator` is the underlying
linear map of `singularCohomologyReducedBockstein`. -/
theorem singularCohomologyReducedBocksteinOperator_bockstein {M Q : C} {f : M ⟶ M} {g : M ⟶ Q}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact) (n : ℕ) :
    (X.singularCohomologyReducedBocksteinOperator R k hS).bockstein n =
      (X.singularCohomologyReducedBockstein R k hS n).hom := rfl

/-- For any space `X : TopCat.{w}` and short exact coefficient sequence `0 ⟶ M ⟶f M ⟶g Q ⟶ 0`
(in particular in `ModuleCat.{w} k` over any commutative ring `k`), the reduced singular Bockstein
operator `β_n = g_* ∘ δ_n` on `X.singularCohomology R k Q` satisfies `IsBocksteinDifferential`. -/
theorem isBocksteinDifferential_singularCohomologyReducedBockstein {M Q : C} {f : M ⟶ M}
    {g : M ⟶ Q} {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact) :
    @AlgebraicTopology.IsBocksteinDifferential k _
      (fun n ↦ X.singularCohomology R k Q n) _ _
      (X.singularCohomologyReducedBocksteinOperator R k hS) := by
  let _ : AlgebraicTopology.BocksteinOperator k (fun n ↦ X.singularCohomology R k Q n) :=
    X.singularCohomologyReducedBocksteinOperator R k hS
  refine ⟨fun n ↦ ?_⟩
  change ((X.singularCohomologyReducedBockstein R k hS (n + 1)).hom).comp
    ((X.singularCohomologyReducedBockstein R k hS n).hom) = 0
  rw [← ModuleCat.hom_comp, X.singularCohomologyReducedBockstein_comp R k hS n, ModuleCat.hom_zero]

end SingularReducedBockstein

end TopCat

namespace AlgebraicTopology

/-! ### Canonical graded lens space cohomology algebra and Koszul Leibniz derivation -/

section LensCohomologyAlgebra

open scoped DirectSum

/-- The `ℕ`-graded lens space cohomology family `H^k_lens(R) ≅_R R` over a commutative ring `R`,
modeling `Λ_R(ω_1) ⊗_R R[ω_2]` with its Bockstein differential. -/
@[expose] def LensCohomology (R : Type*) : ℕ → Type _ := fun _ ↦ R

namespace LensCohomology

/-- Additive commutative group structure on `LensCohomology R k`. -/
instance instAddCommGroup (R : Type*) [CommRing R] (k : ℕ) :
    AddCommGroup (LensCohomology R k) := inferInstanceAs (AddCommGroup R)

/-- `R`-module structure on `LensCohomology R k`. -/
instance instModule (R : Type*) [CommRing R] (k : ℕ) :
    Module R (LensCohomology R k) := inferInstanceAs (Module R R)

/-- Nontriviality of `LensCohomology R k` over any nontrivial type `R`. -/
instance instNontrivial (R : Type*) [Nontrivial R] (k : ℕ) :
    Nontrivial (LensCohomology R k) := inferInstanceAs (Nontrivial R)

/-- Canonical `R`-linear isomorphism `ϕ_k : R ≃ₗ[R] LensCohomology R k`. -/
@[expose] def ofRing (R : Type*) [CommRing R] (k : ℕ) : R ≃ₗ[R] LensCohomology R k :=
  LinearEquiv.refl R R

/-- Definitional unfolding of `ofRing`. -/
theorem ofRing_def (R : Type*) [CommRing R] (k : ℕ) : ofRing R k = LinearEquiv.refl R R := rfl

/-- Canonical coordinate extraction `R`-linear isomorphism `LensCohomology R k ≃ₗ[R] R`. -/
@[expose] def toRing (R : Type*) [CommRing R] (k : ℕ) : LensCohomology R k ≃ₗ[R] R :=
  LinearEquiv.refl R R

/-- Definitional unfolding of `toRing`. -/
theorem toRing_def (R : Type*) [CommRing R] (k : ℕ) : toRing R k = LinearEquiv.refl R R := rfl

section Coordinates

variable {R : Type*} [CommRing R]

/-- Coordinate extraction cancels `ofRing`. -/
@[simp, grind =] theorem toRing_ofRing (k : ℕ) (r : R) : toRing R k (ofRing R k r) = r := rfl

/-- Embedding `ofRing` cancels coordinate extraction `toRing`. -/
@[simp, grind =]
theorem ofRing_toRing (k : ℕ) (x : LensCohomology R k) : ofRing R k (toRing R k x) = x := rfl

/-- The inverse of `ofRing R k` is `toRing R k`. -/
@[simp, grind =] theorem symm_ofRing (k : ℕ) : (ofRing R k).symm = toRing R k := rfl

/-- The inverse of `toRing R k` is `ofRing R k`. -/
@[simp, grind =] theorem symm_toRing (k : ℕ) : (toRing R k).symm = ofRing R k := rfl

/-- Extensionality for homogeneous elements of `LensCohomology R k` via `toRing`. -/
@[ext] theorem ext {k : ℕ} {x y : LensCohomology R k} (h : toRing R k x = toRing R k y) : x = y := h

/-- Transport along degree equality preserves `toRing` coordinates. -/
theorem toRing_eq_rec {u v : ℕ} (h : u = v) (x : LensCohomology R u) :
    toRing R v (h ▸ x) = toRing R u x := by subst h; rfl

/-- Homogeneous elements in `GradedMonoid (LensCohomology R)` are equal when their degrees and
`toRing` coordinates agree. -/
theorem mk_eq_of_toRing_eq {u v : ℕ} {x : LensCohomology R u} {y : LensCohomology R v}
    (h : u = v) (hxy : toRing R u x = toRing R v y) :
    GradedMonoid.mk u x = GradedMonoid.mk v y := by
  subst h; exact congrArg (GradedMonoid.mk u) (ext hxy)

end Coordinates

/-- Multiplicative identity `1 = ϕ_0(1)` in `LensCohomology R 0`. -/
instance instGOne (R : Type*) [CommRing R] : GradedMonoid.GOne (LensCohomology R) where
  one := ofRing R 0 1

/-- The `toRing` coordinate of the graded identity in `LensCohomology R 0` is `1`. -/
@[simp, grind =] theorem toRing_gOne (R : Type*) [CommRing R] :
    toRing R 0 (GradedMonoid.GOne.one : LensCohomology R 0) = 1 := rfl

/-- Graded bi-additive cup product on `LensCohomology R`, vanishing when both input degrees are odd
and multiplying in `R` otherwise. -/
instance instGNonUnitalNonAssocSemiring (R : Type*) [CommRing R] :
    DirectSum.GNonUnitalNonAssocSemiring (LensCohomology R) where
  mul {i j} x y :=
    ofRing R (i + j) (if i % 2 = 1 ∧ j % 2 = 1 then 0 else toRing R i x * toRing R j y)
  mul_zero {_ _} _ := by ext; simp
  zero_mul {_ _} _ := by ext; simp
  mul_add {i j} _ _ _ := by ext; by_cases h : i % 2 = 1 ∧ j % 2 = 1 <;> simp [h, mul_add]
  add_mul {i j} _ _ _ := by ext; by_cases h : i % 2 = 1 ∧ j % 2 = 1 <;> simp [h, add_mul]

/-- Coordinate formula for the graded product `GradedMonoid.GMul.mul` on `LensCohomology R`. -/
@[simp, grind =] theorem toRing_gMul {R : Type*} [CommRing R] (i j : ℕ)
    (x : LensCohomology R i) (y : LensCohomology R j) :
    toRing R (i + j) (GradedMonoid.GMul.mul x y) =
      if i % 2 = 1 ∧ j % 2 = 1 then 0 else toRing R i x * toRing R j y := rfl

/-- Coordinate formula for `DirectSum.gMulHom` on `LensCohomology R`. -/
@[simp, grind =] theorem toRing_gMulHom {R : Type*} [CommRing R] (i j : ℕ)
    (x : LensCohomology R i) (y : LensCohomology R j) :
    toRing R (i + j) (DirectSum.gMulHom (LensCohomology R) x y) =
      if i % 2 = 1 ∧ j % 2 = 1 then 0 else toRing R i x * toRing R j y := rfl

/-- Graded associative monoid structure on `LensCohomology R`. -/
instance instGMonoid (R : Type*) [CommRing R] : GradedMonoid.GMonoid (LensCohomology R) where
  one_mul a := by
    rcases a with ⟨n, x⟩
    change GradedMonoid.mk 0 GradedMonoid.GOne.one * GradedMonoid.mk n x = GradedMonoid.mk n x
    rw [GradedMonoid.mk_mul_mk]
    exact mk_eq_of_toRing_eq (zero_add n) (by rw [toRing_gMul, toRing_gOne]; simp)
  mul_one a := by
    rcases a with ⟨m, x⟩
    change GradedMonoid.mk m x * GradedMonoid.mk 0 GradedMonoid.GOne.one = GradedMonoid.mk m x
    rw [GradedMonoid.mk_mul_mk]
    exact mk_eq_of_toRing_eq (add_zero m) (by rw [toRing_gMul, toRing_gOne]; simp)
  mul_assoc a b c := by
    rcases a, b, c with ⟨⟨i, x⟩, ⟨j, y⟩, ⟨k, z⟩⟩
    change (GradedMonoid.mk i x * GradedMonoid.mk j y) * GradedMonoid.mk k z =
      GradedMonoid.mk i x * (GradedMonoid.mk j y * GradedMonoid.mk k z)
    simp only [GradedMonoid.mk_mul_mk]
    refine mk_eq_of_toRing_eq (add_assoc i j k) ?_
    simp only [toRing_gMul]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    all_goals
      have hij : (i + j) % 2 = (i % 2 + j % 2) % 2 := Nat.add_mod i j 2
      have hjk : (j + k) % 2 = (j % 2 + k % 2) % 2 := Nat.add_mod j k 2
      simp [hi, hj, hk, hij, hjk, mul_assoc]

/-- Graded ring structure `DirectSum.GRing` on `LensCohomology R`. -/
instance instGRing (R : Type*) [CommRing R] : DirectSum.GRing (LensCohomology R) where
  natCast n := ofRing R 0 n
  natCast_zero := by ext; simp
  natCast_succ n := by ext; rw [map_add, toRing_ofRing, toRing_ofRing, toRing_gOne, Nat.cast_succ]
  intCast z := ofRing R 0 z
  intCast_ofNat _ := by ext; simp
  intCast_negSucc_ofNat n := by ext; rw [map_neg, toRing_ofRing, toRing_ofRing, Int.cast_negSucc]

/-- Graded commutative ring structure `DirectSum.GCommRing` on `LensCohomology R` (since odd-odd
products vanish identically in `Λ_R(ω_1) ⊗_R R[ω_2]`), endowing `⨁ k, LensCohomology R k` with a
`CommRing` instance. -/
instance instGCommRing (R : Type*) [CommRing R] :
    DirectSum.GCommRing (LensCohomology R) where
  mul_comm a b := by
    rcases a, b with ⟨⟨i, x⟩, ⟨j, y⟩⟩
    change GradedMonoid.mk i x * GradedMonoid.mk j y = GradedMonoid.mk j y * GradedMonoid.mk i x
    simp only [GradedMonoid.mk_mul_mk]
    refine mk_eq_of_toRing_eq (add_comm i j) ?_
    simp only [toRing_gMul]
    by_cases hij : i % 2 = 1 ∧ j % 2 = 1
    · simp [hij]
    · have hji : ¬ (j % 2 = 1 ∧ i % 2 = 1) := fun h ↦ hij ⟨h.2, h.1⟩
      simp [hij, hji, mul_comm]

/-- Graded `R`-algebra structure `DirectSum.GAlgebra R (LensCohomology R)`, endowing
`⨁ k, LensCohomology R k` with an `Algebra R` instance. -/
instance instGAlgebra (R : Type*) [CommRing R] :
    DirectSum.GAlgebra R (LensCohomology R) where
  toFun := (ofRing R 0).toLinearMap.toAddMonoidHom
  map_one := rfl
  map_mul r s := mk_eq_of_toRing_eq rfl (by
    change toRing R 0 (ofRing R 0 (r * s)) =
      toRing R (0 + 0) (GradedMonoid.GMul.mul (ofRing R 0 r) (ofRing R 0 s))
    rw [toRing_gMul]; simp)
  commutes _ _ := mul_comm _ _
  smul_def r x := by
    rcases x with ⟨k, x⟩
    change GradedMonoid.mk k (r • x) = GradedMonoid.mk 0 (ofRing R 0 r) * GradedMonoid.mk k x
    rw [GradedMonoid.mk_mul_mk]
    exact mk_eq_of_toRing_eq (zero_add k).symm (by rw [map_smul, toRing_gMul, smul_eq_mul]; simp)

/-- Canonical `R`-linear Bockstein operator on `LensCohomology R`, sending `ϕ_k(x)` to `ϕ_{k+1}(x)`
for odd `k` and `0` for even `k`. -/
instance instBocksteinOperator (R : Type*) [CommRing R] :
    BocksteinOperator R (LensCohomology R) where
  bockstein k :=
    if k % 2 = 1 then (ofRing R (k + 1)).toLinearMap.comp (toRing R k).toLinearMap else 0

/-- Coordinate formula for the canonical Bockstein operator on `LensCohomology R`. -/
@[simp, grind =]
theorem toRing_bockstein {R : Type*} [CommRing R] (k : ℕ) (x : LensCohomology R k) :
    toRing R (k + 1) (BocksteinOperator.bockstein (R := R) k x) =
      if k % 2 = 1 then toRing R k x else 0 := by
  change toRing R (k + 1)
    ((if k % 2 = 1 then (ofRing R (k + 1)).toLinearMap.comp (toRing R k).toLinearMap else 0) x) = _
  by_cases hk : k % 2 = 1 <;> simp [hk]

/-- The canonical Bockstein operator on `LensCohomology R` satisfies `IsBocksteinDifferential`. -/
instance instIsBocksteinDifferential (R : Type*) [CommRing R] :
    IsBocksteinDifferential R (LensCohomology R) where
  bockstein_comp_bockstein k := by
    refine LinearMap.ext fun x ↦ ext ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, toRing_bockstein, toRing_bockstein]
    by_cases hk : k % 2 = 1 <;> simp [hk, show k % 2 = 1 → (k + 1) % 2 = 0 by omega]

/-- Koszul-signed graded Leibniz derivation rule on `LensCohomology R`:
`β_{i+j}(x ⌣ y) = β_i(x) ⌣ y + (-1)^i • (x ⌣ β_j(y))`. -/
theorem bockstein_gMul {R : Type*} [CommRing R] (i j : ℕ)
    (x : LensCohomology R i) (y : LensCohomology R j) :
    BocksteinOperator.bockstein (R := R) (i + j) (GradedMonoid.GMul.mul x y) =
      ((by omega : (i + 1) + j = (i + j) + 1) ▸
        GradedMonoid.GMul.mul (BocksteinOperator.bockstein (R := R) i x) y) +
        (-1 : R) ^ i • GradedMonoid.GMul.mul x (BocksteinOperator.bockstein (R := R) j y) := by
  ext
  rw [map_add, map_smul, smul_eq_mul, toRing_eq_rec, toRing_bockstein, toRing_gMul, toRing_gMul,
    show i + j + 1 = i + (j + 1) by omega, toRing_gMul, toRing_bockstein, toRing_bockstein]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hij : (i + j) % 2 = 0 := by omega
    simp [hi, hj, hij]
  · have hij : (i + j) % 2 = 1 := by omega
    simp [hi, hj, hij, Even.neg_one_pow (Nat.even_iff.mpr hi)]
  · have hij : (i + j) % 2 = 1 ∧ (i + 1) % 2 = 0 := by omega
    simp [hi, hj, hij.1, hij.2]
  · have hij : (i + 1) % 2 = 0 ∧ (j + 1) % 2 = 0 := by omega
    simp [hi, hj, hij.1, hij.2, Odd.neg_one_pow (Nat.odd_iff.mpr hi)]

/-- The degree-`k` cellular generator `ω_k = ϕ_k(1)` in `LensCohomology R k`. -/
@[expose] def omega (R : Type*) [CommRing R] (k : ℕ) : LensCohomology R k := ofRing R k 1

/-- Definitional unfolding of `omega`. -/
theorem omega_def (R : Type*) [CommRing R] (k : ℕ) : omega R k = ofRing R k 1 := rfl

/-- The `toRing` coordinate of the cellular generator `omega R k` is `1`. -/
@[simp, grind =]
theorem toRing_omega (R : Type*) [CommRing R] (k : ℕ) : toRing R k (omega R k) = 1 := rfl

/-- Over every commutative ring `R`, `(omega R k)` forms a cellular lens space basis. -/
instance instIsLensCellularBasis (R : Type*) [CommRing R] :
    IsLensCellularBasis R (omega R) where
  bockstein_omega_odd i := by ext; simp [show (2 * i + 1) % 2 = 1 by omega]
  bockstein_omega_even i := by ext; simp [show (2 * i) % 2 = 0 by omega]
  gMul_omega_even i _ := by ext; simp [show (2 * i) % 2 = 0 by omega]
  gMul_omega_odd i := by ext; simp [show (2 * i) % 2 = 0 by omega]

/-- Over any nontrivial commutative ring `R`, every cellular generator `omega R k` is nonzero. -/
theorem omega_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) : omega R k ≠ 0 := by
  intro h; have h1 := congrArg (toRing R k) h
  rw [toRing_omega, map_zero] at h1; exact one_ne_zero h1

/-- Positive `[Nontrivial R]` witness: `LensCohomology R` admits a cellular lens space basis `ω`
with `β_1(ω_1) ≠ 0`. -/
theorem exists_isLensCellularBasis (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (ω : ∀ k : ℕ, LensCohomology R k),
      IsLensCellularBasis R ω ∧ BocksteinOperator.bockstein (R := R) 1 (ω 1) ≠ 0 := by
  refine ⟨omega R, inferInstance, ?_⟩
  rw [IsLensCellularBasis.bockstein_omega_one R (omega R)]
  exact omega_ne_zero R 2

/-- Degenerate `BocksteinOperator` on `LensCohomology R` vanishing identically in every degree. -/
@[expose, instance_reducible] def zeroBocksteinOperator (R : Type*) [CommRing R] :
    BocksteinOperator R (LensCohomology R) := ⟨fun _ ↦ 0⟩

/-- In every degree `k`, `zeroBocksteinOperator R` acts as the zero linear map. -/
theorem zeroBocksteinOperator_bockstein (R : Type*) [CommRing R] (k : ℕ) :
    (zeroBocksteinOperator R).bockstein k = 0 := rfl

/-- Over any nontrivial commutative ring `R`, the zero `BocksteinOperator` fails
`IsLensCellularBasis` on `omega R`. -/
theorem not_isLensCellularBasis_zeroBockstein (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ @IsLensCellularBasis R _ (LensCohomology R) _ _ _ (zeroBocksteinOperator R) (omega R) := by
  let _ : BocksteinOperator R (LensCohomology R) := zeroBocksteinOperator R
  intro h
  have h1 := congrArg (toRing R 2) (IsLensCellularBasis.bockstein_omega_one R (omega R))
  change toRing R 2 ((0 : LensCohomology R 1 →ₗ[R] LensCohomology R 2) (omega R 1)) =
    toRing R 2 (omega R 2) at h1
  simp only [LinearMap.zero_apply, map_zero, toRing_omega, zero_ne_one] at h1

/-- Non-tautology witness for `IsLensCellularBasis` over any nontrivial commutative ring `R`. -/
theorem exists_not_isLensCellularBasis (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (inst : BocksteinOperator R (LensCohomology R)),
      ¬ @IsLensCellularBasis R _ (LensCohomology R) _ _ _ inst (omega R) :=
  ⟨zeroBocksteinOperator R, not_isLensCellularBasis_zeroBockstein R⟩

/-- Uniform coordinate-shift `BocksteinOperator` on `LensCohomology R` sending `ϕ_k(x) ↦ ϕ_{k+1}(x)`
in every degree `k : ℕ`. -/
@[expose, instance_reducible] def shiftBocksteinOperator (R : Type*) [CommRing R] :
    BocksteinOperator R (LensCohomology R) :=
  ⟨fun k ↦ (ofRing R (k + 1)).toLinearMap.comp (toRing R k).toLinearMap⟩

/-- Evaluation of the degree-`k` Bockstein map of `shiftBocksteinOperator R`. -/
theorem shiftBocksteinOperator_bockstein (R : Type*) [CommRing R] (k : ℕ) :
    (shiftBocksteinOperator R).bockstein k =
      (ofRing R (k + 1)).toLinearMap.comp (toRing R k).toLinearMap := rfl

/-- Over any nontrivial commutative ring `R`, the uniform shift `shiftBocksteinOperator` fails
`IsBocksteinDifferential`. -/
theorem not_isBocksteinDifferential_shiftBockstein (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ @IsBocksteinDifferential R _ (LensCohomology R) _ _ (shiftBocksteinOperator R) := by
  let _ : BocksteinOperator R (LensCohomology R) := shiftBocksteinOperator R
  intro h
  have h0 := congrArg (toRing R 2)
    (IsBocksteinDifferential.bockstein_bockstein_apply R 0 (omega R 0))
  change toRing R 2
    ((ofRing R 2).toLinearMap ((toRing R 1).toLinearMap
      ((ofRing R 1).toLinearMap ((toRing R 0).toLinearMap (omega R 0))))) = 0 at h0
  simp only [LinearEquiv.coe_coe, toRing_omega, toRing_ofRing, one_ne_zero] at h0

/-- Non-tautology witness for `IsBocksteinDifferential` over any nontrivial commutative ring `R`. -/
theorem exists_not_isBocksteinDifferential (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (inst : BocksteinOperator R (LensCohomology R)),
      ¬ @IsBocksteinDifferential R _ (LensCohomology R) _ _ inst :=
  ⟨shiftBocksteinOperator R, not_isBocksteinDifferential_shiftBockstein R⟩

end LensCohomology

end LensCohomologyAlgebra

/-! ### Cyclic coordinate shift, diagonal & zero-sum submodules, and barycentric projection -/

section CyclicShiftAndDiagonal

variable {R : Type*} [Semiring R] {p : ℕ} {V : Type*} [AddCommMonoid V] [Module R V]

variable (R p V) in
/-- Cyclic coordinate shift `σ_cyc : (Fin p → V) →ₗ[R] (Fin p → V)` acting via `finRotate p`. -/
@[expose] def cyclicShiftLinear : (Fin p → V) →ₗ[R] (Fin p → V) where
  toFun x i := x (finRotate p i); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional unfolding of `cyclicShiftLinear`. -/
theorem cyclicShiftLinear_def :
    (cyclicShiftLinear R p V : (Fin p → V) → (Fin p → V)) = fun x i ↦ x (finRotate p i) := rfl

/-- Coordinatewise evaluation of `cyclicShiftLinear`. -/
@[simp, grind =] theorem cyclicShiftLinear_apply (x : Fin p → V) (i : Fin p) :
    cyclicShiftLinear R p V x i = x (finRotate p i) := rfl

variable (R p V) in
/-- Diagonal embedding `Δ : V →ₗ[R] (Fin p → V)` sending `v` to the constant tuple `fun _ ↦ v`. -/
@[expose] def diagEmbed : V →ₗ[R] (Fin p → V) where
  toFun v _ := v; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional unfolding of `diagEmbed`. -/
theorem diagEmbed_def : (diagEmbed R p V : V → (Fin p → V)) = fun v _ ↦ v := rfl

/-- Every coordinate of `diagEmbed R p V v` equals `v`. -/
@[simp, grind =] theorem diagEmbed_apply (v : V) (i : Fin p) : diagEmbed R p V v i = v := rfl

variable (p) in
/-- Every diagonal tuple `diagEmbed R p V v` is fixed by `cyclicShiftLinear`. -/
@[simp, grind =] theorem cyclicShiftLinear_diagEmbed (v : V) :
    cyclicShiftLinear R p V (diagEmbed R p V v) = diagEmbed R p V v := rfl

variable (R p V) in
/-- Operator identity `σ_cyc ∘ Δ = Δ`. -/
@[simp, grind =] theorem cyclicShiftLinear_comp_diagEmbed :
    (cyclicShiftLinear R p V).comp (diagEmbed R p V) = diagEmbed R p V := rfl

variable (R p V) in
/-- The diagonal submodule `Δ̃(p, V) = LinearMap.range (diagEmbed R p V)` in `Fin p → V`. -/
@[expose] def diagSubmodule : Submodule R (Fin p → V) := LinearMap.range (diagEmbed R p V)

/-- Definitional unfolding of `diagSubmodule`. -/
theorem diagSubmodule_def : diagSubmodule R p V = LinearMap.range (diagEmbed R p V) := rfl

/-- Membership criterion for `diagSubmodule R p V`. -/
@[grind =] theorem mem_diagSubmodule_iff (x : Fin p → V) :
    x ∈ diagSubmodule R p V ↔ ∃ v : V, diagEmbed R p V v = x := Iff.rfl

variable (p) in
/-- `diagEmbed R p V v` lies in `diagSubmodule R p V`. -/
theorem diagEmbed_mem_diagSubmodule (v : V) : diagEmbed R p V v ∈ diagSubmodule R p V := ⟨v, rfl⟩

variable (R p V) in
/-- Coordinate summation `Σ_p : (Fin p → V) →ₗ[R] V` sending `x ↦ ∑ i : Fin p, x i`. -/
@[expose] def coordSumLinear : (Fin p → V) →ₗ[R] V where
  toFun x := ∑ i : Fin p, x i; map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.smul_sum]

/-- Definitional unfolding of `coordSumLinear`. -/
theorem coordSumLinear_def :
    (coordSumLinear R p V : (Fin p → V) → V) = fun x ↦ ∑ i : Fin p, x i := rfl

/-- Evaluation of `coordSumLinear` as the sum over `Fin p`. -/
@[simp, grind =]
theorem coordSumLinear_apply (x : Fin p → V) : coordSumLinear R p V x = ∑ i : Fin p, x i := rfl

variable (R p V) in
/-- The zero-sum complement submodule `Δ̃^⊥(p, V) = LinearMap.ker (coordSumLinear R p V)`. -/
@[expose] def zeroSumSubmodule : Submodule R (Fin p → V) := LinearMap.ker (coordSumLinear R p V)

/-- Definitional unfolding of `zeroSumSubmodule`. -/
theorem zeroSumSubmodule_def : zeroSumSubmodule R p V = LinearMap.ker (coordSumLinear R p V) := rfl

/-- Membership criterion for `zeroSumSubmodule R p V`: the coordinate sum vanishes. -/
@[simp, grind =] theorem mem_zeroSumSubmodule_iff (x : Fin p → V) :
    x ∈ zeroSumSubmodule R p V ↔ ∑ i : Fin p, x i = 0 := Iff.rfl

variable (p) in
/-- Coordinate summation is invariant under cyclic coordinate shift: `Σ_p(σ_cyc(x)) = Σ_p(x)`. -/
theorem coordSumLinear_cyclicShiftLinear (x : Fin p → V) :
    coordSumLinear R p V (cyclicShiftLinear R p V x) = coordSumLinear R p V x := by
  simp only [coordSumLinear_apply, cyclicShiftLinear_apply]
  exact Equiv.sum_comp (finRotate p) x

variable (R p V) in
/-- Operator identity `Σ_p ∘ σ_cyc = Σ_p`. -/
@[simp, grind =] theorem coordSumLinear_comp_cyclicShiftLinear :
    (coordSumLinear R p V).comp (cyclicShiftLinear R p V) = coordSumLinear R p V :=
  LinearMap.ext (coordSumLinear_cyclicShiftLinear p)

variable (p) in
/-- `zeroSumSubmodule` is invariant under `cyclicShiftLinear`. -/
theorem cyclicShiftLinear_mem_zeroSumSubmodule {x : Fin p → V}
    (hx : x ∈ zeroSumSubmodule R p V) :
    cyclicShiftLinear R p V x ∈ zeroSumSubmodule R p V := by
  rw [mem_zeroSumSubmodule_iff] at hx ⊢
  rw [← coordSumLinear_apply (R := R), coordSumLinear_cyclicShiftLinear,
    coordSumLinear_apply, hx]

variable (p) in
/-- Coordinate summation on a diagonal tuple evaluates to `Σ_p(Δ(v)) = p • v`. -/
theorem coordSumLinear_diagEmbed (v : V) :
    coordSumLinear R p V (diagEmbed R p V v) = p • v := by
  simp only [coordSumLinear_apply, diagEmbed_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]

end CyclicShiftAndDiagonal

section BarycenterMonoid

variable {p : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]

variable (p V) in
/-- Real barycenter map `bary_p : (Fin p → V) →ₗ[ℝ] V` sending `x ↦ (p : ℝ)⁻¹ • ∑ i, x i`. -/
@[expose] noncomputable def barycenterLinear : (Fin p → V) →ₗ[ℝ] V :=
  (p : ℝ)⁻¹ • coordSumLinear ℝ p V

/-- Definitional unfolding of `barycenterLinear`. -/
theorem barycenterLinear_def : barycenterLinear p V = (p : ℝ)⁻¹ • coordSumLinear ℝ p V := rfl

/-- Evaluation of `barycenterLinear` as `(p : ℝ)⁻¹ • ∑ i : Fin p, x i`. -/
@[simp, grind =] theorem barycenterLinear_apply (x : Fin p → V) :
    barycenterLinear p V x = (p : ℝ)⁻¹ • ∑ i : Fin p, x i := rfl

variable (p) in
/-- `barycenterLinear` is invariant under `cyclicShiftLinear`. -/
theorem barycenterLinear_cyclicShiftLinear (x : Fin p → V) :
    barycenterLinear p V (cyclicShiftLinear ℝ p V x) = barycenterLinear p V x := by
  simp only [barycenterLinear_def, LinearMap.smul_apply, coordSumLinear_cyclicShiftLinear]

/-- For `1 ≤ p`, `bary_p(Δ(v)) = v`. -/
theorem barycenterLinear_diagEmbed (hp : 1 ≤ p) (v : V) :
    barycenterLinear p V (diagEmbed ℝ p V v) = v := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [barycenterLinear_apply, diagEmbed_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hp0, one_smul]

/-- `barycenterLinear` vanishes on `zeroSumSubmodule ℝ p V`. -/
theorem barycenterLinear_eq_zero_of_mem_zeroSumSubmodule {x : Fin p → V}
    (hx : x ∈ zeroSumSubmodule ℝ p V) :
    barycenterLinear p V x = 0 := by
  rw [barycenterLinear_apply, (mem_zeroSumSubmodule_iff x).mp hx, smul_zero]

variable (p V) in
/-- Real diagonal projection `P_Δ = Δ ∘ bary_p : (Fin p → V) →ₗ[ℝ] (Fin p → V)`. -/
@[expose] noncomputable def diagProjLinear : (Fin p → V) →ₗ[ℝ] (Fin p → V) :=
  (diagEmbed ℝ p V).comp (barycenterLinear p V)

/-- Definitional unfolding of `diagProjLinear`. -/
theorem diagProjLinear_def :
    diagProjLinear p V = (diagEmbed ℝ p V).comp (barycenterLinear p V) := rfl

/-- Coordinatewise evaluation of `diagProjLinear`. -/
@[simp, grind =] theorem diagProjLinear_apply (x : Fin p → V) (i : Fin p) :
    diagProjLinear p V x i = (p : ℝ)⁻¹ • ∑ j : Fin p, x j := rfl

/-- For `1 ≤ p`, `diagProjLinear` fixes every diagonal tuple `diagEmbed ℝ p V v`. -/
@[simp, grind =] theorem diagProjLinear_diagEmbed (hp : 1 ≤ p) (v : V) :
    diagProjLinear p V (diagEmbed ℝ p V v) = diagEmbed ℝ p V v := by
  simp only [diagProjLinear_def, LinearMap.comp_apply, barycenterLinear_diagEmbed hp]

variable (p) in
/-- Every image of `diagProjLinear` lies in `diagSubmodule ℝ p V`. -/
theorem diagProjLinear_mem_diagSubmodule (x : Fin p → V) :
    diagProjLinear p V x ∈ diagSubmodule ℝ p V := ⟨barycenterLinear p V x, rfl⟩

/-- For `1 ≤ p`, `diagProjLinear` is idempotent on elements: `P_Δ(P_Δ(x)) = P_Δ(x)`. -/
theorem diagProjLinear_idempotent (hp : 1 ≤ p) (x : Fin p → V) :
    diagProjLinear p V (diagProjLinear p V x) = diagProjLinear p V x := by
  simp only [diagProjLinear_def, LinearMap.comp_apply, barycenterLinear_diagEmbed hp]

/-- For `1 ≤ p`, `diagProjLinear` is idempotent as a linear endomorphism: `P_Δ ∘ P_Δ = P_Δ`. -/
theorem diagProjLinear_comp_self (hp : 1 ≤ p) :
    (diagProjLinear p V).comp (diagProjLinear p V) = diagProjLinear p V :=
  LinearMap.ext (diagProjLinear_idempotent hp)

/-- `diagProjLinear` vanishes on `zeroSumSubmodule ℝ p V`. -/
theorem diagProjLinear_eq_zero_of_mem_zeroSumSubmodule {x : Fin p → V}
    (hx : x ∈ zeroSumSubmodule ℝ p V) :
    diagProjLinear p V x = 0 := by
  simp only [diagProjLinear_def, LinearMap.comp_apply,
    barycenterLinear_eq_zero_of_mem_zeroSumSubmodule hx, map_zero]

end BarycenterMonoid

section BarycenterGroup

variable {p : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For `1 ≤ p` in any real vector space `V`, `x - P_Δ(x)` lies in `zeroSumSubmodule ℝ p V`. -/
theorem sub_diagProjLinear_mem_zeroSumSubmodule (hp : 1 ≤ p) (x : Fin p → V) :
    x - diagProjLinear p V x ∈ zeroSumSubmodule ℝ p V := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_zeroSumSubmodule_iff]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, diagProjLinear_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ hp0, one_smul, sub_self]

end BarycenterGroup

/-! ### Real Discrete Fourier Transform entries and `2 × 2` orthogonal rotation formulas -/

section RealDFT

/-- The constant-mode real Discrete Fourier Transform entry `u_p = 1 / √p`. -/
@[expose] noncomputable def dftConst (p : ℕ) : ℝ := 1 / Real.sqrt p

/-- Definitional unfolding of `dftConst`. -/
theorem dftConst_def (p : ℕ) : dftConst p = 1 / Real.sqrt p := rfl

/-- For `1 ≤ p`, `dftConst p` has unit `ℓ²`-norm over `Fin p`: `∑ _ : Fin p, (dftConst p)^2 = 1`. -/
theorem dftConst_sq_sum {p : ℕ} (hp : 1 ≤ p) :
    (∑ _ : Fin p, dftConst p ^ 2) = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  simp only [dftConst_def, one_div, inv_pow, Real.sq_sqrt hp_nonneg, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hp0]

/-- The cosine-mode real Discrete Fourier Transform entry
`v_{p,j}(k) = √(2 / p) * cos(2π j k / p)`. -/
@[expose] noncomputable def dftCos (p j k : ℕ) : ℝ :=
  Real.sqrt (2 / p) * Real.cos (2 * Real.pi * j * k / p)

/-- Definitional unfolding of `dftCos`. -/
theorem dftCos_def (p j k : ℕ) :
    dftCos p j k = Real.sqrt (2 / p) * Real.cos (2 * Real.pi * j * k / p) := rfl

/-- The sine-mode real Discrete Fourier Transform entry
`w_{p,j}(k) = √(2 / p) * sin(2π j k / p)`. -/
@[expose] noncomputable def dftSin (p j k : ℕ) : ℝ :=
  Real.sqrt (2 / p) * Real.sin (2 * Real.pi * j * k / p)

/-- Definitional unfolding of `dftSin`. -/
theorem dftSin_def (p j k : ℕ) :
    dftSin p j k = Real.sqrt (2 / p) * Real.sin (2 * Real.pi * j * k / p) := rfl

/-- For `1 ≤ p`, the pointwise squared norm of `(dftCos p j k, dftSin p j k)` equals `2 / p`. -/
theorem dftCos_sq_add_dftSin_sq {p : ℕ} (hp : 1 ≤ p) (j k : ℕ) :
    dftCos p j k ^ 2 + dftSin p j k ^ 2 = (2 : ℝ) / p := by
  rw [dftCos_def, dftSin_def]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have h2p : (0 : ℝ) ≤ (2 : ℝ) / p := div_nonneg zero_le_two hp_pos.le
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt h2p]

private lemma dftShift_angle {p : ℕ} (hp : 1 ≤ p) (j k : ℕ) :
    2 * Real.pi * j * ((k + 1 : ℕ) : ℝ) / p = 2 * Real.pi * j / p + 2 * Real.pi * j * k / p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_iff hp0, add_mul, div_mul_cancel₀ _ hp0, div_mul_cancel₀ _ hp0,
    Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]

/-- For `1 ≤ p`, shifting `k ↦ k + 1` transforms `dftCos` by the first row of the `2 × 2`
orthogonal rotation matrix of angle `2π j / p`. -/
theorem dftCos_succ {p : ℕ} (hp : 1 ≤ p) (j k : ℕ) :
    dftCos p j (k + 1) = Real.cos (2 * Real.pi * j / p) * dftCos p j k -
        Real.sin (2 * Real.pi * j / p) * dftSin p j k := by
  rw [dftCos_def, dftCos_def, dftSin_def, dftShift_angle hp j k, Real.cos_add, mul_sub,
    mul_left_comm (Real.sqrt (2 / p)), mul_left_comm (Real.sqrt (2 / p))]

/-- For `1 ≤ p`, shifting `k ↦ k + 1` transforms `dftSin` by the second row of the `2 × 2`
orthogonal rotation matrix of angle `2π j / p`. -/
theorem dftSin_succ {p : ℕ} (hp : 1 ≤ p) (j k : ℕ) :
    dftSin p j (k + 1) = Real.sin (2 * Real.pi * j / p) * dftCos p j k +
        Real.cos (2 * Real.pi * j / p) * dftSin p j k := by
  rw [dftSin_def, dftCos_def, dftSin_def, dftShift_angle hp j k, Real.sin_add, mul_add,
    mul_left_comm (Real.sqrt (2 / p)), mul_left_comm (Real.sqrt (2 / p))]

end RealDFT

/-! ### Steenrod sign-factorial coefficient and `(ZMod p)`-linear automorphisms -/

section SteenrodNu

/-- Steenrod's sign-factorial coefficient
`ν(p, n, i) = (-1)^{i + ⌊p/2⌋ * ⌊n(n+1)/2⌋} * ((⌊p/2⌋)!)^n` in `ZMod p`. -/
@[expose] def steenrodNu (p n i : ℕ) : ZMod p :=
  ((-1 : ZMod p) ^ (i + (p / 2) * (n * (n + 1) / 2))) *
    ((Nat.factorial (p / 2) : ZMod p) ^ n)

/-- Definitional unfolding of `steenrodNu`. -/
theorem steenrodNu_def (p n i : ℕ) :
    steenrodNu p n i = ((-1 : ZMod p) ^ (i + (p / 2) * (n * (n + 1) / 2))) *
        ((Nat.factorial (p / 2) : ZMod p) ^ n) := rfl

/-- For every prime `p` and `n, i : ℕ`, `steenrodNu p n i ≠ 0` in `ZMod p`. -/
theorem steenrodNu_ne_zero (p n i : ℕ) [Fact p.Prime] :
    steenrodNu p n i ≠ 0 := by
  rw [steenrodNu_def]
  have hp : p.Prime := Fact.out
  have hfact : ∀ k < p, (Nat.factorial k : ZMod p) ≠ 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk; rw [Nat.factorial_succ, Nat.cast_mul]
      refine mul_ne_zero ?_ (ih (Nat.lt_of_succ_lt hk))
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk
  have hfact_ne : (Nat.factorial (p / 2) : ZMod p) ≠ 0 :=
    hfact (p / 2) (Nat.div_lt_self hp.pos (by decide))
  have hsign_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact mul_ne_zero (pow_ne_zero _ hsign_ne) (pow_ne_zero _ hfact_ne)

variable (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommMonoid M] [Module (ZMod p) M]

/-- `(ZMod p)`-linear automorphism of `M` given by scalar multiplication by `steenrodNu p n i`. -/
@[expose] def steenrodNuLinearEquiv (n i : ℕ) : M ≃ₗ[ZMod p] M where
  toFun x := steenrodNu p n i • x; map_add' := smul_add _; map_smul' c x := smul_comm _ c x
  invFun x := (steenrodNu p n i)⁻¹ • x
  left_inv x := by dsimp only; exact inv_smul_smul₀ (steenrodNu_ne_zero p n i) x
  right_inv x := by dsimp only; exact smul_inv_smul₀ (steenrodNu_ne_zero p n i) x

/-- Definitional unfolding of `steenrodNuLinearEquiv`. -/
theorem steenrodNuLinearEquiv_def (n i : ℕ) :
    (steenrodNuLinearEquiv p M n i : M → M) = fun x ↦ steenrodNu p n i • x := rfl

/-- Evaluation of `steenrodNuLinearEquiv` as scalar multiplication by `steenrodNu p n i`. -/
@[simp, grind =] theorem steenrodNuLinearEquiv_apply (n i : ℕ) (x : M) :
    steenrodNuLinearEquiv p M n i x = steenrodNu p n i • x := rfl

/-- Evaluation of `(steenrodNuLinearEquiv p M n i).symm` as scalar multiplication by
`(steenrodNu p n i)⁻¹`. -/
@[simp, grind =] theorem steenrodNuLinearEquiv_symm_apply (n i : ℕ) (x : M) :
    (steenrodNuLinearEquiv p M n i).symm x = (steenrodNu p n i)⁻¹ • x := rfl

/-- `(ZMod p)`-linear automorphism of `M` given by scalar multiplication by `-steenrodNu p n i`. -/
@[expose] def negSteenrodNuLinearEquiv (n i : ℕ) : M ≃ₗ[ZMod p] M where
  toFun x := (-steenrodNu p n i) • x; map_add' := smul_add _; map_smul' c x := smul_comm _ c x
  invFun x := (-steenrodNu p n i)⁻¹ • x
  left_inv x := by dsimp only; exact inv_smul_smul₀ (neg_ne_zero.mpr (steenrodNu_ne_zero p n i)) x
  right_inv x := by dsimp only; exact smul_inv_smul₀ (neg_ne_zero.mpr (steenrodNu_ne_zero p n i)) x

/-- Definitional unfolding of `negSteenrodNuLinearEquiv`. -/
theorem negSteenrodNuLinearEquiv_def (n i : ℕ) :
    (negSteenrodNuLinearEquiv p M n i : M → M) = fun x ↦ (-steenrodNu p n i) • x := rfl

/-- Evaluation of `negSteenrodNuLinearEquiv` as scalar multiplication by `-steenrodNu p n i`. -/
@[simp, grind =] theorem negSteenrodNuLinearEquiv_apply (n i : ℕ) (x : M) :
    negSteenrodNuLinearEquiv p M n i x = (-steenrodNu p n i) • x := rfl

/-- Evaluation of `(negSteenrodNuLinearEquiv p M n i).symm` as scalar multiplication by
`(-steenrodNu p n i)⁻¹`. -/
@[simp, grind =] theorem negSteenrodNuLinearEquiv_symm_apply (n i : ℕ) (x : M) :
    (negSteenrodNuLinearEquiv p M n i).symm x = (-steenrodNu p n i)⁻¹ • x := rfl

end SteenrodNu

end AlgebraicTopology
