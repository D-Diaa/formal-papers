/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.LocalCoefficient.CharacterSystem
public import PaperLib.AlgebraicTopology.TopologicalKTheory.TwistedKroneckerInterop.RelativeKroneckerBridge
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Cup

import PaperLib.AlgebraicTopology.LocalCoefficient.InternalHom.Adjunction
import PaperLib.AlgebraicTopology.LocalCoefficient.InternalHom.Basic
import PaperLib.AlgebraicTopology.LocalCoefficient.InternalHom.Duality
import PaperLib.AlgebraicTopology.LocalCoefficient.MonodromyEquivalence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Basic
import TauCeti.AlgebraicTopology.Cohomology.Twisted.ConstantNaturality
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Coefficients
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Relative

/-!
# Rank-One Character Local Systems, Contragredient Duality, and Twisted Cohomology Bridge

This module bridges rank-one character representations
(`Representation.ofLinearCharacterDualEquiv`, `Representation.ofLinearCharacterTensorEquiv`,
`Representation.isTrivial_ofLinearCharacter_iff`) and character local systems
(`TauCeti.LocalCoefficientSystem.characterLocalSystem`, `characterLocalSystemOneIso`,
`characterLocalSystemTensorIso`, `characterLocalSystemDualIso`) with twisted cochain coefficient
maps, twisted Kronecker pairings, direct local-coefficient cohomology, and twisted cup products
under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.characterSystemTwistedComplexFunctor`,
  `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.characterSystemTwistedCohomologyFunctor`, and
  `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.characterSystemDirectComplexFunctor`:
  contravariant and covariant functors from `π₁(X, x)`-representations to twisted and direct
  singular cochain complexes and cohomology groups.
* `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.dualCharacterTwistedCochainIso`,
  `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.dualCharacterTwistedCohomologyIso`, and
  `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.dualCharacterTwistedPairing`: contragredient
  identification `Hⁿ_tw(X; L_χ, R) ≅ Hⁿ_dir(X; L_{χ⁻¹})` and the induced `R`-bilinear duality
  pairing `Hⁿ_dir(X; L_{χ⁻¹}) × Hₙ(X; L_χ) → R`, plus the cup-product duality pairing
  `dualCharacterTwistedCupPairing`.
* `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.tensorCharacterCoefficientIso`,
  `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.tensorCharacterTwistedCohomologyIso`,
  `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.relativeTensorCharacterTwistedCohomologyIso`,
  and `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.characterTwistedCup`: tensor-character
  multiplicativity of twisted cochain complexes and cohomology and the multiplicative twisted cup
  product on character local systems.
* `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.trivialCharacterUntwistedCohomIso` and
  `PaperLib.AlgebraicTopology.TwistedKroneckerInterop.relativeTrivialCharacterUntwistedCohomIso`:
  canonical untwisting equivalence identifying twisted cohomology of a rank-one character local
  system with ordinary singular cohomology whenever `Representation.ofLinearCharacter χ` is trivial.

## Main results

In `PaperLib.AlgebraicTopology.TwistedKroneckerInterop`:

* `nonempty_twistedCohomology_iso_of_character_equiv`
* `dualCharacterTwistedPairing_bijective_zero`
* `dualCharacterTwistedPairing_bijective`
* `isConstant_characterLocalSystem_iff_isTrivial_rep`
* `trivialCharacterUntwistedCohomIso_kronecker_compat`
* Concrete integral witnesses on the circle `S¹` contrasting the trivial character (`1`) with the
  Möbius sign character (`circleSignCharacter ℤ`), including self-duality and tensor-square
  untwisting.

## References

* N. E. Steenrod, "Homology With Local Coefficients", *Ann. of Math.* 44 (1943), 610–627,
  `doi:10.2307/1969099`.
* S. Eilenberg, "Homology of Spaces With Operators. I", *Trans. Amer. Math. Soc.* 61 (1947),
  378–417, `doi:10.1090/s0002-9947-1947-0021313-4`.
* J. F. Davis and P. Kirk, *Lecture Notes in Algebraic Topology*, AMS, 2001,
  `doi:10.1090/gsm/035`.
* A. Dimca, *Sheaves in Topology*, Springer, 2004, `doi:10.1007/978-3-642-18868-8`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer, 2005,
  `doi:10.1007/3-540-27950-4`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TauCeti
open AlgebraicTopology.TwistedKroneckerInterop
open scoped Simplicial TensorProduct

universe u v w

namespace PaperLib.AlgebraicTopology.TwistedKroneckerInterop

/-! ### Section 1: Character-System Twisted Cochain and Cohomology Functors -/

section CharacterFunctor

variable {R : Type (max v w)} [CommRing R] {X : TopCat.{v}} [PathConnectedSpace X]

/-- **Character-system twisted cochain functor**: contravariant functor assigning to every
`π₁(X, x)`-representation `A` the twisted singular cochain complex of the reconstructed local
coefficient system `ofRepFunctor R X x A`, and to every intertwining map the induced contravariant
coefficient map `twistedCochainComplexCoefficientMap`. -/
abbrev characterSystemTwistedComplexFunctor (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R) :
    (Rep.{max v w} R (FundamentalGroup X x))ᵒᵖ ⥤ CochainComplex (ModuleCat.{max v w} k) ℕ where
  obj A := ((LocalCoefficientSystem.ofRepFunctor R X x).obj A.unop).twistedCochainComplex k M
  map f := LocalCoefficientSystem.twistedCochainComplexCoefficientMap k M
    ((LocalCoefficientSystem.ofRepFunctor R X x).map f.unop)
  map_id A := by
    rw [unop_id, CategoryTheory.Functor.map_id,
      LocalCoefficientSystem.twistedCochainComplexCoefficientMap_id]
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp,
      LocalCoefficientSystem.twistedCochainComplexCoefficientMap_comp]

/-- On a rank-one character representation `Rep.of (Representation.ofLinearCharacter χ)`,
`characterSystemTwistedComplexFunctor` evaluates to the twisted cochain complex of
`characterLocalSystem x χ`. -/
@[simp]
theorem characterSystemTwistedComplexFunctor_obj_ofLinearCharacter (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ : FundamentalGroup X x →* Rˣ) :
    LocalCoefficientSystem.twistedCochainComplex k M
        (LocalCoefficientSystem.ofRepresentation x (Representation.ofLinearCharacter χ)) =
      (LocalCoefficientSystem.characterLocalSystem x χ).twistedCochainComplex k M := by
  rw [LocalCoefficientSystem.characterLocalSystem_def]

/-- Degree-`n` contravariant cohomology functor obtained by composing
`characterSystemTwistedComplexFunctor` with `HomologicalComplex.homologyFunctor`. -/
abbrev characterSystemTwistedCohomologyFunctor (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R) (n : ℕ) :
    (Rep.{max v w} R (FundamentalGroup X x))ᵒᵖ ⥤ ModuleCat.{max v w} k :=
  characterSystemTwistedComplexFunctor x k M ⋙ HomologicalComplex.homologyFunctor _ _ n

@[simp]
theorem characterSystemTwistedCohomologyFunctor_obj_ofLinearCharacter (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R) (n : ℕ)
    (χ : FundamentalGroup X x →* Rˣ) :
    HomologicalComplex.homology
        ((LocalCoefficientSystem.characterLocalSystem x χ).twistedCochainComplex k M) n =
      (LocalCoefficientSystem.characterLocalSystem x χ).twistedCohomology k M n := by rfl

/-- Covariant direct local-coefficient cochain functor on `π₁(X, x)`-representations. -/
abbrev characterSystemDirectComplexFunctor (x : X) :
    Rep.{max v w} R (FundamentalGroup X x) ⥤ CochainComplex (ModuleCat.{max v w} R) ℕ :=
  LocalCoefficientSystem.ofRepFunctor R X x ⋙ LocalCoefficientSystem.cochainComplexFunctor R X

theorem characterSystemDirectComplexFunctor_obj_ofLinearCharacter (x : X)
    (χ : FundamentalGroup X x →* Rˣ) :
    (LocalCoefficientSystem.ofRepresentation x
        (Representation.ofLinearCharacter χ)).cochainComplex =
      (LocalCoefficientSystem.characterLocalSystem x χ).cochainComplex := by
  rw [LocalCoefficientSystem.characterLocalSystem_def]

/-- Any intertwining equivalence between two rank-one character representations induces an
isomorphism of their twisted singular cochain complexes. -/
def characterSystemTwistedComplexIsoOfEquiv (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    {χ ψ : FundamentalGroup X x →* Rˣ}
    (e : (Representation.ofLinearCharacter χ).Equiv (Representation.ofLinearCharacter ψ)) :
    (LocalCoefficientSystem.characterLocalSystem x ψ).twistedCochainComplex k M ≅
      (LocalCoefficientSystem.characterLocalSystem x χ).twistedCochainComplex k M :=
  (characterSystemTwistedComplexFunctor x k M).mapIso (Rep.mkIso e).op

theorem characterSystemTwistedComplexIsoOfEquiv_eq (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    {χ ψ : FundamentalGroup X x →* Rˣ}
    (e : (Representation.ofLinearCharacter χ).Equiv (Representation.ofLinearCharacter ψ)) :
    (characterSystemTwistedComplexIsoOfEquiv x k M e).symm =
      characterSystemTwistedComplexIsoOfEquiv x k M e.symm := by
  ext1; rfl

/-- Any two equivalent rank-one character representations have canonically isomorphic twisted
cohomology groups in every degree `n`. -/
theorem nonempty_twistedCohomology_iso_of_character_equiv (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    {χ ψ : FundamentalGroup X x →* Rˣ}
    (h : Nonempty ((Representation.ofLinearCharacter χ).Equiv
      (Representation.ofLinearCharacter ψ))) (n : ℕ) :
    Nonempty ((LocalCoefficientSystem.characterLocalSystem x ψ).twistedCohomology k M n ≅
      (LocalCoefficientSystem.characterLocalSystem x χ).twistedCohomology k M n) := by
  obtain ⟨e⟩ := h
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
    (characterSystemTwistedComplexIsoOfEquiv x k M e)⟩

end CharacterFunctor

/-! ### Section 2: Contragredient Character Duality and Twisted Duality Pairings -/

section DualCharacter

variable {R : Type (max v w)} [CommRing R] {X : TopCat.{v}} [PathConnectedSpace X]

/-- **Contragredient twisted-to-direct cochain isomorphism**: for any rank-one character
`χ : π₁(X, x) →* Rˣ`, the twisted singular cochain complex `Hom_R(C_•(X; L_χ), R)` is canonically
isomorphic to the direct local-coefficient cochain complex `C^•_dir(X; L_{χ⁻¹})` via
`twistedCochainComplexIsoDirectDual` and `characterLocalSystemDualIso` (built from
`Representation.ofLinearCharacterDualEquiv χ`). -/
def dualCharacterTwistedCochainIso (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    (LocalCoefficientSystem.characterLocalSystem x χ).twistedCochainComplex R
        (ModuleCat.of R R) ≅
      (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cochainComplex :=
  LocalCoefficientSystem.twistedCochainComplexIsoDirectDual
      (LocalCoefficientSystem.characterLocalSystem x χ) (ModuleCat.of R R) ≪≫
    (LocalCoefficientSystem.cochainComplexFunctor R X).mapIso
      (LocalCoefficientSystem.characterLocalSystemDualIso x χ)

/-- Evaluating `(dualCharacterTwistedCochainIso x χ).hom` on a twisted `n`-cochain `Φ` and a
singular `n`-simplex `σ` evaluates `Φ` on the unit generator `1 : R` at `σ`, matching
`Representation.ofLinearCharacterDualEquiv_apply`. -/
@[simp]
theorem dualCharacterTwistedCochainIso_hom_eval (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (n : ℕ)
    (Φ : ((LocalCoefficientSystem.characterLocalSystem x χ).twistedCochainComplex R
      (ModuleCat.of R R)).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    LocalCoefficientSystem.cochainComplexEval (LocalCoefficientSystem.characterLocalSystem x χ⁻¹)
        n σ (((dualCharacterTwistedCochainIso x χ).hom.f n) Φ) =
      (LocalCoefficientSystem.ιTwistedChainComplex
        (LocalCoefficientSystem.characterLocalSystem x χ) n σ ≫
          (Φ : (LocalCoefficientSystem.characterLocalSystem x χ).twistedChainComplex.X n ⟶
            ModuleCat.of R R)).hom (1 : R) := by
  let c : ((LocalCoefficientSystem.linearDual
      (LocalCoefficientSystem.characterLocalSystem x χ)).cochainComplex).X n :=
    ((LocalCoefficientSystem.twistedCochainComplexIsoDirectDual
      (LocalCoefficientSystem.characterLocalSystem x χ) (ModuleCat.of R R)).hom.f n) Φ
  change LocalCoefficientSystem.cochainComplexEval
      (LocalCoefficientSystem.characterLocalSystem x χ⁻¹) n σ
      (((LocalCoefficientSystem.cochainComplexCoefficientMap
        (LocalCoefficientSystem.characterLocalSystemDualIso x χ).hom).f n) c) = _
  rw [LocalCoefficientSystem.cochainComplexCoefficientMap_eval]
  have hdual := LocalCoefficientSystem.characterLocalSystemDualIso_hom_app_apply x χ
    (LocalCoefficientSystem.initialVertex σ)
    (LocalCoefficientSystem.cochainComplexEval
      (LocalCoefficientSystem.linearDual (LocalCoefficientSystem.characterLocalSystem x χ)) n σ c)
  have heval := LocalCoefficientSystem.twistedCochainComplexIsoDirectDual_hom_f_eval
    (LocalCoefficientSystem.characterLocalSystem x χ) (ModuleCat.of R R) n Φ σ
  exact hdual.trans (congrArg
    (fun φ : (LocalCoefficientSystem.dualSystem
      (LocalCoefficientSystem.characterLocalSystem x χ) (ModuleCat.of R R)).obj
        (LocalCoefficientSystem.initialVertex σ) ↦ φ (1 : R))
    heval)

/-- Restricting `(dualCharacterTwistedCochainIso x χ).inv` on a direct `n`-cochain `c` to the
summand of a singular `n`-simplex `σ` applies the inverse of `characterLocalSystemDualIso` to the
simplex evaluation `c(σ)`. -/
@[simp]
theorem dualCharacterTwistedCochainIso_inv_comp_ι (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (n : ℕ) (c : ((LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cochainComplex).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    LocalCoefficientSystem.ιTwistedChainComplex
        (LocalCoefficientSystem.characterLocalSystem x χ) n σ ≫
        (((dualCharacterTwistedCochainIso x χ).inv.f n) c :
          (LocalCoefficientSystem.characterLocalSystem x χ).twistedChainComplex.X n ⟶
            ModuleCat.of R R) =
      ModuleCat.ofHom (((LocalCoefficientSystem.characterLocalSystemDualIso x χ).inv.app
          (LocalCoefficientSystem.initialVertex σ)).hom
        (LocalCoefficientSystem.cochainComplexEval
          (LocalCoefficientSystem.characterLocalSystem x χ⁻¹) n σ c)) := by
  let c' : ((LocalCoefficientSystem.dualSystem
      (LocalCoefficientSystem.characterLocalSystem x χ) (ModuleCat.of R R)).cochainComplex).X n :=
    ((LocalCoefficientSystem.cochainComplexCoefficientMap
      (LocalCoefficientSystem.characterLocalSystemDualIso x χ).inv).f n) c
  change LocalCoefficientSystem.ιTwistedChainComplex
      (LocalCoefficientSystem.characterLocalSystem x χ) n σ ≫
      (((LocalCoefficientSystem.twistedCochainComplexIsoDirectDual
        (LocalCoefficientSystem.characterLocalSystem x χ) (ModuleCat.of R R)).inv.f n) c' :
          (LocalCoefficientSystem.characterLocalSystem x χ).twistedChainComplex.X n ⟶
            ModuleCat.of R R) = _
  rw [LocalCoefficientSystem.twistedCochainComplexIsoDirectDual_inv_f_comp_ι]
  congr 1
  exact LocalCoefficientSystem.cochainComplexCoefficientMap_eval
    (LocalCoefficientSystem.characterLocalSystemDualIso x χ).inv n c σ

theorem dualCharacterTwistedCochainIso_eq (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (∀ (Φ : ((LocalCoefficientSystem.characterLocalSystem x χ).twistedCochainComplex R
        (ModuleCat.of R R)).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌),
      LocalCoefficientSystem.cochainComplexEval (LocalCoefficientSystem.characterLocalSystem x χ⁻¹)
          n σ (((dualCharacterTwistedCochainIso x χ).hom.f n) Φ) =
        (LocalCoefficientSystem.ιTwistedChainComplex
          (LocalCoefficientSystem.characterLocalSystem x χ) n σ ≫
            (Φ : (LocalCoefficientSystem.characterLocalSystem x χ).twistedChainComplex.X n ⟶
              ModuleCat.of R R)).hom (1 : R)) ∧
    (∀ (c : ((LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cochainComplex).X n)
        (σ : (TopCat.toSSet.obj X) _⦋n⦌),
      LocalCoefficientSystem.ιTwistedChainComplex
          (LocalCoefficientSystem.characterLocalSystem x χ) n σ ≫
          (((dualCharacterTwistedCochainIso x χ).inv.f n) c :
            (LocalCoefficientSystem.characterLocalSystem x χ).twistedChainComplex.X n ⟶
              ModuleCat.of R R) =
        ModuleCat.ofHom (((LocalCoefficientSystem.characterLocalSystemDualIso x χ).inv.app
            (LocalCoefficientSystem.initialVertex σ)).hom
          (LocalCoefficientSystem.cochainComplexEval
            (LocalCoefficientSystem.characterLocalSystem x χ⁻¹) n σ c))) :=
  ⟨dualCharacterTwistedCochainIso_hom_eval x χ n, dualCharacterTwistedCochainIso_inv_comp_ι x χ n⟩

/-- **Contragredient twisted-to-direct cohomology isomorphism**:
`Hⁿ_tw(X; L_χ, R) ≅ Hⁿ_dir(X; L_{χ⁻¹})`. -/
def dualCharacterTwistedCohomologyIso (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem x χ).twistedCohomology R (ModuleCat.of R R) n ≅
      (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cohomology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (dualCharacterTwistedCochainIso x χ)

theorem dualCharacterTwistedCohomologyIso_def (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    dualCharacterTwistedCohomologyIso x χ n =
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (dualCharacterTwistedCochainIso x χ) := by
  rfl

@[simp]
theorem dualCharacterTwistedCohomologyIso_hom (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (dualCharacterTwistedCohomologyIso x χ n).hom =
      HomologicalComplex.homologyMap (dualCharacterTwistedCochainIso x χ).hom n := by rfl

@[simp]
theorem dualCharacterTwistedCohomologyIso_inv (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (dualCharacterTwistedCohomologyIso x χ n).inv =
      HomologicalComplex.homologyMap (dualCharacterTwistedCochainIso x χ).inv n := by rfl

/-- **Contragredient character twisted duality pairing**: the `R`-bilinear pairing
`Hⁿ_dir(X; L_{χ⁻¹}) →ₗ[R] (Hₙ(X; L_χ) ⟶ R)` obtained by transporting direct cohomology in the
contragredient character `χ⁻¹` across `dualCharacterTwistedCohomologyIso` and applying the
twisted Kronecker evaluation map `twistedKronecker`. -/
def dualCharacterTwistedPairing (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cohomology n →ₗ[R]
      ((LocalCoefficientSystem.characterLocalSystem x χ).twistedHomology n ⟶
        ModuleCat.of R R) :=
  (twistedKronecker (LocalCoefficientSystem.characterLocalSystem x χ) R (ModuleCat.of R R) n).comp
    (dualCharacterTwistedCohomologyIso x χ n).inv.hom

theorem dualCharacterTwistedPairing_def (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    dualCharacterTwistedPairing x χ n =
      (twistedKronecker (LocalCoefficientSystem.characterLocalSystem x χ) R
        (ModuleCat.of R R) n).comp
        (dualCharacterTwistedCohomologyIso x χ n).inv.hom := by rfl

@[simp]
theorem dualCharacterTwistedPairing_apply (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ)
    (α : (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cohomology n) :
    dualCharacterTwistedPairing x χ n α =
      twistedKronecker (LocalCoefficientSystem.characterLocalSystem x χ) R (ModuleCat.of R R) n
        ((dualCharacterTwistedCohomologyIso x χ n).inv α) := by rfl

/-- On degree-`0` cohomology, the contragredient character duality pairing
`H⁰_dir(X; L_{χ⁻¹}) →ₗ[R] (H₀(X; L_χ) ⟶ R)` is bijective unconditionally. -/
theorem dualCharacterTwistedPairing_bijective_zero (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    Function.Bijective (dualCharacterTwistedPairing x χ 0) := by
  rw [dualCharacterTwistedPairing_def, LinearMap.coe_comp]
  exact (twistedKronecker_bijective_zero
      (LocalCoefficientSystem.characterLocalSystem x χ) R (ModuleCat.of R R)).comp
    (dualCharacterTwistedCohomologyIso x χ 0).symm.toLinearEquiv.bijective

/-- Degree-zero `R`-linear contragredient character duality equivalence
`H⁰_dir(X; L_{χ⁻¹}) ≃ₗ[R] (H₀(X; L_χ) ⟶ R)`. -/
def dualCharacterTwistedPairingZeroEquiv (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cohomology 0 ≃ₗ[R]
      ((LocalCoefficientSystem.characterLocalSystem x χ).twistedHomology 0 ⟶
        ModuleCat.of R R) :=
  LinearEquiv.ofBijective (dualCharacterTwistedPairing x χ 0)
    (dualCharacterTwistedPairing_bijective_zero x χ)

@[simp]
theorem dualCharacterTwistedPairingZeroEquiv_apply (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (α : (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cohomology 0) :
    dualCharacterTwistedPairingZeroEquiv x χ α = dualCharacterTwistedPairing x χ 0 α := by rfl

/-- When `ModuleCat.of R R` is injective (for instance when `R` is a field), the contragredient
character duality pairing is bijective in every degree `n`. -/
theorem dualCharacterTwistedPairing_bijective [Injective (ModuleCat.of R R)] (x : X)
    (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    Function.Bijective (dualCharacterTwistedPairing x χ n) := by
  rw [dualCharacterTwistedPairing_def, LinearMap.coe_comp]
  have hkr : Function.Bijective
      (twistedKronecker (LocalCoefficientSystem.characterLocalSystem x χ) R
        (ModuleCat.of R R) n) := by
    rw [twistedKronecker_def]
    exact TauCeti.ChainComplex.kronecker_bijective n
  exact hkr.comp (dualCharacterTwistedCohomologyIso x χ n).symm.toLinearEquiv.bijective

/-- All-degree `R`-linear contragredient character duality equivalence when `ModuleCat.of R R`
is injective. -/
def dualCharacterTwistedPairingEquiv [Injective (ModuleCat.of R R)] (x : X)
    (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cohomology n ≃ₗ[R]
      ((LocalCoefficientSystem.characterLocalSystem x χ).twistedHomology n ⟶
        ModuleCat.of R R) :=
  LinearEquiv.ofBijective (dualCharacterTwistedPairing x χ n)
    (dualCharacterTwistedPairing_bijective x χ n)

@[simp]
theorem dualCharacterTwistedPairingEquiv_apply [Injective (ModuleCat.of R R)] (x : X)
    (χ : FundamentalGroup X x →* Rˣ) (n : ℕ)
    (α : (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).cohomology n) :
    dualCharacterTwistedPairingEquiv x χ n α = dualCharacterTwistedPairing x χ n α := by rfl

/-- Involution transport: applying `dualCharacterTwistedCohomologyIso` to `χ⁻¹` identifies
`Hⁿ_tw(X; L_{χ⁻¹}, R)` with `Hⁿ_dir(X; L_χ)` via `inv_inv χ`. -/
def dualCharacterTwistedCohomologyIsoInvInv (x : X) (χ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).twistedCohomology R (ModuleCat.of R R) n ≅
      (LocalCoefficientSystem.characterLocalSystem x χ).cohomology n :=
  dualCharacterTwistedCohomologyIso x χ⁻¹ n ≪≫
    eqToIso (by rw [inv_inv])

theorem dualCharacterTwistedCohomologyIsoInvInv_def (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (n : ℕ) :
    dualCharacterTwistedCohomologyIsoInvInv x χ n =
      dualCharacterTwistedCohomologyIso x χ⁻¹ n ≪≫ eqToIso (by rw [inv_inv]) := by rfl

end DualCharacter

/-! ### Section 3: Tensor-Character Multiplicativity and Character Cup Products -/

section TensorCharacter

/-- Ring-multiplication pairing `R ⊗_R R ⟶ R` in `ModuleCat R` used to define the multiplicative
cup product on rank-one character local systems. -/
def characterMulPairing (R : Type u) [CommRing R] :
    ModuleCat.of R R ⊗ ModuleCat.of R R ⟶ ModuleCat.of R R :=
  (_root_.TensorProduct.lid R R).toModuleIso.hom

theorem characterMulPairing_def (R : Type u) [CommRing R] :
    characterMulPairing R = (_root_.TensorProduct.lid R R).toModuleIso.hom := by rfl

@[simp]
theorem characterMulPairing_tmul (R : Type u) [CommRing R] (a b : R) :
    (characterMulPairing R).hom (a ⊗ₜ[R] b) = a * b := by
  rw [characterMulPairing]
  change (_root_.TensorProduct.lid R R) (a ⊗ₜ[R] b) = a * b
  exact (_root_.TensorProduct.lid_tmul b a).trans (smul_eq_mul a b)

variable {R : Type (max v w)} [CommRing R]

section AbsoluteTensor

variable {X : TopCat.{v}} [PathConnectedSpace X]

/-- **Tensor-character multiplicativity on twisted cochains**: for any two rank-one characters
`χ, ψ : π₁(X, x) →* Rˣ`, the isomorphism `characterLocalSystemTensorIso x χ ψ` (built from
`Representation.ofLinearCharacterTensorEquiv χ ψ`) induces a canonical contravariant isomorphism
of twisted singular cochain complexes
`C^•_tw(X; L_{χ·ψ}, M) ≅ C^•_tw(X; L_χ ⊗ L_ψ, M)`. -/
def tensorCharacterCoefficientIso (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) :
    (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)).twistedCochainComplex k M ≅
      (LocalCoefficientSystem.characterLocalSystem x χ ⊗
        LocalCoefficientSystem.characterLocalSystem x ψ).twistedCochainComplex k M :=
  LocalCoefficientSystem.twistedCochainComplexCoefficientIso k M
    (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ)

theorem tensorCharacterCoefficientIso_def (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) :
    tensorCharacterCoefficientIso x k M χ ψ =
      LocalCoefficientSystem.twistedCochainComplexCoefficientIso k M
        (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ) := by rfl

@[simp]
theorem tensorCharacterCoefficientIso_hom (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) :
    (tensorCharacterCoefficientIso x k M χ ψ).hom =
      LocalCoefficientSystem.twistedCochainComplexCoefficientMap k M
        (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ).hom :=
  LocalCoefficientSystem.twistedCochainComplexCoefficientIso_hom k M _

@[simp]
theorem tensorCharacterCoefficientIso_inv (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) :
    (tensorCharacterCoefficientIso x k M χ ψ).inv =
      LocalCoefficientSystem.twistedCochainComplexCoefficientMap k M
        (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ).inv :=
  LocalCoefficientSystem.twistedCochainComplexCoefficientIso_inv k M _

/-- On a pure tensor `a ⊗ₜ[R] b` over a singular `n`-simplex `σ`, multiplying `a * b` before
evaluating a twisted cochain `Φ` equals composing with
`LocalCoefficientSystem.characterLocalSystemTensorIso`. -/
theorem tensorCharacterCoefficientIso_hom_f_comp_ι_tmul (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) (n : ℕ)
    (Φ : ((LocalCoefficientSystem.characterLocalSystem x (χ * ψ)).twistedCochainComplex k M).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (a b : R) :
    (LocalCoefficientSystem.ιTwistedChainComplex
        (LocalCoefficientSystem.characterLocalSystem x χ ⊗
          LocalCoefficientSystem.characterLocalSystem x ψ) n σ ≫
        (((tensorCharacterCoefficientIso x k M χ ψ).hom.f n Φ :
          (LocalCoefficientSystem.characterLocalSystem x χ ⊗
            LocalCoefficientSystem.characterLocalSystem x ψ).twistedChainComplex.X n ⟶ M))).hom
        (a ⊗ₜ[R] b) =
      (LocalCoefficientSystem.ιTwistedChainComplex
          (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)) n σ ≫
            (Φ : (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)).twistedChainComplex.X n ⟶
              M)).hom (a * b) := by
  let Φ' :
      (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)).twistedChainComplex.X n ⟶ M := Φ
  rw [tensorCharacterCoefficientIso_hom,
    LocalCoefficientSystem.twistedCochainComplexCoefficientMap_f_apply]
  change (LocalCoefficientSystem.ιTwistedChainComplex
        (LocalCoefficientSystem.characterLocalSystem x χ ⊗
          LocalCoefficientSystem.characterLocalSystem x ψ) n σ ≫
      (LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ).hom).f n ≫ Φ').hom
      (a ⊗ₜ[R] b) = _
  rw [← Category.assoc,
    LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoefficientMap_f]
  have htmul := LocalCoefficientSystem.characterLocalSystemTensorIso_hom_app_tmul x χ ψ
    (LocalCoefficientSystem.initialVertex σ) a b
  exact congrArg (fun r ↦ (LocalCoefficientSystem.ιTwistedChainComplex
    (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)) n σ ≫ Φ').hom r) htmul

/-- Tensor-character multiplicativity isomorphism on absolute twisted cohomology:
`Hⁿ_tw(X; L_{χ·ψ}, M) ≅ Hⁿ_tw(X; L_χ ⊗ L_ψ, M)`. -/
def tensorCharacterTwistedCohomologyIso (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)).twistedCohomology k M n ≅
      (LocalCoefficientSystem.characterLocalSystem x χ ⊗
        LocalCoefficientSystem.characterLocalSystem x ψ).twistedCohomology k M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (tensorCharacterCoefficientIso x k M χ ψ)

theorem tensorCharacterTwistedCohomologyIso_def (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    tensorCharacterTwistedCohomologyIso x k M χ ψ n =
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (tensorCharacterCoefficientIso x k M χ ψ) := by rfl

@[simp]
theorem tensorCharacterTwistedCohomologyIso_hom (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (tensorCharacterTwistedCohomologyIso x k M χ ψ n).hom =
      LocalCoefficientSystem.twistedCohomologyCoefficientMap k M
        (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ).hom n := by
  rw [tensorCharacterTwistedCohomologyIso, Functor.mapIso_hom,
    tensorCharacterCoefficientIso_hom, HomologicalComplex.homologyFunctor_map]

@[simp]
theorem tensorCharacterTwistedCohomologyIso_inv (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (tensorCharacterTwistedCohomologyIso x k M χ ψ n).inv =
      LocalCoefficientSystem.twistedCohomologyCoefficientMap k M
        (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ).inv n := by
  rw [tensorCharacterTwistedCohomologyIso, Functor.mapIso_inv,
    tensorCharacterCoefficientIso_inv, HomologicalComplex.homologyFunctor_map]

/-- Tensor-character multiplicativity on direct local-coefficient cohomology:
`Hⁿ_dir(X; L_χ ⊗ L_ψ) ≅ Hⁿ_dir(X; L_{χ·ψ})`. -/
def tensorCharacterDirectCohomologyIso (x : X)
    (χ ψ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem x χ ⊗
        LocalCoefficientSystem.characterLocalSystem x ψ).cohomology n ≅
      (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)).cohomology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((LocalCoefficientSystem.cochainComplexFunctor R X).mapIso
      (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ))

theorem tensorCharacterDirectCohomologyIso_def (x : X)
    (χ ψ : FundamentalGroup X x →* Rˣ) (n : ℕ) :
    tensorCharacterDirectCohomologyIso x χ ψ n =
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        ((LocalCoefficientSystem.cochainComplexFunctor R X).mapIso
          (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ)) := by rfl

/-- **Multiplicative twisted cup product on character local systems**:
`Hᵖ_tw(X; L_χ, R) →ₗ[R] H^q_tw(X; L_ψ, R) →ₗ[R] Hⁿ_tw(X; L_{χ·ψ}, R)` for `p + q = n`, obtained
by composing `LocalCoefficientSystem.twistedCup` with the inverse of
`tensorCharacterTwistedCohomologyIso`. -/
def characterTwistedCup (x : X) (χ ψ : FundamentalGroup X x →* Rˣ) (p q n : ℕ) (h : p + q = n) :
    (LocalCoefficientSystem.characterLocalSystem x χ).twistedCohomology R
        (ModuleCat.of R R) p →ₗ[R]
      (LocalCoefficientSystem.characterLocalSystem x ψ).twistedCohomology R
          (ModuleCat.of R R) q →ₗ[R]
        (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)).twistedCohomology R
          (ModuleCat.of R R) n :=
  (LinearMap.llcomp R _ _ _
    (tensorCharacterTwistedCohomologyIso x R (ModuleCat.of R R) χ ψ n).inv.hom).comp
    (LocalCoefficientSystem.twistedCup
      (LocalCoefficientSystem.characterLocalSystem x χ)
      (LocalCoefficientSystem.characterLocalSystem x ψ)
      (characterMulPairing R) p q n h)

@[simp]
theorem characterTwistedCup_apply (x : X) (χ ψ : FundamentalGroup X x →* Rˣ) (p q n : ℕ)
    (h : p + q = n)
    (α : (LocalCoefficientSystem.characterLocalSystem x χ).twistedCohomology R
      (ModuleCat.of R R) p)
    (β : (LocalCoefficientSystem.characterLocalSystem x ψ).twistedCohomology R
      (ModuleCat.of R R) q) :
    characterTwistedCup x χ ψ p q n h α β =
      (tensorCharacterTwistedCohomologyIso x R (ModuleCat.of R R) χ ψ n).inv
        (LocalCoefficientSystem.twistedCup
          (LocalCoefficientSystem.characterLocalSystem x χ)
          (LocalCoefficientSystem.characterLocalSystem x ψ)
          (characterMulPairing R) p q n h α β) := by rfl

end AbsoluteTensor

section RelativeTensor

variable (P : TopPair.{v}) [PathConnectedSpace P.fst]

/-- Relative tensor-character multiplicativity isomorphism on relative twisted cohomology:
`Hⁿ_tw(X, A; L_{χ·ψ}, M) ≅ Hⁿ_tw(X, A; L_χ ⊗ L_ψ, M)`. -/
def relativeTensorCharacterTwistedCohomologyIso (x : P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup P.fst x →* Rˣ) (n : ℕ) :
    P.twistedCohomology (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)) k M n ≅
      P.twistedCohomology
        (LocalCoefficientSystem.characterLocalSystem x χ ⊗
          LocalCoefficientSystem.characterLocalSystem x ψ) k M n :=
  relativeTwistedCohomologyCoefficientIso P k M
    (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ) n

theorem relativeTensorCharacterTwistedCohomologyIso_def (x : P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup P.fst x →* Rˣ) (n : ℕ) :
    relativeTensorCharacterTwistedCohomologyIso P x k M χ ψ n =
      relativeTwistedCohomologyCoefficientIso P k M
        (LocalCoefficientSystem.characterLocalSystemTensorIso x χ ψ) n := by rfl

@[reassoc]
theorem relativeTensorCharacterTwistedCohomologyIso_hom_comp_π (x : P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ ψ : FundamentalGroup P.fst x →* Rˣ) (n : ℕ) :
    (relativeTensorCharacterTwistedCohomologyIso P x k M χ ψ n).hom ≫
        P.twistedCohomologyπ
          (LocalCoefficientSystem.characterLocalSystem x χ ⊗
            LocalCoefficientSystem.characterLocalSystem x ψ) k M n =
      P.twistedCohomologyπ (LocalCoefficientSystem.characterLocalSystem x (χ * ψ)) k M n ≫
        (tensorCharacterTwistedCohomologyIso x k M χ ψ n).hom := by
  rw [relativeTensorCharacterTwistedCohomologyIso,
    relativeTwistedCohomologyCoefficientIso_hom_comp_twistedCohomologyπ,
    tensorCharacterTwistedCohomologyIso_hom,
    LocalCoefficientSystem.twistedCohomologyCoefficientIso_hom]

end RelativeTensor

end TensorCharacter

/-! ### Section 4: Untwisting Equivalence for Trivial Monodromy Characters -/

section TrivialCharacter

variable {R : Type (max v w)} [CommRing R]

section AbsoluteTrivial

variable {X : TopCat.{v}} [PathConnectedSpace X]

/-- Character-level constancy equivalence: `characterLocalSystem x χ` is constant if and only if
`Representation.ofLinearCharacter χ` is trivial, if and only if `χ = 1`. -/
theorem isConstant_characterLocalSystem_iff_isTrivial_rep (x : X)
    (χ : FundamentalGroup X x →* Rˣ) :
    LocalCoefficientSystem.IsConstant (LocalCoefficientSystem.characterLocalSystem x χ) ↔
      (Representation.ofLinearCharacter χ).IsTrivial := by
  rw [LocalCoefficientSystem.isConstant_characterLocalSystem_iff,
    Representation.isTrivial_ofLinearCharacter_iff]

/-- Cochain-level untwisting isomorphism: whenever `Representation.ofLinearCharacter χ` is trivial
(equivalently `χ = 1`), the twisted cochain complex of `characterLocalSystem x χ` is canonically
isomorphic to `X.singularCochainComplex (ModuleCat.of R R) k M`. -/
def trivialCharacterUntwistedCochainIso (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ : FundamentalGroup X x →* Rˣ)
    (hχ : (Representation.ofLinearCharacter χ).IsTrivial) :
    (LocalCoefficientSystem.characterLocalSystem x χ).twistedCochainComplex k M ≅
      X.singularCochainComplex (ModuleCat.of R R) k M :=
  eqToIso (by rw [(Representation.isTrivial_ofLinearCharacter_iff χ).1 hχ]) ≪≫
    (LocalCoefficientSystem.twistedCochainComplexCoefficientIso k M
      (LocalCoefficientSystem.characterLocalSystemOneIso x)).symm ≪≫
    LocalCoefficientSystem.twistedCochainComplexConstantIso k M X (ModuleCat.of R R)

theorem trivialCharacterUntwistedCochainIso_def (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ : FundamentalGroup X x →* Rˣ)
    (hχ : (Representation.ofLinearCharacter χ).IsTrivial) :
    trivialCharacterUntwistedCochainIso x k M χ hχ =
      eqToIso (by rw [(Representation.isTrivial_ofLinearCharacter_iff χ).1 hχ]) ≪≫
        (LocalCoefficientSystem.twistedCochainComplexCoefficientIso k M
          (LocalCoefficientSystem.characterLocalSystemOneIso x)).symm ≪≫
        LocalCoefficientSystem.twistedCochainComplexConstantIso k M X (ModuleCat.of R R) := by rfl

/-- **Untwisting equivalence for trivial monodromy characters**: whenever
`(Representation.ofLinearCharacter χ).IsTrivial`, twisted singular cohomology with coefficients in
`characterLocalSystem x χ` is canonically isomorphic to ordinary singular cohomology of `X`. -/
def trivialCharacterUntwistedCohomIso (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ : FundamentalGroup X x →* Rˣ)
    (hχ : (Representation.ofLinearCharacter χ).IsTrivial) (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem x χ).twistedCohomology k M n ≅
      X.singularCohomology (ModuleCat.of R R) k M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (trivialCharacterUntwistedCochainIso x k M χ hχ)

theorem trivialCharacterUntwistedCohomIso_def (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ : FundamentalGroup X x →* Rˣ)
    (hχ : (Representation.ofLinearCharacter χ).IsTrivial) (n : ℕ) :
    trivialCharacterUntwistedCohomIso x k M χ hχ n =
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (trivialCharacterUntwistedCochainIso x k M χ hχ) := by rfl

/-- For the identity character `1`, `trivialCharacterUntwistedCohomIso` factors directly through
`characterLocalSystemOneIso` and `twistedCohomologyConstantIso`. -/
theorem trivialCharacterUntwistedCohomIso_one_hom (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (h1 : (Representation.ofLinearCharacter (1 : FundamentalGroup X x →* Rˣ)).IsTrivial)
    (n : ℕ) :
    (trivialCharacterUntwistedCohomIso x k M 1 h1 n).hom =
      LocalCoefficientSystem.twistedCohomologyCoefficientMap k M
          (LocalCoefficientSystem.characterLocalSystemOneIso x).inv n ≫
        (LocalCoefficientSystem.twistedCohomologyConstantIso k M X (ModuleCat.of R R) n).hom := by
  simp only [trivialCharacterUntwistedCohomIso, trivialCharacterUntwistedCochainIso,
    eqToIso_refl, Iso.refl_trans, Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom,
    LocalCoefficientSystem.twistedCochainComplexCoefficientIso_inv,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp,
    LocalCoefficientSystem.twistedCohomologyConstantIso_hom]

/-- Untwisting compatibility with Kronecker evaluation: for the trivial character `1`,
`trivialCharacterUntwistedCohomIso` intertwines `twistedKronecker` with
`TopCat.singularKronecker`. -/
theorem trivialCharacterUntwistedCohomIso_kronecker_compat (x : X)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (h1 : (Representation.ofLinearCharacter (1 : FundamentalGroup X x →* Rˣ)).IsTrivial)
    (n : ℕ)
    (α : (LocalCoefficientSystem.characterLocalSystem x
      (1 : FundamentalGroup X x →* Rˣ)).twistedCohomology k M n) :
    LocalCoefficientSystem.twistedHomologyCoefficientMap
        (LocalCoefficientSystem.characterLocalSystemOneIso x).hom n ≫
      (LocalCoefficientSystem.twistedHomologyConstantIso X (ModuleCat.of R R) n).hom ≫
        X.singularKronecker (R := ModuleCat.of R R) (M := M) k n
          ((trivialCharacterUntwistedCohomIso x k M 1 h1 n).hom α) =
      twistedKronecker (LocalCoefficientSystem.characterLocalSystem x 1) k M n α := by
  rw [trivialCharacterUntwistedCohomIso_one_hom, ModuleCat.comp_apply,
    constantCoeff_abs_kroneckerPairing_compat, twistedKronecker_naturality_coefficient,
    ← Category.assoc, ← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp,
    Iso.hom_inv_id, LocalCoefficientSystem.twistedHomologyCoefficientMap_id, Category.id_comp]

/-- **Contragredient cup-product duality pairing** into ordinary singular cohomology:
`Hᵖ_tw(X; L_χ, R) →ₗ[R] H^q_tw(X; L_{χ⁻¹}, R) →ₗ[R] Hⁿ(X; R, R)` for `p + q = n`, obtained by
applying `characterTwistedCup` to `(χ, χ⁻¹)` and untwisting `χ * χ⁻¹ = 1` via
`trivialCharacterUntwistedCohomIso`. -/
def dualCharacterTwistedCupPairing (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (p q n : ℕ) (h : p + q = n) :
    (LocalCoefficientSystem.characterLocalSystem x χ).twistedCohomology R
        (ModuleCat.of R R) p →ₗ[R]
      (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).twistedCohomology R
        (ModuleCat.of R R) q →ₗ[R]
        X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n :=
  have htriv : (Representation.ofLinearCharacter (χ * χ⁻¹)).IsTrivial :=
    (Representation.isTrivial_ofLinearCharacter_iff (χ * χ⁻¹)).2 (mul_inv_cancel χ)
  (LinearMap.llcomp R _ _ _
    (trivialCharacterUntwistedCohomIso x R (ModuleCat.of R R) (χ * χ⁻¹) htriv n).hom.hom).comp
    (characterTwistedCup x χ χ⁻¹ p q n h)

@[simp]
theorem dualCharacterTwistedCupPairing_apply (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (p q n : ℕ) (h : p + q = n)
    (α : (LocalCoefficientSystem.characterLocalSystem x χ).twistedCohomology R
      (ModuleCat.of R R) p)
    (β : (LocalCoefficientSystem.characterLocalSystem x χ⁻¹).twistedCohomology R
      (ModuleCat.of R R) q) :
    dualCharacterTwistedCupPairing x χ p q n h α β =
      (trivialCharacterUntwistedCohomIso x R (ModuleCat.of R R) (χ * χ⁻¹)
        ((Representation.isTrivial_ofLinearCharacter_iff (χ * χ⁻¹)).2 (mul_inv_cancel χ))
        n).hom (characterTwistedCup x χ χ⁻¹ p q n h α β) := by rfl

end AbsoluteTrivial

section RelativeTrivial

variable (P : TopPair.{v}) [PathConnectedSpace P.fst]

/-- Relative untwisting equivalence for a trivial monodromy character on a pair `(X, A)`:
`Hⁿ_tw(X, A; L_χ, M) ≅ Hⁿ(X, A; R, M)`. -/
def relativeTrivialCharacterUntwistedCohomIso (x : P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ : FundamentalGroup P.fst x →* Rˣ)
    (hχ : (Representation.ofLinearCharacter χ).IsTrivial) (n : ℕ) :
    P.twistedCohomology (LocalCoefficientSystem.characterLocalSystem x χ) k M n ≅
      P.singularCohomology (ModuleCat.of R R) k M n :=
  eqToIso (by rw [(Representation.isTrivial_ofLinearCharacter_iff χ).1 hχ]) ≪≫
    (relativeTwistedCohomologyCoefficientIso P k M
      (LocalCoefficientSystem.characterLocalSystemOneIso x) n).symm ≪≫
    P.twistedCohomologyConstantIso k M (ModuleCat.of R R) n

theorem relativeTrivialCharacterUntwistedCohomIso_def (x : P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (χ : FundamentalGroup P.fst x →* Rˣ)
    (hχ : (Representation.ofLinearCharacter χ).IsTrivial) (n : ℕ) :
    relativeTrivialCharacterUntwistedCohomIso P x k M χ hχ n =
      eqToIso (by rw [(Representation.isTrivial_ofLinearCharacter_iff χ).1 hχ]) ≪≫
        (relativeTwistedCohomologyCoefficientIso P k M
          (LocalCoefficientSystem.characterLocalSystemOneIso x) n).symm ≪≫
        P.twistedCohomologyConstantIso k M (ModuleCat.of R R) n := by rfl

/-- On a pair with empty subspace, `relativeTrivialCharacterUntwistedCohomIso` reduces via
`relativeEmpty_twistedCohomologyIso` to `trivialCharacterUntwistedCohomIso`. -/
@[reassoc]
theorem relativeEmpty_trivialCharacterUntwistedCohomIso_compat [IsEmpty P.snd] (x : P.fst)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{max v w} R)] (M : ModuleCat.{max v w} R)
    (h1 : (Representation.ofLinearCharacter (1 : FundamentalGroup P.fst x →* Rˣ)).IsTrivial)
    (n : ℕ) :
    (relativeEmpty_twistedCohomologyIso P
        (LocalCoefficientSystem.characterLocalSystem x 1) k M n).hom ≫
        (trivialCharacterUntwistedCohomIso x k M 1 h1 n).hom =
      (relativeTrivialCharacterUntwistedCohomIso P x k M 1 h1 n).hom ≫
        P.singularCohomologyπ (ModuleCat.of R R) k M n := by
  rw [relativeEmpty_twistedCohomologyIso_hom, trivialCharacterUntwistedCohomIso_one_hom]
  simp only [relativeTrivialCharacterUntwistedCohomIso, eqToIso_refl, Iso.refl_trans,
    Iso.trans_hom, Iso.symm_hom, relativeTwistedCohomologyCoefficientIso_inv]
  rw [← Category.assoc, P.twistedCohomologyπ_naturality_coefficient, Category.assoc]
  have hconst := relativeEmpty_twistedCohomologyIso_hom_constant_compat P k M (ModuleCat.of R R) n
  rw [relativeEmpty_twistedCohomologyIso_hom] at hconst
  rw [hconst, Category.assoc]

end RelativeTrivial

end TrivialCharacter

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses on the Circle -/

section CircleWitnesses

/-- Positive non-vacuity witness: the trivial character `1` on `π₁(S¹, 1)` over `ℤ` yields a
trivial rank-one character representation. -/
theorem isTrivial_ofLinearCharacter_one_circle_int :
    (Representation.ofLinearCharacter
      (1 : FundamentalGroup (TopCat.of Circle) (1 : Circle) →* ℤˣ)).IsTrivial :=
  (Representation.isTrivial_ofLinearCharacter_iff _).2 rfl

/-- Negative sharpness witness: the circle Möbius sign character `circleSignCharacter ℤ` does not
yield a trivial rank-one representation. -/
theorem not_isTrivial_ofLinearCharacter_circleSignCharacter_int :
    ¬ (Representation.ofLinearCharacter
        (LocalCoefficientSystem.circleSignCharacter ℤ)).IsTrivial := by
  rw [Representation.isTrivial_ofLinearCharacter_iff]
  exact LocalCoefficientSystem.circleSignCharacter_int_ne_one

/-- Self-duality witness on `S¹`: since `(circleSignCharacter ℤ)⁻¹ = circleSignCharacter ℤ`,
contragredient duality identifies the twisted and direct cohomologies of the Möbius character
system itself in every degree `n`. -/
def circleSignCharacterDualTwistedCohomologyIsoSelf (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem (X := TopCat.of Circle) (1 : Circle)
        (LocalCoefficientSystem.circleSignCharacter ℤ)).twistedCohomology
        ℤ (ModuleCat.of ℤ ℤ) n ≅
      (LocalCoefficientSystem.characterLocalSystem (X := TopCat.of Circle) (1 : Circle)
        (LocalCoefficientSystem.circleSignCharacter ℤ)).cohomology n :=
  (dualCharacterTwistedCohomologyIso.{0, 0} (R := ℤ) (X := TopCat.of Circle)
      (1 : Circle) (LocalCoefficientSystem.circleSignCharacter ℤ) n).trans
    (eqToIso (congrArg
      (fun χ ↦ (LocalCoefficientSystem.characterLocalSystem
        (X := TopCat.of Circle) (1 : Circle) χ).cohomology n)
      (LocalCoefficientSystem.circleSignCharacter_inv ℤ)))

theorem circleSignCharacterDualTwistedCohomologyIsoSelf_def (n : ℕ) :
    circleSignCharacterDualTwistedCohomologyIsoSelf n =
      (dualCharacterTwistedCohomologyIso.{0, 0} (R := ℤ) (X := TopCat.of Circle)
          (1 : Circle) (LocalCoefficientSystem.circleSignCharacter ℤ) n).trans
        (eqToIso (congrArg
          (fun χ ↦ (LocalCoefficientSystem.characterLocalSystem
            (X := TopCat.of Circle) (1 : Circle) χ).cohomology n)
          (LocalCoefficientSystem.circleSignCharacter_inv ℤ))) := by rfl

/-- Tensor-square untwisting witness on `S¹`: since
`circleSignCharacter ℤ * circleSignCharacter ℤ = 1`, the tensor square of the Möbius character
local system untwists canonically to ordinary integral singular cohomology of `S¹` in every
degree `n`. -/
def circleSignCharacterTensorUntwistedCohomIso (n : ℕ) :
    (LocalCoefficientSystem.characterLocalSystem (X := TopCat.of Circle) (1 : Circle)
        (LocalCoefficientSystem.circleSignCharacter ℤ) ⊗
      LocalCoefficientSystem.characterLocalSystem (X := TopCat.of Circle) (1 : Circle)
        (LocalCoefficientSystem.circleSignCharacter ℤ)).twistedCohomology
        ℤ (ModuleCat.of ℤ ℤ) n ≅
      (TopCat.of Circle).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n :=
  have hsq : (Representation.ofLinearCharacter
      (LocalCoefficientSystem.circleSignCharacter ℤ *
        LocalCoefficientSystem.circleSignCharacter ℤ)).IsTrivial :=
    (Representation.isTrivial_ofLinearCharacter_iff _).2
      (LocalCoefficientSystem.circleSignCharacter_mul_self ℤ)
  (tensorCharacterTwistedCohomologyIso.{0, 0} (R := ℤ) (X := TopCat.of Circle)
      (1 : Circle) ℤ (ModuleCat.of ℤ ℤ)
      (LocalCoefficientSystem.circleSignCharacter ℤ)
      (LocalCoefficientSystem.circleSignCharacter ℤ) n).symm ≪≫
    trivialCharacterUntwistedCohomIso.{0, 0} (R := ℤ) (X := TopCat.of Circle)
      (1 : Circle) ℤ (ModuleCat.of ℤ ℤ) _ hsq n

theorem circleSignCharacterTensorUntwistedCohomIso_def (n : ℕ) :
    circleSignCharacterTensorUntwistedCohomIso n =
      (tensorCharacterTwistedCohomologyIso.{0, 0} (R := ℤ) (X := TopCat.of Circle)
          (1 : Circle) ℤ (ModuleCat.of ℤ ℤ)
          (LocalCoefficientSystem.circleSignCharacter ℤ)
          (LocalCoefficientSystem.circleSignCharacter ℤ) n).symm ≪≫
        trivialCharacterUntwistedCohomIso.{0, 0} (R := ℤ) (X := TopCat.of Circle)
          (1 : Circle) ℤ (ModuleCat.of ℤ ℤ) _
          ((Representation.isTrivial_ofLinearCharacter_iff _).2
            (LocalCoefficientSystem.circleSignCharacter_mul_self ℤ)) n := by rfl

/-- Vanishing witness for the Möbius character local system in degree `0`: both its direct
cohomology `H⁰_dir(S¹; L_sgn)` and its dual twisted cohomology `H⁰_tw(S¹; L_sgn, ℤ)` vanish. -/
theorem isZero_circleSignCharacter_twistedCohomology_zero :
    IsZero ((LocalCoefficientSystem.characterLocalSystem (X := TopCat.of Circle) (1 : Circle)
        (LocalCoefficientSystem.circleSignCharacter ℤ)).twistedCohomology
        ℤ (ModuleCat.of ℤ ℤ) 0) := by
  have hz : IsZero ((LocalCoefficientSystem.characterLocalSystem (X := TopCat.of Circle)
      (1 : Circle) (LocalCoefficientSystem.circleSignCharacter ℤ)).cohomology 0) := by
    rw [← LocalCoefficientSystem.circleMobiusSystem_eq_characterLocalSystem]
    exact LocalCoefficientSystem.isZero_cohomologyZero_circleMobiusSystem_int
  exact hz.of_iso (circleSignCharacterDualTwistedCohomologyIsoSelf 0)

/-- Self-contained integral witness on `S¹`: `H₀(S¹; L_sgn) ≅ ℤ/2ℤ`. -/
def circleSignCharacterTwistedHomologyZeroIsoZModTwo :
    (LocalCoefficientSystem.characterLocalSystem (X := TopCat.of Circle) (1 : Circle)
        (LocalCoefficientSystem.circleSignCharacter ℤ)).twistedHomology 0 ≅
      ModuleCat.of ℤ (ZMod 2) :=
  (eqToIso (congrArg (fun L ↦ L.twistedHomology 0)
    (LocalCoefficientSystem.circleMobiusSystem_eq_characterLocalSystem ℤ).symm)).trans
    LocalCoefficientSystem.twistedHomologyZeroCircleMobiusIsoInt

theorem circleSignCharacterTwistedHomologyZeroIsoZModTwo_def :
    circleSignCharacterTwistedHomologyZeroIsoZModTwo =
      (eqToIso (congrArg (fun L ↦ L.twistedHomology 0)
        (LocalCoefficientSystem.circleMobiusSystem_eq_characterLocalSystem ℤ).symm)).trans
        LocalCoefficientSystem.twistedHomologyZeroCircleMobiusIsoInt := by rfl

/-- Non-vacuity contrast witness: while `H⁰_tw(S¹; L_sgn, ℤ) = 0`, the degree-zero twisted homology
`H₀(S¹; L_sgn) ≅ ℤ/2ℤ` is nontrivial. -/
theorem nontrivial_circleSignCharacter_twistedHomology_zero :
    Nontrivial ((LocalCoefficientSystem.characterLocalSystem (X := TopCat.of Circle) (1 : Circle)
        (LocalCoefficientSystem.circleSignCharacter ℤ)).twistedHomology 0) := by
  rw [← LocalCoefficientSystem.circleMobiusSystem_eq_characterLocalSystem]
  infer_instance

end CircleWitnesses

end PaperLib.AlgebraicTopology.TwistedKroneckerInterop
