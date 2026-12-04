module

public import PaperLib.RingTheory.Dagger.DeRhamComplex.Cohomology
public import PaperLib.RingTheory.Dagger.HenselianLift.SmoothLift
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.ScalarExtension
public import TauCeti.RingTheory.Dagger.WeakCompletion.Polynomial

/-!
# Monsky–Washnitzer Cohomology and Smooth Lift Invariance

For a complete ultrametric normed field `K`, a topologically nilpotent nonzero parameter
`π ∈ K°` (`π ≠ 0`, `‖π‖ < 1`), and a finitely generated `K°`-algebra `S` with weak completion
`weakCompletion π S`, the generic fibre `A_K(S) := K ⊗[K°] weakCompletion π S` is a `K`-dagger
algebra (`weakCompletion.isDaggerAlgebra_tensorProduct`). This module defines the
Monsky–Washnitzer cochain complex and cohomology spaces of `(S, π)` over `K`, develops their
functoriality in `S` and in `weakCompletion π S`, and proves smooth lift invariance over
Noetherian `K°`:

1. **Generic-fibre functoriality**: `weakCompletion.genericFibreMap`,
   `weakCompletion.genericFibreEquiv`, and `weakCompletion.smoothGenericFibreAlgEquiv` lift
   weak-completion morphisms and special-fibre isomorphisms of standard smooth `K°`-algebras to
   `K`-dagger algebra homomorphisms and isomorphisms on `K ⊗[K°] weakCompletion π S`.
2. **Monsky–Washnitzer complex and cohomology**: `monskyWashnitzerComplex` and
   `monskyWashnitzerCohomology` evaluate the overconvergent de Rham complex and cohomology on
   `K ⊗[K°] weakCompletion π S`, with functorial pullbacks `monskyWashnitzerCohomologyMap` and
   `monskyWashnitzerCohomologyMapOfWeakCompletion`.
3. **Smooth lift invariance**: over Noetherian `K°`, any special-fibre isomorphism
   `e : (S₁ ⧸ π S₁) ≃ₐ[K°] (S₂ ⧸ π S₂)` between standard smooth `K°`-algebras induces canonical
   `K`-linear isomorphisms `monskyWashnitzerCohomologySmoothLiftEquiv` in all degrees `p : ℕ`.

## Main declarations

* `TauCeti.Dagger.weakCompletion.genericFibreMap`,
  `TauCeti.Dagger.weakCompletion.genericFibreEquiv`,
  `TauCeti.Dagger.weakCompletion.smoothGenericFibreAlgEquiv`
* `TauCeti.Dagger.monskyWashnitzerComplex`,
  `TauCeti.Dagger.monskyWashnitzerComplex_def`,
  `TauCeti.Dagger.monskyWashnitzerCohomology`,
  `TauCeti.Dagger.monskyWashnitzerCohomologyMapOfWeakCompletion`,
  `TauCeti.Dagger.monskyWashnitzerCohomologyMap`,
  `TauCeti.Dagger.monskyWashnitzerCohomologyCongrOfWeakCompletion`
* `TauCeti.Dagger.monskyWashnitzerCohomologySmoothLiftEquiv`,
  `TauCeti.Dagger.exists_genericFibreAlgEquiv_and_monskyWashnitzerCohomologyEquiv`
* `TauCeti.Dagger.weakCompletion.genericFibrePolyEquiv`,
  `TauCeti.Dagger.monskyWashnitzerCohomologyPolyZeroEquiv`,
  `TauCeti.Dagger.instNontrivialMonskyWashnitzerCohomologyPadicTwoZero`
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.Dagger

local notation "Ball" => Subring.unitClosedBall

/-! ### 1. Generic-fibre functoriality and smooth generic-fibre lift -/

namespace weakCompletion

section GenericFibreFunctoriality

variable (K : Type*) [NormedField K] [IsUltrametricDist K]
  {S₁ S₂ S₃ : Type*} [CommRing S₁] [CommRing S₂] [CommRing S₃]
  [Algebra (Ball K) S₁] [Algebra (Ball K) S₂] [Algebra (Ball K) S₃]
  [Algebra.FiniteType (Ball K) S₁] [Algebra.FiniteType (Ball K) S₂]
  [Algebra.FiniteType (Ball K) S₃] {π : Ball K}

/-- `K`-algebra homomorphism on generic fibres `K ⊗[K°] S₁† →ₐ[K] K ⊗[K°] S₂†` induced by a
`K°`-algebra homomorphism `Φ : S₁† →ₐ[K°] S₂†`. -/
noncomputable def genericFibreMap
    (Φ : weakCompletion π S₁ →ₐ[Ball K] weakCompletion π S₂) :
    (K ⊗[Ball K] weakCompletion π S₁) →ₐ[K] (K ⊗[Ball K] weakCompletion π S₂) :=
  Algebra.TensorProduct.map (AlgHom.id K K) Φ

/-- Definitional unfolding of `genericFibreMap K Φ` as
`Algebra.TensorProduct.map (AlgHom.id K K) Φ`. -/
theorem genericFibreMap_def (Φ : weakCompletion π S₁ →ₐ[Ball K] weakCompletion π S₂) :
    genericFibreMap K Φ = Algebra.TensorProduct.map (AlgHom.id K K) Φ :=
  (rfl)

/-- Action of `genericFibreMap K Φ` on a pure tensor `c ⊗ₜ z`. -/
@[simp, grind =]
theorem genericFibreMap_tmul (Φ : weakCompletion π S₁ →ₐ[Ball K] weakCompletion π S₂)
    (c : K) (z : weakCompletion π S₁) :
    genericFibreMap K Φ (c ⊗ₜ[Ball K] z) = c ⊗ₜ[Ball K] Φ z :=
  (rfl)

/-- `genericFibreMap K` sends the identity on `weakCompletion π S₁` to the identity on the generic
fibre. -/
@[simp]
theorem genericFibreMap_id :
    genericFibreMap K (AlgHom.id (Ball K) (weakCompletion π S₁)) =
      AlgHom.id K (K ⊗[Ball K] weakCompletion π S₁) :=
  Algebra.TensorProduct.map_id

/-- Functoriality of `genericFibreMap K` under composition of weak-completion homomorphisms. -/
theorem genericFibreMap_comp (Ψ : weakCompletion π S₂ →ₐ[Ball K] weakCompletion π S₃)
    (Φ : weakCompletion π S₁ →ₐ[Ball K] weakCompletion π S₂) :
    genericFibreMap K (Ψ.comp Φ) = (genericFibreMap K Ψ).comp (genericFibreMap K Φ) :=
  Algebra.TensorProduct.map_id_comp Ψ Φ

/-- `K`-algebra isomorphism on generic fibres `K ⊗[K°] S₁† ≃ₐ[K] K ⊗[K°] S₂†` induced by a
`K°`-algebra isomorphism `E : S₁† ≃ₐ[K°] S₂†`. -/
noncomputable def genericFibreEquiv
    (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂) :
    (K ⊗[Ball K] weakCompletion π S₁) ≃ₐ[K] (K ⊗[Ball K] weakCompletion π S₂) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) E

/-- Definitional unfolding of `genericFibreEquiv K E` as
`Algebra.TensorProduct.congr AlgEquiv.refl E`. -/
theorem genericFibreEquiv_def (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂) :
    genericFibreEquiv K E = Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) E :=
  (rfl)

/-- The underlying `K`-algebra homomorphism of `genericFibreEquiv K E` is
`genericFibreMap K E.toAlgHom`. -/
@[simp]
theorem toAlgHom_genericFibreEquiv (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂) :
    (genericFibreEquiv K E).toAlgHom = genericFibreMap K E.toAlgHom :=
  (rfl)

/-- Forward action of `genericFibreEquiv K E` on a pure tensor `c ⊗ₜ z`. -/
@[simp, grind =]
theorem genericFibreEquiv_tmul (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂)
    (c : K) (z : weakCompletion π S₁) :
    genericFibreEquiv K E (c ⊗ₜ[Ball K] z) = c ⊗ₜ[Ball K] E z :=
  (rfl)

/-- Inverse action of `genericFibreEquiv K E` on a pure tensor `c ⊗ₜ z`. -/
@[simp, grind =]
theorem genericFibreEquiv_symm_tmul (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂)
    (c : K) (z : weakCompletion π S₂) :
    (genericFibreEquiv K E).symm (c ⊗ₜ[Ball K] z) = c ⊗ₜ[Ball K] E.symm z :=
  (rfl)

/-- `genericFibreEquiv K` sends `AlgEquiv.refl` on `weakCompletion π S₁` to `AlgEquiv.refl` on the
generic fibre. -/
@[simp]
theorem genericFibreEquiv_refl :
    genericFibreEquiv K (AlgEquiv.refl : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₁) =
      AlgEquiv.refl :=
  Algebra.TensorProduct.congr_refl

/-- Functoriality of `genericFibreEquiv K` under composition of weak-completion equivalences. -/
theorem genericFibreEquiv_trans (E₁ : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂)
    (E₂ : weakCompletion π S₂ ≃ₐ[Ball K] weakCompletion π S₃) :
    genericFibreEquiv K (E₁.trans E₂) =
      (genericFibreEquiv K E₁).trans (genericFibreEquiv K E₂) :=
  Algebra.TensorProduct.congr_trans (AlgEquiv.refl : K ≃ₐ[K] K) (AlgEquiv.refl : K ≃ₐ[K] K) E₁ E₂

end GenericFibreFunctoriality

section SmoothGenericFibreLift

variable {K S₁ S₂ : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsNoetherianRing (Ball K)]
  [CommRing S₁] [Algebra (Ball K) S₁] [Algebra.IsStandardSmooth (Ball K) S₁]
  [CommRing S₂] [Algebra (Ball K) S₂] [Algebra.IsStandardSmooth (Ball K) S₂]

/-- Over Noetherian `K°` with `π ≠ 0` and `‖π‖ < 1`, a special-fibre isomorphism
`e : (S₁ ⧸ π S₁) ≃ₐ[K°] (S₂ ⧸ π S₂)` between standard smooth `K°`-algebras lifts via
`smoothLiftAlgEquiv` to a `K`-dagger algebra isomorphism of generic fibres
`(K ⊗[K°] S₁†) ≃ₐ[K] (K ⊗[K°] S₂†)`. -/
noncomputable def smoothGenericFibreAlgEquiv {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π})) :
    (K ⊗[Ball K] weakCompletion π S₁) ≃ₐ[K] (K ⊗[Ball K] weakCompletion π S₂) :=
  genericFibreEquiv K (smoothLiftAlgEquiv hπ hπ1 e)

/-- Definitional unfolding of `smoothGenericFibreAlgEquiv hπ hπ1 e` as
`genericFibreEquiv K (smoothLiftAlgEquiv hπ hπ1 e)`. -/
theorem smoothGenericFibreAlgEquiv_def {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π})) :
    smoothGenericFibreAlgEquiv hπ hπ1 e = genericFibreEquiv K (smoothLiftAlgEquiv hπ hπ1 e) :=
  (rfl)

/-- Forward action of `smoothGenericFibreAlgEquiv hπ hπ1 e` on a pure tensor `c ⊗ₜ z`. -/
@[simp, grind =]
theorem smoothGenericFibreAlgEquiv_tmul {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π}))
    (c : K) (z : weakCompletion π S₁) :
    smoothGenericFibreAlgEquiv hπ hπ1 e (c ⊗ₜ[Ball K] z) =
      c ⊗ₜ[Ball K] smoothLiftAlgEquiv hπ hπ1 e z :=
  (rfl)

/-- Inverse action of `smoothGenericFibreAlgEquiv hπ hπ1 e` on a pure tensor `c ⊗ₜ z`. -/
@[simp, grind =]
theorem smoothGenericFibreAlgEquiv_symm_tmul {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π}))
    (c : K) (z : weakCompletion π S₂) :
    (smoothGenericFibreAlgEquiv hπ hπ1 e).symm (c ⊗ₜ[Ball K] z) =
      c ⊗ₜ[Ball K] (smoothLiftAlgEquiv hπ hπ1 e).symm z :=
  (rfl)

end SmoothGenericFibreLift

end weakCompletion

/-! ### 2. Monsky–Washnitzer complex, cohomology, and smooth lift invariance -/

section MonskyWashnitzerCohomology

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The **Monsky–Washnitzer cochain complex** of a finitely generated `K°`-algebra `S` with respect
to `π ∈ K°` (`π ≠ 0`, `‖π‖ < 1`), defined as the overconvergent de Rham complex of the generic-fibre
`K`-dagger algebra `K ⊗[K°] weakCompletion π S`. -/
@[expose]
noncomputable def monskyWashnitzerComplex (S : Type*) [CommRing S] [Algebra (Ball K) S]
    [Algebra.FiniteType (Ball K) S] {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    CochainComplex (ModuleCat K) ℕ :=
  have : IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S) :=
    weakCompletion.isDaggerAlgebra_tensorProduct hπ hπ1
  Omega.deRhamComplex K (K ⊗[Ball K] weakCompletion π S)

/-- Definitional unfolding of `monskyWashnitzerComplex S hπ hπ1` as
`Omega.deRhamComplex K (K ⊗[K°] weakCompletion π S)`. -/
theorem monskyWashnitzerComplex_def (S : Type*) [CommRing S] [Algebra (Ball K) S]
    [Algebra.FiniteType (Ball K) S] {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    [IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S)] :
    monskyWashnitzerComplex S hπ hπ1 =
      Omega.deRhamComplex K (K ⊗[Ball K] weakCompletion π S) :=
  (rfl)

/-- The `p`-th **Monsky–Washnitzer cohomology** `K`-vector space `H^p_MW(S / K°; K)`, defined as the
`p`-th overconvergent de Rham cohomology of `K ⊗[K°] weakCompletion π S`. -/
abbrev monskyWashnitzerCohomology (S : Type*) [CommRing S] [Algebra (Ball K) S]
    [Algebra.FiniteType (Ball K) S] {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (p : ℕ) :
    Type _ :=
  (monskyWashnitzerComplex S hπ hπ1).homology p

section Functoriality

variable {S₁ S₂ S₃ : Type*} [CommRing S₁] [CommRing S₂] [CommRing S₃]
  [Algebra (Ball K) S₁] [Algebra (Ball K) S₂] [Algebra (Ball K) S₃]
  [Algebra.FiniteType (Ball K) S₁] [Algebra.FiniteType (Ball K) S₂]
  [Algebra.FiniteType (Ball K) S₃]

/-- `K`-linear pullback on `monskyWashnitzerCohomology` induced by `Φ : S₁† →ₐ[K°] S₂†`. -/
noncomputable def monskyWashnitzerCohomologyMapOfWeakCompletion {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (Φ : weakCompletion π S₁ →ₐ[Ball K] weakCompletion π S₂) (p : ℕ) :
    monskyWashnitzerCohomology S₁ hπ hπ1 p →ₗ[K] monskyWashnitzerCohomology S₂ hπ hπ1 p :=
  have : IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S₁) :=
    weakCompletion.isDaggerAlgebra_tensorProduct hπ hπ1
  have : IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S₂) :=
    weakCompletion.isDaggerAlgebra_tensorProduct hπ hπ1
  Omega.deRhamCohomologyMap (weakCompletion.genericFibreMap K Φ) p

/-- Definitional unfolding of `monskyWashnitzerCohomologyMapOfWeakCompletion` as
`Omega.deRhamCohomologyMap` along `weakCompletion.genericFibreMap K Φ`. -/
theorem monskyWashnitzerCohomologyMapOfWeakCompletion_def {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (Φ : weakCompletion π S₁ →ₐ[Ball K] weakCompletion π S₂) (p : ℕ)
    [IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S₁)]
    [IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S₂)] :
    monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 Φ p =
      Omega.deRhamCohomologyMap (weakCompletion.genericFibreMap K Φ) p :=
  (rfl)

/-- `monskyWashnitzerCohomologyMapOfWeakCompletion` along `AlgHom.id` is `LinearMap.id`. -/
@[simp]
theorem monskyWashnitzerCohomologyMapOfWeakCompletion_id {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (p : ℕ) :
    monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1
      (AlgHom.id (Ball K) (weakCompletion π S₁)) p = LinearMap.id := by
  have : IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S₁) :=
    weakCompletion.isDaggerAlgebra_tensorProduct hπ hπ1
  rw [monskyWashnitzerCohomologyMapOfWeakCompletion_def, weakCompletion.genericFibreMap_id,
    Omega.deRhamCohomologyMap_id]
  rfl

/-- Functoriality of `monskyWashnitzerCohomologyMapOfWeakCompletion` under composition of
weak-completion homomorphisms. -/
@[simp]
theorem monskyWashnitzerCohomologyMapOfWeakCompletion_comp {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (Ψ : weakCompletion π S₂ →ₐ[Ball K] weakCompletion π S₃)
    (Φ : weakCompletion π S₁ →ₐ[Ball K] weakCompletion π S₂) (p : ℕ) :
    monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 (Ψ.comp Φ) p =
      (monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 Ψ p).comp
        (monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 Φ p) := by
  have : IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S₁) :=
    weakCompletion.isDaggerAlgebra_tensorProduct hπ hπ1
  have : IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S₂) :=
    weakCompletion.isDaggerAlgebra_tensorProduct hπ hπ1
  have : IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π S₃) :=
    weakCompletion.isDaggerAlgebra_tensorProduct hπ hπ1
  rw [monskyWashnitzerCohomologyMapOfWeakCompletion_def,
    monskyWashnitzerCohomologyMapOfWeakCompletion_def,
    monskyWashnitzerCohomologyMapOfWeakCompletion_def,
    weakCompletion.genericFibreMap_comp, Omega.deRhamCohomologyMap_comp]
  rfl

/-- `K`-linear pullback on `monskyWashnitzerCohomology` induced by `f : S₁ →ₐ[K°] S₂`. -/
noncomputable def monskyWashnitzerCohomologyMap {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (f : S₁ →ₐ[Ball K] S₂) (p : ℕ) :
    monskyWashnitzerCohomology S₁ hπ hπ1 p →ₗ[K] monskyWashnitzerCohomology S₂ hπ hπ1 p :=
  monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 (weakCompletion.map π f) p

/-- Definitional unfolding of `monskyWashnitzerCohomologyMap hπ hπ1 f p` via
`weakCompletion.map π f`. -/
theorem monskyWashnitzerCohomologyMap_def {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (f : S₁ →ₐ[Ball K] S₂) (p : ℕ) :
    monskyWashnitzerCohomologyMap hπ hπ1 f p =
      monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 (weakCompletion.map π f) p :=
  (rfl)

/-- `monskyWashnitzerCohomologyMap` along `AlgHom.id` is `LinearMap.id`. -/
@[simp]
theorem monskyWashnitzerCohomologyMap_id {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (p : ℕ) :
    monskyWashnitzerCohomologyMap hπ hπ1 (AlgHom.id (Ball K) S₁) p = LinearMap.id := by
  rw [monskyWashnitzerCohomologyMap_def, weakCompletion.map_id,
    monskyWashnitzerCohomologyMapOfWeakCompletion_id]

/-- Functoriality of `monskyWashnitzerCohomologyMap` under composition of `K°`-algebra
homomorphisms. -/
@[simp]
theorem monskyWashnitzerCohomologyMap_comp {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (g : S₂ →ₐ[Ball K] S₃) (f : S₁ →ₐ[Ball K] S₂) (p : ℕ) :
    monskyWashnitzerCohomologyMap hπ hπ1 (g.comp f) p =
      (monskyWashnitzerCohomologyMap hπ hπ1 g p).comp
        (monskyWashnitzerCohomologyMap hπ hπ1 f p) := by
  rw [monskyWashnitzerCohomologyMap_def, weakCompletion.map_comp,
    monskyWashnitzerCohomologyMapOfWeakCompletion_comp, ← monskyWashnitzerCohomologyMap_def,
    ← monskyWashnitzerCohomologyMap_def]

/-- `K`-linear isomorphism on `monskyWashnitzerCohomology` induced by `E : S₁† ≃ₐ[K°] S₂†`. -/
noncomputable def monskyWashnitzerCohomologyCongrOfWeakCompletion {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂) (p : ℕ) :
    monskyWashnitzerCohomology S₁ hπ hπ1 p ≃ₗ[K] monskyWashnitzerCohomology S₂ hπ hπ1 p :=
  LinearEquiv.ofLinearMap (monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 E.toAlgHom p)
    (monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 E.symm.toAlgHom p)
    (by
      rw [← monskyWashnitzerCohomologyMapOfWeakCompletion_comp, AlgEquiv.comp_symm,
        monskyWashnitzerCohomologyMapOfWeakCompletion_id])
    (by
      rw [← monskyWashnitzerCohomologyMapOfWeakCompletion_comp, AlgEquiv.symm_comp,
        monskyWashnitzerCohomologyMapOfWeakCompletion_id])

/-- Forward action of `monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E p`. -/
@[simp, grind =]
theorem monskyWashnitzerCohomologyCongrOfWeakCompletion_apply {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂) (p : ℕ)
    (c : monskyWashnitzerCohomology S₁ hπ hπ1 p) :
    monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E p c =
      monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 E.toAlgHom p c :=
  (rfl)

/-- Inverse action of `monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E p`. -/
@[simp, grind =]
theorem monskyWashnitzerCohomologyCongrOfWeakCompletion_symm_apply {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂) (p : ℕ)
    (c : monskyWashnitzerCohomology S₂ hπ hπ1 p) :
    (monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E p).symm c =
      monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 E.symm.toAlgHom p c :=
  (rfl)

/-- `monskyWashnitzerCohomologyCongrOfWeakCompletion` along `AlgEquiv.refl` is
`LinearEquiv.refl`. -/
@[simp]
theorem monskyWashnitzerCohomologyCongrOfWeakCompletion_refl {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (p : ℕ) :
    monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1
      (AlgEquiv.refl : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₁) p =
      LinearEquiv.refl K _ := by
  ext c
  simp

/-- The inverse of `monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E p` is
`monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E.symm p`. -/
theorem monskyWashnitzerCohomologyCongrOfWeakCompletion_symm {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂) (p : ℕ) :
    (monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E p).symm =
      monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E.symm p := by
  ext c
  rfl

/-- Functoriality of `monskyWashnitzerCohomologyCongrOfWeakCompletion` under composition of
weak-completion equivalences. -/
@[simp]
theorem monskyWashnitzerCohomologyCongrOfWeakCompletion_trans {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1) (E₁ : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂)
    (E₂ : weakCompletion π S₂ ≃ₐ[Ball K] weakCompletion π S₃) (p : ℕ) :
    monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 (E₁.trans E₂) p =
      (monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E₁ p).trans
        (monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1 E₂ p) := by
  ext c
  change monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 (E₂.toAlgHom.comp E₁.toAlgHom) p c = _
  simp

end Functoriality

section SmoothInvariance

variable [IsNoetherianRing (Ball K)] {S₁ S₂ : Type*}
  [CommRing S₁] [Algebra (Ball K) S₁] [Algebra.IsStandardSmooth (Ball K) S₁]
  [CommRing S₂] [Algebra (Ball K) S₂] [Algebra.IsStandardSmooth (Ball K) S₂]

/-- **Monsky–Washnitzer lift invariance**: over Noetherian `K°` with `π ≠ 0` and `‖π‖ < 1`, any
special-fibre isomorphism `e : (S₁ ⧸ π S₁) ≃ₐ[K°] (S₂ ⧸ π S₂)` between standard smooth
`K°`-algebras induces canonical `K`-linear isomorphisms
`H^p_MW(S₁ / K°; K) ≃ₗ[K] H^p_MW(S₂ / K°; K)` in all degrees `p : ℕ`. -/
noncomputable def monskyWashnitzerCohomologySmoothLiftEquiv {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π}))
    (p : ℕ) :
    monskyWashnitzerCohomology S₁ hπ hπ1 p ≃ₗ[K] monskyWashnitzerCohomology S₂ hπ hπ1 p :=
  monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1
    (weakCompletion.smoothLiftAlgEquiv hπ hπ1 e) p

/-- Definitional unfolding of `monskyWashnitzerCohomologySmoothLiftEquiv hπ hπ1 e p` via
`weakCompletion.smoothLiftAlgEquiv`. -/
theorem monskyWashnitzerCohomologySmoothLiftEquiv_def {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π}))
    (p : ℕ) :
    monskyWashnitzerCohomologySmoothLiftEquiv hπ hπ1 e p =
      monskyWashnitzerCohomologyCongrOfWeakCompletion hπ hπ1
        (weakCompletion.smoothLiftAlgEquiv hπ hπ1 e) p :=
  (rfl)

/-- Forward action of `monskyWashnitzerCohomologySmoothLiftEquiv hπ hπ1 e p`. -/
@[simp, grind =]
theorem monskyWashnitzerCohomologySmoothLiftEquiv_apply {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π}))
    (p : ℕ) (c : monskyWashnitzerCohomology S₁ hπ hπ1 p) :
    monskyWashnitzerCohomologySmoothLiftEquiv hπ hπ1 e p c =
      monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1
        (weakCompletion.smoothLiftAlgEquiv hπ hπ1 e).toAlgHom p c :=
  (rfl)

/-- Inverse action of `monskyWashnitzerCohomologySmoothLiftEquiv hπ hπ1 e p`. -/
@[simp, grind =]
theorem monskyWashnitzerCohomologySmoothLiftEquiv_symm_apply {π : Ball K} (hπ : π ≠ 0)
    (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π}))
    (p : ℕ) (c : monskyWashnitzerCohomology S₂ hπ hπ1 p) :
    (monskyWashnitzerCohomologySmoothLiftEquiv hπ hπ1 e p).symm c =
      monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1
        (weakCompletion.smoothLiftAlgEquiv hπ hπ1 e).symm.toAlgHom p c :=
  (rfl)

/-- Combined lift-invariance statement: any special-fibre `K°`-algebra isomorphism `e` between
standard smooth `K°`-algebras over Noetherian `K°` (`0 < ‖π‖ < 1`) lifts to `E : S₁† ≃ₐ[K°] S₂†`
inducing a `K`-dagger algebra isomorphism of generic fibres and `K`-linear isomorphisms on
`monskyWashnitzerCohomology` in every degree `p : ℕ`. -/
theorem exists_genericFibreAlgEquiv_and_monskyWashnitzerCohomologyEquiv {π : Ball K}
    (hπ0 : 0 < ‖(π : K)‖) (hπ1 : ‖(π : K)‖ < 1)
    (e : (S₁ ⧸ Ideal.span {algebraMap (Ball K) S₁ π}) ≃ₐ[Ball K]
      (S₂ ⧸ Ideal.span {algebraMap (Ball K) S₂ π})) :
    have hπ : π ≠ 0 := fun h0 ↦ (norm_pos_iff.mp hπ0) (congrArg Subtype.val h0)
    ∃ (E : weakCompletion π S₁ ≃ₐ[Ball K] weakCompletion π S₂)
      (EK : (K ⊗[Ball K] weakCompletion π S₁) ≃ₐ[K] (K ⊗[Ball K] weakCompletion π S₂)),
      weakCompletion.quotientMap π E.toAlgHom = e.toAlgHom ∧
      EK = weakCompletion.genericFibreEquiv K E ∧
      ∀ p : ℕ, ∃ L : monskyWashnitzerCohomology S₁ hπ hπ1 p ≃ₗ[K]
          monskyWashnitzerCohomology S₂ hπ hπ1 p,
        L.toLinearMap = monskyWashnitzerCohomologyMapOfWeakCompletion hπ hπ1 E.toAlgHom p := by
  intro hπ
  refine ⟨weakCompletion.smoothLiftAlgEquiv hπ hπ1 e,
    weakCompletion.smoothGenericFibreAlgEquiv hπ hπ1 e,
    weakCompletion.quotientMap_smoothLiftAlgEquiv hπ hπ1 e, rfl, fun p ↦
      ⟨monskyWashnitzerCohomologySmoothLiftEquiv hπ hπ1 e p, rfl⟩⟩

end SmoothInvariance

end MonskyWashnitzerCohomology


/-! ### 3. Domain-authentic `[Nontrivial]` witness -/

section Witness

/-- Canonical `K`-dagger algebra isomorphism identifying the generic fibre
`K ⊗[K°] weakCompletion π (MvPolynomial σ K°)` of a polynomial algebra over `K°` with
`washnitzerAlgebra σ K`. -/
noncomputable def weakCompletion.genericFibrePolyEquiv (σ K : Type*) [Finite σ]
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {π : Ball K}
    (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    (K ⊗[Ball K] weakCompletion π (MvPolynomial σ (Ball K))) ≃ₐ[K] washnitzerAlgebra σ K := by
  have hπK : (π : K) ≠ 0 := by simpa using hπ
  let : NontriviallyNormedField K :=
    { ‹NormedField K› with
      non_trivial := ⟨(π : K)⁻¹, by
        rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hπK, hπ1⟩⟩ }
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
    (weakCompletion.polynomialEquiv (σ := σ) hπ hπ1)).trans
      (intWashnitzerAlgebra.scalarExtensionEquiv σ K)

/-- Action of `weakCompletion.genericFibrePolyEquiv` on a pure tensor `c ⊗ₜ z`. -/
@[simp, grind =]
theorem weakCompletion.genericFibrePolyEquiv_tmul (σ K : Type*) [Finite σ]
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {π : Ball K}
    (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (c : K)
    (z : weakCompletion π (MvPolynomial σ (Ball K))) :
    weakCompletion.genericFibrePolyEquiv σ K hπ hπ1 (c ⊗ₜ[Ball K] z) =
      c • intWashnitzerAlgebra.toWashnitzerAlgebra σ K
        (weakCompletion.polynomialEquiv (σ := σ) hπ hπ1 z) := by
  have hπK : (π : K) ≠ 0 := by simpa using hπ
  let : NontriviallyNormedField K :=
    { ‹NormedField K› with
      non_trivial := ⟨(π : K)⁻¹, by
        rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hπK, hπ1⟩⟩ }
  change intWashnitzerAlgebra.scalarExtensionEquiv σ K
    (c ⊗ₜ[Ball K] weakCompletion.polynomialEquiv (σ := σ) hπ hπ1 z) = _
  exact intWashnitzerAlgebra.scalarExtensionEquiv_tmul c _

/-- Definitional characterization of `weakCompletion.genericFibrePolyEquiv` as the composition of
`weakCompletion.polynomialEquiv` (base-changed to `K`) with
`intWashnitzerAlgebra.scalarExtensionEquiv`. -/
theorem weakCompletion.genericFibrePolyEquiv_def (σ K : Type*) [Finite σ]
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {π : Ball K}
    (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    weakCompletion.genericFibrePolyEquiv σ K hπ hπ1 =
      (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
        (weakCompletion.polynomialEquiv (σ := σ) hπ hπ1)).trans
        (intWashnitzerAlgebra.scalarExtensionEquiv σ K) := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext c z
  simp

/-- Canonical `K`-linear isomorphism `H^0_MW(K°[∅] / K°; K) ≃ₗ[K] K` for `π ≠ 0`, `‖π‖ < 1`. -/
noncomputable def monskyWashnitzerCohomologyPolyZeroEquiv (K : Type*)
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {π : Ball K}
    (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    monskyWashnitzerCohomology (MvPolynomial (Fin 0) (Ball K)) hπ hπ1 0 ≃ₗ[K] K := by
  have : IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π (MvPolynomial (Fin 0) (Ball K))) :=
    weakCompletion.isDaggerAlgebra_tensorProduct hπ hπ1
  exact (Omega.deRhamCohomologyCongr
    (weakCompletion.genericFibrePolyEquiv (Fin 0) K hπ hπ1) 0).trans
    (Omega.deRhamCohomologyZeroWashnitzerEmptyEquiv K)

/-- Definitional unfolding of `monskyWashnitzerCohomologyPolyZeroEquiv` as the composition of
`Omega.deRhamCohomologyCongr` along `weakCompletion.genericFibrePolyEquiv` with
`Omega.deRhamCohomologyZeroWashnitzerEmptyEquiv`. -/
theorem monskyWashnitzerCohomologyPolyZeroEquiv_def (K : Type*)
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {π : Ball K}
    (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    [IsDaggerAlgebra K (K ⊗[Ball K] weakCompletion π (MvPolynomial (Fin 0) (Ball K)))] :
    monskyWashnitzerCohomologyPolyZeroEquiv K hπ hπ1 =
      (Omega.deRhamCohomologyCongr
        (weakCompletion.genericFibrePolyEquiv (Fin 0) K hπ hπ1) 0).trans
        (Omega.deRhamCohomologyZeroWashnitzerEmptyEquiv K) :=
  (rfl)

/-- The uniformizer `2 ∈ ℤ_[2] = (ℚ_[2])°` in the unit closed ball of `ℚ_[2]`. -/
noncomputable def padicTwoUniformizer : Ball ℚ_[2] :=
  ⟨((2 : ℕ) : ℚ_[2]), Subring.mem_unitClosedBall.mpr (by rw [Padic.norm_p]; norm_num)⟩

/-- Coercion of `padicTwoUniformizer` to `ℚ_[2]` equals `2`. -/
@[simp]
theorem coe_padicTwoUniformizer : (padicTwoUniformizer : ℚ_[2]) = 2 := by
  change ((2 : ℕ) : ℚ_[2]) = 2
  norm_num

/-- The `2`-adic uniformizer `padicTwoUniformizer` is nonzero in `ℤ_[2]`. -/
theorem padicTwoUniformizer_ne_zero : padicTwoUniformizer ≠ 0 := by
  intro h
  have hv : ((2 : ℕ) : ℚ_[2]) = 0 := congrArg Subtype.val h
  exact Nat.cast_ne_zero.mpr (by decide) hv

/-- The `2`-adic uniformizer `padicTwoUniformizer` has norm strictly less than `1` in `ℚ_[2]`. -/
theorem padicTwoUniformizer_norm_lt_one : ‖(padicTwoUniformizer : ℚ_[2])‖ < 1 := by
  change ‖((2 : ℕ) : ℚ_[2])‖ < 1
  rw [Padic.norm_p]
  norm_num

/-- Concrete `[Nontrivial]` `2`-adic witness for degree-`0` Monsky–Washnitzer cohomology
`H^0_MW(ℤ_[2][∅] / ℤ_[2]; ℚ_[2])` at `π = 2 ∈ ℤ_[2]`. -/
instance instNontrivialMonskyWashnitzerCohomologyPadicTwoZero :
    Nontrivial (monskyWashnitzerCohomology (MvPolynomial (Fin 0) (Ball ℚ_[2]))
      padicTwoUniformizer_ne_zero padicTwoUniformizer_norm_lt_one 0) :=
  (monskyWashnitzerCohomologyPolyZeroEquiv ℚ_[2]
    padicTwoUniformizer_ne_zero padicTwoUniformizer_norm_lt_one).toEquiv.nontrivial

end Witness

end TauCeti.Dagger
