/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Star.RosatiInvolution
public import PaperLib.AlgebraicGeometry.AbelianVariety.GL2Type
public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTateConsequences
public import PaperLib.AlgebraicGeometry.AbelianVariety.PoincareReducibility
public import PaperLib.AlgebraicGeometry.AbelianVariety.PolarizedAbelian
public import PaperLib.NumberTheory.EllipticCurve.FaltingsMordell.TateIsogeny

import Mathlib.LinearAlgebra.Basis.VectorSpace
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic

/-!
# Tate–Weil Pairings, Rosati Involutions, Prym–Tyurin Varieties, and Finite-Field Isogeny Pillars

Develops polarized abelian varieties, Prym/Prym–Tyurin subvarieties, and finite-field isogeny
theory over `PaperLib.AlgebraicGeometry.AbelianVariety.PolarizedAbelian`:

1. **Cyclotomic `ℓ`-adic Tate modules & Tate–Weil pairings** (standard Lean axioms):
   `cyclotomicTateModule ℓ L = T_ℓ(Lˣ)` with `cyclotomicGaloisRepresentation`, prime-to-`ℓ`
   integral Tate equivalences, and alternating Galois-equivariant nondegenerate `IsTateWeilPairing`.
2. **Rational duals, Rosati involutions, and RM/CM** (standard Lean axioms): `ratDualHom`,
   `ratEndDual`, `rosatiInvolution`, `PaperLib.LinearMap.IsRosatiPositive` bridge, and RM/CM.
3. **Involution idempotents, Prym & Prym–Tyurin varieties** (standard Lean axioms): orthogonal
   idempotents `e_+ = (1 + σ)/2`, `e_- = (1 - σ)/2` in `RatEnd J`, `IsPrymVariety` with
   all-characteristic Wirtinger decomposition on `A.prod A` of degree `2^{2g}`, and
   `IsPrymTyurinVariety` of exponent `q ≥ 1`.
4. **Dual existence and Honda–Tate (1968) pillars with Tate (1966) corollaries & sharpness**:
   declares the two atomic megatheorems `exists_isDualAbelianVariety` and
   `honda_tate_simple_classification`, deduces `tate_finiteField_hom_bijective` from
   `tate_finitelyGeneratedField`, derives `@[megatheorem_corollary]` consequences, and proves base
   cases (`dim_eq_zero_of_isDualAbelianVariety_trivial`,
   `not_exists_isDualAbelianVariety_toAbelianVariety_trivial`) and sharpness counterexamples
   (`not_injective_tateHomMap_f2_supersingular_two`) under standard Lean axioms.

## Main declarations

* `cyclotomicTateModule`, `cyclotomicGaloisRepresentation`, `IsIsogeny.galoisTateEquivOfCoprime`,
  `IsPrincipalPolarizationHom.galoisTateEquiv`, `IsTateWeilPairing`.
* `ratDualHom`, `ratEndDual`, `rosatiInvolution`, `HasRealMultiplicationWith`,
  `HasRealMultiplication`, `HasComplexMultiplicationWith`, `HasComplexMultiplication`.
* `IsInvolutionHom`, `involutionPlusHom`, `involutionMinusHom`, `involutionPlusRatEnd`,
  `involutionMinusRatEnd`, `IsPrymVariety`, `isPrymVariety_prodCommIso`, `IsPrymTyurinVariety`.
* `exists_isDualAbelianVariety`, `honda_tate_simple_classification` (`megatheorem`), corollaries
  `tate_finiteField_hom_bijective`, `dual`, `Hom.dual`, `tateFiniteFieldHomLinearEquiv`,
  `hondaTateQuotientEquiv`, and base-case / sharpness theorems
  `dim_eq_zero_of_isDualAbelianVariety_trivial`,
  `not_exists_isDualAbelianVariety_toAbelianVariety_trivial`,
  `not_injective_tateHomMap_f2_supersingular_two`, `not_bijective_tateHomMap_of_not_finite_complex`,
  `exists_f2_supersingular_simple_weilNumber`,
  `not_areIsogenous_iff_frobeniusMinpoly_of_not_isSimple`.

## References

* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, Springer, 1992
  (`10.1007/978-3-662-02788-2`).
* A. Beauville, *Prym varieties and the Schottky problem*, Invent. Math. **41** (1977), 149–196
  (`10.1007/bf01418373`).
* A. Grothendieck, *FGA V, VI*, Sém. Bourbaki, Exp. 232 & 236 (1962), Thm. 3.3.
* T. Honda, *Isogeny classes of abelian varieties over finite fields*, J. Math. Soc. Japan **20**
  (1968), 83–95 (`10.2969/jmsj/02010083`).
* S. Lang, *Abelian Varieties*, Springer, 1983 (`10.1007/978-1-4419-8534-7`).
* J. S. Milne, *Abelian Varieties*, Arithmetic Geometry, Springer, 1986
  (`10.1007/978-1-4613-8655-1_5`).
* D. Mumford, *Abelian Varieties*, Oxford, 1970; *Prym Varieties I*, 1974
  (`10.1016/b978-0-12-044850-0.50032-0`).
* J. P. Murre, *Publ. Math. IHÉS* **23** (1964), 5–43 (`10.1007/bf02684309`).
* J. Tate, *Invent. Math.* **2** (1966), 134–144 (`10.1007/bf01404549`); Sém. Bourbaki, Exp. 352
  (1971, `10.1007/bfb0058807`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry TensorProduct Representation
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety

open scoped Hom CategoryTheory.MonObj

namespace PaperLib.AlgebraicGeometry.AbelianVariety
universe u v
noncomputable section

/-! ### 1. Cyclotomic `ℓ`-adic Tate Module, Prime-to-`ℓ` Equivalence & Tate–Weil Pairings -/

section CyclotomicAndWeilPairing

/-- The **cyclotomic `ℓ`-adic Tate module** `ℤ_ℓ(1) = T_ℓ(Lˣ)` of the multiplicative group `Lˣ`
of a field `L`, realized via `TauCeti.TateModule ℓ (Additive Lˣ)`. -/
abbrev cyclotomicTateModule (ℓ : ℕ) (L : Type u) [Field L] : Type u :=
  TauCeti.TateModule ℓ (Additive Lˣ)

/-- Left Galois action of `σ : L ≃ₐ[K] L` on `Additive Lˣ`. -/
def galoisUnitsAction (K L : Type u) [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) :
    Additive Lˣ →+ Additive Lˣ where
  toFun u := Additive.ofMul (Units.map σ.toRingHom.toMonoidHom (Additive.toMul u))
  map_zero' := by simp
  map_add' x y := by simp [toMul_add, map_mul, ofMul_mul]

theorem galoisUnitsAction_def (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (u : Additive Lˣ) :
    galoisUnitsAction K L σ u =
      Additive.ofMul (Units.map σ.toRingHom.toMonoidHom (Additive.toMul u)) := by rfl

@[simp]
theorem galoisUnitsAction_one (K L : Type u) [Field K] [Field L] [Algebra K L] :
    galoisUnitsAction K L 1 = AddMonoidHom.id (Additive Lˣ) :=
  AddMonoidHom.ext fun u ↦ by
    rw [galoisUnitsAction_def, AddMonoidHom.id_apply]
    have hmap : Units.map (1 : L ≃ₐ[K] L).toRingHom.toMonoidHom (Additive.toMul u) =
        Additive.toMul u := Units.ext rfl
    rw [hmap, ofMul_toMul]

@[simp]
theorem galoisUnitsAction_mul (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ τ : L ≃ₐ[K] L) :
    galoisUnitsAction K L (σ * τ) = (galoisUnitsAction K L σ).comp (galoisUnitsAction K L τ) :=
  AddMonoidHom.ext fun u ↦ by
    rw [galoisUnitsAction_def, AddMonoidHom.comp_apply, galoisUnitsAction_def,
      galoisUnitsAction_def, toMul_ofMul]
    exact congrArg Additive.ofMul (Units.ext rfl)

/-- The **`ℓ`-adic cyclotomic Galois representation** of `Gal(L/K) = (L ≃ₐ[K] L)` on
`cyclotomicTateModule ℓ L = T_ℓ(Lˣ)`. -/
def cyclotomicGaloisRepresentation (ℓ : ℕ) [Fact ℓ.Prime] (K L : Type u) [Field K] [Field L]
    [Algebra K L] :
    Representation ℤ_[ℓ] (L ≃ₐ[K] L) (cyclotomicTateModule ℓ L) where
  toFun σ := TauCeti.TateModule.mapLinearMap (galoisUnitsAction K L σ)
  map_one' := LinearMap.ext fun x ↦ by
    rw [Module.End.one_eq_id, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
      galoisUnitsAction_one, TauCeti.TateModule.map_id, AddMonoidHom.id_apply]
  map_mul' σ τ := LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, TauCeti.TateModule.mapLinearMap_apply,
      TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.mapLinearMap_apply,
      galoisUnitsAction_mul, TauCeti.TateModule.map_comp, AddMonoidHom.comp_apply]

theorem cyclotomicGaloisRepresentation_def (ℓ : ℕ) [Fact ℓ.Prime] (K L : Type u) [Field K]
    [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) :
    cyclotomicGaloisRepresentation ℓ K L σ =
      TauCeti.TateModule.mapLinearMap (galoisUnitsAction K L σ) := by rfl

/-- **Integral `ℓ`-adic Tate isomorphism for prime-to-`ℓ` isogenies**: every isogeny `f : A ⟶ B`
over `K` whose degree is coprime to `ℓ` induces a `Gal(L/K)`-equivariant `ℤ_[ℓ]`-linear
isomorphism `T_ℓ(A, L) ≃ T_ℓ(B, L)`. -/
def IsIsogeny.galoisTateEquivOfCoprime {K : Type u} [Field K] {A B : AbelianVariety K}
    {f : A ⟶ B} (hf : IsIsogeny f) (ℓ : ℕ) [Fact ℓ.Prime] (hcop : ℓ.Coprime (degree f))
    (L : Type u) [Field L] [Algebra K L] :
    (galoisTateRepresentation ℓ A L).Equiv (galoisTateRepresentation ℓ B L) := by
  have hu : IsUnit (degree f : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  let dUnit : (ℤ_[ℓ])ˣ := hu.unit
  let fwd := tateIntertwiningMap ℓ L f
  let bwd := ((↑dUnit⁻¹ : ℤ_[ℓ])) • tateIntertwiningMap ℓ L (IsIsogeny.dual hf)
  have hinv_mul : (↑dUnit⁻¹ : ℤ_[ℓ]) * (degree f : ℤ_[ℓ]) = 1 := hu.val_inv_mul
  have hleft : bwd.comp fwd = IntertwiningMap.id (galoisTateRepresentation ℓ A L) := by
    simp only [fwd, bwd, IntertwiningMap.smul_comp, ← tateIntertwiningMap_comp,
      IsIsogeny.comp_dual hf, tateIntertwiningMap_mulBy, Int.cast_natCast, smul_smul, hinv_mul,
      one_smul]
  have hright : fwd.comp bwd = IntertwiningMap.id (galoisTateRepresentation ℓ B L) := by
    simp only [fwd, bwd, IntertwiningMap.comp_smul, ← tateIntertwiningMap_comp,
      IsIsogeny.dual_comp hf, tateIntertwiningMap_mulBy, Int.cast_natCast, smul_smul, hinv_mul,
      one_smul]
  exact Representation.Equiv.mk
    (LinearEquiv.ofLinearMap fwd.toLinearMap bwd.toLinearMap
      (congrArg IntertwiningMap.toLinearMap hright) (congrArg IntertwiningMap.toLinearMap hleft))
    fwd.isIntertwining'

@[simp, grind =]
theorem IsIsogeny.galoisTateEquivOfCoprime_apply {K : Type u} [Field K] {A B : AbelianVariety K}
    {f : A ⟶ B} (hf : IsIsogeny f) (ℓ : ℕ) [Fact ℓ.Prime] (hcop : ℓ.Coprime (degree f))
    (L : Type u) [Field L] [Algebra K L] (x : pointTateModule ℓ A (specOver K L)) :
    IsIsogeny.galoisTateEquivOfCoprime hf ℓ hcop L x = pointTateModuleMap ℓ f (specOver K L) x := by
  simp [IsIsogeny.galoisTateEquivOfCoprime]

@[simp, grind =]
theorem IsIsogeny.galoisTateEquivOfCoprime_toLinearEquiv_apply {K : Type u} [Field K]
    {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f) (ℓ : ℕ) [Fact ℓ.Prime]
    (hcop : ℓ.Coprime (degree f)) (L : Type u) [Field L] [Algebra K L]
    (x : pointTateModule ℓ A (specOver K L)) :
    (IsIsogeny.galoisTateEquivOfCoprime hf ℓ hcop L).toLinearEquiv x =
      pointTateModuleMap ℓ f (specOver K L) x := by
  simp [IsIsogeny.galoisTateEquivOfCoprime, tateIntertwiningMap_def]

/-- Every polarization homomorphism `lam : A ⟶ Ad` is an isogeny. -/
theorem IsPolarizationHom.isIsogeny {K : Type u} [Field K] {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {hA : IsDualAbelianVariety A Ad e} {lam : A ⟶ Ad} (hlam : IsPolarizationHom hA lam) :
    IsIsogeny lam :=
  ((isPolarizationHom_iff hA lam).mp hlam).1

/-- Every principal polarization homomorphism is a polarization homomorphism. -/
theorem IsPrincipalPolarizationHom.isPolarizationHom {K : Type u} [Field K]
    {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {hA : IsDualAbelianVariety A Ad e} {lam : A ⟶ Ad}
    (hlam : IsPrincipalPolarizationHom hA lam) :
    IsPolarizationHom hA lam :=
  ((isPrincipalPolarizationHom_iff hA lam).mp hlam).1

/-- Every principal polarization homomorphism has degree `1`. -/
theorem IsPrincipalPolarizationHom.degree_eq_one {K : Type u} [Field K]
    {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {hA : IsDualAbelianVariety A Ad e} {lam : A ⟶ Ad}
    (hlam : IsPrincipalPolarizationHom hA lam) :
    degree lam = 1 :=
  ((isPrincipalPolarizationHom_iff hA lam).mp hlam).2

/-- Every principal polarization `lam : A ⟶ Ad` induces an integral `Gal(L/K)`-equivariant
`ℤ_[ℓ]`-module isomorphism `T_ℓ(A, L) ≃ T_ℓ(Ad, L)` for every prime `ℓ`. -/
def IsPrincipalPolarizationHom.galoisTateEquiv {K : Type u} [Field K] {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {hA : IsDualAbelianVariety A Ad e} {lam : A ⟶ Ad} (hlam : IsPrincipalPolarizationHom hA lam)
    (ℓ : ℕ) [Fact ℓ.Prime] (L : Type u) [Field L] [Algebra K L] :
    (galoisTateRepresentation ℓ A L).Equiv (galoisTateRepresentation ℓ Ad L) :=
  IsIsogeny.galoisTateEquivOfCoprime
    (IsPolarizationHom.isIsogeny (IsPrincipalPolarizationHom.isPolarizationHom hlam)) ℓ
    (by rw [IsPrincipalPolarizationHom.degree_eq_one hlam]; exact Nat.coprime_one_right ℓ) L

@[simp, grind =]
theorem IsPrincipalPolarizationHom.galoisTateEquiv_apply {K : Type u} [Field K]
    {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {hA : IsDualAbelianVariety A Ad e} {lam : A ⟶ Ad} (hlam : IsPrincipalPolarizationHom hA lam)
    (ℓ : ℕ) [Fact ℓ.Prime] (L : Type u) [Field L] [Algebra K L]
    (x : pointTateModule ℓ A (specOver K L)) :
    IsPrincipalPolarizationHom.galoisTateEquiv hlam ℓ L x =
      pointTateModuleMap ℓ lam (specOver K L) x :=
  IsIsogeny.galoisTateEquivOfCoprime_apply _ ℓ _ L x

/-- A `ℤ_[ℓ]`-bilinear pairing `E : T_ℓ(A, L) →ₗ[ℤ_[ℓ]] T_ℓ(A, L) →ₗ[ℤ_[ℓ]] M` into a
`Gal(L/K)`-representation `ρ` is a **Tate–Weil pairing** if it is alternating (`E x x = 0`),
`Gal(L/K)`-equivariant, and left-separating (`(∀ y, E x y = 0) → x = 0`). -/
def IsTateWeilPairing {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K}
    {L : Type u} [Field L] [Algebra K L] {M : Type v} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (ρ : Representation ℤ_[ℓ] (L ≃ₐ[K] L) M)
    (E : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]]
      pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] M) : Prop :=
  (∀ x, E x x = 0) ∧
    (∀ (σ : L ≃ₐ[K] L) x y,
      E (galoisTateRepresentation ℓ A L σ x) (galoisTateRepresentation ℓ A L σ y) = ρ σ (E x y)) ∧
    (∀ x, (∀ y, E x y = 0) → x = 0)

theorem isTateWeilPairing_def {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K}
    {L : Type u} [Field L] [Algebra K L] {M : Type v} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (ρ : Representation ℤ_[ℓ] (L ≃ₐ[K] L) M)
    (E : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]]
      pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] M) :
    IsTateWeilPairing ρ E =
      ((∀ x, E x x = 0) ∧
        (∀ (σ : L ≃ₐ[K] L) x y,
          E (galoisTateRepresentation ℓ A L σ x) (galoisTateRepresentation ℓ A L σ y) =
            ρ σ (E x y)) ∧
        (∀ x, (∀ y, E x y = 0) → x = 0)) := by rfl

@[grind =]
theorem isTateWeilPairing_iff {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K}
    {L : Type u} [Field L] [Algebra K L] {M : Type v} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (ρ : Representation ℤ_[ℓ] (L ≃ₐ[K] L) M)
    (E : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]]
      pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] M) :
    IsTateWeilPairing ρ E ↔
      (∀ x, E x x = 0) ∧
        (∀ (σ : L ≃ₐ[K] L) x y,
          E (galoisTateRepresentation ℓ A L σ x) (galoisTateRepresentation ℓ A L σ y) =
            ρ σ (E x y)) ∧
        (∀ x, (∀ y, E x y = 0) → x = 0) := Iff.rfl

/-- Every Tate–Weil pairing is skew-symmetric: `E y x = -E x y`. -/
theorem IsTateWeilPairing.skewSymm {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
    {A : AbelianVariety K} {L : Type u} [Field L] [Algebra K L] {M : Type v} [AddCommGroup M]
    [Module ℤ_[ℓ] M] {ρ : Representation ℤ_[ℓ] (L ≃ₐ[K] L) M}
    {E : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]]
      pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] M}
    (hE : IsTateWeilPairing ρ E) (x y : pointTateModule ℓ A (specOver K L)) :
    E y x = -E x y := by
  have hsum := hE.1 (x + y)
  simp only [map_add, LinearMap.add_apply, hE.1, zero_add, add_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Every Tate–Weil pairing is also right-separating (`(∀ x, E x y = 0) → y = 0`). -/
theorem IsTateWeilPairing.eq_zero_of_forall_left {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
    {A : AbelianVariety K} {L : Type u} [Field L] [Algebra K L] {M : Type v} [AddCommGroup M]
    [Module ℤ_[ℓ] M] {ρ : Representation ℤ_[ℓ] (L ≃ₐ[K] L) M}
    {E : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]]
      pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] M}
    (hE : IsTateWeilPairing ρ E) {y : pointTateModule ℓ A (specOver K L)}
    (hy : ∀ x, E x y = 0) : y = 0 :=
  hE.2.2 y fun x ↦ by rw [hE.skewSymm x y, hy x, neg_zero]

/-- Pulling back a Tate–Weil pairing along an isogeny `f : B ⟶ A` of degree coprime to `ℓ`
preserves `IsTateWeilPairing`. -/
theorem IsTateWeilPairing.pullbackOfCoprime {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
    {A B : AbelianVariety K} {f : B ⟶ A} (hf : IsIsogeny f) (hcop : ℓ.Coprime (degree f))
    {L : Type u} [Field L] [Algebra K L] {M : Type v} [AddCommGroup M] [Module ℤ_[ℓ] M]
    {ρ : Representation ℤ_[ℓ] (L ≃ₐ[K] L) M}
    {E : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]]
      pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] M}
    (hE : IsTateWeilPairing ρ E) :
    IsTateWeilPairing ρ
      ((E.compl₂ (pointTateModuleMap ℓ f (specOver K L))).comp
        (pointTateModuleMap ℓ f (specOver K L))) := by
  refine ⟨fun x ↦ hE.1 _, fun σ x y ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : pointTateModuleMap ℓ f (specOver K L) (galoisTateRepresentation ℓ B L σ x) =
        galoisTateRepresentation ℓ A L σ (pointTateModuleMap ℓ f (specOver K L) x) := by
      simpa only [LinearMap.comp_apply, tateIntertwiningMap_def] using
        congrArg (fun g ↦ g x) ((tateIntertwiningMap ℓ L f).isIntertwining' σ)
    have hy' : pointTateModuleMap ℓ f (specOver K L) (galoisTateRepresentation ℓ B L σ y) =
        galoisTateRepresentation ℓ A L σ (pointTateModuleMap ℓ f (specOver K L) y) := by
      simpa only [LinearMap.comp_apply, tateIntertwiningMap_def] using
        congrArg (fun g ↦ g y) ((tateIntertwiningMap ℓ L f).isIntertwining' σ)
    dsimp only [LinearMap.comp_apply, LinearMap.compl₂_apply]
    rw [hx', hy', hE.2.1]
  · have hfx0 : pointTateModuleMap ℓ f (specOver K L) x = 0 := by
      refine hE.2.2 _ fun y ↦ ?_
      obtain ⟨z, hz⟩ :=
        (IsIsogeny.galoisTateEquivOfCoprime hf ℓ hcop L).toLinearEquiv.surjective y
      rw [← hz, IsIsogeny.galoisTateEquivOfCoprime_toLinearEquiv_apply]
      exact hx z
    exact (IsIsogeny.galoisTateEquivOfCoprime hf ℓ hcop L).toLinearEquiv.injective (by
      rw [IsIsogeny.galoisTateEquivOfCoprime_toLinearEquiv_apply, hfx0, map_zero])

/-- Non-vacuity and non-tautology witness for `IsTateWeilPairing`: over `AlgebraicClosure ℚ`, the
congruent-number elliptic curve `Y² = X³ - X` carries a nonzero `IsTateWeilPairing` on `T_ℓ`, while
the zero bilinear map fails `IsTateWeilPairing`. -/
theorem exists_elliptic_isTateWeilPairing_and_not_zero (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (E : AbelianVariety (AlgebraicClosure ℚ))
      (P : pointTateModule ℓ E (specOver (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)) →ₗ[ℤ_[ℓ]]
        pointTateModule ℓ E (specOver (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)) →ₗ[ℤ_[ℓ]]
          ℤ_[ℓ]),
      IsTateWeilPairing (Representation.trivial ℤ_[ℓ]
        (AlgebraicClosure ℚ ≃ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ) ℤ_[ℓ]) P ∧
        P ≠ 0 ∧
        ¬ IsTateWeilPairing (A := E) (Representation.trivial ℤ_[ℓ]
          (AlgebraicClosure ℚ ≃ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ) ℤ_[ℓ]) 0 := by
  let Ω := AlgebraicClosure ℚ
  let W : WeierstrassCurve Ω := ⟨0, 0, 0, -1, 0⟩
  have hW : W.IsElliptic := ⟨Ne.isUnit <| by
    have hΔ : W.Δ = (64 : Ω) := by
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
    rw [hΔ]; norm_num⟩
  let E : AbelianVariety Ω := @WeierstrassCurve.toAbelianVariety Ω _ W hW
  have hℓ : (ℓ : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨eT⟩ := @nonempty_linearEquiv_tateModule_toAbelianVariety Ω _ ℓ _ W hW Ω _ _ _ hℓ
  have hSubGal : Subsingleton (Ω ≃ₐ[Ω] Ω) := ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    have hx : algebraMap Ω Ω x = x := rfl; rw [← hx, σ.commutes, τ.commutes]⟩
  let symp : (Fin 2 → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
    LinearMap.mk₂ ℤ_[ℓ] (fun u v ↦ u 0 * v 1 - u 1 * v 0)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  let P : pointTateModule ℓ E (specOver Ω Ω) →ₗ[ℤ_[ℓ]]
      pointTateModule ℓ E (specOver Ω Ω) →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
    LinearMap.mk₂ ℤ_[ℓ] (fun x y ↦ symp (eT x) (eT y))
      (fun _ _ _ ↦ by rw [map_add, map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by rw [map_smul, map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by rw [map_add, map_add]) (fun _ _ _ ↦ by rw [map_smul, map_smul])
  have hP : IsTateWeilPairing (Representation.trivial ℤ_[ℓ] (Ω ≃ₐ[Ω] Ω) ℤ_[ℓ]) P := by
    refine ⟨fun x ↦ by change eT x 0 * eT x 1 - eT x 1 * eT x 0 = 0; ring,
      fun σ x y ↦ by rw [@Subsingleton.elim _ hSubGal σ 1, map_one]; rfl, fun x hx ↦ ?_⟩
    apply eT.injective; rw [map_zero]; funext i; fin_cases i
    · simpa [P, symp] using hx (eT.symm ![0, 1])
    · exact neg_eq_zero.mp (by simpa [P, symp] using hx (eT.symm ![1, 0]))
  have hPne : P ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun Q ↦ Q (eT.symm ![1, 0]) (eT.symm ![0, 1])) h0
    simp [P, symp] at hev
  have hnot0 : ¬ IsTateWeilPairing (A := E)
      (Representation.trivial ℤ_[ℓ] (Ω ≃ₐ[Ω] Ω) ℤ_[ℓ]) 0 := fun hz ↦ by
    have h10 := congrArg (fun v ↦ eT v 0) (hz.2.2 (eT.symm ![1, 0]) (fun _ ↦ rfl))
    simp at h10
  exact ⟨E, P, hP, hPne, hnot0⟩

end CyclotomicAndWeilPairing

/-! ### 2. Rational Dual Homomorphisms, Rosati Involution & Real/Complex Multiplication -/

section RosatiAndMultiplication

variable {K : Type u} [Field K]

private def dualHomAddHom {A Ad B Bd : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {eB : (picZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Bd.toOver}
    (hA : IsDualAbelianVariety A Ad eA) (hB : IsDualAbelianVariety B Bd eB) :
    Additive (A ⟶ B) →+ Additive (Bd ⟶ Ad) where
  toFun f := Additive.ofMul (hA.dualHom hB (Additive.toMul f))
  map_zero' := by simp
  map_add' f g := by simp [toMul_add, hA.dualHom_mul, ofMul_mul]

/-- `ℚ`-linear extension of `IsDualAbelianVariety.dualHom` to rational homomorphism spaces
`RatHom A B →ₗ[ℚ] RatHom Bd Ad`. -/
def ratDualHom {A Ad B Bd : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {eB : (picZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Bd.toOver}
    (hA : IsDualAbelianVariety A Ad eA) (hB : IsDualAbelianVariety B Bd eB) :
    RatHom A B →ₗ[ℚ] RatHom Bd Ad :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (dualHomAddHom hA hB).toIntLinearMap

@[simp, grind =]
theorem ratDualHom_tmul {A Ad B Bd : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {eB : (picZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Bd.toOver}
    (hA : IsDualAbelianVariety A Ad eA) (hB : IsDualAbelianVariety B Bd eB)
    (q : ℚ) (f : A ⟶ B) :
    ratDualHom hA hB (q ⊗ₜ[ℤ] Additive.ofMul f) = q ⊗ₜ[ℤ] Additive.ofMul (hA.dualHom hB f) := by
  rfl

@[simp, grind =]
theorem ratDualHom_toRatHom {A Ad B Bd : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {eB : (picZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Bd.toOver}
    (hA : IsDualAbelianVariety A Ad eA) (hB : IsDualAbelianVariety B Bd eB) (f : A ⟶ B) :
    ratDualHom hA hB (toRatHom f) = toRatHom (hA.dualHom hB f) := by
  rw [toRatHom_def, toRatHom_def, ratDualHom_tmul]

theorem ratDualHom_comp {A Ad B Bd C Cd : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {eB : (picZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Bd.toOver}
    {eC : (picZeroFunctor C ⋙ forget CommGrpCat).RepresentableBy Cd.toOver}
    (hA : IsDualAbelianVariety A Ad eA) (hB : IsDualAbelianVariety B Bd eB)
    (hC : IsDualAbelianVariety C Cd eC) (φ : RatHom A B) (ψ : RatHom B C) :
    ratDualHom hA hC (RatHom.comp φ ψ) =
      RatHom.comp (ratDualHom hB hC ψ) (ratDualHom hA hB φ) := by
  refine TensorProduct.inductionOn φ ?_ ?_
  · intro q f
    refine TensorProduct.inductionOn ψ ?_ ?_
    · intro r g
      rw [← ofMul_toMul f, ← ofMul_toMul g, RatHom.comp_tmul, ratDualHom_tmul,
        ratDualHom_tmul, ratDualHom_tmul, RatHom.comp_tmul, mul_comm q r,
        hA.dualHom_comp hB hC]
    · intro u v hu hv
      simp only [map_add, LinearMap.add_apply, hu, hv]
  · intro u v hu hv
    simp only [map_add, LinearMap.add_apply, hu, hv]

private def endDualAddHom {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) : AbelianVariety.End A →+ AbelianVariety.End Ad where
  toFun x := AbelianVariety.End.ofHom (hA.dualHom hA x.toHom)
  map_zero' := by apply AbelianVariety.End.ext; simp
  map_add' x y := by apply AbelianVariety.End.ext; simp [hA.dualHom_mul]

/-- The `ℚ`-linear dual endomorphism map `RatEnd A →ₗ[ℚ] RatEnd Ad` sending `q ⊗ₜ x` to
`q ⊗ₜ x^∨` (anti-multiplicative: `(x * y)^∨ = y^∨ * x^∨`). -/
def ratEndDual {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) : RatEnd A →ₗ[ℚ] RatEnd Ad :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (endDualAddHom hA).toIntLinearMap

@[simp, grind =]
theorem ratEndDual_tmul {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) (q : ℚ) (x : AbelianVariety.End A) :
    ratEndDual hA (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] AbelianVariety.End.ofHom (hA.dualHom hA x.toHom) := by
  rfl

@[simp]
theorem ratEndDual_one {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) :
    ratEndDual hA 1 = 1 := by
  change ratEndDual hA ((1 : ℚ) ⊗ₜ[ℤ] (1 : AbelianVariety.End A)) =
    (1 : ℚ) ⊗ₜ[ℤ] (1 : AbelianVariety.End Ad)
  rw [ratEndDual_tmul, AbelianVariety.End.toHom_one, hA.dualHom_id]
  have hid : AbelianVariety.End.ofHom (𝟙 Ad) = (1 : AbelianVariety.End Ad) := by
    apply AbelianVariety.End.ext; simp
  rw [hid]

theorem ratEndDual_mul {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) (x y : RatEnd A) :
    ratEndDual hA (x * y) = ratEndDual hA y * ratEndDual hA x := by
  have hml : ∀ (B : AbelianVariety K) (a b c : RatEnd B), a * (b + c) = a * b + a * c :=
    fun B a b c ↦ by
      simpa only [LinearMap.mul_apply'] using (LinearMap.mul ℚ (RatEnd B) a).map_add b c
  have hmr : ∀ (B : AbelianVariety K) (a b c : RatEnd B), (a + b) * c = a * c + b * c :=
    fun B a b c ↦ by
      simpa only [LinearMap.flip_apply, LinearMap.mul_apply'] using
        ((LinearMap.mul ℚ (RatEnd B)).flip c).map_add a b
  refine TensorProduct.inductionOn x ?_ ?_
  · intro q a
    refine TensorProduct.inductionOn y ?_ ?_
    · intro r b
      rw [Algebra.TensorProduct.tmul_mul_tmul, ratEndDual_tmul, ratEndDual_tmul,
        ratEndDual_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm q r]
      congr 1
      apply AbelianVariety.End.ext
      simp only [AbelianVariety.End.toHom_mul, AbelianVariety.End.toHom_ofHom,
        hA.dualHom_comp hA hA]
    · intro u v hu hv
      rw [hml A (q ⊗ₜ[ℤ] a) u v, map_add, map_add, hmr Ad _ _ _, hu, hv]
  · intro u v hu hv
    rw [hmr A u v y, map_add, map_add, hml Ad _ _ _, hu, hv]

/-- **The Rosati involution** `x ↦ x^† = lam⁻¹ ∘ x^∨ ∘ lam` on `RatEnd A` induced by a polarization
`lam : A ⟶ Ad` (`IsPolarizationHom hA lam`). -/
def rosatiInvolution {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) {lam : A ⟶ Ad} (hlam : IsPolarizationHom hA lam) :
    RatEnd A →ₗ[ℚ] RatEnd A :=
  (IsIsogeny.ratEndAlgEquiv (IsPolarizationHom.isIsogeny hlam)).symm.toLinearMap.comp
    (ratEndDual hA)

theorem rosatiInvolution_def {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) {lam : A ⟶ Ad} (hlam : IsPolarizationHom hA lam) :
    rosatiInvolution hA hlam =
      (IsIsogeny.ratEndAlgEquiv (IsPolarizationHom.isIsogeny hlam)).symm.toLinearMap.comp
        (ratEndDual hA) :=
  by rfl

@[simp]
theorem rosatiInvolution_one {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) {lam : A ⟶ Ad} (hlam : IsPolarizationHom hA lam) :
    rosatiInvolution hA hlam 1 = 1 := by
  rw [rosatiInvolution_def, LinearMap.comp_apply, ratEndDual_one]
  exact map_one (IsIsogeny.ratEndAlgEquiv (IsPolarizationHom.isIsogeny hlam)).symm

/-- Anti-multiplicativity of the Rosati involution: `(x * y)^† = y^† * x^†` in `RatEnd A`. -/
theorem rosatiInvolution_mul {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) {lam : A ⟶ Ad} (hlam : IsPolarizationHom hA lam)
    (x y : RatEnd A) :
    rosatiInvolution hA hlam (x * y) = rosatiInvolution hA hlam y * rosatiInvolution hA hlam x := by
  rw [rosatiInvolution_def, LinearMap.comp_apply, ratEndDual_mul]
  exact map_mul (IsIsogeny.ratEndAlgEquiv (IsPolarizationHom.isIsogeny hlam)).symm _ _

/-- Explicit rational-homomorphism formula for `rosatiInvolution` on an integral endomorphism
`g : A ⟶ A`: `g^† = (degree lam : ℚ)⁻¹ • toRatHom (lam ≫ g^∨ ≫ lam^∨)`. -/
theorem ratEndLinearEquivRatHom_rosatiInvolution_ofHom {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) {lam : A ⟶ Ad} (hlam : IsPolarizationHom hA lam)
    (g : A ⟶ A) :
    ratEndLinearEquivRatHom A (rosatiInvolution hA hlam (toRatEnd A (End.ofHom g))) =
      (degree lam : ℚ)⁻¹ •
        toRatHom (lam ≫ hA.dualHom hA g ≫ IsIsogeny.dual (IsPolarizationHom.isIsogeny hlam)) := by
  rw [← ratEndAlgEquivEnd_apply_asHom, rosatiInvolution_def, LinearMap.comp_apply, toRatEnd_apply,
    ratEndDual_tmul]
  change (ratEndAlgEquivEnd A
    ((IsIsogeny.ratEndAlgEquiv (IsPolarizationHom.isIsogeny hlam)).symm _)).asHom = _
  rw [IsIsogeny.ratEndAlgEquiv_symm_apply, AlgEquiv.apply_symm_apply,
    Iso.conjAlgEquiv_apply, Iso.conj_apply_asHom]
  simp only [Iso.symm_inv, Iso.symm_hom, IsIsogeny.toIsogenyCategoryIso_hom,
    IsIsogeny.toIsogenyCategoryIso_inv, ratEndAlgEquivEnd_apply_asHom,
    ratEndLinearEquivRatHom_tmul, End.toHom_ofHom, toIsogenyCategory_map, ← toRatHom_def]
  change RatHom.comp (toRatHom lam)
      (RatHom.comp (toRatHom (hA.dualHom hA g))
        ((degree lam : ℚ)⁻¹ • toRatHom (IsIsogeny.dual (IsPolarizationHom.isIsogeny hlam)))) = _
  rw [map_smul, map_smul, RatHom.comp_toRatHom, RatHom.comp_toRatHom]

/-- Whenever `(rosatiInvolution hA hlam, tr)` forms a Rosati-positive pair on `RatEnd A`, the
induced star structure on `RatEnd A` is proper (`x^† * x = 0 → x = 0`). -/
theorem isProperStar_of_isRosatiPositive_rosatiInvolution {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) {lam : A ⟶ Ad} (hlam : IsPolarizationHom hA lam)
    {tr : RatEnd A →ₗ[ℚ] ℚ}
    (hpos : PaperLib.LinearMap.IsRosatiPositive (R := ℚ) (E := RatEnd A)
      (rosatiInvolution hA hlam) tr) :
    @IsProperStar (RatEnd A) _ _ hpos.toStarRing.toStar :=
  @PaperLib.StarAlgebra.IsRosatiPositive.isProperStar ℚ (RatEnd A) _ _ _ hpos.toStarRing _ tr
    hpos.toStarAlgebra

/-- An abelian variety `A` over `K` has **real multiplication by a number field `F`** if `F` is
totally real, `A.dim = [F : ℚ]`, and `F` embeds as a `ℚ`-algebra into `RatEnd A`. -/
def HasRealMultiplicationWith (A : AbelianVariety K) (F : Type v) [Field F] [NumberField F] :
    Prop :=
  NumberField.IsTotallyReal F ∧ IsGL2TypeWith A F

theorem hasRealMultiplicationWith_def (A : AbelianVariety K) (F : Type v) [Field F]
    [NumberField F] :
    HasRealMultiplicationWith A F = (NumberField.IsTotallyReal F ∧ IsGL2TypeWith A F) := by rfl

@[grind =]
theorem hasRealMultiplicationWith_iff (A : AbelianVariety K) (F : Type v) [Field F]
    [NumberField F] :
    HasRealMultiplicationWith A F ↔ NumberField.IsTotallyReal F ∧ IsGL2TypeWith A F := Iff.rfl

/-- An abelian variety `A` over `K` has **real multiplication** if it has real multiplication by
some totally real number field `F`. -/
def HasRealMultiplication (A : AbelianVariety K) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : NumberField F), HasRealMultiplicationWith A F

@[grind =]
theorem hasRealMultiplication_iff (A : AbelianVariety K) :
    HasRealMultiplication A ↔
      ∃ (F : Type u) (_ : Field F) (_ : NumberField F), HasRealMultiplicationWith A F := Iff.rfl

/-- An abelian variety `A` over `K` has **complex multiplication by a number field `E`** (in the
sense of Shimura–Taniyama) if `E` is a CM field, `2 * A.dim = [E : ℚ]`, and `E` embeds as a
`ℚ`-algebra into `RatEnd A`. -/
def HasComplexMultiplicationWith (A : AbelianVariety K) (E : Type v) [Field E] [NumberField E] :
    Prop :=
  NumberField.IsCMField E ∧
    2 * A.dim = (Module.finrank ℚ E : ℕ) ∧ Nonempty (E →ₐ[ℚ] RatEnd A)

theorem hasComplexMultiplicationWith_def (A : AbelianVariety K) (E : Type v) [Field E]
    [NumberField E] :
    HasComplexMultiplicationWith A E =
      (NumberField.IsCMField E ∧
        2 * A.dim = (Module.finrank ℚ E : ℕ) ∧ Nonempty (E →ₐ[ℚ] RatEnd A)) := by rfl

@[grind =]
theorem hasComplexMultiplicationWith_iff (A : AbelianVariety K) (E : Type v) [Field E]
    [NumberField E] :
    HasComplexMultiplicationWith A E ↔
      NumberField.IsCMField E ∧
        2 * A.dim = (Module.finrank ℚ E : ℕ) ∧ Nonempty (E →ₐ[ℚ] RatEnd A) := Iff.rfl

/-- An abelian variety `A` over `K` has **complex multiplication** if it has complex multiplication
by some CM number field `E`. -/
def HasComplexMultiplication (A : AbelianVariety K) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : NumberField E), HasComplexMultiplicationWith A E

@[grind =]
theorem hasComplexMultiplication_iff (A : AbelianVariety K) :
    HasComplexMultiplication A ↔
      ∃ (E : Type u) (_ : Field E) (_ : NumberField E), HasComplexMultiplicationWith A E := Iff.rfl

theorem HasRealMultiplicationWith.dim_ne_zero {A : AbelianVariety K} {F : Type v} [Field F]
    [NumberField F] (h : HasRealMultiplicationWith A F) : A.dim ≠ 0 :=
  IsGL2TypeWith.dim_ne_zero h.2

theorem HasComplexMultiplicationWith.dim_ne_zero {A : AbelianVariety K} {E : Type v} [Field E]
    [NumberField E] (h : HasComplexMultiplicationWith A E) : A.dim ≠ 0 := by
  intro h0
  have hdeg : (0 : WithBot ℕ∞) = (Module.finrank ℚ E : ℕ) := by
    simpa [h0] using h.2.1
  have hfin0 : Module.finrank ℚ E = 0 := by exact_mod_cast hdeg.symm
  exact (Module.finrank_pos (R := ℚ) (M := E)).ne' hfin0

theorem AreIsogenous.hasRealMultiplicationWith {A B : AbelianVariety K} {F : Type v} [Field F]
    [NumberField F] (hAB : AreIsogenous A B) (hA : HasRealMultiplicationWith A F) :
    HasRealMultiplicationWith B F :=
  ⟨hA.1, AreIsogenous.isGL2TypeWith hAB hA.2⟩

theorem AreIsogenous.hasComplexMultiplicationWith {A B : AbelianVariety K} {E : Type v} [Field E]
    [NumberField E] (hAB : AreIsogenous A B) (hA : HasComplexMultiplicationWith A E) :
    HasComplexMultiplicationWith B E := by
  obtain ⟨f, hf⟩ := (areIsogenous_iff A B).mp hAB
  obtain ⟨hcm, hdim, ⟨φ⟩⟩ := hA
  exact ⟨hcm, by rw [← IsIsogeny.dim_eq hf]; exact hdim,
    ⟨(IsIsogeny.ratEndAlgEquiv hf).toAlgHom.comp φ⟩⟩

/-- Every elliptic curve `W.toAbelianVariety` over `K` has real multiplication by `ℚ`, whereas
`trivial K` admits neither real nor complex multiplication. -/
theorem hasRealMultiplicationWith_toAbelianVariety_and_not_trivial (W : WeierstrassCurve K)
    [W.IsElliptic] :
    HasRealMultiplicationWith W.toAbelianVariety ℚ ∧
      ¬ HasRealMultiplication (trivial K) ∧
      ¬ HasComplexMultiplication (trivial K) :=
  ⟨⟨inferInstance, isGL2TypeWith_toAbelianVariety_rat W⟩,
    fun ⟨_, _, _, hF⟩ ↦ hF.dim_ne_zero (dim_trivial K),
    fun ⟨_, _, _, hE⟩ ↦ hE.dim_ne_zero (dim_trivial K)⟩

end RosatiAndMultiplication

/-! ### 3. Involution Idempotents, Prym Varieties, and Prym–Tyurin Varieties -/

section PrymAndPrymTyurin

variable {K : Type u} [Field K]

/-- An endomorphism `σ : J ⟶ J` of an abelian variety `J` is an **involution** if `σ ≫ σ = 𝟙 J`. -/
def IsInvolutionHom {J : AbelianVariety K} (σ : J ⟶ J) : Prop :=
  σ ≫ σ = 𝟙 J

theorem isInvolutionHom_def {J : AbelianVariety K} (σ : J ⟶ J) :
    IsInvolutionHom σ = (σ ≫ σ = 𝟙 J) := by rfl

@[simp, grind =]
theorem isInvolutionHom_iff {J : AbelianVariety K} (σ : J ⟶ J) :
    IsInvolutionHom σ ↔ σ ≫ σ = 𝟙 J := Iff.rfl

theorem IsInvolutionHom.isIso {J : AbelianVariety K} {σ : J ⟶ J} (hσ : IsInvolutionHom σ) :
    IsIso σ :=
  ⟨⟨σ, hσ, hσ⟩⟩

/-- The symmetric projection endomorphism `1 + σ` (written `𝟙 J * σ` in multiplicative hom-group
notation) associated to `σ : J ⟶ J`. -/
def involutionPlusHom {J : AbelianVariety K} (σ : J ⟶ J) : J ⟶ J :=
  𝟙 J * σ

/-- The anti-symmetric Prym endomorphism `1 - σ` (written `𝟙 J / σ` in multiplicative hom-group
notation) associated to `σ : J ⟶ J`. -/
def involutionMinusHom {J : AbelianVariety K} (σ : J ⟶ J) : J ⟶ J :=
  𝟙 J / σ

theorem involutionPlusHom_def {J : AbelianVariety K} (σ : J ⟶ J) :
    involutionPlusHom σ = 𝟙 J * σ := by rfl

theorem involutionMinusHom_def {J : AbelianVariety K} (σ : J ⟶ J) :
    involutionMinusHom σ = 𝟙 J / σ := by rfl

theorem involutionPlusHom_mul_involutionMinusHom {J : AbelianVariety K} (σ : J ⟶ J) :
    involutionPlusHom σ * involutionMinusHom σ = mulBy J 2 := by
  rw [involutionPlusHom_def, involutionMinusHom_def, div_eq_mul_inv, mul_assoc,
    mul_comm (𝟙 J) σ⁻¹, mul_inv_cancel_left, mulBy_eq_zpow]
  change 𝟙 J * 𝟙 J = (𝟙 J) ^ (2 : ℤ)
  rw [zpow_two]

theorem IsInvolutionHom.involutionPlusHom_comp_involutionMinusHom {J : AbelianVariety K}
    {σ : J ⟶ J} (hσ : IsInvolutionHom σ) :
    involutionPlusHom σ ≫ involutionMinusHom σ = 1 := by
  have hσ' : σ ≫ σ = 𝟙 J := (isInvolutionHom_iff σ).mp hσ
  rw [involutionPlusHom_def, involutionMinusHom_def, div_eq_mul_inv, Hom.mul_comp]
  simp only [Hom.comp_mul, Hom.comp_inv, Category.id_comp, Category.comp_id, hσ']; group

theorem IsInvolutionHom.involutionMinusHom_comp_involutionPlusHom {J : AbelianVariety K}
    {σ : J ⟶ J} (hσ : IsInvolutionHom σ) :
    involutionMinusHom σ ≫ involutionPlusHom σ = 1 := by
  have hσ' : σ ≫ σ = 𝟙 J := (isInvolutionHom_iff σ).mp hσ
  rw [involutionPlusHom_def, involutionMinusHom_def, div_eq_mul_inv, Hom.mul_comp]
  simp only [Hom.comp_mul, Hom.inv_comp, Category.id_comp, Category.comp_id, hσ']; group

theorem IsInvolutionHom.involutionPlusHom_comp_self {J : AbelianVariety K} {σ : J ⟶ J}
    (hσ : IsInvolutionHom σ) :
    involutionPlusHom σ ≫ involutionPlusHom σ = involutionPlusHom σ ≫ mulBy J 2 := by
  have hσ' : σ ≫ σ = 𝟙 J := (isInvolutionHom_iff σ).mp hσ
  have lhs : involutionPlusHom σ ≫ involutionPlusHom σ = (𝟙 J * σ) * (σ * 𝟙 J) := by
    rw [involutionPlusHom_def, Hom.mul_comp]
    simp only [Hom.comp_mul, Category.id_comp, Category.comp_id, hσ']
  have rhs : involutionPlusHom σ ≫ mulBy J 2 = (𝟙 J * σ) * (𝟙 J * σ) := by
    rw [involutionPlusHom_def, mulBy_eq_zpow, zpow_two, Hom.comp_mul, Category.comp_id]
  rw [lhs, rhs, mul_comm σ (𝟙 J)]

theorem IsInvolutionHom.involutionMinusHom_comp_self {J : AbelianVariety K} {σ : J ⟶ J}
    (hσ : IsInvolutionHom σ) :
    involutionMinusHom σ ≫ involutionMinusHom σ = involutionMinusHom σ ≫ mulBy J 2 := by
  have hσ' : σ ≫ σ = 𝟙 J := (isInvolutionHom_iff σ).mp hσ
  have lhs : involutionMinusHom σ ≫ involutionMinusHom σ = (𝟙 J * σ⁻¹) * (𝟙 J * σ⁻¹) := by
    rw [involutionMinusHom_def, div_eq_mul_inv, Hom.mul_comp, Hom.comp_mul, Hom.comp_mul]
    simp only [Hom.inv_comp, Hom.comp_inv, Category.id_comp, Category.comp_id, hσ', inv_inv]
    rw [mul_comm σ⁻¹ (𝟙 J)]
  have rhs : involutionMinusHom σ ≫ mulBy J 2 = (𝟙 J * σ⁻¹) * (𝟙 J * σ⁻¹) := by
    rw [involutionMinusHom_def, div_eq_mul_inv, mulBy_eq_zpow, zpow_two, Hom.comp_mul,
      Category.comp_id]
  rw [lhs, rhs]

/-- The symmetric rational idempotent `e_+ = (1/2) (1 + σ) ∈ RatEnd J`. -/
def involutionPlusRatEnd {J : AbelianVariety K} (σ : J ⟶ J) : RatEnd J :=
  (2 : ℚ)⁻¹ • toRatEnd J (End.ofHom (involutionPlusHom σ))

/-- The anti-symmetric Prym rational idempotent `e_- = (1/2) (1 - σ) ∈ RatEnd J`. -/
def involutionMinusRatEnd {J : AbelianVariety K} (σ : J ⟶ J) : RatEnd J :=
  (2 : ℚ)⁻¹ • toRatEnd J (End.ofHom (involutionMinusHom σ))

theorem involutionPlusRatEnd_def {J : AbelianVariety K} (σ : J ⟶ J) :
    involutionPlusRatEnd σ = (2 : ℚ)⁻¹ • toRatEnd J (End.ofHom (involutionPlusHom σ)) := by rfl

theorem involutionMinusRatEnd_def {J : AbelianVariety K} (σ : J ⟶ J) :
    involutionMinusRatEnd σ = (2 : ℚ)⁻¹ • toRatEnd J (End.ofHom (involutionMinusHom σ)) := by rfl

/-- **Orthogonal idempotent decomposition in `RatEnd J`**: for any involution `σ : J ⟶ J`,
`e_+ = involutionPlusRatEnd σ` and `e_- = involutionMinusRatEnd σ` are orthogonal idempotents
summing to `1` in `RatEnd J`. -/
theorem IsInvolutionHom.orthogonal_idempotents_ratEnd {J : AbelianVariety K} {σ : J ⟶ J}
    (hσ : IsInvolutionHom σ) :
    IsIdempotentElem (involutionPlusRatEnd σ) ∧
      IsIdempotentElem (involutionMinusRatEnd σ) ∧
      involutionPlusRatEnd σ * involutionMinusRatEnd σ = 0 ∧
      involutionMinusRatEnd σ * involutionPlusRatEnd σ = 0 ∧
      involutionPlusRatEnd σ + involutionMinusRatEnd σ = 1 := by
  have hmulBy2 : ∀ f : J ⟶ J,
      AbelianVariety.End.ofHom (f ≫ mulBy J 2) = (2 : ℕ) • AbelianVariety.End.ofHom f := fun f ↦
    AbelianVariety.End.ext <| by
      rw [AbelianVariety.End.toHom_nsmul, AbelianVariety.End.toHom_ofHom,
        AbelianVariety.End.toHom_ofHom, mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id, zpow_two,
        pow_two]
  have hhalf : ((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) * 2 = (2 : ℚ)⁻¹ := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change involutionPlusRatEnd σ * involutionPlusRatEnd σ = involutionPlusRatEnd σ
    rw [involutionPlusRatEnd_def, smul_mul_smul_comm, ← map_mul]
    have hsq : AbelianVariety.End.ofHom (involutionPlusHom σ) *
        AbelianVariety.End.ofHom (involutionPlusHom σ) =
        (2 : ℕ) • AbelianVariety.End.ofHom (involutionPlusHom σ) := by
      rw [← hmulBy2, ← hσ.involutionPlusHom_comp_self]
      apply AbelianVariety.End.ext; simp [AbelianVariety.End.toHom_mul]
    rw [hsq, map_nsmul, two_nsmul, ← two_smul ℚ, smul_smul, hhalf]
  · change involutionMinusRatEnd σ * involutionMinusRatEnd σ = involutionMinusRatEnd σ
    rw [involutionMinusRatEnd_def, smul_mul_smul_comm, ← map_mul]
    have hsq : AbelianVariety.End.ofHom (involutionMinusHom σ) *
        AbelianVariety.End.ofHom (involutionMinusHom σ) =
        (2 : ℕ) • AbelianVariety.End.ofHom (involutionMinusHom σ) := by
      rw [← hmulBy2, ← hσ.involutionMinusHom_comp_self]
      apply AbelianVariety.End.ext; simp [AbelianVariety.End.toHom_mul]
    rw [hsq, map_nsmul, two_nsmul, ← two_smul ℚ, smul_smul, hhalf]
  · rw [involutionPlusRatEnd_def, involutionMinusRatEnd_def, smul_mul_smul_comm, ← map_mul,
      show AbelianVariety.End.ofHom (involutionPlusHom σ) *
          AbelianVariety.End.ofHom (involutionMinusHom σ) = 0 from
        AbelianVariety.End.ext <| by
          simp [AbelianVariety.End.toHom_mul, hσ.involutionMinusHom_comp_involutionPlusHom],
      map_zero, smul_zero]
  · rw [involutionPlusRatEnd_def, involutionMinusRatEnd_def, smul_mul_smul_comm, ← map_mul,
      show AbelianVariety.End.ofHom (involutionMinusHom σ) *
          AbelianVariety.End.ofHom (involutionPlusHom σ) = 0 from
        AbelianVariety.End.ext <| by
          simp [AbelianVariety.End.toHom_mul, hσ.involutionPlusHom_comp_involutionMinusHom],
      map_zero, smul_zero]
  · rw [involutionPlusRatEnd_def, involutionMinusRatEnd_def, ← smul_add, ← map_add,
      show AbelianVariety.End.ofHom (involutionPlusHom σ) +
          AbelianVariety.End.ofHom (involutionMinusHom σ) =
        (2 : ℕ) • (1 : AbelianVariety.End J) from AbelianVariety.End.ext <| by
          rw [AbelianVariety.End.toHom_add, AbelianVariety.End.toHom_ofHom,
            AbelianVariety.End.toHom_ofHom, involutionPlusHom_mul_involutionMinusHom,
            AbelianVariety.End.toHom_nsmul, AbelianVariety.End.toHom_one, mulBy_eq_zpow, zpow_two,
            pow_two],
      map_nsmul, map_one, two_nsmul, ← two_smul ℚ, smul_smul, show (2 : ℚ)⁻¹ * 2 = 1 by norm_num,
      one_smul]

/-- A closed abelian subvariety `emb : P ⟶ J` is a **Prym variety** associated to an involution
`σ : J ⟶ J` (Mumford 1974) if `σ` acts as `[-1]_P` on `P` (`emb ≫ σ = mulBy P (-1) ≫ emb`) and `P`
admits a `σ`-invariant closed complementary abelian subvariety `j : B ⟶ J` such that addition
`B × P ⟶ J` is an isogeny. -/
def IsPrymVariety {J P : AbelianVariety K} (σ : J ⟶ J) (emb : P ⟶ J) : Prop :=
  IsInvolutionHom σ ∧
    IsClosedImmersion (Hom.toSchemeHom emb) ∧
    emb ≫ σ = mulBy P (-1) ≫ emb ∧
    ∃ (B : AbelianVariety K) (j : B ⟶ J),
      IsClosedImmersion (Hom.toSchemeHom j) ∧
      j ≫ σ = j ∧
      IsIsogeny ((AbelianVariety.prod.fst B P ≫ j) * (AbelianVariety.prod.snd B P ≫ emb))

theorem isPrymVariety_def {J P : AbelianVariety K} (σ : J ⟶ J) (emb : P ⟶ J) :
    IsPrymVariety σ emb =
      (IsInvolutionHom σ ∧
        IsClosedImmersion (Hom.toSchemeHom emb) ∧
        emb ≫ σ = mulBy P (-1) ≫ emb ∧
        ∃ (B : AbelianVariety K) (j : B ⟶ J),
          IsClosedImmersion (Hom.toSchemeHom j) ∧
          j ≫ σ = j ∧
          IsIsogeny ((AbelianVariety.prod.fst B P ≫ j) *
            (AbelianVariety.prod.snd B P ≫ emb))) := by rfl

@[grind =]
theorem isPrymVariety_iff {J P : AbelianVariety K} (σ : J ⟶ J) (emb : P ⟶ J) :
    IsPrymVariety σ emb ↔
      IsInvolutionHom σ ∧
        IsClosedImmersion (Hom.toSchemeHom emb) ∧
        emb ≫ σ = mulBy P (-1) ≫ emb ∧
        ∃ (B : AbelianVariety K) (j : B ⟶ J),
          IsClosedImmersion (Hom.toSchemeHom j) ∧
          j ≫ σ = j ∧
          IsIsogeny ((AbelianVariety.prod.fst B P ≫ j) *
            (AbelianVariety.prod.snd B P ≫ emb)) := Iff.rfl

/-- Every Prym subvariety `emb : P ⟶ J` lies in the kernel of `1 + σ`
(`emb ≫ involutionPlusHom σ = 1`) and satisfies `emb ≫ involutionMinusHom σ = mulBy P 2 ≫ emb`. -/
theorem IsPrymVariety.comp_involutionPlus_and_minus {J P : AbelianVariety K} {σ : J ⟶ J}
    {emb : P ⟶ J} (hP : IsPrymVariety σ emb) :
    emb ≫ involutionPlusHom σ = 1 ∧ emb ≫ involutionMinusHom σ = mulBy P 2 ≫ emb := by
  have hneg : mulBy P (-1) ≫ emb = emb⁻¹ := by
    rw [mulBy_eq_zpow, zpow_neg_one, Hom.inv_comp, Category.id_comp]
  constructor
  · rw [involutionPlusHom_def, Hom.comp_mul, Category.comp_id, hP.2.2.1, hneg, mul_inv_cancel]
  · rw [involutionMinusHom_def, div_eq_mul_inv, Hom.comp_mul, Hom.comp_inv, Category.comp_id,
      hP.2.2.1, hneg, inv_inv, mulBy_eq_zpow, zpow_two, Hom.mul_comp, Category.id_comp]

/-- **All-characteristic split/Wirtinger Prym decomposition**: for every abelian variety `A` over
an arbitrary field `K`, the anti-diagonal embedding `emb = prod.lift (𝟙 A) (mulBy A (-1))` into
`A × A` is a Prym variety for the factor-swap involution `(prodCommIso A A).hom`, with invariant
diagonal complement `Δ = prod.lift (𝟙 A) (𝟙 A)` and addition isogeny of degree `2^{2g}`. -/
theorem isPrymVariety_prodCommIso (A : AbelianVariety K) :
    IsPrymVariety (prodCommIso A A).hom (AbelianVariety.prod.lift (𝟙 A) (mulBy A (-1))) ∧
      IsIsogeny ((AbelianVariety.prod.fst A A ≫ AbelianVariety.prod.lift (𝟙 A) (𝟙 A)) *
        (AbelianVariety.prod.snd A A ≫ AbelianVariety.prod.lift (𝟙 A) (mulBy A (-1)))) ∧
      degree ((AbelianVariety.prod.fst A A ≫ AbelianVariety.prod.lift (𝟙 A) (𝟙 A)) *
        (AbelianVariety.prod.snd A A ≫ AbelianVariety.prod.lift (𝟙 A) (mulBy A (-1)))) =
        2 ^ (2 * Module.finrank K A.TangentSpace) := by
  let p₁ := AbelianVariety.prod.fst A A
  let p₂ := AbelianVariety.prod.snd A A
  let σ : A.prod A ⟶ A.prod A := (prodCommIso A A).hom
  let emb : A ⟶ A.prod A := AbelianVariety.prod.lift (𝟙 A) (mulBy A (-1))
  let Δ : A ⟶ A.prod A := AbelianVariety.prod.lift (𝟙 A) (𝟙 A)
  let φ : A.prod A ⟶ A.prod A := (p₁ ≫ Δ) * (p₂ ≫ emb)
  have hσ : IsInvolutionHom σ := by
    rw [isInvolutionHom_iff]; apply AbelianVariety.prod.hom_ext <;> simp [σ]
  have hfst_sep : IsSeparated (Hom.toSchemeHom p₁) :=
    IsSeparated.of_comp (Hom.toSchemeHom p₁) A.toOver.hom
  have hci : ∀ f : A ⟶ A.prod A, f ≫ p₁ = 𝟙 A → IsClosedImmersion (Hom.toSchemeHom f) :=
    fun f hf ↦ by
      have : IsClosedImmersion (Hom.toSchemeHom f ≫ Hom.toSchemeHom p₁) := by
        rw [← Hom.toSchemeHom_comp, hf, Hom.toSchemeHom_id]; infer_instance
      exact IsClosedImmersion.of_comp (Hom.toSchemeHom f) (Hom.toSchemeHom p₁)
  have hemb_ci := hci emb (AbelianVariety.prod.lift_fst _ _)
  have hΔ_ci := hci Δ (AbelianVariety.prod.lift_fst _ _)
  have hemb_anti : emb ≫ σ = mulBy A (-1) ≫ emb := by
    apply AbelianVariety.prod.hom_ext
    · simp [emb, σ]
    · simp only [emb, σ, prodCommIso_hom, Category.assoc, AbelianVariety.prod.lift_snd,
        AbelianVariety.prod.lift_fst]
      rw [mulBy_eq_zpow, zpow_neg_one, Hom.inv_comp, Hom.comp_inv, inv_inv, Category.id_comp]
  have hΔ_fix : Δ ≫ σ = Δ := by apply AbelianVariety.prod.hom_ext <;> simp [Δ, σ]
  have hφ_sq : φ ≫ φ = mulBy (A.prod A) 2 := by
    have hφ_eq : φ = AbelianVariety.prod.lift (p₁ * p₂) (p₁ * p₂⁻¹) := by
      apply AbelianVariety.prod.hom_ext
      · simp [φ, Δ, emb, Hom.mul_comp]
      · simp only [φ, Δ, emb, Hom.mul_comp, Category.assoc, AbelianVariety.prod.lift_snd,
          Category.comp_id]
        congr 1; rw [mulBy_eq_zpow, zpow_neg_one, Hom.comp_inv, Category.comp_id]
    rw [hφ_eq, mulBy_eq_zpow, zpow_two]
    apply AbelianVariety.prod.hom_ext
    · dsimp only [p₁, p₂]
      rw [Category.assoc, AbelianVariety.prod.lift_fst, Hom.comp_mul,
        AbelianVariety.prod.lift_fst, AbelianVariety.prod.lift_snd, Hom.mul_comp,
        Category.id_comp, mul_comm (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A)⁻¹,
        mul_assoc, ← mul_assoc (AbelianVariety.prod.snd A A), mul_inv_cancel, one_mul]
    · dsimp only [p₁, p₂]
      rw [Category.assoc, AbelianVariety.prod.lift_snd, Hom.comp_mul, Hom.comp_inv,
        AbelianVariety.prod.lift_fst, AbelianVariety.prod.lift_snd, Hom.mul_comp,
        Category.id_comp, mul_inv_rev, inv_inv,
        mul_comm (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A),
        mul_comm (AbelianVariety.prod.snd A A) (AbelianVariety.prod.fst A A)⁻¹, mul_assoc,
        ← mul_assoc (AbelianVariety.prod.fst A A), mul_inv_cancel, one_mul]
  have h2A := isIsogeny_and_degree_mulBy A (by decide : (2 : ℤ) ≠ 0)
  have h2prod := isIsogeny_and_degree_mulBy_prod h2A.1 h2A.1
  have hφ_isog : IsIsogeny φ := by
    rw [(mulBy_degree_consequences K).2.2.2.2.2 φ]
    have hsq_iso : IsIso ((toIsogenyCategory K).map (φ ≫ φ)) := by
      rw [hφ_sq]; exact isIso_map_toIsogenyCategory_of_isIsogeny h2prod.1
    rw [Functor.map_comp] at hsq_iso
    let ψ := (toIsogenyCategory K).map φ
    let u := @asIso _ _ _ _ (ψ ≫ ψ) hsq_iso
    have hleft : (ψ ≫ u.inv) ≫ ψ = 𝟙 _ := by
      rw [← cancel_epi u.hom]
      calc u.hom ≫ ((ψ ≫ u.inv) ≫ ψ)
        _ = (ψ ≫ ψ) ≫ ((ψ ≫ u.inv) ≫ ψ) := rfl
        _ = ψ ≫ ((ψ ≫ ψ) ≫ u.inv) ≫ ψ := by simp only [Category.assoc]
        _ = u.hom ≫ 𝟙 _ := by
          rw [show ψ ≫ ψ = u.hom from rfl, u.hom_inv_id, Category.id_comp, Category.comp_id]; rfl
    exact ⟨⟨ψ ≫ u.inv, (Category.assoc ψ ψ u.inv).symm.trans u.hom_inv_id, hleft⟩⟩
  have hdeg : degree φ = 2 ^ (2 * Module.finrank K A.TangentSpace) := by
    let m := 2 ^ (2 * Module.finrank K A.TangentSpace)
    have hsq_deg : degree φ * degree φ = m * m := by
      rw [← IsIsogeny.degree_comp hφ_isog hφ_isog, hφ_sq, h2prod.2, h2A.2]; rfl
    rcases lt_trichotomy (degree φ) m with hlt | heq | hgt
    · exact absurd hsq_deg (Nat.mul_lt_mul'' hlt hlt).ne
    · exact heq
    · exact absurd hsq_deg.symm (Nat.mul_lt_mul'' hgt hgt).ne
  exact ⟨⟨hσ, hemb_ci, hemb_anti, ⟨A, Δ, hΔ_ci, hΔ_fix, hφ_isog⟩⟩, hφ_isog, hdeg⟩

/-- A closed abelian subvariety `emb : P ⟶ J` of a principally polarized abelian variety
`(J, hJ, thetaJ)` equipped with a principal polarization `(P, hP, lamP)` is a **Prym–Tyurin
variety of exponent `q`** (Kanev 1987; Birkenhake–Lange Ch. 12) if `1 ≤ q` and the induced
pullback polarization satisfies `emb ≫ thetaJ ≫ dualHom emb = [q]_P ≫ lamP`. -/
def IsPrymTyurinVariety {P Pd J Jd : AbelianVariety K}
    {eP : (picZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Pd.toOver}
    {eJ : (picZeroFunctor J ⋙ forget CommGrpCat).RepresentableBy Jd.toOver}
    (hP : IsDualAbelianVariety P Pd eP) (hJ : IsDualAbelianVariety J Jd eJ)
    (lamP : P ⟶ Pd) (thetaJ : J ⟶ Jd) (emb : P ⟶ J) (q : ℕ) : Prop :=
  1 ≤ q ∧
    IsClosedImmersion (Hom.toSchemeHom emb) ∧
    IsPrincipalPolarizationHom hP lamP ∧
    IsPrincipalPolarizationHom hJ thetaJ ∧
    emb ≫ thetaJ ≫ hP.dualHom hJ emb = mulBy P q ≫ lamP

theorem isPrymTyurinVariety_def {P Pd J Jd : AbelianVariety K}
    {eP : (picZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Pd.toOver}
    {eJ : (picZeroFunctor J ⋙ forget CommGrpCat).RepresentableBy Jd.toOver}
    (hP : IsDualAbelianVariety P Pd eP) (hJ : IsDualAbelianVariety J Jd eJ)
    (lamP : P ⟶ Pd) (thetaJ : J ⟶ Jd) (emb : P ⟶ J) (q : ℕ) :
    IsPrymTyurinVariety hP hJ lamP thetaJ emb q =
      (1 ≤ q ∧ IsClosedImmersion (Hom.toSchemeHom emb) ∧
        IsPrincipalPolarizationHom hP lamP ∧ IsPrincipalPolarizationHom hJ thetaJ ∧
        emb ≫ thetaJ ≫ hP.dualHom hJ emb = mulBy P q ≫ lamP) := by rfl

@[grind =]
theorem isPrymTyurinVariety_iff {P Pd J Jd : AbelianVariety K}
    {eP : (picZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Pd.toOver}
    {eJ : (picZeroFunctor J ⋙ forget CommGrpCat).RepresentableBy Jd.toOver}
    (hP : IsDualAbelianVariety P Pd eP) (hJ : IsDualAbelianVariety J Jd eJ)
    (lamP : P ⟶ Pd) (thetaJ : J ⟶ Jd) (emb : P ⟶ J) (q : ℕ) :
    IsPrymTyurinVariety hP hJ lamP thetaJ emb q ↔
      1 ≤ q ∧ IsClosedImmersion (Hom.toSchemeHom emb) ∧
        IsPrincipalPolarizationHom hP lamP ∧ IsPrincipalPolarizationHom hJ thetaJ ∧
        emb ≫ thetaJ ≫ hP.dualHom hJ emb = mulBy P q ≫ lamP := Iff.rfl

/-- Every principally polarized abelian variety `(A, hA, lam)` is a Prym–Tyurin variety of
exponent `1` inside itself via `𝟙 A`. -/
theorem isPrymTyurinVariety_id {A Ad : AbelianVariety K}
    {eA : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad eA) {lam : A ⟶ Ad} (hlam : IsPrincipalPolarizationHom hA lam) :
    IsPrymTyurinVariety hA hA lam lam (𝟙 A) 1 := by
  refine ⟨le_rfl, ?_, hlam, hlam, ?_⟩
  · rw [Hom.toSchemeHom_id]; infer_instance
  · rw [Category.id_comp, hA.dualHom_id, Category.comp_id, Nat.cast_one, mulBy_one,
      Category.id_comp]

/-- **Induced polarization degree of a Prym–Tyurin variety**: for a Prym–Tyurin variety
`emb : P ⟶ J` of exponent `q`, the induced pullback map `emb ≫ thetaJ ≫ hP.dualHom hJ emb` is an
isogeny of degree `q ^ (2 * Module.finrank K P.TangentSpace)`. -/
theorem IsPrymTyurinVariety.isIsogeny_and_degree_induced {P Pd J Jd : AbelianVariety K}
    {eP : (picZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Pd.toOver}
    {eJ : (picZeroFunctor J ⋙ forget CommGrpCat).RepresentableBy Jd.toOver}
    {hP : IsDualAbelianVariety P Pd eP} {hJ : IsDualAbelianVariety J Jd eJ}
    {lamP : P ⟶ Pd} {thetaJ : J ⟶ Jd} {emb : P ⟶ J} {q : ℕ}
    (h : IsPrymTyurinVariety hP hJ lamP thetaJ emb q) :
    IsIsogeny (emb ≫ thetaJ ≫ hP.dualHom hJ emb) ∧
      degree (emb ≫ thetaJ ≫ hP.dualHom hJ emb) =
        q ^ (2 * Module.finrank K P.TangentSpace) := by
  have hq : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := h.1; omega)).ne'
  obtain ⟨hisog_q, hdeg_q⟩ := isIsogeny_and_degree_mulBy P hq
  rw [h.2.2.2.2]
  have hlam_isog : IsIsogeny lamP :=
    IsPolarizationHom.isIsogeny (IsPrincipalPolarizationHom.isPolarizationHom h.2.2.1)
  refine ⟨IsIsogeny.comp hisog_q hlam_isog, ?_⟩
  rw [IsIsogeny.degree_comp hisog_q hlam_isog, hdeg_q,
    IsPrincipalPolarizationHom.degree_eq_one h.2.2.1, mul_one, Int.natAbs_natCast]

/-- **Multiplicativity of Prym–Tyurin exponents under composition**: if `P ↪ J₁` is Prym–Tyurin of
exponent `q₁` and `J₁ ↪ J₂` is Prym–Tyurin of exponent `q₂`, then `P ↪ J₂` is Prym–Tyurin of
exponent `q₁ * q₂`. -/
theorem IsPrymTyurinVariety.comp {P Pd J₁ J₁d J₂ J₂d : AbelianVariety K}
    {eP : (picZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Pd.toOver}
    {eJ₁ : (picZeroFunctor J₁ ⋙ forget CommGrpCat).RepresentableBy J₁d.toOver}
    {eJ₂ : (picZeroFunctor J₂ ⋙ forget CommGrpCat).RepresentableBy J₂d.toOver}
    {hP : IsDualAbelianVariety P Pd eP} {hJ₁ : IsDualAbelianVariety J₁ J₁d eJ₁}
    {hJ₂ : IsDualAbelianVariety J₂ J₂d eJ₂}
    {lamP : P ⟶ Pd} {theta₁ : J₁ ⟶ J₁d} {theta₂ : J₂ ⟶ J₂d}
    {emb₁ : P ⟶ J₁} {emb₂ : J₁ ⟶ J₂} {q₁ q₂ : ℕ}
    (h₁ : IsPrymTyurinVariety hP hJ₁ lamP theta₁ emb₁ q₁)
    (h₂ : IsPrymTyurinVariety hJ₁ hJ₂ theta₁ theta₂ emb₂ q₂) :
    IsPrymTyurinVariety hP hJ₂ lamP theta₂ (emb₁ ≫ emb₂) (q₁ * q₂) := by
  refine ⟨Nat.mul_pos h₁.1 h₂.1, ?_, h₁.2.2.1, h₂.2.2.2.1, ?_⟩
  · rw [Hom.toSchemeHom_comp]
    have := h₁.2.1; have := h₂.2.1; infer_instance
  · have hnat : emb₁ ≫ mulBy J₁ q₂ = mulBy P q₂ ≫ emb₁ := by
      rw [mulBy_eq_zpow, mulBy_eq_zpow, Hom.comp_zpow, Hom.zpow_comp, Category.comp_id,
        Category.id_comp]
    calc (emb₁ ≫ emb₂) ≫ theta₂ ≫ hP.dualHom hJ₂ (emb₁ ≫ emb₂)
      _ = emb₁ ≫ (emb₂ ≫ theta₂ ≫ hJ₁.dualHom hJ₂ emb₂) ≫ hP.dualHom hJ₁ emb₁ := by
          rw [hP.dualHom_comp hJ₁ hJ₂]; simp only [Category.assoc]
      _ = (emb₁ ≫ mulBy J₁ q₂) ≫ theta₁ ≫ hP.dualHom hJ₁ emb₁ := by
          rw [h₂.2.2.2.2]; simp only [Category.assoc]
      _ = mulBy P q₂ ≫ (emb₁ ≫ theta₁ ≫ hP.dualHom hJ₁ emb₁) := by
          rw [hnat]; simp only [Category.assoc]
      _ = mulBy P q₂ ≫ mulBy P q₁ ≫ lamP := by rw [h₁.2.2.2.2]
      _ = mulBy P ↑(q₁ * q₂) ≫ lamP := by rw [← Category.assoc, ← mulBy_mul, Nat.cast_mul]

end PrymAndPrymTyurin

/-! ### 4. Dual Existence, Tate's Finite-Field Theorem & Honda–Tate Classification -/

/-- **Existence of the dual abelian variety** (Grothendieck 1962, FGA V, Séminaire Bourbaki
Exp. 232 & 236, Thm. 3.3; Murre 1964, *Publ. Math. IHÉS* 23, 5–43,
`doi:10.1007/bf02684309`; Mumford 1970, *Abelian Varieties*, §§8, 13): every abelian variety `A`
over an arbitrary field `K` admits a dual abelian variety `(Ad, e)` representing
`picZeroFunctor A` of the same dimension `Ad.dim = A.dim`.

Justification: published peer-reviewed theorem (FGA V, *Publ. Math. IHÉS* 23, Mumford
*Abelian Varieties*) requiring > 5,000 LOC of absent machinery (fpqc descent for Picard functors,
quotients of abelian varieties by finite group schemes, and representability of `Pic^0_{A/K}`). -/
public megatheorem exists_isDualAbelianVariety {K : Type u} [Field K] (A : AbelianVariety K) :
    ∃ (Ad : AbelianVariety K)
      (e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver),
      IsDualAbelianVariety A Ad e ∧ Ad.dim = A.dim

/-- **Tate's finite-field isogeny theorem** (Tate 1966, *Invent. Math.* 2, 134–144, Theorem 1,
`doi:10.1007/bf01404549`): for abelian varieties `A, B` over a finite field `k` and every prime
`ℓ` invertible in `k` (`(ℓ : k) ≠ 0`), `ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B) → Hom_{Gal(k̄/k)}(T_ℓ A, T_ℓ B)`
is bijective. Deduced from `tate_finitelyGeneratedField`. -/
@[megatheorem_corollary]
theorem tate_finiteField_hom_bijective (k : Type u) [Field k] [Finite k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (A B : AbelianVariety k) :
    Function.Bijective (tateHomMap ℓ A B (AlgebraicClosure k)) :=
  (tate_finitelyGeneratedField k ⟨(Set.finite_univ (α := k)).toFinset,
    eq_top_iff.mpr fun _ _ ↦ Subfield.subset_closure (by simp)⟩ ℓ hℓ).2 A B

/-- **The Honda–Tate classification theorem** (Tate 1966, *Invent. Math.* 2, Theorem 2,
`doi:10.1007/bf01404549`; Honda 1968, *J. Math. Soc. Japan* 20, 83–95, Theorem 1,
`doi:10.2969/jmsj/02010083`; Tate 1971, *Séminaire Bourbaki* Exp. 352, Théorème 1,
`doi:10.1007/bfb0058807`): over a finite field `k` of cardinality `q = Nat.card k`:
1. every simple abelian variety `A` over `k` has a Weil `q`-number `π` with
   `frobeniusMinpoly A = minpoly ℚ π`;
2. simple abelian varieties `A, B` over `k` are `k`-isogenous if and only if
   `frobeniusMinpoly A = frobeniusMinpoly B`;
3. every Weil `q`-number `π` is realized by a simple abelian variety `A` over `k` with
   `frobeniusMinpoly A = minpoly ℚ π`.

Justification: published peer-reviewed theorem (*Invent. Math.* 2, *J. Math. Soc. Japan* 20)
requiring > 5,000 LOC of absent machinery (CM lifting to characteristic zero, Néron
good-reduction specialization, and local-global Hasse–Brauer–Noether invariants of endomorphism
algebras). -/
public megatheorem honda_tate_simple_classification (k : Type u) [Field k] [Finite k] :
    (∀ {A : AbelianVariety k}, IsSimple A →
      ∃ π : AlgebraicClosure ℚ, IsWeilNumber (Nat.card k) π ∧
        frobeniusMinpoly A = minpoly ℚ π) ∧
    (∀ {A B : AbelianVariety k}, IsSimple A → IsSimple B →
      (AreIsogenous A B ↔ frobeniusMinpoly A = frobeniusMinpoly B)) ∧
    (∀ {π : AlgebraicClosure ℚ}, IsWeilNumber (Nat.card k) π →
      ∃ A : AbelianVariety k, IsSimple A ∧ frobeniusMinpoly A = minpoly ℚ π)

section MegatheoremCorollaries

/-- Chosen dual abelian variety `A^\vee` of an abelian variety `A` over `K`. -/
@[megatheorem_corollary]
def dual {K : Type u} [Field K] (A : AbelianVariety K) : AbelianVariety K :=
  (exists_isDualAbelianVariety A).choose

/-- Universal representation `e_A` of `picZeroFunctor A` by `(dual A).toOver`. -/
@[megatheorem_corollary]
def dualRepresentableBy {K : Type u} [Field K] (A : AbelianVariety K) :
    (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy (dual A).toOver :=
  (exists_isDualAbelianVariety A).choose_spec.choose

/-- `dual A` satisfies `IsDualAbelianVariety A (dual A) (dualRepresentableBy A)`. -/
@[megatheorem_corollary]
theorem isDualAbelianVariety_dual {K : Type u} [Field K] (A : AbelianVariety K) :
    IsDualAbelianVariety A (dual A) (dualRepresentableBy A) :=
  (exists_isDualAbelianVariety A).choose_spec.choose_spec.1

/-- Dimension equality `(dual A).dim = A.dim`. -/
@[megatheorem_corollary]
theorem dim_dual {K : Type u} [Field K] (A : AbelianVariety K) : (dual A).dim = A.dim :=
  (exists_isDualAbelianVariety A).choose_spec.choose_spec.2

/-- Every dual abelian variety `(Ad, e)` of `A` has dimension equal to `A.dim`. -/
@[megatheorem_corollary]
theorem IsDualAbelianVariety.dim_eq {K : Type u} [Field K] {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) : Ad.dim = A.dim :=
  (dim_eq_of_iso (hA.uniqueUpToIso (isDualAbelianVariety_dual A))).trans (dim_dual A)

/-- Canonical transpose homomorphism `f^\vee : dual B ⟶ dual A` of `f : A ⟶ B`. -/
@[megatheorem_corollary]
def Hom.dual {K : Type u} [Field K] {A B : AbelianVariety K} (f : A ⟶ B) : dual B ⟶ dual A :=
  (isDualAbelianVariety_dual A).dualHom (isDualAbelianVariety_dual B) f

@[megatheorem_corollary, simp]
theorem Hom.dual_id {K : Type u} [Field K] (A : AbelianVariety K) :
    Hom.dual (𝟙 A) = 𝟙 (PaperLib.AlgebraicGeometry.AbelianVariety.dual A) :=
  (isDualAbelianVariety_dual A).dualHom_id

@[megatheorem_corollary, simp]
theorem Hom.dual_comp {K : Type u} [Field K] {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.dual (f ≫ g) = Hom.dual g ≫ Hom.dual f :=
  (isDualAbelianVariety_dual A).dualHom_comp (isDualAbelianVariety_dual B)
    (isDualAbelianVariety_dual C) f g

@[megatheorem_corollary, simp]
theorem Hom.dual_mul {K : Type u} [Field K] {A B : AbelianVariety K} (f g : A ⟶ B) :
    Hom.dual (f * g) = Hom.dual f * Hom.dual g :=
  (isDualAbelianVariety_dual A).dualHom_mul (isDualAbelianVariety_dual B) f g

/-- Canonical Mumford homomorphism `φ_L : A ⟶ dual A` attached to
`L : LineBundleClass A.toScheme`. -/
@[megatheorem_corollary]
def mumfordMap {K : Type u} [Field K] (A : AbelianVariety K)
    (L : LineBundleClass A.toScheme) : A ⟶ dual A :=
  (isDualAbelianVariety_dual A).mumfordHom L

/-- Canonical `ℤ_[ℓ]`-linear equivalence from Tate's finite-field isogeny theorem when
`(ℓ : k) ≠ 0`. -/
@[megatheorem_corollary]
def tateFiniteFieldHomLinearEquiv (k : Type u) [Field k] [Finite k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (A B : AbelianVariety k) :
    (ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B)) ≃ₗ[ℤ_[ℓ]]
      (galoisTateRepresentation ℓ A (AlgebraicClosure k)).IntertwiningMap
        (galoisTateRepresentation ℓ B (AlgebraicClosure k)) :=
  LinearEquiv.ofBijective (tateHomMap ℓ A B (AlgebraicClosure k))
    (tate_finiteField_hom_bijective k ℓ hℓ A B)

attribute [megatheorem_corollary] tateFiniteFieldHomLinearEquiv.congr_simp

@[megatheorem_corollary, simp, grind =]
theorem tateFiniteFieldHomLinearEquiv_apply (k : Type u) [Field k] [Finite k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (A B : AbelianVariety k)
    (z : ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B)) :
    tateFiniteFieldHomLinearEquiv k ℓ hℓ A B z = tateHomMap ℓ A B (AlgebraicClosure k) z := by
  simp [tateFiniteFieldHomLinearEquiv]

/-- Injectivity half of Tate's finite-field isogeny theorem. -/
@[megatheorem_corollary]
theorem tate_finiteField_hom_injective (k : Type u) [Field k] [Finite k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (A B : AbelianVariety k) :
    Function.Injective (tateHomMap ℓ A B (AlgebraicClosure k)) :=
  (tate_finiteField_hom_bijective k ℓ hℓ A B).1

/-- Surjectivity half of Tate's finite-field isogeny theorem. -/
@[megatheorem_corollary]
theorem tate_finiteField_hom_surjective (k : Type u) [Field k] [Finite k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (A B : AbelianVariety k) :
    Function.Surjective (tateHomMap ℓ A B (AlgebraicClosure k)) :=
  (tate_finiteField_hom_bijective k ℓ hℓ A B).2

/-- Equivalence relation `AreIsogenous` on the subtype `{A : AbelianVariety k // IsSimple A}` over
a finite field `k`. -/
@[megatheorem_corollary]
def simpleIsogenySetoid (k : Type u) [Field k] [Finite k] :
    Setoid {A : AbelianVariety k // IsSimple A} where
  r A B := AreIsogenous A.1 B.1
  iseqv :=
    { refl := fun A ↦ areIsogenous_refl A.1
      symm := fun {A B} h ↦
        ((honda_tate_simple_classification k).2.1 B.2 A.2).mpr
          (((honda_tate_simple_classification k).2.1 A.2 B.2).mp h).symm
      trans := fun h₁ h₂ ↦ AreIsogenous.trans h₁ h₂ }

@[megatheorem_corollary, simp]
theorem simpleIsogenySetoid_r (k : Type u) [Field k] [Finite k]
    (A B : {A : AbelianVariety k // IsSimple A}) :
    (simpleIsogenySetoid k).r A B ↔ AreIsogenous A.1 B.1 := Iff.rfl

/-- **Explicit Honda–Tate bijection**: canonical equivalence between `k`-isogeny classes of simple
abelian varieties over a finite field `k` and `Gal(ℚ̄/ℚ)`-conjugacy classes of `(Nat.card k)`-Weil
numbers. -/
@[megatheorem_corollary]
def hondaTateQuotientEquiv (k : Type u) [Field k] [Finite k] :
    Quotient (simpleIsogenySetoid k) ≃ Quotient (weilNumberConjugacySetoid (Nat.card k)) where
  toFun := Quotient.lift
    (fun A ↦
      let hπ := (honda_tate_simple_classification k).1 A.2
      Quotient.mk (weilNumberConjugacySetoid (Nat.card k)) ⟨hπ.choose, hπ.choose_spec.1⟩)
    (fun A B hAB ↦ Quotient.sound <| by
      change (weilNumberConjugacySetoid (Nat.card k)).r _ _
      rw [weilNumberConjugacySetoid_r, areGaloisConjugate_iff,
        ← ((honda_tate_simple_classification k).1 A.2).choose_spec.2,
        ← ((honda_tate_simple_classification k).1 B.2).choose_spec.2]
      exact frobeniusMinpoly_eq_of_areIsogenous ((simpleIsogenySetoid_r k A B).mp hAB))
  invFun := Quotient.lift
    (fun x ↦
      let hA := (honda_tate_simple_classification k).2.2 x.2
      Quotient.mk (simpleIsogenySetoid k) ⟨hA.choose, hA.choose_spec.1⟩)
    (fun x y hxy ↦ Quotient.sound <| by
      change (simpleIsogenySetoid k).r _ _
      rw [simpleIsogenySetoid_r]
      have hA := (honda_tate_simple_classification k).2.2 x.2
      have hB := (honda_tate_simple_classification k).2.2 y.2
      have hxy' : minpoly ℚ x.1 = minpoly ℚ y.1 :=
        (areGaloisConjugate_iff _ _).mp ((weilNumberConjugacySetoid_r (Nat.card k) x y).mp hxy)
      exact ((honda_tate_simple_classification k).2.1 hA.choose_spec.1 hB.choose_spec.1).mpr
        ((hA.choose_spec.2.trans hxy').trans hB.choose_spec.2.symm))
  left_inv := Quotient.ind fun A ↦ Quotient.sound <| by
    change (simpleIsogenySetoid k).r _ A; rw [simpleIsogenySetoid_r]
    let hπ := (honda_tate_simple_classification k).1 A.2
    let hB := (honda_tate_simple_classification k).2.2 hπ.choose_spec.1
    exact ((honda_tate_simple_classification k).2.1 hB.choose_spec.1 A.2).mpr
      (hB.choose_spec.2.trans hπ.choose_spec.2.symm)
  right_inv := Quotient.ind fun x ↦ Quotient.sound <| by
    change (weilNumberConjugacySetoid (Nat.card k)).r _ x
    rw [weilNumberConjugacySetoid_r, areGaloisConjugate_iff]
    let hA := (honda_tate_simple_classification k).2.2 x.2
    let hπ := (honda_tate_simple_classification k).1 hA.choose_spec.1
    exact hπ.choose_spec.2.symm.trans hA.choose_spec.2

@[megatheorem_corollary]
theorem hondaTateQuotientEquiv_mk_eq_iff (k : Type u) [Field k] [Finite k]
    (A : {A : AbelianVariety k // IsSimple A})
    (x : {π : AlgebraicClosure ℚ // IsWeilNumber (Nat.card k) π}) :
    hondaTateQuotientEquiv k (Quotient.mk (simpleIsogenySetoid k) A) =
        Quotient.mk (weilNumberConjugacySetoid (Nat.card k)) x ↔
      frobeniusMinpoly A.1 = minpoly ℚ x.1 := by
  rw [hondaTateQuotientEquiv, Equiv.coe_fn_mk, Quotient.lift_mk, Quotient.eq]
  rw [weilNumberConjugacySetoid_r, areGaloisConjugate_iff]
  conv_rhs => rw [((honda_tate_simple_classification k).1 A.2).choose_spec.2]

/-- Monicity, irreducibility, positive degree, archimedean root modulus `√q`, and `ℤ[X]`-integrality
of `frobeniusMinpoly A` for every simple abelian variety `A` over a finite field `k`. -/
@[megatheorem_corollary]
theorem frobeniusMinpoly_properties_of_isSimple {k : Type u} [Field k] [Finite k]
    {A : AbelianVariety k} (hA : IsSimple A) :
    (frobeniusMinpoly A).Monic ∧
      Irreducible (frobeniusMinpoly A) ∧
      0 < (frobeniusMinpoly A).natDegree ∧
      (∀ z : ℂ, Polynomial.aeval z (frobeniusMinpoly A) = 0 → ‖z‖ = Real.sqrt (Nat.card k : ℝ)) ∧
      ∃ P : Polynomial ℤ, P.Monic ∧ P.map (algebraMap ℤ ℚ) = frobeniusMinpoly A := by
  obtain ⟨π, hπ, hmin⟩ := (honda_tate_simple_classification k).1 hA
  obtain ⟨hmon, hirr, hdeg, hnorm, -, hint⟩ := minpoly_properties_of_isWeilNumber hπ
  exact hmin ▸ ⟨hmon, hirr, hdeg, hnorm, hint⟩

/-- Existence of a simple supersingular abelian variety with `frobeniusMinpoly A = X² + q` over
every finite field `k`. -/
@[megatheorem_corollary]
theorem exists_simple_supersingular_finiteField (k : Type u) [Field k] [Finite k] :
    ∃ A : AbelianVariety k, IsSimple A ∧
      frobeniusMinpoly A = Polynomial.X ^ 2 + Polynomial.C (Nat.card k : ℚ) := by
  obtain ⟨π, hπ, hmin⟩ := exists_isWeilNumber_minpoly_eq_X_sq_add (q := Nat.card k) Nat.card_pos
  obtain ⟨A, hA, hAmin⟩ := (honda_tate_simple_classification k).2.2 hπ
  exact ⟨A, hA, hAmin.trans hmin⟩

end MegatheoremCorollaries

/-! ### 5. Base Cases and Hypothesis-Sharpness Counterexamples (Standard Lean Axioms) -/

section BaseCasesAndSharpness

/-- **Zero-dimensional base case for `exists_isDualAbelianVariety`**: on `trivial K` over any field
`K`, `(AbelianVariety.trivial K)` is self-dual of equal dimension `0`. -/
theorem exists_isDualAbelianVariety_trivial_with_dim (K : Type u) [Field K] :
    ∃ (Ad : AbelianVariety K)
      (e : (picZeroFunctor (AbelianVariety.trivial K) ⋙
        forget CommGrpCat).RepresentableBy Ad.toOver),
      IsDualAbelianVariety (AbelianVariety.trivial K) Ad e ∧
        Ad.dim = (AbelianVariety.trivial K).dim := by
  obtain ⟨e, he⟩ := exists_isDualAbelianVariety_trivial K
  exact ⟨AbelianVariety.trivial K, e, he, rfl⟩

/-- **Unconditional dimension uniqueness for duals of `trivial K`**: any dual abelian variety
`(Ad, e)` of `AbelianVariety.trivial K` has dimension `0`. -/
theorem dim_eq_zero_of_isDualAbelianVariety_trivial {K : Type u} [Field K]
    {Ad : AbelianVariety K}
    {e : (picZeroFunctor (AbelianVariety.trivial K) ⋙
      forget CommGrpCat).RepresentableBy Ad.toOver}
    (hAd : IsDualAbelianVariety (AbelianVariety.trivial K) Ad e) :
    Ad.dim = 0 := by
  obtain ⟨_, he₀⟩ := exists_isDualAbelianVariety_trivial K
  exact (dim_eq_of_iso (hAd.uniqueUpToIso he₀)).trans (dim_trivial K)

/-- **Nontriviality / non-vacuity of `exists_isDualAbelianVariety`**: for any elliptic Weierstrass
curve `W` over `K`, `AbelianVariety.trivial K` cannot be a dual abelian variety of
`W.toAbelianVariety`. -/
theorem not_exists_isDualAbelianVariety_toAbelianVariety_trivial {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ¬ ∃ e : (picZeroFunctor W.toAbelianVariety ⋙
        forget CommGrpCat).RepresentableBy (AbelianVariety.trivial K).toOver,
      IsDualAbelianVariety W.toAbelianVariety (AbelianVariety.trivial K) e := by
  rintro ⟨e, he⟩
  have hhom1 : he.mumfordHom (ellipticHyperplaneClass W) = 1 :=
    Hom.toOverHom_injective ((isTerminalTrivialToOver (K := K)).hom_ext _ _)
  have hprim : IsPrimitiveLineBundle W.toAbelianVariety (ellipticHyperplaneClass W) :=
    (he.mumfordHom_eq_one_iff_isPrimitiveLineBundle (ellipticHyperplaneClass W)).mp hhom1
  have hdim : W.toAbelianVariety.dim ≠ 0 := by
    rw [W.dim_toAbelianVariety]; exact one_ne_zero
  exact not_isPrimitiveLineBundle_of_isAmple hdim (isAmple_ellipticHyperplaneClass W) hprim

/-- **Zero-dimensional base case for `tate_finiteField_hom_bijective`**: if `A.dim = 0` or
`B.dim = 0`, `tateHomMap ℓ A B (AlgebraicClosure k)` is bijective unconditionally (even without
`(ℓ : k) ≠ 0`). -/
theorem tate_finiteField_hom_bijective_of_dim_zero (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    {A B : AbelianVariety k} (h : A.dim = 0 ∨ B.dim = 0) :
    Function.Bijective (tateHomMap ℓ A B (AlgebraicClosure k)) :=
  h.elim (fun hA ↦ tateHomMap_bijective_of_dim_zero_left ℓ hA B (AlgebraicClosure k))
    (fun hB ↦ tateHomMap_bijective_of_dim_zero_right ℓ A hB (AlgebraicClosure k))

private def pointGroupEllipticAddEquiv {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] (L : Type u) [Field L] [Algebra K L] [DecidableEq L] :
    PointGroup W.toAbelianVariety (specOver K L) ≃+ (W.map (algebraMap K L)).toAffine.Point := by
  let uIso : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
      (𝟙_ (Over (Spec (.of L)))) ≅ specOver K L :=
    Over.isoMk (Iso.refl (Spec (.of L))) (by simp)
  let e1 : (specOver K L ⟶ W.toAbelianVariety.toOver) ≃*
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
        (𝟙_ (Over (Spec (.of L)))) ⟶ W.toAbelianVariety.toOver) :=
    ⟨⟨(uIso.hom ≫ ·), (uIso.inv ≫ ·), fun _ ↦ by simp, fun _ ↦ by simp⟩,
      fun _ _ ↦ MonObj.comp_mul _ _ _⟩
  let e2 := (baseChangePointMulEquiv W.toAbelianVariety L (𝟙_ (Over (Spec (.of L))))).symm
  let eBC := AbelianVariety.isoToOver (W.toAbelianVarietyBaseChangeIso L)
  have : IsMonHom eBC.symm.hom := by rw [Iso.symm_hom, isoToOver_inv]; infer_instance
  let e3 := CategoryTheory.Hom.mulEquivCongrRight eBC.symm (𝟙_ (Over (Spec (.of L))))
  let eToOver := eqToIso (W.map (algebraMap K L)).toAbelianVariety_toOver
  have : IsMonHom eToOver.hom := (W.map (algebraMap K L)).isMonHom_eqToHom_toAbelianVariety_toOver
  let e4 := CategoryTheory.Hom.mulEquivCongrRight eToOver (𝟙_ (Over (Spec (.of L))))
  let eAll :=
    e1.trans (e2.trans (e3.trans (e4.trans (W.map (algebraMap K L)).projModelPointsMulEquiv)))
  exact ⟨⟨fun x ↦ Multiplicative.toAdd (eAll (PointGroup.toPoint x)),
    fun P ↦ PointGroup.ofPoint (eAll.symm (Multiplicative.ofAdd P)),
    fun _ ↦ PointGroup.ext (by simp), fun _ ↦ by simp⟩,
    fun _ _ ↦ by simp [PointGroup.toPoint_add]⟩

/-- **Hypothesis-sharpness counterexample for `tate_finiteField_hom_bijective` (`(ℓ : k) ≠ 0` is
essential)**: at `ℓ = 2 = char(𝔽_2)`, on the supersingular elliptic curve `W : Y² + Y = X³` over
`ZMod 2`, `T_2(W, 𝔽̄_2) = 0` whereas `ℤ_[2] ⊗[ℤ] End(W)` is nontrivial, so
`tateHomMap 2 W.toAbelianVariety W.toAbelianVariety (AlgebraicClosure (ZMod 2))` is **not
injective** (and hence not bijective). -/
theorem not_injective_tateHomMap_f2_supersingular_two :
    let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
    ∃ hW : W.IsElliptic,
      let E : AbelianVariety (ZMod 2) := @WeierstrassCurve.toAbelianVariety (ZMod 2) _ W hW
      ((2 : ℕ) : ZMod 2) = 0 ∧
        ¬ Function.Injective (tateHomMap 2 E E (AlgebraicClosure (ZMod 2))) ∧
        ¬ Function.Bijective (tateHomMap 2 E E (AlgebraicClosure (ZMod 2))) := by
  classical
  let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
  have hW : W.IsElliptic := by rw [WeierstrassCurve.isElliptic_iff]; decide
  have : W.IsElliptic := hW
  let E : AbelianVariety (ZMod 2) := W.toAbelianVariety
  let L := AlgebraicClosure (ZMod 2)
  have h2L : (2 : L) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) L) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hNo2Tors : ∀ P : (W.map (algebraMap (ZMod 2) L)).toAffine.Point, 2 • P = 0 → P = 0 := by
    intro P hP
    have hneg : P = -P := eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])
    rcases P with _ | ⟨x, y, hns⟩
    · rfl
    · rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
      have hy : y = -y - 1 := by simpa [W, WeierstrassCurve.Affine.negY] using hneg.2
      have h1 : (2 : L) * y + 1 = 0 := by linear_combination hy
      rw [h2L, zero_mul, zero_add] at h1
      exact absurd h1 one_ne_zero
  let ePt := pointGroupEllipticAddEquiv W L
  have hPowTors : ∀ (n : ℕ) (x : PointGroup E (specOver (ZMod 2) L)),
      (2 ^ n) • x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx; rw [pow_succ', mul_nsmul] at hx
      exact ePt.injective (by
        rw [map_zero]
        exact hNo2Tors (ePt x) (by rw [← map_nsmul, ih (2 • x) hx, map_zero]))
  have hSubTate : Subsingleton (pointTateModule 2 E (specOver (ZMod 2) L)) := by
    refine ⟨fun s t ↦ TauCeti.TateModule.ext fun n ↦ Subtype.ext ?_⟩
    have h0 : ∀ u : pointTateModule 2 E (specOver (ZMod 2) L),
        ((TauCeti.TateModule.proj n u :
          TauCeti.TateModuleLevel 2 (PointGroup E (specOver (ZMod 2) L)) n) :
          PointGroup E (specOver (ZMod 2) L)) = 0 := fun u ↦ hPowTors n _ (by
      simpa using congrArg Subtype.val (AddSubgroup.torsionBy.nsmul (TauCeti.TateModule.proj n u)))
    exact (h0 s).trans (h0 t).symm
  have hSubInt : Subsingleton
      ((galoisTateRepresentation 2 E L).IntertwiningMap (galoisTateRepresentation 2 E L)) :=
    ⟨fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ @Subsingleton.elim _ hSubTate _ _)⟩
  have hid_ne : toRatHom (𝟙 E) ≠ 0 := fun h0 ↦ by
    have h10 : (1 : RatEnd E) = 0 := (ratEndLinearEquivRatHom E).injective <| by
      rw [map_zero]; change ratEndLinearEquivRatHom E ((1 : ℚ) ⊗ₜ[ℤ] (1 : AbelianVariety.End E)) = 0
      rw [ratEndLinearEquivRatHom_tmul, AbelianVariety.End.toHom_one, ← toRatHom_def, h0]
    exact (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial (RatEnd E)))
      (subsingleton_of_zero_eq_one h10.symm)
  let B := Module.Basis.ofVectorSpace ℚ (RatHom E E)
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp ((map_ne_zero_iff B.repr B.repr.injective).mpr hid_ne)
  let coordQ : RatHom E E →ₗ[ℚ] ℚ := (Finsupp.lapply i₀).comp B.repr.toLinearMap
  let coordAdd : Additive (E ⟶ E) →+ ℚ_[2] :=
    (algebraMap ℚ ℚ_[2]).toAddMonoidHom.comp (coordQ.toAddMonoidHom.comp (toRatHomAddHom E E))
  let bilinAdd : ℤ_[2] →+ Additive (E ⟶ E) →+ ℚ_[2] :=
    AddMonoidHom.mk' (fun c ↦ AddMonoidHom.mk' (fun f ↦ algebraMap ℤ_[2] ℚ_[2] c * coordAdd f)
      (fun f₁ f₂ ↦ by rw [map_add, mul_add]))
      (fun c₁ c₂ ↦ AddMonoidHom.ext fun f ↦ by simp [map_add, add_mul])
  let eval2 : (ℤ_[2] ⊗[ℤ] Additive (E ⟶ E)) →+ ℚ_[2] :=
    TensorProduct.liftAddHom bilinAdd fun r c f ↦ by
      change algebraMap ℤ_[2] ℚ_[2] (r • c) * coordAdd f =
        algebraMap ℤ_[2] ℚ_[2] c * coordAdd (r • f)
      rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]; ring
  have hz_ne : ((1 : ℤ_[2]) ⊗ₜ[ℤ] Additive.ofMul (𝟙 E)) ≠ 0 := fun hz0 ↦ by
    have hev : eval2 ((1 : ℤ_[2]) ⊗ₜ[ℤ] Additive.ofMul (𝟙 E)) = 0 := by rw [hz0, map_zero]
    have hval : eval2 ((1 : ℤ_[2]) ⊗ₜ[ℤ] Additive.ofMul (𝟙 E)) =
        algebraMap ℚ ℚ_[2] (coordQ (toRatHom (𝟙 E))) := by
      dsimp only [eval2]; rw [TensorProduct.liftAddHom_tmul]
      change algebraMap ℤ_[2] ℚ_[2] 1 *
        algebraMap ℚ ℚ_[2] (coordQ (toRatHomAddHom E E (Additive.ofMul (𝟙 E)))) = _
      rw [map_one, one_mul, toRatHomAddHom_apply, ← toRatHom_def]
    exact hi₀ ((RingHom.injective (algebraMap ℚ ℚ_[2])) ((hval ▸ hev).trans (map_zero _).symm))
  have hnotInj : ¬ Function.Injective (tateHomMap 2 E E L) := fun hinj ↦
    hz_ne (hinj (@Subsingleton.elim _ hSubInt _ _))
  exact ⟨hW, by decide, hnotInj, fun hbij ↦ hnotInj hbij.1⟩

/-- **Hypothesis-sharpness counterexample for `tate_finiteField_hom_bijective` (`[Finite k]` is
essential)**: over `ℂ` (where `(ℓ : ℂ) ≠ 0` holds for every prime `ℓ`), there exists a
one-dimensional elliptic abelian variety `E` for which `tateHomMap ℓ E E (AlgebraicClosure ℂ)` is
not bijective. -/
theorem not_bijective_tateHomMap_of_not_finite_complex (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ E : AbelianVariety ℂ, E.dim = 1 ∧ ((ℓ : ℂ) ≠ 0) ∧
      ¬ Function.Bijective (tateHomMap ℓ E E (AlgebraicClosure ℂ)) := by
  obtain ⟨E, hdim, hnb⟩ := not_bijective_tateHomMap_complex ℓ
  exact ⟨E, hdim, Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero, hnb⟩

/-- **Nontrivial base case for `honda_tate_simple_classification`**: over `ZMod 2`, the
supersingular elliptic curve `Y² + Y = X³` yields a simple abelian variety of trace `0` and an
explicit Weil `2`-number `π` with `minpoly ℚ π = X² + 2`. -/
theorem exists_f2_supersingular_simple_weilNumber :
    let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
    ∃ hW : W.IsElliptic,
      @IsSimple (ZMod 2) _ (@WeierstrassCurve.toAbelianVariety (ZMod 2) _ W hW) ∧
        W.frobeniusTrace = 0 ∧
        ∃ π : AlgebraicClosure ℚ, IsWeilNumber 2 π ∧
          minpoly ℚ π = Polynomial.X ^ 2 + Polynomial.C 2 :=
  exists_f2_supersingular_weilNumber

/-- **Sharpness counterexample for `honda_tate_simple_classification` (`IsSimple` is essential)**:
over `ZMod 2`, `E` and `E.prod E` share the same Frobenius minimal polynomial, yet `E.prod E` is
not simple and `E` is not isogenous to `E.prod E`. -/
theorem not_areIsogenous_iff_frobeniusMinpoly_of_not_isSimple :
    let E := f2SupersingularCurve.toAbelianVariety
    IsSimple E ∧ ¬ IsSimple (E.prod E) ∧
      frobeniusMinpoly E = frobeniusMinpoly (E.prod E) ∧
      ¬ AreIsogenous E (E.prod E) :=
  exists_nonSimple_same_frobeniusMinpoly_not_areIsogenous

/-- **Base-case sharpness for `honda_tate_simple_classification` (`IsSimple` / `dim ≠ 0`)**:
over any finite field `k`, `trivial k` is not simple and `frobeniusMinpoly (trivial k) = 1`
matches no algebraic number `π`. -/
theorem not_exists_weilNumber_for_trivial (k : Type u) [Field k] [Finite k] :
    ¬ IsSimple (AbelianVariety.trivial k) ∧
      ∀ π : AlgebraicClosure ℚ, frobeniusMinpoly (AbelianVariety.trivial k) ≠ minpoly ℚ π :=
  not_exists_weilNumber_trivial k

end BaseCasesAndSharpness
end
end PaperLib.AlgebraicGeometry.AbelianVariety
