module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Quotient
public import TauCeti.Algebra.Lie.Sl2.Basic

import TauCeti.Algebra.Lie.Presentation.Basic

/-!
# Abelianization of Lie Algebras, Lie Characters, and Universal Quotient Adjunctions

This module develops the characteristic-free universal, functorial, linear, and structural theory
of the abelianization `LieAlgebra.Abelianization R L = L ⧸ LieAlgebra.derivedSeries R L 1` of a
Lie algebra `L` over a commutative ring `R`, together with direct-product and free-Lie-algebra
identifications and concrete non-abelian witnesses on the Heisenberg Lie algebra and `𝔰𝔩₂`:

1. **Abelianization quotient, universal lift, and functorial maps**:
   the quotient Lie algebra `LieAlgebra.Abelianization R L`, its `IsLieAbelian` instance, the
   canonical surjective Lie homomorphism `LieAlgebra.Abelianization.mk`, the universal descent
   `LieAlgebra.Abelianization.lift` into any abelian `R`-Lie algebra, the functorial pushforward
   `LieHom.abelianizationMap`, and the induced equivalence `LieEquiv.abelianizationCongr`.
2. **Additive/module structure on morphisms into abelian targets, universal linear equivalences,
   character duality, and perfectness/abelianness dichotomies**:
   pointwise `AddCommGroup` and `Module R` instances on `L →ₗ⁅R⁆ A` for abelian `A`, `R`-linear
   equivalences `LieAlgebra.Abelianization.homLinearEquiv`,
   `LieAlgebra.Abelianization.lieHomLinearEquiv`, and
   `LieAlgebra.Abelianization.toLinearMapEquiv`, character duality
   `LieAlgebra.lieCharacterEquivAbelianizationDual`, functoriality laws on morphisms, and exact
   characterizations of perfect Lie algebras (`Subsingleton (Abelianization R L)`) and abelian Lie
   algebras (`Function.Injective (Abelianization.mk R L)`, `Abelianization.equivOfIsLieAbelian`).
3. **Direct products, free Lie algebras, and non-abelian witnesses**:
   canonical product splitting `LieAlgebra.Abelianization.prodEquiv`, free-module identification
   `FreeLieAlgebra.abelianizationLinearEquiv` between
   `Abelianization R (FreeLieAlgebra R X)` and `X →₀ R`, Heisenberg abelianization
   `TauCeti.heisenbergAbelianizationEquiv : Abelianization R (heisenberg R) ≃ₗ⁅R⁆ R × R`
   (nontrivial and non-injective over `[Nontrivial R]`), and `𝔰𝔩₂` perfectness
   `LieAlgebra.SpecialLinear.derivedSeries_sl_fin_two_eq_top` when `IsUnit (2 : R)`.

## Main declarations

* `LieAlgebra.Abelianization`: quotient Lie algebra `L ⧸ LieAlgebra.derivedSeries R L 1`.
* `LieAlgebra.Abelianization.mk`, `LieAlgebra.Abelianization.lift`: canonical quotient map and
  universal lift to abelian Lie algebras.
* `LieHom.abelianizationMap`, `LieEquiv.abelianizationCongr`: functorial action on Lie algebra
  homomorphisms and equivalences.
* `LieAlgebra.Abelianization.homLinearEquiv`, `LieAlgebra.Abelianization.lieHomLinearEquiv`,
  `LieAlgebra.Abelianization.toLinearMapEquiv`: universal `R`-linear equivalences on morphism
  spaces into abelian Lie algebras.
* `LieAlgebra.lieCharacterEquivAbelianizationDual`: canonical `R`-linear equivalence between
  `LieCharacter R L` and `Module.Dual R (Abelianization R L)`.
* `LieAlgebra.Abelianization.subsingleton_iff`, `LieAlgebra.Abelianization.mk_injective_iff`,
  `LieAlgebra.Abelianization.mk_bijective_iff`, `LieAlgebra.Abelianization.equivOfIsLieAbelian`:
  perfectness and abelianness characterizations.
* `LieAlgebra.Abelianization.prodEquiv`: canonical isomorphism
  `Abelianization R (L × L') ≃ₗ⁅R⁆ Abelianization R L × Abelianization R L'`.
* `FreeLieAlgebra.abelianizationLinearEquiv`: canonical `R`-linear equivalence
  `Abelianization R (FreeLieAlgebra R X) ≃ₗ[R] (X →₀ R)`.
* `TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ`,
  `TauCeti.heisenbergAbelianizationEquiv`, `TauCeti.heisenbergAbelianizationLinearEquiv`:
  derived ideal and abelianization of the Heisenberg Lie algebra.
* `LieAlgebra.SpecialLinear.derivedSeries_sl_fin_two_eq_top`,
  `LieAlgebra.SpecialLinear.subsingleton_abelianization_sl_fin_two`,
  `LieAlgebra.SpecialLinear.nontrivial_sl_fin_two`: perfectness and trivial abelianization of
  `sl (Fin 2) R` when `2` is invertible in `R`.
-/

public section

/-! ### Auxiliary abelian Lie instances on commutative rings and products -/

namespace Ring

/-- A ring with commutative multiplication is an abelian Lie ring under its ring commutator. -/
instance instIsLieAbelian {A : Type*} [Ring A] [IsMulCommutative A] : IsLieAbelian A :=
  isMulCommutative_iff_isLieAbelian.mp inferInstance

end Ring

namespace LieAlgebra.Prod

/-- The binary product of two abelian Lie rings is an abelian Lie ring. -/
instance instIsLieAbelian {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [IsLieAbelian L₁] [IsLieAbelian L₂] : IsLieAbelian (L₁ × L₂) where
  trivial x y := Prod.ext (trivial_lie_zero _ _ x.1 y.1) (trivial_lie_zero _ _ x.2 y.2)

end LieAlgebra.Prod

/-! ### Pointwise additive group and module structure on Lie homomorphisms into abelian targets -/

namespace LieHom

section ZeroToLinearMap

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing A] [LieAlgebra R A]

@[simp, norm_cast]
theorem toLinearMap_zero : ((0 : L →ₗ⁅R⁆ A) : L →ₗ[R] A) = 0 := by ext; rfl

end ZeroToLinearMap

section AbelianTarget

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing A] [LieAlgebra R A] [IsLieAbelian A]

/-- Pointwise addition of Lie algebra homomorphisms into an abelian Lie algebra. -/
instance instAdd : Add (L →ₗ⁅R⁆ A) where
  add f g :=
    { (f : L →ₗ[R] A) + (g : L →ₗ[R] A) with
      map_lie' := by simp [trivial_lie_zero] }

/-- Pointwise evaluation of addition on Lie algebra homomorphisms into an abelian target. -/
instance instIsAddApply : IsAddApply (L →ₗ⁅R⁆ A) where

/-- Pointwise negation of Lie algebra homomorphisms into an abelian Lie algebra. -/
instance instNeg : Neg (L →ₗ⁅R⁆ A) where
  neg f :=
    { -(f : L →ₗ[R] A) with
      map_lie' := by simp [trivial_lie_zero] }

/-- Pointwise evaluation of negation on Lie algebra homomorphisms into an abelian target. -/
instance instIsNegApply : IsNegApply (L →ₗ⁅R⁆ A) where

/-- Pointwise subtraction of Lie algebra homomorphisms into an abelian Lie algebra. -/
instance instSub : Sub (L →ₗ⁅R⁆ A) where
  sub f g :=
    { (f : L →ₗ[R] A) - (g : L →ₗ[R] A) with
      map_lie' := by simp [trivial_lie_zero] }

/-- Pointwise evaluation of subtraction on Lie algebra homomorphisms into an abelian target. -/
instance instIsSubApply : IsSubApply (L →ₗ⁅R⁆ A) where

/-- Pointwise natural-number scalar multiplication on Lie homomorphisms into an abelian target. -/
instance instSMulNat : SMul ℕ (L →ₗ⁅R⁆ A) where
  smul n f :=
    { n • (f : L →ₗ[R] A) with
      map_lie' := by simp [trivial_lie_zero] }

/-- Pointwise evaluation of `ℕ`-scalar multiplication on Lie homomorphisms into an abelian
target. -/
instance instIsSMulApplyNat : IsSMulApply ℕ (L →ₗ⁅R⁆ A) where

/-- Pointwise integer scalar multiplication on Lie homomorphisms into an abelian target. -/
instance instSMulInt : SMul ℤ (L →ₗ⁅R⁆ A) where
  smul z f :=
    { z • (f : L →ₗ[R] A) with
      map_lie' := by simp [trivial_lie_zero] }

/-- Pointwise evaluation of `ℤ`-scalar multiplication on Lie homomorphisms into an abelian
target. -/
instance instIsSMulApplyInt : IsSMulApply ℤ (L →ₗ⁅R⁆ A) where

/-- Lie algebra homomorphisms into an abelian Lie algebra form an additive commutative group under
pointwise operations. -/
instance instAddCommGroup : AddCommGroup (L →ₗ⁅R⁆ A) := fast_instance% FunLike.addCommGroup

/-- Pointwise `R`-scalar multiplication on Lie algebra homomorphisms into an abelian `R`-Lie
algebra. -/
instance instSMul : SMul R (L →ₗ⁅R⁆ A) where
  smul r f :=
    { r • (f : L →ₗ[R] A) with
      map_lie' := by simp [trivial_lie_zero] }

/-- Pointwise evaluation of `R`-scalar multiplication on Lie homomorphisms into an abelian
target. -/
instance instIsSMulApply : IsSMulApply R (L →ₗ⁅R⁆ A) where

/-- Lie algebra homomorphisms into an abelian `R`-Lie algebra form an `R`-module under pointwise
operations. -/
instance instModule : Module R (L →ₗ⁅R⁆ A) := fast_instance% FunLike.module

@[simp, norm_cast]
theorem toLinearMap_add (f g : L →ₗ⁅R⁆ A) :
    ((f + g : L →ₗ⁅R⁆ A) : L →ₗ[R] A) = (f : L →ₗ[R] A) + (g : L →ₗ[R] A) := by ext; rfl

@[simp, norm_cast]
theorem toLinearMap_neg (f : L →ₗ⁅R⁆ A) :
    ((-f : L →ₗ⁅R⁆ A) : L →ₗ[R] A) = -(f : L →ₗ[R] A) := by ext; rfl

@[simp, norm_cast]
theorem toLinearMap_sub (f g : L →ₗ⁅R⁆ A) :
    ((f - g : L →ₗ⁅R⁆ A) : L →ₗ[R] A) = (f : L →ₗ[R] A) - (g : L →ₗ[R] A) := by ext; rfl

@[simp, norm_cast]
theorem toLinearMap_smul (r : R) (f : L →ₗ⁅R⁆ A) :
    ((r • f : L →ₗ⁅R⁆ A) : L →ₗ[R] A) = r • (f : L →ₗ[R] A) := by ext; rfl

end AbelianTarget

end LieHom

/-! ### Abelianization quotient, universal lift, and functorial maps -/

namespace LieAlgebra

/-- Every commutator `⁅x, y⁆` belongs to the first derived ideal `derivedSeries R L 1`. -/
private lemma lie_mem_derivedSeries_one {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-- A Lie homomorphism into an abelian Lie algebra vanishes on the first derived ideal
`derivedSeries R L 1`. -/
theorem derivedSeries_one_le_ker {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing A] [LieAlgebra R A] [IsLieAbelian A] (f : L →ₗ⁅R⁆ A) :
    derivedSeries R L 1 ≤ f.ker := by
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
    coe_derivedSeries_one_eq, LieHom.ker_toSubmodule, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  simp [LinearMap.mem_ker, trivial_lie_zero]

/-- The abelianization `L ⧸ derivedSeries R L 1` of a Lie algebra `L` over a commutative ring `R`,
that is, the quotient of `L` by its first derived ideal `⁅L, L⁆`. -/
abbrev Abelianization (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :=
  L ⧸ derivedSeries R L 1

namespace Abelianization

section Basic

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The canonical surjective Lie algebra homomorphism `L →ₗ⁅R⁆ Abelianization R L` onto the
abelianization quotient. -/
def mk : L →ₗ⁅R⁆ Abelianization R L :=
  (derivedSeries R L 1).mkQ

/-- Explicit quotient-projection formula for `LieAlgebra.Abelianization.mk`. -/
theorem mk_def : mk R L = (derivedSeries R L 1).mkQ := by rfl

/-- The canonical quotient projection `LieAlgebra.Abelianization.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R L) := (derivedSeries R L 1).surjective_mkQ

/-- The kernel of `LieAlgebra.Abelianization.mk` is the first derived ideal
`LieAlgebra.derivedSeries R L 1`. -/
@[simp, grind =]
theorem ker_mk : (mk R L).ker = derivedSeries R L 1 := (derivedSeries R L 1).mkQ_ker

@[simp, grind =]
theorem range_mk : (mk R L).range = ⊤ := (derivedSeries R L 1).range_mkQ

/-- The abelianization `Abelianization R L` of any Lie algebra is an abelian Lie algebra. -/
instance instIsLieAbelian : IsLieAbelian (Abelianization R L) where
  trivial u v := by
    obtain ⟨x, rfl⟩ := mk_surjective R L u
    obtain ⟨y, rfl⟩ := mk_surjective R L v
    rw [← LieHom.map_lie, mk_def, LieIdeal.mkQ_eq_zero]
    exact lie_mem_derivedSeries_one x y

variable {R L}

/-- A Lie algebra element maps to zero in `Abelianization R L` iff it lies in
`derivedSeries R L 1`. -/
@[simp, grind =]
theorem mk_eq_zero_iff {x : L} : mk R L x = 0 ↔ x ∈ derivedSeries R L 1 :=
  (derivedSeries R L 1).mkQ_eq_zero

/-- Two elements have the same image in `Abelianization R L` if and only if their difference lies
in `derivedSeries R L 1`. -/
theorem mk_eq_mk_iff {x y : L} :
    mk R L x = mk R L y ↔ x - y ∈ derivedSeries R L 1 := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- The canonical quotient map `Abelianization.mk` annihilates every Lie bracket. -/
theorem mk_lie (x y : L) : mk R L ⁅x, y⁆ = 0 := mk_eq_zero_iff.mpr (lie_mem_derivedSeries_one x y)

/-- Two Lie algebra homomorphisms out of `Abelianization R L` are equal whenever they agree on all
quotient classes `mk R L x`. -/
@[ext high]
theorem hom_ext {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {g₁ g₂ : Abelianization R L →ₗ⁅R⁆ L'} (h : ∀ x : L, g₁ (mk R L x) = g₂ (mk R L x)) :
    g₁ = g₂ :=
  (derivedSeries R L 1).lieHom_qext h

/-- Two `R`-linear maps out of `Abelianization R L` are equal whenever they agree on all quotient
classes `mk R L x`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M]
    {g₁ g₂ : Abelianization R L →ₗ[R] M} (h : ∀ x : L, g₁ (mk R L x) = g₂ (mk R L x)) :
    g₁ = g₂ := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := mk_surjective R L q
  exact h x

end Basic

section Lift

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing A] [LieAlgebra R A] [IsLieAbelian A]

/-- Universal lift of a Lie algebra homomorphism `f : L →ₗ⁅R⁆ A` into an abelian `R`-Lie algebra
`A` across `LieAlgebra.Abelianization.mk`. -/
def lift (f : L →ₗ⁅R⁆ A) : Abelianization R L →ₗ⁅R⁆ A :=
  (derivedSeries R L 1).liftQ f (derivedSeries_one_le_ker f)

/-- Explicit `LieIdeal.liftQ` definition of `LieAlgebra.Abelianization.lift`. -/
theorem lift_def (f : L →ₗ⁅R⁆ A) :
    lift f = (derivedSeries R L 1).liftQ f (derivedSeries_one_le_ker f) := by rfl

/-- Evaluating `Abelianization.lift f` on `Abelianization.mk R L x` recovers `f x`. -/
@[simp, grind =]
theorem lift_mk (f : L →ₗ⁅R⁆ A) (x : L) :
    lift f (mk R L x) = f x := by
  rw [lift_def, mk_def, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]

/-- Precomposing `Abelianization.lift f` with `Abelianization.mk R L` recovers `f`. -/
@[simp]
theorem lift_comp_mk (f : L →ₗ⁅R⁆ A) : (lift f).comp (mk R L) = f :=
  LieHom.ext (lift_mk f)

/-- Uniqueness of the abelianization lift: any Lie homomorphism `g : Abelianization R L →ₗ⁅R⁆ A`
satisfying `g (mk R L x) = f x` for all `x` equals `lift f`. -/
theorem lift_unique {f : L →ₗ⁅R⁆ A} {g : Abelianization R L →ₗ⁅R⁆ A}
    (hg : ∀ x : L, g (mk R L x) = f x) : g = lift f :=
  hom_ext fun x ↦ (hg x).trans (lift_mk f x).symm

/-- A Lie homomorphism `g : Abelianization R L →ₗ⁅R⁆ A` equals `lift f` if and only if
`g.comp (mk R L) = f`. -/
theorem eq_lift_iff {f : L →ₗ⁅R⁆ A} {g : Abelianization R L →ₗ⁅R⁆ A} :
    g = lift f ↔ g.comp (mk R L) = f :=
  ⟨fun h ↦ h ▸ lift_comp_mk f, fun h ↦ lift_unique fun x ↦ DFunLike.congr_fun h x⟩

@[simp]
theorem lift_mk_eq_id : lift (mk R L) = LieHom.id := (lift_unique fun _ ↦ rfl).symm

end Lift

end Abelianization

end LieAlgebra

/-! ### Functoriality on Lie homomorphisms and Lie equivalences -/

namespace LieHom

section Functoriality

variable {R L L' L'' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']

/-- Functorial pushforward `Abelianization R L →ₗ⁅R⁆ Abelianization R L'` induced by a Lie algebra
homomorphism `φ : L →ₗ⁅R⁆ L'`. -/
def abelianizationMap (φ : L →ₗ⁅R⁆ L') :
    LieAlgebra.Abelianization R L →ₗ⁅R⁆ LieAlgebra.Abelianization R L' :=
  LieAlgebra.Abelianization.lift ((LieAlgebra.Abelianization.mk R L').comp φ)

/-- Explicit `Abelianization.lift` definition of `LieHom.abelianizationMap`. -/
theorem abelianizationMap_def (φ : L →ₗ⁅R⁆ L') :
    φ.abelianizationMap =
      LieAlgebra.Abelianization.lift ((LieAlgebra.Abelianization.mk R L').comp φ) := by rfl

/-- `LieHom.abelianizationMap φ` sends the class of `x` to the class of `φ x`. -/
@[simp, grind =]
theorem abelianizationMap_mk (φ : L →ₗ⁅R⁆ L') (x : L) :
    φ.abelianizationMap (LieAlgebra.Abelianization.mk R L x) =
      LieAlgebra.Abelianization.mk R L' (φ x) := by
  rw [abelianizationMap_def, LieAlgebra.Abelianization.lift_mk, LieHom.comp_apply]

/-- `LieHom.abelianizationMap φ` intertwines `Abelianization.mk` on source and target. -/
@[simp]
theorem abelianizationMap_comp_mk (φ : L →ₗ⁅R⁆ L') :
    φ.abelianizationMap.comp (LieAlgebra.Abelianization.mk R L) =
      (LieAlgebra.Abelianization.mk R L').comp φ :=
  LieAlgebra.Abelianization.lift_comp_mk _

/-- Functorial identity law for `LieHom.abelianizationMap`. -/
@[simp]
theorem abelianizationMap_id :
    (LieHom.id : L →ₗ⁅R⁆ L).abelianizationMap = LieHom.id :=
  LieAlgebra.Abelianization.hom_ext fun x ↦ by simp

/-- Functorial composition law for `LieHom.abelianizationMap`. -/
theorem abelianizationMap_comp (ψ : L' →ₗ⁅R⁆ L'') (φ : L →ₗ⁅R⁆ L') :
    (ψ.comp φ).abelianizationMap = ψ.abelianizationMap.comp φ.abelianizationMap :=
  LieAlgebra.Abelianization.hom_ext fun x ↦ by simp

/-- If `φ : L →ₗ⁅R⁆ L'` is surjective, then the induced map `φ.abelianizationMap` on
abelianizations is surjective. -/
theorem abelianizationMap_surjective {φ : L →ₗ⁅R⁆ L'} (hφ : Function.Surjective φ) :
    Function.Surjective φ.abelianizationMap := by
  intro q
  obtain ⟨y, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R L' q
  obtain ⟨x, rfl⟩ := hφ y
  exact ⟨LieAlgebra.Abelianization.mk R L x, φ.abelianizationMap_mk x⟩

end Functoriality

end LieHom

namespace LieEquiv

section Congr

variable {R L L' L'' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']

/-- Functorial isomorphism `Abelianization R L ≃ₗ⁅R⁆ Abelianization R L'` induced by a Lie algebra
equivalence `e : L ≃ₗ⁅R⁆ L'`. -/
def abelianizationCongr (e : L ≃ₗ⁅R⁆ L') :
    LieAlgebra.Abelianization R L ≃ₗ⁅R⁆ LieAlgebra.Abelianization R L' :=
  { (e : L →ₗ⁅R⁆ L').abelianizationMap with
    invFun := (e.symm : L' →ₗ⁅R⁆ L).abelianizationMap
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R L q
      simp
    right_inv := fun q ↦ by
      obtain ⟨y, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R L' q
      simp }

/-- Explicit morphism-level characterization of `LieEquiv.abelianizationCongr`. -/
theorem abelianizationCongr_def (e : L ≃ₗ⁅R⁆ L') :
    (e.abelianizationCongr :
      LieAlgebra.Abelianization R L →ₗ⁅R⁆ LieAlgebra.Abelianization R L') =
      (e : L →ₗ⁅R⁆ L').abelianizationMap := by rfl

/-- `LieEquiv.abelianizationCongr e` sends the class of `x` to the class of `e x`. -/
@[simp, grind =]
theorem abelianizationCongr_mk (e : L ≃ₗ⁅R⁆ L') (x : L) :
    e.abelianizationCongr (LieAlgebra.Abelianization.mk R L x) =
      LieAlgebra.Abelianization.mk R L' (e x) :=
  (e : L →ₗ⁅R⁆ L').abelianizationMap_mk x

/-- Symmetry compatibility for `LieEquiv.abelianizationCongr`. -/
theorem abelianizationCongr_symm (e : L ≃ₗ⁅R⁆ L') :
    e.abelianizationCongr.symm = e.symm.abelianizationCongr := by ext; rfl

/-- The inverse of `LieEquiv.abelianizationCongr e` sends the class of `y` to the class of
`e.symm y`. -/
@[simp, grind =]
theorem abelianizationCongr_symm_mk (e : L ≃ₗ⁅R⁆ L') (y : L') :
    e.abelianizationCongr.symm (LieAlgebra.Abelianization.mk R L' y) =
      LieAlgebra.Abelianization.mk R L (e.symm y) := by
  rw [abelianizationCongr_symm, abelianizationCongr_mk]

/-- Functorial reflexivity law for `LieEquiv.abelianizationCongr`. -/
@[simp]
theorem abelianizationCongr_refl :
    (LieEquiv.refl : L ≃ₗ⁅R⁆ L).abelianizationCongr = LieEquiv.refl := by
  ext q
  obtain ⟨x, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R L q
  simp

/-- Functorial transitivity law for `LieEquiv.abelianizationCongr`. -/
theorem abelianizationCongr_trans (e₁ : L ≃ₗ⁅R⁆ L') (e₂ : L' ≃ₗ⁅R⁆ L'') :
    (e₁.trans e₂).abelianizationCongr =
      e₁.abelianizationCongr.trans e₂.abelianizationCongr := by
  ext q
  obtain ⟨x, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R L q
  simp

end Congr

end LieEquiv

/-! ### Universal linear equivalences, character duality, and perfectness/abelianness dichotomies -/

namespace LieAlgebra

namespace Abelianization

section UniversalEquiv

variable (R L A : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing A] [LieAlgebra R A] [IsLieAbelian A]

/-- Precomposition with `Abelianization.mk R L` is an `R`-linear equivalence between
`Abelianization R L →ₗ⁅R⁆ A` and `L →ₗ⁅R⁆ A` for any abelian `R`-Lie algebra `A`, with inverse
`Abelianization.lift`. -/
def homLinearEquiv : (Abelianization R L →ₗ⁅R⁆ A) ≃ₗ[R] (L →ₗ⁅R⁆ A) where
  toFun g := g.comp (mk R L)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun := lift
  left_inv g := (lift_unique fun _ ↦ rfl).symm
  right_inv f := lift_comp_mk f

/-- Forgetting the Lie bracket is an `R`-linear equivalence between Lie homomorphisms
`Abelianization R L →ₗ⁅R⁆ A` and `R`-linear maps `Abelianization R L →ₗ[R] A` for any abelian
`R`-Lie algebra `A`. -/
def lieHomLinearEquiv : (Abelianization R L →ₗ⁅R⁆ A) ≃ₗ[R]
    (Abelianization R L →ₗ[R] A) where
  toFun g := (g : Abelianization R L →ₗ[R] A)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun φ :=
    { φ with
      map_lie' := by simp [trivial_lie_zero] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- The universal adjunction isomorphism `(L →ₗ⁅R⁆ A) ≃ₗ[R] (Abelianization R L →ₗ[R] A)` sending
each Lie homomorphism into an abelian target `A` to the underlying `R`-linear map of its
abelianization lift. -/
def toLinearMapEquiv : (L →ₗ⁅R⁆ A) ≃ₗ[R] (Abelianization R L →ₗ[R] A) :=
  (homLinearEquiv R L A).symm.trans (lieHomLinearEquiv R L A)

variable {R L A}

@[simp, grind =]
theorem homLinearEquiv_apply (g : Abelianization R L →ₗ⁅R⁆ A) :
    homLinearEquiv R L A g = g.comp (mk R L) := by rfl

@[simp, grind =]
theorem homLinearEquiv_symm_apply (f : L →ₗ⁅R⁆ A) :
    (homLinearEquiv R L A).symm f = lift f := by rfl

@[simp, grind =]
theorem lieHomLinearEquiv_apply (g : Abelianization R L →ₗ⁅R⁆ A) :
    lieHomLinearEquiv R L A g = (g : Abelianization R L →ₗ[R] A) := by rfl

@[simp, grind =]
theorem lieHomLinearEquiv_symm_apply_apply (φ : Abelianization R L →ₗ[R] A)
    (q : Abelianization R L) :
    (lieHomLinearEquiv R L A).symm φ q = φ q := by rfl

/-- Explicit `Abelianization.lift` formula for `Abelianization.toLinearMapEquiv`. -/
theorem toLinearMapEquiv_def (f : L →ₗ⁅R⁆ A) :
    toLinearMapEquiv R L A f = (lift f : Abelianization R L →ₗ[R] A) := by rfl

@[simp, grind =]
theorem toLinearMapEquiv_apply_mk (f : L →ₗ⁅R⁆ A) (x : L) :
    toLinearMapEquiv R L A f (mk R L x) = f x := by
  rw [toLinearMapEquiv_def, LieHom.coe_toLinearMap, lift_mk]

@[simp, grind =]
theorem toLinearMapEquiv_symm_apply_apply (φ : Abelianization R L →ₗ[R] A) (x : L) :
    (toLinearMapEquiv R L A).symm φ x = φ (mk R L x) := by rfl

end UniversalEquiv

section Dichotomy

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The abelianization `Abelianization R L` is subsingleton (the zero module) if and only if `L` is
perfect (`derivedSeries R L 1 = ⊤`). -/
theorem subsingleton_iff : Subsingleton (Abelianization R L) ↔ derivedSeries R L 1 = ⊤ := by
  change Subsingleton (L ⧸ (derivedSeries R L 1).toSubmodule) ↔ derivedSeries R L 1 = ⊤
  rw [Submodule.Quotient.subsingleton_iff, LieSubmodule.toSubmodule_eq_top]

/-- The canonical projection `Abelianization.mk R L` is injective if and only if `L` is abelian. -/
theorem mk_injective_iff : Function.Injective (mk R L) ↔ IsLieAbelian L := by
  rw [← LieHom.ker_eq_bot, ker_mk, derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
    lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv]

/-- The canonical projection `Abelianization.mk R L` is bijective if and only if `L` is abelian. -/
theorem mk_bijective_iff : Function.Bijective (mk R L) ↔ IsLieAbelian L :=
  ⟨fun h ↦ (mk_injective_iff R L).mp h.1, fun h ↦ ⟨(mk_injective_iff R L).mpr h, mk_surjective R L⟩⟩

/-- When `L` is an abelian `R`-Lie algebra, `Abelianization.mk R L` is a Lie algebra isomorphism
`L ≃ₗ⁅R⁆ Abelianization R L` with inverse `Abelianization.lift LieHom.id`. -/
def equivOfIsLieAbelian [IsLieAbelian L] : L ≃ₗ⁅R⁆ Abelianization R L :=
  { mk R L with
    invFun := lift LieHom.id
    left_inv := fun x ↦ by
      rw [LieHom.toFun_eq_coe, lift_mk, LieHom.id_apply]
    right_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := mk_surjective R L q
      rw [LieHom.toFun_eq_coe, lift_mk, LieHom.id_apply] }

variable {R L}

/-- Explicit morphism-level formula for `LieAlgebra.Abelianization.equivOfIsLieAbelian`. -/
theorem equivOfIsLieAbelian_def [IsLieAbelian L] :
    (equivOfIsLieAbelian R L : L →ₗ⁅R⁆ Abelianization R L) = mk R L := by rfl

@[simp, grind =]
theorem equivOfIsLieAbelian_apply [IsLieAbelian L] (x : L) :
    equivOfIsLieAbelian R L x = mk R L x := by rfl

@[simp, grind =]
theorem equivOfIsLieAbelian_symm_mk [IsLieAbelian L] (x : L) :
    (equivOfIsLieAbelian R L).symm (mk R L x) = x := by
  change lift LieHom.id (mk R L x) = x
  rw [lift_mk, LieHom.id_apply]

end Dichotomy

end Abelianization

section CharacterDuality

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The space `LieCharacter R L` of Lie characters `L →ₗ⁅R⁆ R` is canonically `R`-linearly
isomorphic to the linear dual `Module.Dual R (Abelianization R L)`. -/
def lieCharacterEquivAbelianizationDual :
    LieCharacter R L ≃ₗ[R] Module.Dual R (Abelianization R L) :=
  Abelianization.toLinearMapEquiv R L R

variable {R L}

/-- Explicit `Abelianization.lift` formula for `LieAlgebra.lieCharacterEquivAbelianizationDual`. -/
theorem lieCharacterEquivAbelianizationDual_def (χ : LieCharacter R L) :
    lieCharacterEquivAbelianizationDual R L χ =
      (Abelianization.lift χ : Abelianization R L →ₗ[R] R) := by rfl

@[simp, grind =]
theorem lieCharacterEquivAbelianizationDual_apply_mk (χ : LieCharacter R L) (x : L) :
    lieCharacterEquivAbelianizationDual R L χ (Abelianization.mk R L x) = χ x := by
  rw [lieCharacterEquivAbelianizationDual_def, LieHom.coe_toLinearMap, Abelianization.lift_mk]

@[simp, grind =]
theorem lieCharacterEquivAbelianizationDual_symm_apply_apply
    (ν : Module.Dual R (Abelianization R L)) (x : L) :
    (lieCharacterEquivAbelianizationDual R L).symm ν x = ν (Abelianization.mk R L x) := by rfl

end CharacterDuality

/-! ### Abelianizations of direct products and free Lie algebras -/

namespace Abelianization

section Prod

variable (R L L' : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- The abelianization of a direct product `L × L'` is canonically isomorphic as an `R`-Lie
algebra to `Abelianization R L × Abelianization R L'`. -/
def prodEquiv : Abelianization R (L × L') ≃ₗ⁅R⁆ Abelianization R L × Abelianization R L' :=
  { lift (((mk R L).comp (LieHom.fst R L L')).prod ((mk R L').comp (LieHom.snd R L L'))) with
    invFun := fun p ↦
      (LieHom.inl R L L').abelianizationMap p.1 + (LieHom.inr R L L').abelianizationMap p.2
    left_inv := fun q ↦ by
      obtain ⟨⟨x, y⟩, rfl⟩ := mk_surjective R (L × L') q
      dsimp only
      rw [LieHom.toFun_eq_coe, lift_mk, LieHom.prod_apply, LieHom.comp_apply, LieHom.comp_apply,
        LieHom.fst_apply, LieHom.snd_apply, LieHom.abelianizationMap_mk,
        LieHom.abelianizationMap_mk, LieHom.inl_apply, LieHom.inr_apply, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add]
    right_inv := fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨x, rfl⟩ := mk_surjective R L q₁
      obtain ⟨y, rfl⟩ := mk_surjective R L' q₂
      dsimp only
      rw [LieHom.toFun_eq_coe, LieHom.abelianizationMap_mk, LieHom.abelianizationMap_mk,
        LieHom.inl_apply, LieHom.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
        lift_mk, LieHom.prod_apply, LieHom.comp_apply, LieHom.comp_apply, LieHom.fst_apply,
        LieHom.snd_apply] }

variable {R L L'}

/-- `Abelianization.prodEquiv` sends the class of `p` to the pair of component classes. -/
@[simp, grind =]
theorem prodEquiv_mk (p : L × L') :
    prodEquiv R L L' (mk R (L × L') p) = (mk R L p.1, mk R L' p.2) := by
  change lift (((mk R L).comp (LieHom.fst R L L')).prod ((mk R L').comp (LieHom.snd R L L')))
      (mk R (L × L') p) = (mk R L p.1, mk R L' p.2)
  rw [lift_mk, LieHom.prod_apply, LieHom.comp_apply, LieHom.comp_apply, LieHom.fst_apply,
    LieHom.snd_apply]

/-- The inverse of `Abelianization.prodEquiv` sends `(mk x, mk y)` to `mk (x, y)`. -/
@[simp, grind =]
theorem prodEquiv_symm_mk (x : L) (y : L') :
    (prodEquiv R L L').symm (mk R L x, mk R L' y) = mk R (L × L') (x, y) := by
  change (LieHom.inl R L L').abelianizationMap (mk R L x) +
      (LieHom.inr R L L').abelianizationMap (mk R L' y) = mk R (L × L') (x, y)
  rw [LieHom.abelianizationMap_mk, LieHom.abelianizationMap_mk, LieHom.inl_apply,
    LieHom.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

end Prod

end Abelianization

end LieAlgebra

namespace FreeLieAlgebra

section Abelianization

/-- Private type synonym equipping an `R`-module `M` with the zero Lie bracket so the universal
property of `FreeLieAlgebra` can target `X →₀ R` directly. -/
private def ZeroBracket (M : Type*) := M

private instance {M : Type*} [AddCommGroup M] : AddCommGroup (ZeroBracket M) :=
  inferInstanceAs (AddCommGroup M)

private instance {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    Module R (ZeroBracket M) :=
  inferInstanceAs (Module R M)

private instance {M : Type*} [AddCommGroup M] : LieRing (ZeroBracket M) where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := by simp
  leibniz_lie _ _ _ := by simp

private instance {M : Type*} [AddCommGroup M] : IsLieAbelian (ZeroBracket M) where
  trivial _ _ := rfl

private instance {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    LieAlgebra R (ZeroBracket M) where
  lie_smul _ _ _ := by simp [trivial_lie_zero]

private def toZeroBracket (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    M ≃ₗ[R] ZeroBracket M :=
  LinearEquiv.refl R M

variable (R X : Type*) [CommRing R]

/-- Forward `R`-linear map `Abelianization R (FreeLieAlgebra R X) →ₗ[R] (X →₀ R)` sending the
class of `FreeLieAlgebra.of R x` to `Finsupp.single x 1`. -/
private noncomputable def abelianizationToFinsupp :
    LieAlgebra.Abelianization R (FreeLieAlgebra R X) →ₗ[R] (X →₀ R) :=
  (toZeroBracket R (X →₀ R)).symm.toLinearMap.comp
    (LieAlgebra.Abelianization.toLinearMapEquiv R (FreeLieAlgebra R X) (ZeroBracket (X →₀ R))
      (FreeLieAlgebra.lift R fun x ↦ toZeroBracket R (X →₀ R) (Finsupp.single x 1)))

/-- Inverse `R`-linear map `(X →₀ R) →ₗ[R] Abelianization R (FreeLieAlgebra R X)` sending
`Finsupp.single x r` to `r • mk (of R x)`. -/
private noncomputable def finsuppToAbelianization :
    (X →₀ R) →ₗ[R] LieAlgebra.Abelianization R (FreeLieAlgebra R X) :=
  Finsupp.lsum R fun x ↦ LinearMap.toSpanSingleton R _
    (LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) (FreeLieAlgebra.of R x))

@[simp]
private theorem abelianizationToFinsupp_mk_of (x : X) :
    abelianizationToFinsupp R X
      (LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) (FreeLieAlgebra.of R x)) =
      Finsupp.single x 1 := by
  simp [abelianizationToFinsupp]

@[simp]
private theorem finsuppToAbelianization_single (x : X) (r : R) :
    finsuppToAbelianization R X (Finsupp.single x r) =
      r • LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) (FreeLieAlgebra.of R x) := by
  simp [finsuppToAbelianization]

/-- The abelianization of the free `R`-Lie algebra `FreeLieAlgebra R X` on `X` is canonically
isomorphic as an `R`-module to the free `R`-module `X →₀ R` of finitely supported functions on `X`,
identifying the class of each generator `FreeLieAlgebra.of R x` with `Finsupp.single x 1`. -/
noncomputable def abelianizationLinearEquiv :
    LieAlgebra.Abelianization R (FreeLieAlgebra R X) ≃ₗ[R] (X →₀ R) :=
  LinearEquiv.ofLinearMap (abelianizationToFinsupp R X) (finsuppToAbelianization R X)
    (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by simp)
    (LieAlgebra.Abelianization.linearMap_ext fun u ↦ by
      have hu :
          u ∈ LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (Set.range (FreeLieAlgebra.of R)) := by
        rw [TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top]
        exact LieSubalgebra.mem_top u
      induction hu using LieSubalgebra.lieSpan_induction with
      | mem w hw =>
        obtain ⟨x, rfl⟩ := hw
        simp
      | zero => simp
      | add v₁ v₂ _ _ hv₁ hv₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hv₁ hv₂ ⊢
        rw [map_add, map_add, map_add, hv₁, hv₂]
      | smul r v _ hv =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hv ⊢
        rw [map_smul, map_smul, map_smul, hv]
      | lie v₁ v₂ _ _ _ _ =>
        simp only [LieAlgebra.Abelianization.mk_lie, map_zero])

variable {R X}

/-- `FreeLieAlgebra.abelianizationLinearEquiv` sends the class of `of R x` to
`Finsupp.single x 1`. -/
@[simp, grind =]
theorem abelianizationLinearEquiv_mk_of (x : X) :
    abelianizationLinearEquiv R X
      (LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) (FreeLieAlgebra.of R x)) =
      Finsupp.single x 1 :=
  abelianizationToFinsupp_mk_of R X x

/-- The inverse of `FreeLieAlgebra.abelianizationLinearEquiv` sends `Finsupp.single x r` to
`r • mk (of R x)`. -/
@[simp, grind =]
theorem abelianizationLinearEquiv_symm_single (x : X) (r : R) :
    (abelianizationLinearEquiv R X).symm (Finsupp.single x r) =
      r • LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) (FreeLieAlgebra.of R x) :=
  finsuppToAbelianization_single R X x r

end Abelianization

end FreeLieAlgebra

/-! ### Domain-authentic non-abelian witnesses: Heisenberg Lie algebra and `𝔰𝔩₂` -/

namespace TauCeti

section Heisenberg

variable (R : Type*) [CommRing R]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The underlying `R`-submodule of the first derived ideal of the `3`-dimensional Heisenberg Lie
algebra `TauCeti.heisenberg R` is the central line `R ∙ TauCeti.heisenbergZ R`. -/
theorem derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ :
    (LieAlgebra.derivedSeries R (heisenberg R) 1).toSubmodule = R ∙ heisenbergZ R := by
  have hEq : LieAlgebra.derivedSeries R (heisenberg R) 1 =
      LieModule.lowerCentralSeries R (heisenberg R) (heisenberg R) 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
  rw [hEq, lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ]

/-- Superdiagonal coordinate projection `heisenberg R →ₗ⁅R⁆ R × R` sending `A` to
`(A 0 1, A 1 2)`. -/
private def heisenbergSuperdiagHom : heisenberg R →ₗ⁅R⁆ R × R where
  toFun A := ((A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' {A B} := by
    rw [lie_eq_smul_heisenbergZ, trivial_lie_zero]
    ext <;> simp

/-- The abelianization of the `3`-dimensional Heisenberg Lie algebra `TauCeti.heisenberg R` is
canonically isomorphic as an `R`-Lie algebra to the abelian Lie algebra `R × R` via the two
superdiagonal coordinates `(A 0 1, A 1 2)`. -/
def heisenbergAbelianizationEquiv :
    LieAlgebra.Abelianization R (heisenberg R) ≃ₗ⁅R⁆ R × R :=
  { LieAlgebra.Abelianization.lift (heisenbergSuperdiagHom R) with
    invFun := fun p ↦
      LieAlgebra.Abelianization.mk R (heisenberg R) (p.1 • heisenbergX R + p.2 • heisenbergY R)
    left_inv := fun q ↦ by
      obtain ⟨A, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R (heisenberg R) q
      dsimp only
      rw [LieHom.toFun_eq_coe, LieAlgebra.Abelianization.lift_mk,
        LieAlgebra.Abelianization.mk_eq_mk_iff, ← LieSubmodule.mem_toSubmodule,
        derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
        Submodule.mem_span_singleton]
      refine ⟨-(A : Matrix (Fin 3) (Fin 3) R) 0 2, ?_⟩
      have hA := eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A
      change (-((A : Matrix (Fin 3) (Fin 3) R) 0 2)) • heisenbergZ R =
        ((A : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergX R +
          (A : Matrix (Fin 3) (Fin 3) R) 1 2 • heisenbergY R) - A
      rw [neg_smul, eq_sub_iff_add_eq, neg_add_eq_iff_eq_add, add_comm]
      exact hA
    right_inv := fun ⟨a, b⟩ ↦ by
      rw [LieHom.toFun_eq_coe, LieAlgebra.Abelianization.lift_mk]
      ext <;> simp [heisenbergSuperdiagHom] }

/-- The `R`-linear equivalence `Abelianization R (heisenberg R) ≃ₗ[R] R × R` underlying
`TauCeti.heisenbergAbelianizationEquiv`. -/
def heisenbergAbelianizationLinearEquiv :
    LieAlgebra.Abelianization R (heisenberg R) ≃ₗ[R] R × R :=
  (heisenbergAbelianizationEquiv R).toLinearEquiv

variable {R}

@[simp, grind =]
theorem heisenbergAbelianizationEquiv_mk (A : heisenberg R) :
    heisenbergAbelianizationEquiv R (LieAlgebra.Abelianization.mk R (heisenberg R) A) =
      ((A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2) := by
  change LieAlgebra.Abelianization.lift (heisenbergSuperdiagHom R)
      (LieAlgebra.Abelianization.mk R (heisenberg R) A) = _
  rw [LieAlgebra.Abelianization.lift_mk]
  rfl

@[simp, grind =]
theorem heisenbergAbelianizationEquiv_symm_apply (p : R × R) :
    (heisenbergAbelianizationEquiv R).symm p =
      LieAlgebra.Abelianization.mk R (heisenberg R)
        (p.1 • heisenbergX R + p.2 • heisenbergY R) := by rfl

@[simp, grind =]
theorem heisenbergAbelianizationLinearEquiv_mk (A : heisenberg R) :
    heisenbergAbelianizationLinearEquiv R (LieAlgebra.Abelianization.mk R (heisenberg R) A) =
      ((A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2) :=
  heisenbergAbelianizationEquiv_mk A

@[simp, grind =]
theorem heisenbergAbelianizationLinearEquiv_symm_apply (p : R × R) :
    (heisenbergAbelianizationLinearEquiv R).symm p =
      LieAlgebra.Abelianization.mk R (heisenberg R)
        (p.1 • heisenbergX R + p.2 • heisenbergY R) := by rfl

variable (R)

/-- Over a nontrivial commutative ring `R`, the abelianization of `TauCeti.heisenberg R` is
nontrivial. -/
instance nontrivial_abelianization_heisenberg [Nontrivial R] :
    Nontrivial (LieAlgebra.Abelianization R (heisenberg R)) :=
  (heisenbergAbelianizationLinearEquiv R).toEquiv.nontrivial

/-- Over a nontrivial commutative ring `R`, the Heisenberg Lie algebra is not perfect:
`derivedSeries R (heisenberg R) 1 ≠ ⊤`. -/
theorem derivedSeries_heisenberg_one_ne_top [Nontrivial R] :
    LieAlgebra.derivedSeries R (heisenberg R) 1 ≠ ⊤ := by
  intro htop
  exact not_subsingleton (LieAlgebra.Abelianization R (heisenberg R))
    ((LieAlgebra.Abelianization.subsingleton_iff R (heisenberg R)).mpr htop)

/-- Over a nontrivial commutative ring `R`, the abelianization projection
`Abelianization.mk R (heisenberg R)` is not injective. -/
theorem not_injective_abelianization_mk_heisenberg [Nontrivial R] :
    ¬ Function.Injective (LieAlgebra.Abelianization.mk R (heisenberg R)) := by
  rw [LieAlgebra.Abelianization.mk_injective_iff]
  exact not_isLieAbelian_heisenberg R

end Heisenberg

end TauCeti

namespace LieAlgebra.SpecialLinear

section SlFinTwo

variable {R : Type*} [CommRing R]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- When `2` is a unit in `R`, the special linear Lie algebra `sl (Fin 2) R` is perfect:
`LieAlgebra.derivedSeries R (sl (Fin 2) R) 1 = ⊤`. -/
theorem derivedSeries_sl_fin_two_eq_top (h2 : IsUnit (2 : R)) :
    LieAlgebra.derivedSeries R (sl (Fin 2) R) 1 = ⊤ := by
  obtain ⟨u, hu⟩ := h2
  have hb2 : TauCeti.slFinTwoBasis R 2 ∈ LieAlgebra.derivedSeries R (sl (Fin 2) R) 1 := by
    rw [← TauCeti.lie_slFinTwoBasis_zero_one]
    exact LieAlgebra.lie_mem_derivedSeries_one _ _
  have hb0 : TauCeti.slFinTwoBasis R 0 ∈ LieAlgebra.derivedSeries R (sl (Fin 2) R) 1 := by
    have h20 : (2 : R) • TauCeti.slFinTwoBasis R 0 ∈
        LieAlgebra.derivedSeries R (sl (Fin 2) R) 1 := by
      rw [← TauCeti.lie_slFinTwoBasis_two_zero]
      exact LieAlgebra.lie_mem_derivedSeries_one _ _
    have hu0 := (LieAlgebra.derivedSeries R (sl (Fin 2) R) 1).smul_mem (↑u⁻¹ : R) h20
    rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at hu0
  have hb1 : TauCeti.slFinTwoBasis R 1 ∈ LieAlgebra.derivedSeries R (sl (Fin 2) R) 1 := by
    have h21 : -((2 : R) • TauCeti.slFinTwoBasis R 1) ∈
        LieAlgebra.derivedSeries R (sl (Fin 2) R) 1 := by
      rw [← TauCeti.lie_slFinTwoBasis_two_one]
      exact LieAlgebra.lie_mem_derivedSeries_one _ _
    have h21' : (2 : R) • TauCeti.slFinTwoBasis R 1 ∈
        LieAlgebra.derivedSeries R (sl (Fin 2) R) 1 := by
      simpa using (LieAlgebra.derivedSeries R (sl (Fin 2) R) 1).neg_mem h21
    have hu1 := (LieAlgebra.derivedSeries R (sl (Fin 2) R) 1).smul_mem (↑u⁻¹ : R) h21'
    rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at hu1
  refine eq_top_iff.mpr fun A _ ↦ ?_
  rw [← (TauCeti.slFinTwoBasis R).sum_repr A]
  refine (LieAlgebra.derivedSeries R (sl (Fin 2) R) 1).sum_mem
    fun i _ ↦ (LieAlgebra.derivedSeries R (sl (Fin 2) R) 1).smul_mem _ ?_
  fin_cases i
  · exact hb0
  · exact hb1
  · exact hb2

/-- When `2` is a unit in `R`, the abelianization of `sl (Fin 2) R` is subsingleton. -/
theorem subsingleton_abelianization_sl_fin_two (h2 : IsUnit (2 : R)) :
    Subsingleton (LieAlgebra.Abelianization R (sl (Fin 2) R)) :=
  (LieAlgebra.Abelianization.subsingleton_iff R (sl (Fin 2) R)).mpr
    (derivedSeries_sl_fin_two_eq_top h2)

variable (R) in
/-- Over a nontrivial commutative ring `R`, the special linear Lie algebra `sl (Fin 2) R` is
nontrivial. -/
instance nontrivial_sl_fin_two [Nontrivial R] : Nontrivial (sl (Fin 2) R) :=
  ⟨⟨singleSubSingle 0 1 (1 : R), 0, TauCeti.singleSubSingle_ne_zero zero_ne_one one_ne_zero⟩⟩

end SlFinTwo

end LieAlgebra.SpecialLinear
