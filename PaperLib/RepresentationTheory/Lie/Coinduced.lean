module

public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.DirectSum
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.LieIdeal
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension

import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
import PaperLib.Algebra.Lie.OuterDerivation.Complete
import TauCeti.Algebra.Lie.UniversalEnveloping.Dual
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Coinvariants, Scalar Restriction, and Enveloping Coinduced Lie Modules

Universal coinvariant, coinduction, and balanced-induction adjunctions for Lie modules over a
commutative ring `R`, with separation witnesses on `TauCeti.LieAlgebra.AffineLine`:

1. **Coinvariants**: `derivedSubmodule`, `Coinvariants`, `homEquiv`, functoriality, augmentation
   ideal identity, contragredient duality `dualEquivMaxTriv`, `prodEquiv`, `directSumEquiv`.
2. **Coinduction and duality**: diamond-free `RestrictScalars`, `Coinduced`, `coinducedCounit`,
   `coinducedEquiv`, functoriality, `coinducedIdEquiv`, `coinducedCompEquiv`, balanced `Induced`,
   and contragredient `dualInducedEquivCoinducedDual`.
3. **Witnesses on `AffineLine K`**: `center = ⊥` versus rank-`1` coinvariants (separated over `ℚ`),
   and PBW functional `dilationCoordCoinduced` with nontrivial `AffineLine K`-action.

## Main declarations

* `LieModule.derivedSubmodule`, `LieModule.Coinvariants`, `Coinvariants.mk`, `Coinvariants.lift`,
  `Coinvariants.toLinearMapEquiv`, `Coinvariants.homEquiv`, `Coinvariants.equivOfIsTrivial`,
  `Coinvariants.map`, `Coinvariants.congr`, `lieSubmoduleOrderIsoAsModule_derivedSubmodule`,
  `Coinvariants.dualEquivMaxTriv`, `Coinvariants.prodEquiv`, `Coinvariants.directSumEquiv`.
* `LieHom.RestrictScalars`, `LieHom.toRestrictScalars`, `LieHom.coinducedSubmodule`,
  `LieHom.Coinduced`, `LieHom.coinducedCounit`, `LieHom.coinducedEquiv`, `LieHom.coinducedMap`,
  `LieHom.coinducedCongr`, `LieHom.coinducedIdEquiv`, `LieHom.coinducedCompEquiv`,
  `LieHom.Induced`, `LieHom.inducedTmul`, `LieHom.dualInducedEquivCoinducedDual`,
  `LieSubalgebra.dualInducedEquivCoinducedDual`.
* `AffineLine.maxTrivSubmodule_self_eq_bot`, `AffineLine.derivedSubmodule_self_eq_translationIdeal`,
  `AffineLine.coinvariantsLinearEquiv`, `AffineLine.dilationCoordCoinduced`,
  `AffineLine.lie_dilation_dilationCoordCoinduced_ne_zero`.
-/

public section

open scoped DirectSum Pointwise
open UniversalEnvelopingAlgebra (ι antipode antipode_ι antipode_mul_antidistrib antipode_antipode
  representation_dual_apply)
open TauCeti.UniversalEnvelopingAlgebra (representation representation_ι_apply map_representation
  induction_ι asModule asModule_smul_def asModule_ι_smul isScalarTower_asModule
  lieSubmoduleOrderIsoAsModule lieSubmoduleOrderIsoAsModule_def asLieRingModule asLieModule
  asLieRingModule_bracket mul_sub_mul_eq_map_ι_lie augmentation_toIdeal_eq_span_range_ι)
local notation "UEA" => _root_.UniversalEnvelopingAlgebra

namespace PUnit
/-- The zero Lie ring structure on `PUnit`. -/
instance instLieRing : LieRing PUnit where
  bracket _ _ := 0; add_lie _ _ _ := rfl; lie_add _ _ _ := rfl
  lie_self _ := rfl; leibniz_lie _ _ _ := rfl

/-- The zero Lie algebra structure on `PUnit` over any commutative ring. -/
instance instLieAlgebra (R : Type*) [CommRing R] : LieAlgebra R PUnit where lie_smul _ _ _ := rfl

/-- The trivial Lie ring module action of `PUnit` on any additive commutative group. -/
instance (priority := low) instLieRingModule (M : Type*) [AddCommGroup M] :
    LieRingModule PUnit M where
  bracket _ _ := 0; add_lie _ _ _ := (zero_add 0).symm
  lie_add _ _ _ := (zero_add 0).symm; leibniz_lie _ _ _ := (zero_add 0).symm

/-- The trivial Lie module action of `PUnit` on any module over a commutative ring. -/
instance (priority := low) instLieModule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    LieModule R PUnit M where
  smul_lie _ _ _ := (smul_zero _).symm; lie_smul _ _ _ := (smul_zero _).symm
end PUnit
namespace LieModule
section DerivedRingModule
variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]
/-- The derived (commutator) Lie submodule `⁅⊤, ⊤⁆ ≤ M`, equal to `lowerCentralSeries R L M 1`. -/
@[expose] def derivedSubmodule : LieSubmodule R L M :=
  ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆

/-- Explicit ideal-bracket definition of `LieModule.derivedSubmodule`. -/
theorem derivedSubmodule_def :
    derivedSubmodule R L M = ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ := rfl

/-- `LieModule.derivedSubmodule` coincides with `LieModule.lowerCentralSeries R L M 1`. -/
theorem derivedSubmodule_eq_lowerCentralSeries_one :
    derivedSubmodule R L M = lowerCentralSeries R L M 1 := rfl
variable {R L M}
/-- Every Lie bracket `⁅x, m⁆` belongs to `LieModule.derivedSubmodule R L M`. -/
@[simp, grind ←] theorem lie_mem_derivedSubmodule (x : L) (m : M) :
    ⁅x, m⁆ ∈ derivedSubmodule R L M :=
  LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top m)

/-- `derivedSubmodule R L M ≤ S` iff `S` contains all brackets `⁅x, m⁆`. -/
@[simp, grind =] theorem derivedSubmodule_le_iff {S : LieSubmodule R L M} :
    derivedSubmodule R L M ≤ S ↔ ∀ (x : L) (m : M), ⁅x, m⁆ ∈ S := by
  rw [derivedSubmodule_def, LieSubmodule.lie_le_iff]; simp

/-- The derived Lie submodule vanishes if and only if the `L`-action on `M` is trivial. -/
@[simp, grind =] theorem derivedSubmodule_eq_bot_iff : derivedSubmodule R L M = ⊥ ↔ IsTrivial L M :=
  (trivial_iff_lower_central_eq_bot R L M).symm

/-- Any `L`-equivariant map carries `derivedSubmodule R L M` into `derivedSubmodule R L N`. -/
theorem map_derivedSubmodule_le {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N]
    (φ : M →ₗ⁅R,L⁆ N) : (derivedSubmodule R L M).map φ ≤ derivedSubmodule R L N := by
  rw [LieSubmodule.map_le_iff_le_comap, derivedSubmodule_le_iff]
  exact fun x m ↦ by rw [LieSubmodule.mem_comap, φ.map_lie]; exact lie_mem_derivedSubmodule x (φ m)
end DerivedRingModule
section DerivedModule
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
/-- The underlying `R`-submodule of `derivedSubmodule R L M` is spanned by all brackets `⁅x, m⁆`. -/
theorem derivedSubmodule_toSubmodule : (derivedSubmodule R L M).toSubmodule =
    Submodule.span R {z : M | ∃ x : L, ∃ m : M, ⁅x, m⁆ = z} := by
  rw [derivedSubmodule_def, LieSubmodule.lieIdeal_oper_eq_linear_span']; simp

/-- Under `asModule`, `derivedSubmodule` maps to `(HopfIdeal.augmentation R (U(L))).toIdeal • ⊤`. -/
theorem lieSubmoduleOrderIsoAsModule_derivedSubmodule :
    let _ : Module (UEA R L) M := asModule R L M
    lieSubmoduleOrderIsoAsModule R L M (derivedSubmodule R L M) =
      (TauCeti.HopfIdeal.augmentation R (UEA R L)).toIdeal • ⊤ := by
  let _ : Module (UEA R L) M := asModule R L M; let _ := isScalarTower_asModule R L M
  rw [derivedSubmodule_def, lieSubmoduleOrderIsoAsModule_def,
    LieIdeal.lieSubmoduleOrderIso_lie_eq_envelopingIdeal_smul, LieIdeal.envelopingIdeal_top,
    augmentation_toIdeal_eq_span_range_ι, OrderIso.map_top]
end DerivedModule
section CoinvariantsSection
variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
/-- The coinvariant Lie module `M_L = M ⧸ derivedSubmodule R L M`. -/
@[expose] def Coinvariants : Type _ := M ⧸ derivedSubmodule R L M
namespace Coinvariants
/-- Additive group structure on `Coinvariants R L M`. -/
instance instAddCommGroup : AddCommGroup (Coinvariants R L M) :=
  inferInstanceAs (AddCommGroup (M ⧸ derivedSubmodule R L M))

/-- `R`-module structure on `Coinvariants R L M`. -/
instance instModule : Module R (Coinvariants R L M) :=
  inferInstanceAs (Module R (M ⧸ derivedSubmodule R L M))

/-- Quotient `LieRingModule` structure on `Coinvariants R L M`. -/
instance instLieRingModule : LieRingModule L (Coinvariants R L M) :=
  inferInstanceAs (LieRingModule L (M ⧸ derivedSubmodule R L M))

/-- Quotient `LieModule` structure on `Coinvariants R L M`. -/
instance instLieModule : LieModule R L (Coinvariants R L M) :=
  inferInstanceAs (LieModule R L (M ⧸ derivedSubmodule R L M))

/-- The canonical surjective `L`-equivariant quotient map `M →ₗ⁅R,L⁆ Coinvariants R L M`. -/
@[expose] def mk : M →ₗ⁅R,L⁆ Coinvariants R L M :=
  LieSubmodule.Quotient.mk' (derivedSubmodule R L M)

/-- `Coinvariants.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R L M) := LieSubmodule.Quotient.surjective_mk' _

/-- The kernel of `Coinvariants.mk` is `derivedSubmodule R L M`. -/
@[simp] theorem ker_mk : (mk R L M).ker = derivedSubmodule R L M := LieSubmodule.Quotient.mk'_ker _
variable {R L M}
/-- `mk R L M m = 0` iff `m ∈ derivedSubmodule R L M`. -/
@[simp, grind =] theorem mk_eq_zero_iff {m : M} : mk R L M m = 0 ↔ m ∈ derivedSubmodule R L M :=
  LieSubmodule.Quotient.mk_eq_zero (N := derivedSubmodule R L M)

/-- Every Lie bracket vanishes in `Coinvariants R L M`. -/
@[grind =] theorem mk_lie (x : L) (m : M) : mk R L M ⁅x, m⁆ = 0 :=
  mk_eq_zero_iff.mpr (lie_mem_derivedSubmodule x m)

/-- The Lie algebra `L` acts trivially on `Coinvariants R L M`. -/
instance instIsTrivial : IsTrivial L (Coinvariants R L M) where
  trivial x q := by obtain ⟨m, rfl⟩ := mk_surjective R L M q; rw [← (mk R L M).map_lie, mk_lie]

/-- Extensionality for Lie module morphisms out of `Coinvariants R L M`. -/
@[ext] theorem hom_ext {P : Type*} [AddCommGroup P] [Module R P] [LieRingModule L P]
    {f g : Coinvariants R L M →ₗ⁅R,L⁆ P} (h : ∀ m, f (mk R L M m) = g (mk R L M m)) : f = g :=
  LieModuleHom.ext fun q ↦ by obtain ⟨m, rfl⟩ := mk_surjective R L M q; exact h m

/-- Extensionality for `R`-linear maps out of `Coinvariants R L M`. -/
@[ext] theorem linearMap_ext {P : Type*} [AddCommGroup P] [Module R P]
    {f g : Coinvariants R L M →ₗ[R] P} (h : ∀ m, f (mk R L M m) = g (mk R L M m)) : f = g :=
  LinearMap.ext fun q ↦ by obtain ⟨m, rfl⟩ := mk_surjective R L M q; exact h m
section Universal
variable {P : Type*} [AddCommGroup P] [Module R P]
/-- Descend an `R`-linear map vanishing on all brackets `⁅x, m⁆` to `Coinvariants R L M`. -/
@[expose] def liftLinear (f : M →ₗ[R] P) (hf : ∀ (x : L) (m : M), f ⁅x, m⁆ = 0) :
    Coinvariants R L M →ₗ[R] P := (derivedSubmodule R L M).toSubmodule.liftQ f <| by
  rw [derivedSubmodule_toSubmodule, Submodule.span_le]; rintro _ ⟨x, m, rfl⟩; exact hf x m

/-- Evaluation of `Coinvariants.liftLinear` on `mk`. -/
@[simp, grind =] theorem liftLinear_mk (f : M →ₗ[R] P) (hf : ∀ (x : L) (m : M), f ⁅x, m⁆ = 0)
    (m : M) : liftLinear f hf (mk R L M m) = f m := rfl
variable [LieRingModule L P] [IsTrivial L P]
/-- Universal left-adjoint descent of `f : M →ₗ⁅R,L⁆ P` to `Coinvariants R L M` for trivial `P`. -/
@[expose] def lift (f : M →ₗ⁅R,L⁆ P) : Coinvariants R L M →ₗ⁅R,L⁆ P where
  toLinearMap := liftLinear f.toLinearMap fun x m ↦ by
    rw [LieModuleHom.coe_toLinearMap, f.map_lie, trivial_lie_zero]
  map_lie' := by simp [trivial_lie_zero]

/-- Evaluation of `Coinvariants.lift` on `mk`. -/
@[simp, grind =] theorem lift_mk (f : M →ₗ⁅R,L⁆ P) (m : M) : lift f (mk R L M m) = f m := rfl

/-- `Coinvariants.lift f` composed with `Coinvariants.mk` recovers `f`. -/
@[simp] theorem lift_comp_mk (f : M →ₗ⁅R,L⁆ P) : (lift f).comp (mk R L M) = f := by ext; rfl
variable (R L M P) [LieModule R L P]
/-- `L`-equivariant maps out of `Coinvariants R L M` into trivial `P` match `R`-linear maps. -/
@[expose] def toLinearMapEquiv :
    (Coinvariants R L M →ₗ⁅R,L⁆ P) ≃ₗ[R] (Coinvariants R L M →ₗ[R] P) where
  toFun g := g.toLinearMap; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun h := { toLinearMap := h, map_lie' := by simp [trivial_lie_zero] }
  left_inv _ := rfl; right_inv _ := rfl

/-- Forward evaluation of `Coinvariants.toLinearMapEquiv`. -/
@[simp] theorem toLinearMapEquiv_apply (g : Coinvariants R L M →ₗ⁅R,L⁆ P) :
    toLinearMapEquiv R L M P g = g.toLinearMap := rfl

/-- Inverse evaluation of `Coinvariants.toLinearMapEquiv`. -/
@[simp] theorem toLinearMapEquiv_symm_apply (h : Coinvariants R L M →ₗ[R] P) (q) :
    (toLinearMapEquiv R L M P).symm h q = h q := rfl

/-- Left-adjoint universal property: `(Coinvariants R L M →ₗ⁅R,L⁆ P) ≃ₗ[R] (M →ₗ⁅R,L⁆ P)`. -/
@[expose] def homEquiv : (Coinvariants R L M →ₗ⁅R,L⁆ P) ≃ₗ[R] (M →ₗ⁅R,L⁆ P) where
  toFun g := g.comp (mk R L M); map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := lift; left_inv _ := hom_ext fun _ ↦ rfl; right_inv := lift_comp_mk

/-- Forward evaluation of `Coinvariants.homEquiv`. -/
@[simp] theorem homEquiv_apply (g : Coinvariants R L M →ₗ⁅R,L⁆ P) :
    homEquiv R L M P g = g.comp (mk R L M) := rfl

/-- Inverse evaluation of `Coinvariants.homEquiv`. -/
@[simp] theorem homEquiv_symm_apply (f : M →ₗ⁅R,L⁆ P) : (homEquiv R L M P).symm f = lift f := rfl

/-- When `M` carries a trivial `L`-action, `Coinvariants.mk` is an isomorphism of Lie modules. -/
@[expose] def equivOfIsTrivial [IsTrivial L M] : M ≃ₗ⁅R,L⁆ Coinvariants R L M where
  toLieModuleHom := mk R L M; invFun := lift LieModuleHom.id; left_inv _ := rfl
  right_inv q := by obtain ⟨m, rfl⟩ := mk_surjective R L M q; rfl

/-- Forward evaluation of `Coinvariants.equivOfIsTrivial`. -/
@[simp] theorem equivOfIsTrivial_apply [IsTrivial L M] (m : M) :
    equivOfIsTrivial R L M m = mk R L M m := rfl

/-- Inverse evaluation of `Coinvariants.equivOfIsTrivial` on `mk`. -/
@[simp] theorem equivOfIsTrivial_symm_mk [IsTrivial L M] (m : M) :
    (equivOfIsTrivial R L M).symm (mk R L M m) = m := rfl
end Universal
section Functoriality
variable {N P : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
/-- Functorial pushforward on `Coinvariants` along `φ : M →ₗ⁅R,L⁆ N`. -/
@[expose] def map (φ : M →ₗ⁅R,L⁆ N) : Coinvariants R L M →ₗ⁅R,L⁆ Coinvariants R L N :=
  lift ((mk R L N).comp φ)

/-- `Coinvariants.map φ` sends `mk R L M m` to `mk R L N (φ m)`. -/
@[simp, grind =] theorem map_mk (φ : M →ₗ⁅R,L⁆ N) (m : M) :
    map φ (mk R L M m) = mk R L N (φ m) := rfl

/-- Uniqueness of `Coinvariants.map φ` from its action on `Coinvariants.mk`. -/
theorem eq_map {φ : M →ₗ⁅R,L⁆ N} {ψ : Coinvariants R L M →ₗ⁅R,L⁆ Coinvariants R L N}
    (h : ∀ m, ψ (mk R L M m) = mk R L N (φ m)) : ψ = map φ := hom_ext h

/-- `Coinvariants.map` preserves the identity morphism. -/
@[simp] theorem map_id : map (LieModuleHom.id : M →ₗ⁅R,L⁆ M) = LieModuleHom.id :=
  hom_ext fun _ ↦ rfl

/-- `Coinvariants.map` preserves composition of morphisms. -/
@[simp] theorem map_comp (ψ : N →ₗ⁅R,L⁆ P) (φ : M →ₗ⁅R,L⁆ N) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := hom_ext fun _ ↦ rfl

/-- Right exactness on surjections: `Coinvariants.map` preserves surjectivity. -/
theorem map_surjective {φ : M →ₗ⁅R,L⁆ N} (hφ : Function.Surjective φ) :
    Function.Surjective (map φ) := fun q ↦ by
  obtain ⟨n, rfl⟩ := mk_surjective R L N q; obtain ⟨m, rfl⟩ := hφ n; exact ⟨mk R L M m, rfl⟩

/-- Transport `Coinvariants` across a Lie module equivalence. -/
@[expose] def congr (e : M ≃ₗ⁅R,L⁆ N) : Coinvariants R L M ≃ₗ⁅R,L⁆ Coinvariants R L N where
  toLieModuleHom := map e.toLieModuleHom; invFun := map e.symm.toLieModuleHom
  left_inv q := by obtain ⟨m, rfl⟩ := mk_surjective R L M q; simp [map_mk]
  right_inv q := by obtain ⟨n, rfl⟩ := mk_surjective R L N q; simp [map_mk]

/-- Forward evaluation of `Coinvariants.congr` on `mk`. -/
@[simp] theorem congr_mk (e : M ≃ₗ⁅R,L⁆ N) (m : M) : congr e (mk R L M m) = mk R L N (e m) := rfl

/-- Symmetry of `Coinvariants.congr`. -/
@[simp] theorem congr_symm (e : M ≃ₗ⁅R,L⁆ N) : (congr e).symm = congr e.symm := rfl
end Functoriality
section Duality
variable (R L M)
/-- Contragredient coinvariant--invariant duality `Dual R (Coinvariants R L M) ≃ₗ[R] (M^*)^L`. -/
@[expose] def dualEquivMaxTriv :
    Module.Dual R (Coinvariants R L M) ≃ₗ[R] maxTrivSubmodule R L (Module.Dual R M) where
  toFun μ := ⟨μ.comp (mk R L M).toLinearMap, fun x ↦ LinearMap.ext fun m ↦ by
    simp [Module.Dual.lie_apply, trivial_lie_zero]⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun φ := liftLinear φ.1 fun x m ↦ by
    simpa [Module.Dual.lie_apply] using LinearMap.congr_fun (φ.2 x) m
  left_inv _ := linearMap_ext fun _ ↦ rfl; right_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl

/-- Forward evaluation of `Coinvariants.dualEquivMaxTriv`. -/
@[simp] theorem dualEquivMaxTriv_apply (μ : Module.Dual R (Coinvariants R L M)) (m : M) :
    (dualEquivMaxTriv R L M μ : Module.Dual R M) m = μ (mk R L M m) := rfl

/-- Inverse evaluation of `Coinvariants.dualEquivMaxTriv` on `mk`. -/
@[simp] theorem dualEquivMaxTriv_symm_apply (φ : maxTrivSubmodule R L (Module.Dual R M)) (m : M) :
    (dualEquivMaxTriv R L M).symm φ (mk R L M m) = (φ : Module.Dual R M) m := rfl
end Duality
section Additivity
open TauCeti.LieModuleHom (fst snd inl inr prod)
variable (R L)
variable (M₁ M₂ : Type*) [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
/-- Binary products commute with coinvariants. -/
@[expose] def prodEquiv :
    Coinvariants R L (M₁ × M₂) ≃ₗ⁅R,L⁆ Coinvariants R L M₁ × Coinvariants R L M₂ where
  toLieModuleHom := prod (map (fst R L M₁ M₂)) (map (snd R L M₁ M₂))
  invFun q := map (inl R L M₁ M₂) q.1 + map (inr R L M₁ M₂) q.2
  left_inv q := by
    obtain ⟨⟨m₁, m₂⟩, rfl⟩ := mk_surjective R L (M₁ × M₂) q
    change (fun q : Coinvariants R L M₁ × Coinvariants R L M₂ ↦
      map (inl R L M₁ M₂) q.1 + map (inr R L M₁ M₂) q.2)
      (prod (map (fst R L M₁ M₂)) (map (snd R L M₁ M₂)) (mk R L (M₁ × M₂) (m₁, m₂))) = _
    rw [show prod (map (fst R L M₁ M₂)) (map (snd R L M₁ M₂)) (mk R L (M₁ × M₂) (m₁, m₂)) =
      (mk R L M₁ m₁, mk R L M₂ m₂) by simp [TauCeti.LieModuleHom.prod_apply]]
    dsimp only; rw [map_mk, map_mk, ← map_add]; simp
  right_inv q := by
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨m₁, rfl⟩ := mk_surjective R L M₁ q₁; obtain ⟨m₂, rfl⟩ := mk_surjective R L M₂ q₂
    change prod (map (fst R L M₁ M₂)) (map (snd R L M₁ M₂))
      (map (inl R L M₁ M₂) (mk R L M₁ m₁) + map (inr R L M₁ M₂) (mk R L M₂ m₂)) = _
    rw [map_mk, map_mk, ← map_add]; simp [TauCeti.LieModuleHom.prod_apply]

/-- Forward evaluation of `Coinvariants.prodEquiv` on `mk`. -/
@[simp] theorem prodEquiv_mk (p : M₁ × M₂) :
    prodEquiv R L M₁ M₂ (mk R L (M₁ × M₂) p) = (mk R L M₁ p.1, mk R L M₂ p.2) := by
  change prod (map (fst R L M₁ M₂)) (map (snd R L M₁ M₂)) (mk R L (M₁ × M₂) p) = _
  simp [TauCeti.LieModuleHom.prod_apply]

/-- Inverse evaluation of `Coinvariants.prodEquiv` on `(mk m₁, mk m₂)`. -/
@[simp] theorem prodEquiv_symm_mk (m₁ : M₁) (m₂ : M₂) :
    (prodEquiv R L M₁ M₂).symm (mk R L M₁ m₁, mk R L M₂ m₂) = mk R L (M₁ × M₂) (m₁, m₂) := by
  change map (inl R L M₁ M₂) (mk R L M₁ m₁) + map (inr R L M₁ M₂) (mk R L M₂ m₂) = _
  rw [map_mk, map_mk, ← map_add]; simp
variable {ι : Type*} (F : ι → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
  [∀ i, LieRingModule L (F i)] [∀ i, LieModule R L (F i)]
private theorem lieModuleMap_mk_of [DecidableEq ι] (i : ι) (m : F i) :
    DirectSum.lieModuleMap (fun j ↦ mk R L (F j)) (DirectSum.of F i m) =
      DirectSum.of (fun j ↦ Coinvariants R L (F j)) i (mk R L (F i) m) := by
  ext j; simp only [DirectSum.lieModuleMap_apply]; by_cases hij : i = j
  · subst hij; simp
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij),
      map_zero]

/-- Indexed external direct sums commute with coinvariants. -/
noncomputable def directSumEquiv :
    (⨁ i, Coinvariants R L (F i)) ≃ₗ⁅R,L⁆ Coinvariants R L (⨁ i, F i) := by
  classical
  have htriv : IsTrivial L (⨁ i, Coinvariants R L (F i)) := ⟨fun x m ↦ DFinsupp.ext fun i ↦ by
    rw [DirectSum.lie_module_bracket_apply, trivial_lie_zero, DFinsupp.zero_apply]⟩
  let fwdLin : (⨁ i, Coinvariants R L (F i)) →ₗ[R] Coinvariants R L (⨁ i, F i) :=
    DirectSum.toModule R ι _ fun i ↦ (map (DirectSum.lieModuleOf R ι L F i)).toLinearMap
  let fwd : (⨁ i, Coinvariants R L (F i)) →ₗ⁅R,L⁆ Coinvariants R L (⨁ i, F i) :=
    { toLinearMap := fwdLin, map_lie' := fun {_ _} ↦ by
        change fwdLin _ = _; rw [trivial_lie_zero, map_zero, trivial_lie_zero] }
  let inv : Coinvariants R L (⨁ i, F i) →ₗ⁅R,L⁆ ⨁ i, Coinvariants R L (F i) :=
    lift (DirectSum.lieModuleMap fun i ↦ mk R L (F i))
  refine { toLieModuleHom := fwd, invFun := inv, left_inv := fun z ↦ ?_, right_inv := fun q ↦ ?_ }
  · change inv (fwdLin z) = z
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i q =>
      obtain ⟨m, rfl⟩ := mk_surjective R L (F i) q
      have hfwd : fwdLin (DirectSum.of (fun j ↦ Coinvariants R L (F j)) i (mk R L (F i) m)) =
          mk R L (⨁ j, F j) (DirectSum.of F i m) := by
        rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
        exact map_mk (DirectSum.lieModuleOf R ι L F i) m
      rw [hfwd, show inv (mk R L (⨁ j, F j) (DirectSum.of F i m)) =
        DirectSum.lieModuleMap (fun j ↦ mk R L (F j)) (DirectSum.of F i m) from rfl,
        lieModuleMap_mk_of]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  · obtain ⟨x, rfl⟩ := mk_surjective R L (⨁ i, F i) q
    change fwdLin (inv (mk R L (⨁ i, F i) x)) = mk R L (⨁ i, F i) x
    rw [show inv (mk R L (⨁ i, F i) x) = DirectSum.lieModuleMap (fun i ↦ mk R L (F i)) x from rfl]
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | of i m =>
      rw [lieModuleMap_mk_of, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      exact map_mk (DirectSum.lieModuleOf R ι L F i) m
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Inverse evaluation of `Coinvariants.directSumEquiv` on `mk`. -/
@[simp] theorem directSumEquiv_symm_mk (x : ⨁ i, F i) :
    (directSumEquiv R L F).symm (mk R L (⨁ i, F i) x) =
      DirectSum.lieModuleMap (fun i ↦ mk R L (F i)) x := by rfl

/-- Forward evaluation of `Coinvariants.directSumEquiv` on `DirectSum.of`. -/
@[simp] theorem directSumEquiv_of [DecidableEq ι] (j : ι) (q : Coinvariants R L (F j)) :
    directSumEquiv R L F (DirectSum.of (fun i ↦ Coinvariants R L (F i)) j q) =
      map (DirectSum.lieModuleOf R ι L F j) q := by
  obtain ⟨m, rfl⟩ := mk_surjective R L (F j) q
  rw [← LieModuleEquiv.eq_symm_apply, map_mk, directSumEquiv_symm_mk]
  exact (lieModuleMap_mk_of R L F j m).symm
end Additivity
end Coinvariants
end CoinvariantsSection
end LieModule
namespace LieHom
open TauCeti.UniversalEnvelopingAlgebra (map map_ι map_id)
section RestrictScalars
variable {R H L : Type*} [CommRing R] [LieRing H] [LieAlgebra R H] [LieRing L] [LieAlgebra R L]
/-- Diamond-free synonym equipping an `L`-module `M` with the restricted `H`-action along `f`. -/
@[expose, nolint unusedArguments]
def RestrictScalars : (H →ₗ⁅R⁆ L) → Type _ → Type _ := fun _ M ↦ M
variable (f : H →ₗ⁅R⁆ L) (M : Type*)
/-- Additive group structure on `f.RestrictScalars M`. -/
instance instAddCommGroupRestrictScalars [AddCommGroup M] : AddCommGroup (f.RestrictScalars M) :=
  ‹AddCommGroup M›

/-- `R`-module structure on `f.RestrictScalars M`. -/
instance instModuleRestrictScalars [AddCommGroup M] [Module R M] : Module R (f.RestrictScalars M) :=
  ‹Module R M›

/-- The `R`-linear identification `M ≃ₗ[R] f.RestrictScalars M`. -/
@[expose] def toRestrictScalars [AddCommGroup M] [Module R M] : M ≃ₗ[R] f.RestrictScalars M :=
  .refl R M

/-- Restricted `LieRingModule H` structure `⁅y, m⁆ = ⁅f y, m⁆` on `f.RestrictScalars M`. -/
instance instLieRingModuleRestrictScalars [AddCommGroup M] [LieRingModule L M] :
    LieRingModule H (f.RestrictScalars M) := LieRingModule.compLieHom M f

/-- Restricted `LieModule R H` structure on `f.RestrictScalars M`. -/
instance instLieModuleRestrictScalars [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] : LieModule R H (f.RestrictScalars M) :=
  LieModule.compLieHom M f
variable {M}
/-- Lie bracket on `f.RestrictScalars M` via `f.toRestrictScalars M`. -/
@[simp, grind =] theorem lie_toRestrictScalars [AddCommGroup M] [Module R M] [LieRingModule L M]
    (y : H) (m : M) : ⁅y, f.toRestrictScalars M m⁆ = f.toRestrictScalars M ⁅f y, m⁆ := rfl

/-- Lie bracket on `(f.toRestrictScalars M).symm`. -/
@[simp, grind =] theorem toRestrictScalars_symm_lie [AddCommGroup M] [Module R M]
    [LieRingModule L M] (y : H) (m : f.RestrictScalars M) :
    (f.toRestrictScalars M).symm ⁅y, m⁆ = ⁅f y, (f.toRestrictScalars M).symm m⁆ := rfl

private def restrictScalarsMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] (φ : M₁ →ₗ⁅R,L⁆ M₂) :
    f.RestrictScalars M₁ →ₗ⁅R,H⁆ f.RestrictScalars M₂ where
  toLinearMap := ((f.toRestrictScalars M₂).toLinearMap.comp φ.toLinearMap).comp
    (f.toRestrictScalars M₁).symm.toLinearMap
  map_lie' := by simp [toRestrictScalars_symm_lie, lie_toRestrictScalars]
end RestrictScalars
section Coinduced
variable {R H L : Type*} [CommRing R] [LieRing H] [LieAlgebra R H] [LieRing L] [LieAlgebra R L]
/-- The `R`-submodule of `Hom_R(U(L), N)` cut out by `α (ι(f y) * u) = ⁅y, α u⁆`. -/
@[expose] def coinducedSubmodule (f : H →ₗ⁅R⁆ L) (N : Type*)
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N] :
    Submodule R (UEA R L →ₗ[R] N) where
  carrier := {α | ∀ (y : H) (u : UEA R L), α (ι R (f y) * u) = ⁅y, α u⁆}
  zero_mem' _ _ := by simp
  add_mem' {α₁ α₂} h₁ h₂ y u := by
    change (α₁ + α₂) _ = _; rw [LinearMap.add_apply, h₁ y u, h₂ y u, ← lie_add]; rfl
  smul_mem' c α hα y u := by
    change (c • α) _ = _; rw [LinearMap.smul_apply, hα y u, ← lie_smul]; rfl

/-- Explicit carrier equation for `LieHom.coinducedSubmodule`. -/
theorem coinducedSubmodule_def (f : H →ₗ⁅R⁆ L) (N : Type*)
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N] :
    (f.coinducedSubmodule N : Set (UEA R L →ₗ[R] N)) =
      {α | ∀ (y : H) (u : UEA R L), α (ι R (f y) * u) = ⁅y, α u⁆} := rfl

/-- Membership criterion for `LieHom.coinducedSubmodule`. -/
@[simp, grind =] theorem mem_coinducedSubmodule {f : H →ₗ⁅R⁆ L} {N : Type*}
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N] {α : UEA R L →ₗ[R] N} :
    α ∈ f.coinducedSubmodule N ↔ ∀ (y : H) (u : UEA R L), α (ι R (f y) * u) = ⁅y, α u⁆ := Iff.rfl

/-- `α ∈ f.coinducedSubmodule N` iff `α` is left `U(H)`-equivariant along `U(f)`. -/
theorem mem_coinducedSubmodule_iff_forall_map_mul {f : H →ₗ⁅R⁆ L} {N : Type*}
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N] {α : UEA R L →ₗ[R] N} :
    α ∈ f.coinducedSubmodule N ↔
      ∀ (w : UEA R H) (u : UEA R L), α (map R f w * u) = representation R H N w (α u) := by
  rw [mem_coinducedSubmodule]; refine ⟨fun hα w ↦ ?_, fun hα y u ↦ by
    simpa [map_ι, representation_ι_apply] using hα (ι R y) u⟩
  induction w using induction_ι R H with
  | ι y => intro u; rw [map_ι, representation_ι_apply, hα y u]
  | algebraMap r => intro u; rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      ← Algebra.smul_def, map_smul]
  | add _ _ hw₁ hw₂ => intro u; simp [add_mul, hw₁ u, hw₂ u]
  | mul _ _ hw₁ hw₂ => intro u; rw [_root_.map_mul (map R f), mul_assoc, hw₁, hw₂,
      _root_.map_mul (representation R H N), mul_apply_eq_comp]

/-- The enveloping coinduced Lie `(R, L)`-module `Hom_{U(H)}(U(L), N)` along `f : H →ₗ⁅R⁆ L`. -/
@[expose] def Coinduced (f : H →ₗ⁅R⁆ L) (N : Type*)
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N] : Type _ :=
  ↥(f.coinducedSubmodule N)
section CoinducedAPI
variable (f : H →ₗ⁅R⁆ L) (N : Type*)
  [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
/-- Additive group structure on `f.Coinduced N`. -/
instance instAddCommGroupCoinduced : AddCommGroup (f.Coinduced N) :=
  inferInstanceAs (AddCommGroup ↥(f.coinducedSubmodule N))

/-- `R`-module structure on `f.Coinduced N`. -/
instance instModuleCoinduced : Module R (f.Coinduced N) :=
  inferInstanceAs (Module R ↥(f.coinducedSubmodule N))

/-- Function coercion on `f.Coinduced N`. -/
instance instFunLikeCoinduced : FunLike (f.Coinduced N) (UEA R L) N where
  coe α := ⇑α.val; coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `R`-linear map class instance on `f.Coinduced N`. -/
instance instLinearMapClassCoinduced : LinearMapClass (f.Coinduced N) R (UEA R L) N where
  map_add α := α.val.map_add; map_smulₛₗ α := α.val.map_smul
variable {f N}
/-- Construct an element of `f.Coinduced N` from an `H`-equivariant `R`-linear map. -/
@[expose] def Coinduced.mk (α : UEA R L →ₗ[R] N) (hα : α ∈ f.coinducedSubmodule N) :
    f.Coinduced N := ⟨α, hα⟩

/-- Underlying `R`-linear map `U(L) →ₗ[R] N` of `α : f.Coinduced N`. -/
@[expose] def Coinduced.toLinearMap (α : f.Coinduced N) : UEA R L →ₗ[R] N := α.val

/-- Pointwise extensionality on `f.Coinduced N`. -/
@[ext] theorem Coinduced.ext {α₁ α₂ : f.Coinduced N} (h : ∀ u : UEA R L, α₁ u = α₂ u) : α₁ = α₂ :=
  DFunLike.ext α₁ α₂ h

/-- Evaluation of `Coinduced.mk`. -/
@[simp] theorem Coinduced.mk_apply (α : UEA R L →ₗ[R] N) (hα : α ∈ f.coinducedSubmodule N)
    (u : UEA R L) : Coinduced.mk α hα u = α u := rfl

/-- Evaluation of `Coinduced.toLinearMap`. -/
@[simp] theorem Coinduced.toLinearMap_apply (α : f.Coinduced N) (u) : α.toLinearMap u = α u := rfl

/-- Pointwise zero on `f.Coinduced N`. -/
@[simp] theorem Coinduced.zero_apply (u : UEA R L) : (0 : f.Coinduced N) u = 0 := rfl

/-- Pointwise addition on `f.Coinduced N`. -/
@[simp] theorem Coinduced.add_apply (α₁ α₂ : f.Coinduced N) (u) : (α₁ + α₂) u = α₁ u + α₂ u := rfl

/-- Pointwise scalar multiplication on `f.Coinduced N`. -/
@[simp] theorem Coinduced.smul_apply (c : R) (α : f.Coinduced N) (u) : (c • α) u = c • α u := rfl

/-- Generator equivariance `α (ι(f y) * u) = ⁅y, α u⁆` on `f.Coinduced N`. -/
@[grind =] theorem apply_ι_map_mul (α : f.Coinduced N) (y : H) (u) : α (ι R (f y) * u) = ⁅y, α u⁆ :=
  α.property y u

/-- Full `U(H)`-equivariance `α (U(f)(w) * u) = ρ_N(w)(α u)` on `f.Coinduced N`. -/
theorem apply_map_mul_eq_representation (α : f.Coinduced N) (w : UEA R H) (u : UEA R L) :
    α (map R f w * u) = representation R H N w (α u) :=
  (mem_coinducedSubmodule_iff_forall_map_mul.mp α.property) w u

/-- Right-translation `LieRingModule L` structure `⁅x, α⁆(u) = α(u * ι(x))` on `f.Coinduced N`. -/
instance instLieRingModuleCoinduced : LieRingModule L (f.Coinduced N) where
  bracket x α := Coinduced.mk (α.toLinearMap.comp (LinearMap.mulRight R (ι R x)))
    (mem_coinducedSubmodule.mpr fun y u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Coinduced.toLinearMap_apply,
        mul_assoc, apply_ι_map_mul])
  add_lie x y α := Coinduced.ext fun u ↦ by
    change α (u * ι R (x + y)) = α (u * ι R x) + α (u * ι R y); rw [map_add, mul_add, map_add]
  lie_add _ _ _ := Coinduced.ext fun _ ↦ rfl
  leibniz_lie x y α := Coinduced.ext fun u ↦ by
    change α (u * ι R x * ι R y) = α (u * ι R ⁅x, y⁆) + α (u * ι R y * ι R x)
    have hcomm := mul_sub_mul_eq_map_ι_lie (AlgHom.id R (UEA R L)) x y
    simp only [AlgHom.id_apply, sub_eq_iff_eq_add] at hcomm
    rw [mul_assoc, hcomm, mul_add, map_add, mul_assoc]

/-- Right-translation bracket `(⁅x, α⁆) u = α (u * ι R x)` on `f.Coinduced N`. -/
@[simp, grind =] theorem Coinduced.lie_apply (x : L) (α : f.Coinduced N) (u) :
    (⁅x, α⁆ : f.Coinduced N) u = α (u * ι R x) := rfl

/-- Right-translation `LieModule R L` structure on `f.Coinduced N`. -/
instance instLieModuleCoinduced : LieModule R L (f.Coinduced N) where
  smul_lie c x α := Coinduced.ext fun u ↦ by
    rw [Coinduced.lie_apply, Coinduced.smul_apply, Coinduced.lie_apply, map_smul, mul_smul_comm,
      map_smul]
  lie_smul _ _ _ := Coinduced.ext fun _ ↦ rfl

/-- Enveloping `U(L)`-action formula `(ρ(v) α)(u) = α (u * v)` on `f.Coinduced N`. -/
@[simp, grind =] theorem representation_coinduced_apply (v : UEA R L) (α : f.Coinduced N)
    (u : UEA R L) : representation R L (f.Coinduced N) v α u = α (u * v) := by
  induction v using induction_ι R L generalizing α u with
  | ι x => rw [representation_ι_apply, Coinduced.lie_apply]
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Coinduced.smul_apply,
      ← Algebra.commutes r u, ← Algebra.smul_def, map_smul]
  | add _ _ hv₁ hv₂ =>
    rw [map_add, LinearMap.add_apply, Coinduced.add_apply, hv₁, hv₂, mul_add, map_add]
  | mul _ _ hv₁ hv₂ => rw [map_mul, mul_apply_eq_comp, hv₁, hv₂, mul_assoc]
variable (f N)
/-- The `H`-equivariant evaluation counit `ε_N : Res_f(Coind_f(N)) →ₗ⁅R,H⁆ N`, `α ↦ α 1`. -/
@[expose] def coinducedCounit : f.RestrictScalars (f.Coinduced N) →ₗ⁅R,H⁆ N where
  toFun α := (f.toRestrictScalars (f.Coinduced N)).symm α 1
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_lie' {y α} := by
    rw [toRestrictScalars_symm_lie, Coinduced.lie_apply, one_mul, ← mul_one (ι R (f y)),
      apply_ι_map_mul]

/-- Evaluation of `LieHom.coinducedCounit`. -/
@[simp, grind =] theorem coinducedCounit_apply (α : f.RestrictScalars (f.Coinduced N)) :
    f.coinducedCounit N α = (f.toRestrictScalars (f.Coinduced N)).symm α 1 := rfl
variable (M : Type*) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
private noncomputable def coinducedSymmHom (ψ : f.RestrictScalars M →ₗ⁅R,H⁆ N) :
    M →ₗ⁅R,L⁆ f.Coinduced N where
  toFun m := Coinduced.mk (ψ.toLinearMap.comp ((f.toRestrictScalars M).toLinearMap.comp
    ((representation R L M).toLinearMap.flip m))) (mem_coinducedSubmodule.mpr fun _ _ ↦ by
      simp [mul_apply_eq_comp, ← lie_toRestrictScalars])
  map_add' _ _ := Coinduced.ext fun _ ↦ by rw [Coinduced.mk_apply]; simp [map_add]
  map_smul' _ _ := Coinduced.ext fun _ ↦ by rw [Coinduced.mk_apply]; simp [map_smul]
  map_lie' := Coinduced.ext fun _ ↦ by
    rw [Coinduced.mk_apply, Coinduced.lie_apply, Coinduced.mk_apply]; simp [mul_apply_eq_comp]

/-- Frobenius reciprocity `(M →ₗ⁅R,L⁆ f.Coinduced N) ≃ₗ[R] (f.RestrictScalars M →ₗ⁅R,H⁆ N)`. -/
noncomputable def coinducedEquiv :
    (M →ₗ⁅R,L⁆ f.Coinduced N) ≃ₗ[R] (f.RestrictScalars M →ₗ⁅R,H⁆ N) where
  toFun Ψ := (f.coinducedCounit N).comp (restrictScalarsMap f Ψ)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; invFun := coinducedSymmHom f N M
  left_inv Ψ := LieModuleHom.ext fun m ↦ Coinduced.ext fun u ↦ by
    change Ψ (representation R L M u m) 1 = Ψ m u
    rw [map_representation, representation_coinduced_apply, one_mul]
  right_inv ψ := LieModuleHom.ext fun m ↦ by
    change ψ (f.toRestrictScalars M (representation R L M 1 ((f.toRestrictScalars M).symm m))) = ψ m
    simp

/-- Forward evaluation of `LieHom.coinducedEquiv`. -/
@[simp] theorem coinducedEquiv_apply (Ψ : M →ₗ⁅R,L⁆ f.Coinduced N) (m : f.RestrictScalars M) :
    f.coinducedEquiv N M Ψ m = Ψ ((f.toRestrictScalars M).symm m) 1 := by rfl

/-- Inverse evaluation of `LieHom.coinducedEquiv`. -/
@[simp] theorem coinducedEquiv_symm_apply (ψ : f.RestrictScalars M →ₗ⁅R,H⁆ N) (m : M)
    (u : UEA R L) : (f.coinducedEquiv N M).symm ψ m u =
      ψ (f.toRestrictScalars M (representation R L M u m)) := by rfl
end CoinducedAPI
section Functoriality
variable (f : H →ₗ⁅R⁆ L) {N₁ N₂ N₃ : Type*}
  [AddCommGroup N₁] [Module R N₁] [LieRingModule H N₁] [LieModule R H N₁]
  [AddCommGroup N₂] [Module R N₂] [LieRingModule H N₂] [LieModule R H N₂]
  [AddCommGroup N₃] [Module R N₃] [LieRingModule H N₃] [LieModule R H N₃]
/-- Covariant functoriality of `LieHom.Coinduced` in `H`-module morphisms. -/
@[expose] def coinducedMap (θ : N₁ →ₗ⁅R,H⁆ N₂) : f.Coinduced N₁ →ₗ⁅R,L⁆ f.Coinduced N₂ where
  toFun α := Coinduced.mk (θ.toLinearMap.comp α.toLinearMap) <| mem_coinducedSubmodule.mpr
    fun y u ↦ by simp only [LinearMap.comp_apply, Coinduced.toLinearMap_apply,
      LieModuleHom.coe_toLinearMap, apply_ι_map_mul, θ.map_lie]
  map_add' _ _ := Coinduced.ext fun _ ↦ map_add θ _ _; map_lie' := Coinduced.ext fun _ ↦ rfl
  map_smul' _ _ := Coinduced.ext fun _ ↦ map_smul θ _ _

/-- Pointwise evaluation of `LieHom.coinducedMap`. -/
@[simp, grind =] theorem coinducedMap_apply (θ : N₁ →ₗ⁅R,H⁆ N₂) (α : f.Coinduced N₁) (u) :
    f.coinducedMap θ α u = θ (α u) := rfl

/-- `LieHom.coinducedMap` preserves the identity morphism. -/
@[simp] theorem coinducedMap_id :
    f.coinducedMap (LieModuleHom.id : N₁ →ₗ⁅R,H⁆ N₁) = LieModuleHom.id :=
  LieModuleHom.ext fun _ ↦ Coinduced.ext fun _ ↦ rfl

/-- `LieHom.coinducedMap` preserves composition of morphisms. -/
@[simp] theorem coinducedMap_comp (θ₂ : N₂ →ₗ⁅R,H⁆ N₃) (θ₁ : N₁ →ₗ⁅R,H⁆ N₂) :
    f.coinducedMap (θ₂.comp θ₁) = (f.coinducedMap θ₂).comp (f.coinducedMap θ₁) :=
  LieModuleHom.ext fun _ ↦ Coinduced.ext fun _ ↦ rfl

/-- Left exactness on monomorphisms: `LieHom.coinducedMap` preserves injectivity. -/
theorem coinducedMap_injective {θ : N₁ →ₗ⁅R,H⁆ N₂} (hθ : Function.Injective θ) :
    Function.Injective (f.coinducedMap θ) := fun _ _ h ↦
  Coinduced.ext fun u ↦ hθ (DFunLike.congr_fun h u)

/-- Transport `LieHom.Coinduced` across an `H`-module equivalence. -/
@[expose] def coinducedCongr (e : N₁ ≃ₗ⁅R,H⁆ N₂) : f.Coinduced N₁ ≃ₗ⁅R,L⁆ f.Coinduced N₂ where
  toLieModuleHom := f.coinducedMap e.toLieModuleHom; invFun := f.coinducedMap e.symm.toLieModuleHom
  left_inv _ := Coinduced.ext fun _ ↦ e.symm_apply_apply _
  right_inv _ := Coinduced.ext fun _ ↦ e.apply_symm_apply _

/-- Pointwise evaluation of `LieHom.coinducedCongr`. -/
@[simp] theorem coinducedCongr_apply (e : N₁ ≃ₗ⁅R,H⁆ N₂) (α u) :
    f.coinducedCongr e α u = e (α u) := rfl

/-- Symmetry of `LieHom.coinducedCongr`. -/
@[simp] theorem coinducedCongr_symm (e : N₁ ≃ₗ⁅R,H⁆ N₂) :
    (f.coinducedCongr e).symm = f.coinducedCongr e.symm := rfl
end Functoriality
end Coinduced
section IdentityAndTransitivity
variable (R L N : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
/-- Coinduction along `LieHom.id : L →ₗ⁅R⁆ L` is canonically isomorphic to `N` via `α ↦ α 1`. -/
noncomputable def coinducedIdEquiv : (LieHom.id : L →ₗ⁅R⁆ L).Coinduced N ≃ₗ⁅R,L⁆ N where
  toFun α := α 1; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_lie' {x α} := by
    rw [Coinduced.lie_apply, one_mul, ← mul_one (ι R x)]; exact apply_ι_map_mul α x 1
  invFun n := Coinduced.mk ((representation R L N).toLinearMap.flip n)
    (mem_coinducedSubmodule.mpr fun _ _ ↦ by simp [mul_apply_eq_comp])
  left_inv α := Coinduced.ext fun u ↦ by
    rw [Coinduced.mk_apply]; simpa [map_id] using (apply_map_mul_eq_representation α u 1).symm
  right_inv _ := by dsimp only; rw [Coinduced.mk_apply]; simp

/-- Forward evaluation of `LieHom.coinducedIdEquiv`. -/
@[simp] theorem coinducedIdEquiv_apply (α : (LieHom.id : L →ₗ⁅R⁆ L).Coinduced N) :
    coinducedIdEquiv R L N α = α 1 := by rfl

/-- Inverse evaluation of `LieHom.coinducedIdEquiv`. -/
@[simp] theorem coinducedIdEquiv_symm_apply (n : N) (u : UEA R L) :
    (coinducedIdEquiv R L N).symm n u = representation R L N u n := by rfl
end IdentityAndTransitivity
section CoinducedComp
variable {R H L K : Type*} [CommRing R] [LieRing H] [LieAlgebra R H]
  [LieRing L] [LieAlgebra R L] [LieRing K] [LieAlgebra R K]
/-- Transitivity `g.Coinduced (f.Coinduced N) ≃ₗ⁅R,K⁆ (g.comp f).Coinduced N`, `β ↦ (w ↦ β w 1)`. -/
noncomputable def coinducedCompEquiv (g : L →ₗ⁅R⁆ K) (f : H →ₗ⁅R⁆ L) (N : Type*)
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N] :
    g.Coinduced (f.Coinduced N) ≃ₗ⁅R,K⁆ (g.comp f).Coinduced N where
  toFun β := Coinduced.mk
    { toFun := fun w ↦ β w 1, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    (mem_coinducedSubmodule.mpr fun y w ↦ by
      change β (ι R (g (f y)) * w) 1 = ⁅y, β w 1⁆
      rw [← map_ι R g (f y), apply_map_mul_eq_representation, representation_coinduced_apply,
        one_mul, ← mul_one (ι R (f y)), apply_ι_map_mul])
  map_add' _ _ := Coinduced.ext fun _ ↦ rfl; map_smul' _ _ := Coinduced.ext fun _ ↦ rfl
  map_lie' := Coinduced.ext fun _ ↦ rfl
  invFun γ := Coinduced.mk
    { toFun := fun w ↦ Coinduced.mk
        (γ.toLinearMap.comp ((LinearMap.mulRight R w).comp (map R g).toLinearMap))
        (mem_coinducedSubmodule.mpr fun y _ ↦ by
          simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
            Coinduced.toLinearMap_apply, map_mul, map_ι, mul_assoc]; exact apply_ι_map_mul γ y _)
      map_add' := fun _ _ ↦ Coinduced.ext fun _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ Coinduced.ext fun _ ↦ by simp }
    (mem_coinducedSubmodule.mpr fun _ _ ↦ Coinduced.ext fun _ ↦ by simp [mul_assoc])
  left_inv β := Coinduced.ext fun w ↦ Coinduced.ext fun u ↦ by
    change β (map R g u * w) 1 = β w u
    rw [apply_map_mul_eq_representation, representation_coinduced_apply, one_mul]
  right_inv γ := Coinduced.ext fun w ↦ by change γ (map R g 1 * w) = γ w; rw [map_one, one_mul]

/-- Forward evaluation of `LieHom.coinducedCompEquiv`. -/
@[simp] theorem coinducedCompEquiv_apply (g : L →ₗ⁅R⁆ K) (f : H →ₗ⁅R⁆ L) {N : Type*}
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
    (β : g.Coinduced (f.Coinduced N)) (w : UEA R K) : g.coinducedCompEquiv f N β w = β w 1 := by rfl

/-- Inverse evaluation of `LieHom.coinducedCompEquiv`. -/
@[simp] theorem coinducedCompEquiv_symm_apply (g : L →ₗ⁅R⁆ K) (f : H →ₗ⁅R⁆ L) {N : Type*}
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
    (γ : (g.comp f).Coinduced N) (w : UEA R K) (u : UEA R L) :
    (g.coinducedCompEquiv f N).symm γ w u = γ (map R g u * w) := by rfl
end CoinducedComp
section CoinducedInduced
open TauCeti (BalancedExtension BalancedTensorProduct)
variable {R H L : Type*} [CommRing R] [LieRing H] [LieAlgebra R H] [LieRing L] [LieAlgebra R L]
private theorem antipode_map (f : H →ₗ⁅R⁆ L) (w : UEA R H) :
    antipode R (map R f w) = map R f (antipode R w) := by
  induction w using induction_ι R H with
  | ι y => rw [map_ι, antipode_ι, antipode_ι, map_neg, map_ι]
  | algebraMap r => simp [AlgHom.commutes]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul _ _ h₁ h₂ => simp [map_mul, antipode_mul_antidistrib, h₁, h₂]
section InducedCarrier
attribute [local instance] TauCeti.UniversalEnvelopingAlgebra.asModule
/-- Balanced enveloping induced Lie `(R, L)`-module `U(L) ⊗_{U(H)} N` along `f : H →ₗ⁅R⁆ L`. -/
@[expose] noncomputable def Induced (f : H →ₗ⁅R⁆ L) (N : Type*)
    [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N] : Type _ :=
  BalancedExtension (map R f).toRingHom N
variable (f : H →ₗ⁅R⁆ L) (N : Type*)
  [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
/-- Additive group structure on `f.Induced N`. -/
noncomputable instance instAddCommGroupInduced : AddCommGroup (f.Induced N) :=
  inferInstanceAs (AddCommGroup (BalancedExtension (map R f).toRingHom N))

/-- Left `U(L)`-module structure on `f.Induced N`. -/
noncomputable instance instModuleUniversalEnvelopingInduced : Module (UEA R L) (f.Induced N) :=
  inferInstanceAs (Module (UEA R L) (BalancedExtension (map R f).toRingHom N))

/-- `R`-module structure on `f.Induced N`. -/
noncomputable instance instModuleInduced : Module R (f.Induced N) :=
  Module.compHom _ (algebraMap R (UEA R L))

/-- Scalar-tower compatibility between `R` and `U(L)` on `f.Induced N`. -/
instance instIsScalarTowerInduced : IsScalarTower R (UEA R L) (f.Induced N) := .of_compHom _ _ _
variable {N}
/-- The `R`-bilinear pure balanced tensor map `(u, n) ↦ u ⊗ n` into `f.Induced N`. -/
noncomputable def inducedTmul : UEA R L →ₗ[R] N →ₗ[R] f.Induced N where
  toFun u :=
    { toFun := fun n ↦ BalancedExtension.tmul (map R f).toRingHom u n
      map_add' := BalancedExtension.tmul_add u
      map_smul' := fun c n ↦ by
        rw [RingHom.id_apply]; let φ := (map R f).toRingHom
        have hc : c • n = (algebraMap R (UEA R H) c : UEA R H) • n := by
          rw [asModule_smul_def, AlgHom.commutes, Module.algebraMap_end_apply]
        rw [hc, BalancedExtension.tmul_smul (f := φ)]
        change BalancedExtension.tmul φ (u * map R f (algebraMap R (UEA R H) c)) n =
          algebraMap R (UEA R L) c • BalancedExtension.tmul φ u n
        rw [AlgHom.commutes, ← Algebra.commutes c u, BalancedExtension.smul_tmul (f := φ)] }
  map_add' u₁ u₂ := LinearMap.ext fun n ↦ BalancedExtension.add_tmul u₁ u₂ n
  map_smul' c u := LinearMap.ext fun n ↦ by
    rw [RingHom.id_apply, LinearMap.smul_apply]; let φ := (map R f).toRingHom
    change BalancedExtension.tmul φ (c • u) n =
      algebraMap R (UEA R L) c • BalancedExtension.tmul φ u n
    rw [Algebra.smul_def, BalancedExtension.smul_tmul (f := φ)]

/-- Left `U(L)`-action on a pure tensor in `f.Induced N`. -/
@[simp] theorem smul_inducedTmul_eq_mul (v u : UEA R L) (n : N) :
    v • f.inducedTmul u n = f.inducedTmul (v * u) n := BalancedExtension.smul_tmul v u n

/-- Generator balancing relation `u ⊗ ⁅y, n⁆ = (u * ι(f y)) ⊗ n` in `f.Induced N`. -/
theorem inducedTmul_lie (u : UEA R L) (y : H) (n : N) :
    f.inducedTmul u ⁅y, n⁆ = f.inducedTmul (u * ι R (f y)) n := by
  rw [← asModule_ι_smul R H N y n]
  exact (BalancedExtension.tmul_smul u (ι R y) n).trans
    (congrArg (fun z ↦ f.inducedTmul (u * z) n) (map_ι R f y))

/-- Induction principle on `f.Induced N` by pure balanced tensors and addition. -/
@[elab_as_elim] theorem induced_induction_on {C : f.Induced N → Prop} (z : f.Induced N)
    (tmul : ∀ u n, C (f.inducedTmul u n)) (add : ∀ x y, C x → C y → C (x + y)) : C z :=
  BalancedExtension.induction_on z tmul add

private noncomputable def dualInducedSymm (α : f.Coinduced (Module.Dual R N)) :
    Module.Dual R (f.Induced N) := by
  let φ := (map R f).toRingHom
  let B : BalancedExtension.Scalars φ →ₗ[ℤ] N →ₗ[ℤ] R :=
    LinearMap.mk₂ ℤ (fun s n ↦ α (antipode R ((BalancedExtension.Scalars.of φ).symm s)) n)
      (fun _ _ _ ↦ by simp [map_add])
      (fun c s n ↦ by
        rw [_root_.map_zsmul (BalancedExtension.Scalars.of φ).symm, _root_.map_zsmul (antipode R),
          ← Int.cast_smul_eq_zsmul R c, _root_.map_smul α, LinearMap.smul_apply,
          Int.cast_smul_eq_zsmul R c])
      (fun _ _ _ ↦ by simp [map_add]) (fun c s n ↦ _root_.map_zsmul (α _) c n)
  have hB : ∀ u m, B (BalancedExtension.Scalars.of φ u) m = α (antipode R u) m := fun u m ↦ by
    change α (antipode R ((BalancedExtension.Scalars.of φ).symm
      (BalancedExtension.Scalars.of φ u))) m = _; rw [AddEquiv.symm_apply_apply]
  have hbal : ∀ (p : UEA R H) s n, B (MulOpposite.op p • s) n = B s (p • n) := fun p s n ↦ by
    obtain ⟨v, rfl⟩ := (BalancedExtension.Scalars.of φ).surjective s
    rw [BalancedExtension.Scalars.op_smul_of, hB, hB, asModule_smul_def]
    change α (antipode R (v * map R f p)) n = _
    rw [antipode_mul_antidistrib, antipode_map f p, apply_map_mul_eq_representation,
      representation_dual_apply,
      show HopfAlgebra.antipode R (antipode R p) = antipode R (antipode R p) from rfl,
      antipode_antipode]
  let zMap := BalancedTensorProduct.lift B hbal
  let zAdd : f.Induced N →+ R :=
    { toFun := fun z ↦ zMap z, map_zero' := zMap.map_zero, map_add' := zMap.map_add }
  have hz : ∀ v n, zAdd (f.inducedTmul v n) = α (antipode R v) n := fun v n ↦
    (congrArg zMap (BalancedExtension.tmul_def φ v n)).trans
      ((BalancedTensorProduct.lift_tmul B hbal _ n).trans (hB v n))
  refine { toFun := zAdd, map_add' := zAdd.map_add, map_smul' := fun c z ↦ ?_ }
  rw [RingHom.id_apply]
  induction z using f.induced_induction_on with
  | tmul v n =>
    change zAdd (c • f.inducedTmul v n) = c • zAdd (f.inducedTmul v n)
    rw [← LinearMap.smul_apply, ← map_smul, hz, hz, _root_.map_smul (antipode R),
      _root_.map_smul α, LinearMap.smul_apply]
  | add x y hx hy =>
    change zAdd (c • (x + y)) = c • zAdd (x + y); rw [smul_add, map_add, map_add, smul_add, hx, hy]

private theorem dualInducedSymm_inducedTmul (α : f.Coinduced (Module.Dual R N))
    (v : UEA R L) (n : N) : dualInducedSymm f α (f.inducedTmul v n) = α (antipode R v) n := by
  let φ := (map R f).toRingHom
  refine (congrArg (BalancedTensorProduct.lift _ _) (BalancedExtension.tmul_def φ v n)).trans
    ((BalancedTensorProduct.lift_tmul _ _ _ n).trans ?_)
  change α (antipode R ((BalancedExtension.Scalars.of φ).symm
    (BalancedExtension.Scalars.of φ v))) n = _; rw [AddEquiv.symm_apply_apply]
end InducedCarrier
section InducedLie
variable (f : H →ₗ⁅R⁆ L) (N : Type*)
  [AddCommGroup N] [Module R N] [LieRingModule H N] [LieModule R H N]
/-- Left-multiplication `LieRingModule L` structure on `f.Induced N`. -/
noncomputable instance instLieRingModuleInduced : LieRingModule L (f.Induced N) :=
  asLieRingModule R L _

/-- Left-multiplication `LieModule R L` structure on `f.Induced N`. -/
noncomputable instance instLieModuleInduced : LieModule R L (f.Induced N) := asLieModule R L _

/-- Lie bracket `⁅x, u ⊗ n⁆ = (ι(x) * u) ⊗ n` on `f.Induced N`. -/
@[simp] theorem lie_inducedTmul (x : L) (u : UEA R L) (n : N) :
    ⁅x, f.inducedTmul u n⁆ = f.inducedTmul (ι R x * u) n := by
  rw [asLieRingModule_bracket]; exact f.smul_inducedTmul_eq_mul (ι R x) u n

private noncomputable def dualInducedFwdLin (Λ : Module.Dual R (f.Induced N)) :
    UEA R L →ₗ[R] Module.Dual R N where
  toFun u := Λ.comp (f.inducedTmul (antipode R u))
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul]

/-- Contragredient duality `Module.Dual R (f.Induced N) ≃ₗ⁅R,L⁆ f.Coinduced (Module.Dual R N)`. -/
noncomputable def dualInducedEquivCoinducedDual :
    Module.Dual R (f.Induced N) ≃ₗ⁅R,L⁆ f.Coinduced (Module.Dual R N) where
  toFun Λ := Coinduced.mk (dualInducedFwdLin f N Λ)
    (mem_coinducedSubmodule.mpr fun y u ↦ LinearMap.ext fun n ↦ by
      change Λ (f.inducedTmul (antipode R (ι R (f y) * u)) n) =
        -Λ (f.inducedTmul (antipode R u) ⁅y, n⁆)
      rw [antipode_mul_antidistrib, antipode_ι, mul_neg, map_neg, LinearMap.neg_apply, map_neg,
        f.inducedTmul_lie])
  map_add' _ _ := Coinduced.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Coinduced.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_lie' {x Λ} := Coinduced.ext fun u ↦ LinearMap.ext fun n ↦ by
    change -Λ ⁅x, f.inducedTmul (antipode R u) n⁆ = Λ (f.inducedTmul (antipode R (u * ι R x)) n)
    rw [f.lie_inducedTmul, antipode_mul_antidistrib, antipode_ι, neg_mul, map_neg,
      LinearMap.neg_apply, map_neg]
  invFun := dualInducedSymm f
  left_inv Λ := LinearMap.ext fun z ↦ by
    induction z using f.induced_induction_on with
    | tmul v n =>
      dsimp only; rw [dualInducedSymm_inducedTmul f, Coinduced.mk_apply]
      change Λ (f.inducedTmul (antipode R (antipode R v)) n) = Λ (f.inducedTmul v n)
      rw [antipode_antipode]
    | add x y hx hy => change dualInducedSymm f _ (x + y) = Λ (x + y); rw [map_add, map_add, hx, hy]
  right_inv α := Coinduced.ext fun u ↦ LinearMap.ext fun n ↦ by
    change dualInducedSymm f α (f.inducedTmul (antipode R u) n) = α u n
    rw [dualInducedSymm_inducedTmul f, antipode_antipode]

/-- Forward evaluation of `LieHom.dualInducedEquivCoinducedDual`. -/
@[simp] theorem dualInducedEquivCoinducedDual_apply (Λ : Module.Dual R (f.Induced N))
    (u : UEA R L) (n : N) :
    f.dualInducedEquivCoinducedDual N Λ u n = Λ (f.inducedTmul (antipode R u) n) := by rfl

/-- Inverse evaluation of `LieHom.dualInducedEquivCoinducedDual` on `inducedTmul`. -/
@[simp] theorem dualInducedEquivCoinducedDual_symm_apply_inducedTmul
    (α : f.Coinduced (Module.Dual R N)) (v : UEA R L) (n : N) :
    (f.dualInducedEquivCoinducedDual N).symm α (f.inducedTmul v n) = α (antipode R v) n :=
  dualInducedSymm_inducedTmul f α v n
end InducedLie
end CoinducedInduced
end LieHom
namespace LieSubalgebra
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (P : LieSubalgebra R L)
  (N : Type*) [AddCommGroup N] [Module R N] [LieRingModule P N] [LieModule R P N]
/-- Subalgebra specialization of contragredient induction--coinduction duality along `P.incl`. -/
noncomputable def dualInducedEquivCoinducedDual :
    Module.Dual R (P.incl.Induced N) ≃ₗ⁅R,L⁆ P.incl.Coinduced (Module.Dual R N) :=
  P.incl.dualInducedEquivCoinducedDual N

/-- Forward evaluation of `LieSubalgebra.dualInducedEquivCoinducedDual`. -/
@[simp] theorem dualInducedEquivCoinducedDual_apply (Λ : Module.Dual R (P.incl.Induced N))
    (u : UEA R L) (n : N) :
    P.dualInducedEquivCoinducedDual N Λ u n = Λ (P.incl.inducedTmul (antipode R u) n) :=
  P.incl.dualInducedEquivCoinducedDual_apply N Λ u n

/-- Inverse evaluation of `LieSubalgebra.dualInducedEquivCoinducedDual` on `inducedTmul`. -/
@[simp] theorem dualInducedEquivCoinducedDual_symm_apply_inducedTmul
    (α : P.incl.Coinduced (Module.Dual R N)) (v : UEA R L) (n : N) :
    (P.dualInducedEquivCoinducedDual N).symm α (P.incl.inducedTmul v n) = α (antipode R v) n :=
  P.incl.dualInducedEquivCoinducedDual_symm_apply_inducedTmul N α v n
end LieSubalgebra
namespace TauCeti.LieAlgebra.AffineLine
open _root_.LieModule (Coinvariants maxTrivSubmodule derivedSubmodule)
section CommRing
variable (K : Type*) [CommRing K]
/-- The invariant submodule of `AffineLine K` under the adjoint representation is `⊥`. -/
theorem maxTrivSubmodule_self_eq_bot :
    maxTrivSubmodule K (AffineLine K) (AffineLine K) = ⊥ :=
  center_eq_bot K

/-- The derived Lie submodule of `AffineLine K` equals `translationIdeal K`. -/
@[simp] theorem derivedSubmodule_self_eq_translationIdeal :
    derivedSubmodule K (AffineLine K) (AffineLine K) = translationIdeal K := by
  refine le_antisymm
    (_root_.LieModule.derivedSubmodule_le_iff.mpr fun u v ↦ mem_translationIdeal.mpr (fst_lie u v))
    fun u hu ↦ ?_
  rw [mem_translationIdeal] at hu
  have hu_eq : u = u.2 • ⁅dilation K, translation K⁆ := by
    rw [lie_dilation_translation]; ext <;> simp [hu]
  rw [hu_eq]; exact (derivedSubmodule K (AffineLine K) (AffineLine K)).smul_mem u.2
    (_root_.LieModule.lie_mem_derivedSubmodule (dilation K) (translation K))

/-- Explicit `K`-linear isomorphism `Coinvariants K (AffineLine K) (AffineLine K) ≃ₗ[K] K`. -/
@[expose] def coinvariantsLinearEquiv : Coinvariants K (AffineLine K) (AffineLine K) ≃ₗ[K] K where
  toLinearMap := Coinvariants.liftLinear
    ({ toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      AffineLine K →ₗ[K] K) fun u v ↦ fst_lie u v
  invFun c := c • Coinvariants.mk K (AffineLine K) (AffineLine K) (dilation K)
  left_inv q := by
    obtain ⟨u, rfl⟩ := Coinvariants.mk_surjective K (AffineLine K) (AffineLine K) q
    change u.1 • Coinvariants.mk K (AffineLine K) (AffineLine K) (dilation K) =
      Coinvariants.mk K (AffineLine K) (AffineLine K) u
    rw [← map_smul, ← sub_eq_zero, ← map_sub, Coinvariants.mk_eq_zero_iff,
      derivedSubmodule_self_eq_translationIdeal, mem_translationIdeal]; simp
  right_inv c := by
    change Coinvariants.liftLinear
      ({ toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        AffineLine K →ₗ[K] K) (fun u v ↦ fst_lie u v)
      (c • Coinvariants.mk K (AffineLine K) (AffineLine K) (dilation K)) = c
    rw [map_smul, Coinvariants.liftLinear_mk]; change c • (dilation K).1 = c; simp

/-- Forward evaluation of `AffineLine.coinvariantsLinearEquiv`. -/
@[simp] theorem coinvariantsLinearEquiv_mk (u : AffineLine K) :
    coinvariantsLinearEquiv K (Coinvariants.mk K (AffineLine K) (AffineLine K) u) = u.1 := rfl

/-- Inverse evaluation of `AffineLine.coinvariantsLinearEquiv`. -/
@[simp] theorem coinvariantsLinearEquiv_symm_apply (c : K) :
    (coinvariantsLinearEquiv K).symm c =
      c • Coinvariants.mk K (AffineLine K) (AffineLine K) (dilation K) := rfl

/-- The ordered `Fin 2`-basis `(dilation K, translation K)` of `AffineLine K`. -/
noncomputable def basis : Module.Basis (Fin 2) K (AffineLine K) := Module.Basis.ofEquivFun
    { toFun := fun u i ↦ if i = 0 then u.1 else u.2
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      invFun := fun c ↦ c 0 • dilation K + c 1 • translation K
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun c ↦ funext fun i ↦ by fin_cases i <;> simp }

/-- First basis vector of `AffineLine.basis` is `dilation K`. -/
@[simp] theorem basis_zero : basis K 0 = dilation K := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

/-- Second basis vector of `AffineLine.basis` is `translation K`. -/
@[simp] theorem basis_one : basis K 1 = translation K := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

/-- PBW coordinate functional of `ι(dilation K)` in `(0 : PUnit →ₗ⁅K⁆ AffineLine K).Coinduced K`. -/
noncomputable def dilationCoordCoinduced : (0 : PUnit.{1} →ₗ⁅K⁆ AffineLine K).Coinduced K :=
  LieHom.Coinduced.mk ((basis K).pbwBasis.coord (Finsupp.single 0 1))
    (LieHom.mem_coinducedSubmodule.mpr fun _ _ ↦ by simp [trivial_lie_zero])

/-- `(⁅dilation K, dilationCoordCoinduced K⁆) 1 = 1` in `K`. -/
theorem lie_dilation_dilationCoordCoinduced_one :
    (⁅dilation K, dilationCoordCoinduced K⁆ :
      (0 : PUnit.{1} →ₗ⁅K⁆ AffineLine K).Coinduced K) 1 = 1 := by
  rw [LieHom.Coinduced.lie_apply, one_mul, dilationCoordCoinduced, LieHom.Coinduced.mk_apply]
  have hpbw : (basis K).pbwBasis (Finsupp.single 0 1) = ι K (dilation K) := by
    rw [Module.Basis.pbwBasis_single, basis_zero, pow_one]
  rw [← hpbw, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
end CommRing
section Nontrivial
variable (K : Type*) [CommRing K] [Nontrivial K]
/-- Over a nontrivial commutative ring, the coinvariant class of `dilation K` is nonzero. -/
theorem coinvariants_mk_dilation_ne_zero :
    Coinvariants.mk K (AffineLine K) (AffineLine K) (dilation K) ≠ 0 := fun h ↦ by
  have h1 := congrArg (coinvariantsLinearEquiv K) h; simp at h1

/-- Nontriviality of `Coinvariants K (AffineLine K) (AffineLine K)`. -/
instance instNontrivialCoinvariants :
    Nontrivial (Coinvariants K (AffineLine K) (AffineLine K)) :=
  ⟨⟨Coinvariants.mk K (AffineLine K) (AffineLine K) (dilation K), 0,
    coinvariants_mk_dilation_ne_zero K⟩⟩

/-- Invariants and coinvariants of `AffineLine K` are not `K`-linearly isomorphic. -/
theorem not_nonempty_maxTrivSubmodule_linearEquiv_coinvariants :
    ¬ Nonempty (maxTrivSubmodule K (AffineLine K) (AffineLine K) ≃ₗ[K]
      Coinvariants K (AffineLine K) (AffineLine K)) := fun ⟨e⟩ ↦ by
  have : Subsingleton (maxTrivSubmodule K (AffineLine K) (AffineLine K)) := by
    rw [maxTrivSubmodule_self_eq_bot]; infer_instance
  exact @false_of_nontrivial_of_subsingleton _ _ e.symm.subsingleton

/-- Over `ℚ`, invariants and coinvariants of `AffineLine ℚ` are non-isomorphic as Lie modules. -/
theorem not_nonempty_maxTrivSubmodule_equiv_coinvariants_rat :
    ¬ Nonempty (maxTrivSubmodule ℚ (AffineLine ℚ) (AffineLine ℚ) ≃ₗ⁅ℚ,AffineLine ℚ⁆
      Coinvariants ℚ (AffineLine ℚ) (AffineLine ℚ)) :=
  fun ⟨e⟩ ↦ not_nonempty_maxTrivSubmodule_linearEquiv_coinvariants ℚ ⟨e.toLinearEquiv⟩

/-- Over a nontrivial commutative ring, `⁅dilation K, dilationCoordCoinduced K⁆ ≠ 0`. -/
theorem lie_dilation_dilationCoordCoinduced_ne_zero :
    ⁅dilation K, dilationCoordCoinduced K⁆ ≠ 0 := fun h ↦ by
  have h1 := DFunLike.congr_fun h 1
  rw [lie_dilation_dilationCoordCoinduced_one, LieHom.Coinduced.zero_apply] at h1
  exact one_ne_zero h1

/-- `(0 : PUnit →ₗ⁅K⁆ AffineLine K).Coinduced K` carries a non-trivial `AffineLine K`-action. -/
theorem not_isTrivial_zero_coinduced :
    ¬ _root_.LieModule.IsTrivial (AffineLine K) ((0 : PUnit.{1} →ₗ⁅K⁆ AffineLine K).Coinduced K) :=
  fun h ↦ lie_dilation_dilationCoordCoinduced_ne_zero K
    (@trivial_lie_zero _ _ _ _ h (dilation K) (dilationCoordCoinduced K))
end Nontrivial
end TauCeti.LieAlgebra.AffineLine
end
