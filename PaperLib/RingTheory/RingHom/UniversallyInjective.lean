module

public import PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity
public import PaperLib.RingTheory.RingHom.Epimorphism
public import Mathlib.Algebra.TrivSqZeroExt.Basic

import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.RingHom.Injective
import Mathlib.RingTheory.RingHom.Surjective
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Universally Injective Ring Homomorphisms, Cyclic Purity, and Pure Descent

Universally injective (pure) `R`-linear maps, central `R`-algebras, and homomorphisms of commutative
semirings and rings: Cohn's equational purity criterion, cyclic purity, faithful flatness via
flatness plus purity, Olivier's pure epimorphism theorem, Olivier pure descent, Zariski source
locality, target non-locality, and explicit witnesses separating purity from flatness.

Over a commutative ring `R` and an `R`-algebra `S` (with `[Ring S]`), module-theoretic universal
injectivity `Algebra.UniversallyInjective R S` coincides with purity `Algebra.IsPure R S` from
`PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity` (`Algebra.universallyInjective_iff_isPure`),
every linearly split algebra is universally injective
(`Algebra.IsLinearlySplit.universallyInjective`), and every universally injective ring homomorphism
is cyclically pure (`RingHom.UniversallyInjective.isCyclicallyPure`).

Note on terminology: **scheme-theoretic** universal injectivity of the affine morphism
`AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)` (`AlgebraicGeometry.UniversallyInjective`) is a
different notion—it corresponds to `f.Radicial` rather than module-theoretic
`f.UniversallyInjective`, and is bridged in `PaperLib.RingTheory.RingHom.Radicial`
(`RingHom.radicial_iff_universallyInjective_specMap`).

## Main declarations

- `LinearMap.UniversallyInjective`, `LinearMap.universallyInjective_def`,
  `LinearMap.universallyInjective_iff`, `LinearMap.universallyInjective_iff_rTensor`,
  `Algebra.UniversallyInjective`, `Algebra.universallyInjective_iff`,
  `Algebra.universallyInjective_iff_mk_flip_injective`,
  `Algebra.universallyInjective_iff_tensorProduct_mk_injective`,
  `RingHom.UniversallyInjective`, `RingHom.universallyInjective_def`,
  `RingHom.UniversallyInjective.toAlgebra`, `RingHom.universallyInjective_algebraMap`.
- `LinearMap.UniversallyInjective.of_fg`, `LinearMap.UniversallyInjective.lTensor_injective`,
  `LinearMap.UniversallyInjective.rTensor_injective`,
  `Algebra.UniversallyInjective.tensorProduct_mk_injective`,
  `LinearMap.UniversallyInjective.of_retract`,
  `Algebra.UniversallyInjective.of_linearMap_apply_one`,
  `RingHom.UniversallyInjective.of_linearMap_apply_one`,
  `RingHom.UniversallyInjective.of_leftInverse`, `Algebra.universallyInjective_tfae`,
  `RingHom.universallyInjective_tfae`, `Algebra.universallyInjective_iff_finitePresentation`,
  `Algebra.universallyInjective_iff_forall_matrix`,
  `RingHom.universallyInjective_iff_finitePresentation`,
  `RingHom.universallyInjective_iff_forall_matrix`.
- `Algebra.universallyInjective_iff_isPure`, `Algebra.IsPure.universallyInjective`,
  `Algebra.UniversallyInjective.isPure`, `Algebra.IsLinearlySplit.universallyInjective`,
  `RingHom.UniversallyInjective.isCyclicallyPure`: bridges to
  `PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity`.
- `RingHom.UniversallyInjective.comap_map_eq`, `RingHom.UniversallyInjective.injective`,
  `RingHom.UniversallyInjective.isUnit_map_iff`, `RingHom.UniversallyInjective.map_ne_top`,
  `RingHom.UniversallyInjective.exists_isMaximal_comap_eq`,
  `Module.FaithfullyFlat.iff_flat_and_universallyInjective`,
  `RingHom.faithfullyFlat_iff_flat_and_universallyInjective`,
  `Algebra.universallyInjective_and_isEpi_iff_bijective`,
  `RingHom.universallyInjective_and_isEpimorphism_iff_bijective`.
- `Algebra.UniversallyInjective.trans`, `Algebra.UniversallyInjective.of_restrictScalars`,
  `Algebra.UniversallyInjective.baseChange`, `RingHom.UniversallyInjective.comp`,
  `RingHom.UniversallyInjective.of_comp`, `RingHom.UniversallyInjective.isStableUnderBaseChange`,
  `Algebra.UniversallyInjective.subsingleton_of_tensorProduct`,
  `Algebra.UniversallyInjective.surjective_of_lTensor`,
  `Algebra.UniversallyInjective.finite_of_tensorProduct`,
  `RingHom.UniversallyInjective.codescendsAlong_injective`,
  `RingHom.UniversallyInjective.codescendsAlong_surjective`,
  `RingHom.UniversallyInjective.codescendsAlong_bijective`,
  `RingHom.UniversallyInjective.codescendsAlong_universallyInjective`,
  `RingHom.UniversallyInjective.codescendsAlong_finite`,
  `RingHom.UniversallyInjective.codescendsAlong_finiteType`,
  `RingHom.UniversallyInjective.localizationPreserves`,
  `RingHom.UniversallyInjective.ofLocalizationSpan`,
  `RingHom.UniversallyInjective.not_ofLocalizationSpanTarget`.
- `TrivSqZeroExt.universallyInjective_algebraMap_int_quotientTwo`,
  `TrivSqZeroExt.not_flat_algebraMap_int_quotientTwo`,
  `TrivSqZeroExt.not_faithfullyFlat_algebraMap_int_quotientTwo`,
  `RingHom.UniversallyInjective.not_universallyInjective_algebraMap_int_rat`
  (with `RingHom.flat_algebraMap_int_rat` and `RingHom.injective_algebraMap_int_rat` from
  `PaperLib.RingTheory.RingHom.Epimorphism`).
-/

@[expose] public section

open scoped TensorProduct

universe u v w v₁ v₂
namespace LinearMap
section Semiring

variable {R : Type u} {M₁ : Type v₁} {M₂ : Type v₂}
  [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁] [Module R M₂]

/-- An `R`-linear map `φ : M₁ →ₗ[R] M₂` over a commutative semiring `R` is *universally injective*
if `φ.lTensor N` is injective for every `R`-module `N` in the universe of `R`. -/
def UniversallyInjective (φ : M₁ →ₗ[R] M₂) : Prop :=
  ∀ (N : Type u) [AddCommMonoid N] [Module R N], Function.Injective (φ.lTensor N)

/-- Definitional unfolding of `LinearMap.UniversallyInjective`. -/
theorem universallyInjective_def (φ : M₁ →ₗ[R] M₂) :
    φ.UniversallyInjective =
      ∀ (N : Type u) [AddCommMonoid N] [Module R N], Function.Injective (φ.lTensor N) := rfl

/-- Equivalence unfolding `LinearMap.UniversallyInjective` via `LinearMap.lTensor`. -/
@[simp, grind =] theorem universallyInjective_iff {φ : M₁ →ₗ[R] M₂} :
    φ.UniversallyInjective ↔
      ∀ (N : Type u) [AddCommMonoid N] [Module R N], Function.Injective (φ.lTensor N) := Iff.rfl

/-- An `R`-linear map `φ` is universally injective if and only if `φ.rTensor N` is injective for
every `R`-module `N` in the universe of `R`. -/
theorem universallyInjective_iff_rTensor {φ : M₁ →ₗ[R] M₂} :
    φ.UniversallyInjective ↔
      ∀ (N : Type u) [AddCommMonoid N] [Module R N], Function.Injective (φ.rTensor N) := by
  simp only [universallyInjective_iff, LinearMap.lTensor_inj_iff_rTensor_inj]
namespace UniversallyInjective

private theorem lTensor_injective_of_fg {φ : M₁ →ₗ[R] M₂}
    (h : ∀ (N₀ : Type u) [AddCommMonoid N₀] [Module R N₀] [Module.Finite R N₀],
      Function.Injective (φ.lTensor N₀))
    (N : Type w) [AddCommMonoid N] [Module R N] : Function.Injective (φ.lTensor N) := by
  intro z₁ z₂ heq
  obtain ⟨J, hJ, hsub⟩ := Submodule.exists_fg_le_subset_range_rTensor_subtype
    (R := R) (M := M₁) (N := N) {z₁, z₂} (by simp)
  have hz₁ := hsub (Set.mem_insert z₁ {z₂})
  have hz₂ := hsub (Set.mem_insert_of_mem z₁ rfl)
  obtain ⟨y₁, rfl⟩ := hz₁
  obtain ⟨y₂, rfl⟩ := hz₂
  have hcomm (P : Type w) [AddCommMonoid P] [Module R P] (ι : P →ₗ[R] N) (y : P ⊗[R] M₁) :
      φ.lTensor N (ι.rTensor M₁ y) = ι.rTensor M₂ (φ.lTensor P y) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply]
  rw [hcomm J J.subtype y₁, hcomm J J.subtype y₂] at heq
  obtain ⟨J', hJ', hle, heq'⟩ := hJ.exists_rTensor_fg_inclusion_eq heq
  have hinc (y : J ⊗[R] M₁) :
      (J.inclusion hle).rTensor M₂ (φ.lTensor J y) =
        φ.lTensor J' ((J.inclusion hle).rTensor M₁ y) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply]
  rw [hinc y₁, hinc y₂] at heq'
  have : Module.Finite R J' := Module.Finite.iff_fg.mpr hJ'
  have : Small.{u} J' := Module.Finite.small.{u} R J'
  let e : Shrink.{u} J' ≃ₗ[R] J' := Shrink.linearEquiv.{u} R J'
  have : Module.Finite R (Shrink.{u} J') := Module.Finite.equiv e.symm
  have hinjJ' : Function.Injective (φ.lTensor J') := by
    have hfactor : φ.lTensor J' =
        (TensorProduct.congr e (.refl R M₂)).toLinearMap ∘ₗ φ.lTensor (Shrink.{u} J') ∘ₗ
          (TensorProduct.congr e.symm (.refl R M₁)).toLinearMap := by ext; simp [e]
    rw [hfactor]
    exact (TensorProduct.congr e (.refl R M₂)).injective.comp
      ((h (Shrink.{u} J')).comp (TensorProduct.congr e.symm (.refl R M₁)).injective)
  have hy := hinjJ' heq'
  have hsub_inc (y : J ⊗[R] M₁) :
      J'.subtype.rTensor M₁ ((J.inclusion hle).rTensor M₁ y) = J.subtype.rTensor M₁ y := by
    rw [← LinearMap.rTensor_comp_apply]; rfl
  rw [← hsub_inc y₁, ← hsub_inc y₂, hy]

/-- Reduction of universal injectivity to finitely generated `R`-modules in the universe of `R`. -/
theorem of_fg {φ : M₁ →ₗ[R] M₂}
    (h : ∀ (N : Type u) [AddCommMonoid N] [Module R N] [Module.Finite R N],
      Function.Injective (φ.lTensor N)) : φ.UniversallyInjective :=
  fun N _ _ ↦ lTensor_injective_of_fg h N

/-- Universe invariance for `lTensor`: `φ.lTensor N` is injective for `N` in any universe `w`. -/
theorem lTensor_injective {φ : M₁ →ₗ[R] M₂} (hφ : φ.UniversallyInjective)
    (N : Type w) [AddCommMonoid N] [Module R N] : Function.Injective (φ.lTensor N) :=
  lTensor_injective_of_fg (fun N₀ _ _ _ ↦ hφ N₀) N

/-- Universe invariance for `rTensor`: `φ.rTensor N` is injective for `N` in any universe `w`. -/
theorem rTensor_injective {φ : M₁ →ₗ[R] M₂} (hφ : φ.UniversallyInjective)
    (N : Type w) [AddCommMonoid N] [Module R N] : Function.Injective (φ.rTensor N) :=
  (φ.lTensor_inj_iff_rTensor_inj N).mp (hφ.lTensor_injective N)

/-- Every universally injective `R`-linear map is injective. -/
theorem injective {φ : M₁ →ₗ[R] M₂} (hφ : φ.UniversallyInjective) : Function.Injective φ := by
  have hfactor : φ = (TensorProduct.lid R M₂).toLinearMap ∘ₗ
      φ.lTensor R ∘ₗ (TensorProduct.lid R M₁).symm.toLinearMap := by ext; simp
  rw [hfactor]
  exact (TensorProduct.lid R M₂).injective.comp
    ((hφ R).comp (TensorProduct.lid R M₁).symm.injective)

/-- Any `R`-linear map admitting an `R`-linear left inverse is universally injective. -/
theorem of_retract {φ : M₁ →ₗ[R] M₂} (ρ : M₂ →ₗ[R] M₁) (h : ρ ∘ₗ φ = LinearMap.id) :
    φ.UniversallyInjective := fun N _ _ ↦
  Function.LeftInverse.injective (g := ρ.lTensor N) fun z ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h, LinearMap.lTensor_id,
      LinearMap.id_apply]

end UniversallyInjective
end Semiring
end LinearMap
namespace Algebra
section Semiring

variable (R : Type u) (S : Type v) [CommSemiring R] [Semiring S] [Algebra R S]

/-- A central `R`-algebra `S` over a commutative semiring `R` is *universally injective* (or *pure*
over `R`) if `Algebra.linearMap R S : R →ₗ[R] S` is universally injective. -/
class UniversallyInjective : Prop where
  /-- The structure `R`-linear map `R →ₗ[R] S` is universally injective. -/
  out : (Algebra.linearMap R S).UniversallyInjective

/-- Definitional equivalence unfolding `Algebra.UniversallyInjective R S`. -/
theorem universallyInjective_def :
    Algebra.UniversallyInjective R S ↔ (Algebra.linearMap R S).UniversallyInjective :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Equivalence unfolding `Algebra.UniversallyInjective R S` to
`(Algebra.linearMap R S).UniversallyInjective`. -/
@[simp, grind =] theorem universallyInjective_iff :
    Algebra.UniversallyInjective R S ↔ (Algebra.linearMap R S).UniversallyInjective :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

private theorem mk_flip_one_eq_lTensor (N : Type w) [AddCommMonoid N] [Module R N] :
    (_root_.TensorProduct.mk R N S).flip (1 : S) =
      (Algebra.linearMap R S).lTensor N ∘ₗ (_root_.TensorProduct.rid R N).symm.toLinearMap := by
  ext; simp

private theorem mk_one_eq_rTensor (N : Type w) [AddCommMonoid N] [Module R N] :
    _root_.TensorProduct.mk R S N (1 : S) =
      (Algebra.linearMap R S).rTensor N ∘ₗ (_root_.TensorProduct.lid R N).symm.toLinearMap := by
  ext; simp

/-- An `R`-algebra `S` is universally injective if and only if `n ↦ n ⊗ₜ[R] 1` is injective for
every `R`-module `N` in the universe of `R`. -/
theorem universallyInjective_iff_mk_flip_injective :
    Algebra.UniversallyInjective R S ↔
      ∀ (N : Type u) [AddCommMonoid N] [Module R N],
        Function.Injective ((_root_.TensorProduct.mk R N S).flip (1 : S)) := by
  rw [universallyInjective_iff, LinearMap.universallyInjective_iff]
  refine forall_congr' fun N ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [mk_flip_one_eq_lTensor R S N, LinearMap.coe_comp, LinearEquiv.coe_coe,
    EquivLike.injective_comp]

/-- An `R`-algebra `S` is universally injective if and only if `n ↦ 1 ⊗ₜ[R] n` is injective for
every `R`-module `N` in the universe of `R`. -/
theorem universallyInjective_iff_tensorProduct_mk_injective :
    Algebra.UniversallyInjective R S ↔
      ∀ (N : Type u) [AddCommMonoid N] [Module R N],
        Function.Injective (_root_.TensorProduct.mk R S N (1 : S)) := by
  rw [universallyInjective_iff, LinearMap.universallyInjective_iff_rTensor]
  refine forall_congr' fun N ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [mk_one_eq_rTensor R S N, LinearMap.coe_comp, LinearEquiv.coe_coe,
    EquivLike.injective_comp]
namespace UniversallyInjective

variable {R S}

/-- Universe-polymorphic injectivity of `n ↦ n ⊗ₜ[R] 1` for `N` in any universe `w`. -/
theorem mk_flip_injective [h : Algebra.UniversallyInjective R S]
    (N : Type w) [AddCommMonoid N] [Module R N] :
    Function.Injective ((_root_.TensorProduct.mk R N S).flip (1 : S)) := by
  rw [mk_flip_one_eq_lTensor R S N]
  exact (h.out.lTensor_injective N).comp (_root_.TensorProduct.rid R N).symm.injective

/-- Universe-polymorphic injectivity of `n ↦ 1 ⊗ₜ[R] n` for `N` in any universe `w`. -/
theorem tensorProduct_mk_injective [h : Algebra.UniversallyInjective R S]
    (N : Type w) [AddCommMonoid N] [Module R N] :
    Function.Injective (_root_.TensorProduct.mk R S N (1 : S)) := by
  rw [mk_one_eq_rTensor R S N]
  exact (h.out.rTensor_injective N).comp (_root_.TensorProduct.lid R N).symm.injective

/-- If `S` is universally injective over `R`, then `algebraMap R S` is injective. -/
theorem algebraMap_injective [h : Algebra.UniversallyInjective R S] :
    Function.Injective (algebraMap R S) := h.out.injective

/-- An `R`-algebra admitting `σ : S →ₗ[R] R` with `σ 1 = 1` is universally injective over `R`. -/
theorem of_linearMap_apply_one (σ : S →ₗ[R] R) (hσ : σ 1 = 1) :
    Algebra.UniversallyInjective R S :=
  ⟨LinearMap.UniversallyInjective.of_retract σ (by ext; simp [hσ])⟩

/-- Every bijective `R`-algebra structure map is universally injective. -/
theorem of_bijective (h : Function.Bijective (algebraMap R S)) :
    Algebra.UniversallyInjective R S := by
  let e : R ≃ₗ[R] S := LinearEquiv.ofBijective (Algebra.linearMap R S) h
  exact ⟨LinearMap.UniversallyInjective.of_retract e.symm.toLinearMap
    (by ext; exact e.symm_apply_apply 1)⟩

/-- Triviality reflection: if `S ⊗[R] M` is subsingleton, then `M` is subsingleton. -/
theorem subsingleton_of_tensorProduct [Algebra.UniversallyInjective R S]
    {M : Type w} [AddCommMonoid M] [Module R M] (hM : Subsingleton (S ⊗[R] M)) : Subsingleton M :=
  (tensorProduct_mk_injective (R := R) (S := S) M).subsingleton

end UniversallyInjective
end Semiring
namespace UniversallyInjective

/-- Every commutative semiring is universally injective over itself. -/
instance self (R : Type u) [CommSemiring R] : Algebra.UniversallyInjective R R :=
  of_linearMap_apply_one LinearMap.id rfl

/-- Transitivity of universal injectivity along scalar towers across arbitrary universes. -/
theorem trans (R : Type u) (S : Type v) (T : Type w) [CommSemiring R] [CommSemiring S] [Semiring T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.UniversallyInjective R S] [Algebra.UniversallyInjective S T] :
    Algebra.UniversallyInjective R T := by
  rw [universallyInjective_iff_tensorProduct_mk_injective]
  intro N _ _
  let e : T ⊗[S] (S ⊗[R] N) ≃ₗ[R] T ⊗[R] N :=
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R S S T N).restrictScalars R
  have hfactor : _root_.TensorProduct.mk R T N (1 : T) =
      e.toLinearMap ∘ₗ (_root_.TensorProduct.mk S T (S ⊗[R] N) (1 : T)).restrictScalars R ∘ₗ
        _root_.TensorProduct.mk R S N (1 : S) := by ext; simp [e]
  rw [hfactor]
  exact e.injective.comp ((tensorProduct_mk_injective (R := S) (S := T) (S ⊗[R] N)).comp
    (tensorProduct_mk_injective (R := R) (S := S) N))

/-- Left-cancellation of universal injectivity along a scalar tower. -/
theorem of_restrictScalars (R : Type u) (S : Type v) (T : Type w)
    [CommSemiring R] [CommSemiring S] [Semiring T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.UniversallyInjective R T] : Algebra.UniversallyInjective R S := by
  rw [universallyInjective_iff_tensorProduct_mk_injective]
  intro N _ _
  let e : T ⊗[S] (S ⊗[R] N) ≃ₗ[R] T ⊗[R] N :=
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R S S T N).restrictScalars R
  have hfactor : _root_.TensorProduct.mk R T N (1 : T) =
      (e.toLinearMap ∘ₗ (_root_.TensorProduct.mk S T (S ⊗[R] N) (1 : T)).restrictScalars R) ∘ₗ
        _root_.TensorProduct.mk R S N (1 : S) := by ext; simp [e]
  have hinj : Function.Injective (_root_.TensorProduct.mk R T N (1 : T)) :=
    tensorProduct_mk_injective (R := R) (S := T) N
  rw [hfactor, LinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- Arbitrary cobase change preserves universal injectivity across universes. -/
instance baseChange {R : Type u} (R' : Type w) {S : Type v}
    [CommSemiring R] [CommSemiring R'] [Semiring S] [Algebra R R'] [Algebra R S]
    [Algebra.UniversallyInjective R S] : Algebra.UniversallyInjective R' (R' ⊗[R] S) := by
  rw [universallyInjective_iff_mk_flip_injective]
  intro N' _ _
  let _ : Module R N' := Module.compHom N' (algebraMap R R')
  have _ : IsScalarTower R R' N' :=
    ⟨fun r r' n' ↦ show (r • r') • n' = algebraMap R R' r • (r' • n') by
      rw [Algebra.smul_def, mul_smul]⟩
  let e : N' ⊗[R'] (R' ⊗[R] S) ≃ₗ[R'] N' ⊗[R] S :=
    _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R R' R' N' S
  have hcomp : e.toLinearMap.restrictScalars R ∘ₗ
      ((_root_.TensorProduct.mk R' N' (R' ⊗[R] S)).flip (1 : R' ⊗[R] S)).restrictScalars R =
        (_root_.TensorProduct.mk R N' S).flip (1 : S) := by
    ext n'; change e (n' ⊗ₜ[R'] (1 ⊗ₜ[R] 1)) = n' ⊗ₜ[R] 1; simp [e]
  have hinj : Function.Injective ((_root_.TensorProduct.mk R N' S).flip (1 : S)) :=
    mk_flip_injective (R := R) (S := S) N'
  rw [← hcomp, LinearMap.coe_comp] at hinj
  exact hinj.of_comp

end UniversallyInjective
end Algebra
namespace RingHom
section Semiring

/-- A homomorphism `f : R →+* S` of commutative semirings is *universally injective* (or *pure*)
if `S` is a universally injective `R`-algebra via `f.toAlgebra`. -/
@[algebraize RingHom.UniversallyInjective.toAlgebra]
def UniversallyInjective {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : Prop :=
  @Algebra.UniversallyInjective R S _ _ f.toAlgebra

/-- Definitional unfolding of `RingHom.UniversallyInjective` to `Algebra.UniversallyInjective`
via `f.toAlgebra`. -/
theorem universallyInjective_def {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : f.UniversallyInjective = @Algebra.UniversallyInjective R S _ _ f.toAlgebra :=
  rfl

/-- Helper lemma for `algebraize` turning `f.UniversallyInjective` into the algebra instance. -/
theorem UniversallyInjective.toAlgebra {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : f.UniversallyInjective) :
    @Algebra.UniversallyInjective R S _ _ f.toAlgebra := hf

/-- `algebraMap R S` is universally injective if and only if `S` is a universally injective
`R`-algebra. -/
@[simp, grind =]
theorem universallyInjective_algebraMap {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    [Algebra R S] :
    (algebraMap R S).UniversallyInjective ↔ Algebra.UniversallyInjective R S := by
  simp only [UniversallyInjective]; congr!; exact Algebra.algebra_ext _ _ fun _ ↦ rfl
namespace UniversallyInjective

variable {R : Type u} {S : Type v} {T : Type w}
  [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- Linear retraction criterion (`σ 1 = 1`) for `f : R →+* S`. -/
theorem of_linearMap_apply_one {f : R →+* S}
    (σ : @LinearMap R R _ _ (RingHom.id R) S R _ _ f.toAlgebra.toModule _) (hσ : σ 1 = 1) :
    f.UniversallyInjective := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.UniversallyInjective.of_linearMap_apply_one σ hσ

/-- Semiring left-inverse criterion (`g.comp f = RingHom.id R`) for `f : R →+* S`. -/
theorem of_leftInverse {f : R →+* S} {g : S →+* R} (hg : g.comp f = RingHom.id R) :
    f.UniversallyInjective := by
  let _ : Algebra R S := f.toAlgebra
  refine Algebra.UniversallyInjective.of_linearMap_apply_one
    { toFun := g, map_add' := map_add g, map_smul' := fun r s ↦ ?_ } (map_one g)
  change g (f r * s) = r * g s
  rw [map_mul, ← RingHom.comp_apply, hg, RingHom.id_apply]

/-- Every bijective homomorphism of commutative semirings is universally injective. -/
theorem of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.UniversallyInjective := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.UniversallyInjective.of_bijective hf

variable (R) in
/-- The identity homomorphism of any commutative semiring is universally injective. -/
theorem id : (RingHom.id R).UniversallyInjective := of_bijective Function.bijective_id

/-- Every universally injective homomorphism of commutative semirings is injective. -/
theorem injective {f : R →+* S} (hf : f.UniversallyInjective) : Function.Injective f := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.UniversallyInjective R S := hf
  exact Algebra.UniversallyInjective.algebraMap_injective

/-- Composition of universally injective homomorphisms across arbitrary universes. -/
theorem comp {f : R →+* S} {g : S →+* T}
    (hf : f.UniversallyInjective) (hg : g.UniversallyInjective) :
    (g.comp f).UniversallyInjective := by
  algebraize [f, g, g.comp f]; exact Algebra.UniversallyInjective.trans R S T

/-- Left-cancellation: if `g.comp f` is universally injective, then `f` is universally injective. -/
theorem of_comp {f : R →+* S} {g : S →+* T} (h : (g.comp f).UniversallyInjective) :
    f.UniversallyInjective := by
  algebraize [f, g, g.comp f]; exact Algebra.UniversallyInjective.of_restrictScalars R S T

end UniversallyInjective
end Semiring
end RingHom
section CohnCriterion
namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

private theorem exists_matrix_sol_of_finitePresentation_mk_injective
    (hfp : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
      Function.Injective (_root_.TensorProduct.mk R S M (1 : S)))
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R)
    (hs : ∃ s : Fin n → S, ∀ i, ∑ j, algebraMap R S (A i j) * s j = algebraMap R S (b i)) :
    ∃ r : Fin n → R, ∀ i, ∑ j, A i j * r j = b i := by
  obtain ⟨s, hs⟩ := hs
  let α : (Fin n → R) →ₗ[R] (Fin m → R) := Matrix.mulVecLin A
  let K : Submodule R (Fin m → R) := LinearMap.range α
  have hKfg : (LinearMap.ker K.mkQ).FG := by
    rw [Submodule.ker_mkQ]; change (LinearMap.range α).FG
    rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map α
  have : Module.FinitePresentation R ((Fin m → R) ⧸ K) :=
    Module.finitePresentation_of_free_of_surjective K.mkQ (Submodule.mkQ_surjective K) hKfg
  have hb_sum : b = ∑ i : Fin m, b i • Pi.single i (1 : R) := by
    ext i'; simp [Finset.sum_apply, Pi.single_apply]
  have hcol (j : Fin n) : α (Pi.single j (1 : R)) = ∑ i : Fin m, A i j • Pi.single i (1 : R) := by
    ext i'; simp [α, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  have htmul : (1 : S) ⊗ₜ[R] b = ∑ j : Fin n, s j ⊗ₜ[R] α (Pi.single j (1 : R)) := by
    conv_lhs => rw [hb_sum]
    rw [_root_.TensorProduct.tmul_sum]
    have hrow (i : Fin m) : (1 : S) ⊗ₜ[R] (b i • Pi.single i (1 : R)) =
        ∑ j : Fin n, (algebraMap R S (A i j) * s j) ⊗ₜ[R] Pi.single i (1 : R) := by
      rw [← _root_.TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← hs i]
      exact map_sum ((_root_.TensorProduct.mk R S (Fin m → R)).flip (Pi.single i 1)) _ _
    simp_rw [hrow]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcol j, _root_.TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Algebra.smul_def, _root_.TensorProduct.smul_tmul]
  have hzero : _root_.TensorProduct.mk R S ((Fin m → R) ⧸ K) (1 : S) (K.mkQ b) = 0 := by
    change K.mkQ.lTensor S ((1 : S) ⊗ₜ[R] b) = 0
    rw [htmul, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmem : K.mkQ (α (Pi.single j (1 : R))) = 0 :=
      (Submodule.Quotient.mk_eq_zero K).mpr (LinearMap.mem_range_self α _)
    simp [hmem]
  have hbK : K.mkQ b = 0 := hfp ((Fin m → R) ⧸ K) (hzero.trans (map_zero _).symm)
  obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero K).mp hbK
  exact ⟨r, fun i ↦ by simpa [α, Matrix.mulVec, dotProduct] using congrFun hr i⟩

private theorem universallyInjective_of_forall_matrix
    (hmat : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R),
      (∃ s : Fin n → S, ∀ i, ∑ j, algebraMap R S (A i j) * s j = algebraMap R S (b i)) →
        ∃ r : Fin n → R, ∀ i, ∑ j, A i j * r j = b i) :
    Algebra.UniversallyInjective R S := by
  rw [universallyInjective_iff]
  refine LinearMap.UniversallyInjective.of_fg fun N _ _ _ ↦ ?_
  rw [LinearMap.lTensor_inj_iff_rTensor_inj]
  suffices Function.Injective (_root_.TensorProduct.mk R S N (1 : S)) by
    rwa [mk_one_eq_rTensor R S N, LinearMap.coe_comp, LinearEquiv.coe_coe,
      EquivLike.injective_comp] at this
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := N)
  let π : (Fin m → R) →ₗ[R] N := Fintype.linearCombination R v
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  obtain ⟨b, rfl⟩ := hπ x
  have hker : (1 : S) ⊗ₜ[R] b ∈ LinearMap.ker (π.lTensor S) := by simpa [LinearMap.mem_ker] using hx
  obtain ⟨z, hz⟩ :=
    (lTensor_exact S (LinearMap.exact_subtype_ker_map π) hπ ((1 : S) ⊗ₜ[R] b)).mp hker
  obtain ⟨n, s, k, rfl⟩ := _root_.TensorProduct.exists_sum_tmul_eq z
  let A : Matrix (Fin m) (Fin n) R := Matrix.of fun i j ↦ (k j : Fin m → R) i
  have hsolS : ∀ i : Fin m, ∑ j : Fin n, algebraMap R S (A i j) * s j = algebraMap R S (b i) := by
    intro i
    let eval_i : S ⊗[R] (Fin m → R) →ₗ[R] S :=
      (_root_.TensorProduct.rid R S).toLinearMap ∘ₗ (LinearMap.proj i).lTensor S
    simpa [eval_i, A, map_sum, Algebra.smul_def] using (congrArg eval_i hz.symm).symm
  obtain ⟨r, hr⟩ := hmat m n A b ⟨s, hsolS⟩
  have hb_ker : b = ∑ j : Fin n, r j • (k j : Fin m → R) := by
    ext i; simpa [A, Finset.sum_apply, mul_comm] using (hr i).symm
  rw [hb_ker, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, (k j).property, smul_zero]

/-- **Cohn's purity theorem (`List.TFAE` algebra version)**. -/
theorem universallyInjective_tfae :
    List.TFAE
      [Algebra.UniversallyInjective R S,
       ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
         Function.Injective (_root_.TensorProduct.mk R S M (1 : S)),
       ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R),
         (∃ s : Fin n → S, ∀ i, ∑ j, algebraMap R S (A i j) * s j = algebraMap R S (b i)) →
           ∃ r : Fin n → R, ∀ i, ∑ j, A i j * r j = b i] := by
  tfae_have 1 → 2 := fun _ M _ _ _ ↦ UniversallyInjective.tensorProduct_mk_injective M
  tfae_have 2 → 3 := exists_matrix_sol_of_finitePresentation_mk_injective R S
  tfae_have 3 → 1 := universallyInjective_of_forall_matrix R S
  tfae_finish

/-- An `R`-algebra `S` is universally injective if and only if `m ↦ 1 ⊗ₜ[R] m` is injective on
every finitely presented `R`-module `M` in the universe of `R`. -/
theorem universallyInjective_iff_finitePresentation :
    Algebra.UniversallyInjective R S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
        Function.Injective (_root_.TensorProduct.mk R S M (1 : S)) :=
  (universallyInjective_tfae R S).out 1 2

/-- **Cohn's equational criterion (`Algebra` version)**: `S` is universally injective over `R`
if and only if every finite linear system over `R` with a solution in `S` already has a solution
in `R`. -/
theorem universallyInjective_iff_forall_matrix :
    Algebra.UniversallyInjective R S ↔
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R),
        (∃ s : Fin n → S, ∀ i, ∑ j, algebraMap R S (A i j) * s j = algebraMap R S (b i)) →
          ∃ r : Fin n → R, ∀ i, ∑ j, A i j * r j = b i :=
  (universallyInjective_tfae R S).out 1 3

/-- Injectivity of `m ↦ 1 ⊗ₜ[R] m` on all finitely presented `R`-modules is equivalent to Cohn's
matrix-equation criterion for the `R`-algebra `S`. -/
theorem finitePresentation_mk_injective_iff_forall_matrix :
    (∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
        Function.Injective (_root_.TensorProduct.mk R S M (1 : S))) ↔
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R),
        (∃ s : Fin n → S, ∀ i, ∑ j, algebraMap R S (A i j) * s j = algebraMap R S (b i)) →
          ∃ r : Fin n → R, ∀ i, ∑ j, A i j * r j = b i :=
  (universallyInjective_tfae R S).out 2 3

end Algebra
namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)

/-- **Cohn's purity theorem (`List.TFAE` ring-homomorphism version)** for `f : R →+* S`. -/
theorem universallyInjective_tfae :
    List.TFAE
      [f.UniversallyInjective,
       let _ := f.toAlgebra
       ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
         Function.Injective (TensorProduct.mk R S M (1 : S)),
       ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R),
         (∃ s : Fin n → S, ∀ i, ∑ j, f (A i j) * s j = f (b i)) →
           ∃ r : Fin n → R, ∀ i, ∑ j, A i j * r j = b i] := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.universallyInjective_tfae R S

/-- A ring homomorphism `f : R →+* S` is universally injective if and only if `m ↦ 1 ⊗ₜ[R] m` is
injective on every finitely presented `R`-module `M` in the universe of `R`. -/
theorem universallyInjective_iff_finitePresentation :
    f.UniversallyInjective ↔
      let _ := f.toAlgebra
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
        Function.Injective (TensorProduct.mk R S M (1 : S)) := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.universallyInjective_iff_finitePresentation R S

/-- **Cohn's equational criterion (`RingHom` version)**: `f : R →+* S` is universally injective if
and only if every finite linear system over `R` solved in `S` already has a solution in `R`. -/
theorem universallyInjective_iff_forall_matrix :
    f.UniversallyInjective ↔
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R),
        (∃ s : Fin n → S, ∀ i, ∑ j, f (A i j) * s j = f (b i)) →
          ∃ r : Fin n → R, ∀ i, ∑ j, A i j * r j = b i := by
  let _ : Algebra R S := f.toAlgebra; exact Algebra.universallyInjective_iff_forall_matrix R S

/-- Injectivity of `m ↦ 1 ⊗ₜ[R] m` on all finitely presented `R`-modules is equivalent to Cohn's
matrix-equation criterion for `f : R →+* S`. -/
theorem finitePresentation_mk_injective_iff_forall_matrix :
    (let _ := f.toAlgebra
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
        Function.Injective (TensorProduct.mk R S M (1 : S))) ↔
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R),
        (∃ s : Fin n → S, ∀ i, ∑ j, f (A i j) * s j = f (b i)) →
          ∃ r : Fin n → R, ∀ i, ∑ j, A i j * r j = b i := by
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.finitePresentation_mk_injective_iff_forall_matrix R S

end RingHom
end CohnCriterion
section CyclicPurityAndFaithfullyFlat

/-- Cyclic purity for universally injective algebras: `(I.map (algebraMap R S)).comap _ = I`. -/
theorem Ideal.comap_map_eq_self_of_universallyInjective {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.UniversallyInjective R S] (I : Ideal R) :
    (I.map (algebraMap R S)).comap (algebraMap R S) = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  let ψ : S ⊗[R] (R ⧸ I) →ₗ[R] S ⧸ I.map (algebraMap R S) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.toLinearMap.restrictScalars R
  have hinj : Function.Injective (ψ ∘ₗ TensorProduct.mk R S (R ⧸ I) (1 : S)) := by
    rw [LinearMap.coe_comp]
    exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.injective.comp
      (Algebra.UniversallyInjective.tensorProduct_mk_injective (R ⧸ I))
  intro x hx
  rw [Ideal.mem_comap] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  apply hinj
  have hzero : (ψ ∘ₗ TensorProduct.mk R S (R ⧸ I) (1 : S)) x = 0 := by
    simp [ψ, ← Algebra.algebraMap_eq_smul_one, hx]
  simpa using hzero
namespace RingHom.UniversallyInjective

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}

/-- **Cyclic purity**: `(I.map f).comap f = I` for every ideal `I` of `R`. -/
theorem comap_map_eq (hf : f.UniversallyInjective) (I : Ideal R) : (I.map f).comap f = I := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.UniversallyInjective R S := hf
  exact Ideal.comap_map_eq_self_of_universallyInjective I

/-- Every universally injective homomorphism of commutative rings is cyclically pure
(`RingHom.IsCyclicallyPure`). -/
theorem isCyclicallyPure (hf : f.UniversallyInjective) : f.IsCyclicallyPure :=
  hf.comap_map_eq

/-- An ideal `I` of `R` extends to `⊤` along a universally injective map `f` iff `I = ⊤`. -/
theorem map_eq_top_iff (hf : f.UniversallyInjective) {I : Ideal R} : I.map f = ⊤ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Ideal.map_top f⟩
  rwa [Ideal.eq_top_iff_one, ← hf.comap_map_eq I, Ideal.mem_comap, map_one, ← Ideal.eq_top_iff_one]

/-- Proper ideals of `R` remain proper upon extension along a universally injective map. -/
theorem map_ne_top (hf : f.UniversallyInjective) {I : Ideal R} (hI : I ≠ ⊤) : I.map f ≠ ⊤ :=
  mt hf.map_eq_top_iff.mp hI

/-- Every universally injective ring homomorphism reflects units (`IsUnit (f r) ↔ IsUnit r`). -/
theorem isUnit_map_iff (hf : f.UniversallyInjective) (r : R) : IsUnit (f r) ↔ IsUnit r := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.span_singleton_eq_top, ← hf.map_eq_top_iff,
    Ideal.map_span, Set.image_singleton]

/-- Every maximal ideal of `R` is the contraction of a maximal ideal of `S` along `f`. -/
theorem exists_isMaximal_comap_eq (hf : f.UniversallyInjective) (m : Ideal R) [hm : m.IsMaximal] :
    ∃ (M : Ideal S) (_ : M.IsMaximal), M.comap f = m := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (m.map f) (hf.map_ne_top hm.ne_top)
  have hm_le : m ≤ M.comap f := (hf.comap_map_eq m).symm.trans_le (Ideal.comap_mono hle)
  exact ⟨M, hM, (hm.eq_of_le (Ideal.comap_ne_top f hM.ne_top) hm_le).symm⟩

end RingHom.UniversallyInjective

section CyclicPurityBridges

/-- Over a commutative ring `R` and an `R`-algebra `S` (with `[Ring S]`), module-theoretic universal
injectivity `Algebra.UniversallyInjective R S` is equivalent to purity `Algebra.IsPure R S`. -/
theorem Algebra.universallyInjective_iff_isPure {R : Type u} {S : Type v}
    [CommRing R] [Ring S] [Algebra R S] :
    Algebra.UniversallyInjective R S ↔ Algebra.IsPure R S := by
  rw [Algebra.universallyInjective_iff_tensorProduct_mk_injective, Algebra.isPure_iff]
  refine ⟨fun h M _ _ ↦ h M, fun h M _ _ ↦ ?_⟩
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  exact h (M := M)

/-- Every pure `R`-algebra (`Algebra.IsPure R S`) is universally injective
(`Algebra.UniversallyInjective R S`). -/
theorem Algebra.IsPure.universallyInjective {R : Type u} {S : Type v}
    [CommRing R] [Ring S] [Algebra R S] [h : Algebra.IsPure R S] :
    Algebra.UniversallyInjective R S :=
  Algebra.universallyInjective_iff_isPure.mpr h

/-- Every universally injective `R`-algebra over a commutative ring `R` is pure
(`Algebra.IsPure R S`). -/
theorem Algebra.UniversallyInjective.isPure {R : Type u} {S : Type v}
    [CommRing R] [Ring S] [Algebra R S] [h : Algebra.UniversallyInjective R S] :
    Algebra.IsPure R S :=
  Algebra.universallyInjective_iff_isPure.mp h

/-- Every linearly split `R`-algebra (`Algebra.IsLinearlySplit R S`) over a commutative semiring
`R` is universally injective (`Algebra.UniversallyInjective R S`). -/
theorem Algebra.IsLinearlySplit.universallyInjective {R : Type u} {S : Type v}
    [CommSemiring R] [Semiring S] [Algebra R S] [Algebra.IsLinearlySplit R S] :
    Algebra.UniversallyInjective R S :=
  Algebra.UniversallyInjective.of_linearMap_apply_one
    (Algebra.IsLinearlySplit.retraction R S) (Algebra.IsLinearlySplit.retraction_one R S)

end CyclicPurityBridges

namespace Algebra.UniversallyInjective

/-- Every faithfully flat `R`-algebra is universally injective over `R`. -/
instance of_faithfullyFlat {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] :
    Algebra.UniversallyInjective R S := by
  rw [Algebra.universallyInjective_iff_tensorProduct_mk_injective]
  intro N _ _
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  exact Module.FaithfullyFlat.tensorProduct_mk_injective N

end Algebra.UniversallyInjective

/-- **Faithful flatness via purity (`Algebra` version)**. -/
theorem Module.FaithfullyFlat.iff_flat_and_universallyInjective {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    Module.FaithfullyFlat R S ↔ Module.Flat R S ∧ Algebra.UniversallyInjective R S := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hflat, hpure⟩ ↦ ?_⟩
  rw [← RingHom.faithfullyFlat_algebraMap_iff]
  have hf_flat : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr hflat
  have hf_pure : (algebraMap R S).UniversallyInjective :=
    RingHom.universallyInjective_algebraMap.mpr hpure
  refine RingHom.FaithfullyFlat.of_flat_of_forall_isMaximal_mem_range_comap hf_flat fun m hm ↦ ?_
  obtain ⟨M, hM, hcomap⟩ := hf_pure.exists_isMaximal_comap_eq m
  exact ⟨⟨M, hM.isPrime⟩, PrimeSpectrum.ext hcomap⟩

/-- **Faithful flatness via purity (`RingHom` version)**. -/
theorem RingHom.faithfullyFlat_iff_flat_and_universallyInjective {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} :
    f.FaithfullyFlat ↔ f.Flat ∧ f.UniversallyInjective := by
  let _ : Algebra R S := f.toAlgebra
  rw [← f.algebraMap_toAlgebra, RingHom.faithfullyFlat_algebraMap_iff,
    RingHom.flat_algebraMap_iff, RingHom.universallyInjective_algebraMap,
    Module.FaithfullyFlat.iff_flat_and_universallyInjective]

/-- **Olivier's pure epimorphism theorem (`Algebra` version)**. -/
theorem Algebra.universallyInjective_and_isEpi_iff_bijective {R : Type u} {S : Type v}
    [CommRing R] [Ring S] [Algebra R S] :
    Algebra.UniversallyInjective R S ∧ Algebra.IsEpi R S ↔
      Function.Bijective (algebraMap R S) := by
  refine ⟨fun ⟨hpure, hepi⟩ ↦ ⟨hpure.algebraMap_injective, fun s ↦ ?_⟩, fun hbij ↦
    ⟨Algebra.UniversallyInjective.of_bijective hbij,
     Algebra.isEpi_of_surjective_algebraMap R S hbij.2⟩⟩
  let I : Submodule R S := LinearMap.range (Algebra.linearMap R S)
  have hq1 : I.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero I).mpr ⟨1, map_one (algebraMap R S)⟩
  have htmul : _root_.TensorProduct.mk R S (S ⧸ I) (1 : S) (I.mkQ s) = 0 := by
    change I.mkQ.lTensor S ((1 : S) ⊗ₜ[R] s) = 0
    rw [(Algebra.isEpi_iff_forall_one_tmul_eq R S).mp hepi s, LinearMap.lTensor_tmul, hq1,
      _root_.TensorProduct.tmul_zero]
  exact (Submodule.Quotient.mk_eq_zero I).mp
    (hpure.tensorProduct_mk_injective (S ⧸ I) (htmul.trans (map_zero _).symm))

/-- **Olivier's pure epimorphism theorem (`RingHom` version)**. -/
theorem RingHom.universallyInjective_and_isEpimorphism_iff_bijective {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} :
    f.UniversallyInjective ∧ f.IsEpimorphism ↔ Function.Bijective f := by
  rw [f.isEpimorphism_def]
  let _ : Algebra R S := f.toAlgebra
  exact Algebra.universallyInjective_and_isEpi_iff_bijective (R := R) (S := S)

end CyclicPurityAndFaithfullyFlat
namespace Algebra.UniversallyInjective
section ModuleReflection

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.UniversallyInjective R S]

/-- Surjectivity reflection: if `α.lTensor S` is surjective, then `α` is surjective. -/
theorem surjective_of_lTensor {M₁ : Type v₁} {M₂ : Type v₂}
    [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁] [Module R M₂]
    {α : M₁ →ₗ[R] M₂} (hα : Function.Surjective (α.lTensor S)) : Function.Surjective α := by
  have hqα : (LinearMap.range α).mkQ ∘ₗ α = 0 := by ext; simp
  have hsub : Subsingleton (S ⊗[R] (M₂ ⧸ LinearMap.range α)) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective S (Submodule.mkQ_surjective _) y
    obtain ⟨w, rfl⟩ := hα z
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hqα, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  have : Subsingleton (M₂ ⧸ LinearMap.range α) :=
    subsingleton_of_tensorProduct (R := R) (S := S) hsub
  rwa [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top] at this

/-- Module finiteness reflection: if `S ⊗[R] M` is finite over `S`, then `M` is finite over `R`. -/
theorem finite_of_tensorProduct {M : Type w} [AddCommGroup M] [Module R M]
    (hM : Module.Finite S (S ⊗[R] M)) : Module.Finite R M := by
  obtain ⟨n, v, hv⟩ := @Module.Finite.exists_fin S (S ⊗[R] M) _ _ _ hM
  choose k t m hm using fun i : Fin n ↦ _root_.TensorProduct.exists_sum_tmul_eq (v i)
  let π : ((Σ i : Fin n, Fin (k i)) → R) →ₗ[R] M :=
    Fintype.linearCombination R fun p ↦ m p.1 p.2
  have hπS : Function.Surjective (π.lTensor S) := by
    rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.range_eq_top, _root_.eq_top_iff, ← hv,
      Submodule.span_le, Set.range_subset_iff]
    intro i
    refine ⟨∑ j : Fin (k i), t i j ⊗ₜ[R] Pi.single (⟨i, j⟩ : Σ i' : Fin n, Fin (k i')) 1, ?_⟩
    simp [π, Fintype.linearCombination_apply, Pi.single_apply, hm i]
  exact Module.Finite.of_surjective π (surjective_of_lTensor (R := R) (S := S) hπS)

/-- Finite algebra generation reflection along a universally injective `R`-algebra `S`. -/
theorem finiteType_of_tensorProduct {A : Type w} [CommRing A] [Algebra R A]
    (hA : Algebra.FiniteType S (S ⊗[R] A)) : Algebra.FiniteType R A := by
  obtain ⟨s, hs⟩ := hA.out
  choose k t a ha using fun x : s ↦ _root_.TensorProduct.exists_sum_tmul_eq x.1
  let ψ : MvPolynomial (Σ x : s, Fin (k x)) R →ₐ[R] A := MvPolynomial.aeval fun p ↦ a p.1 p.2
  apply Algebra.FiniteType.of_surjective ψ
  have hψS : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S) ψ) := by
    rw [← AlgHom.range_eq_top, _root_.eq_top_iff, ← hs, Algebra.adjoin_le_iff]
    intro x hx
    let i : s := ⟨x, hx⟩
    exact ⟨∑ j : Fin (k i), t i j ⊗ₜ[R] MvPolynomial.X ⟨i, j⟩, by simp [ψ, ← ha i, i]⟩
  exact surjective_of_lTensor (R := R) (S := S) (α := ψ.toLinearMap) hψS

end ModuleReflection
end Algebra.UniversallyInjective
namespace RingHom.UniversallyInjective
section Reflection

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}

/-- Triviality reflection along a universally injective ring homomorphism `f : R →+* S`. -/
theorem subsingleton_of_tensorProduct (hf : f.UniversallyInjective) :
    let _ := f.toAlgebra
    ∀ {M : Type w} [AddCommMonoid M] [Module R M], Subsingleton (S ⊗[R] M) → Subsingleton M :=
  fun hM ↦ @Algebra.UniversallyInjective.subsingleton_of_tensorProduct R S _ _ f.toAlgebra hf
    _ _ _ hM

/-- Surjectivity reflection along a universally injective ring homomorphism `f : R →+* S`. -/
theorem surjective_of_lTensor (hf : f.UniversallyInjective) :
    let _ := f.toAlgebra
    ∀ {M₁ : Type v₁} {M₂ : Type v₂} [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁] [Module R M₂]
      {α : M₁ →ₗ[R] M₂}, Function.Surjective (α.lTensor S) → Function.Surjective α :=
  fun hα ↦ @Algebra.UniversallyInjective.surjective_of_lTensor R S _ _ f.toAlgebra hf
    _ _ _ _ _ _ _ hα

/-- Module finiteness reflection along a universally injective ring homomorphism `f : R →+* S`. -/
theorem finite_of_tensorProduct (hf : f.UniversallyInjective) :
    let _ := f.toAlgebra
    ∀ {M : Type w} [AddCommGroup M] [Module R M],
      Module.Finite S (S ⊗[R] M) → Module.Finite R M :=
  fun hM ↦ @Algebra.UniversallyInjective.finite_of_tensorProduct R S _ _ f.toAlgebra hf _ _ _ hM

end Reflection
section MetaPropertiesAndDescent

/-- Universal injectivity contains all identity ring homomorphisms. -/
theorem containsIdentities : ContainsIdentities.{u} UniversallyInjective := fun R _ ↦ id R

/-- Universal injectivity is stable under composition of ring homomorphisms. -/
theorem stableUnderComposition : StableUnderComposition.{u} UniversallyInjective :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hf.comp hg

/-- Universal injectivity respects ring isomorphisms on the left and right. -/
theorem respectsIso : RespectsIso.{u} UniversallyInjective :=
  stableUnderComposition.respectsIso fun e ↦ of_bijective e.bijective

/-- Universal injectivity is stable under arbitrary cobase change. -/
theorem isStableUnderBaseChange : IsStableUnderBaseChange.{u} UniversallyInjective := by
  refine IsStableUnderBaseChange.mk respectsIso fun R S T _ _ _ _ _ h ↦ ?_
  rw [universallyInjective_algebraMap] at h ⊢; infer_instance

/-- **Pure descent of injectivity** along universally injective base change. -/
theorem codescendsAlong_injective :
    CodescendsAlong.{u} (fun f ↦ Function.Injective f) UniversallyInjective := by
  refine CodescendsAlong.mk _ injective_respectsIso fun R S T _ _ _ _ _ hS hST ↦ ?_
  have hcomp : (algebraMap S (S ⊗[R] T)).comp (algebraMap R S) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap R T) := by
    ext r; simp [Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hinj : Function.Injective ((algebraMap S (S ⊗[R] T)).comp (algebraMap R S)) :=
    hST.comp hS.injective
  rw [hcomp, RingHom.coe_comp] at hinj
  exact Function.Injective.of_comp hinj

/-- **Pure descent of surjectivity** along universally injective base change. -/
theorem codescendsAlong_surjective :
    CodescendsAlong.{u} (fun f ↦ Function.Surjective f) UniversallyInjective := by
  refine CodescendsAlong.mk _ surjective_respectsIso fun R S T _ _ _ _ _ hS hST ↦ ?_
  rw [universallyInjective_algebraMap] at hS
  have hfactor : LinearMap.lTensor S (Algebra.linearMap R T) =
      Algebra.linearMap S (S ⊗[R] T) ∘ₗ
        (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap := by ext; simp
  have hsurj : Function.Surjective (LinearMap.lTensor S (Algebra.linearMap R T)) := by
    rw [hfactor]; exact hST.comp (TensorProduct.AlgebraTensorModule.rid R S S).surjective
  exact hS.surjective_of_lTensor hsurj

/-- **Pure descent of bijectivity** along universally injective base change. -/
theorem codescendsAlong_bijective :
    CodescendsAlong.{u} (fun f ↦ Function.Bijective f) UniversallyInjective :=
  CodescendsAlong.and codescendsAlong_injective codescendsAlong_surjective

/-- **Pure descent of universal injectivity** along universally injective base change. -/
theorem codescendsAlong_universallyInjective :
    CodescendsAlong.{u} UniversallyInjective UniversallyInjective := by
  refine CodescendsAlong.mk _ respectsIso fun R S T _ _ _ _ _ hS hST ↦ ?_
  have hcomp : (algebraMap S (S ⊗[R] T)).comp (algebraMap R S) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap R T) := by
    ext r; simp [Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hpure : ((algebraMap S (S ⊗[R] T)).comp (algebraMap R S)).UniversallyInjective :=
    hS.comp hST
  rw [hcomp] at hpure
  exact of_comp hpure

/-- **Pure descent of module finiteness** (`RingHom.Finite`). -/
theorem codescendsAlong_finite : CodescendsAlong.{u} RingHom.Finite UniversallyInjective := by
  refine CodescendsAlong.mk _ finite_respectsIso fun R S T _ _ _ _ _ hS hST ↦ ?_
  rw [universallyInjective_algebraMap] at hS; rw [finite_algebraMap] at hST ⊢
  exact hS.finite_of_tensorProduct hST

/-- **Pure descent of finite algebra generation** (`RingHom.FiniteType`). -/
theorem codescendsAlong_finiteType :
    CodescendsAlong.{u} RingHom.FiniteType UniversallyInjective := by
  refine CodescendsAlong.mk _ finiteType_respectsIso fun R S T _ _ _ _ _ hS hST ↦ ?_
  rw [universallyInjective_algebraMap] at hS; rw [finiteType_algebraMap] at hST ⊢
  exact hS.finiteType_of_tensorProduct hST

/-- Localization at any multiplicative submonoid of the source preserves universal injectivity. -/
theorem localizationPreserves : LocalizationPreserves.{u} UniversallyInjective :=
  isStableUnderBaseChange.localizationPreserves

/-- **Zariski source locality** for `RingHom.UniversallyInjective`. -/
theorem ofLocalizationSpan : OfLocalizationSpan.{u} UniversallyInjective := by
  refine OfLocalizationSpan.mk UniversallyInjective respectsIso fun {R S} _ _ _ s hs H ↦ ?_
  rw [universallyInjective_algebraMap, Algebra.universallyInjective_iff_mk_flip_injective]
  intro N _ _
  let φ : N →ₗ[R] N ⊗[R] S := (TensorProduct.mk R N S).flip (1 : S)
  refine injective_of_isLocalized_span s hs
    (fun r : s ↦ Localization.Away r.1 ⊗[R] N)
    (fun r : s ↦ TensorProduct.mk R (Localization.Away r.1) N 1)
    (fun r : s ↦ Localization.Away r.1 ⊗[R] (N ⊗[R] S))
    (fun r : s ↦ TensorProduct.mk R (Localization.Away r.1) (N ⊗[R] S) 1) φ fun r ↦ ?_
  let A := Localization.Away r.1
  have hmap : IsLocalizedModule.map (Submonoid.powers r.1)
      (TensorProduct.mk R A N 1) (TensorProduct.mk R A (N ⊗[R] S) 1) φ = φ.lTensor A := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers r.1)
      (TensorProduct.mk R A N 1) (TensorProduct.mk R A (N ⊗[R] S) 1)
    ext n
    change (IsLocalizedModule.map (Submonoid.powers r.1) (TensorProduct.mk R A N 1)
      (TensorProduct.mk R A (N ⊗[R] S) 1) φ) (TensorProduct.mk R A N 1 n) =
        TensorProduct.mk R A (N ⊗[R] S) 1 (φ n)
    rw [IsLocalizedModule.map_apply]
  rw [hmap]
  have hpureA : Algebra.UniversallyInjective A (A ⊗[R] S) :=
    universallyInjective_algebraMap.mp (H r.1 r.2)
  let e : (A ⊗[R] N) ⊗[A] (A ⊗[R] S) ≃ₗ[R] A ⊗[R] (N ⊗[R] S) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A (A ⊗[R] N) S).restrictScalars R ≪≫ₗ
      TensorProduct.assoc R A N S
  have hfactor : φ.lTensor A =
      e.toLinearMap ∘ₗ ((TensorProduct.mk A (A ⊗[R] N) (A ⊗[R] S)).flip 1).restrictScalars R := by
    apply TensorProduct.ext'; intro a n; simp [e, φ, Algebra.TensorProduct.one_def]
  rw [hfactor]
  exact e.injective.comp (hpureA.mk_flip_injective (A ⊗[R] N))

/-- **Failure of Zariski locality on the algebraic target** (`ℚ →+* ℚ ⧸ ⊤`, `s = ∅`). -/
theorem not_ofLocalizationSpanTarget :
    ¬ OfLocalizationSpanTarget.{0} RingHom.UniversallyInjective := by
  intro hloc
  let f : ℚ →+* ℚ ⧸ (⊤ : Ideal ℚ) := algebraMap ℚ (ℚ ⧸ (⊤ : Ideal ℚ))
  have hsub : Subsingleton (ℚ ⧸ (⊤ : Ideal ℚ)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  have hf : f.UniversallyInjective := hloc f ∅ (Subsingleton.elim _ _) fun r ↦ r.2.elim
  exact zero_ne_one (hf.injective (Subsingleton.elim (f 0) (f 1)))

end MetaPropertiesAndDescent
end RingHom.UniversallyInjective
section PurityWitnesses

namespace TrivSqZeroExt

/-- Every `TrivSqZeroExt R M` is universally injective over `R` via `TrivSqZeroExt.fstHom`. -/
instance instUniversallyInjective (R : Type u) (M : Type v)
    [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    Algebra.UniversallyInjective R (TrivSqZeroExt R M) :=
  Algebra.UniversallyInjective.of_linearMap_apply_one
    (TrivSqZeroExt.fstHom R R M).toLinearMap (map_one (TrivSqZeroExt.fstHom R R M))

end TrivSqZeroExt

/-- The inclusion `ℤ →+* TrivSqZeroExt ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})` is universally injective. -/
theorem TrivSqZeroExt.universallyInjective_algebraMap_int_quotientTwo :
    (algebraMap ℤ (TrivSqZeroExt ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))).UniversallyInjective :=
  RingHom.universallyInjective_algebraMap.mpr inferInstance

private theorem one_ne_zero_quotient_span_two : (1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  omega

/-- `TrivSqZeroExt ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})` is not flat over `ℤ` (`inr 1` is `2`-torsion). -/
theorem TrivSqZeroExt.not_flat_algebraMap_int_quotientTwo :
    ¬ (algebraMap ℤ (TrivSqZeroExt ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  intro hflat
  let Q := ℤ ⧸ Ideal.span {(2 : ℤ)}
  let S := TrivSqZeroExt ℤ Q
  let μ : ℤ →ₗ[ℤ] ℤ := LinearMap.lsmul ℤ ℤ (2 : ℤ)
  have hμ : Function.Injective μ := mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0)
  have hinj : Function.Injective (μ.lTensor S) :=
    Module.Flat.lTensor_preserves_injective_linearMap μ hμ
  let ε : S := TrivSqZeroExt.inr (1 : Q)
  have hε_ne : ε ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 := fun h0 ↦ by
    have hε0 : ε = 0 := by simpa using congrArg (TensorProduct.rid ℤ S) h0
    have h1 : (1 : Q) = 0 := by simpa [ε] using congrArg TrivSqZeroExt.snd hε0
    exact one_ne_zero_quotient_span_two h1
  apply hε_ne (hinj ?_)
  have h21 : (2 : ℤ) • (1 : Q) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) ((2 : ℤ) * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self (2 : ℤ)
  have h2ε : (2 : ℤ) • ε = 0 := TrivSqZeroExt.ext rfl h21
  calc
    μ.lTensor S (ε ⊗ₜ[ℤ] (1 : ℤ)) = ε ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) := by simp [μ]
    _ = ((2 : ℤ) • ε) ⊗ₜ[ℤ] (1 : ℤ) := by rw [← TensorProduct.smul_tmul]
    _ = 0 := by rw [h2ε, TensorProduct.zero_tmul]
    _ = μ.lTensor S 0 := (map_zero _).symm

/-- `algebraMap ℤ (TrivSqZeroExt ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))` is not faithfully flat. -/
theorem TrivSqZeroExt.not_faithfullyFlat_algebraMap_int_quotientTwo :
    ¬ (algebraMap ℤ (TrivSqZeroExt ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))).FaithfullyFlat :=
  fun h ↦ TrivSqZeroExt.not_flat_algebraMap_int_quotientTwo h.flat

/-- `algebraMap ℤ ℚ` is not universally injective (`ℚ ⊗[ℤ] (ℤ ⧸ (2))` vanishes). -/
theorem RingHom.UniversallyInjective.not_universallyInjective_algebraMap_int_rat :
    ¬ (algebraMap ℤ ℚ).UniversallyInjective := by
  rw [RingHom.universallyInjective_algebraMap]
  intro hpure
  let Q := ℤ ⧸ Ideal.span {(2 : ℤ)}
  have hsub : Subsingleton (ℚ ⊗[ℤ] Q) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hq : q = (2 : ℤ) • (q / 2) := by
        simp [zsmul_eq_mul, mul_div_cancel₀ _ (two_ne_zero' ℚ)]
      have hx : (2 : ℤ) • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) k = 0 := by
        change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (2 * k) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨k, rfl⟩)
      rw [hq, TensorProduct.smul_tmul, hx, TensorProduct.tmul_zero]
    | add u v hu hv => rw [hu, hv, add_zero]
  have hQ : Subsingleton Q := hpure.subsingleton_of_tensorProduct hsub
  exact one_ne_zero_quotient_span_two (Subsingleton.elim (1 : Q) (0 : Q))

end PurityWitnesses
