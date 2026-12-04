module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Basic

import PaperLib.LinearAlgebra.Projective.DualBasis
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.RingTheory.Ideal.Cotangent.Smooth

/-!
# Smoothness, Augmentation Cotangent Modules, and Kähler Differentials of Symmetric Algebras

For an `R`-module `M`, the symmetric algebra `SymmetricAlgebra R M` is the coordinate ring of the
linear scheme dual to `M`. Building on `Mathlib.LinearAlgebra.SymmetricAlgebra.Basic`,
`Mathlib.LinearAlgebra.SymmetricAlgebra.Basis`,
`TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Basic`,
`TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType`, and
`TauCeti.RingTheory.Ideal.Cotangent.Smooth`, this module develops the zero-section augmentation
ideal, the first-order degree-one projection via the trivial square-zero extension, the canonical
isomorphisms for the augmentation conormal module and for the module of Kähler differentials, and
the exact module-theoretic characterizations of finite type, formal smoothness, smoothness, and
standard smoothness of fixed relative dimension.

## Main declarations

- `SymmetricAlgebra.augmentationIdeal`: the augmentation ideal
  `RingHom.ker (SymmetricAlgebra.algebraMapInv).toRingHom` of `SymmetricAlgebra R M` over a
  commutative semiring `R`, together with `SymmetricAlgebra.augmentationIdeal_def`,
  `SymmetricAlgebra.mem_augmentationIdeal_iff`, `SymmetricAlgebra.ι_mem_augmentationIdeal`,
  `SymmetricAlgebra.algebraMap_mem_augmentationIdeal_iff`,
  `SymmetricAlgebra.one_mem_augmentationIdeal_iff`, and
  `SymmetricAlgebra.augmentationIdeal_eq_span_range_ι`.
- `SymmetricAlgebra.linearProj`: the `R`-linear degree-one projection `SymmetricAlgebra R M →ₗ[R] M`
  induced via the trivial square-zero extension `TrivSqZeroExt R M` over a commutative semiring `R`,
  together with `SymmetricAlgebra.linearProj_def`, `SymmetricAlgebra.linearProj_ι`,
  `SymmetricAlgebra.linearProj_comp_ι`, `SymmetricAlgebra.linearProj_algebraMap`,
  `SymmetricAlgebra.linearProj_one`, and `SymmetricAlgebra.linearProj_mul`.
- `SymmetricAlgebra.toKaehlerLinearMap`, `SymmetricAlgebra.kaehlerEquiv`: the canonical
  `SymmetricAlgebra R M`-linear comparison map and isomorphism
  `(SymmetricAlgebra R M ⊗[R] M) ≃ₗ[SymmetricAlgebra R M] Ω[SymmetricAlgebra R M⁄R]`, with
  `SymmetricAlgebra.toKaehlerLinearMap_def`, `SymmetricAlgebra.toKaehlerLinearMap_tmul`,
  `SymmetricAlgebra.kaehlerEquiv_toLinearMap`, `SymmetricAlgebra.kaehlerEquiv_tmul`, and
  `SymmetricAlgebra.kaehlerEquiv_symm_D_ι`.
- `SymmetricAlgebra.sub_algebraMapInv_sub_ι_linearProj_mem_sq`,
  `SymmetricAlgebra.linearProj_eq_zero_of_mem_augmentationIdeal_sq`,
  `SymmetricAlgebra.augmentationCotangentEquiv`: the first-order Taylor congruence modulo
  `augmentationIdeal R M ^ 2`, vanishing of `linearProj` on `augmentationIdeal R M ^ 2`, and the
  canonical `R`-linear isomorphism `(augmentationIdeal R M).Cotangent ≃ₗ[R] M`, with
  `SymmetricAlgebra.augmentationCotangentEquiv_def`,
  `SymmetricAlgebra.augmentationCotangentEquiv_toCotangent`, and
  `SymmetricAlgebra.augmentationCotangentEquiv_symm_apply`.
- `SymmetricAlgebra.instFormallySmooth`, `SymmetricAlgebra.projective_of_formallySmooth`,
  `SymmetricAlgebra.formallySmooth_iff`: `SymmetricAlgebra R M` is formally smooth over `R` if and
  only if `M` is projective over `R`.
- `SymmetricAlgebra.moduleFinite_of_finiteType`, `SymmetricAlgebra.finiteType_iff`:
  `SymmetricAlgebra R M` is of finite type over a commutative semiring `R` if and only if `M` is
  finitely generated over `R`.
- `SymmetricAlgebra.instSmoothOfProjective`, `SymmetricAlgebra.smooth_iff`,
  `SymmetricAlgebra.smooth_iff_projective_and_finitePresentation`: `SymmetricAlgebra R M` is smooth
  over `R` if and only if `M` is finitely generated (equivalently, finitely presented) and
  projective over `R`.
- `SymmetricAlgebra.isStandardSmoothOfRelativeDimension_of_basis`,
  `SymmetricAlgebra.isStandardSmoothOfRelativeDimension_of_basis_fin`: a finite `R`-basis `b` of `M`
  equips `SymmetricAlgebra R M` with standard smoothness of relative dimension `Nat.card ι` (and `n`
  for `ι = Fin n`).
- `SymmetricAlgebra.prodFirstIdeal`, `SymmetricAlgebra.instProjectiveProdFirstIdeal`,
  `SymmetricAlgebra.instModuleFiniteProdFirstIdeal`, `SymmetricAlgebra.smooth_prodFirstIdeal`,
  `SymmetricAlgebra.not_free_prodFirstIdeal`, `SymmetricAlgebra.finitePresentation_int_zmod_two`,
  `SymmetricAlgebra.not_formallySmooth_int_zmod_two`, `SymmetricAlgebra.not_smooth_int_zmod_two`:
  nontrivial witnesses separating finitely generated projective smooth symmetric algebras from free
  modules over `ℤ × ℤ`, and finitely presented torsion modules from formal smoothness over `ℤ`.
-/

@[expose] public section

open scoped TensorProduct

namespace SymmetricAlgebra

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Over a commutative semiring `R`, any `R`-module `M` carries the symmetric right `R`-action
needed to form the trivial square-zero extension `TrivSqZeroExt R M`. -/
local instance instOppositeModule (S N : Type*) [CommSemiring S] [AddCommMonoid N] [Module S N] :
    Module Sᵐᵒᵖ N :=
  Module.compHom N (RingEquiv.toOpposite S).symm.toRingHom

/-- Over a commutative semiring `R`, the symmetric right `R`-action on `M` agrees with the left
`R`-action. -/
local instance instCentralScalar (S N : Type*) [CommSemiring S] [AddCommMonoid N] [Module S N] :
    IsCentralScalar S N where
  op_smul_eq_smul _ _ := rfl

variable (R M) in
/-- The zero-section augmentation ideal of `SymmetricAlgebra R M` over a commutative semiring `R`,
defined as the kernel of the canonical augmentation `SymmetricAlgebra.algebraMapInv :
SymmetricAlgebra R M →ₐ[R] R` sending `ι R M m ↦ 0`. -/
def augmentationIdeal : Ideal (SymmetricAlgebra R M) :=
  RingHom.ker (algebraMapInv (R := R) (M := M)).toRingHom

variable (R M) in
/-- Defining equation for `SymmetricAlgebra.augmentationIdeal` as the kernel of
`SymmetricAlgebra.algebraMapInv`. -/
theorem augmentationIdeal_def :
    augmentationIdeal R M = RingHom.ker (algebraMapInv (R := R) (M := M)).toRingHom :=
  rfl

/-- An element `x : SymmetricAlgebra R M` belongs to `augmentationIdeal R M` if and only if
`algebraMapInv x = 0`. -/
@[simp, grind =]
theorem mem_augmentationIdeal_iff {x : SymmetricAlgebra R M} :
    x ∈ augmentationIdeal R M ↔ algebraMapInv x = 0 :=
  Iff.rfl

/-- Every degree-one generator `ι R M m` belongs to `augmentationIdeal R M`. -/
theorem ι_mem_augmentationIdeal (m : M) : ι R M m ∈ augmentationIdeal R M := by
  simp [augmentationIdeal, algebraMapInv_ι]

/-- A scalar `algebraMap R (SymmetricAlgebra R M) r` belongs to `augmentationIdeal R M` if and only
if `r = 0`. -/
@[grind =]
theorem algebraMap_mem_augmentationIdeal_iff {r : R} :
    algebraMap R (SymmetricAlgebra R M) r ∈ augmentationIdeal R M ↔ r = 0 := by
  simp [augmentationIdeal, algebraMap_leftInverse M r]

/-- The unit `1 : SymmetricAlgebra R M` belongs to `augmentationIdeal R M` if and only if
`(1 : R) = 0` in `R`. -/
theorem one_mem_augmentationIdeal_iff :
    (1 : SymmetricAlgebra R M) ∈ augmentationIdeal R M ↔ (1 : R) = 0 := by
  simp

variable (R M) in
/-- The `R`-linear degree-one projection `ρ_M : SymmetricAlgebra R M →ₗ[R] M`, obtained by lifting
`TrivSqZeroExt.inrHom R M : M →ₗ[R] TrivSqZeroExt R M` to an `R`-algebra homomorphism out of
`SymmetricAlgebra R M` and projecting onto the `M`-summand. -/
def linearProj : SymmetricAlgebra R M →ₗ[R] M :=
  TrivSqZeroExt.sndHom R M ∘ₗ (lift (TrivSqZeroExt.inrHom R M)).toLinearMap

variable (R M) in
/-- Defining equation for `SymmetricAlgebra.linearProj` via `TrivSqZeroExt`. -/
theorem linearProj_def :
    linearProj R M =
      TrivSqZeroExt.sndHom R M ∘ₗ (lift (TrivSqZeroExt.inrHom R M)).toLinearMap :=
  rfl

/-- The `R`-component of the universal `R`-algebra lift into `TrivSqZeroExt R M` coincides with the
augmentation `SymmetricAlgebra.algebraMapInv`. -/
theorem fst_lift_inrHom (x : SymmetricAlgebra R M) :
    (lift (TrivSqZeroExt.inrHom R M) x).fst = algebraMapInv x := by
  have h : (TrivSqZeroExt.fstHom R R M).comp (lift (TrivSqZeroExt.inrHom R M)) =
      algebraMapInv :=
    algHom_ext <| by ext m; simp [algebraMapInv_ι]
  exact AlgHom.congr_fun h x

/-- `SymmetricAlgebra.linearProj` retracts the canonical inclusion `SymmetricAlgebra.ι` on every
element of `M`. -/
@[simp, grind =]
theorem linearProj_ι (m : M) : linearProj R M (ι R M m) = m := by
  simp [linearProj]

variable (R M) in
/-- Composing `SymmetricAlgebra.linearProj` with `SymmetricAlgebra.ι` yields the identity linear map
on `M`. -/
@[simp, grind =]
theorem linearProj_comp_ι : linearProj R M ∘ₗ ι R M = LinearMap.id :=
  LinearMap.ext linearProj_ι

/-- `SymmetricAlgebra.linearProj` vanishes on scalars `algebraMap R (SymmetricAlgebra R M) r`. -/
@[simp, grind =]
theorem linearProj_algebraMap (r : R) :
    linearProj R M (algebraMap R (SymmetricAlgebra R M) r) = 0 := by
  simp [linearProj, TrivSqZeroExt.algebraMap_eq_inl]

/-- `SymmetricAlgebra.linearProj` sends `1 : SymmetricAlgebra R M` to `0`. -/
@[simp, grind =]
theorem linearProj_one : linearProj R M 1 = 0 := by
  simpa using linearProj_algebraMap (R := R) (M := M) 1

/-- Augmented Leibniz rule for `SymmetricAlgebra.linearProj` on products in `SymmetricAlgebra R M`:
`linearProj R M (x * y)` equals
`algebraMapInv x • linearProj R M y + algebraMapInv y • linearProj R M x`. -/
@[simp, grind =]
theorem linearProj_mul (x y : SymmetricAlgebra R M) :
    linearProj R M (x * y) =
      algebraMapInv x • linearProj R M y + algebraMapInv y • linearProj R M x := by
  change (lift (TrivSqZeroExt.inrHom R M) (x * y)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, fst_lift_inrHom, fst_lift_inrHom, op_smul_eq_smul]
  rfl

/-- Over a commutative semiring `R`, if `SymmetricAlgebra R M` is of finite type as an `R`-algebra,
then `M` is finitely generated as an `R`-module. -/
theorem moduleFinite_of_finiteType [hft : Algebra.FiniteType R (SymmetricAlgebra R M)] :
    Module.Finite R M := by
  obtain ⟨s, hs⟩ := hft.out
  classical
  refine ⟨⟨s.image (linearProj R M), eq_top_iff.2 fun m _ ↦ ?_⟩⟩
  rw [Finset.coe_image]
  have hmem : ∀ x ∈ Algebra.adjoin R (s : Set (SymmetricAlgebra R M)),
      linearProj R M x ∈ Submodule.span R (linearProj R M '' (s : Set (SymmetricAlgebra R M))) := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro a ha
      exact Submodule.subset_span ⟨a, ha, rfl⟩
    · intro r
      simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro a b _ _ ha hb
      rw [linearProj_mul]
      exact add_mem (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)
  have hι : ι R M m ∈ Algebra.adjoin R (s : Set (SymmetricAlgebra R M)) := by
    rw [hs]
    trivial
  simpa using hmem (ι R M m) hι

variable (R M) in
/-- Over a commutative semiring `R`, `SymmetricAlgebra R M` is a finitely generated `R`-algebra if
and only if `M` is a finitely generated `R`-module. -/
@[simp]
theorem finiteType_iff :
    Algebra.FiniteType R (SymmetricAlgebra R M) ↔ Module.Finite R M :=
  ⟨fun _ ↦ moduleFinite_of_finiteType, fun _ ↦ TauCeti.SymmetricAlgebra.instFiniteType R M⟩

end Semiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Subtracting the constant term `algebraMap R _ (algebraMapInv x)` places any element
`x : SymmetricAlgebra R M` into `augmentationIdeal R M`. -/
theorem sub_algebraMap_algebraMapInv_mem_augmentationIdeal (x : SymmetricAlgebra R M) :
    x - algebraMap R (SymmetricAlgebra R M) (algebraMapInv x) ∈ augmentationIdeal R M := by
  simp [map_sub]

variable (R M) in
/-- Over a commutative ring `R`, `augmentationIdeal R M` equals the ideal generated by the range of
`SymmetricAlgebra.ι R M`. -/
theorem augmentationIdeal_eq_span_range_ι :
    augmentationIdeal R M = Ideal.span (Set.range (ι R M)) := by
  apply le_antisymm
  · intro x hx
    have hmem :
        ∀ y : SymmetricAlgebra R M,
          y - algebraMap R (SymmetricAlgebra R M) (algebraMapInv y) ∈
            Ideal.span (Set.range (ι R M)) := by
      intro y
      induction y using SymmetricAlgebra.induction with
      | algebraMap r => simp [algebraMap_leftInverse M r]
      | ι m =>
          simp only [algebraMapInv_ι, map_zero, sub_zero]
          exact Ideal.subset_span ⟨m, rfl⟩
      | add a b ha hb =>
          rw [map_add, map_add, add_sub_add_comm]
          exact add_mem ha hb
      | mul a b ha hb =>
          have hdecomp :
              a * b - algebraMap R (SymmetricAlgebra R M) (algebraMapInv (a * b)) =
                a * (b - algebraMap R (SymmetricAlgebra R M) (algebraMapInv b)) +
                  algebraMap R (SymmetricAlgebra R M) (algebraMapInv b) *
                    (a - algebraMap R (SymmetricAlgebra R M) (algebraMapInv a)) := by
            simp only [map_mul]
            ring
          rw [hdecomp]
          exact add_mem (Ideal.mul_mem_left _ a hb) (Ideal.mul_mem_left _ _ ha)
    simpa [mem_augmentationIdeal_iff.mp hx] using hmem x
  · rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact ι_mem_augmentationIdeal m

/-- First-order Taylor congruence in `SymmetricAlgebra R M`: for every `x : SymmetricAlgebra R M`,
the remainder `x - algebraMap R _ (algebraMapInv x) - ι R M (linearProj R M x)` belongs to
`augmentationIdeal R M ^ 2`. -/
theorem sub_algebraMapInv_sub_ι_linearProj_mem_sq (x : SymmetricAlgebra R M) :
    x - algebraMap R (SymmetricAlgebra R M) (algebraMapInv x) - ι R M (linearProj R M x) ∈
      augmentationIdeal R M ^ 2 := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
      simp [algebraMap_leftInverse M r]
  | ι m =>
      simp [algebraMapInv_ι]
  | add a b ha hb =>
      have hdecomp :
          a + b - algebraMap R (SymmetricAlgebra R M) (algebraMapInv (a + b)) -
              ι R M (linearProj R M (a + b)) =
            (a - algebraMap R (SymmetricAlgebra R M) (algebraMapInv a) -
                ι R M (linearProj R M a)) +
              (b - algebraMap R (SymmetricAlgebra R M) (algebraMapInv b) -
                ι R M (linearProj R M b)) := by
        simp only [map_add]
        ring
      rw [hdecomp]
      exact add_mem ha hb
  | mul a b ha hb =>
      have haI := sub_algebraMap_algebraMapInv_mem_augmentationIdeal a
      have hbI := sub_algebraMap_algebraMapInv_mem_augmentationIdeal b
      have hprod :
          (a - algebraMap R (SymmetricAlgebra R M) (algebraMapInv a)) *
              (b - algebraMap R (SymmetricAlgebra R M) (algebraMapInv b)) ∈
            augmentationIdeal R M ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul haI hbI
      have hdecomp :
          a * b - algebraMap R (SymmetricAlgebra R M) (algebraMapInv (a * b)) -
              ι R M (linearProj R M (a * b)) =
            (a - algebraMap R (SymmetricAlgebra R M) (algebraMapInv a)) *
              (b - algebraMap R (SymmetricAlgebra R M) (algebraMapInv b)) +
              algebraMap R (SymmetricAlgebra R M) (algebraMapInv b) *
                (a - algebraMap R (SymmetricAlgebra R M) (algebraMapInv a) -
                  ι R M (linearProj R M a)) +
              algebraMap R (SymmetricAlgebra R M) (algebraMapInv a) *
                (b - algebraMap R (SymmetricAlgebra R M) (algebraMapInv b) -
                  ι R M (linearProj R M b)) := by
        simp only [map_mul, linearProj_mul, map_add, map_smul, Algebra.smul_def]
        ring
      rw [hdecomp]
      exact add_mem (add_mem hprod (Ideal.mul_mem_left _ _ ha)) (Ideal.mul_mem_left _ _ hb)

/-- The degree-one linear projection `SymmetricAlgebra.linearProj` vanishes on the square
`augmentationIdeal R M ^ 2` of the augmentation ideal. -/
theorem linearProj_eq_zero_of_mem_augmentationIdeal_sq {z : SymmetricAlgebra R M}
    (hz : z ∈ augmentationIdeal R M ^ 2) : linearProj R M z = 0 := by
  rw [sq] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    rw [mem_augmentationIdeal_iff] at ha hb
    simp [ha, hb]
  · intro a b ha hb
    simp [ha, hb]

variable (R M) in
/-- Canonical `R`-linear isomorphism `I_M / I_M ^ 2 ≃ₗ[R] M` between the conormal (cotangent)
module of the augmentation ideal `augmentationIdeal R M` and `M`, induced by
`SymmetricAlgebra.linearProj` and `SymmetricAlgebra.ι`. -/
def augmentationCotangentEquiv : (augmentationIdeal R M).Cotangent ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap
    (Ideal.Cotangent.lift
      ((linearProj R M).comp ((augmentationIdeal R M).restrictScalars R).subtype)
      fun x y ↦ linearProj_eq_zero_of_mem_augmentationIdeal_sq <| by
        rw [sq]
        exact Ideal.mul_mem_mul x.2 y.2)
    ((augmentationIdeal R M).toCotangent.restrictScalars R ∘ₗ
      LinearMap.codRestrict ((augmentationIdeal R M).restrictScalars R) (ι R M)
        (fun m ↦ ι_mem_augmentationIdeal m))
    (LinearMap.ext fun m ↦ linearProj_ι m)
    (LinearMap.ext fun z ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := (augmentationIdeal R M).toCotangent_surjective z
      change (augmentationIdeal R M).toCotangent
          ⟨ι R M (linearProj R M x), ι_mem_augmentationIdeal _⟩ =
        (augmentationIdeal R M).toCotangent ⟨x, hx⟩
      rw [Ideal.toCotangent_eq]
      have hsq := sub_algebraMapInv_sub_ι_linearProj_mem_sq x
      rw [mem_augmentationIdeal_iff.mp hx, map_zero, sub_zero] at hsq
      have hneg : ι R M (linearProj R M x) - x = -(x - ι R M (linearProj R M x)) := by ring
      change ι R M (linearProj R M x) - x ∈ augmentationIdeal R M ^ 2
      rw [hneg]
      exact neg_mem hsq)

variable (R M) in
/-- Defining action of `SymmetricAlgebra.augmentationCotangentEquiv` via `Ideal.Cotangent.lift`. -/
theorem augmentationCotangentEquiv_def :
    (augmentationCotangentEquiv R M).toLinearMap =
      Ideal.Cotangent.lift
        ((linearProj R M).comp ((augmentationIdeal R M).restrictScalars R).subtype)
        fun x y ↦ linearProj_eq_zero_of_mem_augmentationIdeal_sq <| by
          rw [sq]
          exact Ideal.mul_mem_mul x.2 y.2 :=
  rfl

/-- `SymmetricAlgebra.augmentationCotangentEquiv` maps the cotangent class of an element
`x ∈ augmentationIdeal R M` to `linearProj R M x`. -/
@[simp, grind =]
theorem augmentationCotangentEquiv_toCotangent (x : augmentationIdeal R M) :
    augmentationCotangentEquiv R M ((augmentationIdeal R M).toCotangent x) =
      linearProj R M x :=
  rfl

/-- The inverse of `SymmetricAlgebra.augmentationCotangentEquiv` sends `m : M` to the cotangent
class of `ι R M m`. -/
@[simp, grind =]
theorem augmentationCotangentEquiv_symm_apply (m : M) :
    (augmentationCotangentEquiv R M).symm m =
      (augmentationIdeal R M).toCotangent ⟨ι R M m, ι_mem_augmentationIdeal m⟩ :=
  rfl

variable (R M) in
/-- Canonical `SymmetricAlgebra R M`-linear comparison homomorphism
`κ_{R, M} : SymmetricAlgebra R M ⊗[R] M →ₗ[SymmetricAlgebra R M] Ω[SymmetricAlgebra R M⁄R]`
sending `s ⊗ₜ m` to `s • D R (SymmetricAlgebra R M) (ι R M m)`. -/
noncomputable def toKaehlerLinearMap :
    SymmetricAlgebra R M ⊗[R] M →ₗ[SymmetricAlgebra R M] Ω[SymmetricAlgebra R M⁄R] :=
  (KaehlerDifferential.DLinearMap R (SymmetricAlgebra R M) ∘ₗ ι R M).liftBaseChange
    (SymmetricAlgebra R M)

variable (R M) in
/-- Defining equation for `SymmetricAlgebra.toKaehlerLinearMap` via `LinearMap.liftBaseChange`. -/
theorem toKaehlerLinearMap_def :
    toKaehlerLinearMap R M =
      (KaehlerDifferential.DLinearMap R (SymmetricAlgebra R M) ∘ₗ ι R M).liftBaseChange
        (SymmetricAlgebra R M) :=
  rfl

/-- Evaluation of `SymmetricAlgebra.toKaehlerLinearMap` on a pure tensor `s ⊗ₜ[R] m`. -/
@[simp, grind =]
theorem toKaehlerLinearMap_tmul (s : SymmetricAlgebra R M) (m : M) :
    toKaehlerLinearMap R M (s ⊗ₜ[R] m) =
      s • KaehlerDifferential.D R (SymmetricAlgebra R M) (ι R M m) :=
  rfl

variable (R M) in
/-- Canonical `SymmetricAlgebra R M`-linear isomorphism
`(SymmetricAlgebra R M ⊗[R] M) ≃ₗ[SymmetricAlgebra R M] Ω[SymmetricAlgebra R M⁄R]` identifying the
module of Kähler differentials of a symmetric algebra with the base-changed module `M`. -/
noncomputable def kaehlerEquiv :
    (SymmetricAlgebra R M ⊗[R] M) ≃ₗ[SymmetricAlgebra R M] Ω[SymmetricAlgebra R M⁄R] :=
  LinearEquiv.ofLinearMap
    (toKaehlerLinearMap R M)
    ((mkDerivation (TensorProduct.mk R (SymmetricAlgebra R M) M 1)).liftKaehlerDifferential)
    (Derivation.liftKaehlerDifferential_unique _ _ <| by
      ext m
      simp [toKaehlerLinearMap_tmul])
    ((LinearMap.liftBaseChangeEquiv (SymmetricAlgebra R M)).symm.injective <| by
      ext m
      simp [toKaehlerLinearMap_tmul])

/-- Coercion of `SymmetricAlgebra.kaehlerEquiv` to a linear map simplifies to
`SymmetricAlgebra.toKaehlerLinearMap`. -/
@[simp, grind =]
theorem kaehlerEquiv_toLinearMap :
    (kaehlerEquiv R M).toLinearMap = toKaehlerLinearMap R M :=
  rfl

/-- `SymmetricAlgebra.kaehlerEquiv` maps `s ⊗ₜ[R] m` to
`s • KaehlerDifferential.D R (SymmetricAlgebra R M) (ι R M m)`. -/
@[simp, grind =]
theorem kaehlerEquiv_tmul (s : SymmetricAlgebra R M) (m : M) :
    kaehlerEquiv R M (s ⊗ₜ[R] m) =
      s • KaehlerDifferential.D R (SymmetricAlgebra R M) (ι R M m) := by
  rfl

/-- The inverse of `SymmetricAlgebra.kaehlerEquiv` sends the differential `D (ι R M m)` of a
canonical generator to `1 ⊗ₜ[R] m`. -/
@[simp, grind =]
theorem kaehlerEquiv_symm_D_ι (m : M) :
    (kaehlerEquiv R M).symm (KaehlerDifferential.D R (SymmetricAlgebra R M) (ι R M m)) =
      1 ⊗ₜ[R] m := by
  simp [kaehlerEquiv]

/-- The symmetric algebra `SymmetricAlgebra R M` of a projective `R`-module `M` is formally smooth
over `R`. -/
instance instFormallySmooth [Module.Projective R M] :
    Algebra.FormallySmooth R (SymmetricAlgebra R M) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I _ f ↦ ?_
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Ideal.Quotient.mkₐ R I).toLinearMap (f.toLinearMap ∘ₗ ι R M) Ideal.Quotient.mk_surjective
  refine ⟨lift g, ?_⟩
  apply algHom_ext
  ext m
  simpa using LinearMap.congr_fun hg m

/-- If `SymmetricAlgebra R M` is formally smooth over `R`, then `M` is projective over `R`. -/
theorem projective_of_formallySmooth [Algebra.FormallySmooth R (SymmetricAlgebra R M)] :
    Module.Projective R M := by
  have : Module.Projective R (augmentationIdeal R M).Cotangent :=
    AlgHom.projective_cotangent_ker_of_formallySmooth (algebraMapInv (R := R) (M := M))
  exact Module.Projective.of_equiv (augmentationCotangentEquiv R M)

variable (R M) in
/-- Over a commutative ring `R`, `SymmetricAlgebra R M` is formally smooth over `R` if and only if
`M` is a projective `R`-module. -/
@[simp]
theorem formallySmooth_iff :
    Algebra.FormallySmooth R (SymmetricAlgebra R M) ↔ Module.Projective R M :=
  ⟨fun _ ↦ projective_of_formallySmooth, fun _ ↦ inferInstance⟩

/-- The symmetric algebra `SymmetricAlgebra R M` of a finitely generated projective `R`-module `M`
is smooth over `R`. -/
instance instSmoothOfProjective [Module.Projective R M] [Module.Finite R M] :
    Algebra.Smooth R (SymmetricAlgebra R M) := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  have : Algebra.FinitePresentation R (SymmetricAlgebra R M) :=
    TauCeti.SymmetricAlgebra.instFinitePresentation R M
  exact ⟨inferInstance, inferInstance⟩

variable (R M) in
/-- Over a commutative ring `R`, `SymmetricAlgebra R M` is smooth over `R` if and only if `M` is
projective and finitely generated over `R`. -/
theorem smooth_iff :
    Algebra.Smooth R (SymmetricAlgebra R M) ↔ Module.Projective R M ∧ Module.Finite R M := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have : Algebra.FormallySmooth R (SymmetricAlgebra R M) := h.formallySmooth
  have : Algebra.FinitePresentation R (SymmetricAlgebra R M) := h.finitePresentation
  exact ⟨projective_of_formallySmooth, moduleFinite_of_finiteType⟩

variable (R M) in
/-- Over a commutative ring `R`, `SymmetricAlgebra R M` is smooth over `R` if and only if `M` is
projective and of finite presentation over `R`. -/
theorem smooth_iff_projective_and_finitePresentation :
    Algebra.Smooth R (SymmetricAlgebra R M) ↔
      Module.Projective R M ∧ Module.FinitePresentation R M := by
  rw [smooth_iff]
  exact ⟨fun ⟨hp, hf⟩ ↦ ⟨hp, Module.finitePresentation_of_projective R M⟩,
    fun ⟨hp, _⟩ ↦ ⟨hp, inferInstance⟩⟩

/-- If `M` admits an `R`-module basis `b` indexed by a finite type `ι`, then `SymmetricAlgebra R M`
is standard smooth over `R` of relative dimension `Nat.card ι`. -/
theorem isStandardSmoothOfRelativeDimension_of_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι R M) :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (SymmetricAlgebra R M) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R ι
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (Nat.card ι)
    (equivMvPolynomial b).symm

/-- If `M` admits an `R`-module basis `b` indexed by `Fin n`, then `SymmetricAlgebra R M` is
standard smooth over `R` of relative dimension `n`. -/
theorem isStandardSmoothOfRelativeDimension_of_basis_fin {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    Algebra.IsStandardSmoothOfRelativeDimension n R (SymmetricAlgebra R M) := by
  simpa using isStandardSmoothOfRelativeDimension_of_basis b

end CommRing

section Witnesses

/-- The first-factor ideal `ℤ × {0} = ker (RingHom.snd ℤ ℤ)` of the product ring `ℤ × ℤ`, serving
as a finitely generated projective module of non-constant stalk rank (`1` and `0`) on
`Spec (ℤ × ℤ)`. -/
def prodFirstIdeal : Ideal (ℤ × ℤ) :=
  RingHom.ker (RingHom.snd ℤ ℤ)

/-- Defining equation for `SymmetricAlgebra.prodFirstIdeal`. -/
theorem prodFirstIdeal_def : prodFirstIdeal = RingHom.ker (RingHom.snd ℤ ℤ) :=
  rfl

/-- Membership in `SymmetricAlgebra.prodFirstIdeal` holds if and only if the second coordinate
vanishes. -/
@[simp, grind =]
theorem mem_prodFirstIdeal_iff {x : ℤ × ℤ} :
    x ∈ prodFirstIdeal ↔ x.2 = 0 :=
  Iff.rfl

private def prodFirstRetr : (ℤ × ℤ) →ₗ[ℤ × ℤ] prodFirstIdeal where
  toFun x := ⟨(x.1, 0), rfl⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

private theorem prodFirstRetr_comp_subtype :
    prodFirstRetr ∘ₗ prodFirstIdeal.subtype = LinearMap.id := by
  ext ⟨⟨a, b⟩, hb⟩
  · rfl
  · exact (mem_prodFirstIdeal_iff.mp hb).symm

/-- `SymmetricAlgebra.prodFirstIdeal` is projective as a `(ℤ × ℤ)`-module via the idempotent
projection `(a, b) ↦ (a, 0)`. -/
instance instProjectiveProdFirstIdeal :
    Module.Projective (ℤ × ℤ) prodFirstIdeal :=
  Module.Projective.of_split prodFirstIdeal.subtype prodFirstRetr prodFirstRetr_comp_subtype

/-- `SymmetricAlgebra.prodFirstIdeal` is finitely generated as a `(ℤ × ℤ)`-module. -/
instance instModuleFiniteProdFirstIdeal :
    Module.Finite (ℤ × ℤ) prodFirstIdeal :=
  Module.Finite.of_surjective prodFirstRetr
    (Function.LeftInverse.surjective (LinearMap.congr_fun prodFirstRetr_comp_subtype))

/-- Non-free smooth witness: `SymmetricAlgebra (ℤ × ℤ) prodFirstIdeal` is smooth over the
nontrivial ring `ℤ × ℤ`. -/
theorem smooth_prodFirstIdeal :
    Algebra.Smooth (ℤ × ℤ) (SymmetricAlgebra (ℤ × ℤ) prodFirstIdeal) :=
  inferInstance

/-- `SymmetricAlgebra.prodFirstIdeal` is not free as a `(ℤ × ℤ)`-module, because it is nontrivial
yet annihilated by the nonzero idempotent `(0, 1) : ℤ × ℤ`. -/
theorem not_free_prodFirstIdeal : ¬ Module.Free (ℤ × ℤ) prodFirstIdeal := by
  intro hfree
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := ℤ × ℤ) (M := prodFirstIdeal)
  have : Nontrivial prodFirstIdeal :=
    ⟨⟨⟨(1, 0), rfl⟩, 0, fun h ↦ one_ne_zero (congrArg (fun x : prodFirstIdeal ↦ x.1.1) h)⟩⟩
  obtain ⟨i₀⟩ := b.index_nonempty
  have h0 : ((0, 1) : ℤ × ℤ) • b i₀ = 0 := by
    ext
    · simp
    · simp [mem_prodFirstIdeal_iff.mp (b i₀).2]
  have h1 := congrArg (fun x ↦ b.repr x i₀) h0
  simp at h1

/-- Both the torsion module `ZMod 2` and its symmetric algebra `SymmetricAlgebra ℤ (ZMod 2)` are
finitely presented over the Noetherian ring `ℤ`. -/
theorem finitePresentation_int_zmod_two :
    Module.FinitePresentation ℤ (ZMod 2) ∧
      Algebra.FinitePresentation ℤ (SymmetricAlgebra ℤ (ZMod 2)) := by
  have : Module.FinitePresentation ℤ (ZMod 2) := Module.finitePresentation_of_finite ℤ (ZMod 2)
  exact ⟨this, TauCeti.SymmetricAlgebra.instFinitePresentation ℤ (ZMod 2)⟩

/-- Negative witness: `SymmetricAlgebra ℤ (ZMod 2)` is finitely presented over `ℤ` yet is not
formally smooth over `ℤ`. -/
theorem not_formallySmooth_int_zmod_two :
    ¬ Algebra.FormallySmooth ℤ (SymmetricAlgebra ℤ (ZMod 2)) := by
  rw [formallySmooth_iff]
  exact Module.ProjectiveDualBasis.not_projective_int_zmod_two

/-- Negative witness: `SymmetricAlgebra ℤ (ZMod 2)` is finitely presented over `ℤ` yet is not
smooth over `ℤ`. -/
theorem not_smooth_int_zmod_two :
    ¬ Algebra.Smooth ℤ (SymmetricAlgebra ℤ (ZMod 2)) := by
  rw [smooth_iff]
  exact fun h ↦ Module.ProjectiveDualBasis.not_projective_int_zmod_two h.1

end Witnesses

end SymmetricAlgebra
