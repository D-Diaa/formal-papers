module

public import PaperLib.RepresentationTheory.Character.BeilinsonBernstein.InfinitesimalCharacter
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Degree
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.AssociatedGraded
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
public import TauCeti.RingTheory.Ideal.Primitive

import Mathlib.RingTheory.Ideal.Maximal

/-!
# Primitive Two-Sided Ideals, Infinitesimal Characters, and the PBW Filtration Bridge

This module establishes the ring-theoretic foundations connecting primitive and maximal two-sided
ideals, infinitesimal (central) characters on associative algebras, and the Poincaré–Birkhoff–Witt
(PBW) filtration of universal enveloping algebras:

1. **Primitive and maximal two-sided ideals (`TwoSidedIdeal`)**:
   - `TwoSidedIdeal.IsPrimitive`: lifts `Ideal.IsPrimitive` to two-sided ideals
     `I : TwoSidedIdeal A` (with `isPrimitive_def`, `isPrimitive_iff`, `IsPrimitive.ne_top`,
     `IsPrimitive.isPrime`, `IsPrimitive.exists_annihilator`, `isPrimitive_annihilator`, and
     `IsPrimitive.comap_center_isPrime`).
   - `TwoSidedIdeal.IsMaximal.isPrimitive`: every maximal two-sided ideal of a unital ring is
     primitive, together with the simple-ring corollary `isPrimitive_bot_of_isSimpleRing` and the
     lattice characterization `isMaximal_iff_forall_le`.
   - `TwoSidedIdeal.ker_isCompletelyPrime_of_isDomain`: the two-sided kernel of any unital ring
     homomorphism into a domain is completely prime.
2. **Infinitesimal characters on two-sided ideals (`Algebra`)**:
   - `Algebra.HasInfinitesimalCharacter`: a two-sided ideal `I : TwoSidedIdeal A` has infinitesimal
     character `χ : Subalgebra.center R A →ₐ[R] R` if
     `PaperLib.Algebra.centralKernelIdeal χ ≤ I.asIdeal`.
   - `Algebra.HasInfinitesimalCharacter.unique`: over a field `K`, the infinitesimal character of a
     proper two-sided ideal `I ≠ ⊤` is unique.
   - `Algebra.PrimitiveIdealsWithCharacter`: the fiber `Prim_χ(A)` of primitive two-sided ideals
     with infinitesimal character `χ`, monotonicity `HasInfinitesimalCharacter.of_le`, and kernel
     criterion `HasInfinitesimalCharacter.of_algHom_ker`.
3. **PBW filtration bridge (`UniversalEnvelopingAlgebra`)**:
   - Identification `pbwFiltration_prev_eq` of `Algebra.Filtration.prev (pbwFiltration R L)` with
     `pbwFiltrationPrevious R L`.
   - Proofs `isRingFiltration_pbwFiltration`, `isExhaustive_pbwFiltration`,
     `isAlmostCommutative_pbwFiltration`, and `hasCommutatorDegree_pbwFiltration_one` (with scoped
     instances in `UniversalEnvelopingAlgebra.PBWFiltration`).
   - `UniversalEnvelopingAlgebra.pbwInitialIdeal`: the homogeneous initial ideal `gr I` in the
     associated graded algebra of the PBW filtration, with monotonicity and boundary identities.

## Main declarations

* `TwoSidedIdeal.IsPrimitive`, `TwoSidedIdeal.isPrimitive_iff`, `TwoSidedIdeal.IsPrimitive.isPrime`,
  `TwoSidedIdeal.IsMaximal.isPrimitive`, `TwoSidedIdeal.isPrimitive_bot_of_isSimpleRing`,
  `TwoSidedIdeal.ker_isCompletelyPrime_of_isDomain`.
* `Algebra.HasInfinitesimalCharacter`, `Algebra.hasInfinitesimalCharacter_iff_forall_mem`,
  `Algebra.HasInfinitesimalCharacter.unique`, `Algebra.HasInfinitesimalCharacter.of_le`,
  `Algebra.HasInfinitesimalCharacter.of_algHom_ker`, `Algebra.PrimitiveIdealsWithCharacter`.
* `UniversalEnvelopingAlgebra.pbwFiltration_prev_eq`,
  `UniversalEnvelopingAlgebra.isRingFiltration_pbwFiltration`,
  `UniversalEnvelopingAlgebra.isExhaustive_pbwFiltration`,
  `UniversalEnvelopingAlgebra.isAlmostCommutative_pbwFiltration`,
  `UniversalEnvelopingAlgebra.hasCommutatorDegree_pbwFiltration_one`,
  `UniversalEnvelopingAlgebra.pbwInitialIdeal`.
-/

public section

universe u v w

/-! ### 1. Two-sided primitive and maximal ideals -/

namespace TwoSidedIdeal

section Primitive

variable {A : Type u} [Ring A]

/-- A two-sided ideal `I` of a unital ring `A` is *primitive* if its underlying left ideal
`I.asIdeal` is a primitive ideal (the annihilator of a simple left `A`-module). -/
def IsPrimitive (I : TwoSidedIdeal A) : Prop :=
  I.asIdeal.IsPrimitive

/-- Definitional unfolding of `TwoSidedIdeal.IsPrimitive`. -/
theorem isPrimitive_def (I : TwoSidedIdeal A) :
    I.IsPrimitive = I.asIdeal.IsPrimitive := by
  rfl

/-- Characterization of `TwoSidedIdeal.IsPrimitive` via `Ideal.IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff (I : TwoSidedIdeal A) :
    I.IsPrimitive ↔ I.asIdeal.IsPrimitive := by
  rfl

/-- Every primitive two-sided ideal is proper (`I ≠ ⊤`). -/
theorem IsPrimitive.ne_top {I : TwoSidedIdeal A} (hI : I.IsPrimitive) : I ≠ ⊤ :=
  fun htop ↦ Ideal.IsPrimitive.ne_top ((isPrimitive_iff I).mp hI) (by rw [htop, top_asIdeal])

/-- The improper two-sided ideal `⊤` is not primitive. -/
theorem not_isPrimitive_top : ¬ (⊤ : TwoSidedIdeal A).IsPrimitive :=
  fun h ↦ h.ne_top rfl

/-- Every primitive two-sided ideal of a unital ring is prime. -/
theorem IsPrimitive.isPrime {I : TwoSidedIdeal A} (hI : I.IsPrimitive) : I.IsPrime :=
  isPrime_of_isPrimitive ((isPrimitive_iff I).mp hI)

/-- Every primitive two-sided ideal is realized as the annihilator of a simple left `A`-module in
the same universe as `A`. -/
theorem IsPrimitive.exists_annihilator {I : TwoSidedIdeal A} (hI : I.IsPrimitive) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M),
      IsSimpleModule A M ∧ Module.annihilator A M = I.asIdeal :=
  Ideal.IsPrimitive.exists_annihilator ((isPrimitive_iff I).mp hI)

/-- The two-sided annihilator of any simple left `A`-module (in any universe) is a primitive
two-sided ideal. -/
theorem isPrimitive_annihilator (M : Type v) [AddCommGroup M] [Module A M]
    [IsSimpleModule A M] : (Module.annihilator A M).toTwoSided.IsPrimitive := by
  rw [isPrimitive_iff, Ideal.asIdeal_toTwoSided]
  exact Ideal.isPrimitive_annihilator M

/-- Contraction of a primitive two-sided ideal of an `R`-algebra `A` to its center
`Subalgebra.center R A` is a prime ideal of the center. -/
theorem IsPrimitive.comap_center_isPrime {R : Type v} [CommRing R] [Algebra R A]
    {I : TwoSidedIdeal A} (hI : I.IsPrimitive) :
    (I.asIdeal.comap (Subalgebra.center R A).val).IsPrime :=
  let _ := hI.isPrime
  TwoSidedIdeal.comap_center_isPrime I

/-- Elementary lattice characterization of `TwoSidedIdeal.IsMaximal`: `I` is maximal iff `I ≠ ⊤`
and every two-sided ideal containing `I` equals `I` or `⊤`. -/
theorem isMaximal_iff_forall_le {I : TwoSidedIdeal A} :
    I.IsMaximal ↔ I ≠ ⊤ ∧ ∀ J : TwoSidedIdeal A, I ≤ J → J = I ∨ J = ⊤ := by
  rw [isMaximal_iff]
  refine ⟨fun h ↦ ⟨h.1, fun J hIJ ↦ ?_⟩, fun ⟨hne, hmax⟩ ↦ ⟨hne, fun J hlt ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hIJ with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (h.2 J hlt)
  · exact (hmax J hlt.le).resolve_left hlt.ne'

/-- Every maximal two-sided ideal of a unital ring is primitive. -/
theorem IsMaximal.isPrimitive {I : TwoSidedIdeal A} (hI : I.IsMaximal) : I.IsPrimitive := by
  have hI_as_ne_top : I.asIdeal ≠ ⊤ := fun htop ↦
    hI.ne_top (asIdeal_injective (htop.trans top_asIdeal.symm))
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I.asIdeal hI_as_ne_top
  let ann : Ideal A := Module.annihilator A (A ⧸ M)
  have hprim : ann.IsPrimitive := (Ideal.isPrimitive_iff_exists_isMaximal ann).mpr ⟨M, hM, rfl⟩
  let _ : ann.IsTwoSided := hprim.isTwoSided
  let J : TwoSidedIdeal A := ann.toTwoSided
  have hIJ : I ≤ J := by
    intro a ha
    rw [Ideal.mem_toTwoSided, Module.mem_annihilator]
    intro x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective M x
    change Submodule.Quotient.mk (a * b) = (0 : A ⧸ M)
    rw [Submodule.Quotient.mk_eq_zero]
    exact hIM (mem_asIdeal.mpr (I.mul_mem_right a b ha))
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦
    hprim.ne_top (by
      have hJas : J.asIdeal = ann := Ideal.asIdeal_toTwoSided ann
      rw [← hJas, htop, top_asIdeal])
  have hEq : I = J := hI.eq_of_le hJ_ne_top hIJ
  rw [isPrimitive_iff, hEq]
  have hJas : J.asIdeal = ann := Ideal.asIdeal_toTwoSided ann
  rw [hJas]
  exact hprim

/-- Alias for `TwoSidedIdeal.IsMaximal.isPrimitive`: every maximal two-sided ideal is primitive. -/
theorem isPrimitive_of_isMaximal {I : TwoSidedIdeal A} (hI : I.IsMaximal) : I.IsPrimitive :=
  hI.isPrimitive

/-- In any simple unital ring, the zero two-sided ideal `⊥` is primitive. -/
theorem isPrimitive_bot_of_isSimpleRing [IsSimpleRing A] : (⊥ : TwoSidedIdeal A).IsPrimitive :=
  (isMaximal_bot_iff_isSimpleRing.mpr inferInstance).isPrimitive

/-- The two-sided kernel of any unital ring homomorphism into a domain is completely prime. -/
theorem ker_isCompletelyPrime_of_isDomain {B F : Type*} [Ring B] [IsDomain B]
    [FunLike F A B] [RingHomClass F A B] (f : F) :
    (ker f).IsCompletelyPrime where
  ne_top' htop := by
    have h1 : (1 : A) ∈ ker f := htop ▸ mem_top A
    rw [mem_ker, map_one] at h1
    exact one_ne_zero h1
  mem_or_mem' {a b} hab := by
    rw [mem_ker, map_mul, mul_eq_zero] at hab
    exact hab.imp (mem_ker f).mpr (mem_ker f).mpr

end Primitive

end TwoSidedIdeal

/-! ### 2. Infinitesimal characters on two-sided ideals -/

namespace Algebra

section InfinitesimalCharacter

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- A two-sided ideal `I` of an `R`-algebra `A` has *infinitesimal character*
`χ : Subalgebra.center R A →ₐ[R] R` if `I` contains the central kernel ideal
`Algebra.centralKernelIdeal χ` (equivalently, `z - algebraMap R A (χ z) ∈ I` for every central
element `z`). -/
def HasInfinitesimalCharacter (I : TwoSidedIdeal A)
    (χ : Subalgebra.center R A →ₐ[R] R) : Prop :=
  PaperLib.Algebra.centralKernelIdeal χ ≤ I.asIdeal

/-- Definitional unfolding of `Algebra.HasInfinitesimalCharacter`. -/
theorem hasInfinitesimalCharacter_def (I : TwoSidedIdeal A)
    (χ : Subalgebra.center R A →ₐ[R] R) :
    HasInfinitesimalCharacter R I χ = (PaperLib.Algebra.centralKernelIdeal χ ≤ I.asIdeal) := by
  rfl

/-- Characterization of `Algebra.HasInfinitesimalCharacter` via
`PaperLib.Algebra.centralKernelIdeal`. -/
@[simp, grind =]
theorem hasInfinitesimalCharacter_iff (I : TwoSidedIdeal A)
    (χ : Subalgebra.center R A →ₐ[R] R) :
    HasInfinitesimalCharacter R I χ ↔ PaperLib.Algebra.centralKernelIdeal χ ≤ I.asIdeal := by
  rfl

/-- Elementwise characterization of `Algebra.HasInfinitesimalCharacter`: `I` has infinitesimal
character `χ` iff `(z : A) - algebraMap R A (χ z) ∈ I` for every central element `z`. -/
theorem hasInfinitesimalCharacter_iff_forall_mem (I : TwoSidedIdeal A)
    (χ : Subalgebra.center R A →ₐ[R] R) :
    HasInfinitesimalCharacter R I χ ↔
      ∀ z : Subalgebra.center R A, (z : A) - algebraMap R A (χ z) ∈ I := by
  rw [hasInfinitesimalCharacter_iff, PaperLib.Algebra.centralKernelIdeal_def, Ideal.span_le]
  refine ⟨fun h z ↦ TwoSidedIdeal.mem_asIdeal.mp (h ⟨z, rfl⟩), fun h x hx ↦ ?_⟩
  rcases hx with ⟨z, rfl⟩
  exact TwoSidedIdeal.mem_asIdeal.mpr (h z)

variable {R}

/-- If `I` has infinitesimal character `χ`, then `(z : A) - algebraMap R A (χ z) ∈ I` for every
central element `z`. -/
theorem HasInfinitesimalCharacter.mem {I : TwoSidedIdeal A}
    {χ : Subalgebra.center R A →ₐ[R] R} (hI : HasInfinitesimalCharacter R I χ)
    (z : Subalgebra.center R A) : (z : A) - algebraMap R A (χ z) ∈ I :=
  (hasInfinitesimalCharacter_iff_forall_mem R I χ).mp hI z

/-- Alias for `HasInfinitesimalCharacter.mem`. -/
theorem mem_of_hasInfinitesimalCharacter {I : TwoSidedIdeal A}
    {χ : Subalgebra.center R A →ₐ[R] R} (hI : HasInfinitesimalCharacter R I χ)
    (z : Subalgebra.center R A) : (z : A) - algebraMap R A (χ z) ∈ I :=
  hI.mem z

/-- Monotonicity of `HasInfinitesimalCharacter` with respect to ideal inclusion. -/
theorem HasInfinitesimalCharacter.of_le {I J : TwoSidedIdeal A}
    {χ : Subalgebra.center R A →ₐ[R] R} (hIJ : I ≤ J)
    (hI : HasInfinitesimalCharacter R I χ) : HasInfinitesimalCharacter R J χ :=
  ((hasInfinitesimalCharacter_iff R I χ).mp hI).trans (TwoSidedIdeal.asIdeal.monotone hIJ)

/-- The two-sided central kernel ideal `(PaperLib.Algebra.centralKernelIdeal χ).toTwoSided` has
infinitesimal character `χ`. -/
theorem hasInfinitesimalCharacter_centralKernelIdeal (χ : Subalgebra.center R A →ₐ[R] R) :
    HasInfinitesimalCharacter R (PaperLib.Algebra.centralKernelIdeal χ).toTwoSided χ := by
  rw [hasInfinitesimalCharacter_iff, Ideal.asIdeal_toTwoSided]

/-- If an `R`-algebra homomorphism `f : A →ₐ[R] B` acts on every central element `z` by the scalar
`χ z`, then its two-sided kernel `TwoSidedIdeal.ker f.toRingHom` has infinitesimal character `χ`. -/
theorem HasInfinitesimalCharacter.of_algHom_ker {B : Type w} [Ring B] [Algebra R B]
    {f : A →ₐ[R] B} {χ : Subalgebra.center R A →ₐ[R] R}
    (hf : ∀ z : Subalgebra.center R A, f (z : A) = algebraMap R B (χ z)) :
    HasInfinitesimalCharacter R (TwoSidedIdeal.ker f.toRingHom) χ := by
  rw [hasInfinitesimalCharacter_iff_forall_mem]
  intro z
  rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hf z,
    AlgHom.commutes, sub_self]

/-- Over a field `K`, a proper two-sided ideal `I ≠ ⊤` has at most one infinitesimal character. -/
theorem HasInfinitesimalCharacter.unique {K : Type u} {B : Type v} [Field K] [Ring B]
    [Algebra K B] {I : TwoSidedIdeal B} (hI : I ≠ ⊤)
    {χ₁ χ₂ : Subalgebra.center K B →ₐ[K] K}
    (h₁ : HasInfinitesimalCharacter K I χ₁) (h₂ : HasInfinitesimalCharacter K I χ₂) :
    χ₁ = χ₂ := by
  ext z
  by_contra hne
  have hsub_ne : χ₂ z - χ₁ z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdiff : algebraMap K B (χ₂ z - χ₁ z) ∈ I := by
    have hmem := I.sub_mem (h₁.mem z) (h₂.mem z)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at hmem
  have h1 : (1 : B) ∈ I := by
    have hmul := I.mul_mem_left (algebraMap K B (χ₂ z - χ₁ z)⁻¹) _ hdiff
    rwa [← map_mul, inv_mul_cancel₀ hsub_ne, map_one] at hmul
  exact hI (I.one_mem_iff.mp h1)

variable (R A)

/-- The set `Prim_χ(A)` of primitive two-sided ideals of `A` with infinitesimal character `χ`. -/
def PrimitiveIdealsWithCharacter (χ : Subalgebra.center R A →ₐ[R] R) :
    Set (TwoSidedIdeal A) :=
  {I | I.IsPrimitive ∧ HasInfinitesimalCharacter R I χ}

/-- Definitional unfolding of `Algebra.PrimitiveIdealsWithCharacter`. -/
theorem primitiveIdealsWithCharacter_def (χ : Subalgebra.center R A →ₐ[R] R) :
    PrimitiveIdealsWithCharacter R A χ =
      {I | I.IsPrimitive ∧ HasInfinitesimalCharacter R I χ} := by
  rfl

/-- Membership characterization of `Algebra.PrimitiveIdealsWithCharacter`. -/
@[simp, grind =]
theorem mem_primitiveIdealsWithCharacter_iff (χ : Subalgebra.center R A →ₐ[R] R)
    (I : TwoSidedIdeal A) :
    I ∈ PrimitiveIdealsWithCharacter R A χ ↔
      I.IsPrimitive ∧ HasInfinitesimalCharacter R I χ := by
  rfl

end InfinitesimalCharacter

end Algebra

/-! ### 3. PBW filtration bridge to `Algebra.Filtration` -/

namespace UniversalEnvelopingAlgebra

section PBWBridge

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `Algebra.Filtration.prev` of the PBW filtration coincides with `pbwFiltrationPrevious`. -/
theorem pbwFiltration_prev_eq :
    Algebra.Filtration.prev (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) =
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious R L := by
  funext n
  cases n with
  | zero => simp
  | succ n => simp

/-- The PBW filtration satisfies `IsRingFiltration` with respect to `Algebra.Filtration.prev`. -/
theorem isRingFiltration_pbwFiltration :
    IsRingFiltration (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)
      (Algebra.Filtration.prev (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)) := by
  rw [pbwFiltration_prev_eq]
  exact TauCeti.UniversalEnvelopingAlgebra.instIsRingFiltration R L

/-- The PBW filtration is exhaustive in the sense of `Algebra.Filtration.IsExhaustive`. -/
theorem isExhaustive_pbwFiltration :
    Algebra.Filtration.IsExhaustive (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) :=
  ⟨TauCeti.UniversalEnvelopingAlgebra.iSup_pbwFiltration_eq_top R L⟩

/-- The PBW filtration is almost commutative (`Algebra.Filtration.IsAlmostCommutative`). -/
theorem isAlmostCommutative_pbwFiltration :
    Algebra.Filtration.IsAlmostCommutative
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) where
  commutator_mem_prev {i j a b} ha hb := by
    rw [pbwFiltration_prev_eq]
    exact TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_mem_pbwFiltrationPrevious R L ha hb

/-- The PBW filtration has commutator degree `1` (`Algebra.Filtration.HasCommutatorDegree`). -/
theorem hasCommutatorDegree_pbwFiltration_one :
    Algebra.Filtration.HasCommutatorDegree
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) 1 :=
  (Algebra.Filtration.isAlmostCommutative_iff_hasCommutatorDegree_one _).mp
    (isAlmostCommutative_pbwFiltration R L)

namespace PBWFiltration

/-- Scoped `IsRingFiltration` instance for the PBW filtration with `Algebra.Filtration.prev`. -/
scoped instance instIsRingFiltrationPBWFiltration :
    IsRingFiltration (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)
      (Algebra.Filtration.prev (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)) :=
  isRingFiltration_pbwFiltration R L

/-- Scoped `IsExhaustive` instance for the PBW filtration. -/
scoped instance instIsExhaustivePBWFiltration :
    Algebra.Filtration.IsExhaustive (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) :=
  isExhaustive_pbwFiltration R L

/-- Scoped `IsAlmostCommutative` instance for the PBW filtration. -/
scoped instance instIsAlmostCommutativePBWFiltration :
    Algebra.Filtration.IsAlmostCommutative
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) :=
  isAlmostCommutative_pbwFiltration R L

end PBWFiltration

section PBWInitialIdeal

open scoped PBWFiltration

/-- The homogeneous initial ideal `gr I` of a two-sided ideal `I` of `U(L)` inside the associated
graded algebra of the PBW filtration. -/
noncomputable def pbwInitialIdeal (I : TwoSidedIdeal (UniversalEnvelopingAlgebra R L)) :
    Ideal (Algebra.Filtration.AssociatedGraded
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)) :=
  Algebra.Filtration.initialIdeal (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) I.asIdeal

/-- Definitional unfolding of `UniversalEnvelopingAlgebra.pbwInitialIdeal`. -/
theorem pbwInitialIdeal_def (I : TwoSidedIdeal (UniversalEnvelopingAlgebra R L)) :
    pbwInitialIdeal R L I =
      Algebra.Filtration.initialIdeal
        (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) I.asIdeal := by
  rfl

/-- Membership characterization of `UniversalEnvelopingAlgebra.pbwInitialIdeal`. -/
@[grind =]
theorem mem_pbwInitialIdeal_iff (I : TwoSidedIdeal (UniversalEnvelopingAlgebra R L))
    (u : Algebra.Filtration.AssociatedGraded
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)) :
    u ∈ pbwInitialIdeal R L I ↔
      ∀ n : ℕ, ∃ a : TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L n,
        (a : UniversalEnvelopingAlgebra R L) ∈ I ∧
          u n = Algebra.Filtration.principalSymbol
            (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) n a := by
  rw [pbwInitialIdeal_def, Algebra.Filtration.mem_initialIdeal_iff]
  simp only [TwoSidedIdeal.mem_asIdeal]

/-- The PBW initial ideal of the zero ideal `⊥` is `⊥`. -/
@[simp]
theorem pbwInitialIdeal_bot :
    pbwInitialIdeal R L (⊥ : TwoSidedIdeal (UniversalEnvelopingAlgebra R L)) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [mem_pbwInitialIdeal_iff] at hu
  rw [Submodule.mem_bot]
  ext n
  obtain ⟨a, ha, hun⟩ := hu n
  have ha0 : (a : UniversalEnvelopingAlgebra R L) = 0 := (TwoSidedIdeal.mem_bot _).mp ha
  rw [hun, DirectSum.zero_apply, Algebra.Filtration.principalSymbol_eq_zero_iff, ha0]
  exact Submodule.zero_mem _

/-- The PBW initial ideal of the improper ideal `⊤` is `⊤`. -/
@[simp]
theorem pbwInitialIdeal_top :
    pbwInitialIdeal R L (⊤ : TwoSidedIdeal (UniversalEnvelopingAlgebra R L)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_pbwInitialIdeal_iff]
  intro n
  obtain ⟨a, ha⟩ := Algebra.Filtration.principalSymbol_surjective
    (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) n (u n)
  exact ⟨a, TwoSidedIdeal.mem_top _, ha.symm⟩

/-- Monotonicity of `UniversalEnvelopingAlgebra.pbwInitialIdeal` with respect to ideal inclusion. -/
theorem pbwInitialIdeal_mono {I J : TwoSidedIdeal (UniversalEnvelopingAlgebra R L)}
    (hIJ : I ≤ J) : pbwInitialIdeal R L I ≤ pbwInitialIdeal R L J :=
  Algebra.Filtration.initialIdeal_mono (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)
    (TwoSidedIdeal.asIdeal.monotone hIJ)

/-- If `a ∈ pbwFiltration R L n` lies in `I`, then its degree-`n` symbol belongs to
`pbwInitialIdeal R L I`. -/
theorem symbol_mem_pbwInitialIdeal {I : TwoSidedIdeal (UniversalEnvelopingAlgebra R L)}
    {n : ℕ} {a : UniversalEnvelopingAlgebra R L}
    (haF : a ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L n) (haI : a ∈ I) :
    Algebra.Filtration.symbol (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L) n ⟨a, haF⟩ ∈
      pbwInitialIdeal R L I :=
  Algebra.Filtration.symbol_mem_initialIdeal (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L)
    haF (TwoSidedIdeal.mem_asIdeal.mpr haI)

end PBWInitialIdeal

end PBWBridge

end UniversalEnvelopingAlgebra

/-! ### 4. Non-vacuity and separation witnesses -/

namespace TwoSidedIdeal

/-- Non-vacuity witness: the zero two-sided ideal of `Matrix (Fin 2) (Fin 2) ℚ` is primitive. -/
theorem isPrimitive_bot_matrix_rat :
    (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)).IsPrimitive :=
  isMaximal_bot_matrix_rat.isPrimitive

/-- Non-vacuity witness: the kernel of `RingHom.id ℤ` is a completely prime two-sided ideal. -/
theorem ker_id_int_isCompletelyPrime :
    (ker (RingHom.id ℤ)).IsCompletelyPrime :=
  ker_isCompletelyPrime_of_isDomain (RingHom.id ℤ)

end TwoSidedIdeal
