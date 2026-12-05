module

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv
public import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra

/-!
# Lie–Rinehart Subalgebra and Ideal Lattices, Isotropy, Quotients, and First Isomorphism

Building on `PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv` and
`Mathlib.Algebra.LieRinehartAlgebra.Subalgebra`, this module develops the lattice-theoretic and
quotient theory of Lie–Rinehart rings and algebras `(R, A, L)` over arbitrary commutative rings:

1. **Complete subalgebra lattice, images, and preimages**:
   `LieRinehartSubalgebra.instCompleteLattice` together with `LieRinehartAlgebra.Hom.range` and
   `LieRinehartAlgebra.Hom.comap`.
2. **Vertical ideals and isotropy Lie `A`-algebra**: `LieRinehartIdeal A L` with its complete
   lattice `LieRinehartIdeal.instCompleteLattice` whose top element is the anchor kernel
   `LieRinehartAlgebra.isotropy A L`, equipped with its `LieAlgebra A` structure
   `LieRinehartAlgebra.instLieAlgebraIsotropy`.
3. **Quotients and First Isomorphism Theorem**: quotient Lie–Rinehart algebras
   `LieRinehartIdeal.Quotient` (`L ⧸ I`), canonical projection `LieRinehartIdeal.mkQ`, universal
   property `LieRinehartIdeal.liftQEquiv`, morphism kernels `LieRinehartAlgebra.Hom.ker`, and
   `LieRinehartAlgebra.Hom.quotKerEquivRange`.

## Main declarations

- `LieRinehartSubalgebra.instCompleteLattice`, `LieRinehartAlgebra.Hom.range`,
  `LieRinehartAlgebra.Hom.comap`, `LieRinehartAlgebra.Hom.ker`,
  `LieRinehartAlgebra.Hom.quotKerEquivRange`
- `LieRinehartIdeal`, `LieRinehartIdeal.instCompleteLattice`, `LieRinehartAlgebra.isotropy`,
  `LieRinehartAlgebra.instLieAlgebraIsotropy`, `LieRinehartIdeal.Quotient`,
  `LieRinehartIdeal.instHasQuotient`, `LieRinehartIdeal.mkQ`, `LieRinehartIdeal.liftQEquiv`
-/

@[expose] public section

open scoped LieRinehartAlgebra

/-! ### Complete subalgebra lattice, images, and preimages -/

namespace LieRinehartSubalgebra
section CompleteLattice
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L]

/-- Top Lie–Rinehart subalgebra `⊤ = L`. -/
instance instTop : Top (LieRinehartSubalgebra A L) := ⟨⟨⊤, fun _ _ ↦ Submodule.mem_top⟩⟩

/-- Bottom Lie–Rinehart subalgebra `⊥ = {0}`. -/
instance instBot : Bot (LieRinehartSubalgebra A L) := ⟨0⟩

/-- Binary intersection `S₁ ⊓ S₂` of Lie–Rinehart subalgebras. -/
instance instMin : Min (LieRinehartSubalgebra A L) :=
  ⟨fun S₁ S₂ ↦ ⟨S₁.toSubmodule ⊓ S₂.toSubmodule,
    fun hx hy ↦ ⟨S₁.lie_mem hx.1 hy.1, S₂.lie_mem hx.2 hy.2⟩⟩⟩

/-- Arbitrary intersection `sInf S` of Lie–Rinehart subalgebras. -/
instance instInfSet : InfSet (LieRinehartSubalgebra A L) :=
  ⟨fun S ↦ ⟨⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule, fun {x y} hx hy ↦ by
    change x ∈ ⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule at hx
    change y ∈ ⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule at hy
    change ⁅x, y⁆ ∈ ⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule
    rw [Submodule.mem_iInf] at hx hy ⊢; exact fun T ↦ T.1.lie_mem (hx T) (hy T)⟩⟩

/-- Arbitrary supremum `sSup S` of Lie–Rinehart subalgebras as intersection of upper bounds. -/
instance instSupSet : SupSet (LieRinehartSubalgebra A L) :=
  ⟨fun S ↦ sInf {T : LieRinehartSubalgebra A L | ∀ U ∈ S, U ≤ T}⟩

/-- Binary join `S₁ ⊔ S₂` of Lie–Rinehart subalgebras. -/
instance instMax : Max (LieRinehartSubalgebra A L) := ⟨fun S₁ S₂ ↦ sSup {S₁, S₂}⟩

@[simp] theorem mem_top (x : L) : x ∈ (⊤ : LieRinehartSubalgebra A L) := trivial

@[simp, grind =] theorem mem_bot {x : L} : x ∈ (⊥ : LieRinehartSubalgebra A L) ↔ x = 0 :=
  Submodule.mem_bot A

@[simp, grind =] theorem mem_inf {S₁ S₂ : LieRinehartSubalgebra A L} {x : L} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

@[simp, grind =] theorem mem_sInf {S : Set (LieRinehartSubalgebra A L)} {x : L} :
    x ∈ sInf S ↔ ∀ T ∈ S, x ∈ T := by
  change x ∈ (⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule) ↔ ∀ T ∈ S, x ∈ T
  rw [Submodule.mem_iInf]; exact ⟨fun h T hT ↦ h ⟨T, hT⟩, fun h ⟨T, hT⟩ ↦ h T hT⟩

@[simp] theorem toSubmodule_top : (⊤ : LieRinehartSubalgebra A L).toSubmodule = ⊤ := rfl

@[simp] theorem toSubmodule_bot : (⊥ : LieRinehartSubalgebra A L).toSubmodule = ⊥ := rfl

@[simp] theorem toSubmodule_inf (S₁ S₂ : LieRinehartSubalgebra A L) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl

/-- Complete lattice structure on `LieRinehartSubalgebra A L` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (LieRinehartSubalgebra A L) where
  __ := completeLatticeOfInf (LieRinehartSubalgebra A L) fun _ ↦
    ⟨fun T hT _ hx ↦ mem_sInf.mp hx T hT, fun _ hB _ hx ↦ mem_sInf.mpr fun T hT ↦ hB hT hx⟩
  top := ⊤; le_top _ _ _ := trivial
  bot := ⊥; bot_le S _ hx := by rw [mem_bot.mp hx]; exact S.zero_mem
  inf := (· ⊓ ·); inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sSup := SupSet.sSup
  sup := (· ⊔ ·)
  le_sup_left S₁ S₂ _ hx :=
    mem_sInf.mpr fun T (hT : ∀ V ∈ ({S₁, S₂} : Set _), V ≤ T) ↦ hT S₁ (Or.inl rfl) hx
  le_sup_right S₁ S₂ _ hx :=
    mem_sInf.mpr fun T (hT : ∀ V ∈ ({S₁, S₂} : Set _), V ≤ T) ↦ hT S₂ (Or.inr rfl) hx
  sup_le _ _ T _ _ _ hx := mem_sInf.mp hx T (fun U hU ↦ by rcases hU with rfl | rfl <;> assumption)
end CompleteLattice
end LieRinehartSubalgebra

namespace LieRinehartAlgebra
section SubalgebraOps
variable {R A L₁ L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L₁] [Module A L₁] [LieRingModule L₁ A] [LieAlgebra R L₁]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

/-- Image of a base-preserving Lie–Rinehart morphism `f` as a Lie–Rinehart subalgebra of `L₂`. -/
def Hom.range (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) : LieRinehartSubalgebra A L₂ where
  toSubmodule := LinearMap.range (Hom.toBaseLinearMap f)
  lie_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨⁅x, y⁆, f.map_lie x y⟩

/-- The underlying submodule of `Hom.range f` is `LinearMap.range (Hom.toBaseLinearMap f)`. -/
theorem Hom.range_def (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) :
    (Hom.range f).toSubmodule = LinearMap.range (Hom.toBaseLinearMap f) := rfl

@[simp, grind =] theorem Hom.mem_range_iff (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) {y : L₂} :
    y ∈ Hom.range f ↔ ∃ x : L₁, f x = y := Iff.rfl

/-- Preimage of a Lie–Rinehart subalgebra `S` along a base-preserving morphism `f`. -/
def Hom.comap (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (S : LieRinehartSubalgebra A L₂) :
    LieRinehartSubalgebra A L₁ where
  toSubmodule := S.toSubmodule.comap (Hom.toBaseLinearMap f)
  lie_mem' {x y} hx hy := by change f ⁅x, y⁆ ∈ S; rw [f.map_lie]; exact S.lie_mem hx hy

/-- The underlying submodule of `Hom.comap f S` is the linear preimage of `S.toSubmodule`. -/
theorem Hom.comap_def (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (S : LieRinehartSubalgebra A L₂) :
    (Hom.comap f S).toSubmodule = S.toSubmodule.comap (Hom.toBaseLinearMap f) := rfl

@[simp, grind =] theorem Hom.mem_comap_iff (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (S : LieRinehartSubalgebra A L₂) {x : L₁} : x ∈ Hom.comap f S ↔ f x ∈ S := Iff.rfl
end SubalgebraOps
end LieRinehartAlgebra

/-! ### Vertical Lie–Rinehart ideals, isotropy Lie `A`-algebra, quotients, and First Isomorphism -/

/-- A Lie–Rinehart ideal (or vertical ideal) of `(A, L)` is an `A`-submodule `I` of `L` that is a
Lie ideal (`⁅x, y⁆ ∈ I` for all `x : L` and `y ∈ I`) and acts trivially on `A` (`⁅y, a⁆ = 0` for
all `y ∈ I` and `a : A`). -/
structure LieRinehartIdeal (A L : Type*) [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
    extends Submodule A L where
  /-- Closure under Lie brackets with arbitrary ambient elements `x : L`. -/
  lie_mem' : ∀ (x : L) {y : L}, y ∈ carrier → ⁅x, y⁆ ∈ carrier
  /-- Verticality: every element of the ideal annihilates the base ring `A`. -/
  lie_apply_eq_zero' : ∀ {y : L}, y ∈ carrier → ∀ a : A, ⁅y, a⁆ = 0

namespace LieRinehartIdeal
section Basic
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]

/-- Set-like membership on `LieRinehartIdeal A L`. -/
instance instSetLike : SetLike (LieRinehartIdeal A L) L where
  coe I := I.carrier
  coe_injective I J h := by
    rcases I with ⟨p, _, _⟩; rcases J with ⟨q, _, _⟩; congr; exact SetLike.coe_injective h

/-- Partial order on `LieRinehartIdeal A L` by set inclusion. -/
instance instPartialOrder : PartialOrder (LieRinehartIdeal A L) := .ofSetLike _

/-- Additive subgroup class instance on `LieRinehartIdeal A L`. -/
instance instAddSubgroupClass : AddSubgroupClass (LieRinehartIdeal A L) L where
  add_mem {I} := I.toSubmodule.add_mem; zero_mem I := I.toSubmodule.zero_mem
  neg_mem {I} {_} hx := I.toSubmodule.neg_mem hx

/-- `A`-submodule scalar-closure class on `LieRinehartIdeal A L`. -/
instance instSMulMemClass : SMulMemClass (LieRinehartIdeal A L) A L where
  smul_mem {I} c _ hx := I.toSubmodule.smul_mem c hx

/-- Two Lie–Rinehart ideals are equal if and only if they have the same elements. -/
@[ext] theorem ext {I J : LieRinehartIdeal A L} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

@[simp, grind =] theorem mem_toSubmodule {I : LieRinehartIdeal A L} {x : L} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

/-- Right Lie-ideal closure: `y ∈ I → ⁅x, y⁆ ∈ I`. -/
theorem lie_mem_right (I : LieRinehartIdeal A L) (x : L) {y : L} (hy : y ∈ I) : ⁅x, y⁆ ∈ I :=
  I.lie_mem' x hy

/-- Left Lie-ideal closure: `x ∈ I → ⁅x, y⁆ ∈ I`. -/
theorem lie_mem_left (I : LieRinehartIdeal A L) {x : L} (hx : x ∈ I) (y : L) : ⁅x, y⁆ ∈ I := by
  rw [← lie_skew x y]; exact neg_mem (I.lie_mem_right y hx)

/-- Every element of a Lie–Rinehart ideal acts as zero on `A`. -/
theorem lie_apply_eq_zero (I : LieRinehartIdeal A L) {y : L} (hy : y ∈ I) (a : A) :
    ⁅y, a⁆ = 0 := I.lie_apply_eq_zero' hy a

/-- Every Lie–Rinehart ideal is in particular a Lie–Rinehart subalgebra. -/
def toLieRinehartSubalgebra (I : LieRinehartIdeal A L) : LieRinehartSubalgebra A L :=
  ⟨I.toSubmodule, fun {x _} _ hy ↦ I.lie_mem_right x hy⟩

/-- `I.toLieRinehartSubalgebra` has the same underlying `A`-submodule as `I`. -/
theorem toLieRinehartSubalgebra_def (I : LieRinehartIdeal A L) :
    I.toLieRinehartSubalgebra.toSubmodule = I.toSubmodule := rfl

@[simp, grind =] theorem mem_toLieRinehartSubalgebra {I : LieRinehartIdeal A L} {x : L} :
    x ∈ I.toLieRinehartSubalgebra ↔ x ∈ I := Iff.rfl

/-- Zero Lie–Rinehart ideal `⊥ = {0}`. -/
instance instBot : Bot (LieRinehartIdeal A L) :=
  ⟨⟨⊥, fun x {_} hy ↦ by rw [(Submodule.mem_bot A).mp hy, lie_zero]; exact Submodule.zero_mem ⊥,
    fun {_} hy a ↦ by rw [(Submodule.mem_bot A).mp hy, zero_lie]⟩⟩

/-- Default `Inhabited` instance on `LieRinehartIdeal A L` given by `⊥`. -/
instance instInhabited : Inhabited (LieRinehartIdeal A L) := ⟨⊥⟩

/-- Binary intersection `I ⊓ J` of Lie–Rinehart ideals. -/
instance instMin : Min (LieRinehartIdeal A L) :=
  ⟨fun I J ↦ ⟨I.toSubmodule ⊓ J.toSubmodule,
    fun x {_} hy ↦ ⟨I.lie_mem_right x hy.1, J.lie_mem_right x hy.2⟩,
    fun {_} hy a ↦ I.lie_apply_eq_zero hy.1 a⟩⟩

@[simp, grind =] theorem mem_bot {x : L} : x ∈ (⊥ : LieRinehartIdeal A L) ↔ x = 0 :=
  Submodule.mem_bot A

@[simp, grind =] theorem mem_inf {I J : LieRinehartIdeal A L} {x : L} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl
end Basic

section CompleteLattice
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

/-- Top Lie–Rinehart ideal `⊤`, equal to the isotropy kernel `{y : L | ∀ a : A, ⁅y, a⁆ = 0}`. -/
instance instTop : Top (LieRinehartIdeal A L) :=
  ⟨{ toSubmodule :=
       { carrier := {y : L | ∀ a : A, ⁅y, a⁆ = 0}
         add_mem' := fun hx hy a ↦ by rw [add_lie, hx a, hy a, add_zero]
         zero_mem' := fun a ↦ zero_lie a
         smul_mem' := fun c _ hx a ↦ by rw [LieRinehartRing.lie_smul_eq_mul, hx a, mul_zero] }
     lie_mem' := fun x {_} hy a ↦ by rw [lie_lie, hy a, lie_zero, hy ⁅x, a⁆, sub_self]
     lie_apply_eq_zero' := fun hy a ↦ hy a }⟩

/-- Arbitrary intersection `sInf S` of Lie–Rinehart ideals inside a Lie–Rinehart ring `(A, L)`. -/
instance instInfSet : InfSet (LieRinehartIdeal A L) :=
  ⟨fun S ↦
    { toSubmodule := (⊤ : LieRinehartIdeal A L).toSubmodule ⊓
        ⨅ I : S, (I : LieRinehartIdeal A L).toSubmodule
      lie_mem' := fun x {y} hy ↦ by
        refine ⟨(⊤ : LieRinehartIdeal A L).lie_mem_right x hy.1, ?_⟩
        have hyS : y ∈ ⨅ I : S, (I : LieRinehartIdeal A L).toSubmodule := hy.2
        change ⁅x, y⁆ ∈ ⨅ I : S, (I : LieRinehartIdeal A L).toSubmodule
        rw [Submodule.mem_iInf] at hyS ⊢; exact fun I ↦ I.1.lie_mem_right x (hyS I)
      lie_apply_eq_zero' := fun {_} hy a ↦ (⊤ : LieRinehartIdeal A L).lie_apply_eq_zero hy.1 a }⟩

/-- Arbitrary supremum `sSup S` of Lie–Rinehart ideals. -/
instance instSupSet : SupSet (LieRinehartIdeal A L) :=
  ⟨fun S ↦ sInf {J : LieRinehartIdeal A L | ∀ I ∈ S, I ≤ J}⟩

/-- Binary supremum `I ⊔ J` of Lie–Rinehart ideals. -/
instance instMax : Max (LieRinehartIdeal A L) := ⟨fun I J ↦ sSup {I, J}⟩

@[simp, grind =] theorem mem_top_iff {x : L} :
    x ∈ (⊤ : LieRinehartIdeal A L) ↔ ∀ a : A, ⁅x, a⁆ = 0 := Iff.rfl

@[simp, grind =] theorem mem_sInf {S : Set (LieRinehartIdeal A L)} {x : L} :
    x ∈ sInf S ↔ (∀ a : A, ⁅x, a⁆ = 0) ∧ ∀ I ∈ S, x ∈ I := by
  change x ∈ (⊤ : LieRinehartIdeal A L).toSubmodule ∧
    x ∈ (⨅ I : S, (I : LieRinehartIdeal A L).toSubmodule) ↔ _
  rw [mem_toSubmodule, mem_top_iff, Submodule.mem_iInf]
  exact and_congr_right' ⟨fun h I hI ↦ h ⟨I, hI⟩, fun h ⟨I, hI⟩ ↦ h I hI⟩

/-- Complete lattice structure on `LieRinehartIdeal A L` with `⊤ = isotropy A L`. -/
instance instCompleteLattice : CompleteLattice (LieRinehartIdeal A L) where
  __ := completeLatticeOfInf (LieRinehartIdeal A L) fun _ ↦
    ⟨fun I hI _ hx ↦ (mem_sInf.mp hx).2 I hI,
     fun J hJ _ hx ↦ mem_sInf.mpr ⟨fun a ↦ J.lie_apply_eq_zero hx a, fun I hI ↦ hJ hI hx⟩⟩
  top := ⊤; le_top I _ hx a := I.lie_apply_eq_zero hx a
  bot := ⊥; bot_le I _ hx := by rw [mem_bot.mp hx]; exact zero_mem I
  inf := (· ⊓ ·); inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sSup := SupSet.sSup
  sup := (· ⊔ ·)
  le_sup_left I J _ hx := mem_sInf.mpr ⟨fun a ↦ I.lie_apply_eq_zero hx a,
    fun K (hK : ∀ U ∈ ({I, J} : Set _), U ≤ K) ↦ hK I (Or.inl rfl) hx⟩
  le_sup_right I J _ hx := mem_sInf.mpr ⟨fun a ↦ J.lie_apply_eq_zero hx a,
    fun K (hK : ∀ U ∈ ({I, J} : Set _), U ≤ K) ↦ hK J (Or.inr rfl) hx⟩
  sup_le _ _ K _ _ _ hx :=
    (mem_sInf.mp hx).2 K (fun U hU ↦ by rcases hU with rfl | rfl <;> assumption)
end CompleteLattice
end LieRinehartIdeal

namespace LieRinehartAlgebra
section Isotropy
variable (A L : Type*) [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

/-- The isotropy Lie–Rinehart ideal `Iso_A(L) = {x : L | ∀ a : A, ⁅x, a⁆ = 0}` (anchor kernel). -/
def isotropy : LieRinehartIdeal A L := ⊤

/-- `isotropy A L` is definitionally the top Lie–Rinehart ideal `⊤ : LieRinehartIdeal A L`. -/
theorem isotropy_def : isotropy A L = (⊤ : LieRinehartIdeal A L) := rfl

variable {A L}

@[simp, grind =] theorem mem_isotropy_iff {x : L} : x ∈ isotropy A L ↔ ∀ a : A, ⁅x, a⁆ = 0 :=
  Iff.rfl

/-- Right `A`-linearity of the Lie bracket on the isotropy ideal. -/
theorem isotropy_lie_smul {x : L} (hx : x ∈ isotropy A L) (a : A) (y : L) :
    ⁅x, a • y⁆ = a • ⁅x, y⁆ := by
  rw [LieRinehartRing.leibniz_smul_right, mem_isotropy_iff.mp hx a, zero_smul, add_zero]

/-- Left `A`-linearity of the Lie bracket on the isotropy ideal. -/
theorem isotropy_smul_lie (a : A) (x : L) {y : L} (hy : y ∈ isotropy A L) :
    ⁅a • x, y⁆ = a • ⁅x, y⁆ := by
  rw [LieRinehartRing.smul_lie_left, mem_isotropy_iff.mp hy a, zero_smul, sub_zero]

/-- The restricted Lie bracket on `(isotropy A L).toLieRinehartSubalgebra` is `A`-bilinear, making
the isotropy subalgebra a Lie `A`-algebra. -/
instance instLieAlgebraIsotropy : LieAlgebra A (isotropy A L).toLieRinehartSubalgebra where
  lie_smul a x y :=
    Subtype.ext <| isotropy_lie_smul (LieRinehartIdeal.mem_toLieRinehartSubalgebra.mp x.2) a y.1
end Isotropy
end LieRinehartAlgebra

namespace LieRinehartIdeal
section Quotient
variable {R A L L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A]

/-- Standard quotient notation `L ⧸ I` for a Lie–Rinehart ideal `I` of `L`. -/
instance instHasQuotient : HasQuotient L (LieRinehartIdeal A L) :=
  ⟨fun I ↦ L ⧸ I.toSubmodule⟩

/-- Quotient carrier `L ⧸ I` (`= L ⧸ I.toSubmodule`) of a Lie–Rinehart algebra `L` by a
Lie–Rinehart ideal `I`. -/
abbrev Quotient (I : LieRinehartIdeal A L) : Type _ := L ⧸ I

namespace Quotient
variable {I : LieRinehartIdeal A L}

/-- Additive commutative group structure on `I.Quotient`. -/
instance instAddCommGroup : AddCommGroup I.Quotient :=
  Submodule.Quotient.addCommGroup I.toSubmodule

/-- Compatible `S`-module structure on `I.Quotient` for any scalar semiring `S` forming a tower
with `A` on `L` (covering `Module R I.Quotient` when `[Algebra R A] [IsScalarTower R A L]`). -/
instance instModuleOfTower {S : Type*} [Semiring S] [SMul S A] [Module S L]
    [IsScalarTower S A L] : Module S I.Quotient :=
  Submodule.Quotient.module' I.toSubmodule

/-- `A`-module structure on `I.Quotient`. -/
instance instModule : Module A I.Quotient :=
  Submodule.Quotient.module I.toSubmodule

/-- Scalar tower compatibility `IsScalarTower S T I.Quotient` inherited from `L`. -/
instance instIsScalarTower {S T : Type*} [Semiring S] [Semiring T] [SMul S A] [Module S L]
    [IsScalarTower S A L] [SMul T A] [Module T L] [IsScalarTower T A L] [SMul S T]
    [IsScalarTower S T L] : IsScalarTower S T I.Quotient :=
  Submodule.Quotient.isScalarTower I.toSubmodule T

/-- Default `Inhabited` instance on `I.Quotient` given by `0`. -/
instance instInhabited : Inhabited I.Quotient := ⟨0⟩

/-- Canonical coset projection `L → I.Quotient`. -/
def of (I : LieRinehartIdeal A L) (x : L) : I.Quotient := Submodule.Quotient.mk x

/-- `Quotient.of I x` is definitionally the `Submodule.Quotient.mk` coset of `x` modulo `I`. -/
theorem of_def (I : LieRinehartIdeal A L) (x : L) :
    Quotient.of I x = Submodule.Quotient.mk (p := I.toSubmodule) x := rfl

/-- The canonical coset projection `Quotient.of I` is surjective. -/
theorem of_surjective (I : LieRinehartIdeal A L) : Function.Surjective (Quotient.of I) :=
  Submodule.Quotient.mk_surjective I.toSubmodule

/-- Induction principle for `I.Quotient` via representatives in `L`. -/
@[elab_as_elim] theorem induction_on {motive : I.Quotient → Prop} (q : I.Quotient)
    (h : ∀ x : L, motive (Quotient.of I x)) : motive q := by
  obtain ⟨x, rfl⟩ := of_surjective I q; exact h x

@[simp, grind =] theorem of_zero (I : LieRinehartIdeal A L) : Quotient.of I 0 = 0 := rfl

@[simp, grind =] theorem of_add (I : LieRinehartIdeal A L) (x y : L) :
    Quotient.of I (x + y) = Quotient.of I x + Quotient.of I y := rfl

@[simp, grind =] theorem of_neg (I : LieRinehartIdeal A L) (x : L) :
    Quotient.of I (-x) = -Quotient.of I x := rfl

@[simp, grind =] theorem of_sub (I : LieRinehartIdeal A L) (x y : L) :
    Quotient.of I (x - y) = Quotient.of I x - Quotient.of I y := rfl

@[simp, grind =] theorem of_smul {S : Type*} [Semiring S] [SMul S A] [Module S L]
    [IsScalarTower S A L] (I : LieRinehartIdeal A L) (s : S) (x : L) :
    Quotient.of I (s • x) = s • Quotient.of I x := rfl

@[simp, grind =] theorem of_eq_zero_iff {x : L} : Quotient.of I x = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero I.toSubmodule

/-- Two elements have the same coset in `I.Quotient` if and only if their difference lies in `I`. -/
theorem of_eq_of_iff {x y : L} : Quotient.of I x = Quotient.of I y ↔ x - y ∈ I := by
  rw [← sub_eq_zero, ← of_sub, of_eq_zero_iff]

/-- Induced Lie bracket on `I.Quotient`. -/
instance instBracket : Bracket I.Quotient I.Quotient where
  bracket u v :=
    _root_.Quotient.liftOn₂' u v (fun x y ↦ Submodule.Quotient.mk (p := I.toSubmodule) ⁅x, y⁆)
      fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ by
        rw [Submodule.quotientRel_def] at h₁ h₂; apply (Submodule.Quotient.eq I.toSubmodule).2
        have hdecomp : ⁅x₁, x₂⁆ - ⁅y₁, y₂⁆ = ⁅x₁, x₂ - y₂⁆ + ⁅x₁ - y₁, y₂⁆ := by
          rw [lie_sub, sub_lie]; abel
        rw [hdecomp]; exact add_mem (I.lie_mem_right x₁ h₂) (I.lie_mem_left h₁ y₂)

@[simp, grind =] theorem of_bracket (x y : L) :
    ⁅Quotient.of I x, Quotient.of I y⁆ = Quotient.of I ⁅x, y⁆ := rfl

/-- Induced Lie ring structure on `I.Quotient`. -/
instance instLieRing : LieRing I.Quotient where
  add_lie u v w := by
    induction u using induction_on with | h x => induction v using induction_on with | h y =>
    induction w using induction_on with | h z =>
    rw [← of_add, of_bracket, add_lie, of_add, of_bracket, of_bracket]
  lie_add u v w := by
    induction u using induction_on with | h x => induction v using induction_on with | h y =>
    induction w using induction_on with | h z =>
    rw [← of_add, of_bracket, lie_add, of_add, of_bracket, of_bracket]
  lie_self u := by induction u using induction_on with | h x => rw [of_bracket, lie_self, of_zero]
  leibniz_lie u v w := by
    induction u using induction_on with | h x => induction v using induction_on with | h y =>
    induction w using induction_on with | h z =>
    simp only [of_bracket, ← of_add]; exact congrArg (Quotient.of I) (leibniz_lie x y z)

/-- Induced Lie `R`-algebra structure on `I.Quotient`. -/
instance instLieAlgebra [LieAlgebra R L] [IsScalarTower R A L] : LieAlgebra R I.Quotient where
  lie_smul r u v := by
    induction u using induction_on with | h x => induction v using induction_on with | h y =>
    rw [← of_smul, of_bracket, lie_smul, of_smul, of_bracket]

/-- Induced Lie ring module action of `I.Quotient` on `A`, well-defined by `I ≤ isotropy A L`. -/
instance instLieRingModule : LieRingModule I.Quotient A where
  bracket u a := _root_.Quotient.liftOn' u (fun x ↦ ⁅x, a⁆) fun x y hxy ↦ by
    rw [Submodule.quotientRel_def] at hxy; rw [← sub_eq_zero, ← sub_lie]
    exact I.lie_apply_eq_zero hxy a
  add_lie u v a := by
    induction u using induction_on with | h x => induction v using induction_on with | h y =>
    exact add_lie x y a
  lie_add u a b := by induction u using induction_on with | h x => exact lie_add x a b
  leibniz_lie u v a := by
    induction u using induction_on with | h x => induction v using induction_on with | h y =>
    exact leibniz_lie x y a

@[simp, grind =] theorem of_lie_apply (x : L) (a : A) : ⁅Quotient.of I x, a⁆ = ⁅x, a⁆ := rfl

/-- Induced `R`-linear Lie module action of `I.Quotient` on `A`. -/
instance instLieModule [LieAlgebra R L] [IsScalarTower R A L] [LieModule R L A] :
    LieModule R I.Quotient A where
  smul_lie r u a := by
    induction u using induction_on with | h x =>
    rw [← of_smul, of_lie_apply, of_lie_apply, smul_lie]
  lie_smul r u a := by induction u using induction_on with | h x => exact lie_smul r x a

/-- Induced `LieRinehartRing A I.Quotient` structure on the quotient by a Lie–Rinehart ideal. -/
instance instLieRinehartRing [LieRinehartRing A L] : LieRinehartRing A I.Quotient where
  lie_smul_eq_mul' a b u := by
    induction u using induction_on with | h x => exact LieRinehartRing.lie_smul_eq_mul a b x
  leibniz_mul_right' u a b := by
    induction u using induction_on with | h x => exact LieRinehartRing.leibniz_mul_right x a b
  leibniz_smul_right' u v a := by
    induction u using induction_on with | h x => induction v using induction_on with | h y =>
    rw [← of_smul, of_bracket, LieRinehartRing.leibniz_smul_right, of_add, of_smul, of_smul,
      of_bracket, of_lie_apply]

/-- Induced `LieRinehartAlgebra R A I.Quotient` structure on the quotient. -/
instance instLieRinehartAlgebra [LieRinehartRing A L] [LieAlgebra R L]
    [LieRinehartAlgebra R A L] : LieRinehartAlgebra R A I.Quotient where
end Quotient

section QuotientMorphism
variable [LieAlgebra R L] [IsScalarTower R A L]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

/-- Base-preserving quotient projection `L →ₗ⁅AlgHom.id R A⁆ I.Quotient`. -/
def mkQ (I : LieRinehartIdeal A L) : L →ₗ⁅AlgHom.id R A⁆ I.Quotient where
  toFun := Quotient.of I; map_add' := Quotient.of_add I; map_smul' := Quotient.of_smul I
  map_lie' := rfl; map_smul_apply' := Quotient.of_smul I; apply_lie' _ _ := rfl

@[simp, grind =] theorem mkQ_apply (I : LieRinehartIdeal A L) (x : L) :
    I.mkQ (R := R) x = Quotient.of I x := rfl

/-- The quotient morphism `I.mkQ` is surjective. -/
theorem mkQ_surjective (I : LieRinehartIdeal A L) : Function.Surjective (I.mkQ (R := R)) :=
  Quotient.of_surjective I

/-- Descend a base-preserving morphism `f : L →ₗ⁅AlgHom.id R A⁆ L₂` vanishing on `I` to
`I.Quotient →ₗ⁅AlgHom.id R A⁆ L₂`. -/
def liftQ (I : LieRinehartIdeal A L) (f : L →ₗ⁅AlgHom.id R A⁆ L₂) (hf : ∀ x ∈ I, f x = 0) :
    I.Quotient →ₗ⁅AlgHom.id R A⁆ L₂ where
  toFun q := I.toSubmodule.liftQ (LieRinehartAlgebra.Hom.toBaseLinearMap f)
    (fun x hx ↦ LinearMap.mem_ker.mpr (hf x hx)) q
  map_add' u v := map_add (I.toSubmodule.liftQ (LieRinehartAlgebra.Hom.toBaseLinearMap f) _) u v
  map_smul' r u := by
    induction u using Quotient.induction_on with | h x =>
    rw [← Quotient.of_smul]; exact f.map_smul r x
  map_lie' {u v} := by
    induction u using Quotient.induction_on with | h x =>
    induction v using Quotient.induction_on with | h y => exact f.map_lie x y
  map_smul_apply' a u := by
    induction u using Quotient.induction_on with | h x => exact f.map_smul_id a x
  apply_lie' a u := by induction u using Quotient.induction_on with | h x => exact f.apply_lie a x

@[simp, grind =] theorem liftQ_of (I : LieRinehartIdeal A L) (f : L →ₗ⁅AlgHom.id R A⁆ L₂)
    (hf : ∀ x ∈ I, f x = 0) (x : L) : I.liftQ f hf (Quotient.of I x) = f x := rfl

@[simp, grind =] theorem mkQ_comp_liftQ (I : LieRinehartIdeal A L) (f : L →ₗ⁅AlgHom.id R A⁆ L₂)
    (hf : ∀ x ∈ I, f x = 0) : (I.mkQ (R := R)).comp (I.liftQ f hf) = f := by ext x; rfl

/-- Universal property equivalence for quotients by a Lie–Rinehart ideal: base-preserving morphisms
`I.Quotient →ₗ⁅AlgHom.id R A⁆ L₂` correspond bijectively via precomposition with `I.mkQ` to
base-preserving morphisms `L →ₗ⁅AlgHom.id R A⁆ L₂` vanishing on `I`. -/
def liftQEquiv (I : LieRinehartIdeal A L) :
    (I.Quotient →ₗ⁅AlgHom.id R A⁆ L₂) ≃ {f : L →ₗ⁅AlgHom.id R A⁆ L₂ // ∀ x ∈ I, f x = 0} where
  toFun g := ⟨(I.mkQ (R := R)).comp g, fun x hx ↦ by
    change g (Quotient.of I x) = 0; rw [Quotient.of_eq_zero_iff.mpr hx, g.map_zero]⟩
  invFun f := I.liftQ f.1 f.2
  left_inv g := by ext q; induction q using Quotient.induction_on with | h x => rfl
  right_inv f := Subtype.ext <| I.mkQ_comp_liftQ f.1 f.2

@[simp, grind =] theorem liftQEquiv_apply (I : LieRinehartIdeal A L)
    (g : I.Quotient →ₗ⁅AlgHom.id R A⁆ L₂) : (I.liftQEquiv g).1 = (I.mkQ (R := R)).comp g := rfl

@[simp, grind =] theorem liftQEquiv_symm_apply (I : LieRinehartIdeal A L)
    (f : {f : L →ₗ⁅AlgHom.id R A⁆ L₂ // ∀ x ∈ I, f x = 0}) :
    I.liftQEquiv.symm f = I.liftQ f.1 f.2 := rfl
end QuotientMorphism
end Quotient
end LieRinehartIdeal

namespace LieRinehartAlgebra
section FirstIsomorphism
variable {R A L₁ L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L₁] [Module A L₁] [LieRingModule L₁ A] [LieAlgebra R L₁]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

/-- Kernel of a base-preserving Lie–Rinehart morphism `f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂`, which is
automatically a vertical Lie–Rinehart ideal of `(A, L₁)`. -/
def Hom.ker (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) : LieRinehartIdeal A L₁ where
  toSubmodule := LinearMap.ker (Hom.toBaseLinearMap f)
  lie_mem' x {y} hy := by change f ⁅x, y⁆ = 0; rw [f.map_lie, show f y = 0 from hy, lie_zero]
  lie_apply_eq_zero' {y} hy a := by rw [← f.apply_lie_id a y, show f y = 0 from hy, zero_lie]

/-- The underlying submodule of `Hom.ker f` is `LinearMap.ker (Hom.toBaseLinearMap f)`. -/
theorem Hom.ker_def (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) :
    (Hom.ker f).toSubmodule = LinearMap.ker (Hom.toBaseLinearMap f) := rfl

@[simp, grind =] theorem Hom.mem_ker_iff (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) {x : L₁} :
    x ∈ Hom.ker f ↔ f x = 0 := Iff.rfl

@[simp] theorem _root_.LieRinehartIdeal.ker_mkQ [IsScalarTower R A L₁]
    (I : LieRinehartIdeal A L₁) : Hom.ker (I.mkQ (R := R)) = I := by
  ext x; exact LieRinehartIdeal.Quotient.of_eq_zero_iff

/-- Corestriction of a base-preserving Lie–Rinehart morphism `f` onto its image `Hom.range f`. -/
def Hom.rangeRestrict [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂]
    (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) : L₁ →ₗ⁅AlgHom.id R A⁆ Hom.range f where
  toFun x := ⟨f x, (Hom.mem_range_iff f).mpr ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (f.map_add x y); map_smul' r x := Subtype.ext (f.map_smul r x)
  map_lie' {x y} := Subtype.ext (f.map_lie x y)
  map_smul_apply' a x := Subtype.ext (f.map_smul_id a x); apply_lie' a x := f.apply_lie a x

@[simp, grind =] theorem Hom.coe_rangeRestrict_apply [LieRinehartRing A L₂]
    [LieRinehartAlgebra R A L₂] (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (x : L₁) :
    (Hom.rangeRestrict f x : L₂) = f x := rfl

/-- **First Isomorphism Theorem for Lie–Rinehart algebras**: for every base-preserving morphism
`f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂`, `(Hom.ker f).Quotient` is canonically equivalent over `AlgEquiv.refl`
to `Hom.range f`. -/
noncomputable def Hom.quotKerEquivRange [IsScalarTower R A L₁]
    [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂] (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) :
    (Hom.ker f).Quotient ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ Hom.range f :=
  Equiv.ofBijective ((Hom.ker f).liftQ (Hom.rangeRestrict f) fun _ hx ↦ Subtype.ext hx)
    ⟨fun u v huv ↦ by
      induction u using LieRinehartIdeal.Quotient.induction_on with | h x =>
      induction v using LieRinehartIdeal.Quotient.induction_on with | h y =>
      apply LieRinehartIdeal.Quotient.of_eq_of_iff.mpr
      rw [Hom.mem_ker_iff, f.map_sub, sub_eq_zero]; exact congrArg Subtype.val huv,
     fun y ↦ by
      obtain ⟨x, hx⟩ := (Hom.mem_range_iff f).mp y.2
      exact ⟨LieRinehartIdeal.Quotient.of (Hom.ker f) x, Subtype.ext hx⟩⟩

@[simp, grind =] theorem Hom.coe_quotKerEquivRange_of [IsScalarTower R A L₁]
    [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂]
    (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (x : L₁) :
    (Hom.quotKerEquivRange f (LieRinehartIdeal.Quotient.of (Hom.ker f) x) : L₂) = f x := rfl
end FirstIsomorphism
end LieRinehartAlgebra
