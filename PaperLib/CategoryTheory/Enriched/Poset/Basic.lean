module

public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Int.ConditionallyCompleteOrder

import Mathlib.Basic.ENNReal.Operations

/-!
# Poset-Enriched Category Bases: Enriching Posets, Complete Lattices, and Canonical Examples

This module formalizes the enriching poset and complete-lattice structures underlying
poset-enriched category theory: symmetric monoidal posets (`SymMonPoset`), symmetric closed
posets (`SymClosedPoset`), and symmetric monoidal closed posets (`SymMonClosedPoset`), together
with their complete-lattice refinements, limit-preservation properties, bridges to Mathlib
quantales and monoidal closed categories, and canonical enriching bases.

## Main declarations

* **Enriching posets**: `CategoryTheory.PosetEnriched.SymMonPoset`,
  `CategoryTheory.PosetEnriched.SymClosedPoset`,
  `CategoryTheory.PosetEnriched.SymMonClosedPoset`, Galois connections, mutual uniqueness of
  tensor and internal-hom (`ihom_unique`, `tensor_unique`), and adjoint constructors
  (`SymMonClosedPoset.ofAdjointRight`, `SymMonClosedPoset.ofAdjointLeft`).
* **Complete-lattice characterization and limit preservation**:
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.ofTensorPreservesSup`,
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.ofIhomPreservesInf`,
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.symMonClosedPoset_tfae`, and supremum/infimum
  preservation laws for tensor and internal-hom (`tensor_sSup_left`, `tensor_sSup_right`,
  `ihom_sInf_right`, `ihom_sSup_left`).
* **Bridges to quantales and monoidal closed categories**:
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.ofCommQuantale`,
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.ofAddCommQuantale`,
  `CategoryTheory.PosetEnriched.SymMonPoset.toCommMonoid`,
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.isQuantale`,
  `CategoryTheory.PosetEnriched.SymMonPoset.toAddCommMonoid`,
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.isAddQuantale`,
  `CategoryTheory.PosetEnriched.SymMonPoset.toMonoidalCategory`,
  `CategoryTheory.PosetEnriched.SymMonPoset.toSymmetricCategory`,
  `CategoryTheory.PosetEnriched.SymMonClosedPoset.toMonoidalClosed`, and inverse bridges from
  symmetric monoidal / closed preorder categories.
* **Canonical enriching bases**: `CategoryTheory.PosetEnriched.boolSMC`,
  `CategoryTheory.PosetEnriched.propSMC`, `CategoryTheory.PosetEnriched.ennrealLawvereSMC`,
  `CategoryTheory.PosetEnriched.enatLawvereSMC`,
  `CategoryTheory.PosetEnriched.frameCartesianSMC`,
  `CategoryTheory.PosetEnriched.ennrealCartSMC`, `CategoryTheory.PosetEnriched.enatCartSMC`,
  `CategoryTheory.PosetEnriched.extSub`, `CategoryTheory.PosetEnriched.extGroupSMC`, uniqueness
  theorems for the extended additive bases (including the `[Nontrivial K]` sharpness witness on
  `PUnit`), and concrete specializations for `ℤ` and `ℝ`.
-/

@[expose] public section

universe u

namespace CategoryTheory.PosetEnriched

open CategoryTheory OrderDual
open scoped ENNReal

/-! ### 1. Enriching posets: SM-Ps, SC-Ps, and SMC-Ps -/

/-- A symmetric monoidal poset (SM-P) on a partially ordered set `V` consists of a monotone,
associative, commutative binary tensor product `tensor` with a two-sided unit `unit`. When `V` is a
complete lattice, this is a symmetric monoidal complete lattice (SM-CL). -/
@[ext]
structure SymMonPoset (V : Type u) [PartialOrder V] where
  /-- The monoidal tensor product operation on `V`. -/
  tensor : V → V → V
  /-- The tensor unit element of `V`. -/
  unit : V
  /-- Monotonicity of the tensor product in both arguments. -/
  tensor_mono : ∀ {x x' y y' : V}, x ≤ x' → y ≤ y' → tensor x y ≤ tensor x' y'
  /-- Associativity `x ⊗ (y ⊗ z) = (x ⊗ y) ⊗ z` of the tensor product. -/
  tensor_assoc : ∀ x y z : V, tensor x (tensor y z) = tensor (tensor x y) z
  /-- Left unit law `e ⊗ x = x`. -/
  unit_tensor : ∀ x : V, tensor unit x = x
  /-- Right unit law `x ⊗ e = x`. -/
  tensor_unit : ∀ x : V, tensor x unit = x
  /-- Commutativity `x ⊗ y = y ⊗ x` of the tensor product. -/
  tensor_comm : ∀ x y : V, tensor x y = tensor y x

attribute [simp, grind =] SymMonPoset.unit_tensor SymMonPoset.tensor_unit

namespace SymMonPoset

section

variable {V : Type u} [PartialOrder V] (S : SymMonPoset V)

/-- Monotonicity of `tensor` in its left argument. -/
theorem tensor_mono_left {x x' : V} (y : V) (hx : x ≤ x') :
    S.tensor x y ≤ S.tensor x' y :=
  S.tensor_mono hx le_rfl

/-- Monotonicity of `tensor` in its right argument. -/
theorem tensor_mono_right (x : V) {y y' : V} (hy : y ≤ y') :
    S.tensor x y ≤ S.tensor x y' :=
  S.tensor_mono le_rfl hy

/-- Left-commutativity `x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z)` for a symmetric monoidal poset. -/
theorem tensor_left_comm (x y z : V) :
    S.tensor x (S.tensor y z) = S.tensor y (S.tensor x z) := by
  rw [S.tensor_assoc, S.tensor_comm x y, ← S.tensor_assoc]

/-- Right-commutativity `(x ⊗ y) ⊗ z = (x ⊗ z) ⊗ y` for a symmetric monoidal poset. -/
theorem tensor_right_comm (x y z : V) :
    S.tensor (S.tensor x y) z = S.tensor (S.tensor x z) y := by
  rw [← S.tensor_assoc, S.tensor_comm y z, S.tensor_assoc]

end

/-- Construct a `SymMonPoset V` from a partially ordered commutative monoid whose multiplication
is monotone in the left factor. -/
@[simps] def ofCommMonoid (V : Type u) [CommMonoid V] [PartialOrder V] [MulLeftMono V] :
    SymMonPoset V where
  tensor := (· * ·)
  unit := 1
  tensor_mono {x x' y y'} hx hy := by
    refine le_trans ?_ (mul_le_mul_right hy x')
    rw [mul_comm x y, mul_comm x' y]; exact mul_le_mul_right hx y
  tensor_assoc x y z := (mul_assoc x y z).symm
  unit_tensor := one_mul
  tensor_unit := mul_one
  tensor_comm := mul_comm

/-- Construct a `SymMonPoset V` from a partially ordered additive commutative monoid whose
addition is monotone in the left summand. -/
@[simps] def ofAddCommMonoid (V : Type u) [AddCommMonoid V] [PartialOrder V] [AddLeftMono V] :
    SymMonPoset V where
  tensor := (· + ·)
  unit := 0
  tensor_mono {x x' y y'} hx hy := by
    refine le_trans ?_ (add_le_add_right hy x')
    rw [add_comm x y, add_comm x' y]; exact add_le_add_right hx y
  tensor_assoc x y z := (add_assoc x y z).symm
  unit_tensor := zero_add
  tensor_unit := add_zero
  tensor_comm := add_comm

end SymMonPoset

/-- A symmetric closed poset (SC-P) on a partially ordered set `V` consists of a binary internal-hom
operation `ihom` (antitone in the first argument and monotone in the second) and a unit `unit`
satisfying internal composition, unit, and currying-symmetry laws. When `V` is a complete lattice,
this is a symmetric closed complete lattice (SC-CL). -/
@[ext]
structure SymClosedPoset (V : Type u) [PartialOrder V] where
  /-- The internal-hom operation on `V`, antitone in the first argument and monotone in the
  second. -/
  ihom : V → V → V
  /-- The unit element of `V`. -/
  unit : V
  /-- Monotonicity of the internal-hom: antitone in the first argument and monotone in the
  second. -/
  ihom_mono : ∀ {y y' z z' : V}, y' ≤ y → z ≤ z' → ihom y z ≤ ihom y' z'
  /-- Internal composition inequality `[y, z] ≤ [[x, y], [x, z]]`. -/
  comp_le : ∀ x y z : V, ihom y z ≤ ihom (ihom x y) (ihom x z)
  /-- Unit law `[e, z] = z`. -/
  unit_ihom : ∀ z : V, ihom unit z = z
  /-- Symmetry of internal-hom currying: `x ≤ [y, z] ↔ y ≤ [x, z]`. -/
  le_ihom_comm : ∀ x y z : V, x ≤ ihom y z ↔ y ≤ ihom x z

namespace SymClosedPoset

variable {V : Type u} [PartialOrder V] (S : SymClosedPoset V)

/-- Simplification form `[e, z] = z` of the internal-hom unit law. -/
@[simp, grind =]
theorem ihom_unit (z : V) : S.ihom S.unit z = z :=
  S.unit_ihom z

/-- Antitonicity of `ihom` in its first argument. -/
theorem ihom_mono_left {y y' : V} (z : V) (hy : y' ≤ y) :
    S.ihom y z ≤ S.ihom y' z :=
  S.ihom_mono hy le_rfl

/-- Monotonicity of `ihom` in its second argument. -/
theorem ihom_mono_right (y : V) {z z' : V} (hz : z ≤ z') :
    S.ihom y z ≤ S.ihom y z' :=
  S.ihom_mono le_rfl hz

/-- Characterization of order `x ≤ y` via `e ≤ [x, y]` in a symmetric closed poset. -/
@[simp]
theorem unit_le_ihom_iff {x y : V} : S.unit ≤ S.ihom x y ↔ x ≤ y := by
  rw [S.le_ihom_comm, S.ihom_unit]

/-- Reflexivity inequality `e ≤ [x, x]` in any symmetric closed poset. -/
theorem unit_le_ihom_self (x : V) : S.unit ≤ S.ihom x x :=
  (S.unit_le_ihom_iff).mpr le_rfl

end SymClosedPoset

/-- A symmetric monoidal closed poset (SMC-P) on a partially ordered set `V` combines a
`SymMonPoset V` and a `SymClosedPoset V` sharing the same `unit` via the tensor-hom adjunction
`x ⊗ y ≤ z ↔ x ≤ [y, z]`. When `V` is a complete lattice, this is a symmetric monoidal closed
complete lattice (SMC-CL). -/
@[ext]
structure SymMonClosedPoset (V : Type u) [PartialOrder V] extends
    SymMonPoset V, SymClosedPoset V where
  /-- The tensor-hom adjunction `x ⊗ y ≤ z ↔ x ≤ [y, z]`. -/
  tensor_le_iff_le_ihom : ∀ x y z : V, tensor x y ≤ z ↔ x ≤ ihom y z

/-- The underlying symmetric closed poset of a symmetric monoidal closed poset. -/
add_decl_doc SymMonClosedPoset.toSymClosedPoset

namespace SymMonClosedPoset

section PartialOrder

variable {V : Type u} [PartialOrder V] (S : SymMonClosedPoset V)

/-- Symmetric form `x ⊗ y ≤ z ↔ y ≤ [x, z]` of the tensor-hom adjunction. -/
theorem tensor_le_iff_le_ihom' (x y z : V) :
    S.tensor x y ≤ z ↔ y ≤ S.ihom x z := by
  rw [S.tensor_comm, S.tensor_le_iff_le_ihom]

/-- For fixed `y`, `(· ⊗ y)` and `[y, ·]` form a Galois connection. -/
theorem galoisConnection (y : V) :
    GaloisConnection (fun x ↦ S.tensor x y) (S.ihom y) :=
  fun x z ↦ S.tensor_le_iff_le_ihom x y z

/-- For fixed `x`, `(x ⊗ ·)` and `[x, ·]` form a Galois connection. -/
theorem galoisConnection_left (x : V) :
    GaloisConnection (S.tensor x) (S.ihom x) :=
  fun y z ↦ S.tensor_le_iff_le_ihom' x y z

/-- Right counit (evaluation) inequality `[y, z] ⊗ y ≤ z`. -/
theorem tensor_ihom_le (y z : V) : S.tensor (S.ihom y z) y ≤ z :=
  (S.tensor_le_iff_le_ihom (S.ihom y z) y z).mpr le_rfl

/-- Left counit (evaluation) inequality `x ⊗ [x, y] ≤ y`. -/
theorem ihom_tensor_le (x y : V) : S.tensor x (S.ihom x y) ≤ y :=
  (S.tensor_le_iff_le_ihom' x (S.ihom x y) y).mpr le_rfl

/-- Unit inequality `x ≤ [y, x ⊗ y]`. -/
theorem le_ihom_tensor (x y : V) : x ≤ S.ihom y (S.tensor x y) :=
  (S.tensor_le_iff_le_ihom x y (S.tensor x y)).mp le_rfl

/-- Currying law `[x ⊗ y, z] = [x, [y, z]]` for the internal-hom. -/
theorem ihom_tensor_eq (x y z : V) :
    S.ihom (S.tensor x y) z = S.ihom x (S.ihom y z) := by
  refine eq_of_forall_le_iff fun w ↦ ?_
  rw [← S.tensor_le_iff_le_ihom, S.tensor_assoc, S.tensor_le_iff_le_ihom,
    S.tensor_le_iff_le_ihom]

/-- Symmetry of currying: `[x, [y, z]] = [y, [x, z]]`. -/
theorem ihom_comm (x y z : V) :
    S.ihom x (S.ihom y z) = S.ihom y (S.ihom x z) := by
  refine eq_of_forall_le_iff fun w ↦ ?_
  rw [← S.tensor_le_iff_le_ihom, ← S.tensor_le_iff_le_ihom, ← S.tensor_assoc,
    S.tensor_comm x y, S.tensor_assoc, S.tensor_le_iff_le_ihom,
    S.tensor_le_iff_le_ihom]

/-- Uniqueness of the internal-hom operation determined by the tensor product via the
tensor-hom adjunction. -/
theorem ihom_unique {h : V → V → V}
    (hh : ∀ x y z : V, S.tensor x y ≤ z ↔ x ≤ h y z) : h = S.ihom := by
  funext y z
  exact eq_of_forall_le_iff fun x ↦ (hh x y z).symm.trans (S.tensor_le_iff_le_ihom x y z)

/-- Uniqueness of the tensor product operation determined by the internal-hom via the
tensor-hom adjunction. -/
theorem tensor_unique {t : V → V → V}
    (ht : ∀ x y z : V, t x y ≤ z ↔ x ≤ S.ihom y z) : t = S.tensor := by
  funext x y
  exact eq_of_forall_ge_iff fun z ↦ (ht x y z).trans (S.tensor_le_iff_le_ihom x y z).symm

/-- Two `SymMonClosedPoset` structures with the same `tensor` and `unit` coincide. -/
theorem ext_of_tensor_eq {S₁ S₂ : SymMonClosedPoset V}
    (ht : S₁.tensor = S₂.tensor) (hu : S₁.unit = S₂.unit) : S₁ = S₂ := by
  have hi : S₁.ihom = S₂.ihom := by
    symm
    exact S₁.ihom_unique fun x y z ↦ by
      rw [ht]
      exact S₂.tensor_le_iff_le_ihom x y z
  cases S₁
  cases S₂
  simp only [mk.injEq] at *
  refine ⟨?_, ?_⟩
  · ext x y <;> simp [ht, hu]
  · ext x y; simp [hi]

/-- Two `SymMonClosedPoset` structures with the same `ihom` and `unit` coincide. -/
theorem ext_of_ihom_eq {S₁ S₂ : SymMonClosedPoset V}
    (hi : S₁.ihom = S₂.ihom) (hu : S₁.unit = S₂.unit) : S₁ = S₂ := by
  have ht : S₁.tensor = S₂.tensor := by
    symm
    exact S₁.tensor_unique fun x y z ↦ by
      rw [hi]
      exact S₂.tensor_le_iff_le_ihom x y z
  exact ext_of_tensor_eq ht hu

/-- Construct a `SymMonClosedPoset V` from a `SymMonPoset V` and a right adjoint `ihom`
satisfying `tensor x y ≤ z ↔ x ≤ ihom y z`. -/
@[simps toSymMonPoset ihom]
def ofAdjointRight (M : SymMonPoset V) (ihom : V → V → V)
    (hadj : ∀ x y z : V, M.tensor x y ≤ z ↔ x ≤ ihom y z) :
    SymMonClosedPoset V where
  toSymMonPoset := M
  ihom := ihom
  ihom_mono {y y' z z'} hy hz := (hadj _ y' z').mp <|
    ((M.tensor_mono_right (ihom y z) hy).trans ((hadj (ihom y z) y z).mpr le_rfl)).trans hz
  comp_le x y z := (hadj _ _ _).mp <| (hadj _ _ _).mp <| by
    rw [← M.tensor_assoc]
    exact (M.tensor_mono_right (ihom y z) ((hadj (ihom x y) x y).mpr le_rfl)).trans
      ((hadj (ihom y z) y z).mpr le_rfl)
  unit_ihom z := (eq_of_forall_le_iff fun x ↦ by rw [← hadj, M.tensor_unit]).symm
  le_ihom_comm x y z := by rw [← hadj, M.tensor_comm, hadj]
  tensor_le_iff_le_ihom := hadj

/-- Construct a `SymMonClosedPoset V` from a `SymClosedPoset V` and a left adjoint `tensor`
satisfying `tensor x y ≤ z ↔ x ≤ C.ihom y z`. -/
@[simps tensor ihom unit]
def ofAdjointLeft (C : SymClosedPoset V) (tensor : V → V → V)
    (hadj : ∀ x y z : V, tensor x y ≤ z ↔ x ≤ C.ihom y z) :
    SymMonClosedPoset V where
  tensor := tensor
  unit := C.unit
  tensor_mono {x x' y y'} hx hy :=
    (hadj x y (tensor x' y')).mpr <| hx.trans <|
      ((hadj x' y' (tensor x' y')).mp le_rfl).trans (C.ihom_mono_left _ hy)
  tensor_assoc x y z := by
    refine eq_of_forall_ge_iff fun w ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsub : C.ihom (tensor y z) w ≤ C.ihom y (C.ihom z w) :=
        (C.comp_le z (tensor y z) w).trans (C.ihom_mono_left _ ((hadj y z _).mp le_rfl))
      exact (hadj _ z w).mpr ((hadj x y _).mpr (((hadj x (tensor y z) w).mp h).trans hsub))
    · have hz : z ≤ C.ihom (tensor x y) w := (C.le_ihom_comm _ z w).mp ((hadj _ z w).mp h)
      have hcomm : tensor y x ≤ tensor x y := by rw [hadj, C.le_ihom_comm, ← hadj]
      have hsub : C.ihom (tensor x y) w ≤ C.ihom y (C.ihom x w) :=
        (C.comp_le x (tensor x y) w).trans (C.ihom_mono_left _ ((hadj y x _).mp hcomm))
      have hy : y ≤ C.ihom z (C.ihom x w) := (C.le_ihom_comm z y _).mp (hz.trans hsub)
      exact (hadj x (tensor y z) w).mpr ((C.le_ihom_comm (tensor y z) x w).mp ((hadj y z _).mpr hy))
  unit_tensor x := eq_of_forall_ge_iff fun z ↦ by rw [hadj, C.le_ihom_comm, C.ihom_unit]
  tensor_unit x := eq_of_forall_ge_iff fun z ↦ by rw [hadj, C.ihom_unit]
  tensor_comm x y := eq_of_forall_ge_iff fun z ↦ by rw [hadj, C.le_ihom_comm, hadj]
  ihom := C.ihom
  ihom_mono := C.ihom_mono
  comp_le := C.comp_le
  unit_ihom := C.unit_ihom
  le_ihom_comm := C.le_ihom_comm
  tensor_le_iff_le_ihom := hadj

end PartialOrder

/-! ### 2. Complete-lattice characterization and limit preservation (SMC-CLs) -/

section CompleteLattice

variable {V : Type u} [CompleteLattice V]

/-- Characterization formula `[y, z] = ⋁ {x | x ⊗ y ≤ z}` in any SMC-CL. -/
theorem ihom_eq_sSup (S : SymMonClosedPoset V) (y z : V) :
    S.ihom y z = sSup {x : V | S.tensor x y ≤ z} :=
  le_antisymm (le_sSup (S.tensor_ihom_le y z))
    (sSup_le fun x hx ↦ (S.tensor_le_iff_le_ihom x y z).mp hx)

/-- Characterization formula `x ⊗ y = ⋀ {z | x ≤ [y, z]}` in any SMC-CL. -/
theorem tensor_eq_sInf (S : SymMonClosedPoset V) (x y : V) :
    S.tensor x y = sInf {z : V | x ≤ S.ihom y z} :=
  le_antisymm (le_sInf fun z hz ↦ (S.tensor_le_iff_le_ihom x y z).mpr hz)
    (sInf_le (S.le_ihom_tensor x y))

/-- In any SMC-CL, `(· ⊗ y)` preserves arbitrary suprema `sSup`. -/
theorem tensor_sSup_left (S : SymMonClosedPoset V) (s : Set V) (y : V) :
    S.tensor (sSup s) y = ⨆ x ∈ s, S.tensor x y :=
  (S.galoisConnection y).l_sSup

/-- In any SMC-CL, `(x ⊗ ·)` preserves arbitrary suprema `sSup`. -/
theorem tensor_sSup_right (S : SymMonClosedPoset V) (x : V) (s : Set V) :
    S.tensor x (sSup s) = ⨆ y ∈ s, S.tensor x y :=
  (S.galoisConnection_left x).l_sSup

/-- In any SMC-CL, `(· ⊗ y)` preserves indexed suprema `iSup`. -/
theorem tensor_iSup_left (S : SymMonClosedPoset V) {ι : Sort*} (f : ι → V) (y : V) :
    S.tensor (⨆ i, f i) y = ⨆ i, S.tensor (f i) y :=
  (S.galoisConnection y).l_iSup

/-- In any SMC-CL, `(x ⊗ ·)` preserves indexed suprema `iSup`. -/
theorem tensor_iSup_right (S : SymMonClosedPoset V) {ι : Sort*} (x : V) (f : ι → V) :
    S.tensor x (⨆ i, f i) = ⨆ i, S.tensor x (f i) :=
  (S.galoisConnection_left x).l_iSup

/-- In any SMC-CL, `⊥ ⊗ y = ⊥`. -/
@[simp]
theorem tensor_bot_left (S : SymMonClosedPoset V) (y : V) : S.tensor ⊥ y = ⊥ :=
  (S.galoisConnection y).l_bot

/-- In any SMC-CL, `x ⊗ ⊥ = ⊥`. -/
@[simp]
theorem tensor_bot_right (S : SymMonClosedPoset V) (x : V) : S.tensor x ⊥ = ⊥ :=
  (S.galoisConnection_left x).l_bot

/-- In any SMC-CL, `[y, ·]` preserves arbitrary infima `sInf`. -/
theorem ihom_sInf_right (S : SymMonClosedPoset V) (y : V) (s : Set V) :
    S.ihom y (sInf s) = ⨅ z ∈ s, S.ihom y z :=
  (S.galoisConnection y).u_sInf

/-- In any SMC-CL, `[y, ·]` preserves indexed infima `iInf`. -/
theorem ihom_iInf_right (S : SymMonClosedPoset V) {ι : Sort*} (y : V) (f : ι → V) :
    S.ihom y (⨅ i, f i) = ⨅ i, S.ihom y (f i) :=
  (S.galoisConnection y).u_iInf

/-- In any SMC-CL, `[·, z]` sends arbitrary suprema `sSup` to infima `iInf`. -/
theorem ihom_sSup_left (S : SymMonClosedPoset V) (s : Set V) (z : V) :
    S.ihom (sSup s) z = ⨅ y ∈ s, S.ihom y z := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  simp only [← S.tensor_le_iff_le_ihom, S.tensor_sSup_right, iSup₂_le_iff, le_iInf₂_iff]

/-- In any SMC-CL, `[·, z]` sends indexed suprema `iSup` to indexed infima `iInf`. -/
theorem ihom_iSup_left (S : SymMonClosedPoset V) {ι : Sort*} (f : ι → V) (z : V) :
    S.ihom (⨆ i, f i) z = ⨅ i, S.ihom (f i) z := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  simp only [← S.tensor_le_iff_le_ihom, S.tensor_iSup_right, iSup_le_iff, le_iInf_iff]

/-- In any SMC-CL, `[⊥, z] = ⊤`. -/
@[simp]
theorem ihom_bot_left (S : SymMonClosedPoset V) (z : V) : S.ihom ⊥ z = ⊤ :=
  top_le_iff.mp ((S.tensor_le_iff_le_ihom ⊤ ⊥ z).mp (by simp))

/-- In any SMC-CL, `[y, ⊤] = ⊤`. -/
@[simp]
theorem ihom_top_right (S : SymMonClosedPoset V) (y : V) : S.ihom y ⊤ = ⊤ :=
  (S.galoisConnection y).u_top

/-- Construct an SMC-CL from an SM-CL `M` whose tensor `(· ⊗ y)` preserves arbitrary suprema, by
defining `[y, z] := ⋁ {x | x ⊗ y ≤ z}`. -/
def ofTensorPreservesSup (M : SymMonPoset V)
    (hsup : ∀ (s : Set V) (y : V), M.tensor (sSup s) y = ⨆ x ∈ s, M.tensor x y) :
    SymMonClosedPoset V :=
  ofAdjointRight M (fun y z ↦ sSup {x : V | M.tensor x y ≤ z}) fun x y z ↦
    ⟨fun h ↦ le_sSup h, fun h ↦
      (M.tensor_mono_left y h).trans (by rw [hsup]; exact iSup₂_le fun _ hw ↦ hw)⟩

/-- Construct an SMC-CL from an SC-CL `C` whose internal-hom `[y, ·]` preserves arbitrary infima,
by defining `x ⊗ y := ⋀ {z | x ≤ [y, z]}`. -/
def ofIhomPreservesInf (C : SymClosedPoset V)
    (hinf : ∀ (y : V) (s : Set V), C.ihom y (sInf s) = ⨅ z ∈ s, C.ihom y z) :
    SymMonClosedPoset V :=
  ofAdjointLeft C (fun x y ↦ sInf {z : V | x ≤ C.ihom y z}) fun x y z ↦
    ⟨fun h ↦ (by rw [hinf]; exact le_iInf₂ fun _ hw ↦ hw : x ≤ _).trans (C.ihom_mono_right y h),
      fun h ↦ sInf_le h⟩

/-- Three-way characterization of symmetric monoidal closed complete lattices (SMC-CLs) on a
complete lattice `V`: being an SMC-CL is equivalent to being a supremum-preserving SM-CL (with
`ihom` given by the supremum formula) and to being an infimum-preserving SC-CL (with `tensor`
given by the infimum formula). -/
theorem symMonClosedPoset_tfae (tensor ihom : V → V → V) (unit : V) :
    [ ∃ S : SymMonClosedPoset V, S.tensor = tensor ∧ S.ihom = ihom ∧ S.unit = unit,
      (∃ M : SymMonPoset V, M.tensor = tensor ∧ M.unit = unit) ∧
        (∀ (s : Set V) (y : V), tensor (sSup s) y = ⨆ x ∈ s, tensor x y) ∧
        (∀ y z : V, ihom y z = sSup {x : V | tensor x y ≤ z}),
      (∃ C : SymClosedPoset V, C.ihom = ihom ∧ C.unit = unit) ∧
        (∀ (y : V) (s : Set V), ihom y (sInf s) = ⨅ z ∈ s, ihom y z) ∧
        (∀ x y : V, tensor x y = sInf {z : V | x ≤ ihom y z}) ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨S, rfl, rfl, rfl⟩
    exact ⟨⟨S.toSymMonPoset, rfl, rfl⟩, S.tensor_sSup_left, S.ihom_eq_sSup⟩
  tfae_have 2 → 1 := by
    rintro ⟨⟨M, rfl, rfl⟩, hsup, hihom⟩
    exact ⟨ofTensorPreservesSup M hsup, rfl, funext₂ fun y z ↦ (hihom y z).symm, rfl⟩
  tfae_have 1 → 3 := by
    rintro ⟨S, rfl, rfl, rfl⟩
    exact ⟨⟨S.toSymClosedPoset, rfl, rfl⟩, S.ihom_sInf_right, S.tensor_eq_sInf⟩
  tfae_have 3 → 1 := by
    rintro ⟨⟨C, rfl, rfl⟩, hinf, hten⟩
    exact ⟨ofIhomPreservesInf C hinf, funext₂ fun x y ↦ (hten x y).symm, rfl, rfl⟩
  tfae_finish

/-- Explicit equivalence between SMC-CLs and supremum-preserving SM-CLs. -/
theorem exists_symMonClosedPoset_iff_tensor_sSup (tensor ihom : V → V → V) (unit : V) :
    (∃ S : SymMonClosedPoset V, S.tensor = tensor ∧ S.ihom = ihom ∧ S.unit = unit) ↔
      (∃ M : SymMonPoset V, M.tensor = tensor ∧ M.unit = unit) ∧
        (∀ (s : Set V) (y : V), tensor (sSup s) y = ⨆ x ∈ s, tensor x y) ∧
        (∀ y z : V, ihom y z = sSup {x : V | tensor x y ≤ z}) :=
  (symMonClosedPoset_tfae tensor ihom unit).out 1 2

/-- Explicit equivalence between SMC-CLs and infimum-preserving SC-CLs. -/
theorem exists_symMonClosedPoset_iff_ihom_sInf (tensor ihom : V → V → V) (unit : V) :
    (∃ S : SymMonClosedPoset V, S.tensor = tensor ∧ S.ihom = ihom ∧ S.unit = unit) ↔
      (∃ C : SymClosedPoset V, C.ihom = ihom ∧ C.unit = unit) ∧
        (∀ (y : V) (s : Set V), ihom y (sInf s) = ⨅ z ∈ s, ihom y z) ∧
        (∀ x y : V, tensor x y = sInf {z : V | x ≤ ihom y z}) :=
  (symMonClosedPoset_tfae tensor ihom unit).out 1 3

end CompleteLattice

end SymMonClosedPoset

/-! ### 3. Bridges to quantales and monoidal closed categories -/

section QuantaleBridge

/-- A commutative unital quantale `(V, *, 1)` canonically yields a `SymMonClosedPoset V` with
tensor multiplication `· * ·`, unit `1`, and internal-hom given by right residuation `⇨ᵣ`. -/
@[simps!]
def SymMonClosedPoset.ofCommQuantale (V : Type u) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] : SymMonClosedPoset V :=
  SymMonClosedPoset.ofAdjointRight (SymMonPoset.ofCommMonoid V) Quantale.rightMulResiduation
    fun x y z ↦ by
      simp only [SymMonPoset.ofCommMonoid_tensor]
      rw [mul_comm, ← Quantale.rightMulResiduation_le_iff_mul_le]

/-- A commutative unital additive quantale `(V, +, 0)` canonically yields a `SymMonClosedPoset V`
with tensor addition `· + ·`, unit `0`, and internal-hom given by additive right residuation. -/
@[simps!]
def SymMonClosedPoset.ofAddCommQuantale (V : Type u) [AddCommMonoid V] [CompleteLattice V]
    [IsAddQuantale V] : SymMonClosedPoset V :=
  SymMonClosedPoset.ofAdjointRight (SymMonPoset.ofAddCommMonoid V) AddQuantale.rightAddResiduation
    fun x y z ↦ by
      simp only [SymMonPoset.ofAddCommMonoid_tensor]
      rw [add_comm, ← AddQuantale.rightAddResiduation_le_iff_add_le]

/-- Forgetful conversion from a `SymMonPoset V` to a `CommMonoid V` structure (not registered as
an instance so a poset can support multiple monoidal structures without diamonds). -/
@[implicit_reducible]
def SymMonPoset.toCommMonoid {V : Type u} [PartialOrder V] (S : SymMonPoset V) :
    CommMonoid V where
  mul := S.tensor
  mul_assoc x y z := (S.tensor_assoc x y z).symm
  one := S.unit
  one_mul := S.unit_tensor
  mul_one := S.tensor_unit
  mul_comm := S.tensor_comm

/-- Forgetful conversion from a `SymMonPoset V` to an `AddCommMonoid V` structure. -/
@[implicit_reducible]
def SymMonPoset.toAddCommMonoid {V : Type u} [PartialOrder V] (S : SymMonPoset V) :
    AddCommMonoid V where
  add := S.tensor
  add_assoc x y z := (S.tensor_assoc x y z).symm
  zero := S.unit
  zero_add := S.unit_tensor
  add_zero := S.tensor_unit
  add_comm := S.tensor_comm
  nsmul := @nsmulRec V ⟨S.unit⟩ ⟨S.tensor⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- An SMC-CL `S` on a complete lattice `V` makes `(V, S.tensor)` a `Quantale` (`IsQuantale`). -/
theorem SymMonClosedPoset.isQuantale {V : Type u} [CompleteLattice V]
    (S : SymMonClosedPoset V) :
    let _ := S.toSymMonPoset.toCommMonoid
    IsQuantale V :=
  let _ := S.toSymMonPoset.toCommMonoid
  { mul_sSup_distrib := fun x s ↦ S.tensor_sSup_right x s
    sSup_mul_distrib := fun s y ↦ S.tensor_sSup_left s y }

/-- An SMC-CL `S` on a complete lattice `V` makes `(V, S.tensor)` an `AddQuantale`
(`IsAddQuantale`). -/
theorem SymMonClosedPoset.isAddQuantale {V : Type u} [CompleteLattice V]
    (S : SymMonClosedPoset V) :
    let _ := S.toSymMonPoset.toAddCommMonoid
    IsAddQuantale V :=
  let _ := S.toSymMonPoset.toAddCommMonoid
  { add_sSup_distrib := fun x s ↦ S.tensor_sSup_right x s
    sSup_add_distrib := fun s y ↦ S.tensor_sSup_left s y }

end QuantaleBridge

section MonoidalBridge

open CategoryTheory.MonoidalCategory

/-- Equip the preorder category on `V` (`Preorder.smallCategory V`) with a `MonoidalCategory V`
structure from a `SymMonPoset V` (not registered as an instance to avoid diamonds). -/
@[implicit_reducible]
def SymMonPoset.toMonoidalCategory {V : Type u} [PartialOrder V] (S : SymMonPoset V) :
    MonoidalCategory.{u} V where
  tensorObj := S.tensor
  whiskerLeft X {_ _} f := homOfLE (S.tensor_mono_right X f.le)
  whiskerRight {_ _} f Y := homOfLE (S.tensor_mono_left Y f.le)
  tensorHom {_ _ _ _} f g := homOfLE (S.tensor_mono f.le g.le)
  tensorUnit := S.unit
  associator X Y Z := eqToIso (S.tensor_assoc X Y Z).symm
  leftUnitor X := eqToIso (S.unit_tensor X)
  rightUnitor X := eqToIso (S.tensor_unit X)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Equip `V` (with `S.toMonoidalCategory`) with a `SymmetricCategory V` structure. -/
@[implicit_reducible]
def SymMonPoset.toSymmetricCategory {V : Type u} [PartialOrder V] (S : SymMonPoset V) :
    let _ := S.toMonoidalCategory; SymmetricCategory.{u} V :=
  let _ := S.toMonoidalCategory
  { braiding := fun X Y ↦ eqToIso (S.tensor_comm X Y)
    braiding_naturality_right := fun _ {_ _} _ ↦ Subsingleton.elim _ _
    braiding_naturality_left := fun {_ _} _ _ ↦ Subsingleton.elim _ _
    hexagon_forward := fun _ _ _ ↦ Subsingleton.elim _ _
    hexagon_reverse := fun _ _ _ ↦ Subsingleton.elim _ _
    symmetry := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Equip `V` (with `S.toSymMonPoset.toMonoidalCategory`) with a `MonoidalClosed V` structure from
a `SymMonClosedPoset V`. -/
@[implicit_reducible]
def SymMonClosedPoset.toMonoidalClosed {V : Type u} [PartialOrder V] (S : SymMonClosedPoset V) :
    let _ := S.toSymMonPoset.toMonoidalCategory; MonoidalClosed.{u} V :=
  let _ := S.toSymMonPoset.toMonoidalCategory
  { closed := fun X ↦
      { rightAdj := { obj := S.ihom X, map := fun f ↦ homOfLE (S.ihom_mono_right X f.le) }
        adj := Adjunction.mkOfHomEquiv
          { homEquiv := fun Y Z ↦
              { toFun := fun f ↦ homOfLE ((S.tensor_le_iff_le_ihom' X Y Z).mp f.le)
                invFun := fun g ↦ homOfLE ((S.tensor_le_iff_le_ihom' X Y Z).mpr g.le)
                left_inv := fun _ ↦ Subsingleton.elim _ _
                right_inv := fun _ ↦ Subsingleton.elim _ _ }
            homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
            homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ } } }

/-- The categorical tensor product in `S.toMonoidalCategory` agrees with `S.tensor`. -/
theorem SymMonPoset.toMonoidalCategory_tensorObj {V : Type u} [PartialOrder V]
    (S : SymMonPoset V) (x y : V) : let _ := S.toMonoidalCategory; x ⊗ y = S.tensor x y := rfl

/-- The categorical tensor unit in `S.toMonoidalCategory` agrees with `S.unit`. -/
theorem SymMonPoset.toMonoidalCategory_tensorUnit {V : Type u} [PartialOrder V]
    (S : SymMonPoset V) : let _ := S.toMonoidalCategory; 𝟙_ V = S.unit := rfl

/-- The categorical internal-hom in `S.toMonoidalClosed` agrees with `S.ihom`. -/
theorem SymMonClosedPoset.toMonoidalClosed_ihom_obj {V : Type u} [PartialOrder V]
    (S : SymMonClosedPoset V) (x y : V) :
    let _ := S.toSymMonPoset.toMonoidalCategory; let _ := S.toMonoidalClosed
    (CategoryTheory.ihom x).obj y = S.ihom x y := rfl

/-- Extract a `SymMonPoset V` from a symmetric monoidal structure on a preorder category `V`
(`PartialOrder V`). -/
def SymMonPoset.ofSymmetricMonoidalCategory (V : Type u) [PartialOrder V]
    [MonoidalCategory.{u} V] [SymmetricCategory.{u} V] : SymMonPoset V where
  tensor X Y := X ⊗ Y
  unit := 𝟙_ V
  tensor_mono {_ _ _ _} hx hy := (homOfLE hx ⊗ₘ homOfLE hy).le
  tensor_assoc X Y Z := (α_ X Y Z).to_eq.symm
  unit_tensor X := (λ_ X).to_eq
  tensor_unit X := (ρ_ X).to_eq
  tensor_comm X Y := (β_ X Y).to_eq

/-- Extract a `SymMonClosedPoset V` from a symmetric monoidal closed structure on a preorder
category `V` (`PartialOrder V`). -/
def SymMonClosedPoset.ofMonoidalClosed (V : Type u) [PartialOrder V]
    [MonoidalCategory.{u} V] [SymmetricCategory.{u} V] [MonoidalClosed.{u} V] :
    SymMonClosedPoset V :=
  SymMonClosedPoset.ofAdjointRight (SymMonPoset.ofSymmetricMonoidalCategory V)
    (fun Y Z ↦ (CategoryTheory.ihom Y).obj Z) fun X Y Z ↦ by
      change X ⊗ Y ≤ Z ↔ X ≤ (CategoryTheory.ihom Y).obj Z
      rw [(β_ X Y).to_eq]
      exact ⟨fun h ↦ ((CategoryTheory.ihom.adjunction Y).homEquiv X Z (homOfLE h)).le,
        fun h ↦ (((CategoryTheory.ihom.adjunction Y).homEquiv X Z).symm (homOfLE h)).le⟩

end MonoidalBridge

/-! ### 4. Canonical enriching complete lattices -/

section CanonicalBases

/-- The two-element Boolean enriching complete lattice `2 = ({false, true}, &&, imp, true)`. -/
def boolSMC : SymMonClosedPoset Bool :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := (· && ·), unit := true, tensor_mono := by decide, tensor_assoc := by decide
      unit_tensor := by decide, tensor_unit := by decide, tensor_comm := by decide }
    (fun x y ↦ !x || y) (by decide)

/-- Evaluation of `boolSMC.tensor`. -/
@[simp] theorem boolSMC_tensor (x y : Bool) : boolSMC.tensor x y = (x && y) := rfl

/-- Evaluation of `boolSMC.unit`. -/
@[simp] theorem boolSMC_unit : boolSMC.unit = true := rfl

/-- Evaluation of `boolSMC.ihom`. -/
@[simp] theorem boolSMC_ihom (x y : Bool) : boolSMC.ihom x y = (!x || y) := rfl

/-- Verification of the order, conjunction, and implication tables for `boolSMC`. -/
theorem boolSMC_tables :
    ((true : Bool) ≤ true ∧ ¬((true : Bool) ≤ false) ∧
      (false : Bool) ≤ true ∧ (false : Bool) ≤ false) ∧
    (boolSMC.tensor true true = true ∧ boolSMC.tensor true false = false ∧
      boolSMC.tensor false true = false ∧ boolSMC.tensor false false = false) ∧
    (boolSMC.ihom true true = true ∧ boolSMC.ihom true false = false ∧
      boolSMC.ihom false true = true ∧ boolSMC.ihom false false = true) := by decide

/-- The propositional enriching complete lattice `(Prop, ∧, →, True)`. -/
def propSMC : SymMonClosedPoset Prop :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := (· ∧ ·), unit := True, tensor_mono := fun hx hy h ↦ ⟨hx h.1, hy h.2⟩
      tensor_assoc := fun _ _ _ ↦ propext and_assoc.symm
      unit_tensor := fun _ ↦ propext (true_and _).to_iff
      tensor_unit := fun _ ↦ propext (and_true _).to_iff
      tensor_comm := fun _ _ ↦ propext and_comm }
    (fun P Q ↦ P → Q) (fun _ _ _ ↦ ⟨fun h hp hq ↦ h ⟨hp, hq⟩, fun h ⟨hp, hq⟩ ↦ h hp hq⟩)

/-- Evaluation of `propSMC.tensor`. -/
@[simp] theorem propSMC_tensor (P Q : Prop) : propSMC.tensor P Q = (P ∧ Q) := rfl

/-- Evaluation of `propSMC.unit`. -/
@[simp] theorem propSMC_unit : propSMC.unit = True := rfl

/-- Evaluation of `propSMC.ihom`. -/
@[simp] theorem propSMC_ihom (P Q : Prop) : propSMC.ihom P Q = (P → Q) := rfl

/-- Lawvere's extended nonnegative reals `ℝ≥0∞ᵒᵈ = ([0, ∞], ≥, +, ∸, 0)` as an SMC-CL. -/
noncomputable def ennrealLawvereSMC : SymMonClosedPoset ℝ≥0∞ᵒᵈ :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := fun x y ↦ toDual (ofDual x + ofDual y), unit := toDual (0 : ℝ≥0∞)
      tensor_mono := fun hx hy ↦ toDual_le_toDual.mpr (add_le_add hx hy)
      tensor_assoc := fun x y z ↦ congrArg toDual (add_assoc (ofDual x) (ofDual y) (ofDual z)).symm
      unit_tensor := fun x ↦ congrArg toDual (zero_add (ofDual x))
      tensor_unit := fun x ↦ congrArg toDual (add_zero (ofDual x))
      tensor_comm := fun x y ↦ congrArg toDual (add_comm (ofDual x) (ofDual y)) }
    (fun x y ↦ toDual (ofDual y - ofDual x))
    fun x y z ↦ by
      change toDual (ofDual x + ofDual y) ≤ z ↔ x ≤ toDual (ofDual z - ofDual y)
      rw [← ofDual_le_ofDual]; simp only [ofDual_toDual]; exact tsub_le_iff_right.symm

/-- Evaluation of `ennrealLawvereSMC.tensor`. -/
@[simp] theorem ennrealLawvereSMC_tensor (x y : ℝ≥0∞ᵒᵈ) :
    ennrealLawvereSMC.tensor x y = toDual (ofDual x + ofDual y) := rfl

/-- Evaluation of `ennrealLawvereSMC.unit`. -/
@[simp] theorem ennrealLawvereSMC_unit : ennrealLawvereSMC.unit = toDual (0 : ℝ≥0∞) := rfl

/-- Evaluation of `ennrealLawvereSMC.ihom`. -/
@[simp] theorem ennrealLawvereSMC_ihom (x y : ℝ≥0∞ᵒᵈ) :
    ennrealLawvereSMC.ihom x y = toDual (ofDual y - ofDual x) := rfl

/-- Verification of the boundary addition and truncated-subtraction identities on
`ennrealLawvereSMC`. -/
theorem ennrealLawvereSMC_tables (x y : ℝ≥0∞) (s t : NNReal) :
    ennrealLawvereSMC.tensor (toDual (s : ℝ≥0∞)) (toDual (t : ℝ≥0∞)) =
      toDual ((s + t : NNReal) : ℝ≥0∞) ∧
    ennrealLawvereSMC.tensor (toDual x) (toDual ∞) = toDual ∞ ∧
    ennrealLawvereSMC.tensor (toDual ∞) (toDual y) = toDual ∞ ∧
    ennrealLawvereSMC.ihom (toDual (s : ℝ≥0∞)) (toDual (t : ℝ≥0∞)) =
      toDual ((t - s : NNReal) : ℝ≥0∞) ∧
    ennrealLawvereSMC.ihom (toDual (s : ℝ≥0∞)) (toDual ∞) = toDual ∞ ∧
    ennrealLawvereSMC.ihom (toDual ∞) (toDual y) = toDual 0 := by
  simp [ENNReal.coe_add, ENNReal.coe_sub]

/-- Limit-derivation identities showing that any SMC-CL `S` on `ℝ≥0∞ᵒᵈ` extending addition on
`ℝ≥0` forces `x + ∞ = ∞`, `∞ + y = ∞`, `∞ ∸ s = ∞`, and `y ∸ ∞ = 0`. -/
theorem ennrealLawvereSMC_limit_identities (S : SymMonClosedPoset ℝ≥0∞ᵒᵈ)
    (x y : ℝ≥0∞ᵒᵈ) (s : NNReal)
    (hadd : ∀ a b : NNReal, S.tensor (toDual (a : ℝ≥0∞)) (toDual (b : ℝ≥0∞)) =
      toDual ((a + b : NNReal) : ℝ≥0∞)) :
    S.tensor x (toDual (∞ : ℝ≥0∞)) = toDual ∞ ∧ S.tensor (toDual (∞ : ℝ≥0∞)) y = toDual ∞ ∧
    S.ihom (toDual (s : ℝ≥0∞)) (toDual ∞) = toDual ∞ ∧ S.ihom (toDual (∞ : ℝ≥0∞)) y = toDual 0 := by
  refine ⟨S.tensor_bot_right x, S.tensor_bot_left y, ?_, S.ihom_bot_left y⟩
  have hinf : (toDual (∞ : ℝ≥0∞) : ℝ≥0∞ᵒᵈ) = ⨅ n : ℕ, toDual (n : ℝ≥0∞) := by
    have := congrArg (fun a : ℝ≥0∞ ↦ toDual a) ENNReal.iSup_natCast
    simpa [toDual_iSup] using this.symm
  rw [hinf, S.ihom_iInf_right]
  have hid : ∀ n : ℕ, S.ihom (toDual (s : ℝ≥0∞)) (toDual (n : ℝ≥0∞)) =
      toDual ((n : ℝ≥0∞) - s) := fun n ↦ eq_of_forall_le_iff fun w ↦ by
    rw [← S.tensor_le_iff_le_ihom]
    rcases eq_or_ne (ofDual w) ∞ with hw | hw
    · rw [show w = (⊥ : ℝ≥0∞ᵒᵈ) from congrArg toDual hw, S.tensor_bot_left, ← ofDual_le_ofDual]
      simp
    · lift ofDual w to NNReal using hw with r hr
      rw [show w = toDual (r : ℝ≥0∞) from congrArg toDual hr.symm, hadd r s]
      simp only [toDual_le_toDual, ENNReal.coe_add, tsub_le_iff_right]
  simp_rw [hid]
  have hsup : (⨅ n : ℕ, toDual ((n : ℝ≥0∞) - s)) = toDual (⨆ n : ℕ, (n : ℝ≥0∞) - s) :=
    (toDual_iSup _).symm
  rw [hsup, ← ENNReal.iSup_sub, ENNReal.iSup_natCast, ENNReal.top_sub_coe]
  exact hinf

/-- In `ℝ≥0∞ᵒᵈ`, any SMC-CL extending finite addition on `ℝ≥0` is uniquely determined as
`ennrealLawvereSMC`. -/
theorem eq_ennrealLawvereSMC_of_tensor_coe (S : SymMonClosedPoset ℝ≥0∞ᵒᵈ)
    (hadd : ∀ s t : NNReal, S.tensor (toDual (s : ℝ≥0∞)) (toDual (t : ℝ≥0∞)) =
      toDual ((s + t : NNReal) : ℝ≥0∞)) :
    S = ennrealLawvereSMC := by
  have htensor : S.tensor = ennrealLawvereSMC.tensor := by
    funext x y
    rcases eq_or_ne (ofDual x) ⊤ with hx | hx <;> rcases eq_or_ne (ofDual y) ⊤ with hy | hy
    · rw [show x = (⊥ : ℝ≥0∞ᵒᵈ) from congrArg toDual hx, S.tensor_bot_left]; simp
    · rw [show x = (⊥ : ℝ≥0∞ᵒᵈ) from congrArg toDual hx, S.tensor_bot_left]; simp
    · rw [show y = (⊥ : ℝ≥0∞ᵒᵈ) from congrArg toDual hy, S.tensor_bot_right]; simp
    · lift ofDual x to NNReal using hx with s hs
      lift ofDual y to NNReal using hy with t ht
      rw [show x = toDual (s : ℝ≥0∞) from congrArg toDual hs.symm,
        show y = toDual (t : ℝ≥0∞) from congrArg toDual ht.symm, hadd s t]
      simp [ENNReal.coe_add]
  have hunit : S.unit = toDual (0 : ℝ≥0∞) := by
    have h0 : S.tensor S.unit (toDual (0 : ℝ≥0∞)) = toDual (0 : ℝ≥0∞) := S.unit_tensor _
    rw [htensor] at h0
    have h0' : ofDual S.unit + 0 = 0 := congrArg ofDual h0
    rw [add_zero] at h0'
    exact congrArg toDual h0'
  exact SymMonClosedPoset.ext_of_tensor_eq htensor hunit

/-- Lawvere's extended nonnegative integers `ℕ∞ᵒᵈ = (ℕ ∪ {∞}, ≥, +, ∸, 0)` as an SMC-CL. -/
noncomputable def enatLawvereSMC : SymMonClosedPoset ℕ∞ᵒᵈ :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := fun x y ↦ toDual (ofDual x + ofDual y)
      unit := toDual (0 : ℕ∞)
      tensor_mono := fun hx hy ↦ toDual_le_toDual.mpr (add_le_add hx hy)
      tensor_assoc := fun x y z ↦ congrArg toDual (add_assoc (ofDual x) (ofDual y) (ofDual z)).symm
      unit_tensor := fun x ↦ congrArg toDual (zero_add (ofDual x))
      tensor_unit := fun x ↦ congrArg toDual (add_zero (ofDual x))
      tensor_comm := fun x y ↦ congrArg toDual (add_comm (ofDual x) (ofDual y)) }
    (fun x y ↦ toDual (ofDual y - ofDual x))
    fun x y z ↦ by
      change toDual (ofDual x + ofDual y) ≤ z ↔ x ≤ toDual (ofDual z - ofDual y)
      rw [← ofDual_le_ofDual]
      simp only [ofDual_toDual]
      exact tsub_le_iff_right.symm

/-- Evaluation of `enatLawvereSMC.tensor`. -/
@[simp]
theorem enatLawvereSMC_tensor (x y : ℕ∞ᵒᵈ) :
    enatLawvereSMC.tensor x y = toDual (ofDual x + ofDual y) := rfl

/-- Evaluation of `enatLawvereSMC.unit`. -/
@[simp]
theorem enatLawvereSMC_unit : enatLawvereSMC.unit = toDual (0 : ℕ∞) := rfl

/-- Evaluation of `enatLawvereSMC.ihom`. -/
@[simp]
theorem enatLawvereSMC_ihom (x y : ℕ∞ᵒᵈ) :
    enatLawvereSMC.ihom x y = toDual (ofDual y - ofDual x) := rfl

/-- Verification of the boundary addition and truncated-subtraction identities on
`enatLawvereSMC`. -/
theorem enatLawvereSMC_tables (x y : ℕ∞) (m n : ℕ) :
    enatLawvereSMC.tensor (toDual (m : ℕ∞)) (toDual (n : ℕ∞)) = toDual ((m + n : ℕ) : ℕ∞) ∧
    enatLawvereSMC.tensor (toDual x) (toDual ⊤) = toDual ⊤ ∧
    enatLawvereSMC.tensor (toDual ⊤) (toDual y) = toDual ⊤ ∧
    enatLawvereSMC.ihom (toDual (m : ℕ∞)) (toDual (n : ℕ∞)) = toDual ((n - m : ℕ) : ℕ∞) ∧
    enatLawvereSMC.ihom (toDual (m : ℕ∞)) (toDual ⊤) = toDual ⊤ ∧
    enatLawvereSMC.ihom (toDual ⊤) (toDual y) = toDual 0 := by
  simp

/-- In `ℕ∞ᵒᵈ`, any SMC-CL extending finite addition on `ℕ` is uniquely determined as
`enatLawvereSMC`. -/
theorem eq_enatLawvereSMC_of_tensor_natCast (S : SymMonClosedPoset ℕ∞ᵒᵈ)
    (hadd : ∀ m n : ℕ, S.tensor (toDual (m : ℕ∞)) (toDual (n : ℕ∞)) =
      toDual ((m + n : ℕ) : ℕ∞)) :
    S = enatLawvereSMC := by
  have htensor : S.tensor = enatLawvereSMC.tensor := by
    funext x y
    rcases eq_or_ne (ofDual x) ⊤ with hx | hx <;> rcases eq_or_ne (ofDual y) ⊤ with hy | hy
    · rw [show x = (⊥ : ℕ∞ᵒᵈ) from congrArg toDual hx, S.tensor_bot_left]; simp
    · rw [show x = (⊥ : ℕ∞ᵒᵈ) from congrArg toDual hx, S.tensor_bot_left]; simp
    · rw [show y = (⊥ : ℕ∞ᵒᵈ) from congrArg toDual hy, S.tensor_bot_right]; simp
    · lift ofDual x to ℕ using hx with m hm
      lift ofDual y to ℕ using hy with n hn
      rw [show x = toDual (m : ℕ∞) from congrArg toDual hm.symm,
        show y = toDual (n : ℕ∞) from congrArg toDual hn.symm, hadd m n]
      simp
  have hunit : S.unit = toDual (0 : ℕ∞) := by
    have h0 : S.tensor S.unit (toDual (0 : ℕ∞)) = toDual (0 : ℕ∞) := S.unit_tensor _
    rw [htensor] at h0
    have h0' : ofDual S.unit + 0 = 0 := congrArg ofDual h0
    rw [add_zero] at h0'
    exact congrArg toDual h0'
  exact SymMonClosedPoset.ext_of_tensor_eq htensor hunit

/-- Every frame (complete Heyting algebra) `L` carries a Cartesian closed SMC-CL structure with
`tensor = (· ⊓ ·)`, `ihom = (· ⇨ ·)`, and `unit = ⊤`. -/
def frameCartesianSMC (L : Type u) [Order.Frame L] : SymMonClosedPoset L :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := (· ⊓ ·)
      unit := ⊤
      tensor_mono := fun hx hy ↦ inf_le_inf hx hy
      tensor_assoc := fun x y z ↦ (inf_assoc x y z).symm
      unit_tensor := top_inf_eq
      tensor_unit := inf_top_eq
      tensor_comm := inf_comm }
    (· ⇨ ·)
    fun _ _ _ ↦ le_himp_iff.symm

/-- Evaluation of `(frameCartesianSMC L).tensor`. -/
@[simp]
theorem frameCartesianSMC_tensor (L : Type u) [Order.Frame L] (x y : L) :
    (frameCartesianSMC L).tensor x y = x ⊓ y := rfl

/-- Evaluation of `(frameCartesianSMC L).unit`. -/
@[simp]
theorem frameCartesianSMC_unit (L : Type u) [Order.Frame L] :
    (frameCartesianSMC L).unit = ⊤ := rfl

/-- Evaluation of `(frameCartesianSMC L).ihom`. -/
@[simp]
theorem frameCartesianSMC_ihom (L : Type u) [Order.Frame L] (x y : L) :
    (frameCartesianSMC L).ihom x y = x ⇨ y := rfl

/-- `boolSMC` coincides with the frame Cartesian SMC-CL on `Bool`. -/
theorem boolSMC_eq_frameCartesianSMC : boolSMC = frameCartesianSMC Bool := by
  refine SymMonClosedPoset.ext_of_tensor_eq ?_ rfl
  funext x y
  cases x <;> cases y <;> rfl

/-- `propSMC` coincides with the frame Cartesian SMC-CL on `Prop`. -/
theorem propSMC_eq_frameCartesianSMC : propSMC = frameCartesianSMC Prop :=
  SymMonClosedPoset.ext_of_tensor_eq rfl rfl

/-- The ultrametric Cartesian SMC-CL on `ℝ≥0∞ᵒᵈ` with `tensor = max`, `unit = 0`, and
`ihom x y = if x ≥ y then 0 else y`. -/
noncomputable def ennrealCartSMC : SymMonClosedPoset ℝ≥0∞ᵒᵈ :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := fun x y ↦ toDual (max (ofDual x) (ofDual y))
      unit := toDual (0 : ℝ≥0∞)
      tensor_mono := fun hx hy ↦ toDual_le_toDual.mpr (max_le_max hx hy)
      tensor_assoc := fun x y z ↦ congrArg toDual (max_assoc (ofDual x) (ofDual y) (ofDual z)).symm
      unit_tensor := fun x ↦ congrArg toDual (max_eq_right (zero_le : (0 : ℝ≥0∞) ≤ _))
      tensor_unit := fun x ↦ congrArg toDual (max_eq_left (zero_le : (0 : ℝ≥0∞) ≤ _))
      tensor_comm := fun x y ↦ congrArg toDual (max_comm (ofDual x) (ofDual y)) }
    (fun x y ↦ toDual (if ofDual y ≤ ofDual x then (0 : ℝ≥0∞) else ofDual y))
    fun x y z ↦ by
      change ofDual z ≤ max (ofDual x) (ofDual y) ↔
        (if ofDual z ≤ ofDual y then (0 : ℝ≥0∞) else ofDual z) ≤ ofDual x
      split_ifs with hzy
      · exact ⟨fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _), fun _ ↦ le_max_of_le_right hzy⟩
      · exact ⟨fun h ↦ (le_max_iff.mp h).resolve_right hzy, fun h ↦ le_max_of_le_left h⟩

/-- Evaluation of `ennrealCartSMC.tensor`. -/
@[simp]
theorem ennrealCartSMC_tensor (x y : ℝ≥0∞ᵒᵈ) :
    ennrealCartSMC.tensor x y = toDual (max (ofDual x) (ofDual y)) := rfl

/-- Evaluation of `ennrealCartSMC.unit`. -/
@[simp]
theorem ennrealCartSMC_unit : ennrealCartSMC.unit = toDual (0 : ℝ≥0∞) := rfl

/-- Evaluation of `ennrealCartSMC.ihom`. -/
@[simp]
theorem ennrealCartSMC_ihom (x y : ℝ≥0∞ᵒᵈ) :
    ennrealCartSMC.ihom x y = toDual (if ofDual y ≤ ofDual x then 0 else ofDual y) := rfl

/-- `ennrealCartSMC` coincides with the frame Cartesian SMC-CL on `ℝ≥0∞ᵒᵈ`. -/
theorem ennrealCartSMC_eq_frameCartesianSMC : ennrealCartSMC = frameCartesianSMC ℝ≥0∞ᵒᵈ :=
  SymMonClosedPoset.ext_of_tensor_eq rfl rfl

/-- `ennrealLawvereSMC` and `ennrealCartSMC` are distinct SMC-CL structures on `ℝ≥0∞ᵒᵈ`. -/
theorem ennrealLawvereSMC_ne_ennrealCartSMC : ennrealLawvereSMC ≠ ennrealCartSMC := by
  intro h
  have h1 := congrArg (fun S ↦ S.tensor (toDual (1 : ℝ≥0∞)) (toDual (1 : ℝ≥0∞))) h
  have h2 : (1 : ℝ≥0∞) + 1 = max (1 : ℝ≥0∞) 1 := congrArg ofDual h1
  norm_num at h2

/-- The discrete ultrametric Cartesian SMC-CL on `ℕ∞ᵒᵈ` with `tensor = max`, `unit = 0`, and
`ihom x y = if x ≥ y then 0 else y`. -/
noncomputable def enatCartSMC : SymMonClosedPoset ℕ∞ᵒᵈ :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := fun x y ↦ toDual (max (ofDual x) (ofDual y))
      unit := toDual (0 : ℕ∞)
      tensor_mono := fun hx hy ↦ toDual_le_toDual.mpr (max_le_max hx hy)
      tensor_assoc := fun x y z ↦ congrArg toDual (max_assoc (ofDual x) (ofDual y) (ofDual z)).symm
      unit_tensor := fun x ↦ congrArg toDual (max_eq_right (zero_le : (0 : ℕ∞) ≤ _))
      tensor_unit := fun x ↦ congrArg toDual (max_eq_left (zero_le : (0 : ℕ∞) ≤ _))
      tensor_comm := fun x y ↦ congrArg toDual (max_comm (ofDual x) (ofDual y)) }
    (fun x y ↦ toDual (if ofDual y ≤ ofDual x then (0 : ℕ∞) else ofDual y))
    fun x y z ↦ by
      change ofDual z ≤ max (ofDual x) (ofDual y) ↔
        (if ofDual z ≤ ofDual y then (0 : ℕ∞) else ofDual z) ≤ ofDual x
      split_ifs with hzy
      · exact ⟨fun _ ↦ (zero_le : (0 : ℕ∞) ≤ _), fun _ ↦ le_max_of_le_right hzy⟩
      · exact ⟨fun h ↦ (le_max_iff.mp h).resolve_right hzy, fun h ↦ le_max_of_le_left h⟩

/-- Evaluation of `enatCartSMC.tensor`. -/
@[simp]
theorem enatCartSMC_tensor (x y : ℕ∞ᵒᵈ) :
    enatCartSMC.tensor x y = toDual (max (ofDual x) (ofDual y)) := rfl

/-- Evaluation of `enatCartSMC.unit`. -/
@[simp]
theorem enatCartSMC_unit : enatCartSMC.unit = toDual (0 : ℕ∞) := rfl

/-- Evaluation of `enatCartSMC.ihom`. -/
@[simp]
theorem enatCartSMC_ihom (x y : ℕ∞ᵒᵈ) :
    enatCartSMC.ihom x y = toDual (if ofDual y ≤ ofDual x then 0 else ofDual y) := rfl

/-- `enatCartSMC` coincides with the frame Cartesian SMC-CL on `ℕ∞ᵒᵈ`. -/
theorem enatCartSMC_eq_frameCartesianSMC : enatCartSMC = frameCartesianSMC ℕ∞ᵒᵈ :=
  SymMonClosedPoset.ext_of_tensor_eq rfl rfl

/-- `enatLawvereSMC` and `enatCartSMC` are distinct SMC-CL structures on `ℕ∞ᵒᵈ`. -/
theorem enatLawvereSMC_ne_enatCartSMC : enatLawvereSMC ≠ enatCartSMC := by
  intro h
  have h1 := congrArg (fun S ↦ S.tensor (toDual (1 : ℕ∞)) (toDual (1 : ℕ∞))) h
  have h2 : (1 : ℕ∞) + 1 = max (1 : ℕ∞) 1 := congrArg (fun x : ℕ∞ᵒᵈ ↦ ofDual x) h1
  norm_num at h2

section ExtendedGroup

variable {K : Type u}

/-- Extended subtraction `y - x` on the two-sided completion `WithTop (WithBot K)`:
returns `-∞` (`⊥`) when `y = -∞` or `x = +∞`, returns `+∞` (`⊤`) otherwise when `y = +∞` or
`x = -∞`, and subtracts `t - s` on finite elements. -/
def extSub [Sub K] : WithTop (WithBot K) → WithTop (WithBot K) → WithTop (WithBot K)
  | _, ⊤ => (⊥ : WithBot K)
  | ⊤, (_ : WithBot K) => ⊤
  | ((⊥ : WithBot K) : WithTop (WithBot K)), (_ : WithBot K) => (⊥ : WithBot K)
  | (((_ : K) : WithBot K) : WithTop (WithBot K)), (⊥ : WithBot K) => ⊤
  | (((t : K) : WithBot K) : WithTop (WithBot K)),
      (((s : K) : WithBot K) : WithTop (WithBot K)) => (((t - s : K) : WithBot K) :
        WithTop (WithBot K))

/-- Extended subtraction of `+∞` yields `-∞`. -/
@[simp] theorem extSub_top [Sub K] (y : WithTop (WithBot K)) : extSub y ⊤ = ⊥ := by cases y <;> rfl

/-- Extended subtraction `(+∞) - s = +∞` for finite `s : K`. -/
@[simp] theorem extSub_top_coe [Sub K] (s : K) :
    extSub (⊤ : WithTop (WithBot K)) ((s : WithBot K) : WithTop (WithBot K)) = ⊤ := rfl

/-- Extended subtraction `(+∞) - (-∞) = +∞`. -/
@[simp] theorem extSub_top_bot [Sub K] : extSub (⊤ : WithTop (WithBot K)) ⊥ = ⊤ := rfl

/-- Extended subtraction out of `-∞` yields `-∞`. -/
@[simp] theorem extSub_bot_left [Sub K] (x : WithTop (WithBot K)) :
    extSub (⊥ : WithTop (WithBot K)) x = ⊥ := by cases x <;> rfl

/-- Extended subtraction `t - (-∞) = +∞` for finite `t : K`. -/
@[simp] theorem extSub_coe_bot [Sub K] (t : K) :
    extSub ((t : WithBot K) : WithTop (WithBot K)) ⊥ = ⊤ := rfl

/-- Extended subtraction on finite elements `t, s : K` agrees with `t - s`. -/
@[simp] theorem extSub_coe_coe [Sub K] (t s : K) :
    extSub ((t : WithBot K) : WithTop (WithBot K)) ((s : WithBot K) : WithTop (WithBot K)) =
      (((t - s : K) : WithBot K) : WithTop (WithBot K)) := rfl

section AddTable

variable [Add K]

/-- Extended addition `(-∞) + (-∞) = -∞`. -/
@[simp] theorem ext_bot_add_bot : (⊥ : WithTop (WithBot K)) + ⊥ = ⊥ := rfl

/-- Extended addition `(-∞) + t = -∞` for finite `t : K`. -/
@[simp] theorem ext_bot_add_coe (t : K) :
    (⊥ : WithTop (WithBot K)) + ((t : WithBot K) : WithTop (WithBot K)) = ⊥ := rfl

/-- Extended addition `s + (-∞) = -∞` for finite `s : K`. -/
@[simp] theorem ext_coe_add_bot (s : K) :
    ((s : WithBot K) : WithTop (WithBot K)) + ⊥ = ⊥ := rfl

private theorem ext_coe_add_coe (s t : K) :
    ((s : WithBot K) : WithTop (WithBot K)) + ((t : WithBot K) : WithTop (WithBot K)) =
      (((s + t : K) : WithBot K) : WithTop (WithBot K)) := rfl

end AddTable

section AdjunctionAndSMC

variable [AddCommGroup K] [ConditionallyCompleteLinearOrder K] [IsOrderedAddMonoid K]

/-- Adjointness `z - y ≤ x ↔ z ≤ x + y` for `extSub` and addition on `WithTop (WithBot K)`. -/
theorem extSub_le_iff_le_add {x y z : WithTop (WithBot K)} :
    extSub z y ≤ x ↔ z ≤ x + y := by
  cases z using WithTop.recTopCoe with
  | top => cases y using WithTop.recTopCoe with
    | top => simp
    | coe y => cases y using WithBot.recBotCoe with
      | bot => cases x using WithTop.recTopCoe with
        | top => simp
        | coe x => cases x using WithBot.recBotCoe with
          | bot => simp
          | coe r => change extSub ⊤ ⊥ ≤ _ ↔ ⊤ ≤ _ + ⊥; rw [extSub_top_bot, ext_coe_add_bot]; simp
      | coe s => cases x using WithTop.recTopCoe with
        | top => simp
        | coe x => cases x using WithBot.recBotCoe with
          | bot => simp
          | coe r => rw [extSub_top_coe, ← WithTop.coe_add, ← WithBot.coe_add]; simp
  | coe z => cases z using WithBot.recBotCoe with
    | bot => simp
    | coe t => cases y using WithTop.recTopCoe with
      | top => simp
      | coe y => cases y using WithBot.recBotCoe with
        | bot => cases x using WithTop.recTopCoe with
          | top => simp
          | coe x => cases x using WithBot.recBotCoe with
            | bot => simp
            | coe r => change extSub _ ⊥ ≤ _ ↔ _ ≤ _ + ⊥; rw [extSub_coe_bot, ext_coe_add_bot]; simp
        | coe s => cases x using WithTop.recTopCoe with
          | top => simp
          | coe x => cases x using WithBot.recBotCoe with
            | bot => change _ ≤ ⊥ ↔ _ ≤ ⊥ + _; rw [extSub_coe_coe, ext_bot_add_coe]; simp
            | coe r =>
              rw [extSub_coe_coe, ext_coe_add_coe]
              simp only [WithTop.coe_le_coe, WithBot.coe_le_coe, sub_le_iff_le_add]

end AdjunctionAndSMC

/-- The two-sided extended ordered group base `(WithTop (WithBot K))ᵒᵈ = (K ∪ {-∞, ∞}, ≥, +,
extSub, 0)` as an SMC-CL for any conditionally complete linearly ordered abelian group `K`. -/
noncomputable def extGroupSMC (K : Type u) [AddCommGroup K] [ConditionallyCompleteLinearOrder K]
    [IsOrderedAddMonoid K] : SymMonClosedPoset (WithTop (WithBot K))ᵒᵈ :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := fun x y ↦ toDual (ofDual x + ofDual y)
      unit := toDual (0 : WithTop (WithBot K))
      tensor_mono := fun hx hy ↦ toDual_le_toDual.mpr (add_le_add hx hy)
      tensor_assoc := fun x y z ↦ congrArg toDual (add_assoc (ofDual x) (ofDual y) (ofDual z)).symm
      unit_tensor := fun x ↦ congrArg toDual (zero_add (ofDual x))
      tensor_unit := fun x ↦ congrArg toDual (add_zero (ofDual x))
      tensor_comm := fun x y ↦ congrArg toDual (add_comm (ofDual x) (ofDual y)) }
    (fun x y ↦ toDual (extSub (ofDual y) (ofDual x)))
    fun x y z ↦ by
      change toDual (ofDual x + ofDual y) ≤ z ↔ x ≤ toDual (extSub (ofDual z) (ofDual y))
      rw [← ofDual_le_ofDual]; simp only [ofDual_toDual]; exact extSub_le_iff_le_add.symm

section ExtGroupFacts

variable [AddCommGroup K] [ConditionallyCompleteLinearOrder K] [IsOrderedAddMonoid K]

/-- Evaluation of `(extGroupSMC K).tensor`. -/
@[simp] theorem extGroupSMC_tensor (x y : (WithTop (WithBot K))ᵒᵈ) :
    (extGroupSMC K).tensor x y = toDual (ofDual x + ofDual y) := rfl

/-- Evaluation of `(extGroupSMC K).unit`. -/
@[simp] theorem extGroupSMC_unit :
    (extGroupSMC K).unit = toDual (0 : WithTop (WithBot K)) := rfl

/-- Evaluation of `(extGroupSMC K).ihom`. -/
@[simp] theorem extGroupSMC_ihom (x y : (WithTop (WithBot K))ᵒᵈ) :
    (extGroupSMC K).ihom x y = toDual (extSub (ofDual y) (ofDual x)) := rfl

/-- All 9 entries of the addition and subtraction tables for `extGroupSMC K`. -/
theorem extGroupSMC_tables (s t : K) :
    let bot : WithTop (WithBot K) := ⊥
    let top : WithTop (WithBot K) := ⊤
    let cs : WithTop (WithBot K) := ((s : WithBot K) : WithTop (WithBot K))
    let ct : WithTop (WithBot K) := ((t : WithBot K) : WithTop (WithBot K))
    ((extGroupSMC K).tensor (toDual bot) (toDual bot) = toDual bot ∧
     (extGroupSMC K).tensor (toDual bot) (toDual ct) = toDual bot ∧
     (extGroupSMC K).tensor (toDual bot) (toDual top) = toDual top ∧
     (extGroupSMC K).tensor (toDual cs) (toDual bot) = toDual bot ∧
     (extGroupSMC K).tensor (toDual cs) (toDual ct) =
       toDual (((s + t : K) : WithBot K) : WithTop (WithBot K)) ∧
     (extGroupSMC K).tensor (toDual cs) (toDual top) = toDual top ∧
     (extGroupSMC K).tensor (toDual top) (toDual bot) = toDual top ∧
     (extGroupSMC K).tensor (toDual top) (toDual ct) = toDual top ∧
     (extGroupSMC K).tensor (toDual top) (toDual top) = toDual top) ∧
    ((extGroupSMC K).ihom (toDual bot) (toDual bot) = toDual bot ∧
     (extGroupSMC K).ihom (toDual bot) (toDual ct) = toDual top ∧
     (extGroupSMC K).ihom (toDual bot) (toDual top) = toDual top ∧
     (extGroupSMC K).ihom (toDual cs) (toDual bot) = toDual bot ∧
     (extGroupSMC K).ihom (toDual cs) (toDual ct) =
       toDual (((t - s : K) : WithBot K) : WithTop (WithBot K)) ∧
     (extGroupSMC K).ihom (toDual cs) (toDual top) = toDual top ∧
     (extGroupSMC K).ihom (toDual top) (toDual bot) = toDual bot ∧
     (extGroupSMC K).ihom (toDual top) (toDual ct) = toDual bot ∧
     (extGroupSMC K).ihom (toDual top) (toDual top) = toDual bot) := by
  simp only [extGroupSMC_tensor, extGroupSMC_ihom, ofDual_toDual, ext_bot_add_bot,
    ext_bot_add_coe, ext_coe_add_bot, ext_coe_add_coe, WithTop.add_top, WithTop.top_add,
    extSub_bot_left, extSub_coe_bot, extSub_top_bot, extSub_coe_coe, extSub_top_coe,
    extSub_top, and_self]

/-- Addition in `WithTop (WithBot K)` distributes over arbitrary infima `sInf`. -/
theorem ext_add_sInf (a : WithTop (WithBot K)) (s : Set (WithTop (WithBot K))) :
    a + sInf s = ⨅ b ∈ s, a + b := by
  have h := (extGroupSMC K).tensor_sSup_right (toDual a) (ofDual ⁻¹' s)
  have hl : (extGroupSMC K).tensor (toDual a) (sSup (ofDual ⁻¹' s)) = toDual (a + sInf s) := by
    rw [← toDual_sInf]; rfl
  have hr : (⨆ y ∈ ofDual ⁻¹' s, (extGroupSMC K).tensor (toDual a) y) =
      toDual (⨅ b ∈ s, a + b) := by
    refine le_antisymm (iSup₂_le fun y hy ↦ toDual_le_toDual.mpr (iInf₂_le (ofDual y) hy)) ?_
    rw [← ofDual_le_ofDual, ofDual_toDual]
    exact le_iInf₂ fun b hb ↦ ofDual_le_ofDual.mpr
      (le_iSup₂ (f := fun y _ ↦ (extGroupSMC K).tensor (toDual a) y) (toDual b) hb)
  rw [hl, hr] at h
  exact congrArg (fun x : (WithTop (WithBot K))ᵒᵈ ↦ ofDual x) h

private theorem iInf_coe_eq_bot [Nontrivial K] :
    (⨅ t : K, ((t : WithBot K) : WithTop (WithBot K))) = ⊥ := by
  generalize hm : (⨅ t : K, ((t : WithBot K) : WithTop (WithBot K))) = m
  cases m using WithTop.recTopCoe with
  | top =>
    exfalso
    have hle : (⊤ : WithTop (WithBot K)) ≤ ((0 : WithBot K) : WithTop (WithBot K)) := by
      rw [← hm]; exact iInf_le (fun t : K ↦ ((t : WithBot K) : WithTop (WithBot K))) 0
    exact WithTop.not_top_le_coe _ hle
  | coe x => cases x using WithBot.recBotCoe with
    | bot => rfl
    | coe a =>
      exfalso
      obtain ⟨c, hc⟩ := exists_ne (0 : K)
      let d : K := if 0 < c then -c else c
      have hd : d < 0 := by
        dsimp [d]; split_ifs with h
        · exact neg_lt_zero.mpr h
        · exact lt_of_le_of_ne (not_lt.mp h) hc
      have hle : ((a : WithBot K) : WithTop (WithBot K)) ≤
          (((a + d : K) : WithBot K) : WithTop (WithBot K)) := by
        rw [← hm]; exact iInf_le (fun t : K ↦ ((t : WithBot K) : WithTop (WithBot K))) (a + d)
      exact hd.not_ge (by simpa using WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hle))

private theorem iSup_coe_eq_top [Nontrivial K] :
    (⨆ t : K, ((t : WithBot K) : WithTop (WithBot K))) = ⊤ := by
  generalize hm : (⨆ t : K, ((t : WithBot K) : WithTop (WithBot K))) = m
  cases m using WithTop.recTopCoe with
  | top => rfl
  | coe x => cases x using WithBot.recBotCoe with
    | bot =>
      exfalso
      have hle : ((0 : WithBot K) : WithTop (WithBot K)) ≤
          ((⊥ : WithBot K) : WithTop (WithBot K)) := by
        rw [← hm]; exact le_iSup (fun t : K ↦ ((t : WithBot K) : WithTop (WithBot K))) 0
      exact WithBot.not_coe_le_bot 0 (WithTop.coe_le_coe.mp hle)
    | coe a =>
      exfalso
      obtain ⟨c, hc⟩ := exists_ne (0 : K)
      let d : K := if 0 < c then c else -c
      have hd : 0 < d := by
        dsimp [d]; split_ifs with h
        · exact h
        · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hc)
      have hle : (((a + d : K) : WithBot K) : WithTop (WithBot K)) ≤
          ((a : WithBot K) : WithTop (WithBot K)) := by
        rw [← hm]; exact le_iSup (fun t : K ↦ ((t : WithBot K) : WithTop (WithBot K))) (a + d)
      exact hd.not_ge (by simpa using WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hle))

private theorem ext_toDual_bot_eq_iSup [Nontrivial K] :
    (toDual (⊥ : WithTop (WithBot K)) : (WithTop (WithBot K))ᵒᵈ) =
      ⨆ t : K, toDual ((t : WithBot K) : WithTop (WithBot K)) := by
  have := congrArg (fun x : WithTop (WithBot K) ↦ toDual x) (iInf_coe_eq_bot (K := K))
  simpa [toDual_iInf] using this.symm

private theorem ext_toDual_top_eq_iInf [Nontrivial K] :
    (toDual (⊤ : WithTop (WithBot K)) : (WithTop (WithBot K))ᵒᵈ) =
      ⨅ t : K, toDual ((t : WithBot K) : WithTop (WithBot K)) := by
  have := congrArg (fun x : WithTop (WithBot K) ↦ toDual x) (iSup_coe_eq_top (K := K))
  simpa [toDual_iSup] using this.symm

private theorem ext_tensor_coe_bot [Nontrivial K]
    (S : SymMonClosedPoset (WithTop (WithBot K))ᵒᵈ)
    (hadd : ∀ a b : K, S.tensor (toDual ((a : WithBot K) : WithTop (WithBot K)))
      (toDual ((b : WithBot K) : WithTop (WithBot K))) =
      toDual (((a + b : K) : WithBot K) : WithTop (WithBot K))) (s : K) :
    S.tensor (toDual ((s : WithBot K) : WithTop (WithBot K)))
      (toDual (⊥ : WithTop (WithBot K))) = toDual (⊥ : WithTop (WithBot K)) := by
  rw [ext_toDual_bot_eq_iSup, S.tensor_iSup_right]
  simp_rw [hadd]
  have hsurj : Function.Surjective (fun t : K ↦ s + t) := fun u ↦ ⟨u - s, add_sub_cancel s u⟩
  rw [hsurj.iSup_comp (fun u : K ↦ toDual ((u : WithBot K) : WithTop (WithBot K))),
    ← ext_toDual_bot_eq_iSup]

private theorem ext_tensor_bot_bot [Nontrivial K]
    (S : SymMonClosedPoset (WithTop (WithBot K))ᵒᵈ)
    (hadd : ∀ a b : K, S.tensor (toDual ((a : WithBot K) : WithTop (WithBot K)))
      (toDual ((b : WithBot K) : WithTop (WithBot K))) =
      toDual (((a + b : K) : WithBot K) : WithTop (WithBot K))) :
    S.tensor (toDual (⊥ : WithTop (WithBot K))) (toDual (⊥ : WithTop (WithBot K))) =
      toDual (⊥ : WithTop (WithBot K)) := by
  nth_rw 1 [ext_toDual_bot_eq_iSup]; rw [S.tensor_iSup_left]
  simp_rw [ext_tensor_coe_bot S hadd]; exact iSup_const

private theorem ext_ihom_coe_coe_of_tensor_coe [Nontrivial K]
    (S : SymMonClosedPoset (WithTop (WithBot K))ᵒᵈ)
    (hadd : ∀ a b : K, S.tensor (toDual ((a : WithBot K) : WithTop (WithBot K)))
      (toDual ((b : WithBot K) : WithTop (WithBot K))) =
      toDual (((a + b : K) : WithBot K) : WithTop (WithBot K))) (u v : K) :
    S.ihom (toDual ((u : WithBot K) : WithTop (WithBot K)))
      (toDual ((v : WithBot K) : WithTop (WithBot K))) =
      toDual (((v - u : K) : WithBot K) : WithTop (WithBot K)) := by
  refine eq_of_forall_le_iff fun w ↦ ?_
  rw [← S.tensor_le_iff_le_ihom]
  obtain ⟨a, rfl⟩ := toDual.surjective w
  cases a using WithTop.recTopCoe with
  | top =>
    change S.tensor (⊥ : (WithTop (WithBot K))ᵒᵈ) _ ≤ _ ↔ _
    rw [S.tensor_bot_left]; exact ⟨fun _ ↦ bot_le, fun _ ↦ bot_le⟩
  | coe a' => cases a' using WithBot.recBotCoe with
    | bot =>
      have hbu : S.tensor (toDual (⊥ : WithTop (WithBot K)))
          (toDual ((u : WithBot K) : WithTop (WithBot K))) = toDual ⊥ := by
        rw [S.tensor_comm]; exact ext_tensor_coe_bot S hadd u
      rw [show ((⊥ : WithBot K) : WithTop (WithBot K)) = ⊥ from rfl, hbu, ← ofDual_le_ofDual]
      simp
    | coe r =>
      simp only [hadd r u, toDual_le_toDual, WithTop.coe_le_coe, WithBot.coe_le_coe,
        sub_le_iff_le_add]

/-- Limit-derivation identities showing that when `K` is nontrivial, any SMC-CL `S` on
`(WithTop (WithBot K))ᵒᵈ` extending addition on `K` forces all infinite-value addition and
subtraction identities for `±∞`. -/
theorem extGroupSMC_limit_identities [Nontrivial K]
    (S : SymMonClosedPoset (WithTop (WithBot K))ᵒᵈ)
    (x y : (WithTop (WithBot K))ᵒᵈ) (s t : K)
    (hadd : ∀ a b : K, S.tensor (toDual ((a : WithBot K) : WithTop (WithBot K)))
      (toDual ((b : WithBot K) : WithTop (WithBot K))) =
      toDual (((a + b : K) : WithBot K) : WithTop (WithBot K))) :
    S.tensor x (toDual (⊤ : WithTop (WithBot K))) = toDual ⊤ ∧
    S.tensor (toDual (⊤ : WithTop (WithBot K))) y = toDual ⊤ ∧
    S.tensor (toDual ((s : WithBot K) : WithTop (WithBot K)))
      (toDual (⊥ : WithTop (WithBot K))) = toDual ⊥ ∧
    S.tensor (toDual (⊥ : WithTop (WithBot K)))
      (toDual ((t : WithBot K) : WithTop (WithBot K))) = toDual ⊥ ∧
    S.tensor (toDual (⊥ : WithTop (WithBot K))) (toDual (⊥ : WithTop (WithBot K))) = toDual ⊥ ∧
    S.ihom (toDual (⊤ : WithTop (WithBot K))) y = toDual ⊥ ∧
    S.ihom x (toDual (⊥ : WithTop (WithBot K))) = toDual ⊥ ∧
    S.ihom (toDual ((s : WithBot K) : WithTop (WithBot K)))
      (toDual (⊤ : WithTop (WithBot K))) = toDual ⊤ ∧
    S.ihom (toDual (⊥ : WithTop (WithBot K)))
      (toDual ((t : WithBot K) : WithTop (WithBot K))) = toDual ⊤ ∧
    S.ihom (toDual (⊥ : WithTop (WithBot K))) (toDual (⊤ : WithTop (WithBot K))) = toDual ⊤ := by
  have h1 : ∀ u : K, S.ihom (toDual ((u : WithBot K) : WithTop (WithBot K)))
      (toDual (⊤ : WithTop (WithBot K))) = toDual ⊤ := fun u ↦ by
    rw [ext_toDual_top_eq_iInf, S.ihom_iInf_right]
    simp_rw [ext_ihom_coe_coe_of_tensor_coe S hadd]
    have hsurj : Function.Surjective (fun v : K ↦ v - u) :=
      fun w ↦ ⟨w + u, add_sub_cancel_right w u⟩
    rw [hsurj.iInf_comp (fun w : K ↦ toDual ((w : WithBot K) : WithTop (WithBot K))),
      ← ext_toDual_top_eq_iInf]
  have h2 : S.ihom (toDual (⊥ : WithTop (WithBot K)))
      (toDual ((t : WithBot K) : WithTop (WithBot K))) = toDual ⊤ := by
    rw [ext_toDual_bot_eq_iSup, S.ihom_iSup_left]
    simp_rw [ext_ihom_coe_coe_of_tensor_coe S hadd]
    have hsurj : Function.Surjective (fun u : K ↦ t - u) := fun v ↦ ⟨t - v, sub_sub_cancel t v⟩
    rw [hsurj.iInf_comp (fun v : K ↦ toDual ((v : WithBot K) : WithTop (WithBot K))),
      ← ext_toDual_top_eq_iInf]
  have h3 : S.ihom (toDual (⊥ : WithTop (WithBot K))) (toDual (⊤ : WithTop (WithBot K))) =
      toDual ⊤ := by
    rw [ext_toDual_bot_eq_iSup, S.ihom_iSup_left]; simp_rw [h1]; exact iInf_const
  refine ⟨S.tensor_bot_right x, S.tensor_bot_left y, ext_tensor_coe_bot S hadd s, ?_,
    ext_tensor_bot_bot S hadd, S.ihom_bot_left y, S.ihom_top_right x, h1 s, h2, h3⟩
  rw [S.tensor_comm]; exact ext_tensor_coe_bot S hadd t

/-- When `K` is nontrivial, any SMC-CL on `(WithTop (WithBot K))ᵒᵈ` whose tensor product extends
finite addition on `K` coincides with `extGroupSMC K`. -/
theorem eq_extGroupSMC_of_tensor_coe [Nontrivial K]
    (S : SymMonClosedPoset (WithTop (WithBot K))ᵒᵈ)
    (hadd : ∀ s t : K, S.tensor (toDual ((s : WithBot K) : WithTop (WithBot K)))
      (toDual ((t : WithBot K) : WithTop (WithBot K))) =
      toDual (((s + t : K) : WithBot K) : WithTop (WithBot K))) :
    S = extGroupSMC K := by
  have htensor : S.tensor = (extGroupSMC K).tensor := by
    funext x y
    obtain ⟨a, rfl⟩ := toDual.surjective x
    obtain ⟨b, rfl⟩ := toDual.surjective y
    cases a using WithTop.recTopCoe with
    | top =>
      change S.tensor (⊥ : (WithTop (WithBot K))ᵒᵈ) (toDual b) =
        (extGroupSMC K).tensor (toDual ⊤) (toDual b)
      rw [S.tensor_bot_left]; rfl
    | coe a' => cases b using WithTop.recTopCoe with
      | top =>
        change S.tensor (toDual (a' : WithTop (WithBot K))) (⊥ : (WithTop (WithBot K))ᵒᵈ) =
          (extGroupSMC K).tensor (toDual (a' : WithTop (WithBot K))) (toDual ⊤)
        rw [S.tensor_bot_right]; rfl
      | coe b' => cases a' using WithBot.recBotCoe with
        | bot => cases b' using WithBot.recBotCoe with
          | bot => exact ext_tensor_bot_bot S hadd
          | coe t => rw [S.tensor_comm]; exact ext_tensor_coe_bot S hadd t
        | coe s => cases b' using WithBot.recBotCoe with
          | bot => exact ext_tensor_coe_bot S hadd s
          | coe t => exact hadd s t
  have hunit : S.unit = toDual (0 : WithTop (WithBot K)) := by
    have h0 : S.tensor S.unit (toDual (0 : WithTop (WithBot K))) =
        toDual (0 : WithTop (WithBot K)) := S.unit_tensor _
    rw [htensor] at h0
    have h0' : ofDual S.unit + (0 : WithTop (WithBot K)) = 0 :=
      congrArg (fun x : (WithTop (WithBot K))ᵒᵈ ↦ ofDual x) h0
    rw [add_zero] at h0'
    exact congrArg toDual h0'
  exact SymMonClosedPoset.ext_of_tensor_eq htensor hunit

end ExtGroupFacts

/-- Sharpness witness for `[Nontrivial K]`: when `K = PUnit`, there exists an SMC-CL on
`(WithTop (WithBot PUnit))ᵒᵈ` extending addition on `PUnit` that is distinct from
`extGroupSMC PUnit`. -/
theorem exists_ne_extGroupSMC_punit :
    ∃ S : SymMonClosedPoset (WithTop (WithBot PUnit))ᵒᵈ,
      (∀ s t : PUnit, S.tensor (toDual ((s : WithBot PUnit) : WithTop (WithBot PUnit)))
        (toDual ((t : WithBot PUnit) : WithTop (WithBot PUnit))) =
        toDual (((s + t : PUnit) : WithBot PUnit) : WithTop (WithBot PUnit))) ∧
        S ≠ extGroupSMC PUnit := by
  let S : SymMonClosedPoset (WithTop (WithBot PUnit))ᵒᵈ :=
    SymMonClosedPoset.ofAdjointRight
      { tensor := (· ⊓ ·), unit := ⊤, tensor_mono := fun hx hy ↦ inf_le_inf hx hy
        tensor_assoc := fun x y z ↦ (inf_assoc x y z).symm, unit_tensor := top_inf_eq
        tensor_unit := inf_top_eq, tensor_comm := inf_comm }
      (fun x y ↦ if x ≤ y then ⊤ else y)
      (fun x y z ↦ by
        change min x y ≤ z ↔ x ≤ if y ≤ z then ⊤ else z
        split_ifs with hyz
        · exact ⟨fun _ ↦ le_top, fun _ ↦ inf_le_of_right_le hyz⟩
        · have hzy : z < y := lt_of_not_ge hyz
          constructor
          · intro h; rcases le_total x y with hxy | hyx
            · simpa [inf_eq_left.mpr hxy] using h
            · rw [min_eq_right hyx] at h; exact absurd h hzy.not_ge
          · intro h; exact inf_le_of_left_le h)
  refine ⟨S, ?_, ?_⟩
  · intro s t
    have hs : s = PUnit.unit := Subsingleton.elim _ _
    have ht : t = PUnit.unit := Subsingleton.elim _ _
    subst hs; subst ht
    simp only [S, SymMonClosedPoset.ofAdjointRight_toSymMonPoset]
    change toDual ((PUnit.unit : WithBot PUnit) : WithTop (WithBot PUnit)) ⊓
      toDual ((PUnit.unit : WithBot PUnit) : WithTop (WithBot PUnit)) = _
    rw [min_self]
  · intro h
    have hu : (⊤ : (WithTop (WithBot PUnit))ᵒᵈ) = toDual (0 : WithTop (WithBot PUnit)) :=
      congrArg (fun M ↦ M.unit) h
    have hu' : (⊥ : WithTop (WithBot PUnit)) = (0 : WithTop (WithBot PUnit)) :=
      congrArg (fun x : (WithTop (WithBot PUnit))ᵒᵈ ↦ ofDual x) hu
    exact WithBot.coe_ne_bot (WithTop.coe_inj.mp hu').symm

/-- Specialization of `extGroupSMC` to the extended integers `ℤ ∪ {-∞, ∞}`
(`(WithTop (WithBot ℤ))ᵒᵈ`). -/
noncomputable def extIntSMC : SymMonClosedPoset (WithTop (WithBot ℤ))ᵒᵈ :=
  extGroupSMC ℤ

/-- Specialization of `extGroupSMC` to the extended reals `ℝ ∪ {-∞, ∞}`
(`(WithTop (WithBot ℝ))ᵒᵈ`). -/
noncomputable def extRealSMC : SymMonClosedPoset (WithTop (WithBot ℝ))ᵒᵈ :=
  extGroupSMC ℝ

/-- Sample nontrivial computation in `extIntSMC`: `(-2) ⊗ 5 = 3` and `[5, (-2)] = -7`. -/
theorem extIntSMC_sample :
    extIntSMC.tensor (toDual (((-2 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
        (toDual (((5 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) =
      toDual (((3 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ∧
    extIntSMC.ihom (toDual (((5 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
        (toDual (((-2 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) =
      toDual (((-7 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  simp only [extIntSMC, extGroupSMC_tensor, extGroupSMC_ihom, ofDual_toDual,
    ext_coe_add_coe, extSub_coe_coe]
  norm_num

/-- Sample nontrivial computation in `extRealSMC`: `(-1/2) ⊗ (3/2) = 1` and `[3/2, -1/2] = -2`. -/
theorem extRealSMC_sample :
    extRealSMC.tensor (toDual (((-1 / 2 : ℝ) : WithBot ℝ) : WithTop (WithBot ℝ)))
        (toDual (((3 / 2 : ℝ) : WithBot ℝ) : WithTop (WithBot ℝ))) =
      toDual (((1 : ℝ) : WithBot ℝ) : WithTop (WithBot ℝ)) ∧
    extRealSMC.ihom (toDual (((3 / 2 : ℝ) : WithBot ℝ) : WithTop (WithBot ℝ)))
        (toDual (((-1 / 2 : ℝ) : WithBot ℝ) : WithTop (WithBot ℝ))) =
      toDual (((-2 : ℝ) : WithBot ℝ) : WithTop (WithBot ℝ)) := by
  simp only [extRealSMC, extGroupSMC_tensor, extGroupSMC_ihom, ofDual_toDual,
    ext_coe_add_coe, extSub_coe_coe]
  norm_num

end ExtendedGroup

end CanonicalBases

end CategoryTheory.PosetEnriched
