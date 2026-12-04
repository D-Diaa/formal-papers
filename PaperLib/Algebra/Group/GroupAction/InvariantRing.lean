/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Data.ZMod.Defs
import TauCeti.Data.ZMod.Two

/-!
# Invariant Subsemirings, Invariant Two-Sided Ideals, and Quotient Semiring Actions

When a monoid `M` acts on a semiring or ring `R` via `MulSemiringAction M R`, this module develops
`M`-invariant subsemirings, `M`-invariant ring congruences, `M`-invariant two-sided ideals and
their `M`-invariant cores, descended quotient semiring actions and universal equivariant
factorizations, and modulo-`I` invariant subring enlargement. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.IsInvariantSubsemiring`, `PaperLib.IsInvariantSubsemiring.toMulSemiringAction`,
  `PaperLib.Submonoid.isInvariantSubsemiring`, `PaperLib.IsInvariantSubsemiring.subtypeHom`:
  `M`-invariant subsemirings, restricted actions, submonoid restriction, and `S →+*[M] R`.
* `PaperLib.RingCon.IsInvariant`, `PaperLib.RingCon.IsInvariant.quotientMulSemiringAction`,
  `PaperLib.RingCon.IsInvariant.mkHom`, `PaperLib.RingCon.IsInvariant.liftHom`,
  `PaperLib.RingCon.IsInvariant.quotientKerEquivOfSurjective`,
  `PaperLib.RingCon.IsInvariant.quotientActionHom`: `M`-invariant ring congruences, descended
  quotient actions, universal equivariant descent, and first isomorphism.
* `PaperLib.TwoSidedIdeal.IsInvariant`, `PaperLib.TwoSidedIdeal.InvariantIdeal`,
  `PaperLib.TwoSidedIdeal.invariantCore`, `PaperLib.TwoSidedIdeal.InvariantIdeal.ofCore`,
  `PaperLib.TwoSidedIdeal.InvariantIdeal.gciInvariantCore`: `M`-invariant two-sided ideals,
  complete lattice, `M`-invariant ideal core, and Galois coinsertion into `TwoSidedIdeal R`.
* `PaperLib.TwoSidedIdeal.IsInvariant.quotientMulSemiringAction`,
  `PaperLib.TwoSidedIdeal.IsInvariant.mkHom`, `PaperLib.TwoSidedIdeal.IsInvariant.liftHom`,
  `PaperLib.TwoSidedIdeal.IsInvariant.quotientActionHom`,
  `PaperLib.TwoSidedIdeal.IsInvariant.modIdealFixedSubring`,
  `PaperLib.Ideal.quotientMulSemiringAction`, `PaperLib.Ideal.quotientMkHom`,
  `PaperLib.Ideal.quotientLiftHom`, `PaperLib.Ideal.quotientActionHom`: quotient ring actions and
  equivariant factorizations for two-sided and commutative ideals.

## Main results

* `PaperLib.RingCon.isInvariant_sInf`, `PaperLib.RingCon.isInvariant_sSup`,
  `PaperLib.RingCon.isInvariant_ker`,
  `PaperLib.RingCon.IsInvariant.quotientMulSemiringAction_unique`,
  `PaperLib.RingCon.IsInvariant.liftHom_unique_iff`,
  `PaperLib.RingCon.IsInvariant.mem_mker_quotientActionHom_iff`: complete lattice closure,
  uniqueness of quotient actions, and trivial-action kernel characterizations.
* `PaperLib.TwoSidedIdeal.isInvariant_iff_ringCon`,
  `PaperLib.TwoSidedIdeal.isInvariant_invariantCore`,
  `PaperLib.TwoSidedIdeal.le_invariantCore_iff`,
  `PaperLib.TwoSidedIdeal.invariantCore_eq_self_iff`,
  `PaperLib.TwoSidedIdeal.IsInvariant.mem_mker_quotientActionHom_iff`,
  `PaperLib.TwoSidedIdeal.IsInvariant.smul_sub_mem_of_mem_modIdealClosure`,
  `PaperLib.TwoSidedIdeal.IsInvariant.isInvariantSubring_modIdealClosure`,
  `PaperLib.TwoSidedIdeal.IsInvariant.subquotient_smul_eq_self`: invariant core adjunction,
  ideal congruence equivalence, and modulo-`I` subring enlargement.

## References

* [S. Montgomery, *Fixed Rings of Finite Automorphism Groups of Associative Rings*][montgomery1980]
  (1980), Springer-Verlag, Berlin, doi:10.1007/bfb0091561.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Springer-Verlag, New York,
  doi:10.1007/978-1-4612-0525-8.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.

## Tags

group action, invariant subsemiring, invariant ideal, ring congruence, quotient action,
invariant core
-/

public section

namespace PaperLib

/-! ### 1. Invariant subsemirings -/

section Subsemiring

variable (M : Type*) {R : Type*} [Monoid M] [Semiring R] [MulSemiringAction M R]

/-- A typeclass for subsemirings invariant under a `MulSemiringAction` (`m • x ∈ S` for all
`m : M` and `x ∈ S`). -/
class IsInvariantSubsemiring (S : Subsemiring R) : Prop where
  /-- An `M`-invariant subsemiring is closed under scalar multiplication by every `m : M`. -/
  smul_mem : ∀ (m : M) {x : R}, x ∈ S → m • x ∈ S

/-- Unfolding `IsInvariantSubsemiring M S` to scalar-multiplication closure on `S`. -/
@[grind =] theorem isInvariantSubsemiring_iff {S : Subsemiring R} :
    IsInvariantSubsemiring M S ↔ ∀ (m : M) {x : R}, x ∈ S → m • x ∈ S :=
  ⟨fun h ↦ h.smul_mem, fun h ↦ ⟨h⟩⟩

namespace IsInvariantSubsemiring

/-- Every `M`-invariant subsemiring `S` of `R` inherits a restricted `MulSemiringAction M S`. -/
scoped instance toMulSemiringAction (S : Subsemiring R)
    [IsInvariantSubsemiring M S] : MulSemiringAction M S where
  smul m x := ⟨m • (x : R), IsInvariantSubsemiring.smul_mem m x.2⟩
  one_smul s := Subtype.ext <| one_smul M (s : R)
  mul_smul m₁ m₂ s := Subtype.ext <| mul_smul m₁ m₂ (s : R)
  smul_add m s₁ s₂ := Subtype.ext <| smul_add m (s₁ : R) (s₂ : R)
  smul_zero m := Subtype.ext <| smul_zero m
  smul_one m := Subtype.ext <| smul_one m
  smul_mul m s₁ s₂ := Subtype.ext <| smul_mul' m (s₁ : R) (s₂ : R)

/-- Coercing `m • x` from an `M`-invariant subsemiring `S` to `R` yields `m • (x : R)`. -/
@[simp] theorem coe_smul {S : Subsemiring R} [IsInvariantSubsemiring M S] (m : M) (x : S) :
    ((m • x : S) : R) = m • (x : R) := (rfl)

/-- The canonical `M`-equivariant semiring inclusion `S →+*[M] R` of an `M`-invariant
subsemiring `S`. -/
def subtypeHom (S : Subsemiring R) [IsInvariantSubsemiring M S] :
    S →+*[M] R := { S.subtype with map_smul' := fun _ _ ↦ rfl }

/-- Coercing `IsInvariantSubsemiring.subtypeHom M S` to a function yields `Subtype.val`. -/
@[simp] theorem coe_subtypeHom (S : Subsemiring R) [IsInvariantSubsemiring M S] :
    (IsInvariantSubsemiring.subtypeHom M S : S → R) = Subtype.val := (rfl)

/-- Coercing `IsInvariantSubsemiring.subtypeHom M S` to a `RingHom` yields `S.subtype`. -/
@[simp] theorem toRingHom_subtypeHom (S : Subsemiring R) [IsInvariantSubsemiring M S] :
    (IsInvariantSubsemiring.subtypeHom M S : S →+* R) = S.subtype := (rfl)

/-- The bottom subsemiring `⊥` is `M`-invariant. -/
instance instBot : IsInvariantSubsemiring M (⊥ : Subsemiring R) where
  smul_mem m _ hx := by
    obtain ⟨n, rfl⟩ := Subsemiring.mem_bot.mp hx
    change MulSemiringAction.toRingHom M R m n ∈ (⊥ : Subsemiring R)
    rw [map_natCast]; exact natCast_mem ⊥ n

/-- The top subsemiring `⊤` is `M`-invariant. -/
instance instTop : IsInvariantSubsemiring M (⊤ : Subsemiring R) where
  smul_mem _ _ _ := Subsemiring.mem_top _

/-- The intersection of two `M`-invariant subsemirings is `M`-invariant. -/
instance instInf (S₁ S₂ : Subsemiring R)
    [IsInvariantSubsemiring M S₁] [IsInvariantSubsemiring M S₂] :
    IsInvariantSubsemiring M (S₁ ⊓ S₂) where
  smul_mem m _ hx := ⟨IsInvariantSubsemiring.smul_mem m hx.1,
    IsInvariantSubsemiring.smul_mem m hx.2⟩

end IsInvariantSubsemiring

namespace FixedPoints

/-- The fixed-point subsemiring `FixedPoints.subsemiring R M` is `M`-invariant. -/
instance instIsInvariantSubsemiring :
    IsInvariantSubsemiring M (_root_.FixedPoints.subsemiring R M) where
  smul_mem m x hx m' := by change m' • (m • x) = m • x; rw [← mul_smul, hx (m' * m), hx m]

end FixedPoints

end Subsemiring

namespace Submonoid

variable {M R : Type*} [Monoid M] [Semiring R] [MulSemiringAction M R]
variable {S : Type*} [SetLike S M] [SubmonoidClass S M] (s : S)
variable (U : Subsemiring R) [IsInvariantSubsemiring M U]

/-- A subsemiring invariant under a monoid action remains invariant under the restricted action of
every submonoid-like subobject (such as a submonoid or subgroup). -/
instance isInvariantSubsemiring : IsInvariantSubsemiring s U where
  smul_mem m _ hx := IsInvariantSubsemiring.smul_mem (m : M) hx

end Submonoid

section SubringBridge

variable (M : Type*) {R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R]

namespace IsInvariantSubring

/-- Every `M`-invariant subring has an `M`-invariant underlying subsemiring. -/
instance instIsInvariantSubsemiring (S : Subring R) [IsInvariantSubring M S] :
    IsInvariantSubsemiring M S.toSubsemiring where
  smul_mem m _ hx := IsInvariantSubring.smul_mem m hx

end IsInvariantSubring

/-- A subring is `M`-invariant iff its underlying subsemiring is `M`-invariant. -/
theorem isInvariantSubsemiring_toSubsemiring_iff {S : Subring R} :
    IsInvariantSubsemiring M S.toSubsemiring ↔ IsInvariantSubring M S :=
  ⟨fun h ↦ ⟨fun m _ hx ↦ h.smul_mem m hx⟩, fun _ ↦ inferInstance⟩

end SubringBridge

/-! ### 2. Invariant ring congruences and descended semiring actions -/

namespace RingCon

section Invariant

open _root_.RingCon

variable (M : Type*) {R : Type*} [Monoid M] [Semiring R] [MulSemiringAction M R]

/-- A ring congruence `c : RingCon R` is `M`-invariant if `c x y → c (m • x) (m • y)` for all
`m : M` and `x, y : R`. -/
def IsInvariant (c : RingCon R) : Prop := ∀ (m : M) {x y : R}, c x y → c (m • x) (m • y)

variable {M}

/-- Unfolding `RingCon.IsInvariant M c` to compatibility of `c` with scalar multiplication by
`M`. -/
@[grind =] theorem isInvariant_iff {c : RingCon R} :
    IsInvariant M c ↔ ∀ (m : M) {x y : R}, c x y → c (m • x) (m • y) := Iff.rfl

/-- Applying an `M`-invariant ring congruence to scalar-multiplied elements. -/
theorem IsInvariant.smul {c : RingCon R} (hc : IsInvariant M c) (m : M) {x y : R}
    (hxy : c x y) : c (m • x) (m • y) := hc m hxy

/-- Equivalent characterization of `RingCon.IsInvariant` via pullback along `toRingHom`. -/
theorem isInvariant_iff_le_comap {c : RingCon R} :
    IsInvariant M c ↔ ∀ m : M, c ≤ c.comap (MulSemiringAction.toRingHom M R m) := Iff.rfl

variable (M) in
/-- The bottom (equality) ring congruence `⊥` is `M`-invariant. -/
theorem isInvariant_bot : IsInvariant M (⊥ : RingCon R) :=
  fun m _ _ hxy ↦ congrArg (m • ·) hxy

variable (M) in
/-- The top (universal) ring congruence `⊤` is `M`-invariant. -/
theorem isInvariant_top : IsInvariant M (⊤ : RingCon R) := fun _ _ _ _ ↦ trivial

/-- The infimum of two `M`-invariant ring congruences is `M`-invariant. -/
theorem IsInvariant.inf {c d : RingCon R} (hc : IsInvariant M c) (hd : IsInvariant M d) :
    IsInvariant M (c ⊓ d) := fun m _ _ hxy ↦ ⟨hc.smul m hxy.1, hd.smul m hxy.2⟩

/-- The infimum of any set of `M`-invariant ring congruences is `M`-invariant. -/
theorem isInvariant_sInf {S : Set (RingCon R)} (hS : ∀ c ∈ S, IsInvariant M c) :
    IsInvariant M (sInf S) := fun m _ _ hxy c hc ↦ (hS c hc).smul m (hxy c hc)

/-- Any indexed infimum of `M`-invariant ring congruences is `M`-invariant. -/
theorem isInvariant_iInf {ι : Sort*} {c : ι → RingCon R} (hc : ∀ i, IsInvariant M (c i)) :
    IsInvariant M (⨅ i, c i) := by
  rw [iInf]; exact isInvariant_sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hc i

/-- The supremum of any set of `M`-invariant ring congruences is `M`-invariant. -/
theorem isInvariant_sSup {S : Set (RingCon R)} (hS : ∀ c ∈ S, IsInvariant M c) :
    IsInvariant M (sSup S) := by
  rw [isInvariant_iff_le_comap]; intro m
  exact sSup_le fun c hc ↦ le_trans (isInvariant_iff_le_comap.mp (hS c hc) m)
    (comap_mono (le_sSup hc))

/-- Any indexed supremum of `M`-invariant ring congruences is `M`-invariant. -/
theorem isInvariant_iSup {ι : Sort*} {c : ι → RingCon R} (hc : ∀ i, IsInvariant M (c i)) :
    IsInvariant M (⨆ i, c i) := by
  rw [iSup]; exact isInvariant_sSup fun _ ⟨i, hi⟩ ↦ hi ▸ hc i

/-- The supremum of two `M`-invariant ring congruences is `M`-invariant. -/
theorem IsInvariant.sup {c d : RingCon R} (hc : IsInvariant M c) (hd : IsInvariant M d) :
    IsInvariant M (c ⊔ d) := by
  rw [sup_eq_iSup]; exact isInvariant_iSup fun b ↦ by cases b <;> assumption

/-- An `M`-invariant ring congruence remains invariant under any submonoid-like subobject. -/
theorem IsInvariant.submonoid {S : Type*} [SetLike S M] [SubmonoidClass S M] (s : S)
    {c : RingCon R} (hc : IsInvariant M c) : IsInvariant s c :=
  fun m _ _ hxy ↦ hc.smul (m : M) hxy

/-- The kernel congruence `RingCon.ker f` of any `M`-equivariant semiring homomorphism
`f : R →+*[M] T` is `M`-invariant. -/
theorem isInvariant_ker {T : Type*} [Semiring T] [MulSemiringAction M T] (f : R →+*[M] T) :
    IsInvariant M (_root_.RingCon.ker (f : R →+* T)) := by
  intro m x y hxy; have hfx : f x = f y := hxy
  change f (m • x) = f (m • y); rw [f.map_smul, f.map_smul, hfx]

end Invariant

/-! ### 3. Quotient semiring actions and universal equivariant descent -/

section QuotientAction

variable {M R T : Type*} [Monoid M] [Semiring R] [MulSemiringAction M R]
  [Semiring T] [MulSemiringAction M T] {c : RingCon R}

/-- The descended `MulSemiringAction` of `M` on the quotient semiring `c.Quotient` for an
`M`-invariant ring congruence `c`, satisfying `m • (x : c.Quotient) = ↑(m • x)`.
Defined as a reducible `abbrev` rather than a global instance because it depends on `hc`,
avoiding diamond conflicts with `RingCon.Quotient`'s scalar-tower action. -/
abbrev IsInvariant.quotientMulSemiringAction (hc : IsInvariant M c) :
    MulSemiringAction M c.Quotient where
  smul := c.smulAux fun m _ _ hxy ↦ hc.smul m hxy
  one_smul := Quotient.ind' fun x ↦ congrArg c.toQuotient (one_smul M x)
  mul_smul m₁ m₂ := Quotient.ind' fun x ↦ congrArg c.toQuotient (mul_smul m₁ m₂ x)
  smul_zero m := congrArg c.toQuotient (smul_zero m)
  smul_add m := Quotient.ind₂' fun x y ↦ congrArg c.toQuotient (smul_add m x y)
  smul_one m := congrArg c.toQuotient (smul_one m)
  smul_mul m := Quotient.ind₂' fun x y ↦ congrArg c.toQuotient (smul_mul' m x y)

/-- Scalar multiplication on `c.Quotient` commutes with the coercion from `R`. -/
@[simp] theorem IsInvariant.smul_mk (hc : IsInvariant M c) (m : M) (x : R) :
    let _ := hc.quotientMulSemiringAction; m • (x : c.Quotient) = ↑(m • x) := (rfl)

/-- Scalar multiplication on `c.Quotient` commutes with `c.mk'`. -/
theorem IsInvariant.smul_mk' (hc : IsInvariant M c) (m : M) (x : R) :
    let _ := hc.quotientMulSemiringAction; m • c.mk' x = c.mk' (m • x) := (rfl)

/-- Uniqueness of the descended `MulSemiringAction` on `c.Quotient`: any `MulSemiringAction` of
`M` on `c.Quotient` with `M`-equivariant projection equals `hc.quotientMulSemiringAction`. -/
theorem IsInvariant.quotientMulSemiringAction_unique (hc : IsInvariant M c)
    (act : MulSemiringAction M c.Quotient)
    (hmk : ∀ (m : M) (x : R), @SMul.smul M c.Quotient act.toSMul m (x : c.Quotient) = ↑(m • x)) :
    act = hc.quotientMulSemiringAction := by
  have hsmul : act.toSMul = hc.quotientMulSemiringAction.toSMul := by
    ext m q; obtain ⟨x, rfl⟩ := c.mk'_surjective q; exact hmk m x
  rcases act with @⟨@⟨@⟨@⟨_, _⟩, _⟩, _, _⟩, _, _⟩; cases hsmul; rfl

/-- The canonical quotient projection `R →+*[M] c.Quotient` as an `M`-equivariant semiring
homomorphism. -/
def IsInvariant.mkHom (hc : IsInvariant M c) :
    let _ := hc.quotientMulSemiringAction; R →+*[M] c.Quotient :=
  let _ := hc.quotientMulSemiringAction; { c.mk' with map_smul' := fun _ _ ↦ rfl }

/-- Applying `hc.mkHom` to `x : R` yields the quotient class `(x : c.Quotient)`. -/
@[simp] theorem IsInvariant.mkHom_apply (hc : IsInvariant M c) (x : R) :
    let _ := hc.quotientMulSemiringAction; hc.mkHom x = (x : c.Quotient) := (rfl)

/-- Coercing `hc.mkHom` to a `RingHom` yields `c.mk'`. -/
@[simp] theorem IsInvariant.toRingHom_mkHom (hc : IsInvariant M c) :
    let _ := hc.quotientMulSemiringAction; (hc.mkHom : R →+* c.Quotient) = c.mk' := (rfl)

/-- The canonical equivariant quotient projection `hc.mkHom` is surjective. -/
theorem IsInvariant.mkHom_surjective (hc : IsInvariant M c) :
    let _ := hc.quotientMulSemiringAction; Function.Surjective hc.mkHom := c.mk'_surjective

/-- Two `M`-equivariant semiring homomorphisms out of `c.Quotient` agree iff their precompositions
with `hc.mkHom` agree. -/
theorem IsInvariant.hom_ext (hc : IsInvariant M c)
    {g₁ g₂ : let _ := hc.quotientMulSemiringAction; c.Quotient →+*[M] T}
    (h : let _ := hc.quotientMulSemiringAction; g₁.comp hc.mkHom = g₂.comp hc.mkHom) :
    g₁ = g₂ := by
  let _ := hc.quotientMulSemiringAction
  ext q; obtain ⟨x, rfl⟩ := c.mk'_surjective q; exact DFunLike.congr_fun h x

/-- Universal equivariant descent: an `M`-equivariant semiring homomorphism `f : R →+*[M] T`
constant on `c`-classes descends to `c.Quotient →+*[M] T`. -/
def IsInvariant.liftHom (hc : IsInvariant M c) (f : R →+*[M] T)
    (hf : c ≤ _root_.RingCon.ker (f : R →+* T)) :
    let _ := hc.quotientMulSemiringAction; c.Quotient →+*[M] T :=
  let _ := hc.quotientMulSemiringAction
  { c.lift (f : R →+* T) hf with
    map_smul' := fun m q ↦ by obtain ⟨x, rfl⟩ := c.mk'_surjective q; exact f.map_smul m x }

/-- Evaluating `hc.liftHom f hf` on a quotient class `(x : c.Quotient)` yields `f x`. -/
@[simp] theorem IsInvariant.liftHom_mk (hc : IsInvariant M c) (f : R →+*[M] T)
    (hf : c ≤ _root_.RingCon.ker (f : R →+* T)) (x : R) :
    let _ := hc.quotientMulSemiringAction; hc.liftHom f hf (x : c.Quotient) = f x := (rfl)

/-- Precomposing `hc.liftHom f hf` with `hc.mkHom` recovers `f`. -/
@[simp] theorem IsInvariant.liftHom_comp_mkHom (hc : IsInvariant M c) (f : R →+*[M] T)
    (hf : c ≤ _root_.RingCon.ker (f : R →+* T)) :
    let _ := hc.quotientMulSemiringAction; (hc.liftHom f hf).comp hc.mkHom = f := by
  let _ := hc.quotientMulSemiringAction; ext x; exact hc.liftHom_mk f hf x

/-- Coercing `hc.liftHom f hf` to a `RingHom` yields `c.lift f hf`. -/
@[simp] theorem IsInvariant.toRingHom_liftHom (hc : IsInvariant M c) (f : R →+*[M] T)
    (hf : c ≤ _root_.RingCon.ker (f : R →+* T)) :
    let _ := hc.quotientMulSemiringAction
    (hc.liftHom f hf : c.Quotient →+* T) = c.lift (f : R →+* T) hf := (rfl)

/-- Uniqueness characterization for universal equivariant descent through `hc.mkHom`. -/
theorem IsInvariant.liftHom_unique_iff (hc : IsInvariant M c) (f : R →+*[M] T)
    (hf : c ≤ _root_.RingCon.ker (f : R →+* T))
    (g : let _ := hc.quotientMulSemiringAction; c.Quotient →+*[M] T) :
    let _ := hc.quotientMulSemiringAction
    g = hc.liftHom f hf ↔ g.comp hc.mkHom = f := by
  let _ := hc.quotientMulSemiringAction
  exact ⟨fun h ↦ h ▸ hc.liftHom_comp_mkHom f hf,
    fun h ↦ hc.hom_ext (h.trans (hc.liftHom_comp_mkHom f hf).symm)⟩

/-- Bijectivity criterion for `hc.liftHom`: `hc.liftHom f hf` is bijective iff `c = ker f` and
`f` is surjective. -/
theorem IsInvariant.liftHom_bijective_iff (hc : IsInvariant M c) (f : R →+*[M] T)
    (hf : c ≤ _root_.RingCon.ker (f : R →+* T)) :
    let _ := hc.quotientMulSemiringAction
    Function.Bijective (hc.liftHom f hf) ↔
      c = _root_.RingCon.ker (f : R →+* T) ∧ Function.Surjective f :=
  c.lift_bijective_iff (f := (f : R →+* T)) (h := hf)

/-- First equivariant isomorphism theorem for semiring congruences: when `f : R →+*[M] T` is
surjective with kernel congruence `c`, `hc.liftHom` upgrades to a `RingEquiv` `c.Quotient ≃+* T`
intertwining the `M`-actions. -/
noncomputable def IsInvariant.quotientKerEquivOfSurjective (hc : IsInvariant M c) (f : R →+*[M] T)
    (hker : c = _root_.RingCon.ker (f : R →+* T)) (hsurj : Function.Surjective f) :
    c.Quotient ≃+* T :=
  let _ := hc.quotientMulSemiringAction
  RingEquiv.ofBijective (hc.liftHom f hker.le)
    ((hc.liftHom_bijective_iff f hker.le).mpr ⟨hker, hsurj⟩)

/-- Forward evaluation of `hc.quotientKerEquivOfSurjective` on a quotient class
`(x : c.Quotient)`. -/
@[simp] theorem IsInvariant.quotientKerEquivOfSurjective_mk (hc : IsInvariant M c) (f : R →+*[M] T)
    (hker : c = _root_.RingCon.ker (f : R →+* T)) (hsurj : Function.Surjective f) (x : R) :
    hc.quotientKerEquivOfSurjective f hker hsurj (x : c.Quotient) = f x := (rfl)

/-- Inverse evaluation of `hc.quotientKerEquivOfSurjective` on `f x`. -/
@[simp] theorem IsInvariant.quotientKerEquivOfSurjective_symm_apply (hc : IsInvariant M c)
    (f : R →+*[M] T) (hker : c = _root_.RingCon.ker (f : R →+* T)) (hsurj : Function.Surjective f)
    (x : R) :
    (hc.quotientKerEquivOfSurjective f hker hsurj).symm (f x) = (x : c.Quotient) := by
  apply (hc.quotientKerEquivOfSurjective f hker hsurj).injective; simp

/-- The first isomorphism `RingEquiv` `c.Quotient ≃+* T` is `M`-equivariant. -/
theorem IsInvariant.quotientKerEquivOfSurjective_map_smul (hc : IsInvariant M c) (f : R →+*[M] T)
    (hker : c = _root_.RingCon.ker (f : R →+* T)) (hsurj : Function.Surjective f)
    (m : M) (q : c.Quotient) :
    let _ := hc.quotientMulSemiringAction
    hc.quotientKerEquivOfSurjective f hker hsurj (m • q) =
      m • hc.quotientKerEquivOfSurjective f hker hsurj q := by
  let _ := hc.quotientMulSemiringAction
  obtain ⟨x, rfl⟩ := c.mk'_surjective q; exact f.map_smul m x

/-- The inverse `T ≃+* c.Quotient` of the first isomorphism `RingEquiv` is `M`-equivariant. -/
theorem IsInvariant.quotientKerEquivOfSurjective_symm_map_smul (hc : IsInvariant M c)
    (f : R →+*[M] T) (hker : c = _root_.RingCon.ker (f : R →+* T)) (hsurj : Function.Surjective f)
    (m : M) (t : T) :
    let _ := hc.quotientMulSemiringAction
    (hc.quotientKerEquivOfSurjective f hker hsurj).symm (m • t) =
      m • (hc.quotientKerEquivOfSurjective f hker hsurj).symm t := by
  let _ := hc.quotientMulSemiringAction
  let e := hc.quotientKerEquivOfSurjective f hker hsurj
  apply e.injective
  rw [e.apply_symm_apply, hc.quotientKerEquivOfSurjective_map_smul, e.apply_symm_apply]

/-- The monoid homomorphism `M →* (c.Quotient →+* c.Quotient)` describing the descended semiring
action on `c.Quotient`. -/
def IsInvariant.quotientActionHom (hc : IsInvariant M c) : M →* (c.Quotient →+* c.Quotient) where
  toFun m := let _ := hc.quotientMulSemiringAction; MulSemiringAction.toRingHom M c.Quotient m
  map_one' := by let _ := hc.quotientMulSemiringAction; exact RingHom.ext fun q ↦ one_smul M q
  map_mul' m₁ m₂ := by
    let _ := hc.quotientMulSemiringAction; exact RingHom.ext fun q ↦ mul_smul m₁ m₂ q

/-- Evaluating `hc.quotientActionHom m` on a quotient class `(x : c.Quotient)` yields
`↑(m • x)`. -/
@[simp] theorem IsInvariant.quotientActionHom_apply_mk (hc : IsInvariant M c) (m : M) (x : R) :
    hc.quotientActionHom m (x : c.Quotient) = ↑(m • x) := (rfl)

/-- An element `m : M` lies in `MonoidHom.mker hc.quotientActionHom` iff `c (m • x) x` holds for
every `x : R`. -/
theorem IsInvariant.mem_mker_quotientActionHom_iff (hc : IsInvariant M c) {m : M} :
    m ∈ MonoidHom.mker hc.quotientActionHom ↔ ∀ x : R, c (m • x) x := by
  let _ := hc.quotientMulSemiringAction
  simp only [MonoidHom.mem_mker, RingHom.ext_iff, RingHom.coe_one, id_eq, c.mk'_surjective.forall]
  refine forall_congr' fun x ↦ ?_; rw [c.coe_mk', hc.quotientActionHom_apply_mk, c.eq]

end QuotientAction

end RingCon

/-! ### 4. Invariant two-sided ideals, complete lattice, and invariant ideal core -/

namespace TwoSidedIdeal

section Invariant

open _root_.TwoSidedIdeal

variable (M : Type*) {R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R]

/-- A two-sided ideal `I : TwoSidedIdeal R` is `M`-invariant if `m • x ∈ I` for all `m : M` and
`x ∈ I`. -/
def IsInvariant (I : TwoSidedIdeal R) : Prop := ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I

variable {M}

/-- Unfolding `TwoSidedIdeal.IsInvariant M I` to scalar-multiplication closure on `I`. -/
@[grind =] theorem isInvariant_iff {I : TwoSidedIdeal R} :
    IsInvariant M I ↔ ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I := Iff.rfl

/-- Applying `M`-invariance of `I` to `x ∈ I` yields `m • x ∈ I`. -/
theorem IsInvariant.smul_mem {I : TwoSidedIdeal R} (hI : IsInvariant M I) (m : M) {x : R}
    (hx : x ∈ I) : m • x ∈ I := hI m hx

/-- A two-sided ideal `I` is `M`-invariant iff `I ≤ I.comap (MulSemiringAction.toRingHom M R m)`
for every `m : M`. -/
theorem isInvariant_iff_le_comap {I : TwoSidedIdeal R} :
    IsInvariant M I ↔ ∀ m : M, I ≤ I.comap (MulSemiringAction.toRingHom M R m) := by
  simp only [isInvariant_iff, le_iff, Set.subset_def, SetLike.mem_coe, mem_comap,
    MulSemiringAction.toRingHom_apply]

/-- A two-sided ideal `I` is `M`-invariant iff its associated ring congruence `I.ringCon` is
`M`-invariant. -/
theorem isInvariant_iff_ringCon {I : TwoSidedIdeal R} :
    IsInvariant M I ↔ RingCon.IsInvariant M I.ringCon := by
  rw [isInvariant_iff, RingCon.isInvariant_iff]
  refine ⟨fun hI m x y hxy ↦ ?_, fun hc m x hx ↦ ?_⟩
  · rw [I.rel_iff] at hxy ⊢; rw [← smul_sub]; exact hI m hxy
  · rw [I.mem_iff] at hx ⊢; simpa only [smul_zero] using hc m hx

variable (M) in
/-- The zero two-sided ideal `⊥` is `M`-invariant. -/
theorem isInvariant_bot : IsInvariant M (⊥ : TwoSidedIdeal R) := by
  intro m x hx; rw [mem_bot] at hx ⊢; rw [hx, smul_zero]

variable (M) in
/-- The full two-sided ideal `⊤` is `M`-invariant. -/
theorem isInvariant_top : IsInvariant M (⊤ : TwoSidedIdeal R) := fun _ _ _ ↦ mem_top R

/-- The intersection of two `M`-invariant two-sided ideals is `M`-invariant. -/
theorem IsInvariant.inf {I J : TwoSidedIdeal R} (hI : IsInvariant M I) (hJ : IsInvariant M J) :
    IsInvariant M (I ⊓ J) := fun m _ hx ↦ ⟨hI.smul_mem m hx.1, hJ.smul_mem m hx.2⟩

/-- The sum `I ⊔ J` of two `M`-invariant two-sided ideals is `M`-invariant. -/
theorem IsInvariant.sup {I J : TwoSidedIdeal R} (hI : IsInvariant M I) (hJ : IsInvariant M J) :
    IsInvariant M (I ⊔ J) := by
  rw [isInvariant_iff_ringCon, sup_ringCon]
  exact (isInvariant_iff_ringCon.mp hI).sup (isInvariant_iff_ringCon.mp hJ)

/-- Arbitrary intersections of `M`-invariant two-sided ideals are `M`-invariant. -/
theorem isInvariant_sInf {S : Set (TwoSidedIdeal R)} (hS : ∀ I ∈ S, IsInvariant M I) :
    IsInvariant M (sInf S) := by
  intro m x hx; rw [mem_sInf] at hx ⊢; exact fun I hIS ↦ (hS I hIS).smul_mem m (hx I hIS)

/-- Indexed intersections of `M`-invariant two-sided ideals are `M`-invariant. -/
theorem isInvariant_iInf {ι : Sort*} {I : ι → TwoSidedIdeal R} (hI : ∀ i, IsInvariant M (I i)) :
    IsInvariant M (⨅ i, I i) := by
  rw [iInf]; exact isInvariant_sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hI i

/-- Arbitrary two-sided ideal suprema of `M`-invariant two-sided ideals are `M`-invariant. -/
theorem isInvariant_sSup {S : Set (TwoSidedIdeal R)} (hS : ∀ I ∈ S, IsInvariant M I) :
    IsInvariant M (sSup S) := by
  rw [isInvariant_iff_le_comap]; intro m
  exact sSup_le fun I hIS ↦ (isInvariant_iff_le_comap.mp (hS I hIS) m).trans
    (comap_le_comap (MulSemiringAction.toRingHom M R m) (le_sSup hIS))

/-- Indexed suprema of `M`-invariant two-sided ideals are `M`-invariant. -/
theorem isInvariant_iSup {ι : Sort*} {I : ι → TwoSidedIdeal R} (hI : ∀ i, IsInvariant M (I i)) :
    IsInvariant M (⨆ i, I i) := by
  rw [iSup]; exact isInvariant_sSup fun _ ⟨i, hi⟩ ↦ hi ▸ hI i

/-- An `M`-invariant two-sided ideal remains invariant under any submonoid-like subobject. -/
theorem IsInvariant.submonoid {S : Type*} [SetLike S M] [SubmonoidClass S M] (s : S)
    {I : TwoSidedIdeal R} (hI : IsInvariant M I) : IsInvariant s I :=
  fun m _ hx ↦ hI.smul_mem (m : M) hx

/-- Pullback of an `M`-invariant two-sided ideal along an `M`-equivariant ring homomorphism is
`M`-invariant. -/
theorem IsInvariant.comap {T : Type*} [Ring T] [MulSemiringAction M T]
    {J : TwoSidedIdeal T} (hJ : IsInvariant M J) (f : R →+*[M] T) :
    IsInvariant M (J.comap (f : R →+* T)) := by
  intro m x hx; rw [mem_comap] at hx ⊢
  change f (m • x) ∈ J; rw [f.map_smul]; exact hJ.smul_mem m hx

/-- The kernel two-sided ideal `TwoSidedIdeal.ker f` of any `M`-equivariant semiring homomorphism
`f : R →+*[M] T` is `M`-invariant. -/
theorem isInvariant_ker {T : Type*} [Semiring T] [MulSemiringAction M T] (f : R →+*[M] T) :
    IsInvariant M (_root_.TwoSidedIdeal.ker f) := by
  intro m x hx; rw [mem_ker] at hx ⊢; rw [f.map_smul, hx, smul_zero]

end Invariant

/-! ### 5. Bundled `M`-invariant two-sided ideals and `CompleteLattice` -/

section Bundled

open _root_.TwoSidedIdeal

variable (M R : Type*) [Monoid M] [Ring R] [MulSemiringAction M R]

/-- Bundled carrier of `M`-invariant two-sided ideals of a ring `R`. -/
@[ext]
structure InvariantIdeal where
  /-- The underlying two-sided ideal of `R`. -/
  toTwoSidedIdeal : TwoSidedIdeal R
  /-- Invariance of `toTwoSidedIdeal` under the `M`-action. -/
  isInvariant' : IsInvariant M toTwoSidedIdeal

namespace InvariantIdeal

variable {M R}

/-- Coercion from `TwoSidedIdeal.InvariantIdeal M R` to `TwoSidedIdeal R`. -/
instance instCoeOutTwoSidedIdeal : CoeOut (InvariantIdeal M R) (TwoSidedIdeal R) :=
  ⟨toTwoSidedIdeal⟩

/-- `SetLike` instance viewing an `M`-invariant two-sided ideal as a subset of `R`. -/
instance instSetLike : SetLike (InvariantIdeal M R) R where
  coe I := (I.toTwoSidedIdeal : Set R)
  coe_injective _ _ h := InvariantIdeal.ext (SetLike.coe_injective h)

/-- Partial order on `InvariantIdeal M R` induced by inclusion. -/
instance instPartialOrder : PartialOrder (InvariantIdeal M R) := .ofSetLike (InvariantIdeal M R)

/-- Every `I : InvariantIdeal M R` has an `M`-invariant underlying `TwoSidedIdeal R`. -/
theorem isInvariant (I : InvariantIdeal M R) : IsInvariant M I.toTwoSidedIdeal := I.isInvariant'

/-- Membership in `I.toTwoSidedIdeal` agrees with membership in `I : InvariantIdeal M R`. -/
@[simp, grind =] theorem mem_toTwoSidedIdeal {I : InvariantIdeal M R} {x : R} :
    x ∈ I.toTwoSidedIdeal ↔ x ∈ I := Iff.rfl

/-- Membership in `InvariantIdeal.mk I hI` agrees with membership in `I`. -/
@[simp, grind =] theorem mem_mk {I : TwoSidedIdeal R} {hI : IsInvariant M I} {x : R} :
    x ∈ (⟨I, hI⟩ : InvariantIdeal M R) ↔ x ∈ I := Iff.rfl

/-- Coercing `I.toTwoSidedIdeal` to `Set R` agrees with coercing `I` to `Set R`. -/
@[simp] theorem coe_toTwoSidedIdeal (I : InvariantIdeal M R) :
    (I.toTwoSidedIdeal : Set R) = (I : Set R) := (rfl)

/-- Ordering on `InvariantIdeal M R` agrees with ordering on underlying two-sided ideals. -/
@[simp, grind =] theorem toTwoSidedIdeal_le_toTwoSidedIdeal {I J : InvariantIdeal M R} :
    I.toTwoSidedIdeal ≤ J.toTwoSidedIdeal ↔ I ≤ J := Iff.rfl

/-- Ordering between bundled `InvariantIdeal.mk` terms reduces to ordering on underlying ideals. -/
@[simp, grind =] theorem mk_le_mk {I J : TwoSidedIdeal R}
    {hI : IsInvariant M I} {hJ : IsInvariant M J} :
    (⟨I, hI⟩ : InvariantIdeal M R) ≤ ⟨J, hJ⟩ ↔ I ≤ J := Iff.rfl

/-- `InvariantIdeal M R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (InvariantIdeal M R) where
  exists_pair_ne := ⟨⟨⊥, isInvariant_bot M⟩, ⟨⊤, isInvariant_top M⟩, fun h ↦
    one_ne_zero ((mem_bot R).mp (congrArg (1 ∈ ·.toTwoSidedIdeal) h |>.mpr (mem_top R)))⟩

/-- `M`-invariant two-sided ideals form a complete sublattice of `TwoSidedIdeal R`. -/
instance instCompleteLattice : CompleteLattice (InvariantIdeal M R) where
  __ := instPartialOrder
  sup I J := ⟨I.toTwoSidedIdeal ⊔ J.toTwoSidedIdeal, I.isInvariant'.sup J.isInvariant'⟩
  le_sup_left _ _ := toTwoSidedIdeal_le_toTwoSidedIdeal.mp le_sup_left
  le_sup_right _ _ := toTwoSidedIdeal_le_toTwoSidedIdeal.mp le_sup_right
  sup_le _ _ _ h₁ h₂ := toTwoSidedIdeal_le_toTwoSidedIdeal.mp (sup_le h₁ h₂)
  inf I J := ⟨I.toTwoSidedIdeal ⊓ J.toTwoSidedIdeal, I.isInvariant'.inf J.isInvariant'⟩
  inf_le_left _ _ := toTwoSidedIdeal_le_toTwoSidedIdeal.mp inf_le_left
  inf_le_right _ _ := toTwoSidedIdeal_le_toTwoSidedIdeal.mp inf_le_right
  le_inf _ _ _ h₁ h₂ := toTwoSidedIdeal_le_toTwoSidedIdeal.mp (le_inf h₁ h₂)
  sSup S := ⟨⨆ I ∈ S, I.toTwoSidedIdeal, isInvariant_iSup fun I ↦ isInvariant_iSup fun _ ↦
    I.isInvariant'⟩
  isLUB_sSup _ :=
    ⟨fun _ hI ↦ toTwoSidedIdeal_le_toTwoSidedIdeal.mp
        (le_biSup (fun J : InvariantIdeal M R ↦ J.toTwoSidedIdeal) hI),
      fun _ hJ ↦ toTwoSidedIdeal_le_toTwoSidedIdeal.mp (iSup₂_le fun _ hI ↦ hJ hI)⟩
  sInf S := ⟨⨅ I ∈ S, I.toTwoSidedIdeal, isInvariant_iInf fun I ↦ isInvariant_iInf fun _ ↦
    I.isInvariant'⟩
  isGLB_sInf _ :=
    ⟨fun _ hI ↦ toTwoSidedIdeal_le_toTwoSidedIdeal.mp
        (biInf_le (fun J : InvariantIdeal M R ↦ J.toTwoSidedIdeal) hI),
      fun _ hJ ↦ toTwoSidedIdeal_le_toTwoSidedIdeal.mp (le_iInf₂ fun _ hI ↦ hJ hI)⟩
  top := ⟨⊤, isInvariant_top M⟩
  le_top _ := toTwoSidedIdeal_le_toTwoSidedIdeal.mp le_top
  bot := ⟨⊥, isInvariant_bot M⟩
  bot_le _ := toTwoSidedIdeal_le_toTwoSidedIdeal.mp bot_le

/-- The underlying two-sided ideal of `⊥ : InvariantIdeal M R` is `⊥`. -/
@[simp] theorem toTwoSidedIdeal_bot : (⊥ : InvariantIdeal M R).toTwoSidedIdeal = ⊥ := (rfl)

/-- The underlying two-sided ideal of `⊤ : InvariantIdeal M R` is `⊤`. -/
@[simp] theorem toTwoSidedIdeal_top : (⊤ : InvariantIdeal M R).toTwoSidedIdeal = ⊤ := (rfl)

/-- `toTwoSidedIdeal` preserves binary suprema. -/
@[simp] theorem toTwoSidedIdeal_sup (I J : InvariantIdeal M R) :
    (I ⊔ J).toTwoSidedIdeal = I.toTwoSidedIdeal ⊔ J.toTwoSidedIdeal := (rfl)

/-- `toTwoSidedIdeal` preserves binary infima. -/
@[simp] theorem toTwoSidedIdeal_inf (I J : InvariantIdeal M R) :
    (I ⊓ J).toTwoSidedIdeal = I.toTwoSidedIdeal ⊓ J.toTwoSidedIdeal := (rfl)

/-- `toTwoSidedIdeal` preserves set suprema. -/
@[simp] theorem toTwoSidedIdeal_sSup (S : Set (InvariantIdeal M R)) :
    (sSup S).toTwoSidedIdeal = ⨆ I ∈ S, I.toTwoSidedIdeal := (rfl)

/-- `toTwoSidedIdeal` preserves set infima. -/
@[simp] theorem toTwoSidedIdeal_sInf (S : Set (InvariantIdeal M R)) :
    (sInf S).toTwoSidedIdeal = ⨅ I ∈ S, I.toTwoSidedIdeal := (rfl)

/-- `toTwoSidedIdeal` preserves indexed suprema. -/
@[simp] theorem toTwoSidedIdeal_iSup {ι : Sort*} (f : ι → InvariantIdeal M R) :
    (⨆ i, f i).toTwoSidedIdeal = ⨆ i, (f i).toTwoSidedIdeal := by
  change (sSup (Set.range f)).toTwoSidedIdeal = ⨆ i, (f i).toTwoSidedIdeal
  rw [toTwoSidedIdeal_sSup, iSup_range]

/-- `toTwoSidedIdeal` preserves indexed infima. -/
@[simp] theorem toTwoSidedIdeal_iInf {ι : Sort*} (f : ι → InvariantIdeal M R) :
    (⨅ i, f i).toTwoSidedIdeal = ⨅ i, (f i).toTwoSidedIdeal := by
  change (sInf (Set.range f)).toTwoSidedIdeal = ⨅ i, (f i).toTwoSidedIdeal
  rw [toTwoSidedIdeal_sInf, iInf_range]

end InvariantIdeal

end Bundled

/-! ### 6. Invariant ideal core and Galois coinsertion -/

section InvariantCore

open _root_.TwoSidedIdeal

variable (M : Type*) {R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R]

/-- The `M`-invariant ideal core `invariantCore M I = ⨅ m : M, I.comap (m • ·)` of a two-sided
ideal `I` (not assumed `M`-invariant): the largest `M`-invariant two-sided ideal contained in
`I`. -/
def invariantCore (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  ⨅ m : M, I.comap (MulSemiringAction.toRingHom M R m)

variable {M}

/-- An element `x : R` lies in `invariantCore M I` iff `m • x ∈ I` for every `m : M`. -/
@[grind =] theorem mem_invariantCore_iff {I : TwoSidedIdeal R} {x : R} :
    x ∈ invariantCore M I ↔ ∀ m : M, m • x ∈ I := by
  rw [invariantCore, mem_iInf]
  exact forall_congr' fun m ↦ mem_comap (MulSemiringAction.toRingHom M R m)

variable (M) in
/-- For every two-sided ideal `I`, `invariantCore M I` is `M`-invariant. -/
theorem isInvariant_invariantCore (I : TwoSidedIdeal R) :
    IsInvariant M (invariantCore M I) := by
  intro m x hx; rw [mem_invariantCore_iff] at hx ⊢
  intro n; rw [smul_smul]; exact hx (n * m)

variable (M) in
/-- The `M`-invariant ideal core of `I` is contained in `I`. -/
theorem invariantCore_le (I : TwoSidedIdeal R) : invariantCore M I ≤ I :=
  fun x hx ↦ by simpa only [one_smul] using mem_invariantCore_iff.mp hx 1

/-- Monotonicity of `TwoSidedIdeal.invariantCore M`. -/
@[gcongr] theorem invariantCore_mono {I J : TwoSidedIdeal R} (h : I ≤ J) :
    invariantCore M I ≤ invariantCore M J :=
  fun _ hx ↦ mem_invariantCore_iff.mpr fun m ↦ h (mem_invariantCore_iff.mp hx m)

/-- Galois adjunction property: for any `M`-invariant two-sided ideal `J` and any two-sided ideal
`I`, `J ≤ invariantCore M I ↔ J ≤ I`. -/
theorem le_invariantCore_iff {J I : TwoSidedIdeal R} (hJ : IsInvariant M J) :
    J ≤ invariantCore M I ↔ J ≤ I :=
  ⟨fun h ↦ h.trans (invariantCore_le M I),
    fun hJI _ hx ↦ mem_invariantCore_iff.mpr fun m ↦ hJI (hJ.smul_mem m hx)⟩

/-- A two-sided ideal equals its `M`-invariant core if and only if it is `M`-invariant. -/
@[simp] theorem invariantCore_eq_self_iff {I : TwoSidedIdeal R} :
    invariantCore M I = I ↔ IsInvariant M I :=
  ⟨fun h ↦ h ▸ isInvariant_invariantCore M I,
    fun hI ↦ le_antisymm (invariantCore_le M I) ((le_invariantCore_iff hI).mpr le_rfl)⟩

/-- Every `M`-invariant two-sided ideal equals its `M`-invariant core. -/
theorem IsInvariant.invariantCore_eq {I : TwoSidedIdeal R} (hI : IsInvariant M I) :
    invariantCore M I = I := invariantCore_eq_self_iff.mpr hI

variable (M) in
/-- Idempotence of the `M`-invariant ideal core operator. -/
@[simp] theorem invariantCore_idem (I : TwoSidedIdeal R) :
    invariantCore M (invariantCore M I) = invariantCore M I :=
  (isInvariant_invariantCore M I).invariantCore_eq

variable (M) in
/-- The `M`-invariant core of the zero ideal `⊥` is `⊥`. -/
@[simp] theorem invariantCore_bot : invariantCore M (⊥ : TwoSidedIdeal R) = ⊥ :=
  (isInvariant_bot M).invariantCore_eq

variable (M) in
/-- The `M`-invariant core of the full ideal `⊤` is `⊤`. -/
@[simp] theorem invariantCore_top : invariantCore M (⊤ : TwoSidedIdeal R) = ⊤ :=
  (isInvariant_top M).invariantCore_eq

variable (M) in
/-- Taking `invariantCore M` commutes with binary intersections. -/
@[simp] theorem invariantCore_inf (I J : TwoSidedIdeal R) :
    invariantCore M (I ⊓ J) = invariantCore M I ⊓ invariantCore M J := by
  ext x; simp [mem_invariantCore_iff, mem_inf, forall_and]

variable (M) in
/-- Bundled `M`-invariant ideal core `TwoSidedIdeal R → InvariantIdeal M R`. -/
def InvariantIdeal.ofCore (I : TwoSidedIdeal R) : InvariantIdeal M R :=
  ⟨invariantCore M I, isInvariant_invariantCore M I⟩

/-- The underlying two-sided ideal of `InvariantIdeal.ofCore M I` is `invariantCore M I`. -/
@[simp] theorem InvariantIdeal.toTwoSidedIdeal_ofCore (I : TwoSidedIdeal R) :
    (InvariantIdeal.ofCore M I).toTwoSidedIdeal = invariantCore M I := (rfl)

/-- Membership in `InvariantIdeal.ofCore M I` holds iff `m • x ∈ I` for all `m : M`. -/
@[grind =] theorem InvariantIdeal.mem_ofCore_iff {I : TwoSidedIdeal R} {x : R} :
    x ∈ InvariantIdeal.ofCore M I ↔ ∀ m : M, m • x ∈ I := mem_invariantCore_iff

variable (M R) in
/-- The forgetful inclusion `InvariantIdeal M R → TwoSidedIdeal R` and `InvariantIdeal.ofCore M`
form a `GaloisCoinsertion`. -/
def InvariantIdeal.gciInvariantCore :
    GaloisCoinsertion (InvariantIdeal.toTwoSidedIdeal (M := M) (R := R))
      (InvariantIdeal.ofCore M) where
  choice I h := ⟨I, invariantCore_eq_self_iff.mp (le_antisymm (invariantCore_le M I) h)⟩
  gc J _ := (le_invariantCore_iff J.isInvariant').symm
  u_l_le J := J.isInvariant'.invariantCore_eq.le
  choice_eq I h := InvariantIdeal.ext (le_antisymm (invariantCore_le M I) h).symm

/-- Taking `ofCore M` of the underlying ideal of an `InvariantIdeal M R` recovers the ideal. -/
@[simp] theorem InvariantIdeal.gciInvariantCore_u_l_eq (J : InvariantIdeal M R) :
    InvariantIdeal.ofCore M J.toTwoSidedIdeal = J :=
  (InvariantIdeal.gciInvariantCore M R).u_l_eq J

end InvariantCore

/-! ### 7. Quotients by `M`-invariant two-sided ideals and modulo-`I` subring enlargement -/

section QuotientAndEnlargement

open _root_.TwoSidedIdeal

variable {M R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R] {I : TwoSidedIdeal R}

/-- If `I : TwoSidedIdeal R` is `M`-invariant, its congruence `I.ringCon` is `M`-invariant. -/
theorem IsInvariant.ringCon (hI : IsInvariant M I) : RingCon.IsInvariant M I.ringCon :=
  isInvariant_iff_ringCon.mp hI

/-- Descended `MulSemiringAction` of `M` on `I.ringCon.Quotient` for an `M`-invariant two-sided
ideal `I`. -/
abbrev IsInvariant.quotientMulSemiringAction (hI : IsInvariant M I) :
    MulSemiringAction M I.ringCon.Quotient := hI.ringCon.quotientMulSemiringAction

/-- Scalar multiplication on `I.ringCon.Quotient` commutes with the coercion from `R`. -/
theorem IsInvariant.smul_mk (hI : IsInvariant M I) (m : M) (x : R) :
    let _ := hI.quotientMulSemiringAction; m • (x : I.ringCon.Quotient) = ↑(m • x) := (rfl)

/-- Canonical `M`-equivariant quotient projection `R →+*[M] I.ringCon.Quotient`. -/
def IsInvariant.mkHom (hI : IsInvariant M I) :
    let _ := hI.quotientMulSemiringAction; R →+*[M] I.ringCon.Quotient := hI.ringCon.mkHom

/-- Applying `hI.mkHom` to `x : R` yields the quotient class `(x : I.ringCon.Quotient)`. -/
@[simp] theorem IsInvariant.mkHom_apply (hI : IsInvariant M I) (x : R) :
    let _ := hI.quotientMulSemiringAction; hI.mkHom x = (x : I.ringCon.Quotient) := (rfl)

/-- Coercing `hI.mkHom` to a `RingHom` yields `I.ringCon.mk'`. -/
@[simp] theorem IsInvariant.toRingHom_mkHom (hI : IsInvariant M I) :
    let _ := hI.quotientMulSemiringAction; (hI.mkHom : R →+* I.ringCon.Quotient) = I.ringCon.mk' :=
  (rfl)

/-- Universal equivariant descent through `I.ringCon.Quotient` for an `M`-equivariant ring
homomorphism `f : R →+*[M] T` into a ring `T` vanishing on `I`. -/
def IsInvariant.liftHom {T : Type*} [Ring T] [MulSemiringAction M T]
    (hI : IsInvariant M I) (f : R →+*[M] T) (hf : ∀ x ∈ I, f x = 0) :
    let _ := hI.quotientMulSemiringAction; I.ringCon.Quotient →+*[M] T :=
  hI.ringCon.liftHom f fun x y hxy ↦ by
    change f x = f y
    have hsub : f (x - y) = 0 := hf (x - y) ((I.rel_iff x y).mp hxy)
    rwa [f.map_sub, sub_eq_zero] at hsub

/-- Evaluating `hI.liftHom f hf` on a quotient class `(x : I.ringCon.Quotient)` yields `f x`. -/
@[simp] theorem IsInvariant.liftHom_mk {T : Type*} [Ring T] [MulSemiringAction M T]
    (hI : IsInvariant M I) (f : R →+*[M] T) (hf : ∀ x ∈ I, f x = 0) (x : R) :
    let _ := hI.quotientMulSemiringAction; hI.liftHom f hf (x : I.ringCon.Quotient) = f x := (rfl)

/-- Precomposing `hI.liftHom f hf` with `hI.mkHom` recovers `f`. -/
@[simp] theorem IsInvariant.liftHom_comp_mkHom {T : Type*} [Ring T] [MulSemiringAction M T]
    (hI : IsInvariant M I) (f : R →+*[M] T) (hf : ∀ x ∈ I, f x = 0) :
    let _ := hI.quotientMulSemiringAction; (hI.liftHom f hf).comp hI.mkHom = f := by
  let _ := hI.quotientMulSemiringAction; ext x; exact hI.liftHom_mk f hf x

/-- Monoid homomorphism `M →* (I.ringCon.Quotient →+* I.ringCon.Quotient)` induced by an
`M`-invariant two-sided ideal `I`. -/
def IsInvariant.quotientActionHom (hI : IsInvariant M I) :
    M →* (I.ringCon.Quotient →+* I.ringCon.Quotient) := hI.ringCon.quotientActionHom

/-- Evaluating `hI.quotientActionHom m` on a quotient class `(x : I.ringCon.Quotient)` yields
`↑(m • x)`. -/
@[simp] theorem IsInvariant.quotientActionHom_apply_mk (hI : IsInvariant M I) (m : M) (x : R) :
    hI.quotientActionHom m (x : I.ringCon.Quotient) = ↑(m • x) := (rfl)

/-- Trivial-action kernel characterization: `m : M` lies in
`MonoidHom.mker hI.quotientActionHom` iff `m • x - x ∈ I` for all `x : R`. -/
theorem IsInvariant.mem_mker_quotientActionHom_iff (hI : IsInvariant M I) {m : M} :
    m ∈ MonoidHom.mker hI.quotientActionHom ↔ ∀ x : R, m • x - x ∈ I := by
  rw [quotientActionHom, hI.ringCon.mem_mker_quotientActionHom_iff]
  exact forall_congr' fun x ↦ I.rel_iff (m • x) x

/-- Set-level equality `{m : M | ∀ q : I.ringCon.Quotient, m • q = q} =
{m : M | ∀ x : R, m • x - x ∈ I}`. -/
theorem IsInvariant.trivialActionSet_eq (hI : IsInvariant M I) :
    let _ := hI.quotientMulSemiringAction
    {m : M | ∀ q : I.ringCon.Quotient, m • q = q} = {m : M | ∀ x : R, m • x - x ∈ I} := by
  let _ := hI.quotientMulSemiringAction; ext m
  simp only [Set.mem_ofPred_eq, I.ringCon.mk'_surjective.forall, I.ringCon.coe_mk', hI.smul_mk,
    _root_.RingCon.eq, I.rel_iff]

/-- Coercing `MonoidHom.mker hI.quotientActionHom` to `Set M` yields
`{m : M | ∀ x : R, m • x - x ∈ I}`. -/
@[simp] theorem IsInvariant.coe_mker_quotientActionHom (hI : IsInvariant M I) :
    (MonoidHom.mker hI.quotientActionHom : Set M) = {m : M | ∀ x : R, m • x - x ∈ I} := by
  ext m; exact hI.mem_mker_quotientActionHom_iff

/-- Preimage subring `{y : R | ∀ m : M, m • y - y ∈ I}` of the `M`-fixed subring of
`I.ringCon.Quotient`. -/
def IsInvariant.modIdealFixedSubring (hI : IsInvariant M I) : Subring R :=
  let _ := hI.quotientMulSemiringAction
  (_root_.FixedPoints.subring I.ringCon.Quotient M).comap I.ringCon.mk'

/-- Membership in `hI.modIdealFixedSubring` characterizes elements fixed modulo `I`. -/
@[grind =] theorem IsInvariant.mem_modIdealFixedSubring_iff (hI : IsInvariant M I) {y : R} :
    y ∈ hI.modIdealFixedSubring ↔ ∀ m : M, m • y - y ∈ I := by
  let _ := hI.quotientMulSemiringAction
  change (∀ m : M, m • (y : I.ringCon.Quotient) = (y : I.ringCon.Quotient)) ↔
    ∀ m : M, m • y - y ∈ I
  simp only [hI.smul_mk, _root_.RingCon.eq, I.rel_iff]

/-- Modulo-`I` fixedness propagates from `X` to the entire subring `Subring.closure (I ∪ X)`. -/
theorem IsInvariant.smul_sub_mem_of_mem_modIdealClosure (hI : IsInvariant M I) {X : Set R}
    (hX : ∀ m : M, ∀ x ∈ X, m • x - x ∈ I) {y : R}
    (hy : y ∈ Subring.closure ((I : Set R) ∪ X)) (m : M) :
    m • y - y ∈ I := by
  have hle : Subring.closure ((I : Set R) ∪ X) ≤ hI.modIdealFixedSubring := by
    rw [Subring.closure_le]; rintro z (hzI | hzX)
    · rw [SetLike.mem_coe, hI.mem_modIdealFixedSubring_iff]
      exact fun m' ↦ I.sub_mem (hI.smul_mem m' hzI) hzI
    · rw [SetLike.mem_coe, hI.mem_modIdealFixedSubring_iff]; exact fun m' ↦ hX m' z hzX
  exact (hI.mem_modIdealFixedSubring_iff.mp (hle hy)) m

/-- The subring `Subring.closure ((I : Set R) ∪ X)` is `M`-invariant whenever `I` is `M`-invariant
and `X` is fixed modulo `I`. -/
theorem IsInvariant.isInvariantSubring_modIdealClosure (hI : IsInvariant M I) {X : Set R}
    (hX : ∀ m : M, ∀ x ∈ X, m • x - x ∈ I) :
    IsInvariantSubring M (Subring.closure ((I : Set R) ∪ X)) where
  smul_mem m {y} hy := by
    have hsub : m • y - y ∈ Subring.closure ((I : Set R) ∪ X) :=
      Subring.subset_closure (Set.mem_union_left X
        (hI.smul_sub_mem_of_mem_modIdealClosure hX hy m))
    simpa only [sub_add_cancel] using (Subring.closure ((I : Set R) ∪ X)).add_mem hsub hy

/-- For any `M`-invariant subring `S : Subring R` and `M`-invariant two-sided ideal `I`, the
restricted two-sided ideal `I.comap S.subtype` of `S` is `M`-invariant. -/
theorem IsInvariant.comap_subring_subtype (hI : IsInvariant M I) (S : Subring R)
    [IsInvariantSubring M S] : IsInvariant M (I.comap S.subtype) :=
  hI.comap (_root_.IsInvariantSubring.subtypeHom M S)

/-- Modulo-`I` subring enlargement triviality: on `S = Subring.closure ((I : Set R) ∪ X)` with
`I_S = I.comap S.subtype`, `I_S` is `M`-invariant and the descended `M`-action on
`I_S.ringCon.Quotient` is trivial. -/
theorem IsInvariant.subquotient_smul_eq_self (hI : IsInvariant M I) {X : Set R}
    (hX : ∀ m : M, ∀ x ∈ X, m • x - x ∈ I) :
    let S : Subring R := Subring.closure ((I : Set R) ∪ X)
    let _ : IsInvariantSubring M S := hI.isInvariantSubring_modIdealClosure hX
    let hIS : IsInvariant M (I.comap S.subtype) := hI.comap_subring_subtype S
    let _ := hIS.quotientMulSemiringAction
    ∀ (m : M) (q : (I.comap S.subtype).ringCon.Quotient), m • q = q := by
  dsimp only
  let S : Subring R := Subring.closure ((I : Set R) ∪ X)
  let _ : IsInvariantSubring M S := hI.isInvariantSubring_modIdealClosure hX
  let hIS : IsInvariant M (I.comap S.subtype) := hI.comap_subring_subtype S
  let _ := hIS.quotientMulSemiringAction
  intro m q; obtain ⟨y, rfl⟩ := (I.comap S.subtype).ringCon.mk'_surjective q
  rw [(I.comap S.subtype).ringCon.coe_mk', hIS.smul_mk, _root_.RingCon.eq,
    (I.comap S.subtype).rel_iff, mem_comap]
  exact hI.smul_sub_mem_of_mem_modIdealClosure hX y.2 m

end QuotientAndEnlargement

end TwoSidedIdeal

/-! ### 8. Specialization to commutative rings and `Ideal R` (`R ⧸ I`) -/

namespace Ideal

section CommRing

open _root_.Ideal

variable {M R T : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R]
  [Semiring T] [MulSemiringAction M T]

/-- An ideal `I : Ideal R` of a commutative ring is `M`-invariant iff its associated two-sided
ideal `I.toTwoSided` is `M`-invariant. -/
theorem isInvariant_toTwoSided_iff {I : Ideal R} :
    TwoSidedIdeal.IsInvariant M I.toTwoSided ↔ ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I := by
  simp only [TwoSidedIdeal.isInvariant_iff, mem_toTwoSided]

/-- Descended `MulSemiringAction` of `M` on `R ⧸ I` for an `M`-invariant ideal `I` of a
commutative ring `R`, satisfying `m • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (m • x)`. -/
abbrev quotientMulSemiringAction (I : Ideal R) (hI : ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I) :
    MulSemiringAction M (R ⧸ I) where
  smul m := Ideal.Quotient.lift I
    ((Ideal.Quotient.mk I).comp (MulSemiringAction.toRingHom M R m)) fun _ hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI m hx)
  one_smul q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (Ideal.Quotient.mk I) (one_smul M x)
  mul_smul m₁ m₂ q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (Ideal.Quotient.mk I) (mul_smul m₁ m₂ x)
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- Scalar multiplication on `R ⧸ I` commutes with `Ideal.Quotient.mk I`. -/
@[simp] theorem quotientMulSemiringAction_smul_mk (I : Ideal R)
    (hI : ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I) (m : M) (x : R) :
    let _ := quotientMulSemiringAction I hI
    m • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (m • x) := (rfl)

/-- Canonical `M`-equivariant quotient ring homomorphism `R →+*[M] R ⧸ I` for an `M`-invariant
ideal `I` of a commutative ring `R`. -/
def quotientMkHom (I : Ideal R) (hI : ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I) :
    let _ := quotientMulSemiringAction I hI; R →+*[M] R ⧸ I :=
  let _ := quotientMulSemiringAction I hI
  { Ideal.Quotient.mk I with map_smul' := fun _ _ ↦ rfl }

/-- Applying `quotientMkHom I hI` to `x : R` yields `Ideal.Quotient.mk I x`. -/
@[simp] theorem quotientMkHom_apply (I : Ideal R) (hI : ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I)
    (x : R) :
    let _ := quotientMulSemiringAction I hI; quotientMkHom I hI x = Ideal.Quotient.mk I x := (rfl)

/-- Universal equivariant lift `(R ⧸ I) →+*[M] T` for an `M`-invariant ideal `I` of a commutative
ring `R`. -/
def quotientLiftHom (I : Ideal R) (hI : ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I)
    (f : R →+*[M] T) (hf : ∀ a ∈ I, f a = 0) :
    let _ := quotientMulSemiringAction I hI; R ⧸ I →+*[M] T :=
  let _ := quotientMulSemiringAction I hI
  { Ideal.Quotient.lift I (f : R →+* T) hf with
    map_smul' := fun m q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q; exact f.map_smul m x }

/-- Evaluating `quotientLiftHom I hI f hf` on `Ideal.Quotient.mk I x` yields `f x`. -/
@[simp] theorem quotientLiftHom_mk (I : Ideal R) (hI : ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I)
    (f : R →+*[M] T) (hf : ∀ a ∈ I, f a = 0) (x : R) :
    let _ := quotientMulSemiringAction I hI
    quotientLiftHom I hI f hf (Ideal.Quotient.mk I x) = f x := (rfl)

/-- Monoid homomorphism `M →* (R ⧸ I →+* R ⧸ I)` induced by an `M`-invariant ideal `I` of `R`. -/
def quotientActionHom (I : Ideal R) (hI : ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I) :
    M →* (R ⧸ I →+* R ⧸ I) where
  toFun m := let _ := quotientMulSemiringAction I hI; MulSemiringAction.toRingHom M (R ⧸ I) m
  map_one' := by let _ := quotientMulSemiringAction I hI; exact RingHom.ext fun q ↦ one_smul M q
  map_mul' m₁ m₂ := by
    let _ := quotientMulSemiringAction I hI; exact RingHom.ext fun q ↦ mul_smul m₁ m₂ q

/-- Trivial-action kernel submonoid characterization on `R ⧸ I`: `m` acts trivially on `R ⧸ I`
iff `m • x - x ∈ I` for every `x : R`. -/
theorem mem_mker_quotientActionHom_iff (I : Ideal R)
    (hI : ∀ (m : M) {x : R}, x ∈ I → m • x ∈ I) {m : M} :
    m ∈ MonoidHom.mker (quotientActionHom I hI) ↔ ∀ x : R, m • x - x ∈ I := by
  let _ := quotientMulSemiringAction I hI
  simp only [MonoidHom.mem_mker, RingHom.ext_iff, RingHom.coe_one, id_eq,
    Ideal.Quotient.mk_surjective.forall]
  refine forall_congr' fun x ↦ ?_
  change Ideal.Quotient.mk I (m • x) = Ideal.Quotient.mk I x ↔ m • x - x ∈ I
  rw [Ideal.Quotient.eq]

end CommRing

end Ideal

end PaperLib

end

/-! ### 9. Non-vacuity and sharpness witnesses on `ℚ × ℚ` -/

namespace PaperLib.TwoSidedIdeal

section SwapWitness

open _root_.TwoSidedIdeal

private local instance instSwapRatProdMulSemiringAction :
    MulSemiringAction (Multiplicative (ZMod 2)) (ℚ × ℚ) where
  smul g p := if g.toAdd = 0 then p else p.swap
  one_smul p := by
    change (if (1 : Multiplicative (ZMod 2)).toAdd = 0 then p else p.swap) = p; simp
  mul_smul g h p := by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if (g * h).toAdd = 0 then p else p.swap) =
      if g.toAdd = 0 then (if h.toAdd = 0 then p else p.swap)
      else (if h.toAdd = 0 then p else p.swap).swap
    rw [toAdd_mul]
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      simp [h11, h10]
  smul_zero g := by
    change (if g.toAdd = 0 then (0 : ℚ × ℚ) else (0 : ℚ × ℚ).swap) = 0; split_ifs <;> rfl
  smul_add g p q := by
    change (if g.toAdd = 0 then p + q else (p + q).swap) =
      (if g.toAdd = 0 then p else p.swap) + (if g.toAdd = 0 then q else q.swap)
    split_ifs <;> ext <;> rfl
  smul_one g := by
    change (if g.toAdd = 0 then (1 : ℚ × ℚ) else (1 : ℚ × ℚ).swap) = 1; split_ifs <;> rfl
  smul_mul g p q := by
    change (if g.toAdd = 0 then p * q else (p * q).swap) =
      (if g.toAdd = 0 then p else p.swap) * (if g.toAdd = 0 then q else q.swap)
    split_ifs <;> ext <;> rfl

private lemma swapRatProd_smul_def (g : Multiplicative (ZMod 2)) (p : ℚ × ℚ) :
    g • p = if g.toAdd = 0 then p else p.swap := (rfl)

private lemma swapRatProd_ofAdd_one_smul (p : ℚ × ℚ) :
    Multiplicative.ofAdd (1 : ZMod 2) • p = p.swap := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [swapRatProd_smul_def, h10]

private def sndZeroIdealRatProd : TwoSidedIdeal (ℚ × ℚ) :=
  _root_.TwoSidedIdeal.ker (RingHom.snd ℚ ℚ)

private lemma mem_sndZeroIdealRatProd_iff {p : ℚ × ℚ} :
    p ∈ sndZeroIdealRatProd ↔ p.2 = 0 := _root_.TwoSidedIdeal.mem_ker (RingHom.snd ℚ ℚ)

private lemma not_isInvariant_sndZeroIdealRatProd :
    ¬ IsInvariant (Multiplicative (ZMod 2)) sndZeroIdealRatProd := by
  intro hinv
  have h10 : ((1 : ℚ), (0 : ℚ)) ∈ sndZeroIdealRatProd :=
    mem_sndZeroIdealRatProd_iff.mpr rfl
  have hswap := hinv.smul_mem (Multiplicative.ofAdd (1 : ZMod 2)) h10
  rw [swapRatProd_ofAdd_one_smul, Prod.swap_prod_mk, mem_sndZeroIdealRatProd_iff] at hswap
  exact one_ne_zero hswap

private lemma invariantCore_sndZeroIdealRatProd_eq_bot :
    invariantCore (Multiplicative (ZMod 2)) sndZeroIdealRatProd = ⊥ := by
  ext ⟨a, b⟩; rw [mem_invariantCore_iff, mem_bot, Prod.mk_eq_zero]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ g ↦ ?_⟩
  · have h1 := h (Multiplicative.ofAdd (1 : ZMod 2))
    rw [swapRatProd_ofAdd_one_smul, Prod.swap_prod_mk, mem_sndZeroIdealRatProd_iff] at h1
    exact h1
  · have h0 := h (Multiplicative.ofAdd (0 : ZMod 2))
    exact mem_sndZeroIdealRatProd_iff.mp h0
  · subst ha hb; change g • (0 : ℚ × ℚ) ∈ sndZeroIdealRatProd
    rw [smul_zero]; exact sndZeroIdealRatProd.zero_mem

private lemma bot_lt_sndZeroIdealRatProd : (⊥ : TwoSidedIdeal (ℚ × ℚ)) < sndZeroIdealRatProd := by
  rw [lt_iff_le_and_ne]; refine ⟨bot_le, fun h ↦ ?_⟩
  have hmem : ((1 : ℚ), (0 : ℚ)) ∈ sndZeroIdealRatProd := mem_sndZeroIdealRatProd_iff.mpr rfl
  rw [← h, mem_bot, Prod.mk_eq_zero] at hmem; exact one_ne_zero hmem.1

-- Separating `[Nontrivial]` non-vacuity and sharpness witnesses on `ℚ × ℚ`:
-- `⊥` and `⊤` are invariant, while `sndZeroIdealRatProd` (`ℚ × {0}`) is not invariant and
-- satisfies `invariantCore (Multiplicative (ZMod 2)) sndZeroIdealRatProd = ⊥` strictly inside it.
example : Nontrivial (ℚ × ℚ) ∧
    IsInvariant (Multiplicative (ZMod 2)) (⊥ : TwoSidedIdeal (ℚ × ℚ)) ∧
    IsInvariant (Multiplicative (ZMod 2)) (⊤ : TwoSidedIdeal (ℚ × ℚ)) ∧
    (∃ I : TwoSidedIdeal (ℚ × ℚ), ¬ IsInvariant (Multiplicative (ZMod 2)) I ∧
      invariantCore (Multiplicative (ZMod 2)) I < I) :=
  ⟨inferInstance, isInvariant_bot _, isInvariant_top _,
    ⟨sndZeroIdealRatProd, not_isInvariant_sndZeroIdealRatProd,
      by rw [invariantCore_sndZeroIdealRatProd_eq_bot]; exact bot_lt_sndZeroIdealRatProd⟩⟩

-- Non-tautology witness for `RingCon.IsInvariant` on `ℚ × ℚ`.
example : ¬ RingCon.IsInvariant (Multiplicative (ZMod 2)) sndZeroIdealRatProd.ringCon := by
  rw [← isInvariant_iff_ringCon]
  exact not_isInvariant_sndZeroIdealRatProd

-- Non-tautology witness for `IsInvariantSubsemiring` on `ℚ × ℚ`.
example : ∃ S : Subsemiring (ℚ × ℚ), ¬ IsInvariantSubsemiring (Multiplicative (ZMod 2)) S := by
  let S : Subsemiring (ℚ × ℚ) := (⊤ : Subsemiring ℚ).prod (⊥ : Subsemiring ℚ)
  refine ⟨S, fun hinv ↦ ?_⟩
  have hmem : ((1 / 2 : ℚ), (0 : ℚ)) ∈ S := ⟨trivial, Subsemiring.zero_mem _⟩
  have hswap : ((0 : ℚ), (1 / 2 : ℚ)) ∈ S := by
    simpa [swapRatProd_ofAdd_one_smul] using hinv.smul_mem (Multiplicative.ofAdd (1 : ZMod 2)) hmem
  rcases Subsemiring.mem_bot.mp hswap.2 with ⟨n, hn⟩
  have h2 : (2 : ℚ) * (n : ℚ) = 1 := by linarith
  have hnat : (2 : ℕ) * n = 1 := by exact_mod_cast h2
  omega

end SwapWitness

end PaperLib.TwoSidedIdeal
