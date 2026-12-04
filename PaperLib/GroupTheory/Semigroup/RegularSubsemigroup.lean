module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.Algebra.Group.Subsemigroup.Operations

import Mathlib.Algebra.Group.Subsemigroup.Membership

/-!
# Regular Elements, Regular Subsemigroups, and Maximal Regular Subsemigroups

This module develops the theory of the set of von Neumann regular elements `Semigroup.regularSet`,
regular subsemigroups `Semigroup.IsRegularSubsemigroup`, the largest regular subsemigroup
`Semigroup.regularSubsemigroup` of a commutative semigroup, and maximal regular subsemigroups
(`Semigroup.IsMaximalRegularSubsemigroup` and relative
`Semigroup.IsMaximalRegularSubsemigroupContaining`). It establishes transfer across multiplicative
homomorphisms, `MulEquiv`, and `MulOpposite`, closure under unions and directed suprema, Zorn's
lemma existence of maximal regular subsemigroups in any non-regular semigroup, and `[Nontrivial]`
separation witnesses on $\mathbb{Z}$ and `Multiplicative ℤ`.

## Main declarations

- `Semigroup.regularSet`, `Semigroup.mem_regularSet_iff`, `Semigroup.regularSet_eq_univ_iff`,
  `Semigroup.one_mem_regularSet`, `Semigroup.isUnit_mem_regularSet`,
  `Semigroup.isIdempotentElem_mem_regularSet`, `MulEquiv.mem_regularSet_iff`,
  `MulEquiv.image_regularSet`, `Semigroup.isRegular_mulOpposite_iff`,
  `Semigroup.mem_regularSet_mulOpposite_iff`: regular elements set and its invariance properties.
- `Semigroup.IsRegularSubsemigroup`, `Semigroup.isRegularSubsemigroup_iff`,
  `Semigroup.IsRegularSubsemigroup.subset_regularSet`,
  `Semigroup.isRegularSubsemigroup_top_iff`, `Semigroup.isRegularSubsemigroup_bot`,
  `Semigroup.IsRegularSubsemigroup.of_le_union`, `Semigroup.IsRegularSubsemigroup.of_coe_eq_union`,
  `Semigroup.IsRegularSubsemigroup.iSup_of_directed`,
  `Semigroup.IsRegularSubsemigroup.sSup_of_directedOn`, `Semigroup.IsRegularSubsemigroup.map`,
  `MulEquiv.isRegularSubsemigroup_map_iff`, `Subgroup.isRegularSubsemigroup`,
  `Semigroup.isRegularSubsemigroup_isUnit_submonoid`, `Semigroup.isRegularSubsemigroup_op_iff`,
  `Semigroup.regularSubsemigroup`: regular subsemigroups, closure rules, and commutative case.
- `Semigroup.IsMaximalRegularSubsemigroup`, `Semigroup.IsMaximalRegularSubsemigroupContaining`,
  `Semigroup.isMaximalRegularSubsemigroup_iff_not_exists_lt`,
  `Semigroup.isMaximalRegularSubsemigroupContaining_iff_not_exists_lt`,
  `Semigroup.isMaximalRegularSubsemigroupContaining_iff_le_and_isMaximalRegularSubsemigroup`,
  `Semigroup.isMaximalRegularSubsemigroup_iff_of_not_isRegular`,
  `Semigroup.isMaximalRegularSubsemigroupContaining_iff_of_not_isRegular`,
  `Semigroup.exists_le_isMaximalRegularSubsemigroup_of_not_isRegular`,
  `MulEquiv.isMaximalRegularSubsemigroup_map_iff`,
  `MulEquiv.isMaximalRegularSubsemigroupContaining_map_iff`,
  `Semigroup.isMaximalRegularSubsemigroup_op_iff`: maximal regular subsemigroups.
- `Semigroup.regularSet_int_eq`, `Semigroup.isMaximalRegularSubsemigroup_intRegular`,
  `Semigroup.not_isMaximalRegularSubsemigroup_closure_one_int`,
  `Semigroup.not_isRegularSubsemigroup_nonneg_multiplicative_int`: `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Semigroup
section RegularSet

/-- The set $\mathrm{Reg}(S) = \{a \in S \mid \exists x, a x a = a\}$ of von Neumann regular
elements of a semigroup $S$. -/
def regularSet (S : Type*) [Semigroup S] : Set S := {a : S | IsVonNeumannRegularElem a}

/-- Definitional unfolding of `Semigroup.regularSet`. -/
lemma regularSet_def (S : Type*) [Semigroup S] :
    regularSet S = {a : S | IsVonNeumannRegularElem a} := rfl

@[simp, grind =] theorem mem_regularSet_iff {S : Type*} [Semigroup S] {a : S} :
    a ∈ regularSet S ↔ IsVonNeumannRegularElem a := Iff.rfl

/-- An element belongs to `regularSet S` iff it admits a semigroup inverse in $S$. -/
theorem mem_regularSet_iff_exists_isSemigroupInverse {S : Type*} [Semigroup S] {a : S} :
    a ∈ regularSet S ↔ ∃ x : S, IsSemigroupInverse a x :=
  isVonNeumannRegularElem_iff_exists_isSemigroupInverse

/-- A semigroup $S$ is regular iff `regularSet S` equals `Set.univ`. -/
theorem regularSet_eq_univ_iff {S : Type*} [Semigroup S] :
    regularSet S = Set.univ ↔ IsRegular S := by
  simp only [Set.eq_univ_iff_forall, mem_regularSet_iff, isRegular_iff]

/-- Every idempotent element of a semigroup $S$ belongs to `regularSet S`. -/
theorem isIdempotentElem_mem_regularSet {S : Type*} [Semigroup S] {a : S}
    (ha : IsIdempotentElem a) : a ∈ regularSet S := ha.isVonNeumannRegularElem

/-- In a semigroup with zero $M$, $0$ belongs to `regularSet M`. -/
theorem zero_mem_regularSet {M : Type*} [SemigroupWithZero M] : (0 : M) ∈ regularSet M :=
  isVonNeumannRegularElem_zero

/-- In a monoid $M$, the identity element $1$ belongs to `regularSet M`. -/
theorem one_mem_regularSet {M : Type*} [Monoid M] : (1 : M) ∈ regularSet M :=
  isVonNeumannRegularElem_one

/-- Every unit of a monoid $M$ belongs to `regularSet M`. -/
theorem isUnit_mem_regularSet {M : Type*} [Monoid M] {u : M} (hu : IsUnit u) :
    u ∈ regularSet M := hu.isVonNeumannRegularElem

/-- Any multiplicative homomorphism maps `regularSet S` into `regularSet T`. -/
theorem mem_regularSet_map {S T F : Type*} [Semigroup S] [Semigroup T] [FunLike F S T]
    [MulHomClass F S T] (f : F) {a : S} (ha : a ∈ regularSet S) : f a ∈ regularSet T :=
  ha.map f

/-- Passing to `MulOpposite` preserves and reflects membership in `regularSet`. -/
@[grind =] theorem mem_regularSet_mulOpposite_iff {S : Type*} [Semigroup S] {a : S} :
    MulOpposite.op a ∈ regularSet Sᵐᵒᵖ ↔ a ∈ regularSet S := isVonNeumannRegularElem_op_iff

/-- A semigroup $S$ is regular iff its opposite semigroup $S^{\mathrm{op}}$ is regular. -/
theorem isRegular_mulOpposite_iff {S : Type*} [Semigroup S] : IsRegular Sᵐᵒᵖ ↔ IsRegular S := by
  simp only [isRegular_iff, MulOpposite.op_surjective.forall, isVonNeumannRegularElem_op_iff]

/-- Membership in `regularSet (S × T)` holds coordinatewise. -/
theorem mem_regularSet_prod_iff {S T : Type*} [Semigroup S] [Semigroup T] {a : S × T} :
    a ∈ regularSet (S × T) ↔ a.1 ∈ regularSet S ∧ a.2 ∈ regularSet T :=
  isVonNeumannRegularElem_prod_iff

/-- A binary product $S \times T$ of nonempty semigroups is regular iff $S$ and $T$ are regular. -/
theorem isRegular_prod_iff {S T : Type*} [Semigroup S] [Semigroup T] [Nonempty S] [Nonempty T] :
    IsRegular (S × T) ↔ IsRegular S ∧ IsRegular T := by
  refine ⟨fun h ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩,
    fun ⟨hS, hT⟩ a ↦ isVonNeumannRegularElem_prod_iff.mpr ⟨hS a.1, hT a.2⟩⟩
  · obtain ⟨b⟩ := ‹Nonempty T›; exact (isVonNeumannRegularElem_prod_iff.mp (h (a, b))).1
  · obtain ⟨a⟩ := ‹Nonempty S›; exact (isVonNeumannRegularElem_prod_iff.mp (h (a, b))).2

end RegularSet
end Semigroup

namespace MulEquiv
section RegularSetEquiv
open Semigroup
variable {S T : Type*} [Semigroup S] [Semigroup T]

/-- Any multiplicative equivalence preserves and reflects membership in `Semigroup.regularSet`. -/
@[grind =] theorem mem_regularSet_iff (e : S ≃* T) {a : S} :
    e a ∈ regularSet T ↔ a ∈ regularSet S := e.isVonNeumannRegularElem_iff

/-- The image of `Semigroup.regularSet S` under `e : S ≃* T` is `Semigroup.regularSet T`. -/
theorem image_regularSet (e : S ≃* T) : e '' regularSet S = regularSet T := by
  ext y; refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact e.mem_regularSet_iff.mpr hx
  · exact e.mem_regularSet_iff.mp (by simpa only [apply_symm_apply] using hy)

/-- Any multiplicative equivalence preserves and reflects `Semigroup.IsRegular`. -/
theorem isRegular_iff (e : S ≃* T) : IsRegular S ↔ IsRegular T := by
  simp only [Semigroup.isRegular_iff, e.surjective.forall, e.isVonNeumannRegularElem_iff]

end RegularSetEquiv
end MulEquiv

namespace Semigroup
section RegularSubsemigroup
variable {S : Type*} [Semigroup S]

/-- A subsemigroup $T \le S$ is *regular* if $T$ is a regular semigroup under its inherited
multiplication. -/
def IsRegularSubsemigroup (T : Subsemigroup S) : Prop := IsRegular T

/-- Definitional unfolding of `Semigroup.IsRegularSubsemigroup`. -/
lemma isRegularSubsemigroup_def (T : Subsemigroup S) : IsRegularSubsemigroup T = IsRegular T := rfl

@[simp, grind =] theorem isRegularSubsemigroup_iff {T : Subsemigroup S} :
    IsRegularSubsemigroup T ↔ ∀ a ∈ T, ∃ x ∈ T, a * x * a = a :=
  ⟨fun hT a ha ↦ let ⟨⟨x, hx⟩, hax⟩ := hT ⟨a, ha⟩; ⟨x, hx, congrArg Subtype.val hax⟩,
    fun hT ⟨a, ha⟩ ↦ let ⟨x, hx, hax⟩ := hT a ha; ⟨⟨x, hx⟩, Subtype.ext hax⟩⟩

/-- A subsemigroup $T \le S$ is regular iff every $a \in T$ admits a semigroup inverse in $T$. -/
theorem isRegularSubsemigroup_iff_exists_isSemigroupInverse {T : Subsemigroup S} :
    IsRegularSubsemigroup T ↔ ∀ a ∈ T, ∃ x ∈ T, IsSemigroupInverse a x := by
  rw [isRegularSubsemigroup_iff]; refine ⟨fun hT a ha ↦ ?_, fun hT a ha ↦ ?_⟩
  · obtain ⟨y, hy, hay⟩ := hT a ha; have hiy : IsInnerInverse a y := hay
    exact ⟨y * a * y, T.mul_mem (T.mul_mem hy ha) hy, hiy.isSemigroupInverse_mul_self⟩
  · obtain ⟨x, hx, hax⟩ := hT a ha; exact ⟨x, hx, hax.isInnerInverse_left.eq⟩

/-- Every element of a regular subsemigroup $T \le S$ is von Neumann regular in $S$. -/
theorem IsRegularSubsemigroup.isVonNeumannRegularElem {T : Subsemigroup S}
    (hT : IsRegularSubsemigroup T) {a : S} (ha : a ∈ T) : IsVonNeumannRegularElem a :=
  let ⟨x, _, hax⟩ := isRegularSubsemigroup_iff.mp hT a ha; ⟨x, hax⟩

/-- Every element of a regular subsemigroup $T \le S$ belongs to `regularSet S`. -/
theorem IsRegularSubsemigroup.mem_regularSet {T : Subsemigroup S}
    (hT : IsRegularSubsemigroup T) {a : S} (ha : a ∈ T) : a ∈ regularSet S :=
  hT.isVonNeumannRegularElem ha

/-- The carrier of a regular subsemigroup $T \le S$ is contained in `regularSet S`. -/
theorem IsRegularSubsemigroup.subset_regularSet {T : Subsemigroup S}
    (hT : IsRegularSubsemigroup T) : (T : Set S) ⊆ regularSet S := fun _ ha ↦ hT.mem_regularSet ha

/-- The top subsemigroup $\top$ of $S$ is regular iff $S$ itself is regular. -/
theorem isRegularSubsemigroup_top_iff :
    IsRegularSubsemigroup (⊤ : Subsemigroup S) ↔ IsRegular S := by
  simp only [isRegularSubsemigroup_iff, Subsemigroup.mem_top, forall_const, true_and, isRegular_iff,
    isVonNeumannRegularElem_iff, isInnerInverse_iff]

/-- The empty subsemigroup $\bot$ of any semigroup $S$ is vacuously regular. -/
theorem isRegularSubsemigroup_bot : IsRegularSubsemigroup (⊥ : Subsemigroup S) :=
  isRegularSubsemigroup_iff.mpr fun _ ha ↦ (Subsemigroup.notMem_bot ha).elim

/-- If $T_1, T_2 \le T$ are regular subsemigroups whose carriers cover $T$, then $T$ is regular. -/
theorem IsRegularSubsemigroup.of_le_union {T T₁ T₂ : Subsemigroup S}
    (h₁ : IsRegularSubsemigroup T₁) (h₂ : IsRegularSubsemigroup T₂)
    (h₁T : T₁ ≤ T) (h₂T : T₂ ≤ T) (hsub : (T : Set S) ⊆ (T₁ : Set S) ∪ (T₂ : Set S)) :
    IsRegularSubsemigroup T := by
  rw [isRegularSubsemigroup_iff]; intro a ha; rcases hsub ha with ha₁ | ha₂
  · obtain ⟨x, hx, hax⟩ := isRegularSubsemigroup_iff.mp h₁ a ha₁; exact ⟨x, h₁T hx, hax⟩
  · obtain ⟨x, hx, hax⟩ := isRegularSubsemigroup_iff.mp h₂ a ha₂; exact ⟨x, h₂T hx, hax⟩

/-- A subsemigroup $T$ whose carrier is the union of two regular subsemigroups is regular. -/
theorem IsRegularSubsemigroup.of_coe_eq_union {T T₁ T₂ : Subsemigroup S}
    (h₁ : IsRegularSubsemigroup T₁) (h₂ : IsRegularSubsemigroup T₂)
    (hU : (T : Set S) = (T₁ : Set S) ∪ (T₂ : Set S)) : IsRegularSubsemigroup T :=
  IsRegularSubsemigroup.of_le_union h₁ h₂ (fun _ hx ↦ SetLike.mem_coe.mp (hU ▸ Or.inl hx))
    (fun _ hx ↦ SetLike.mem_coe.mp (hU ▸ Or.inr hx)) hU.subset

/-- The supremum of a directed family of regular subsemigroups is a regular subsemigroup. -/
theorem IsRegularSubsemigroup.iSup_of_directed {ι : Sort*} {f : ι → Subsemigroup S}
    (hdir : Directed (· ≤ ·) f) (hreg : ∀ i, IsRegularSubsemigroup (f i)) :
    IsRegularSubsemigroup (⨆ i, f i) := by
  rw [isRegularSubsemigroup_iff]; intro a ha
  obtain ⟨i, hai⟩ := (Subsemigroup.mem_iSup_of_directed hdir).mp ha
  obtain ⟨x, hxi, hax⟩ := isRegularSubsemigroup_iff.mp (hreg i) a hai
  exact ⟨x, le_iSup f i hxi, hax⟩

/-- The supremum of a directed set of regular subsemigroups is a regular subsemigroup. -/
theorem IsRegularSubsemigroup.sSup_of_directedOn {C : Set (Subsemigroup S)}
    (hdir : DirectedOn (· ≤ ·) C) (hreg : ∀ T ∈ C, IsRegularSubsemigroup T) :
    IsRegularSubsemigroup (sSup C) := by
  rw [isRegularSubsemigroup_iff]; intro a ha
  obtain ⟨T, hTC, haT⟩ := (Subsemigroup.mem_sSup_of_directed_on hdir).mp ha
  obtain ⟨x, hxT, hax⟩ := isRegularSubsemigroup_iff.mp (hreg T hTC) a haT
  exact ⟨x, le_sSup hTC hxT, hax⟩

/-- The product of two regular subsemigroups is a regular subsemigroup. -/
theorem IsRegularSubsemigroup.prod {U : Type*} [Semigroup U]
    {T₁ : Subsemigroup S} {T₂ : Subsemigroup U}
    (h₁ : IsRegularSubsemigroup T₁) (h₂ : IsRegularSubsemigroup T₂) :
    IsRegularSubsemigroup (T₁.prod T₂) := by
  rw [isRegularSubsemigroup_iff]; rintro ⟨a, b⟩ ⟨ha, hb⟩
  obtain ⟨x, hx, hax⟩ := isRegularSubsemigroup_iff.mp h₁ a ha
  obtain ⟨y, hy, hby⟩ := isRegularSubsemigroup_iff.mp h₂ b hb
  exact ⟨(x, y), ⟨hx, hy⟩, Prod.ext hax hby⟩

/-- The image of a regular subsemigroup under a multiplicative homomorphism is regular. -/
theorem IsRegularSubsemigroup.map {U : Type*} [Semigroup U] {T : Subsemigroup S}
    (hT : IsRegularSubsemigroup T) (f : S →ₙ* U) : IsRegularSubsemigroup (T.map f) := by
  rw [isRegularSubsemigroup_iff]; rintro _ ⟨a, ha, rfl⟩
  obtain ⟨x, hx, hax⟩ := isRegularSubsemigroup_iff.mp hT a ha
  exact ⟨f x, Subsemigroup.mem_map_of_mem f hx, by rw [← map_mul, ← map_mul, hax]⟩

/-- An injective multiplicative homomorphism preserves and reflects `IsRegularSubsemigroup`. -/
theorem isRegularSubsemigroup_map_iff_of_injective {U : Type*} [Semigroup U]
    {f : S →ₙ* U} (hf : Function.Injective f) {T : Subsemigroup S} :
    IsRegularSubsemigroup (T.map f) ↔ IsRegularSubsemigroup T := by
  refine ⟨fun hmap ↦ isRegularSubsemigroup_iff.mpr fun a ha ↦ ?_, fun hT ↦ hT.map f⟩
  obtain ⟨y, hy, hfy⟩ := isRegularSubsemigroup_iff.mp hmap (f a) (Subsemigroup.mem_map_of_mem f ha)
  obtain ⟨x, hx, rfl⟩ := Subsemigroup.mem_map.mp hy
  exact ⟨x, hx, hf (by simpa only [map_mul] using hfy)⟩

/-- In any monoid $M$, the subsemigroup of units `(IsUnit.submonoid M).toSubsemigroup` is
regular. -/
theorem isRegularSubsemigroup_isUnit_submonoid {M : Type*} [Monoid M] :
    IsRegularSubsemigroup (IsUnit.submonoid M).toSubsemigroup := by
  rw [isRegularSubsemigroup_iff]; intro a ha
  obtain ⟨u, rfl⟩ := (IsUnit.mem_submonoid_iff a).mp ha
  exact ⟨(↑u⁻¹ : M), (IsUnit.mem_submonoid_iff (↑u⁻¹ : M)).mpr u⁻¹.isUnit,
    by simp only [Units.mul_inv, one_mul]⟩

/-- Passing to `Subsemigroup.op` preserves and reflects `IsRegularSubsemigroup`. -/
@[grind =] theorem isRegularSubsemigroup_op_iff {T : Subsemigroup S} :
    IsRegularSubsemigroup T.op ↔ IsRegularSubsemigroup T := by
  simp only [isRegularSubsemigroup_iff]; refine ⟨fun hT a ha ↦ ?_, fun hT a ha ↦ ?_⟩
  · obtain ⟨y, hy, hay⟩ := hT (MulOpposite.op a) ha
    refine ⟨y.unop, hy, ?_⟩
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using
      congrArg MulOpposite.unop hay
  · obtain ⟨x, hx, hax⟩ := hT a.unop ha
    refine ⟨MulOpposite.op x, by simpa only [Subsemigroup.mem_op, MulOpposite.unop_op] using hx,
      MulOpposite.unop_injective ?_⟩
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using hax

/-- Passing to `Subsemigroup.unop` preserves and reflects `IsRegularSubsemigroup`. -/
@[grind =] theorem isRegularSubsemigroup_unop_iff {T : Subsemigroup Sᵐᵒᵖ} :
    IsRegularSubsemigroup T.unop ↔ IsRegularSubsemigroup T := by
  simpa only [Subsemigroup.op_unop] using (isRegularSubsemigroup_op_iff (T := T.unop)).symm

end RegularSubsemigroup

section CommSemigroupRegularSubsemigroup

/-- In a commutative semigroup $S$, `regularSet S` forms a subsemigroup of $S$. -/
def regularSubsemigroup (S : Type*) [CommSemigroup S] : Subsemigroup S where
  carrier := regularSet S
  mul_mem' {a b} ha hb := by
    obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, by calc a * b * (x * y) * (a * b) = (a * x * a) * (b * y * b) := by ac_rfl
      _ = a * b := by rw [hx.eq, hy.eq]⟩

/-- Definitional unfolding of `Semigroup.regularSubsemigroup`. -/
lemma regularSubsemigroup_def (S : Type*) [CommSemigroup S] :
    (regularSubsemigroup S : Set S) = regularSet S := rfl

@[simp, grind =] theorem mem_regularSubsemigroup_iff {S : Type*} [CommSemigroup S] {a : S} :
    a ∈ regularSubsemigroup S ↔ IsVonNeumannRegularElem a := Iff.rfl

/-- In any commutative semigroup $S$, `regularSubsemigroup S` is a regular subsemigroup. -/
theorem isRegularSubsemigroup_regularSubsemigroup (S : Type*) [CommSemigroup S] :
    IsRegularSubsemigroup (regularSubsemigroup S) := by
  rw [isRegularSubsemigroup_iff]; intro a ha
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp ha
  exact ⟨x, hx.isInnerInverse_right.isVonNeumannRegularElem, hx.isInnerInverse_left.eq⟩

/-- In a commutative semigroup $S$, `regularSubsemigroup S` contains every regular subsemigroup. -/
theorem le_regularSubsemigroup_of_isRegularSubsemigroup {S : Type*} [CommSemigroup S]
    {T : Subsemigroup S} (hT : IsRegularSubsemigroup T) : T ≤ regularSubsemigroup S :=
  fun _ ha ↦ hT.isVonNeumannRegularElem ha

/-- In a commutative semigroup $S$, `regularSubsemigroup S = ⊤` iff $S$ is regular. -/
theorem regularSubsemigroup_eq_top_iff {S : Type*} [CommSemigroup S] :
    regularSubsemigroup S = ⊤ ↔ IsRegular S := by
  rw [Subsemigroup.eq_top_iff']; simp only [mem_regularSubsemigroup_iff, isRegular_iff]

end CommSemigroupRegularSubsemigroup
end Semigroup

namespace MulEquiv
section RegularSubsemigroupEquiv
open Semigroup

/-- Any multiplicative equivalence preserves and reflects `Semigroup.IsRegularSubsemigroup` under
`Subsemigroup.map`. -/
theorem isRegularSubsemigroup_map_iff {S U : Type*} [Semigroup S] [Semigroup U]
    (e : S ≃* U) {T : Subsemigroup S} :
    IsRegularSubsemigroup (T.map e.toMulHom) ↔ IsRegularSubsemigroup T :=
  isRegularSubsemigroup_map_iff_of_injective e.injective

end RegularSubsemigroupEquiv
end MulEquiv

namespace Subgroup

/-- Every subgroup $H$ of a group $G$ is a regular subsemigroup of $G$. -/
theorem isRegularSubsemigroup {G : Type*} [Group G] (H : Subgroup G) :
    Semigroup.IsRegularSubsemigroup H.toSubmonoid.toSubsemigroup := by
  rw [Semigroup.isRegularSubsemigroup_iff]
  exact fun a ha ↦ ⟨a⁻¹, H.inv_mem ha, by simp only [mul_inv_cancel, one_mul]⟩

end Subgroup

namespace Semigroup
section MaximalRegularSubsemigroup
variable {S : Type*} [Semigroup S]

/-- A subsemigroup $M \le S$ is a *maximal regular subsemigroup* if $M$ is a proper regular
subsemigroup and no regular subsemigroup lies strictly between $M$ and $\top$. -/
def IsMaximalRegularSubsemigroup (M : Subsemigroup S) : Prop :=
  M ≠ ⊤ ∧ IsRegularSubsemigroup M ∧
    ∀ R : Subsemigroup S, IsRegularSubsemigroup R → M ≤ R → R = M ∨ R = ⊤

/-- Definitional unfolding of `Semigroup.IsMaximalRegularSubsemigroup`. -/
lemma isMaximalRegularSubsemigroup_def (M : Subsemigroup S) :
    IsMaximalRegularSubsemigroup M =
      (M ≠ ⊤ ∧ IsRegularSubsemigroup M ∧
        ∀ R : Subsemigroup S, IsRegularSubsemigroup R → M ≤ R → R = M ∨ R = ⊤) := rfl

@[simp, grind =] theorem isMaximalRegularSubsemigroup_iff {M : Subsemigroup S} :
    IsMaximalRegularSubsemigroup M ↔
      M ≠ ⊤ ∧ IsRegularSubsemigroup M ∧
        ∀ R : Subsemigroup S, IsRegularSubsemigroup R → M ≤ R → R = M ∨ R = ⊤ := Iff.rfl

/-- A subsemigroup $M \le S$ is a *maximal regular subsemigroup containing $H$* if $H \le M$,
$M$ is a proper regular subsemigroup, and no regular subsemigroup containing $H$ lies strictly
between $M$ and $\top$. -/
def IsMaximalRegularSubsemigroupContaining (H M : Subsemigroup S) : Prop :=
  H ≤ M ∧ M ≠ ⊤ ∧ IsRegularSubsemigroup M ∧
    ∀ R : Subsemigroup S, H ≤ R → IsRegularSubsemigroup R → M ≤ R → R = M ∨ R = ⊤

/-- Definitional unfolding of `Semigroup.IsMaximalRegularSubsemigroupContaining`. -/
lemma isMaximalRegularSubsemigroupContaining_def (H M : Subsemigroup S) :
    IsMaximalRegularSubsemigroupContaining H M =
      (H ≤ M ∧ M ≠ ⊤ ∧ IsRegularSubsemigroup M ∧
        ∀ R : Subsemigroup S, H ≤ R → IsRegularSubsemigroup R → M ≤ R → R = M ∨ R = ⊤) := rfl

@[simp, grind =] theorem isMaximalRegularSubsemigroupContaining_iff {H M : Subsemigroup S} :
    IsMaximalRegularSubsemigroupContaining H M ↔
      H ≤ M ∧ M ≠ ⊤ ∧ IsRegularSubsemigroup M ∧
        ∀ R : Subsemigroup S, H ≤ R → IsRegularSubsemigroup R → M ≤ R → R = M ∨ R = ⊤ := Iff.rfl

/-- A subsemigroup $M$ is maximal regular iff it is proper, regular, and admits no regular
subsemigroup $R$ with $M < R < \top$. -/
theorem isMaximalRegularSubsemigroup_iff_not_exists_lt {M : Subsemigroup S} :
    IsMaximalRegularSubsemigroup M ↔
      M ≠ ⊤ ∧ IsRegularSubsemigroup M ∧
        ¬ ∃ R : Subsemigroup S, IsRegularSubsemigroup R ∧ M < R ∧ R < ⊤ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro hmax ⟨R, hR, hMR, hRtop⟩
    rcases hmax R hR hMR.le with rfl | rfl; exacts [hMR.false, hRtop.false]
  · intro hnot R hR hMR; by_contra hne; push Not at hne
    exact hnot ⟨R, hR, lt_of_le_of_ne hMR (Ne.symm hne.1), lt_top_iff_ne_top.mpr hne.2⟩

/-- A subsemigroup $M$ is maximal regular containing $H$ iff $H \le M$, $M \ne \top$, $M$ is
regular, and no regular subsemigroup $R$ containing $H$ satisfies $M < R < \top$. -/
theorem isMaximalRegularSubsemigroupContaining_iff_not_exists_lt {H M : Subsemigroup S} :
    IsMaximalRegularSubsemigroupContaining H M ↔
      H ≤ M ∧ M ≠ ⊤ ∧ IsRegularSubsemigroup M ∧
        ¬ ∃ R : Subsemigroup S, H ≤ R ∧ IsRegularSubsemigroup R ∧ M < R ∧ R < ⊤ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro hmax ⟨R, hHR, hR, hMR, hRtop⟩
    rcases hmax R hHR hR hMR.le with rfl | rfl; exacts [hMR.false, hRtop.false]
  · intro hnot R hHR hR hMR; by_contra hne; push Not at hne
    exact hnot ⟨R, hHR, hR, lt_of_le_of_ne hMR (Ne.symm hne.1), lt_top_iff_ne_top.mpr hne.2⟩

/-- Being a maximal regular subsemigroup containing $H$ is equivalent to containing $H$ and being
a maximal regular subsemigroup of $S$. -/
theorem isMaximalRegularSubsemigroupContaining_iff_le_and_isMaximalRegularSubsemigroup
    {H M : Subsemigroup S} :
    IsMaximalRegularSubsemigroupContaining H M ↔ H ≤ M ∧ IsMaximalRegularSubsemigroup M :=
  ⟨fun ⟨hHM, htop, hreg, hmax⟩ ↦
      ⟨hHM, htop, hreg, fun R hR hMR ↦ hmax R (hHM.trans hMR) hR hMR⟩,
    fun ⟨hHM, htop, hreg, hmax⟩ ↦ ⟨hHM, htop, hreg, fun R _ hR hMR ↦ hmax R hR hMR⟩⟩

/-- Maximal regular subsemigroups containing $\bot$ coincide with maximal regular subsemigroups. -/
theorem isMaximalRegularSubsemigroupContaining_bot_iff {M : Subsemigroup S} :
    IsMaximalRegularSubsemigroupContaining ⊥ M ↔ IsMaximalRegularSubsemigroup M := by
  simp only [isMaximalRegularSubsemigroupContaining_iff_le_and_isMaximalRegularSubsemigroup,
    bot_le, true_and]

/-- In a non-regular semigroup $S$, $M$ is maximal regular iff $M$ is maximal in the poset of all
regular subsemigroups of $S$. -/
theorem isMaximalRegularSubsemigroup_iff_of_not_isRegular (hS : ¬ IsRegular S)
    {M : Subsemigroup S} :
    IsMaximalRegularSubsemigroup M ↔
      IsRegularSubsemigroup M ∧ ∀ R : Subsemigroup S, IsRegularSubsemigroup R → M ≤ R → R = M := by
  have hnot_top : ∀ {R : Subsemigroup S}, IsRegularSubsemigroup R → R ≠ ⊤ := fun {R} hR htop ↦
    hS (isRegularSubsemigroup_top_iff.mp (htop ▸ hR))
  exact ⟨fun ⟨_, hreg, hmax⟩ ↦ ⟨hreg, fun R hR hMR ↦ (hmax R hR hMR).resolve_right (hnot_top hR)⟩,
    fun ⟨hreg, hmax⟩ ↦ ⟨hnot_top hreg, hreg, fun R hR hMR ↦ Or.inl (hmax R hR hMR)⟩⟩

/-- In a non-regular semigroup $S$, $M$ is maximal regular containing $H$ iff $H \le M$, $M$ is
regular, and every regular subsemigroup $R$ with $H \le R$ and $M \le R$ equals $M$. -/
theorem isMaximalRegularSubsemigroupContaining_iff_of_not_isRegular (hS : ¬ IsRegular S)
    {H M : Subsemigroup S} :
    IsMaximalRegularSubsemigroupContaining H M ↔
      H ≤ M ∧ IsRegularSubsemigroup M ∧
        ∀ R : Subsemigroup S, H ≤ R → IsRegularSubsemigroup R → M ≤ R → R = M := by
  rw [isMaximalRegularSubsemigroupContaining_iff_le_and_isMaximalRegularSubsemigroup,
    isMaximalRegularSubsemigroup_iff_of_not_isRegular hS]
  exact ⟨fun ⟨hHM, hreg, hmax⟩ ↦ ⟨hHM, hreg, fun R _ hR hMR ↦ hmax R hR hMR⟩,
    fun ⟨hHM, hreg, hmax⟩ ↦ ⟨hHM, hreg, fun R hR hMR ↦ hmax R (hHM.trans hMR) hR hMR⟩⟩

/-- A maximal regular subsemigroup of $S$ is proper ($M \ne \top$). -/
theorem IsMaximalRegularSubsemigroup.ne_top {M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroup M) : M ≠ ⊤ := hM.1

/-- A maximal regular subsemigroup of $S$ is regular. -/
theorem IsMaximalRegularSubsemigroup.isRegularSubsemigroup {M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroup M) : IsRegularSubsemigroup M := hM.2.1

/-- The carrier of a maximal regular subsemigroup of $S$ is contained in `regularSet S`. -/
theorem IsMaximalRegularSubsemigroup.subset_regularSet {M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroup M) : (M : Set S) ⊆ regularSet S :=
  hM.isRegularSubsemigroup.subset_regularSet

/-- Any proper regular subsemigroup $R$ containing a maximal regular subsemigroup $M$ equals $M$. -/
theorem IsMaximalRegularSubsemigroup.eq_of_le_of_ne_top {M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroup M) {R : Subsemigroup S}
    (hR : IsRegularSubsemigroup R) (hle : M ≤ R) (hRtop : R ≠ ⊤) : R = M :=
  (hM.2.2 R hR hle).resolve_right hRtop

/-- In a non-regular semigroup $S$, any regular subsemigroup $R$ containing a maximal regular
subsemigroup $M$ equals $M$. -/
theorem IsMaximalRegularSubsemigroup.eq_of_le_of_not_isRegular {M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroup M) (hS : ¬ IsRegular S) {R : Subsemigroup S}
    (hR : IsRegularSubsemigroup R) (hle : M ≤ R) : R = M :=
  ((isMaximalRegularSubsemigroup_iff_of_not_isRegular hS).mp hM).2 R hR hle

/-- If $M$ is a maximal regular subsemigroup containing $H$, then $H \le M$. -/
theorem IsMaximalRegularSubsemigroupContaining.le {H M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroupContaining H M) : H ≤ M := hM.1

/-- If $M$ is a maximal regular subsemigroup containing $H$, then $M \ne \top$. -/
theorem IsMaximalRegularSubsemigroupContaining.ne_top {H M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroupContaining H M) : M ≠ ⊤ := hM.2.1

/-- If $M$ is a maximal regular subsemigroup containing $H$, then $M$ is regular. -/
theorem IsMaximalRegularSubsemigroupContaining.isRegularSubsemigroup {H M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroupContaining H M) : IsRegularSubsemigroup M := hM.2.2.1

/-- Any maximal regular subsemigroup containing $H$ is a maximal regular subsemigroup of $S$. -/
theorem IsMaximalRegularSubsemigroupContaining.isMaximalRegularSubsemigroup {H M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroupContaining H M) : IsMaximalRegularSubsemigroup M :=
  (isMaximalRegularSubsemigroupContaining_iff_le_and_isMaximalRegularSubsemigroup.mp hM).2

/-- Any proper regular subsemigroup $R$ containing a maximal regular subsemigroup $M$ containing
$H$ equals $M$. -/
theorem IsMaximalRegularSubsemigroupContaining.eq_of_le_of_ne_top {H M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroupContaining H M) {R : Subsemigroup S}
    (hR : IsRegularSubsemigroup R) (hle : M ≤ R) (hRtop : R ≠ ⊤) : R = M :=
  hM.isMaximalRegularSubsemigroup.eq_of_le_of_ne_top hR hle hRtop

/-- In a non-regular semigroup $S$, any regular subsemigroup $R$ containing a maximal regular
subsemigroup $M$ containing $H$ equals $M$. -/
theorem IsMaximalRegularSubsemigroupContaining.eq_of_le_of_not_isRegular {H M : Subsemigroup S}
    (hM : IsMaximalRegularSubsemigroupContaining H M) (hS : ¬ IsRegular S) {R : Subsemigroup S}
    (hR : IsRegularSubsemigroup R) (hle : M ≤ R) : R = M :=
  hM.isMaximalRegularSubsemigroup.eq_of_le_of_not_isRegular hS hR hle

/-- **Zorn existence of maximal regular subsemigroups**: in any non-regular semigroup $S$, every
regular subsemigroup $T \le S$ is contained in a maximal regular subsemigroup $M \le S$. -/
theorem exists_le_isMaximalRegularSubsemigroup_of_not_isRegular (hS : ¬ IsRegular S)
    {T : Subsemigroup S} (hT : IsRegularSubsemigroup T) :
    ∃ M : Subsemigroup S, T ≤ M ∧ IsMaximalRegularSubsemigroup M := by
  let 𝒜 : Set (Subsemigroup S) := {R | IsRegularSubsemigroup R}
  have hchain : ∀ C ⊆ 𝒜, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ 𝒜, ∀ R ∈ C, R ≤ ub :=
    fun C hC hch _ _ ↦ ⟨sSup C,
      IsRegularSubsemigroup.sSup_of_directedOn hch.directedOn fun R hR ↦ hC hR,
      fun _ hR ↦ le_sSup hR⟩
  obtain ⟨M, hTM, hmax⟩ := zorn_le_nonempty₀ 𝒜 hchain T hT
  exact ⟨M, hTM, (isMaximalRegularSubsemigroup_iff_of_not_isRegular hS).mpr
    ⟨hmax.prop, fun _ hR hMR ↦ le_antisymm (hmax.le_of_ge hR hMR) hMR⟩⟩

/-- Passing to `Subsemigroup.op` preserves and reflects `IsMaximalRegularSubsemigroup`. -/
theorem isMaximalRegularSubsemigroup_op_iff {M : Subsemigroup S} :
    IsMaximalRegularSubsemigroup M.op ↔ IsMaximalRegularSubsemigroup M := by
  simp only [isMaximalRegularSubsemigroup_iff, ne_eq, Subsemigroup.op_eq_top,
    isRegularSubsemigroup_op_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h R hR hMR ↦ ?_, fun h R hR hMR ↦ ?_⟩
  · have hres := h R.op (isRegularSubsemigroup_op_iff.mpr hR) (Subsemigroup.op_le_op_iff.mpr hMR)
    simpa only [Subsemigroup.op_inj, Subsemigroup.op_eq_top] using hres
  · rcases h R.unop (isRegularSubsemigroup_unop_iff.mpr hR) (Subsemigroup.op_le_iff.mp hMR) with
      hEq | hTop
    · exact Or.inl (by rw [← Subsemigroup.op_unop R, hEq])
    · exact Or.inr (Subsemigroup.unop_eq_top.mp hTop)

/-- Passing to `Subsemigroup.op` preserves and reflects
`IsMaximalRegularSubsemigroupContaining`. -/
theorem isMaximalRegularSubsemigroupContaining_op_iff {H M : Subsemigroup S} :
    IsMaximalRegularSubsemigroupContaining H.op M.op ↔
      IsMaximalRegularSubsemigroupContaining H M := by
  simp only [isMaximalRegularSubsemigroupContaining_iff_le_and_isMaximalRegularSubsemigroup,
    Subsemigroup.op_le_op_iff, isMaximalRegularSubsemigroup_op_iff]

end MaximalRegularSubsemigroup

section CommSemigroupMaximalRegular

/-- In a non-regular commutative semigroup $S$, `regularSubsemigroup S` is a maximal regular
subsemigroup of $S$. -/
theorem isMaximalRegularSubsemigroup_regularSubsemigroup_of_not_isRegular {S : Type*}
    [CommSemigroup S] (hS : ¬ IsRegular S) :
    IsMaximalRegularSubsemigroup (regularSubsemigroup S) :=
  (isMaximalRegularSubsemigroup_iff_of_not_isRegular hS).mpr
    ⟨isRegularSubsemigroup_regularSubsemigroup S, fun _ hR hle ↦
      le_antisymm (le_regularSubsemigroup_of_isRegularSubsemigroup hR) hle⟩

/-- In a non-regular commutative semigroup $S$, `regularSubsemigroup S` is the unique maximal
regular subsemigroup of $S$. -/
theorem isMaximalRegularSubsemigroup_iff_eq_regularSubsemigroup {S : Type*} [CommSemigroup S]
    (hS : ¬ IsRegular S) {M : Subsemigroup S} :
    IsMaximalRegularSubsemigroup M ↔ M = regularSubsemigroup S := by
  refine ⟨fun hM ↦ ?_,
    fun hEq ↦ hEq ▸ isMaximalRegularSubsemigroup_regularSubsemigroup_of_not_isRegular hS⟩
  have hle : M ≤ regularSubsemigroup S :=
    le_regularSubsemigroup_of_isRegularSubsemigroup hM.isRegularSubsemigroup
  exact (hM.eq_of_le_of_not_isRegular hS (isRegularSubsemigroup_regularSubsemigroup S) hle).symm

end CommSemigroupMaximalRegular
end Semigroup

namespace MulEquiv
section MaximalRegularSubsemigroupEquiv
open Semigroup

private lemma subsemigroup_map_le_map_iff {S U : Type*} [Semigroup S] [Semigroup U]
    (e : S ≃* U) {A B : Subsemigroup S} : A.map e.toMulHom ≤ B.map e.toMulHom ↔ A ≤ B :=
  ⟨fun h _ hx ↦ (Subsemigroup.mem_map_iff_mem (f := e.toMulHom) e.injective).mp
      (h (Subsemigroup.mem_map_of_mem _ hx)),
    fun h ↦ Subsemigroup.map_le_iff_le_comap.mpr fun _ hx ↦
      Subsemigroup.mem_comap.mpr (Subsemigroup.mem_map_of_mem _ (h hx))⟩

private lemma subsemigroup_map_eq_top_iff {S U : Type*} [Semigroup S] [Semigroup U]
    (e : S ≃* U) {A : Subsemigroup S} : A.map e.toMulHom = ⊤ ↔ A = ⊤ := by
  simp only [Subsemigroup.eq_top_iff', e.surjective.forall, ← MulEquiv.coe_toMulHom,
    Subsemigroup.mem_map_iff_mem (f := e.toMulHom) e.injective]

private lemma subsemigroup_map_inj {S U : Type*} [Semigroup S] [Semigroup U]
    (e : S ≃* U) {A B : Subsemigroup S} : A.map e.toMulHom = B.map e.toMulHom ↔ A = B := by
  simp only [le_antisymm_iff, subsemigroup_map_le_map_iff]

private lemma subsemigroup_map_comap_eq {S U : Type*} [Semigroup S] [Semigroup U]
    (e : S ≃* U) (R : Subsemigroup U) : (R.comap e.toMulHom).map e.toMulHom = R := by
  apply Subsemigroup.map_comap_eq_self
  rw [MulHom.srange_eq_top_of_surjective _ e.surjective]; exact le_top

/-- Any multiplicative equivalence preserves and reflects `Semigroup.IsMaximalRegularSubsemigroup`
under `Subsemigroup.map`. -/
theorem isMaximalRegularSubsemigroup_map_iff {S U : Type*} [Semigroup S] [Semigroup U]
    (e : S ≃* U) {M : Subsemigroup S} :
    IsMaximalRegularSubsemigroup (M.map e.toMulHom) ↔ IsMaximalRegularSubsemigroup M := by
  simp only [isMaximalRegularSubsemigroup_iff, ne_eq, subsemigroup_map_eq_top_iff,
    e.isRegularSubsemigroup_map_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h R hR hMR ↦ ?_, fun h R hR hMR ↦ ?_⟩
  · have hres := h (R.map e.toMulHom) (e.isRegularSubsemigroup_map_iff.mpr hR)
      ((subsemigroup_map_le_map_iff e).mpr hMR)
    simpa only [subsemigroup_map_inj, subsemigroup_map_eq_top_iff] using hres
  · have hR' : IsRegularSubsemigroup (R.comap e.toMulHom) :=
      e.isRegularSubsemigroup_map_iff.mp (by rwa [subsemigroup_map_comap_eq])
    have hMR' : M ≤ R.comap e.toMulHom :=
      (subsemigroup_map_le_map_iff e).mp (by rwa [subsemigroup_map_comap_eq])
    rcases h (R.comap e.toMulHom) hR' hMR' with heq | htop
    · exact Or.inl (by rw [← subsemigroup_map_comap_eq e R, heq])
    · exact Or.inr (by rw [← subsemigroup_map_comap_eq e R, htop, subsemigroup_map_eq_top_iff])

/-- Any multiplicative equivalence preserves and reflects
`Semigroup.IsMaximalRegularSubsemigroupContaining` under `Subsemigroup.map`. -/
theorem isMaximalRegularSubsemigroupContaining_map_iff {S U : Type*} [Semigroup S] [Semigroup U]
    (e : S ≃* U) {H M : Subsemigroup S} :
    IsMaximalRegularSubsemigroupContaining (H.map e.toMulHom) (M.map e.toMulHom) ↔
      IsMaximalRegularSubsemigroupContaining H M := by
  simp only [isMaximalRegularSubsemigroupContaining_iff_le_and_isMaximalRegularSubsemigroup,
    subsemigroup_map_le_map_iff, e.isMaximalRegularSubsemigroup_map_iff]

end MaximalRegularSubsemigroupEquiv
end MulEquiv

namespace Semigroup
section NontrivialWitnesses

private lemma mem_closure_one_int_iff {a : ℤ} :
    a ∈ Subsemigroup.closure ({1} : Set ℤ) ↔ a = 1 := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ Subsemigroup.subset_closure rfl⟩
  have hle : Subsemigroup.closure ({1} : Set ℤ) ≤
      { carrier := {1}, mul_mem' := by rintro _ _ rfl rfl; exact mul_one 1 } :=
    Subsemigroup.closure_le.mpr fun _ hx ↦ hx
  exact hle ha

/-- In the multiplicative semigroup $\mathbb{Z}$, the regular elements are $\{-1, 0, 1\}$. -/
theorem regularSet_int_eq : regularSet ℤ = ({-1, 0, 1} : Set ℤ) := by
  ext a
  simp only [mem_regularSet_iff, isVonNeumannRegularElem_iff, isInnerInverse_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hax⟩ ↦ ?_, ?_⟩
  · have hmul : a * (x * a - 1) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hax, sub_self]
    rcases mul_eq_zero.mp hmul with rfl | hxa
    · exact Or.inr (Or.inl rfl)
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
        (by rw [mul_comm, sub_eq_zero.mp hxa] : a * x = 1) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [Or.inr (Or.inr rfl), Or.inl rfl]
  · rintro (rfl | rfl | rfl); exacts [⟨-1, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The regular subsemigroup `regularSubsemigroup ℤ` (with carrier $\{-1, 0, 1\}$) is a maximal
regular subsemigroup of $\mathbb{Z}$. -/
theorem isMaximalRegularSubsemigroup_intRegular :
    IsMaximalRegularSubsemigroup (regularSubsemigroup ℤ) :=
  isMaximalRegularSubsemigroup_regularSubsemigroup_of_not_isRegular not_isRegular_int

/-- The trivial subsemigroup `Subsemigroup.closure {1}` of $\mathbb{Z}$ is regular. -/
theorem isRegularSubsemigroup_closure_one_int :
    IsRegularSubsemigroup (Subsemigroup.closure ({1} : Set ℤ)) :=
  isRegularSubsemigroup_iff.mpr fun a ha ↦ by
    obtain rfl := mem_closure_one_int_iff.mp ha; exact ⟨1, ha, rfl⟩

/-- The regular subsemigroup `Subsemigroup.closure {1}` of $\mathbb{Z}$ is not maximal regular. -/
theorem not_isMaximalRegularSubsemigroup_closure_one_int :
    ¬ IsMaximalRegularSubsemigroup (Subsemigroup.closure ({1} : Set ℤ)) := fun hmax ↦ by
  have heq : Subsemigroup.closure ({1} : Set ℤ) = regularSubsemigroup ℤ :=
    (isMaximalRegularSubsemigroup_iff_eq_regularSubsemigroup not_isRegular_int).mp hmax
  have hzero_mem : (0 : ℤ) ∈ Subsemigroup.closure ({1} : Set ℤ) := by
    rw [heq, mem_regularSubsemigroup_iff]; exact isVonNeumannRegularElem_zero
  exact zero_ne_one (mem_closure_one_int_iff.mp hzero_mem)

/-- `regularSubsemigroup ℤ` is a maximal regular subsemigroup of $\mathbb{Z}$ containing
`Subsemigroup.closure {1}`. -/
theorem isMaximalRegularSubsemigroupContaining_closure_one_intRegular :
    IsMaximalRegularSubsemigroupContaining (Subsemigroup.closure ({1} : Set ℤ))
      (regularSubsemigroup ℤ) :=
  isMaximalRegularSubsemigroupContaining_iff_le_and_isMaximalRegularSubsemigroup.mpr
    ⟨Subsemigroup.closure_le.mpr fun _ hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]; exact one_mem_regularSet,
      isMaximalRegularSubsemigroup_intRegular⟩

/-- `Subsemigroup.closure {1}` is not a maximal regular subsemigroup of $\mathbb{Z}$ containing
itself. -/
theorem not_isMaximalRegularSubsemigroupContaining_closure_one_self :
    ¬ IsMaximalRegularSubsemigroupContaining (Subsemigroup.closure ({1} : Set ℤ))
      (Subsemigroup.closure ({1} : Set ℤ)) := fun h ↦
  not_isMaximalRegularSubsemigroup_closure_one_int h.isMaximalRegularSubsemigroup

/-- In the regular semigroup (group) `Multiplicative ℤ`, the subsemigroup of nonnegative powers
$\{\mathrm{ofAdd}(n) \mid n \in \mathbb{N}\}$ is not a regular subsemigroup. -/
theorem not_isRegularSubsemigroup_nonneg_multiplicative_int :
    ¬ IsRegularSubsemigroup
      ({ carrier := {x : Multiplicative ℤ | ∃ n : ℕ, Multiplicative.ofAdd (n : ℤ) = x}
         mul_mem' := by rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m + n, by rw [Nat.cast_add, ofAdd_add]⟩
       } : Subsemigroup (Multiplicative ℤ)) := by
  intro hreg
  obtain ⟨x, ⟨n, rfl⟩, hax⟩ := isRegularSubsemigroup_iff.mp hreg (Multiplicative.ofAdd (1 : ℤ))
    ⟨1, by simp only [Nat.cast_one]⟩
  have hadd : (1 : ℤ) + (n : ℤ) + 1 = 1 := by
    simpa only [toAdd_mul, toAdd_ofAdd] using congrArg Multiplicative.toAdd hax
  omega

end NontrivialWitnesses
end Semigroup
