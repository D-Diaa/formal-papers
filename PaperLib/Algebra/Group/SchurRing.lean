module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Schur Partitions, Schur Rings, and Wielandt's Orbit Partition

Formalizes finite Schur partitions ($S$-partitions) of finite groups, simple quantities in
monoid algebras, $S$-sets and $S$-subgroups, structure constants, the Schur subalgebra, and
Wielandt's orbit Schur partitions from automorphism subgroups.

## Main declarations

- `MonoidAlgebra.simpleQuantity`, `MonoidAlgebra.simpleQuantity_coeff`,
  `MonoidAlgebra.simpleQuantity_union`, `MonoidAlgebra.simpleQuantity_biUnion`,
  `MonoidAlgebra.simpleQuantity_inj`, `MonoidAlgebra.simpleQuantity_mul_coeff`.
- `SchurRing.SchurPartition`, `SchurRing.SchurPartition.partOf`, `SchurRing.IsSSet`,
  `SchurRing.isSSet_iff_exists_biUnion`, `SchurRing.IsSSet.image_inv`, `SchurRing.IsSSet.mul`,
  `SchurRing.IsSSetSet`, `SchurRing.IsSSubgroup`, `SchurRing.IsSSubgroup.closure`,
  `SchurRing.IsSSubgroup.sup`.
- `SchurRing.structureConst`, `SchurRing.simpleQuantity_mul_eq_sum`,
  `SchurRing.linearIndependent_simpleQuantity_parts`, `SchurRing.subalgebra`,
  `SchurRing.simpleQuantity_mem_subalgebra_iff`, `SchurRing.subalgebra_toSubmodule_eq_span`,
  `SchurRing.adjoin_simpleQuantity_parts`.
- `SchurRing.orbitSchurPartition`, `SchurRing.mem_orbitSchurPartition_parts_iff`,
  `SchurRing.orbit_isSSubgroup_closure`, `SchurRing.conjSchurPartition`,
  `SchurRing.conj_isSSubgroup_iff_normal`, `SchurRing.zmodFourOrbitPartition_card_parts`.
-/

public section

namespace MonoidAlgebra

section SimpleQuantity

/-- The simple quantity $\underline{T} = \sum_{g \in T} g$ in `MonoidAlgebra R G`. -/
noncomputable def simpleQuantity (R : Type*) {G : Type*} [Semiring R] (T : Finset G) :
    MonoidAlgebra R G := ∑ g ∈ T, single g (1 : R)

/-- Definitional unfolding of `MonoidAlgebra.simpleQuantity`. -/
theorem simpleQuantity_def (R : Type*) {G : Type*} [Semiring R] (T : Finset G) :
    simpleQuantity R T = ∑ g ∈ T, single g (1 : R) := (rfl)

/-- Coefficient evaluation of `MonoidAlgebra.simpleQuantity`. -/
@[simp, grind =] theorem simpleQuantity_coeff (R : Type*) {G : Type*} [Semiring R] [DecidableEq G]
    (T : Finset G) (g : G) : (simpleQuantity R T).coeff g = if g ∈ T then 1 else 0 := by
  rw [simpleQuantity_def, coeff_sum, Finset.sum_apply']
  simp only [coeff_single, Finsupp.single_apply]
  split_ifs with hg
  · rw [Finset.sum_eq_single g (fun _ _ h ↦ ite_eq_right_iff.mpr fun e ↦ (h e).elim)
      (fun h ↦ (h hg).elim)]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  · exact Finset.sum_eq_zero fun _ hx ↦ ite_eq_right_iff.mpr fun h ↦ (hg (h ▸ hx)).elim

/-- Coefficient of `MonoidAlgebra.simpleQuantity R T` at `g ∈ T`. -/
theorem simpleQuantity_coeff_of_mem (R : Type*) {G : Type*} [Semiring R]
    {T : Finset G} {g : G} (hg : g ∈ T) : (simpleQuantity R T).coeff g = 1 := by
  classical simp [hg]

/-- Coefficient of `MonoidAlgebra.simpleQuantity R T` at `g ∉ T`. -/
theorem simpleQuantity_coeff_of_notMem (R : Type*) {G : Type*} [Semiring R]
    {T : Finset G} {g : G} (hg : g ∉ T) : (simpleQuantity R T).coeff g = 0 := by
  classical simp [hg]

/-- The simple quantity of the empty subset is `0`. -/
@[simp, grind =] theorem simpleQuantity_empty (R : Type*) {G : Type*} [Semiring R] :
    simpleQuantity R (∅ : Finset G) = 0 := by rw [simpleQuantity_def, Finset.sum_empty]

/-- The simple quantity of a singleton `{g}` is `single g 1`. -/
@[simp, grind =] theorem simpleQuantity_singleton (R : Type*) {G : Type*} [Semiring R] (g : G) :
    simpleQuantity R ({g} : Finset G) = single g 1 := by
  rw [simpleQuantity_def, Finset.sum_singleton]

/-- Additivity of `MonoidAlgebra.simpleQuantity` on disjoint unions. -/
theorem simpleQuantity_union (R : Type*) {G : Type*} [Semiring R] [DecidableEq G]
    {S T : Finset G} (hST : Disjoint S T) :
    simpleQuantity R (S ∪ T) = simpleQuantity R S + simpleQuantity R T := by
  rw [simpleQuantity_def, Finset.sum_union hST, simpleQuantity_def, simpleQuantity_def]

/-- Additivity of `MonoidAlgebra.simpleQuantity` on pairwise disjoint `Finset.biUnion`s. -/
theorem simpleQuantity_biUnion (R : Type*) {G ι : Type*} [Semiring R] [DecidableEq G]
    {s : Finset ι} {f : ι → Finset G} (hs : (s : Set ι).PairwiseDisjoint f) :
    simpleQuantity R (s.biUnion f) = ∑ i ∈ s, simpleQuantity R (f i) := by
  simp only [simpleQuantity_def]; exact Finset.sum_biUnion hs

/-- Over a nontrivial semiring, `MonoidAlgebra.simpleQuantity R` is injective on `Finset G`. -/
theorem simpleQuantity_inj (R : Type*) {G : Type*} [Semiring R] [Nontrivial R] {S T : Finset G} :
    simpleQuantity R S = simpleQuantity R T ↔ S = T := by
  classical
  refine ⟨fun h ↦ Finset.ext fun g ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hg := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff g) h
  simp only [simpleQuantity_coeff] at hg
  by_cases hS : g ∈ S <;> by_cases hT : g ∈ T <;> simp_all

/-- Convolution formula for the coefficient of a product of two simple quantities. -/
theorem simpleQuantity_mul_coeff (R : Type*) {G : Type*} [Semiring R] [Mul G] [DecidableEq G]
    (T₁ T₂ : Finset G) (g : G) : (simpleQuantity R T₁ * simpleQuantity R T₂).coeff g =
      (((T₁ ×ˢ T₂).filter (fun p ↦ p.1 * p.2 = g)).card : R) := by
  simp only [simpleQuantity_def, Finset.sum_mul, Finset.mul_sum, single_mul_single, one_mul,
    coeff_sum, Finset.sum_apply', coeff_single, Finsupp.single_apply]
  rw [Finset.sum_comm]; refine Eq.trans (Finset.sum_product (s := T₁) (t := T₂)
    (f := fun p : G × G ↦ if p.1 * p.2 = g then (1 : R) else 0)).symm ?_
  simp only [Finset.sum_boole]

end SimpleQuantity

end MonoidAlgebra

namespace SchurRing

section Partition

/-- A *Schur partition* ($S$-partition) on a finite group `G` is a finite partition of `G`
containing `{1}`, closed under inversion, and having constant structure counts on every part. -/
@[ext] structure SchurPartition (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    extends Finpartition (Finset.univ : Finset G) where
  /-- The identity singleton `{1}` is a part of the Schur partition. -/
  one_mem_parts : ({(1 : G)} : Finset G) ∈ parts
  /-- The image of any part under group inversion is again a part. -/
  inv_mem_parts : ∀ T ∈ parts, T.image (·⁻¹) ∈ parts
  /-- Factorization counts `(a, b) ∈ T₁ ×ˢ T₂` with `a * b = z` are independent of `z ∈ T₃`. -/
  mul_const_on_parts : ∀ T₁ ∈ parts, ∀ T₂ ∈ parts, ∀ T₃ ∈ parts, ∀ x ∈ T₃, ∀ y ∈ T₃,
    ((T₁ ×ˢ T₂).filter (fun p ↦ p.1 * p.2 = x)).card =
      ((T₁ ×ˢ T₂).filter (fun p ↦ p.1 * p.2 = y)).card

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

namespace SchurPartition

/-- The unique part of `P` containing `g : G`. -/
noncomputable def partOf (P : SchurPartition G) (g : G) : Finset G := P.toFinpartition.part g

/-- Definitional unfolding of `SchurPartition.partOf`. -/
theorem partOf_def (P : SchurPartition G) (g : G) : P.partOf g = P.toFinpartition.part g := (rfl)

/-- Every group element `g` belongs to `P.partOf g`. -/
@[simp] theorem mem_partOf (P : SchurPartition G) (g : G) : g ∈ P.partOf g :=
  P.toFinpartition.mem_part (Finset.mem_univ g)

/-- For every `g : G`, `P.partOf g` belongs to `P.parts`. -/
@[simp] theorem partOf_mem_parts (P : SchurPartition G) (g : G) : P.partOf g ∈ P.parts :=
  P.toFinpartition.part_mem.mpr (Finset.mem_univ g)

/-- For `T ∈ P.parts`, `P.partOf g = T` if and only if `g ∈ T`. -/
theorem partOf_eq_iff (P : SchurPartition G) {T : Finset G} (hT : T ∈ P.parts) (g : G) :
    P.partOf g = T ↔ g ∈ T := P.toFinpartition.part_eq_iff_mem hT

/-- `x ∈ P.partOf y` if and only if `P.partOf x = P.partOf y`. -/
theorem mem_partOf_iff (P : SchurPartition G) (x y : G) :
    x ∈ P.partOf y ↔ P.partOf x = P.partOf y :=
  P.toFinpartition.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ y)

/-- The part of `1 : G` in a Schur partition is `{1}`. -/
@[simp, grind =] theorem partOf_one (P : SchurPartition G) : P.partOf (1 : G) = {1} :=
  (P.partOf_eq_iff P.one_mem_parts 1).mpr (Finset.mem_singleton_self 1)

/-- The part of `g⁻¹` is the pointwise inverse of `P.partOf g`. -/
@[simp, grind =] theorem partOf_inv (P : SchurPartition G) (g : G) :
    P.partOf g⁻¹ = (P.partOf g).image (·⁻¹) :=
  (P.partOf_eq_iff (P.inv_mem_parts _ (P.partOf_mem_parts g)) g⁻¹).mpr
    (Finset.mem_image_of_mem _ (P.mem_partOf g))

/-- Every part of a Schur partition is nonempty. -/
theorem nonempty_of_mem_parts (P : SchurPartition G) {T : Finset G} (hT : T ∈ P.parts) :
    T.Nonempty := P.toFinpartition.nonempty_of_mem_parts hT

/-- The sum of the simple quantities of all parts equals the simple quantity of `Finset.univ`. -/
theorem sum_simpleQuantity_parts (R : Type*) [Semiring R] (P : SchurPartition G) :
    ∑ T ∈ P.parts, MonoidAlgebra.simpleQuantity R T =
      MonoidAlgebra.simpleQuantity R (Finset.univ : Finset G) := by
  have h := congrArg (MonoidAlgebra.simpleQuantity R) P.toFinpartition.biUnion_parts
  rwa [MonoidAlgebra.simpleQuantity_biUnion R P.toFinpartition.disjoint] at h

end SchurPartition

end Partition

section SSets

open scoped Pointwise

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A finset `X : Finset G` is an *$S$-set* for `P` if every part meeting `X` lies in `X`. -/
def IsSSet (P : SchurPartition G) (X : Finset G) : Prop :=
  ∀ T ∈ P.parts, ∀ x ∈ T, ∀ y ∈ T, x ∈ X → y ∈ X

/-- Definitional unfolding of `SchurRing.IsSSet`. -/
theorem isSSet_def (P : SchurPartition G) (X : Finset G) :
    IsSSet P X ↔ ∀ T ∈ P.parts, ∀ x ∈ T, ∀ y ∈ T, x ∈ X → y ∈ X := (Iff.rfl)

/-- A finite subset `X` is an $S$-set if and only if it is a union of a subset of `P.parts`. -/
theorem isSSet_iff_exists_biUnion (P : SchurPartition G) (X : Finset G) :
    IsSSet P X ↔ ∃ S ⊆ P.parts, X = S.biUnion id := by
  refine ⟨fun hX ↦ ⟨P.parts.filter (· ⊆ X), Finset.filter_subset _ _, Finset.ext fun g ↦ ?_⟩, ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
    exact ⟨fun hg ↦ ⟨P.partOf g, ⟨P.partOf_mem_parts g, fun y hy ↦
      hX _ (P.partOf_mem_parts g) g (P.mem_partOf g) y hy hg⟩, P.mem_partOf g⟩,
      fun ⟨_, ⟨_, hTX⟩, hgT⟩ ↦ hTX hgT⟩
  · rintro ⟨S, hSP, rfl⟩ T hT x hxT y hyT hxS
    simp only [Finset.mem_biUnion, id_eq] at hxS ⊢; obtain ⟨T', hT'S, hxT'⟩ := hxS
    exact ⟨T', hT'S, P.toFinpartition.eq_of_mem_parts hT (hSP hT'S) hxT hxT' ▸ hyT⟩

/-- A finite subset `X` is an $S$-set if and only if `P.partOf x ⊆ X` for every `x ∈ X`. -/
theorem isSSet_iff_partOf_subset (P : SchurPartition G) (X : Finset G) :
    IsSSet P X ↔ ∀ x ∈ X, P.partOf x ⊆ X :=
  ⟨fun hX x hx _ hy ↦ hX _ (P.partOf_mem_parts x) x (P.mem_partOf x) _ hy hx,
    fun h _ hT x hxT _ hyT hxX ↦ h x hxX (((P.partOf_eq_iff hT x).mpr hxT).symm ▸ hyT)⟩

/-- The empty finset is an $S$-set. -/
@[simp] theorem isSSet_empty (P : SchurPartition G) : IsSSet P ∅ :=
  fun _ _ _ _ _ _ hx ↦ (Finset.notMem_empty _ hx).elim

/-- The whole group `Finset.univ` is an $S$-set. -/
@[simp] theorem isSSet_univ (P : SchurPartition G) : IsSSet P Finset.univ :=
  fun _ _ _ _ _ _ _ ↦ Finset.mem_univ _

/-- The identity singleton `{1}` is an $S$-set. -/
@[simp] theorem isSSet_singleton_one (P : SchurPartition G) : IsSSet P ({1} : Finset G) := by
  intro T hT x hxT y hyT hx1; rw [Finset.mem_singleton] at hx1 ⊢; subst hx1
  exact Finset.mem_singleton.mp
    ((P.toFinpartition.eq_of_mem_parts hT P.one_mem_parts hxT
      (Finset.mem_singleton_self 1)) ▸ hyT)

/-- Every part of `P` is an $S$-set. -/
theorem isSSet_of_mem_parts (P : SchurPartition G) {T : Finset G} (hT : T ∈ P.parts) :
    IsSSet P T := fun _ hT' _ hxT' _ hyT' hxT ↦
  (P.toFinpartition.eq_of_mem_parts hT' hT hxT' hxT) ▸ hyT'

/-- The union of two $S$-sets is an $S$-set. -/
theorem IsSSet.union {P : SchurPartition G} {X Y : Finset G} (hX : IsSSet P X) (hY : IsSSet P Y) :
    IsSSet P (X ∪ Y) := fun T hT x hxT y hyT hxy ↦ (Finset.mem_union.mp hxy).elim
  (fun hx ↦ Finset.mem_union_left _ (hX T hT x hxT y hyT hx))
  (fun hy ↦ Finset.mem_union_right _ (hY T hT x hxT y hyT hy))

/-- The intersection of two $S$-sets is an $S$-set. -/
theorem IsSSet.inter {P : SchurPartition G} {X Y : Finset G} (hX : IsSSet P X) (hY : IsSSet P Y) :
    IsSSet P (X ∩ Y) := fun T hT x hxT y hyT hxy ↦ Finset.mem_inter.mpr
  ⟨hX T hT x hxT y hyT (Finset.mem_inter.mp hxy).1,
    hY T hT x hxT y hyT (Finset.mem_inter.mp hxy).2⟩

/-- The set difference of two $S$-sets is an $S$-set. -/
theorem IsSSet.sdiff {P : SchurPartition G} {X Y : Finset G} (hX : IsSSet P X) (hY : IsSSet P Y) :
    IsSSet P (X \ Y) := fun T hT x hxT y hyT hxy ↦ Finset.mem_sdiff.mpr
  ⟨hX T hT x hxT y hyT (Finset.mem_sdiff.mp hxy).1,
    fun hy ↦ (Finset.mem_sdiff.mp hxy).2 (hY T hT y hyT x hxT hy)⟩

/-- The complement of an $S$-set is an $S$-set. -/
theorem IsSSet.compl {P : SchurPartition G} {X : Finset G} (hX : IsSSet P X) : IsSSet P Xᶜ :=
  fun T hT x hxT y hyT hx ↦
  Finset.mem_compl.mpr fun hy ↦ Finset.mem_compl.mp hx (hX T hT y hyT x hxT hy)

/-- The image of an $S$-set under group inversion is an $S$-set. -/
theorem IsSSet.image_inv {P : SchurPartition G} {X : Finset G} (hX : IsSSet P X) :
    IsSSet P (X.image (·⁻¹)) := fun T hT x hxT y hyT hxinv ↦ by
  obtain ⟨u, huX, hux⟩ := Finset.mem_image.mp hxinv
  exact Finset.mem_image.mpr ⟨y⁻¹, hX _ (P.inv_mem_parts T hT) x⁻¹ (Finset.mem_image_of_mem _ hxT)
    y⁻¹ (Finset.mem_image_of_mem _ hyT) ((show x⁻¹ = u by rw [← hux, inv_inv]) ▸ huX), inv_inv y⟩

/-- The pointwise product of two parts of `P` is an $S$-set. -/
theorem IsSSet.parts_mul (P : SchurPartition G) {T₁ T₂ : Finset G}
    (hT₁ : T₁ ∈ P.parts) (hT₂ : T₂ ∈ P.parts) : IsSSet P (T₁ * T₂) := by
  intro T₃ hT₃ x hxT₃ y hyT₃ hxmul; obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_mul.mp hxmul
  have hpos : 0 < ((T₁ ×ˢ T₂).filter (fun p ↦ p.1 * p.2 = x)).card :=
    Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  rw [P.mul_const_on_parts T₁ hT₁ T₂ hT₂ T₃ hT₃ x hxT₃ y hyT₃] at hpos
  obtain ⟨⟨a', b'⟩, hp'⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_product] at hp'
  exact Finset.mem_mul.mpr ⟨a', hp'.1.1, b', hp'.1.2, hp'.2⟩

/-- The pointwise product of two $S$-sets is an $S$-set. -/
theorem IsSSet.mul {P : SchurPartition G} {X Y : Finset G} (hX : IsSSet P X) (hY : IsSSet P Y) :
    IsSSet P (X * Y) := fun T₃ hT₃ x hxT₃ y hyT₃ hxmul ↦ by
  obtain ⟨a, haX, b, hbY, hab⟩ := Finset.mem_mul.mp hxmul
  obtain ⟨a', ha', b', hb', ha'b'⟩ := Finset.mem_mul.mp
    (IsSSet.parts_mul P (P.partOf_mem_parts a) (P.partOf_mem_parts b)
      T₃ hT₃ x hxT₃ y hyT₃ (Finset.mem_mul.mpr ⟨a, P.mem_partOf a, b, P.mem_partOf b, hab⟩))
  exact Finset.mem_mul.mpr ⟨a', (isSSet_iff_partOf_subset P X).mp hX a haX ha',
    b', (isSSet_iff_partOf_subset P Y).mp hY b hbY hb', ha'b'⟩

/-- Every pointwise power `X ^ n` of an $S$-set `X` is an $S$-set. -/
theorem IsSSet.pow {P : SchurPartition G} {X : Finset G} (hX : IsSSet P X) :
    ∀ n : ℕ, IsSSet P (X ^ n)
  | 0 => by simpa only [pow_zero, ← Finset.singleton_one] using isSSet_singleton_one P
  | n + 1 => by rw [pow_succ]; exact (hX.pow n).mul hX

end SSets

section SSubgroups

open scoped Pointwise

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A set `X : Set G` is an *$S$-set* for `P` if every part meeting `X` lies in `X`. -/
def IsSSetSet (P : SchurPartition G) (X : Set G) : Prop :=
  ∀ T ∈ P.parts, ∀ x ∈ T, ∀ y ∈ T, x ∈ X → y ∈ X

/-- Definitional unfolding of `SchurRing.IsSSetSet`. -/
theorem isSSetSet_def (P : SchurPartition G) (X : Set G) :
    IsSSetSet P X ↔ ∀ T ∈ P.parts, ∀ x ∈ T, ∀ y ∈ T, x ∈ X → y ∈ X := (Iff.rfl)

/-- Compatibility between `IsSSet` on `Finset G` and `IsSSetSet` on `Set G`. -/
theorem isSSet_iff_isSSetSet (P : SchurPartition G) (X : Finset G) :
    IsSSet P X ↔ IsSSetSet P (X : Set G) := (Iff.rfl)

/-- A subgroup `H : Subgroup G` is an *$S$-subgroup* for `P` if its carrier is an $S$-set. -/
def IsSSubgroup (P : SchurPartition G) (H : Subgroup G) : Prop := IsSSetSet P (H : Set G)

/-- Definitional unfolding of `SchurRing.IsSSubgroup`. -/
theorem isSSubgroup_def (P : SchurPartition G) (H : Subgroup G) :
    IsSSubgroup P H ↔ IsSSetSet P (H : Set G) := (Iff.rfl)

/-- Characterization of `IsSSubgroup` in terms of `IsSSet` on the finset of elements of `H`. -/
theorem isSSubgroup_iff_isSSet (P : SchurPartition G) (H : Subgroup G) [DecidablePred (· ∈ H)] :
    IsSSubgroup P H ↔ IsSSet P (Finset.univ.filter (· ∈ H)) := by
  simp [IsSSubgroup, IsSSetSet, IsSSet]

/-- The trivial subgroup `⊥` is an $S$-subgroup. -/
@[simp] theorem isSSubgroup_bot (P : SchurPartition G) : IsSSubgroup P ⊥ := by
  intro T hT x hxT y hyT hxbot
  change x ∈ (⊥ : Subgroup G) at hxbot; rw [Subgroup.mem_bot] at hxbot; subst hxbot
  exact Subgroup.mem_bot.mpr (Finset.mem_singleton.mp
    ((P.toFinpartition.eq_of_mem_parts hT P.one_mem_parts hxT
      (Finset.mem_singleton_self 1)) ▸ hyT))

/-- The whole group `⊤` is an $S$-subgroup. -/
@[simp] theorem isSSubgroup_top (P : SchurPartition G) : IsSSubgroup P ⊤ :=
  fun _ _ _ _ _ _ _ ↦ Set.mem_univ _

/-- The intersection of two $S$-subgroups is an $S$-subgroup. -/
theorem IsSSubgroup.inf {P : SchurPartition G} {H₁ H₂ : Subgroup G}
    (h₁ : IsSSubgroup P H₁) (h₂ : IsSSubgroup P H₂) : IsSSubgroup P (H₁ ⊓ H₂) :=
  fun T hT x hxT y hyT hx ↦ ⟨h₁ T hT x hxT y hyT hx.1, h₂ T hT x hxT y hyT hx.2⟩

/-- The subgroup generated by any $S$-set is an $S$-subgroup. -/
theorem IsSSubgroup.closure {P : SchurPartition G} {X : Set G} (hX : IsSSetSet P X) :
    IsSSubgroup P (Subgroup.closure X) := by
  let H : Subgroup G :=
    { carrier := {g : G | (P.partOf g : Set G) ⊆ Subgroup.closure X}
      one_mem' := fun y hy ↦ by
        rw [Finset.mem_coe, P.partOf_one, Finset.mem_singleton] at hy
        exact hy ▸ Subgroup.one_mem _
      inv_mem' := fun {a} ha y hy ↦ by
        rw [Finset.mem_coe, P.partOf_inv, Finset.mem_image] at hy
        obtain ⟨u, hu, rfl⟩ := hy; exact Subgroup.inv_mem _ (ha (Finset.mem_coe.mpr hu))
      mul_mem' := fun {a b} ha hb z hz ↦ by
        have hsub := (isSSet_iff_partOf_subset P _).mp
          (IsSSet.parts_mul P (P.partOf_mem_parts a) (P.partOf_mem_parts b)) (a * b)
          (Finset.mem_mul.mpr ⟨a, P.mem_partOf a, b, P.mem_partOf b, rfl⟩)
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp (hsub (Finset.mem_coe.mp hz))
        exact Subgroup.mul_mem _ (ha (Finset.mem_coe.mpr hu)) (hb (Finset.mem_coe.mpr hv)) }
  have hcl : Subgroup.closure X = H := le_antisymm
    ((Subgroup.closure_le H).mpr fun x hx y hy ↦ Subgroup.subset_closure
      (hX _ (P.partOf_mem_parts x) x (P.mem_partOf x) y (Finset.mem_coe.mp hy) hx))
    (fun g hg ↦ hg (Finset.mem_coe.mpr (P.mem_partOf g)))
  intro T hT x hxT y hyT hxcl; rw [hcl] at hxcl ⊢; intro z hz
  exact hxcl ((((P.partOf_eq_iff hT y).mpr hyT).trans ((P.partOf_eq_iff hT x).mpr hxT).symm) ▸ hz)

/-- The join `H₁ ⊔ H₂` of two $S$-subgroups is an $S$-subgroup. -/
theorem IsSSubgroup.sup {P : SchurPartition G} {H₁ H₂ : Subgroup G}
    (h₁ : IsSSubgroup P H₁) (h₂ : IsSSubgroup P H₂) : IsSSubgroup P (H₁ ⊔ H₂) := by
  have hcl := IsSSubgroup.closure (P := P) (X := (H₁ : Set G) ∪ (H₂ : Set G)) fun T hT x hxT y
    hyT hxy ↦ hxy.elim (fun h ↦ Or.inl (h₁ T hT x hxT y hyT h))
      (fun h ↦ Or.inr (h₂ T hT x hxT y hyT h))
  rwa [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq] at hcl

end SSubgroups

section SchurAlgebra

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private lemma coeff_sum_smul_subset {R : Type*} [Semiring R] (P : SchurPartition G)
    {s : Finset (Finset G)} (hs : s ⊆ P.parts) (c : Finset G → R) {T₀ : Finset G} (hT₀ : T₀ ∈ s)
    {z : G} (hz : z ∈ T₀) : (∑ T ∈ s, c T • MonoidAlgebra.simpleQuantity R T).coeff z = c T₀ := by
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.simpleQuantity_coeff, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single T₀]
  · exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
  · exact fun T hT hTne ↦ ite_eq_right_iff.mpr fun hzT ↦
      (hTne (P.toFinpartition.eq_of_mem_parts (hs hT) (hs hT₀) hzT hz)).elim
  · exact fun h ↦ (h hT₀).elim

/-- The structure constant $p_{T_1, T_2}^{T_3} \in \mathbb{N}$ of a Schur partition `P`. -/
noncomputable def structureConst (P : SchurPartition G) (T₁ T₂ T₃ : Finset G) : ℕ :=
  if h : T₃ ∈ P.parts then
    ((T₁ ×ˢ T₂).filter (fun p ↦ p.1 * p.2 = (P.nonempty_of_mem_parts h).choose)).card
  else 0

/-- Definitional unfolding of `SchurRing.structureConst`. -/
theorem structureConst_def (P : SchurPartition G) (T₁ T₂ T₃ : Finset G) :
    structureConst P T₁ T₂ T₃ = if h : T₃ ∈ P.parts then
      ((T₁ ×ˢ T₂).filter (fun p ↦ p.1 * p.2 = (P.nonempty_of_mem_parts h).choose)).card else 0 :=
  (rfl)

/-- For `T₁, T₂, T₃ ∈ P.parts`, `structureConst P T₁ T₂ T₃` counts factorizations of `z ∈ T₃`. -/
theorem structureConst_eq_card_filter (P : SchurPartition G) {T₁ T₂ T₃ : Finset G}
    (hT₁ : T₁ ∈ P.parts) (hT₂ : T₂ ∈ P.parts) (hT₃ : T₃ ∈ P.parts) {z : G} (hz : z ∈ T₃) :
    structureConst P T₁ T₂ T₃ = ((T₁ ×ˢ T₂).filter (fun p ↦ p.1 * p.2 = z)).card := by
  rw [structureConst_def]; split_ifs
  exact P.mul_const_on_parts T₁ hT₁ T₂ hT₂ T₃ hT₃ _ (Exists.choose_spec _) z hz

/-- Multiplication law for simple quantities of parts of a Schur partition `P`. -/
theorem simpleQuantity_mul_eq_sum (R : Type*) [Semiring R] (P : SchurPartition G)
    {T₁ T₂ : Finset G} (hT₁ : T₁ ∈ P.parts) (hT₂ : T₂ ∈ P.parts) :
    MonoidAlgebra.simpleQuantity R T₁ * MonoidAlgebra.simpleQuantity R T₂ =
      ∑ T ∈ P.parts, (structureConst P T₁ T₂ T : R) • MonoidAlgebra.simpleQuantity R T := by
  ext g; rw [MonoidAlgebra.simpleQuantity_mul_coeff, coeff_sum_smul_subset P Finset.Subset.rfl _
    (P.partOf_mem_parts g) (P.mem_partOf g),
    structureConst_eq_card_filter P hT₁ hT₂ (P.partOf_mem_parts g) (P.mem_partOf g)]

/-- Over any semiring, the simple quantities of the parts of `P` are `R`-linearly independent. -/
theorem linearIndependent_simpleQuantity_parts (R : Type*) [Semiring R] (P : SchurPartition G) :
    LinearIndependent R (fun T : P.parts ↦ MonoidAlgebra.simpleQuantity R T.1) := by
  rw [linearIndependent_iff'ₛ]; intro s f g hfg T₀ hT₀
  obtain ⟨z, hz⟩ := P.nonempty_of_mem_parts T₀.2
  have eval_pt : ∀ h : P.parts → R,
      (∑ T ∈ s, h T • MonoidAlgebra.simpleQuantity R T.1).coeff z = h T₀ := fun h ↦ by
    let c : Finset G → R := fun T ↦ if hT : T ∈ P.parts then h ⟨T, hT⟩ else 0
    have hs : (∑ T ∈ s, h T • MonoidAlgebra.simpleQuantity R T.1) =
        ∑ T ∈ s.image Subtype.val, c T • MonoidAlgebra.simpleQuantity R T := by
      rw [Finset.sum_image (fun _ _ _ _ e ↦ Subtype.ext e)]
      exact Finset.sum_congr rfl fun T _ ↦ by simp [c, T.2]
    rw [hs, coeff_sum_smul_subset P (Finset.image_subset_iff.mpr fun T _ ↦ T.2) c
      (Finset.mem_image_of_mem _ hT₀) hz]; simp [c, T₀.2]
  simpa only [eval_pt f, eval_pt g] using congrArg (fun x : MonoidAlgebra R G ↦ x.coeff z) hfg

private noncomputable def partCoeff {R : Type*} [Semiring R] (x : MonoidAlgebra R G)
    (T : Finset G) : R := if h : T.Nonempty then x.coeff h.choose else 0

private lemma eq_sum_parts_of_const_coeff {R : Type*} [Semiring R] (P : SchurPartition G)
    {x : MonoidAlgebra R G} (hx : ∀ T ∈ P.parts, ∀ a ∈ T, ∀ b ∈ T, x.coeff a = x.coeff b) :
    x = ∑ T ∈ P.parts, partCoeff x T • MonoidAlgebra.simpleQuantity R T := by
  ext g; rw [coeff_sum_smul_subset P Finset.Subset.rfl _ (P.partOf_mem_parts g) (P.mem_partOf g),
    partCoeff]
  split_ifs with h
  · exact hx _ (P.partOf_mem_parts g) g (P.mem_partOf g) h.choose h.choose_spec
  · exact (h ⟨g, P.mem_partOf g⟩).elim

private lemma one_const_on_parts {R : Type*} [Semiring R] (P : SchurPartition G)
    {T : Finset G} (hT : T ∈ P.parts) {a b : G} (ha : a ∈ T) (hb : b ∈ T) (r : R) :
    (MonoidAlgebra.single (1 : G) r).coeff a = (MonoidAlgebra.single (1 : G) r).coeff b := by
  have hpart : ∀ z ∈ T, (1 : G) = z ↔ (1 : G) ∈ T := fun z hz ↦ ⟨fun h ↦ h ▸ hz, fun h1 ↦
    (Finset.mem_singleton.mp ((P.toFinpartition.eq_of_mem_parts hT P.one_mem_parts h1
      (Finset.mem_singleton_self 1)) ▸ hz)).symm⟩
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]; by_cases h1 : (1 : G) ∈ T
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ((hpart a ha).mpr h1)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ((hpart b hb).mpr h1)).elim]
  · rw [ite_eq_right_iff.mpr fun ha1 ↦ (h1 ((hpart a ha).mp ha1)).elim,
      ite_eq_right_iff.mpr fun hb1 ↦ (h1 ((hpart b hb).mp hb1)).elim]

variable (R : Type*) [CommSemiring R]

/-- The Schur subalgebra of `MonoidAlgebra R G` attached to `P`, consisting of elements whose
coefficients are constant on every part of `P`. -/
noncomputable def subalgebra (P : SchurPartition G) : Subalgebra R (MonoidAlgebra R G) where
  carrier := {x : MonoidAlgebra R G | ∀ T ∈ P.parts, ∀ a ∈ T, ∀ b ∈ T, x.coeff a = x.coeff b}
  mul_mem' {x y} hx hy T₀ hT₀ a ha b hb := by
    have hxy : x * y = ∑ T₁ ∈ P.parts, ∑ T₂ ∈ P.parts, ∑ T ∈ P.parts,
        ((partCoeff x T₁ * partCoeff y T₂) * (structureConst P T₁ T₂ T : R)) •
          MonoidAlgebra.simpleQuantity R T := by
      conv_lhs => rw [eq_sum_parts_of_const_coeff P hx, eq_sum_parts_of_const_coeff P hy]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T₁ hT₁ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T₂ hT₂ ↦ ?_
      rw [smul_mul_smul_comm, simpleQuantity_mul_eq_sum R P hT₁ hT₂, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_smul ..
    rw [hxy]; simp only [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_apply', ← MonoidAlgebra.coeff_sum, ← Finset.sum_apply',
      ← MonoidAlgebra.coeff_sum, coeff_sum_smul_subset P Finset.Subset.rfl _ hT₀ ha,
      coeff_sum_smul_subset P Finset.Subset.rfl _ hT₀ hb]
  one_mem' _ hT _ ha _ hb := one_const_on_parts P hT ha hb 1
  add_mem' {x y} hx hy T hT a ha b hb := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    rw [hx T hT a ha b hb, hy T hT a ha b hb]
  zero_mem' _ _ _ _ _ _ := rfl
  algebraMap_mem' r _ hT _ ha _ hb := by
    simpa only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply] using one_const_on_parts P hT ha hb r

/-- Membership characterization for `SchurRing.subalgebra`. -/
@[simp] theorem mem_subalgebra_iff (P : SchurPartition G) {x : MonoidAlgebra R G} :
    x ∈ subalgebra R P ↔ ∀ T ∈ P.parts, ∀ a ∈ T, ∀ b ∈ T, x.coeff a = x.coeff b := (Iff.rfl)

/-- Definitional carrier characterization of `SchurRing.subalgebra`. -/
theorem subalgebra_def (P : SchurPartition G) :
    (subalgebra R P : Set (MonoidAlgebra R G)) =
      {x : MonoidAlgebra R G | ∀ T ∈ P.parts, ∀ a ∈ T, ∀ b ∈ T, x.coeff a = x.coeff b} :=
  Set.ext fun _ ↦ mem_subalgebra_iff R P

/-- The simple quantity of any $S$-set belongs to `SchurRing.subalgebra R P`. -/
theorem simpleQuantity_mem_subalgebra_of_isSSet (P : SchurPartition G) {X : Finset G}
    (hX : IsSSet P X) : MonoidAlgebra.simpleQuantity R X ∈ subalgebra R P := by
  intro T hT a ha b hb; simp only [MonoidAlgebra.simpleQuantity_coeff]
  by_cases haX : a ∈ X
  · rw [ite_eq_left_iff.mpr fun h ↦ (h haX).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (hX T hT a ha b hb haX)).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (haX h).elim,
      ite_eq_right_iff.mpr fun hbX ↦ (haX (hX T hT b hb a ha hbX)).elim]

/-- The simple quantity of any part of `P` belongs to `SchurRing.subalgebra R P`. -/
theorem simpleQuantity_mem_subalgebra_of_parts (P : SchurPartition G) {T : Finset G}
    (hT : T ∈ P.parts) : MonoidAlgebra.simpleQuantity R T ∈ subalgebra R P :=
  simpleQuantity_mem_subalgebra_of_isSSet R P (isSSet_of_mem_parts P hT)

/-- Over a nontrivial commutative semiring, `simpleQuantity R X ∈ subalgebra R P ↔ IsSSet P X`. -/
theorem simpleQuantity_mem_subalgebra_iff [Nontrivial R] (P : SchurPartition G) (X : Finset G) :
    MonoidAlgebra.simpleQuantity R X ∈ subalgebra R P ↔ IsSSet P X := by
  refine ⟨fun hx T hT a ha b hb haX ↦ ?_, simpleQuantity_mem_subalgebra_of_isSSet R P⟩
  have heq := (mem_subalgebra_iff R P).mp hx T hT a ha b hb
  simp only [MonoidAlgebra.simpleQuantity_coeff, ite_eq_left_iff.mpr fun h ↦ (h haX).elim] at heq
  by_contra hbX; exact one_ne_zero (heq.trans (ite_eq_right_iff.mpr fun h ↦ (hbX h).elim))

/-- As an `R`-submodule, `SchurRing.subalgebra R P` is spanned by simple quantities of parts. -/
theorem subalgebra_toSubmodule_eq_span (P : SchurPartition G) :
    (subalgebra R P).toSubmodule =
      Submodule.span R (MonoidAlgebra.simpleQuantity R '' (P.parts : Set (Finset G))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx; rw [Subalgebra.mem_toSubmodule, mem_subalgebra_iff] at hx
    rw [eq_sum_parts_of_const_coeff P hx]; exact Submodule.sum_mem _ fun T hT ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, rfl⟩)
  · rintro _ ⟨T, hT, rfl⟩; exact simpleQuantity_mem_subalgebra_of_parts R P hT

/-- `SchurRing.subalgebra R P` is generated as an `R`-subalgebra by simple quantities of parts. -/
theorem adjoin_simpleQuantity_parts (P : SchurPartition G) :
    Algebra.adjoin R (MonoidAlgebra.simpleQuantity R '' (P.parts : Set (Finset G))) =
      subalgebra R P := by
  refine le_antisymm (Algebra.adjoin_le ?_) fun x hx ↦ ?_
  · rintro _ ⟨T, hT, rfl⟩; exact simpleQuantity_mem_subalgebra_of_parts R P hT
  · have hx' : x ∈ Submodule.span R
        (MonoidAlgebra.simpleQuantity R '' (P.parts : Set (Finset G))) :=
      (subalgebra_toSubmodule_eq_span R P) ▸ hx
    exact show x ∈ (Algebra.adjoin R _).toSubmodule from
      (Submodule.span_le.mpr fun _ h ↦ Algebra.subset_adjoin h) hx'

end SchurAlgebra

section OrbitPartition

private noncomputable def orbitFinset {G : Type*} [Group G] [Fintype G]
    (K : Subgroup (MulAut G)) (g : G) : Finset G := by
  classical exact Finset.univ.filter (fun x ↦ x ∈ MulAction.orbit K g)

private lemma mem_orbitFinset_iff {G : Type*} [Group G] [Fintype G]
    (K : Subgroup (MulAut G)) (g x : G) : x ∈ orbitFinset K g ↔ x ∈ MulAction.orbit K g := by
  classical
  rw [orbitFinset, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Wielandt's orbit Schur partition associated to `K ≤ MulAut G`, whose parts are `K`-orbits. -/
noncomputable def orbitSchurPartition (K : Subgroup (MulAut G)) : SchurPartition G where
  toFinpartition := Finpartition.ofExistsUnique
    (Finset.univ.image (orbitFinset K)) (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ ⟨orbitFinset K a, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a),
      (mem_orbitFinset_iff K a a).mpr (MulAction.mem_orbit_self a)⟩, fun t ⟨ht, hat⟩ ↦ by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
      ext x; simp only [mem_orbitFinset_iff, MulAction.orbit_eq_iff.mpr
        ((mem_orbitFinset_iff K b a).mp hat)]⟩)
    (fun h ↦ by obtain ⟨g, _, hg⟩ := Finset.mem_image.mp h
                exact Finset.notMem_empty g (hg ▸ (mem_orbitFinset_iff K g g).mpr
                  (MulAction.mem_orbit_self g)))
  one_mem_parts := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, Finset.ext fun x ↦ by
    rw [mem_orbitFinset_iff, Finset.mem_singleton]
    exact ⟨fun ⟨φ, hφ⟩ ↦ by simpa [map_one] using hφ.symm, fun h ↦ ⟨1, by simp [h]⟩⟩⟩
  inv_mem_parts := fun T hT ↦ by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hT
    refine Finset.mem_image.mpr ⟨g⁻¹, Finset.mem_univ g⁻¹, Finset.ext fun x ↦ ?_⟩
    simp only [Finset.mem_image, mem_orbitFinset_iff, MulAction.mem_orbit_iff]
    refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨x⁻¹, ⟨φ, ?_⟩, inv_inv x⟩, fun ⟨_, ⟨φ, hφ⟩, hyx⟩ ↦ ⟨φ, ?_⟩⟩
    · change (φ : MulAut G) g = x⁻¹; exact inv_eq_iff_eq_inv.mp (by rw [← map_inv]; exact hφ)
    · change (φ : MulAut G) g⁻¹ = x; rw [map_inv, ← hyx]; exact congrArg Inv.inv hφ
  mul_const_on_parts := fun T₁ hT₁ T₂ hT₂ T₃ hT₃ x hx y hy ↦ by
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hT₁; obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.mp hT₂
    obtain ⟨g₃, _, rfl⟩ := Finset.mem_image.mp hT₃
    have hsmul : ∀ (ψ : K) {a b : G}, a ∈ orbitFinset K b → ψ • a ∈ orbitFinset K b := by
      intro ψ a b ha; obtain ⟨η, hη⟩ := (mem_orbitFinset_iff K b a).mp ha; dsimp only at hη
      exact (mem_orbitFinset_iff K b _).mpr ⟨ψ * η, by change (ψ * η) • b = _; rw [mul_smul, hη]⟩
    obtain ⟨φ, rfl⟩ := (MulAction.orbit_eq_iff.mpr ((mem_orbitFinset_iff K g₃ x).mp hx)).symm ▸
      (mem_orbitFinset_iff K g₃ y).mp hy
    refine Finset.card_bij (fun p _ ↦ (φ • p.1, φ • p.2)) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ by
      ext <;> [exact MulAction.injective φ (congrArg Prod.fst h);
        exact MulAction.injective φ (congrArg Prod.snd h)]) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨hsmul φ hp.1.1, hsmul φ hp.1.2⟩, ?_⟩
      change (φ : MulAut G) p.1 * (φ : MulAut G) p.2 = (φ : MulAut G) x; rw [← map_mul, hp.2]
    · simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(φ⁻¹ • q.1, φ⁻¹ • q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hsmul φ⁻¹ hq.1.1, hsmul φ⁻¹ hq.1.2⟩, (φ : MulAut G).injective ?_⟩, by simp⟩
      change (φ : MulAut G) (φ⁻¹ • q.1 * φ⁻¹ • q.2) = φ • x
      rw [map_mul]; change φ • (φ⁻¹ • q.1) * φ • (φ⁻¹ • q.2) = φ • x
      rw [smul_inv_smul, smul_inv_smul, hq.2]

/-- Characterization of the parts of `orbitSchurPartition K` as the `K`-orbits on `G`. -/
theorem mem_orbitSchurPartition_parts_iff (K : Subgroup (MulAut G)) (T : Finset G) :
    T ∈ (orbitSchurPartition K).parts ↔ ∃ g : G, (T : Set G) = MulAction.orbit K g := by
  change T ∈ Finset.univ.image (orbitFinset K) ↔ _; rw [Finset.mem_image]
  exact ⟨fun ⟨g, _, hg⟩ ↦ ⟨g, hg ▸ Set.ext fun x ↦ mem_orbitFinset_iff K g x⟩,
    fun ⟨g, hg⟩ ↦ ⟨g, Finset.mem_univ g, Finset.ext fun x ↦
      by rw [mem_orbitFinset_iff, ← hg, Finset.mem_coe]⟩⟩

/-- The part of `orbitSchurPartition K` containing `g` is the `K`-orbit of `g`. -/
@[simp] theorem coe_orbitSchurPartition_partOf (K : Subgroup (MulAut G)) (g : G) :
    ((orbitSchurPartition K).partOf g : Set G) = MulAction.orbit K g := by
  rw [((orbitSchurPartition K).partOf_eq_iff
    (Finset.mem_image_of_mem _ (Finset.mem_univ g)) g).mpr
    ((mem_orbitFinset_iff K g g).mpr (MulAction.mem_orbit_self g))]
  ext x; exact mem_orbitFinset_iff K g x

/-- A subset `X : Set G` is an $S$-set of `orbitSchurPartition K` iff `X` is `K`-invariant. -/
theorem orbit_isSSetSet_iff (K : Subgroup (MulAut G)) (X : Set G) :
    IsSSetSet (orbitSchurPartition K) X ↔ ∀ φ ∈ K, ∀ x ∈ X, φ x ∈ X := by
  refine ⟨fun hX φ hφ x hx ↦ ?_, fun hinv T hT x hxT _ hyT hxX ↦ ?_⟩
  · have hmem : φ x ∈ (orbitSchurPartition K).partOf x := by
      rw [← Finset.mem_coe, coe_orbitSchurPartition_partOf]; exact ⟨⟨φ, hφ⟩, rfl⟩
    exact hX _ ((orbitSchurPartition K).partOf_mem_parts x) x
      ((orbitSchurPartition K).mem_partOf x) (φ x) hmem hx
  · obtain ⟨g, hg⟩ := (mem_orbitSchurPartition_parts_iff K T).mp hT
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := (MulAction.orbit_eq_iff.mpr
      (hg ▸ Finset.mem_coe.mpr hxT)).symm ▸ (hg ▸ Finset.mem_coe.mpr hyT)
    exact hinv φ hφ x hxX

/-- A subgroup `H` is an $S$-subgroup of `orbitSchurPartition K` iff `H` is `K`-invariant. -/
theorem orbit_isSSubgroup_iff (K : Subgroup (MulAut G)) (H : Subgroup G) :
    IsSSubgroup (orbitSchurPartition K) H ↔ ∀ φ ∈ K, ∀ x ∈ H, φ x ∈ H :=
  orbit_isSSetSet_iff K (H : Set G)

/-- If `X : Set G` is `K`-invariant, `Subgroup.closure X` is an $S$-subgroup. -/
theorem orbit_isSSubgroup_closure (K : Subgroup (MulAut G)) {X : Set G}
    (hX : ∀ φ ∈ K, ∀ x ∈ X, φ x ∈ X) :
    IsSSubgroup (orbitSchurPartition K) (Subgroup.closure X) :=
  IsSSubgroup.closure ((orbit_isSSetSet_iff K X).mpr hX)

/-- The parts of `orbitSchurPartition ⊥` are precisely the singletons `{g}` for `g : G`. -/
theorem mem_orbitSchurPartition_bot_parts_iff (T : Finset G) :
    T ∈ (orbitSchurPartition (⊥ : Subgroup (MulAut G))).parts ↔ ∃ g : G, T = {g} := by
  rw [mem_orbitSchurPartition_parts_iff]; refine exists_congr fun g ↦ ?_
  have horb : MulAction.orbit (⊥ : Subgroup (MulAut G)) g = {g} := by
    ext x; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff, Subtype.exists,
      Subgroup.mem_bot]
    exact ⟨fun ⟨_, h, hx⟩ ↦ by subst h; simpa using hx.symm,
      fun h ↦ ⟨1, rfl, by simpa using h.symm⟩⟩
  rw [horb, Finset.coe_eq_singleton]

/-- The Schur subalgebra of the discrete orbit partition `orbitSchurPartition ⊥` is `⊤`. -/
theorem subalgebra_orbitSchurPartition_bot (R : Type*) [CommSemiring R] :
    subalgebra R (orbitSchurPartition (⊥ : Subgroup (MulAut G))) = ⊤ := by
  refine eq_top_iff.mpr fun x _ T hT a ha b hb ↦ ?_
  obtain ⟨g, rfl⟩ := (mem_orbitSchurPartition_bot_parts_iff T).mp hT
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

end OrbitPartition

section ConjugacyPartition

/-- The conjugacy-class Schur partition of a finite group `G`. -/
noncomputable def conjSchurPartition (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    SchurPartition G := orbitSchurPartition (MonoidHom.range (MulAut.conj : G →* MulAut G))

/-- The parts of `SchurRing.conjSchurPartition G` are the conjugacy classes of `G`. -/
theorem mem_conjSchurPartition_parts_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (T : Finset G) :
    T ∈ (conjSchurPartition G).parts ↔ ∃ g : G, (T : Set G) = conjugatesOf g := by
  rw [conjSchurPartition, mem_orbitSchurPartition_parts_iff]
  exact exists_congr fun g ↦ by rw [MulAction.orbit_range_conj_eq_conjugatesOf]

/-- A subgroup `H : Subgroup G` is an $S$-subgroup of `conjSchurPartition G` iff `H` is normal. -/
theorem conj_isSSubgroup_iff_normal {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) : IsSSubgroup (conjSchurPartition G) H ↔ H.Normal := by
  rw [conjSchurPartition, orbit_isSSubgroup_iff]
  refine ⟨fun h ↦ ⟨fun n hn g ↦ ?_⟩, fun ⟨hnorm⟩ φ hφ n hn ↦ ?_⟩
  · exact h (MulAut.conj g) (MonoidHom.mem_range.mpr ⟨g, rfl⟩) n hn
  · obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hφ; exact hnorm n hn g

end ConjugacyPartition

section Witness

private lemma zmodFour_aut_two (φ : MulAut (Multiplicative (ZMod 4))) :
    φ (Multiplicative.ofAdd (2 : ZMod 4)) = Multiplicative.ofAdd (2 : ZMod 4) := by
  let g2 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  have hsq : (φ g2) ^ 2 = 1 := by rw [← map_pow, show g2 ^ 2 = 1 from by decide, map_one]
  exact (by decide : ∀ y : Multiplicative (ZMod 4), y ^ 2 = 1 → y ≠ 1 → y = g2) _ hsq
    (fun h ↦ absurd (φ.injective (h.trans (map_one φ).symm)) (by decide))

private lemma zmodFour_aut_one (φ : MulAut (Multiplicative (ZMod 4))) :
    φ (Multiplicative.ofAdd (1 : ZMod 4)) = Multiplicative.ofAdd (1 : ZMod 4) ∨
      φ (Multiplicative.ofAdd (1 : ZMod 4)) = Multiplicative.ofAdd (3 : ZMod 4) :=
  (by decide : ∀ y : Multiplicative (ZMod 4), y ≠ 1 → y ≠ Multiplicative.ofAdd 2 →
    y = Multiplicative.ofAdd 1 ∨ y = Multiplicative.ofAdd 3) _
    (fun h ↦ absurd (φ.injective (h.trans (map_one φ).symm)) (by decide))
    (fun h ↦ absurd (φ.injective (h.trans (zmodFour_aut_two φ).symm)) (by decide))

private lemma zmodFourOrbit_parts_eq :
    (orbitSchurPartition (⊤ : Subgroup (MulAut (Multiplicative (ZMod 4))))).parts =
      ({{Multiplicative.ofAdd (0 : ZMod 4)}, {Multiplicative.ofAdd (2 : ZMod 4)},
        {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}} :
        Finset (Finset (Multiplicative (ZMod 4)))) := by
  let K : Subgroup (MulAut (Multiplicative (ZMod 4))) := ⊤
  let o : ZMod 4 → Multiplicative (ZMod 4) := Multiplicative.ofAdd
  have horb0 : MulAction.orbit K (o 0) = {o 0} := Set.ext fun x ↦ by
    simpa [MulAction.mem_orbit_iff] using
      ⟨fun ⟨φ, _, hx⟩ ↦ hx ▸ map_one (φ : MulAut _), fun h ↦ ⟨1, trivial, h.symm⟩⟩
  have horb2 : MulAction.orbit K (o 2) = {o 2} := Set.ext fun x ↦ by
    simpa [MulAction.mem_orbit_iff] using
      ⟨fun ⟨φ, _, hx⟩ ↦ hx ▸ zmodFour_aut_two φ, fun h ↦ ⟨1, trivial, h.symm⟩⟩
  have horb1 : MulAction.orbit K (o 1) = {o 1, o 3} := Set.ext fun x ↦ by
    simpa [MulAction.mem_orbit_iff] using ⟨fun ⟨φ, _, hx⟩ ↦ hx ▸ zmodFour_aut_one φ, fun h ↦
      h.elim (fun h1 ↦ ⟨1, trivial, h1.symm⟩)
        (fun h3 ↦ ⟨MulEquiv.inv _, trivial, h3 ▸ by decide⟩)⟩
  have horb3 : MulAction.orbit K (o 3) = {o 1, o 3} :=
    (MulAction.orbit_eq_iff.mpr (by rw [horb1]; simp)).trans horb1
  have hcases : ∀ g : Multiplicative (ZMod 4), g = o 0 ∨ g = o 1 ∨ g = o 2 ∨ g = o 3 := by decide
  ext T; rw [mem_orbitSchurPartition_parts_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hcases g with rfl | rfl | rfl | rfl
    · exact Or.inl (Finset.coe_injective (by simpa [o] using hg.trans horb0))
    · exact Or.inr (Or.inr (Finset.coe_injective
        (by simpa [o, Finset.coe_insert, Finset.coe_singleton] using hg.trans horb1)))
    · exact Or.inr (Or.inl (Finset.coe_injective (by simpa [o] using hg.trans horb2)))
    · exact Or.inr (Or.inr (Finset.coe_injective
        (by simpa [o, Finset.coe_insert, Finset.coe_singleton] using hg.trans horb3)))
  · rcases h with rfl | rfl | rfl
    · exact ⟨o 0, by simpa [o] using horb0.symm⟩
    · exact ⟨o 2, by simpa [o] using horb2.symm⟩
    · exact ⟨o 1, by simpa [o, Finset.coe_insert, Finset.coe_singleton] using horb1.symm⟩

/-- Non-degenerate witness: `orbitSchurPartition ⊤` on `Multiplicative (ZMod 4)` has `3` parts. -/
theorem zmodFourOrbitPartition_card_parts :
    (orbitSchurPartition (⊤ : Subgroup (MulAut (Multiplicative (ZMod 4))))).parts.card = 3 := by
  rw [zmodFourOrbit_parts_eq]; decide

/-- `{1, 3}` is a part of `orbitSchurPartition ⊤` on `Multiplicative (ZMod 4)`. -/
theorem zmodFourOrbitPartition_mem_parts :
    ({Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)} :
      Finset (Multiplicative (ZMod 4))) ∈
      (orbitSchurPartition (⊤ : Subgroup (MulAut (Multiplicative (ZMod 4))))).parts := by
  rw [zmodFourOrbit_parts_eq]; decide

/-- The subgroup generated by `2` in `Multiplicative (ZMod 4)` is an $S$-subgroup. -/
theorem zmodFourOrbitPartition_isSSubgroup :
    IsSSubgroup (orbitSchurPartition (⊤ : Subgroup (MulAut (Multiplicative (ZMod 4)))))
      (Subgroup.closure ({Multiplicative.ofAdd (2 : ZMod 4)} :
        Set (Multiplicative (ZMod 4)))) := by
  refine orbit_isSSubgroup_closure _ fun φ _ x hx ↦ ?_
  rw [Set.mem_singleton_iff] at hx ⊢; exact hx ▸ zmodFour_aut_two φ

/-- Explicit structure constant in `Multiplicative (ZMod 4)`: `p_{{1,3},{1,3}}^{{2}} = 2`. -/
theorem zmodFourOrbitPartition_structureConst :
    structureConst (orbitSchurPartition (⊤ : Subgroup (MulAut (Multiplicative (ZMod 4)))))
      {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}
      {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}
      {Multiplicative.ofAdd (2 : ZMod 4)} = 2 := by
  have h2 : ({Multiplicative.ofAdd (2 : ZMod 4)} : Finset (Multiplicative (ZMod 4))) ∈
      (orbitSchurPartition (⊤ : Subgroup (MulAut (Multiplicative (ZMod 4))))).parts := by
    rw [zmodFourOrbit_parts_eq]; decide
  rw [structureConst_eq_card_filter _ zmodFourOrbitPartition_mem_parts
    zmodFourOrbitPartition_mem_parts h2 (Finset.mem_singleton_self _)]
  decide

end Witness

end SchurRing
