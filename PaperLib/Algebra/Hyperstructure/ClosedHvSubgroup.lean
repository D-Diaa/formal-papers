/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.CanonicalHypergroup.Defs
public import PaperLib.Algebra.Hyperstructure.HvGroup

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Closed $H_v$-Subgroups, Commutative $H_v$-Groups, and Separation Witnesses

This module complements `PaperLib.Algebra.Hyperstructure.HvGroup` and
`PaperLib.Algebra.Group.CanonicalHypergroup.Defs` with the theory of closed $H_v$-subgroups,
commutative $H_v$-groups, restricted hyperoperations, multiplicative $H_v$-group typeclasses, and
finite separation witnesses on `Fin 3`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Hyperop.IsSemihypergroup`: predicate for a total, associative binary hyperoperation.
- `Hyperop.IsCommHvGroup`: predicate for a commutative $H_v$-group hyperoperation.
- `Hyperop.IsHvSubgroup`: predicate for a closed $H_v$-subgroup (nonempty subset closed under
  `hop`).
- `Hyperop.restrictHop`: restricted binary hyperoperation on a subtype `↥K`.
- `Hyperop.IsReproductiveHvSubgroup`: predicate for a closed $H_v$-subgroup satisfying internal
  two-sided reproduction `a ∘ K = K = K ∘ a`.
- `Hyperop.HvGroup`, `Hyperop.CommHvGroup`: multiplicative $H_v$-group and commutative $H_v$-group
  typeclasses extending `Hypergroupoid`, with `Hyperop.HvGroup.toAddHvGroup`.
- `Hyperop.HvSubgroup`: `SetLike` structure of bundled closed $H_v$-subgroups with
  `Hyperop.HvSubgroup.ofIsHvSubgroup`, `Hyperop.HvSubgroup.toAddHvSubgroup`, and
  `Hyperop.HvSubgroup.toHvGroup`.

## Main results

- `Hyperop.IsMartyHypergroup.isSemihypergroup`, `Hyperop.IsWeakAssoc.hopSet_inter_nonempty`:
  semihypergroup inclusion for Marty hypergroups and setwise weak associativity.
- `Hyperop.isHvSubgroup_iff_nonempty_subset`, `Hyperop.IsHvSubgroup.hopSet_subset`,
  `Hyperop.isHvSubgroup_univ`, `Hyperop.IsHvSubgroup.inter`,
  `Hyperop.IsHvSubgroup.image_of_isGoodHom`, `Hyperop.IsHvSubgroup.preimage_of_isGoodHom`:
  closure, intersection, and good-homomorphism image/preimage calculus for closed $H_v$-subgroups.
- `Hyperop.IsHvSubgroup.isTotal_restrict`, `Hyperop.IsHvSubgroup.isWeakAssoc_restrict`,
  `Hyperop.IsComm.restrictHop`, `Hyperop.IsReproductiveHvSubgroup.isSubhypergroup`,
  `Hyperop.isReproductiveHvSubgroup_iff_isSubhypergroup`,
  `Hyperop.IsReproductiveHvSubgroup.isHvGroup_restrict`: restricted hyperoperation inheritance and
  induced $H_v$-group structure on reproductive $H_v$-subgroups.
- `Hyperop.instHvGroupOfMartyHypergroup`: canonical `HvGroup` instance on every `MartyHypergroup`.
- `Hyperop.exists_isHvGroup_not_isAssoc`, `Hyperop.exists_isHvGroup_not_isComm`,
  `Hyperop.exists_isHvSubgroup_not_reproductive`: strict finite separation witnesses on `Fin 3`.

## References

- Thomas Vougiouklis, *$H_v$-groups defined on the same set*, Discrete Mathematics 155 (1996),
  no. 1–3, 259–265, doi:10.1016/0012-365x(94)00390-5.
- Piergiulio Corsini and Violeta Leoreanu, *Applications of Hyperstructure Theory*, Advances in
  Mathematics, vol. 5, Springer, 2003, doi:10.1007/978-1-4757-3714-1.
- Bijan Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  doi:10.1142/8593.

## Tags

hyperstructure, Hv-group, closed Hv-subgroup, reproductive subhypergroup, weak associativity
-/

public section

namespace Hyperop

section PredicatesAndSubgroups
variable {H H' : Type*}

/-- A semihypergroup hyperoperation is a total, associative binary hyperoperation. -/
@[expose] def IsSemihypergroup (hop : H → H → Set H) : Prop := IsTotal hop ∧ IsAssoc hop

/-- Definitional unfolding of `Hyperop.IsSemihypergroup`. -/
lemma isSemihypergroup_def (hop : H → H → Set H) :
    IsSemihypergroup hop = (IsTotal hop ∧ IsAssoc hop) := rfl

/-- Characterization of `Hyperop.IsSemihypergroup`. -/
@[grind =] lemma isSemihypergroup_iff {hop : H → H → Set H} :
    IsSemihypergroup hop ↔ IsTotal hop ∧ IsAssoc hop := Iff.rfl

/-- Every Marty hypergroup hyperoperation is a semihypergroup hyperoperation. -/
theorem IsMartyHypergroup.isSemihypergroup {hop : H → H → Set H} (h : IsMartyHypergroup hop) :
    IsSemihypergroup hop := ⟨h.1, h.2.1⟩

/-- Weak associativity lifts to nonempty subsets `A, B, C : Set H`:
`A ∘ (B ∘ C) ∩ (A ∘ B) ∘ C` is nonempty. -/
theorem IsWeakAssoc.hopSet_inter_nonempty {hop : H → H → Set H} (hw : IsWeakAssoc hop)
    {A B C : Set H} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (hopSet hop A (hopSet hop B C) ∩ hopSet hop (hopSet hop A B) C).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  rcases hC with ⟨c, hc⟩
  obtain ⟨z, hzL, hzR⟩ := hw a b c
  rcases mem_hopLeft_iff.mp hzL with ⟨v, hv, hzv⟩
  rcases mem_hopRight_iff.mp hzR with ⟨u, hu, hzu⟩
  refine ⟨z, mem_hopSet_iff.mpr ⟨a, ha, v, mem_hopSet_iff.mpr ⟨b, hb, c, hc, hv⟩, hzv⟩,
    mem_hopSet_iff.mpr ⟨u, mem_hopSet_iff.mpr ⟨a, ha, b, hb, hu⟩, c, hc, hzu⟩⟩

/-- A commutative (abelian) $H_v$-group hyperoperation is an $H_v$-group hyperoperation that is
also commutative. -/
@[expose] def IsCommHvGroup (hop : H → H → Set H) : Prop := IsHvGroup hop ∧ IsComm hop

/-- Definitional unfolding of `Hyperop.IsCommHvGroup`. -/
lemma isCommHvGroup_def (hop : H → H → Set H) :
    IsCommHvGroup hop = (IsHvGroup hop ∧ IsComm hop) := rfl

/-- Characterization of `Hyperop.IsCommHvGroup`. -/
@[grind =] lemma isCommHvGroup_iff {hop : H → H → Set H} :
    IsCommHvGroup hop ↔ IsHvGroup hop ∧ IsComm hop := Iff.rfl

/-- Extract `IsHvGroup` from `IsCommHvGroup`. -/
theorem IsCommHvGroup.isHvGroup {hop : H → H → Set H} (h : IsCommHvGroup hop) :
    IsHvGroup hop := h.1

/-- Extract `IsComm` from `IsCommHvGroup`. -/
theorem IsCommHvGroup.isComm {hop : H → H → Set H} (h : IsCommHvGroup hop) :
    IsComm hop := h.2

/-- A closed $H_v$-subgroup of `(H, hop)` is a nonempty subset `K ⊆ H` closed under `hop`
(`∀ a ∈ K, ∀ b ∈ K, hop a b ⊆ K`). -/
@[expose] def IsHvSubgroup (hop : H → H → Set H) (K : Set H) : Prop :=
  K.Nonempty ∧ ∀ a ∈ K, ∀ b ∈ K, hop a b ⊆ K

/-- Definitional unfolding of `Hyperop.IsHvSubgroup`. -/
lemma isHvSubgroup_def (hop : H → H → Set H) (K : Set H) :
    IsHvSubgroup hop K = (K.Nonempty ∧ ∀ a ∈ K, ∀ b ∈ K, hop a b ⊆ K) := rfl

/-- Characterization of `Hyperop.IsHvSubgroup`. -/
@[grind =] lemma isHvSubgroup_iff {hop : H → H → Set H} {K : Set H} :
    IsHvSubgroup hop K ↔ K.Nonempty ∧ ∀ a ∈ K, ∀ b ∈ K, hop a b ⊆ K := Iff.rfl

/-- A closed $H_v$-subgroup is nonempty. -/
theorem IsHvSubgroup.nonempty {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K) :
    K.Nonempty := hK.1

/-- A closed $H_v$-subgroup is closed under `hop`. -/
theorem IsHvSubgroup.hop_subset {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K)
    {a b : H} (ha : a ∈ K) (hb : b ∈ K) : hop a b ⊆ K := hK.2 a ha b hb

/-- Every reproductive subhypergroup `IsSubhypergroup hop K` is a closed $H_v$-subgroup. -/
theorem IsSubhypergroup.isHvSubgroup {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) : IsHvSubgroup hop K :=
  ⟨hK.nonempty, fun _ ha _ hb ↦ hK.hop_subset ha hb⟩

/-- When `hop` is total, `IsHvSubgroup hop K` is equivalent to `K.Nonempty` together with
`(hop a b).Nonempty ∧ hop a b ⊆ K` for all `a, b ∈ K`. -/
theorem isHvSubgroup_iff_nonempty_subset {hop : H → H → Set H} (htot : IsTotal hop)
    {K : Set H} :
    IsHvSubgroup hop K ↔ K.Nonempty ∧ ∀ a ∈ K, ∀ b ∈ K, (hop a b).Nonempty ∧ hop a b ⊆ K :=
  ⟨fun ⟨hne, hcl⟩ ↦ ⟨hne, fun a ha b hb ↦ ⟨htot a b, hcl a ha b hb⟩⟩,
    fun ⟨hne, hcl⟩ ↦ ⟨hne, fun a ha b hb ↦ (hcl a ha b hb).2⟩⟩

/-- Setwise closure of a closed $H_v$-subgroup: `hopSet hop A B ⊆ K` whenever `A ⊆ K` and
`B ⊆ K`. -/
theorem IsHvSubgroup.hopSet_subset {hop : H → H → Set H} {K : Set H} (hK : IsHvSubgroup hop K)
    {A B : Set H} (hA : A ⊆ K) (hB : B ⊆ K) : hopSet hop A B ⊆ K := fun _ hz ↦ by
  rcases mem_hopSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
  exact hK.2 a (hA ha) b (hB hb) hzab

/-- The whole carrier `Set.univ` is a closed $H_v$-subgroup whenever `H` is nonempty. -/
theorem isHvSubgroup_univ (hop : H → H → Set H) [Nonempty H] :
    IsHvSubgroup hop Set.univ :=
  ⟨Set.univ_nonempty, fun _ _ _ _ ↦ Set.subset_univ _⟩

/-- Binary intersection of two closed $H_v$-subgroups is a closed $H_v$-subgroup whenever
nonempty. -/
theorem IsHvSubgroup.inter {hop : H → H → Set H} {K₁ K₂ : Set H}
    (h₁ : IsHvSubgroup hop K₁) (h₂ : IsHvSubgroup hop K₂) (hne : (K₁ ∩ K₂).Nonempty) :
    IsHvSubgroup hop (K₁ ∩ K₂) :=
  ⟨hne, fun _ ha _ hb _ hz ↦ ⟨h₁.2 _ ha.1 _ hb.1 hz, h₂.2 _ ha.2 _ hb.2 hz⟩⟩

/-- Direct image of a closed $H_v$-subgroup under a good homomorphism is a closed
$H_v$-subgroup. -/
theorem IsHvSubgroup.image_of_isGoodHom {hop : H → H → Set H} {hop' : H' → H' → Set H'}
    {f : H → H'} (hf : IsGoodHom hop hop' f) {K : Set H} (hK : IsHvSubgroup hop K) :
    IsHvSubgroup hop' (f '' K) := by
  refine ⟨hK.1.image f, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ y hy
  rw [← hf a b] at hy
  rcases hy with ⟨z, hz, rfl⟩
  exact ⟨z, hK.2 a ha b hb hz, rfl⟩

/-- Preimage of a closed $H_v$-subgroup under a good homomorphism is a closed $H_v$-subgroup
whenever nonempty. -/
theorem IsHvSubgroup.preimage_of_isGoodHom {hop : H → H → Set H} {hop' : H' → H' → Set H'}
    {f : H → H'} (hf : IsGoodHom hop hop' f) {K' : Set H'} (hK' : IsHvSubgroup hop' K')
    (hne : (f ⁻¹' K').Nonempty) :
    IsHvSubgroup hop (f ⁻¹' K') := by
  refine ⟨hne, fun a ha b hb z hz ↦ ?_⟩
  change f z ∈ K'
  apply hK'.2 (f a) ha (f b) hb
  rw [← hf a b]
  exact ⟨z, hz, rfl⟩

/-- Restricted binary hyperoperation on a subtype `↥K`. -/
@[expose] def restrictHop (hop : H → H → Set H) (K : Set H) (x y : K) : Set K :=
  {z : K | (z : H) ∈ hop x.1 y.1}

/-- Definitional unfolding of `Hyperop.restrictHop`. -/
lemma restrictHop_def (hop : H → H → Set H) (K : Set H) (x y : K) :
    restrictHop hop K x y = {z : K | (z : H) ∈ hop x.1 y.1} := rfl

/-- Membership characterization for `Hyperop.restrictHop`. -/
@[simp, grind =] lemma mem_restrictHop_iff {hop : H → H → Set H} {K : Set H} {x y z : K} :
    z ∈ restrictHop hop K x y ↔ (z : H) ∈ hop x.1 y.1 := Iff.rfl

/-- If `hop` is total and `K` is a closed $H_v$-subgroup, then `restrictHop hop K` is total. -/
theorem IsHvSubgroup.isTotal_restrict {hop : H → H → Set H} (htot : IsTotal hop)
    {K : Set H} (hK : IsHvSubgroup hop K) : IsTotal (restrictHop hop K) := fun x y ↦ by
  obtain ⟨z, hz⟩ := htot x.1 y.1
  exact ⟨⟨z, hK.2 x.1 x.2 y.1 y.2 hz⟩, hz⟩

/-- If `hop` is weakly associative and `K` is a closed $H_v$-subgroup, then `restrictHop hop K`
is weakly associative on `↥K`. -/
theorem IsHvSubgroup.isWeakAssoc_restrict {hop : H → H → Set H} (hw : IsWeakAssoc hop)
    {K : Set H} (hK : IsHvSubgroup hop K) : IsWeakAssoc (restrictHop hop K) := fun a b c ↦ by
  obtain ⟨z, hzL, hzR⟩ := hw a.1 b.1 c.1
  rcases mem_hopLeft_iff.mp hzL with ⟨v, hv, hzv⟩
  rcases mem_hopRight_iff.mp hzR with ⟨u, hu, hzu⟩
  have hvK : v ∈ K := hK.2 b.1 b.2 c.1 c.2 hv
  have hzK : z ∈ K := hK.2 a.1 a.2 v hvK hzv
  have huK : u ∈ K := hK.2 a.1 a.2 b.1 b.2 hu
  exact ⟨⟨z, hzK⟩, mem_hopLeft_iff.mpr ⟨⟨v, hvK⟩, hv, hzv⟩,
    mem_hopRight_iff.mpr ⟨⟨u, huK⟩, hu, hzu⟩⟩

/-- If `hop` is commutative and `K` is a subset, then `restrictHop hop K` is commutative. -/
theorem IsComm.restrictHop {hop : H → H → Set H} (hc : IsComm hop) (K : Set H) :
    IsComm (restrictHop hop K) := fun x y ↦ by
  ext z
  simp only [mem_restrictHop_iff]
  rw [hc x.1 y.1]

/-- A reproductive $H_v$-subgroup of `(H, hop)` is a closed $H_v$-subgroup `K` satisfying
`a ∘ K = K = K ∘ a` for every `a ∈ K`. -/
@[expose] def IsReproductiveHvSubgroup (hop : H → H → Set H) (K : Set H) : Prop :=
  IsHvSubgroup hop K ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K

/-- Definitional unfolding of `Hyperop.IsReproductiveHvSubgroup`. -/
lemma isReproductiveHvSubgroup_def (hop : H → H → Set H) (K : Set H) :
    IsReproductiveHvSubgroup hop K =
      (IsHvSubgroup hop K ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K) := rfl

/-- Characterization of `Hyperop.IsReproductiveHvSubgroup`. -/
@[grind =] lemma isReproductiveHvSubgroup_iff {hop : H → H → Set H} {K : Set H} :
    IsReproductiveHvSubgroup hop K ↔
      IsHvSubgroup hop K ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K := Iff.rfl

/-- Every reproductive $H_v$-subgroup satisfies `Hyperop.IsSubhypergroup`. -/
theorem IsReproductiveHvSubgroup.isSubhypergroup {hop : H → H → Set H} {K : Set H}
    (hK : IsReproductiveHvSubgroup hop K) : IsSubhypergroup hop K :=
  ⟨hK.1.1, hK.2⟩

/-- Equivalence between `IsReproductiveHvSubgroup` and `IsSubhypergroup`. -/
theorem isReproductiveHvSubgroup_iff_isSubhypergroup {hop : H → H → Set H} {K : Set H} :
    IsReproductiveHvSubgroup hop K ↔ IsSubhypergroup hop K :=
  ⟨IsReproductiveHvSubgroup.isSubhypergroup, fun h ↦ ⟨h.isHvSubgroup, h.2⟩⟩

/-- Every reproductive $H_v$-subgroup `K` of an $H_v$-group forms an $H_v$-group on `↥K`
under the restricted hyperoperation `restrictHop hop K`. -/
theorem IsReproductiveHvSubgroup.isHvGroup_restrict {hop : H → H → Set H}
    (htot : IsTotal hop) (hw : IsWeakAssoc hop) {K : Set H}
    (hK : IsReproductiveHvSubgroup hop K) : IsHvGroup (restrictHop hop K) := by
  refine ⟨hK.1.isTotal_restrict htot, hK.1.isWeakAssoc_restrict hw, fun a ↦ ⟨?_, ?_⟩⟩
  · ext b
    simp only [mem_hopLeft_iff, Set.mem_univ, iff_true, mem_restrictHop_iff]
    have hb : b.1 ∈ hopLeft hop a.1 K := (hK.2 a.1 a.2).1.symm ▸ b.2
    rcases mem_hopLeft_iff.mp hb with ⟨u, hu, hbu⟩
    exact ⟨⟨u, hu⟩, trivial, hbu⟩
  · ext b
    simp only [mem_hopRight_iff, Set.mem_univ, iff_true, mem_restrictHop_iff]
    have hb : b.1 ∈ hopRight hop K a.1 := (hK.2 a.1 a.2).2.symm ▸ b.2
    rcases mem_hopRight_iff.mp hb with ⟨v, hv, hbv⟩
    exact ⟨⟨v, hv⟩, trivial, hbv⟩

end PredicatesAndSubgroups

/-! ### Section 2: Bundled `HvGroup`, `CommHvGroup`, and `HvSubgroup` on `Hypergroupoid` -/

/-- A Vougiouklis $H_v$-group extending `Hypergroupoid`: a carrier `H` with a nonempty, weakly
associative, two-sided reproductive binary hyperoperation `Hypergroupoid.hop`. -/
class HvGroup (H : Type*) extends Hypergroupoid H where
  /-- Weak associativity `a ∘ (b ∘ c) ∩ (a ∘ b) ∘ c ≠ ∅` for all `a, b, c : H`. -/
  hop_weak_assoc : ∀ a b c : H,
    (hopLeft hop a (hop b c) ∩ hopRight hop (hop a b) c).Nonempty
  /-- Left reproductivity `a ∘ H = H`. -/
  reprod_left : ∀ a : H, hopLeft hop a Set.univ = Set.univ
  /-- Right reproductivity `H ∘ a = H`. -/
  reprod_right : ∀ a : H, hopRight hop Set.univ a = Set.univ

/-- A commutative (abelian) $H_v$-group extending `HvGroup`: an $H_v$-group whose hyperoperation
satisfies `x ∘ y = y ∘ x`. -/
class CommHvGroup (H : Type*) extends HvGroup H where
  /-- Commutativity `x ∘ y = y ∘ x` of the hyperoperation. -/
  hop_comm : ∀ x y : H, hop x y = hop y x

/-- Every `MartyHypergroup` (from `CanonicalHypergroup.Defs`) is canonically an `HvGroup`. -/
instance (priority := 100) instHvGroupOfMartyHypergroup (H : Type*) [MartyHypergroup H] :
    HvGroup H where
  toHypergroupoid := ‹MartyHypergroup H›.toHypergroupoid
  hop_weak_assoc :=
    IsTotal.isWeakAssoc_of_isAssoc (Hypergroupoid.isTotal H) (Semihypergroup.isAssoc H)
  reprod_left := MartyHypergroup.hopLeft_univ
  reprod_right := MartyHypergroup.hopRight_univ

namespace HvGroup
section API
variable (H : Type*) [HvGroup H]

/-- Every `HvGroup` satisfies `Hyperop.IsWeakAssoc` on `Hypergroupoid.hop`. -/
theorem isWeakAssoc : IsWeakAssoc (Hypergroupoid.hop (H := H)) :=
  HvGroup.hop_weak_assoc

/-- Every `HvGroup` satisfies `Hyperop.IsReproductive` on `Hypergroupoid.hop`. -/
theorem isReproductive : IsReproductive (Hypergroupoid.hop (H := H)) :=
  fun a ↦ ⟨HvGroup.reprod_left a, HvGroup.reprod_right a⟩

/-- Every `HvGroup` satisfies `Hyperop.IsHvGroup` on `Hypergroupoid.hop`. -/
theorem isHvGroup : IsHvGroup (Hypergroupoid.hop (H := H)) :=
  ⟨Hypergroupoid.hop_nonempty, HvGroup.hop_weak_assoc,
    fun a ↦ ⟨HvGroup.reprod_left a, HvGroup.reprod_right a⟩⟩

end API

/-- Additive `AddHvGroup` view of any `HvGroup H`. -/
@[expose, reducible] def toAddHvGroup (H : Type*) [HvGroup H] : AddHvGroup H where
  hadd := Hypergroupoid.hop
  hadd_nonempty := Hypergroupoid.hop_nonempty
  hadd_weakAssoc := HvGroup.hop_weak_assoc
  reprod_left := HvGroup.reprod_left
  reprod_right := HvGroup.reprod_right

end HvGroup

namespace CommHvGroup
variable (H : Type*) [CommHvGroup H]

/-- Every `CommHvGroup` satisfies `Hyperop.IsComm` on `Hypergroupoid.hop`. -/
theorem isComm : IsComm (Hypergroupoid.hop (H := H)) :=
  CommHvGroup.hop_comm

/-- Every `CommHvGroup` satisfies `Hyperop.IsCommHvGroup` on `Hypergroupoid.hop`. -/
theorem isCommHvGroup : IsCommHvGroup (Hypergroupoid.hop (H := H)) :=
  ⟨HvGroup.isHvGroup H, CommHvGroup.hop_comm⟩

end CommHvGroup

/-- A bundled closed $H_v$-subgroup of `(H, Hypergroupoid.hop)`: a nonempty subset closed under
`Hypergroupoid.hop`. -/
@[ext] structure HvSubgroup (H : Type*) [Hypergroupoid H] where
  /-- Underlying subset of elements of `H`. -/
  carrier : Set H
  /-- Nonemptiness of the underlying subset. -/
  nonempty' : carrier.Nonempty
  /-- Closure under binary hypermultiplication `a ∘ b ⊆ carrier`. -/
  hop_subset' : ∀ {a b : H}, a ∈ carrier → b ∈ carrier → Hypergroupoid.hop a b ⊆ carrier

namespace HvSubgroup

section Basic
variable {H : Type*} [Hypergroupoid H] {K K₁ K₂ : HvSubgroup H} {x : H}

/-- `SetLike` coercion from `HvSubgroup H` to `Set H`. -/
instance instSetLike : SetLike (HvSubgroup H) H where
  coe := HvSubgroup.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

/-- Partial order on `HvSubgroup H` by subset inclusion. -/
instance instPartialOrder : PartialOrder (HvSubgroup H) := PartialOrder.ofSetLike _

/-- Membership in `K.carrier` equals membership in `K`. -/
@[simp, grind =] theorem mem_carrier : x ∈ K.carrier ↔ x ∈ K := Iff.rfl

/-- Coercion to `Set H` is injective on `HvSubgroup H`. -/
theorem coe_eq_coe : (K₁ : Set H) = K₂ ↔ K₁ = K₂ := SetLike.coe_set_eq

/-- Every closed $H_v$-subgroup is nonempty. -/
theorem nonempty (K : HvSubgroup H) : (K : Set H).Nonempty := K.nonempty'

/-- Every `HvSubgroup H` is nonempty as a subtype. -/
instance instNonempty (K : HvSubgroup H) : Nonempty K := K.nonempty.to_subtype

/-- Every closed $H_v$-subgroup is closed under `Hypergroupoid.hop`. -/
theorem hop_subset (K : HvSubgroup H) {a b : H} (ha : a ∈ K) (hb : b ∈ K) :
    Hypergroupoid.hop a b ⊆ (K : Set H) := K.hop_subset' ha hb

/-- Every `HvSubgroup H` satisfies `Hyperop.IsHvSubgroup` on its carrier. -/
theorem isHvSubgroup (K : HvSubgroup H) :
    IsHvSubgroup Hypergroupoid.hop (K : Set H) :=
  ⟨K.nonempty, fun _ ha _ hb ↦ K.hop_subset ha hb⟩

/-- Every `HvSubgroup H` satisfies `Hypergroupoid.IsSubsemihypergroup` on its carrier. -/
theorem isSubsemihypergroup (K : HvSubgroup H) :
    Hypergroupoid.IsSubsemihypergroup (K : Set H) :=
  fun _ ha _ hb ↦ K.hop_subset ha hb

/-- Construct an `HvSubgroup H` from a subset `K` satisfying `Hyperop.IsHvSubgroup`. -/
@[expose] def ofIsHvSubgroup (K : Set H) (hK : IsHvSubgroup Hypergroupoid.hop K) :
    HvSubgroup H where
  carrier := K
  nonempty' := hK.1
  hop_subset' ha hb := hK.2 _ ha _ hb

/-- Coercion of `HvSubgroup.ofIsHvSubgroup K hK` recovers `K`. -/
@[simp] theorem coe_ofIsHvSubgroup (K : Set H)
    (hK : IsHvSubgroup Hypergroupoid.hop K) :
    (ofIsHvSubgroup K hK : Set H) = K := rfl

/-- Membership in `HvSubgroup.ofIsHvSubgroup K hK` agrees with membership in `K`. -/
@[simp, grind =] theorem mem_ofIsHvSubgroup {K : Set H}
    {hK : IsHvSubgroup Hypergroupoid.hop K} {x : H} :
    x ∈ ofIsHvSubgroup K hK ↔ x ∈ K := Iff.rfl

/-- Restricted `Hypergroupoid` structure on any closed $H_v$-subgroup `K : HvSubgroup H`. -/
instance instHypergroupoid (K : HvSubgroup H) : Hypergroupoid K where
  hop := restrictHop Hypergroupoid.hop (K : Set H)
  hop_nonempty := K.isHvSubgroup.isTotal_restrict Hypergroupoid.hop_nonempty

/-- Definitional formula for restricted hyperoperation on `K : HvSubgroup H`. -/
lemma hop_def (K : HvSubgroup H) (x y : K) :
    Hypergroupoid.hop x y = restrictHop Hypergroupoid.hop (K : Set H) x y := rfl

/-- Membership characterization for restricted hyperoperation on `K : HvSubgroup H`. -/
@[simp, grind =] theorem mem_hop_iff {K : HvSubgroup H} {x y z : K} :
    z ∈ Hypergroupoid.hop x y ↔ (z : H) ∈ Hypergroupoid.hop (x : H) (y : H) := Iff.rfl

end Basic

/-- View a reproductive `HvSubgroup H` as an `AddHvSubgroup H` under `HvGroup.toAddHvGroup H`. -/
@[expose] def toAddHvSubgroup {H : Type*} [HvGroup H] (K : HvSubgroup H)
    (hrep : IsReproductiveHvSubgroup Hypergroupoid.hop (K : Set H)) :
    @AddHvSubgroup H (HvGroup.toAddHvGroup H).toHyperAdd :=
  let _ : HyperAdd H := (HvGroup.toAddHvGroup H).toHyperAdd
  @AddHvSubgroup.ofIsAddSubhypergroup H _ (K : Set H)
    ((isAddSubhypergroup_def (H := H) (K : Set H)).mpr hrep.isSubhypergroup)

/-- The improper top $H_v$-subgroup `⊤ = Set.univ` of any nonempty `Hypergroupoid H`. -/
instance instTop {H : Type*} [Hypergroupoid H] [Nonempty H] : Top (HvSubgroup H) where
  top := ofIsHvSubgroup Set.univ (isHvSubgroup_univ Hypergroupoid.hop)

/-- The underlying set of the improper top $H_v$-subgroup `⊤` is `Set.univ`. -/
@[simp] theorem coe_top {H : Type*} [Hypergroupoid H] [Nonempty H] :
    ((⊤ : HvSubgroup H) : Set H) = Set.univ := rfl

/-- Every element of a nonempty `Hypergroupoid H` belongs to `⊤`. -/
@[simp] theorem mem_top {H : Type*} [Hypergroupoid H] [Nonempty H] (x : H) :
    x ∈ (⊤ : HvSubgroup H) := trivial

/-- Every reproductive `HvSubgroup H` of an `HvGroup H` inherits a bundled `HvGroup` structure. -/
@[expose, instance_reducible] def toHvGroup {H : Type*} [HvGroup H] (K : HvSubgroup H)
    (hrep : IsReproductiveHvSubgroup Hypergroupoid.hop (K : Set H)) :
    HvGroup K where
  toHypergroupoid := K.instHypergroupoid
  hop_weak_assoc :=
    (hrep.isHvGroup_restrict Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.1
  reprod_left a :=
    ((hrep.isHvGroup_restrict Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.2 a).1
  reprod_right a :=
    ((hrep.isHvGroup_restrict Hypergroupoid.hop_nonempty HvGroup.hop_weak_assoc).2.2 a).2

end HvSubgroup

/-! ### Section 3: Nontrivial Finite Separation Witnesses -/

private lemma reprod_of_fin3_mem (op : Fin 3 → Fin 3 → Set (Fin 3))
    (hL : ∀ a x : Fin 3, x ∈ op a 0 ∨ x ∈ op a 1 ∨ x ∈ op a 2)
    (hR : ∀ a x : Fin 3, x ∈ op 0 a ∨ x ∈ op 1 a ∨ x ∈ op 2 a) (a : Fin 3) :
    hopLeft op a Set.univ = Set.univ ∧ hopRight op Set.univ a = Set.univ := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rcases hL a x with h | h | h
    · exact mem_hopLeft_iff.mpr ⟨0, trivial, h⟩
    · exact mem_hopLeft_iff.mpr ⟨1, trivial, h⟩
    · exact mem_hopLeft_iff.mpr ⟨2, trivial, h⟩
  · rcases hR a x with h | h | h
    · exact mem_hopRight_iff.mpr ⟨0, trivial, h⟩
    · exact mem_hopRight_iff.mpr ⟨1, trivial, h⟩
    · exact mem_hopRight_iff.mpr ⟨2, trivial, h⟩

private def nonAssocHvOp (a b : Fin 3) : Set (Fin 3) :=
  if a = 0 ∧ b = 0 then {0, 1}
  else if a = 2 ∧ b = 0 then {2}
  else if a = 0 ∧ b = 2 then {2}
  else {0, 1, 2}

private lemma nonAssocHvOp_comm (a b : Fin 3) : nonAssocHvOp a b = nonAssocHvOp b a := by
  fin_cases a <;> fin_cases b <;> simp [nonAssocHvOp, Set.pair_comm]

private lemma nonAssocHvOp_total (a b : Fin 3) : (nonAssocHvOp a b).Nonempty := by
  fin_cases a <;> fin_cases b <;> simp [nonAssocHvOp]

private lemma nonAssocHvOp_weak_assoc (a b c : Fin 3) :
    (hopLeft nonAssocHvOp a (nonAssocHvOp b c) ∩
      hopRight nonAssocHvOp (nonAssocHvOp a b) c).Nonempty := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [nonAssocHvOp, hopLeft_def, hopRight_def]

private lemma nonAssocHvOp_reprod (a : Fin 3) :
    hopLeft nonAssocHvOp a Set.univ = Set.univ ∧
      hopRight nonAssocHvOp Set.univ a = Set.univ :=
  reprod_of_fin3_mem nonAssocHvOp
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonAssocHvOp])
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonAssocHvOp]) a

/-- Nontrivial commutative $H_v$-group witness that is not associative: on `Fin 3`, there exists a
commutative $H_v$-group hyperoperation failing associativity at `(0, 0, 2)`. -/
theorem exists_isHvGroup_not_isAssoc :
    ∃ op : Fin 3 → Fin 3 → Set (Fin 3), IsCommHvGroup op ∧ ¬ IsAssoc op := by
  refine ⟨nonAssocHvOp,
    ⟨⟨nonAssocHvOp_total, nonAssocHvOp_weak_assoc, nonAssocHvOp_reprod⟩, nonAssocHvOp_comm⟩, ?_⟩
  intro hass
  have h0 : (0 : Fin 3) ∈ hopRight nonAssocHvOp (nonAssocHvOp 0 0) 2 :=
    mem_hopRight_iff.mpr ⟨1, by simp [nonAssocHvOp], by simp [nonAssocHvOp]⟩
  rw [hass 0 0 2, mem_hopLeft_iff] at h0
  rcases h0 with ⟨v, hv, h0v⟩
  fin_cases v <;> simp [nonAssocHvOp] at hv h0v

private def nonCommHvOp (a b : Fin 3) : Set (Fin 3) :=
  if a = 0 ∧ b = 1 then {0}
  else {0, 1, 2}

private lemma nonCommHvOp_total (a b : Fin 3) : (nonCommHvOp a b).Nonempty := by
  fin_cases a <;> fin_cases b <;> simp [nonCommHvOp]

private lemma nonCommHvOp_weak_assoc (a b c : Fin 3) :
    (hopLeft nonCommHvOp a (nonCommHvOp b c) ∩
      hopRight nonCommHvOp (nonCommHvOp a b) c).Nonempty := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [nonCommHvOp, hopLeft_def, hopRight_def]

private lemma nonCommHvOp_reprod (a : Fin 3) :
    hopLeft nonCommHvOp a Set.univ = Set.univ ∧
      hopRight nonCommHvOp Set.univ a = Set.univ :=
  reprod_of_fin3_mem nonCommHvOp
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonCommHvOp])
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonCommHvOp]) a

/-- Nontrivial non-commutative $H_v$-group witness: on `Fin 3`, there exists an $H_v$-group
hyperoperation with `op 0 1 ≠ op 1 0`. -/
theorem exists_isHvGroup_not_isComm :
    ∃ op : Fin 3 → Fin 3 → Set (Fin 3), IsHvGroup op ∧ ¬ IsComm op := by
  refine ⟨nonCommHvOp, ⟨nonCommHvOp_total, nonCommHvOp_weak_assoc, nonCommHvOp_reprod⟩, ?_⟩
  intro hcomm
  have hmem : (1 : Fin 3) ∈ nonCommHvOp 1 0 := by simp [nonCommHvOp]
  rw [← hcomm 0 1] at hmem
  simp [nonCommHvOp] at hmem

private def nonReprodSubOp (a b : Fin 3) : Set (Fin 3) :=
  if a = 2 ∨ b = 2 then {0, 1, 2} else {0}

private lemma nonReprodSubOp_total (a b : Fin 3) : (nonReprodSubOp a b).Nonempty := by
  fin_cases a <;> fin_cases b <;> simp [nonReprodSubOp]

private lemma nonReprodSubOp_assoc (a b c : Fin 3) :
    hopRight nonReprodSubOp (nonReprodSubOp a b) c =
      hopLeft nonReprodSubOp a (nonReprodSubOp b c) := by
  ext z
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases z <;>
    simp [nonReprodSubOp, hopRight_def, hopLeft_def]

private lemma nonReprodSubOp_reprod (a : Fin 3) :
    hopLeft nonReprodSubOp a Set.univ = Set.univ ∧
      hopRight nonReprodSubOp Set.univ a = Set.univ :=
  reprod_of_fin3_mem nonReprodSubOp
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonReprodSubOp])
    (fun a x ↦ by fin_cases a <;> fin_cases x <;> simp [nonReprodSubOp]) a

/-- Nontrivial separation between closed $H_v$-subgroups and reproductive subhypergroups:
on `Fin 3`, there exists a commutative Marty hypergroup (hence $H_v$-group) and a closed
$H_v$-subgroup `K = {0, 1}` failing internal reproduction (`0 ∘ K = {0} ≠ K`). -/
theorem exists_isHvSubgroup_not_reproductive :
    ∃ (op : Fin 3 → Fin 3 → Set (Fin 3)) (K : Set (Fin 3)),
      IsMartyHypergroup op ∧ IsComm op ∧ IsHvSubgroup op K ∧
        ¬ IsReproductiveHvSubgroup op K ∧ ¬ IsSubhypergroup op K := by
  have hnotSub : ¬ IsSubhypergroup nonReprodSubOp ({0, 1} : Set (Fin 3)) := by
    intro hsub
    have h1 : (1 : Fin 3) ∈ hopLeft nonReprodSubOp 0 ({0, 1} : Set (Fin 3)) :=
      (hsub.2 0 (by simp)).1.symm ▸ (by simp)
    rcases mem_hopLeft_iff.mp h1 with ⟨b, hb, h1b⟩
    rcases hb with rfl | rfl <;> simp [nonReprodSubOp] at h1b
  refine ⟨nonReprodSubOp, {0, 1},
    ⟨nonReprodSubOp_total, nonReprodSubOp_assoc, nonReprodSubOp_reprod⟩,
    fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [nonReprodSubOp], ?_,
    fun hrep ↦ hnotSub hrep.isSubhypergroup, hnotSub⟩
  refine ⟨⟨0, by simp⟩, fun a ha b hb z hz ↦ ?_⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [nonReprodSubOp] at hz <;> simp [hz]

end Hyperop

end
