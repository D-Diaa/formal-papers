/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.Topology.Algebra.Group.Perm

import TauCeti.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Highly Transitive Permutation Actions and Topological Density

This module develops the algebraic and topological theory of highly pretransitive and infinite
highly transitive group actions:

1. **High pretransitivity and infinite high transitivity (`MulAction`)**:
   `MulAction.IsHighlyPretransitive` (`k`-pretransitivity for all `k : ℕ`) and
   `MulAction.IsInfiniteHighlyTransitive` (infinite carrier together with `k`-pretransitivity for
   all `k : ℕ`), positive-degree and injective-tuple characterizations, transitivity and
   primitivity consequences, equivariant pushforward/pullback/congruence invariance, permutation
   representation range invariance, and benchmarks on full and finitary symmetric groups separating
   high pretransitivity from infinite high transitivity on finite carriers.
2. **Pointwise-convergence density characterization (`Equiv.Perm`)**: for any discrete space
   `α`, a subgroup `G : Subgroup (Equiv.Perm α)` is dense in the pointwise-convergence topology if
   and only if `G` acts highly pretransitively on `α` (and, when `α` is infinite, if and only if
   `G` acts infinite-highly transitively on `α`).

## Main definitions

- `MulAction.IsHighlyPretransitive`: a group action that is `k`-pretransitive for all `k : ℕ`.
- `MulAction.IsInfiniteHighlyTransitive`: a group action on an infinite carrier that is
  `k`-pretransitive for all `k : ℕ`.

## Main results

- `MulAction.isHighlyPretransitive_iff_forall_pos`,
  `MulAction.isInfiniteHighlyTransitive_iff_of_infinite`,
  `MulAction.isInfiniteHighlyTransitive_iff_nonempty_and_pretransitive`: positive-degree and
  embedding characterizations.
- `MulAction.IsHighlyPretransitive.isPreprimitive`,
  `MulAction.IsInfiniteHighlyTransitive.isPreprimitive`,
  `MulAction.not_isInfiniteHighlyTransitive_of_finite`: primitivity and finiteness obstruction.
- `MulAction.IsHighlyPretransitive.of_surjective_bijective`,
  `MulAction.IsInfiniteHighlyTransitive.of_surjective_bijective`,
  `MulAction.isHighlyPretransitive_congr`, `MulAction.isInfiniteHighlyTransitive_congr`,
  `MulAction.isHighlyPretransitive_range_toPermHom_iff`,
  `MulAction.isInfiniteHighlyTransitive_range_toPermHom_iff`: equivariant transport and
  permutation representation invariance.
- `Equiv.Perm.isHighlyPretransitive_self`, `Equiv.Perm.isInfiniteHighlyTransitive_self`,
  `Equiv.Perm.isHighlyPretransitive_finitary`, `Equiv.Perm.isInfiniteHighlyTransitive_finitary`:
  full and finitary symmetric group benchmarks.
- `Equiv.Perm.dense_coe_subgroup_iff_isHighlyPretransitive`,
  `Equiv.Perm.dense_coe_subgroup_iff_isInfiniteHighlyTransitive`,
  `Equiv.Perm.dense_coe_subgroup_iff_forall_pos_isMultiplyPretransitive`: density characterization
  in symmetric groups of discrete spaces.

## References

- P. J. Cameron, *Oligomorphic Permutation Groups*, London Mathematical Society Lecture Note
  Series, Cambridge University Press, 1990, doi:10.1017/cbo9780511549809.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics, Springer,
  1996, doi:10.1007/978-1-4612-0731-3.
- H. Becker and A. S. Kechris, *The Descriptive Set Theory of Polish Group Actions*, London
  Mathematical Society Lecture Note Series, Cambridge University Press, 1996,
  doi:10.1017/cbo9780511735264.
- D. Macpherson, *A survey of homogeneous structures*, Discrete Mathematics 311(15) (2011),
  1599–1634, doi:10.1016/j.disc.2011.01.024.
-/

public section

namespace MulAction

section DefinitionsAndCharacterizations

/-- A group action of `G` on `α` is **highly pretransitive** if it is `k`-pretransitive (that is,
acts pretransitively on `Fin k ↪ α`) for every natural number `k : ℕ`. -/
@[expose] def IsHighlyPretransitive (G α : Type*) [Group G] [MulAction G α] : Prop :=
  ∀ k : ℕ, IsMultiplyPretransitive G α k

/-- A group action of `G` on `α` is **infinite highly transitive** if the carrier `α` is infinite
and the action is highly pretransitive (that is, `k`-pretransitive for every `k : ℕ`). -/
@[expose] def IsInfiniteHighlyTransitive (G α : Type*) [Group G] [MulAction G α] : Prop :=
  Infinite α ∧ IsHighlyPretransitive G α

/-- Definitional unfolding of `MulAction.IsHighlyPretransitive`. -/
theorem isHighlyPretransitive_def (G α : Type*) [Group G] [MulAction G α] :
    IsHighlyPretransitive G α ↔ ∀ k : ℕ, IsMultiplyPretransitive G α k :=
  Iff.rfl

/-- Definitional unfolding of `MulAction.IsInfiniteHighlyTransitive`. -/
theorem isInfiniteHighlyTransitive_def (G α : Type*) [Group G] [MulAction G α] :
    IsInfiniteHighlyTransitive G α ↔ Infinite α ∧ ∀ k : ℕ, IsMultiplyPretransitive G α k :=
  Iff.rfl

variable {G α : Type*} [Group G] [MulAction G α]

/-- Infinite high transitivity is equivalent to infiniteness of the carrier together with high
pretransitivity. -/
@[grind =]
theorem isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive :
    IsInfiniteHighlyTransitive G α ↔ Infinite α ∧ IsHighlyPretransitive G α :=
  Iff.rfl

/-- Because every group action is automatically `0`-pretransitive, high pretransitivity is
equivalent to `k`-pretransitivity for all positive degrees `1 ≤ k`. -/
theorem isHighlyPretransitive_iff_forall_pos :
    IsHighlyPretransitive G α ↔ ∀ k : ℕ, 1 ≤ k → IsMultiplyPretransitive G α k := by
  rw [isHighlyPretransitive_def]
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases k with _ | k
  · exact is_zero_pretransitive'
  · exact h (k + 1) (Nat.succ_pos k)

/-- On an infinite carrier `α`, infinite high transitivity coincides with high pretransitivity. -/
@[grind =]
theorem isInfiniteHighlyTransitive_iff_isHighlyPretransitive [Infinite α] :
    IsInfiniteHighlyTransitive G α ↔ IsHighlyPretransitive G α := by
  rw [isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive]
  exact and_iff_right ‹Infinite α›

/-- On an infinite carrier `α`, infinite high transitivity is equivalent to `k`-pretransitivity
for all positive degrees `1 ≤ k`. -/
theorem isInfiniteHighlyTransitive_iff_of_infinite [Infinite α] :
    IsInfiniteHighlyTransitive G α ↔ ∀ k : ℕ, 1 ≤ k → IsMultiplyPretransitive G α k := by
  rw [isInfiniteHighlyTransitive_iff_isHighlyPretransitive, isHighlyPretransitive_iff_forall_pos]

/-- Infinite high transitivity is equivalent to the existence of at least one injective `k`-tuple
together with `k`-pretransitivity for every `1 ≤ k`. -/
theorem isInfiniteHighlyTransitive_iff_nonempty_and_pretransitive :
    IsInfiniteHighlyTransitive G α ↔
      ∀ k : ℕ, 1 ≤ k → Nonempty (Fin k ↪ α) ∧ IsMultiplyPretransitive G α k := by
  rw [isInfiniteHighlyTransitive_def]
  constructor
  · rintro ⟨hinf, hpre⟩ k _
    exact ⟨⟨Fin.valEmbedding.trans (Infinite.natEmbedding α)⟩, hpre k⟩
  · intro h
    refine ⟨not_finite_iff_infinite.mp fun hfin ↦ ?_,
      (isHighlyPretransitive_def G α).mp
        (isHighlyPretransitive_iff_forall_pos.mpr fun k hk ↦ (h k hk).2)⟩
    cases nonempty_fintype α
    obtain ⟨⟨e⟩, -⟩ := h (Fintype.card α + 1) (Nat.succ_pos _)
    have hle : Fintype.card α + 1 ≤ Fintype.card α := by
      simpa using Fintype.card_le_of_embedding e
    omega

/-- Every highly pretransitive action is `k`-pretransitive for each `k : ℕ`. -/
theorem IsHighlyPretransitive.isMultiplyPretransitive
    (h : IsHighlyPretransitive G α) (k : ℕ) : IsMultiplyPretransitive G α k :=
  (isHighlyPretransitive_def G α).mp h k

/-- Every highly pretransitive action is pretransitive. -/
theorem IsHighlyPretransitive.isPretransitive (h : IsHighlyPretransitive G α) :
    IsPretransitive G α :=
  is_one_pretransitive_iff.mp (h.isMultiplyPretransitive 1)

/-- Every highly pretransitive action is preprimitive (since it is `2`-pretransitive). -/
theorem IsHighlyPretransitive.isPreprimitive (h : IsHighlyPretransitive G α) :
    IsPreprimitive G α :=
  isPreprimitive_of_is_two_pretransitive (h.isMultiplyPretransitive 2)

/-- The carrier of an infinite highly transitive action is infinite. -/
theorem IsInfiniteHighlyTransitive.infinite (h : IsInfiniteHighlyTransitive G α) : Infinite α :=
  And.left h

/-- Every infinite highly transitive action is highly pretransitive. -/
theorem IsInfiniteHighlyTransitive.isHighlyPretransitive
    (h : IsInfiniteHighlyTransitive G α) : IsHighlyPretransitive G α :=
  And.right h

/-- Every infinite highly transitive action is `k`-pretransitive for each `k : ℕ`. -/
theorem IsInfiniteHighlyTransitive.isMultiplyPretransitive
    (h : IsInfiniteHighlyTransitive G α) (k : ℕ) : IsMultiplyPretransitive G α k :=
  h.isHighlyPretransitive.isMultiplyPretransitive k

/-- Every infinite highly transitive action is pretransitive. -/
theorem IsInfiniteHighlyTransitive.isPretransitive (h : IsInfiniteHighlyTransitive G α) :
    IsPretransitive G α :=
  h.isHighlyPretransitive.isPretransitive

/-- Every infinite highly transitive action is preprimitive. -/
theorem IsInfiniteHighlyTransitive.isPreprimitive (h : IsInfiniteHighlyTransitive G α) :
    IsPreprimitive G α :=
  h.isHighlyPretransitive.isPreprimitive

/-- No group action on a finite type is infinite highly transitive. -/
@[simp]
theorem not_isInfiniteHighlyTransitive_of_finite [Finite α] :
    ¬ IsInfiniteHighlyTransitive G α :=
  fun h ↦ h.infinite.false

end DefinitionsAndCharacterizations

section EquivariantTransport

variable {G H α β : Type*} [Group G] [Group H] [MulAction G α] [MulAction H β]

/-- High pretransitivity pushes forward along any surjective equivariant map `α →ₑ[σ] β`. -/
theorem IsHighlyPretransitive.of_surjective {σ : G → H} {f : α →ₑ[σ] β}
    (h : IsHighlyPretransitive G α) (hf : Function.Surjective f) :
    IsHighlyPretransitive H β := by
  rw [isHighlyPretransitive_def]
  intro k
  have : IsMultiplyPretransitive G α k := h.isMultiplyPretransitive k
  exact IsPretransitive.of_embedding hf

/-- Infinite high transitivity pushes forward along any bijective equivariant map
`α →ₑ[σ] β`. -/
theorem IsInfiniteHighlyTransitive.of_bijective {σ : G → H} {f : α →ₑ[σ] β}
    (h : IsInfiniteHighlyTransitive G α) (hf : Function.Bijective f) :
    IsInfiniteHighlyTransitive H β :=
  (isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive).mpr
    ⟨(Equiv.ofBijective f hf).infinite_iff.mp h.infinite,
      h.isHighlyPretransitive.of_surjective hf.surjective⟩

/-- Equivalence of high pretransitivity along a surjective map `σ : G → H` and a bijective
`σ`-equivariant map `f : α →ₑ[σ] β`. -/
theorem isHighlyPretransitive_congr {σ : G → H} {f : α →ₑ[σ] β}
    (hσ : Function.Surjective σ) (hf : Function.Bijective f) :
    IsHighlyPretransitive G α ↔ IsHighlyPretransitive H β := by
  rw [isHighlyPretransitive_def, isHighlyPretransitive_def]
  exact forall_congr' fun _ ↦ IsPretransitive.of_embedding_congr hσ hf

/-- Equivalence of infinite high transitivity along a surjective map `σ : G → H` and a bijective
`σ`-equivariant map `f : α →ₑ[σ] β`. -/
theorem isInfiniteHighlyTransitive_congr {σ : G → H} {f : α →ₑ[σ] β}
    (hσ : Function.Surjective σ) (hf : Function.Bijective f) :
    IsInfiniteHighlyTransitive G α ↔ IsInfiniteHighlyTransitive H β := by
  rw [isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive,
    isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive,
    (Equiv.ofBijective f hf).infinite_iff, isHighlyPretransitive_congr hσ hf]

/-- Pullback of high pretransitivity along a surjective map `σ : H → G` and a bijective
`σ`-equivariant map `f : β →ₑ[σ] α`. -/
theorem IsHighlyPretransitive.of_surjective_bijective {σ : H → G} {f : β →ₑ[σ] α}
    (h : IsHighlyPretransitive G α) (hσ : Function.Surjective σ) (hf : Function.Bijective f) :
    IsHighlyPretransitive H β :=
  (isHighlyPretransitive_congr hσ hf).mpr h

/-- Pullback of infinite high transitivity along a surjective map `σ : H → G` and a bijective
`σ`-equivariant map `f : β →ₑ[σ] α`. -/
theorem IsInfiniteHighlyTransitive.of_surjective_bijective {σ : H → G} {f : β →ₑ[σ] α}
    (h : IsInfiniteHighlyTransitive G α) (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) : IsInfiniteHighlyTransitive H β :=
  (isInfiniteHighlyTransitive_congr hσ hf).mpr h

/-- Equivalence of high pretransitivity along a group isomorphism `eG : G ≃* H` and an equivariant
bijection `eα : α ≃ β`. -/
theorem isHighlyPretransitive_congr_equiv (eG : G ≃* H) (eα : α ≃ β)
    (hsmul : ∀ (g : G) (a : α), eα (g • a) = eG g • eα a) :
    IsHighlyPretransitive G α ↔ IsHighlyPretransitive H β :=
  let f : α →ₑ[eG] β := { toFun := eα, map_smul' := hsmul }
  isHighlyPretransitive_congr eG.surjective eα.bijective (f := f)

/-- Equivalence of infinite high transitivity along a group isomorphism `eG : G ≃* H` and an
equivariant bijection `eα : α ≃ β`. -/
theorem isInfiniteHighlyTransitive_congr_equiv (eG : G ≃* H) (eα : α ≃ β)
    (hsmul : ∀ (g : G) (a : α), eα (g • a) = eG g • eα a) :
    IsInfiniteHighlyTransitive G α ↔ IsInfiniteHighlyTransitive H β :=
  let f : α →ₑ[eG] β := { toFun := eα, map_smul' := hsmul }
  isInfiniteHighlyTransitive_congr eG.surjective eα.bijective (f := f)

end EquivariantTransport

section SubgroupsAndPermHom

variable {G α : Type*} [Group G] [MulAction G α]

/-- High pretransitivity is monotone with respect to subgroup inclusion `S ≤ T`. -/
theorem IsHighlyPretransitive.mono {S T : Subgroup G} (hST : S ≤ T)
    (hS : IsHighlyPretransitive S α) : IsHighlyPretransitive T α :=
  let f : α →ₑ[Subgroup.inclusion hST] α := { toFun := id, map_smul' := fun _ _ ↦ rfl }
  hS.of_surjective (f := f) Function.surjective_id

/-- Infinite high transitivity is monotone with respect to subgroup inclusion `S ≤ T`. -/
theorem IsInfiniteHighlyTransitive.mono {S T : Subgroup G} (hST : S ≤ T)
    (hS : IsInfiniteHighlyTransitive S α) : IsInfiniteHighlyTransitive T α :=
  (isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive).mpr
    ⟨hS.infinite, hS.isHighlyPretransitive.mono hST⟩

/-- The top subgroup `⊤ : Subgroup G` acts highly pretransitively on `α` if and only if `G` does.
-/
@[simp, grind =]
theorem isHighlyPretransitive_top_iff :
    IsHighlyPretransitive (⊤ : Subgroup G) α ↔ IsHighlyPretransitive G α :=
  isHighlyPretransitive_congr_equiv Subgroup.topEquiv (Equiv.refl α) fun _ _ ↦ rfl

/-- The top subgroup `⊤ : Subgroup G` acts infinite-highly transitively on `α` if and only if `G`
does. -/
@[simp, grind =]
theorem isInfiniteHighlyTransitive_top_iff :
    IsInfiniteHighlyTransitive (⊤ : Subgroup G) α ↔ IsInfiniteHighlyTransitive G α :=
  isInfiniteHighlyTransitive_congr_equiv Subgroup.topEquiv (Equiv.refl α) fun _ _ ↦ rfl

/-- A group `G` acts highly pretransitively on `α` if and only if its permutation image
`(MulAction.toPermHom G α).range` acts highly pretransitively on `α`. -/
theorem isHighlyPretransitive_range_toPermHom_iff :
    IsHighlyPretransitive (toPermHom G α).range α ↔ IsHighlyPretransitive G α := by
  let f : α →ₑ[(toPermHom G α).rangeRestrict] α :=
    { toFun := id, map_smul' := fun _ _ ↦ rfl }
  exact (isHighlyPretransitive_congr (toPermHom G α).rangeRestrict_surjective
    Function.bijective_id (f := f)).symm

/-- A group `G` acts infinite-highly transitively on `α` if and only if its permutation image
`(MulAction.toPermHom G α).range` acts infinite-highly transitively on `α`. -/
theorem isInfiniteHighlyTransitive_range_toPermHom_iff :
    IsInfiniteHighlyTransitive (toPermHom G α).range α ↔ IsInfiniteHighlyTransitive G α := by
  rw [isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive,
    isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive,
    isHighlyPretransitive_range_toPermHom_iff]

/-- Any group action whose permutation representation `MulAction.toPermHom G α` is surjective is
highly pretransitive. -/
theorem isHighlyPretransitive_of_surjective_toPermHom
    (h : Function.Surjective (toPermHom G α)) : IsHighlyPretransitive G α :=
  (isHighlyPretransitive_def G α).mpr fun k ↦ isMultiplyPretransitive_of_surjective_toPermHom h k

/-- Any group action on an infinite carrier whose permutation representation
`MulAction.toPermHom G α` is surjective is infinite highly transitive. -/
theorem isInfiniteHighlyTransitive_of_surjective_toPermHom [Infinite α]
    (h : Function.Surjective (toPermHom G α)) : IsInfiniteHighlyTransitive G α :=
  (isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive).mpr
    ⟨‹Infinite α›, isHighlyPretransitive_of_surjective_toPermHom h⟩

end SubgroupsAndPermHom

end MulAction

section SymmetricBenchmarks

namespace Equiv.Perm

/-- The full symmetric group `Equiv.Perm α` acts highly pretransitively on `α` for every type `α`
(finite or infinite). -/
@[simp]
theorem isHighlyPretransitive_self (α : Type*) :
    MulAction.IsHighlyPretransitive (Equiv.Perm α) α :=
  (MulAction.isHighlyPretransitive_def (Equiv.Perm α) α).mpr fun k ↦
    Equiv.Perm.isMultiplyPretransitive α k

/-- On an infinite type `α`, `Equiv.Perm α` acts infinite-highly transitively on `α`. -/
@[simp]
theorem isInfiniteHighlyTransitive_self (α : Type*) [Infinite α] :
    MulAction.IsInfiniteHighlyTransitive (Equiv.Perm α) α :=
  (MulAction.isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive).mpr
    ⟨‹Infinite α›, isHighlyPretransitive_self α⟩

/-- The finitary symmetric subgroup `Equiv.Perm.finitary α` acts highly pretransitively on `α` for
every type `α`. -/
@[simp]
theorem isHighlyPretransitive_finitary (α : Type*) :
    MulAction.IsHighlyPretransitive (Equiv.Perm.finitary α) α := by
  rw [MulAction.isHighlyPretransitive_def]
  intro k
  rw [MulAction.isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨σ, hσ, hxy⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq x y
  exact ⟨⟨σ, Equiv.Perm.mem_finitary.mpr hσ⟩, Function.Embedding.ext fun i ↦ hxy i⟩

/-- On an infinite type `α`, the finitary symmetric subgroup `Equiv.Perm.finitary α` acts
infinite-highly transitively on `α`. -/
@[simp]
theorem isInfiniteHighlyTransitive_finitary (α : Type*) [Infinite α] :
    MulAction.IsInfiniteHighlyTransitive (Equiv.Perm.finitary α) α :=
  (MulAction.isInfiniteHighlyTransitive_iff_infinite_and_isHighlyPretransitive).mpr
    ⟨‹Infinite α›, isHighlyPretransitive_finitary α⟩

end Equiv.Perm

namespace MulAction

/-- The top subgroup `⊤ : Subgroup (Equiv.Perm α)` acts highly pretransitively on `α` for every
type `α`. -/
theorem isHighlyPretransitive_perm_top (α : Type*) :
    IsHighlyPretransitive (⊤ : Subgroup (Equiv.Perm α)) α :=
  isHighlyPretransitive_top_iff.mpr (Equiv.Perm.isHighlyPretransitive_self α)

/-- On an infinite type `α`, the top subgroup `⊤ : Subgroup (Equiv.Perm α)` acts
infinite-highly transitively on `α`. -/
theorem isInfiniteHighlyTransitive_perm_top (α : Type*) [Infinite α] :
    IsInfiniteHighlyTransitive (⊤ : Subgroup (Equiv.Perm α)) α :=
  isInfiniteHighlyTransitive_top_iff.mpr (Equiv.Perm.isInfiniteHighlyTransitive_self α)

/-- Explicit finite-carrier separation witness: `⊤ : Subgroup (Equiv.Perm (Fin 2))` acts highly
pretransitively on `Fin 2`, whereas it is not infinite highly transitive because `Fin 2` is finite.
-/
theorem isHighlyPretransitive_and_not_isInfiniteHighlyTransitive_perm_fin_two :
    IsHighlyPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) ∧
      ¬ IsInfiniteHighlyTransitive (⊤ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) :=
  ⟨isHighlyPretransitive_perm_top (Fin 2), not_isInfiniteHighlyTransitive_of_finite⟩

end MulAction

end SymmetricBenchmarks

namespace Equiv.Perm

section DensityCharacterization

open Filter Topology

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

private lemma isOpen_cylinder_eq {k : ℕ} (x : Fin k ↪ α) (φ : Equiv.Perm α) :
    IsOpen {ψ : Equiv.Perm α | ∀ i : Fin k, ψ (x i) = φ (x i)} := by
  have hU_eq : {ψ : Equiv.Perm α | ∀ i : Fin k, ψ (x i) = φ (x i)} =
      ⋂ i : Fin k, (fun ψ : Equiv.Perm α ↦ ψ (x i)) ⁻¹' {φ (x i)} := by
    ext ψ
    simp
  rw [hU_eq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_discrete ({φ (x i)} : Set α)).preimage (continuous_apply (x i))

private lemma isHighlyPretransitive_of_dense_coe (G : Subgroup (Equiv.Perm α))
    (hdense : Dense (G : Set (Equiv.Perm α))) : MulAction.IsHighlyPretransitive G α := by
  rw [MulAction.isHighlyPretransitive_def]
  intro k
  rw [MulAction.isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_smul_eq_embedding x y
  let U : Set (Equiv.Perm α) := {ψ | ∀ i : Fin k, ψ (x i) = φ (x i)}
  obtain ⟨ψ, hψU, hψG⟩ :=
    hdense.inter_open_nonempty U (isOpen_cylinder_eq x φ) ⟨φ, fun _ ↦ rfl⟩
  refine ⟨⟨ψ, hψG⟩, Function.Embedding.ext fun i ↦ ?_⟩
  have hφi : φ (x i) = y i := by
    simpa [smul_apply] using DFunLike.congr_fun hφ i
  exact (hψU i).trans hφi

private lemma dense_coe_of_isHighlyPretransitive (G : Subgroup (Equiv.Perm α))
    (hG : MulAction.IsHighlyPretransitive G α) : Dense (G : Set (Equiv.Perm α)) := by
  classical
  rw [dense_iff_inter_open]
  intro U hU ⟨φ, hφU⟩
  have hcont : Continuous (fun τ : Equiv.Perm α ↦ φ * τ) := continuous_const.mul continuous_id
  have hnhds : (φ * ·) ⁻¹' U ∈ 𝓝 (1 : Equiv.Perm α) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hφU)
  rcases hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hnhds with ⟨s, hs_fin, hsU⟩
  let F : Finset α := hs_fin.toFinset
  let e : Fin F.card ≃ ↥F := F.equivFin.symm
  let x : Fin F.card ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  let y : Fin F.card ↪ α := x.trans φ.toEmbedding
  obtain ⟨g, hg⟩ :=
    (MulAction.isMultiplyPretransitive_iff.mp (hG.isMultiplyPretransitive F.card)) x y
  have hgs : ∀ a ∈ s, (g : Equiv.Perm α) a = φ a := by
    intro a ha
    have haF : a ∈ F := hs_fin.mem_toFinset.mpr ha
    let i : Fin F.card := e.symm ⟨a, haF⟩
    have hxi : x i = a := by simp [x, i]
    have hgi : (g : Equiv.Perm α) (x i) = y i := DFunLike.congr_fun hg i
    simpa [y, hxi] using hgi
  have hfix : φ⁻¹ * (g : Equiv.Perm α) ∈ fixingSubgroup (Equiv.Perm α) s := by
    rw [mem_fixingSubgroup_iff]
    intro a ha
    change (φ⁻¹ * (g : Equiv.Perm α)) a = a
    simp [mul_apply, hgs a ha]
  exact ⟨g, by simpa using hsU hfix, g.2⟩

/-- **Density characterization in symmetric groups of discrete spaces**: a subgroup
`G : Subgroup (Equiv.Perm α)` is dense in `Equiv.Perm α` with respect to the pointwise-convergence
topology if and only if `G` acts highly pretransitively on `α`. -/
theorem dense_coe_subgroup_iff_isHighlyPretransitive (G : Subgroup (Equiv.Perm α)) :
    Dense (G : Set (Equiv.Perm α)) ↔ MulAction.IsHighlyPretransitive G α :=
  ⟨isHighlyPretransitive_of_dense_coe G, dense_coe_of_isHighlyPretransitive G⟩

/-- On an infinite discrete space `α`, a subgroup `G : Subgroup (Equiv.Perm α)` is dense in
`Equiv.Perm α` if and only if `G` acts infinite-highly transitively on `α`. -/
theorem dense_coe_subgroup_iff_isInfiniteHighlyTransitive [Infinite α]
    (G : Subgroup (Equiv.Perm α)) :
    Dense (G : Set (Equiv.Perm α)) ↔ MulAction.IsInfiniteHighlyTransitive G α := by
  rw [dense_coe_subgroup_iff_isHighlyPretransitive,
    MulAction.isInfiniteHighlyTransitive_iff_isHighlyPretransitive]

/-- A subgroup `G : Subgroup (Equiv.Perm α)` on a discrete space `α` is dense in `Equiv.Perm α` if
and only if `G` is `k`-pretransitive on `α` for every `1 ≤ k`. -/
theorem dense_coe_subgroup_iff_forall_pos_isMultiplyPretransitive (G : Subgroup (Equiv.Perm α)) :
    Dense (G : Set (Equiv.Perm α)) ↔
      ∀ k : ℕ, 1 ≤ k → MulAction.IsMultiplyPretransitive G α k := by
  rw [dense_coe_subgroup_iff_isHighlyPretransitive, MulAction.isHighlyPretransitive_iff_forall_pos]

end DensityCharacterization

end Equiv.Perm
