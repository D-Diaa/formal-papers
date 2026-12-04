/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup

import Mathlib.Data.ZMod.Defs

/-!
# Closed Normal Closures of Subgroup Families in Topological Groups

This module develops the closed normal closure `PaperLib.Subgroup.closedNormalClosure S` of an
indexed family `S : ι → Subgroup G` of subgroups in a topological group `G`, defined as the
topological closure `(Subgroup.normalClosure (⋃ i, (S i : Set G))).topologicalClosure`:

1. **Basic API, minimality, and separation**: closedness, normality, `T3Space` separation on the
   quotient `G ⧸ closedNormalClosure S`, inclusion of each member `S i`, lattice minimality among
   closed normal subgroups (`closedNormalClosure_le_iff`), monotonicity, and triviality for empty
   index types in `T1Space` groups.
2. **Universal property and pushforward**: kernel characterization and unique continuous descent
   `closedNormalClosureLift : G ⧸ closedNormalClosure S →ₜ* H` into any `T1Space` group `H`,
   together with pushforward functoriality `map_closedNormalClosure_le` along continuous group
   homomorphisms into topological groups.
3. **Quotient projection, functoriality, and topological third isomorphism theorem**: the canonical
   continuous surjective projection `closedNormalClosureMk`, functorial maps
   `closedNormalClosureMap` between closed-normal-closure quotients, and the topological group
   isomorphisms `quotientClosedNormalClosureEquivOfLe` and `quotientClosedNormalClosureEquiv`
   identifying `G ⧸ N` with `(G ⧸ closedNormalClosure S) ⧸ N.map (closedNormalClosureMk S)`.
4. **Two-family (`Sum.elim`) specializations**: inclusion, minimality, and right-empty collapse
   lemmas for disjoint-union families `Sum.elim S₁ S₂`, together with the canonical topological
   group isomorphism `quotientClosedNormalClosureSumElimEquivOfIsEmptyRight`.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Subgroup.closedNormalClosure`, `PaperLib.Subgroup.closedNormalClosure_def`,
  `PaperLib.Subgroup.isClosed_closedNormalClosure`,
  `PaperLib.Subgroup.instNormalClosedNormalClosure`,
  `PaperLib.Subgroup.instT3SpaceQuotientClosedNormalClosure`,
  `PaperLib.Subgroup.le_closedNormalClosure`,
  `PaperLib.Subgroup.closedNormalClosure_le_iff`,
  `PaperLib.Subgroup.closedNormalClosure_mono`,
  `PaperLib.Subgroup.closedNormalClosure_of_isEmpty`: definition, closedness, normality, `T3Space`
  quotient separation, minimality, monotonicity, and empty-index collapse.
* `PaperLib.Subgroup.closedNormalClosure_le_ker_iff`,
  `PaperLib.Subgroup.closedNormalClosureLift`,
  `PaperLib.Subgroup.closedNormalClosureLift_mk`,
  `PaperLib.Subgroup.closedNormalClosureLift_unique`,
  `PaperLib.Subgroup.map_closedNormalClosure_le`: universal property into `T1Space` groups and
  continuous pushforward functoriality.
* `PaperLib.Subgroup.closedNormalClosureMk`, `PaperLib.Subgroup.closedNormalClosureMk_apply`,
  `PaperLib.Subgroup.continuous_closedNormalClosureMk`,
  `PaperLib.Subgroup.closedNormalClosureMk_surjective`,
  `PaperLib.Subgroup.ker_closedNormalClosureMk`,
  `PaperLib.Subgroup.instNormalMapClosedNormalClosureMk`,
  `PaperLib.Subgroup.closedNormalClosureMap`,
  `PaperLib.Subgroup.closedNormalClosureMap_mk`,
  `PaperLib.Subgroup.continuous_closedNormalClosureMap`,
  `PaperLib.Subgroup.quotientClosedNormalClosureEquivOfLe`,
  `PaperLib.Subgroup.quotientClosedNormalClosureEquivOfLe_mk`,
  `PaperLib.Subgroup.quotientClosedNormalClosureEquivOfLe_symm_mk`,
  `PaperLib.Subgroup.quotientClosedNormalClosureEquiv`,
  `PaperLib.Subgroup.quotientClosedNormalClosureEquiv_mk`,
  `PaperLib.Subgroup.quotientClosedNormalClosureEquiv_symm_mk`: canonical quotient projection,
  functorial induced quotient homomorphisms, and the topological third isomorphism theorem.
* `PaperLib.Subgroup.le_closedNormalClosure_sumElim_inl`,
  `PaperLib.Subgroup.le_closedNormalClosure_sumElim_inr`,
  `PaperLib.Subgroup.closedNormalClosure_sumElim_le_iff`,
  `PaperLib.Subgroup.closedNormalClosure_sumElim_of_isEmpty_right`,
  `PaperLib.Subgroup.quotientClosedNormalClosureSumElimEquivOfIsEmptyRight`,
  `PaperLib.Subgroup.quotientClosedNormalClosureSumElimEquivOfIsEmptyRight_mk`,
  `PaperLib.Subgroup.quotientClosedNormalClosureSumElimEquivOfIsEmptyRight_symm_mk`: two-family
  disjoint-union helpers and empty right-index collapse.

## References

* N. Bourbaki, *Topologie Générale, Chapitres 5 à 10*, Springer, 2007,
  `doi:10.1007/978-3-540-34486-5` (and *Topologie Générale*, Chap. III, §2).
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer-Verlag, Berlin, 2010, §1.1,
  `doi:10.1007/978-3-642-01642-4`.

## Tags

topological group, closed normal subgroup, normal closure, quotient group, third isomorphism theorem
-/

public section

namespace PaperLib.Subgroup

/-! ### 1. Basic API, Minimality, and Separation -/

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Sort*}

/-- The closed normal closure of an indexed family `S : ι → Subgroup G` in a topological group `G`,
defined as the topological closure of the algebraic normal closure of `⋃ i, (S i : Set G)`. -/
def closedNormalClosure (S : ι → Subgroup G) : Subgroup G :=
  (_root_.Subgroup.normalClosure (⋃ i, (S i : Set G))).topologicalClosure

/-- Definitional unfolding of `PaperLib.Subgroup.closedNormalClosure`. -/
theorem closedNormalClosure_def (S : ι → Subgroup G) :
    closedNormalClosure S =
      (_root_.Subgroup.normalClosure (⋃ i, (S i : Set G))).topologicalClosure := by
  rfl

/-- `PaperLib.Subgroup.closedNormalClosure S` is closed in `G`. -/
theorem isClosed_closedNormalClosure (S : ι → Subgroup G) :
    IsClosed (closedNormalClosure S : Set G) :=
  _root_.Subgroup.isClosed_topologicalClosure _

/-- `PaperLib.Subgroup.closedNormalClosure S` is a normal subgroup of `G`. -/
instance instNormalClosedNormalClosure (S : ι → Subgroup G) :
    (closedNormalClosure S).Normal :=
  _root_.Subgroup.is_normal_topologicalClosure _

/-- The quotient of a topological group by `PaperLib.Subgroup.closedNormalClosure S` is a
`T3Space` (hence Hausdorff and `T1Space`). -/
instance instT3SpaceQuotientClosedNormalClosure (S : ι → Subgroup G) :
    T3Space (G ⧸ closedNormalClosure S) :=
  @QuotientGroup.instT3Space G _ _ _ _ _ (isClosed_closedNormalClosure S)

/-- Every subgroup `S i` in the family is contained in
`PaperLib.Subgroup.closedNormalClosure S`. -/
theorem le_closedNormalClosure (S : ι → Subgroup G) (i : ι) :
    S i ≤ closedNormalClosure S :=
  fun _ hx ↦ _root_.Subgroup.le_topologicalClosure _
    (_root_.Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i, hx⟩))

/-- Minimality characterization: a closed normal subgroup `N` of `G` contains
`PaperLib.Subgroup.closedNormalClosure S` if and only if it contains every `S i`. -/
theorem closedNormalClosure_le_iff {S : ι → Subgroup G} {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) :
    closedNormalClosure S ≤ N ↔ ∀ i, S i ≤ N :=
  ⟨fun h i ↦ (le_closedNormalClosure S i).trans h, fun h ↦
    _root_.Subgroup.topologicalClosure_minimal _
      (_root_.Subgroup.normalClosure_le_normal (Set.iUnion_subset fun i _ hx ↦ h i hx)) hN⟩

/-- Monotonicity of `PaperLib.Subgroup.closedNormalClosure` under pointwise subgroup inclusion. -/
@[gcongr]
theorem closedNormalClosure_mono {S T : ι → Subgroup G} (h : ∀ i, S i ≤ T i) :
    closedNormalClosure S ≤ closedNormalClosure T :=
  (closedNormalClosure_le_iff (isClosed_closedNormalClosure T)).mpr fun i ↦
    (h i).trans (le_closedNormalClosure T i)

/-- In a `T1Space` topological group, the closed normal closure of an empty family is `⊥`. -/
theorem closedNormalClosure_of_isEmpty [IsEmpty ι] [T1Space G] (S : ι → Subgroup G) :
    closedNormalClosure S = ⊥ :=
  le_antisymm
    ((closedNormalClosure_le_iff (by simp only [_root_.Subgroup.coe_bot, isClosed_singleton])).mpr
      fun i ↦ isEmptyElim i)
    bot_le

end Basic

/-! ### 2. Universal Property and Pushforward -/

section UniversalAndPushforward

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Sort*}
variable {H : Type*} [Group H] [TopologicalSpace H]

/-- A continuous homomorphism `φ : G →ₜ* H` into a `T1Space` group vanishes on
`PaperLib.Subgroup.closedNormalClosure S` if and only if it vanishes on every `S i`. -/
theorem closedNormalClosure_le_ker_iff [T1Space H] (S : ι → Subgroup G) (φ : G →ₜ* H) :
    closedNormalClosure S ≤ φ.toMonoidHom.ker ↔ ∀ i, S i ≤ φ.toMonoidHom.ker :=
  closedNormalClosure_le_iff (isClosed_singleton.preimage φ.continuous)

/-- Universal continuous lift `G ⧸ closedNormalClosure S →ₜ* H` of a continuous homomorphism
`φ : G →ₜ* H` into a `T1Space` group vanishing on every `S i`. -/
def closedNormalClosureLift [T1Space H] (S : ι → Subgroup G) (φ : G →ₜ* H)
    (hφ : ∀ i, S i ≤ φ.toMonoidHom.ker) : G ⧸ closedNormalClosure S →ₜ* H where
  toMonoidHom := QuotientGroup.lift (closedNormalClosure S) φ.toMonoidHom
    ((closedNormalClosure_le_ker_iff S φ).mpr hφ)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (closedNormalClosure S)).continuous_iff.mpr φ.continuous

/-- Evaluation of `PaperLib.Subgroup.closedNormalClosureLift` on a quotient coset. -/
@[simp, grind =]
theorem closedNormalClosureLift_mk [T1Space H] (S : ι → Subgroup G) (φ : G →ₜ* H)
    (hφ : ∀ i, S i ≤ φ.toMonoidHom.ker) (g : G) :
    closedNormalClosureLift S φ hφ (QuotientGroup.mk g) = φ g := by
  rfl

/-- Uniqueness of the continuous lift across `G ⧸ closedNormalClosure S`. -/
theorem closedNormalClosureLift_unique [T1Space H] (S : ι → Subgroup G) (φ : G →ₜ* H)
    (hφ : ∀ i, S i ≤ φ.toMonoidHom.ker) (ψ : G ⧸ closedNormalClosure S →ₜ* H)
    (hψ : ∀ g : G, ψ (QuotientGroup.mk g) = φ g) :
    ψ = closedNormalClosureLift S φ hφ := by
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact hψ g

/-- Pushforward functoriality: a continuous homomorphism `f : G →ₜ* H` between topological groups
maps `closedNormalClosure S` into `closedNormalClosure (fun i ↦ (S i).map f.toMonoidHom)`. -/
theorem map_closedNormalClosure_le [IsTopologicalGroup H] (S : ι → Subgroup G) (f : G →ₜ* H) :
    (closedNormalClosure S).map f.toMonoidHom ≤
      closedNormalClosure (fun i ↦ (S i).map f.toMonoidHom) := by
  rw [_root_.Subgroup.map_le_iff_le_comap]
  exact (closedNormalClosure_le_iff
    ((isClosed_closedNormalClosure _).preimage f.continuous)).mpr
      fun i ↦ _root_.Subgroup.map_le_iff_le_comap.mp
        (le_closedNormalClosure (fun j ↦ (S j).map f.toMonoidHom) i)

end UniversalAndPushforward

/-! ### 3. Quotient Projection, Functoriality, and Topological Third Isomorphism Theorem -/

section QuotientAPI

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Sort*}

/-- The canonical continuous quotient homomorphism `G →ₜ* G ⧸ closedNormalClosure S`. -/
def closedNormalClosureMk (S : ι → Subgroup G) : G →ₜ* G ⧸ closedNormalClosure S where
  toMonoidHom := QuotientGroup.mk' (closedNormalClosure S)
  continuous_toFun := QuotientGroup.continuous_mk

/-- Evaluation of `PaperLib.Subgroup.closedNormalClosureMk` as `QuotientGroup.mk`. -/
@[simp, grind =]
theorem closedNormalClosureMk_apply (S : ι → Subgroup G) (g : G) :
    closedNormalClosureMk S g = QuotientGroup.mk g := by
  rfl

/-- `PaperLib.Subgroup.closedNormalClosureMk S` is continuous. -/
@[continuity, fun_prop]
theorem continuous_closedNormalClosureMk (S : ι → Subgroup G) :
    Continuous (closedNormalClosureMk S) :=
  (closedNormalClosureMk S).continuous

/-- `PaperLib.Subgroup.closedNormalClosureMk S` is surjective. -/
theorem closedNormalClosureMk_surjective (S : ι → Subgroup G) :
    Function.Surjective (closedNormalClosureMk S) :=
  QuotientGroup.mk_surjective

/-- The kernel of `PaperLib.Subgroup.closedNormalClosureMk S` is `closedNormalClosure S`. -/
@[simp, grind =]
theorem ker_closedNormalClosureMk (S : ι → Subgroup G) :
    (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S).ker = closedNormalClosure S :=
  QuotientGroup.ker_mk' (closedNormalClosure S)

/-- The image of a normal subgroup `N` of `G` under `closedNormalClosureMk S` is normal in
`G ⧸ closedNormalClosure S`. -/
instance instNormalMapClosedNormalClosureMk (S : ι → Subgroup G) (N : Subgroup G) [hN : N.Normal] :
    (N.map (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S)).Normal :=
  hN.map (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S)
    (closedNormalClosureMk_surjective S)

section FunctorialMap

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {κ : Sort*}

/-- Functorial continuous homomorphism `G ⧸ closedNormalClosure S →ₜ* H ⧸ closedNormalClosure T`
induced by `f : G →ₜ* H` whenever every `(S i).map f.toMonoidHom ≤ closedNormalClosure T`. -/
def closedNormalClosureMap (S : ι → Subgroup G) (T : κ → Subgroup H) (f : G →ₜ* H)
    (hf : ∀ i, (S i).map f.toMonoidHom ≤ closedNormalClosure T) :
    G ⧸ closedNormalClosure S →ₜ* H ⧸ closedNormalClosure T :=
  closedNormalClosureLift S ((closedNormalClosureMk T).comp f)
    fun i _ hx ↦ (QuotientGroup.eq_one_iff _).mpr (hf i ⟨_, hx, rfl⟩)

/-- Evaluation of `PaperLib.Subgroup.closedNormalClosureMap` on a quotient coset. -/
@[simp, grind =]
theorem closedNormalClosureMap_mk (S : ι → Subgroup G) (T : κ → Subgroup H) (f : G →ₜ* H)
    (hf : ∀ i, (S i).map f.toMonoidHom ≤ closedNormalClosure T) (g : G) :
    closedNormalClosureMap S T f hf (QuotientGroup.mk g) = QuotientGroup.mk (f g) := by
  rfl

/-- `PaperLib.Subgroup.closedNormalClosureMap` is continuous. -/
@[continuity, fun_prop]
theorem continuous_closedNormalClosureMap (S : ι → Subgroup G) (T : κ → Subgroup H) (f : G →ₜ* H)
    (hf : ∀ i, (S i).map f.toMonoidHom ≤ closedNormalClosure T) :
    Continuous (closedNormalClosureMap S T f hf) :=
  (closedNormalClosureMap S T f hf).continuous

end FunctorialMap

section ThirdIsomorphism

variable (S : ι → Subgroup G) (N : Subgroup G) [N.Normal]

/-- Topological third isomorphism theorem: if `closedNormalClosure S ≤ N`, then
`G ⧸ N ≃ₜ* (G ⧸ closedNormalClosure S) ⧸ N.map (closedNormalClosureMk S)`. -/
def quotientClosedNormalClosureEquivOfLe (hSN : closedNormalClosure S ≤ N) :
    G ⧸ N ≃ₜ*
      (G ⧸ closedNormalClosure S) ⧸
        N.map (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S) where
  toMulEquiv :=
    (QuotientGroup.quotientQuotientEquivQuotient (closedNormalClosure S) N hSN).symm
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk)
  continuous_invFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <|
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk

/-- Forward evaluation of `PaperLib.Subgroup.quotientClosedNormalClosureEquivOfLe` on a coset. -/
@[simp, grind =]
theorem quotientClosedNormalClosureEquivOfLe_mk (hSN : closedNormalClosure S ≤ N) (g : G) :
    quotientClosedNormalClosureEquivOfLe S N hSN (QuotientGroup.mk g) =
      (QuotientGroup.mk (QuotientGroup.mk g) :
        (G ⧸ closedNormalClosure S) ⧸
          N.map (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S)) :=
  QuotientGroup.quotientQuotientEquivQuotient_symm_mk (closedNormalClosure S) N hSN g

/-- Inverse evaluation of `PaperLib.Subgroup.quotientClosedNormalClosureEquivOfLe` on a coset. -/
@[simp, grind =]
theorem quotientClosedNormalClosureEquivOfLe_symm_mk (hSN : closedNormalClosure S ≤ N) (g : G) :
    (quotientClosedNormalClosureEquivOfLe S N hSN).symm
      (QuotientGroup.mk (QuotientGroup.mk g) :
        (G ⧸ closedNormalClosure S) ⧸
          N.map (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S)) =
      QuotientGroup.mk g := by
  rfl

/-- Topological third isomorphism theorem for a closed normal subgroup `N` containing every
`S i`. -/
def quotientClosedNormalClosureEquiv (hN : IsClosed (N : Set G)) (hSN : ∀ i, S i ≤ N) :
    G ⧸ N ≃ₜ*
      (G ⧸ closedNormalClosure S) ⧸
        N.map (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S) :=
  quotientClosedNormalClosureEquivOfLe S N ((closedNormalClosure_le_iff hN).mpr hSN)

/-- Forward evaluation of `PaperLib.Subgroup.quotientClosedNormalClosureEquiv` on a coset. -/
@[simp, grind =]
theorem quotientClosedNormalClosureEquiv_mk (hN : IsClosed (N : Set G)) (hSN : ∀ i, S i ≤ N)
    (g : G) :
    quotientClosedNormalClosureEquiv S N hN hSN (QuotientGroup.mk g) =
      (QuotientGroup.mk (QuotientGroup.mk g) :
        (G ⧸ closedNormalClosure S) ⧸
          N.map (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S)) :=
  quotientClosedNormalClosureEquivOfLe_mk S N ((closedNormalClosure_le_iff hN).mpr hSN) g

/-- Inverse evaluation of `PaperLib.Subgroup.quotientClosedNormalClosureEquiv` on a coset. -/
@[simp, grind =]
theorem quotientClosedNormalClosureEquiv_symm_mk (hN : IsClosed (N : Set G)) (hSN : ∀ i, S i ≤ N)
    (g : G) :
    (quotientClosedNormalClosureEquiv S N hN hSN).symm
      (QuotientGroup.mk (QuotientGroup.mk g) :
        (G ⧸ closedNormalClosure S) ⧸
          N.map (closedNormalClosureMk S : G →* G ⧸ closedNormalClosure S)) =
      QuotientGroup.mk g := by
  rfl

end ThirdIsomorphism

end QuotientAPI

/-! ### 4. Two-Family (`Sum.elim`) Specializations -/

section SumElim

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {ι₁ ι₂ : Type*}

/-- Every left-family member `S₁ i` is contained in `closedNormalClosure (Sum.elim S₁ S₂)`. -/
theorem le_closedNormalClosure_sumElim_inl (S₁ : ι₁ → Subgroup G) (S₂ : ι₂ → Subgroup G)
    (i : ι₁) :
    S₁ i ≤ closedNormalClosure (Sum.elim S₁ S₂) :=
  le_closedNormalClosure (Sum.elim S₁ S₂) (Sum.inl i)

/-- Every right-family member `S₂ j` is contained in `closedNormalClosure (Sum.elim S₁ S₂)`. -/
theorem le_closedNormalClosure_sumElim_inr (S₁ : ι₁ → Subgroup G) (S₂ : ι₂ → Subgroup G)
    (j : ι₂) :
    S₂ j ≤ closedNormalClosure (Sum.elim S₁ S₂) :=
  le_closedNormalClosure (Sum.elim S₁ S₂) (Sum.inr j)

/-- A closed normal subgroup `N` contains `closedNormalClosure (Sum.elim S₁ S₂)` if and only if
it contains every `S₁ i` and every `S₂ j`. -/
theorem closedNormalClosure_sumElim_le_iff {S₁ : ι₁ → Subgroup G} {S₂ : ι₂ → Subgroup G}
    {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) :
    closedNormalClosure (Sum.elim S₁ S₂) ≤ N ↔ (∀ i, S₁ i ≤ N) ∧ (∀ j, S₂ j ≤ N) := by
  rw [closedNormalClosure_le_iff hN, Sum.forall]
  rfl

/-- When the right index type `ι₂` is empty, `closedNormalClosure (Sum.elim S₁ S₂)` coincides
with `closedNormalClosure S₁`. -/
theorem closedNormalClosure_sumElim_of_isEmpty_right [IsEmpty ι₂] (S₁ : ι₁ → Subgroup G)
    (S₂ : ι₂ → Subgroup G) :
    closedNormalClosure (Sum.elim S₁ S₂) = closedNormalClosure S₁ :=
  le_antisymm
    ((closedNormalClosure_sumElim_le_iff (isClosed_closedNormalClosure S₁)).mpr
      ⟨le_closedNormalClosure S₁, fun j ↦ isEmptyElim j⟩)
    ((closedNormalClosure_le_iff (isClosed_closedNormalClosure _)).mpr
      (le_closedNormalClosure_sumElim_inl S₁ S₂))

/-- Canonical topological group isomorphism
`G ⧸ closedNormalClosure (Sum.elim S₁ S₂) ≃ₜ* G ⧸ closedNormalClosure S₁` when `ι₂` is empty. -/
def quotientClosedNormalClosureSumElimEquivOfIsEmptyRight [IsEmpty ι₂] (S₁ : ι₁ → Subgroup G)
    (S₂ : ι₂ → Subgroup G) :
    G ⧸ closedNormalClosure (Sum.elim S₁ S₂) ≃ₜ* G ⧸ closedNormalClosure S₁ where
  toMulEquiv :=
    QuotientGroup.quotientMulEquivOfEq (closedNormalClosure_sumElim_of_isEmpty_right S₁ S₂)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
  continuous_invFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk

/-- Forward evaluation of `quotientClosedNormalClosureSumElimEquivOfIsEmptyRight` on a coset. -/
@[simp, grind =]
theorem quotientClosedNormalClosureSumElimEquivOfIsEmptyRight_mk [IsEmpty ι₂]
    (S₁ : ι₁ → Subgroup G) (S₂ : ι₂ → Subgroup G) (g : G) :
    quotientClosedNormalClosureSumElimEquivOfIsEmptyRight S₁ S₂ (QuotientGroup.mk g) =
      QuotientGroup.mk g := by
  rfl

/-- Inverse evaluation of `quotientClosedNormalClosureSumElimEquivOfIsEmptyRight` on a coset. -/
@[simp, grind =]
theorem quotientClosedNormalClosureSumElimEquivOfIsEmptyRight_symm_mk [IsEmpty ι₂]
    (S₁ : ι₁ → Subgroup G) (S₂ : ι₂ → Subgroup G) (g : G) :
    (quotientClosedNormalClosureSumElimEquivOfIsEmptyRight S₁ S₂).symm (QuotientGroup.mk g) =
      QuotientGroup.mk g := by
  rfl

end SumElim

/-! ### 5. Private Concrete Checks on Discrete `Multiplicative (ZMod 2)` -/

section ConcreteChecks

private theorem closedNormalClosure_zmodTwo_discrete_checks :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let _ : IsTopologicalGroup (Multiplicative (ZMod 2)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let S₀ : Empty → Subgroup (Multiplicative (ZMod 2)) := Empty.elim
    let S₁ : Unit → Subgroup (Multiplicative (ZMod 2)) := fun _ ↦ ⊤
    closedNormalClosure S₀ = ⊥ ∧
      closedNormalClosureMk S₀ g₁ ≠ 1 ∧
      closedNormalClosure S₁ = ⊤ ∧
      closedNormalClosureMk S₁ g₁ = 1 := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : IsTopologicalGroup (Multiplicative (ZMod 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let S₀ : Empty → Subgroup (Multiplicative (ZMod 2)) := Empty.elim
  let S₁ : Unit → Subgroup (Multiplicative (ZMod 2)) := fun _ ↦ ⊤
  have hS₀ : closedNormalClosure S₀ = ⊥ := closedNormalClosure_of_isEmpty S₀
  have hg₁ : g₁ ≠ 1 := by decide
  have hmk₀ : closedNormalClosureMk S₀ g₁ ≠ 1 := by
    intro h
    have hmem : g₁ ∈ closedNormalClosure S₀ := (QuotientGroup.eq_one_iff g₁).mp h
    rw [hS₀, _root_.Subgroup.mem_bot] at hmem
    exact hg₁ hmem
  have hS₁ : closedNormalClosure S₁ = ⊤ :=
    top_unique (le_closedNormalClosure S₁ ())
  have hmk₁ : closedNormalClosureMk S₁ g₁ = 1 := by
    rw [closedNormalClosureMk_apply, QuotientGroup.eq_one_iff, hS₁]
    trivial
  exact ⟨hS₀, hmk₀, hS₁, hmk₁⟩

example :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let _ : IsTopologicalGroup (Multiplicative (ZMod 2)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let Sbot : Unit → Subgroup (Multiplicative (ZMod 2)) := fun _ ↦ ⊥
    let Sempty : Empty → Subgroup (Multiplicative (ZMod 2)) := Empty.elim
    let Stop : Unit → Subgroup (Multiplicative (ZMod 2)) := fun _ ↦ ⊤
    closedNormalClosure (Sum.elim Sbot Sempty) = ⊥ ∧
      quotientClosedNormalClosureSumElimEquivOfIsEmptyRight Sbot Sempty
        (QuotientGroup.mk g₁) ≠ 1 ∧
      closedNormalClosure (Sum.elim Sbot Stop) = ⊤ := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : IsTopologicalGroup (Multiplicative (ZMod 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let Sbot : Unit → Subgroup (Multiplicative (ZMod 2)) := fun _ ↦ ⊥
  let Sempty : Empty → Subgroup (Multiplicative (ZMod 2)) := Empty.elim
  let Stop : Unit → Subgroup (Multiplicative (ZMod 2)) := fun _ ↦ ⊤
  have hbot : closedNormalClosure Sbot = ⊥ :=
    le_antisymm
      ((closedNormalClosure_le_iff
        (by simp only [_root_.Subgroup.coe_bot, isClosed_singleton])).mpr fun _ ↦ le_rfl)
      bot_le
  have hse : closedNormalClosure (Sum.elim Sbot Sempty) = ⊥ := by
    rw [closedNormalClosure_sumElim_of_isEmpty_right, hbot]
  have hne : quotientClosedNormalClosureSumElimEquivOfIsEmptyRight Sbot Sempty
      (QuotientGroup.mk g₁) ≠ 1 := by
    rw [quotientClosedNormalClosureSumElimEquivOfIsEmptyRight_mk, Ne, QuotientGroup.eq_one_iff,
      hbot, _root_.Subgroup.mem_bot]
    decide
  have htop : closedNormalClosure (Sum.elim Sbot Stop) = ⊤ :=
    top_unique (le_closedNormalClosure_sumElim_inr Sbot Stop ())
  exact ⟨hse, hne, htop⟩

end ConcreteChecks

end PaperLib.Subgroup
