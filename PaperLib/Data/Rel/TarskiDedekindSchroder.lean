module

public import PaperLib.Logic.NonClassical.ComplexAlgebra
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.BooleanAlgebra

import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Atoms
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.TFAE

/-!
# Tarski Relation Algebras, Dedekind's Modular Law, and Canonical Extensions

This module develops an explicit operation-parametrized calculus for Tarski's abstract relation
algebras. Parametrizing `IsBooleanMonoidConv` and `IsTarskiRelationAlgebra` by explicit operations
`(comp, conv, relId)` on a `BooleanAlgebra A` lets full set relations, atomic complex algebras,
and Cayley group algebras coexist cleanly.

## Main declarations

- `IsBooleanMonoidConv`, `IsTarskiRelationAlgebra`, `relDom`, `relCod`, `toRelationAlgebra`,
  `toRelAlg`: operation-parametrized Tarski relation algebra calculus and upstream bridges.
- `rel_dedekindModular_tfae`, `rel_dedekindModular_schroderCycle_iff`,
  `dualBool_not_tarskiRelationAlgebra`: Dedekind–Schröder–Tarski equivalences and 4-element witness.
- `setRel_isTarskiRelationAlgebra`, `fullRelAlgebra_isTarskiRelationAlgebra`: concrete full
  relation algebra on `SetRel α α` and bridge for `FullRelAlgebra α`.
- `IsUnivalentRel`, `IsTotalRel`, `IsInjectiveRel`, `IsSurjectiveRel`, `IsMappingRel`,
  `IsBijectiveRel`, `IsPreorderRel`, `IsEquivRel`, `IsDifunctionalRel`,
  `rel_functionalInjective_difunctional_char`, `setRel_fin2_separating_examples`: point-free and
  concrete `SetRel α α` relational predicate characterizations (including Riguet's rectangle rule).
- `atomicComplex_isTarskiRelationAlgebra`, `atomicComplex_relComp_sSup_left`,
  `atomicComplex_relComp_sSup_right`, `jonssonTarski_atomicRelAlg_canonicalExt`,
  `canonicalExtMap_bijective_complete`: Jónsson–Tarski complex algebra on
  `RelationAlgebra.ComplexAlgebra` (with full associativity and arbitrary join distributivity) and
  canonical extension.
- `cayleyGroupComp`, `cayleyGroupConv`, `cayleyGroupId`, `cayleyGroup_isTarskiRelationAlgebra`,
  `cayleyGroup_integral_and_simple`, `cayleyRep`, `cayleyGroup_proper_representation`,
  `cayleyGroup_perm_fin3_noncommutative`: Cayley's integral simple group relation algebra and
  proper representation.
-/

public section

namespace PaperLib.Data.Rel.TarskiDedekindSchroder

universe u v

open scoped PaperLib

/-! ### Section 1: Base Boolean Monoid with Involution and Tarski Relation Algebras -/

/-- A Boolean algebra with associative, unital, join-distributive, `⊥`-annihilating composition
`comp` and involutive, contravariant, join-distributive converse `conv`. -/
structure IsBooleanMonoidConv (A : Type u) [BooleanAlgebra A]
    (comp : A → A → A) (conv : A → A) (relId : A) : Prop where
  /-- Associativity of relational composition. -/
  comp_assoc : ∀ x y z : A, comp (comp x y) z = comp x (comp y z)
  /-- Left identity law for `relId`. -/
  comp_id_left : ∀ x : A, comp relId x = x
  /-- Right identity law for `relId`. -/
  comp_id_right : ∀ x : A, comp x relId = x
  /-- Left distributivity of composition over binary joins. -/
  comp_sup_left : ∀ x y z : A, comp (x ⊔ y) z = comp x z ⊔ comp y z
  /-- Right distributivity of composition over binary joins. -/
  comp_sup_right : ∀ x y z : A, comp x (y ⊔ z) = comp x y ⊔ comp x z
  /-- Left annihilation of `⊥` under composition. -/
  comp_bot_left : ∀ x : A, comp ⊥ x = ⊥
  /-- Right annihilation of `⊥` under composition. -/
  comp_bot_right : ∀ x : A, comp x ⊥ = ⊥
  /-- Involutivity of converse. -/
  conv_involutive : ∀ x : A, conv (conv x) = x
  /-- Contravariance of converse over composition. -/
  conv_comp : ∀ x y : A, conv (comp x y) = comp (conv y) (conv x)
  /-- Distributivity of converse over binary joins. -/
  conv_sup : ∀ x y : A, conv (x ⊔ y) = conv x ⊔ conv y

/-- Tarski's abstract relation algebra axioms extending `IsBooleanMonoidConv` with the left
De Morgan–Schröder equivalence. -/
structure IsTarskiRelationAlgebra (A : Type u) [BooleanAlgebra A]
    (comp : A → A → A) (conv : A → A) (relId : A) : Prop
    extends IsBooleanMonoidConv A comp conv relId where
  /-- The left De Morgan–Schröder (Peirce) equivalence. -/
  schroder_left : ∀ x y z : A, comp x y ⊓ z = ⊥ ↔ comp (conv x) z ⊓ y = ⊥

section BooleanMonoidConvCalculus

variable {A : Type u} [BooleanAlgebra A] {comp : A → A → A} {conv : A → A} {relId : A}
variable (hM : IsBooleanMonoidConv A comp conv relId)
include hM

/-- Converse is monotone in any `IsBooleanMonoidConv`. -/
theorem conv_mono {x y : A} (h : x ≤ y) : conv x ≤ conv y :=
  sup_eq_right.mp (by rw [← hM.conv_sup, sup_eq_right.mpr h])

/-- Converse is self-adjoint with respect to the Boolean order. -/
theorem conv_le_iff {x y : A} : conv x ≤ y ↔ x ≤ conv y :=
  ⟨fun h => by simpa [hM.conv_involutive] using conv_mono hM h,
   fun h => by simpa [hM.conv_involutive] using conv_mono hM h⟩

/-- Converse preserves and reflects the Boolean order. -/
theorem conv_le_conv_iff {x y : A} : conv x ≤ conv y ↔ x ≤ y :=
  (conv_le_iff hM).trans (by rw [hM.conv_involutive])

/-- Converse is injective. -/
theorem conv_inj {x y : A} (h : conv x = conv y) : x = y := by
  simpa [hM.conv_involutive] using congrArg conv h

/-- Converse preserves the bottom element `⊥`. -/
theorem conv_bot : conv (⊥ : A) = ⊥ := le_bot_iff.mp ((conv_le_iff hM).mpr bot_le)

/-- Converse vanishes if and only if its argument vanishes. -/
theorem conv_eq_bot_iff {x : A} : conv x = ⊥ ↔ x = ⊥ :=
  ⟨fun h => conv_inj hM (h.trans (conv_bot hM).symm), fun h => h ▸ conv_bot hM⟩

/-- Converse preserves the top element `⊤`. -/
theorem conv_top : conv (⊤ : A) = ⊤ := top_le_iff.mp ((conv_le_iff hM).mp le_top)

/-- Converse distributes over binary meets. -/
theorem conv_inf (x y : A) : conv (x ⊓ y) = conv x ⊓ conv y :=
  le_antisymm (le_inf (conv_mono hM inf_le_left) (conv_mono hM inf_le_right))
    ((conv_le_iff hM).mp (le_inf ((conv_le_iff hM).mpr inf_le_left)
      ((conv_le_iff hM).mpr inf_le_right)))

/-- Converse commutes with Boolean complementation. -/
theorem conv_compl (x : A) : conv xᶜ = (conv x)ᶜ :=
  IsCompl.eq_compl
    ⟨disjoint_iff.mpr (by rw [← conv_inf hM, compl_inf_eq_bot, conv_bot hM]),
     codisjoint_iff.mpr (by rw [← hM.conv_sup, compl_sup_eq_top, conv_top hM])⟩

/-- Converse distributes over set difference. -/
theorem conv_sdiff (x y : A) : conv (x \ y) = conv x \ conv y := by
  rw [sdiff_eq, sdiff_eq, conv_inf hM, conv_compl hM]

/-- Converse fixes the relational identity element. -/
theorem conv_id : conv relId = relId := by
  simpa [hM.comp_id_right, hM.conv_involutive] using (hM.conv_comp (conv relId) relId).symm

/-- Composition is monotone in its left argument. -/
theorem comp_mono_left {x₁ x₂ : A} (y : A) (hx : x₁ ≤ x₂) : comp x₁ y ≤ comp x₂ y :=
  sup_eq_right.mp (by rw [← hM.comp_sup_left, sup_eq_right.mpr hx])

/-- Composition is monotone in its right argument. -/
theorem comp_mono_right (x : A) {y₁ y₂ : A} (hy : y₁ ≤ y₂) : comp x y₁ ≤ comp x y₂ :=
  sup_eq_right.mp (by rw [← hM.comp_sup_right, sup_eq_right.mpr hy])

/-- Composition is monotone in both arguments. -/
theorem comp_mono {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : comp x₁ y₁ ≤ comp x₂ y₂ :=
  (comp_mono_left hM y₁ hx).trans (comp_mono_right hM x₂ hy)

/-- Converse preserves the `IsAtom` predicate. -/
theorem isAtom_conv_iff {a : A} : IsAtom (conv a) ↔ IsAtom a := by
  refine ⟨fun ha => ⟨fun h => ha.1 (h ▸ conv_bot hM), fun b hb => ?_⟩,
    fun ha => ⟨fun h => ha.1 ((conv_eq_bot_iff hM).mp h), fun b hb => ?_⟩⟩
  · exact (conv_eq_bot_iff hM).mp (ha.2 _ (lt_of_le_of_ne (conv_mono hM hb.le)
      fun h => hb.ne (conv_inj hM h)))
  · exact (conv_eq_bot_iff hM).mp (ha.2 _ (lt_of_le_of_ne
      ((conv_le_iff hM).mpr hb.le) fun h => hb.ne (by rw [← hM.conv_involutive b, h])))

end BooleanMonoidConvCalculus

/-! ### Section 2: Dedekind's Modular Law and De Morgan–Schröder Equivalences -/

section DedekindSchroderEquivalence

variable {A : Type u} [BooleanAlgebra A] {comp : A → A → A} {conv : A → A} {relId : A}
variable (hM : IsBooleanMonoidConv A comp conv relId)
include hM

private theorem schroder_right_of_left
    (hL : ∀ x y z : A, comp x y ⊓ z = ⊥ ↔ comp (conv x) z ⊓ y = ⊥) :
    ∀ x y z : A, comp x y ⊓ z = ⊥ ↔ comp z (conv y) ⊓ x = ⊥ := fun x y z =>
  calc comp x y ⊓ z = ⊥ ↔ conv (comp x y ⊓ z) = ⊥ := (conv_eq_bot_iff hM).symm
    _ ↔ comp (conv (conv y)) (conv z) ⊓ conv x = ⊥ := by
      rw [conv_inf hM, hM.conv_comp]; exact hL (conv y) (conv x) (conv z)
    _ ↔ conv (comp y (conv z) ⊓ conv x) = ⊥ := by
      rw [hM.conv_involutive]; exact (conv_eq_bot_iff hM).symm
    _ ↔ comp z (conv y) ⊓ x = ⊥ := by
      rw [conv_inf hM, hM.conv_comp, hM.conv_involutive, hM.conv_involutive]

private theorem schroder_left_of_right
    (hR : ∀ x y z : A, comp x y ⊓ z = ⊥ ↔ comp z (conv y) ⊓ x = ⊥) :
    ∀ x y z : A, comp x y ⊓ z = ⊥ ↔ comp (conv x) z ⊓ y = ⊥ := fun x y z =>
  calc comp x y ⊓ z = ⊥ ↔ conv (comp x y ⊓ z) = ⊥ := (conv_eq_bot_iff hM).symm
    _ ↔ comp (conv z) (conv (conv x)) ⊓ conv y = ⊥ := by
      rw [conv_inf hM, hM.conv_comp]; exact hR (conv y) (conv x) (conv z)
    _ ↔ conv (comp (conv z) x ⊓ conv y) = ⊥ := by
      rw [hM.conv_involutive]; exact (conv_eq_bot_iff hM).symm
    _ ↔ comp (conv x) z ⊓ y = ⊥ := by
      rw [conv_inf hM, hM.conv_comp, hM.conv_involutive, hM.conv_involutive]

private theorem schroder_right_of_dedekind_left
    (hD : ∀ x y z : A, comp x y ⊓ z ≤ comp (x ⊓ comp z (conv y)) y) :
    ∀ x y z : A, comp x y ⊓ z = ⊥ ↔ comp z (conv y) ⊓ x = ⊥ := by
  have hmp : ∀ x y z : A, comp z (conv y) ⊓ x = ⊥ → comp x y ⊓ z = ⊥ := fun x y z h =>
    le_bot_iff.mp <| (hD x y z).trans (by rw [inf_comm, h, hM.comp_bot_left])
  exact fun x y z => ⟨fun h => hmp z (conv y) x (by rwa [hM.conv_involutive]), hmp x y z⟩

private theorem schroder_left_of_dedekind_right
    (hD : ∀ x y z : A, comp x y ⊓ z ≤ comp x (y ⊓ comp (conv x) z)) :
    ∀ x y z : A, comp x y ⊓ z = ⊥ ↔ comp (conv x) z ⊓ y = ⊥ := by
  have hmp : ∀ x y z : A, comp (conv x) z ⊓ y = ⊥ → comp x y ⊓ z = ⊥ := fun x y z h =>
    le_bot_iff.mp <| (hD x y z).trans (by rw [inf_comm, h, hM.comp_bot_right])
  exact fun x y z => ⟨fun h => hmp (conv x) z y (by rwa [hM.conv_involutive]), hmp x y z⟩

private theorem dedekind_symm_of_schroder_cycle
    (hS : ∀ x y z : A,
      (comp x y ⊓ z = ⊥ ↔ comp (conv x) z ⊓ y = ⊥) ∧
      (comp x y ⊓ z = ⊥ ↔ comp z (conv y) ⊓ x = ⊥)) :
    ∀ x y z : A, comp x y ⊓ z ≤ comp (x ⊓ comp z (conv y)) (y ⊓ comp (conv x) z) := by
  intro x y z
  let a := x ⊓ comp z (conv y); let x' := x \ comp z (conv y)
  let b := y ⊓ comp (conv x) z; let y' := y \ comp (conv x) z
  have hx : a ⊔ x' = x := by
    change (x ⊓ comp z (conv y)) ⊔ (x \ comp z (conv y)) = x
    rw [sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  have hy : b ⊔ y' = y := by
    change (y ⊓ comp (conv x) z) ⊔ (y \ comp (conv x) z) = y
    rw [sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  have hx'_d : comp x' y ⊓ z = ⊥ := (hS x' y z).2.mpr (by
    change comp z (conv y) ⊓ (x \ comp z (conv y)) = ⊥
    rw [sdiff_eq, inf_left_comm, inf_compl_eq_bot, inf_bot_eq])
  have hy'_d : comp x y' ⊓ z = ⊥ := (hS x y' z).1.mpr (by
    change comp (conv x) z ⊓ (y \ comp (conv x) z) = ⊥
    rw [sdiff_eq, inf_left_comm, inf_compl_eq_bot, inf_bot_eq])
  have hay'_d : comp a y' ⊓ z = ⊥ :=
    le_bot_iff.mp <| hy'_d ▸ inf_le_inf_right z (comp_mono_left hM y' inf_le_left)
  have hsplit : comp x y = comp a b ⊔ comp a y' ⊔ comp x' y := by
    rw [← hx, hM.comp_sup_left, ← hy, hM.comp_sup_right]
  calc comp x y ⊓ z = ((comp a b ⊓ z) ⊔ (comp a y' ⊓ z)) ⊔ (comp x' y ⊓ z) := by
        rw [hsplit, inf_sup_right, inf_sup_right]
    _ = comp a b ⊓ z := by rw [hay'_d, hx'_d, sup_bot_eq, sup_bot_eq]
    _ ≤ comp a b := inf_le_left

/-- Equivalence of Dedekind's symmetric and one-sided modular laws, the De Morgan–Schröder cycle,
Tarski residuation inequalities, and Galois residual adjunctions in any `IsBooleanMonoidConv`. -/
theorem rel_dedekindModular_tfae :
    List.TFAE [
      (∀ x y z : A, comp x y ⊓ z ≤ comp (x ⊓ comp z (conv y)) (y ⊓ comp (conv x) z)),
      (∀ x y z : A, comp x y ⊓ z ≤ comp (x ⊓ comp z (conv y)) y),
      (∀ x y z : A, comp x y ⊓ z ≤ comp x (y ⊓ comp (conv x) z)),
      (∀ x y z : A,
        (comp x y ⊓ z = ⊥ ↔ comp (conv x) z ⊓ y = ⊥) ∧
        (comp x y ⊓ z = ⊥ ↔ comp z (conv y) ⊓ x = ⊥)),
      (∀ x y z : A, comp x y ⊓ z = ⊥ ↔ comp (conv x) z ⊓ y = ⊥),
      (∀ x y : A, comp (conv x) (comp x y)ᶜ ≤ yᶜ ∧ comp (comp x y)ᶜ (conv y) ≤ xᶜ),
      (∀ x y z : A,
        (comp x y ≤ z ↔ y ≤ (comp (conv x) zᶜ)ᶜ) ∧
        (comp x y ≤ z ↔ x ≤ (comp zᶜ (conv y))ᶜ))
    ] := by
  tfae_have 1 → 2 := fun h x y z => (h x y z).trans (comp_mono_right hM _ inf_le_left)
  tfae_have 1 → 3 := fun h x y z => (h x y z).trans (comp_mono_left hM _ inf_le_left)
  tfae_have 2 → 5 := fun h =>
    schroder_left_of_right hM (schroder_right_of_dedekind_left hM h)
  tfae_have 3 → 5 := fun h => schroder_left_of_dedekind_right hM h
  tfae_have 5 → 4 := fun h x y z => ⟨h x y z, schroder_right_of_left hM h x y z⟩
  tfae_have 4 → 6 := fun h x y =>
    ⟨le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ((h x y (comp x y)ᶜ).1.mp inf_compl_eq_bot)),
     le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ((h x y (comp x y)ᶜ).2.mp inf_compl_eq_bot))⟩
  tfae_have 6 → 7 := fun h x y z =>
    ⟨⟨fun hle => le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr <| le_bot_iff.mp <|
      (inf_le_inf_right y (comp_mono_right hM (conv x) (compl_le_compl hle))).trans
      ((inf_le_inf_right y (h x y).1).trans compl_inf_eq_bot.le)),
      fun hle => (comp_mono_right hM x hle).trans
        (by simpa [hM.conv_involutive, compl_compl] using (h (conv x) zᶜ).1)⟩,
     ⟨fun hle => le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr <| le_bot_iff.mp <|
      (inf_le_inf_right x (comp_mono_left hM (conv y) (compl_le_compl hle))).trans
      ((inf_le_inf_right x (h x y).2).trans compl_inf_eq_bot.le)),
      fun hle => (comp_mono_left hM y hle).trans
        (by simpa [hM.conv_involutive, compl_compl] using (h zᶜ (conv y)).2)⟩⟩
  tfae_have 7 → 4 := fun h x y z =>
    ⟨calc comp x y ⊓ z = ⊥ ↔ comp x y ≤ zᶜ := by rw [← disjoint_iff, ← le_compl_iff_disjoint_right]
        _ ↔ y ≤ (comp (conv x) zᶜᶜ)ᶜ := (h x y zᶜ).1
        _ ↔ comp (conv x) z ⊓ y = ⊥ := by
          rw [compl_compl, le_compl_iff_disjoint_left, disjoint_iff],
     calc comp x y ⊓ z = ⊥ ↔ comp x y ≤ zᶜ := by rw [← disjoint_iff, ← le_compl_iff_disjoint_right]
        _ ↔ x ≤ (comp zᶜᶜ (conv y))ᶜ := (h x y zᶜ).2
        _ ↔ comp z (conv y) ⊓ x = ⊥ := by
          rw [compl_compl, le_compl_iff_disjoint_left, disjoint_iff]⟩
  tfae_have 4 → 1 := fun h => dedekind_symm_of_schroder_cycle hM h
  tfae_finish

/-- Direct equivalence between Dedekind's symmetric modular law and the full De Morgan–Schröder
cycle in any `IsBooleanMonoidConv`. -/
theorem rel_dedekindModular_schroderCycle_iff :
    (∀ x y z : A, comp x y ⊓ z ≤ comp (x ⊓ comp z (conv y)) (y ⊓ comp (conv x) z)) ↔
      (∀ x y z : A,
        (comp x y ⊓ z = ⊥ ↔ comp (conv x) z ⊓ y = ⊥) ∧
        (comp x y ⊓ z = ⊥ ↔ comp z (conv y) ⊓ x = ⊥)) :=
  (rel_dedekindModular_tfae hM).out 1 4

end DedekindSchroderEquivalence

section DomCodDefs

variable {A : Type u} [BooleanAlgebra A]

/-- Domain projection `relDom comp conv relId x = relId ⊓ comp x (conv x)`. -/
def relDom (comp : A → A → A) (conv : A → A) (relId : A) (x : A) : A := relId ⊓ comp x (conv x)

/-- Codomain projection `relCod comp conv relId x = relId ⊓ comp (conv x) x`. -/
def relCod (comp : A → A → A) (conv : A → A) (relId : A) (x : A) : A := relId ⊓ comp (conv x) x

/-- Unapplied definitional identity for `relDom`. -/
theorem relDom_def (comp : A → A → A) (conv : A → A) (relId : A) :
    relDom comp conv relId = fun x => relId ⊓ comp x (conv x) := by rfl

/-- Unapplied definitional identity for `relCod`. -/
theorem relCod_def (comp : A → A → A) (conv : A → A) (relId : A) :
    relCod comp conv relId = fun x => relId ⊓ comp (conv x) x := by rfl

/-- Applied evaluation lemma for `relDom`. -/
@[simp] theorem relDom_apply (comp : A → A → A) (conv : A → A) (relId : A) (x : A) :
    relDom comp conv relId x = relId ⊓ comp x (conv x) := by rfl

/-- Applied evaluation lemma for `relCod`. -/
@[simp] theorem relCod_apply (comp : A → A → A) (conv : A → A) (relId : A) (x : A) :
    relCod comp conv relId x = relId ⊓ comp (conv x) x := by rfl

/-- The domain projection is a subidentity element. -/
theorem relDom_le_id (comp : A → A → A) (conv : A → A) (relId : A) (x : A) :
    relDom comp conv relId x ≤ relId := inf_le_left

/-- The codomain projection is a subidentity element. -/
theorem relCod_le_id (comp : A → A → A) (conv : A → A) (relId : A) (x : A) :
    relCod comp conv relId x ≤ relId := inf_le_left

end DomCodDefs

section TarskiCalculus

variable {A : Type u} [BooleanAlgebra A] {comp : A → A → A} {conv : A → A} {relId : A}
variable (hR : IsTarskiRelationAlgebra A comp conv relId)
include hR

/-- Right De Morgan–Schröder equivalence in a Tarski relation algebra. -/
theorem schroder_right (x y z : A) : comp x y ⊓ z = ⊥ ↔ comp z (conv y) ⊓ x = ⊥ :=
  schroder_right_of_left hR.toIsBooleanMonoidConv hR.schroder_left x y z

/-- Dedekind's symmetric modular law in a Tarski relation algebra. -/
theorem dedekind_modular (x y z : A) :
    comp x y ⊓ z ≤ comp (x ⊓ comp z (conv y)) (y ⊓ comp (conv x) z) :=
  dedekind_symm_of_schroder_cycle hR.toIsBooleanMonoidConv
    (fun a b c => ⟨hR.schroder_left a b c, schroder_right hR a b c⟩) x y z

/-- Left Tarski residuation inequality: `x˘ ; (x ; y)ᶜ ≤ yᶜ`. -/
theorem tarski_residuation_left (x y : A) : comp (conv x) (comp x y)ᶜ ≤ yᶜ :=
  le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ((hR.schroder_left x y (comp x y)ᶜ).mp
    inf_compl_eq_bot))

/-- Right Tarski residuation inequality: `(x ; y)ᶜ ; y˘ ≤ xᶜ`. -/
theorem tarski_residuation_right (x y : A) : comp (comp x y)ᶜ (conv y) ≤ xᶜ :=
  le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr
    ((schroder_right hR x y (comp x y)ᶜ).mp inf_compl_eq_bot))

/-- Galois right-residual characterization of relational composition. -/
theorem comp_le_iff_le_right_residual (x y z : A) : comp x y ≤ z ↔ y ≤ (comp (conv x) zᶜ)ᶜ := by
  rw [← compl_compl z, le_compl_iff_disjoint_right, disjoint_iff, hR.schroder_left,
    ← disjoint_iff, ← le_compl_iff_disjoint_left, compl_compl]

/-- Galois left-residual characterization of relational composition. -/
theorem comp_le_iff_le_left_residual (x y z : A) : comp x y ≤ z ↔ x ≤ (comp zᶜ (conv y))ᶜ := by
  rw [← compl_compl z, le_compl_iff_disjoint_right, disjoint_iff, schroder_right hR,
    ← disjoint_iff, ← le_compl_iff_disjoint_left, compl_compl]

/-- Every subidentity element `e ≤ relId` is symmetric (`conv e = e`). -/
theorem conv_eq_self_of_le_id {e : A} (he : e ≤ relId) : conv e = e := by
  have hle : e ≤ conv e := calc
    e = comp relId e ⊓ e := by rw [hR.comp_id_left, inf_idem]
    _ ≤ comp (relId ⊓ comp e (conv e)) (e ⊓ comp (conv relId) e) :=
      dedekind_modular hR relId e e
    _ ≤ comp (comp e (conv e)) relId :=
      comp_mono hR.toIsBooleanMonoidConv inf_le_right (inf_le_left.trans he)
    _ ≤ conv e := by
      rw [hR.comp_id_right]
      exact (comp_mono_left hR.toIsBooleanMonoidConv (conv e) he).trans (hR.comp_id_left _).le
  exact le_antisymm ((conv_le_iff hR.toIsBooleanMonoidConv).mpr hle) hle

/-- Composition of subidentity elements agrees with their Boolean meet. -/
theorem comp_eq_inf_of_le_id {e f : A} (he : e ≤ relId) (hf : f ≤ relId) : comp e f = e ⊓ f := by
  refine le_antisymm (le_inf
    ((comp_mono_right hR.toIsBooleanMonoidConv e hf).trans (hR.comp_id_right e).le)
    ((comp_mono_left hR.toIsBooleanMonoidConv f he).trans (hR.comp_id_left f).le)) ?_
  calc e ⊓ f = comp e relId ⊓ f := by rw [hR.comp_id_right]
    _ ≤ comp (e ⊓ comp f (conv relId)) (relId ⊓ comp (conv e) f) :=
      dedekind_modular hR e relId f
    _ ≤ comp e (comp (conv e) f) :=
      comp_mono hR.toIsBooleanMonoidConv inf_le_left inf_le_right
    _ ≤ comp e f := by
      have h1 := comp_mono_right hR.toIsBooleanMonoidConv e
        (comp_mono_left hR.toIsBooleanMonoidConv f (conv_mono hR.toIsBooleanMonoidConv he))
      rwa [conv_id hR.toIsBooleanMonoidConv, hR.comp_id_left] at h1

/-- Subidentity elements are idempotent under composition. -/
theorem comp_self_of_le_id {e : A} (he : e ≤ relId) : comp e e = e := by
  rw [comp_eq_inf_of_le_id hR he he, inf_idem]

/-- Subidentity elements commute under composition. -/
theorem comp_comm_of_le_id {e f : A} (he : e ≤ relId) (hf : f ≤ relId) : comp e f = comp f e := by
  rw [comp_eq_inf_of_le_id hR he hf, comp_eq_inf_of_le_id hR hf he, inf_comm]

/-- Domain of `⊥` is `⊥`. -/
theorem relDom_bot : relDom comp conv relId (⊥ : A) = ⊥ := by
  rw [relDom_apply, hR.comp_bot_left, inf_bot_eq]

/-- Codomain of `⊥` is `⊥`. -/
theorem relCod_bot : relCod comp conv relId (⊥ : A) = ⊥ := by
  rw [relCod_apply, hR.comp_bot_right, inf_bot_eq]

/-- Domain of `relId` is `relId`. -/
theorem relDom_id : relDom comp conv relId relId = relId := by
  rw [relDom_apply, conv_id hR.toIsBooleanMonoidConv, hR.comp_id_left, inf_idem]

/-- Codomain of `relId` is `relId`. -/
theorem relCod_id : relCod comp conv relId relId = relId := by
  rw [relCod_apply, conv_id hR.toIsBooleanMonoidConv, hR.comp_id_left, inf_idem]

/-- Domain of a converse is the codomain. -/
theorem relDom_conv (x : A) : relDom comp conv relId (conv x) = relCod comp conv relId x := by
  rw [relDom_apply, relCod_apply, hR.conv_involutive]

/-- Codomain of a converse is the domain. -/
theorem relCod_conv (x : A) : relCod comp conv relId (conv x) = relDom comp conv relId x := by
  rw [relCod_apply, relDom_apply, hR.conv_involutive]

/-- Domain projection is monotone. -/
theorem relDom_mono {x y : A} (h : x ≤ y) : relDom comp conv relId x ≤ relDom comp conv relId y :=
  inf_le_inf_left relId
    (comp_mono hR.toIsBooleanMonoidConv h (conv_mono hR.toIsBooleanMonoidConv h))

/-- Codomain projection is monotone. -/
theorem relCod_mono {x y : A} (h : x ≤ y) : relCod comp conv relId x ≤ relCod comp conv relId y :=
  inf_le_inf_left relId
    (comp_mono hR.toIsBooleanMonoidConv (conv_mono hR.toIsBooleanMonoidConv h) h)

/-- Composing an element on the left with its domain projection leaves it unchanged. -/
theorem relDom_comp_self (x : A) : comp (relDom comp conv relId x) x = x := by
  refine le_antisymm ((comp_mono_left hR.toIsBooleanMonoidConv x inf_le_left).trans
    (hR.comp_id_left x).le) ?_
  calc x = comp relId x ⊓ x := by rw [hR.comp_id_left, inf_idem]
    _ ≤ comp (relId ⊓ comp x (conv x)) (x ⊓ comp (conv relId) x) :=
      dedekind_modular hR relId x x
    _ ≤ comp (relDom comp conv relId x) x :=
      comp_mono_right hR.toIsBooleanMonoidConv _ inf_le_left

/-- Composing an element on the right with its codomain projection leaves it unchanged. -/
theorem comp_relCod_self (x : A) : comp x (relCod comp conv relId x) = x := by
  apply conv_inj hR.toIsBooleanMonoidConv
  rw [hR.conv_comp, conv_eq_self_of_le_id hR (relCod_le_id comp conv relId x),
    ← relDom_conv hR, relDom_comp_self hR]

/-- Every element satisfies `x ≤ (x ; x˘) ; x`. -/
theorem le_comp_conv_comp_self (x : A) : x ≤ comp (comp x (conv x)) x :=
  (relDom_comp_self hR x).symm.le.trans (comp_mono_left hR.toIsBooleanMonoidConv x inf_le_right)

/-- Domain vanishes if and only if the element vanishes. -/
theorem relDom_eq_bot_iff {x : A} : relDom comp conv relId x = ⊥ ↔ x = ⊥ :=
  ⟨fun h => by rw [← relDom_comp_self hR x, h, hR.comp_bot_left], fun h => h ▸ relDom_bot hR⟩

/-- Codomain vanishes if and only if the element vanishes. -/
theorem relCod_eq_bot_iff {x : A} : relCod comp conv relId x = ⊥ ↔ x = ⊥ :=
  ⟨fun h => by rw [← comp_relCod_self hR x, h, hR.comp_bot_right], fun h => h ▸ relCod_bot hR⟩

end TarskiCalculus

/-! #### Bridges to `PaperLib.RelationAlgebra` and `RelationAlgebra.RelAlg` -/

/-- Any `PaperLib.RelationAlgebra` satisfies `IsTarskiRelationAlgebra`. -/
theorem isTarskiRelationAlgebra_of_relationAlgebra {A : Type u}
    [R : PaperLib.RelationAlgebra A] :
    IsTarskiRelationAlgebra A (· * ·) star 1 where
  comp_assoc := mul_assoc; comp_id_left := one_mul; comp_id_right := mul_one
  comp_sup_left := PaperLib.RelationAlgebra.sup_mul
  comp_sup_right := PaperLib.RelationAlgebra.mul_sup
  comp_bot_left := PaperLib.RelationAlgebra.bot_mul
  comp_bot_right := PaperLib.RelationAlgebra.mul_bot
  conv_involutive := PaperLib.RelationAlgebra.star_involutive
  conv_comp := PaperLib.RelationAlgebra.star_mul
  conv_sup := PaperLib.RelationAlgebra.star_sup
  schroder_left x y z := by
    simpa [inf_comm] using PaperLib.RelationAlgebra.inf_mul_eq_bot_iff_left z x y

/-- Construct a `PaperLib.RelationAlgebra` from `IsTarskiRelationAlgebra`. -/
@[reducible, expose]
def toRelationAlgebra {A : Type u} [BooleanAlgebra A]
    {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) : PaperLib.RelationAlgebra A where
  toBooleanAlgebra := inferInstance
  toMonoid :=
    { mul := comp
      mul_assoc := hR.comp_assoc
      one := relId
      one_mul := hR.comp_id_left
      mul_one := hR.comp_id_right }
  toStar := { star := conv }
  star_involutive := hR.conv_involutive
  star_mul := hR.conv_comp
  sup_mul := hR.comp_sup_left
  star_sup := hR.conv_sup
  inf_mul_eq_bot_iff x y z := by
    change x ⊓ comp y z = ⊥ ↔ y ⊓ comp x (conv z) = ⊥
    simpa [inf_comm] using schroder_right hR y z x

/-- Operations in `toRelationAlgebra` coincide with `(comp, conv, relId)`. -/
theorem toRelationAlgebra_ops {A : Type u} [BooleanAlgebra A]
    {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) (x y : A) :
    (toRelationAlgebra hR).toMonoid.mul x y = comp x y ∧
    (toRelationAlgebra hR).toStar.star x = conv x ∧
    (toRelationAlgebra hR).toMonoid.one = relId := ⟨rfl, rfl, rfl⟩

/-- Any `RelationAlgebra.RelAlg` satisfies `IsTarskiRelationAlgebra`. -/
theorem isTarskiRelationAlgebra_of_relAlg {A : Type u} [BooleanAlgebra A]
    (R : RelationAlgebra.RelAlg A) :
    IsTarskiRelationAlgebra A R.relComp R.conv R.relId where
  comp_assoc := R.comp_assoc; comp_id_left := R.relId_comp; comp_id_right := R.comp_relId
  comp_sup_left := R.comp_sup_right; comp_sup_right := R.comp_sup_left
  comp_bot_left := R.bot_comp; comp_bot_right := R.comp_bot
  conv_involutive := R.conv_conv; conv_comp := @RelationAlgebra.conv_comp A _ R.toNonAssocRelAlg
  conv_sup := R.conv_sup; schroder_left := R.peirce_left'

/-- Construct a `RelationAlgebra.RelAlg` from `IsTarskiRelationAlgebra`. -/
@[reducible, expose]
def toRelAlg {A : Type u} [BooleanAlgebra A]
    {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) : RelationAlgebra.RelAlg A where
  relComp := comp; conv := conv; relId := relId; relId_comp := hR.comp_id_left
  comp_relId := hR.comp_id_right; conv_conv := hR.conv_involutive
  comp_sup_left := hR.comp_sup_right; comp_sup_right := hR.comp_sup_left
  bot_comp := hR.comp_bot_left; comp_bot := hR.comp_bot_right; conv_sup := hR.conv_sup
  conv_bot := conv_bot hR.toIsBooleanMonoidConv
  peirce_left' := hR.schroder_left; peirce_right' := schroder_right hR
  comp_assoc := hR.comp_assoc

/-- Operations in `toRelAlg` coincide with `(comp, conv, relId)`. -/
theorem toRelAlg_ops {A : Type u} [BooleanAlgebra A]
    {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) (x y : A) :
    (toRelAlg hR).relComp x y = comp x y ∧
    (toRelAlg hR).conv x = conv x ∧
    (toRelAlg hR).relId = relId := ⟨rfl, rfl, rfl⟩

/-! #### 4-Element `Bool × Bool` Sharpness Counterexample -/

/-- Composition for the 4-element Boolean dual-number monoid `Bool[ε]/(ε²)` on `Bool × Bool`. -/
def dualBoolComp (x y : Bool × Bool) : Bool × Bool :=
  (x.1 && y.1, (x.1 && y.2) || (x.2 && y.1))

/-- Definitional equation for `dualBoolComp`. -/
theorem dualBoolComp_def :
    dualBoolComp = fun x y => (x.1 && y.1, (x.1 && y.2) || (x.2 && y.1)) := by rfl

/-- Applied evaluation lemma for `dualBoolComp`. -/
@[simp] theorem dualBoolComp_apply (x y : Bool × Bool) :
    dualBoolComp x y = (x.1 && y.1, (x.1 && y.2) || (x.2 && y.1)) := by rfl

/-- The 4-element Boolean dual-number algebra `(Bool × Bool, dualBoolComp, id, (true, false))`
satisfies all `IsBooleanMonoidConv` axioms. -/
theorem dualBool_isBooleanMonoidConv :
    IsBooleanMonoidConv (Bool × Bool) dualBoolComp id (true, false) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

/-- Sharpness counterexample: the 4-element `IsBooleanMonoidConv` on `Bool × Bool` violates both
Dedekind's modular law and the De Morgan–Schröder equivalence. -/
theorem dualBool_not_tarskiRelationAlgebra :
    IsBooleanMonoidConv (Bool × Bool) dualBoolComp id (true, false) ∧
    ¬ (∀ x y z : Bool × Bool,
      dualBoolComp x y ⊓ z ≤
        dualBoolComp (x ⊓ dualBoolComp z (id y)) (y ⊓ dualBoolComp (id x) z)) ∧
    ¬ IsTarskiRelationAlgebra (Bool × Bool) dualBoolComp id (true, false) := by
  refine ⟨dualBool_isBooleanMonoidConv, fun hDed => ?_, fun hRA => ?_⟩
  · have h := hDed (false, true) (true, false) (false, true)
    simp only [dualBoolComp_apply, id_eq] at h
    exact (by decide : ¬ ((false, true) ⊓ (false, true) ≤
      ((false, true) ⊓ (false, true)) ⊓ (false, false) ⊔ (false, false)))
      (by simpa [Prod.le_def] using h)
  · have hS := hRA.schroder_left (false, true) (false, true) (true, false)
    simp only [dualBoolComp_apply, id_eq] at hS
    exact (by decide : ((false, true) : Bool × Bool) ≠ ⊥) (hS.mp (by decide))

/-! ### Section 3: Concrete Full Relation Algebra on `SetRel α α` -/

/-- The full binary relation algebra `(SetRel α α, SetRel.comp, SetRel.inv, SetRel.id)` is a
Tarski relation algebra for any type `α`. -/
theorem setRel_isTarskiRelationAlgebra (α : Type u) :
    IsTarskiRelationAlgebra (SetRel α α) SetRel.comp SetRel.inv SetRel.id where
  comp_assoc := SetRel.comp_assoc; comp_id_left := SetRel.id_comp; comp_id_right := SetRel.comp_id
  comp_sup_left R S T := by
    ext ⟨a, c⟩; simp only [SetRel.mem_comp, Set.mem_union, or_and_right, exists_or]
  comp_sup_right R S T := by
    ext ⟨a, c⟩; simp only [SetRel.mem_comp, Set.mem_union, and_or_left, exists_or]
  comp_bot_left R := by ext ⟨a, c⟩; simp [Set.bot_eq_empty]
  comp_bot_right R := by ext ⟨a, c⟩; simp [Set.bot_eq_empty]
  conv_involutive R := by ext ⟨a, b⟩; simp
  conv_comp := SetRel.inv_comp; conv_sup R S := by ext ⟨a, b⟩; simp
  schroder_left R S T := by
    simp only [Set.bot_eq_empty, Set.eq_empty_iff_forall_notMem,
      Set.mem_inter_iff, Prod.forall, SetRel.mem_comp, SetRel.mem_inv]
    exact ⟨fun h a b ⟨⟨c, hac, hcb⟩, hab⟩ => h c b ⟨⟨a, hac, hab⟩, hcb⟩,
      fun h a b ⟨⟨c, hac, hcb⟩, hab⟩ => h c b ⟨⟨a, hac, hab⟩, hcb⟩⟩

/-- `PaperLib.FullRelAlgebra α` is a Tarski relation algebra under its canonical operations. -/
theorem fullRelAlgebra_isTarskiRelationAlgebra (α : Type u) :
    IsTarskiRelationAlgebra (PaperLib.FullRelAlgebra α) (· * ·) star 1 :=
  isTarskiRelationAlgebra_of_relationAlgebra

/-- `PaperLib.FullRelAlgebra.ofSetRelOrderIso` intertwines composition, converse, and identity. -/
theorem fullRelAlgebra_bridge (α : Type u) (R S : SetRel α α) :
    PaperLib.FullRelAlgebra.ofSetRelOrderIso (SetRel.comp R S) =
      PaperLib.FullRelAlgebra.ofSetRelOrderIso R * PaperLib.FullRelAlgebra.ofSetRelOrderIso S ∧
    PaperLib.FullRelAlgebra.ofSetRelOrderIso R.inv =
      star (PaperLib.FullRelAlgebra.ofSetRelOrderIso R) ∧
    PaperLib.FullRelAlgebra.ofSetRelOrderIso (SetRel.id : SetRel α α) = 1 :=
  ⟨PaperLib.FullRelAlgebra.ext_mem fun ⟨_, _⟩ => by
      simp [PaperLib.FullRelAlgebra.mem_mul, PaperLib.FullRelAlgebra.ofSetRelOrderIso_apply,
        PaperLib.FullRelAlgebra.mem_ofSetRel, SetRel.mem_comp],
   PaperLib.FullRelAlgebra.ext_mem fun ⟨_, _⟩ => by
      simp [PaperLib.FullRelAlgebra.mem_star, PaperLib.FullRelAlgebra.ofSetRelOrderIso_apply,
        PaperLib.FullRelAlgebra.mem_ofSetRel, SetRel.mem_inv],
   PaperLib.FullRelAlgebra.ext_mem fun ⟨_, _⟩ => by
      simp [PaperLib.FullRelAlgebra.mem_one, PaperLib.FullRelAlgebra.ofSetRelOrderIso_apply,
        PaperLib.FullRelAlgebra.mem_ofSetRel, SetRel.mem_id]⟩

/-! ### Section 4: Point-Free Relational Predicates and Concrete Characterizations -/

section PointFreePredicatesDefs

variable {A : Type u} [BooleanAlgebra A]

/-- Point-free univalence (functionality / partial function): `R˘ ; R ≤ 1'`. -/
def IsUnivalentRel (comp : A → A → A) (conv : A → A) (relId : A) (R : A) : Prop :=
  comp (conv R) R ≤ relId

/-- Point-free totality (seriality): `1' ≤ R ; R˘`. -/
def IsTotalRel (comp : A → A → A) (conv : A → A) (relId : A) (R : A) : Prop :=
  relId ≤ comp R (conv R)

/-- Point-free injectivity (co-univalence): `R ; R˘ ≤ 1'`. -/
def IsInjectiveRel (comp : A → A → A) (conv : A → A) (relId : A) (R : A) : Prop :=
  comp R (conv R) ≤ relId

/-- Point-free surjectivity (co-totality): `1' ≤ R˘ ; R`. -/
def IsSurjectiveRel (comp : A → A → A) (conv : A → A) (relId : A) (R : A) : Prop :=
  relId ≤ comp (conv R) R

/-- Point-free mapping (total function): univalent and total. -/
def IsMappingRel (comp : A → A → A) (conv : A → A) (relId : A) (R : A) : Prop :=
  IsUnivalentRel comp conv relId R ∧ IsTotalRel comp conv relId R

/-- Point-free bijection: mapping, injective, and surjective. -/
def IsBijectiveRel (comp : A → A → A) (conv : A → A) (relId : A) (R : A) : Prop :=
  IsMappingRel comp conv relId R ∧ IsInjectiveRel comp conv relId R ∧
  IsSurjectiveRel comp conv relId R

/-- Point-free preorder: reflexive (`1' ≤ R`) and transitive (`R ; R ≤ R`). -/
def IsPreorderRel (comp : A → A → A) (relId : A) (R : A) : Prop := relId ≤ R ∧ comp R R ≤ R

/-- Point-free equivalence relation: preorder and symmetric (`R˘ ≤ R`). -/
def IsEquivRel (comp : A → A → A) (conv : A → A) (relId : A) (R : A) : Prop :=
  IsPreorderRel comp relId R ∧ conv R ≤ R

/-- Point-free difunctionality (Riguet's axiom): `(R ; R˘) ; R ≤ R`. -/
def IsDifunctionalRel (comp : A → A → A) (conv : A → A) (R : A) : Prop :=
  comp (comp R (conv R)) R ≤ R

/-- Unapplied definition of `IsUnivalentRel`. -/
theorem isUnivalentRel_def (comp : A → A → A) (conv : A → A) (relId : A) :
    IsUnivalentRel comp conv relId = fun R => comp (conv R) R ≤ relId := by rfl

/-- Characterization lemma for `IsUnivalentRel`. -/
@[simp] theorem isUnivalentRel_iff {comp : A → A → A} {conv : A → A} {relId R : A} :
    IsUnivalentRel comp conv relId R ↔ comp (conv R) R ≤ relId := by rfl

/-- Unapplied definition of `IsTotalRel`. -/
theorem isTotalRel_def (comp : A → A → A) (conv : A → A) (relId : A) :
    IsTotalRel comp conv relId = fun R => relId ≤ comp R (conv R) := by rfl

/-- Characterization lemma for `IsTotalRel`. -/
@[simp] theorem isTotalRel_iff {comp : A → A → A} {conv : A → A} {relId R : A} :
    IsTotalRel comp conv relId R ↔ relId ≤ comp R (conv R) := by rfl

/-- Unapplied definition of `IsInjectiveRel`. -/
theorem isInjectiveRel_def (comp : A → A → A) (conv : A → A) (relId : A) :
    IsInjectiveRel comp conv relId = fun R => comp R (conv R) ≤ relId := by rfl

/-- Characterization lemma for `IsInjectiveRel`. -/
@[simp] theorem isInjectiveRel_iff {comp : A → A → A} {conv : A → A} {relId R : A} :
    IsInjectiveRel comp conv relId R ↔ comp R (conv R) ≤ relId := by rfl

/-- Unapplied definition of `IsSurjectiveRel`. -/
theorem isSurjectiveRel_def (comp : A → A → A) (conv : A → A) (relId : A) :
    IsSurjectiveRel comp conv relId = fun R => relId ≤ comp (conv R) R := by rfl

/-- Characterization lemma for `IsSurjectiveRel`. -/
@[simp] theorem isSurjectiveRel_iff {comp : A → A → A} {conv : A → A} {relId R : A} :
    IsSurjectiveRel comp conv relId R ↔ relId ≤ comp (conv R) R := by rfl

/-- Unapplied definition of `IsMappingRel`. -/
theorem isMappingRel_def (comp : A → A → A) (conv : A → A) (relId : A) :
    IsMappingRel comp conv relId = fun R =>
      IsUnivalentRel comp conv relId R ∧ IsTotalRel comp conv relId R := by rfl

/-- Characterization lemma for `IsMappingRel`. -/
@[simp] theorem isMappingRel_iff {comp : A → A → A} {conv : A → A} {relId R : A} :
    IsMappingRel comp conv relId R ↔
      IsUnivalentRel comp conv relId R ∧ IsTotalRel comp conv relId R := by rfl

/-- Unapplied definition of `IsBijectiveRel`. -/
theorem isBijectiveRel_def (comp : A → A → A) (conv : A → A) (relId : A) :
    IsBijectiveRel comp conv relId = fun R =>
      IsMappingRel comp conv relId R ∧ IsInjectiveRel comp conv relId R ∧
      IsSurjectiveRel comp conv relId R := by rfl

/-- Characterization lemma for `IsBijectiveRel`. -/
theorem isBijectiveRel_iff {comp : A → A → A} {conv : A → A} {relId R : A} :
    IsBijectiveRel comp conv relId R ↔
      IsMappingRel comp conv relId R ∧ IsInjectiveRel comp conv relId R ∧
      IsSurjectiveRel comp conv relId R := by rfl

/-- Unapplied definition of `IsPreorderRel`. -/
theorem isPreorderRel_def (comp : A → A → A) (relId : A) :
    IsPreorderRel comp relId = fun R => relId ≤ R ∧ comp R R ≤ R := by rfl

/-- Characterization lemma for `IsPreorderRel`. -/
@[simp] theorem isPreorderRel_iff {comp : A → A → A} {relId R : A} :
    IsPreorderRel comp relId R ↔ relId ≤ R ∧ comp R R ≤ R := by rfl

/-- Unapplied definition of `IsEquivRel`. -/
theorem isEquivRel_def (comp : A → A → A) (conv : A → A) (relId : A) :
    IsEquivRel comp conv relId = fun R => IsPreorderRel comp relId R ∧ conv R ≤ R := by rfl

/-- Characterization lemma for `IsEquivRel`. -/
@[simp] theorem isEquivRel_iff {comp : A → A → A} {conv : A → A} {relId R : A} :
    IsEquivRel comp conv relId R ↔ IsPreorderRel comp relId R ∧ conv R ≤ R := by rfl

/-- Unapplied definition of `IsDifunctionalRel`. -/
theorem isDifunctionalRel_def (comp : A → A → A) (conv : A → A) :
    IsDifunctionalRel comp conv = fun R => comp (comp R (conv R)) R ≤ R := by rfl

/-- Characterization lemma for `IsDifunctionalRel`. -/
@[simp] theorem isDifunctionalRel_iff {comp : A → A → A} {conv : A → A} {R : A} :
    IsDifunctionalRel comp conv R ↔ comp (comp R (conv R)) R ≤ R := by rfl

end PointFreePredicatesDefs

section PointFreePredicatesTheory

variable {A : Type u} [BooleanAlgebra A] {comp : A → A → A} {conv : A → A} {relId : A}
variable (hR : IsTarskiRelationAlgebra A comp conv relId)
include hR

/-- Injectivity is dual to univalence under converse. -/
theorem isInjectiveRel_iff_isUnivalentRel_conv {R : A} :
    IsInjectiveRel comp conv relId R ↔ IsUnivalentRel comp conv relId (conv R) := by
  simp [hR.conv_involutive]

/-- Surjectivity is dual to totality under converse. -/
theorem isSurjectiveRel_iff_isTotalRel_conv {R : A} :
    IsSurjectiveRel comp conv relId R ↔ IsTotalRel comp conv relId (conv R) := by
  simp [hR.conv_involutive]

/-- Difunctionality is invariant under converse. -/
theorem isDifunctionalRel_conv_iff {R : A} :
    IsDifunctionalRel comp conv (conv R) ↔ IsDifunctionalRel comp conv R :=
  ⟨fun h => by simpa [hR.conv_comp, hR.conv_involutive, hR.comp_assoc] using
      conv_mono hR.toIsBooleanMonoidConv h,
   fun h => by simpa [hR.conv_comp, hR.conv_involutive, hR.comp_assoc] using
      conv_mono hR.toIsBooleanMonoidConv h⟩

/-- Composition preserves univalence. -/
theorem isUnivalentRel_comp {R S : A}
    (hU₁ : IsUnivalentRel comp conv relId R) (hU₂ : IsUnivalentRel comp conv relId S) :
    IsUnivalentRel comp conv relId (comp R S) := by
  rw [isUnivalentRel_iff, hR.conv_comp]
  calc comp (comp (conv S) (conv R)) (comp R S) = comp (conv S) (comp (comp (conv R) R) S) := by
        simp only [hR.comp_assoc]
    _ ≤ comp (conv S) (comp relId S) := comp_mono_right hR.toIsBooleanMonoidConv (conv S)
        (comp_mono_left hR.toIsBooleanMonoidConv S hU₁)
    _ ≤ relId := by rw [hR.comp_id_left]; exact hU₂

/-- Composition preserves totality. -/
theorem isTotalRel_comp {R S : A}
    (hT₁ : IsTotalRel comp conv relId R) (hT₂ : IsTotalRel comp conv relId S) :
    IsTotalRel comp conv relId (comp R S) := by
  rw [isTotalRel_iff, hR.conv_comp]
  calc relId ≤ comp R (comp relId (conv R)) := by rw [hR.comp_id_left]; exact hT₁
    _ ≤ comp R (comp (comp S (conv S)) (conv R)) := comp_mono_right hR.toIsBooleanMonoidConv
        R (comp_mono_left hR.toIsBooleanMonoidConv (conv R) hT₂)
    _ = comp (comp R S) (comp (conv S) (conv R)) := by simp only [hR.comp_assoc]

/-- Composition preserves injectivity. -/
theorem isInjectiveRel_comp {R S : A}
    (hI₁ : IsInjectiveRel comp conv relId R) (hI₂ : IsInjectiveRel comp conv relId S) :
    IsInjectiveRel comp conv relId (comp R S) := by
  rw [isInjectiveRel_iff_isUnivalentRel_conv hR, hR.conv_comp]
  exact isUnivalentRel_comp hR ((isInjectiveRel_iff_isUnivalentRel_conv hR).mp hI₂)
    ((isInjectiveRel_iff_isUnivalentRel_conv hR).mp hI₁)

/-- Composition preserves surjectivity. -/
theorem isSurjectiveRel_comp {R S : A}
    (hS₁ : IsSurjectiveRel comp conv relId R) (hS₂ : IsSurjectiveRel comp conv relId S) :
    IsSurjectiveRel comp conv relId (comp R S) := by
  rw [isSurjectiveRel_iff_isTotalRel_conv hR, hR.conv_comp]
  exact isTotalRel_comp hR ((isSurjectiveRel_iff_isTotalRel_conv hR).mp hS₂)
    ((isSurjectiveRel_iff_isTotalRel_conv hR).mp hS₁)

/-- Composition preserves mappings. -/
theorem isMappingRel_comp {R S : A}
    (h₁ : IsMappingRel comp conv relId R) (h₂ : IsMappingRel comp conv relId S) :
    IsMappingRel comp conv relId (comp R S) :=
  ⟨isUnivalentRel_comp hR h₁.1 h₂.1, isTotalRel_comp hR h₁.2 h₂.2⟩

/-- Composition preserves bijective relations. -/
theorem isBijectiveRel_comp {R S : A}
    (h₁ : IsBijectiveRel comp conv relId R) (h₂ : IsBijectiveRel comp conv relId S) :
    IsBijectiveRel comp conv relId (comp R S) :=
  ⟨isMappingRel_comp hR h₁.1 h₂.1, isInjectiveRel_comp hR h₁.2.1 h₂.2.1,
    isSurjectiveRel_comp hR h₁.2.2 h₂.2.2⟩

/-- An element is difunctional if and only if `(R ; R˘) ; R = R`. -/
theorem isDifunctionalRel_iff_comp_eq {R : A} :
    IsDifunctionalRel comp conv R ↔ comp (comp R (conv R)) R = R :=
  ⟨fun h => le_antisymm h (le_comp_conv_comp_self hR R), fun h => le_of_eq h⟩

/-- Every univalent relation is difunctional. -/
theorem isDifunctionalRel_of_isUnivalentRel {R : A}
    (hU : IsUnivalentRel comp conv relId R) : IsDifunctionalRel comp conv R := by
  rw [isDifunctionalRel_iff, hR.comp_assoc]
  exact (comp_mono_right hR.toIsBooleanMonoidConv R hU).trans (hR.comp_id_right R).le

/-- Every injective relation is difunctional. -/
theorem isDifunctionalRel_of_isInjectiveRel {R : A}
    (hI : IsInjectiveRel comp conv relId R) : IsDifunctionalRel comp conv R :=
  (comp_mono_left hR.toIsBooleanMonoidConv R hI).trans (hR.comp_id_left R).le

/-- Every equivalence relation is difunctional. -/
theorem isDifunctionalRel_of_isEquivRel {R : A}
    (hE : IsEquivRel comp conv relId R) : IsDifunctionalRel comp conv R :=
  ((comp_mono_left hR.toIsBooleanMonoidConv R
    (comp_mono_right hR.toIsBooleanMonoidConv R hE.2)).trans
    (comp_mono_left hR.toIsBooleanMonoidConv R hE.1.2)).trans hE.1.2

/-- Point-free univalence is equivalent to right meet-distributivity of `comp R`. -/
theorem isUnivalentRel_iff_comp_inf {R : A} :
    IsUnivalentRel comp conv relId R ↔ ∀ x y : A, comp R (x ⊓ y) = comp R x ⊓ comp R y := by
  refine ⟨fun hU x y => le_antisymm (le_inf
      (comp_mono_right hR.toIsBooleanMonoidConv R inf_le_left)
      (comp_mono_right hR.toIsBooleanMonoidConv R inf_le_right)) ?_, fun h => ?_⟩
  · calc comp R x ⊓ comp R y
        ≤ comp (R ⊓ comp (comp R y) (conv x)) (x ⊓ comp (conv R) (comp R y)) :=
          dedekind_modular hR R x (comp R y)
      _ ≤ comp R (x ⊓ comp (conv R) (comp R y)) :=
        comp_mono_left hR.toIsBooleanMonoidConv _ inf_le_left
      _ = comp R (x ⊓ comp (comp (conv R) R) y) := by rw [← hR.comp_assoc]
      _ ≤ comp R (x ⊓ y) := by
          have h1 := comp_mono_right hR.toIsBooleanMonoidConv R
            (inf_le_inf_left x (comp_mono_left hR.toIsBooleanMonoidConv y hU))
          rwa [hR.comp_id_left] at h1
  · have hbot : comp R relIdᶜ ⊓ R = ⊥ := by
      have h1 : comp R relId ⊓ comp R relIdᶜ = ⊥ := by
        rw [← h relId relIdᶜ, inf_compl_eq_bot, hR.comp_bot_right]
      rwa [hR.comp_id_right, inf_comm] at h1
    rw [isUnivalentRel_iff, ← compl_compl relId, le_compl_iff_disjoint_right, disjoint_iff]
    exact (hR.schroder_left R relIdᶜ R).mp hbot

/-- Point-free injectivity is equivalent to left meet-distributivity of `comp · R`. -/
theorem isInjectiveRel_iff_inf_comp {R : A} :
    IsInjectiveRel comp conv relId R ↔ ∀ x y : A, comp (x ⊓ y) R = comp x R ⊓ comp y R := by
  rw [isInjectiveRel_iff_isUnivalentRel_conv hR, isUnivalentRel_iff_comp_inf hR]
  refine ⟨fun h x y => conv_inj hR.toIsBooleanMonoidConv ?_,
    fun h x y => conv_inj hR.toIsBooleanMonoidConv ?_⟩
  · rw [hR.conv_comp, conv_inf hR.toIsBooleanMonoidConv,
      conv_inf hR.toIsBooleanMonoidConv, hR.conv_comp, hR.conv_comp, h (conv x) (conv y)]
  · rw [hR.conv_comp, conv_inf hR.toIsBooleanMonoidConv,
      conv_inf hR.toIsBooleanMonoidConv, hR.conv_comp, hR.conv_comp,
      hR.conv_involutive, h (conv x) (conv y)]

/-- Point-free totality is equivalent to `R ; ⊤ = ⊤`. -/
theorem isTotalRel_iff_comp_top {R : A} : IsTotalRel comp conv relId R ↔ comp R ⊤ = ⊤ := by
  refine ⟨fun hT => top_le_iff.mp ?_, fun htop => ?_⟩
  · calc ⊤ = comp relId ⊤ := (hR.comp_id_left ⊤).symm
      _ ≤ comp (comp R (conv R)) ⊤ := comp_mono_left hR.toIsBooleanMonoidConv ⊤ hT
      _ ≤ comp R ⊤ := by
        rw [hR.comp_assoc]; exact comp_mono_right hR.toIsBooleanMonoidConv R le_top
  · calc relId = comp R ⊤ ⊓ relId := by rw [htop, top_inf_eq]
      _ ≤ comp (R ⊓ comp relId (conv ⊤)) (⊤ ⊓ comp (conv R) relId) :=
        dedekind_modular hR R ⊤ relId
      _ ≤ comp R (comp (conv R) relId) :=
        comp_mono hR.toIsBooleanMonoidConv inf_le_left inf_le_right
      _ = comp R (conv R) := by rw [hR.comp_id_right]

/-- Point-free mappings are precisely elements whose left composition commutes with complement. -/
theorem isMappingRel_iff_comp_compl {R : A} :
    IsMappingRel comp conv relId R ↔ ∀ x : A, comp R xᶜ = (comp R x)ᶜ := by
  refine ⟨fun ⟨hU, hT⟩ x => IsCompl.eq_compl ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩,
    fun h => ⟨?_, ?_⟩⟩
  · rw [← (isUnivalentRel_iff_comp_inf hR).mp hU xᶜ x, compl_inf_eq_bot, hR.comp_bot_right]
  · rw [← hR.comp_sup_right, compl_sup_eq_top, (isTotalRel_iff_comp_top hR).mp hT]
  · have hbot : comp R relIdᶜ ⊓ R = ⊥ := by
      have h1 : comp R relId ⊓ comp R relIdᶜ = ⊥ := by rw [h relId, inf_compl_eq_bot]
      rwa [hR.comp_id_right, inf_comm] at h1
    rw [isUnivalentRel_iff, ← compl_compl relId, le_compl_iff_disjoint_right, disjoint_iff]
    exact (hR.schroder_left R relIdᶜ R).mp hbot
  · rw [isTotalRel_iff_comp_top hR]
    simpa [compl_bot, hR.comp_bot_right] using h ⊥

end PointFreePredicatesTheory

section ConcreteSetRelPredicates

variable {α : Type u}

/-- Elementwise characterization of univalence on `SetRel α α`. -/
theorem setRel_isUnivalentRel_iff (R : SetRel α α) :
    IsUnivalentRel SetRel.comp SetRel.inv SetRel.id R ↔
      ∀ a b₁ b₂ : α, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂ := by
  simp only [isUnivalentRel_iff, Set.subset_def, Prod.forall,
    SetRel.mem_comp, SetRel.mem_inv, SetRel.mem_id]
  exact ⟨fun h a b₁ b₂ h₁ h₂ => h b₁ b₂ ⟨a, h₁, h₂⟩, fun h b₁ b₂ ⟨a, h₁, h₂⟩ => h a b₁ b₂ h₁ h₂⟩

/-- Elementwise characterization of totality on `SetRel α α`. -/
theorem setRel_isTotalRel_iff (R : SetRel α α) :
    IsTotalRel SetRel.comp SetRel.inv SetRel.id R ↔ ∀ a : α, ∃ b : α, (a, b) ∈ R := by
  simp only [isTotalRel_iff, Set.subset_def, Prod.forall,
    SetRel.mem_comp, SetRel.mem_inv, SetRel.mem_id]
  exact ⟨fun h a => let ⟨b, hab, _⟩ := h a a rfl; ⟨b, hab⟩,
    fun h a _ hab => by subst hab; rcases h a with ⟨b, hb⟩; exact ⟨b, hb, hb⟩⟩

/-- Elementwise characterization of injectivity on `SetRel α α`. -/
theorem setRel_isInjectiveRel_iff (R : SetRel α α) :
    IsInjectiveRel SetRel.comp SetRel.inv SetRel.id R ↔
      ∀ a₁ a₂ b : α, (a₁, b) ∈ R → (a₂, b) ∈ R → a₁ = a₂ := by
  simp only [isInjectiveRel_iff, Set.subset_def, Prod.forall,
    SetRel.mem_comp, SetRel.mem_inv, SetRel.mem_id]
  exact ⟨fun h a₁ a₂ b h₁ h₂ => h a₁ a₂ ⟨b, h₁, h₂⟩, fun h a₁ a₂ ⟨b, h₁, h₂⟩ => h a₁ a₂ b h₁ h₂⟩

/-- Elementwise characterization of surjectivity on `SetRel α α`. -/
theorem setRel_isSurjectiveRel_iff (R : SetRel α α) :
    IsSurjectiveRel SetRel.comp SetRel.inv SetRel.id R ↔ ∀ b : α, ∃ a : α, (a, b) ∈ R := by
  simp only [isSurjectiveRel_iff, Set.subset_def, Prod.forall,
    SetRel.mem_comp, SetRel.mem_inv, SetRel.mem_id]
  exact ⟨fun h b => let ⟨a, hab, _⟩ := h b b rfl; ⟨a, hab⟩,
    fun h b _ hbb => by subst hbb; rcases h b with ⟨a, ha⟩; exact ⟨a, ha, ha⟩⟩

/-- Mappings in `SetRel α α` are precisely graphs of functions `α → α`. -/
theorem setRel_isMappingRel_iff (R : SetRel α α) :
    IsMappingRel SetRel.comp SetRel.inv SetRel.id R ↔ ∃ f : α → α, R = Function.graph f := by
  rw [isMappingRel_iff, setRel_isUnivalentRel_iff, setRel_isTotalRel_iff]
  refine ⟨fun ⟨hU, hT⟩ => ?_, fun ⟨f, hf⟩ => hf ▸ ⟨fun a b₁ b₂ h₁ h₂ =>
    (Function.mem_graph.mp h₁).symm.trans (Function.mem_graph.mp h₂),
    fun a => ⟨f a, Function.mem_graph.mpr rfl⟩⟩⟩
  refine ⟨fun a => Classical.choose (hT a), Set.ext fun ⟨a, b⟩ => ?_⟩
  rw [Function.mem_graph]
  exact ⟨fun hab => hU a _ b (Classical.choose_spec (hT a)) hab,
    fun h => h ▸ Classical.choose_spec (hT a)⟩

/-- The graph of a function is always a mapping relation. -/
theorem isMappingRel_graph (f : α → α) :
    IsMappingRel SetRel.comp SetRel.inv SetRel.id (Function.graph f) :=
  (setRel_isMappingRel_iff (Function.graph f)).mpr ⟨f, rfl⟩

/-- Injectivity of `Function.graph f` matches `Function.Injective f`. -/
theorem isInjectiveRel_graph_iff (f : α → α) :
    IsInjectiveRel SetRel.comp SetRel.inv SetRel.id (Function.graph f) ↔ Function.Injective f := by
  rw [setRel_isInjectiveRel_iff]
  exact ⟨fun h a₁ a₂ hf => h a₁ a₂ (f a₁) (Function.mem_graph.mpr rfl)
    (Function.mem_graph.mpr hf.symm),
    fun h a₁ a₂ b h₁ h₂ => h ((Function.mem_graph.mp h₁).trans (Function.mem_graph.mp h₂).symm)⟩

/-- Surjectivity of `Function.graph f` matches `Function.Surjective f`. -/
theorem isSurjectiveRel_graph_iff (f : α → α) :
    IsSurjectiveRel SetRel.comp SetRel.inv SetRel.id (Function.graph f) ↔
      Function.Surjective f := by
  rw [setRel_isSurjectiveRel_iff]; simp [Function.Surjective, Function.mem_graph]

/-- Point-free equivalence relations on `SetRel α α` match `Equivalence`. -/
theorem setRel_isEquivRel_iff (R : SetRel α α) :
    IsEquivRel SetRel.comp SetRel.inv SetRel.id R ↔ Equivalence (fun a b : α => (a, b) ∈ R) := by
  simp only [isEquivRel_iff, isPreorderRel_iff, Set.subset_def, Prod.forall,
    SetRel.mem_id, SetRel.mem_comp, SetRel.mem_inv]
  exact ⟨fun ⟨⟨hr, ht⟩, hs⟩ => ⟨fun a => hr a a rfl, fun h => hs _ _ h,
      fun h₁ h₂ => ht _ _ ⟨_, h₁, h₂⟩⟩,
    fun h => ⟨⟨fun a _ he => he ▸ h.refl a, fun _ _ ⟨_, h₁, h₂⟩ => h.trans h₁ h₂⟩,
      fun _ _ hab => h.symm hab⟩⟩

/-- Riguet's rectangle characterization of difunctional relations on `SetRel α α`. -/
theorem setRel_isDifunctionalRel_iff (R : SetRel α α) :
    IsDifunctionalRel SetRel.comp SetRel.inv R ↔
      ∀ a₁ a₂ b₁ b₂ : α, (a₁, b₁) ∈ R → (a₂, b₁) ∈ R → (a₂, b₂) ∈ R → (a₁, b₂) ∈ R := by
  simp only [isDifunctionalRel_iff, Set.subset_def, Prod.forall, SetRel.mem_comp, SetRel.mem_inv]
  exact ⟨fun h a₁ a₂ b₁ b₂ h₁ h₂ h₃ => h a₁ b₂ ⟨a₂, ⟨b₁, h₁, h₂⟩, h₃⟩,
    fun h a₁ b₂ ⟨a₂, ⟨b₁, h₁, h₂⟩, h₃⟩ => h a₁ a₂ b₁ b₂ h₁ h₂ h₃⟩

/-- Unified characterization theorem for point-free univalent, injective, equivalence, and
difunctional relations both in an abstract Tarski relation algebra and in `SetRel α α`. -/
theorem rel_functionalInjective_difunctional_char
    {A : Type v} [BooleanAlgebra A] {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) (R : A) (S : SetRel α α) :
    (IsDifunctionalRel comp conv R ↔ comp (comp R (conv R)) R = R) ∧
    ((IsUnivalentRel comp conv relId R ∨ IsInjectiveRel comp conv relId R ∨
        IsEquivRel comp conv relId R) → IsDifunctionalRel comp conv R) ∧
    (IsUnivalentRel comp conv relId R ↔ ∀ x y : A, comp R (x ⊓ y) = comp R x ⊓ comp R y) ∧
    (IsInjectiveRel comp conv relId R ↔ ∀ x y : A, comp (x ⊓ y) R = comp x R ⊓ comp y R) ∧
    (IsUnivalentRel SetRel.comp SetRel.inv SetRel.id S ↔
      ∀ a b₁ b₂ : α, (a, b₁) ∈ S → (a, b₂) ∈ S → b₁ = b₂) ∧
    (IsEquivRel SetRel.comp SetRel.inv SetRel.id S ↔ Equivalence (fun a b : α => (a, b) ∈ S)) ∧
    (IsDifunctionalRel SetRel.comp SetRel.inv S ↔
      ∀ a₁ a₂ b₁ b₂ : α, (a₁, b₁) ∈ S → (a₂, b₁) ∈ S → (a₂, b₂) ∈ S → (a₁, b₂) ∈ S) :=
  ⟨isDifunctionalRel_iff_comp_eq hR,
    fun h => h.elim (isDifunctionalRel_of_isUnivalentRel hR)
      (fun h' => h'.elim (isDifunctionalRel_of_isInjectiveRel hR)
        (isDifunctionalRel_of_isEquivRel hR)),
    isUnivalentRel_iff_comp_inf hR, isInjectiveRel_iff_inf_comp hR,
    setRel_isUnivalentRel_iff S, setRel_isEquivRel_iff S, setRel_isDifunctionalRel_iff S⟩

/-- Separating witnesses on `SetRel (Fin 2) (Fin 2)` distinguishing injective, univalent,
equivalence, preorder, and difunctional relations. -/
theorem setRel_fin2_separating_examples :
    (∃ R₁ : SetRel (Fin 2) (Fin 2),
      IsDifunctionalRel SetRel.comp SetRel.inv R₁ ∧
      IsInjectiveRel SetRel.comp SetRel.inv SetRel.id R₁ ∧
      ¬ IsUnivalentRel SetRel.comp SetRel.inv SetRel.id R₁ ∧
      ¬ IsEquivRel SetRel.comp SetRel.inv SetRel.id R₁) ∧
    (∃ R₂ : SetRel (Fin 2) (Fin 2),
      IsDifunctionalRel SetRel.comp SetRel.inv R₂ ∧
      IsUnivalentRel SetRel.comp SetRel.inv SetRel.id R₂ ∧
      ¬ IsInjectiveRel SetRel.comp SetRel.inv SetRel.id R₂ ∧
      ¬ IsEquivRel SetRel.comp SetRel.inv SetRel.id R₂) ∧
    (∃ R₃ : SetRel (Fin 2) (Fin 2),
      IsPreorderRel SetRel.comp SetRel.id R₃ ∧
      ¬ IsDifunctionalRel SetRel.comp SetRel.inv R₃) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨⟨{p : Fin 2 × Fin 2 | p.1 = 0},
      (setRel_isDifunctionalRel_iff _).mpr fun _ _ _ _ h₁ _ _ => h₁,
      (setRel_isInjectiveRel_iff _).mpr fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
      fun hU => h01 ((setRel_isUnivalentRel_iff _).mp hU 0 0 1 rfl rfl),
      fun hE => h01 ((setRel_isEquivRel_iff _).mp hE |>.refl 1).symm⟩,
    ⟨{p : Fin 2 × Fin 2 | p.2 = 0},
      (setRel_isDifunctionalRel_iff _).mpr fun _ _ _ _ _ _ h₃ => h₃,
      (setRel_isUnivalentRel_iff _).mpr fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
      fun hI => h01 ((setRel_isInjectiveRel_iff _).mp hI 0 1 0 rfl rfl),
      fun hE => h01 ((setRel_isEquivRel_iff _).mp hE |>.refl 1).symm⟩,
    ⟨{p : Fin 2 × Fin 2 | p.1 ≤ p.2},
      (isPreorderRel_iff).mpr ⟨fun ⟨a, b⟩ h => by rw [SetRel.mem_id] at h; subst h; exact le_refl a,
        fun ⟨a, c⟩ h => by
          rcases SetRel.mem_comp.mp h with ⟨b, hab, hbc⟩
          exact le_trans (show a ≤ b from hab) (show b ≤ c from hbc)⟩,
      fun hD => (by decide : ¬ ((1 : Fin 2) ≤ 0))
        ((setRel_isDifunctionalRel_iff _).mp hD 1 0 1 0 (by decide) (by decide) (by decide))⟩⟩

end ConcreteSetRelPredicates

/-! ### Section 5: Jónsson–Tarski Canonical Extension for Atomic Tarski Relation Algebras -/

section AtomicComplexAlgebra

variable {A : Type u} [BooleanAlgebra A]

private theorem atom_le_iff_inf_ne_bot {a : A} (ha : IsAtom a) (x : A) : a ≤ x ↔ x ⊓ a ≠ ⊥ :=
  ⟨fun hle hbot => ha.1 (inf_eq_right.mpr hle ▸ hbot),
   fun hne => (ha.le_iff.mp inf_le_right).elim (absurd · hne) inf_eq_right.mp⟩

private theorem exists_atom_right_factor {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) [IsAtomic A] {x y : A}
    {d : {t : A // IsAtom t}} (hd : d.1 ≤ comp x y) :
    ∃ v : {t : A // IsAtom t}, v.1 ≤ y ∧ d.1 ≤ comp x v.1 := by
  have hS : comp (conv x) d.1 ⊓ y ≠ ⊥ := fun hbot =>
    (atom_le_iff_inf_ne_bot d.2 _).mp hd ((hR.schroder_left x y d.1).mpr hbot)
  rcases (eq_bot_or_exists_atom_le _).resolve_left hS with ⟨v, hv, hvle⟩
  exact ⟨⟨v, hv⟩, hvle.trans inf_le_right, (atom_le_iff_inf_ne_bot d.2 _).mpr fun hbot =>
    (atom_le_iff_inf_ne_bot hv _).mp (hvle.trans inf_le_left) ((hR.schroder_left x v d.1).mp hbot)⟩

private theorem exists_atom_left_factor {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) [IsAtomic A] {x y : A}
    {d : {t : A // IsAtom t}} (hd : d.1 ≤ comp x y) :
    ∃ u : {t : A // IsAtom t}, u.1 ≤ x ∧ d.1 ≤ comp u.1 y := by
  have hS : comp d.1 (conv y) ⊓ x ≠ ⊥ := fun hbot =>
    (atom_le_iff_inf_ne_bot d.2 _).mp hd ((schroder_right hR x y d.1).mpr hbot)
  rcases (eq_bot_or_exists_atom_le _).resolve_left hS with ⟨u, hu, hule⟩
  exact ⟨⟨u, hu⟩, hule.trans inf_le_right, (atom_le_iff_inf_ne_bot d.2 _).mpr fun hbot =>
    (atom_le_iff_inf_ne_bot hu _).mp (hule.trans inf_le_left)
      ((schroder_right hR u y d.1).mp hbot)⟩

private theorem complexAlgebra_mem_sSup_iff {α : Type u} {X : RelationAlgebra.AtomStructure α}
    {ℱ : Set (RelationAlgebra.ComplexAlgebra X)} {a : α} :
    a ∈ sSup ℱ ↔ ∃ S ∈ ℱ, a ∈ S := by
  have ha : IsAtom (RelationAlgebra.ComplexAlgebra.singleton X a) :=
    RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨a, rfl⟩
  have hle : ∀ S : RelationAlgebra.ComplexAlgebra X,
      RelationAlgebra.ComplexAlgebra.singleton X a ≤ S ↔ a ∈ S := fun S =>
    ⟨fun h => h (RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl),
     fun h x hx => (RelationAlgebra.ComplexAlgebra.mem_singleton.mp hx) ▸ h⟩
  refine ⟨fun h => ?_, fun ⟨S, hS, haS⟩ => le_sSup hS haS⟩
  by_contra hnot; push Not at hnot
  have hsup : sSup ℱ ≤ (RelationAlgebra.ComplexAlgebra.singleton X a)ᶜ := sSup_le fun S hS =>
    le_compl_iff_disjoint_left.mpr (ha.not_le_iff_disjoint.mp ((hle S).not.mpr (hnot S hS)))
  exact ha.ne_bot (le_bot_iff.mp
    ((le_inf le_rfl (((hle (sSup ℱ)).mpr h).trans hsup)).trans inf_compl_eq_bot.le))

/-- The complex algebra `RelationAlgebra.ComplexAlgebra (RelationAlgebra.atomStructureOf A)` of
an atomic Tarski relation algebra is a complete Tarski relation algebra (including full
associativity of complex composition). -/
theorem atomicComplex_isTarskiRelationAlgebra
    {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) [IsAtomic A] :
    IsTarskiRelationAlgebra
      (RelationAlgebra.ComplexAlgebra
        (@RelationAlgebra.atomStructureOf A _ (toRelAlg hR).toNonAssocRelAlg))
      RelationAlgebra.ComplexAlgebra.relComp
      RelationAlgebra.ComplexAlgebra.conv
      (RelationAlgebra.ComplexAlgebra.relId _) := by
  let _ : RelationAlgebra.NonAssocRelAlg A := (toRelAlg hR).toNonAssocRelAlg
  let inst := RelationAlgebra.ComplexAlgebra.nonAssocRelAlg
    (RelationAlgebra.atomStructureOf_isPeircean A)
  refine
    { comp_assoc := fun S T U => ?_
      comp_id_left := fun S => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp,
          RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId] using inst.relId_comp S
      comp_id_right := fun S => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp,
          RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId] using inst.comp_relId S
      comp_sup_left := fun S T U => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp] using
          inst.comp_sup_right S T U
      comp_sup_right := fun S T U => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp] using
          inst.comp_sup_left S T U
      comp_bot_left := fun S => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp] using inst.bot_comp S
      comp_bot_right := fun S => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp] using inst.comp_bot S
      conv_involutive := fun S => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv] using inst.conv_conv S
      conv_comp := fun S T => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv,
          RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp] using
          @RelationAlgebra.conv_comp _ _ inst S T
      conv_sup := fun S T => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv] using inst.conv_sup S T
      schroder_left := fun S T U => by
        simpa only [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp,
          RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv] using inst.peirce_left' S T U }
  ext d
  simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
    RelationAlgebra.ComplexAlgebra.mem_relComp, RelationAlgebra.mem_atomStructureOf_triples]
  constructor
  · rintro ⟨u, ⟨a, ha, b, hb, hu⟩, c, hc, hd⟩
    have hd' : d.1 ≤ comp a.1 (comp b.1 c.1) :=
      hR.comp_assoc a.1 b.1 c.1 ▸ hd.trans (comp_mono_left hR.toIsBooleanMonoidConv c.1 hu)
    rcases exists_atom_right_factor hR hd' with ⟨v, hv, hdv⟩
    exact ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hdv⟩
  · rintro ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hd⟩
    have hd' : d.1 ≤ comp (comp a.1 b.1) c.1 :=
      (hR.comp_assoc a.1 b.1 c.1).symm ▸
        hd.trans (comp_mono_right hR.toIsBooleanMonoidConv a.1 hv)
    rcases exists_atom_left_factor hR hd' with ⟨u, hu, hdu⟩
    exact ⟨u, ⟨a, ha, b, hb, hu⟩, c, hc, hdu⟩

/-- Atomic complex composition distributes over arbitrary joins on the left. -/
theorem atomicComplex_relComp_sSup_left
    {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId)
    (ℱ : Set (RelationAlgebra.ComplexAlgebra
      (@RelationAlgebra.atomStructureOf A _ (toRelAlg hR).toNonAssocRelAlg)))
    (T : RelationAlgebra.ComplexAlgebra
      (@RelationAlgebra.atomStructureOf A _ (toRelAlg hR).toNonAssocRelAlg)) :
    RelationAlgebra.ComplexAlgebra.relComp (sSup ℱ) T =
      ⨆ S ∈ ℱ, RelationAlgebra.ComplexAlgebra.relComp S T := by
  refine le_antisymm
    (RelationAlgebra.ComplexAlgebra.le_iff_subset.mpr fun c hc => ?_)
    (iSup₂_le fun S hS => RelationAlgebra.ComplexAlgebra.le_iff_subset.mpr fun c hc => ?_)
  · rcases RelationAlgebra.ComplexAlgebra.mem_relComp.mp hc with ⟨a, ha, b, hb, htri⟩
    rcases complexAlgebra_mem_sSup_iff.mp ha with ⟨S, hS, haS⟩
    exact RelationAlgebra.ComplexAlgebra.le_iff_subset.mp (le_iSup₂ S hS)
      (RelationAlgebra.ComplexAlgebra.mem_relComp.mpr ⟨a, haS, b, hb, htri⟩)
  · rcases RelationAlgebra.ComplexAlgebra.mem_relComp.mp hc with ⟨a, haS, b, hb, htri⟩
    exact RelationAlgebra.ComplexAlgebra.mem_relComp.mpr
      ⟨a, RelationAlgebra.ComplexAlgebra.le_iff_subset.mp (le_sSup hS) haS, b, hb, htri⟩

/-- Atomic complex composition distributes over arbitrary joins on the right. -/
theorem atomicComplex_relComp_sSup_right
    {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId)
    (S : RelationAlgebra.ComplexAlgebra
      (@RelationAlgebra.atomStructureOf A _ (toRelAlg hR).toNonAssocRelAlg))
    (𝒢 : Set (RelationAlgebra.ComplexAlgebra
      (@RelationAlgebra.atomStructureOf A _ (toRelAlg hR).toNonAssocRelAlg))) :
    RelationAlgebra.ComplexAlgebra.relComp S (sSup 𝒢) =
      ⨆ T ∈ 𝒢, RelationAlgebra.ComplexAlgebra.relComp S T := by
  refine le_antisymm
    (RelationAlgebra.ComplexAlgebra.le_iff_subset.mpr fun c hc => ?_)
    (iSup₂_le fun T hT => RelationAlgebra.ComplexAlgebra.le_iff_subset.mpr fun c hc => ?_)
  · rcases RelationAlgebra.ComplexAlgebra.mem_relComp.mp hc with ⟨a, ha, b, hb, htri⟩
    rcases complexAlgebra_mem_sSup_iff.mp hb with ⟨T, hT, hbT⟩
    exact RelationAlgebra.ComplexAlgebra.le_iff_subset.mp (le_iSup₂ T hT)
      (RelationAlgebra.ComplexAlgebra.mem_relComp.mpr ⟨a, ha, b, hbT, htri⟩)
  · rcases RelationAlgebra.ComplexAlgebra.mem_relComp.mp hc with ⟨a, ha, b, hbT, htri⟩
    exact RelationAlgebra.ComplexAlgebra.mem_relComp.mpr
      ⟨a, ha, b, RelationAlgebra.ComplexAlgebra.le_iff_subset.mp (le_sSup hT) hbT, htri⟩

/-- Jónsson–Tarski canonical extension theorem for atomic Tarski relation algebras:
`RelationAlgebra.toComplexAlgebra A` is an order-reflecting injective relation-algebra embedding
from `A` into its complex algebra
`RelationAlgebra.ComplexAlgebra (RelationAlgebra.atomStructureOf A)` preserving all Boolean and
relational operations. -/
theorem jonssonTarski_atomicRelAlg_canonicalExt
    {comp : A → A → A} {conv : A → A} {relId : A}
    (hR : IsTarskiRelationAlgebra A comp conv relId) [IsAtomic A] :
    IsTarskiRelationAlgebra
      (RelationAlgebra.ComplexAlgebra
        (@RelationAlgebra.atomStructureOf A _ (toRelAlg hR).toNonAssocRelAlg))
      RelationAlgebra.ComplexAlgebra.relComp
      RelationAlgebra.ComplexAlgebra.conv
      (RelationAlgebra.ComplexAlgebra.relId _) ∧
    Function.Injective (@RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg) ∧
    (∀ x y : A,
      @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg x ≤
        @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg y ↔ x ≤ y) ∧
    @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg (⊥ : A) = ⊥ ∧
    @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg (⊤ : A) = ⊤ ∧
    (∀ x y : A,
      @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg (x ⊔ y) =
        @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg x ⊔
          @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg y) ∧
    (∀ x y : A,
      @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg (x ⊓ y) =
        @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg x ⊓
          @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg y) ∧
    (∀ x : A,
      @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg xᶜ =
        (@RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg x)ᶜ) ∧
    @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg relId =
      RelationAlgebra.ComplexAlgebra.relId _ ∧
    (∀ x : A,
      @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg (conv x) =
        RelationAlgebra.ComplexAlgebra.conv
          (@RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg x)) ∧
    (∀ x y : A,
      @RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg (comp x y) =
        RelationAlgebra.ComplexAlgebra.relComp
          (@RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg x)
          (@RelationAlgebra.toComplexAlgebra A _ (toRelAlg hR).toNonAssocRelAlg y)) := by
  let _ : RelationAlgebra.NonAssocRelAlg A := (toRelAlg hR).toNonAssocRelAlg
  exact ⟨atomicComplex_isTarskiRelationAlgebra hR,
    RelationAlgebra.toComplexAlgebra_injective A,
    fun _ _ => RelationAlgebra.toComplexAlgebra_le_iff A,
    RelationAlgebra.toComplexAlgebra_bot A,
    RelationAlgebra.toComplexAlgebra_top A,
    RelationAlgebra.toComplexAlgebra_sup A,
    RelationAlgebra.toComplexAlgebra_inf A,
    RelationAlgebra.toComplexAlgebra_compl A,
    RelationAlgebra.toComplexAlgebra_relId A,
    RelationAlgebra.toComplexAlgebra_conv A,
    RelationAlgebra.toComplexAlgebra_relComp A⟩

/-- In a complete atomic Tarski relation algebra, `RelationAlgebra.toComplexAlgebra B` and
`RelationAlgebra.fromComplexAlgebra B` are mutual inverses, making
`RelationAlgebra.toComplexAlgebra B` bijective. -/
theorem canonicalExtMap_bijective_complete {B : Type u} [CompleteBooleanAlgebra B] [IsAtomic B]
    {comp : B → B → B} {conv : B → B} {relId : B}
    (hR : IsTarskiRelationAlgebra B comp conv relId) :
    (∀ S : RelationAlgebra.ComplexAlgebra
        (@RelationAlgebra.atomStructureOf B _ (toRelAlg hR).toNonAssocRelAlg),
      @RelationAlgebra.toComplexAlgebra B _ (toRelAlg hR).toNonAssocRelAlg
        (@RelationAlgebra.fromComplexAlgebra B _ (toRelAlg hR).toNonAssocRelAlg S) = S) ∧
    (∀ x : B,
      @RelationAlgebra.fromComplexAlgebra B _ (toRelAlg hR).toNonAssocRelAlg
        (@RelationAlgebra.toComplexAlgebra B _ (toRelAlg hR).toNonAssocRelAlg x) = x) ∧
    Function.Bijective (@RelationAlgebra.toComplexAlgebra B _ (toRelAlg hR).toNonAssocRelAlg) := by
  let _ : RelationAlgebra.NonAssocRelAlg B := (toRelAlg hR).toNonAssocRelAlg
  exact ⟨RelationAlgebra.toComplexAlgebra_fromComplexAlgebra B,
    RelationAlgebra.fromComplexAlgebra_toComplexAlgebra B,
    RelationAlgebra.toComplexAlgebra_bijective B⟩

end AtomicComplexAlgebra

/-! ### Section 6: Cayley's Complex Relation Algebra on a Group -/

section CayleyGroupDefs

variable {G : Type u} [Group G]

/-- Complex multiplication on subsets of a group `G`. -/
def cayleyGroupComp (S T : Set G) : Set G := {z | ∃ x ∈ S, ∃ y ∈ T, x * y = z}

/-- Complex inversion (converse) on subsets of a group `G`. -/
def cayleyGroupConv (S : Set G) : Set G := {z | z⁻¹ ∈ S}

/-- Identity subset `{1}` in Cayley's group relation algebra `𝒫(G)`. -/
def cayleyGroupId : Set G := {1}

/-- Cayley's proper representation `Set G → SetRel G G` sending `S ↦ {(x, y) | x⁻¹ * y ∈ S}`. -/
def cayleyRep (S : Set G) : SetRel G G := {p | p.1⁻¹ * p.2 ∈ S}

/-- Unapplied definition of `cayleyGroupComp`. -/
theorem cayleyGroupComp_def :
    (cayleyGroupComp : Set G → Set G → Set G) =
      fun S T => {z | ∃ x ∈ S, ∃ y ∈ T, x * y = z} := by rfl

/-- Membership characterization for `cayleyGroupComp`. -/
@[simp] theorem mem_cayleyGroupComp {S T : Set G} {z : G} :
    z ∈ cayleyGroupComp S T ↔ ∃ x ∈ S, ∃ y ∈ T, x * y = z := by rfl

/-- Unapplied definition of `cayleyGroupConv`. -/
theorem cayleyGroupConv_def : (cayleyGroupConv : Set G → Set G) = fun S => {z | z⁻¹ ∈ S} := by rfl

/-- Membership characterization for `cayleyGroupConv`. -/
@[simp] theorem mem_cayleyGroupConv {S : Set G} {z : G} :
    z ∈ cayleyGroupConv S ↔ z⁻¹ ∈ S := by rfl

/-- Unapplied definition of `cayleyGroupId`. -/
theorem cayleyGroupId_def : (cayleyGroupId : Set G) = {1} := by rfl

/-- Membership characterization for `cayleyGroupId`. -/
@[simp] theorem mem_cayleyGroupId {z : G} : z ∈ (cayleyGroupId : Set G) ↔ z = 1 :=
  Set.mem_singleton_iff

/-- Unapplied definition of `cayleyRep`. -/
theorem cayleyRep_def : (cayleyRep : Set G → SetRel G G) = fun S => {p | p.1⁻¹ * p.2 ∈ S} := by rfl

/-- Membership characterization for `cayleyRep`. -/
@[simp] theorem mem_cayleyRep {S : Set G} {p : G × G} : p ∈ cayleyRep S ↔ p.1⁻¹ * p.2 ∈ S := by rfl

end CayleyGroupDefs

/-- Cayley's complex algebra `(Set G, cayleyGroupComp, cayleyGroupConv, cayleyGroupId)` of any
group `G` is a Tarski relation algebra. -/
theorem cayleyGroup_isTarskiRelationAlgebra (G : Type u) [Group G] :
    IsTarskiRelationAlgebra (Set G) cayleyGroupComp cayleyGroupConv cayleyGroupId where
  comp_assoc S T U := Set.ext fun w => by
    simp only [mem_cayleyGroupComp]
    exact ⟨by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
              exact ⟨x, hx, y * z, ⟨y, hy, z, hz, rfl⟩, (mul_assoc x y z).symm⟩,
           by rintro ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
              exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, mul_assoc x y z⟩⟩
  comp_id_left S := by ext z; simp
  comp_id_right S := by ext z; simp
  comp_sup_left S T U := by
    ext z; simp only [mem_cayleyGroupComp, Set.mem_union, or_and_right, exists_or]
  comp_sup_right S T U := by
    ext z; simp only [mem_cayleyGroupComp, Set.mem_union, or_and_right, and_or_left, exists_or]
  comp_bot_left S := by ext z; simp [Set.bot_eq_empty]
  comp_bot_right S := by ext z; simp [Set.bot_eq_empty]
  conv_involutive S := by ext z; simp
  conv_comp S T := Set.ext fun z => by
    simp only [mem_cayleyGroupConv, mem_cayleyGroupComp]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ => ⟨y⁻¹, by simpa, x⁻¹, by simpa, by
        rw [← mul_inv_rev, hxy, inv_inv]⟩,
      fun ⟨y, hy, x, hx, hyx⟩ => ⟨x⁻¹, hx, y⁻¹, hy, by rw [← mul_inv_rev, hyx]⟩⟩
  conv_sup S T := by ext z; simp
  schroder_left S T U := by
    simp only [Set.bot_eq_empty, Set.eq_empty_iff_forall_notMem,
      Set.mem_inter_iff, mem_cayleyGroupComp, mem_cayleyGroupConv]
    exact ⟨fun h y ⟨⟨x', hx', z, hz, hxz⟩, hy⟩ =>
        h z ⟨⟨x'⁻¹, hx', y, hy, by rw [← hxz, inv_mul_cancel_left]⟩, hz⟩,
      fun h z ⟨⟨x, hx, y, hy, hxy⟩, hz⟩ =>
        h y ⟨⟨x⁻¹, by simpa, z, hz, by rw [← hxy, inv_mul_cancel_left]⟩, hy⟩⟩

/-- Cayley's group relation algebra is integral (`{1}` is an atom, equivalently no zero divisors)
and simple (`⊤ ; S ; ⊤ = ⊤` for all `S ≠ ⊥`). -/
theorem cayleyGroup_integral_and_simple (G : Type u) [Group G] :
    IsAtom (cayleyGroupId (G := G)) ∧
    (∀ S T : Set G, cayleyGroupComp S T = ⊥ ↔ S = ⊥ ∨ T = ⊥) ∧
    (∀ S : Set G, S ≠ ⊥ → cayleyGroupComp (cayleyGroupComp ⊤ S) ⊤ = ⊤) := by
  refine ⟨⟨by simp only [Set.bot_eq_empty, cayleyGroupId_def]; exact Set.singleton_ne_empty 1,
      fun S hlt => ?_⟩, fun S T => ?_, fun S hS => ?_⟩
  · by_contra hne; rcases Set.nonempty_iff_ne_empty.mpr (Set.bot_eq_empty ▸ hne) with ⟨g, hg⟩
    have h1 : g = 1 := mem_cayleyGroupId.mp (hlt.le hg); subst h1
    exact hlt.ne (Set.Subset.antisymm hlt.le fun x hx => (mem_cayleyGroupId.mp hx) ▸ hg)
  · simp only [Set.bot_eq_empty, Set.eq_empty_iff_forall_notMem, mem_cayleyGroupComp]
    refine ⟨fun h => ?_, fun h z ⟨x, hx, y, hy, _⟩ => h.elim (· x hx) (· y hy)⟩
    by_contra hnot; push Not at hnot; rcases hnot with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact h (x * y) ⟨x, hx, y, hy, rfl⟩
  · rcases Set.nonempty_iff_ne_empty.mpr (Set.bot_eq_empty ▸ hS) with ⟨g, hg⟩
    ext z; simp only [Set.top_eq_univ, Set.mem_univ, iff_true, mem_cayleyGroupComp]
    exact ⟨z, ⟨z * g⁻¹, trivial, g, hg, inv_mul_cancel_right z g⟩, 1, trivial, mul_one z⟩

/-- Cayley's representation is an injective full relation-algebra embedding from `Set G` into
`SetRel G G`. -/
theorem cayleyGroup_proper_representation (G : Type u) [Group G] :
    Function.Injective (cayleyRep (G := G)) ∧
    cayleyRep (⊥ : Set G) = ⊥ ∧ cayleyRep (⊤ : Set G) = ⊤ ∧
    (∀ S T : Set G, cayleyRep (S ⊔ T) = cayleyRep S ⊔ cayleyRep T) ∧
    (∀ S T : Set G, cayleyRep (S ⊓ T) = cayleyRep S ⊓ cayleyRep T) ∧
    (∀ S : Set G, cayleyRep Sᶜ = (cayleyRep S)ᶜ) ∧
    cayleyRep (cayleyGroupId (G := G)) = SetRel.id ∧
    (∀ S : Set G, cayleyRep (cayleyGroupConv S) = (cayleyRep S).inv) ∧
    (∀ S T : Set G, cayleyRep (cayleyGroupComp S T) = SetRel.comp (cayleyRep S) (cayleyRep T)) := by
  refine ⟨fun S T h => Set.ext fun g => by simpa [mem_cayleyRep] using Set.ext_iff.mp h (1, g),
    by ext ⟨x, y⟩; simp [Set.bot_eq_empty], by ext ⟨x, y⟩; simp,
    fun S T => by ext ⟨x, y⟩; simp, fun S T => by ext ⟨x, y⟩; simp,
    fun S => by ext ⟨x, y⟩; simp,
    by ext ⟨x, y⟩; simp only [mem_cayleyRep, mem_cayleyGroupId, SetRel.mem_id, inv_mul_eq_one],
    fun S => by ext ⟨x, y⟩; simp [mem_cayleyRep, mem_cayleyGroupConv, SetRel.mem_inv],
    fun S T => Set.ext fun ⟨x, y⟩ => ?_⟩
  simp only [mem_cayleyRep, mem_cayleyGroupComp, SetRel.mem_comp]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ => ⟨x * a, by simpa [mul_assoc] using ha, by
      rw [mul_inv_rev, mul_assoc, ← hab]; simpa [mul_assoc] using hb⟩,
    fun ⟨z, hxz, hzy⟩ => ⟨x⁻¹ * z, hxz, z⁻¹ * y, hzy, by simp [mul_assoc]⟩⟩

/-- Non-abelian witness: Cayley's relation algebra on `Equiv.Perm (Fin 3)` has non-commuting
elements under `cayleyGroupComp`. -/
theorem cayleyGroup_perm_fin3_noncommutative :
    ∃ S T : Set (Equiv.Perm (Fin 3)), cayleyGroupComp S T ≠ cayleyGroupComp T S := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨{σ}, {τ}, fun heq => ?_⟩
  have hmem : σ * τ ∈ cayleyGroupComp ({σ} : Set (Equiv.Perm (Fin 3))) {τ} := ⟨σ, rfl, τ, rfl, rfl⟩
  rw [heq] at hmem; rcases hmem with ⟨a, ha, b, hb, hab⟩
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  exact (by decide : (τ * σ) (0 : Fin 3) ≠ (σ * τ) (0 : Fin 3))
    (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hab)

end PaperLib.Data.Rel.TarskiDedekindSchroder

end
