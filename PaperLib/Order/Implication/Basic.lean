module

public import PaperLib.Order.Closure.ImplicationalBase.ClosureSystem
public import PaperLib.Order.Closure.ImplicationalBase.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.Closure

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Irreducible

/-!
# Closure Families, Implicational Closure Operators, and Union-Irreducible Generation

This module develops set-family complementation (`Set.complFamily`), binary closure families
(`Set.IsClosureFamily`), compatibility with canonical closure systems
(`PaperLib.Set.IsClosureSystem` from `PaperLib.Order.Closure.ImplicationalBase.ClosureSystem`)
including equivalence on finite carriers and dual complete lattice structures, formal implications
$X \to y$ (`Order.Implication`) with their embedding into set-valued implications
(`Order.Implication.toSetImplication`, `PaperLib.Set.IsImplicationalBase`,
`PaperLib.Set.forwardChain` from `PaperLib.Order.Closure.ImplicationalBase.Defs`), implicational
closure operators (`Order.implicationClosure`, `Order.implicationClosedFamily`), the Alexandroff
singleton-premise representation of union closures (`Order.unionClosure`,
`Order.singletonImplications`, `Order.mem_unionClosure_iff_subset_and_isImplicationClosed`), and
union-irreducible generation of union-closed set families on finite carriers (`Order.IsUnionIrred`,
`Order.eq_sUnion_isUnionIrred_of_mem`), together with infinite-carrier sharpness counterexamples on
`ℕ`.

## Main declarations

- `Set.complFamily`, `Set.mem_complFamily_iff`, `Set.complFamily_complFamily`,
  `Set.complFamily_inj`, `Set.complFamilyOrderIso`: involutive set-family complementation and the
  inclusion-reversing order isomorphism `ℱ ≃o (complFamily ℱ)ᵒᵈ`.
- `Set.IsClosureFamily`, `PaperLib.Set.IsClosureSystem.isClosureFamily`,
  `Set.isClosureFamily_iff_isClosureSystem`, `PaperLib.Set.IsClosureSystem.sUnion_mem_complFamily`,
  `PaperLib.Set.IsClosureSystem.completeLattice`,
  `PaperLib.Set.IsClosureSystem.complCompleteLattice`,
  `Set.exists_isClosureFamily_not_isClosureSystem_nat`: binary closure families, equivalence with
  `PaperLib.Set.IsClosureSystem` under `[Finite α]`, complete lattice and dual complete lattice
  structures, and infinite-carrier separation on `ℕ`.
- `Order.Implication`, `Order.Implication.Respects`, `Order.Implication.toSetImplication`,
  `Order.Implication.respects_iff_satisfiedBy`, `Order.IsImplicationClosed`,
  `Order.isImplicationClosed_iff_satisfiesBase`, `Order.implicationClosure`,
  `Order.implicationClosedFamily`, `Order.isClosureSystem_implicationClosedFamily`,
  `Order.isClosureFamily_implicationClosedFamily`,
  `Order.implicationClosedFamily_eq_baseClosedSets`,
  `Order.isImplicationalBase_implicationClosedFamily`, `Order.implicationClosure_eq_convexityHull`,
  `Order.implicationClosure_eq_forwardChain`: formal implications $X \to y$, embedding into
  `PaperLib.Set.Implication α`, `Σ`-closed sets, the bundled `ClosureOperator (Set α)` sending $S$
  to $S^\Sigma$, and its closed-set range $\mathcal{F}_\Sigma$.
- `Order.unionClosure`, `Order.inter_mem_unionClosure`, `Order.singletonImplications`,
  `Order.mem_singletonImplications_self`, `Order.mem_singletonImplications_trans`,
  `Order.mem_unionClosure_iff_subset_and_isImplicationClosed`,
  `Order.exists_subset_and_isImplicationClosed_not_mem_unionClosure_nat`: union closures,
  preservation of binary intersections, singleton-premise implications $\Sigma_d(\mathcal{F})$,
  exact representation of $\mathcal{U}(\mathcal{F})$ on finite carriers, and infinite-carrier
  sharpness on `ℕ`.
- `Order.IsUnionIrred`, `Order.eq_sUnion_isUnionIrred_of_mem`,
  `Order.unionClosure_setOf_isUnionIrred`, `Order.exists_mem_ne_sUnion_isUnionIrred_nat`:
  union-irreducible elements and generation of union-closed families on finite carriers, with
  infinite-carrier sharpness on `ℕ`.
-/

@[expose] public section

/-! ### Set-family complementation, closure families, and lattice duality -/

namespace Set

section ComplAndClosureFamily

variable {α : Type*}

/-- The *complement family* `complFamily ℱ` of a set system `ℱ : Set (Set α)`, consisting of the
complements `Sᶜ` of all members `S ∈ ℱ`. -/
def complFamily (ℱ : Set (Set α)) : Set (Set α) :=
  compl '' ℱ

/-- Definitional unfolding of `Set.complFamily`. -/
theorem complFamily_def (ℱ : Set (Set α)) : complFamily ℱ = compl '' ℱ :=
  rfl

/-- Membership in `complFamily ℱ` is equivalent to membership of the complement in `ℱ`. -/
@[simp, grind =]
theorem mem_complFamily_iff {ℱ : Set (Set α)} {S : Set α} :
    S ∈ complFamily ℱ ↔ Sᶜ ∈ ℱ :=
  ⟨fun ⟨T, hT, hTS⟩ ↦ hTS ▸ (compl_compl T).symm ▸ hT,
    fun hSc ↦ ⟨Sᶜ, hSc, compl_compl S⟩⟩

/-- Set-family complementation is an involution: `complFamily (complFamily ℱ) = ℱ`. -/
@[simp, grind =]
theorem complFamily_complFamily (ℱ : Set (Set α)) :
    complFamily (complFamily ℱ) = ℱ := by
  ext S
  simp

/-- The complement family of the empty family is empty. -/
@[simp]
theorem complFamily_empty : complFamily (∅ : Set (Set α)) = ∅ :=
  image_empty compl

/-- The complement family of a singleton `{S}` is `{Sᶜ}`. -/
@[simp]
theorem complFamily_singleton (S : Set α) :
    complFamily ({S} : Set (Set α)) = {Sᶜ} :=
  image_singleton

/-- Set-family complementation is injective. -/
theorem complFamily_inj {ℱ₁ ℱ₂ : Set (Set α)} :
    complFamily ℱ₁ = complFamily ℱ₂ ↔ ℱ₁ = ℱ₂ :=
  ⟨fun h ↦ by simpa using congrArg complFamily h, fun h ↦ h ▸ rfl⟩

/-- Elementwise complementation restricts to an order isomorphism between `(ℱ, ⊆)` and the order
dual `(complFamily ℱ)ᵒᵈ`. -/
def complFamilyOrderIso (ℱ : Set (Set α)) : ℱ ≃o (complFamily ℱ)ᵒᵈ where
  toFun S := OrderDual.toDual ⟨S.1ᶜ, mem_complFamily_iff.mpr (by simp [S.2])⟩
  invFun T := ⟨(OrderDual.ofDual T).1ᶜ, by
    simpa using mem_complFamily_iff.mp (OrderDual.ofDual T).2⟩
  left_inv S := Subtype.ext (compl_compl S.1)
  right_inv T := OrderDual.toDual.injective <|
    Subtype.ext (compl_compl (OrderDual.ofDual T).1)
  map_rel_iff' := compl_subset_compl

@[simp]
theorem coe_ofDual_complFamilyOrderIso (ℱ : Set (Set α)) (S : ℱ) :
    ((OrderDual.ofDual (complFamilyOrderIso ℱ S) : complFamily ℱ) : Set α) = (S : Set α)ᶜ :=
  rfl

@[simp]
theorem coe_complFamilyOrderIso_symm (ℱ : Set (Set α)) (T : (complFamily ℱ)ᵒᵈ) :
    ((complFamilyOrderIso ℱ).symm T : Set α) = ((OrderDual.ofDual T : complFamily ℱ) : Set α)ᶜ :=
  rfl

/-- A set family `ℱ : Set (Set α)` is a *(binary) closure family* over `α` if it contains
`Set.univ` and is closed under binary intersections. -/
def IsClosureFamily (ℱ : Set (Set α)) : Prop :=
  Set.univ ∈ ℱ ∧ ∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ

/-- Definitional unfolding of `Set.IsClosureFamily`. -/
theorem isClosureFamily_def (ℱ : Set (Set α)) :
    IsClosureFamily ℱ = (Set.univ ∈ ℱ ∧ ∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ) :=
  rfl

/-- Characterization of `Set.IsClosureFamily`. -/
theorem isClosureFamily_iff {ℱ : Set (Set α)} :
    IsClosureFamily ℱ ↔ Set.univ ∈ ℱ ∧ ∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ :=
  Iff.rfl

/-- Every closure family over `α` contains `Set.univ`. -/
theorem IsClosureFamily.univ_mem {ℱ : Set (Set α)} (hℱ : IsClosureFamily ℱ) :
    Set.univ ∈ ℱ :=
  hℱ.1

/-- Every closure family is closed under binary intersections. -/
theorem IsClosureFamily.inter_mem {ℱ : Set (Set α)} (hℱ : IsClosureFamily ℱ)
    {A B : Set α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) : A ∩ B ∈ ℱ :=
  hℱ.2 hA hB

/-- Every closure family is closed under intersections of finite subfamilies. -/
theorem IsClosureFamily.sInter_mem_of_finite {ℱ 𝒢 : Set (Set α)} (hℱ : IsClosureFamily ℱ)
    (hfin : 𝒢.Finite) (h𝒢 : 𝒢 ⊆ ℱ) : ⋂₀ 𝒢 ∈ ℱ := by
  induction 𝒢, hfin using Set.Finite.induction_on with
  | empty => simpa using hℱ.univ_mem
  | @insert A 𝒢' _ _ ih =>
    rw [sInter_insert]
    exact hℱ.inter_mem (h𝒢 (mem_insert A 𝒢')) (ih ((subset_insert A 𝒢').trans h𝒢))

/-- If `ℱ` is a closure family, then `∅ ∈ complFamily ℱ`. -/
theorem IsClosureFamily.empty_mem_complFamily {ℱ : Set (Set α)} (hℱ : IsClosureFamily ℱ) :
    ∅ ∈ complFamily ℱ := by
  simpa using hℱ.univ_mem

/-- If `ℱ` is a closure family, then `complFamily ℱ` is closed under binary unions. -/
theorem IsClosureFamily.union_mem_complFamily {ℱ : Set (Set α)} (hℱ : IsClosureFamily ℱ)
    {A B : Set α} (hA : A ∈ complFamily ℱ) (hB : B ∈ complFamily ℱ) :
    A ∪ B ∈ complFamily ℱ := by
  rw [mem_complFamily_iff, compl_union]
  exact hℱ.inter_mem (mem_complFamily_iff.mp hA) (mem_complFamily_iff.mp hB)

end ComplAndClosureFamily

end Set

section IsClosureSystemExtensions

open Set (complFamily IsClosureFamily mem_complFamily_iff mem_compl_iff mem_sUnion mem_sInter
  subset_sUnion_of_mem sUnion_subset Subset)

namespace PaperLib.Set

variable {α : Type*}

/-- Every closure system is a binary closure family. -/
theorem IsClosureSystem.isClosureFamily {ℱ : Set (Set α)} (hℱ : IsClosureSystem ℱ) :
    IsClosureFamily ℱ :=
  ⟨hℱ.univ_mem, fun _ _ hA hB ↦ hℱ.inter_mem hA hB⟩

/-- If `ℱ` is a closure system, then `complFamily ℱ` is closed under arbitrary unions. -/
theorem IsClosureSystem.sUnion_mem_complFamily {ℱ : Set (Set α)} (hℱ : IsClosureSystem ℱ)
    {𝒢 : Set (Set α)} (h𝒢 : 𝒢 ⊆ complFamily ℱ) : ⋃₀ 𝒢 ∈ complFamily ℱ := by
  rw [mem_complFamily_iff]
  have heq : (⋃₀ 𝒢)ᶜ = ⋂₀ (complFamily 𝒢) := by
    ext x
    simp only [mem_compl_iff, mem_sUnion, not_exists, not_and, mem_sInter, mem_complFamily_iff]
    exact ⟨fun hx B hBc ↦ by_contra fun hxB ↦ hx Bᶜ hBc (by simpa using hxB),
      fun hx B hB hxB ↦ hx Bᶜ (by simpa using hB) hxB⟩
  rw [heq]
  exact hℱ.sInter_mem fun B hB ↦ by
    simpa using mem_complFamily_iff.mp (h𝒢 (mem_complFamily_iff.mp hB))

/-- A closure system `ℱ` forms a complete lattice under inclusion, lifted along the Galois
insertion of `hℱ.closureOperator`. -/
@[instance_reducible]
def IsClosureSystem.completeLattice {ℱ : Set (Set α)} (hℱ : IsClosureSystem ℱ) :
    CompleteLattice ℱ :=
  hℱ.closureOperator.gi.liftCompleteLattice

/-- The complement family `complFamily ℱ` of a closure system `ℱ` forms a complete lattice under
inclusion (dual to `ℱ` via `complFamilyOrderIso`), in which suprema are set-theoretic unions and
infima are union-interiors. -/
@[instance_reducible]
def IsClosureSystem.complCompleteLattice {ℱ : Set (Set α)} (hℱ : IsClosureSystem ℱ) :
    CompleteLattice (complFamily ℱ) :=
  GaloisCoinsertion.liftCompleteLattice
    ({ choice := fun S _ ↦
         ⟨⋃₀ {U : Set α | U ⊆ S ∧ U ∈ complFamily ℱ},
           hℱ.sUnion_mem_complFamily fun _ hU ↦ hU.2⟩
       gc := fun U _ ↦ ⟨fun h ↦ subset_sUnion_of_mem ⟨h, U.2⟩,
         fun h ↦ Subset.trans h (sUnion_subset fun _ hV ↦ hV.1)⟩
       u_l_le := fun _ ↦ sUnion_subset fun _ hU ↦ hU.1
       choice_eq := fun _ _ ↦ rfl } :
      GaloisCoinsertion Subtype.val
        (fun S ↦ ⟨⋃₀ {U : Set α | U ⊆ S ∧ U ∈ complFamily ℱ},
          hℱ.sUnion_mem_complFamily fun _ hU ↦ hU.2⟩))

end PaperLib.Set

end IsClosureSystemExtensions

namespace Set

section ClosureFamilyEquiv

variable {α : Type*}

/-- On a finite carrier `α`, binary closure families and closure systems coincide. -/
theorem isClosureFamily_iff_isClosureSystem [Finite α] {ℱ : Set (Set α)} :
    IsClosureFamily ℱ ↔ PaperLib.Set.IsClosureSystem ℱ :=
  ⟨fun hℱ ↦ PaperLib.Set.isClosureSystem_of_finite hℱ.univ_mem
      fun _ _ hA hB ↦ hℱ.inter_mem hA hB,
    PaperLib.Set.IsClosureSystem.isClosureFamily⟩

/-- Sharpness of `[Finite α]` in `Set.isClosureFamily_iff_isClosureSystem`: the family of
cofinite subsets of `ℕ` is a binary closure family that is not a closure system. -/
theorem exists_isClosureFamily_not_isClosureSystem_nat :
    ∃ ℱ : Set (Set ℕ), IsClosureFamily ℱ ∧ ¬ PaperLib.Set.IsClosureSystem ℱ := by
  refine ⟨{S : Set ℕ | Sᶜ.Finite}, ⟨by simp, fun A B hA hB ↦ ?_⟩, fun hsys ↦ ?_⟩
  · change (A ∩ B)ᶜ.Finite
    rw [compl_inter]
    exact hA.union hB
  · have hsub : (range fun n : ℕ ↦ ({n}ᶜ : Set ℕ)) ⊆ {S : Set ℕ | Sᶜ.Finite} := by
      rintro S ⟨n, rfl⟩
      simp
    have hmem : ⋂₀ (range fun n : ℕ ↦ ({n}ᶜ : Set ℕ)) ∈ {S : Set ℕ | Sᶜ.Finite} :=
      hsys.sInter_mem hsub
    have hempty : ⋂₀ (range fun n : ℕ ↦ ({n}ᶜ : Set ℕ)) = ∅ := by
      ext n
      simp only [mem_sInter, mem_range, forall_exists_index, forall_apply_eq_imp_iff,
        mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_forall, not_not]
      exact ⟨n, rfl⟩
    rw [hempty] at hmem
    exact infinite_univ (by simpa using hmem)

end ClosureFamilyEquiv

end Set

/-! ### Formal implications and implicational closure operators -/

namespace Order

section ImplicationClosure

variable {α : Type*}

/-- A formal implication `X → y` over a carrier `α`, consisting of a premise subset `X : Set α`
and a conclusion element `y : α`. -/
@[ext]
structure Implication (α : Type*) where
  /-- The premise subset `X ⊆ α` of the implication. -/
  premise : Set α
  /-- The conclusion element `y ∈ α` of the implication. -/
  conclusion : α

namespace Implication

/-- A subset `S : Set α` *respects* (satisfies) an implication `imp` if `imp.premise ⊆ S` implies
`imp.conclusion ∈ S`. -/
def Respects (imp : Implication α) (S : Set α) : Prop :=
  imp.premise ⊆ S → imp.conclusion ∈ S

/-- Definitional unfolding of `Order.Implication.Respects`. -/
theorem respects_def (imp : Implication α) (S : Set α) :
    imp.Respects S = (imp.premise ⊆ S → imp.conclusion ∈ S) :=
  rfl

/-- Characterization of `Order.Implication.Respects`. -/
@[simp, grind =]
theorem respects_iff {imp : Implication α} {S : Set α} :
    imp.Respects S ↔ (imp.premise ⊆ S → imp.conclusion ∈ S) :=
  Iff.rfl

/-- Embeds an element-conclusion implication `X → y` (`Order.Implication α`) as a
singleton-conclusion set implication `X → {y}` (`PaperLib.Set.Implication α`). -/
def toSetImplication (imp : Implication α) : PaperLib.Set.Implication α :=
  ⟨imp.premise, {imp.conclusion}⟩

/-- Definitional unfolding of `Order.Implication.toSetImplication`. -/
theorem toSetImplication_def (imp : Implication α) :
    imp.toSetImplication = ⟨imp.premise, {imp.conclusion}⟩ :=
  rfl

/-- The premise of `imp.toSetImplication` is `imp.premise`. -/
@[simp]
theorem toSetImplication_premise (imp : Implication α) :
    imp.toSetImplication.premise = imp.premise :=
  rfl

/-- The conclusion of `imp.toSetImplication` is `{imp.conclusion}`. -/
@[simp]
theorem toSetImplication_conclusion (imp : Implication α) :
    imp.toSetImplication.conclusion = {imp.conclusion} :=
  rfl

/-- Respecting `imp : Order.Implication α` is equivalent to satisfying `imp.toSetImplication :
PaperLib.Set.Implication α`. -/
theorem respects_iff_satisfiedBy {imp : Implication α} {S : Set α} :
    imp.Respects S ↔ imp.toSetImplication.SatisfiedBy S := by
  rw [respects_iff, PaperLib.Set.Implication.satisfiedBy_iff, toSetImplication_premise,
    toSetImplication_conclusion, Set.singleton_subset_iff]

end Implication

/-- A subset `S : Set α` is closed under an implicational system `𝒮 : Set (Implication α)` if `S`
respects every implication `imp ∈ 𝒮`. -/
def IsImplicationClosed (𝒮 : Set (Implication α)) (S : Set α) : Prop :=
  ∀ ⦃imp⦄, imp ∈ 𝒮 → imp.Respects S

/-- Definitional unfolding of `Order.IsImplicationClosed`. -/
theorem isImplicationClosed_def (𝒮 : Set (Implication α)) (S : Set α) :
    IsImplicationClosed 𝒮 S = (∀ ⦃imp⦄, imp ∈ 𝒮 → imp.Respects S) :=
  rfl

/-- Explicit premise-to-conclusion characterization of `Order.IsImplicationClosed`. -/
theorem isImplicationClosed_iff {𝒮 : Set (Implication α)} {S : Set α} :
    IsImplicationClosed 𝒮 S ↔
      ∀ ⦃imp⦄, imp ∈ 𝒮 → imp.premise ⊆ S → imp.conclusion ∈ S :=
  Iff.rfl

/-- The full carrier `Set.univ` is closed under every implicational system. -/
@[simp]
theorem isImplicationClosed_univ (𝒮 : Set (Implication α)) :
    IsImplicationClosed 𝒮 Set.univ :=
  fun _ _ _ ↦ Set.mem_univ _

/-- Binary intersections preserve `Order.IsImplicationClosed`. -/
theorem IsImplicationClosed.inter {𝒮 : Set (Implication α)} {A B : Set α}
    (hA : IsImplicationClosed 𝒮 A) (hB : IsImplicationClosed 𝒮 B) :
    IsImplicationClosed 𝒮 (A ∩ B) :=
  fun _ himp hprem ↦
    ⟨hA himp (hprem.trans Set.inter_subset_left),
      hB himp (hprem.trans Set.inter_subset_right)⟩

/-- Arbitrary intersections `⋂₀ 𝒢` preserve `Order.IsImplicationClosed`. -/
theorem isImplicationClosed_sInter {𝒮 : Set (Implication α)} {𝒢 : Set (Set α)}
    (h𝒢 : ∀ S ∈ 𝒢, IsImplicationClosed 𝒮 S) :
    IsImplicationClosed 𝒮 (⋂₀ 𝒢) :=
  fun _ himp hprem T hT ↦ h𝒢 T hT himp (hprem.trans (Set.sInter_subset_of_mem hT))

/-- Every subset `S : Set α` is closed under the empty implicational system. -/
@[simp]
theorem isImplicationClosed_empty_sys (S : Set α) :
    IsImplicationClosed (∅ : Set (Implication α)) S :=
  fun _ himp ↦ False.elim himp

/-- Antitonicity of `Order.IsImplicationClosed` in the implicational system: enlarging `𝒮` shrinks
the class of closed sets. -/
theorem IsImplicationClosed.anti_sys {𝒮₁ 𝒮₂ : Set (Implication α)} {S : Set α}
    (h : 𝒮₁ ⊆ 𝒮₂) (hS : IsImplicationClosed 𝒮₂ S) :
    IsImplicationClosed 𝒮₁ S :=
  fun _ himp ↦ hS (h himp)

/-- The implicational closure operator `S ↦ S^𝒮` bundled as a `ClosureOperator (Set α)`, sending
`S` to `⋂₀ {T : Set α | S ⊆ T ∧ IsImplicationClosed 𝒮 T}` with closedness predicate
`IsImplicationClosed 𝒮`. -/
def implicationClosure (𝒮 : Set (Implication α)) : ClosureOperator (Set α) :=
  ClosureOperator.ofPred
    (fun S ↦ ⋂₀ {T : Set α | S ⊆ T ∧ IsImplicationClosed 𝒮 T})
    (IsImplicationClosed 𝒮)
    (fun _ ↦ Set.subset_sInter fun _ hT ↦ hT.1)
    (fun _ ↦ isImplicationClosed_sInter fun _ hT ↦ hT.2)
    (fun _ _ hST hT ↦ Set.sInter_subset_of_mem ⟨hST, hT⟩)

/-- Definitional unfolding of `Order.implicationClosure`. -/
theorem implicationClosure_def (𝒮 : Set (Implication α)) :
    implicationClosure 𝒮 =
      ClosureOperator.ofPred
        (fun S ↦ ⋂₀ {T : Set α | S ⊆ T ∧ IsImplicationClosed 𝒮 T})
        (IsImplicationClosed 𝒮)
        (fun _ ↦ Set.subset_sInter fun _ hT ↦ hT.1)
        (fun _ ↦ isImplicationClosed_sInter fun _ hT ↦ hT.2)
        (fun _ _ hST hT ↦ Set.sInter_subset_of_mem ⟨hST, hT⟩) :=
  rfl

/-- Evaluation of `Order.implicationClosure` as the intersection of all `𝒮`-closed supersets. -/
theorem implicationClosure_apply (𝒮 : Set (Implication α)) (S : Set α) :
    implicationClosure 𝒮 S = ⋂₀ {T : Set α | S ⊆ T ∧ IsImplicationClosed 𝒮 T} :=
  rfl

/-- Extensivity of implicational closure: `S ⊆ implicationClosure 𝒮 S`. -/
theorem subset_implicationClosure (𝒮 : Set (Implication α)) (S : Set α) :
    S ⊆ implicationClosure 𝒮 S :=
  (implicationClosure 𝒮).le_closure S

/-- The implicational closure `implicationClosure 𝒮 S` is always `𝒮`-closed. -/
theorem isImplicationClosed_implicationClosure (𝒮 : Set (Implication α)) (S : Set α) :
    IsImplicationClosed 𝒮 (implicationClosure 𝒮 S) :=
  (implicationClosure 𝒮).isClosed_closure S

/-- Minimality of implicational closure: `implicationClosure 𝒮 S` is contained in every `𝒮`-closed
superset `T` of `S`. -/
theorem implicationClosure_minimal {𝒮 : Set (Implication α)} {S T : Set α}
    (hST : S ⊆ T) (hT : IsImplicationClosed 𝒮 T) :
    implicationClosure 𝒮 S ⊆ T :=
  (implicationClosure 𝒮).closure_min hST hT

/-- The closedness predicate of `implicationClosure 𝒮` is `IsImplicationClosed 𝒮`. -/
@[simp, grind =]
theorem implicationClosure_isClosed_iff {𝒮 : Set (Implication α)} {S : Set α} :
    (implicationClosure 𝒮).IsClosed S ↔ IsImplicationClosed 𝒮 S :=
  Iff.rfl

/-- Fixed-point characterization: `implicationClosure 𝒮 S = S` if and only if `S` is `𝒮`-closed. -/
theorem implicationClosure_eq_self_iff {𝒮 : Set (Implication α)} {S : Set α} :
    implicationClosure 𝒮 S = S ↔ IsImplicationClosed 𝒮 S :=
  (implicationClosure 𝒮).isClosed_iff.symm

/-- Monotonicity of `implicationClosure` in the implicational system `𝒮`. -/
theorem implicationClosure_mono_sys {𝒮₁ 𝒮₂ : Set (Implication α)}
    (h : 𝒮₁ ⊆ 𝒮₂) (S : Set α) :
    implicationClosure 𝒮₁ S ⊆ implicationClosure 𝒮₂ S :=
  implicationClosure_minimal (subset_implicationClosure 𝒮₂ S)
    ((isImplicationClosed_implicationClosure 𝒮₂ S).anti_sys h)

/-- Closure under the empty implicational system is the identity. -/
@[simp]
theorem implicationClosure_empty_sys (S : Set α) :
    implicationClosure (∅ : Set (Implication α)) S = S :=
  implicationClosure_eq_self_iff.mpr (isImplicationClosed_empty_sys S)

/-- The closure system `ℱ_𝒮 = {S^𝒮 | S ⊆ α}` induced by an implicational system `𝒮`, defined as
`Set.range (implicationClosure 𝒮)`. -/
def implicationClosedFamily (𝒮 : Set (Implication α)) : Set (Set α) :=
  Set.range (implicationClosure 𝒮)

/-- Definitional unfolding of `Order.implicationClosedFamily`. -/
theorem implicationClosedFamily_def (𝒮 : Set (Implication α)) :
    implicationClosedFamily 𝒮 = Set.range (implicationClosure 𝒮) :=
  rfl

/-- Membership in `implicationClosedFamily 𝒮` is equivalent to `IsImplicationClosed 𝒮`. -/
@[simp, grind =]
theorem mem_implicationClosedFamily_iff {𝒮 : Set (Implication α)} {S : Set α} :
    S ∈ implicationClosedFamily 𝒮 ↔ IsImplicationClosed 𝒮 S := by
  rw [implicationClosedFamily_def, ← (implicationClosure 𝒮).setOfPred_isClosed_eq_range_closure]
  rfl

/-- Identification of `implicationClosedFamily 𝒮` with `{S | IsImplicationClosed 𝒮 S}`. -/
theorem implicationClosedFamily_eq_setOf_isImplicationClosed (𝒮 : Set (Implication α)) :
    implicationClosedFamily 𝒮 = {S : Set α | IsImplicationClosed 𝒮 S} :=
  Set.ext fun _ ↦ mem_implicationClosedFamily_iff

/-- Every implicational closed-set family `implicationClosedFamily 𝒮` is a closure system. -/
theorem isClosureSystem_implicationClosedFamily (𝒮 : Set (Implication α)) :
    PaperLib.Set.IsClosureSystem (implicationClosedFamily 𝒮) := by
  refine ⟨?_, fun 𝒢 h𝒢 ↦ ?_⟩
  · rw [mem_implicationClosedFamily_iff]
    exact isImplicationClosed_univ 𝒮
  · rw [mem_implicationClosedFamily_iff]
    exact isImplicationClosed_sInter fun S hS ↦ mem_implicationClosedFamily_iff.mp (h𝒢 hS)

/-- Every implicational closed-set family `implicationClosedFamily 𝒮` is a binary closure family. -/
theorem isClosureFamily_implicationClosedFamily (𝒮 : Set (Implication α)) :
    Set.IsClosureFamily (implicationClosedFamily 𝒮) :=
  (isClosureSystem_implicationClosedFamily 𝒮).isClosureFamily

/-- A subset `S` is closed under `𝒮 : Set (Order.Implication α)` if and only if it satisfies the
embedded set-implicational base `Order.Implication.toSetImplication '' 𝒮`. -/
theorem isImplicationClosed_iff_satisfiesBase {𝒮 : Set (Implication α)} {S : Set α} :
    IsImplicationClosed 𝒮 S ↔
      PaperLib.Set.SatisfiesBase (Implication.toSetImplication '' 𝒮) S := by
  rw [isImplicationClosed_def, PaperLib.Set.satisfiesBase_iff]
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨imp, himp, rfl⟩
    exact Implication.respects_iff_satisfiedBy.mp (h himp)
  · intro h imp himp
    exact Implication.respects_iff_satisfiedBy.mpr (h ⟨imp, himp, rfl⟩)

/-- The closed-set family `Order.implicationClosedFamily 𝒮` coincides with
`PaperLib.Set.baseClosedSets (Order.Implication.toSetImplication '' 𝒮)`. -/
theorem implicationClosedFamily_eq_baseClosedSets (𝒮 : Set (Implication α)) :
    implicationClosedFamily 𝒮 =
      PaperLib.Set.baseClosedSets (Implication.toSetImplication '' 𝒮) := by
  ext S
  rw [mem_implicationClosedFamily_iff, PaperLib.Set.mem_baseClosedSets_iff,
    isImplicationClosed_iff_satisfiesBase]

/-- `Order.Implication.toSetImplication '' 𝒮` is an implicational base of
`Order.implicationClosedFamily 𝒮`. -/
theorem isImplicationalBase_implicationClosedFamily (𝒮 : Set (Implication α)) :
    PaperLib.Set.IsImplicationalBase (implicationClosedFamily 𝒮)
      (Implication.toSetImplication '' 𝒮) := by
  rw [PaperLib.Set.isImplicationalBase_iff, implicationClosedFamily_eq_baseClosedSets]

/-- The closure operator `Order.implicationClosure 𝒮` agrees pointwise with
`Set.convexityHull (Order.implicationClosedFamily 𝒮)`. -/
theorem implicationClosure_eq_convexityHull (𝒮 : Set (Implication α)) (S : Set α) :
    implicationClosure 𝒮 S = Set.convexityHull (implicationClosedFamily 𝒮) S := by
  rw [implicationClosure_apply, Set.convexityHull_def]
  congr 1
  ext T
  simp [mem_implicationClosedFamily_iff, and_comm]

/-- On a finite ground type `α`, `Order.implicationClosure 𝒮 S` coincides with
`PaperLib.Set.forwardChain (Order.Implication.toSetImplication '' 𝒮) S`. -/
theorem implicationClosure_eq_forwardChain [Finite α] (𝒮 : Set (Implication α)) (S : Set α) :
    implicationClosure 𝒮 S =
      PaperLib.Set.forwardChain (Implication.toSetImplication '' 𝒮) S := by
  rw [implicationClosure_eq_convexityHull]
  exact (isImplicationalBase_implicationClosedFamily 𝒮).convexityHull_eq_forwardChain S

end ImplicationClosure

/-! ### Union closures and singleton-premise (Alexandroff) representation -/

section UnionClosureAndSingleton

variable {α : Type*}

/-- The *union closure* `{⋃₀ ℐ | ℐ ⊆ ℱ}` of a set family `ℱ : Set (Set α)`. -/
def unionClosure (ℱ : Set (Set α)) : Set (Set α) :=
  {S | ∃ ℐ ⊆ ℱ, S = ⋃₀ ℐ}

/-- Definitional unfolding of `Order.unionClosure`. -/
theorem unionClosure_def (ℱ : Set (Set α)) :
    unionClosure ℱ = {S | ∃ ℐ ⊆ ℱ, S = ⋃₀ ℐ} :=
  rfl

/-- Membership characterization for `Order.unionClosure`. -/
theorem mem_unionClosure_iff {ℱ : Set (Set α)} {S : Set α} :
    S ∈ unionClosure ℱ ↔ ∃ ℐ ⊆ ℱ, S = ⋃₀ ℐ :=
  Iff.rfl

/-- Every member of `ℱ` belongs to `unionClosure ℱ`. -/
theorem subset_unionClosure (ℱ : Set (Set α)) : ℱ ⊆ unionClosure ℱ :=
  fun S hS ↦ ⟨{S}, Set.singleton_subset_iff.mpr hS, (Set.sUnion_singleton S).symm⟩

/-- The empty set always belongs to `unionClosure ℱ` (via `ℐ = ∅`). -/
@[simp]
theorem empty_mem_unionClosure (ℱ : Set (Set α)) : ∅ ∈ unionClosure ℱ :=
  ⟨∅, Set.empty_subset ℱ, Set.sUnion_empty.symm⟩

/-- Binary unions preserve `unionClosure ℱ`. -/
theorem union_mem_unionClosure {ℱ : Set (Set α)} {A B : Set α}
    (hA : A ∈ unionClosure ℱ) (hB : B ∈ unionClosure ℱ) :
    A ∪ B ∈ unionClosure ℱ := by
  obtain ⟨ℐ₁, hℐ₁, rfl⟩ := hA
  obtain ⟨ℐ₂, hℐ₂, rfl⟩ := hB
  exact ⟨ℐ₁ ∪ ℐ₂, Set.union_subset hℐ₁ hℐ₂, (Set.sUnion_union ℐ₁ ℐ₂).symm⟩

/-- Arbitrary unions preserve `unionClosure ℱ`. -/
theorem sUnion_mem_unionClosure {ℱ 𝒢 : Set (Set α)}
    (h𝒢 : 𝒢 ⊆ unionClosure ℱ) : ⋃₀ 𝒢 ∈ unionClosure ℱ := by
  refine ⟨{B ∈ ℱ | ∃ H ∈ 𝒢, B ⊆ H}, fun _ hB ↦ hB.1, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨H, hH, hxH⟩ := Set.mem_sUnion.mp hx
    obtain ⟨ℐ, hℐ, rfl⟩ := h𝒢 hH
    obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp hxH
    exact Set.mem_sUnion.mpr
      ⟨B, ⟨hℐ hB, ⋃₀ ℐ, hH, Set.subset_sUnion_of_mem hB⟩, hxB⟩
  · exact Set.sUnion_subset fun _ ⟨_, H, hH, hBH⟩ ↦ hBH.trans (Set.subset_sUnion_of_mem hH)

/-- The ambient union `⋃₀ ℱ` is the greatest element of `unionClosure ℱ`. -/
@[simp]
theorem sUnion_mem_unionClosure_self (ℱ : Set (Set α)) :
    ⋃₀ ℱ ∈ unionClosure ℱ :=
  ⟨ℱ, Set.Subset.rfl, rfl⟩

/-- Every member of `unionClosure ℱ` is contained in `⋃₀ ℱ`. -/
theorem subset_sUnion_of_mem_unionClosure {ℱ : Set (Set α)} {S : Set α}
    (hS : S ∈ unionClosure ℱ) : S ⊆ ⋃₀ ℱ := by
  obtain ⟨ℐ, hℐ, rfl⟩ := hS
  exact Set.sUnion_mono hℐ

/-- Distributivity of binary intersections over `unionClosure`: if `ℱ` is closed under binary
intersections, then `unionClosure ℱ` is also closed under binary intersections. -/
theorem inter_mem_unionClosure {ℱ : Set (Set α)}
    (hinter : ∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ) {A B : Set α}
    (hA : A ∈ unionClosure ℱ) (hB : B ∈ unionClosure ℱ) :
    A ∩ B ∈ unionClosure ℱ := by
  obtain ⟨ℐ₁, hℐ₁, rfl⟩ := hA
  obtain ⟨ℐ₂, hℐ₂, rfl⟩ := hB
  refine ⟨{C | ∃ U ∈ ℐ₁, ∃ V ∈ ℐ₂, C = U ∩ V}, ?_, ?_⟩
  · rintro _ ⟨U, hU, V, hV, rfl⟩
    exact hinter (hℐ₁ hU) (hℐ₂ hV)
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_sUnion]
    exact ⟨fun ⟨⟨U, hU, hxU⟩, ⟨V, hV, hxV⟩⟩ ↦ ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, hxU, hxV⟩,
      fun ⟨_, ⟨U, hU, V, hV, rfl⟩, hxU, hxV⟩ ↦ ⟨⟨U, hU, hxU⟩, ⟨V, hV, hxV⟩⟩⟩

/-- The *singleton-premise implicational system* `Σ_d(ℱ)` on the support `S* = ⋃₀ ℱ` of a set
family `ℱ : Set (Set α)`, consisting of all implications `{x} → z` with `x, z ∈ ⋃₀ ℱ` such that
every `A ∈ ℱ` containing `x` also contains `z`. -/
def singletonImplications (ℱ : Set (Set α)) : Set (Implication α) :=
  {imp | ∃ x ∈ ⋃₀ ℱ, ∃ z ∈ ⋃₀ ℱ, (∀ A ∈ ℱ, x ∈ A → z ∈ A) ∧ imp = ⟨{x}, z⟩}

/-- Definitional unfolding of `Order.singletonImplications`. -/
theorem singletonImplications_def (ℱ : Set (Set α)) :
    singletonImplications ℱ =
      {imp | ∃ x ∈ ⋃₀ ℱ, ∃ z ∈ ⋃₀ ℱ, (∀ A ∈ ℱ, x ∈ A → z ∈ A) ∧ imp = ⟨{x}, z⟩} :=
  rfl

/-- Membership characterization for `Order.singletonImplications`. -/
theorem mem_singletonImplications_iff {ℱ : Set (Set α)} {imp : Implication α} :
    imp ∈ singletonImplications ℱ ↔
      ∃ x ∈ ⋃₀ ℱ, ∃ z ∈ ⋃₀ ℱ, (∀ A ∈ ℱ, x ∈ A → z ∈ A) ∧ imp = ⟨{x}, z⟩ :=
  Iff.rfl

/-- Simp characterization for singleton-premise implications `⟨{x}, z⟩ ∈ singletonImplications ℱ`.
-/
@[simp, grind =]
theorem mk_singleton_mem_singletonImplications_iff {ℱ : Set (Set α)} {x z : α} :
    (⟨{x}, z⟩ : Implication α) ∈ singletonImplications ℱ ↔
      x ∈ ⋃₀ ℱ ∧ z ∈ ⋃₀ ℱ ∧ ∀ A ∈ ℱ, x ∈ A → z ∈ A := by
  rw [mem_singletonImplications_iff]
  refine ⟨?_, fun ⟨hx, hz, hA⟩ ↦ ⟨x, hx, z, hz, hA, rfl⟩⟩
  rintro ⟨x', hx', z', hz', hA, heq⟩
  obtain ⟨hxx', rfl⟩ := Implication.mk.injEq _ _ _ _ |>.mp heq
  obtain rfl := Set.singleton_eq_singleton_iff.mp hxx'.symm
  exact ⟨hx', hz', hA⟩

/-- Reflexivity of `singletonImplications ℱ` on `⋃₀ ℱ`. -/
theorem mem_singletonImplications_self {ℱ : Set (Set α)} {x : α} (hx : x ∈ ⋃₀ ℱ) :
    (⟨{x}, x⟩ : Implication α) ∈ singletonImplications ℱ :=
  ⟨x, hx, x, hx, fun _ _ hxA ↦ hxA, rfl⟩

/-- Transitivity of `singletonImplications ℱ`. -/
theorem mem_singletonImplications_trans {ℱ : Set (Set α)} {x y z : α}
    (hxy : (⟨{x}, y⟩ : Implication α) ∈ singletonImplications ℱ)
    (hyz : (⟨{y}, z⟩ : Implication α) ∈ singletonImplications ℱ) :
    (⟨{x}, z⟩ : Implication α) ∈ singletonImplications ℱ := by
  rw [mk_singleton_mem_singletonImplications_iff] at hxy hyz ⊢
  exact ⟨hxy.1, hyz.2.1, fun A hA hxA ↦ hyz.2.2 A hA (hxy.2.2 A hA hxA)⟩

/-- Every member `A ∈ ℱ` is closed under `singletonImplications ℱ`. -/
theorem isImplicationClosed_singletonImplications_of_mem {ℱ : Set (Set α)} {A : Set α}
    (hA : A ∈ ℱ) : IsImplicationClosed (singletonImplications ℱ) A := by
  rintro _ ⟨x, _, z, _, himp, rfl⟩ hprem
  exact himp A hA (hprem (Set.mem_singleton x))

/-- Every member `S ∈ unionClosure ℱ` is closed under `singletonImplications ℱ`. -/
theorem isImplicationClosed_singletonImplications_of_mem_unionClosure {ℱ : Set (Set α)}
    {S : Set α} (hS : S ∈ unionClosure ℱ) :
    IsImplicationClosed (singletonImplications ℱ) S := by
  obtain ⟨ℐ, hℐ, rfl⟩ := hS
  rintro _ ⟨x, _, z, _, himp, rfl⟩ hprem
  obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp (hprem (Set.mem_singleton x))
  exact Set.mem_sUnion.mpr ⟨A, hA, himp A (hℐ hA) hxA⟩

private lemma sInter_mem_of_finite_nonempty {ℱ 𝒢 : Set (Set α)}
    (hinter : ∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ)
    (hfin : 𝒢.Finite) (hne : 𝒢.Nonempty) (h𝒢 : 𝒢 ⊆ ℱ) : ⋂₀ 𝒢 ∈ ℱ := by
  induction 𝒢, hfin using Set.Finite.induction_on with
  | empty => exact False.elim (Set.not_nonempty_empty hne)
  | @insert A 𝒢' _ _ ih =>
    rcases 𝒢'.eq_empty_or_nonempty with rfl | hne'
    · simpa using h𝒢 (Set.mem_insert A ∅)
    · rw [Set.sInter_insert]
      exact hinter (h𝒢 (Set.mem_insert A 𝒢')) (ih hne' ((Set.subset_insert A 𝒢').trans h𝒢))

/-- **Singleton-premise (Alexandroff) representation of union closures**: on a finite carrier `α`,
if `ℱ` is closed under binary intersections, then `S ∈ unionClosure ℱ` if and only if `S ⊆ ⋃₀ ℱ`
and `S` is closed under `singletonImplications ℱ`. -/
theorem mem_unionClosure_iff_subset_and_isImplicationClosed [Finite α] {ℱ : Set (Set α)}
    (hinter : ∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ) {S : Set α} :
    S ∈ unionClosure ℱ ↔
      S ⊆ ⋃₀ ℱ ∧ IsImplicationClosed (singletonImplications ℱ) S := by
  refine ⟨fun hS ↦ ⟨subset_sUnion_of_mem_unionClosure hS,
    isImplicationClosed_singletonImplications_of_mem_unionClosure hS⟩, ?_⟩
  rintro ⟨hS_sub, hS_cl⟩
  refine ⟨{A ∈ ℱ | A ⊆ S}, fun _ hA ↦ hA.1, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hx_supp : x ∈ ⋃₀ ℱ := hS_sub hx
    obtain ⟨A₀, hA₀, hxA₀⟩ := Set.mem_sUnion.mp hx_supp
    let 𝒢x : Set (Set α) := {A ∈ ℱ | x ∈ A}
    have hMx_mem : ⋂₀ 𝒢x ∈ ℱ :=
      sInter_mem_of_finite_nonempty hinter 𝒢x.toFinite ⟨A₀, hA₀, hxA₀⟩ (fun _ hA ↦ hA.1)
    have hx_Mx : x ∈ ⋂₀ 𝒢x := Set.mem_sInter.mpr fun _ hA ↦ hA.2
    have hMx_sub : ⋂₀ 𝒢x ⊆ S := by
      intro z hz
      have hz_supp : z ∈ ⋃₀ ℱ := Set.mem_sUnion.mpr ⟨⋂₀ 𝒢x, hMx_mem, hz⟩
      have himp : (⟨{x}, z⟩ : Implication α) ∈ singletonImplications ℱ :=
        ⟨x, hx_supp, z, hz_supp, fun A hA hxA ↦ Set.mem_sInter.mp hz A ⟨hA, hxA⟩, rfl⟩
      exact hS_cl himp (Set.singleton_subset_iff.mpr hx)
    exact Set.mem_sUnion.mpr ⟨⋂₀ 𝒢x, ⟨hMx_mem, hMx_sub⟩, hx_Mx⟩
  · exact Set.sUnion_subset fun _ hA ↦ hA.2

/-- Sharpness of `[Finite α]` in `Order.mem_unionClosure_iff_subset_and_isImplicationClosed`: for
the cofinite family `ℱ` on `ℕ`, `{0} ⊆ ⋃₀ ℱ` and `{0}` is `singletonImplications ℱ`-closed, yet
`{0} ∉ unionClosure ℱ`. -/
theorem exists_subset_and_isImplicationClosed_not_mem_unionClosure_nat :
    ∃ (ℱ : Set (Set ℕ)) (S : Set ℕ),
      (∀ ⦃A B⦄, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ) ∧
      S ⊆ ⋃₀ ℱ ∧
      IsImplicationClosed (singletonImplications ℱ) S ∧
      S ∉ unionClosure ℱ := by
  let ℱ : Set (Set ℕ) := {A : Set ℕ | Aᶜ.Finite}
  refine ⟨ℱ, {0}, fun A B hA hB ↦ ?_, ?_, ?_, ?_⟩
  · change (A ∩ B)ᶜ.Finite
    rw [Set.compl_inter]
    exact hA.union hB
  · intro x _
    exact Set.mem_sUnion.mpr ⟨Set.univ, by simp [ℱ], Set.mem_univ x⟩
  · rintro _ ⟨x, _, z, _, himp, rfl⟩ hprem
    have hx0 : x = 0 := Set.mem_singleton_iff.mp (hprem (Set.mem_singleton x))
    subst hx0
    by_contra hz0
    have hzc : ({z}ᶜ : Set ℕ) ∈ ℱ := by simp [ℱ]
    have h0_mem : (0 : ℕ) ∈ ({z}ᶜ : Set ℕ) := Ne.symm (Set.mem_singleton_iff.not.mp hz0)
    exact himp ({z}ᶜ) hzc h0_mem rfl
  · rintro ⟨ℐ, hℐ, heq⟩
    have h0_mem : (0 : ℕ) ∈ ⋃₀ ℐ := heq ▸ Set.mem_singleton 0
    obtain ⟨A, hA, _⟩ := Set.mem_sUnion.mp h0_mem
    have hA_sub : A ⊆ {0} := heq ▸ Set.subset_sUnion_of_mem hA
    have hA_fin : A.Finite := (Set.finite_singleton 0).subset hA_sub
    have huniv_fin : (Set.univ : Set ℕ).Finite := by
      rw [← Set.compl_union_self A]
      exact (hℐ hA).union hA_fin
    exact Set.infinite_univ huniv_fin

end UnionClosureAndSingleton

/-! ### Union-irreducible generation on finite carriers -/

section UnionIrred

variable {α : Type*}

/-- A subset `S : Set α` is *union-irreducible* in a set family `𝒢 : Set (Set α)` if `S ∈ 𝒢`,
`S` is nonempty, and `S = S₁ ∪ S₂` with `S₁, S₂ ∈ 𝒢` implies `S = S₁` or `S = S₂`. -/
def IsUnionIrred (𝒢 : Set (Set α)) (S : Set α) : Prop :=
  S ∈ 𝒢 ∧ S.Nonempty ∧ ∀ ⦃S₁ S₂⦄, S₁ ∈ 𝒢 → S₂ ∈ 𝒢 → S = S₁ ∪ S₂ → S = S₁ ∨ S = S₂

/-- Definitional unfolding of `Order.IsUnionIrred`. -/
theorem isUnionIrred_def (𝒢 : Set (Set α)) (S : Set α) :
    IsUnionIrred 𝒢 S =
      (S ∈ 𝒢 ∧ S.Nonempty ∧
        ∀ ⦃S₁ S₂⦄, S₁ ∈ 𝒢 → S₂ ∈ 𝒢 → S = S₁ ∪ S₂ → S = S₁ ∨ S = S₂) :=
  rfl

/-- Characterization of `Order.IsUnionIrred`. -/
theorem isUnionIrred_iff {𝒢 : Set (Set α)} {S : Set α} :
    IsUnionIrred 𝒢 S ↔
      S ∈ 𝒢 ∧ S.Nonempty ∧
        ∀ ⦃S₁ S₂⦄, S₁ ∈ 𝒢 → S₂ ∈ 𝒢 → S = S₁ ∪ S₂ → S = S₁ ∨ S = S₂ :=
  Iff.rfl

/-- Every union-irreducible member of `𝒢` belongs to `𝒢`. -/
theorem IsUnionIrred.mem {𝒢 : Set (Set α)} {S : Set α} (h : IsUnionIrred 𝒢 S) : S ∈ 𝒢 :=
  h.1

/-- Every union-irreducible member of `𝒢` is nonempty. -/
theorem IsUnionIrred.nonempty {𝒢 : Set (Set α)} {S : Set α} (h : IsUnionIrred 𝒢 S) :
    S.Nonempty :=
  h.2.1

/-- Binary union indecomposability of a union-irreducible set in `𝒢`. -/
theorem IsUnionIrred.eq_or_eq_of_union {𝒢 : Set (Set α)} {S S₁ S₂ : Set α}
    (h : IsUnionIrred 𝒢 S) (h₁ : S₁ ∈ 𝒢) (h₂ : S₂ ∈ 𝒢) (hu : S = S₁ ∪ S₂) :
    S = S₁ ∨ S = S₂ :=
  h.2.2 h₁ h₂ hu

/-- **Union-irreducible generation on finite carriers**: if `α` is finite and `𝒢 : Set (Set α)`
contains `∅` and is closed under binary unions, then every member `S ∈ 𝒢` equals the union of all
union-irreducible members of `𝒢` contained in `S`. -/
theorem eq_sUnion_isUnionIrred_of_mem [Finite α] {𝒢 : Set (Set α)}
    (hempty : ∅ ∈ 𝒢) (hunion : ∀ ⦃A B⦄, A ∈ 𝒢 → B ∈ 𝒢 → A ∪ B ∈ 𝒢)
    {S : Set α} (hS : S ∈ 𝒢) :
    S = ⋃₀ {T : Set α | IsUnionIrred 𝒢 T ∧ T ⊆ S} := by
  classical
  let instSup : SemilatticeSup 𝒢 :=
    { Subtype.partialOrder _ with
      sup := fun A B ↦ ⟨A.1 ∪ B.1, hunion A.2 B.2⟩
      le_sup_left := fun _ _ ↦ Set.subset_union_left
      le_sup_right := fun _ _ ↦ Set.subset_union_right
      sup_le := fun _ _ _ h₁ h₂ ↦ Set.union_subset h₁ h₂ }
  let instBot : OrderBot 𝒢 :=
    { bot := ⟨∅, hempty⟩
      bot_le := fun _ ↦ Set.empty_subset _ }
  obtain ⟨s, hs_sup, hs_irr⟩ :=
    @exists_supIrred_decomposition 𝒢 instSup instBot Finite.to_wellFoundedLT ⟨S, hS⟩
  have hcoe_sup : ∀ t : Finset 𝒢,
      ((@Finset.sup 𝒢 𝒢 instSup instBot t id : 𝒢) : Set α) = ⋃ b ∈ t, (b : Set α) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      change (∅ : Set α) = _
      simp
    | @insert a t _ ih =>
      have hstep : (@Finset.sup 𝒢 𝒢 instSup instBot (insert a t) id : 𝒢) =
          @Max.max 𝒢 instSup.toMax a (@Finset.sup 𝒢 𝒢 instSup instBot t id) :=
        @Finset.sup_insert 𝒢 𝒢 instSup instBot t id _ a
      rw [hstep]
      change (a : Set α) ∪ ((@Finset.sup 𝒢 𝒢 instSup instBot t id : 𝒢) : Set α) = _
      rw [ih]
      ext x
      simp
  have hs_eq : S = ⋃ b ∈ s, (b : Set α) := by
    simpa [hs_sup] using hcoe_sup s
  refine Set.Subset.antisymm ?_ (Set.sUnion_subset fun _ hT ↦ hT.2)
  have hsub_irred : (⋃ b ∈ s, (b : Set α)) ⊆ ⋃₀ {T : Set α | IsUnionIrred 𝒢 T ∧ T ⊆ S} := by
    refine Set.iUnion₂_subset fun b hb ↦ Set.subset_sUnion_of_mem ⟨?_, ?_⟩
    · have hb_irr : @SupIrred 𝒢 instSup b := hs_irr hb
      refine ⟨b.2, ?_, fun S₁ S₂ h₁ h₂ hu ↦ ?_⟩
      · rw [Set.nonempty_iff_ne_empty]
        intro hbe
        exact @SupIrred.ne_bot 𝒢 instSup b instBot hb_irr (Subtype.ext hbe)
      · have hsup_eq : @Max.max 𝒢 instSup.toMax ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ = b := Subtype.ext hu.symm
        rcases hb_irr.2 hsup_eq with h | h
        · exact Or.inl (congrArg Subtype.val h.symm)
        · exact Or.inr (congrArg Subtype.val h.symm)
    · have hle : b ≤ @Finset.sup 𝒢 𝒢 instSup instBot s id :=
        @Finset.le_sup 𝒢 𝒢 instSup instBot s id b hb
      rw [hs_sup] at hle
      exact hle
  exact hs_eq ▸ hsub_irred

/-- On a finite carrier `α`, any family `𝒢 : Set (Set α)` containing `∅` and closed under binary
unions equals the union closure of its union-irreducible subfamily. -/
theorem unionClosure_setOf_isUnionIrred [Finite α] {𝒢 : Set (Set α)}
    (hempty : ∅ ∈ 𝒢) (hunion : ∀ ⦃A B⦄, A ∈ 𝒢 → B ∈ 𝒢 → A ∪ B ∈ 𝒢) :
    unionClosure {T : Set α | IsUnionIrred 𝒢 T} = 𝒢 := by
  ext S
  refine ⟨?_, fun hS ↦ ⟨{T : Set α | IsUnionIrred 𝒢 T ∧ T ⊆ S}, fun _ hT ↦ hT.1,
    eq_sUnion_isUnionIrred_of_mem hempty hunion hS⟩⟩
  rintro ⟨ℐ, hℐ, rfl⟩
  have hfin : ℐ.Finite := ℐ.toFinite
  have hsub : ℐ ⊆ 𝒢 := fun _ hT ↦ (hℐ hT).mem
  clear hℐ
  induction ℐ, hfin using Set.Finite.induction_on with
  | empty => simpa using hempty
  | @insert A ℐ' _ _ ih =>
    rw [Set.sUnion_insert]
    exact hunion (hsub (Set.mem_insert A ℐ')) (ih ((Set.subset_insert A ℐ').trans hsub))

/-- Sharpness of `[Finite α]` in `Order.eq_sUnion_isUnionIrred_of_mem`: the family `𝒢` consisting
of `∅` and all cofinite subsets of `ℕ` contains `∅` and is closed under binary unions, yet has no
union-irreducible members, so `Set.univ ≠ ⋃₀ {T | IsUnionIrred 𝒢 T ∧ T ⊆ Set.univ}`. -/
theorem exists_mem_ne_sUnion_isUnionIrred_nat :
    ∃ (𝒢 : Set (Set ℕ)) (S : Set ℕ),
      ∅ ∈ 𝒢 ∧
      (∀ ⦃A B⦄, A ∈ 𝒢 → B ∈ 𝒢 → A ∪ B ∈ 𝒢) ∧
      S ∈ 𝒢 ∧
      S ≠ ⋃₀ {T : Set ℕ | IsUnionIrred 𝒢 T ∧ T ⊆ S} := by
  let 𝒢 : Set (Set ℕ) := {S : Set ℕ | S = ∅ ∨ Sᶜ.Finite}
  refine ⟨𝒢, Set.univ, Or.inl rfl, ?_, Or.inr (by simp), ?_⟩
  · rintro A B (rfl | hA) (rfl | hB)
    · exact Or.inl (Set.empty_union ∅)
    · rw [Set.empty_union]
      exact Or.inr hB
    · rw [Set.union_empty]
      exact Or.inr hA
    · refine Or.inr ?_
      rw [Set.compl_union]
      exact hA.subset Set.inter_subset_left
  · intro heq
    have h0_mem : (0 : ℕ) ∈ ⋃₀ {T : Set ℕ | IsUnionIrred 𝒢 T ∧ T ⊆ Set.univ} :=
      heq ▸ Set.mem_univ 0
    obtain ⟨T, ⟨hT_irr, _⟩, _⟩ := Set.mem_sUnion.mp h0_mem
    have hTc_fin : Tᶜ.Finite :=
      hT_irr.mem.resolve_left (Set.nonempty_iff_ne_empty.mp hT_irr.nonempty)
    have hT_inf : T.Infinite := fun hT_fin ↦
      Set.infinite_univ (by rw [← Set.compl_union_self T]; exact hTc_fin.union hT_fin)
    obtain ⟨a, ha⟩ := hT_irr.nonempty
    obtain ⟨b, hb, hba⟩ := (hT_inf.sdiff (Set.finite_singleton a)).nonempty
    have hab : a ≠ b := Ne.symm (Set.mem_singleton_iff.not.mp hba)
    have hcompl_sdiff : ∀ u : ℕ, (T \ {u})ᶜ = Tᶜ ∪ {u} := fun u ↦ by
      ext x
      by_cases hxT : x ∈ T <;> simp [hxT]
    have hS₁ : T \ {a} ∈ 𝒢 := Or.inr <| by
      rw [hcompl_sdiff a]
      exact hTc_fin.union (Set.finite_singleton a)
    have hS₂ : T \ {b} ∈ 𝒢 := Or.inr <| by
      rw [hcompl_sdiff b]
      exact hTc_fin.union (Set.finite_singleton b)
    have hu : T = (T \ {a}) ∪ (T \ {b}) := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim And.left And.left⟩
      by_cases hxa : x = a
      · exact Or.inr ⟨hx, hxa ▸ hab⟩
      · exact Or.inl ⟨hx, hxa⟩
    rcases hT_irr.eq_or_eq_of_union hS₁ hS₂ hu with h₁ | h₂
    · exact (Set.ext_iff.mp h₁ a).mp ha |>.2 rfl
    · exact (Set.ext_iff.mp h₂ b).mp hb |>.2 rfl

end UnionIrred

end Order
