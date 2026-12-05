module

public import Mathlib.Order.TeichmullerTukey
public import Mathlib.Order.Antichain
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.TFAE
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.RelClasses
import Mathlib.Tactic.TFAE

/-!
# Teichmüller–Tukey Lemma, Finite Character, Kneser Chains, Hartogs Numbers, and AC Equivalences

This module develops set families of finite character, constructive reductions between the major
equivalents of the Axiom of Choice (using explicit excluded middle and zero `Classical.choice` in
all relational reductions), Kneser's ordinal-free maximal chain lemma, a universe-preserving
Hartogs quotient for Tarski–Hartogs cardinal comparability, and direct applications of the
Teichmüller–Tukey principle to maximal antichains, Hamel bases, and ultrafilters on sets and
Boolean algebras.

All declarations live in `Order.PlotkinKruskalTukey` and rely only on standard Lean axioms.
-/

public section

open Set

namespace Order.PlotkinKruskalTukey

/-! ## Section 1: Families of Finite Character -/

/-- The law of excluded middle, passed explicitly to constructive choice reductions. -/
@[expose] def LawOfExcludedMiddle : Prop := ∀ P : Prop, P ∨ ¬ P

/-- Definitional characterization of `LawOfExcludedMiddle`. -/
theorem lawOfExcludedMiddle_def : LawOfExcludedMiddle ↔ ∀ P : Prop, P ∨ ¬ P := Iff.rfl

/-- A family `ℱ` of subsets of `α` has *finite character* if `s ∈ ℱ` iff every finite subset
(represented via `t : Finset α`) belongs to `ℱ`. -/
def IsOfFiniteCharacter {α : Type*} (ℱ : Set (Set α)) : Prop :=
  ∀ s : Set α, s ∈ ℱ ↔ ∀ t : Finset α, {x | x ∈ t.1} ⊆ s → {x | x ∈ t.1} ∈ ℱ

/-- Characterization of finite character via `Finset` coercions. -/
theorem isOfFiniteCharacter_iff_finset {α : Type*} (ℱ : Set (Set α)) :
    IsOfFiniteCharacter ℱ ↔
      ∀ s : Set α, s ∈ ℱ ↔ ∀ t : Finset α, (t : Set α) ⊆ s → (t : Set α) ∈ ℱ := Iff.rfl

/-- Definitional characterization of `IsOfFiniteCharacter` via `Finset` coercions. -/
theorem isOfFiniteCharacter_def {α : Type*} (ℱ : Set (Set α)) : IsOfFiniteCharacter ℱ =
    ∀ s : Set α, s ∈ ℱ ↔ ∀ t : Finset α, (t : Set α) ⊆ s → (t : Set α) ∈ ℱ :=
  propext (isOfFiniteCharacter_iff_finset ℱ)

/-- Agreement with Mathlib's `Order.IsOfFiniteCharacter`. -/
theorem isOfFiniteCharacter_iff_order {α : Type*} (ℱ : Set (Set α)) :
    IsOfFiniteCharacter ℱ ↔ Order.IsOfFiniteCharacter ℱ :=
  (isOfFiniteCharacter_iff_finset ℱ).trans ⟨fun h s ↦
    ⟨fun hs _ hts ht ↦ ht.coe_toFinset ▸ (h s).mp hs ht.toFinset (ht.coe_toFinset.symm ▸ hts),
     fun hfin ↦ (h s).mpr fun t hts ↦ hfin (t : Set α) hts t.finite_toSet⟩,
   fun h s ↦ ⟨fun hs t hts ↦ (h s).mp hs (t : Set α) hts t.finite_toSet, fun hfin ↦
     (h s).mpr fun _ hts ht ↦ ht.coe_toFinset ▸ hfin ht.toFinset (ht.coe_toFinset.symm ▸ hts)⟩⟩

/-- Every family of finite character is downward closed under inclusion. -/
theorem IsOfFiniteCharacter.subset_mem {α : Type*} {ℱ : Set (Set α)}
    (hℱ : IsOfFiniteCharacter ℱ) {s t : Set α} (hs : s ∈ ℱ) (hts : t ⊆ s) : t ∈ ℱ :=
  (hℱ t).mpr fun u hut ↦ (hℱ s).mp hs u fun _ hx ↦ hts (hut hx)

/-- Every nonempty family of finite character contains the empty set. -/
theorem IsOfFiniteCharacter.empty_mem {α : Type*} {ℱ : Set (Set α)}
    (hℱ : IsOfFiniteCharacter ℱ) (hne : ℱ.Nonempty) : ∅ ∈ ℱ :=
  let ⟨_, hs⟩ := hne; hℱ.subset_mem hs fun _ h ↦ False.elim h

private def finsetSingleton {α : Type*} (a : α) : Finset α :=
  ⟨Quot.mk _ [a], List.nodup_singleton a⟩

private theorem mem_finsetSingleton {α : Type*} {a x : α} : x ∈ (finsetSingleton a).1 ↔ x = a :=
  List.mem_singleton

private def finsetPairOfNe {α : Type*} {a b : α} (hab : a ≠ b) : Finset α :=
  ⟨Quot.mk _ [a, b],
    List.nodup_cons.mpr ⟨fun h ↦ hab (List.mem_singleton.mp h), List.nodup_singleton b⟩⟩

private theorem mem_finsetPairOfNe {α : Type*} {a b x : α} (hab : a ≠ b) :
    x ∈ (finsetPairOfNe hab).1 ↔ x = a ∨ x = b :=
  ⟨fun h ↦ (List.mem_cons.mp h).elim Or.inl (Or.inr ∘ List.mem_singleton.mp), fun h ↦
    h.elim (· ▸ List.mem_cons_self) (· ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩

private theorem exists_mem_subset_of_finset_subset_sUnion (hLEM : LawOfExcludedMiddle)
    {α : Type*} {𝒞 : Set (Set α)} (hne : 𝒞.Nonempty) (hch : IsChain (· ⊆ ·) 𝒞)
    {t : Finset α} (htU : {x | x ∈ t.1} ⊆ ⋃₀ 𝒞) : ∃ c ∈ 𝒞, {x | x ∈ t.1} ⊆ c := by
  suffices h : (∀ x ∈ t.1, x ∈ ⋃₀ 𝒞) → ∃ c ∈ 𝒞, ∀ x ∈ t.1, x ∈ c from h fun _ hx ↦ htU hx
  refine Multiset.induction_on t.1
    (fun _ ↦ let ⟨c, hc⟩ := hne; ⟨c, hc, fun _ h ↦ False.elim (Multiset.notMem_zero _ h)⟩)
    fun a _ ih hcov ↦
      let ⟨c₁, hc₁, hm⟩ := ih fun x hx ↦ hcov x (Multiset.mem_cons_of_mem hx)
      let ⟨c₂, hc₂, ha⟩ := hcov a (Multiset.mem_cons_self a _)
      (hLEM (c₁ = c₂)).elim
        (fun h ↦ ⟨c₁, hc₁, fun x hx ↦ (Multiset.mem_cons.mp hx).elim (· ▸ h ▸ ha) (hm x)⟩)
        fun hne12 ↦ (hch hc₁ hc₂ hne12).elim
          (fun h12 ↦ ⟨c₂, hc₂, fun x hx ↦
            (Multiset.mem_cons.mp hx).elim (· ▸ ha) fun h ↦ h12 (hm x h)⟩)
          fun h21 ↦ ⟨c₁, hc₁, fun x hx ↦ (Multiset.mem_cons.mp hx).elim (· ▸ h21 ha) (hm x)⟩

/-- Every family of finite character is closed under unions of nonempty `⊆`-chains
(constructively from `LawOfExcludedMiddle`, zero `Classical.choice`). -/
theorem IsOfFiniteCharacter.sUnion_chain_mem (hLEM : LawOfExcludedMiddle)
    {α : Type*} {ℱ : Set (Set α)} (hℱ : IsOfFiniteCharacter ℱ)
    {𝒞 : Set (Set α)} (h𝒞 : 𝒞 ⊆ ℱ) (hne : 𝒞.Nonempty) (hch : IsChain (· ⊆ ·) 𝒞) : ⋃₀ 𝒞 ∈ ℱ :=
  (hℱ (⋃₀ 𝒞)).mpr fun t htU ↦
    let ⟨c, hc, htc⟩ := exists_mem_subset_of_finset_subset_sUnion hLEM hne hch htU
    (hℱ c).mp (h𝒞 hc) t htc

/-- Finite character is preserved by binary intersection. -/
theorem IsOfFiniteCharacter.inter {α : Type*} {ℱ 𝒢 : Set (Set α)}
    (hℱ : IsOfFiniteCharacter ℱ) (h𝒢 : IsOfFiniteCharacter 𝒢) : IsOfFiniteCharacter (ℱ ∩ 𝒢) :=
  fun s ↦ ⟨fun ⟨h1, h2⟩ t ht ↦ ⟨(hℱ s).mp h1 t ht, (h𝒢 s).mp h2 t ht⟩,
    fun h ↦ ⟨(hℱ s).mpr fun t ht ↦ (h t ht).1, (h𝒢 s).mpr fun t ht ↦ (h t ht).2⟩⟩

/-- Finite character is preserved by arbitrary set intersections. -/
theorem IsOfFiniteCharacter.sInter {α : Type*} {𝒮 : Set (Set (Set α))}
    (h𝒮 : ∀ ℱ ∈ 𝒮, IsOfFiniteCharacter ℱ) : IsOfFiniteCharacter (⋂₀ 𝒮) := fun s ↦
  ⟨fun hs t ht ℱ hℱ ↦ (h𝒮 ℱ hℱ s).mp (hs ℱ hℱ) t ht,
   fun h ℱ hℱ ↦ (h𝒮 ℱ hℱ s).mpr fun t ht ↦ h t ht ℱ hℱ⟩

/-- Finite character is preserved by indexed intersections. -/
theorem IsOfFiniteCharacter.iInter {α ι : Type*} {ℱ : ι → Set (Set α)}
    (hℱ : ∀ i, IsOfFiniteCharacter (ℱ i)) : IsOfFiniteCharacter (⋂ i, ℱ i) := fun s ↦
  ⟨fun hs t ht ↦ mem_iInter.mpr fun i ↦ (hℱ i s).mp (mem_iInter.mp hs i) t ht,
   fun h ↦ mem_iInter.mpr fun i ↦ (hℱ i s).mpr fun t ht ↦ mem_iInter.mp (h t ht) i⟩

/-- The family of `r`-chains has finite character (proved without `Classical.choice`). -/
theorem isOfFiniteCharacter_isChain {α : Type*} (r : α → α → Prop) :
    IsOfFiniteCharacter {s : Set α | IsChain r s} := fun _ ↦
  ⟨fun hs _ hts ↦ hs.mono hts, fun h _ ha _ hb hab ↦
    h (finsetPairOfNe hab) (fun _ hx ↦ ((mem_finsetPairOfNe hab).mp hx).elim (· ▸ ha) (· ▸ hb))
      ((mem_finsetPairOfNe hab).mpr (Or.inl rfl)) ((mem_finsetPairOfNe hab).mpr (Or.inr rfl)) hab⟩

/-- The family of `r`-antichains has finite character (proved without `Classical.choice`). -/
theorem isOfFiniteCharacter_isAntichain {α : Type*} (r : α → α → Prop) :
    IsOfFiniteCharacter {s : Set α | IsAntichain r s} := fun _ ↦
  ⟨fun hs _ hts ↦ hs.subset hts, fun h _ ha _ hb hab ↦
    h (finsetPairOfNe hab) (fun _ hx ↦ ((mem_finsetPairOfNe hab).mp hx).elim (· ▸ ha) (· ▸ hb))
      ((mem_finsetPairOfNe hab).mpr (Or.inl rfl)) ((mem_finsetPairOfNe hab).mpr (Or.inr rfl)) hab⟩

/-- The family of linearly independent subsets of a vector space has finite character. -/
theorem isOfFiniteCharacter_linearIndepOn (K V : Type*)
    [DivisionRing K] [AddCommGroup V] [Module K V] :
    IsOfFiniteCharacter {s : Set V | LinearIndepOn K id s} :=
  fun _ ↦ linearIndepOn_iff_linearIndepOn_finset

/-- A family of subsets of `α` has the *finite intersection property* (FIP). -/
def HasFiniteInter {α : Type*} (ℱ : Set (Set α)) : Prop :=
  ∀ t : Finset (Set α), {s | s ∈ t.1} ⊆ ℱ → (⋂₀ {s | s ∈ t.1}).Nonempty

/-- Definitional characterization of `HasFiniteInter`. -/
theorem hasFiniteInter_def {α : Type*} (ℱ : Set (Set α)) : HasFiniteInter ℱ ↔
    ∀ t : Finset (Set α), (t : Set (Set α)) ⊆ ℱ → (⋂₀ (t : Set (Set α))).Nonempty := Iff.rfl

/-- The collection of FIP families has finite character (zero `Classical.choice`). -/
theorem isOfFiniteCharacter_hasFiniteInter (α : Type*) :
    IsOfFiniteCharacter {ℱ : Set (Set α) | HasFiniteInter ℱ} := fun _ ↦
  ⟨fun hℱ _ h𝒢ℱ t ht ↦ hℱ t fun _ hx ↦ h𝒢ℱ (ht hx), fun h t ht ↦ h t ht t fun _ hx ↦ hx⟩

/-- A subset of a Boolean algebra has the *Boolean finite intersection property*. -/
def HasBooleanFiniteInter {B : Type*} [BooleanAlgebra B] (S : Set B) : Prop :=
  ∀ t : Finset B, {x | x ∈ t.1} ⊆ S → t.inf id ≠ ⊥

/-- Definitional characterization of `HasBooleanFiniteInter`. -/
theorem hasBooleanFiniteInter_def {B : Type*} [BooleanAlgebra B] (S : Set B) :
    HasBooleanFiniteInter S ↔ ∀ t : Finset B, (t : Set B) ⊆ S → t.inf id ≠ ⊥ := Iff.rfl

/-- The collection of Boolean FIP subsets has finite character (zero `Classical.choice`). -/
theorem isOfFiniteCharacter_hasBooleanFiniteInter (B : Type*) [BooleanAlgebra B] :
    IsOfFiniteCharacter {S : Set B | HasBooleanFiniteInter S} := fun _ ↦
  ⟨fun hS _ hTS t ht ↦ hS t fun _ hx ↦ hTS (ht hx), fun h t ht ↦ h t ht t fun _ hx ↦ hx⟩

/-- Positive witness: chains in `ℕ` form a nonempty family of finite character. -/
theorem isOfFiniteCharacter_chain_nat_nonempty :
    IsOfFiniteCharacter {s : Set ℕ | IsChain (· ≤ ·) s} ∧
      ({s : Set ℕ | IsChain (· ≤ ·) s}).Nonempty :=
  ⟨isOfFiniteCharacter_isChain (· ≤ ·), ⟨∅, IsChain.empty⟩⟩

/-- Negative witness: finite subsets of `ℕ` do NOT form a family of finite character. -/
theorem not_isOfFiniteCharacter_finite_nat : ¬ IsOfFiniteCharacter {s : Set ℕ | s.Finite} :=
  fun h ↦ Set.infinite_univ ((h Set.univ).mpr fun t _ ↦ t.finite_toSet)

/-- Positive witness: the principal family at `0 : ℕ` has FIP. -/
theorem hasFiniteInter_principal_zero_nat : HasFiniteInter {s : Set ℕ | (0 : ℕ) ∈ s} :=
  fun _ ht ↦ ⟨0, fun _ hs ↦ ht hs⟩

/-! ## Section 2: Choice Principles and Constructive Reductions (Zero `Classical.choice`) -/

/-- Relational (graph-based) Axiom of Choice in universe `w`. -/
@[expose] def ChoiceGraphPrinciple.{w} : Prop :=
  ∀ {ι α : Type w} (S : ι → Set α), (∀ i, (S i).Nonempty) →
    ∃ G : Set (ι × α), ∀ i, ∃! a, (i, a) ∈ G ∧ a ∈ S i

/-- Definitional characterization of `ChoiceGraphPrinciple`. -/
theorem choiceGraphPrinciple_def.{w} : ChoiceGraphPrinciple.{w} ↔
    ∀ {ι α : Type w} (S : ι → Set α), (∀ i, (S i).Nonempty) →
      ∃ G : Set (ι × α), ∀ i, ∃! a, (i, a) ∈ G ∧ a ∈ S i := Iff.rfl

/-- Functional Axiom of Choice in universe `w`. -/
@[expose] def ChoiceFunPrinciple.{w} : Prop :=
  ∀ {ι α : Type w} (S : ι → Set α), (∀ i, (S i).Nonempty) → ∃ f : ι → α, ∀ i, f i ∈ S i

/-- Definitional characterization of `ChoiceFunPrinciple`. -/
theorem choiceFunPrinciple_def.{w} : ChoiceFunPrinciple.{w} ↔
    ∀ {ι α : Type w} (S : ι → Set α), (∀ i, (S i).Nonempty) →
      ∃ f : ι → α, ∀ i, f i ∈ S i := Iff.rfl

/-- Zermelo's Well-Ordering Principle in universe `w`. -/
@[expose] def WellOrderingPrinciple.{w} : Prop :=
  ∀ α : Type w, ∃ r : α → α → Prop, IsWellOrder α r

/-- Definitional characterization of `WellOrderingPrinciple`. -/
theorem wellOrderingPrinciple_def.{w} :
    WellOrderingPrinciple.{w} ↔ ∀ α : Type w, ∃ r : α → α → Prop, IsWellOrder α r := Iff.rfl

/-- Zorn's Lemma for partial orders in universe `w`. -/
@[expose] def ZornPrinciple.{w} : Prop :=
  ∀ {P : Type w} [PartialOrder P],
    (∀ c : Set P, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : P, IsMax m

/-- Definitional characterization of `ZornPrinciple`. -/
theorem zornPrinciple_def.{w} : ZornPrinciple.{w} ↔
    ∀ {P : Type w} [PartialOrder P],
      (∀ c : Set P, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : P, IsMax m := Iff.rfl

/-- Subset formulation of Zorn's Lemma in universe `w`. -/
@[expose] def ZornSubsetPrinciple.{w} : Prop :=
  ∀ {α : Type w} (ℱ : Set (Set α)),
    (∀ 𝒞 ⊆ ℱ, IsChain (· ⊆ ·) 𝒞 → ∃ ub ∈ ℱ, ∀ s ∈ 𝒞, s ⊆ ub) → ∃ m, Maximal (· ∈ ℱ) m

/-- Definitional characterization of `ZornSubsetPrinciple`. -/
theorem zornSubsetPrinciple_def.{w} : ZornSubsetPrinciple.{w} ↔ ∀ {α : Type w} (ℱ : Set (Set α)),
    (∀ 𝒞 ⊆ ℱ, IsChain (· ⊆ ·) 𝒞 → ∃ ub ∈ ℱ, ∀ s ∈ 𝒞, s ⊆ ub) →
      ∃ m, Maximal (· ∈ ℱ) m := Iff.rfl

/-- Teichmüller–Tukey Lemma in universe `w`. -/
@[expose] def TeichmullerTukeyPrinciple.{w} : Prop :=
  ∀ {α : Type w} {ℱ : Set (Set α)}, IsOfFiniteCharacter ℱ →
    ∀ x ∈ ℱ, ∃ m, x ⊆ m ∧ Maximal (· ∈ ℱ) m

/-- Definitional characterization of `TeichmullerTukeyPrinciple`. -/
theorem teichmullerTukeyPrinciple_def.{w} : TeichmullerTukeyPrinciple.{w} ↔
    ∀ {α : Type w} {ℱ : Set (Set α)}, IsOfFiniteCharacter ℱ →
      ∀ x ∈ ℱ, ∃ m, x ⊆ m ∧ Maximal (· ∈ ℱ) m := Iff.rfl

/-- Hausdorff Maximal Chain Principle in universe `w`. -/
@[expose] def HausdorffMaxChainPrinciple.{w} : Prop :=
  ∀ {α : Type w} (r : α → α → Prop) (c : Set α), IsChain r c → ∃ M, IsMaxChain r M ∧ c ⊆ M

/-- Definitional characterization of `HausdorffMaxChainPrinciple`. -/
theorem hausdorffMaxChainPrinciple_def.{w} : HausdorffMaxChainPrinciple.{w} ↔
    ∀ {α : Type w} (r : α → α → Prop) (c : Set α), IsChain r c →
      ∃ M, IsMaxChain r M ∧ c ⊆ M := Iff.rfl

/-- Kuratowski's Chain-Union Maximal Principle in universe `w`. -/
@[expose] def KuratowskiChainUnionPrinciple.{w} : Prop :=
  ∀ {α : Type w} (ℱ : Set (Set α)),
    (∀ 𝒞 ⊆ ℱ, 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 → ⋃₀ 𝒞 ∈ ℱ) →
    ∀ x ∈ ℱ, ∃ m, x ⊆ m ∧ Maximal (· ∈ ℱ) m

/-- Definitional characterization of `KuratowskiChainUnionPrinciple`. -/
theorem kuratowskiChainUnionPrinciple_def.{w} : KuratowskiChainUnionPrinciple.{w} ↔
    ∀ {α : Type w} (ℱ : Set (Set α)),
      (∀ 𝒞 ⊆ ℱ, 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 → ⋃₀ 𝒞 ∈ ℱ) →
      ∀ x ∈ ℱ, ∃ m, x ⊆ m ∧ Maximal (· ∈ ℱ) m := Iff.rfl

/-- Kneser's Well-Ordered-Chain Zorn Principle in universe `w`. -/
@[expose] def KneserChainZornPrinciple.{w} : Prop :=
  ∀ {P : Type w} [PartialOrder P],
    (∀ c : Set P, IsChain (· ≤ ·) c → WellFounded (fun a b : c ↦ a.1 < b.1) → BddAbove c) →
    ∃ m : P, IsMax m

/-- Definitional characterization of `KneserChainZornPrinciple`. -/
theorem kneserChainZornPrinciple_def.{w} : KneserChainZornPrinciple.{w} ↔
    ∀ {P : Type w} [PartialOrder P],
      (∀ c : Set P, IsChain (· ≤ ·) c → WellFounded (fun a b : c ↦ a.1 < b.1) → BddAbove c) →
      ∃ m : P, IsMax m := Iff.rfl

/-- A set `G : Set (α × β)` is the graph of an injective function from `α` to `β`. -/
@[expose] def IsInjFunGraph {α β : Type*} (G : Set (α × β)) : Prop :=
  (∀ a, ∃! b, (a, b) ∈ G) ∧ ∀ a₁ a₂ b, (a₁, b) ∈ G → (a₂, b) ∈ G → a₁ = a₂

/-- Definitional characterization of `IsInjFunGraph`. -/
theorem isInjFunGraph_iff {α β : Type*} (G : Set (α × β)) : IsInjFunGraph G ↔
    (∀ a, ∃! b, (a, b) ∈ G) ∧ ∀ a₁ a₂ b, (a₁, b) ∈ G → (a₂, b) ∈ G → a₁ = a₂ := Iff.rfl

/-- Relational Tarski–Hartogs Cardinal Comparability Principle in universe `w`. -/
@[expose] def CardinalComparabilityRelPrinciple.{w} : Prop :=
  ∀ α β : Type w,
    (∃ G : Set (α × β), IsInjFunGraph G) ∨ (∃ G : Set (β × α), IsInjFunGraph G)

/-- Definitional characterization of `CardinalComparabilityRelPrinciple`. -/
theorem cardinalComparabilityRelPrinciple_def.{w} : CardinalComparabilityRelPrinciple.{w} ↔
    ∀ α β : Type w,
      (∃ G : Set (α × β), IsInjFunGraph G) ∨ (∃ G : Set (β × α), IsInjFunGraph G) := Iff.rfl

/-- Functional Tarski–Hartogs Cardinal Comparability Principle in universe `w`. -/
@[expose] def CardinalComparabilityPrinciple.{w} : Prop :=
  ∀ α β : Type w, Nonempty (α ↪ β) ∨ Nonempty (β ↪ α)

/-- Definitional characterization of `CardinalComparabilityPrinciple`. -/
theorem cardinalComparabilityPrinciple_def.{w} : CardinalComparabilityPrinciple.{w} ↔
    ∀ α β : Type w, Nonempty (α ↪ β) ∨ Nonempty (β ↪ α) := Iff.rfl

/-! ### Constructive Helpers for Excluded Middle, Subtype Orders, and Well-Founded Relations -/

@[instance_reducible]
private def setSubPartialOrder.{w} {α : Type w} (p : Set α → Prop) : PartialOrder (Subtype p) where
  le a b := ∀ x, x ∈ a.1 → x ∈ b.1
  lt a b := (∀ x, x ∈ a.1 → x ∈ b.1) ∧ ¬ (∀ x, x ∈ b.1 → x ∈ a.1)
  le_refl _ _ hx := hx
  le_trans _ _ _ h1 h2 _ hx := h2 _ (h1 _ hx)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := Subtype.ext (Set.ext fun x ↦ ⟨h1 x, h2 x⟩)

private theorem not_not_elim (hLEM : LawOfExcludedMiddle) {P : Prop} (h : ¬ ¬ P) : P :=
  (hLEM P).elim id fun hn ↦ False.elim (h hn)

private theorem exists_minimal_of_wf (hLEM : LawOfExcludedMiddle) {α : Type*}
    {r : α → α → Prop} (hwf : WellFounded r) {S : Set α} (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ r b a :=
  not_not_elim hLEM fun hno ↦
    let ⟨a, ha⟩ := hne
    hwf.induction (C := fun x ↦ x ∉ S) a (fun z ih hz ↦ hno ⟨z, hz, fun b hb hbz ↦ ih b hbz hb⟩) ha

private theorem wf_irrefl {α : Type*} {r : α → α → Prop} (hwf : WellFounded r) (a : α) :
    ¬ r a a :=
  hwf.induction (C := fun x ↦ ∀ y, x = y → ¬ r y x) a
    (fun _ ih y hzy hyz ↦ ih y (hzy ▸ hyz) y rfl (hzy ▸ hyz)) a rfl

private theorem wf_asymm {α : Type*} {r : α → α → Prop} (hwf : WellFounded r)
    {a b : α} (hab : r a b) (hba : r b a) : False :=
  ((hwf.induction (C := fun x ↦ (x = a → False) ∧ (x = b → False)) a fun _ ih ↦
    ⟨fun hza ↦ (ih b (hza ▸ hba)).2 rfl, fun hzb ↦ (ih a (hzb ▸ hab)).1 rfl⟩).1) rfl

private theorem wf_not_cycle3 {α : Type*} {r : α → α → Prop} (hwf : WellFounded r)
    {a b c : α} (hab : r a b) (hbc : r b c) (hca : r c a) : False :=
  ((hwf.induction (C := fun x ↦ (x = a → False) ∧ (x = b → False) ∧ (x = c → False)) a fun _ ih ↦
    ⟨fun hza ↦ (ih c (hza ▸ hca)).2.2 rfl,
     fun hzb ↦ (ih a (hzb ▸ hab)).1 rfl, fun hzc ↦ (ih b (hzc ▸ hbc)).2.1 rfl⟩).1) rfl

private theorem isWellOrder_trans (hLEM : LawOfExcludedMiddle) {α : Type*} {r : α → α → Prop}
    (hwo : IsWellOrder α r) {a b c : α} (hab : r a b) (hbc : r b c) : r a c :=
  not_not_elim hLEM fun hnac ↦
    wf_asymm hwo.wf hab (hwo.trichotomous a c hnac (wf_not_cycle3 hwo.wf hab hbc) ▸ hbc)

private theorem isWellOrder_trichotomous (hLEM : LawOfExcludedMiddle) {α : Type*}
    {r : α → α → Prop} (hwo : IsWellOrder α r) (a b : α) : r a b ∨ a = b ∨ r b a :=
  (hLEM (r a b)).elim Or.inl fun hnab ↦
    (hLEM (r b a)).elim (Or.inr ∘ Or.inr) fun hnba ↦
      Or.inr (Or.inl (hwo.trichotomous a b hnab hnba))

/-! ### Direct Constructive Implications (Diaconescu, Kneser, Zorn, Hausdorff, Kuratowski, TT) -/

/-- Functional choice immediately yields relational choice (zero `Classical.choice`). -/
theorem choiceFun_implies_choiceGraph.{w} :
    ChoiceFunPrinciple.{w} → ChoiceGraphPrinciple.{w} := fun hCF _ _ S hS ↦
  let ⟨f, hf⟩ := hCF S hS
  ⟨{p | p.2 = f p.1}, fun i ↦ ⟨f i, ⟨rfl, hf i⟩, fun _ ⟨ha, _⟩ ↦ ha⟩⟩

/-- Diaconescu's theorem: relational choice implies the law of excluded middle
(proved using only `propext` and `Quot.sound`, zero `Classical.choice`). -/
theorem choiceGraph_implies_lem.{w} : ChoiceGraphPrinciple.{w} → LawOfExcludedMiddle := by
  intro hCG P
  let U : Set (ULift.{w} Bool) := {b | b = ULift.up false ∨ P}
  let V : Set (ULift.{w} Bool) := {b | b = ULift.up true ∨ P}
  let ι : Type w := {A : Set (ULift.{w} Bool) // A = U ∨ A = V}
  have hS : ∀ i : ι, i.1.Nonempty := by rintro ⟨_, rfl | rfl⟩ <;> exact ⟨_, Or.inl rfl⟩
  obtain ⟨G, hG⟩ := hCG (fun i : ι ↦ i.1) hS
  let iU : ι := ⟨U, Or.inl rfl⟩; let iV : ι := ⟨V, Or.inr rfl⟩
  obtain ⟨_, ⟨_, hbUU⟩, huniqU⟩ := hG iU; obtain ⟨_, ⟨hbVG, hbVV⟩, _⟩ := hG iV
  rcases hbUU with rfl | hP
  · rcases hbVV with rfl | hP
    · exact Or.inr fun hP ↦ Bool.noConfusion (congrArg ULift.down <| huniqU (ULift.up true)
        ⟨(Subtype.ext (Set.ext fun _ ↦ ⟨fun _ ↦ Or.inr hP, fun _ ↦ Or.inr hP⟩) : iU = iV) ▸ hbVG,
          Or.inr hP⟩)
    · exact Or.inl hP
  · exact Or.inl hP

private abbrev WOChain.{w} (P : Type w) [PartialOrder P] :=
  {c : Set P // IsChain (· ≤ ·) c ∧ WellFounded (fun a b : c ↦ a.1 < b.1)}

private def IsInitSeg {P : Type*} [PartialOrder P] (A B : Set P) : Prop :=
  A ⊆ B ∧ ∀ x ∈ A, ∀ y ∈ B, y < x → y ∈ A

private def IsGChain.{w} {P : Type w} [PartialOrder P]
    (G : Set (WOChain P × P)) (A : Set P) : Prop :=
  IsChain (· ≤ ·) A ∧ WellFounded (fun a b : A ↦ a.1 < b.1) ∧
    ∀ x ∈ A, ∀ w : WOChain P, w.1 = {y ∈ A | y < x} → (w, x) ∈ G

private theorem isGChain_comparable.{w} (hLEM : LawOfExcludedMiddle) {P : Type w} [PartialOrder P]
    {G : Set (WOChain P × P)} (hG : ∀ w : WOChain P, ∃! y : P, (w, y) ∈ G ∧ ∀ x ∈ w.1, x < y)
    {A B : Set P} (hA : IsGChain G A) (hB : IsGChain G B) : IsInitSeg A B ∨ IsInitSeg B A := by
  let C : Set P := {x ∈ A | x ∈ B ∧ {y ∈ A | y < x} = {y ∈ B | y < x}}
  have hCA : IsInitSeg C A := ⟨fun _ hx ↦ hx.1, fun x hx y hy hyx ↦
    ⟨hy, ((Set.ext_iff.mp hx.2.2 y).mp ⟨hy, hyx⟩).1, Set.ext fun z ↦
      ⟨fun ⟨hzA, hzy⟩ ↦ ⟨((Set.ext_iff.mp hx.2.2 z).mp ⟨hzA, lt_trans hzy hyx⟩).1, hzy⟩,
       fun ⟨hzB, hzy⟩ ↦ ⟨((Set.ext_iff.mp hx.2.2 z).mpr ⟨hzB, lt_trans hzy hyx⟩).1, hzy⟩⟩⟩⟩
  have hCB : IsInitSeg C B := ⟨fun _ hx ↦ hx.2.1, fun x hx y hy hyx ↦
    hCA.2 x hx y ((Set.ext_iff.mp hx.2.2 y).mpr ⟨hy, hyx⟩).1 hyx⟩
  have hseg : ∀ {X : Set P}, IsChain (· ≤ ·) X → IsInitSeg C X → ∀ {a : P}, a ∈ X → a ∉ C →
      (∀ y : X, y.1 ∉ C → ¬ y.1 < a) → {y ∈ X | y < a} = C := fun hXch hCX a haX haC hmin ↦
    Set.ext fun y ↦ ⟨fun ⟨hyX, hya⟩ ↦ not_not_elim hLEM fun hyC ↦ hmin ⟨y, hyX⟩ hyC hya,
      fun hyC ↦ ⟨hCX.1 hyC, have hne : y ≠ a := fun h ↦ haC (h ▸ hyC)
        (hXch (hCX.1 hyC) haX hne).elim (fun h ↦ lt_of_le_of_ne h hne) fun h ↦
          False.elim (haC (hCX.2 y hyC a haX (lt_of_le_of_ne h hne.symm)))⟩⟩
  rcases hLEM ((A \ C).Nonempty) with ⟨a₀, ha₀A, ha₀C⟩ | hAC
  · rcases hLEM ((B \ C).Nonempty) with ⟨b₀, hb₀B, hb₀C⟩ | hBC
    · obtain ⟨⟨a, haA⟩, haC, hminA⟩ := exists_minimal_of_wf hLEM hA.2.1
        (S := {u : A | u.1 ∉ C}) ⟨⟨a₀, ha₀A⟩, ha₀C⟩
      obtain ⟨⟨b, hbB⟩, hbC, hminB⟩ := exists_minimal_of_wf hLEM hB.2.1
        (S := {v : B | v.1 ∉ C}) ⟨⟨b₀, hb₀B⟩, hb₀C⟩
      have hsegA := hseg hA.1 hCA haA haC hminA; have hsegB := hseg hB.1 hCB hbB hbC hminB
      let wC : WOChain P :=
        ⟨C, hA.1.mono hCA.1, InvImage.wf (fun x : C ↦ (⟨x.1, hCA.1 x.2⟩ : A)) hA.2.1⟩
      obtain ⟨_, _, huniq⟩ := hG wC
      have hab : a = b :=
        (huniq a ⟨hA.2.2 a haA wC hsegA.symm, fun y hy ↦ ((Set.ext_iff.mp hsegA y).mpr hy).2⟩).trans
        (huniq b ⟨hB.2.2 b hbB wC hsegB.symm, fun y hy ↦ ((Set.ext_iff.mp hsegB y).mpr hy).2⟩).symm
      exact False.elim (haC ⟨haA, hab ▸ hbB, hsegA.trans (hab ▸ hsegB).symm⟩)
    · exact Or.inr ((Set.ext fun x ↦ ⟨fun hx ↦ not_not_elim hLEM fun hxC ↦
        hBC ⟨x, hx, hxC⟩, fun hx ↦ hCB.1 hx⟩) ▸ hCA)
  · exact Or.inl ((Set.ext fun x ↦ ⟨fun hx ↦ not_not_elim hLEM fun hxC ↦
      hAC ⟨x, hx, hxC⟩, fun hx ↦ hCA.1 hx⟩) ▸ hCB)

private theorem isGChain_sUnion.{w} (hLEM : LawOfExcludedMiddle) {P : Type w} [PartialOrder P]
    {G : Set (WOChain P × P)} (hG : ∀ w : WOChain P, ∃! y : P, (w, y) ∈ G ∧ ∀ x ∈ w.1, x < y) :
    IsGChain G (⋃₀ {A : Set P | IsGChain G A}) := by
  let U : Set P := ⋃₀ {A : Set P | IsGChain G A}
  have hinit : ∀ A, IsGChain G A → IsInitSeg A U := fun A hA ↦
    ⟨fun _ hx ↦ ⟨A, hA, hx⟩, fun x hx y ⟨B, hB, hyB⟩ hyx ↦
      (isGChain_comparable hLEM hG hA hB).elim (fun h ↦ h.2 x hx y hyB hyx) fun h ↦ h.1 hyB⟩
  have hchU : IsChain (· ≤ ·) U := fun _ ⟨A, hA, hxA⟩ _ ⟨B, hB, hyB⟩ hxy ↦
    (isGChain_comparable hLEM hG hA hB).elim
      (fun h ↦ hB.1 (h.1 hxA) hyB hxy) (fun h ↦ hA.1 hxA (h.1 hyB) hxy)
  have hwfU : WellFounded (fun a b : U ↦ a.1 < b.1) := ⟨fun ⟨_, A, hA, hxA⟩ ↦
    hA.2.1.induction (C := fun a : A ↦ Acc (fun u v : U ↦ u.1 < v.1) ⟨a.1, (hinit A hA).1 a.2⟩)
      ⟨_, hxA⟩ fun z ih ↦ Acc.intro _ fun ⟨y, hyU⟩ hyz ↦
        ih ⟨y, (hinit A hA).2 z.1 z.2 y hyU hyz⟩ hyz⟩
  exact ⟨hchU, hwfU, fun x ⟨A, hA, hxA⟩ w hw ↦ hA.2.2 x hxA w (hw.trans (Set.ext fun y ↦
    ⟨fun ⟨hyU, hyx⟩ ↦ ⟨(hinit A hA).2 x hxA y hyU hyx, hyx⟩,
     fun ⟨hyA, hyx⟩ ↦ ⟨(hinit A hA).1 hyA, hyx⟩⟩))⟩

private theorem isGChain_insert_strictUB.{w} {P : Type w} [PartialOrder P]
    {G : Set (WOChain P × P)} {U : Set P} (hU : IsGChain G U)
    {wU : WOChain P} (hwU : wU.1 = U) {z : P} (hGz : (wU, z) ∈ G) (hz : ∀ y ∈ U, y < z) :
    IsGChain G (insert z U) := by
  let U' : Set P := insert z U
  have hch : IsChain (· ≤ ·) U' := by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact False.elim (hab rfl)
    · exact Or.inr (le_of_lt (hz b hb))
    · exact Or.inl (le_of_lt (hz a ha))
    · exact hU.1 ha hb hab
  have hlift : ∀ a : U, Acc (fun u v : U' ↦ u.1 < v.1) ⟨a.1, Or.inr a.2⟩ := fun a ↦
    hU.2.1.induction (C := fun x : U ↦ Acc (fun u v : U' ↦ u.1 < v.1) ⟨x.1, Or.inr x.2⟩)
      a fun x ih ↦ Acc.intro _ fun ⟨_, hy⟩ hyx ↦ hy.elim
        (fun h ↦ False.elim (lt_asymm (hz x.1 x.2) (h ▸ hyx))) fun hyU ↦ ih ⟨_, hyU⟩ hyx
  have hwf : WellFounded (fun a b : U' ↦ a.1 < b.1) := ⟨fun ⟨x, hx⟩ ↦ by
    rcases hx with rfl | hxU
    · exact Acc.intro _ fun ⟨y, hy⟩ hyz ↦ hy.elim
        (fun h ↦ False.elim ((hyz : y < x).ne h)) fun hyU ↦ hlift ⟨y, hyU⟩
    · exact hlift ⟨x, hxU⟩⟩
  refine ⟨hch, hwf, fun x hx w hw ↦ ?_⟩
  rcases hx with rfl | hxU
  · have hseg : {y ∈ U' | y < x} = U := Set.ext fun y ↦ ⟨fun ⟨hy, hyz⟩ ↦ hy.elim
      (fun h ↦ by rw [h] at hyz; exact False.elim (lt_irrefl _ hyz)) id,
      fun hyU ↦ ⟨Or.inr hyU, hz y hyU⟩⟩
    exact (Subtype.ext (hw.trans (hseg.trans hwU.symm)) : w = wU) ▸ hGz
  · exact hU.2.2 x hxU w (hw.trans (Set.ext fun y ↦ ⟨fun ⟨hy, hyx⟩ ↦ ⟨hy.elim
      (fun h ↦ by rw [h] at hyx; exact False.elim (lt_asymm (hz x hxU) hyx)) id, hyx⟩,
      fun ⟨hyU, hyx⟩ ↦ ⟨Or.inr hyU, hyx⟩⟩))

/-- Kneser's (1950) ordinal-free proof of the well-ordered-chain Zorn principle directly from
relational choice (zero `Classical.choice`, zero ordinal recursion). -/
theorem choiceGraph_implies_kneserZorn.{w} :
    ChoiceGraphPrinciple.{w} → KneserChainZornPrinciple.{w} := by
  intro hCG P _ hBdd
  have hLEM : LawOfExcludedMiddle := choiceGraph_implies_lem hCG
  refine not_not_elim hLEM fun hnoMax ↦ ?_
  have hstrict : ∀ x : P, ∃ y : P, x < y := fun x ↦ not_not_elim hLEM fun hno ↦ hnoMax ⟨x,
    fun y hxy ↦ (hLEM (x = y)).elim (fun h ↦ h ▸ le_rfl)
      fun hne ↦ False.elim (hno ⟨y, lt_of_le_of_ne hxy hne⟩)⟩
  obtain ⟨G, hG⟩ := hCG (fun w : WOChain P ↦ {y : P | ∀ x ∈ w.1, x < y}) fun w ↦
    let ⟨u, hu⟩ := hBdd w.1 w.2.1 w.2.2; let ⟨y, huy⟩ := hstrict u
    ⟨y, fun _ hx ↦ lt_of_le_of_lt (hu hx) huy⟩
  let U : Set P := ⋃₀ {A : Set P | IsGChain G A}; have hU := isGChain_sUnion hLEM hG
  obtain ⟨z, ⟨hGz, hz⟩, _⟩ := hG ⟨U, hU.1, hU.2.1⟩
  exact lt_irrefl z (hz z ⟨insert z U, isGChain_insert_strictUB hU rfl hGz hz, Or.inl rfl⟩)

/-- Kneser's well-ordered-chain Zorn principle implies Zorn's Lemma (zero `Classical.choice`). -/
theorem kneserZorn_implies_zorn.{w} : KneserChainZornPrinciple.{w} → ZornPrinciple.{w} :=
  fun hKZ _ _ hBdd ↦ hKZ fun c hc _ ↦ hBdd c hc

/-- Zorn's Lemma implies the subset formulation of Zorn's Lemma (zero `Classical.choice`). -/
theorem zorn_implies_zornSubset.{w} : ZornPrinciple.{w} → ZornSubsetPrinciple.{w} := by
  intro hZ α ℱ hBdd
  let po : PartialOrder ℱ := setSubPartialOrder (· ∈ ℱ)
  have hchain : ∀ c : Set ℱ, @IsChain ℱ po.le c → @BddAbove ℱ po.toLE c := fun c hc ↦
    let ⟨ub, hubF, hub⟩ := hBdd (Subtype.val '' c) (by rintro _ ⟨a, _, rfl⟩; exact a.2)
      (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact hc ha hb fun h ↦ hab (congrArg Subtype.val h))
    ⟨⟨ub, hubF⟩, fun a ha ↦ hub a.1 ⟨a, ha, rfl⟩⟩
  obtain ⟨⟨m, hmF⟩, hmMax⟩ := @hZ ℱ po hchain
  exact ⟨m, hmF, fun s hs hms ↦ @hmMax ⟨s, hs⟩ hms⟩

/-- Subset Zorn implies Kuratowski's Chain-Union Principle (zero `Classical.choice`). -/
theorem zornSubset_implies_kuratowski.{w} (hLEM : LawOfExcludedMiddle) :
    ZornSubsetPrinciple.{w} → KuratowskiChainUnionPrinciple.{w} := by
  intro hZS α ℱ hU x hx
  obtain ⟨m, ⟨hmF, hxm⟩, hmMax⟩ := hZS {s ∈ ℱ | x ⊆ s} fun 𝒞 h𝒞 hch ↦
    (hLEM 𝒞.Nonempty).elim
      (fun ⟨s₀, hs₀⟩ ↦ ⟨⋃₀ 𝒞, ⟨hU 𝒞 (fun _ h ↦ (h𝒞 h).1) ⟨s₀, hs₀⟩ hch,
        fun _ ha ↦ ⟨s₀, hs₀, (h𝒞 hs₀).2 ha⟩⟩, fun s hs _ ha ↦ ⟨s, hs, ha⟩⟩)
      fun hempty ↦ ⟨x, ⟨hx, fun _ h ↦ h⟩, fun s hs ↦ False.elim (hempty ⟨s, hs⟩)⟩
  exact ⟨m, hxm, hmF, fun y hy hmy ↦ hmMax ⟨hy, fun _ ha ↦ hmy (hxm ha)⟩ hmy⟩

/-- Zorn's Lemma implies Hausdorff's Maximal Chain Principle (zero `Classical.choice`). -/
theorem zorn_implies_hausdorff.{w} (hLEM : LawOfExcludedMiddle) :
    ZornPrinciple.{w} → HausdorffMaxChainPrinciple.{w} := by
  intro hZ α r c hc
  let P : Type w := {s : Set α // IsChain r s ∧ c ⊆ s}
  let po : PartialOrder P := setSubPartialOrder (fun s ↦ IsChain r s ∧ c ⊆ s)
  have hBdd : ∀ 𝒞 : Set P, @IsChain P po.le 𝒞 → @BddAbove P po.toLE 𝒞 := fun 𝒞 h𝒞 ↦
    have hUch : IsChain r (c ∪ ⋃₀ (Subtype.val '' 𝒞)) := by
      rintro a (hac | ⟨_, ⟨p₁, hp₁, rfl⟩, ha₁⟩) b (hbc | ⟨_, ⟨p₂, hp₂, rfl⟩, hb₂⟩) hab
      · exact hc hac hbc hab
      · exact p₂.2.1 (p₂.2.2 hac) hb₂ hab
      · exact p₁.2.1 ha₁ (p₁.2.2 hbc) hab
      · exact (hLEM (p₁ = p₂)).elim (fun h ↦ p₂.2.1 (h ▸ ha₁) hb₂ hab) fun hne ↦
          (h𝒞 hp₁ hp₂ hne).elim (fun h12 ↦ p₂.2.1 (h12 a ha₁) hb₂ hab)
            fun h21 ↦ p₁.2.1 ha₁ (h21 b hb₂) hab
    ⟨⟨c ∪ ⋃₀ (Subtype.val '' 𝒞), hUch, fun _ hx ↦ Or.inl hx⟩,
      fun p hp _ hx ↦ Or.inr ⟨p.1, ⟨p, hp, rfl⟩, hx⟩⟩
  obtain ⟨⟨M, hMch, hcM⟩, hMmax⟩ := @hZ P po hBdd
  exact ⟨M, ⟨hMch, fun t ht hMt ↦ Set.ext fun x ↦
    ⟨fun hx ↦ hMt hx, fun hx ↦ hMmax (b := ⟨t, ht, fun _ hy ↦ hMt (hcM hy)⟩) hMt x hx⟩⟩, hcM⟩

/-- Hausdorff's Maximal Chain Principle implies Kuratowski's Chain-Union Principle
(zero `Classical.choice`, zero excluded middle). -/
theorem hausdorff_implies_kuratowski.{w} :
    HausdorffMaxChainPrinciple.{w} → KuratowskiChainUnionPrinciple.{w} := by
  intro hH α ℱ hU x hx
  let T : Type w := {s : Set α // s ∈ ℱ ∧ x ⊆ s}
  let r : T → T → Prop := fun a b ↦ a.1 ⊆ b.1
  let x₀ : T := ⟨x, hx, fun _ h ↦ h⟩
  obtain ⟨M, hMmax, hx₀M⟩ := hH r {x₀} fun _ ha _ hb hab ↦ False.elim (hab (ha.trans hb.symm))
  let 𝒞 : Set (Set α) := Subtype.val '' M; have hx𝒞 : x ∈ 𝒞 := ⟨x₀, hx₀M rfl, rfl⟩
  have hmF : ⋃₀ 𝒞 ∈ ℱ := hU 𝒞 (by rintro _ ⟨a, _, rfl⟩; exact a.2.1) ⟨x, hx𝒞⟩
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hMmax.1 ha hb fun h ↦ hab (congrArg Subtype.val h))
  refine ⟨⋃₀ 𝒞, fun _ ha ↦ ⟨x, hx𝒞, ha⟩, hmF, fun y hy hmy ↦ ?_⟩
  let y₀ : T := ⟨y, hy, fun _ ha ↦ hmy ⟨x, hx𝒞, ha⟩⟩
  have hins : IsChain r (insert y₀ M) := by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact False.elim (hab rfl)
    · exact Or.inr fun _ hz ↦ hmy ⟨b.1, ⟨b, hb, rfl⟩, hz⟩
    · exact Or.inl fun _ hz ↦ hmy ⟨a.1, ⟨a, ha, rfl⟩, hz⟩
    · exact hMmax.1 ha hb hab
  exact fun _ hz ↦ ⟨y, ⟨y₀, (hMmax.2 hins (subset_insert y₀ M)).symm ▸ Or.inl rfl, rfl⟩, hz⟩

/-- Kuratowski's Chain-Union Principle implies Teichmüller–Tukey (zero `Classical.choice`). -/
theorem kuratowski_implies_teichmullerTukey.{w} (hLEM : LawOfExcludedMiddle) :
    KuratowskiChainUnionPrinciple.{w} → TeichmullerTukeyPrinciple.{w} :=
  fun hK _ ℱ hℱ x hx ↦ hK ℱ (fun _ h𝒞 hne hch ↦ hℱ.sUnion_chain_mem hLEM h𝒞 hne hch) x hx

/-- Teichmüller–Tukey directly implies Zorn's Lemma (zero `Classical.choice`). -/
theorem teichmullerTukey_implies_zorn.{w} :
    TeichmullerTukeyPrinciple.{w} → ZornPrinciple.{w} := by
  intro hTT P _ hBdd
  obtain ⟨M, _, hM⟩ := hTT (isOfFiniteCharacter_isChain (α := P) (· ≤ ·)) ∅ IsChain.empty
  obtain ⟨u, hu⟩ := hBdd M hM.1
  refine ⟨u, fun b hub ↦ hu (hM.2 ?_ (subset_insert b M) (Or.inl rfl))⟩
  rintro x (rfl | hx) y (rfl | hy) hxy
  · exact False.elim (hxy rfl)
  · exact Or.inr ((hu hy).trans hub)
  · exact Or.inl ((hu hx).trans hub)
  · exact hM.1 hx hy hxy

/-- Teichmüller–Tukey implies relational choice via partial choice graphs
(using explicit excluded middle, zero `Classical.choice`). -/
theorem teichmullerTukey_implies_choiceGraph.{w} (hLEM : LawOfExcludedMiddle) :
    TeichmullerTukeyPrinciple.{w} → ChoiceGraphPrinciple.{w} := by
  intro hTT ι α S hS
  let ℱ : Set (Set (ι × α)) :=
    {G | (∀ p ∈ G, p.2 ∈ S p.1) ∧ ∀ i a b, (i, a) ∈ G → (i, b) ∈ G → a = b}
  have hℱ : IsOfFiniteCharacter ℱ := fun _ ↦
    ⟨fun ⟨hm, hf⟩ _ ht ↦ ⟨fun p hp ↦ hm p (ht hp), fun i a b ha hb ↦ hf i a b (ht ha) (ht hb)⟩,
     fun hfin ↦ ⟨fun p hp ↦ (hfin (finsetSingleton p) fun _ hq ↦
         mem_finsetSingleton.mp hq ▸ hp).1 p (mem_finsetSingleton.mpr rfl),
       fun i a b ha hb ↦ (hLEM (a = b)).elim id fun hab ↦
         have hpne : (i, a) ≠ (i, b) := fun h ↦ hab (congrArg Prod.snd h)
         (hfin (finsetPairOfNe hpne) fun _ hq ↦
           ((mem_finsetPairOfNe hpne).mp hq).elim (· ▸ ha) (· ▸ hb)).2 i a b
           ((mem_finsetPairOfNe hpne).mpr (Or.inl rfl))
           ((mem_finsetPairOfNe hpne).mpr (Or.inr rfl))⟩⟩
  obtain ⟨M, _, hM⟩ := hTT hℱ ∅ ⟨fun _ h ↦ False.elim h, fun _ _ _ h _ ↦ False.elim h⟩
  refine ⟨M, fun i ↦ (hLEM (∃ a, (i, a) ∈ M)).elim
    (fun ⟨a, ha⟩ ↦ ⟨a, ⟨ha, hM.1.1 (i, a) ha⟩, fun b ⟨hb, _⟩ ↦ hM.1.2 i b a hb ha⟩)
    fun hno ↦ ?_⟩
  obtain ⟨a, haS⟩ := hS i
  have hins : insert (i, a) M ∈ ℱ := ⟨fun p hp ↦ hp.elim (· ▸ haS) (hM.1.1 p), fun j b c hb hc ↦ by
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact (congrArg Prod.snd hb).trans (congrArg Prod.snd hc).symm
    · exact False.elim (hno ⟨c, (show j = i from congrArg Prod.fst hb) ▸ hc⟩)
    · exact False.elim (hno ⟨b, (show j = i from congrArg Prod.fst hc) ▸ hb⟩)
    · exact hM.1.2 j b c hb hc⟩
  exact False.elim (hno ⟨a, hM.2 hins (subset_insert (i, a) M) (Or.inl rfl)⟩)

/-! ### Well-Ordered Subsets, Well-Ordering Principle, and Universe-Preserving Hartogs Quotient -/

private structure WOState.{w} (α : Type w) where
  carrier : Set α
  rel : Set (α × α)
  rel_sub : ∀ ⦃x y⦄, (x, y) ∈ rel → x ∈ carrier ∧ y ∈ carrier
  isWO : IsWellOrder carrier (fun a b ↦ (a.1, b.1) ∈ rel)

private theorem WOState.ext.{w} {α : Type w} {w₁ w₂ : WOState α}
    (hc : w₁.carrier = w₂.carrier) (hr : w₁.rel = w₂.rel) : w₁ = w₂ := by
  cases w₁; cases w₂; cases hc; cases hr; rfl

private def woStateLE.{w} {α : Type w} (w₁ w₂ : WOState α) : Prop :=
  w₁.carrier ⊆ w₂.carrier ∧
    (∀ x ∈ w₁.carrier, ∀ y ∈ w₁.carrier, (x, y) ∈ w₁.rel ↔ (x, y) ∈ w₂.rel) ∧
    (∀ x ∈ w₁.carrier, ∀ y ∈ w₂.carrier, (y, x) ∈ w₂.rel → y ∈ w₁.carrier)

@[instance_reducible]
private def woStatePartialOrder.{w} {α : Type w} : PartialOrder (WOState α) where
  le := woStateLE
  le_refl _ := ⟨fun _ h ↦ h, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ hy _ ↦ hy⟩
  le_trans _ _ _ h12 h23 := ⟨fun _ hx ↦ h23.1 (h12.1 hx),
    fun x hx y hy ↦ (h12.2.1 x hx y hy).trans (h23.2.1 x (h12.1 hx) y (h12.1 hy)),
    fun x hx y hy hyx ↦ h12.2.2 x hx y (h23.2.2 x (h12.1 hx) y hy hyx)
      ((h23.2.1 y (h23.2.2 x (h12.1 hx) y hy hyx) x (h12.1 hx)).mpr hyx)⟩
  le_antisymm w₁ w₂ h12 h21 := WOState.ext (Set.ext fun _ ↦ ⟨@h12.1 _, @h21.1 _⟩)
    (Set.ext fun ⟨_, _⟩ ↦ ⟨fun h ↦ (h12.2.1 _ (w₁.rel_sub h).1 _ (w₁.rel_sub h).2).mp h,
      fun h ↦ (h12.2.1 _ (h21.1 (w₂.rel_sub h).1) _ (h21.1 (w₂.rel_sub h).2)).mpr h⟩)

/-- Zorn's Lemma implies Zermelo's Well-Ordering Principle (zero `Classical.choice`). -/
theorem zorn_implies_wellOrdering.{w} (hLEM : LawOfExcludedMiddle) :
    ZornPrinciple.{w} → WellOrderingPrinciple.{w} := by
  intro hZ α; let _ : PartialOrder (WOState α) := woStatePartialOrder
  have hBdd : ∀ 𝒞 : Set (WOState α), IsChain (· ≤ ·) 𝒞 → BddAbove 𝒞 := fun 𝒞 h𝒞 ↦
    let U : Set α := {x | ∃ w ∈ 𝒞, x ∈ w.carrier}; let R : Set (α × α) := {p | ∃ w ∈ 𝒞, p ∈ w.rel}
    have hagree : ∀ w ∈ 𝒞, ∀ x ∈ w.carrier, ∀ y ∈ w.carrier, (x, y) ∈ w.rel ↔ (x, y) ∈ R :=
      fun w hw x hx y hy ↦ ⟨fun h ↦ ⟨w, hw, h⟩, fun ⟨w', hw', h'⟩ ↦ (hLEM (w = w')).elim (· ▸ h')
        fun hne ↦ (h𝒞 hw hw' hne).elim (fun hle ↦ (hle.2.1 x hx y hy).mpr h')
          fun hle ↦ (hle.2.1 x (w'.rel_sub h').1 y (w'.rel_sub h').2).mp h'⟩
    have hinit : ∀ w ∈ 𝒞, ∀ x ∈ w.carrier, ∀ y ∈ U, (y, x) ∈ R → y ∈ w.carrier :=
      fun w hw x hx _ _ ⟨w', hw', h'⟩ ↦ (hLEM (w = w')).elim (fun heq ↦ (w.rel_sub (heq ▸ h')).1)
        fun hne ↦ (h𝒞 hw hw' hne).elim
          (fun hle ↦ hle.2.2 x hx _ (w'.rel_sub h').1 h') fun hle ↦ hle.1 (w'.rel_sub h').1
    have _ : Std.Trichotomous (fun a b : U ↦ (a.1, b.1) ∈ R) :=
      ⟨fun ⟨x, w₁, hw₁, hx₁⟩ ⟨y, w₂, hw₂, hy₂⟩ hnxy hnyx ↦ Subtype.ext <| (hLEM (w₁ = w₂)).elim
        (fun h ↦ Subtype.mk.inj (w₁.isWO.trichotomous ⟨x, hx₁⟩ ⟨y, h ▸ hy₂⟩
          (fun h' ↦ hnxy ⟨w₁, hw₁, h'⟩) (fun h' ↦ hnyx ⟨w₁, hw₁, h'⟩)))
        fun hne ↦ (h𝒞 hw₁ hw₂ hne).elim
          (fun hle ↦ Subtype.mk.inj (w₂.isWO.trichotomous ⟨x, hle.1 hx₁⟩ ⟨y, hy₂⟩
            (fun h' ↦ hnxy ⟨w₂, hw₂, h'⟩) (fun h' ↦ hnyx ⟨w₂, hw₂, h'⟩)))
          fun hle ↦ Subtype.mk.inj (w₁.isWO.trichotomous ⟨x, hx₁⟩ ⟨y, hle.1 hy₂⟩
            (fun h' ↦ hnxy ⟨w₁, hw₁, h'⟩) (fun h' ↦ hnyx ⟨w₁, hw₁, h'⟩))⟩
    have _ : WellFounded (fun a b : U ↦ (a.1, b.1) ∈ R) := ⟨fun ⟨_, w, hw, hx⟩ ↦
      w.isWO.wf.induction (C := fun a : w.carrier ↦ Acc (fun u v : U ↦ (u.1, v.1) ∈ R)
          ⟨a.1, w, hw, a.2⟩) ⟨_, hx⟩ fun z ih ↦ Acc.intro _ fun ⟨y, hyU⟩ hyz ↦
        have hyw := hinit w hw z.1 z.2 y hyU hyz
        ih ⟨y, hyw⟩ ((hagree w hw y hyw z.1 z.2).mpr hyz)⟩
    ⟨⟨U, R, fun _ _ ⟨w, hw, h⟩ ↦ ⟨⟨w, hw, (w.rel_sub h).1⟩, ⟨w, hw, (w.rel_sub h).2⟩⟩, ⟨⟩⟩,
      fun w hw ↦ ⟨fun _ hx ↦ ⟨w, hw, hx⟩, hagree w hw, hinit w hw⟩⟩
  obtain ⟨M, hMmax⟩ := hZ hBdd
  have hMuniv : ∀ z : α, z ∈ M.carrier := fun z ↦ not_not_elim hLEM fun hz ↦
    let C' : Set α := insert z M.carrier
    let R' : Set (α × α) := {p | p ∈ M.rel ∨ (p.1 ∈ M.carrier ∧ p.2 = z)}
    have _ : Std.Trichotomous (fun a b : C' ↦ (a.1, b.1) ∈ R') :=
      ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ hnxy hnyx ↦ Subtype.ext (by
        rcases hx with rfl | hxM <;> rcases hy with rfl | hyM
        · rfl
        · exact False.elim (hnyx (Or.inr ⟨hyM, rfl⟩))
        · exact False.elim (hnxy (Or.inr ⟨hxM, rfl⟩))
        · exact Subtype.mk.inj (M.isWO.trichotomous ⟨_, hxM⟩ ⟨_, hyM⟩
            (fun h ↦ hnxy (Or.inl h)) (fun h ↦ hnyx (Or.inl h))))⟩
    have hlift : ∀ a : M.carrier, Acc (fun u v : C' ↦ (u.1, v.1) ∈ R') ⟨a.1, Or.inr a.2⟩ :=
      fun a ↦ M.isWO.wf.induction (C := fun x : M.carrier ↦
          Acc (fun u v : C' ↦ (u.1, v.1) ∈ R') ⟨x.1, Or.inr x.2⟩) a fun x ih ↦ Acc.intro _
        fun ⟨y, _⟩ hyx ↦ hyx.elim (fun h ↦ ih ⟨y, (M.rel_sub h).1⟩ h)
          fun ⟨_, hxz⟩ ↦ False.elim (hz (hxz ▸ x.2))
    have _ : WellFounded (fun a b : C' ↦ (a.1, b.1) ∈ R') := ⟨fun ⟨_, hx⟩ ↦ by
      rcases hx with rfl | hxM
      · exact Acc.intro _ fun ⟨_, _⟩ hyz ↦
          hyz.elim (fun h' ↦ False.elim (hz (M.rel_sub h').2)) fun ⟨hyM, _⟩ ↦ hlift ⟨_, hyM⟩
      · exact hlift ⟨_, hxM⟩⟩
    hz ((hMmax (b := ⟨C', R', fun _ _ h ↦ h.elim
        (fun h ↦ ⟨Or.inr (M.rel_sub h).1, Or.inr (M.rel_sub h).2⟩)
        (fun ⟨hx, hxz⟩ ↦ ⟨Or.inr hx, Or.inl hxz⟩), ⟨⟩⟩)
      ⟨subset_insert z M.carrier, fun _ _ _ hy ↦
        ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hxz⟩ ↦ False.elim (hz (hxz ▸ hy))⟩,
       fun _ _ _ _ hyx ↦ hyx.elim (fun h ↦ (M.rel_sub h).1) fun h ↦ h.1⟩).1 (Or.inl rfl))
  have _ : Std.Trichotomous (fun a b : α ↦ (a, b) ∈ M.rel) :=
    ⟨fun a b hab hba ↦ Subtype.mk.inj (M.isWO.trichotomous ⟨a, hMuniv a⟩ ⟨b, hMuniv b⟩ hab hba)⟩
  have _ : WellFounded (fun a b : α ↦ (a, b) ∈ M.rel) :=
    InvImage.wf (fun a : α ↦ (⟨a, hMuniv a⟩ : M.carrier)) M.isWO.wf
  exact ⟨fun a b ↦ (a, b) ∈ M.rel, ⟨⟩⟩

/-- Relational choice implies Zermelo's Well-Ordering Principle (zero `Classical.choice`). -/
theorem choiceGraph_implies_wellOrdering.{w} :
    ChoiceGraphPrinciple.{w} → WellOrderingPrinciple.{w} := fun hCG ↦
  zorn_implies_wellOrdering (choiceGraph_implies_lem hCG)
    (kneserZorn_implies_zorn (choiceGraph_implies_kneserZorn hCG))

/-- Well-Ordering directly implies relational choice (zero `Classical.choice`). -/
theorem wellOrdering_implies_choiceGraph.{w} (hLEM : LawOfExcludedMiddle) :
    WellOrderingPrinciple.{w} → ChoiceGraphPrinciple.{w} := fun hWO _ α S hS ↦
  let ⟨r, hwo⟩ := hWO α
  ⟨{p | p.2 ∈ S p.1 ∧ ∀ b ∈ S p.1, ¬ r b p.2}, fun i ↦
    let ⟨a, haS, hmin⟩ := exists_minimal_of_wf hLEM hwo.wf (hS i)
    ⟨a, ⟨⟨haS, hmin⟩, haS⟩, fun b ⟨⟨_, hbmin⟩, hbS⟩ ↦
      hwo.trichotomous b a (hmin b hbS) (hbmin a haS)⟩⟩

/-- Well-Ordering implies Zorn's Lemma (zero `Classical.choice`). -/
theorem wellOrdering_implies_zorn.{w} (hLEM : LawOfExcludedMiddle) :
    WellOrderingPrinciple.{w} → ZornPrinciple.{w} := fun hWO ↦
  kneserZorn_implies_zorn
    (choiceGraph_implies_kneserZorn (wellOrdering_implies_choiceGraph hLEM hWO))

/-! ### Order-Isomorphism Graphs, Comparison Theorem, and the Universe-Preserving Hartogs Type -/

private def IsOrderIsoGraph.{w} {α β : Type w} (w₁ : WOState α) (w₂ : WOState β)
    (R : Set (α × β)) : Prop :=
  (∀ p ∈ R, p.1 ∈ w₁.carrier ∧ p.2 ∈ w₂.carrier) ∧
  (∀ x ∈ w₁.carrier, ∃! y, (x, y) ∈ R) ∧ (∀ y ∈ w₂.carrier, ∃! x, (x, y) ∈ R) ∧
  (∀ x₁ x₂ y₁ y₂, (x₁, y₁) ∈ R → (x₂, y₂) ∈ R → ((x₁, x₂) ∈ w₁.rel ↔ (y₁, y₂) ∈ w₂.rel))

private def woInitSeg.{w} {α : Type w} (w : WOState α) (a : α) : WOState α :=
  ⟨{x ∈ w.carrier | (x, a) ∈ w.rel},
   {p | p.1 ∈ w.carrier ∧ p.2 ∈ w.carrier ∧ (p.1, a) ∈ w.rel ∧ (p.2, a) ∈ w.rel ∧ p ∈ w.rel},
   fun _ _ h ↦ ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2.1⟩⟩,
   let _ : Std.Trichotomous (fun u v : {x ∈ w.carrier | (x, a) ∈ w.rel} ↦ u.1 ∈ w.carrier ∧
       v.1 ∈ w.carrier ∧ (u.1, a) ∈ w.rel ∧ (v.1, a) ∈ w.rel ∧ (u.1, v.1) ∈ w.rel) :=
     ⟨fun u v huv hvu ↦ Subtype.ext (Subtype.mk.inj (w.isWO.trichotomous ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩
       (fun h ↦ huv ⟨u.2.1, v.2.1, u.2.2, v.2.2, h⟩)
       (fun h ↦ hvu ⟨v.2.1, u.2.1, v.2.2, u.2.2, h⟩)))⟩
   have _ : WellFounded (fun u v : {x ∈ w.carrier | (x, a) ∈ w.rel} ↦ u.1 ∈ w.carrier ∧
       v.1 ∈ w.carrier ∧ (u.1, a) ∈ w.rel ∧ (v.1, a) ∈ w.rel ∧ (u.1, v.1) ∈ w.rel) :=
     Subrelation.wf (fun h ↦ h.2.2.2.2)
       (InvImage.wf (fun u : {x ∈ w.carrier | (x, a) ∈ w.rel} ↦ (⟨u.1, u.2.1⟩ : w.carrier))
         w.isWO.wf)
   ⟨⟩⟩

private theorem woInitSeg_woInitSeg.{w} (hLEM : LawOfExcludedMiddle) {α : Type w} (w : WOState α)
    {a b : α} (ha : a ∈ w.carrier) (hb : b ∈ w.carrier) (hab : (a, b) ∈ w.rel) :
    woInitSeg (woInitSeg w b) a = woInitSeg w a :=
  WOState.ext (Set.ext fun u ↦ ⟨fun ⟨⟨hu, _⟩, hux⟩ ↦ ⟨hu, hux.2.2.2.2⟩, fun ⟨hu, hux⟩ ↦
      let hub := isWellOrder_trans hLEM w.isWO (a := ⟨u, hu⟩) (b := ⟨a, ha⟩) (c := ⟨b, hb⟩) hux hab
      ⟨⟨hu, hub⟩, ⟨hu, ha, hub, hab, hux⟩⟩⟩)
    (Set.ext fun ⟨u, v⟩ ↦ ⟨fun h ↦ ⟨h.1.1, h.2.1.1, h.2.2.1.2.2.2.2, h.2.2.2.1.2.2.2.2,
        h.2.2.2.2.2.2.2.2⟩, fun ⟨hu, hv, hua, hva, huv⟩ ↦
      let hub := isWellOrder_trans hLEM w.isWO (a := ⟨u, hu⟩) (b := ⟨a, ha⟩) (c := ⟨b, hb⟩) hua hab
      let hvb := isWellOrder_trans hLEM w.isWO (a := ⟨v, hv⟩) (b := ⟨a, ha⟩) (c := ⟨b, hb⟩) hva hab
      ⟨⟨hu, hub⟩, ⟨hv, hvb⟩, ⟨hu, ha, hub, hab, hua⟩, ⟨hv, ha, hvb, hab, hva⟩,
        ⟨hu, hv, hub, hvb, huv⟩⟩⟩)

private theorem isOrderIsoGraph_refl.{w} {α : Type w} (w : WOState α) :
    IsOrderIsoGraph w w {p : α × α | p.1 ∈ w.carrier ∧ p.1 = p.2} :=
  ⟨fun _ hp ↦ ⟨hp.1, hp.2 ▸ hp.1⟩, fun x hx ↦ ⟨x, ⟨hx, rfl⟩, fun _ hy ↦ hy.2.symm⟩,
   fun y hy ↦ ⟨y, ⟨hy, rfl⟩, fun _ hx ↦ hx.2⟩,
   fun _ _ _ _ h1 h2 ↦ by dsimp at h1 h2; rw [← h1.2, ← h2.2]⟩

private theorem isOrderIsoGraph_symm.{w} {α β : Type w} {w₁ : WOState α} {w₂ : WOState β}
    {R : Set (α × β)} (hR : IsOrderIsoGraph w₁ w₂ R) :
    IsOrderIsoGraph w₂ w₁ {p : β × α | (p.2, p.1) ∈ R} :=
  ⟨fun p hp ↦ ⟨(hR.1 (p.2, p.1) hp).2, (hR.1 (p.2, p.1) hp).1⟩,
   hR.2.2.1, hR.2.1, fun y₁ y₂ x₁ x₂ h1 h2 ↦ (hR.2.2.2 x₁ x₂ y₁ y₂ h1 h2).symm⟩

private theorem isOrderIsoGraph_trans.{w} {α β γ : Type w}
    {w₁ : WOState α} {w₂ : WOState β} {w₃ : WOState γ} {R₁ : Set (α × β)} {R₂ : Set (β × γ)}
    (h1 : IsOrderIsoGraph w₁ w₂ R₁) (h2 : IsOrderIsoGraph w₂ w₃ R₂) :
    IsOrderIsoGraph w₁ w₃ {p : α × γ | ∃ y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂} :=
  ⟨fun ⟨_, _⟩ ⟨y, hxy, hyz⟩ ↦ ⟨(h1.1 (_, y) hxy).1, (h2.1 (y, _) hyz).2⟩,
   fun x hx ↦ let ⟨y, hxy, hu1⟩ := h1.2.1 x hx; let ⟨z, hyz, hu2⟩ := h2.2.1 y (h1.1 (x, y) hxy).2
     ⟨z, ⟨y, hxy, hyz⟩, fun z' ⟨y', h1', h2'⟩ ↦ hu2 z' (hu1 y' h1' ▸ h2')⟩,
   fun z hz ↦ let ⟨y, hyz, hu2⟩ := h2.2.2.1 z hz
     let ⟨x, hxy, hu1⟩ := h1.2.2.1 y (h2.1 (y, z) hyz).1
     ⟨x, ⟨y, hxy, hyz⟩, fun x' ⟨y', h1', h2'⟩ ↦ hu1 x' (hu2 y' h2' ▸ h1')⟩,
   fun x₁ x₂ z₁ z₂ ⟨y₁, h1a, h2a⟩ ⟨y₂, h1b, h2b⟩ ↦
     (h1.2.2.2 x₁ x₂ y₁ y₂ h1a h1b).trans (h2.2.2.2 y₁ y₂ z₁ z₂ h2a h2b)⟩

private theorem isOrderIsoGraph_restrict.{w} {α β : Type w} {w₁ : WOState α} {w₂ : WOState β}
    {R : Set (α × β)} (hR : IsOrderIsoGraph w₁ w₂ R) {a : α} {b : β} (hab : (a, b) ∈ R) :
    IsOrderIsoGraph (woInitSeg w₁ a) (woInitSeg w₂ b) {p : α × β | p ∈ R ∧ (p.1, a) ∈ w₁.rel} :=
  ⟨fun ⟨x, y⟩ ⟨hxy, hxa⟩ ↦ ⟨⟨(hR.1 (x, y) hxy).1, hxa⟩,
      ⟨(hR.1 (x, y) hxy).2, (hR.2.2.2 x a y b hxy hab).mp hxa⟩⟩,
   fun x ⟨hx, hxa⟩ ↦ let ⟨y, hxy, hu⟩ := hR.2.1 x hx; ⟨y, ⟨hxy, hxa⟩, fun y' hy' ↦ hu y' hy'.1⟩,
   fun y ⟨hy, hyb⟩ ↦ let ⟨x, hxy, hu⟩ := hR.2.2.1 y hy
     ⟨x, ⟨hxy, (hR.2.2.2 x a y b hxy hab).mpr hyb⟩, fun x' hx' ↦ hu x' hx'.1⟩,
   fun x₁ x₂ y₁ y₂ ⟨h1, hx1a⟩ ⟨h2, hx2a⟩ ↦
     ⟨fun h ↦ ⟨(hR.1 (x₁, y₁) h1).2, (hR.1 (x₂, y₂) h2).2,
        (hR.2.2.2 x₁ a y₁ b h1 hab).mp hx1a, (hR.2.2.2 x₂ a y₂ b h2 hab).mp hx2a,
        (hR.2.2.2 x₁ x₂ y₁ y₂ h1 h2).mp h.2.2.2.2⟩,
      fun h ↦ ⟨(hR.1 (x₁, y₁) h1).1, (hR.1 (x₂, y₂) h2).1, hx1a, hx2a,
        (hR.2.2.2 x₁ x₂ y₁ y₂ h1 h2).mpr h.2.2.2.2⟩⟩⟩

private theorem not_isOrderIsoGraph_initSeg.{w} {α : Type w} (w : WOState α) {a : α}
    (ha : a ∈ w.carrier) {R : Set (α × α)} (hR : IsOrderIsoGraph w (woInitSeg w a) R) : False :=
  let ⟨y, hay, _⟩ := hR.2.1 a ha
  w.isWO.wf.induction (C := fun z : w.carrier ↦ ∀ y, (z.1, y) ∈ R → (y, z.1) ∉ w.rel) ⟨a, ha⟩
    (fun z ih y hzy hyz ↦ let hyC : y ∈ w.carrier := (hR.1 (z.1, y) hzy).2.1
      let ⟨u, hyu, _⟩ := hR.2.1 y hyC
      ih ⟨y, hyC⟩ hyz u hyu ((hR.2.2.2 y z.1 u y hyu hzy).mp hyz).2.2.2.2)
    y hay (hR.1 (a, y) hay).2.2

private theorem eq_of_isOrderIsoGraph_initSeg.{w} (hLEM : LawOfExcludedMiddle) {α : Type w}
    (w : WOState α) {a b : α} (ha : a ∈ w.carrier) (hb : b ∈ w.carrier)
    {R : Set (α × α)} (hR : IsOrderIsoGraph (woInitSeg w a) (woInitSeg w b) R) : a = b :=
  (isWellOrder_trichotomous hLEM w.isWO ⟨a, ha⟩ ⟨b, hb⟩).elim
    (fun hab ↦ False.elim (not_isOrderIsoGraph_initSeg (woInitSeg w b) ⟨ha, hab⟩
      (woInitSeg_woInitSeg hLEM w ha hb hab ▸ isOrderIsoGraph_symm hR)))
    fun h ↦ h.elim Subtype.mk.inj fun hba ↦ False.elim (not_isOrderIsoGraph_initSeg
      (woInitSeg w a) ⟨hb, hba⟩ (woInitSeg_woInitSeg hLEM w hb ha hba ▸ hR))

private theorem woState_trichotomy.{w} (hLEM : LawOfExcludedMiddle) {α β : Type w}
    (w₁ : WOState α) (w₂ : WOState β) :
    (∃ R, IsOrderIsoGraph w₁ w₂ R) ∨
    (∃ b ∈ w₂.carrier, ∃ R, IsOrderIsoGraph w₁ (woInitSeg w₂ b) R) ∨
    (∃ a ∈ w₁.carrier, ∃ R, IsOrderIsoGraph (woInitSeg w₁ a) w₂ R) := by
  let G : Set (α × β) := {p | p.1 ∈ w₁.carrier ∧ p.2 ∈ w₂.carrier ∧
      ∃ R, IsOrderIsoGraph (woInitSeg w₁ p.1) (woInitSeg w₂ p.2) R}
  have huniqR : ∀ x y₁ y₂, (x, y₁) ∈ G → (x, y₂) ∈ G → y₁ = y₂ :=
    fun _ _ _ ⟨_, hy₁, _, hR₁⟩ ⟨_, hy₂, _, hR₂⟩ ↦ eq_of_isOrderIsoGraph_initSeg hLEM w₂ hy₁ hy₂
      (isOrderIsoGraph_trans (isOrderIsoGraph_symm hR₁) hR₂)
  have huniqL : ∀ x₁ x₂ y, (x₁, y) ∈ G → (x₂, y) ∈ G → x₁ = x₂ :=
    fun _ _ _ ⟨hx₁, _, _, hR₁⟩ ⟨hx₂, _, _, hR₂⟩ ↦ eq_of_isOrderIsoGraph_initSeg hLEM w₁ hx₁ hx₂
      (isOrderIsoGraph_trans hR₁ (isOrderIsoGraph_symm hR₂))
  have hdom_down : ∀ x₁ x₂ y₂, (x₂, y₂) ∈ G → x₁ ∈ w₁.carrier → (x₁, x₂) ∈ w₁.rel →
      ∃ y₁, (x₁, y₁) ∈ G ∧ (y₁, y₂) ∈ w₂.rel := by
    rintro x₁ x₂ y₂ ⟨hx₂, hy₂, _, hR₂⟩ hx₁ h12
    obtain ⟨y₁, hxy₁, _⟩ := hR₂.2.1 x₁ ⟨hx₁, h12⟩; have hy₁2 := (hR₂.1 (x₁, y₁) hxy₁).2
    have hrest := isOrderIsoGraph_restrict hR₂ hxy₁
    rw [woInitSeg_woInitSeg hLEM w₁ hx₁ hx₂ h12, woInitSeg_woInitSeg hLEM w₂ hy₁2.1 hy₂ hy₁2.2]
      at hrest
    exact ⟨y₁, ⟨hx₁, hy₁2.1, _, hrest⟩, hy₁2.2⟩
  have hran_down : ∀ x₂ y₁ y₂, (x₂, y₂) ∈ G → y₁ ∈ w₂.carrier → (y₁, y₂) ∈ w₂.rel →
      ∃ x₁, (x₁, y₁) ∈ G ∧ (x₁, x₂) ∈ w₁.rel := by
    rintro x₂ y₁ y₂ ⟨hx₂, hy₂, _, hR₂⟩ hy₁ h12
    obtain ⟨x₁, hxy₁, _⟩ := hR₂.2.2.1 y₁ ⟨hy₁, h12⟩; have hx₁2 := (hR₂.1 (x₁, y₁) hxy₁).1
    have hrest := isOrderIsoGraph_restrict hR₂ hxy₁
    rw [woInitSeg_woInitSeg hLEM w₁ hx₁2.1 hx₂ hx₁2.2, woInitSeg_woInitSeg hLEM w₂ hy₁ hy₂ h12]
      at hrest
    exact ⟨x₁, ⟨hx₁2.1, hy₁, _, hrest⟩, hx₁2.2⟩
  have hord : ∀ x₁ x₂ y₁ y₂, (x₁, y₁) ∈ G → (x₂, y₂) ∈ G →
      ((x₁, x₂) ∈ w₁.rel ↔ (y₁, y₂) ∈ w₂.rel) := fun x₁ x₂ y₁ y₂ h1 h2 ↦
    ⟨fun h12 ↦ let ⟨y₁', h1', hy'⟩ := hdom_down x₁ x₂ y₂ h2 h1.1 h12
      (huniqR x₁ y₁ y₁' h1 h1').symm ▸ hy',
     fun h12 ↦ let ⟨x₁', h1', hx'⟩ := hran_down x₂ y₁ y₂ h2 h1.2.1 h12
      (huniqL x₁ x₁' y₁ h1 h1').symm ▸ hx'⟩
  let domG : Set α := {x | ∃ y, (x, y) ∈ G}; let ranG : Set β := {y | ∃ x, (x, y) ∈ G}
  have hdom_seg : ∀ {a}, a ∈ w₁.carrier → a ∉ domG →
      (∀ u : w₁.carrier, u.1 ∉ domG → (u.1, a) ∉ w₁.rel) → domG = (woInitSeg w₁ a).carrier :=
    fun {a} haC haN hminA ↦ Set.ext fun x ↦ ⟨fun ⟨y, hxy⟩ ↦ ⟨hxy.1,
      (isWellOrder_trichotomous hLEM w₁.isWO ⟨x, hxy.1⟩ ⟨a, haC⟩).elim id fun h ↦ h.elim
        (fun heq ↦ False.elim (haN ⟨y, (Subtype.mk.inj heq) ▸ hxy⟩))
        fun hax ↦ False.elim (haN (let ⟨y', hG', _⟩ := hdom_down a x y hxy haC hax; ⟨y', hG'⟩))⟩,
      fun ⟨hxC, hxa⟩ ↦ not_not_elim hLEM fun hxN ↦ hminA ⟨x, hxC⟩ hxN hxa⟩
  have hran_seg : ∀ {b}, b ∈ w₂.carrier → b ∉ ranG →
      (∀ v : w₂.carrier, v.1 ∉ ranG → (v.1, b) ∉ w₂.rel) → ranG = (woInitSeg w₂ b).carrier :=
    fun {b} hbC hbN hminB ↦ Set.ext fun y ↦ ⟨fun ⟨x, hxy⟩ ↦ ⟨hxy.2.1,
      (isWellOrder_trichotomous hLEM w₂.isWO ⟨y, hxy.2.1⟩ ⟨b, hbC⟩).elim id fun h ↦ h.elim
        (fun heq ↦ False.elim (hbN ⟨x, (Subtype.mk.inj heq) ▸ hxy⟩))
        fun hby ↦ False.elim (hbN (let ⟨x', hG', _⟩ := hran_down x b y hxy hbC hby; ⟨x', hG'⟩))⟩,
      fun ⟨hyC, hyb⟩ ↦ not_not_elim hLEM fun hyN ↦ hminB ⟨y, hyC⟩ hyN hyb⟩
  have mkIso : ∀ {u₁ : WOState α} {u₂ : WOState β}, domG = u₁.carrier → ranG = u₂.carrier →
      (∀ x₁ x₂ y₁ y₂, (x₁, y₁) ∈ G → (x₂, y₂) ∈ G → ((x₁, x₂) ∈ u₁.rel ↔ (y₁, y₂) ∈ u₂.rel)) →
      IsOrderIsoGraph u₁ u₂ G := fun hde hre ho ↦
    ⟨fun ⟨x, y⟩ hxy ↦ ⟨hde ▸ ⟨y, hxy⟩, hre ▸ ⟨x, hxy⟩⟩,
     fun x hx ↦ let ⟨y, hxy⟩ := hde.symm ▸ hx; ⟨y, hxy, fun y' h' ↦ huniqR x y' y h' hxy⟩,
     fun y hy ↦ let ⟨x, hxy⟩ := hre.symm ▸ hy; ⟨x, hxy, fun x' h' ↦ huniqL x' x y h' hxy⟩, ho⟩
  have hS1 : ∀ {a}, domG = (woInitSeg w₁ a).carrier → ∀ {x y}, (x, y) ∈ G →
      x ∈ (woInitSeg w₁ a).carrier := fun h _ _ h1 ↦ h ▸ ⟨_, h1⟩
  have hS2 : ∀ {b}, ranG = (woInitSeg w₂ b).carrier → ∀ {x y}, (x, y) ∈ G →
      y ∈ (woInitSeg w₂ b).carrier := fun h _ _ h1 ↦ h ▸ ⟨_, h1⟩
  rcases hLEM ((w₁.carrier \ domG).Nonempty) with ⟨a₀, ha₀C, ha₀N⟩ | hdom_empty
  · obtain ⟨⟨a, haC⟩, haN, hminA⟩ := exists_minimal_of_wf hLEM w₁.isWO.wf
      (S := {u : w₁.carrier | u.1 ∉ domG}) ⟨⟨a₀, ha₀C⟩, ha₀N⟩
    have hdom := hdom_seg haC haN hminA
    rcases hLEM ((w₂.carrier \ ranG).Nonempty) with ⟨b₀, hb₀C, hb₀N⟩ | hran_empty
    · obtain ⟨⟨b, hbC⟩, hbN, hminB⟩ := exists_minimal_of_wf hLEM w₂.isWO.wf
        (S := {v : w₂.carrier | v.1 ∉ ranG}) ⟨⟨b₀, hb₀C⟩, hb₀N⟩
      have hran := hran_seg hbC hbN hminB
      exact False.elim (haN ⟨b, haC, hbC, G, mkIso hdom hran fun _ _ _ _ h1 h2 ↦
        ⟨fun h ↦ ⟨(hS2 hran h1).1, (hS2 hran h2).1, (hS2 hran h1).2, (hS2 hran h2).2,
            (hord _ _ _ _ h1 h2).mp h.2.2.2.2⟩,
         fun h ↦ ⟨(hS1 hdom h1).1, (hS1 hdom h2).1, (hS1 hdom h1).2, (hS1 hdom h2).2,
            (hord _ _ _ _ h1 h2).mpr h.2.2.2.2⟩⟩⟩)
    · exact Or.inr (Or.inr ⟨a, haC, G, mkIso hdom (Set.ext fun y ↦ ⟨fun ⟨_, hxy⟩ ↦ hxy.2.1,
        fun hy ↦ not_not_elim hLEM fun hyN ↦ hran_empty ⟨y, hy, hyN⟩⟩) fun _ _ _ _ h1 h2 ↦
          ⟨fun h ↦ (hord _ _ _ _ h1 h2).mp h.2.2.2.2, fun h ↦ ⟨(hS1 hdom h1).1,
            (hS1 hdom h2).1, (hS1 hdom h1).2, (hS1 hdom h2).2, (hord _ _ _ _ h1 h2).mpr h⟩⟩⟩)
  · have hdom : domG = w₁.carrier := Set.ext fun x ↦
      ⟨fun ⟨_, hxy⟩ ↦ hxy.1, fun hx ↦ not_not_elim hLEM fun hxN ↦ hdom_empty ⟨x, hx, hxN⟩⟩
    rcases hLEM ((w₂.carrier \ ranG).Nonempty) with ⟨b₀, hb₀C, hb₀N⟩ | hran_empty
    · obtain ⟨⟨b, hbC⟩, hbN, hminB⟩ := exists_minimal_of_wf hLEM w₂.isWO.wf
        (S := {v : w₂.carrier | v.1 ∉ ranG}) ⟨⟨b₀, hb₀C⟩, hb₀N⟩
      have hran := hran_seg hbC hbN hminB
      exact Or.inr (Or.inl ⟨b, hbC, G, mkIso hdom hran fun _ _ _ _ h1 h2 ↦
        ⟨fun h ↦ ⟨(hS2 hran h1).1, (hS2 hran h2).1, (hS2 hran h1).2, (hS2 hran h2).2,
            (hord _ _ _ _ h1 h2).mp h⟩, fun h ↦ (hord _ _ _ _ h1 h2).mpr h.2.2.2.2⟩⟩)
    · exact Or.inl ⟨G, mkIso hdom (Set.ext fun y ↦ ⟨fun ⟨_, hxy⟩ ↦ hxy.2.1,
        fun hy ↦ not_not_elim hLEM fun hyN ↦ hran_empty ⟨y, hy, hyN⟩⟩) hord⟩

private def woSetoid.{w} (α : Type w) : Setoid (WOState α) where
  r w₁ w₂ := ∃ R, IsOrderIsoGraph w₁ w₂ R
  iseqv := ⟨fun w ↦ ⟨_, isOrderIsoGraph_refl w⟩, fun ⟨_, h⟩ ↦ ⟨_, isOrderIsoGraph_symm h⟩,
    fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ ⟨_, isOrderIsoGraph_trans h1 h2⟩⟩

/-- The universe-preserving Hartogs type of `α`: well-ordered subsets of `α` modulo order
isomorphism, living in the same universe `Type w` as `α`. -/
def Hartogs.{w} (α : Type w) : Type w := Quotient (woSetoid α)

private def woLT.{w} {α : Type w} (w₁ w₂ : WOState α) : Prop :=
  ∃ b ∈ w₂.carrier, ∃ R, IsOrderIsoGraph w₁ (woInitSeg w₂ b) R

private theorem woLT_congr.{w} {α : Type w} {w₁ w₂ w₁' w₂' : WOState α}
    (h1 : (woSetoid α).r w₁ w₁') (h2 : (woSetoid α).r w₂ w₂') : woLT w₁ w₂ = woLT w₁' w₂' := by
  have himp : ∀ {a b a' b' : WOState α},
      (woSetoid α).r a a' → (woSetoid α).r b b' → woLT a b → woLT a' b' := by
    rintro a b a' b' ⟨_, hR₁⟩ ⟨_, hR₂⟩ ⟨y, hy, _, hR⟩
    obtain ⟨y', hyy', _⟩ := hR₂.2.1 y hy
    exact ⟨y', (hR₂.1 (y, y') hyy').2, _, isOrderIsoGraph_trans (isOrderIsoGraph_symm hR₁)
      (isOrderIsoGraph_trans hR (isOrderIsoGraph_restrict hR₂ hyy'))⟩
  exact propext ⟨himp h1 h2, himp ((woSetoid α).iseqv.symm h1) ((woSetoid α).iseqv.symm h2)⟩

/-- Strict well-ordering on `Hartogs α`, induced by proper initial-segment embedding. -/
def hartogsLT.{w} {α : Type w} : Hartogs α → Hartogs α → Prop :=
  Quotient.lift₂ woLT fun _ _ _ _ h1 h2 ↦ woLT_congr h1 h2

private abbrev woRel.{w} {α : Type w} (w : WOState α) : w.carrier → w.carrier → Prop :=
  fun a b ↦ (a.1, b.1) ∈ w.rel

private def mkWOState.{w} {α : Type w} (S : Set α) (r : S → S → Prop) (hr : IsWellOrder S r) :
    WOState α :=
  ⟨S, {p : α × α | ∃ (hx : p.1 ∈ S) (hy : p.2 ∈ S), r ⟨p.1, hx⟩ ⟨p.2, hy⟩},
   fun _ _ h ↦ ⟨h.1, h.2.1⟩,
   let _ : Std.Trichotomous
       (fun a b : S ↦ ∃ (hx : a.1 ∈ S) (hy : b.1 ∈ S), r ⟨a.1, hx⟩ ⟨b.1, hy⟩) :=
     ⟨fun a b hab hba ↦ hr.trichotomous a b (fun h ↦ hab ⟨a.2, b.2, h⟩) fun h ↦ hba ⟨b.2, a.2, h⟩⟩
   have _ : WellFounded
       (fun a b : S ↦ ∃ (hx : a.1 ∈ S) (hy : b.1 ∈ S), r ⟨a.1, hx⟩ ⟨b.1, hy⟩) :=
     Subrelation.wf (fun ⟨_, _, h⟩ ↦ h) hr.wf
   ⟨⟩⟩

private def woRelIsoMk.{w} {α : Type w} (S : Set α) (r : S → S → Prop) (hr : IsWellOrder S r) :
    r ≃r woRel (mkWOState S r hr) :=
  ⟨⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun {a b} ↦ ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.2, b.2, h⟩⟩⟩

private def woRelIsoInitSeg.{w} {α : Type w} (S : Set α) (r : S → S → Prop)
    (hr : IsWellOrder S r) (b : S) :
    Subrel r (fun y ↦ r y b) ≃r woRel (woInitSeg (mkWOState S r hr) b.1) :=
  ⟨⟨fun u ↦ ⟨u.1.1, u.1.2, u.1.2, b.2, u.2⟩,
    fun v ↦ ⟨⟨v.1, v.2.1⟩, let ⟨_, _, h⟩ := v.2.2; h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
   fun {u v} ↦ ⟨fun h ↦ h.2.2.2.2.2.2,
     fun h ↦ ⟨u.1.2, v.1.2, ⟨u.1.2, b.2, u.2⟩, ⟨v.1.2, b.2, v.2⟩, u.1.2, v.1.2, h⟩⟩⟩

private theorem isOrderIsoGraph_of_woRelIso.{w} {α β : Type w} {w₁ : WOState α} {w₂ : WOState β}
    (e : woRel w₁ ≃r woRel w₂) :
    IsOrderIsoGraph w₁ w₂ {p : α × β | ∃ (hx : p.1 ∈ w₁.carrier), (e ⟨p.1, hx⟩).1 = p.2} :=
  ⟨fun ⟨_, _⟩ ⟨hx, he⟩ ↦ ⟨hx, he ▸ (e ⟨_, hx⟩).2⟩,
   fun x hx ↦ ⟨(e ⟨x, hx⟩).1, ⟨hx, rfl⟩, fun _ ⟨_, he⟩ ↦ he.symm⟩,
   fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1,
     ⟨(e.symm ⟨y, hy⟩).2, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩,
     fun x' ⟨hx', he'⟩ ↦ congrArg Subtype.val
       ((e.symm_apply_apply ⟨x', hx'⟩).symm.trans (congrArg e.symm (Subtype.ext he')))⟩,
   fun x₁ x₂ y₁ y₂ ⟨hx₁, he₁⟩ ⟨hx₂, he₂⟩ ↦ by
     dsimp only at he₁ he₂; rw [← he₁, ← he₂]
     exact (e.map_rel_iff (a := ⟨x₁, hx₁⟩) (b := ⟨x₂, hx₂⟩)).symm⟩

private noncomputable def woRelIsoOfIsOrderIsoGraph.{w} {α β : Type w} {w₁ : WOState α}
    {w₂ : WOState β} {R : Set (α × β)} (hR : IsOrderIsoGraph w₁ w₂ R) :
    woRel w₁ ≃r woRel w₂ where
  toFun x := ⟨Classical.choose (hR.2.1 x.1 x.2),
    (hR.1 _ (Classical.choose_spec (hR.2.1 x.1 x.2)).1).2⟩
  invFun y := ⟨Classical.choose (hR.2.2.1 y.1 y.2),
    (hR.1 _ (Classical.choose_spec (hR.2.2.1 y.1 y.2)).1).1⟩
  left_inv x := let hy := Classical.choose_spec (hR.2.1 x.1 x.2)
    Subtype.ext ((Classical.choose_spec (hR.2.2.1 _ (hR.1 _ hy.1).2)).2 x.1 hy.1).symm
  right_inv y := let hx := Classical.choose_spec (hR.2.2.1 y.1 y.2)
    Subtype.ext ((Classical.choose_spec (hR.2.1 _ (hR.1 _ hx.1).1)).2 y.1 hx.1).symm
  map_rel_iff' {a b} := (hR.2.2.2 a.1 b.1 _ _
    (Classical.choose_spec (hR.2.1 a.1 a.2)).1 (Classical.choose_spec (hR.2.1 b.1 b.2)).1).symm

/-- Construct an element of `Hartogs α` from a subset `S` and well-ordering `r`
(zero `Classical.choice`). -/
def Hartogs.mk.{w} {α : Type w} (S : Set α) (r : S → S → Prop) (hr : IsWellOrder S r) :
    Hartogs α := Quotient.mk (woSetoid α) (mkWOState S r hr)

/-- Induction principle on `Hartogs α` via `Hartogs.mk` (zero `Classical.choice`). -/
theorem Hartogs.inductionOn.{w} {α : Type w} {motive : Hartogs α → Prop} (q : Hartogs α)
    (h : ∀ (S : Set α) (r : S → S → Prop) (hr : IsWellOrder S r), motive (Hartogs.mk S r hr)) :
    motive q :=
  Quotient.inductionOn q fun w ↦
    (congrArg (Quotient.mk (woSetoid α)) (WOState.ext rfl (Set.ext fun ⟨_, _⟩ ↦
      ⟨fun ⟨_, _, hrel⟩ ↦ hrel, fun hrel ↦ ⟨(w.rel_sub hrel).1, (w.rel_sub hrel).2, hrel⟩⟩)) :
      Hartogs.mk w.carrier (woRel w) w.isWO = Quotient.mk (woSetoid α) w) ▸
      h w.carrier (woRel w) w.isWO

/-- Order-isomorphic well-ordered subsets represent the same class in `Hartogs α`
(zero `Classical.choice`). -/
theorem Hartogs.mk_eq_of_relIso.{w} {α : Type w} {S₁ S₂ : Set α}
    {r₁ : S₁ → S₁ → Prop} {r₂ : S₂ → S₂ → Prop}
    (h₁ : IsWellOrder S₁ r₁) (h₂ : IsWellOrder S₂ r₂) (e : r₁ ≃r r₂) :
    Hartogs.mk S₁ r₁ h₁ = Hartogs.mk S₂ r₂ h₂ :=
  Quotient.sound ⟨_, isOrderIsoGraph_of_woRelIso
    ((woRelIsoMk S₁ r₁ h₁).symm.trans (e.trans (woRelIsoMk S₂ r₂ h₂)))⟩

/-- Equality in `Hartogs α` holds iff the well-ordered subsets are order-isomorphic. -/
theorem Hartogs.mk_eq_iff.{w} {α : Type w} {S₁ S₂ : Set α}
    {r₁ : S₁ → S₁ → Prop} {r₂ : S₂ → S₂ → Prop} (h₁ : IsWellOrder S₁ r₁) (h₂ : IsWellOrder S₂ r₂) :
    Hartogs.mk S₁ r₁ h₁ = Hartogs.mk S₂ r₂ h₂ ↔ Nonempty (r₁ ≃r r₂) :=
  ⟨fun h ↦ let ⟨_, hR⟩ := Quotient.exact h; ⟨(woRelIsoMk S₁ r₁ h₁).trans
      ((woRelIsoOfIsOrderIsoGraph hR).trans (woRelIsoMk S₂ r₂ h₂).symm)⟩,
   fun ⟨e⟩ ↦ mk_eq_of_relIso h₁ h₂ e⟩

/-- A `RelIso` onto a proper initial segment induces `hartogsLT` (zero `Classical.choice`). -/
theorem hartogsLT_mk_of_relIso.{w} {α : Type w} {S₁ S₂ : Set α}
    {r₁ : S₁ → S₁ → Prop} {r₂ : S₂ → S₂ → Prop} (h₁ : IsWellOrder S₁ r₁) (h₂ : IsWellOrder S₂ r₂)
    (b : S₂) (e : r₁ ≃r Subrel r₂ (fun y ↦ r₂ y b)) :
    hartogsLT (Hartogs.mk S₁ r₁ h₁) (Hartogs.mk S₂ r₂ h₂) :=
  ⟨b.1, b.2, _, isOrderIsoGraph_of_woRelIso
    ((woRelIsoMk S₁ r₁ h₁).symm.trans (e.trans (woRelIsoInitSeg S₂ r₂ h₂ b)))⟩

/-- Characterization of `hartogsLT` on `Hartogs.mk` classes. -/
@[simp, grind =] theorem hartogsLT_mk_iff.{w} {α : Type w} {S₁ S₂ : Set α}
    {r₁ : S₁ → S₁ → Prop} {r₂ : S₂ → S₂ → Prop} (h₁ : IsWellOrder S₁ r₁) (h₂ : IsWellOrder S₂ r₂) :
    hartogsLT (Hartogs.mk S₁ r₁ h₁) (Hartogs.mk S₂ r₂ h₂) ↔
      ∃ b : S₂, Nonempty (r₁ ≃r Subrel r₂ (fun y ↦ r₂ y b)) :=
  ⟨fun ⟨b, hb, _, hR⟩ ↦ ⟨⟨b, hb⟩, ⟨(woRelIsoMk S₁ r₁ h₁).trans
      ((woRelIsoOfIsOrderIsoGraph hR).trans (woRelIsoInitSeg S₂ r₂ h₂ ⟨b, hb⟩).symm)⟩⟩,
   fun ⟨b, ⟨e⟩⟩ ↦ hartogsLT_mk_of_relIso h₁ h₂ b e⟩

/-- `Hartogs α` is well-ordered by `hartogsLT` (zero `Classical.choice`). -/
theorem isWellOrder_hartogsLT.{w} (hLEM : LawOfExcludedMiddle) (α : Type w) :
    IsWellOrder (Hartogs α) hartogsLT :=
  have _ : Std.Trichotomous (hartogsLT (α := α)) := ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂
    fun w₁ w₂ h12 h21 ↦ (woState_trichotomy hLEM w₁ w₂).elim
      (fun h ↦ Quotient.sound (s := woSetoid α) h) fun h ↦ h.elim (fun hlt ↦ False.elim (h12 hlt))
        fun ⟨a, ha, _, hR⟩ ↦ False.elim (h21 ⟨a, ha, _, isOrderIsoGraph_symm hR⟩)⟩
  have _ : WellFounded (hartogsLT (α := α)) := ⟨fun q ↦ Quotient.inductionOn q fun w ↦
    let hlift : ∀ a : w.carrier,
        Acc (hartogsLT (α := α)) (Quotient.mk (woSetoid α) (woInitSeg w a.1)) := fun a ↦
      w.isWO.wf.induction (C := fun x : w.carrier ↦
          Acc (hartogsLT (α := α)) (Quotient.mk (woSetoid α) (woInitSeg w x.1)))
        a fun x ih ↦ Acc.intro _ fun q' hq' ↦ Quotient.inductionOn q' (fun _ ⟨y, hy, R, hR⟩ ↦
          (Quotient.sound (s := woSetoid α) ⟨R, woInitSeg_woInitSeg hLEM w hy.1 x.2 hy.2 ▸ hR⟩ :
            Quotient.mk (woSetoid α) _ = _).symm ▸ ih ⟨y, hy.1⟩ hy.2) hq'
    Acc.intro _ fun q' hq' ↦ Quotient.inductionOn q' (fun _ ⟨b, hb, R, hR⟩ ↦
      (Quotient.sound (s := woSetoid α) ⟨R, hR⟩ :
        Quotient.mk (woSetoid α) _ = _).symm ▸ hlift ⟨b, hb⟩) hq'⟩
  ⟨⟩

/-- Hartogs' Theorem (relational): there is no injective functional graph from `Hartogs α` to `α`
(using explicit excluded middle, zero `Classical.choice`). -/
theorem hartogs_not_injFunGraph.{w} (hLEM : LawOfExcludedMiddle) (α : Type w) :
    ¬ ∃ G : Set (Hartogs α × α), IsInjFunGraph G := by
  rintro ⟨G, htot, hinj⟩; have hwoH := isWellOrder_hartogsLT hLEM α
  let S : Set α := {x | ∃ q : Hartogs α, (q, x) ∈ G}
  let relG : Set (α × α) := {p | ∃ q₁ q₂, (q₁, p.1) ∈ G ∧ (q₂, p.2) ∈ G ∧ hartogsLT q₁ q₂}
  have _ : Std.Trichotomous (fun a b : S ↦ (a.1, b.1) ∈ relG) :=
    ⟨fun ⟨x, q₁, h1⟩ ⟨y, q₂, h2⟩ hnxy hnyx ↦ Subtype.ext <| let ⟨_, _, hu⟩ := htot q₁
      (hu x h1).trans (hu y ((hwoH.trichotomous q₁ q₂
        (fun h ↦ hnxy ⟨q₁, q₂, h1, h2, h⟩) (fun h ↦ hnyx ⟨q₂, q₁, h2, h1, h⟩)) ▸ h2)).symm⟩
  have _ : WellFounded (fun a b : S ↦ (a.1, b.1) ∈ relG) := ⟨fun ⟨_, q, hx⟩ ↦
    (hwoH.wf.induction (C := fun q' ↦ ∀ y (hy : (q', y) ∈ G),
      Acc (fun u v : S ↦ (u.1, v.1) ∈ relG) ⟨y, q', hy⟩) q fun q' ih _ hy ↦
        Acc.intro _ fun ⟨z, _⟩ ⟨q₁, q₂, h1, h2, hlt⟩ ↦ ih q₁ (hinj q₂ q' _ h2 hy ▸ hlt) z h1) _ hx⟩
  let w₀ : WOState α := ⟨S, relG, fun _ _ ⟨q₁, q₂, h1, h2, _⟩ ↦ ⟨⟨q₁, h1⟩, ⟨q₂, h2⟩⟩, ⟨⟩⟩
  let q₀ : Hartogs α := Quotient.mk (woSetoid α) w₀; obtain ⟨x₀, hx₀G, _⟩ := htot q₀
  let R : Set (α × α) := {p | p.1 ∈ w₀.carrier ∧ ∃ q : Hartogs α,
      q = Quotient.mk (woSetoid α) (woInitSeg w₀ p.1) ∧ (q, p.2) ∈ G}
  have hlt_mk : ∀ x₁ x₂, x₁ ∈ w₀.carrier → x₂ ∈ w₀.carrier →
      ((x₁, x₂) ∈ w₀.rel ↔ hartogsLT (Quotient.mk (woSetoid α) (woInitSeg w₀ x₁))
        (Quotient.mk (woSetoid α) (woInitSeg w₀ x₂))) := fun x₁ x₂ hx₁ hx₂ ↦
    ⟨fun h12 ↦ ⟨x₁, ⟨hx₁, h12⟩, _,
        by rw [woInitSeg_woInitSeg hLEM w₀ hx₁ hx₂ h12]; exact isOrderIsoGraph_refl _⟩,
     fun hlt ↦ (isWellOrder_trichotomous hLEM w₀.isWO ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).elim id fun h ↦
       h.elim (fun heq ↦ False.elim (wf_irrefl hwoH.wf _ (Subtype.mk.inj heq ▸ hlt)))
         fun h21 ↦ False.elim (wf_asymm hwoH.wf hlt ⟨x₂, ⟨hx₂, h21⟩, _,
           by rw [woInitSeg_woInitSeg hLEM w₀ hx₂ hx₁ h21]; exact isOrderIsoGraph_refl _⟩)⟩
  refine not_isOrderIsoGraph_initSeg w₀ ⟨q₀, hx₀G⟩ (R := R) ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, _⟩ ⟨hx, _, rfl, hqy⟩
    exact ⟨hx, ⟨_, hqy⟩, _, q₀, hqy, hx₀G, ⟨x, hx, _, isOrderIsoGraph_refl _⟩⟩
  · intro x hx; let qx : Hartogs α := Quotient.mk (woSetoid α) (woInitSeg w₀ x)
    obtain ⟨y, hxy, huniq⟩ := htot qx
    exact ⟨y, ⟨hx, qx, rfl, hxy⟩, fun y' ⟨_, _, rfl, hq'⟩ ↦ huniq y' hq'⟩
  · rintro y ⟨⟨q, hqy⟩, q₁', q₂', h1', h2', hlt'⟩
    have hq_lt : hartogsLT q q₀ := (hinj q₁' q y h1' hqy) ▸ (hinj q₂' q₀ x₀ h2' hx₀G) ▸ hlt'
    obtain ⟨x, hx, hxq⟩ : ∃ x ∈ w₀.carrier, q = Quotient.mk (woSetoid α) (woInitSeg w₀ x) :=
      Quotient.inductionOn q
        (fun _ ⟨x, hx, Rw, hRw⟩ ↦ ⟨x, hx, Quotient.sound (s := woSetoid α) ⟨Rw, hRw⟩⟩) hq_lt
    refine ⟨x, ⟨hx, q, hxq, hqy⟩, fun x' ⟨hx', _, rfl, hq'y⟩ ↦ ?_⟩
    let ⟨_, hReq⟩ := Quotient.exact ((hinj _ q y hq'y hqy).trans hxq)
    exact eq_of_isOrderIsoGraph_initSeg hLEM w₀ hx' hx hReq
  · rintro x₁ x₂ y₁ y₂ ⟨hx₁, _, rfl, h1⟩ ⟨hx₂, _, rfl, h2⟩
    exact ⟨fun h12 ↦ ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, q₀, h1, hx₀G, ⟨x₁, hx₁, _, isOrderIsoGraph_refl _⟩⟩,
        ⟨_, q₀, h2, hx₀G, ⟨x₂, hx₂, _, isOrderIsoGraph_refl _⟩⟩,
        ⟨_, _, h1, h2, (hlt_mk x₁ x₂ hx₁ hx₂).mp h12⟩⟩,
      fun ⟨_, _, _, _, r₁, r₂, hr1, hr2, hrlt⟩ ↦
        (hlt_mk x₁ x₂ hx₁ hx₂).mpr ((hinj _ _ y₁ hr1 h1) ▸ (hinj _ _ y₂ hr2 h2) ▸ hrlt)⟩

/-- Hartogs' Theorem (functional): there is no embedding `Hartogs α ↪ α`
(zero `Classical.choice`). -/
theorem hartogs_not_embedding.{w} (hLEM : LawOfExcludedMiddle) (α : Type w) :
    ¬ Nonempty (Hartogs α ↪ α) := fun ⟨f⟩ ↦
  hartogs_not_injFunGraph hLEM α ⟨{p | p.2 = f p.1}, fun q ↦ ⟨f q, rfl, fun _ h ↦ h⟩,
    fun _ _ _ h1 h2 ↦ f.injective (h1.symm.trans h2)⟩

private def woStateUniv.{w} {α : Type w} (r : α → α → Prop) (hwo : IsWellOrder α r) : WOState α :=
  ⟨Set.univ, {p | r p.1 p.2}, fun _ _ _ ↦ ⟨trivial, trivial⟩,
    let _ : Std.Trichotomous (fun a b : (Set.univ : Set α) ↦ r a.1 b.1) :=
      ⟨fun a b hab hba ↦ Subtype.ext (hwo.trichotomous a.1 b.1 hab hba)⟩
    have _ : WellFounded (fun a b : (Set.univ : Set α) ↦ r a.1 b.1) :=
      InvImage.wf Subtype.val hwo.wf
    ⟨⟩⟩

/-- Well-Ordering implies relational cardinal comparability (zero `Classical.choice`). -/
theorem wellOrdering_implies_cardinalComparabilityRel.{w} (hLEM : LawOfExcludedMiddle) :
    WellOrderingPrinciple.{w} → CardinalComparabilityRelPrinciple.{w} := fun hWO α β ↦
  let ⟨rα, hwoα⟩ := hWO α; let ⟨rβ, hwoβ⟩ := hWO β
  match woState_trichotomy hLEM (woStateUniv rα hwoα) (woStateUniv rβ hwoβ) with
  | Or.inl ⟨R, hR⟩ | Or.inr (Or.inl ⟨_, _, R, hR⟩) =>
    Or.inl ⟨R, fun a ↦ hR.2.1 a trivial, fun a₁ a₂ b h1 h2 ↦
      let ⟨_, _, hu⟩ := hR.2.2.1 b (hR.1 (a₁, b) h1).2; (hu a₁ h1).trans (hu a₂ h2).symm⟩
  | Or.inr (Or.inr ⟨_, _, R, hR⟩) => Or.inr ⟨{p : β × α | (p.2, p.1) ∈ R},
      fun y ↦ hR.2.2.1 y trivial, fun y₁ y₂ x h1 h2 ↦
        let ⟨_, _, hu⟩ := hR.2.1 x (hR.1 (x, y₁) h1).1; (hu y₁ h1).trans (hu y₂ h2).symm⟩

/-- Relational cardinal comparability implies Well-Ordering via `Hartogs α`
(using explicit excluded middle, zero `Classical.choice`). -/
theorem cardinalComparabilityRel_implies_wellOrdering.{w} (hLEM : LawOfExcludedMiddle) :
    CardinalComparabilityRelPrinciple.{w} → WellOrderingPrinciple.{w} := fun hCC α ↦
  let hwoH := isWellOrder_hartogsLT hLEM α
  (hCC α (Hartogs α)).elim
    (fun ⟨G, htot, hinj⟩ ↦ let r : α → α → Prop :=
        fun x y ↦ ∃ q₁ q₂, (x, q₁) ∈ G ∧ (y, q₂) ∈ G ∧ hartogsLT q₁ q₂
      have _ : Std.Trichotomous r := ⟨fun x y hnxy hnyx ↦
        let ⟨q₁, h1, _⟩ := htot x; let ⟨q₂, h2, _⟩ := htot y
        hinj x y q₁ h1 (hwoH.trichotomous q₁ q₂
          (fun h ↦ hnxy ⟨q₁, q₂, h1, h2, h⟩) (fun h ↦ hnyx ⟨q₂, q₁, h2, h1, h⟩) ▸ h2)⟩
      have _ : WellFounded r := ⟨fun x ↦ let ⟨q, hx, _⟩ := htot x
        (hwoH.wf.induction (C := fun q' ↦ ∀ z, (z, q') ∈ G → Acc r z) q fun q' ih z hz ↦
          Acc.intro _ fun y ⟨q₁, q₂, h1, h2, hlt⟩ ↦ let ⟨_, _, hu⟩ := htot z
            ih q₁ (((hu q₂ h2).trans (hu q' hz).symm) ▸ hlt) y h1) x hx⟩
      ⟨r, ⟨⟩⟩)
    fun hcontra ↦ False.elim (hartogs_not_injFunGraph hLEM α hcontra)

/-- Functional cardinal comparability implies relational comparability (zero `Classical.choice`). -/
theorem cardinalComparability_implies_cardinalComparabilityRel.{w} :
    CardinalComparabilityPrinciple.{w} → CardinalComparabilityRelPrinciple.{w} := fun hCC α β ↦
  (hCC α β).elim
    (fun ⟨f⟩ ↦ Or.inl ⟨{p | p.2 = f p.1}, fun a ↦ ⟨f a, rfl, fun _ h ↦ h⟩,
      fun _ _ _ h1 h2 ↦ f.injective (h1.symm.trans h2)⟩)
    fun ⟨g⟩ ↦ Or.inr ⟨{p | p.2 = g p.1}, fun b ↦ ⟨g b, rfl, fun _ h ↦ h⟩,
      fun _ _ _ h1 h2 ↦ g.injective (h1.symm.trans h2)⟩

/-- Functional cardinal comparability implies Well-Ordering via `Hartogs α`
(using explicit excluded middle, zero `Classical.choice`). -/
theorem cardinalComparability_implies_wellOrdering.{w} (hLEM : LawOfExcludedMiddle) :
    CardinalComparabilityPrinciple.{w} → WellOrderingPrinciple.{w} := fun hCC ↦
  cardinalComparabilityRel_implies_wellOrdering hLEM
    (cardinalComparability_implies_cardinalComparabilityRel hCC)

/-- Given functional choice, Well-Ordering implies functional cardinal comparability
(zero `Classical.choice`). -/
theorem wellOrdering_implies_cardinalComparability_of_choiceFun.{w} (hLEM : LawOfExcludedMiddle) :
    WellOrderingPrinciple.{w} → ChoiceFunPrinciple.{w} → CardinalComparabilityPrinciple.{w} :=
  fun hWO hCF α β ↦ (wellOrdering_implies_cardinalComparabilityRel hLEM hWO α β).elim
    (fun ⟨G, htot, hinj⟩ ↦
      let ⟨f, hf⟩ := (hCF (fun a ↦ {b | (a, b) ∈ G}) fun a ↦ let ⟨b, hb, _⟩ := htot a; ⟨b, hb⟩)
      Or.inl ⟨⟨f, fun a₁ a₂ h ↦ hinj a₁ a₂ (f a₁) (hf a₁) (h ▸ hf a₂)⟩⟩)
    fun ⟨G, htot, hinj⟩ ↦
      let ⟨g, hg⟩ := (hCF (fun b ↦ {a | (b, a) ∈ G}) fun b ↦ let ⟨a, ha, _⟩ := htot b; ⟨a, ha⟩)
      Or.inr ⟨⟨g, fun b₁ b₂ h ↦ hinj b₁ b₂ (g b₁) (hg b₁) (h ▸ hg b₂)⟩⟩

/-! ## Section 3: Classical Equivalence (`List.TFAE`) and Unconditional Verification -/

/-- Upgrading relational choice to functional choice via `Classical.choose`. -/
theorem choiceGraph_implies_choiceFun.{w} :
    ChoiceGraphPrinciple.{w} → ChoiceFunPrinciple.{w} := fun hCG _ _ S hS ↦
  let ⟨_G, hG⟩ := hCG S hS; let hex := fun i ↦ let ⟨a, ha, _⟩ := hG i; ⟨a, ha⟩
  ⟨fun i ↦ Classical.choose (hex i), fun i ↦ (Classical.choose_spec (hex i)).2⟩

/-- Well-Ordering implies functional cardinal comparability via the constructive
order-isomorphism graph upgraded with `Classical.choose`. -/
theorem wellOrdering_implies_cardinalComparability.{w} :
    WellOrderingPrinciple.{w} → CardinalComparabilityPrinciple.{w} := fun hWO ↦
  wellOrdering_implies_cardinalComparability_of_choiceFun Classical.em hWO
    (choiceGraph_implies_choiceFun (wellOrdering_implies_choiceGraph Classical.em hWO))

/-- Full equivalence (`List.TFAE`) of ten foundational formulations of the Axiom of Choice in
universe `w`, wired through the explicit direct reductions proved above. -/
theorem teichmullerTukey_equiv_zorn_hausdorff.{w} :
    List.TFAE
      [ ChoiceFunPrinciple.{w}, ChoiceGraphPrinciple.{w}, KneserChainZornPrinciple.{w},
        ZornPrinciple.{w}, ZornSubsetPrinciple.{w}, HausdorffMaxChainPrinciple.{w},
        KuratowskiChainUnionPrinciple.{w}, TeichmullerTukeyPrinciple.{w},
        WellOrderingPrinciple.{w}, CardinalComparabilityPrinciple.{w} ] := by
  tfae_have 1 → 2 := choiceFun_implies_choiceGraph
  tfae_have 2 → 3 := choiceGraph_implies_kneserZorn; tfae_have 3 → 4 := kneserZorn_implies_zorn
  tfae_have 4 → 5 := zorn_implies_zornSubset
  tfae_have 5 → 7 := zornSubset_implies_kuratowski Classical.em
  tfae_have 4 → 6 := zorn_implies_hausdorff Classical.em
  tfae_have 6 → 7 := hausdorff_implies_kuratowski
  tfae_have 7 → 8 := kuratowski_implies_teichmullerTukey Classical.em
  tfae_have 8 → 2 := teichmullerTukey_implies_choiceGraph Classical.em
  tfae_have 4 → 9 := zorn_implies_wellOrdering Classical.em
  tfae_have 9 → 10 := wellOrdering_implies_cardinalComparability
  tfae_have 10 → 9 := cardinalComparability_implies_wellOrdering Classical.em
  tfae_have 9 → 2 := wellOrdering_implies_choiceGraph Classical.em
  tfae_have 2 → 1 := choiceGraph_implies_choiceFun; tfae_finish

/-- Functional choice holds unconditionally under standard Lean axioms. -/
theorem choiceFunPrinciple_holds.{w} : ChoiceFunPrinciple.{w} :=
  fun _ hS ↦ ⟨fun i ↦ Classical.choose (hS i), fun i ↦ Classical.choose_spec (hS i)⟩

/-- All ten choice principles hold unconditionally under standard Lean axioms. -/
theorem all_ac_principles_hold.{w} :
    ChoiceFunPrinciple.{w} ∧ ChoiceGraphPrinciple.{w} ∧ KneserChainZornPrinciple.{w} ∧
    ZornPrinciple.{w} ∧ ZornSubsetPrinciple.{w} ∧ HausdorffMaxChainPrinciple.{w} ∧
    KuratowskiChainUnionPrinciple.{w} ∧ TeichmullerTukeyPrinciple.{w} ∧
    WellOrderingPrinciple.{w} ∧ CardinalComparabilityPrinciple.{w} :=
  let h1 : ChoiceFunPrinciple.{w} := choiceFunPrinciple_holds
  let h2 : ChoiceGraphPrinciple.{w} := choiceFun_implies_choiceGraph h1
  let h3 : KneserChainZornPrinciple.{w} := choiceGraph_implies_kneserZorn h2
  let h4 : ZornPrinciple.{w} := kneserZorn_implies_zorn h3
  let h6 : HausdorffMaxChainPrinciple.{w} := zorn_implies_hausdorff Classical.em h4
  let h7 : KuratowskiChainUnionPrinciple.{w} := hausdorff_implies_kuratowski h6
  let h9 : WellOrderingPrinciple.{w} := zorn_implies_wellOrdering Classical.em h4
  ⟨h1, h2, h3, h4, zorn_implies_zornSubset h4, h6, h7,
    kuratowski_implies_teichmullerTukey Classical.em h7, h9,
    wellOrdering_implies_cardinalComparability h9⟩

/-! ## Section 4: Direct Applications of Teichmüller–Tukey -/

/-- Direct derivation of maximal antichain extension from `TeichmullerTukeyPrinciple`
(zero `Classical.choice`). -/
theorem maximalAntichain_of_teichmullerTukey.{w} (hTT : TeichmullerTukeyPrinciple.{w})
    {P : Type w} [PartialOrder P] {A : Set P} (hA : IsAntichain (· ≤ ·) A) :
    ∃ M : Set P, A ⊆ M ∧ IsMaxAntichain (· ≤ ·) M :=
  let ⟨M, hAM, hMmax⟩ := hTT (isOfFiniteCharacter_isAntichain (α := P) (· ≤ ·)) A hA
  ⟨M, hAM, hMmax.1, fun _ ht hMt ↦ Set.ext fun _ ↦ ⟨fun hx ↦ hMt hx, fun hx ↦ hMmax.2 ht hMt hx⟩⟩

/-- Direct derivation of Hamel basis extension from `TeichmullerTukeyPrinciple`. -/
theorem hamelBasis_of_teichmullerTukey.{u, v} (hTT : TeichmullerTukeyPrinciple.{v})
    {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : Set V} (hS : LinearIndepOn K id S) :
    ∃ B : Set V, S ⊆ B ∧ LinearIndepOn K id B ∧ ⊤ ≤ Submodule.span K B ∧
      Nonempty (Module.Basis B K V) := by
  obtain ⟨B, hSB, hBindep, hBmax⟩ := hTT (isOfFiniteCharacter_linearIndepOn K V) S hS
  have hspan : ⊤ ≤ Submodule.span K B := fun v _ ↦ by_contra fun hv ↦
    have hvB : v ∉ B := fun h ↦ hv (Submodule.subset_span h)
    hvB (hBmax ((linearIndepOn_insert (f := id) hvB).mpr ⟨hBindep, by simpa using hv⟩)
      (subset_insert v B) (Or.inl rfl))
  exact ⟨B, hSB, hBindep, hspan, ⟨Module.Basis.mk hBindep (by simpa using hspan)⟩⟩

/-- A family of subsets of `α` is an *ultrafilter set family* if it is maximal with FIP. -/
def IsUltrafilterSet {α : Type*} (𝒰 : Set (Set α)) : Prop := Maximal HasFiniteInter 𝒰

/-- Definitional characterization of `IsUltrafilterSet`. -/
@[simp, grind =] theorem isUltrafilterSet_def {α : Type*} (𝒰 : Set (Set α)) :
    IsUltrafilterSet 𝒰 ↔ Maximal HasFiniteInter 𝒰 := Iff.rfl

/-- Direct derivation of a maximal FIP family from `TeichmullerTukeyPrinciple`
(zero `Classical.choice`). -/
theorem ultrafilter_of_teichmullerTukey.{w} (hTT : TeichmullerTukeyPrinciple.{w})
    {α : Type w} {ℱ : Set (Set α)} (hℱ : HasFiniteInter ℱ) :
    ∃ 𝒰 : Set (Set α), ℱ ⊆ 𝒰 ∧ IsUltrafilterSet 𝒰 :=
  hTT (isOfFiniteCharacter_hasFiniteInter α) ℱ hℱ

private theorem exists_finset_disjoint_of_notMem_ultrafilterSet
    {α : Type*} {𝒰 : Set (Set α)} (h𝒰 : IsUltrafilterSet 𝒰) {s : Set α} (hs : s ∉ 𝒰) :
    ∃ t : Finset (Set α), (t : Set (Set α)) ⊆ 𝒰 ∧ s ∩ ⋂₀ (t : Set (Set α)) = ∅ := by
  classical
  have hnot : ¬ HasFiniteInter (insert s 𝒰) := fun h ↦ hs (h𝒰.2 h (subset_insert s 𝒰) (Or.inl rfl))
  rw [hasFiniteInter_def] at hnot; push Not at hnot; obtain ⟨t', ht', hemp⟩ := hnot
  refine ⟨t'.erase s, fun a ha ↦ ?_, eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxt⟩ ↦
    hemp.subset fun a ha ↦ (eq_or_ne a s).elim (· ▸ hxs) fun has ↦ hxt a (by simp [has, ha])⟩
  have hmem : a ∈ (t' : Set (Set α)) ∧ a ≠ s := by simpa [Finset.mem_erase] using ha
  exact (ht' hmem.1).elim (fun h ↦ False.elim (hmem.2 h)) id

/-- Direct construction of a Mathlib `Ultrafilter α` from a FIP family via
`TeichmullerTukeyPrinciple`. -/
theorem ultrafilter_of_hasFiniteInter_of_teichmullerTukey.{w}
    (hTT : TeichmullerTukeyPrinciple.{w}) {α : Type w} {ℱ : Set (Set α)} (hℱ : HasFiniteInter ℱ) :
    ∃ u : Ultrafilter α, ℱ ⊆ u.sets := by
  classical
  obtain ⟨𝒰, hℱ𝒰, h𝒰⟩ := ultrafilter_of_teichmullerTukey hTT hℱ
  have hex : ∀ {s}, s ∉ 𝒰 → ∃ t : Finset (Set α), (t : Set (Set α)) ⊆ 𝒰 ∧ s ∩ ⋂₀ t = ∅ :=
    fun h ↦ exists_finset_disjoint_of_notMem_ultrafilterSet h𝒰 h
  have huniv : Set.univ ∈ 𝒰 := by_contra fun h ↦ let ⟨t, ht, he⟩ := hex h
    let ⟨x, hx⟩ := h𝒰.1 t ht; (eq_empty_iff_forall_notMem.mp he x) ⟨trivial, hx⟩
  have hsup : ∀ ⦃a b : Set α⦄, a ∈ 𝒰 → a ⊆ b → b ∈ 𝒰 := fun a b ha hab ↦ by_contra fun hb ↦
    let ⟨t, ht, he⟩ := hex hb
    let ⟨x, hx⟩ := h𝒰.1 (insert a t) fun _ hs ↦ (Finset.mem_insert.mp hs).elim (· ▸ ha) (ht ·)
    (eq_empty_iff_forall_notMem.mp he x) ⟨hab (hx a (Finset.mem_insert_self a t)),
      fun s hs ↦ hx s (Finset.mem_insert_of_mem hs)⟩
  have hinter : ∀ ⦃a b : Set α⦄, a ∈ 𝒰 → b ∈ 𝒰 → a ∩ b ∈ 𝒰 := fun a b ha hb ↦ by_contra fun hab ↦
    let ⟨t, ht, he⟩ := hex hab
    let ⟨x, hx⟩ := h𝒰.1 (insert a (insert b t)) fun _ hs ↦ (Finset.mem_insert.mp hs).elim (· ▸ ha)
      fun hs' ↦ (Finset.mem_insert.mp hs').elim (· ▸ hb) (ht ·)
    (eq_empty_iff_forall_notMem.mp he x) ⟨⟨hx a (Finset.mem_insert_self _ _),
      hx b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩,
      fun s hs ↦ hx s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs))⟩
  have hcompl : ∀ s : Set α, sᶜ ∉ 𝒰 ↔ s ∈ 𝒰 := fun s ↦ ⟨fun hsc ↦ by_contra fun hs ↦ by
      obtain ⟨t₁, ht₁, he₁⟩ := hex hs; obtain ⟨t₂, ht₂, he₂⟩ := hex hsc
      obtain ⟨x, hx⟩ := h𝒰.1 (t₁ ∪ t₂) fun _ ha ↦
        (Finset.mem_union.mp ha).elim (fun h ↦ ht₁ h) (fun h ↦ ht₂ h)
      exact if hxs : x ∈ s then (eq_empty_iff_forall_notMem.mp he₁ x)
          ⟨hxs, fun a ha ↦ hx a (Finset.mem_union_left t₂ ha)⟩
        else (eq_empty_iff_forall_notMem.mp he₂ x)
          ⟨hxs, fun a ha ↦ hx a (Finset.mem_union_right t₁ ha)⟩,
     fun hs hsc ↦ let ⟨x, hx⟩ := h𝒰.1 {s, sᶜ} fun _ ha ↦
        (Finset.mem_insert.mp ha).elim (· ▸ hs) fun ha' ↦ (Finset.mem_singleton.mp ha') ▸ hsc
      (hx sᶜ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (hx s (Finset.mem_insert_self _ _))⟩
  exact ⟨Ultrafilter.ofComplNotMemIff
    ⟨𝒰, huniv, fun ha hab ↦ hsup ha hab, fun ha hb ↦ hinter ha hb⟩ hcompl, hℱ𝒰⟩

/-- Every proper filter extends to an `Ultrafilter α`, directly from `TeichmullerTukeyPrinciple`. -/
theorem ultrafilter_of_filter_of_teichmullerTukey.{w}
    (hTT : TeichmullerTukeyPrinciple.{w}) {α : Type w} (f : Filter α) [f.NeBot] :
    ∃ u : Ultrafilter α, (u : Filter α) ≤ f := by
  classical
  refine ultrafilter_of_hasFiniteInter_of_teichmullerTukey hTT
    ((hasFiniteInter_def f.sets).mpr fun t ht ↦ Filter.nonempty_of_mem (f := f) ?_)
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.coe_insert, sInter_insert]
    exact Filter.inter_mem (ht (Finset.mem_insert_self a s))
      (ih fun _ hb ↦ ht (Finset.mem_insert_of_mem hb))

/-- A proper filter in a Boolean algebra `B`. -/
def IsBooleanFilter {B : Type*} [BooleanAlgebra B] (F : Set B) : Prop :=
  ⊤ ∈ F ∧ ⊥ ∉ F ∧ (∀ a b, a ∈ F → b ∈ F → a ⊓ b ∈ F) ∧ (∀ a b, a ∈ F → a ≤ b → b ∈ F)

/-- Definitional characterization of `IsBooleanFilter`. -/
@[simp, grind =] theorem isBooleanFilter_def {B : Type*} [BooleanAlgebra B] (F : Set B) :
    IsBooleanFilter F ↔
      ⊤ ∈ F ∧ ⊥ ∉ F ∧ (∀ a b, a ∈ F → b ∈ F → a ⊓ b ∈ F) ∧ (∀ a b, a ∈ F → a ≤ b → b ∈ F) :=
  Iff.rfl

/-- An ultrafilter in a Boolean algebra `B`. -/
def IsBooleanUltrafilter {B : Type*} [BooleanAlgebra B] (U : Set B) : Prop :=
  IsBooleanFilter U ∧ ∀ a : B, a ∈ U ∨ aᶜ ∈ U

/-- Definitional characterization of `IsBooleanUltrafilter`. -/
@[simp, grind =] theorem isBooleanUltrafilter_def {B : Type*} [BooleanAlgebra B] (U : Set B) :
    IsBooleanUltrafilter U ↔ IsBooleanFilter U ∧ ∀ a : B, a ∈ U ∨ aᶜ ∈ U := Iff.rfl

/-- Every proper filter in a Boolean algebra has the Boolean finite intersection property. -/
theorem IsBooleanFilter.hasBooleanFiniteInter {B : Type*} [BooleanAlgebra B] {F : Set B}
    (hF : IsBooleanFilter F) : HasBooleanFiniteInter F := by
  classical
  intro t ht; suffices hmem : t.inf id ∈ F from fun hbot ↦ hF.2.1 (hbot ▸ hmem)
  induction t using Finset.induction_on with
  | empty => simpa using hF.1
  | @insert a s _ ih =>
    rw [Finset.inf_insert]; exact hF.2.2.1 a (s.inf id) (ht (Finset.mem_insert_self a s))
      (ih fun _ hb ↦ ht (Finset.mem_insert_of_mem hb))

/-- Boolean ultrafilter extension directly from `TeichmullerTukeyPrinciple`. -/
theorem booleanUltrafilter_of_teichmullerTukey.{w} (hTT : TeichmullerTukeyPrinciple.{w})
    {B : Type w} [BooleanAlgebra B] {F : Set B} (hF : IsBooleanFilter F) :
    ∃ U : Set B, F ⊆ U ∧ IsBooleanUltrafilter U := by
  classical
  obtain ⟨U, hFU, hUmax⟩ :=
    hTT (isOfFiniteCharacter_hasBooleanFiniteInter B) F hF.hasBooleanFiniteInter
  have hnotMem : ∀ a ∉ U, ∃ t : Finset B, (t : Set B) ⊆ U ∧ a ⊓ t.inf id = ⊥ := fun a ha ↦ by
    have hnot : ¬ HasBooleanFiniteInter (insert a U) :=
      fun h ↦ ha (hUmax.2 h (subset_insert a U) (Or.inl rfl))
    rw [hasBooleanFiniteInter_def] at hnot; push Not at hnot; obtain ⟨t', ht', hbot⟩ := hnot
    refine ⟨t'.erase a, fun b hb ↦ ?_, le_bot_iff.mp (hbot ▸ Finset.le_inf fun b hb ↦ ?_)⟩
    · have hmem : b ∈ (t' : Set B) ∧ b ≠ a := by simpa [Finset.mem_erase] using hb
      exact (ht' hmem.1).elim (fun h ↦ False.elim (hmem.2 h)) id
    · exact (eq_or_ne b a).elim (· ▸ inf_le_left) fun hba ↦
        inf_le_of_right_le (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hba, hb⟩))
  have hbot : (⊥ : B) ∉ U := fun h ↦
    hUmax.1 {⊥} (fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ h) (by simp)
  have hinf : ∀ a b, a ∈ U → b ∈ U → a ⊓ b ∈ U := fun a b ha hb ↦ by_contra fun hab ↦
    let ⟨t, ht, h0⟩ := hnotMem (a ⊓ b) hab
    hUmax.1 (insert a (insert b t)) (fun _ hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ ha)
      fun hx' ↦ (Finset.mem_insert.mp hx').elim (· ▸ hb) (ht ·))
      (by simpa [Finset.inf_insert, inf_assoc] using h0)
  have hup : ∀ a b, a ∈ U → a ≤ b → b ∈ U := fun a b ha hab ↦ by_contra fun hb ↦
    let ⟨t, ht, h0⟩ := hnotMem b hb
    hUmax.1 (insert a t) (fun _ hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ ha) (ht ·))
      (by rw [Finset.inf_insert]; exact le_bot_iff.mp (h0 ▸ inf_le_inf_right (t.inf id) hab))
  have hultra : ∀ a : B, a ∈ U ∨ aᶜ ∈ U := fun a ↦ by_contra fun h ↦ by
    push Not at h; obtain ⟨t₁, ht₁, h1⟩ := hnotMem a h.1; obtain ⟨t₂, ht₂, h2⟩ := hnotMem aᶜ h.2
    refine hUmax.1 (t₁ ∪ t₂) (fun _ hx ↦ (Finset.mem_union.mp hx).elim (ht₁ ·) (ht₂ ·)) ?_
    rw [Finset.inf_union]; refine le_bot_iff.mp ?_
    have htop : t₁.inf id ⊓ t₂.inf id =
        (a ⊓ (t₁.inf id ⊓ t₂.inf id)) ⊔ (aᶜ ⊓ (t₁.inf id ⊓ t₂.inf id)) := by
      rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
    exact htop.trans_le ((sup_le_sup (inf_le_inf_left a inf_le_left)
      (inf_le_inf_left aᶜ inf_le_right)).trans_eq (by rw [h1, h2, bot_sup_eq]))
  exact ⟨U, hFU, ⟨hFU hF.1, hbot, hinf, hup⟩, hultra⟩

/-- Bundled consequence theorem of `TeichmullerTukeyPrinciple`: Kneser's well-ordered-chain Zorn
lemma, maximal antichain extension, Hamel basis extension, set ultrafilter extension, and
Boolean algebra ultrafilter extension, all derived directly from `TeichmullerTukeyPrinciple`. -/
theorem radeckiKuratowski_antichainVectorBasis.{w} (hTT : TeichmullerTukeyPrinciple.{w}) :
    KneserChainZornPrinciple.{w} ∧
    (∀ {P : Type w} [PartialOrder P] {A : Set P}, IsAntichain (· ≤ ·) A →
      ∃ M : Set P, A ⊆ M ∧ IsMaxAntichain (· ≤ ·) M) ∧
    (∀ {K V : Type w} [DivisionRing K] [AddCommGroup V] [Module K V] {S : Set V},
      LinearIndepOn K id S → ∃ B : Set V, S ⊆ B ∧ LinearIndepOn K id B ∧
        ⊤ ≤ Submodule.span K B ∧ Nonempty (Module.Basis B K V)) ∧
    (∀ {α : Type w} {ℱ : Set (Set α)}, HasFiniteInter ℱ → ∃ u : Ultrafilter α, ℱ ⊆ u.sets) ∧
    (∀ {B : Type w} [BooleanAlgebra B] {F : Set B}, IsBooleanFilter F →
      ∃ U : Set B, F ⊆ U ∧ IsBooleanUltrafilter U) :=
  ⟨choiceGraph_implies_kneserZorn (teichmullerTukey_implies_choiceGraph Classical.em hTT),
   fun hA ↦ maximalAntichain_of_teichmullerTukey hTT hA,
   fun hS ↦ hamelBasis_of_teichmullerTukey hTT hS,
   fun hℱ ↦ ultrafilter_of_hasFiniteInter_of_teichmullerTukey hTT hℱ,
   fun hF ↦ booleanUltrafilter_of_teichmullerTukey hTT hF⟩

/-! ### Concrete Non-Vacuity and Counterexample Witnesses for Section 4 -/

/-- Concrete maximal antichain witness in `Bool × Bool`: `{(true, false), (false, true)}`. -/
theorem maxAntichain_boolProd_witness :
    IsMaxAntichain (· ≤ ·) ({(true, false), (false, true)} : Set (Bool × Bool)) := by
  refine maximal_isAntichain_iff.mp ⟨?_, fun t ht hst ⟨x, y⟩ hxy ↦ ?_⟩
  · rintro ⟨_, _⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ⟨_, _⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hne ⟨h1, h2⟩
    · exact hne rfl
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact hne rfl
  · cases x <;> cases y
    · exact False.elim (ht hxy (hst (Or.inl rfl)) (by decide) ⟨Bool.false_le _, le_rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact False.elim (ht (hst (Or.inl rfl)) hxy (by decide) ⟨le_rfl, Bool.false_le _⟩)

/-- Concrete Boolean filter vs. ultrafilter witness on `Set (Fin 2)`. -/
theorem booleanFilter_not_ultrafilter_witness :
    IsBooleanFilter ({Set.univ} : Set (Set (Fin 2))) ∧
    ¬ IsBooleanUltrafilter ({Set.univ} : Set (Set (Fin 2))) ∧
    IsBooleanUltrafilter {s : Set (Fin 2) | (0 : Fin 2) ∈ s} :=
  ⟨⟨rfl, fun h ↦ (h ▸ trivial : (0 : Fin 2) ∈ (⊥ : Set (Fin 2))),
      by rintro _ _ rfl rfl; simp, by rintro _ b rfl hb; exact Set.eq_univ_of_univ_subset hb⟩,
    fun ⟨_, hultra⟩ ↦ (hultra {(0 : Fin 2)}).elim
      (fun h0 ↦ absurd (h0.symm ▸ trivial : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)))
        (by decide))
      (fun hc ↦ (hc.symm ▸ trivial : (0 : Fin 2) ∈ ({(0 : Fin 2)}ᶜ : Set (Fin 2))) rfl),
    ⟨trivial, fun h ↦ h, fun _ _ ha hb ↦ ⟨ha, hb⟩, fun _ _ ha hab ↦ hab ha⟩,
    fun s ↦ Classical.em ((0 : Fin 2) ∈ s)⟩

/-- Concrete non-vacuity witness for finite character of linear independence and Hamel basis
extension on `ℚ × ℚ`. -/
theorem linearIndepOn_ratProd_witness :
    IsOfFiniteCharacter {s : Set (ℚ × ℚ) | LinearIndepOn ℚ id s} ∧
    LinearIndepOn ℚ id ({((1 : ℚ), (0 : ℚ))} : Set (ℚ × ℚ)) :=
  ⟨isOfFiniteCharacter_linearIndepOn ℚ (ℚ × ℚ),
   (linearIndepOn_singleton_iff (R := ℚ) (v := id) (i := ((1 : ℚ), (0 : ℚ)))).mpr
     fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩

end Order.PlotkinKruskalTukey
