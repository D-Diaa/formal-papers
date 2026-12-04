/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.ChainComplete

/-!
# Markowsky's Chain Completion of a Partially Ordered Set

This module constructs Markowsky's chain completion (`Order.ChainCompletion`) of an arbitrary
partial order `P`, establishes its universal property with respect to chain-supremum-preserving maps
into chain-complete partial orders (`Order.ChainCompletion.lift`,
`Order.ChainCompletion.existsUnique_chainSupPreserving`), characterizes when elements of the
completion reduce to principal lower sets and $\omega$-chain ideals (`Order.HasChainClosedIdeals`),
constructs the explicit order isomorphism
`Order.chainCompletionRatIccOrderIsoRealIcc : Order.ChainCompletion ↥(Set.Icc (0 : ℚ) 1) ≃o`
`Set.Icc (0 : ℝ) 1`, and exhibits an explicit countable partial order (`Order.SplitSupChainPoset`)
witnessing the sharpness of `Order.HasChainClosedIdeals` for Markowsky's cofinality property. All
results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.chainClosure`: Markowsky's closure operator on `Set P` sending `A` to the smallest
  chain-supremum-closed lower set containing `A`.
- `Order.ChainSupPreserving`: predicate for maps between preorders preserving existing least upper
  bounds of nonempty chains.
- `Order.IsInChainCompletion`, `Order.ChainCompletion`, `Order.toChainCompletion`: inductively
  generated chain-closed lower sets, Markowsky's chain completion of a partial order `P`, and the
  canonical order embedding `P ↪o Order.ChainCompletion P`.
- `Order.ChainCompletion.lift`, `Order.ChainCompletion.orderIsoSelf`: universal
  chain-supremum-preserving extension to `Order.ChainCompletion P` and canonical isomorphism
  `Order.ChainCompletion P ≃o P` when `[Order.IsChainComplete P]`.
- `Order.HasChainClosedIdeals`: property that every monotone `ℕ`-sequence without least upper bound
  in `P` generates a chain-supremum-closed lower set.
- `Order.ratIccToRealIcc`, `Order.chainCompletionRatIccOrderIsoRealIcc`: canonical inclusion and
  explicit order isomorphism between `Order.ChainCompletion ↥(Set.Icc (0 : ℚ) 1)` and
  `Set.Icc (0 : ℝ) 1`.
- `Order.SplitSupChainPoset`, `Order.SplitSupChainPoset.Le`, `Order.SplitSupChainPoset.equivSum`:
  explicit countable poset witnessing the failure of `Order.HasChainClosedIdeals` and Markowsky's
  cofinality property.

## Main results

- `Order.isLowerSet_chainClosure`, `Order.chainSupClosed_chainClosure`,
  `Order.chainClosure_eq_self_iff`, `Order.chainClosure_Iic`,
  `Order.chainClosure_eq_Iic_of_isLUB`: closure API and principal evaluations of
  `Order.chainClosure`.
- `Order.ChainSupPreserving.monotone`, `Order.scottContinuous_iff_chainSupPreserving`: automatic
  monotonicity of chain-supremum-preserving maps and equivalence with `ScottContinuous` on
  chain-complete partial orders.
- `Order.ChainCompletion.isLUB_of_isChain`, `Order.ChainCompletion.instIsChainComplete`,
  `Order.ChainCompletion.instIsDirectedComplete`, `Order.isLUB_image_toChainCompletion_of_isLUB`:
  chain-completeness, directed-completeness, and join-preservation for `Order.ChainCompletion P`.
- `Order.ChainCompletion.existsUnique_chainSupPreserving`,
  `Order.isChainComplete_of_countable_of_omegaComplete`,
  `Order.isDirectedComplete_of_countable_of_omegaComplete`: universal property of
  `Order.ChainCompletion P` and countable $\omega$-completeness sufficiency.
- `Order.hasChainClosedIdeals_iff_forall_monotone_exists_le`,
  `Order.HasChainClosedIdeals.eq_toChainCompletion_or_exists_monotone`,
  `Order.HasChainClosedIdeals.exists_monotone_isLUB_toChainCompletion`: equivalence with
  Markowsky's cofinality property and countable structure theorem.
- `LinearOrder.hasChainClosedIdeals`, `Order.hasChainClosedIdeals_of_omegaComplete`,
  `Order.isChainComplete_of_wellFoundedGT`, `Order.hasChainClosedIdeals_of_wellFoundedGT`:
  sufficient conditions for `Order.HasChainClosedIdeals`.
- `Order.coe_chainCompletionRatIccOrderIsoRealIcc_toChainCompletion`,
  `Order.mem_chainCompletionRatIccOrderIsoRealIcc_symm_toSet_iff`: explicit evaluation and inverse
  cut formula for `Order.chainCompletionRatIccOrderIsoRealIcc`.
- `Order.not_hasChainClosedIdeals_splitSupChainPoset`,
  `Order.exists_monotone_not_exists_le_splitSupChainPoset`: sharpness counterexamples on
  `Order.SplitSupChainPoset`.

## References

- [G. Markowsky, *Chain-complete posets and directed sets with applications*][markowsky1976]
  (1976), Algebra Universalis **6**, 53–68, DOI `10.1007/bf02485815`.
- G. Markowsky and B. K. Rosen, *Bases for chain-complete posets*, IBM J. Res. Develop. **20**
  (1976), 138–147, DOI `10.1147/rd.202.0138`.
- [G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*][GierzEtAl1980] (1980), Springer-Verlag,
  DOI `10.1007/978-3-642-67678-9`, ISBN `3-540-10111-X`, `MR614752`.
- [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley]
  (2002), 2nd ed., Cambridge University Press, DOI `10.1017/cbo9780511809088`,
  ISBN `0-521-78451-4`, `MR1902334`.

## Tags

chain completion, Markowsky completion, chain-complete poset, Scott continuity, domain theory
-/

public section

open Set

namespace Order

/-! ### Markowsky's Chain-Closure Operator and Chain-Supremum-Preserving Maps -/

section ChainClosure

variable {P : Type*} [PartialOrder P]

/-- Markowsky's chain-closure operator on `Set P`, sending each subset `A : Set P` to the
intersection of all lower sets of `P` containing `A` that are closed under suprema of nonempty
chains (`Order.ChainSupClosed`). -/
@[expose]
def chainClosure : ClosureOperator (Set P) :=
  ClosureOperator.ofCompletePred (fun S : Set P ↦ IsLowerSet S ∧ ChainSupClosed S) fun 𝒮 h𝒮 ↦ by
    rw [Set.sInf_eq_sInter]
    exact ⟨isLowerSet_sInter fun S hS ↦ (h𝒮 S hS).1,
      fun _ hC hne hchain _ hu ↦ Set.mem_sInter.mpr fun S hS ↦
        (h𝒮 S hS).2 (fun _ hc ↦ Set.mem_sInter.mp (hC hc) S hS) hne hchain hu⟩

/-- For every `A : Set P`, `Order.chainClosure A` is a lower set. -/
theorem isLowerSet_chainClosure (A : Set P) : IsLowerSet (chainClosure A) :=
  (chainClosure.isClosed_closure A).1

/-- For every `A : Set P`, `Order.chainClosure A` is closed under suprema of nonempty chains. -/
theorem chainSupClosed_chainClosure (A : Set P) : ChainSupClosed (chainClosure A) :=
  (chainClosure.isClosed_closure A).2

/-- Extensiveness of `Order.chainClosure`: every subset is contained in its chain closure. -/
theorem subset_chainClosure (A : Set P) : A ⊆ chainClosure A := chainClosure.le_closure A

/-- Monotonicity of `Order.chainClosure`. -/
@[gcongr]
theorem chainClosure_mono {A B : Set P} (h : A ⊆ B) : chainClosure A ⊆ chainClosure B :=
  chainClosure.monotone h

/-- Minimality of `Order.chainClosure A` among chain-supremum-closed lower sets containing `A`. -/
theorem chainClosure_min {A S : Set P} (hAS : A ⊆ S) (hlow : IsLowerSet S)
    (hsup : ChainSupClosed S) : chainClosure A ⊆ S :=
  chainClosure.closure_min hAS ⟨hlow, hsup⟩

/-- A subset `S : Set P` is fixed by `Order.chainClosure` if and only if it is a lower set closed
under suprema of nonempty chains. -/
theorem chainClosure_eq_self_iff {S : Set P} :
    chainClosure S = S ↔ IsLowerSet S ∧ ChainSupClosed S :=
  chainClosure.isClosed_iff.symm

/-- Membership characterization of `Order.chainClosure A` via chain-closed lower supersets. -/
theorem mem_chainClosure_iff {A : Set P} {p : P} :
    p ∈ chainClosure A ↔ ∀ ⦃S : Set P⦄, A ⊆ S → IsLowerSet S → ChainSupClosed S → p ∈ S :=
  ⟨fun hp _ hAS hlow hsup ↦ chainClosure_min hAS hlow hsup hp,
    fun h ↦ h (subset_chainClosure A) (isLowerSet_chainClosure A) (chainSupClosed_chainClosure A)⟩

/-- Explicit intersection formula for `Order.chainClosure A`. -/
theorem chainClosure_eq_sInter (A : Set P) :
    chainClosure A = ⋂₀ {S : Set P | A ⊆ S ∧ IsLowerSet S ∧ ChainSupClosed S} := by
  ext p; simp only [mem_chainClosure_iff, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

@[simp]
theorem chainClosure_empty : chainClosure (∅ : Set P) = ∅ :=
  chainClosure_eq_self_iff.mpr ⟨isLowerSet_empty,
    fun _ hC hne _ _ _ ↦ False.elim (hne.ne_empty (Set.eq_empty_of_subset hC rfl))⟩

@[simp]
theorem chainClosure_univ : chainClosure (Set.univ : Set P) = Set.univ := chainClosure.closure_top

/-- Every principal lower set `Set.Iic p` is closed under suprema of nonempty chains. -/
theorem chainSupClosed_Iic (p : P) : ChainSupClosed (Set.Iic p) := fun _ hCp _ _ _ hu ↦ hu.2 hCp

/-- Every principal lower set `Set.Iic p` is fixed by `Order.chainClosure`. -/
@[simp]
theorem chainClosure_Iic (p : P) : chainClosure (Set.Iic p) = Set.Iic p :=
  chainClosure_eq_self_iff.mpr ⟨IsLowerSet.Iic p, chainSupClosed_Iic p⟩

/-- The chain closure of a singleton `{p}` is the principal lower set `Set.Iic p`. -/
@[simp]
theorem chainClosure_singleton (p : P) : chainClosure ({p} : Set P) = Set.Iic p :=
  Set.Subset.antisymm
    (chainClosure_min (Set.singleton_subset_iff.mpr le_rfl) (IsLowerSet.Iic p)
      (chainSupClosed_Iic p))
    (fun _ hq ↦ isLowerSet_chainClosure {p} hq (subset_chainClosure {p} rfl))

/-- If `C : Set P` is a nonempty chain with least upper bound `p`, its chain closure is the
principal lower set `Set.Iic p`. -/
theorem chainClosure_eq_Iic_of_isLUB {C : Set P} {p : P} (hne : C.Nonempty)
    (hchain : IsChain (· ≤ ·) C) (hlub : IsLUB C p) : chainClosure C = Set.Iic p := by
  refine Set.Subset.antisymm (chainClosure_min hlub.1 (IsLowerSet.Iic p) (chainSupClosed_Iic p)) ?_
  have hp : p ∈ chainClosure C :=
    chainSupClosed_chainClosure C (subset_chainClosure C) hne hchain hlub
  exact fun _ hq ↦ isLowerSet_chainClosure C hq hp

end ChainClosure

section ChainSupPreserving

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- A map `f : P → Q` between preorders is *chain-supremum-preserving* if for every nonempty chain
`C : Set P` and every least upper bound `u` of `C`, `f u` is a least upper bound of `f '' C`. -/
@[expose]
def ChainSupPreserving (f : P → Q) : Prop :=
  ∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → ∀ ⦃u : P⦄, IsLUB C u → IsLUB (f '' C) (f u)

/-- Unfolding equation for `Order.ChainSupPreserving`. -/
theorem chainSupPreserving_def (f : P → Q) :
    ChainSupPreserving f =
      (∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → ∀ ⦃u : P⦄,
        IsLUB C u → IsLUB (f '' C) (f u)) := rfl

@[grind =]
theorem chainSupPreserving_iff {f : P → Q} :
    ChainSupPreserving f ↔
      ∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → ∀ ⦃u : P⦄,
        IsLUB C u → IsLUB (f '' C) (f u) := Iff.rfl

/-- `Order.ChainSupPreserving` coincides with `ScottContinuousOn` on the family of chains in `P`. -/
theorem chainSupPreserving_iff_scottContinuousOn {f : P → Q} :
    ChainSupPreserving f ↔ ScottContinuousOn {C : Set P | IsChain (· ≤ ·) C} f :=
  ⟨fun hf _ hchain hne _ _ hu ↦ hf hne hchain hu,
    fun hf _ hne hchain _ hu ↦ hf hchain hne hchain.directedOn hu⟩

/-- Every Scott-continuous map is chain-supremum-preserving. -/
theorem ScottContinuous.chainSupPreserving {f : P → Q} (hf : ScottContinuous f) :
    ChainSupPreserving f :=
  fun _ hne hchain _ hu ↦ hf hne hchain.directedOn hu

/-- Every chain-supremum-preserving map between preorders is monotone. -/
theorem ChainSupPreserving.monotone {f : P → Q} (hf : ChainSupPreserving f) : Monotone f := by
  refine (chainSupPreserving_iff_scottContinuousOn.mp hf).monotone _ fun a b hab ↦ ?_
  rintro x (rfl | rfl) y (rfl | rfl) hne
  · exact absurd rfl hne
  · exact Or.inl hab
  · exact Or.inr hab
  · exact absurd rfl hne

/-- The identity map on a preorder is chain-supremum-preserving. -/
theorem ChainSupPreserving.id : ChainSupPreserving (id : P → P) :=
  fun _ _ _ _ hu ↦ by rw [Set.image_id, id_eq]; exact hu

/-- Composition of chain-supremum-preserving maps is chain-supremum-preserving. -/
theorem ChainSupPreserving.comp {g : Q → R} {f : P → Q} (hg : ChainSupPreserving g)
    (hf : ChainSupPreserving f) : ChainSupPreserving (g ∘ f) := by
  intro C hne hchain u hu
  have hchain_im : IsChain (· ≤ ·) (f '' C) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
    exact (hchain.total ha hb).imp (fun h ↦ hf.monotone h) (fun h ↦ hf.monotone h)
  simpa only [Set.image_image, Function.comp_apply] using
    hg (hne.image f) hchain_im (hf hne hchain hu)

/-- Under a chain-supremum-preserving map `f : P → Q`, every preimage `{p : P | f p ≤ q}` is a
lower set closed under suprema of nonempty chains. -/
theorem ChainSupPreserving.isLowerSet_and_chainSupClosed_preimage_Iic {f : P → Q}
    (hf : ChainSupPreserving f) (q : Q) :
    IsLowerSet {p : P | f p ≤ q} ∧ ChainSupClosed {p : P | f p ≤ q} :=
  ⟨fun _ _ hab ha ↦ (hf.monotone hab).trans ha,
    fun _ hC hne hchain _ hu ↦ (hf hne hchain hu).2 (by rintro _ ⟨c, hc, rfl⟩; exact hC hc)⟩

end ChainSupPreserving

/-- On chain-complete partial orders, Scott continuity is equivalent to chain-supremum
preservation. -/
theorem scottContinuous_iff_chainSupPreserving {P Q : Type*} [PartialOrder P] [IsChainComplete P]
    [PartialOrder Q] [IsChainComplete Q] {f : P → Q} :
    ScottContinuous f ↔ ChainSupPreserving f := by
  refine ⟨ScottContinuous.chainSupPreserving, fun hf D hne hdir u hu ↦ ?_⟩
  have hdcP : IsDirectedComplete P := isDirectedComplete_of_isChainComplete
  have hdcQ : IsDirectedComplete Q := isDirectedComplete_of_isChainComplete
  obtain ⟨v, hv⟩ := hdcQ.exists_isLUB (hne.image f) (hdir.mono_comp hf.monotone)
  have hv_le : v ≤ f u := hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hf.monotone (hu.1 hd))
  obtain ⟨hlow, hsup⟩ := hf.isLowerSet_and_chainSupClosed_preimage_Iic v
  have hfu_le : f u ≤ v :=
    ((dirSupClosed_iff_chainSupClosed hlow).mpr hsup) (fun d hd ↦ hv.1 ⟨d, hd, rfl⟩) hne hdir hu
  exact (le_antisymm hv_le hfu_le) ▸ hv

/-! ### Markowsky's Chain Completion and Universal Property -/

section ChainCompletion

/-- Predicate characterizing the subsets of a partial order `P` that belong to Markowsky's chain
completion: the smallest family of chain-supremum-closed lower sets containing all principal lower
sets `Set.Iic p` and closed under `Order.chainClosure` of unions of nonempty chains of sets. -/
@[expose]
def IsInChainCompletion {P : Type*} [PartialOrder P] (S : Set P) : Prop :=
  IsLowerSet S ∧ ChainSupClosed S ∧
    ∀ ⦃ℱ : Set (Set P)⦄,
      (∀ p : P, Set.Iic p ∈ ℱ) →
      (∀ ⦃𝒞 : Set (Set P)⦄, 𝒞 ⊆ ℱ → 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 →
        chainClosure (⋃ T ∈ 𝒞, T) ∈ ℱ) →
      S ∈ ℱ

/-- Unfolding equation for `Order.IsInChainCompletion`. -/
theorem isInChainCompletion_def {P : Type*} [PartialOrder P] (S : Set P) :
    IsInChainCompletion S =
      (IsLowerSet S ∧ ChainSupClosed S ∧
        ∀ ⦃ℱ : Set (Set P)⦄,
          (∀ p : P, Set.Iic p ∈ ℱ) →
          (∀ ⦃𝒞 : Set (Set P)⦄, 𝒞 ⊆ ℱ → 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 →
            chainClosure (⋃ T ∈ 𝒞, T) ∈ ℱ) →
          S ∈ ℱ) := rfl

@[grind =]
theorem isInChainCompletion_iff {P : Type*} [PartialOrder P] {S : Set P} :
    IsInChainCompletion S ↔
      IsLowerSet S ∧ ChainSupClosed S ∧
        ∀ ⦃ℱ : Set (Set P)⦄,
          (∀ p : P, Set.Iic p ∈ ℱ) →
          (∀ ⦃𝒞 : Set (Set P)⦄, 𝒞 ⊆ ℱ → 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 →
            chainClosure (⋃ T ∈ 𝒞, T) ∈ ℱ) →
          S ∈ ℱ := Iff.rfl

section IsInChainCompletionAPI

variable {P : Type*} [PartialOrder P]

/-- Every member of `Order.IsInChainCompletion` is a lower set. -/
theorem IsInChainCompletion.isLowerSet {S : Set P} (hS : IsInChainCompletion S) : IsLowerSet S :=
  hS.1

/-- Every member of `Order.IsInChainCompletion` is closed under suprema of nonempty chains. -/
theorem IsInChainCompletion.chainSupClosed {S : Set P} (hS : IsInChainCompletion S) :
    ChainSupClosed S := hS.2.1

/-- Every member of `Order.IsInChainCompletion` is fixed by `Order.chainClosure`. -/
theorem IsInChainCompletion.chainClosure_eq {S : Set P} (hS : IsInChainCompletion S) :
    chainClosure S = S := chainClosure_eq_self_iff.mpr ⟨hS.1, hS.2.1⟩

/-- Every principal lower set `Set.Iic p` belongs to Markowsky's chain completion. -/
theorem isInChainCompletion_Iic (p : P) : IsInChainCompletion (Set.Iic p) :=
  ⟨IsLowerSet.Iic p, chainSupClosed_Iic p, fun _ hIic _ ↦ hIic p⟩

/-- Markowsky's chain completion family is closed under `Order.chainClosure` of unions of nonempty
chains of sets. -/
theorem isInChainCompletion_chainClosure_biUnion {𝒞 : Set (Set P)}
    (h𝒞 : ∀ T ∈ 𝒞, IsInChainCompletion T) (hne : 𝒞.Nonempty) (hchain : IsChain (· ⊆ ·) 𝒞) :
    IsInChainCompletion (chainClosure (⋃ T ∈ 𝒞, T)) :=
  ⟨isLowerSet_chainClosure _, chainSupClosed_chainClosure _, fun _ hIic hstep ↦
    hstep (fun T hT ↦ (h𝒞 T hT).2.2 hIic hstep) hne hchain⟩

/-- Strengthened induction principle for `Order.IsInChainCompletion`. -/
theorem IsInChainCompletion.induction {motive : Set P → Prop}
    (hIic : ∀ p : P, motive (Set.Iic p))
    (hchain : ∀ ⦃𝒞 : Set (Set P)⦄,
      (∀ T ∈ 𝒞, IsInChainCompletion T ∧ motive T) →
      𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 → motive (chainClosure (⋃ T ∈ 𝒞, T)))
    {S : Set P} (hS : IsInChainCompletion S) : motive S :=
  (hS.2.2 (ℱ := {T : Set P | IsInChainCompletion T ∧ motive T})
    (fun p ↦ ⟨isInChainCompletion_Iic p, hIic p⟩) fun _ h𝒞 hne hch ↦
      ⟨isInChainCompletion_chainClosure_biUnion (fun _ hT ↦ (h𝒞 hT).1) hne hch,
        hchain h𝒞 hne hch⟩).2

/-- Every subset satisfying `Order.IsInChainCompletion` is nonempty. -/
theorem IsInChainCompletion.nonempty {S : Set P} (hS : IsInChainCompletion S) : S.Nonempty := by
  refine hS.induction (motive := Set.Nonempty) (fun p ↦ ⟨p, le_rfl⟩) fun _ h𝒞 ⟨T, hT⟩ _ ↦ ?_
  obtain ⟨x, hx⟩ := (h𝒞 T hT).2
  exact ⟨x, subset_chainClosure _ (Set.mem_biUnion hT hx)⟩

end IsInChainCompletionAPI

/-- Markowsky's chain completion of a partial order `P`, consisting of subsets `toSet : Set P`
satisfying `Order.IsInChainCompletion`, ordered by set inclusion. -/
@[ext]
structure ChainCompletion (P : Type*) [PartialOrder P] where
  /-- Underlying chain-supremum-closed lower set of `P`. -/
  toSet : Set P
  /-- Membership of `toSet` in the inductively generated chain completion family. -/
  isInChainCompletion : IsInChainCompletion toSet

section ChainCompletionBasic

variable {P : Type*} [PartialOrder P]

/-- Inclusion order on `Order.ChainCompletion P`. -/
instance ChainCompletion.instLE : LE (ChainCompletion P) := ⟨fun x y ↦ x.toSet ⊆ y.toSet⟩

/-- Partial order on `Order.ChainCompletion P` induced by inclusion of underlying sets. -/
instance ChainCompletion.instPartialOrder : PartialOrder (ChainCompletion P) :=
  PartialOrder.lift ChainCompletion.toSet (fun _ _ ↦ ChainCompletion.ext)

/-- Order relation in `Order.ChainCompletion P` coincides with subset inclusion of `toSet`. -/
theorem ChainCompletion.le_iff_toSet_subset {x y : ChainCompletion P} :
    x ≤ y ↔ x.toSet ⊆ y.toSet := Iff.rfl

@[simp, grind =]
theorem ChainCompletion.toSet_subset_toSet {x y : ChainCompletion P} :
    x.toSet ⊆ y.toSet ↔ x ≤ y := Iff.rfl

@[simp]
theorem ChainCompletion.toSet_inj {x y : ChainCompletion P} : x.toSet = y.toSet ↔ x = y :=
  ⟨ChainCompletion.ext, congrArg ChainCompletion.toSet⟩

/-- The underlying set of any element of `Order.ChainCompletion P` is a lower set. -/
theorem ChainCompletion.isLowerSet (x : ChainCompletion P) : IsLowerSet x.toSet :=
  x.isInChainCompletion.isLowerSet

/-- The underlying set of any element of `Order.ChainCompletion P` is `Order.ChainSupClosed`. -/
theorem ChainCompletion.chainSupClosed (x : ChainCompletion P) : ChainSupClosed x.toSet :=
  x.isInChainCompletion.chainSupClosed

@[simp]
theorem ChainCompletion.chainClosure_toSet (x : ChainCompletion P) :
    chainClosure x.toSet = x.toSet := x.isInChainCompletion.chainClosure_eq

/-- The underlying set of any element of `Order.ChainCompletion P` is nonempty. -/
theorem ChainCompletion.toSet_nonempty (x : ChainCompletion P) : x.toSet.Nonempty :=
  x.isInChainCompletion.nonempty

/-- Explicit least upper bound in `Order.ChainCompletion P` of any nonempty chain `𝒞`: its
underlying set is `Order.chainClosure (⋃ x ∈ 𝒞, x.toSet)`. -/
theorem ChainCompletion.isLUB_of_isChain {𝒞 : Set (ChainCompletion P)} (hne : 𝒞.Nonempty)
    (hchain : IsChain (· ≤ ·) 𝒞) :
    IsLUB 𝒞
      ⟨chainClosure (⋃ x ∈ 𝒞, x.toSet), by
        have hch_im : IsChain (· ⊆ ·) (ChainCompletion.toSet '' 𝒞) := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _; exact hchain.total hx hy
        simpa only [Set.biUnion_image] using isInChainCompletion_chainClosure_biUnion
          (by rintro _ ⟨x, _, rfl⟩; exact x.isInChainCompletion) (hne.image _) hch_im⟩ :=
  ⟨fun _ hx ↦ (Set.subset_biUnion_of_mem hx).trans (subset_chainClosure _),
    fun b hb ↦ chainClosure_min (Set.iUnion₂_subset fun _ hx ↦ hb hx) b.isLowerSet
      b.chainSupClosed⟩

/-- Markowsky's chain completion `Order.ChainCompletion P` is chain-complete. -/
instance ChainCompletion.instIsChainComplete : IsChainComplete (ChainCompletion P) where
  exists_isLUB _ hne hchain := ⟨_, ChainCompletion.isLUB_of_isChain hne hchain⟩

/-- By Markowsky's theorem (`Order.isDirectedComplete_of_isChainComplete`),
`Order.ChainCompletion P` is a directed-complete partial order. -/
instance ChainCompletion.instIsDirectedComplete : IsDirectedComplete (ChainCompletion P) :=
  isDirectedComplete_of_isChainComplete

@[simp]
theorem ChainCompletion.chainSup_toSet {𝒞 : Set (ChainCompletion P)} (hne : 𝒞.Nonempty)
    (hchain : IsChain (· ≤ ·) 𝒞) :
    (chainSup 𝒞 hne hchain).toSet = chainClosure (⋃ x ∈ 𝒞, x.toSet) :=
  congrArg ChainCompletion.toSet
    ((isLUB_chainSup hne hchain).unique (ChainCompletion.isLUB_of_isChain hne hchain))

/-- Canonical order embedding of a partial order `P` into its Markowsky chain completion, sending
each element `p` to the principal lower set `Set.Iic p`. -/
@[expose]
def toChainCompletion : P ↪o ChainCompletion P where
  toFun p := ⟨Set.Iic p, isInChainCompletion_Iic p⟩
  inj' p q h :=
    have hsub : Set.Iic p = Set.Iic q := congrArg ChainCompletion.toSet h
    le_antisymm (Set.Iic_subset_Iic.mp hsub.le) (Set.Iic_subset_Iic.mp hsub.ge)
  map_rel_iff' := Set.Iic_subset_Iic

@[simp, grind =]
theorem toChainCompletion_toSet (p : P) : (toChainCompletion p).toSet = Set.Iic p := rfl

@[simp, grind =]
theorem toChainCompletion_le_iff {p : P} {x : ChainCompletion P} :
    toChainCompletion p ≤ x ↔ p ∈ x.toSet :=
  ⟨fun h ↦ h le_rfl, fun hp _ hq ↦ x.isLowerSet hq hp⟩

/-- Upper-bound characterization against `Order.toChainCompletion p` in `Order.ChainCompletion P`.
-/
theorem le_toChainCompletion_iff {x : ChainCompletion P} {p : P} :
    x ≤ toChainCompletion p ↔ x.toSet ⊆ Set.Iic p := Iff.rfl

/-- When `P` is nonempty, `Order.ChainCompletion P` is nonempty. -/
instance ChainCompletion.instNonempty [Nonempty P] : Nonempty (ChainCompletion P) :=
  Nonempty.map toChainCompletion ‹Nonempty P›

/-- When `P` is nontrivial, `Order.ChainCompletion P` is nontrivial. -/
instance ChainCompletion.instNontrivial [Nontrivial P] : Nontrivial (ChainCompletion P) :=
  toChainCompletion.injective.nontrivial

/-- Join-density of `Order.toChainCompletion`: every `x : Order.ChainCompletion P` is the least
upper bound of `Order.toChainCompletion '' x.toSet`. -/
theorem isLUB_image_toChainCompletion_toSet (x : ChainCompletion P) :
    IsLUB (toChainCompletion '' x.toSet) x :=
  ⟨by rintro _ ⟨p, hp, rfl⟩; exact toChainCompletion_le_iff.mpr hp,
    fun _ hb p hp ↦ toChainCompletion_le_iff.mp (hb ⟨p, hp, rfl⟩)⟩

/-- `Order.toChainCompletion` preserves all existing least upper bounds of nonempty chains in
`P`. -/
theorem isLUB_image_toChainCompletion_of_isLUB {C : Set P} {q : P} (hne : C.Nonempty)
    (hchain : IsChain (· ≤ ·) C) (hlub : IsLUB C q) :
    IsLUB (toChainCompletion '' C) (toChainCompletion q) :=
  ⟨by rintro _ ⟨c, hc, rfl⟩; exact toChainCompletion.monotone (hlub.1 hc),
    fun x hx ↦ toChainCompletion_le_iff.mpr
      (x.chainSupClosed (fun c hc ↦ toChainCompletion_le_iff.mp (hx ⟨c, hc, rfl⟩)) hne hchain
        hlub)⟩

/-- The canonical embedding `Order.toChainCompletion` is chain-supremum-preserving. -/
theorem chainSupPreserving_toChainCompletion :
    ChainSupPreserving (toChainCompletion : P → ChainCompletion P) :=
  fun _ hne hchain _ hlub ↦ isLUB_image_toChainCompletion_of_isLUB hne hchain hlub

/-- `Order.toChainCompletion` preserves existing least upper bounds of monotone `ℕ`-sequences. -/
theorem isLUB_range_toChainCompletion_of_monotone {c : ℕ → P} {q : P} (hc : Monotone c)
    (hlub : IsLUB (Set.range c) q) :
    IsLUB (Set.range (toChainCompletion ∘ c)) (toChainCompletion q) := by
  simpa only [Set.range_comp] using
    isLUB_image_toChainCompletion_of_isLUB (Set.range_nonempty c) hc.isChain_range hlub

/-- Induction principle on `Order.ChainCompletion P` generated by `Order.toChainCompletion` and
suprema of nonempty chains. -/
theorem ChainCompletion.induction_on {motive : ChainCompletion P → Prop}
    (x : ChainCompletion P) (hIic : ∀ p : P, motive (toChainCompletion p))
    (hchain : ∀ ⦃𝒞 : Set (ChainCompletion P)⦄ (u : ChainCompletion P),
      (∀ y ∈ 𝒞, motive y) → 𝒞.Nonempty → IsChain (· ≤ ·) 𝒞 → IsLUB 𝒞 u → motive u) :
    motive x := by
  have h : ∀ ⦃S : Set P⦄, IsInChainCompletion S →
      ∀ hS : IsInChainCompletion S, motive ⟨S, hS⟩ := fun S hS₀ ↦
    hS₀.induction (motive := fun S ↦ ∀ hS : IsInChainCompletion S, motive ⟨S, hS⟩)
      (fun p _ ↦ hIic p) fun 𝒞 h𝒞 ⟨T₀, hT₀⟩ hch hS_cl ↦ by
        let 𝒞' : Set (ChainCompletion P) := {y : ChainCompletion P | y.toSet ∈ 𝒞}
        have hne' : 𝒞'.Nonempty := ⟨⟨T₀, (h𝒞 T₀ hT₀).1⟩, hT₀⟩
        have hch' : IsChain (· ≤ ·) 𝒞' := fun _ hy₁ _ hy₂ _ ↦ hch.total hy₁ hy₂
        have hbiU : (⋃ y ∈ 𝒞', y.toSet) = ⋃ T ∈ 𝒞, T := by
          ext p; simp only [Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨y, hy, hp⟩ ↦ ⟨y.toSet, hy, hp⟩,
            fun ⟨T, hT, hp⟩ ↦ ⟨⟨T, (h𝒞 T hT).1⟩, hT, hp⟩⟩
        refine hchain ⟨chainClosure (⋃ T ∈ 𝒞, T), hS_cl⟩ (fun y hy ↦ (h𝒞 y.toSet hy).2 y.2)
          hne' hch' ?_
        convert ChainCompletion.isLUB_of_isChain hne' hch' using 1
        apply ChainCompletion.ext; dsimp only; rw [hbiU]
  exact h x.isInChainCompletion x.isInChainCompletion

end ChainCompletionBasic

section UniversalProperty

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [IsChainComplete Q]

omit [IsChainComplete Q] in
private lemma ChainCompletion.toSet_subset_preimage_Iic_of_isLUB {f : P → Q}
    (hf : ChainSupPreserving f) {𝒞 : Set (ChainCompletion P)} (hne : 𝒞.Nonempty)
    (hchain : IsChain (· ≤ ·) 𝒞) {u : ChainCompletion P} (hlub : IsLUB 𝒞 u) {b : Q}
    (hb : ∀ x ∈ 𝒞, ∀ a ∈ x.toSet, f a ≤ b) :
    u.toSet ⊆ {a : P | f a ≤ b} := by
  have hu_eq : u.toSet = chainClosure (⋃ x ∈ 𝒞, x.toSet) :=
    congrArg ChainCompletion.toSet (hlub.unique (ChainCompletion.isLUB_of_isChain hne hchain))
  obtain ⟨hlow, hsup⟩ := hf.isLowerSet_and_chainSupClosed_preimage_Iic b
  rw [hu_eq]
  exact chainClosure_min (Set.iUnion₂_subset hb) hlow hsup

/-- For every chain-supremum-preserving map `f : P → Q` into a chain-complete partial order `Q`
and every `x : Order.ChainCompletion P`, `f '' x.toSet` admits a least upper bound in `Q`. -/
theorem ChainCompletion.exists_isLUB_image_toSet {f : P → Q} (hf : ChainSupPreserving f)
    (x : ChainCompletion P) : ∃ q : Q, IsLUB (f '' x.toSet) q := by
  classical
  refine x.induction_on (motive := fun y ↦ ∃ q : Q, IsLUB (f '' y.toSet) q)
    (fun p ↦ ⟨f p, by rintro _ ⟨a, ha, rfl⟩; exact hf.monotone ha, fun _ hb ↦ hb ⟨p, le_rfl, rfl⟩⟩)
    fun 𝒞 u ih hne hchain hlub ↦ ?_
  choose g hg using fun y : 𝒞 ↦ ih y.1 y.2
  have hg_mono : ∀ ⦃y₁ y₂ : 𝒞⦄, y₁.1 ≤ y₂.1 → g y₁ ≤ g y₂ := fun y₁ y₂ hle ↦
    (hg y₁).2 (by rintro _ ⟨a, ha, rfl⟩; exact (hg y₂).1 ⟨a, hle ha, rfl⟩)
  have ⟨y₀, hy₀⟩ := hne
  have hKne : (Set.range g).Nonempty := ⟨g ⟨y₀, hy₀⟩, ⟨y₀, hy₀⟩, rfl⟩
  have hKch : IsChain (· ≤ ·) (Set.range g) := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ _
    exact (hchain.total y₁.2 y₂.2).imp (fun h ↦ hg_mono h) (fun h ↦ hg_mono h)
  obtain ⟨q, hq⟩ := IsChainComplete.exists_isLUB hKne hKch
  have hsub : u.toSet ⊆ {a : P | f a ≤ q} :=
    ChainCompletion.toSet_subset_preimage_Iic_of_isLUB hf hne hchain hlub fun y hy a ha ↦
      ((hg ⟨y, hy⟩).1 ⟨a, ha, rfl⟩).trans (hq.1 ⟨⟨y, hy⟩, rfl⟩)
  refine ⟨q, ?_, fun b hb ↦ hq.2 ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hsub ha
  · rintro _ ⟨y, rfl⟩
    exact (hg y).2 (by rintro _ ⟨a, ha, rfl⟩; exact hb ⟨a, hlub.1 y.2 ha, rfl⟩)

/-- **Markowsky's Universal Lift**: unique chain-supremum-preserving extension of a
chain-supremum-preserving map `f : P → Q` to `Order.ChainCompletion P`. -/
@[expose]
noncomputable def ChainCompletion.lift (f : P → Q) (hf : ChainSupPreserving f)
    (x : ChainCompletion P) : Q :=
  (ChainCompletion.exists_isLUB_image_toSet hf x).choose

/-- `Order.ChainCompletion.lift f hf x` is the least upper bound of `f '' x.toSet` in `Q`. -/
theorem ChainCompletion.isLUB_lift {f : P → Q} (hf : ChainSupPreserving f)
    (x : ChainCompletion P) : IsLUB (f '' x.toSet) (ChainCompletion.lift f hf x) :=
  (ChainCompletion.exists_isLUB_image_toSet hf x).choose_spec

@[simp, grind =]
theorem ChainCompletion.lift_toChainCompletion {f : P → Q} (hf : ChainSupPreserving f) (p : P) :
    ChainCompletion.lift f hf (toChainCompletion p) = f p :=
  (ChainCompletion.isLUB_lift hf (toChainCompletion p)).unique
    ⟨by rintro _ ⟨a, ha, rfl⟩; exact hf.monotone ha, fun _ hb ↦ hb ⟨p, le_rfl, rfl⟩⟩

/-- `Order.ChainCompletion.lift f hf` is monotone. -/
theorem ChainCompletion.lift_monotone {f : P → Q} (hf : ChainSupPreserving f) :
    Monotone (ChainCompletion.lift f hf) := fun x y hxy ↦
  (ChainCompletion.isLUB_lift hf x).mono (ChainCompletion.isLUB_lift hf y) (Set.image_mono hxy)

/-- `Order.ChainCompletion.lift f hf` is chain-supremum-preserving. -/
theorem ChainCompletion.chainSupPreserving_lift {f : P → Q} (hf : ChainSupPreserving f) :
    ChainSupPreserving (ChainCompletion.lift f hf) := by
  intro 𝒞 hne hchain u hlub
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact ChainCompletion.lift_monotone hf (hlub.1 hx),
    fun b hb ↦ ?_⟩
  have hsub : u.toSet ⊆ {a : P | f a ≤ b} :=
    ChainCompletion.toSet_subset_preimage_Iic_of_isLUB hf hne hchain hlub fun x hx a ha ↦
      ((ChainCompletion.isLUB_lift hf x).1 ⟨a, ha, rfl⟩).trans (hb ⟨x, hx, rfl⟩)
  exact (ChainCompletion.isLUB_lift hf u).2 (by rintro _ ⟨a, ha, rfl⟩; exact hsub ha)

/-- `Order.ChainCompletion.lift f hf` is Scott continuous. -/
theorem ChainCompletion.scottContinuous_lift {f : P → Q} (hf : ChainSupPreserving f) :
    ScottContinuous (ChainCompletion.lift f hf) :=
  scottContinuous_iff_chainSupPreserving.mpr (ChainCompletion.chainSupPreserving_lift hf)

/-- Two chain-supremum-preserving maps from `Order.ChainCompletion P` into a partial order `R` that
agree on `Order.toChainCompletion` are equal. -/
theorem ChainCompletion.eq_of_chainSupPreserving {R : Type*} [PartialOrder R]
    {g₁ g₂ : ChainCompletion P → R} (hg₁ : ChainSupPreserving g₁) (hg₂ : ChainSupPreserving g₂)
    (heq : ∀ p : P, g₁ (toChainCompletion p) = g₂ (toChainCompletion p)) : g₁ = g₂ := by
  ext x
  refine x.induction_on (motive := fun y ↦ g₁ y = g₂ y) heq fun 𝒞 u ih hne hchain hlub ↦ ?_
  exact (hg₁ hne hchain hlub).unique (Set.image_congr ih ▸ hg₂ hne hchain hlub)

/-- Uniqueness clause of Markowsky's universal property for `Order.ChainCompletion.lift`. -/
theorem ChainCompletion.lift_unique {f : P → Q} (hf : ChainSupPreserving f)
    {g : ChainCompletion P → Q} (hg : ChainSupPreserving g)
    (heq : ∀ p : P, g (toChainCompletion p) = f p) : g = ChainCompletion.lift f hf :=
  ChainCompletion.eq_of_chainSupPreserving hg (ChainCompletion.chainSupPreserving_lift hf)
    fun p ↦ by rw [heq, ChainCompletion.lift_toChainCompletion]

/-- **Universal Property of Markowsky's Chain Completion**: every chain-supremum-preserving map
`f : P → Q` into a chain-complete partial order `Q` extends uniquely along
`Order.toChainCompletion` to a chain-supremum-preserving map `Order.ChainCompletion P → Q`. -/
theorem ChainCompletion.existsUnique_chainSupPreserving {f : P → Q} (hf : ChainSupPreserving f) :
    ∃! g : ChainCompletion P → Q,
      ChainSupPreserving g ∧ ∀ p : P, g (toChainCompletion p) = f p :=
  ⟨ChainCompletion.lift f hf,
    ⟨ChainCompletion.chainSupPreserving_lift hf, ChainCompletion.lift_toChainCompletion hf⟩,
    fun _ ⟨hg, heq⟩ ↦ ChainCompletion.lift_unique hf hg heq⟩

end UniversalProperty

section IdempotenceAndCountable

/-- If `P` is already chain-complete, `Order.ChainCompletion P` is canonically order-isomorphic to
`P`. -/
@[expose]
noncomputable def ChainCompletion.orderIsoSelf {P : Type*} [PartialOrder P] [IsChainComplete P] :
    ChainCompletion P ≃o P :=
  have hleft : Function.LeftInverse (toChainCompletion : P → ChainCompletion P)
      (ChainCompletion.lift id ChainSupPreserving.id) := fun x ↦
    congrFun (ChainCompletion.eq_of_chainSupPreserving
      (chainSupPreserving_toChainCompletion.comp
        (ChainCompletion.chainSupPreserving_lift ChainSupPreserving.id))
      ChainSupPreserving.id fun (p : P) ↦
        congrArg toChainCompletion (ChainCompletion.lift_toChainCompletion ChainSupPreserving.id p))
      x
  { toFun := ChainCompletion.lift id ChainSupPreserving.id
    invFun := toChainCompletion
    left_inv := hleft
    right_inv p := ChainCompletion.lift_toChainCompletion ChainSupPreserving.id p
    map_rel_iff' {x y} :=
      ⟨fun h ↦ hleft x ▸ hleft y ▸ toChainCompletion.monotone h,
        fun h ↦ ChainCompletion.lift_monotone ChainSupPreserving.id h⟩ }

@[simp]
theorem ChainCompletion.orderIsoSelf_toChainCompletion {P : Type*} [PartialOrder P]
    [IsChainComplete P] (p : P) : ChainCompletion.orderIsoSelf (toChainCompletion p) = p :=
  ChainCompletion.lift_toChainCompletion ChainSupPreserving.id p

@[simp]
theorem ChainCompletion.orderIsoSelf_symm_apply {P : Type*} [PartialOrder P] [IsChainComplete P]
    (p : P) : ChainCompletion.orderIsoSelf.symm p = toChainCompletion p := rfl

/-- Every countable preorder in which every monotone `ℕ`-sequence admits a least upper bound is
chain-complete. -/
theorem isChainComplete_of_countable_of_omegaComplete {P : Type*} [Preorder P] [Countable P]
    (hω : ∀ c : ℕ → P, Monotone c → ∃ u : P, IsLUB (Set.range c) u) :
    IsChainComplete P where
  exists_isLUB C hne hchain := by
    obtain ⟨c, hc_mono, hcC, hcof⟩ :=
      exists_monotone_cofinal_of_countable_directedOn hne hchain.directedOn (Set.to_countable C)
    obtain ⟨u, hu⟩ := hω c hc_mono
    refine ⟨u, fun x hx ↦ ?_, fun b hb ↦ hu.2 (by rintro _ ⟨n, rfl⟩; exact hb (hcC n))⟩
    obtain ⟨n, hxn⟩ := hcof x hx
    exact hxn.trans (hu.1 ⟨n, rfl⟩)

/-- Every countable partial order in which every monotone `ℕ`-sequence admits a least upper bound
is directed-complete. -/
theorem isDirectedComplete_of_countable_of_omegaComplete {P : Type*} [PartialOrder P]
    [Countable P] (hω : ∀ c : ℕ → P, Monotone c → ∃ u : P, IsLUB (Set.range c) u) :
    IsDirectedComplete P :=
  @isDirectedComplete_of_isChainComplete P _ (isChainComplete_of_countable_of_omegaComplete hω)

end IdempotenceAndCountable

end ChainCompletion

/-! ### Chain-Closed Directed Ideals, Countable Representation, `[0, 1]`, and Sharpness -/

section HasChainClosedIdeals

/-- A partial order `P` has *chain-closed ideals* if for every monotone sequence `c : ℕ → P`
admitting no least upper bound in `P`, the generated directed lower set `⋃ n : ℕ, Set.Iic (c n)` is
already closed under suprema of nonempty chains (`Order.ChainSupClosed`). -/
@[expose]
def HasChainClosedIdeals (P : Type*) [PartialOrder P] : Prop :=
  ∀ c : ℕ → P, Monotone c → (¬ ∃ u : P, IsLUB (Set.range c) u) →
    ChainSupClosed (⋃ n : ℕ, Set.Iic (c n))

/-- Unfolding equation for `Order.HasChainClosedIdeals`. -/
theorem hasChainClosedIdeals_def (P : Type*) [PartialOrder P] :
    HasChainClosedIdeals P =
      (∀ c : ℕ → P, Monotone c → (¬ ∃ u : P, IsLUB (Set.range c) u) →
        ChainSupClosed (⋃ n : ℕ, Set.Iic (c n))) := rfl

@[grind =]
theorem hasChainClosedIdeals_iff {P : Type*} [PartialOrder P] :
    HasChainClosedIdeals P ↔
      ∀ c : ℕ → P, Monotone c → (¬ ∃ u : P, IsLUB (Set.range c) u) →
        ChainSupClosed (⋃ n : ℕ, Set.Iic (c n)) := Iff.rfl

section IdealProperties

variable {P : Type*} [PartialOrder P]

private lemma biUnion_toSet_range_toChainCompletion (c : ℕ → P) :
    (⋃ x ∈ Set.range (toChainCompletion ∘ c), x.toSet) = ⋃ n : ℕ, Set.Iic (c n) := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_range, Function.comp_apply, exists_prop,
    exists_exists_eq_and, toChainCompletion_toSet]

/-- For a monotone sequence `c : ℕ → P` with supremum `q` of `Set.range (toChainCompletion ∘ c)` in
`Order.ChainCompletion P`, `q.toSet` is `Order.chainClosure (⋃ n : ℕ, Set.Iic (c n))`. -/
theorem toSet_eq_chainClosure_iUnion_Iic_of_isLUB_range {c : ℕ → P} {q : ChainCompletion P}
    (hc : Monotone c) (hq : IsLUB (Set.range (toChainCompletion ∘ c)) q) :
    q.toSet = chainClosure (⋃ n : ℕ, Set.Iic (c n)) := by
  have hchain : IsChain (· ≤ ·) (Set.range (toChainCompletion ∘ c)) :=
    (toChainCompletion.monotone.comp hc).isChain_range
  rw [congrArg ChainCompletion.toSet
    (hq.unique (ChainCompletion.isLUB_of_isChain (Set.range_nonempty _) hchain))]
  dsimp only
  rw [biUnion_toSet_range_toChainCompletion]

/-- For a monotone sequence `c : ℕ → P` with supremum `q` of `Set.range (toChainCompletion ∘ c)` in
`Order.ChainCompletion P`, `q` lies in `Set.range Order.toChainCompletion` if and only if
`Set.range c` admits a least upper bound in `P`. -/
theorem mem_range_toChainCompletion_iff_exists_isLUB {c : ℕ → P} {q : ChainCompletion P}
    (hc : Monotone c) (hq : IsLUB (Set.range (toChainCompletion ∘ c)) q) :
    q ∈ Set.range (toChainCompletion : P → ChainCompletion P) ↔
      ∃ u : P, IsLUB (Set.range c) u := by
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨u, (isLUB_range_toChainCompletion_of_monotone hc hu).unique hq⟩⟩
  rintro ⟨u, rfl⟩
  exact ⟨u, by rintro _ ⟨n, rfl⟩; exact toChainCompletion.le_iff_le.mp (hq.1 ⟨n, rfl⟩),
    fun _ hb ↦ toChainCompletion.le_iff_le.mp
      (hq.2 (by rintro _ ⟨n, rfl⟩; exact toChainCompletion.monotone (hb ⟨n, rfl⟩)))⟩

/-- Under `Order.HasChainClosedIdeals P`, if `c : ℕ → P` is monotone, `q` is the least upper bound
of `Set.range (toChainCompletion ∘ c)` in `Order.ChainCompletion P` with
`q ∉ Set.range toChainCompletion`, and `toChainCompletion r ≤ q`, then `∃ n : ℕ, r ≤ c n`. -/
theorem HasChainClosedIdeals.exists_le_of_isLUB_range_toChainCompletion_of_le
    (hP : HasChainClosedIdeals P) {c : ℕ → P} {q : ChainCompletion P} {r : P}
    (hc : Monotone c) (hq : IsLUB (Set.range (toChainCompletion ∘ c)) q)
    (hq_not : q ∉ Set.range (toChainCompletion : P → ChainCompletion P))
    (hr : toChainCompletion r ≤ q) : ∃ n : ℕ, r ≤ c n := by
  have hnolub : ¬ ∃ u : P, IsLUB (Set.range c) u :=
    fun h ↦ hq_not ((mem_range_toChainCompletion_iff_exists_isLUB hc hq).mpr h)
  have hcl : chainClosure (⋃ n : ℕ, Set.Iic (c n)) = ⋃ n : ℕ, Set.Iic (c n) :=
    chainClosure_eq_self_iff.mpr
      ⟨isLowerSet_iUnion fun n ↦ IsLowerSet.Iic (c n), hP c hc hnolub⟩
  have hmem : r ∈ ⋃ n : ℕ, Set.Iic (c n) := by
    rw [← hcl, ← toSet_eq_chainClosure_iUnion_Iic_of_isLUB_range hc hq]
    exact toChainCompletion_le_iff.mp hr
  exact Set.mem_iUnion.mp hmem

/-- **Markowsky's Cofinality Property (Property 5)**: under `Order.HasChainClosedIdeals P`, if
`c : ℕ → P` is monotone, `q` is the least upper bound of `Set.range (toChainCompletion ∘ c)` in
`Order.ChainCompletion P` with `q ∉ Set.range toChainCompletion`, and `toChainCompletion r < q`,
then `∃ n : ℕ, r ≤ c n`. -/
theorem HasChainClosedIdeals.exists_le_of_isLUB_range_toChainCompletion
    (hP : HasChainClosedIdeals P) {c : ℕ → P} {q : ChainCompletion P} {r : P}
    (hc : Monotone c) (hq : IsLUB (Set.range (toChainCompletion ∘ c)) q)
    (hq_not : q ∉ Set.range (toChainCompletion : P → ChainCompletion P))
    (hr : toChainCompletion r < q) : ∃ n : ℕ, r ≤ c n :=
  hP.exists_le_of_isLUB_range_toChainCompletion_of_le hc hq hq_not hr.le

/-- `Order.HasChainClosedIdeals P` holds if and only if Markowsky's cofinality property (Property 5)
holds on `P`. -/
theorem hasChainClosedIdeals_iff_forall_monotone_exists_le :
    HasChainClosedIdeals P ↔
      ∀ (c : ℕ → P) (q : ChainCompletion P) (r : P),
        Monotone c → IsLUB (Set.range (toChainCompletion ∘ c)) q →
        q ∉ Set.range (toChainCompletion : P → ChainCompletion P) →
        toChainCompletion r < q → ∃ n : ℕ, r ≤ c n := by
  refine ⟨fun hP c q r hc hq hq_not hr ↦
    hP.exists_le_of_isLUB_range_toChainCompletion hc hq hq_not hr, fun hprop c hc hnolub ↦ ?_⟩
  have hne : (Set.range (toChainCompletion ∘ c)).Nonempty := Set.range_nonempty _
  have hchain : IsChain (· ≤ ·) (Set.range (toChainCompletion ∘ c)) :=
    (toChainCompletion.monotone.comp hc).isChain_range
  let q := chainSup (Set.range (toChainCompletion ∘ c)) hne hchain
  have hq : IsLUB (Set.range (toChainCompletion ∘ c)) q := isLUB_chainSup hne hchain
  have hq_not : q ∉ Set.range (toChainCompletion : P → ChainCompletion P) :=
    fun hmem ↦ hnolub ((mem_range_toChainCompletion_iff_exists_isLUB hc hq).mp hmem)
  have hq_set : q.toSet = ⋃ n : ℕ, Set.Iic (c n) := by
    refine Set.Subset.antisymm (fun r hr ↦ ?_) ?_
    · obtain ⟨n, hrn⟩ := hprop c q r hc hq hq_not
        (lt_of_le_of_ne (toChainCompletion_le_iff.mpr hr) fun heq ↦ hq_not ⟨r, heq⟩)
      exact Set.mem_iUnion.mpr ⟨n, hrn⟩
    · rw [toSet_eq_chainClosure_iUnion_Iic_of_isLUB_range hc hq]
      exact subset_chainClosure _
  exact hq_set ▸ q.chainSupClosed

private theorem isInChainCompletion_eq_Iic_or_exists_monotone_iUnion [Countable P]
    (hP : HasChainClosedIdeals P) {S : Set P} (hS : IsInChainCompletion S) :
    (∃ p : P, S = Set.Iic p) ∨
      ∃ c : ℕ → P, Monotone c ∧ (¬ ∃ u : P, IsLUB (Set.range c) u) ∧
        S = ⋃ n : ℕ, Set.Iic (c n) := by
  refine hS.induction
    (motive := fun T ↦ (∃ p : P, T = Set.Iic p) ∨
      ∃ c : ℕ → P, Monotone c ∧ (¬ ∃ u : P, IsLUB (Set.range c) u) ∧
        T = ⋃ n : ℕ, Set.Iic (c n))
    (fun p ↦ Or.inl ⟨p, rfl⟩) fun 𝒞 ih ⟨T₀, hT₀⟩ hchain ↦ ?_
  -- Step 1: every `T ∈ 𝒞` is a nonempty directed lower set, so `D := ⋃ T ∈ 𝒞, T` is too.
  have hdir_mem : ∀ T ∈ 𝒞, T.Nonempty ∧ IsLowerSet T ∧ DirectedOn (· ≤ ·) T := by
    intro T hT
    rcases (ih T hT).2 with ⟨p, rfl⟩ | ⟨c, hc_mono, _, rfl⟩
    · exact ⟨⟨p, le_rfl⟩, IsLowerSet.Iic p, fun a ha b hb ↦ ⟨p, le_rfl, ha, hb⟩⟩
    · refine ⟨⟨c 0, Set.mem_iUnion.mpr ⟨0, le_rfl⟩⟩,
        isLowerSet_iUnion fun n ↦ IsLowerSet.Iic (c n), fun a ha b hb ↦ ?_⟩
      obtain ⟨m, ham⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n, hbn⟩ := Set.mem_iUnion.mp hb
      exact ⟨c (max m n), Set.mem_iUnion.mpr ⟨max m n, le_rfl⟩,
        ham.trans (hc_mono (le_max_left m n)), hbn.trans (hc_mono (le_max_right m n))⟩
  let D : Set P := ⋃ T ∈ 𝒞, T
  obtain ⟨p₀, hp₀⟩ := (hdir_mem T₀ hT₀).1
  have hD_low : IsLowerSet D := isLowerSet_iUnion₂ fun T hT ↦ (hdir_mem T hT).2.1
  have hD_dir : DirectedOn (· ≤ ·) D := by
    intro a ha b hb
    obtain ⟨T₁, hT₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
    obtain ⟨T₂, hT₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
    rcases hchain.total hT₁ hT₂ with h₁₂ | h₂₁
    · obtain ⟨z, hz, haz, hbz⟩ := (hdir_mem T₂ hT₂).2.2 a (h₁₂ ha₁) b hb₂
      exact ⟨z, Set.mem_biUnion hT₂ hz, haz, hbz⟩
    · obtain ⟨z, hz, haz, hbz⟩ := (hdir_mem T₁ hT₁).2.2 a ha₁ b (h₂₁ hb₂)
      exact ⟨z, Set.mem_biUnion hT₁ hz, haz, hbz⟩
  -- Step 2: extract a cofinal monotone sequence `(d n)` generating `D`.
  obtain ⟨d, hd_mono, hdD, hdcof⟩ := exists_monotone_cofinal_of_countable_directedOn
    ⟨p₀, Set.mem_biUnion hT₀ hp₀⟩ hD_dir (Set.to_countable D)
  have hD_eq : (⋃ T ∈ 𝒞, T) = ⋃ n : ℕ, Set.Iic (d n) := by
    refine Set.Subset.antisymm (fun a ha ↦ ?_) (Set.iUnion_subset fun n _ ha ↦ hD_low ha (hdD n))
    obtain ⟨n, han⟩ := hdcof a ha
    exact Set.mem_iUnion.mpr ⟨n, han⟩
  -- Step 3: split on whether `Set.range d` has a least upper bound in `P`.
  by_cases hlub : ∃ u : P, IsLUB (Set.range d) u
  · obtain ⟨u, hu⟩ := hlub
    refine Or.inl ⟨u, Set.Subset.antisymm ?_ ?_⟩
    · refine chainClosure_min ?_ (IsLowerSet.Iic u) (chainSupClosed_Iic u)
      rw [hD_eq]
      exact Set.iUnion_subset fun n _ ha ↦ ha.trans (hu.1 ⟨n, rfl⟩)
    · rw [← chainClosure_eq_Iic_of_isLUB (Set.range_nonempty d) hd_mono.isChain_range hu]
      exact chainClosure_mono (by rintro _ ⟨n, rfl⟩; exact hdD n)
  · refine Or.inr ⟨d, hd_mono, hlub, ?_⟩
    rw [hD_eq]
    exact chainClosure_eq_self_iff.mpr
      ⟨isLowerSet_iUnion fun n ↦ IsLowerSet.Iic (d n), hP d hd_mono hlub⟩

/-- **Countable Structure Theorem for Markowsky's Chain Completion**: when `[Countable P]` and
`Order.HasChainClosedIdeals P`, every element `x : Order.ChainCompletion P` either equals
`Order.toChainCompletion p` for a unique `p : P`, or lies outside `Set.range toChainCompletion`
and equals `⋃ n : ℕ, Set.Iic (c n)` (the least upper bound of `n ↦ Order.toChainCompletion (c n)`)
for a monotone sequence `c : ℕ → P` admitting no least upper bound in `P`. -/
theorem HasChainClosedIdeals.eq_toChainCompletion_or_exists_monotone [Countable P]
    (hP : HasChainClosedIdeals P) (x : ChainCompletion P) :
    (∃! p : P, x = toChainCompletion p) ∨
      (x ∉ Set.range (toChainCompletion : P → ChainCompletion P) ∧
        ∃ c : ℕ → P, Monotone c ∧ (¬ ∃ u : P, IsLUB (Set.range c) u) ∧
          x.toSet = (⋃ n : ℕ, Set.Iic (c n)) ∧
          IsLUB (Set.range (toChainCompletion ∘ c)) x) := by
  rcases isInChainCompletion_eq_Iic_or_exists_monotone_iUnion hP x.isInChainCompletion with
    ⟨p, hp⟩ | ⟨c, hc_mono, hnolub, hx_set⟩
  · exact Or.inl ⟨p, ChainCompletion.ext hp,
      fun q hq ↦ toChainCompletion.injective (hq.symm.trans (ChainCompletion.ext hp))⟩
  · have hch : IsChain (· ≤ ·) (Set.range (toChainCompletion ∘ c)) :=
      (toChainCompletion.monotone.comp hc_mono).isChain_range
    have hlub_x : IsLUB (Set.range (toChainCompletion ∘ c)) x := by
      convert ChainCompletion.isLUB_of_isChain (Set.range_nonempty _) hch using 1
      apply ChainCompletion.ext
      dsimp only
      rw [hx_set, ← chainClosure_eq_self_iff.mpr
        ⟨isLowerSet_iUnion fun n ↦ IsLowerSet.Iic (c n), hP c hc_mono hnolub⟩,
        biUnion_toSet_range_toChainCompletion]
    exact Or.inr
      ⟨fun hmem ↦ hnolub ((mem_range_toChainCompletion_iff_exists_isLUB hc_mono hlub_x).mp hmem),
        c, hc_mono, hnolub, hx_set, hlub_x⟩

/-- Under `[Countable P]` and `Order.HasChainClosedIdeals P`, every element of
`Order.ChainCompletion P` is the least upper bound of a monotone sequence in the image of
`Order.toChainCompletion`. -/
theorem HasChainClosedIdeals.exists_monotone_isLUB_toChainCompletion [Countable P]
    (hP : HasChainClosedIdeals P) (x : ChainCompletion P) :
    ∃ c : ℕ → P, Monotone c ∧ IsLUB (Set.range (toChainCompletion ∘ c)) x := by
  rcases hP.eq_toChainCompletion_or_exists_monotone x with ⟨p, rfl, _⟩ | ⟨_, c, hc_mono, _, _, hlub⟩
  · exact ⟨fun _ ↦ p, monotone_const, isLUB_range_toChainCompletion_of_monotone monotone_const
      ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun _ hb ↦ hb ⟨0, rfl⟩⟩⟩
  · exact ⟨c, hc_mono, hlub⟩

end IdealProperties
end HasChainClosedIdeals
end Order

namespace LinearOrder

/-- Every linear order unconditionally satisfies `Order.HasChainClosedIdeals`. -/
theorem hasChainClosedIdeals {P : Type*} [LinearOrder P] :
    Order.HasChainClosedIdeals P := by
  intro c _ hnolub C hCD _ _ b hb
  by_contra hb_not
  have hub_c : b ∈ upperBounds (Set.range c) := by
    rintro _ ⟨n, rfl⟩
    exact le_of_not_ge fun hbc ↦ hb_not (Set.mem_iUnion.mpr ⟨n, hbc⟩)
  refine hnolub ⟨b, hub_c, fun u hu ↦ hb.2 fun x hxC ↦ ?_⟩
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hCD hxC)
  exact hxn.trans (hu ⟨n, rfl⟩)

end LinearOrder

namespace Order
section HasChainClosedIdeals
section SufficientConditions

/-- Every partial order in which every monotone `ℕ`-sequence admits a least upper bound satisfies
`Order.HasChainClosedIdeals`. -/
theorem hasChainClosedIdeals_of_omegaComplete {P : Type*} [PartialOrder P]
    (hω : ∀ c : ℕ → P, Monotone c → ∃ u : P, IsLUB (Set.range c) u) :
    HasChainClosedIdeals P :=
  fun c hc hnolub ↦ False.elim (hnolub (hω c hc))

/-- Every partial order with well-founded strict greater-than relation (`[WellFoundedGT P]`, the
ascending chain condition) is chain-complete. -/
theorem isChainComplete_of_wellFoundedGT {P : Type*} [PartialOrder P] [WellFoundedGT P] :
    IsChainComplete P where
  exists_isLUB C hne hchain := by
    obtain ⟨m, hmC, hmax⟩ := (wellFounded_gt (α := P)).has_min C hne
    refine ⟨m, fun x hxC ↦ ?_, fun _ hb ↦ hb hmC⟩
    exact (hchain.total hxC hmC).elim id fun hmx ↦ (eq_of_le_of_not_lt hmx (hmax x hxC)).symm.le

/-- Every partial order satisfying `[WellFoundedGT P]` satisfies `Order.HasChainClosedIdeals`. -/
theorem hasChainClosedIdeals_of_wellFoundedGT {P : Type*} [PartialOrder P] [WellFoundedGT P] :
    HasChainClosedIdeals P :=
  have hcc : IsChainComplete P := isChainComplete_of_wellFoundedGT (P := P)
  hasChainClosedIdeals_of_omegaComplete fun c hc ↦
    @IsChainComplete.exists_isLUB P _ hcc _ (Set.range_nonempty c) hc.isChain_range

end SufficientConditions

/-! ### Explicit Completion of `Set.Icc (0 : ℚ) 1` as `Set.Icc (0 : ℝ) 1` -/

section RatUnitInterval

/-- Canonical order-preserving inclusion `Set.Icc (0 : ℚ) 1 → Set.Icc (0 : ℝ) 1`. -/
@[expose]
def ratIccToRealIcc (q : Set.Icc (0 : ℚ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(q.1 : ℝ), ⟨Rat.cast_nonneg.mpr q.2.1, by exact_mod_cast q.2.2⟩⟩

@[simp]
theorem ratIccToRealIcc_le_iff {q : Set.Icc (0 : ℚ) 1} {r : Set.Icc (0 : ℝ) 1} :
    ratIccToRealIcc q ≤ r ↔ (q.1 : ℝ) ≤ r.1 := Subtype.mk_le_mk

private lemma exists_ratIcc_btwn {a b : Set.Icc (0 : ℝ) 1} (hab : a < b) :
    ∃ q : Set.Icc (0 : ℚ) 1, a < ratIccToRealIcc q ∧ ratIccToRealIcc q < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hab)
  have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (a.2.1.trans haq.le)
  have hq1 : q ≤ 1 := by
    have hb1 : b.1 ≤ ((1 : ℚ) : ℝ) := by simpa only [Rat.cast_one] using b.2.2
    exact Rat.cast_le.mp (hqb.le.trans hb1)
  exact ⟨⟨q, ⟨hq0, hq1⟩⟩, haq, hqb⟩

/-- The canonical inclusion `Set.Icc (0 : ℚ) 1 → Set.Icc (0 : ℝ) 1` is
chain-supremum-preserving. -/
theorem chainSupPreserving_ratIccToRealIcc : ChainSupPreserving ratIccToRealIcc := by
  intro C _ _ u hu
  refine ⟨by rintro _ ⟨c, hc, rfl⟩; exact Subtype.mk_le_mk.mpr (Rat.cast_le.mpr (hu.1 hc)),
    fun r hr ↦ ?_⟩
  by_contra hnot
  obtain ⟨q, hrq, hqu⟩ := exists_ratIcc_btwn (lt_of_not_ge hnot)
  have hub_q : q ∈ upperBounds C := fun c hc ↦
    Subtype.mk_le_mk.mpr (Rat.cast_le.mp
      ((Subtype.coe_le_coe.mpr (hr ⟨c, hc, rfl⟩)).trans hrq.le))
  exact (not_le_of_gt hqu) (Rat.cast_le.mpr (Subtype.coe_le_coe.mpr (hu.2 hub_q)))

/-- Every Dedekind lower cut `{q : Set.Icc (0 : ℚ) 1 | (q : ℝ) ≤ r}` belongs to Markowsky's chain
completion of `Set.Icc (0 : ℚ) 1`. -/
theorem isInChainCompletion_ratIccCut (r : Set.Icc (0 : ℝ) 1) :
    IsInChainCompletion {q : Set.Icc (0 : ℚ) 1 | ratIccToRealIcc q ≤ r} := by
  let S : Set (Set.Icc (0 : ℚ) 1) := {q | ratIccToRealIcc q ≤ r}
  have h0 : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℚ) 1) ∈ S := by
    rw [Set.mem_ofPred_eq, ratIccToRealIcc_le_iff]
    simpa only [Rat.cast_zero] using r.2.1
  obtain ⟨hlow, hsup⟩ :=
    chainSupPreserving_ratIccToRealIcc.isLowerSet_and_chainSupClosed_preimage_Iic r
  have hbiU : (⋃ T ∈ Set.Iic '' S, T) = S :=
    Set.Subset.antisymm (Set.iUnion₂_subset (by rintro _ ⟨a, haS, rfl⟩ _ hqa; exact hlow hqa haS))
      fun q hq ↦ Set.mem_biUnion ⟨q, hq, rfl⟩ (Set.mem_Iic.mpr le_rfl)
  have hch : IsChain (· ⊆ ·) (Set.Iic '' S) := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _
    exact (le_total a b).imp (fun h ↦ Set.Iic_subset_Iic.mpr h) (fun h ↦ Set.Iic_subset_Iic.mpr h)
  have hne_im : (Set.Iic '' S).Nonempty := ⟨Set.Iic _, ⟨_, h0, rfl⟩⟩
  have hmem := isInChainCompletion_chainClosure_biUnion
    (by rintro _ ⟨a, _, rfl⟩; exact isInChainCompletion_Iic a) hne_im hch
  rwa [hbiU, chainClosure_eq_self_iff.mpr ⟨hlow, hsup⟩] at hmem

/-- Explicit order isomorphism between Markowsky's chain completion of the rational unit interval
`Set.Icc (0 : ℚ) 1` and the real unit interval `Set.Icc (0 : ℝ) 1`. -/
@[expose]
noncomputable def chainCompletionRatIccOrderIsoRealIcc :
    ChainCompletion ↥(Set.Icc (0 : ℚ) 1) ≃o Set.Icc (0 : ℝ) 1 :=
  let toF : ChainCompletion ↥(Set.Icc (0 : ℚ) 1) → Set.Icc (0 : ℝ) 1 :=
    ChainCompletion.lift ratIccToRealIcc chainSupPreserving_ratIccToRealIcc
  let invF : Set.Icc (0 : ℝ) 1 → ChainCompletion ↥(Set.Icc (0 : ℚ) 1) :=
    fun r ↦ ⟨{q | ratIccToRealIcc q ≤ r}, isInChainCompletion_ratIccCut r⟩
  have hleft : Function.LeftInverse invF toF := fun x ↦ by
    apply ChainCompletion.ext; ext q
    change ratIccToRealIcc q ≤ toF x ↔ q ∈ x.toSet
    refine ⟨fun hq ↦ ?_, fun hq ↦ (ChainCompletion.isLUB_lift
      chainSupPreserving_ratIccToRealIcc x).1 ⟨q, hq, rfl⟩⟩
    by_contra hq_not
    have hlub_q : IsLUB x.toSet q :=
      ⟨fun a ha ↦ le_of_not_ge fun hqa ↦ hq_not (x.isLowerSet hqa ha), fun u hu ↦ by
        have hle_u : toF x ≤ ratIccToRealIcc u :=
          (ChainCompletion.isLUB_lift chainSupPreserving_ratIccToRealIcc x).2 (by
            rintro _ ⟨a, ha, rfl⟩; exact chainSupPreserving_ratIccToRealIcc.monotone (hu ha))
        exact Subtype.mk_le_mk.mpr (Rat.cast_le.mp (Subtype.coe_le_coe.mpr (hq.trans hle_u)))⟩
    exact hq_not (x.chainSupClosed Subset.rfl x.toSet_nonempty
      (fun a _ b _ _ ↦ le_total a b) hlub_q)
  have hright : Function.RightInverse invF toF := fun r ↦ by
    change ChainCompletion.lift ratIccToRealIcc chainSupPreserving_ratIccToRealIcc (invF r) = r
    refine (ChainCompletion.isLUB_lift chainSupPreserving_ratIccToRealIcc (invF r)).unique
      ⟨by rintro _ ⟨q, hq, rfl⟩; exact hq, fun b hb ↦ ?_⟩
    by_contra hnot
    obtain ⟨q, hbq, hqr⟩ := exists_rat_btwn (lt_of_not_ge (Subtype.coe_le_coe.not.mpr hnot))
    have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (b.2.1.trans hbq.le)
    have hq1 : q ≤ 1 := by
      have hr1 : r.1 ≤ ((1 : ℚ) : ℝ) := by simpa only [Rat.cast_one] using r.2.2
      exact Rat.cast_le.mp (hqr.le.trans hr1)
    have hqr' : ratIccToRealIcc ⟨q, ⟨hq0, hq1⟩⟩ ≤ r := ratIccToRealIcc_le_iff.mpr hqr.le
    exact (not_le_of_gt hbq) (Subtype.coe_le_coe.mpr (hb ⟨⟨q, ⟨hq0, hq1⟩⟩, hqr', rfl⟩))
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := hright
    map_rel_iff' {x y} :=
      ⟨fun h ↦ by
          have hinv : invF (toF x) ≤ invF (toF y) := fun q hq ↦
            show ratIccToRealIcc q ≤ toF y from (hq : ratIccToRealIcc q ≤ toF x).trans h
          rwa [hleft x, hleft y] at hinv,
        fun h ↦ ChainCompletion.lift_monotone chainSupPreserving_ratIccToRealIcc h⟩ }

@[simp]
theorem coe_chainCompletionRatIccOrderIsoRealIcc_toChainCompletion (q : Set.Icc (0 : ℚ) 1) :
    (chainCompletionRatIccOrderIsoRealIcc (toChainCompletion q)).1 = (q.1 : ℝ) :=
  congrArg Subtype.val
    (ChainCompletion.lift_toChainCompletion chainSupPreserving_ratIccToRealIcc q)

@[simp]
theorem mem_chainCompletionRatIccOrderIsoRealIcc_symm_toSet_iff (r : Set.Icc (0 : ℝ) 1)
    (q : Set.Icc (0 : ℚ) 1) :
    q ∈ (chainCompletionRatIccOrderIsoRealIcc.symm r).toSet ↔ (q.1 : ℝ) ≤ r.1 :=
  ratIccToRealIcc_le_iff

end RatUnitInterval

/-! ### Sharpness Counterexample: `Order.SplitSupChainPoset` -/

section Counterexample

/-- Explicit countable partial order witnessing the sharpness of `Order.HasChainClosedIdeals` for
Markowsky's cofinality property: two monotone `ℕ`-chains `a 0 < a 1 < ⋯` and `p 0 < p 1 < ⋯` with
`a i ≤ p j` for `i ≤ j`, together with the least upper bound `b` of `{a n | n : ℕ}` incomparable
with every `p j`. -/
inductive SplitSupChainPoset : Type
  /-- Lower `ℕ`-indexed chain. -/
  | a : ℕ → SplitSupChainPoset
  /-- Least upper bound of `Set.range a`, incomparable with `p`. -/
  | b : SplitSupChainPoset
  /-- Upper `ℕ`-indexed chain without upper bound. -/
  | p : ℕ → SplitSupChainPoset
  deriving DecidableEq

/-- Explicit order relation on `Order.SplitSupChainPoset`. -/
@[expose]
def SplitSupChainPoset.Le : SplitSupChainPoset → SplitSupChainPoset → Prop
  | .a i, .a j => i ≤ j
  | .a _, .b => True
  | .a i, .p j => i ≤ j
  | .b, .b => True
  | .p i, .p j => i ≤ j
  | _, _ => False

/-- Partial order structure on `Order.SplitSupChainPoset`. -/
instance SplitSupChainPoset.instPartialOrder : PartialOrder SplitSupChainPoset where
  le := SplitSupChainPoset.Le
  le_refl x := by cases x <;> simp [SplitSupChainPoset.Le]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [SplitSupChainPoset.Le] at hxy hyz ⊢
    all_goals omega
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;>
      simp only [SplitSupChainPoset.Le, SplitSupChainPoset.a.injEq,
        SplitSupChainPoset.p.injEq] at hxy hyx ⊢
    all_goals omega

/-- Equivalence between `Order.SplitSupChainPoset` and `ℕ ⊕ Unit ⊕ ℕ`. -/
@[expose]
def SplitSupChainPoset.equivSum : SplitSupChainPoset ≃ ℕ ⊕ Unit ⊕ ℕ where
  toFun | .a n => Sum.inl n | .b => Sum.inr (Sum.inl ()) | .p n => Sum.inr (Sum.inr n)
  invFun | Sum.inl n => .a n | Sum.inr (Sum.inl ()) => .b | Sum.inr (Sum.inr n) => .p n
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with n | ⟨⟨⟩⟩ | n <;> rfl

/-- `Order.SplitSupChainPoset` is countable. -/
instance SplitSupChainPoset.instCountable : Countable SplitSupChainPoset :=
  SplitSupChainPoset.equivSum.countable_iff.mpr inferInstance

/-- `Order.SplitSupChainPoset` is nontrivial. -/
instance SplitSupChainPoset.instNontrivial : Nontrivial SplitSupChainPoset :=
  ⟨⟨.a 0, .b, by decide⟩⟩

/-- The sequence `SplitSupChainPoset.a` is monotone. -/
theorem SplitSupChainPoset.monotone_a : Monotone SplitSupChainPoset.a := fun _ _ hij ↦ hij

/-- The sequence `SplitSupChainPoset.p` is monotone. -/
theorem SplitSupChainPoset.monotone_p : Monotone SplitSupChainPoset.p := fun _ _ hij ↦ hij

/-- `SplitSupChainPoset.b` is the least upper bound of `Set.range SplitSupChainPoset.a`. -/
theorem SplitSupChainPoset.isLUB_range_a :
    IsLUB (Set.range SplitSupChainPoset.a) SplitSupChainPoset.b := by
  refine ⟨by rintro _ ⟨n, rfl⟩; trivial, fun u hu ↦ ?_⟩
  cases u with
  | a k | p k => have hk : k + 1 ≤ k := hu ⟨k + 1, rfl⟩; omega
  | b => trivial

/-- `Set.range SplitSupChainPoset.p` admits no least upper bound in `Order.SplitSupChainPoset`. -/
theorem SplitSupChainPoset.not_exists_isLUB_range_p :
    ¬ ∃ u : SplitSupChainPoset, IsLUB (Set.range SplitSupChainPoset.p) u := by
  rintro ⟨u, hu, _⟩
  cases u with
  | a _ | b => exact hu ⟨0, rfl⟩
  | p k => have hk : k + 1 ≤ k := hu ⟨k + 1, rfl⟩; omega

@[simp]
theorem SplitSupChainPoset.a_le_p_iff {i j : ℕ} :
    SplitSupChainPoset.a i ≤ SplitSupChainPoset.p j ↔ i ≤ j := Iff.rfl

/-- `Order.SplitSupChainPoset` is a countable partial order failing `Order.HasChainClosedIdeals`. -/
theorem not_hasChainClosedIdeals_splitSupChainPoset :
    ¬ HasChainClosedIdeals SplitSupChainPoset := by
  intro h
  have hclosed := h SplitSupChainPoset.p SplitSupChainPoset.monotone_p
    SplitSupChainPoset.not_exists_isLUB_range_p
  have ha_sub : Set.range SplitSupChainPoset.a ⊆
      ⋃ n : ℕ, Set.Iic (SplitSupChainPoset.p n) := by
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_Iic.mpr (SplitSupChainPoset.a_le_p_iff.mpr le_rfl)⟩
  obtain ⟨_, hbn⟩ := Set.mem_iUnion.mp
    (hclosed ha_sub (Set.range_nonempty _) SplitSupChainPoset.monotone_a.isChain_range
      SplitSupChainPoset.isLUB_range_a)
  exact hbn

/-- Markowsky's cofinality property (Property 5) fails on `Order.SplitSupChainPoset`: the monotone
sequence `SplitSupChainPoset.p` has supremum `q ∉ Set.range Order.toChainCompletion` in
`Order.ChainCompletion Order.SplitSupChainPoset` with `Order.toChainCompletion .b < q`, yet
`∀ n : ℕ, ¬ (.b ≤ .p n)`. -/
theorem exists_monotone_not_exists_le_splitSupChainPoset :
    ∃ q : ChainCompletion SplitSupChainPoset,
      Monotone SplitSupChainPoset.p ∧
      IsLUB (Set.range (toChainCompletion ∘ SplitSupChainPoset.p)) q ∧
      q ∉ Set.range (toChainCompletion : SplitSupChainPoset →
        ChainCompletion SplitSupChainPoset) ∧
      toChainCompletion SplitSupChainPoset.b < q ∧
      ∀ n : ℕ, ¬ (SplitSupChainPoset.b ≤ SplitSupChainPoset.p n) := by
  have hne : (Set.range (toChainCompletion ∘ SplitSupChainPoset.p)).Nonempty :=
    Set.range_nonempty _
  have hchain : IsChain (· ≤ ·) (Set.range (toChainCompletion ∘ SplitSupChainPoset.p)) :=
    (toChainCompletion.monotone.comp SplitSupChainPoset.monotone_p).isChain_range
  let q := chainSup (Set.range (toChainCompletion ∘ SplitSupChainPoset.p)) hne hchain
  have hq : IsLUB (Set.range (toChainCompletion ∘ SplitSupChainPoset.p)) q :=
    isLUB_chainSup hne hchain
  have hq_not : q ∉ Set.range (toChainCompletion : SplitSupChainPoset →
      ChainCompletion SplitSupChainPoset) :=
    fun hmem ↦ SplitSupChainPoset.not_exists_isLUB_range_p
      ((mem_range_toChainCompletion_iff_exists_isLUB SplitSupChainPoset.monotone_p hq).mp hmem)
  have ha_sub : Set.range SplitSupChainPoset.a ⊆ q.toSet := by
    rintro _ ⟨n, rfl⟩
    exact toChainCompletion_le_iff.mp
      ((toChainCompletion.monotone (SplitSupChainPoset.a_le_p_iff.mpr le_rfl)).trans
        (hq.1 ⟨n, rfl⟩))
  have hb_le : toChainCompletion SplitSupChainPoset.b ≤ q :=
    toChainCompletion_le_iff.mpr
      (q.chainSupClosed ha_sub (Set.range_nonempty _) SplitSupChainPoset.monotone_a.isChain_range
        SplitSupChainPoset.isLUB_range_a)
  exact ⟨q, SplitSupChainPoset.monotone_p, hq, hq_not,
    lt_of_le_of_ne hb_le fun heq ↦ hq_not ⟨SplitSupChainPoset.b, heq⟩, fun _ hbp ↦ hbp⟩

end Counterexample

end HasChainClosedIdeals

end Order
