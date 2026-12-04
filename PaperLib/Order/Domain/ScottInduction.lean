/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.FixedPoint

/-!
# Scott Induction and Admissible Subsets on Omega-Chain-Complete Domains

This module develops Scott-admissible (inclusive / chain-closed and pointed) subsets, Kleene's
least fixpoint `PaperLib.Order.Domain.kleeneLfp` on omega-chain-complete partial orders with a
bottom element, the abstract **Scott induction principle**
(`PaperLib.Order.Domain.scott_induction`), closure properties of admissible subsets, and pointwise
lifts to arbitrary dependent product domains `(i : ι) → D i` (providing multi-dimensional Scott
induction `PaperLib.Order.Domain.scott_induction_pi`). All results are proved unconditionally under
standard Lean axioms.

Counterexample witnesses demonstrate both that admissibility cannot be weakened by dropping chain
closure (`PaperLib.Order.Domain.not_isScottAdmissible_finite_set_nat`) and that the
bottom-membership hypothesis is essential
(`PaperLib.Order.Domain.not_mem_scott_induction_without_bot`).

## Main definitions

- `PaperLib.Order.Domain.IsScottAdmissible`: pointedness and chain-closure predicate for subsets of
  a preordered space with `⊥`, with closure under intersections, strict `ω`-continuous preimages,
  `Set.Iic`, and inequalities/equalities.
- `PaperLib.Order.Domain.kleeneLfp`: explicit Kleene least fixpoint `omegaSup (fun n ↦ f^[n] ⊥)` of
  an `ω`-continuous endomap `f`.

## Main results

- `PaperLib.Order.Domain.scott_induction`,
  `PaperLib.Order.Domain.mem_of_isLeast_fixedPoints_of_isScottAdmissible`: abstract Scott induction
  principles.
- `PaperLib.Order.Domain.instIsOmegaChainCompletePi`,
  `PaperLib.Order.Domain.scott_induction_pi`: pointwise `ω`-chain completeness and
  multi-dimensional Scott induction on dependent products.
- `PaperLib.Order.Domain.not_isScottAdmissible_finite_set_nat`,
  `PaperLib.Order.Domain.not_mem_scott_induction_without_bot`,
  `PaperLib.Order.Domain.scott_induction_even_set_nat_example`: counterexamples and application
  example on `Set ℕ`.

## References

* [C. A. Gunter, *Semantics of Programming Languages: Structures and Techniques*][gunter1992]
  (1992), MIT Press, ISBN 0262570955.
* [S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum, *Handbook of Logic in Computer Science, Vol. 3:
  Semantic Structures*][abramsky_gabbay_maibaum_1994] (1994), Oxford: Clarendon Press, ISBN
  0-19-853762-X, Zbl 0829.68111.

## Tags

Scott induction, admissible subset, omega-CPO, Kleene fixed point, domain theory
-/

universe u v w

public section

open Order

namespace PaperLib.Order.Domain

section Admissible

variable {P : Type u} {Q : Type v}

/-- A subset `S : Set P` of a preordered space with bottom `⊥` is *Scott-admissible* (also
called inclusive) if `⊥ ∈ S` and `S` is closed under least upper bounds of monotone `ℕ`-indexed
chains. -/
@[expose]
def IsScottAdmissible [Preorder P] [OrderBot P] (S : Set P) : Prop :=
  ⊥ ∈ S ∧ ∀ ⦃u : ℕ → P⦄ ⦃x : P⦄, MonotoneTendsto u x → (∀ n : ℕ, u n ∈ S) → x ∈ S

/-- Characterization of `IsScottAdmissible` by pointedness and chain closure. -/
@[grind =]
theorem isScottAdmissible_iff [Preorder P] [OrderBot P] {S : Set P} :
    IsScottAdmissible S ↔
      ⊥ ∈ S ∧ ∀ ⦃u : ℕ → P⦄ ⦃x : P⦄, MonotoneTendsto u x → (∀ n : ℕ, u n ∈ S) → x ∈ S :=
  Iff.rfl

/-- Every Scott-admissible subset contains the bottom element `⊥`. -/
theorem IsScottAdmissible.bot_mem [Preorder P] [OrderBot P] {S : Set P}
    (hS : IsScottAdmissible S) : ⊥ ∈ S :=
  hS.1

/-- A Scott-admissible subset is closed under least upper bounds of monotone `ℕ`-indexed chains. -/
theorem IsScottAdmissible.mem_of_monotoneTendsto [Preorder P] [OrderBot P] {S : Set P}
    (hS : IsScottAdmissible S) {u : ℕ → P} {x : P} (hu : MonotoneTendsto u x)
    (hun : ∀ n : ℕ, u n ∈ S) : x ∈ S :=
  hS.2 hu hun

/-- A Scott-admissible subset of an omega-chain-complete space contains the `omegaSup` of every
monotone chain lying in it. -/
theorem IsScottAdmissible.mem_omegaSup [Preorder P] [OrderBot P] [IsOmegaChainComplete P]
    {S : Set P} (hS : IsScottAdmissible S) {u : ℕ → P} (hu : Monotone u)
    (hun : ∀ n : ℕ, u n ∈ S) : omegaSup u hu ∈ S :=
  hS.mem_of_monotoneTendsto (monotoneTendsto_omegaSup hu) hun

/-- The universal set `Set.univ` is Scott-admissible. -/
@[simp]
theorem isScottAdmissible_univ [Preorder P] [OrderBot P] :
    IsScottAdmissible (Set.univ : Set P) :=
  ⟨trivial, fun _ _ _ _ ↦ trivial⟩

/-- Any intersection of a family of Scott-admissible subsets is Scott-admissible. -/
theorem isScottAdmissible_sInter [Preorder P] [OrderBot P] (ℱ : Set (Set P))
    (hℱ : ∀ S ∈ ℱ, IsScottAdmissible S) : IsScottAdmissible (⋂₀ ℱ) :=
  ⟨fun S hS ↦ (hℱ S hS).bot_mem, fun _ _ hu hun S hS ↦
    (hℱ S hS).mem_of_monotoneTendsto hu fun n ↦ hun n S hS⟩

/-- Any indexed intersection of Scott-admissible subsets is Scott-admissible. -/
theorem isScottAdmissible_iInter [Preorder P] [OrderBot P] {ι : Sort w} (S : ι → Set P)
    (hS : ∀ i, IsScottAdmissible (S i)) : IsScottAdmissible (⋂ i, S i) :=
  ⟨Set.mem_iInter.mpr fun i ↦ (hS i).bot_mem, fun _ _ hu hun ↦
    Set.mem_iInter.mpr fun i ↦
      (hS i).mem_of_monotoneTendsto hu fun n ↦ Set.mem_iInter.mp (hun n) i⟩

/-- The binary intersection of two Scott-admissible subsets is Scott-admissible. -/
theorem IsScottAdmissible.inter [Preorder P] [OrderBot P] {S T : Set P}
    (hS : IsScottAdmissible S) (hT : IsScottAdmissible T) : IsScottAdmissible (S ∩ T) :=
  ⟨⟨hS.bot_mem, hT.bot_mem⟩, fun _ _ hu hun ↦
    ⟨hS.mem_of_monotoneTendsto hu fun n ↦ (hun n).1,
      hT.mem_of_monotoneTendsto hu fun n ↦ (hun n).2⟩⟩

/-- The preimage of a Scott-admissible subset under a strict omega-continuous map is
Scott-admissible. -/
theorem IsScottAdmissible.preimage [Preorder P] [OrderBot P] [Preorder Q] [OrderBot Q]
    {f : P → Q} (hf : IsOmegaContinuous f) (hbot : f ⊥ = ⊥) {S : Set Q}
    (hS : IsScottAdmissible S) : IsScottAdmissible (f ⁻¹' S) := by
  refine ⟨?_, fun u x hu hun ↦ ?_⟩
  · change f ⊥ ∈ S
    rw [hbot]
    exact hS.bot_mem
  · change f x ∈ S
    exact hS.mem_of_monotoneTendsto (hf hu) hun

/-- Every principal lower set `Set.Iic b` is Scott-admissible. -/
@[simp]
theorem isScottAdmissible_Iic [Preorder P] [OrderBot P] (b : P) :
    IsScottAdmissible (Set.Iic b) :=
  ⟨bot_le, fun _ _ hu hun ↦ hu.isLUB.2 fun _ ⟨n, hn⟩ ↦ hn ▸ hun n⟩

/-- The inequality locus `{x | f x ≤ g x}` is Scott-admissible whenever `f` is omega-continuous,
`g` is monotone, and `f ⊥ ≤ g ⊥`. -/
theorem isScottAdmissible_setOf_le [Preorder P] [OrderBot P] [Preorder Q]
    {f g : P → Q} (hf : IsOmegaContinuous f) (hg : Monotone g) (hbot : f ⊥ ≤ g ⊥) :
    IsScottAdmissible {x : P | f x ≤ g x} := by
  refine ⟨hbot, fun u x hu hun ↦ ?_⟩
  have hfu : MonotoneTendsto (f ∘ u) (f x) := hf hu
  exact hfu.isLUB.2 fun q ⟨n, hn⟩ ↦ hn ▸ (hun n).trans (hg (hu.le n))

/-- The equalizer `{x | f x = g x}` of two omega-continuous maps agreeing at `⊥` is
Scott-admissible. -/
theorem isScottAdmissible_setOf_eq [Preorder P] [OrderBot P] [PartialOrder Q]
    {f g : P → Q} (hf : IsOmegaContinuous f) (hg : IsOmegaContinuous g) (hbot : f ⊥ = g ⊥) :
    IsScottAdmissible {x : P | f x = g x} := by
  have hle₁ := isScottAdmissible_setOf_le hf hg.monotone hbot.le
  have hle₂ := isScottAdmissible_setOf_le hg hf.monotone hbot.symm.le
  simpa only [Set.ofPred_and, le_antisymm_iff] using hle₁.inter hle₂

end Admissible

section IterateBot

variable {D : Type u} [PartialOrder D] [OrderBot D]

/-- Iterating a monotone endomap `f` from `⊥` produces a monotone `ℕ`-indexed chain. -/
theorem monotone_iterate_bot {f : D → D} (hf : Monotone f) :
    Monotone (fun n : ℕ ↦ f^[n] ⊥) :=
  hf.monotone_iterate_of_le_map bot_le

end IterateBot

section KleeneScott

variable {D : Type u} [PartialOrder D] [OrderBot D] [IsOmegaChainComplete D]

/-- Kleene's least fixpoint of an omega-continuous endomap `f : D → D`, defined explicitly as the
omega-supremum `omegaSup (fun n ↦ f^[n] ⊥)`. -/
@[expose]
noncomputable def kleeneLfp (f : D → D) (hf : IsOmegaContinuous f) : D :=
  omegaSup (fun n : ℕ ↦ f^[n] ⊥) (monotone_iterate_bot hf.monotone)

/-- The Kleene chain `n ↦ f^[n] ⊥` monotonically tends to `kleeneLfp f hf`. -/
theorem monotoneTendsto_kleeneLfp (f : D → D) (hf : IsOmegaContinuous f) :
    MonotoneTendsto (fun n : ℕ ↦ f^[n] ⊥) (kleeneLfp f hf) :=
  monotoneTendsto_omegaSup (monotone_iterate_bot hf.monotone)

/-- `kleeneLfp f hf` is the least upper bound of the Kleene chain `{f^[n] ⊥ | n : ℕ}`. -/
theorem isLUB_kleeneLfp (f : D → D) (hf : IsOmegaContinuous f) :
    IsLUB (Set.range fun n : ℕ ↦ f^[n] ⊥) (kleeneLfp f hf) :=
  isLUB_omegaSup (monotone_iterate_bot hf.monotone)

/-- `kleeneLfp f hf` is the least element of `Function.fixedPoints f`. -/
theorem kleeneLfp_isLeast_fixedPoints (f : D → D) (hf : IsOmegaContinuous f) :
    IsLeast (Function.fixedPoints f) (kleeneLfp f hf) := by
  obtain ⟨x, hxTend, hxLeast, _⟩ := exists_isLeast_fixedPoints_of_isOmegaContinuous hf
  have heq : kleeneLfp f hf = x := (monotoneTendsto_kleeneLfp f hf).unique hxTend
  exact heq ▸ hxLeast

/-- `kleeneLfp f hf` is a fixpoint of `f`. -/
theorem kleeneLfp_apply_self (f : D → D) (hf : IsOmegaContinuous f) :
    f (kleeneLfp f hf) = kleeneLfp f hf :=
  (kleeneLfp_isLeast_fixedPoints f hf).1

/-- `kleeneLfp f hf` lies below every pre-fixpoint `y` satisfying `f y ≤ y`. -/
theorem kleeneLfp_le_of_apply_le {f : D → D} (hf : IsOmegaContinuous f) {y : D}
    (hy : f y ≤ y) : kleeneLfp f hf ≤ y := by
  obtain ⟨x, hxTend, _, hmin⟩ := exists_isLeast_fixedPoints_of_isOmegaContinuous hf
  have heq : kleeneLfp f hf = x := (monotoneTendsto_kleeneLfp f hf).unique hxTend
  exact heq ▸ hmin y hy

/-- `kleeneLfp f hf` lies below every fixpoint of `f`. -/
theorem kleeneLfp_le_of_mem_fixedPoints {f : D → D} (hf : IsOmegaContinuous f) {y : D}
    (hy : y ∈ Function.fixedPoints f) : kleeneLfp f hf ≤ y :=
  (kleeneLfp_isLeast_fixedPoints f hf).2 hy

/-- **Scott induction principle**: if `S` is a Scott-admissible subset of `D`, `f : D → D` is
omega-continuous, and `f` preserves `S`, then `kleeneLfp f hf ∈ S`. -/
theorem scott_induction {f : D → D} (hf : IsOmegaContinuous f) {S : Set D}
    (hS : IsScottAdmissible S) (hstep : ∀ ⦃x : D⦄, x ∈ S → f x ∈ S) :
    kleeneLfp f hf ∈ S := by
  refine hS.mem_of_monotoneTendsto (monotoneTendsto_kleeneLfp f hf) ?_
  intro n
  induction n with
  | zero => exact hS.bot_mem
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hstep ih

/-- Any least fixpoint `x` of an omega-continuous map `f` lies in every `f`-invariant
Scott-admissible subset `S`. -/
theorem mem_of_isLeast_fixedPoints_of_isScottAdmissible {f : D → D} (hf : IsOmegaContinuous f)
    {S : Set D} (hS : IsScottAdmissible S) (hstep : ∀ ⦃x : D⦄, x ∈ S → f x ∈ S) {x : D}
    (hx : IsLeast (Function.fixedPoints f) x) : x ∈ S := by
  have heq : x = kleeneLfp f hf := hx.unique (kleeneLfp_isLeast_fixedPoints f hf)
  exact heq ▸ scott_induction hf hS hstep

end KleeneScott

section ProductDomain

variable {ι : Type v} {D : ι → Type u}

/-- A sequence in a dependent product of preorders monotonically tends to `x` if and only if each
coordinate sequence monotonically tends to `x i`. -/
theorem pi_monotoneTendsto_iff [∀ i, Preorder (D i)] {u : ℕ → ∀ i, D i} {x : ∀ i, D i} :
    MonotoneTendsto u x ↔ ∀ i, MonotoneTendsto (fun n ↦ u n i) (x i) := by
  rw [monotoneTendsto_iff]
  constructor
  · rintro ⟨hu, hLUB⟩ i
    refine monotoneTendsto_iff.mpr ⟨fun _ _ hmn ↦ hu hmn i, ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact hLUB.1 ⟨n, rfl⟩ i
    · intro b hb
      classical
      have hupd : x ≤ Function.update x i b := by
        refine hLUB.2 ?_
        rintro _ ⟨n, rfl⟩ j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact hb ⟨n, rfl⟩
        · rw [Function.update_of_ne hj]
          exact hLUB.1 ⟨n, rfl⟩ j
      have hi := hupd i
      rwa [Function.update_self] at hi
  · intro h
    refine ⟨fun _ _ hmn i ↦ (h i).monotone hmn, ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩ i
      exact (h i).le n
    · intro y hy i
      refine (h i).isLUB.2 ?_
      rintro _ ⟨n, rfl⟩
      exact hy ⟨n, rfl⟩ i

/-- Pointwise omega-chain completeness on an arbitrary dependent product of omega-chain-complete
preorders. -/
instance instIsOmegaChainCompletePi [∀ i, Preorder (D i)] [∀ i, IsOmegaChainComplete (D i)] :
    IsOmegaChainComplete (∀ i, D i) := by
  rw [isOmegaChainComplete_iff]
  intro u hu
  have hui : ∀ i, Monotone (fun n ↦ u n i) := fun i _ _ hmn ↦ hu hmn i
  refine ⟨fun i ↦ omegaSup (fun n ↦ u n i) (hui i), ?_⟩
  exact (pi_monotoneTendsto_iff.mpr fun i ↦ monotoneTendsto_omegaSup (hui i)).isLUB

/-- Omega-suprema in a dependent product of omega-chain-complete partial orders are computed
coordinatewise. -/
theorem pi_omegaSup_apply [∀ i, PartialOrder (D i)] [∀ i, IsOmegaChainComplete (D i)]
    {u : ℕ → ∀ i, D i} (hu : Monotone u) (i : ι) :
    omegaSup u hu i = omegaSup (fun n ↦ u n i) (fun _ _ hmn ↦ hu hmn i) := by
  have h1 : MonotoneTendsto (fun n ↦ u n i) (omegaSup u hu i) :=
    (pi_monotoneTendsto_iff.mp (monotoneTendsto_omegaSup hu)) i
  have h2 : MonotoneTendsto (fun n ↦ u n i)
      (omegaSup (fun n ↦ u n i) (fun _ _ hmn ↦ hu hmn i)) :=
    monotoneTendsto_omegaSup (fun _ _ hmn ↦ hu hmn i)
  exact h1.unique h2

/-- A map into a dependent product of preorders is omega-continuous if and only if each coordinate
map is omega-continuous. -/
theorem isOmegaContinuous_pi_iff {P : Type w} [Preorder P] [∀ i, Preorder (D i)]
    {g : P → ∀ i, D i} :
    IsOmegaContinuous g ↔ ∀ i, IsOmegaContinuous (fun x ↦ g x i) :=
  ⟨fun hg i _ _ hu ↦ (pi_monotoneTendsto_iff.mp (hg hu)) i,
    fun hg _ _ hu ↦ pi_monotoneTendsto_iff.mpr fun i ↦ hg i hu⟩

/-- Each coordinate evaluation projection on a dependent product of preorders is
omega-continuous. -/
theorem isOmegaContinuous_eval_pi [∀ i, Preorder (D i)] (i : ι) :
    IsOmegaContinuous (fun x : ∀ j, D j ↦ x i) :=
  (isOmegaContinuous_pi_iff.mp IsOmegaContinuous.id) i

/-- A dependent product `Set.pi Set.univ S` of Scott-admissible subsets is Scott-admissible. -/
theorem isScottAdmissible_pi [∀ i, Preorder (D i)] [∀ i, OrderBot (D i)]
    (S : ∀ i : ι, Set (D i)) (hS : ∀ i, IsScottAdmissible (S i)) :
    IsScottAdmissible (Set.pi Set.univ S) :=
  ⟨fun i _ ↦ (hS i).bot_mem, fun _ _ hu hun i _ ↦
    (hS i).mem_of_monotoneTendsto (pi_monotoneTendsto_iff.mp hu i) fun n ↦ hun n i trivial⟩

/-- The subset `{x | ∀ i, x i ∈ S i}` of a dependent product is Scott-admissible whenever each
`S i` is Scott-admissible. -/
theorem isScottAdmissible_setOf_forall [∀ i, Preorder (D i)] [∀ i, OrderBot (D i)]
    (S : ∀ i : ι, Set (D i)) (hS : ∀ i, IsScottAdmissible (S i)) :
    IsScottAdmissible {x : ∀ i, D i | ∀ i, x i ∈ S i} := by
  simpa only [Set.pi, Set.mem_univ, forall_true_left] using isScottAdmissible_pi S hS

/-- Multi-dimensional **Scott induction** on the dependent product domain `(i : ι) → D i`:
an omega-continuous endomap `G` preserving `Set.pi Set.univ S` has its least fixpoint inside
`Set.pi Set.univ S`. -/
theorem scott_induction_pi [∀ i, PartialOrder (D i)] [∀ i, OrderBot (D i)]
    [∀ i, IsOmegaChainComplete (D i)] {G : (∀ i, D i) → (∀ i, D i)}
    (hG : IsOmegaContinuous G) {S : ∀ i : ι, Set (D i)} (hS : ∀ i, IsScottAdmissible (S i))
    (hstep : ∀ ⦃x : ∀ i, D i⦄, (∀ i, x i ∈ S i) → ∀ i, G x i ∈ S i) (i : ι) :
    kleeneLfp G hG i ∈ S i :=
  scott_induction hG (isScottAdmissible_setOf_forall S hS) hstep i

end ProductDomain

section Witnesses

private lemma monotoneTendsto_set_iff {α : Type*} {u : ℕ → Set α} {x : Set α} :
    MonotoneTendsto u x ↔ Monotone u ∧ x = ⋃ n, u n := by
  have hlub : IsLUB (Set.range u) (⋃ n, u n) :=
    ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ Set.subset_iUnion u n, fun _ hb ↦ Set.iUnion_subset fun n ↦ hb ⟨n, rfl⟩⟩
  rw [monotoneTendsto_iff]
  refine ⟨fun ⟨hu, hx⟩ ↦ ⟨hu, hx.unique hlub⟩, fun ⟨hu, hx⟩ ↦ ?_⟩
  subst hx
  exact ⟨hu, hlub⟩

private def finprefix (n : ℕ) : Set ℕ := {k : ℕ | k < n}

private theorem finprefix_mono : Monotone finprefix :=
  fun _ _ hmn _ hk ↦ lt_of_lt_of_le hk hmn

private theorem finprefix_tendsto : MonotoneTendsto finprefix Set.univ := by
  refine monotoneTendsto_set_iff.mpr ⟨finprefix_mono, Set.ext fun k ↦ ?_⟩
  simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
  exact ⟨k + 1, Nat.lt_succ_self k⟩

/-- Chain closure in `IsScottAdmissible` is non-vacuous: the set of finite subsets of `ℕ`
contains `⊥ = ∅` yet fails admissibility. -/
theorem not_isScottAdmissible_finite_set_nat :
    ¬ IsScottAdmissible ({s : Set ℕ | s.Finite} : Set (Set ℕ)) := by
  intro h
  have huniv : (Set.univ : Set ℕ).Finite :=
    h.mem_of_monotoneTendsto finprefix_tendsto fun n ↦
      (Set.finite_lt_nat n : (finprefix n).Finite)
  exact Set.infinite_univ huniv

/-- Pointedness (`⊥ ∈ S`) in Scott induction cannot be omitted: the chain-closed set
`{s : Set ℕ | 0 ∈ s}` is preserved by `fun s ↦ s ∪ {1}`, yet its least fixpoint is `{1}`, which
satisfies `0 ∉ {1}` and hence `kleeneLfp f hf ∉ S`. -/
theorem not_mem_scott_induction_without_bot :
    let f : Set ℕ → Set ℕ := fun s ↦ s ∪ {1}
    let S : Set (Set ℕ) := {s : Set ℕ | 0 ∈ s}
    ∃ hf : IsOmegaContinuous f,
      (∀ ⦃u : ℕ → Set ℕ⦄ ⦃x : Set ℕ⦄, MonotoneTendsto u x → (∀ n, u n ∈ S) → x ∈ S) ∧
      (∀ ⦃s : Set ℕ⦄, s ∈ S → f s ∈ S) ∧
      kleeneLfp f hf = {1} ∧
      kleeneLfp f hf ∉ S := by
  have hf : IsOmegaContinuous (fun s : Set ℕ ↦ s ∪ ({1} : Set ℕ)) := by
    intro u x hu
    obtain ⟨hu_mono, rfl⟩ := monotoneTendsto_set_iff.mp hu
    refine monotoneTendsto_set_iff.mpr
      ⟨fun _ _ hmn ↦ Set.union_subset_union_left _ (hu_mono hmn), ?_⟩
    ext k
    simp only [Function.comp_apply, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ ⟨n, Or.inl hn⟩) (by rintro rfl; exact ⟨0, Or.inr rfl⟩),
      fun ⟨n, hn⟩ ↦ hn.imp (fun h ↦ ⟨n, h⟩) id⟩
  have heq : kleeneLfp (fun s : Set ℕ ↦ s ∪ ({1} : Set ℕ)) hf = {1} := by
    refine le_antisymm (kleeneLfp_le_of_apply_le hf ?_) ?_
    · exact Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)
    · rw [← kleeneLfp_apply_self _ hf]
      exact Set.subset_union_right
  refine ⟨hf, fun _ _ hu hun ↦ (hu.le 0) (hun 0), fun _ hs ↦ Or.inl hs, heq, ?_⟩
  rw [heq]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, zero_ne_one, not_false_eq_true]

/-- Non-trivial application of `scott_induction` on `Set ℕ`: every element of the Kleene least
fixpoint of `s ↦ {k | ∃ m ∈ s, k = m + 2} ∪ {0}` is even. -/
theorem scott_induction_even_set_nat_example :
    let f : Set ℕ → Set ℕ := fun s ↦ insert 0 ((· + 2) '' s)
    ∃ hf : IsOmegaContinuous f,
      0 ∈ kleeneLfp f hf ∧ kleeneLfp f hf ⊆ {n : ℕ | Even n} := by
  have hf : IsOmegaContinuous (fun s : Set ℕ ↦ insert 0 ((· + 2) '' s)) := by
    intro u x hu
    obtain ⟨hu_mono, rfl⟩ := monotoneTendsto_set_iff.mp hu
    refine monotoneTendsto_set_iff.mpr
      ⟨fun _ _ hmn ↦ Set.insert_subset_insert (Set.image_mono (hu_mono hmn)), ?_⟩
    ext k
    simp only [Function.comp_apply, Set.mem_insert_iff, Set.mem_image, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (by rintro rfl; exact ⟨0, Or.inl rfl⟩)
        (fun ⟨j, ⟨n, hn⟩, hjk⟩ ↦ ⟨n, Or.inr ⟨j, hn, hjk⟩⟩),
      fun ⟨n, hn⟩ ↦ hn.imp id fun ⟨j, hj, hjk⟩ ↦ ⟨j, ⟨n, hj⟩, hjk⟩⟩
  have hS : IsScottAdmissible {s : Set ℕ | s ⊆ {n : ℕ | Even n}} := by
    refine ⟨Set.empty_subset _, fun u x hu hun ↦ ?_⟩
    obtain ⟨_, rfl⟩ := monotoneTendsto_set_iff.mp hu
    exact Set.iUnion_subset fun n ↦ hun n
  have hstep :
      ∀ ⦃s : Set ℕ⦄, s ⊆ {n : ℕ | Even n} → insert 0 ((· + 2) '' s) ⊆ {n : ℕ | Even n} := by
    intro s hs k hk
    rcases hk with rfl | ⟨j, hj, rfl⟩
    · exact Even.zero
    · exact (hs hj).add (by decide : Even 2)
  have hmem : kleeneLfp (fun s : Set ℕ ↦ insert 0 ((· + 2) '' s)) hf ⊆ {n : ℕ | Even n} :=
    scott_induction hf hS hstep
  have hzero : 0 ∈ kleeneLfp (fun s : Set ℕ ↦ insert 0 ((· + 2) '' s)) hf := by
    rw [← kleeneLfp_apply_self _ hf]
    exact Or.inl rfl
  exact ⟨hf, hzero, hmem⟩

end Witnesses

end PaperLib.Order.Domain

end
