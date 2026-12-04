module

public import PaperLib.Combinatorics.GraphConvexity.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Implications, Forward Chaining, Implicational Bases, and Optimality Measures

This module develops the foundational theory of attribute implications, forward chaining,
implicational bases of closure systems, premise-closure equivalence classes, and cardinality-based
size, optimality, and reducibility predicates over a ground type `α`, following Maier (1980,
1983), Mannila–Räihä (1983), Ausiello–D'Atri–Saccà (1986), Guigues–Duquenne (1986), Wild (1994,
2017), and Ganter–Wille (1999).

An *implication* `r : PaperLib.Set.Implication α` consists of a premise `r.premise : Set α` and a
conclusion `r.conclusion : Set α`, satisfied by `S : Set α` (`r.SatisfiedBy S`) when
`r.premise ⊆ S` implies `r.conclusion ⊆ S`. Given a set of implications
`Γ : Set (PaperLib.Set.Implication α)`, the family `PaperLib.Set.baseClosedSets Γ` of sets
satisfying every implication in `Γ` contains `Set.univ` and is closed under arbitrary intersections
`⋂₀`. Its associated hull operator is approximated from below by the iterative forward-chaining
operator `PaperLib.Set.forwardChain Γ`, which stabilizes in finitely many steps and coincides with
`Set.convexityHull (PaperLib.Set.baseClosedSets Γ)` whenever `[Finite α]` holds.

Relative to an ambient family `C : Set (Set α)`, we define valid implications
(`PaperLib.Set.Implication.ValidIn`), valid subbases (`PaperLib.Set.ValidSubbase`), implicational
bases (`PaperLib.Set.IsImplicationalBase`), base equivalence (`PaperLib.Set.AreEquivalentBases`),
premise-closure equivalence classes (`PaperLib.Set.implicationClass`,
`PaperLib.Set.implicationEquivClasses`), the three additive size functionals
(`PaperLib.Set.leftSize`, `PaperLib.Set.rightSize`, `PaperLib.Set.totalSize`),
minimum/optimum/class-optimum bases (`PaperLib.Set.IsMinimumBase`,
`PaperLib.Set.IsLeftOptimumBase`, `PaperLib.Set.IsRightOptimumBase`,
`PaperLib.Set.IsOptimumBase`, `PaperLib.Set.IsOptimumEquivClass`), and left/right/full reducibility
(`PaperLib.Set.IsLeftReducedBase`, `PaperLib.Set.IsRightReducedBase`,
`PaperLib.Set.IsReducedBase`), together with concrete `Fin 3` benchmark and separation witnesses
on `Set.chainConvexityFin3`.

## Main declarations

- `PaperLib.Set.Implication`, `PaperLib.Set.Implication.equivProd`,
  `PaperLib.Set.Implication.instFinite`, `PaperLib.Set.Implication.SatisfiedBy`,
  `PaperLib.Set.SatisfiesBase`, `PaperLib.Set.baseClosedSets`: implications over `α`, satisfaction
  by subsets, and intersection-closed induced families.
- `PaperLib.Set.forwardChainStep`, `PaperLib.Set.forwardChain`,
  `PaperLib.Set.satisfiesBase_forwardChain`,
  `PaperLib.Set.forwardChain_eq_convexityHull_baseClosedSets`, `PaperLib.Set.forwardChain_idem`,
  `PaperLib.Set.satisfiesBase_iff_forwardChain_eq_self`: single-step and iterated forward chaining
  and finite stabilization to the induced closure hull.
- `PaperLib.Set.Implication.ValidIn`, `PaperLib.Set.Implication.validIn_iff_subset_convexityHull`,
  `PaperLib.Set.ValidSubbase`, `PaperLib.Set.IsImplicationalBase`,
  `PaperLib.Set.AreEquivalentBases`, `PaperLib.Set.implicationClass`,
  `PaperLib.Set.implicationEquivClasses`: validity, implicational bases, base equivalence, and
  premise-closure equivalence-class partitions.
- `PaperLib.Set.leftSize`, `PaperLib.Set.rightSize`, `PaperLib.Set.totalSize`,
  `PaperLib.Set.totalSize_eq_leftSize_add_rightSize`,
  `PaperLib.Set.leftSize_eq_finsum_implicationClass`,
  `PaperLib.Set.rightSize_eq_finsum_implicationClass`,
  `PaperLib.Set.totalSize_eq_finsum_implicationClass`: premise, conclusion, and total size
  functionals and their finite class-partition additivity.
- `PaperLib.Set.IsMinimumBase`, `PaperLib.Set.IsLeftOptimumBase`,
  `PaperLib.Set.IsRightOptimumBase`, `PaperLib.Set.IsOptimumBase`,
  `PaperLib.Set.IsOptimumEquivClass`, `PaperLib.Set.IsLeftReducedBase`,
  `PaperLib.Set.IsRightReducedBase`, `PaperLib.Set.IsReducedBase`: cardinality-minimum,
  size-optimum, class-optimum, and reduced bases.
- `PaperLib.Set.chainOptimumBaseFin3`, `PaperLib.Set.chainFullBaseFin3`,
  `PaperLib.Set.isOptimumBase_chainOptimumBaseFin3`,
  `PaperLib.Set.isLeftOptimumBase_chainFullBaseFin3`,
  `PaperLib.Set.not_isRightReducedBase_chainFullBaseFin3`,
  `PaperLib.Set.not_isOptimumBase_chainFullBaseFin3`: concrete `Fin 3` witnesses on
  `Set.chainConvexityFin3`.
-/

public section

open Set

namespace PaperLib.Set

/-! ### 1. Implications, Satisfaction, and Induced Closed Sets -/

/-- An *implication* (or attribute implication / functional dependency) `A → B` over a ground type
`α`, consisting of a `premise` subset `A : Set α` and a `conclusion` subset `B : Set α`. -/
@[ext]
structure Implication (α : Type*) where
  /-- The premise (antecedent) subset of the implication. -/
  premise : Set α
  /-- The conclusion (consequent) subset of the implication. -/
  conclusion : Set α

section Satisfaction

variable {α : Type*}

/-- Canonical equivalence between `PaperLib.Set.Implication α` and `Set α × Set α` sending an
implication `r` to `(r.premise, r.conclusion)`. -/
@[expose]
def Implication.equivProd : Implication α ≃ Set α × Set α where
  toFun r := (r.premise, r.conclusion)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem Implication.equivProd_apply (r : Implication α) :
    Implication.equivProd r = (r.premise, r.conclusion) :=
  rfl

@[simp, grind =]
theorem Implication.equivProd_symm_apply (p : Set α × Set α) :
    Implication.equivProd.symm p = ⟨p.1, p.2⟩ :=
  rfl

/-- On a finite ground type `α`, the type `PaperLib.Set.Implication α` of implications over `α` is
finite. -/
@[expose]
instance Implication.instFinite [Finite α] : Finite (Implication α) :=
  Finite.of_equiv (Set α × Set α) Implication.equivProd.symm

/-- A subset `S : Set α` *satisfies* an implication `r : PaperLib.Set.Implication α` if
`r.premise ⊆ S` entails `r.conclusion ⊆ S`. -/
@[expose]
def Implication.SatisfiedBy (r : Implication α) (S : Set α) : Prop :=
  r.premise ⊆ S → r.conclusion ⊆ S

/-- Definitional equality for `PaperLib.Set.Implication.SatisfiedBy`. -/
theorem Implication.satisfiedBy_def (r : Implication α) (S : Set α) :
    r.SatisfiedBy S = (r.premise ⊆ S → r.conclusion ⊆ S) :=
  rfl

@[simp, grind =]
theorem Implication.satisfiedBy_iff {r : Implication α} {S : Set α} :
    r.SatisfiedBy S ↔ (r.premise ⊆ S → r.conclusion ⊆ S) :=
  Iff.rfl

/-- A subset `S : Set α` *satisfies* a collection of implications
`Γ : Set (PaperLib.Set.Implication α)` if `S` satisfies every implication `r ∈ Γ`. -/
@[expose]
def SatisfiesBase (Γ : Set (Implication α)) (S : Set α) : Prop :=
  ∀ ⦃r : Implication α⦄, r ∈ Γ → r.SatisfiedBy S

/-- Definitional equality for `PaperLib.Set.SatisfiesBase`. -/
theorem satisfiesBase_def (Γ : Set (Implication α)) (S : Set α) :
    SatisfiesBase Γ S = ∀ ⦃r : Implication α⦄, r ∈ Γ → r.SatisfiedBy S :=
  rfl

/-- Logical characterization of `PaperLib.Set.SatisfiesBase`. -/
@[grind =]
theorem satisfiesBase_iff {Γ : Set (Implication α)} {S : Set α} :
    SatisfiesBase Γ S ↔ ∀ ⦃r : Implication α⦄, r ∈ Γ → r.SatisfiedBy S :=
  Iff.rfl

@[simp]
theorem satisfiesBase_univ (Γ : Set (Implication α)) : SatisfiesBase Γ Set.univ :=
  fun _ _ _ ↦ subset_univ _

@[simp]
theorem satisfiesBase_empty (S : Set α) : SatisfiesBase ∅ S :=
  fun _ hr ↦ False.elim hr

@[simp, grind =]
theorem satisfiesBase_singleton_iff {r : Implication α} {S : Set α} :
    SatisfiesBase {r} S ↔ r.SatisfiedBy S := by
  simp [satisfiesBase_iff]

@[simp, grind =]
theorem satisfiesBase_insert_iff {r : Implication α} {Γ : Set (Implication α)} {S : Set α} :
    SatisfiesBase (insert r Γ) S ↔ r.SatisfiedBy S ∧ SatisfiesBase Γ S := by
  simp [satisfiesBase_iff, forall_eq_or_imp]

/-- Satisfaction of an implicational base is closed under binary set intersection. -/
theorem SatisfiesBase.inter {Γ : Set (Implication α)} {S T : Set α}
    (hS : SatisfiesBase Γ S) (hT : SatisfiesBase Γ T) : SatisfiesBase Γ (S ∩ T) :=
  fun _ hr hprem ↦ subset_inter (hS hr (hprem.trans inter_subset_left))
    (hT hr (hprem.trans inter_subset_right))

/-- Satisfaction of an implicational base is closed under arbitrary set intersections `⋂₀ D`. -/
theorem satisfiesBase_sInter {Γ : Set (Implication α)} {D : Set (Set α)}
    (hD : ∀ ⦃S : Set α⦄, S ∈ D → SatisfiesBase Γ S) : SatisfiesBase Γ (⋂₀ D) :=
  fun _ hr hprem ↦ subset_sInter fun _ hT ↦ hD hT hr (hprem.trans (sInter_subset_of_mem hT))

/-- A subset satisfies a union `Γ₁ ∪ Γ₂` of implication sets if and only if it satisfies both `Γ₁`
and `Γ₂`. -/
@[simp, grind =]
theorem satisfiesBase_union_iff {Γ₁ Γ₂ : Set (Implication α)} {S : Set α} :
    SatisfiesBase (Γ₁ ∪ Γ₂) S ↔ SatisfiesBase Γ₁ S ∧ SatisfiesBase Γ₂ S :=
  ⟨fun h ↦ ⟨fun _ hr ↦ h (Or.inl hr), fun _ hr ↦ h (Or.inr hr)⟩,
    fun ⟨h₁, h₂⟩ _ hr ↦ hr.elim (fun hr₁ ↦ h₁ hr₁) fun hr₂ ↦ h₂ hr₂⟩

/-- Antitonicity of `PaperLib.Set.SatisfiesBase` in the implication set: if `Γ₁ ⊆ Γ₂` and `S`
satisfies `Γ₂`, then `S` satisfies `Γ₁`. -/
theorem SatisfiesBase.anti {Γ₁ Γ₂ : Set (Implication α)} {S : Set α}
    (hsub : Γ₁ ⊆ Γ₂) (hS : SatisfiesBase Γ₂ S) : SatisfiesBase Γ₁ S :=
  fun _ hr ↦ hS (hsub hr)

/-- The family of subsets of `α` closed under (i.e., satisfying) all implications in `Γ`. -/
@[expose]
def baseClosedSets (Γ : Set (Implication α)) : Set (Set α) :=
  {S : Set α | SatisfiesBase Γ S}

/-- Definitional equality for `PaperLib.Set.baseClosedSets`. -/
theorem baseClosedSets_def (Γ : Set (Implication α)) :
    baseClosedSets Γ = {S : Set α | SatisfiesBase Γ S} :=
  rfl

@[simp, grind =]
theorem mem_baseClosedSets_iff {Γ : Set (Implication α)} {S : Set α} :
    S ∈ baseClosedSets Γ ↔ SatisfiesBase Γ S :=
  Iff.rfl

/-- The full ground set `Set.univ` belongs to `PaperLib.Set.baseClosedSets Γ` for every `Γ`. -/
theorem univ_mem_baseClosedSets (Γ : Set (Implication α)) : Set.univ ∈ baseClosedSets Γ :=
  satisfiesBase_univ Γ

/-- `PaperLib.Set.baseClosedSets Γ` is closed under arbitrary set intersections `⋂₀ D`. -/
theorem sInter_mem_baseClosedSets {Γ : Set (Implication α)} {D : Set (Set α)}
    (hD : D ⊆ baseClosedSets Γ) : ⋂₀ D ∈ baseClosedSets Γ :=
  satisfiesBase_sInter hD

/-- `PaperLib.Set.baseClosedSets Γ` is closed under binary intersections. -/
theorem inter_mem_baseClosedSets {Γ : Set (Implication α)} {S T : Set α}
    (hS : S ∈ baseClosedSets Γ) (hT : T ∈ baseClosedSets Γ) : S ∩ T ∈ baseClosedSets Γ :=
  hS.inter hT

/-- For every subset `A : Set α`, its hull
`Set.convexityHull (PaperLib.Set.baseClosedSets Γ) A` satisfies `Γ`. -/
theorem convexityHull_baseClosedSets_mem (Γ : Set (Implication α)) (A : Set α) :
    convexityHull (baseClosedSets Γ) A ∈ baseClosedSets Γ :=
  convexityHull_mem_of_sInter (fun _ hD ↦ sInter_mem_baseClosedSets hD) A

/-- Antitonicity of `PaperLib.Set.baseClosedSets`: larger implication sets yield smaller closed-set
families. -/
theorem baseClosedSets_anti {Γ₁ Γ₂ : Set (Implication α)} (hsub : Γ₁ ⊆ Γ₂) :
    baseClosedSets Γ₂ ⊆ baseClosedSets Γ₁ :=
  fun _ hS ↦ hS.anti hsub

end Satisfaction

/-! ### 2. Forward Chaining and Stabilization -/

section ForwardChaining

variable {α : Type*}

/-- One step of forward chaining under an implication set `Γ`: adjoins to `Y` the conclusions of
all implications `r ∈ Γ` whose premise is contained in `Y`. -/
@[expose]
def forwardChainStep (Γ : Set (Implication α)) (Y : Set α) : Set α :=
  Y ∪ ⋃₀ {B : Set α | ∃ r ∈ Γ, r.premise ⊆ Y ∧ r.conclusion = B}

/-- Definitional equality for `PaperLib.Set.forwardChainStep`. -/
theorem forwardChainStep_def (Γ : Set (Implication α)) (Y : Set α) :
    forwardChainStep Γ Y = Y ∪ ⋃₀ {B : Set α | ∃ r ∈ Γ, r.premise ⊆ Y ∧ r.conclusion = B} :=
  rfl

@[grind =]
theorem mem_forwardChainStep_iff {Γ : Set (Implication α)} {Y : Set α} {x : α} :
    x ∈ forwardChainStep Γ Y ↔ x ∈ Y ∨ ∃ r ∈ Γ, r.premise ⊆ Y ∧ x ∈ r.conclusion := by
  simp only [forwardChainStep, mem_union, mem_sUnion, mem_ofPred_eq]
  exact or_congr_right ⟨fun ⟨_, ⟨r, hr, hprem, rfl⟩, hx⟩ ↦ ⟨r, hr, hprem, hx⟩,
    fun ⟨r, hr, hprem, hx⟩ ↦ ⟨r.conclusion, ⟨r, hr, hprem, rfl⟩, hx⟩⟩

/-- Every subset `Y` is contained in its single-step forward-chaining image
`PaperLib.Set.forwardChainStep Γ Y`. -/
theorem subset_forwardChainStep (Γ : Set (Implication α)) (Y : Set α) :
    Y ⊆ forwardChainStep Γ Y :=
  subset_union_left

/-- If `r ∈ Γ` and `r.premise ⊆ Y`, then `r.conclusion ⊆ PaperLib.Set.forwardChainStep Γ Y`. -/
theorem conclusion_subset_forwardChainStep {Γ : Set (Implication α)} {Y : Set α}
    {r : Implication α} (hr : r ∈ Γ) (hprem : r.premise ⊆ Y) :
    r.conclusion ⊆ forwardChainStep Γ Y :=
  fun _ hx ↦ mem_forwardChainStep_iff.mpr (Or.inr ⟨r, hr, hprem, hx⟩)

/-- Monotonicity of `PaperLib.Set.forwardChainStep` in the subset `Y`. -/
@[gcongr]
theorem forwardChainStep_mono {Γ : Set (Implication α)} {Y₁ Y₂ : Set α} (hY : Y₁ ⊆ Y₂) :
    forwardChainStep Γ Y₁ ⊆ forwardChainStep Γ Y₂ := by
  intro x hx
  rcases mem_forwardChainStep_iff.mp hx with hxY | ⟨r, hr, hprem, hxc⟩
  · exact subset_forwardChainStep Γ Y₂ (hY hxY)
  · exact conclusion_subset_forwardChainStep hr (hprem.trans hY) hxc

/-- A subset `Y` is a fixed point of `PaperLib.Set.forwardChainStep Γ` if and only if `Y` satisfies
`Γ`. -/
theorem forwardChainStep_eq_self_iff {Γ : Set (Implication α)} {Y : Set α} :
    forwardChainStep Γ Y = Y ↔ SatisfiesBase Γ Y := by
  refine ⟨fun hEq r hr hprem ↦ hEq ▸ conclusion_subset_forwardChainStep hr hprem, fun hY ↦ ?_⟩
  refine subset_antisymm (fun x hx ↦ ?_) (subset_forwardChainStep Γ Y)
  rcases mem_forwardChainStep_iff.mp hx with hxY | ⟨r, hr, hprem, hxc⟩
  · exact hxY
  · exact hY hr hprem hxc

/-- The iterated *forward-chaining* operator of `Γ`, defined as the countable union
`⋃ k : ℕ, (forwardChainStep Γ)^[k] A`. -/
@[expose]
def forwardChain (Γ : Set (Implication α)) (A : Set α) : Set α :=
  ⋃ k : ℕ, (forwardChainStep Γ)^[k] A

/-- Definitional equality for `PaperLib.Set.forwardChain`. -/
theorem forwardChain_def (Γ : Set (Implication α)) (A : Set α) :
    forwardChain Γ A = ⋃ k : ℕ, (forwardChainStep Γ)^[k] A :=
  rfl

@[grind =]
theorem mem_forwardChain_iff {Γ : Set (Implication α)} {A : Set α} {x : α} :
    x ∈ forwardChain Γ A ↔ ∃ k : ℕ, x ∈ (forwardChainStep Γ)^[k] A :=
  mem_iUnion

private lemma iterate_forwardChainStep_mono_nat (Γ : Set (Implication α)) (A : Set α) :
    Monotone (fun k : ℕ ↦ (forwardChainStep Γ)^[k] A) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact subset_forwardChainStep Γ _

private lemma iterate_forwardChainStep_mono {Γ : Set (Implication α)} {A₁ A₂ : Set α}
    (hA : A₁ ⊆ A₂) (k : ℕ) :
    (forwardChainStep Γ)^[k] A₁ ⊆ (forwardChainStep Γ)^[k] A₂ := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact forwardChainStep_mono ih

/-- Extensivity of `PaperLib.Set.forwardChain`: `A ⊆ PaperLib.Set.forwardChain Γ A`. -/
theorem subset_forwardChain (Γ : Set (Implication α)) (A : Set α) :
    A ⊆ forwardChain Γ A :=
  subset_iUnion_of_subset 0 Subset.rfl

/-- Monotonicity of `PaperLib.Set.forwardChain` with respect to set inclusion. -/
@[gcongr]
theorem forwardChain_mono {Γ : Set (Implication α)} {A₁ A₂ : Set α} (hA : A₁ ⊆ A₂) :
    forwardChain Γ A₁ ⊆ forwardChain Γ A₂ :=
  iUnion_mono fun k ↦ iterate_forwardChainStep_mono hA k

/-- Any subset `S` satisfying `Γ` and containing `A` also contains
`PaperLib.Set.forwardChain Γ A`. -/
theorem forwardChain_subset_of_satisfiesBase {Γ : Set (Implication α)} {A S : Set α}
    (hAS : A ⊆ S) (hS : SatisfiesBase Γ S) : forwardChain Γ A ⊆ S := by
  refine iUnion_subset fun k ↦ ?_
  induction k with
  | zero => exact hAS
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (forwardChainStep_mono ih).trans_eq (forwardChainStep_eq_self_iff.mpr hS)

/-- If `S` satisfies `Γ`, then `PaperLib.Set.forwardChain Γ S = S`. -/
theorem SatisfiesBase.forwardChain_eq {Γ : Set (Implication α)} {S : Set α}
    (hS : SatisfiesBase Γ S) : forwardChain Γ S = S :=
  subset_antisymm (forwardChain_subset_of_satisfiesBase Subset.rfl hS) (subset_forwardChain Γ S)

/-- Unconditionally, `PaperLib.Set.forwardChain Γ A` is contained in the closure hull
`Set.convexityHull (PaperLib.Set.baseClosedSets Γ) A`. -/
theorem forwardChain_subset_convexityHull_baseClosedSets (Γ : Set (Implication α)) (A : Set α) :
    forwardChain Γ A ⊆ convexityHull (baseClosedSets Γ) A :=
  forwardChain_subset_of_satisfiesBase (subset_convexityHull (baseClosedSets Γ) A)
    (convexityHull_baseClosedSets_mem Γ A)

/-- **Finite stabilization of forward chaining**: on a finite ground type `α`, there exists an
iteration index `k : ℕ` at which `(forwardChainStep Γ)^[k] A = forwardChain Γ A`. -/
theorem exists_iterate_forwardChainStep_eq_forwardChain [Finite α] (Γ : Set (Implication α))
    (A : Set α) : ∃ k : ℕ, (forwardChainStep Γ)^[k] A = forwardChain Γ A := by
  let D : Set (Set α) := range fun n : ℕ ↦ (forwardChainStep Γ)^[n] A
  obtain ⟨_, ⟨k, rfl⟩, hmax⟩ := D.toFinite.exists_maximal (range_nonempty _)
  refine ⟨k, subset_antisymm (subset_iUnion (fun n : ℕ ↦ (forwardChainStep Γ)^[n] A) k)
    (iUnion_subset fun n ↦ ?_)⟩
  have hkm : (forwardChainStep Γ)^[max k n] A ⊆ (forwardChainStep Γ)^[k] A :=
    hmax ⟨max k n, rfl⟩ (iterate_forwardChainStep_mono_nat Γ A (le_max_left k n))
  exact (iterate_forwardChainStep_mono_nat Γ A (le_max_right k n)).trans hkm

/-- On a finite ground type `α`, `PaperLib.Set.forwardChain Γ A` satisfies `Γ`. -/
theorem satisfiesBase_forwardChain [Finite α] (Γ : Set (Implication α)) (A : Set α) :
    SatisfiesBase Γ (forwardChain Γ A) := by
  obtain ⟨k, hk⟩ := exists_iterate_forwardChainStep_eq_forwardChain Γ A
  rw [← forwardChainStep_eq_self_iff]
  apply subset_antisymm _ (subset_forwardChainStep Γ _)
  calc
    forwardChainStep Γ (forwardChain Γ A)
      = (forwardChainStep Γ)^[k + 1] A := by rw [← hk, Function.iterate_succ_apply']
    _ ⊆ forwardChain Γ A := subset_iUnion (fun n : ℕ ↦ (forwardChainStep Γ)^[n] A) (k + 1)

/-- On a finite ground type `α`, forward chaining computes the exact closure hull of `A` in
`PaperLib.Set.baseClosedSets Γ`. -/
theorem forwardChain_eq_convexityHull_baseClosedSets [Finite α] (Γ : Set (Implication α))
    (A : Set α) : forwardChain Γ A = convexityHull (baseClosedSets Γ) A :=
  subset_antisymm (forwardChain_subset_convexityHull_baseClosedSets Γ A)
    (convexityHull_min (subset_forwardChain Γ A) (satisfiesBase_forwardChain Γ A))

/-- Idempotence of `PaperLib.Set.forwardChain` on a finite ground type `α`. -/
@[simp]
theorem forwardChain_idem [Finite α] (Γ : Set (Implication α)) (A : Set α) :
    forwardChain Γ (forwardChain Γ A) = forwardChain Γ A :=
  (satisfiesBase_forwardChain Γ A).forwardChain_eq

/-- On a finite ground type `α`, a subset `S` satisfies `Γ` if and only if `S` is a fixed point of
`PaperLib.Set.forwardChain Γ`. -/
theorem satisfiesBase_iff_forwardChain_eq_self [Finite α] {Γ : Set (Implication α)} {S : Set α} :
    SatisfiesBase Γ S ↔ forwardChain Γ S = S :=
  ⟨SatisfiesBase.forwardChain_eq, fun hEq ↦ hEq ▸ satisfiesBase_forwardChain Γ S⟩

end ForwardChaining

/-! ### 3. Validity, Implicational Bases, Equivalence, and Equivalence Classes -/

section BasesAndClasses

variable {α : Type*}

/-- An implication `r : PaperLib.Set.Implication α` is *valid* in a family `C : Set (Set α)` if
every member `K ∈ C` satisfies `r`. -/
@[expose]
def Implication.ValidIn (r : Implication α) (C : Set (Set α)) : Prop :=
  ∀ ⦃K : Set α⦄, K ∈ C → r.SatisfiedBy K

/-- Definitional equality for `PaperLib.Set.Implication.ValidIn`. -/
theorem Implication.validIn_def (r : Implication α) (C : Set (Set α)) :
    r.ValidIn C = ∀ ⦃K : Set α⦄, K ∈ C → r.SatisfiedBy K :=
  rfl

/-- Logical characterization of `PaperLib.Set.Implication.ValidIn`. -/
@[grind =]
theorem Implication.validIn_iff {r : Implication α} {C : Set (Set α)} :
    r.ValidIn C ↔ ∀ ⦃K : Set α⦄, K ∈ C → r.SatisfiedBy K :=
  Iff.rfl

/-- An implication `r` is valid in `C` if and only if its conclusion is contained in the hull
`Set.convexityHull C r.premise`. -/
theorem Implication.validIn_iff_subset_convexityHull {r : Implication α} {C : Set (Set α)} :
    r.ValidIn C ↔ r.conclusion ⊆ convexityHull C r.premise := by
  refine ⟨fun h x hx ↦ mem_convexityHull_iff.mpr fun K hK hprem ↦ h hK hprem hx,
    fun hsub K hK hprem ↦ hsub.trans (convexityHull_min hprem hK)⟩

/-- A collection of implications `Γ` is a *valid subbase* of `C : Set (Set α)` if every implication
`r ∈ Γ` is valid in `C`. -/
@[expose]
def ValidSubbase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  ∀ ⦃r : Implication α⦄, r ∈ Γ → r.ValidIn C

/-- Definitional equality for `PaperLib.Set.ValidSubbase`. -/
theorem validSubbase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    ValidSubbase C Γ = ∀ ⦃r : Implication α⦄, r ∈ Γ → r.ValidIn C :=
  rfl

/-- Logical characterization of `PaperLib.Set.ValidSubbase`. -/
@[grind =]
theorem validSubbase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    ValidSubbase C Γ ↔ ∀ ⦃r : Implication α⦄, r ∈ Γ → r.ValidIn C :=
  Iff.rfl

@[simp]
theorem validSubbase_empty (C : Set (Set α)) : ValidSubbase C ∅ :=
  fun _ hr ↦ False.elim hr

/-- Antitonicity of `PaperLib.Set.ValidSubbase` in the implication set: any subset of a valid
subbase of `C` is again a valid subbase of `C`. -/
theorem ValidSubbase.anti {C : Set (Set α)} {Γ₁ Γ₂ : Set (Implication α)} (hsub : Γ₁ ⊆ Γ₂)
    (hΓ : ValidSubbase C Γ₂) : ValidSubbase C Γ₁ :=
  fun _ hr ↦ hΓ (hsub hr)

/-- `Γ` is a valid subbase of `C` if and only if `C ⊆ PaperLib.Set.baseClosedSets Γ`. -/
theorem validSubbase_iff_subset_baseClosedSets {C : Set (Set α)} {Γ : Set (Implication α)} :
    ValidSubbase C Γ ↔ C ⊆ baseClosedSets Γ :=
  ⟨fun h _ hK _ hr ↦ h hr hK, fun hsub _ hr _ hK ↦ hsub hK hr⟩

/-- If `Γ` is a valid subbase of `C`, then forward chaining under `Γ` is bounded above by
`Set.convexityHull C`. -/
theorem ValidSubbase.forwardChain_subset_convexityHull {C : Set (Set α)}
    {Γ : Set (Implication α)} (hΓ : ValidSubbase C Γ) (A : Set α) :
    forwardChain Γ A ⊆ convexityHull C A :=
  fun _ hx ↦ mem_convexityHull_iff.mpr fun _ hK hAK ↦
    forwardChain_subset_of_satisfiesBase hAK (validSubbase_iff_subset_baseClosedSets.mp hΓ hK) hx

/-- A collection of implications `Γ` is an *implicational base* of `C : Set (Set α)` if the family
`PaperLib.Set.baseClosedSets Γ` of subsets satisfying `Γ` is equal to `C`. -/
@[expose]
def IsImplicationalBase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  baseClosedSets Γ = C

/-- Definitional equality for `PaperLib.Set.IsImplicationalBase`. -/
theorem isImplicationalBase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    IsImplicationalBase C Γ = (baseClosedSets Γ = C) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsImplicationalBase`. -/
@[grind =]
theorem isImplicationalBase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    IsImplicationalBase C Γ ↔ baseClosedSets Γ = C :=
  Iff.rfl

/-- Under `PaperLib.Set.IsImplicationalBase C Γ`, membership in `C` is equivalent to
`PaperLib.Set.SatisfiesBase Γ`. -/
theorem IsImplicationalBase.mem_iff_satisfiesBase {C : Set (Set α)} {Γ : Set (Implication α)}
    (h : IsImplicationalBase C Γ) {S : Set α} : S ∈ C ↔ SatisfiesBase Γ S := by
  rw [← h, mem_baseClosedSets_iff]

/-- Every implicational base of `C` is a valid subbase of `C`. -/
theorem IsImplicationalBase.validSubbase {C : Set (Set α)} {Γ : Set (Implication α)}
    (h : IsImplicationalBase C Γ) : ValidSubbase C Γ :=
  validSubbase_iff_subset_baseClosedSets.mpr h.symm.subset

/-- On a finite ground type `α`, if `Γ` is an implicational base of `C`, then `Set.convexityHull C`
coincides with `PaperLib.Set.forwardChain Γ`. -/
theorem IsImplicationalBase.convexityHull_eq_forwardChain [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (h : IsImplicationalBase C Γ) (A : Set α) :
    convexityHull C A = forwardChain Γ A := by
  rw [← h, forwardChain_eq_convexityHull_baseClosedSets]

/-- Two implication sets `Γ₁` and `Γ₂` are *equivalent bases* if they induce the same closed-set
family `PaperLib.Set.baseClosedSets Γ₁ = PaperLib.Set.baseClosedSets Γ₂`. -/
@[expose]
def AreEquivalentBases (Γ₁ Γ₂ : Set (Implication α)) : Prop :=
  baseClosedSets Γ₁ = baseClosedSets Γ₂

/-- Definitional equality for `PaperLib.Set.AreEquivalentBases`. -/
theorem areEquivalentBases_def (Γ₁ Γ₂ : Set (Implication α)) :
    AreEquivalentBases Γ₁ Γ₂ = (baseClosedSets Γ₁ = baseClosedSets Γ₂) :=
  rfl

/-- Logical characterization of `PaperLib.Set.AreEquivalentBases`. -/
@[grind =]
theorem areEquivalentBases_iff {Γ₁ Γ₂ : Set (Implication α)} :
    AreEquivalentBases Γ₁ Γ₂ ↔ baseClosedSets Γ₁ = baseClosedSets Γ₂ :=
  Iff.rfl

/-- Reflexivity of `PaperLib.Set.AreEquivalentBases`. -/
@[refl]
theorem AreEquivalentBases.refl (Γ : Set (Implication α)) : AreEquivalentBases Γ Γ :=
  rfl

/-- Symmetry of `PaperLib.Set.AreEquivalentBases`. -/
@[symm]
theorem AreEquivalentBases.symm {Γ₁ Γ₂ : Set (Implication α)} (h : AreEquivalentBases Γ₁ Γ₂) :
    AreEquivalentBases Γ₂ Γ₁ :=
  Eq.symm h

/-- Transitivity of `PaperLib.Set.AreEquivalentBases`. -/
@[trans]
theorem AreEquivalentBases.trans {Γ₁ Γ₂ Γ₃ : Set (Implication α)}
    (h₁₂ : AreEquivalentBases Γ₁ Γ₂) (h₂₃ : AreEquivalentBases Γ₂ Γ₃) :
    AreEquivalentBases Γ₁ Γ₃ :=
  Eq.trans h₁₂ h₂₃

/-- Equivalent implication sets represent the exact same families `C`. -/
theorem AreEquivalentBases.isImplicationalBase_iff {C : Set (Set α)}
    {Γ₁ Γ₂ : Set (Implication α)} (h : AreEquivalentBases Γ₁ Γ₂) :
    IsImplicationalBase C Γ₁ ↔ IsImplicationalBase C Γ₂ := by
  rw [PaperLib.Set.isImplicationalBase_iff, PaperLib.Set.isImplicationalBase_iff,
    areEquivalentBases_iff.mp h]

/-- The *premise-closure class* of `Γ` indexed by `K : Set α` relative to `C : Set (Set α)`,
consisting of all implications `r ∈ Γ` whose premise has `C`-hull equal to `K`. -/
@[expose]
def implicationClass (C : Set (Set α)) (Γ : Set (Implication α)) (K : Set α) :
    Set (Implication α) :=
  {r ∈ Γ | convexityHull C r.premise = K}

/-- Definitional equality for `PaperLib.Set.implicationClass`. -/
theorem implicationClass_def (C : Set (Set α)) (Γ : Set (Implication α)) (K : Set α) :
    implicationClass C Γ K = {r ∈ Γ | convexityHull C r.premise = K} :=
  rfl

@[simp, grind =]
theorem mem_implicationClass_iff {C : Set (Set α)} {Γ : Set (Implication α)} {K : Set α}
    {r : Implication α} :
    r ∈ implicationClass C Γ K ↔ r ∈ Γ ∧ convexityHull C r.premise = K :=
  Iff.rfl

@[simp]
theorem implicationClass_empty (C : Set (Set α)) (K : Set α) :
    implicationClass C ∅ K = ∅ := by
  ext
  simp

/-- Every premise-closure class `PaperLib.Set.implicationClass C Γ K` is a subset of `Γ`. -/
theorem implicationClass_subset (C : Set (Set α)) (Γ : Set (Implication α)) (K : Set α) :
    implicationClass C Γ K ⊆ Γ :=
  fun _ hr ↦ hr.1

/-- Premise-closure classes associated to distinct target hulls `K₁ ≠ K₂` are disjoint. -/
theorem disjoint_implicationClass_of_ne {C : Set (Set α)} {Γ : Set (Implication α)}
    {K₁ K₂ : Set α} (hne : K₁ ≠ K₂) :
    Disjoint (implicationClass C Γ K₁) (implicationClass C Γ K₂) :=
  disjoint_left.mpr fun _ hr₁ hr₂ ↦ hne (hr₁.2.symm.trans hr₂.2)

/-- The family `K ↦ PaperLib.Set.implicationClass C Γ K` is pairwise disjoint. -/
theorem pairwise_disjoint_implicationClass (C : Set (Set α)) (Γ : Set (Implication α)) :
    Pairwise (Function.onFun Disjoint (implicationClass C Γ)) :=
  fun _ _ hne ↦ disjoint_implicationClass_of_ne hne

/-- Every implication set `Γ` is partitioned by its premise-closure classes over `K : Set α`. -/
theorem iUnion_implicationClass_eq (C : Set (Set α)) (Γ : Set (Implication α)) :
    (⋃ K : Set α, implicationClass C Γ K) = Γ := by
  ext r
  simp

/-- The collection of nonempty premise-closure *equivalence classes* of `Γ` with respect to `C`. -/
@[expose]
def implicationEquivClasses (C : Set (Set α)) (Γ : Set (Implication α)) :
    Set (Set (Implication α)) :=
  {E : Set (Implication α) | E.Nonempty ∧ ∃ K : Set α, E = implicationClass C Γ K}

/-- Definitional equality for `PaperLib.Set.implicationEquivClasses`. -/
theorem implicationEquivClasses_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    implicationEquivClasses C Γ =
      {E : Set (Implication α) | E.Nonempty ∧ ∃ K : Set α, E = implicationClass C Γ K} :=
  rfl

@[grind =]
theorem mem_implicationEquivClasses_iff {C : Set (Set α)} {Γ : Set (Implication α)}
    {E : Set (Implication α)} :
    E ∈ implicationEquivClasses C Γ ↔ E.Nonempty ∧ ∃ K : Set α, E = implicationClass C Γ K :=
  Iff.rfl

/-- Every equivalence class `E ∈ PaperLib.Set.implicationEquivClasses C Γ` is a subset of `Γ`. -/
theorem subset_of_mem_implicationEquivClasses {C : Set (Set α)} {Γ E : Set (Implication α)}
    (hE : E ∈ implicationEquivClasses C Γ) : E ⊆ Γ := by
  rcases hE with ⟨_, K, rfl⟩
  exact implicationClass_subset C Γ K

/-- The union of all nonempty equivalence classes in `PaperLib.Set.implicationEquivClasses C Γ`
equals `Γ`. -/
theorem sUnion_implicationEquivClasses_eq (C : Set (Set α)) (Γ : Set (Implication α)) :
    ⋃₀ implicationEquivClasses C Γ = Γ := by
  ext r
  refine ⟨fun ⟨E, hE, hrE⟩ ↦ subset_of_mem_implicationEquivClasses hE hrE, fun hr ↦ ?_⟩
  refine ⟨implicationClass C Γ (convexityHull C r.premise),
    ⟨⟨r, hr, rfl⟩, convexityHull C r.premise, rfl⟩, hr, rfl⟩

end BasesAndClasses

/-! ### 4. Size Measures, Minimality, Optimality, and Reducibility -/

section SizesAndOptimality

variable {α : Type*}

/-- The *left-size* `‖Γ‖_ℓ` of an implication set `Γ`, defined via `∑ᶠ` and `Set.ncard` as the sum
of premise cardinalities over `r ∈ Γ` (intended for finite bases / `[Finite α]`). -/
@[expose]
noncomputable def leftSize (Γ : Set (Implication α)) : ℕ :=
  ∑ᶠ r ∈ Γ, r.premise.ncard

/-- Definitional equality for `PaperLib.Set.leftSize`. -/
theorem leftSize_def (Γ : Set (Implication α)) :
    leftSize Γ = ∑ᶠ r ∈ Γ, r.premise.ncard :=
  rfl

/-- The *right-size* `‖Γ‖_r` of an implication set `Γ`, defined via `∑ᶠ` and `Set.ncard` as the sum
of conclusion cardinalities over `r ∈ Γ` (intended for finite bases / `[Finite α]`). -/
@[expose]
noncomputable def rightSize (Γ : Set (Implication α)) : ℕ :=
  ∑ᶠ r ∈ Γ, r.conclusion.ncard

/-- Definitional equality for `PaperLib.Set.rightSize`. -/
theorem rightSize_def (Γ : Set (Implication α)) :
    rightSize Γ = ∑ᶠ r ∈ Γ, r.conclusion.ncard :=
  rfl

/-- The *total size* `‖Γ‖` of an implication set `Γ`, defined via `∑ᶠ` and `Set.ncard` as
`∑ᶠ r ∈ Γ, (r.premise.ncard + r.conclusion.ncard)` (intended for finite bases / `[Finite α]`). -/
@[expose]
noncomputable def totalSize (Γ : Set (Implication α)) : ℕ :=
  ∑ᶠ r ∈ Γ, (r.premise.ncard + r.conclusion.ncard)

/-- Definitional equality for `PaperLib.Set.totalSize`. -/
theorem totalSize_def (Γ : Set (Implication α)) :
    totalSize Γ = ∑ᶠ r ∈ Γ, (r.premise.ncard + r.conclusion.ncard) :=
  rfl

@[simp, grind =]
theorem leftSize_empty : leftSize (∅ : Set (Implication α)) = 0 :=
  finsum_mem_empty

@[simp, grind =]
theorem rightSize_empty : rightSize (∅ : Set (Implication α)) = 0 :=
  finsum_mem_empty

@[simp, grind =]
theorem totalSize_empty : totalSize (∅ : Set (Implication α)) = 0 :=
  finsum_mem_empty

@[simp, grind =]
theorem leftSize_singleton (r : Implication α) : leftSize {r} = r.premise.ncard :=
  finsum_mem_singleton

@[simp, grind =]
theorem rightSize_singleton (r : Implication α) : rightSize {r} = r.conclusion.ncard :=
  finsum_mem_singleton

@[simp, grind =]
theorem totalSize_singleton (r : Implication α) :
    totalSize {r} = r.premise.ncard + r.conclusion.ncard :=
  finsum_mem_singleton

/-- On a finite ground type `α`, inserting a fresh implication `r ∉ Γ` adds `r.premise.ncard` to
`PaperLib.Set.leftSize`. -/
theorem leftSize_insert [Finite α] {Γ : Set (Implication α)} {r : Implication α} (hr : r ∉ Γ) :
    leftSize (insert r Γ) = r.premise.ncard + leftSize Γ :=
  finsum_mem_insert _ hr Γ.toFinite

/-- On a finite ground type `α`, inserting a fresh implication `r ∉ Γ` adds `r.conclusion.ncard` to
`PaperLib.Set.rightSize`. -/
theorem rightSize_insert [Finite α] {Γ : Set (Implication α)} {r : Implication α} (hr : r ∉ Γ) :
    rightSize (insert r Γ) = r.conclusion.ncard + rightSize Γ :=
  finsum_mem_insert _ hr Γ.toFinite

/-- On a finite ground type `α`, inserting a fresh implication `r ∉ Γ` adds
`r.premise.ncard + r.conclusion.ncard` to `PaperLib.Set.totalSize`. -/
theorem totalSize_insert [Finite α] {Γ : Set (Implication α)} {r : Implication α} (hr : r ∉ Γ) :
    totalSize (insert r Γ) = (r.premise.ncard + r.conclusion.ncard) + totalSize Γ :=
  finsum_mem_insert _ hr Γ.toFinite

/-- Disjoint-union additivity of `PaperLib.Set.leftSize` on a finite ground type `α`. -/
theorem leftSize_union [Finite α] {Γ₁ Γ₂ : Set (Implication α)} (hd : Disjoint Γ₁ Γ₂) :
    leftSize (Γ₁ ∪ Γ₂) = leftSize Γ₁ + leftSize Γ₂ :=
  finsum_mem_union hd Γ₁.toFinite Γ₂.toFinite

/-- Disjoint-union additivity of `PaperLib.Set.rightSize` on a finite ground type `α`. -/
theorem rightSize_union [Finite α] {Γ₁ Γ₂ : Set (Implication α)} (hd : Disjoint Γ₁ Γ₂) :
    rightSize (Γ₁ ∪ Γ₂) = rightSize Γ₁ + rightSize Γ₂ :=
  finsum_mem_union hd Γ₁.toFinite Γ₂.toFinite

/-- Disjoint-union additivity of `PaperLib.Set.totalSize` on a finite ground type `α`. -/
theorem totalSize_union [Finite α] {Γ₁ Γ₂ : Set (Implication α)} (hd : Disjoint Γ₁ Γ₂) :
    totalSize (Γ₁ ∪ Γ₂) = totalSize Γ₁ + totalSize Γ₂ :=
  finsum_mem_union hd Γ₁.toFinite Γ₂.toFinite

/-- Monotonicity of `PaperLib.Set.leftSize` under set inclusion on a finite ground type `α`. -/
@[gcongr]
theorem leftSize_mono [Finite α] {Γ₁ Γ₂ : Set (Implication α)} (hsub : Γ₁ ⊆ Γ₂) :
    leftSize Γ₁ ≤ leftSize Γ₂ := by
  rw [← union_sdiff_cancel hsub, leftSize_union disjoint_sdiff_right]
  exact Nat.le_add_right _ _

/-- Monotonicity of `PaperLib.Set.rightSize` under set inclusion on a finite ground type `α`. -/
@[gcongr]
theorem rightSize_mono [Finite α] {Γ₁ Γ₂ : Set (Implication α)} (hsub : Γ₁ ⊆ Γ₂) :
    rightSize Γ₁ ≤ rightSize Γ₂ := by
  rw [← union_sdiff_cancel hsub, rightSize_union disjoint_sdiff_right]
  exact Nat.le_add_right _ _

/-- Monotonicity of `PaperLib.Set.totalSize` under set inclusion on a finite ground type `α`. -/
@[gcongr]
theorem totalSize_mono [Finite α] {Γ₁ Γ₂ : Set (Implication α)} (hsub : Γ₁ ⊆ Γ₂) :
    totalSize Γ₁ ≤ totalSize Γ₂ := by
  rw [← union_sdiff_cancel hsub, totalSize_union disjoint_sdiff_right]
  exact Nat.le_add_right _ _

/-- Subadditivity of `PaperLib.Set.totalSize` under arbitrary binary union on a finite ground type
`α`. -/
theorem totalSize_union_le [Finite α] (Γ₁ Γ₂ : Set (Implication α)) :
    totalSize (Γ₁ ∪ Γ₂) ≤ totalSize Γ₁ + totalSize Γ₂ := by
  have h := finsum_mem_union_inter (f := fun r : Implication α ↦
    r.premise.ncard + r.conclusion.ncard) Γ₁.toFinite Γ₂.toFinite
  exact Nat.le.intro h

/-- On a finite ground type `α`, the total size of `Γ` equals
`PaperLib.Set.leftSize Γ + PaperLib.Set.rightSize Γ`. -/
theorem totalSize_eq_leftSize_add_rightSize [Finite α] (Γ : Set (Implication α)) :
    totalSize Γ = leftSize Γ + rightSize Γ :=
  finsum_mem_add_distrib Γ.toFinite

/-- Class-partition additivity of `PaperLib.Set.leftSize` across premise-closure classes on
`[Finite α]`. -/
theorem leftSize_eq_finsum_implicationClass [Finite α] (C : Set (Set α))
    (Γ : Set (Implication α)) :
    leftSize Γ = ∑ᶠ K : Set α, leftSize (implicationClass C Γ K) := by
  conv_lhs => rw [← iUnion_implicationClass_eq C Γ]
  rw [leftSize_def, finsum_mem_iUnion (pairwise_disjoint_implicationClass C Γ)
    fun K ↦ (implicationClass C Γ K).toFinite]
  rfl

/-- Class-partition additivity of `PaperLib.Set.rightSize` across premise-closure classes on
`[Finite α]`. -/
theorem rightSize_eq_finsum_implicationClass [Finite α] (C : Set (Set α))
    (Γ : Set (Implication α)) :
    rightSize Γ = ∑ᶠ K : Set α, rightSize (implicationClass C Γ K) := by
  conv_lhs => rw [← iUnion_implicationClass_eq C Γ]
  rw [rightSize_def, finsum_mem_iUnion (pairwise_disjoint_implicationClass C Γ)
    fun K ↦ (implicationClass C Γ K).toFinite]
  rfl

/-- Class-partition additivity of `PaperLib.Set.totalSize` across premise-closure classes on
`[Finite α]`. -/
theorem totalSize_eq_finsum_implicationClass [Finite α] (C : Set (Set α))
    (Γ : Set (Implication α)) :
    totalSize Γ = ∑ᶠ K : Set α, totalSize (implicationClass C Γ K) := by
  conv_lhs => rw [← iUnion_implicationClass_eq C Γ]
  rw [totalSize_def, finsum_mem_iUnion (pairwise_disjoint_implicationClass C Γ)
    fun K ↦ (implicationClass C Γ K).toFinite]
  rfl

/-- An implicational base `Γ` of `C` is *minimum* if it minimizes implication cardinality `Γ.ncard`
among all implicational bases of `C` (intended for finite bases / `[Finite α]`). -/
@[expose]
def IsMinimumBase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧
    ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → Γ.ncard ≤ Γ'.ncard

/-- Definitional equality for `PaperLib.Set.IsMinimumBase`. -/
theorem isMinimumBase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    IsMinimumBase C Γ =
      (IsImplicationalBase C Γ ∧
        ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → Γ.ncard ≤ Γ'.ncard) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsMinimumBase`. -/
@[grind =]
theorem isMinimumBase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    IsMinimumBase C Γ ↔
      IsImplicationalBase C Γ ∧
        ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → Γ.ncard ≤ Γ'.ncard :=
  Iff.rfl

/-- An implicational base `Γ` of `C` is *left-optimum* if it minimizes `PaperLib.Set.leftSize`
among all implicational bases of `C` (intended for finite bases / `[Finite α]`). -/
@[expose]
def IsLeftOptimumBase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧
    ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → leftSize Γ ≤ leftSize Γ'

/-- Definitional equality for `PaperLib.Set.IsLeftOptimumBase`. -/
theorem isLeftOptimumBase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    IsLeftOptimumBase C Γ =
      (IsImplicationalBase C Γ ∧
        ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → leftSize Γ ≤ leftSize Γ') :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsLeftOptimumBase`. -/
@[grind =]
theorem isLeftOptimumBase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    IsLeftOptimumBase C Γ ↔
      IsImplicationalBase C Γ ∧
        ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → leftSize Γ ≤ leftSize Γ' :=
  Iff.rfl

/-- An implicational base `Γ` of `C` is *right-optimum* if it minimizes `PaperLib.Set.rightSize`
among all implicational bases of `C` (intended for finite bases / `[Finite α]`). -/
@[expose]
def IsRightOptimumBase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧
    ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → rightSize Γ ≤ rightSize Γ'

/-- Definitional equality for `PaperLib.Set.IsRightOptimumBase`. -/
theorem isRightOptimumBase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    IsRightOptimumBase C Γ =
      (IsImplicationalBase C Γ ∧
        ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → rightSize Γ ≤ rightSize Γ') :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsRightOptimumBase`. -/
@[grind =]
theorem isRightOptimumBase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    IsRightOptimumBase C Γ ↔
      IsImplicationalBase C Γ ∧
        ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → rightSize Γ ≤ rightSize Γ' :=
  Iff.rfl

/-- An implicational base `Γ` of `C` is *optimum* if it minimizes `PaperLib.Set.totalSize` among
all implicational bases of `C` (intended for finite bases / `[Finite α]`). -/
@[expose]
def IsOptimumBase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧
    ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → totalSize Γ ≤ totalSize Γ'

/-- Definitional equality for `PaperLib.Set.IsOptimumBase`. -/
theorem isOptimumBase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    IsOptimumBase C Γ =
      (IsImplicationalBase C Γ ∧
        ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → totalSize Γ ≤ totalSize Γ') :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsOptimumBase`. -/
@[grind =]
theorem isOptimumBase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    IsOptimumBase C Γ ↔
      IsImplicationalBase C Γ ∧
        ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' → totalSize Γ ≤ totalSize Γ' :=
  Iff.rfl

/-- On a finite ground type `α`, any base that is simultaneously left-optimum and right-optimum is
optimum. -/
theorem isOptimumBase_of_isLeftOptimumBase_of_isRightOptimumBase [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hL : IsLeftOptimumBase C Γ) (hR : IsRightOptimumBase C Γ) :
    IsOptimumBase C Γ := by
  refine ⟨hL.1, fun Γ' hΓ' ↦ ?_⟩
  rw [totalSize_eq_leftSize_add_rightSize, totalSize_eq_leftSize_add_rightSize]
  exact Nat.add_le_add (hL.2 hΓ') (hR.2 hΓ')

/-- An equivalence class `E` of `Γ` relative to `C` is *optimum* if `E` belongs to
`PaperLib.Set.implicationEquivClasses C Γ` and no replacement `E'` making `(Γ \ E) ∪ E'` an
implicational base of `C` has strictly smaller `PaperLib.Set.totalSize` (intended for finite bases
/ `[Finite α]`). -/
@[expose]
def IsOptimumEquivClass (C : Set (Set α)) (Γ E : Set (Implication α)) : Prop :=
  E ∈ implicationEquivClasses C Γ ∧
    ∀ ⦃E' : Set (Implication α)⦄, IsImplicationalBase C ((Γ \ E) ∪ E') →
      totalSize E ≤ totalSize E'

/-- Definitional equality for `PaperLib.Set.IsOptimumEquivClass`. -/
theorem isOptimumEquivClass_def (C : Set (Set α)) (Γ E : Set (Implication α)) :
    IsOptimumEquivClass C Γ E =
      (E ∈ implicationEquivClasses C Γ ∧
        ∀ ⦃E' : Set (Implication α)⦄, IsImplicationalBase C ((Γ \ E) ∪ E') →
          totalSize E ≤ totalSize E') :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsOptimumEquivClass`. -/
@[grind =]
theorem isOptimumEquivClass_iff {C : Set (Set α)} {Γ E : Set (Implication α)} :
    IsOptimumEquivClass C Γ E ↔
      E ∈ implicationEquivClasses C Γ ∧
        ∀ ⦃E' : Set (Implication α)⦄, IsImplicationalBase C ((Γ \ E) ∪ E') →
          totalSize E ≤ totalSize E' :=
  Iff.rfl

/-- An implicational base `Γ` of `C` is *left-reduced* if replacing the premise of any implication
`r ∈ Γ` by a strict subset `A' ⊂ r.premise` ceases to yield an implicational base of `C`. -/
@[expose]
def IsLeftReducedBase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧
    ∀ ⦃r : Implication α⦄, r ∈ Γ → ∀ ⦃A' : Set α⦄, A' ⊂ r.premise →
      ¬ IsImplicationalBase C ((Γ \ {r}) ∪ {⟨A', r.conclusion⟩})

/-- Definitional equality for `PaperLib.Set.IsLeftReducedBase`. -/
theorem isLeftReducedBase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    IsLeftReducedBase C Γ =
      (IsImplicationalBase C Γ ∧
        ∀ ⦃r : Implication α⦄, r ∈ Γ → ∀ ⦃A' : Set α⦄, A' ⊂ r.premise →
          ¬ IsImplicationalBase C ((Γ \ {r}) ∪ {⟨A', r.conclusion⟩})) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsLeftReducedBase`. -/
@[grind =]
theorem isLeftReducedBase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    IsLeftReducedBase C Γ ↔
      IsImplicationalBase C Γ ∧
        ∀ ⦃r : Implication α⦄, r ∈ Γ → ∀ ⦃A' : Set α⦄, A' ⊂ r.premise →
          ¬ IsImplicationalBase C ((Γ \ {r}) ∪ {⟨A', r.conclusion⟩}) :=
  Iff.rfl

/-- An implicational base `Γ` of `C` is *right-reduced* if replacing the conclusion of any
implication `r ∈ Γ` by a strict subset `B' ⊂ r.conclusion` ceases to yield an implicational base of
`C`. -/
@[expose]
def IsRightReducedBase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧
    ∀ ⦃r : Implication α⦄, r ∈ Γ → ∀ ⦃B' : Set α⦄, B' ⊂ r.conclusion →
      ¬ IsImplicationalBase C ((Γ \ {r}) ∪ {⟨r.premise, B'⟩})

/-- Definitional equality for `PaperLib.Set.IsRightReducedBase`. -/
theorem isRightReducedBase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    IsRightReducedBase C Γ =
      (IsImplicationalBase C Γ ∧
        ∀ ⦃r : Implication α⦄, r ∈ Γ → ∀ ⦃B' : Set α⦄, B' ⊂ r.conclusion →
          ¬ IsImplicationalBase C ((Γ \ {r}) ∪ {⟨r.premise, B'⟩})) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsRightReducedBase`. -/
@[grind =]
theorem isRightReducedBase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    IsRightReducedBase C Γ ↔
      IsImplicationalBase C Γ ∧
        ∀ ⦃r : Implication α⦄, r ∈ Γ → ∀ ⦃B' : Set α⦄, B' ⊂ r.conclusion →
          ¬ IsImplicationalBase C ((Γ \ {r}) ∪ {⟨r.premise, B'⟩}) :=
  Iff.rfl

/-- An implicational base `Γ` of `C` is *reduced* if it is both left-reduced and right-reduced. -/
@[expose]
def IsReducedBase (C : Set (Set α)) (Γ : Set (Implication α)) : Prop :=
  IsLeftReducedBase C Γ ∧ IsRightReducedBase C Γ

/-- Definitional equality for `PaperLib.Set.IsReducedBase`. -/
theorem isReducedBase_def (C : Set (Set α)) (Γ : Set (Implication α)) :
    IsReducedBase C Γ = (IsLeftReducedBase C Γ ∧ IsRightReducedBase C Γ) :=
  rfl

/-- Logical characterization of `PaperLib.Set.IsReducedBase`. -/
@[grind =]
theorem isReducedBase_iff {C : Set (Set α)} {Γ : Set (Implication α)} :
    IsReducedBase C Γ ↔ IsLeftReducedBase C Γ ∧ IsRightReducedBase C Γ :=
  Iff.rfl

private lemma finsum_replace_singleton_lt [Finite α] {f : Implication α → ℕ}
    {Γ : Set (Implication α)} {r r' : Implication α} (hr : r ∈ Γ) (hlt : f r' < f r) :
    (∑ᶠ x ∈ (Γ \ {r}) ∪ {r'}, f x) < ∑ᶠ x ∈ Γ, f x := by
  have hΓ : (∑ᶠ x ∈ Γ, f x) = f r + ∑ᶠ x ∈ Γ \ {r}, f x := by
    conv_lhs => rw [← insert_sdiff_self_of_mem hr]
    exact finsum_mem_insert f (fun h ↦ h.2 rfl) (Γ \ {r}).toFinite
  rw [union_singleton, hΓ]
  by_cases hmem : r' ∈ Γ \ {r}
  · rw [insert_eq_of_mem hmem]
    exact Nat.lt_add_of_pos_left (Nat.zero_lt_of_lt hlt)
  · rw [finsum_mem_insert f hmem (Γ \ {r}).toFinite]
    exact Nat.add_lt_add_right hlt _

/-- On a finite ground type `α`, every left-optimum implicational base is left-reduced. -/
theorem IsLeftOptimumBase.isLeftReducedBase [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hL : IsLeftOptimumBase C Γ) : IsLeftReducedBase C Γ := by
  refine ⟨hL.1, fun r hr A' hA' hBase' ↦ ?_⟩
  have hlt : leftSize ((Γ \ {r}) ∪ {⟨A', r.conclusion⟩}) < leftSize Γ :=
    finsum_replace_singleton_lt hr (ncard_lt_ncard hA')
  exact Nat.not_le_of_gt hlt (hL.2 hBase')

/-- On a finite ground type `α`, every right-optimum implicational base is right-reduced. -/
theorem IsRightOptimumBase.isRightReducedBase [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hR : IsRightOptimumBase C Γ) : IsRightReducedBase C Γ := by
  refine ⟨hR.1, fun r hr B' hB' hBase' ↦ ?_⟩
  have hlt : rightSize ((Γ \ {r}) ∪ {⟨r.premise, B'⟩}) < rightSize Γ :=
    finsum_replace_singleton_lt hr (ncard_lt_ncard hB')
  exact Nat.not_le_of_gt hlt (hR.2 hBase')

/-- On a finite ground type `α`, every optimum implicational base is reduced. -/
theorem IsOptimumBase.isReducedBase [Finite α] {C : Set (Set α)} {Γ : Set (Implication α)}
    (hOpt : IsOptimumBase C Γ) : IsReducedBase C Γ := by
  refine ⟨⟨hOpt.1, fun r hr A' hA' hBase' ↦ ?_⟩, ⟨hOpt.1, fun r hr B' hB' hBase' ↦ ?_⟩⟩
  · have hlt : totalSize ((Γ \ {r}) ∪ {⟨A', r.conclusion⟩}) < totalSize Γ :=
      finsum_replace_singleton_lt hr (Nat.add_lt_add_right (ncard_lt_ncard hA') _)
    exact Nat.not_le_of_gt hlt (hOpt.2 hBase')
  · have hlt : totalSize ((Γ \ {r}) ∪ {⟨r.premise, B'⟩}) < totalSize Γ :=
      finsum_replace_singleton_lt hr (Nat.add_lt_add_left (ncard_lt_ncard hB') _)
    exact Nat.not_le_of_gt hlt (hOpt.2 hBase')

end SizesAndOptimality

/-! ### 5. Concrete `Fin 3` Benchmark and Separation Witnesses -/

section Witnesses

/-- The two-implication base `{{1} → {0}, {2} → {1}}` on `Fin 3`, witnessing an optimum and reduced
implicational base of the chain convex geometry `Set.chainConvexityFin3`. -/
@[expose]
def chainOptimumBaseFin3 : Set (Implication (Fin 3)) :=
  {⟨{1}, {0}⟩, ⟨{2}, {1}⟩}

/-- Definitional equality for `PaperLib.Set.chainOptimumBaseFin3`. -/
theorem chainOptimumBaseFin3_def :
    chainOptimumBaseFin3 = {⟨{1}, {0}⟩, ⟨{2}, {1}⟩} :=
  rfl

/-- The two-implication base `{{1} → {0}, {2} → {0, 1}}` on `Fin 3`, which is equivalent to
`PaperLib.Set.chainOptimumBaseFin3`, minimum, and left-optimum, yet neither right-reduced nor
optimum. -/
@[expose]
def chainFullBaseFin3 : Set (Implication (Fin 3)) :=
  {⟨{1}, {0}⟩, ⟨{2}, {0, 1}⟩}

/-- Definitional equality for `PaperLib.Set.chainFullBaseFin3`. -/
theorem chainFullBaseFin3_def :
    chainFullBaseFin3 = {⟨{1}, {0}⟩, ⟨{2}, {0, 1}⟩} :=
  rfl

private lemma mem_chainConvexityFin3_iff_imp {S : Set (Fin 3)} :
    S ∈ chainConvexityFin3 ↔
      ((1 : Fin 3) ∈ S → (0 : Fin 3) ∈ S) ∧ ((2 : Fin 3) ∈ S → (1 : Fin 3) ∈ S) := by
  rw [mem_chainConvexityFin3_iff]
  refine ⟨?_, fun ⟨h10, h21⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · by_cases h2 : (2 : Fin 3) ∈ S
    · right; right; right
      have h1 : (1 : Fin 3) ∈ S := h21 h2
      have h0 : (0 : Fin 3) ∈ S := h10 h1
      ext x; fin_cases x <;> simp [h0, h1, h2]
    · by_cases h1 : (1 : Fin 3) ∈ S
      · right; right; left
        have h0 : (0 : Fin 3) ∈ S := h10 h1
        ext x; fin_cases x <;> simp [h0, h1, h2]
      · by_cases h0 : (0 : Fin 3) ∈ S
        · right; left
          ext x; fin_cases x <;> simp [h0, h1, h2]
        · left
          ext x; fin_cases x <;> simp [h0, h1, h2]

/-- `PaperLib.Set.chainOptimumBaseFin3` is an implicational base of `Set.chainConvexityFin3`. -/
theorem isImplicationalBase_chainOptimumBaseFin3 :
    IsImplicationalBase chainConvexityFin3 chainOptimumBaseFin3 := by
  ext S
  simp only [mem_baseClosedSets_iff, chainOptimumBaseFin3, satisfiesBase_insert_iff,
    satisfiesBase_singleton_iff, Implication.satisfiedBy_iff, singleton_subset_iff,
    mem_chainConvexityFin3_iff_imp]

/-- `PaperLib.Set.chainFullBaseFin3` is an implicational base of `Set.chainConvexityFin3`. -/
theorem isImplicationalBase_chainFullBaseFin3 :
    IsImplicationalBase chainConvexityFin3 chainFullBaseFin3 := by
  ext S
  have hpair : ({0, 1} : Set (Fin 3)) ⊆ S ↔ (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S := by
    rw [insert_subset_iff, singleton_subset_iff]
  simp only [mem_baseClosedSets_iff, chainFullBaseFin3, satisfiesBase_insert_iff,
    satisfiesBase_singleton_iff, Implication.satisfiedBy_iff, singleton_subset_iff, hpair,
    mem_chainConvexityFin3_iff_imp]
  tauto

/-- `PaperLib.Set.chainOptimumBaseFin3` and `PaperLib.Set.chainFullBaseFin3` are equivalent
implicational bases. -/
theorem areEquivalentBases_chainOptimumBaseFin3_chainFullBaseFin3 :
    AreEquivalentBases chainOptimumBaseFin3 chainFullBaseFin3 := by
  rw [areEquivalentBases_iff, isImplicationalBase_chainOptimumBaseFin3,
    isImplicationalBase_chainFullBaseFin3]

/-- Forward chaining from `{2}` under `PaperLib.Set.chainOptimumBaseFin3` reaches `Set.univ` in
two steps. -/
theorem forwardChain_chainOptimumBaseFin3_two :
    forwardChain chainOptimumBaseFin3 {2} = Set.univ := by
  rw [← isImplicationalBase_chainOptimumBaseFin3.convexityHull_eq_forwardChain,
    convexityHull_chainConvexityFin3_two]

private lemma chainImp_one_ne_two_one :
    (⟨{1}, {0}⟩ : Implication (Fin 3)) ≠ ⟨{2}, {1}⟩ := by
  intro h
  have hp : ({1} : Set (Fin 3)) = {2} := congrArg Implication.premise h
  have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hp ▸ mem_singleton 1
  simp at h1

private lemma chainImp_one_ne_two_zero_one :
    (⟨{1}, {0}⟩ : Implication (Fin 3)) ≠ ⟨{2}, {0, 1}⟩ := by
  intro h
  have hp : ({1} : Set (Fin 3)) = {2} := congrArg Implication.premise h
  have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hp ▸ mem_singleton 1
  simp at h1

@[simp]
theorem ncard_chainOptimumBaseFin3 : chainOptimumBaseFin3.ncard = 2 :=
  ncard_pair chainImp_one_ne_two_one

@[simp]
theorem leftSize_chainOptimumBaseFin3 : leftSize chainOptimumBaseFin3 = 2 := by
  rw [chainOptimumBaseFin3, leftSize_insert (by simp),
    leftSize_singleton, ncard_singleton, ncard_singleton]

@[simp]
theorem rightSize_chainOptimumBaseFin3 : rightSize chainOptimumBaseFin3 = 2 := by
  rw [chainOptimumBaseFin3, rightSize_insert (by simp),
    rightSize_singleton, ncard_singleton, ncard_singleton]

@[simp]
theorem totalSize_chainOptimumBaseFin3 : totalSize chainOptimumBaseFin3 = 4 := by
  rw [totalSize_eq_leftSize_add_rightSize, leftSize_chainOptimumBaseFin3,
    rightSize_chainOptimumBaseFin3]

@[simp]
theorem leftSize_chainFullBaseFin3 : leftSize chainFullBaseFin3 = 2 := by
  rw [chainFullBaseFin3, leftSize_insert (by simp),
    leftSize_singleton, ncard_singleton, ncard_singleton]

@[simp]
theorem rightSize_chainFullBaseFin3 : rightSize chainFullBaseFin3 = 3 := by
  rw [chainFullBaseFin3, rightSize_insert (by simp),
    rightSize_singleton, ncard_singleton, ncard_pair (by decide)]

@[simp]
theorem totalSize_chainFullBaseFin3 : totalSize chainFullBaseFin3 = 5 := by
  rw [totalSize_eq_leftSize_add_rightSize, leftSize_chainFullBaseFin3,
    rightSize_chainFullBaseFin3]

private lemma exists_two_rules_of_base_chainConvexityFin3 {Γ : Set (Implication (Fin 3))}
    (hΓ : IsImplicationalBase chainConvexityFin3 Γ) :
    ∃ r₁ ∈ Γ, ∃ r₂ ∈ Γ, r₁ ≠ r₂ ∧
      1 ≤ r₁.premise.ncard ∧ 1 ≤ r₂.premise.ncard ∧
      1 ≤ r₁.conclusion.ncard ∧ 1 ≤ r₂.conclusion.ncard := by
  have hnot1 : ¬ SatisfiesBase Γ {1} := by
    rw [← hΓ.mem_iff_satisfiesBase, mem_chainConvexityFin3_iff_imp]
    simp
  rw [satisfiesBase_iff] at hnot1
  push Not at hnot1
  obtain ⟨r₁, hr₁, hprem₁⟩ := hnot1
  rw [Implication.satisfiedBy_iff] at hprem₁
  push Not at hprem₁
  obtain ⟨hp₁, hc₁⟩ := hprem₁
  have hempty : SatisfiesBase Γ ∅ :=
    hΓ.mem_iff_satisfiesBase.mp isConvexityFamily_chainConvexityFin3.empty_mem
  have hr₁_pne : r₁.premise.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦
    hc₁ ((hempty hr₁ h0.subset).trans (empty_subset _))
  have hr₁_cne : r₁.conclusion.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦
    hc₁ (h0.symm ▸ empty_subset _)
  have hnot02 : ¬ SatisfiesBase Γ {0, 2} := by
    rw [← hΓ.mem_iff_satisfiesBase, mem_chainConvexityFin3_iff_imp]
    simp
  rw [satisfiesBase_iff] at hnot02
  push Not at hnot02
  obtain ⟨r₂, hr₂, hprem₂⟩ := hnot02
  rw [Implication.satisfiedBy_iff] at hprem₂
  push Not at hprem₂
  obtain ⟨hp₂, hc₂⟩ := hprem₂
  have hzero : SatisfiesBase Γ {0} := by
    rw [← hΓ.mem_iff_satisfiesBase, mem_chainConvexityFin3_iff]
    exact Or.inr (Or.inl rfl)
  have hnot_sub0 : ¬ r₂.premise ⊆ {0} := fun hsub0 ↦
    hc₂ ((hzero hr₂ hsub0).trans (by intro x hx; simp [mem_singleton_iff.mp hx]))
  have h2mem : (2 : Fin 3) ∈ r₂.premise := by
    obtain ⟨x, hx, hx0⟩ := not_subset.mp hnot_sub0
    rcases hp₂ hx with rfl | h2
    · exact False.elim (hx0 (mem_singleton 0))
    · exact mem_singleton_iff.mp h2 ▸ hx
  have hr₁₂ : r₁ ≠ r₂ := fun hEq ↦ by
    have h2in1 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := hp₁ (hEq ▸ h2mem)
    simp at h2in1
  have hr₂_pne : r₂.premise.Nonempty := ⟨2, h2mem⟩
  have hr₂_cne : r₂.conclusion.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦
    hc₂ (h0.symm ▸ empty_subset _)
  exact ⟨r₁, hr₁, r₂, hr₂, hr₁₂, hr₁_pne.ncard_pos, hr₂_pne.ncard_pos,
    hr₁_cne.ncard_pos, hr₂_cne.ncard_pos⟩

/-- `PaperLib.Set.chainOptimumBaseFin3` is a minimum implicational base of
`Set.chainConvexityFin3`. -/
theorem isMinimumBase_chainOptimumBaseFin3 :
    IsMinimumBase chainConvexityFin3 chainOptimumBaseFin3 := by
  refine ⟨isImplicationalBase_chainOptimumBaseFin3, fun Γ hΓ ↦ ?_⟩
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, -⟩ := exists_two_rules_of_base_chainConvexityFin3 hΓ
  rw [ncard_chainOptimumBaseFin3, ← ncard_pair hne]
  exact ncard_le_ncard (pair_subset hr₁ hr₂)

/-- `PaperLib.Set.chainOptimumBaseFin3` is a left-optimum implicational base of
`Set.chainConvexityFin3`. -/
theorem isLeftOptimumBase_chainOptimumBaseFin3 :
    IsLeftOptimumBase chainConvexityFin3 chainOptimumBaseFin3 := by
  refine ⟨isImplicationalBase_chainOptimumBaseFin3, fun Γ hΓ ↦ ?_⟩
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, hp₁, hp₂, -⟩ := exists_two_rules_of_base_chainConvexityFin3 hΓ
  have hpair : leftSize {r₁, r₂} ≤ leftSize Γ := leftSize_mono (pair_subset hr₁ hr₂)
  rw [leftSize_insert (by simp [hne]), leftSize_singleton] at hpair
  rw [leftSize_chainOptimumBaseFin3]
  exact (Nat.add_le_add hp₁ hp₂).trans hpair

/-- `PaperLib.Set.chainOptimumBaseFin3` is a right-optimum implicational base of
`Set.chainConvexityFin3`. -/
theorem isRightOptimumBase_chainOptimumBaseFin3 :
    IsRightOptimumBase chainConvexityFin3 chainOptimumBaseFin3 := by
  refine ⟨isImplicationalBase_chainOptimumBaseFin3, fun Γ hΓ ↦ ?_⟩
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, _, _, hc₁, hc₂⟩ :=
    exists_two_rules_of_base_chainConvexityFin3 hΓ
  have hpair : rightSize {r₁, r₂} ≤ rightSize Γ := rightSize_mono (pair_subset hr₁ hr₂)
  rw [rightSize_insert (by simp [hne]), rightSize_singleton] at hpair
  rw [rightSize_chainOptimumBaseFin3]
  exact (Nat.add_le_add hc₁ hc₂).trans hpair

/-- `PaperLib.Set.chainOptimumBaseFin3` is an optimum implicational base of
`Set.chainConvexityFin3`. -/
theorem isOptimumBase_chainOptimumBaseFin3 :
    IsOptimumBase chainConvexityFin3 chainOptimumBaseFin3 :=
  isOptimumBase_of_isLeftOptimumBase_of_isRightOptimumBase
    isLeftOptimumBase_chainOptimumBaseFin3 isRightOptimumBase_chainOptimumBaseFin3

/-- `PaperLib.Set.chainOptimumBaseFin3` is a reduced implicational base of
`Set.chainConvexityFin3`. -/
theorem isReducedBase_chainOptimumBaseFin3 :
    IsReducedBase chainConvexityFin3 chainOptimumBaseFin3 :=
  isOptimumBase_chainOptimumBaseFin3.isReducedBase

/-- The equivalence class `{⟨{2}, {1}⟩}` of `PaperLib.Set.chainOptimumBaseFin3` at hull
`Set.univ` is an optimum equivalence class. -/
theorem isOptimumEquivClass_chainOptimumBaseFin3_univ :
    IsOptimumEquivClass chainConvexityFin3 chainOptimumBaseFin3 {⟨{2}, {1}⟩} := by
  refine ⟨⟨singleton_nonempty _, Set.univ, ?_⟩, fun E' hBase' ↦ ?_⟩
  · ext r
    simp only [mem_singleton_iff, mem_implicationClass_iff, chainOptimumBaseFin3, mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨Or.inr rfl, convexityHull_chainConvexityFin3_two⟩
    · rintro ⟨rfl | rfl, hHull⟩
      · rw [convexityHull_chainConvexityFin3_one] at hHull
        have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hHull ▸ mem_univ 2
        simp at h2
      · rfl
  · have hopt := isOptimumBase_chainOptimumBaseFin3.2 hBase'
    rw [totalSize_chainOptimumBaseFin3] at hopt
    have hub := hopt.trans (totalSize_union_le _ E')
    have hdiff_sub : chainOptimumBaseFin3 \ {⟨{2}, {1}⟩} ⊆ {⟨{1}, {0}⟩} := by
      rintro r ⟨hr, hne⟩
      rcases hr with rfl | h2
      · exact mem_singleton _
      · exact False.elim (hne h2)
    have hdiff_le : totalSize (chainOptimumBaseFin3 \ {⟨{2}, {1}⟩}) ≤ 2 := by
      refine (totalSize_mono hdiff_sub).trans_eq ?_
      rw [totalSize_singleton, ncard_singleton, ncard_singleton]
    have hsingle : totalSize ({⟨{2}, {1}⟩} : Set (Implication (Fin 3))) = 2 := by
      rw [totalSize_singleton, ncard_singleton, ncard_singleton]
    omega

/-- `PaperLib.Set.chainFullBaseFin3` is also left-optimum (and left-reduced) for
`Set.chainConvexityFin3`. -/
theorem isLeftOptimumBase_chainFullBaseFin3 :
    IsLeftOptimumBase chainConvexityFin3 chainFullBaseFin3 := by
  refine ⟨isImplicationalBase_chainFullBaseFin3, fun Γ hΓ ↦ ?_⟩
  rw [leftSize_chainFullBaseFin3, ← leftSize_chainOptimumBaseFin3]
  exact isLeftOptimumBase_chainOptimumBaseFin3.2 hΓ

/-- `PaperLib.Set.chainFullBaseFin3` is *not* right-reduced, since shrinking `{2} → {0, 1}` to
`{2} → {1}` yields `PaperLib.Set.chainOptimumBaseFin3`. -/
theorem not_isRightReducedBase_chainFullBaseFin3 :
    ¬ IsRightReducedBase chainConvexityFin3 chainFullBaseFin3 := by
  intro hR
  let r : Implication (Fin 3) := ⟨{2}, {0, 1}⟩
  have hr : r ∈ chainFullBaseFin3 := Or.inr (mem_singleton r)
  have hss : ({1} : Set (Fin 3)) ⊂ {0, 1} := by
    refine ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ Or.inr hx, fun hEq ↦ ?_⟩
    have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hEq.symm ▸ Or.inl rfl
    simp at h0
  have hEq : (chainFullBaseFin3 \ {r}) ∪ {⟨{2}, {1}⟩} = chainOptimumBaseFin3 := by
    ext u
    simp only [chainFullBaseFin3, chainOptimumBaseFin3, mem_union, mem_sdiff, mem_insert_iff,
      mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ((⟨rfl | rfl, hne⟩) | rfl)
      · exact Or.inl rfl
      · exact False.elim (hne rfl)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inl rfl, chainImp_one_ne_two_zero_one⟩
      · exact Or.inr rfl
  exact hR.2 hr hss (hEq ▸ isImplicationalBase_chainOptimumBaseFin3)

/-- `PaperLib.Set.chainFullBaseFin3` is *not* right-optimum for `Set.chainConvexityFin3`. -/
theorem not_isRightOptimumBase_chainFullBaseFin3 :
    ¬ IsRightOptimumBase chainConvexityFin3 chainFullBaseFin3 := fun hR ↦ by
  have hle := hR.2 isImplicationalBase_chainOptimumBaseFin3
  rw [rightSize_chainFullBaseFin3, rightSize_chainOptimumBaseFin3] at hle
  omega

/-- `PaperLib.Set.chainFullBaseFin3` is *not* optimum for `Set.chainConvexityFin3`, separating
left-optimality from full optimality on a convex geometry. -/
theorem not_isOptimumBase_chainFullBaseFin3 :
    ¬ IsOptimumBase chainConvexityFin3 chainFullBaseFin3 := fun hOpt ↦
  not_isRightReducedBase_chainFullBaseFin3 hOpt.isReducedBase.2

/-- The singleton `{⟨{1}, {0}⟩}` is a valid subbase of `Set.chainConvexityFin3` that is *not* an
implicational base. -/
theorem validSubbase_and_not_isImplicationalBase_singleton_chainConvexityFin3 :
    ValidSubbase chainConvexityFin3 {⟨{1}, {0}⟩} ∧
      ¬ IsImplicationalBase chainConvexityFin3 {⟨{1}, {0}⟩} := by
  refine ⟨ValidSubbase.anti ?_ isImplicationalBase_chainOptimumBaseFin3.validSubbase,
    fun hBase ↦ ?_⟩
  · intro r hr
    exact Or.inl (mem_singleton_iff.mp hr)
  · have hsat : SatisfiesBase {⟨{1}, {0}⟩} ({0, 2} : Set (Fin 3)) := by
      simp
    have hmem : ({0, 2} : Set (Fin 3)) ∈ chainConvexityFin3 := hBase.mem_iff_satisfiesBase.mpr hsat
    rw [mem_chainConvexityFin3_iff_imp] at hmem
    exact absurd (hmem.2 (Or.inr (mem_singleton 2))) (by simp)

end Witnesses

end PaperLib.Set
