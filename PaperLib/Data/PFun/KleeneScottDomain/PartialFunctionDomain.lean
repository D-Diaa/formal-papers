module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.PFun
public import Mathlib.Order.OmegaCompletePartialOrder

import Mathlib.Data.Part
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.Image
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Flat Partial-Function Scott Domain, Kleene Least Fixed Points, and `while`-Loop Semantics

This module develops the domain-theoretic structure of partial functions `α →. β`
(`Mathlib.Data.PFun`) under the graph-inclusion information order, culminating in
Kleene's least fixed-point theorem, Scott/Park fixed-point induction, and denotational
semantics of tail-recursive `while`-loops. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Data.StreamSeqPFunDomain.PFunLe`: graph-inclusion information ordering on `α →. β`.
* `PaperLib.Data.StreamSeqPFunDomain.pfunEmpty`: the everywhere-undefined bottom partial function.
* `PaperLib.Data.StreamSeqPFunDomain.pfunDomainOrder`: explicit `PartialOrder (α →. β)` (not an
  orphan global instance on `PFun`).
* `PaperLib.Data.StreamSeqPFunDomain.PFunConsistent` and
  `PaperLib.Data.StreamSeqPFunDomain.pfunConsistentSup`: pairwise consistency and exact
  directed/consistent suprema.
* `PaperLib.Data.StreamSeqPFunDomain.pfunDomainOmegaCPO`: explicit
  `OmegaCompletePartialOrder` structure on `α →. β` extending `pfunDomainOrder`.
* `PaperLib.Data.StreamSeqPFunDomain.IsCompactPFunElement`: domain-theoretic compact elements.
* `PaperLib.Data.StreamSeqPFunDomain.PFunScottContinuous` and
  `PaperLib.Data.StreamSeqPFunDomain.PFunOmegaContinuous`: Scott-continuous and `ω`-continuous
  functionals on `α →. β`.
* `PaperLib.Data.StreamSeqPFunDomain.pfunKleeneLeastFixedPoint`: Kleene's least fixed point as the
  `ω`-supremum of iterated approximants from `pfunEmpty`.
* `PaperLib.Data.StreamSeqPFunDomain.PFunAdmissible`: admissible predicates for Scott fixed-point
  induction.
* `PaperLib.Data.StreamSeqPFunDomain.whileLoopFunctional`,
  `PaperLib.Data.StreamSeqPFunDomain.whileLoopDenotation`,
  `PaperLib.Data.StreamSeqPFunDomain.whileLoopStep`, and
  `PaperLib.Data.StreamSeqPFunDomain.WhileLoopTerminatesIn`: denotational and step-indexed
  semantics of tail-recursive `while`-loops.

## Main results

* `PaperLib.Data.StreamSeqPFunDomain.pfunDomainOrder_dcpo`: directed completeness of
  `(α →. β, pfunDomainOrder)`.
* `PaperLib.Data.StreamSeqPFunDomain.isCompactPFunElement_iff_dom_finite`: compact elements are
  precisely the partial functions with finite domain.
* `PaperLib.Data.StreamSeqPFunDomain.pfunScottContinuous_iff_finite_approx`: finite-approximation
  characterization of Scott continuity on `α →. β`.
* `PaperLib.Data.StreamSeqPFunDomain.pfunKleeneLeastFixedPoint_isLeast_fixedPt`: Kleene's least
  fixed-point theorem.
* `PaperLib.Data.StreamSeqPFunDomain.pfunScottFixedPointInduction` and
  `PaperLib.Data.StreamSeqPFunDomain.pfunParkInduction`: Scott and Park fixed-point induction
  principles.
* `PaperLib.Data.StreamSeqPFunDomain.whileLoopDenotation_eq_pfunFix`,
  `PaperLib.Data.StreamSeqPFunDomain.mem_whileLoopDenotation_iff_exists_steps`,
  `PaperLib.Data.StreamSeqPFunDomain.whileLoop_partialCorrectness`, and
  `PaperLib.Data.StreamSeqPFunDomain.whileLoop_terminates_of_wf`: equivalence with `PFun.fix`,
  step-indexed termination, Hoare partial correctness, and well-founded termination, together with
  concrete terminating and diverging loop witnesses.

## References

* S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum (eds.), *Handbook of Logic in Computer Science,
  Vol. 3: Semantic Structures*, Oxford: Clarendon Press, 1994, ISBN 0-19-853762-X.
* G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer, 1980, doi:10.1007/978-3-642-67678-9.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, doi:10.1017/cbo9780511809088.
* J.-M. Cadiou and Z. Manna, "Recursive definitions of partial functions and their
  computations", *ACM SIGACT News*, 1972, doi:10.1145/942580.807072.
* G. Winskel, *The Formal Semantics of Programming Languages*, MIT Press, 1993,
  ISBN 978-0-262-29145-3.
-/

public section

namespace PaperLib.Data.StreamSeqPFunDomain

universe u v w

section InformationOrder

variable {α : Type u} {β : Type v}

/-- Information (graph-inclusion) ordering on partial functions: `f` approximates `g` iff
every defined input-output pair of `f` is also realized by `g`. -/
def PFunLe (f g : α →. β) : Prop :=
  ∀ a b, b ∈ f a → b ∈ g a

theorem pfunLe_def (f g : α →. β) : PFunLe f g ↔ ∀ a b, b ∈ f a → b ∈ g a :=
  Iff.rfl

/-- Graph-inclusion characterization of `PFunLe`. -/
theorem pfunLe_iff_graph_subset (f g : α →. β) : PFunLe f g ↔ f.graph ⊆ g.graph := by
  constructor
  · rintro h ⟨a, b⟩ hab
    exact h a b hab
  · intro h a b hab
    exact h (a := (a, b)) hab

/-- Domain-and-value characterization of `PFunLe`. -/
theorem pfunLe_iff_dom_and_fn (f g : α →. β) :
    PFunLe f g ↔
      f.Dom ⊆ g.Dom ∧
        ∀ (a : α) (hf : a ∈ f.Dom) (hg : a ∈ g.Dom), f.fn a hf = g.fn a hg := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun a hf hg => ?_⟩
    · rw [PFun.mem_dom] at ha ⊢
      rcases ha with ⟨b, hb⟩
      exact ⟨b, h a b hb⟩
    · have hmem : f.fn a hf ∈ g a := h a (f.fn a hf) (Part.get_mem hf)
      exact Part.mem_unique hmem (Part.get_mem hg)
  · rintro ⟨hdom, hfn⟩ a b hab
    have hf : a ∈ f.Dom := (PFun.mem_dom f a).mpr ⟨b, hab⟩
    have hg : a ∈ g.Dom := hdom hf
    have hbeq : f.fn a hf = b := Part.mem_unique (Part.get_mem hf) hab
    rw [← hbeq, hfn a hf hg]
    exact Part.get_mem hg

@[simp]
theorem pfunLe_refl (f : α →. β) : PFunLe f f :=
  fun _ _ h => h

theorem pfunLe_antisymm {f g : α →. β} (hfg : PFunLe f g) (hgf : PFunLe g f) : f = g :=
  PFun.ext fun a b => ⟨hfg a b, hgf a b⟩

theorem pfunLe_trans {f g h : α →. β} (hfg : PFunLe f g) (hgh : PFunLe g h) : PFunLe f h :=
  fun a b hab => hgh a b (hfg a b hab)

theorem pfunLe_dom_subset {f g : α →. β} (h : PFunLe f g) : f.Dom ⊆ g.Dom :=
  ((pfunLe_iff_dom_and_fn f g).mp h).1

/-- The everywhere-undefined (bottom) partial function. -/
@[expose] def pfunEmpty (α : Type u) (β : Type v) : α →. β :=
  fun _ => Part.none

theorem pfunEmpty_def (α : Type u) (β : Type v) :
    pfunEmpty α β = fun _ => Part.none :=
  rfl

@[simp]
theorem pfunEmpty_apply (a : α) : pfunEmpty α β a = Part.none :=
  rfl

theorem not_mem_pfunEmpty (a : α) (b : β) : b ∉ pfunEmpty α β a :=
  Part.notMem_none b

@[simp]
theorem dom_pfunEmpty : (pfunEmpty α β).Dom = ∅ := by
  ext a
  simp [PFun.mem_dom]

@[simp]
theorem pfunEmpty_le (f : α →. β) : PFunLe (pfunEmpty α β) f :=
  fun a b h => False.elim (not_mem_pfunEmpty a b h)

@[simp]
theorem pfunLe_pfunEmpty_iff (f : α →. β) : PFunLe f (pfunEmpty α β) ↔ f = pfunEmpty α β :=
  ⟨fun h => pfunLe_antisymm h (pfunEmpty_le f), fun h => h ▸ pfunLe_refl _⟩

/-- Explicit partial-order structure on `α →. β` given by `PFunLe` (defined as an explicit
`def` rather than an orphan global instance on `PFun`). -/
@[expose, instance_reducible]
def pfunDomainOrder (α : Type u) (β : Type v) : PartialOrder (α →. β) where
  le := PFunLe
  le_refl := pfunLe_refl
  le_trans _ _ _ := pfunLe_trans
  le_antisymm _ _ := pfunLe_antisymm

@[simp]
theorem pfunDomainOrder_le_iff (f g : α →. β) :
    (pfunDomainOrder α β).le f g ↔ PFunLe f g :=
  Iff.rfl

/-- `pfunEmpty α β` is the least element of `α →. β` under `pfunDomainOrder`. -/
theorem isLeast_pfunEmpty :
    @IsLeast (α →. β) (pfunDomainOrder α β).toLE Set.univ (pfunEmpty α β) :=
  ⟨Set.mem_univ _, fun f _ => pfunEmpty_le f⟩

/-- A family `S` of partial functions is pairwise consistent if any two functions in `S`
agree wherever both are defined. -/
def PFunConsistent (S : Set (α →. β)) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, ∀ a b₁ b₂, b₁ ∈ f a → b₂ ∈ g a → b₁ = b₂

theorem pfunConsistent_def (S : Set (α →. β)) :
    PFunConsistent S ↔ ∀ f ∈ S, ∀ g ∈ S, ∀ a b₁ b₂, b₁ ∈ f a → b₂ ∈ g a → b₁ = b₂ :=
  Iff.rfl

@[simp]
theorem pfunConsistent_empty : PFunConsistent (∅ : Set (α →. β)) :=
  fun _ hf => False.elim hf

/-- Every directed set of partial functions under `PFunLe` is pairwise consistent. -/
theorem pfunConsistent_of_directedOn {D : Set (α →. β)} (hD : DirectedOn PFunLe D) :
    PFunConsistent D := by
  intro f hf g hg a b₁ b₂ hb₁ hb₂
  rcases hD f hf g hg with ⟨h, _, hfh, hgh⟩
  exact Part.mem_unique (hfh a b₁ hb₁) (hgh a b₂ hb₂)

/-- Exact supremum of a pairwise consistent family of partial functions. -/
noncomputable def pfunConsistentSup (S : Set (α →. β)) (hS : PFunConsistent S) : α →. β :=
  fun a =>
    ⟨∃ f ∈ S, (f a).Dom, fun h =>
      have hex : ∃! b : β, ∃ f ∈ S, b ∈ f a := by
        rcases h with ⟨f, hfS, hfa⟩
        exact ⟨(f a).get hfa, ⟨f, hfS, Part.get_mem hfa⟩, fun b ⟨g, hgS, hgb⟩ =>
          hS g hgS f hfS a b _ hgb (Part.get_mem hfa)⟩
      Classical.choose hex.exists⟩

theorem mem_pfunConsistentSup_iff (S : Set (α →. β)) (hS : PFunConsistent S)
    (a : α) (b : β) :
    b ∈ pfunConsistentSup S hS a ↔ ∃ f ∈ S, b ∈ f a := by
  constructor
  · rintro ⟨hdom, rfl⟩
    have hex : ∃ b' : β, ∃ f ∈ S, b' ∈ f a := by
      rcases hdom with ⟨f, hfS, hfa⟩
      exact ⟨(f a).get hfa, f, hfS, Part.get_mem hfa⟩
    exact Classical.choose_spec hex
  · rintro ⟨f, hfS, hbf⟩
    have hdom : ∃ g ∈ S, (g a).Dom := ⟨f, hfS, (PFun.mem_dom f a).mpr ⟨b, hbf⟩⟩
    refine ⟨hdom, ?_⟩
    have hex : ∃ b' : β, ∃ g ∈ S, b' ∈ g a := ⟨b, f, hfS, hbf⟩
    rcases Classical.choose_spec hex with ⟨g, hgS, hbg⟩
    exact hS g hgS f hfS a _ b hbg hbf

theorem dom_pfunConsistentSup (S : Set (α →. β)) (hS : PFunConsistent S) :
    (pfunConsistentSup S hS).Dom = ⋃ f ∈ S, f.Dom := by
  ext a
  simp only [PFun.mem_dom, mem_pfunConsistentSup_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨b, f, hfS, hbf⟩
    exact ⟨f, hfS, b, hbf⟩
  · rintro ⟨f, hfS, b, hbf⟩
    exact ⟨b, f, hfS, hbf⟩

theorem le_pfunConsistentSup {S : Set (α →. β)} (hS : PFunConsistent S)
    {f : α →. β} (hf : f ∈ S) : PFunLe f (pfunConsistentSup S hS) :=
  fun a b hbf => (mem_pfunConsistentSup_iff S hS a b).mpr ⟨f, hf, hbf⟩

theorem pfunConsistentSup_le {S : Set (α →. β)} (hS : PFunConsistent S)
    {g : α →. β} (hg : ∀ f ∈ S, PFunLe f g) : PFunLe (pfunConsistentSup S hS) g := by
  intro a b hb
  rcases (mem_pfunConsistentSup_iff S hS a b).mp hb with ⟨f, hfS, hbf⟩
  exact hg f hfS a b hbf

theorem pfunConsistentSup_empty :
    pfunConsistentSup (∅ : Set (α →. β)) pfunConsistent_empty = pfunEmpty α β := by
  ext a b
  simp [mem_pfunConsistentSup_iff]

/-- `pfunConsistentSup S hS` is the least upper bound of `S` under `pfunDomainOrder`. -/
theorem isLUB_pfunConsistentSup (S : Set (α →. β)) (hS : PFunConsistent S) :
    @IsLUB (α →. β) (pfunDomainOrder α β).toLE S (pfunConsistentSup S hS) :=
  ⟨fun _ hf => le_pfunConsistentSup hS hf, fun _ hg => pfunConsistentSup_le hS hg⟩

/-- Pointed directed-completeness (dcpo) of `(α →. β, pfunDomainOrder)`: every directed subset
admits a least upper bound, and `pfunEmpty` is the least element. -/
theorem pfunDomainOrder_dcpo (D : Set (α →. β)) (hD : DirectedOn PFunLe D) :
    ∃ sup : α →. β, @IsLUB (α →. β) (pfunDomainOrder α β).toLE D sup :=
  ⟨pfunConsistentSup D (pfunConsistent_of_directedOn hD),
    isLUB_pfunConsistentSup D (pfunConsistent_of_directedOn hD)⟩

/-- Every ascending `ω`-chain of partial functions has a pairwise consistent range. -/
theorem pfunConsistent_range_chain
    (c : @OmegaCompletePartialOrder.Chain (α →. β) (pfunDomainOrder α β).toPreorder) :
    PFunConsistent (Set.range c) := by
  let _ : Preorder (α →. β) := (pfunDomainOrder α β).toPreorder
  exact pfunConsistent_of_directedOn c.isChain_range.directedOn

/-- Explicit `OmegaCompletePartialOrder` structure on `α →. β` extending `pfunDomainOrder`. -/
@[expose, instance_reducible]
noncomputable def pfunDomainOmegaCPO (α : Type u) (β : Type v) :
    OmegaCompletePartialOrder (α →. β) where
  toPartialOrder := pfunDomainOrder α β
  ωSup c := pfunConsistentSup (Set.range c) (pfunConsistent_range_chain c)
  le_ωSup c i := le_pfunConsistentSup (pfunConsistent_range_chain c) ⟨i, rfl⟩
  ωSup_le c g hg := pfunConsistentSup_le (pfunConsistent_range_chain c) (by
    rintro _ ⟨i, rfl⟩
    exact hg i)

@[simp]
theorem pfunDomainOmegaCPO_toPartialOrder :
    (pfunDomainOmegaCPO α β).toPartialOrder = pfunDomainOrder α β :=
  rfl

theorem pfunDomainOmegaCPO_le_iff (f g : α →. β) :
    (pfunDomainOmegaCPO α β).le f g ↔ PFunLe f g :=
  Iff.rfl

theorem mem_ωSup_pfun_iff
    (c : @OmegaCompletePartialOrder.Chain (α →. β) (pfunDomainOrder α β).toPreorder)
    (a : α) (b : β) :
    b ∈ (pfunDomainOmegaCPO α β).ωSup c a ↔ ∃ n : ℕ, b ∈ c n a := by
  change b ∈ pfunConsistentSup (Set.range c) (pfunConsistent_range_chain c) a ↔ _
  rw [mem_pfunConsistentSup_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hbn⟩
    exact ⟨n, hbn⟩
  · rintro ⟨n, hbn⟩
    exact ⟨c n, ⟨n, rfl⟩, hbn⟩

/-- Any partial function with full domain is maximal under `PFunLe`. -/
theorem isMax_pfun_of_dom_univ {f : α →. β} (hf : f.Dom = Set.univ) :
    ∀ g : α →. β, PFunLe f g → f = g := by
  intro g hfg
  apply pfunLe_antisymm hfg
  intro a b hbg
  have ha : a ∈ f.Dom := hf.symm ▸ Set.mem_univ a
  rcases (PFun.mem_dom f a).mp ha with ⟨b', hb'⟩
  have hbeq : b = b' := Part.mem_unique hbg (hfg a b' hb')
  exact hbeq ▸ hb'

/-- A partial function has domain `Set.univ` iff it is the lift of a total function. -/
theorem dom_eq_univ_iff_exists_total (f : α →. β) :
    f.Dom = Set.univ ↔ ∃ h : α → β, f = PFun.lift h := by
  constructor
  · intro hf
    refine ⟨fun a => f.fn a (hf.symm ▸ Set.mem_univ a), ?_⟩
    ext a b
    constructor
    · intro hb
      have heq : f.fn a (hf.symm ▸ Set.mem_univ a) = b :=
        Part.mem_unique (Part.get_mem _) hb
      simp only [PFun.coe_val, Part.mem_some_iff]
      exact heq.symm
    · intro hb
      simp only [PFun.coe_val, Part.mem_some_iff] at hb
      exact hb ▸ Part.get_mem _
  · rintro ⟨h, rfl⟩
    exact PFun.dom_coe h

/-- Over a nonempty codomain, the maximal elements of `(α →. β, PFunLe)` are precisely the
partial functions with domain `Set.univ`. -/
theorem isMax_pfun_iff_dom_univ [Nonempty β] (f : α →. β) :
    (∀ g : α →. β, PFunLe f g → f = g) ↔ f.Dom = Set.univ := by
  classical
  constructor
  · intro hmax
    ext a
    simp only [Set.mem_univ, iff_true]
    by_contra ha
    obtain ⟨b₀⟩ := ‹Nonempty β›
    let g : α →. β := fun x => if x = a then Part.some b₀ else f x
    have hfg : PFunLe f g := by
      intro x b hbx
      have hxa : x ≠ a := fun h => ha (h ▸ (PFun.mem_dom f x).mpr ⟨b, hbx⟩)
      simp only [g, ite_eq_right_iff.mpr (fun h => False.elim (hxa h))]
      exact hbx
    have hEq : f = g := hmax g hfg
    have hmem : b₀ ∈ f a := by
      rw [hEq]
      simp [g]
    exact ha ((PFun.mem_dom f a).mpr ⟨b₀, hmem⟩)
  · exact isMax_pfun_of_dom_univ

/-- Over a nonempty codomain, the maximal elements of `(α →. β, PFunLe)` are precisely the
total functions lifted via `PFun.lift`. -/
theorem isMax_pfun_iff_exists_total [Nonempty β] (f : α →. β) :
    (∀ g : α →. β, PFunLe f g → f = g) ↔ ∃ h : α → β, f = PFun.lift h :=
  (isMax_pfun_iff_dom_univ f).trans (dom_eq_univ_iff_exists_total f)

/-- A partial function `f` is domain-theoretically compact if whenever `f` lies below the
supremum of a nonempty directed family `D`, it already lies below some element of `D`. -/
def IsCompactPFunElement (f : α →. β) : Prop :=
  ∀ (D : Set (α →. β)), D.Nonempty → DirectedOn PFunLe D →
    ∀ sup, @IsLUB (α →. β) (pfunDomainOrder α β).toLE D sup →
      PFunLe f sup → ∃ g ∈ D, PFunLe f g

theorem isCompactPFunElement_def (f : α →. β) :
    IsCompactPFunElement f ↔
      ∀ (D : Set (α →. β)), D.Nonempty → DirectedOn PFunLe D →
        ∀ sup, @IsLUB (α →. β) (pfunDomainOrder α β).toLE D sup →
          PFunLe f sup → ∃ g ∈ D, PFunLe f g :=
  Iff.rfl

private def finiteApproxSet (f : α →. β) : Set (α →. β) :=
  { g | PFunLe g f ∧ g.Dom.Finite }

private theorem finiteApproxSet_nonempty (f : α →. β) : (finiteApproxSet f).Nonempty :=
  ⟨pfunEmpty α β, pfunEmpty_le f, by simp⟩

private theorem finiteApproxSet_directedOn (f : α →. β) :
    DirectedOn PFunLe (finiteApproxSet f) := by
  rintro g₁ ⟨hg₁, hfin₁⟩ g₂ ⟨hg₂, hfin₂⟩
  have hsub : g₁.Dom ∪ g₂.Dom ⊆ f.Dom :=
    Set.union_subset (pfunLe_dom_subset hg₁) (pfunLe_dom_subset hg₂)
  refine ⟨f.restrict hsub, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hb
    exact ((PFun.mem_restrict hsub a b).mp hb).2
  · rw [PFun.dom_restrict]
    exact hfin₁.union hfin₂
  · intro a b hb
    exact (PFun.mem_restrict hsub a b).mpr
      ⟨Or.inl ((PFun.mem_dom g₁ a).mpr ⟨b, hb⟩), hg₁ a b hb⟩
  · intro a b hb
    exact (PFun.mem_restrict hsub a b).mpr
      ⟨Or.inr ((PFun.mem_dom g₂ a).mpr ⟨b, hb⟩), hg₂ a b hb⟩

private theorem isLUB_finiteApproxSet (f : α →. β) :
    @IsLUB (α →. β) (pfunDomainOrder α β).toLE (finiteApproxSet f) f := by
  refine ⟨fun g hg => hg.1, fun h hh a b hbf => ?_⟩
  have hsub : ({a} : Set α) ⊆ f.Dom :=
    Set.singleton_subset_iff.mpr ((PFun.mem_dom f a).mpr ⟨b, hbf⟩)
  let g : α →. β := f.restrict hsub
  have hgmem : g ∈ finiteApproxSet f := by
    refine ⟨fun x y hxy => ((PFun.mem_restrict hsub x y).mp hxy).2, ?_⟩
    rw [PFun.dom_restrict]
    exact Set.finite_singleton a
  have hbg : b ∈ g a := (PFun.mem_restrict hsub a b).mpr ⟨Set.mem_singleton a, hbf⟩
  exact hh hgmem a b hbg

private theorem exists_upper_on_finite_subset {f : α →. β} {D : Set (α →. β)}
    (hDne : D.Nonempty) (hD : DirectedOn PFunLe D)
    (hpoint : ∀ a ∈ f.Dom, ∀ b, b ∈ f a → ∃ g ∈ D, b ∈ g a)
    {S : Set α} (hSfin : S.Finite) (hSsub : S ⊆ f.Dom) :
    ∃ g ∈ D, ∀ a ∈ S, ∀ b, b ∈ f a → b ∈ g a := by
  revert hSsub
  refine Set.Finite.induction_on S hSfin ?_ ?_
  · intro _
    rcases hDne with ⟨g₀, hg₀⟩
    exact ⟨g₀, hg₀, fun _ ha => False.elim ha⟩
  · intro a s _ _ ih hSsub
    have haDom : a ∈ f.Dom := hSsub (Set.mem_insert a s)
    have hsDom : s ⊆ f.Dom := Set.Subset.trans (Set.subset_insert a s) hSsub
    rcases ih hsDom with ⟨g₁, hg₁D, hg₁⟩
    rcases (PFun.mem_dom f a).mp haDom with ⟨b₀, hb₀⟩
    rcases hpoint a haDom b₀ hb₀ with ⟨g₂, hg₂D, hg₂⟩
    rcases hD g₁ hg₁D g₂ hg₂D with ⟨g, hgD, h₁, h₂⟩
    refine ⟨g, hgD, fun x hx b hbx => ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxs
    · have hbeq : b = b₀ := Part.mem_unique hbx hb₀
      exact hbeq ▸ h₂ x b₀ hg₂
    · exact h₁ x b (hg₁ x hxs b hbx)

/-- Characterization of compact elements of `(α →. β, PFunLe)` as precisely the partial
functions with finite domain. -/
theorem isCompactPFunElement_iff_dom_finite (f : α →. β) :
    IsCompactPFunElement f ↔ f.Dom.Finite := by
  constructor
  · intro hcomp
    rcases hcomp (finiteApproxSet f) (finiteApproxSet_nonempty f)
      (finiteApproxSet_directedOn f) f (isLUB_finiteApproxSet f) (pfunLe_refl f) with
      ⟨g, ⟨hgf, hfin⟩, hfg⟩
    have hEq : f = g := pfunLe_antisymm hfg hgf
    exact hEq ▸ hfin
  · intro hfin D hDne hD sup hsup hfle
    have hcons := pfunConsistent_of_directedOn hD
    have hsupeq : sup = pfunConsistentSup D hcons := by
      let _ : PartialOrder (α →. β) := pfunDomainOrder α β
      exact hsup.unique (isLUB_pfunConsistentSup D hcons)
    have hpoint : ∀ a ∈ f.Dom, ∀ b, b ∈ f a → ∃ g ∈ D, b ∈ g a := by
      intro a _ b hbf
      have hbsup : b ∈ pfunConsistentSup D hcons a := hsupeq ▸ hfle a b hbf
      exact (mem_pfunConsistentSup_iff D hcons a b).mp hbsup
    rcases exists_upper_on_finite_subset hDne hD hpoint hfin Set.Subset.rfl with
      ⟨g, hgD, hg⟩
    exact ⟨g, hgD, fun a b hbf => hg a ((PFun.mem_dom f a).mpr ⟨b, hbf⟩) b hbf⟩

end InformationOrder

section ContinuityAndKleene

variable {α : Type u} {β : Type v}

/-- A functional `F : (α →. β) → (α →. β)` is Scott-continuous if it is monotone under
`PFunLe` and preserves least upper bounds of nonempty directed sets. -/
def PFunScottContinuous (F : (α →. β) → (α →. β)) : Prop :=
  (∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g)) ∧
    ∀ (D : Set (α →. β)), D.Nonempty → DirectedOn PFunLe D →
      ∀ sup, @IsLUB (α →. β) (pfunDomainOrder α β).toLE D sup →
        @IsLUB (α →. β) (pfunDomainOrder α β).toLE (F '' D) (F sup)

theorem pfunScottContinuous_def (F : (α →. β) → (α →. β)) :
    PFunScottContinuous F ↔
      (∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g)) ∧
        ∀ (D : Set (α →. β)), D.Nonempty → DirectedOn PFunLe D →
          ∀ sup, @IsLUB (α →. β) (pfunDomainOrder α β).toLE D sup →
            @IsLUB (α →. β) (pfunDomainOrder α β).toLE (F '' D) (F sup) :=
  Iff.rfl

/-- Equivalence between `PFunScottContinuous` and Mathlib's `ScottContinuous` under
`pfunDomainOrder`. -/
theorem pfunScottContinuous_iff_scottContinuous (F : (α →. β) → (α →. β)) :
    PFunScottContinuous F ↔
      @ScottContinuous (α →. β) (α →. β)
        (pfunDomainOrder α β).toPreorder (pfunDomainOrder α β).toPreorder F := by
  let _ : PartialOrder (α →. β) := pfunDomainOrder α β
  constructor
  · intro h D hDne hD sup hsup
    exact h.2 D hDne hD sup hsup
  · intro h
    exact ⟨fun _ _ hfg => h.monotone hfg, fun D hDne hD sup hsup => h hDne hD hsup⟩

/-- Finite-approximation characterization of Scott continuity on `α →. β`: a functional is
Scott-continuous iff it is monotone and every output `b ∈ F f a` is already produced by some
finite-domain approximation `f₀ ≤ f`. -/
theorem pfunScottContinuous_iff_finite_approx (F : (α →. β) → (α →. β)) :
    PFunScottContinuous F ↔
      (∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g)) ∧
        (∀ f a b, b ∈ F f a → ∃ f₀, PFunLe f₀ f ∧ f₀.Dom.Finite ∧ b ∈ F f₀ a) := by
  constructor
  · rintro ⟨hmono, hcont⟩
    refine ⟨hmono, fun f a b hbf => ?_⟩
    have hlub := hcont (finiteApproxSet f) (finiteApproxSet_nonempty f)
      (finiteApproxSet_directedOn f) f (isLUB_finiteApproxSet f)
    have hdir : DirectedOn PFunLe (F '' finiteApproxSet f) := by
      rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
      rcases finiteApproxSet_directedOn f g₁ hg₁ g₂ hg₂ with ⟨g, hg, h₁, h₂⟩
      exact ⟨F g, ⟨g, hg, rfl⟩, hmono h₁, hmono h₂⟩
    have hcons := pfunConsistent_of_directedOn hdir
    have hEq : F f = pfunConsistentSup (F '' finiteApproxSet f) hcons := by
      let _ : PartialOrder (α →. β) := pfunDomainOrder α β
      exact hlub.unique (isLUB_pfunConsistentSup (F '' finiteApproxSet f) hcons)
    have hb' : b ∈ pfunConsistentSup (F '' finiteApproxSet f) hcons a := hEq ▸ hbf
    rcases (mem_pfunConsistentSup_iff _ hcons a b).mp hb' with ⟨_, ⟨f₀, ⟨hf₀le, hf₀fin⟩, rfl⟩, hb₀⟩
    exact ⟨f₀, hf₀le, hf₀fin, hb₀⟩
  · rintro ⟨hmono, hfin⟩
    refine ⟨hmono, fun D hDne hD sup hsup => ?_⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, hgD, rfl⟩
      exact hmono (hsup.1 hgD)
    · intro h hh a b hb
      rcases hfin sup a b hb with ⟨f₀, hf₀le, hf₀fin, hbf₀⟩
      have hcomp : IsCompactPFunElement f₀ :=
        (isCompactPFunElement_iff_dom_finite f₀).mpr hf₀fin
      rcases hcomp D hDne hD sup hsup hf₀le with ⟨g, hgD, hf₀g⟩
      exact hh ⟨g, hgD, rfl⟩ a b (hmono hf₀g a b hbf₀)

/-- A functional `F : (α →. β) → (α →. β)` is `ω`-continuous if it is monotone under `PFunLe`
and preserves least upper bounds of ascending `ω`-chains. -/
def PFunOmegaContinuous (F : (α →. β) → (α →. β)) : Prop :=
  (∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g)) ∧
    ∀ (c : ℕ → (α →. β)), (∀ n, PFunLe (c n) (c (n + 1))) →
      ∀ sup, @IsLUB (α →. β) (pfunDomainOrder α β).toLE (Set.range c) sup →
        @IsLUB (α →. β) (pfunDomainOrder α β).toLE (Set.range fun n => F (c n)) (F sup)

theorem pfunOmegaContinuous_def (F : (α →. β) → (α →. β)) :
    PFunOmegaContinuous F ↔
      (∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g)) ∧
        ∀ (c : ℕ → (α →. β)), (∀ n, PFunLe (c n) (c (n + 1))) →
          ∀ sup, @IsLUB (α →. β) (pfunDomainOrder α β).toLE (Set.range c) sup →
            @IsLUB (α →. β) (pfunDomainOrder α β).toLE (Set.range fun n => F (c n)) (F sup) :=
  Iff.rfl

/-- Every `ω`-continuous functional on `α →. β` is monotone under `PFunLe`. -/
theorem PFunOmegaContinuous.monotone {F : (α →. β) → (α →. β)} (hF : PFunOmegaContinuous F) :
    ∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g) :=
  hF.1

/-- Every Scott-continuous functional on `α →. β` is `ω`-continuous. -/
theorem PFunScottContinuous.toOmegaContinuous {F : (α →. β) → (α →. β)}
    (hF : PFunScottContinuous F) : PFunOmegaContinuous F := by
  let _ : PartialOrder (α →. β) := pfunDomainOrder α β
  refine ⟨hF.1, fun c hc sup hsup => ?_⟩
  have hmono : Monotone c := monotone_nat_of_le_succ hc
  have hdir : DirectedOn PFunLe (Set.range c) := hmono.isChain_range.directedOn
  have hlub := hF.2 (Set.range c) (Set.range_nonempty c) hdir sup hsup
  rw [← Set.range_comp] at hlub
  exact hlub

/-- Equivalence between `PFunOmegaContinuous` and Mathlib's `ωScottContinuous` under
`pfunDomainOmegaCPO`. -/
theorem pfunOmegaContinuous_iff_ωScottContinuous (F : (α →. β) → (α →. β)) :
    PFunOmegaContinuous F ↔
      @OmegaCompletePartialOrder.ωScottContinuous (α →. β) (α →. β)
        (pfunDomainOmegaCPO α β) (pfunDomainOmegaCPO α β) F := by
  let _ : OmegaCompletePartialOrder (α →. β) := pfunDomainOmegaCPO α β
  rw [OmegaCompletePartialOrder.ωScottContinuous_iff_monotone_map_ωSup]
  constructor
  · rintro ⟨hmono, hchain⟩
    refine ⟨hmono, fun c => ?_⟩
    have hc : ∀ n, PFunLe (c n) (c (n + 1)) := fun n => c.monotone (Nat.le_succ n)
    have hlub := hchain c hc (OmegaCompletePartialOrder.ωSup c)
      (OmegaCompletePartialOrder.isLUB_range_ωSup c)
    exact OmegaCompletePartialOrder.ωSup_eq_of_isLUB
      (c := c.map ⟨F, hmono⟩) hlub
  · rintro ⟨hmono, hmap⟩
    refine ⟨hmono, fun c hc sup hsup => ?_⟩
    let ch : OmegaCompletePartialOrder.Chain (α →. β) := ⟨⟨c, monotone_nat_of_le_succ hc⟩⟩
    have hsupeq : sup = OmegaCompletePartialOrder.ωSup ch :=
      OmegaCompletePartialOrder.ωSup_eq_of_isLUB hsup
    rw [hsupeq, hmap ch]
    exact OmegaCompletePartialOrder.isLUB_range_ωSup (ch.map ⟨F, hmono⟩)

/-- An `ω`-continuous functional commutes with `ωSup` of chains. -/
theorem PFunOmegaContinuous.map_ωSup {F : (α →. β) → (α →. β)} (hF : PFunOmegaContinuous F)
    (c : @OmegaCompletePartialOrder.Chain (α →. β) (pfunDomainOrder α β).toPreorder) :
    F ((pfunDomainOmegaCPO α β).ωSup c) =
      (pfunDomainOmegaCPO α β).ωSup
        (@OmegaCompletePartialOrder.Chain.map _ _
          (pfunDomainOrder α β).toPreorder (pfunDomainOrder α β).toPreorder
          c (@OrderHom.mk (α →. β) (α →. β)
              (pfunDomainOrder α β).toPreorder (pfunDomainOrder α β).toPreorder
              F (fun _ _ h => hF.monotone h))) := by
  let _ : OmegaCompletePartialOrder (α →. β) := pfunDomainOmegaCPO α β
  exact ((pfunOmegaContinuous_iff_ωScottContinuous F).mp hF).map_ωSup c

/-- Pointwise membership in `F (ωSup c)` for an `ω`-continuous functional `F`. -/
theorem PFunOmegaContinuous.mem_map_ωSup_iff {F : (α →. β) → (α →. β)}
    (hF : PFunOmegaContinuous F)
    (c : @OmegaCompletePartialOrder.Chain (α →. β) (pfunDomainOrder α β).toPreorder)
    (a : α) (b : β) :
    b ∈ F ((pfunDomainOmegaCPO α β).ωSup c) a ↔ ∃ n : ℕ, b ∈ F (c n) a := by
  rw [hF.map_ωSup c, mem_ωSup_pfun_iff]
  rfl

/-- The `n`-th Kleene approximant `F^[n] ⊥` starting from `pfunEmpty α β`. -/
@[expose] def pfunKleeneIter (F : (α →. β) → (α →. β)) (n : ℕ) : α →. β :=
  F^[n] (pfunEmpty α β)

theorem pfunKleeneIter_def (F : (α →. β) → (α →. β)) (n : ℕ) :
    pfunKleeneIter F n = F^[n] (pfunEmpty α β) :=
  rfl

@[simp]
theorem pfunKleeneIter_zero (F : (α →. β) → (α →. β)) :
    pfunKleeneIter F 0 = pfunEmpty α β :=
  rfl

@[simp]
theorem pfunKleeneIter_succ (F : (α →. β) → (α →. β)) (n : ℕ) :
    pfunKleeneIter F (n + 1) = F (pfunKleeneIter F n) :=
  Function.iterate_succ_apply' F n (pfunEmpty α β)

/-- Kleene approximants of a monotone functional form an ascending sequence. -/
theorem pfunKleeneIter_mono {F : (α →. β) → (α →. β)}
    (hmono : ∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g)) :
    ∀ {m n : ℕ}, m ≤ n → PFunLe (pfunKleeneIter F m) (pfunKleeneIter F n) := by
  let _ : Preorder (α →. β) := (pfunDomainOrder α β).toPreorder
  have hstep : ∀ n : ℕ, PFunLe (pfunKleeneIter F n) (pfunKleeneIter F (n + 1)) := by
    intro n
    induction n with
    | zero => exact pfunEmpty_le _
    | succ k ih =>
      rw [pfunKleeneIter_succ, pfunKleeneIter_succ]
      exact hmono ih
  exact fun {_ _} hmn =>
    @monotone_nat_of_le_succ (α →. β) (pfunDomainOrder α β).toPreorder
      (pfunKleeneIter F) hstep _ _ hmn

/-- The ascending `ω`-chain of Kleene approximants of a monotone functional. -/
@[expose] def pfunKleeneChain (F : (α →. β) → (α →. β))
    (hmono : ∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g)) :
    @OmegaCompletePartialOrder.Chain (α →. β) (pfunDomainOrder α β).toPreorder :=
  @OmegaCompletePartialOrder.Chain.mk (α →. β) (pfunDomainOrder α β).toPreorder
    (@OrderHom.mk ℕ (α →. β) _ (pfunDomainOrder α β).toPreorder
      (pfunKleeneIter F) (fun _ _ hmn => pfunKleeneIter_mono hmono hmn))

@[simp]
theorem pfunKleeneChain_apply (F : (α →. β) → (α →. β))
    (hmono : ∀ ⦃f g : α →. β⦄, PFunLe f g → PFunLe (F f) (F g)) (n : ℕ) :
    pfunKleeneChain F hmono n = pfunKleeneIter F n :=
  rfl

/-- Kleene's least fixed point of an `ω`-continuous functional `F : (α →. β) → (α →. β)`,
defined as the `ω`-supremum of the Kleene approximants `F^[n] ⊥`. -/
noncomputable def pfunKleeneLeastFixedPoint (F : (α →. β) → (α →. β))
    (hF : PFunOmegaContinuous F) : α →. β :=
  (pfunDomainOmegaCPO α β).ωSup (pfunKleeneChain F hF.monotone)

/-- Pointwise membership characterization of `pfunKleeneLeastFixedPoint`. -/
theorem mem_pfunKleeneLeastFixedPoint_iff (F : (α →. β) → (α →. β))
    (hF : PFunOmegaContinuous F) (a : α) (b : β) :
    b ∈ pfunKleeneLeastFixedPoint F hF a ↔ ∃ n : ℕ, b ∈ F^[n] (pfunEmpty α β) a := by
  change b ∈ (pfunDomainOmegaCPO α β).ωSup (pfunKleeneChain F hF.monotone) a ↔ _
  rw [mem_ωSup_pfun_iff]
  rfl

/-- Every Kleene approximant lies below `pfunKleeneLeastFixedPoint F hF`. -/
theorem pfunKleeneIter_le_pfunKleeneLeastFixedPoint (F : (α →. β) → (α →. β))
    (hF : PFunOmegaContinuous F) (n : ℕ) :
    PFunLe (pfunKleeneIter F n) (pfunKleeneLeastFixedPoint F hF) :=
  (pfunDomainOmegaCPO α β).le_ωSup (pfunKleeneChain F hF.monotone) n

/-- Kleene's fixed-point theorem: `pfunKleeneLeastFixedPoint F hF` is a fixed point of `F`. -/
theorem pfunKleeneLeastFixedPoint_isFixedPt (F : (α →. β) → (α →. β))
    (hF : PFunOmegaContinuous F) :
    Function.IsFixedPt F (pfunKleeneLeastFixedPoint F hF) := by
  ext a b
  rw [show pfunKleeneLeastFixedPoint F hF =
      (pfunDomainOmegaCPO α β).ωSup (pfunKleeneChain F hF.monotone) from rfl]
  rw [hF.mem_map_ωSup_iff, mem_ωSup_pfun_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by simpa [pfunKleeneChain_apply, pfunKleeneIter_succ] using hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      exact False.elim (not_mem_pfunEmpty a b hn)
    | succ k =>
      exact ⟨k, by simpa [pfunKleeneChain_apply, pfunKleeneIter_succ] using hn⟩

/-- `pfunKleeneLeastFixedPoint F hF` lies below every pre-fixed point `F g ≤ g`. -/
theorem pfunKleeneLeastFixedPoint_le_of_prefixed (F : (α →. β) → (α →. β))
    (hF : PFunOmegaContinuous F) {g : α →. β} (hg : PFunLe (F g) g) :
    PFunLe (pfunKleeneLeastFixedPoint F hF) g := by
  refine (pfunDomainOmegaCPO α β).ωSup_le (pfunKleeneChain F hF.monotone) g fun n => ?_
  induction n with
  | zero => exact pfunEmpty_le g
  | succ k ih =>
    change PFunLe (pfunKleeneIter F (k + 1)) g
    rw [pfunKleeneIter_succ]
    exact pfunLe_trans (hF.monotone ih) hg

/-- Kleene's least fixed-point theorem: `pfunKleeneLeastFixedPoint F hF` is the least fixed
point of `F` in `(α →. β, pfunDomainOrder)`. -/
theorem pfunKleeneLeastFixedPoint_isLeast_fixedPt (F : (α →. β) → (α →. β))
    (hF : PFunOmegaContinuous F) :
    @IsLeast (α →. β) (pfunDomainOrder α β).toLE { g | Function.IsFixedPt F g }
      (pfunKleeneLeastFixedPoint F hF) :=
  ⟨pfunKleeneLeastFixedPoint_isFixedPt F hF,
    fun g hg => pfunKleeneLeastFixedPoint_le_of_prefixed F hF (hg.symm ▸ pfunLe_refl g)⟩

end ContinuityAndKleene

section FixedPointInduction

variable {α : Type u} {β : Type v}

/-- A predicate on `α →. β` is admissible (inclusive) if it holds at `pfunEmpty α β` and is
closed under suprema of ascending `ω`-chains. -/
def PFunAdmissible (P : (α →. β) → Prop) : Prop :=
  P (pfunEmpty α β) ∧
    ∀ c : @OmegaCompletePartialOrder.Chain (α →. β) (pfunDomainOrder α β).toPreorder,
      (∀ n, P (c n)) → P ((pfunDomainOmegaCPO α β).ωSup c)

theorem pfunAdmissible_def (P : (α →. β) → Prop) :
    PFunAdmissible P ↔
      P (pfunEmpty α β) ∧
        ∀ c : @OmegaCompletePartialOrder.Chain (α →. β) (pfunDomainOrder α β).toPreorder,
          (∀ n, P (c n)) → P ((pfunDomainOmegaCPO α β).ωSup c) :=
  Iff.rfl

/-- Scott's fixed-point induction principle for `ω`-continuous functionals on `α →. β`. -/
theorem pfunScottFixedPointInduction {F : (α →. β) → (α →. β)}
    (hF : PFunOmegaContinuous F) {P : (α →. β) → Prop}
    (hP : PFunAdmissible P) (hstep : ∀ f, P f → P (F f)) :
    P (pfunKleeneLeastFixedPoint F hF) := by
  refine hP.2 (pfunKleeneChain F hF.monotone) fun n => ?_
  induction n with
  | zero => exact hP.1
  | succ k ih =>
    simpa only [pfunKleeneChain_apply, pfunKleeneIter_succ] using hstep _ ih

/-- Admissibility of conjunctions. -/
theorem pfunAdmissible_and {P Q : (α →. β) → Prop}
    (hP : PFunAdmissible P) (hQ : PFunAdmissible Q) :
    PFunAdmissible (fun f => P f ∧ Q f) :=
  ⟨⟨hP.1, hQ.1⟩, fun c hc => ⟨hP.2 c fun n => (hc n).1, hQ.2 c fun n => (hc n).2⟩⟩

/-- Admissibility of arbitrary universal quantifications. -/
theorem pfunAdmissible_iForall {ι : Sort*} {P : ι → (α →. β) → Prop}
    (hP : ∀ i, PFunAdmissible (P i)) :
    PFunAdmissible (fun f => ∀ i, P i f) :=
  ⟨fun i => (hP i).1, fun c hc i => (hP i).2 c fun n => hc n i⟩

/-- Admissibility of upper-boundedness `PFunLe · g`. -/
theorem pfunAdmissible_le (g : α →. β) :
    PFunAdmissible (fun f => PFunLe f g) :=
  ⟨pfunEmpty_le g, fun c hc => (pfunDomainOmegaCPO α β).ωSup_le c g hc⟩

/-- Admissibility of relational Hoare partial-correctness predicates. -/
theorem pfunAdmissible_hoare (R : α → β → Prop) :
    PFunAdmissible (fun f => ∀ a b, b ∈ f a → R a b) := by
  refine ⟨fun a b h => False.elim (not_mem_pfunEmpty a b h), fun c hc a b hb => ?_⟩
  rcases (mem_ωSup_pfun_iff c a b).mp hb with ⟨n, hbn⟩
  exact hc n a b hbn

/-- Park's fixed-point induction principle derived via Scott fixed-point induction. -/
theorem pfunParkInduction {F : (α →. β) → (α →. β)} (hF : PFunOmegaContinuous F)
    {g : α →. β} (hg : PFunLe (F g) g) :
    PFunLe (pfunKleeneLeastFixedPoint F hF) g :=
  pfunScottFixedPointInduction hF (pfunAdmissible_le g)
    (fun _ hf => pfunLe_trans (hF.monotone hf) hg)

end FixedPointInduction

section WhileLoopSemantics

variable {σ : Type u}

/-- One-step denotational functional for a tail-recursive `while cond do body` loop. -/
@[expose] def whileLoopFunctional (cond : σ → Bool) (body : σ →. σ) (f : σ →. σ) : σ →. σ :=
  fun s => if cond s then (body s).bind f else Part.some s

theorem whileLoopFunctional_def (cond : σ → Bool) (body : σ →. σ) (f : σ →. σ) :
    whileLoopFunctional cond body f =
      fun s => if cond s then (body s).bind f else Part.some s :=
  rfl

theorem whileLoopFunctional_apply (cond : σ → Bool) (body f : σ →. σ) (s : σ) :
    whileLoopFunctional cond body f s =
      if cond s then (body s).bind f else Part.some s :=
  rfl

theorem mem_whileLoopFunctional_iff (cond : σ → Bool) (body f : σ →. σ) (s t : σ) :
    t ∈ whileLoopFunctional cond body f s ↔
      (cond s = true ∧ ∃ s', s' ∈ body s ∧ t ∈ f s') ∨ (cond s = false ∧ t = s) := by
  cases hc : cond s
  · simp [whileLoopFunctional_apply, hc, eq_comm]
  · simp only [whileLoopFunctional_apply, hc, ↓reduceIte, true_and, Bool.true_eq_false, false_and,
      or_false]
    exact Part.mem_bind_iff

/-- The `while`-loop functional is Scott-continuous on `(σ →. σ, PFunLe)`. -/
theorem pfunScottContinuous_whileLoopFunctional (cond : σ → Bool) (body : σ →. σ) :
    PFunScottContinuous (whileLoopFunctional cond body) := by
  rw [pfunScottContinuous_iff_finite_approx]
  refine ⟨?_, ?_⟩
  · intro f g hfg s t ht
    rw [mem_whileLoopFunctional_iff] at ht ⊢
    rcases ht with ⟨hc, s', hs', ht'⟩ | ⟨hc, rfl⟩
    · exact Or.inl ⟨hc, s', hs', hfg s' t ht'⟩
    · exact Or.inr ⟨hc, rfl⟩
  · intro f s t ht
    rw [mem_whileLoopFunctional_iff] at ht
    rcases ht with ⟨hc, s', hs', ht'⟩ | ⟨hc, rfl⟩
    · have hsub : ({s'} : Set σ) ⊆ f.Dom :=
        Set.singleton_subset_iff.mpr ((PFun.mem_dom f s').mpr ⟨t, ht'⟩)
      refine ⟨f.restrict hsub, fun x y hxy => ((PFun.mem_restrict hsub x y).mp hxy).2, ?_, ?_⟩
      · rw [PFun.dom_restrict]
        exact Set.finite_singleton s'
      · rw [mem_whileLoopFunctional_iff]
        exact Or.inl ⟨hc, s', hs',
          (PFun.mem_restrict hsub s' t).mpr ⟨Set.mem_singleton s', ht'⟩⟩
    · refine ⟨pfunEmpty σ σ, pfunEmpty_le f, by simp, ?_⟩
      rw [mem_whileLoopFunctional_iff]
      exact Or.inr ⟨hc, rfl⟩

/-- The `while`-loop functional is `ω`-continuous on `(σ →. σ, PFunLe)`. -/
theorem pfunOmegaContinuous_whileLoopFunctional (cond : σ → Bool) (body : σ →. σ) :
    PFunOmegaContinuous (whileLoopFunctional cond body) :=
  (pfunScottContinuous_whileLoopFunctional cond body).toOmegaContinuous

/-- Denotational semantics of `while cond do body` as the Kleene least fixed point of
`whileLoopFunctional cond body`. -/
noncomputable def whileLoopDenotation (cond : σ → Bool) (body : σ →. σ) : σ →. σ :=
  pfunKleeneLeastFixedPoint (whileLoopFunctional cond body)
    (pfunOmegaContinuous_whileLoopFunctional cond body)

/-- Unfolding fixed-point equation for `whileLoopDenotation`. -/
theorem whileLoopDenotation_unfold (cond : σ → Bool) (body : σ →. σ) :
    whileLoopDenotation cond body =
      whileLoopFunctional cond body (whileLoopDenotation cond body) :=
  (pfunKleeneLeastFixedPoint_isFixedPt (whileLoopFunctional cond body)
    (pfunOmegaContinuous_whileLoopFunctional cond body)).symm

/-- Pointwise unfolding characterization of `whileLoopDenotation`. -/
theorem mem_whileLoopDenotation_iff_unfold (cond : σ → Bool) (body : σ →. σ) (s t : σ) :
    t ∈ whileLoopDenotation cond body s ↔
      (cond s = true ∧ ∃ s', s' ∈ body s ∧ t ∈ whileLoopDenotation cond body s') ∨
        (cond s = false ∧ t = s) := by
  conv_lhs => rw [whileLoopDenotation_unfold]
  exact mem_whileLoopFunctional_iff cond body (whileLoopDenotation cond body) s t

/-- One-step sum transition partial function corresponding to `while cond do body`,
for comparison with Mathlib's `PFun.fix`. -/
@[expose] def whileLoopStep (cond : σ → Bool) (body : σ →. σ) : σ →. σ ⊕ σ :=
  fun s => if cond s then (body s).map Sum.inr else Part.some (Sum.inl s)

theorem whileLoopStep_apply (cond : σ → Bool) (body : σ →. σ) (s : σ) :
    whileLoopStep cond body s =
      if cond s then (body s).map Sum.inr else Part.some (Sum.inl s) :=
  rfl

/-- Denotational equivalence between Kleene least fixed-point `while`-loop semantics and
Mathlib's well-founded first-return operator `PFun.fix`. -/
theorem whileLoopDenotation_eq_pfunFix (cond : σ → Bool) (body : σ →. σ) :
    whileLoopDenotation cond body = PFun.fix (whileLoopStep cond body) := by
  apply pfunLe_antisymm
  · refine pfunParkInduction (pfunOmegaContinuous_whileLoopFunctional cond body) ?_
    intro s t ht
    rw [mem_whileLoopFunctional_iff] at ht
    rcases ht with ⟨hc, s', hs', ht'⟩ | ⟨hc, rfl⟩
    · rw [PFun.mem_fix_iff]
      refine Or.inr ⟨s', ?_, ht'⟩
      simp only [whileLoopStep_apply, hc, ↓reduceIte, Part.mem_map_iff]
      exact ⟨s', hs', rfl⟩
    · apply PFun.fix_stop
      simp [whileLoopStep_apply, hc]
  · intro s t ht
    refine PFun.fixInduction' ht (fun s_final hstop => ?_) (fun s₀ s₁ _ hstep ih => ?_)
    · cases hc : cond s_final
      · simp only [whileLoopStep_apply, hc, Bool.false_eq_true, ↓reduceIte,
          Part.mem_some_iff, Sum.inl.injEq] at hstop
        exact (mem_whileLoopDenotation_iff_unfold cond body s_final t).mpr
          (Or.inr ⟨hc, hstop⟩)
      · simp only [whileLoopStep_apply, hc, ↓reduceIte, Part.mem_map_iff] at hstop
        rcases hstop with ⟨_, _, hne⟩
        cases hne
    · cases hc : cond s₀
      · simp only [whileLoopStep_apply, hc, Bool.false_eq_true, ↓reduceIte,
          Part.mem_some_iff] at hstep
        cases hstep
      · simp only [whileLoopStep_apply, hc, ↓reduceIte, Part.mem_map_iff,
          Sum.inr.injEq] at hstep
        rcases hstep with ⟨s', hs', rfl⟩
        exact (mem_whileLoopDenotation_iff_unfold cond body s₀ t).mpr
          (Or.inl ⟨hc, s', hs', ih⟩)

/-- Step-indexed operational execution predicate: starting from `s`, the loop executes `body`
exactly `n` times while `cond` holds and terminates at state `t` where `cond t = false`. -/
def WhileLoopTerminatesIn (cond : σ → Bool) (body : σ →. σ) : ℕ → σ → σ → Prop
  | 0, s, t => cond s = false ∧ t = s
  | n + 1, s, t => cond s = true ∧ ∃ s', s' ∈ body s ∧ WhileLoopTerminatesIn cond body n s' t

theorem whileLoopTerminatesIn_zero (cond : σ → Bool) (body : σ →. σ) (s t : σ) :
    WhileLoopTerminatesIn cond body 0 s t ↔ cond s = false ∧ t = s :=
  Iff.rfl

theorem whileLoopTerminatesIn_succ (cond : σ → Bool) (body : σ →. σ) (n : ℕ) (s t : σ) :
    WhileLoopTerminatesIn cond body (n + 1) s t ↔
      cond s = true ∧ ∃ s', s' ∈ body s ∧ WhileLoopTerminatesIn cond body n s' t :=
  Iff.rfl

/-- Characterization of the `n`-th Kleene approximant of `whileLoopFunctional` via bounded
step counts strictly less than `n`. -/
theorem mem_whileLoopIter_iff (cond : σ → Bool) (body : σ →. σ) (n : ℕ) (s t : σ) :
    t ∈ (whileLoopFunctional cond body)^[n] (pfunEmpty σ σ) s ↔
      ∃ k < n, WhileLoopTerminatesIn cond body k s t := by
  induction n generalizing s with
  | zero =>
    simp [pfunEmpty_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_whileLoopFunctional_iff]
    constructor
    · rintro (⟨hc, s', hs', ht'⟩ | ⟨hc, rfl⟩)
      · rcases (ih s').mp ht' with ⟨k, hk, hterm⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, hc, s', hs', hterm⟩
      · exact ⟨0, Nat.zero_lt_succ n, hc, rfl⟩
    · rintro ⟨k, hk, hterm⟩
      cases k with
      | zero =>
        exact Or.inr hterm
      | succ k =>
        rcases hterm with ⟨hc, s', hs', hterm'⟩
        exact Or.inl ⟨hc, s', hs', (ih s').mpr ⟨k, Nat.lt_of_succ_lt_succ hk, hterm'⟩⟩

/-- Step-indexed termination characterization of `whileLoopDenotation`. -/
theorem mem_whileLoopDenotation_iff_exists_steps (cond : σ → Bool) (body : σ →. σ)
    (s t : σ) :
    t ∈ whileLoopDenotation cond body s ↔
      ∃ n : ℕ, WhileLoopTerminatesIn cond body n s t := by
  rw [whileLoopDenotation, mem_pfunKleeneLeastFixedPoint_iff]
  constructor
  · rintro ⟨n, hn⟩
    rcases (mem_whileLoopIter_iff cond body n s t).mp hn with ⟨k, _, hterm⟩
    exact ⟨k, hterm⟩
  · rintro ⟨k, hterm⟩
    exact ⟨k + 1, (mem_whileLoopIter_iff cond body (k + 1) s t).mpr ⟨k, Nat.lt_succ_self k, hterm⟩⟩

/-- Hoare partial-correctness invariant rule for `while`-loops, proved by Scott fixed-point
induction. -/
theorem whileLoop_partialCorrectness (cond : σ → Bool) (body : σ →. σ)
    (Inv : σ → Prop)
    (hbody : ∀ s s', Inv s → cond s = true → s' ∈ body s → Inv s') :
    ∀ s t, Inv s → t ∈ whileLoopDenotation cond body s → Inv t ∧ cond t = false := by
  have hInd :=
    pfunScottFixedPointInduction (pfunOmegaContinuous_whileLoopFunctional cond body)
      (pfunAdmissible_hoare (fun s t => Inv s → Inv t ∧ cond t = false))
      (fun f hf s t ht hInv => by
        rw [mem_whileLoopFunctional_iff] at ht
        rcases ht with ⟨hc, s', hs', ht'⟩ | ⟨hc, rfl⟩
        · exact hf s' t ht' (hbody s s' hInv hc hs')
        · exact ⟨hInv, hc⟩)
  exact fun s t hInv ht => hInd s t ht hInv

/-- Total-correctness termination theorem via a well-founded variant relation. -/
theorem whileLoop_terminates_of_wf {α : Type w} {r : α → α → Prop} (hr : WellFounded r)
    (cond : σ → Bool) (body : σ →. σ) (Inv : σ → Prop) (V : σ → α)
    (hstep : ∀ s, Inv s → cond s = true → ∃ s', s' ∈ body s ∧ Inv s' ∧ r (V s') (V s)) :
    ∀ s, Inv s → ∃ t, t ∈ whileLoopDenotation cond body s ∧ Inv t ∧ cond t = false := by
  intro s hInv
  induction hacc : V s using hr.induction generalizing s with
  | h v ih =>
    subst hacc
    cases hc : cond s
    · exact ⟨s, (mem_whileLoopDenotation_iff_unfold cond body s s).mpr (Or.inr ⟨hc, rfl⟩),
        hInv, hc⟩
    · rcases hstep s hInv hc with ⟨s', hs', hInv', hdec⟩
      rcases ih (V s') hdec s' hInv' rfl with ⟨t, ht, hInvt, hct⟩
      exact ⟨t,
        (mem_whileLoopDenotation_iff_unfold cond body s t).mpr (Or.inl ⟨hc, s', hs', ht⟩),
        hInvt, hct⟩

/-- Total-correctness termination theorem via a natural-number loop variant. -/
theorem whileLoop_terminates_of_variant (cond : σ → Bool) (body : σ →. σ)
    (Inv : σ → Prop) (V : σ → ℕ)
    (hstep : ∀ s, Inv s → cond s = true → ∃ s', s' ∈ body s ∧ Inv s' ∧ V s' < V s) :
    ∀ s, Inv s → ∃ t, t ∈ whileLoopDenotation cond body s ∧ Inv t ∧ cond t = false :=
  whileLoop_terminates_of_wf Nat.lt_wfRel.wf cond body Inv V hstep

/-- Guard condition for the countdown addition loop on `ℕ × ℕ`: continue while `p.1 > 0`. -/
@[expose] def addLoopCond (p : ℕ × ℕ) : Bool :=
  decide (0 < p.1)

/-- Body of the countdown addition loop on `ℕ × ℕ`: decrement `p.1` and increment `p.2`. -/
@[expose] def addLoopBody : ℕ × ℕ →. ℕ × ℕ :=
  PFun.lift fun p => (p.1 - 1, p.2 + 1)

theorem addLoopCond_apply (a b : ℕ) : addLoopCond (a, b) = decide (0 < a) :=
  rfl

theorem addLoopBody_apply (a b : ℕ) : addLoopBody (a, b) = Part.some (a - 1, b + 1) :=
  rfl

/-- Concrete terminating loop witness: the countdown addition loop on `ℕ × ℕ` produces
`(0, a + b)` from every starting state `(a, b)`. -/
theorem addLoop_mem_denotation (a b : ℕ) :
    (0, a + b) ∈ whileLoopDenotation addLoopCond addLoopBody (a, b) := by
  have hterm :=
    whileLoop_terminates_of_variant addLoopCond addLoopBody
      (fun p => p.1 + p.2 = a + b) Prod.fst
      (fun p hInv hc => by
        have hpos : 0 < p.1 := by simpa [addLoopCond] using hc
        refine ⟨(p.1 - 1, p.2 + 1), ?_, ?_, ?_⟩
        · simp [addLoopBody, PFun.coe_val]
        · dsimp only
          omega
        · dsimp only
          omega)
      (a, b) rfl
  rcases hterm with ⟨⟨t₁, t₂⟩, ht, hsum, hfalse⟩
  have ht₁ : t₁ = 0 := by
    have hnot : ¬(0 < t₁) := by simpa [addLoopCond] using hfalse
    omega
  have ht₂ : t₂ = a + b := by
    dsimp only at hsum
    omega
  simpa [ht₁, ht₂] using ht

/-- Termination witness: `(a, b)` belongs to the domain of the addition loop denotation. -/
theorem addLoop_terminates (a b : ℕ) :
    (a, b) ∈ (whileLoopDenotation addLoopCond addLoopBody).Dom :=
  (PFun.mem_dom _ _).mpr ⟨(0, a + b), addLoop_mem_denotation a b⟩

/-- Exact denotational output of the countdown addition loop on `(a, b)`. -/
theorem addLoop_denotation_apply (a b : ℕ) :
    whileLoopDenotation addLoopCond addLoopBody (a, b) = Part.some (0, a + b) :=
  Part.eq_some_iff.mpr (addLoop_mem_denotation a b)

/-- Concrete non-terminating loop witness: a loop whose guard is identically `true` with
identity body denotes the bottom partial function `pfunEmpty σ σ`. -/
theorem divergeLoop_denotation_eq_empty (σ : Type u) :
    whileLoopDenotation (fun _ : σ => true) (PFun.lift id) = pfunEmpty σ σ := by
  rw [← pfunLe_pfunEmpty_iff]
  refine pfunParkInduction
    (pfunOmegaContinuous_whileLoopFunctional (fun _ => true) (PFun.lift id)) ?_
  intro s t ht
  rw [mem_whileLoopFunctional_iff] at ht
  rcases ht with ⟨_, _, _, ht'⟩ | ⟨hc, _⟩
  · exact ht'
  · cases hc

end WhileLoopSemantics

end PaperLib.Data.StreamSeqPFunDomain
