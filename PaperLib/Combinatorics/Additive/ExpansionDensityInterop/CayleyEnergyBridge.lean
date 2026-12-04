module

public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Combinatorics.Additive.DoublingConst
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Sum Graphs, Cayley Sum Graphs, Additive Energy, and Sidon Bounds

This module bridges bipartite simple graphs from `TauCeti.Combinatorics.SimpleGraph.Bipartite`,
acyclic graph degree bounds from `TauCeti.Combinatorics.SimpleGraph.Acyclic`, $C_4$-freeness from
`PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal`, and additive Sidon sets and
energies from `PaperLib.Combinatorics.Additive.Sidon` and `Mathlib.Combinatorics.Additive`.

## Main declarations

* `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_def`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_adj_inl_inr`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_adj_inr_inl`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_adj_inl_inl`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_adj_inr_inr`,
  `Combinatorics.AdditiveExpansionInterop.instDecidableRelBipartiteSumGraphAdj`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_le_completeBipartiteGraph`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_isBipartiteWith`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_isBipartite`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_between_eq`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_degree_inl`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_card_edgeFinset`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_degree_inr_eq_addConvolution`.
* `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_codegree_inl_eq`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_codegree_eq_energy`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_offDiag_codegree_eq_energy_sub`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteSumGraph_sum_sq_degree_inr_eq_energy`,
  `Combinatorics.AdditiveExpansionInterop.card_sq_mul_card_sq_le_card_add_mul_addEnergy_via_graph`,
  `Combinatorics.AdditiveExpansionInterop.additiveEnergy_cauchySchwarz_doubling_le`,
  `Combinatorics.AdditiveExpansionInterop.exists_unique_sum_of_bipartiteSumGraph_isAcyclic`,
  `Combinatorics.AdditiveExpansionInterop.exists_unique_sum_addConvolution_of_isAcyclic`,
  `Combinatorics.AdditiveExpansionInterop.card_mul_card_add_one_le_of_bipartiteSumGraph_isAcyclic`,
  `Combinatorics.AdditiveExpansionInterop.not_isAcyclic_bipartiteSumGraph_of_card_add_lt`.
* `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_def`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_adj_inl_inr`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_adj_inr_inl`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_adj_inl_inl`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_adj_inr_inr`,
  `Combinatorics.AdditiveExpansionInterop.instDecidableRelBipartiteCayleySumGraphAdj`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_isBipartiteWith`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_isBipartite`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraphFourCycles`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraphFourCycles_def`,
  `Combinatorics.AdditiveExpansionInterop.mem_bipartiteCayleySumGraphFourCycles_iff`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_closedFourWalk_card_eq_energy`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_fourCycle_card_eq_offDiagEnergy`.
* `Combinatorics.AdditiveExpansionInterop.sidonSet_bipartiteSumGraph_c4Free`,
  `Combinatorics.AdditiveExpansionInterop.sidonSet_bipartiteCayleySumGraph_c4Free`,
  `Combinatorics.AdditiveExpansionInterop.bipartiteCayleySumGraph_c4Free_iff_energy_eq`,
  `Combinatorics.AdditiveExpansionInterop.card_lt_erdosTuran_of_bipartiteSumGraph_c4Free`,
  `Combinatorics.AdditiveExpansionInterop.card_mul_pred_le_of_bipartiteSumGraph_c4Free`.
* Concrete non-vacuity and sharpness witnesses:
  `exists_acyclic_bipartiteSumGraph_witness`,
  `exists_c4Free_not_acyclic_bipartiteSumGraph_sidon_witness`,
  `exists_not_c4Free_nonSidon_bipartiteSumGraph_witness`,
  `exists_bipartiteCayleySumGraph_fourCycle_pos_witness`,
  `exists_bipartiteCayleySumGraph_zmodSeven_witness`.
-/

public section

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Combinatorics.AdditiveExpansionInterop

section BipartiteSumGraph

/-- The bipartite sum graph `bipartiteSumGraph A B` on `↥A ⊕ ↥(A + B)`, joining `inl a` to `inr s`
whenever there exists `b ∈ B` with `a + b = s`. -/
@[expose] def bipartiteSumGraph {G : Type*} [AddCommMonoid G] [DecidableEq G] (A B : Finset G) :
    SimpleGraph (↥A ⊕ ↥(A + B)) where
  Adj u v := match u, v with
    | .inl a, .inr s => ∃ b ∈ B, (a : G) + b = (s : G)
    | .inr s, .inl a => ∃ b ∈ B, (a : G) + b = (s : G)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (a | s) (a' | s') h <;> exact h⟩
  loopless := ⟨by rintro (a | s) h <;> exact h⟩

/-- Definitional expansion of `bipartiteSumGraph`. -/
theorem bipartiteSumGraph_def {G : Type*} [AddCommMonoid G] [DecidableEq G] (A B : Finset G) :
    bipartiteSumGraph A B =
      { Adj := fun u v ↦ match u, v with
          | .inl a, .inr s => ∃ b ∈ B, (a : G) + b = (s : G)
          | .inr s, .inl a => ∃ b ∈ B, (a : G) + b = (s : G)
          | .inl _, .inl _ => False
          | .inr _, .inr _ => False
        symm := ⟨by rintro (a | s) (a' | s') h <;> exact h⟩
        loopless := ⟨by rintro (a | s) h <;> exact h⟩ } := rfl

/-- Left-to-right adjacency in `bipartiteSumGraph A B`. -/
@[simp, grind =]
theorem bipartiteSumGraph_adj_inl_inr {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) (a : ↥A) (s : ↥(A + B)) :
    (bipartiteSumGraph A B).Adj (.inl a) (.inr s) ↔ ∃ b ∈ B, (a : G) + b = (s : G) := Iff.rfl

/-- Right-to-left adjacency in `bipartiteSumGraph A B`. -/
@[simp, grind =]
theorem bipartiteSumGraph_adj_inr_inl {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) (s : ↥(A + B)) (a : ↥A) :
    (bipartiteSumGraph A B).Adj (.inr s) (.inl a) ↔ ∃ b ∈ B, (a : G) + b = (s : G) := Iff.rfl

/-- Left-to-left non-adjacency in `bipartiteSumGraph A B`. -/
@[simp]
theorem bipartiteSumGraph_adj_inl_inl {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) (a₁ a₂ : ↥A) : ¬ (bipartiteSumGraph A B).Adj (.inl a₁) (.inl a₂) := id

/-- Right-to-right non-adjacency in `bipartiteSumGraph A B`. -/
@[simp]
theorem bipartiteSumGraph_adj_inr_inr {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) (s₁ s₂ : ↥(A + B)) : ¬ (bipartiteSumGraph A B).Adj (.inr s₁) (.inr s₂) := id

/-- Scoped decidable adjacency instance for `bipartiteSumGraph`. -/
scoped instance instDecidableRelBipartiteSumGraphAdj {G : Type*} [AddCommMonoid G]
    [DecidableEq G] (A B : Finset G) : DecidableRel (bipartiteSumGraph A B).Adj
  | .inl _, .inl _ => isFalse (bipartiteSumGraph_adj_inl_inl A B _ _)
  | .inl a, .inr s =>
      decidable_of_iff (∃ b ∈ B, (a : G) + b = (s : G)) (bipartiteSumGraph_adj_inl_inr A B a s).symm
  | .inr s, .inl a =>
      decidable_of_iff (∃ b ∈ B, (a : G) + b = (s : G)) (bipartiteSumGraph_adj_inr_inl A B s a).symm
  | .inr _, .inr _ => isFalse (bipartiteSumGraph_adj_inr_inr A B _ _)

/-- Every `bipartiteSumGraph A B` is a subgraph of `completeBipartiteGraph ↥A ↥(A + B)`. -/
theorem bipartiteSumGraph_le_completeBipartiteGraph {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) :
    bipartiteSumGraph A B ≤ completeBipartiteGraph ↥A ↥(A + B) := by
  rintro (a | s) (a' | s') h
  · exact False.elim (bipartiteSumGraph_adj_inl_inl A B a a' h)
  · simp
  · simp
  · exact False.elim (bipartiteSumGraph_adj_inr_inr A B s s' h)

/-- The canonical bipartition `Set.range Sum.inl` and `Set.range Sum.inr` of
`bipartiteSumGraph A B`. -/
theorem bipartiteSumGraph_isBipartiteWith {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) :
    (bipartiteSumGraph A B).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨s, h⟩
    exact Sum.inr_ne_inl h
  mem_of_adj := by
    rintro (a | s) (a' | s') h
    · exact False.elim (bipartiteSumGraph_adj_inl_inl A B a a' h)
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨s', rfl⟩⟩
    · exact Or.inr ⟨⟨s, rfl⟩, ⟨a', rfl⟩⟩
    · exact False.elim (bipartiteSumGraph_adj_inr_inr A B s s' h)

/-- Every `bipartiteSumGraph A B` is bipartite. -/
theorem bipartiteSumGraph_isBipartite {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) :
    (bipartiteSumGraph A B).IsBipartite :=
  (bipartiteSumGraph_isBipartiteWith A B).isBipartite

/-- Restricting `bipartiteSumGraph A B` between `Set.range Sum.inl` and `Set.range Sum.inr`
via `SimpleGraph.between_eq_inf_top_between` recovers `bipartiteSumGraph A B`. -/
theorem bipartiteSumGraph_between_eq {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) :
    (bipartiteSumGraph A B).between (Set.range Sum.inl) (Set.range Sum.inr) =
      bipartiteSumGraph A B := by
  rw [SimpleGraph.between_eq_inf_top_between]
  ext (a | s) (a' | s') <;> simp [SimpleGraph.between_adj]

section Cancel

variable {G : Type*} [AddCancelCommMonoid G] [DecidableEq G] (A B : Finset G)

/-- In a cancellative additive commutative monoid, each left vertex `inl a` in
`bipartiteSumGraph A B` has degree `#B`. -/
theorem bipartiteSumGraph_degree_inl (a : ↥A) :
    (bipartiteSumGraph A B).degree (.inl a) = #B := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun v hv ↦ match v with
      | .inl _ => Classical.arbitrary G
      | .inr s => Classical.choose
          ((bipartiteSumGraph_adj_inl_inr A B a s).mp
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)))
    (fun v hv ↦ by
      rcases v with a' | s
      · simp at hv
      · exact (Classical.choose_spec
          ((bipartiteSumGraph_adj_inl_inr A B a s).mp
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hv))).1)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ by
      rcases v₁ with a₁ | s₁
      · simp at hv₁
      · rcases v₂ with a₂ | s₂
        · simp at hv₂
        · have h1 := (Classical.choose_spec
            ((bipartiteSumGraph_adj_inl_inr A B a s₁).mp
              ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₁))).2
          have h2 := (Classical.choose_spec
            ((bipartiteSumGraph_adj_inl_inr A B a s₂).mp
              ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₂))).2
          dsimp only at heq
          congr 1
          exact Subtype.ext (h1.symm.trans (heq ▸ h2)))
    (fun b hb ↦ by
      have hs : (a : G) + b ∈ A + B := Finset.add_mem_add a.2 hb
      let s : ↥(A + B) := ⟨(a : G) + b, hs⟩
      have hadj : (bipartiteSumGraph A B).Adj (.inl a) (.inr s) :=
        (bipartiteSumGraph_adj_inl_inr A B a s).mpr ⟨b, hb, rfl⟩
      have hmem : (.inr s : ↥A ⊕ ↥(A + B)) ∈ (bipartiteSumGraph A B).neighborFinset (.inl a) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      refine ⟨.inr s, hmem, ?_⟩
      have hspec := Classical.choose_spec
        ((bipartiteSumGraph_adj_inl_inr A B a s).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem))
      exact add_left_cancel hspec.2)

/-- In a cancellative additive commutative monoid, `bipartiteSumGraph A B` has `#A * #B` edges. -/
theorem bipartiteSumGraph_card_edgeFinset :
    #(bipartiteSumGraph A B).edgeFinset = #A * #B := by
  let s : Finset (↥A ⊕ ↥(A + B)) := Finset.univ.image Sum.inl
  let t : Finset (↥A ⊕ ↥(A + B)) := Finset.univ.image Sum.inr
  have hbip : (bipartiteSumGraph A B).IsBipartiteWith (s : Set (↥A ⊕ ↥(A + B)))
      (t : Set (↥A ⊕ ↥(A + B))) := by
    simpa [s, t] using bipartiteSumGraph_isBipartiteWith A B
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip,
    Finset.sum_image (fun x _ y _ h ↦ Sum.inl.inj h)]
  simp [bipartiteSumGraph_degree_inl]

end Cancel

section GroupDegree

variable {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G)

/-- In an additive commutative group, the degree of `inr s` in `bipartiteSumGraph A B` equals the
additive convolution `A.addConvolution B s.1`. -/
theorem bipartiteSumGraph_degree_inr_eq_addConvolution (s : ↥(A + B)) :
    (bipartiteSumGraph A B).degree (.inr s) = A.addConvolution B s.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_add_eq]
  refine Finset.card_bij
    (fun v _ ↦ match v with
      | .inl a => ((a : G), (s : G) - (a : G))
      | .inr _ => (0, 0))
    (fun v hv ↦ by
      rcases v with a | s'
      · obtain ⟨b, hb, hab⟩ := (bipartiteSumGraph_adj_inr_inl A B s a).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
        have hba : (s : G) - (a : G) = b := sub_eq_iff_eq_add'.mpr hab.symm
        dsimp only
        rw [Finset.mem_filter, Finset.mem_product, hba]
        exact ⟨⟨a.2, hb⟩, hab⟩
      · simp at hv)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ by
      rcases v₁ with a₁ | s₁
      · rcases v₂ with a₂ | s₂
        · simp only [Prod.mk.injEq] at heq
          exact congrArg Sum.inl (Subtype.ext heq.1)
        · simp at hv₂
      · simp at hv₁)
    (fun ⟨a, b⟩ hab ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hab
      refine ⟨.inl ⟨a, hab.1.1⟩, ?_, ?_⟩
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((bipartiteSumGraph_adj_inr_inl A B s ⟨a, hab.1.1⟩).mpr ⟨b, hab.1.2, hab.2⟩)
      · simp [sub_eq_iff_eq_add'.mpr hab.2.symm])

end GroupDegree

end BipartiteSumGraph

section CodegreesAndEnergy

variable {G : Type*} [AddCancelCommMonoid G] [DecidableEq G] (A B : Finset G)

/-- The codegree of `inl a₁` and `inl a₂` in `bipartiteSumGraph A B` equals the number of pairs
`(b₁, b₂) ∈ B ×ˢ B` such that `a₁ + b₁ = a₂ + b₂`. -/
theorem bipartiteSumGraph_codegree_inl_eq (a₁ a₂ : ↥A) :
    #((bipartiteSumGraph A B).neighborFinset (.inl a₁) ∩
        (bipartiteSumGraph A B).neighborFinset (.inl a₂)) =
      #{p ∈ B ×ˢ B | (a₁ : G) + p.1 = (a₂ : G) + p.2} := by
  refine Finset.card_bij
    (fun v hv ↦ match v with
      | .inl _ => (Classical.arbitrary G, Classical.arbitrary G)
      | .inr s =>
        (Classical.choose ((bipartiteSumGraph_adj_inl_inr A B a₁ s).mp
            ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv).1)),
          Classical.choose ((bipartiteSumGraph_adj_inl_inr A B a₂ s).mp
            ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv).2))))
    (fun v hv ↦ by
      rcases v with a | s
      · simp at hv
      · have h1 := Classical.choose_spec ((bipartiteSumGraph_adj_inl_inr A B a₁ s).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv).1))
        have h2 := Classical.choose_spec ((bipartiteSumGraph_adj_inl_inr A B a₂ s).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv).2))
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨h1.1, h2.1⟩, h1.2.trans h2.2.symm⟩)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ by
      rcases v₁ with a₁' | s₁
      · simp at hv₁
      · rcases v₂ with a₂' | s₂
        · simp at hv₂
        · have h1 := Classical.choose_spec ((bipartiteSumGraph_adj_inl_inr A B a₁ s₁).mp
            ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv₁).1))
          have h2 := Classical.choose_spec ((bipartiteSumGraph_adj_inl_inr A B a₁ s₂).mp
            ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv₂).1))
          dsimp only at heq
          simp only [Prod.mk.injEq] at heq
          congr 1
          exact Subtype.ext (h1.2.symm.trans (heq.1 ▸ h2.2)))
    (fun ⟨b₁, b₂⟩ hb ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hb
      have hs : (a₁ : G) + b₁ ∈ A + B := Finset.add_mem_add a₁.2 hb.1.1
      let s : ↥(A + B) := ⟨(a₁ : G) + b₁, hs⟩
      have hmem1 : (bipartiteSumGraph A B).Adj (.inl a₁) (.inr s) :=
        (bipartiteSumGraph_adj_inl_inr A B a₁ s).mpr ⟨b₁, hb.1.1, rfl⟩
      have hmem2 : (bipartiteSumGraph A B).Adj (.inl a₂) (.inr s) :=
        (bipartiteSumGraph_adj_inl_inr A B a₂ s).mpr ⟨b₂, hb.1.2, hb.2.symm⟩
      have hv : (.inr s : ↥A ⊕ ↥(A + B)) ∈
          (bipartiteSumGraph A B).neighborFinset (.inl a₁) ∩
            (bipartiteSumGraph A B).neighborFinset (.inl a₂) :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmem1,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hmem2⟩
      refine ⟨.inr s, hv, ?_⟩
      have hs1 := Classical.choose_spec ((bipartiteSumGraph_adj_inl_inr A B a₁ s).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv).1))
      have hs2 := Classical.choose_spec ((bipartiteSumGraph_adj_inl_inr A B a₂ s).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv).2))
      ext
      · exact add_left_cancel hs1.2
      · exact add_left_cancel (hs2.2.trans hb.2))

/-- Summing all left codegrees in `bipartiteSumGraph A B` yields the additive energy `E[A, B]`. -/
theorem bipartiteSumGraph_codegree_eq_energy :
    ∑ a₁ : ↥A, ∑ a₂ : ↥A,
      #((bipartiteSumGraph A B).neighborFinset (.inl a₁) ∩
        (bipartiteSumGraph A B).neighborFinset (.inl a₂)) = E[A, B] := by
  simp_rw [bipartiteSumGraph_codegree_inl_eq]
  rw [Finset.addEnergy_eq_card_filter]
  let S : ↥A × ↥A → Finset ((G × G) × (G × G)) := fun p ↦
    ((B ×ˢ B).filter fun q ↦ (p.1 : G) + q.1 = (p.2 : G) + q.2).map
      ⟨fun q ↦ ((p.1, q.1), (p.2, q.2)), fun q₁ q₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.2 h.2.2⟩
  have hdisj : ((Finset.univ : Finset (↥A × ↥A)) : Set (↥A × ↥A)).PairwiseDisjoint S := by
    intro p₁ _ p₂ _ hp
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_product] at hx₁ hx₂
    obtain ⟨q₁, _, rfl⟩ := hx₁
    obtain ⟨q₂, _, hq⟩ := hx₂
    have hq1 : ((p₂.1 : G), q₂.1) = ((p₁.1 : G), q₁.1) := (Prod.mk.inj hq).1
    have hq2 : ((p₂.2 : G), q₂.2) = ((p₁.2 : G), q₁.2) := (Prod.mk.inj hq).2
    exact hp (Prod.ext (Subtype.ext (Prod.mk.inj hq1).1.symm)
      (Subtype.ext (Prod.mk.inj hq2).1.symm))
  have hunion : (Finset.univ : Finset (↥A × ↥A)).biUnion S =
      ((A ×ˢ B) ×ˢ A ×ˢ B).filter fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2 := by
    ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, y₁, y₂, ⟨⟨hy₁, hy₂⟩, hsum⟩, hpair⟩
      simp only at hpair
      rcases hpair with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩, hsum⟩
    · rintro ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, hsum⟩
      exact ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, b₁, b₂, ⟨⟨hb₁, hb₂⟩, hsum⟩, rfl⟩
  rw [← hunion, Finset.card_biUnion hdisj, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.card_map]

/-- Summing off-diagonal left codegrees in `bipartiteSumGraph A B` yields `E[A, B] - #A * #B`. -/
theorem bipartiteSumGraph_offDiag_codegree_eq_energy_sub :
    ∑ p ∈ (Finset.univ : Finset (↥A × ↥A)).filter (fun p ↦ p.1 ≠ p.2),
      #((bipartiteSumGraph A B).neighborFinset (.inl p.1) ∩
        (bipartiteSumGraph A B).neighborFinset (.inl p.2)) = E[A, B] - #A * #B := by
  let f : ↥A × ↥A → ℕ := fun p ↦
    #((bipartiteSumGraph A B).neighborFinset (.inl p.1) ∩
      (bipartiteSumGraph A B).neighborFinset (.inl p.2))
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (↥A × ↥A)) (fun p ↦ p.1 ≠ p.2) f
  have hdiag : ∑ p ∈ (Finset.univ : Finset (↥A × ↥A)).filter (fun p ↦ ¬ p.1 ≠ p.2), f p =
      #A * #B := by
    let diagEmb : ↥A ↪ ↥A × ↥A := ⟨fun a ↦ (a, a), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hfilt : (Finset.univ : Finset (↥A × ↥A)).filter (fun p ↦ ¬ p.1 ≠ p.2) =
        (Finset.univ : Finset ↥A).map diagEmb := by
      ext ⟨a₁, a₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_map]
      constructor
      · rintro rfl
        exact ⟨a₁, rfl⟩
      · rintro ⟨a, ha⟩
        change (a, a) = (a₁, a₂) at ha
        rcases ha with ⟨rfl, rfl⟩
        rfl
    rw [hfilt, Finset.sum_map]
    rw [Finset.sum_eq_card_nsmul (b := #B)]
    · simp
    · intro a _
      change #((bipartiteSumGraph A B).neighborFinset (.inl a) ∩
        (bipartiteSumGraph A B).neighborFinset (.inl a)) = #B
      rw [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree,
        bipartiteSumGraph_degree_inl]
  have htot : ∑ p : ↥A × ↥A, f p = E[A, B] := by
    rw [Fintype.sum_prod_type]
    exact bipartiteSumGraph_codegree_eq_energy A B
  rw [hdiag, htot] at hsplit
  exact Nat.eq_sub_of_add_eq hsplit

/-- The sum of squared degrees of the right part `↥(A + B)` in `bipartiteSumGraph A B` equals
`E[A, B]`. -/
theorem bipartiteSumGraph_sum_sq_degree_inr_eq_energy :
    ∑ s : ↥(A + B), (bipartiteSumGraph A B).degree (.inr s) ^ 2 = E[A, B] := by
  have hdeg : ∀ s : ↥(A + B), (bipartiteSumGraph A B).degree (.inr s) =
      #{p ∈ A ×ˢ B | p.1 + p.2 = s.1} := by
    intro s
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun v hv ↦ match v with
        | .inl a => ((a : G), Classical.choose
            ((bipartiteSumGraph_adj_inr_inl A B s a).mp
              ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)))
        | .inr _ => (Classical.arbitrary G, Classical.arbitrary G))
      (fun v hv ↦ by
        rcases v with a | s'
        · have h := Classical.choose_spec ((bipartiteSumGraph_adj_inr_inl A B s a).mp
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hv))
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨a.2, h.1⟩, h.2⟩
        · simp at hv)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ by
        rcases v₁ with a₁ | s₁
        · rcases v₂ with a₂ | s₂
          · simp only [Prod.mk.injEq] at heq
            exact congrArg Sum.inl (Subtype.ext heq.1)
          · simp at hv₂
        · simp at hv₁)
      (fun ⟨a, b⟩ hab ↦ by
        rw [Finset.mem_filter, Finset.mem_product] at hab
        let a' : ↥A := ⟨a, hab.1.1⟩
        have hmem : (.inl a' : ↥A ⊕ ↥(A + B)) ∈
            (bipartiteSumGraph A B).neighborFinset (.inr s) :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((bipartiteSumGraph_adj_inr_inl A B s a').mpr ⟨b, hab.1.2, hab.2⟩)
        refine ⟨.inl a', hmem, ?_⟩
        have hspec := Classical.choose_spec ((bipartiteSumGraph_adj_inr_inl A B s a').mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem))
        exact Prod.ext rfl (add_left_cancel (hspec.2.trans hab.2.symm)))
  simp_rw [hdeg]
  rw [Finset.addEnergy_eq_sum_sq', ← Finset.sum_attach (A + B)]
  rfl

/-- Cauchy–Schwarz sumset-energy inequality `#A ^ 2 * #B ^ 2 ≤ #(A + B) * E[A, B]` proved via
the degree sum and squared right-degree sum of `bipartiteSumGraph A B`. -/
theorem card_sq_mul_card_sq_le_card_add_mul_addEnergy_via_graph :
    #A ^ 2 * #B ^ 2 ≤ #(A + B) * E[A, B] := by
  let s : Finset (↥A ⊕ ↥(A + B)) := Finset.univ.image Sum.inl
  let t : Finset (↥A ⊕ ↥(A + B)) := Finset.univ.image Sum.inr
  have hbip : (bipartiteSumGraph A B).IsBipartiteWith (s : Set (↥A ⊕ ↥(A + B)))
      (t : Set (↥A ⊕ ↥(A + B))) := by
    simpa [s, t] using bipartiteSumGraph_isBipartiteWith A B
  have hsum_deg : ∑ x : ↥(A + B), (bipartiteSumGraph A B).degree (.inr x) = #A * #B := by
    have h1 := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbip
    rw [Finset.sum_image (fun x _ y _ h ↦ Sum.inr.inj h),
      bipartiteSumGraph_card_edgeFinset] at h1
    exact h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥(A + B))
    (fun _ ↦ 1) (fun x ↦ (bipartiteSumGraph A B).degree (.inr x))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, mul_one, hsum_deg] at hcs
  rw [bipartiteSumGraph_sum_sq_degree_inr_eq_energy] at hcs
  simpa [mul_pow] using hcs

section GroupDoubling

variable {H : Type*} [AddCommGroup H] [DecidableEq H] (A B : Finset H)

/-- Real-valued Cauchy–Schwarz energy lower bounds in terms of `|A + B|` and the additive doubling
constant `σ[A, B]`. -/
theorem additiveEnergy_cauchySchwarz_doubling_le :
    ((#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 / (#(A + B) : ℝ) ≤ (E[A, B] : ℝ)) ∧
      ((#A : ℝ) * (#B : ℝ) ^ 2 / (σ[A, B] : ℝ) ≤ (E[A, B] : ℝ)) := by
  have hnat : (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 ≤ (E[A, B] : ℝ) * (#(A + B) : ℝ) := by
    rw [mul_comm (E[A, B] : ℝ) (#(A + B) : ℝ)]
    exact_mod_cast card_sq_mul_card_sq_le_card_add_mul_addEnergy_via_graph A B
  have h1 : (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 / (#(A + B) : ℝ) ≤ (E[A, B] : ℝ) := by
    rcases Nat.eq_zero_or_pos #(A + B) with h0 | hpos
    · simp [h0]
    · exact div_le_of_le_mul₀ (by positivity) (by positivity) hnat
  refine ⟨h1, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  have hsig : (σ[A, B] : ℝ) = (#(A + B) : ℝ) / (#A : ℝ) := Finset.cast_addConst A B
  rw [hsig, div_div_eq_mul_div, mul_comm ((#A : ℝ) * (#B : ℝ) ^ 2) (#A : ℝ), ← mul_assoc, ← sq]
  exact h1

end GroupDoubling

section AcyclicBridge

/-- If `A.Nonempty`, `2 ≤ #B`, and `bipartiteSumGraph A B` is acyclic, then there exists a right
vertex `s : ↥(A + B)` of degree `1` (a uniquely represented sum). -/
theorem exists_unique_sum_of_bipartiteSumGraph_isAcyclic (hA : A.Nonempty) (hB : 2 ≤ #B)
    (hacyc : (bipartiteSumGraph A B).IsAcyclic) :
    ∃ s : ↥(A + B), (bipartiteSumGraph A B).degree (.inr s) = 1 := by
  obtain ⟨a₀, ha₀⟩ := hA
  have : Nonempty (↥A ⊕ ↥(A + B)) := ⟨.inl ⟨a₀, ha₀⟩⟩
  obtain ⟨v, hv⟩ := hacyc.exists_degree_le_one
  rcases v with a | s
  · rw [bipartiteSumGraph_degree_inl] at hv
    omega
  · refine ⟨s, ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp s.2
    have hadj : (bipartiteSumGraph A B).Adj (.inr s) (.inl ⟨a, ha⟩) :=
      (bipartiteSumGraph_adj_inr_inl A B s ⟨a, ha⟩).mpr ⟨b, hb, hab⟩
    have hpos : 0 < (bipartiteSumGraph A B).degree (.inr s) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨.inl ⟨a, ha⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
    omega

/-- In an additive commutative group, if `A.Nonempty`, `2 ≤ #B`, and `bipartiteSumGraph A B` is
acyclic, then there exists `s ∈ A + B` with `A.addConvolution B s = 1`. -/
theorem exists_unique_sum_addConvolution_of_isAcyclic {H : Type*} [AddCommGroup H] [DecidableEq H]
    {A B : Finset H} (hA : A.Nonempty) (hB : 2 ≤ #B)
    (hacyc : (bipartiteSumGraph A B).IsAcyclic) :
    ∃ s ∈ A + B, A.addConvolution B s = 1 := by
  obtain ⟨⟨s, hs⟩, hdeg⟩ := exists_unique_sum_of_bipartiteSumGraph_isAcyclic A B hA hB hacyc
  refine ⟨s, hs, ?_⟩
  rw [← bipartiteSumGraph_degree_inr_eq_addConvolution A B ⟨s, hs⟩]
  exact hdeg

/-- Acyclicity edge-count inequality for `bipartiteSumGraph A B`: if `A.Nonempty` and
`bipartiteSumGraph A B` is acyclic, then `#A * #B + 1 ≤ #A + #(A + B)`. -/
theorem card_mul_card_add_one_le_of_bipartiteSumGraph_isAcyclic (hA : A.Nonempty)
    (hacyc : (bipartiteSumGraph A B).IsAcyclic) :
    #A * #B + 1 ≤ #A + #(A + B) := by
  obtain ⟨a₀, ha₀⟩ := hA
  have : Nonempty (↥A ⊕ ↥(A + B)) := ⟨.inl ⟨a₀, ha₀⟩⟩
  have hle := hacyc.ncard_edgeSet_add_one_le_card
  rw [← (bipartiteSumGraph A B).coe_edgeFinset, Set.ncard_coe_finset,
    bipartiteSumGraph_card_edgeFinset, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe] at hle
  exact hle

/-- Contrapositive cycle existence: if `A.Nonempty` and `#A + #(A + B) ≤ #A * #B`, then
`bipartiteSumGraph A B` contains a cycle. -/
theorem not_isAcyclic_bipartiteSumGraph_of_card_add_lt (hA : A.Nonempty)
    (hcard : #A + #(A + B) ≤ #A * #B) :
    ¬ (bipartiteSumGraph A B).IsAcyclic := by
  intro hacyc
  have hle := card_mul_card_add_one_le_of_bipartiteSumGraph_isAcyclic A B hA hacyc
  omega

end AcyclicBridge

end CodegreesAndEnergy

section BipartiteCayleySumGraph

/-- The bipartite Cayley sum graph `bipartiteCayleySumGraph S` on `G ⊕ G`, joining `inl x` to
`inr y` whenever `x + y ∈ S`. -/
@[expose] def bipartiteCayleySumGraph {G : Type*} [AddCommMonoid G] (S : Set G) :
    SimpleGraph (G ⊕ G) where
  Adj u v := match u, v with
    | .inl x, .inr y => x + y ∈ S
    | .inr y, .inl x => x + y ∈ S
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- Definitional expansion of `bipartiteCayleySumGraph`. -/
theorem bipartiteCayleySumGraph_def {G : Type*} [AddCommMonoid G] (S : Set G) :
    bipartiteCayleySumGraph S =
      { Adj := fun u v ↦ match u, v with
          | .inl x, .inr y => x + y ∈ S
          | .inr y, .inl x => x + y ∈ S
          | .inl _, .inl _ => False
          | .inr _, .inr _ => False
        symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
        loopless := ⟨by rintro (x | y) h <;> exact h⟩ } := rfl

/-- Left-to-right adjacency in `bipartiteCayleySumGraph S`. -/
@[simp, grind =]
theorem bipartiteCayleySumGraph_adj_inl_inr {G : Type*} [AddCommMonoid G] (S : Set G) (x y : G) :
    (bipartiteCayleySumGraph S).Adj (.inl x) (.inr y) ↔ x + y ∈ S := Iff.rfl

/-- Right-to-left adjacency in `bipartiteCayleySumGraph S`. -/
@[simp, grind =]
theorem bipartiteCayleySumGraph_adj_inr_inl {G : Type*} [AddCommMonoid G] (S : Set G) (y x : G) :
    (bipartiteCayleySumGraph S).Adj (.inr y) (.inl x) ↔ x + y ∈ S := Iff.rfl

/-- Left-to-left non-adjacency in `bipartiteCayleySumGraph S`. -/
@[simp]
theorem bipartiteCayleySumGraph_adj_inl_inl {G : Type*} [AddCommMonoid G] (S : Set G)
    (x₁ x₂ : G) : ¬ (bipartiteCayleySumGraph S).Adj (.inl x₁) (.inl x₂) := id

/-- Right-to-right non-adjacency in `bipartiteCayleySumGraph S`. -/
@[simp]
theorem bipartiteCayleySumGraph_adj_inr_inr {G : Type*} [AddCommMonoid G] (S : Set G)
    (y₁ y₂ : G) : ¬ (bipartiteCayleySumGraph S).Adj (.inr y₁) (.inr y₂) := id

/-- Scoped decidable adjacency instance for `bipartiteCayleySumGraph`. -/
scoped instance instDecidableRelBipartiteCayleySumGraphAdj {G : Type*} [AddCommMonoid G]
    (S : Set G) [DecidablePred (· ∈ S)] :
    DecidableRel (bipartiteCayleySumGraph S).Adj
  | .inl _, .inl _ => isFalse (bipartiteCayleySumGraph_adj_inl_inl S _ _)
  | .inl x, .inr y => decidable_of_iff (x + y ∈ S) (bipartiteCayleySumGraph_adj_inl_inr S x y).symm
  | .inr y, .inl x => decidable_of_iff (x + y ∈ S) (bipartiteCayleySumGraph_adj_inr_inl S y x).symm
  | .inr _, .inr _ => isFalse (bipartiteCayleySumGraph_adj_inr_inr S _ _)

/-- The canonical bipartition `Set.range Sum.inl` and `Set.range Sum.inr` of
`bipartiteCayleySumGraph S`. -/
theorem bipartiteCayleySumGraph_isBipartiteWith {G : Type*} [AddCommMonoid G] (S : Set G) :
    (bipartiteCayleySumGraph S).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact Sum.inr_ne_inl h
  mem_of_adj := by
    rintro (x | y) (x' | y') h
    · exact False.elim (bipartiteCayleySumGraph_adj_inl_inl S x x' h)
    · exact Or.inl ⟨⟨x, rfl⟩, ⟨y', rfl⟩⟩
    · exact Or.inr ⟨⟨y, rfl⟩, ⟨x', rfl⟩⟩
    · exact False.elim (bipartiteCayleySumGraph_adj_inr_inr S y y' h)

/-- Every `bipartiteCayleySumGraph S` is bipartite. -/
theorem bipartiteCayleySumGraph_isBipartite {G : Type*} [AddCommMonoid G] (S : Set G) :
    (bipartiteCayleySumGraph S).IsBipartite :=
  (bipartiteCayleySumGraph_isBipartiteWith S).isBipartite

section FourCycles

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)

/-- Ordered 4-cycles `(inl x₁, inr y₁, inl x₂, inr y₂)` in `bipartiteCayleySumGraph (S : Set G)`. -/
def bipartiteCayleySumGraphFourCycles : Finset ((G × G) × (G × G)) :=
  Finset.univ.filter fun q ↦
    q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
      q.1.1 + q.1.2 ∈ S ∧ q.2.1 + q.1.2 ∈ S ∧ q.2.1 + q.2.2 ∈ S ∧ q.1.1 + q.2.2 ∈ S

/-- Definitional expansion of `bipartiteCayleySumGraphFourCycles`. -/
theorem bipartiteCayleySumGraphFourCycles_def :
    bipartiteCayleySumGraphFourCycles S =
      Finset.univ.filter fun q : (G × G) × (G × G) ↦
        q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
          q.1.1 + q.1.2 ∈ S ∧ q.2.1 + q.1.2 ∈ S ∧ q.2.1 + q.2.2 ∈ S ∧ q.1.1 + q.2.2 ∈ S := by
  rfl

/-- Membership characterization for `bipartiteCayleySumGraphFourCycles`. -/
@[simp, grind =]
theorem mem_bipartiteCayleySumGraphFourCycles_iff {q : (G × G) × (G × G)} :
    q ∈ bipartiteCayleySumGraphFourCycles S ↔
      q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
        q.1.1 + q.1.2 ∈ S ∧ q.2.1 + q.1.2 ∈ S ∧ q.2.1 + q.2.2 ∈ S ∧ q.1.1 + q.2.2 ∈ S := by
  simp [bipartiteCayleySumGraphFourCycles]

/-- The number of closed 4-walks `(inl x₁, inr y₁, inl x₂, inr y₂)` in
`bipartiteCayleySumGraph (S : Set G)` equals `Fintype.card G * E[S]`. -/
theorem bipartiteCayleySumGraph_closedFourWalk_card_eq_energy :
    #{q : (G × G) × (G × G) |
        q.1.1 + q.1.2 ∈ S ∧ q.2.1 + q.1.2 ∈ S ∧ q.2.1 + q.2.2 ∈ S ∧ q.1.1 + q.2.2 ∈ S} =
      Fintype.card G * E[S] := by
  rw [Finset.addEnergy_eq_card_filter, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_bij
    (fun q _ ↦ (q.1.1, ((q.1.1 + q.1.2, q.2.1 + q.2.2), (q.2.1 + q.1.2, q.1.1 + q.2.2))))
    (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨⟨⟨hq.1, hq.2.2.1⟩, ⟨hq.2.1, hq.2.2.2⟩⟩, ?_⟩
      abel)
    (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ _ ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, ⟨h1, h2⟩, ⟨h3, _⟩⟩ := heq
      have hy1 : y₁ = y₁' := add_left_cancel h1
      subst hy1
      have hx2 : x₂ = x₂' := add_right_cancel h3
      subst hx2
      have hy2 : y₂ = y₂' := add_left_cancel h2
      subst hy2
      rfl)
    (fun ⟨x₁, ⟨⟨s₁, s₂⟩, ⟨s₃, s₄⟩⟩⟩ h ↦ by
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at h
      refine ⟨((x₁, s₁ - x₁), (s₃ - (s₁ - x₁), s₄ - x₁)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hs1 : x₁ + (s₁ - x₁) = s₁ := add_sub_cancel x₁ s₁
        have hs3 : (s₃ - (s₁ - x₁)) + (s₁ - x₁) = s₃ := sub_add_cancel s₃ (s₁ - x₁)
        have hs2 : (s₃ - (s₁ - x₁)) + (s₄ - x₁) = s₂ := by
          have hsum : s₃ + s₄ = s₁ + s₂ := h.2.symm
          calc
            s₃ - (s₁ - x₁) + (s₄ - x₁) = (s₃ + s₄) - s₁ := by abel
            _ = (s₁ + s₂) - s₁ := by rw [hsum]
            _ = s₂ := add_sub_cancel_left s₁ s₂
        have hs4 : x₁ + (s₄ - x₁) = s₄ := add_sub_cancel x₁ s₄
        rw [hs1, hs3, hs2, hs4]
        exact ⟨h.1.1.1, h.1.2.1, h.1.1.2, h.1.2.2⟩
      · simp only [Prod.mk.injEq, true_and]
        refine ⟨⟨add_sub_cancel x₁ s₁, ?_⟩, ⟨sub_add_cancel s₃ (s₁ - x₁), add_sub_cancel x₁ s₄⟩⟩
        have hsum : s₃ + s₄ = s₁ + s₂ := h.2.symm
        calc
          s₃ - (s₁ - x₁) + (s₄ - x₁) = (s₃ + s₄) - s₁ := by abel
          _ = (s₁ + s₂) - s₁ := by rw [hsum]
          _ = s₂ := add_sub_cancel_left s₁ s₂)

/-- The number of ordered 4-cycles in `bipartiteCayleySumGraph (S : Set G)` equals
`Fintype.card G * (E[S] - (2 * #S ^ 2 - #S))`. -/
theorem bipartiteCayleySumGraph_fourCycle_card_eq_offDiagEnergy :
    #(bipartiteCayleySumGraphFourCycles S) = Fintype.card G * (E[S] - (2 * #S ^ 2 - #S)) := by
  let W : Finset ((G × G) × (G × G)) :=
    Finset.univ.filter fun q ↦
      q.1.1 + q.1.2 ∈ S ∧ q.2.1 + q.1.2 ∈ S ∧ q.2.1 + q.2.2 ∈ S ∧ q.1.1 + q.2.2 ∈ S
  let D : Finset ((G × G) × (G × G)) := W.filter fun q ↦ q.1.1 = q.2.1 ∨ q.1.2 = q.2.2
  have hsplit := Finset.card_filter_add_card_filter_not (s := W)
    (fun q : (G × G) × (G × G) ↦ q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)
  have hfc : W.filter (fun q : (G × G) × (G × G) ↦ q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2) =
      bipartiteCayleySumGraphFourCycles S := by
    ext q
    simp only [W, bipartiteCayleySumGraphFourCycles, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdeg : W.filter (fun q : (G × G) × (G × G) ↦ ¬ (q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)) = D := by
    ext q
    simp only [W, D, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hD_card : #D = Fintype.card G * (2 * #S ^ 2 - #S) := by
    let D₁ : Finset ((G × G) × (G × G)) := W.filter fun q ↦ q.1.1 = q.2.1
    let D₂ : Finset ((G × G) × (G × G)) := W.filter fun q ↦ q.1.2 = q.2.2
    have hD_union : D = D₁ ∪ D₂ := Finset.filter_or _ _ W
    have hD_inter : D₁ ∩ D₂ = W.filter fun q ↦ q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 :=
      (Finset.filter_and _ _ W).symm
    have hD₁ : #D₁ = Fintype.card G * #S ^ 2 := by
      rw [sq, ← Finset.card_product, ← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij
        (fun q _ ↦ (q.1.1, (q.1.1 + q.1.2, q.1.1 + q.2.2)))
        (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq ↦ by
          simp only [D₁, W, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨hq.1.1, hq.1.2.2.2⟩)
        (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq₁ ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ hq₂ heq ↦ by
          simp only [D₁, W, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hx1, hy1, hy2⟩
          cases hx1
          have hx2 : x₂ = x₁ := hq₁.2.symm
          have hx2' : x₂' = x₁ := hq₂.2.symm
          have hy1' : y₁ = y₁' := add_left_cancel hy1
          have hy2' : y₂ = y₂' := add_left_cancel hy2
          subst hx2 hx2' hy1' hy2'
          rfl)
        (fun ⟨x, ⟨s₁, s₂⟩⟩ hs ↦ by
          simp only [Finset.mem_product, Finset.mem_univ, true_and] at hs
          refine ⟨((x, s₁ - x), (x, s₂ - x)), ?_, ?_⟩
          · simp [D₁, W, hs.1, hs.2]
          · simp [add_sub_cancel])
    have hD₂ : #D₂ = Fintype.card G * #S ^ 2 := by
      rw [sq, ← Finset.card_product, ← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij
        (fun q _ ↦ (q.1.2, (q.1.1 + q.1.2, q.2.1 + q.1.2)))
        (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq ↦ by
          simp only [D₂, W, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨hq.1.1, hq.1.2.1⟩)
        (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq₁ ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ hq₂ heq ↦ by
          simp only [D₂, W, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hy1, hx1, hx2⟩
          cases hy1
          have hy2 : y₂ = y₁ := hq₁.2.symm
          have hy2' : y₂' = y₁ := hq₂.2.symm
          have hx1' : x₁ = x₁' := add_right_cancel hx1
          have hx2' : x₂ = x₂' := add_right_cancel hx2
          subst hy2 hy2' hx1' hx2'
          rfl)
        (fun ⟨y, ⟨s₁, s₂⟩⟩ hs ↦ by
          simp only [Finset.mem_product, Finset.mem_univ, true_and] at hs
          refine ⟨((s₁ - y, y), (s₂ - y, y)), ?_, ?_⟩
          · simp [D₂, W, hs.1, hs.2]
          · simp [sub_add_cancel])
    have hD₁₂ : #(D₁ ∩ D₂) = Fintype.card G * #S := by
      rw [hD_inter, ← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij
        (fun q _ ↦ (q.1.1, q.1.1 + q.1.2))
        (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq ↦ by
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Finset.mem_product, Finset.mem_univ, true_and]
          exact hq.1.1)
        (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq₁ ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ hq₂ heq ↦ by
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hx1, hy1⟩
          cases hx1
          have hx2 : x₂ = x₁ := hq₁.2.1.symm
          have hy2 : y₂ = y₁ := hq₁.2.2.symm
          have hx2' : x₂' = x₁ := hq₂.2.1.symm
          have hy2' : y₂' = y₁' := hq₂.2.2.symm
          have hy1' : y₁ = y₁' := add_left_cancel hy1
          subst hx2 hy2 hx2' hy2' hy1'
          rfl)
        (fun ⟨x, s⟩ hs ↦ by
          simp only [Finset.mem_product, Finset.mem_univ, true_and] at hs
          refine ⟨((x, s - x), (x, s - x)), ?_, ?_⟩
          · simp [W, hs]
          · simp [add_sub_cancel])
    have hu := Finset.card_union_add_card_inter D₁ D₂
    rw [← hD_union, hD₁, hD₂, hD₁₂] at hu
    have hleS : #S ≤ 2 * #S ^ 2 := by
      have h1 : #S ≤ #S ^ 2 := by
        rw [sq]
        exact Nat.le_mul_self #S
      omega
    zify [hleS]
    zify at hu
    linear_combination hu
  have hW : #W = Fintype.card G * E[S] :=
    bipartiteCayleySumGraph_closedFourWalk_card_eq_energy S
  have hE_le : 2 * #S ^ 2 - #S ≤ E[S] := by
    have h := Finset.two_mul_card_sq_le_addEnergy_add_card S
    omega
  rw [hfc, hdeg, hD_card, hW] at hsplit
  zify [hE_le]
  zify at hsplit
  linear_combination hsplit

end FourCycles

end BipartiteCayleySumGraph

section SidonAndC4Free

/-- A finite subset `A` of a cancellative additive commutative monoid is an additive Sidon set if
and only if `bipartiteSumGraph A A` is $C_4$-free. -/
theorem sidonSet_bipartiteSumGraph_c4Free {G : Type*} [AddCancelCommMonoid G] [DecidableEq G]
    (A : Finset G) :
    Set.IsAddSidon (A : Set G) ↔
      (SimpleGraph.cycleGraph 4).Free (bipartiteSumGraph A A) := by
  classical
  rw [Set.isAddSidon_iff, SimpleGraph.free_cycleGraph_four_iff_card_commonNeighbors_le_one]
  constructor
  · intro hSid u v huv
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      at hw₁ hw₂
    rcases u with a₁ | s₁ <;> rcases v with a₂ | s₂
    · rcases w₁ with x₁ | t₁
      · simp at hw₁
      · rcases w₂ with x₂ | t₂
        · simp at hw₂
        · obtain ⟨b₁, hb₁, h11⟩ := (bipartiteSumGraph_adj_inl_inr A A a₁ t₁).mp hw₁.1
          obtain ⟨b₂, hb₂, h21⟩ := (bipartiteSumGraph_adj_inl_inr A A a₂ t₁).mp hw₁.2
          obtain ⟨b₃, hb₃, h12⟩ := (bipartiteSumGraph_adj_inl_inr A A a₁ t₂).mp hw₂.1
          obtain ⟨b₄, hb₄, h22⟩ := (bipartiteSumGraph_adj_inl_inr A A a₂ t₂).mp hw₂.2
          have ha12 : a₁ ≠ a₂ := fun h ↦ huv (congrArg Sum.inl h)
          rcases hSid a₁.2 hb₁ a₂.2 hb₂ (h11.trans h21.symm) with ⟨ha_eq, _⟩ | ⟨_, hb1_a2⟩
          · exact False.elim (ha12 (Subtype.ext ha_eq))
          · rcases hSid a₁.2 hb₃ a₂.2 hb₄ (h12.trans h22.symm) with ⟨ha_eq, _⟩ | ⟨_, hb3_a2⟩
            · exact False.elim (ha12 (Subtype.ext ha_eq))
            · have ht12 : (t₁ : G) = (t₂ : G) := by
                calc
                  (t₁ : G) = (a₁ : G) + b₁ := h11.symm
                  _ = (a₁ : G) + (a₂ : G) := by rw [hb1_a2]
                  _ = (a₁ : G) + b₃ := by rw [hb3_a2]
                  _ = (t₂ : G) := h12
              exact congrArg Sum.inr (Subtype.ext ht12)
    · rcases w₁ with x₁ | t₁
      · simp at hw₁
      · simp at hw₁
    · rcases w₁ with x₁ | t₁
      · simp at hw₁
      · simp at hw₁
    · rcases w₁ with a₁ | t₁
      · rcases w₂ with a₂ | t₂
        · obtain ⟨b₁, hb₁, h11⟩ := (bipartiteSumGraph_adj_inr_inl A A s₁ a₁).mp hw₁.1
          obtain ⟨b₂, hb₂, h21⟩ := (bipartiteSumGraph_adj_inr_inl A A s₂ a₁).mp hw₁.2
          obtain ⟨b₃, hb₃, h12⟩ := (bipartiteSumGraph_adj_inr_inl A A s₁ a₂).mp hw₂.1
          obtain ⟨b₄, hb₄, h22⟩ := (bipartiteSumGraph_adj_inr_inl A A s₂ a₂).mp hw₂.2
          have hs12 : (s₁ : G) ≠ (s₂ : G) := fun h ↦ huv (congrArg Sum.inr (Subtype.ext h))
          have hs1 : (a₁ : G) + b₁ = (a₂ : G) + b₃ := h11.trans h12.symm
          rcases hSid a₁.2 hb₁ a₂.2 hb₃ hs1 with ⟨ha_eq, _⟩ | ⟨ha1_b3, hb1_a2⟩
          · exact congrArg Sum.inl (Subtype.ext ha_eq)
          · have hs2 : (a₁ : G) + b₂ = (a₂ : G) + b₄ := h21.trans h22.symm
            have hs2' : (a₁ : G) + b₂ = b₁ + b₄ := by rw [hb1_a2, hs2]
            rcases hSid a₁.2 hb₂ hb₁ hb₄ hs2' with ⟨_, hb24⟩ | ⟨_, hb2_b1⟩
            · have ha12 : (a₁ : G) = (a₂ : G) := by
                apply add_right_cancel (b := b₄)
                calc
                  (a₁ : G) + b₄ = (a₁ : G) + b₂ := by rw [hb24]
                  _ = (a₂ : G) + b₄ := hs2
              exact congrArg Sum.inl (Subtype.ext ha12)
            · have hs_eq : (s₁ : G) = (s₂ : G) := by
                calc
                  (s₁ : G) = (a₁ : G) + b₁ := h11.symm
                  _ = (a₁ : G) + b₂ := by rw [hb2_b1]
                  _ = (s₂ : G) := h21
              exact False.elim (hs12 hs_eq)
        · simp at hw₂
      · simp at hw₁
  · intro hfree a ha b hb c hc d hd habcd
    by_cases hac : a = c
    · subst hac
      exact Or.inl ⟨rfl, add_left_cancel habcd⟩
    · by_cases had : a = d
      · subst had
        exact Or.inr ⟨rfl, add_left_cancel (habcd.trans (add_comm c a))⟩
      · have hs1 : a + b ∈ A + A := Finset.add_mem_add ha hb
        have hs2 : a + c ∈ A + A := Finset.add_mem_add ha hc
        have hne_s : (⟨a + b, hs1⟩ : ↥(A + A)) ≠ ⟨a + c, hs2⟩ := by
          intro h
          have hbc : b = c := add_left_cancel (Subtype.ext_iff.mp h)
          have had' : a = d := by
            apply add_left_cancel (a := c)
            calc
              c + a = a + b := by rw [add_comm c a, hbc]
              _ = c + d := habcd
          exact had had'
        have ha_mem1 : (.inl ⟨a, ha⟩ : ↥A ⊕ ↥(A + A)) ∈
            (bipartiteSumGraph A A).neighborFinset (.inr ⟨a + b, hs1⟩) ∩
              (bipartiteSumGraph A A).neighborFinset (.inr ⟨a + c, hs2⟩) := by
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨(bipartiteSumGraph_adj_inr_inl A A _ _).mpr ⟨b, hb, rfl⟩,
            (bipartiteSumGraph_adj_inr_inl A A _ _).mpr ⟨c, hc, rfl⟩⟩
        have hc_mem1 : (.inl ⟨c, hc⟩ : ↥A ⊕ ↥(A + A)) ∈
            (bipartiteSumGraph A A).neighborFinset (.inr ⟨a + b, hs1⟩) ∩
              (bipartiteSumGraph A A).neighborFinset (.inr ⟨a + c, hs2⟩) := by
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨(bipartiteSumGraph_adj_inr_inl A A _ _).mpr ⟨d, hd, habcd.symm⟩,
            (bipartiteSumGraph_adj_inr_inl A A _ _).mpr ⟨a, ha, add_comm c a⟩⟩
        have hcard := hfree (u := .inr ⟨a + b, hs1⟩) (v := .inr ⟨a + c, hs2⟩)
          (fun h ↦ hne_s (Sum.inr.inj h))
        have heq := Finset.card_le_one.mp hcard _ ha_mem1 _ hc_mem1
        exact False.elim (hac (Subtype.ext_iff.mp (Sum.inl.inj heq)))

private lemma free_cycleGraph_four_iff_common_adj {V : Type*} {G : SimpleGraph V} :
    (SimpleGraph.cycleGraph 4).Free G ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∀ w₁ w₂ : V,
        G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ → w₁ = w₂ := by
  constructor
  · intro hfree u v huv w₁ w₂ hu1 hv1 hu2 hv2
    by_contra hw
    let f : Fin 4 → V
      | 0 => u
      | 1 => w₁
      | 2 => v
      | 3 => w₂
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, G.ne_of_adj hu1, G.ne_of_adj hu2,
        G.ne_of_adj hv1, G.ne_of_adj hv2, (G.ne_of_adj hu1).symm, (G.ne_of_adj hu2).symm,
        (G.ne_of_adj hv1).symm, (G.ne_of_adj hv2).symm]
    have hhom : ∀ {a b : Fin 4}, (SimpleGraph.cycleGraph 4).Adj a b → G.Adj (f a) (f b) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd hab (SimpleGraph.irrefl _)
      · exact hu1
      · exfalso; revert hab; decide
      · exact hu2
      · exact hu1.symm
      · exact absurd hab (SimpleGraph.irrefl _)
      · exact hv1.symm
      · exfalso; revert hab; decide
      · exfalso; revert hab; decide
      · exact hv1
      · exact absurd hab (SimpleGraph.irrefl _)
      · exact hv2
      · exact hu2.symm
      · exfalso; revert hab; decide
      · exact hv2.symm
      · exact absurd hab (SimpleGraph.irrefl _)
    exact hfree ⟨⟨f, hhom⟩, hinj⟩
  · rintro h ⟨⟨f, hhom⟩, hinj⟩
    have huv : f 0 ≠ f 2 := fun heq ↦ by
      have h02 : (0 : Fin 4) = 2 := hinj heq
      contradiction
    have hw : f 1 ≠ f 3 := fun heq ↦ by
      have h13 : (1 : Fin 4) = 3 := hinj heq
      contradiction
    exact hw (h huv (f 1) (f 3)
      (hhom (by decide)) (hhom (by decide)).symm (hhom (by decide)).symm (hhom (by decide)))

/-- A finite subset `S` of an additive commutative group `G` is an additive Sidon set if and
only if `bipartiteCayleySumGraph (S : Set G)` is $C_4$-free. -/
theorem sidonSet_bipartiteCayleySumGraph_c4Free {G : Type*} [AddCommGroup G] (S : Finset G) :
    Set.IsAddSidon (S : Set G) ↔
      (SimpleGraph.cycleGraph 4).Free (bipartiteCayleySumGraph (S : Set G)) := by
  rw [Set.isAddSidon_iff, free_cycleGraph_four_iff_common_adj]
  constructor
  · intro hSid u v huv w₁ w₂ hu1 hv1 hu2 hv2
    rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
    · rcases w₁ with z₁ | z₁
      · simp at hu1
      · rcases w₂ with z₂ | z₂
        · simp at hu2
        · simp only [bipartiteCayleySumGraph_adj_inl_inr, Finset.mem_coe] at hu1 hv1 hu2 hv2
          have hx12 : x₁ ≠ x₂ := fun h ↦ huv (congrArg Sum.inl h)
          have hsum : (x₁ + z₁) + (x₂ + z₂) = (x₂ + z₁) + (x₁ + z₂) := by abel
          rcases hSid hu1 hv2 hv1 hu2 hsum with ⟨h1, _⟩ | ⟨_, h2⟩
          · have hx : x₁ = x₂ := add_right_cancel h1
            exact False.elim (hx12 hx)
          · have hz : z₁ = z₂ := (add_left_cancel h2).symm
            exact congrArg Sum.inr hz
    · rcases w₁ with z₁ | z₁ <;> simp at hu1 hv1
    · rcases w₁ with z₁ | z₁ <;> simp at hu1 hv1
    · rcases w₁ with z₁ | z₁
      · rcases w₂ with z₂ | z₂
        · simp only [bipartiteCayleySumGraph_adj_inr_inl, Finset.mem_coe] at hu1 hv1 hu2 hv2
          have hy12 : y₁ ≠ y₂ := fun h ↦ huv (congrArg Sum.inr h)
          have hsum : (z₁ + y₁) + (z₂ + y₂) = (z₁ + y₂) + (z₂ + y₁) := by abel
          have hcas := hSid (a := z₁ + y₁) hu1 (b := z₂ + y₂) hv2
            (c := z₁ + y₂) hv1 (d := z₂ + y₁) hu2 hsum
          rcases hcas with ⟨h1, _⟩ | ⟨_, h2⟩
          · have hy : y₁ = y₂ := add_left_cancel h1
            exact False.elim (hy12 hy)
          · have hz : z₁ = z₂ := (add_right_cancel h2).symm
            exact congrArg Sum.inl hz
        · simp at hu2
      · simp at hu1
  · intro hfree a ha b hb c hc d hd habcd
    by_cases hac : a = c
    · subst hac
      exact Or.inl ⟨rfl, add_left_cancel habcd⟩
    · by_cases had : a = d
      · subst had
        exact Or.inr ⟨rfl, add_left_cancel (habcd.trans (add_comm c a))⟩
      · have hne : (.inl (0 : G) : G ⊕ G) ≠ .inl (c - a) :=
          fun h ↦ hac (sub_eq_zero.mp (Sum.inl.inj h).symm).symm
        have hcad : c - a + d = b := by
          calc
            c - a + d = (c + d) - a := by abel
            _ = (a + b) - a := by rw [habcd]
            _ = b := add_sub_cancel_left a b
        have heq := hfree hne (.inr a) (.inr d)
          ((bipartiteCayleySumGraph_adj_inl_inr (S : Set G) 0 a).mpr (by simpa using ha))
          ((bipartiteCayleySumGraph_adj_inl_inr (S : Set G) (c - a) a).mpr (by simpa using hc))
          ((bipartiteCayleySumGraph_adj_inl_inr (S : Set G) 0 d).mpr (by simpa using hd))
          ((bipartiteCayleySumGraph_adj_inl_inr (S : Set G) (c -
            a) d).mpr (by simpa [hcad] using hb))
        exact False.elim (had (Sum.inr.inj heq))

/-- Energy characterization of $C_4$-freeness for `bipartiteCayleySumGraph (S : Set G)`:
`bipartiteCayleySumGraph (S : Set G)` is $C_4$-free if and only if `E[S] + #S = 2 * #S ^ 2`. -/
theorem bipartiteCayleySumGraph_c4Free_iff_energy_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) :
    (SimpleGraph.cycleGraph 4).Free (bipartiteCayleySumGraph (S : Set G)) ↔
      E[S] + #S = 2 * #S ^ 2 := by
  rw [← sidonSet_bipartiteCayleySumGraph_c4Free S,
    Finset.addEnergy_add_card_eq_two_mul_card_sq_iff_isAddSidon]

/-- Erdős–Turán upper bound on `A ⊆ Finset.range N` deduced from $C_4$-freeness of
`bipartiteSumGraph A A`. -/
theorem card_lt_erdosTuran_of_bipartiteSumGraph_c4Free {N : ℕ} {A : Finset ℕ} (hN : 1 ≤ N)
    (hAN : A ⊆ Finset.range N)
    (hfree : (SimpleGraph.cycleGraph 4).Free (bipartiteSumGraph A A)) :
    (#A : ℝ) < Real.sqrt N + (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  rw [← sidonSet_bipartiteSumGraph_c4Free A] at hfree
  exact Finset.card_lt_sqrt_add_rpow_quarter_add_one hN hAN hfree

/-- Singer's finite-group bound `#A * (#A - 1) + 1 ≤ Fintype.card G` deduced from $C_4$-freeness
of `bipartiteSumGraph A A`. -/
theorem card_mul_pred_le_of_bipartiteSumGraph_c4Free {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    (hfree : (SimpleGraph.cycleGraph 4).Free (bipartiteSumGraph A A)) :
    #A * (#A - 1) + 1 ≤ Fintype.card G := by
  rw [← sidonSet_bipartiteSumGraph_c4Free A] at hfree
  exact Finset.card_mul_pred_add_one_le_card_of_isAddSidon hA hfree

end SidonAndC4Free

section Witnesses

/-- Non-vacuity witness for the acyclic bridge: for `A = {0, 1}` and `B = {0, 1}` in `ℤ`,
`bipartiteSumGraph A B` is acyclic and `0 ∈ A + B` has degree `1`. -/
theorem exists_acyclic_bipartiteSumGraph_witness :
    ∃ (A B : Finset ℤ) (s : ↥(A + B)),
      A = {0, 1} ∧ B = {0, 1} ∧ (bipartiteSumGraph A B).IsAcyclic ∧
        (bipartiteSumGraph A B).degree (.inr s) = 1 := by
  let A : Finset ℤ := {0, 1}
  let B : Finset ℤ := {0, 1}
  have hs0 : (0 : ℤ) ∈ A + B := by decide
  let s : ↥(A + B) := ⟨0, hs0⟩
  have hacyc : (bipartiteSumGraph A B).IsAcyclic := by
    let f : ↥A ⊕ ↥(A + B) → ℕ
      | .inl ⟨0, _⟩ => 1
      | .inl ⟨1, _⟩ => 3
      | .inl ⟨_, _⟩ => 0
      | .inr ⟨0, _⟩ => 0
      | .inr ⟨1, _⟩ => 2
      | .inr ⟨2, _⟩ => 4
      | .inr ⟨_, _⟩ => 0
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq f ?_
    rintro (⟨a, ha⟩ | ⟨t, ht⟩) (⟨a₁, ha₁⟩ | ⟨t₁, ht₁⟩) (⟨a₂, ha₂⟩ | ⟨t₂, ht₂⟩) h1 h2 hle1 hle2
    · simp at h1
    · simp at h1
    · simp at h2
    · have ha' : a = 0 ∨ a = 1 := by simpa [A] using ha
      have ht₁' : t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2 := by
        have hmem : t₁ ∈ ({0, 1, 2} : Finset ℤ) := by
          have hsub : A + B ⊆ {0, 1, 2} := by decide
          exact hsub ht₁
        simpa using hmem
      have ht₂' : t₂ = 0 ∨ t₂ = 1 ∨ t₂ = 2 := by
        have hmem : t₂ ∈ ({0, 1, 2} : Finset ℤ) := by
          have hsub : A + B ⊆ {0, 1, 2} := by decide
          exact hsub ht₂
        simpa using hmem
      rcases ha' with rfl | rfl <;> rcases ht₁' with rfl | rfl | rfl <;>
        rcases ht₂' with rfl | rfl | rfl <;>
        simp_all [bipartiteSumGraph_adj_inl_inr, f, A, B]
    · have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by
        have hmem : t ∈ ({0, 1, 2} : Finset ℤ) := by
          have hsub : A + B ⊆ {0, 1, 2} := by decide
          exact hsub ht
        simpa using hmem
      have ha₁' : a₁ = 0 ∨ a₁ = 1 := by simpa [A] using ha₁
      have ha₂' : a₂ = 0 ∨ a₂ = 1 := by simpa [A] using ha₂
      rcases ht' with rfl | rfl | rfl <;> rcases ha₁' with rfl | rfl <;>
        rcases ha₂' with rfl | rfl <;>
        simp_all [bipartiteSumGraph_adj_inr_inl, f, A, B]
    · simp at h2
    · simp at h1
    · simp at h1
  have hdeg : (bipartiteSumGraph A B).degree (.inr s) = 1 := by
    rw [bipartiteSumGraph_degree_inr_eq_addConvolution]
    change A.addConvolution B 0 = 1
    decide
  exact ⟨A, B, s, rfl, rfl, hacyc, hdeg⟩

/-- Sharpness witness separating $C_4$-freeness from acyclicity: for `A = {0, 1, 3} : Finset ℤ`,
`bipartiteSumGraph A A` is $C_4$-free (since `A` is Sidon), not acyclic, and `E[A] = 15`. -/
theorem exists_c4Free_not_acyclic_bipartiteSumGraph_sidon_witness :
    ∃ A : Finset ℤ,
      A = {0, 1, 3} ∧
        (SimpleGraph.cycleGraph 4).Free (bipartiteSumGraph A A) ∧
        ¬ (bipartiteSumGraph A A).IsAcyclic ∧
        E[A] = 15 := by
  let A : Finset ℤ := {0, 1, 3}
  have hSid : Set.IsAddSidon (A : Set ℤ) := by
    intro a ha b hb c hc d hd habcd
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, A] at ha hb hc hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> omega
  have hfree : (SimpleGraph.cycleGraph 4).Free (bipartiteSumGraph A A) :=
    (sidonSet_bipartiteSumGraph_c4Free A).mp hSid
  have hnotacyc : ¬ (bipartiteSumGraph A A).IsAcyclic := by
    apply not_isAcyclic_bipartiteSumGraph_of_card_add_lt A A ⟨0, by decide⟩
    decide
  have hE : E[A] = 15 := by decide
  exact ⟨A, rfl, hfree, hnotacyc, hE⟩

/-- Negative sharpness witness for non-Sidon sets: for `A = {0, 1, 2} : Finset ℤ`,
`bipartiteSumGraph A A` is not $C_4$-free and `E[A] = 19`. -/
theorem exists_not_c4Free_nonSidon_bipartiteSumGraph_witness :
    ∃ A : Finset ℤ,
      A = {0, 1, 2} ∧
        ¬ (SimpleGraph.cycleGraph 4).Free (bipartiteSumGraph A A) ∧
        E[A] = 19 := by
  let A : Finset ℤ := {0, 1, 2}
  have hnotSid : ¬ Set.IsAddSidon (A : Set ℤ) := by
    intro hSid
    have h0 : (0 : ℤ) ∈ (A : Set ℤ) := by decide
    have h1 : (1 : ℤ) ∈ (A : Set ℤ) := by decide
    have h2 : (2 : ℤ) ∈ (A : Set ℤ) := by decide
    rcases hSid h0 h2 h1 h1 (by decide) with ⟨h01, _⟩ | ⟨h01, _⟩ <;> omega
  have hnotfree : ¬ (SimpleGraph.cycleGraph 4).Free (bipartiteSumGraph A A) := by
    rw [← sidonSet_bipartiteSumGraph_c4Free A]
    exact hnotSid
  have hE : E[A] = 19 := by decide
  exact ⟨A, rfl, hnotfree, hE⟩

/-- Positive and zero four-cycle witnesses for `bipartiteCayleySumGraph` over `ZMod 5`:
`S = {0, 1, 2}` has `0 < #(bipartiteCayleySumGraphFourCycles S)` while `S' = {0, 1}` has
`#(bipartiteCayleySumGraphFourCycles S') =
  0` and `(cycleGraph 4).Free (bipartiteCayleySumGraph S')`. -/
theorem exists_bipartiteCayleySumGraph_fourCycle_pos_witness :
    ∃ S S' : Finset (ZMod 5),
      S = {0, 1, 2} ∧ S' = {0, 1} ∧
        0 < #(bipartiteCayleySumGraphFourCycles S) ∧
        #(bipartiteCayleySumGraphFourCycles S') = 0 ∧
        (SimpleGraph.cycleGraph 4).Free (bipartiteCayleySumGraph (S' : Set (ZMod 5))) := by
  let S : Finset (ZMod 5) := {0, 1, 2}
  let S' : Finset (ZMod 5) := {0, 1}
  have hpos : 0 < #(bipartiteCayleySumGraphFourCycles S) := by
    rw [bipartiteCayleySumGraph_fourCycle_card_eq_offDiagEnergy S]
    have hE : E[S] = 19 := by decide
    have hcardS : #S = 3 := by decide
    rw [hE, hcardS]
    decide
  have hfree : (SimpleGraph.cycleGraph 4).Free (bipartiteCayleySumGraph (S' : Set (ZMod 5))) := by
    rw [bipartiteCayleySumGraph_c4Free_iff_energy_eq S']
    have hE : E[S'] = 6 := by decide
    have hcardS' : #S' = 2 := by decide
    rw [hE, hcardS']
    decide
  have hzero : #(bipartiteCayleySumGraphFourCycles S') = 0 := by
    rw [bipartiteCayleySumGraph_fourCycle_card_eq_offDiagEnergy S']
    have hE : E[S'] = 6 := by decide
    have hcardS' : #S' = 2 := by decide
    rw [hE, hcardS']
    decide
  exact ⟨S, S', rfl, rfl, hpos, hzero, hfree⟩

/-- Three-element Sidon witness for `bipartiteCayleySumGraph` over `ZMod 7`:
`T = {0, 1, 3}` has `#(bipartiteCayleySumGraphFourCycles T) = 0`, `E[T] = 15`, and
`(cycleGraph 4).Free (bipartiteCayleySumGraph (T : Set (ZMod 7)))`. -/
theorem exists_bipartiteCayleySumGraph_zmodSeven_witness :
    ∃ T : Finset (ZMod 7),
      T = {0, 1, 3} ∧
        #(bipartiteCayleySumGraphFourCycles T) = 0 ∧
        E[T] = 15 ∧
        (SimpleGraph.cycleGraph 4).Free (bipartiteCayleySumGraph (T : Set (ZMod 7))) := by
  let T : Finset (ZMod 7) := {0, 1, 3}
  have hE : E[T] = 15 := by decide
  have hcardT : #T = 3 := by decide
  have hzero : #(bipartiteCayleySumGraphFourCycles T) = 0 := by
    rw [bipartiteCayleySumGraph_fourCycle_card_eq_offDiagEnergy T, hE, hcardT]
    decide
  have hfree : (SimpleGraph.cycleGraph 4).Free (bipartiteCayleySumGraph (T : Set (ZMod 7))) := by
    rw [bipartiteCayleySumGraph_c4Free_iff_energy_eq T, hE, hcardT]
    decide
  exact ⟨T, rfl, hzero, hE, hfree⟩

end Witnesses

end Combinatorics.AdditiveExpansionInterop
