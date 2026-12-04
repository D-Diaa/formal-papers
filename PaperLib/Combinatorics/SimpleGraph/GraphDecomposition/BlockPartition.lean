module

public import PaperLib.Combinatorics.SimpleGraph.GraphDecomposition.FullPQ8

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete, Bipartite, and Product Graph Block-Partition Identities

This module provides structural edge-partition identities on `PaperLib.SimpleGraph.MultiGraph` for
complete graphs `K_n` (disjoint vertex-set partitions and hub-plus-block partitions), complete
bipartite graphs `K_{a, b}` (splitting left or right parts), wreath-edgeless products distributing
over multigraph addition on the left and splitting sums on the right
(`G ∘ K̄_{a + b} ≅ (G ∘ K̄_a) ⊕ (G ∘ K̄_b) ⊕ (G × K_{a, b})`), and `1`-factor-deleted complete
graphs `K_{2m} - F_1 ≅ K_m ∘ K̄_2`.

## Main definitions

* `PaperLib.SimpleGraph.oneFactorRemovedGraph`: the canonical `1`-factor-removed complete graph
  `K_{2m} - F_1` realized as `wreathProd (⊤ : SimpleGraph (Fin m)) (⊥ : SimpleGraph (Fin 2))`.
* `PaperLib.SimpleGraph.MultiGraph.completeBipartiteCommIso`: part-swapping isomorphism
  `completeBipartiteGraph U V ≃g completeBipartiteGraph V U`.

## Main results

* `PaperLib.SimpleGraph.MultiGraph.fold_top_sum_split`,
  `PaperLib.SimpleGraph.MultiGraph.fold_top_hub_split`: complete-graph block partitions.
* `PaperLib.SimpleGraph.MultiGraph.fold_completeBipartite_split_left`: complete-bipartite left
  block split.
* `PaperLib.SimpleGraph.MultiGraph.wreathBot_add_left`,
  `PaperLib.SimpleGraph.MultiGraph.wreathBot_zero_left`,
  `PaperLib.SimpleGraph.MultiGraph.wreathBot_sum_left`,
  `PaperLib.SimpleGraph.MultiGraph.wreathBot_scale_left`,
  `PaperLib.SimpleGraph.MultiGraph.wreathBot_mapEmb`,
  `PaperLib.SimpleGraph.MultiGraph.wreathBot_add_right`: distributivity and splitting identities
  for wreath-edgeless multigraph lifts.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer
  (2008), DOI `10.1007/978-1-84628-970-5`.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press (2011),
  DOI `10.1201/b10959`.
* G. Sabidussi, *The composition of graphs*, Duke Math. J. **26** (1959), 693–696,
  DOI `10.1215/s0012-7094-59-02667-5`.
* M. Tarsi, *Decomposition of a complete multigraph into simple paths: Nonbalanced handcuffed
  designs*, J. Combin. Theory Ser. A **34** (1983), 60–70, DOI `10.1016/0097-3165(83)90040-7`.
* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory Ser. B
  **81** (2001), 77–99, DOI `10.1006/jctb.2000.1996`.
* D. Bryant, D. Horsley, and W. Pettersson, *Cycle decompositions V: Complete graphs into cycles of
  arbitrary lengths*, Proc. Lond. Math. Soc. **108** (2014), 1153–1192,
  DOI `10.1112/plms/pdt051`.
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Complete Graph with a `1`-Factor Removed (`K_{2m} - F₁`) -/

section OneFactorRemoved

/-- The canonical `1`-factor-removed complete graph `K_{2m} - F_1` on `Fin m × Fin 2`, where
`(i, a)` and `(j, b)` are adjacent iff `i ≠ j` (i.e., the `m` parallel rungs `(i, 0) -- (i, 1)`
forming a `1`-factor `F_1` are removed from `K_{2m}`). -/
@[expose]
def oneFactorRemovedGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) :=
  wreathProd (⊤ : SimpleGraph (Fin m)) (⊥ : SimpleGraph (Fin 2))

theorem oneFactorRemovedGraph_def (m : ℕ) :
    oneFactorRemovedGraph m =
      wreathProd (⊤ : SimpleGraph (Fin m)) (⊥ : SimpleGraph (Fin 2)) := rfl

@[simp, grind =]
theorem oneFactorRemovedGraph_adj {m : ℕ} {x y : Fin m × Fin 2} :
    (oneFactorRemovedGraph m).Adj x y ↔ x.1 ≠ y.1 := by
  simp [oneFactorRemovedGraph]

instance instDecidableRelOneFactorRemovedGraphAdj (m : ℕ) :
    DecidableRel (oneFactorRemovedGraph m).Adj :=
  fun x y ↦ decidable_of_iff (x.1 ≠ y.1) oneFactorRemovedGraph_adj.symm

end OneFactorRemoved

namespace MultiGraph

/-! ### 2. Complete and Complete-Bipartite Block Splits -/

section BlockSplits

variable {U V W : Type*}

/-- Canonical symmetry isomorphism `completeBipartiteGraph U V ≃g completeBipartiteGraph V U`. -/
def completeBipartiteCommIso (U V : Type*) :
    completeBipartiteGraph U V ≃g completeBipartiteGraph V U where
  toEquiv := Equiv.sumComm U V
  map_rel_iff' := by
    rintro (u₁ | v₁) (u₂ | v₂) <;> simp [completeBipartiteGraph]

/-- Splitting `K_{U ⊕ V}(λ)` into `K_U(λ) ⊕ K_V(λ) ⊕ K_{U, V}(λ)`. -/
theorem fold_top_sum_split (U V : Type*) (k : ℕ) :
    fold (⊤ : SimpleGraph (U ⊕ V)) k =
      (fold (⊤ : SimpleGraph U) k).mapEmb Function.Embedding.inl +
      (fold (⊤ : SimpleGraph V) k).mapEmb Function.Embedding.inr +
      fold (completeBipartiteGraph U V) k := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    have hinl : ∀ a b : U ⊕ V,
        ((fold (⊤ : SimpleGraph U) k).mapEmb Function.Embedding.inl).mult s(a, b) =
          match a, b with
          | Sum.inl u₁, Sum.inl u₂ => (fold (⊤ : SimpleGraph U) k).mult s(u₁, u₂)
          | _, _ => 0 := by
      intro a b
      cases a with
      | inl u₁ =>
        cases b with
        | inl u₂ => exact mapEmb_mult_pair_apply Function.Embedding.inl _ u₁ u₂
        | inr v₂ =>
          apply mapEmb_mult_of_not_mem
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ r s =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with
            | inl h => exact Sum.inl_ne_inr (Prod.mk.inj h).2
            | inr h => exact Sum.inl_ne_inr (Prod.mk.inj h).1
      | inr v₁ =>
        cases b with
        | inl u₂ =>
          apply mapEmb_mult_of_not_mem
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ r s =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with
            | inl h => exact Sum.inl_ne_inr (Prod.mk.inj h).1
            | inr h => exact Sum.inl_ne_inr (Prod.mk.inj h).2
        | inr v₂ =>
          apply mapEmb_mult_of_not_mem
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ r s =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with
            | inl h => exact Sum.inl_ne_inr (Prod.mk.inj h).1
            | inr h => exact Sum.inl_ne_inr (Prod.mk.inj h).1
    have hinr : ∀ a b : U ⊕ V,
        ((fold (⊤ : SimpleGraph V) k).mapEmb Function.Embedding.inr).mult s(a, b) =
          match a, b with
          | Sum.inr v₁, Sum.inr v₂ => (fold (⊤ : SimpleGraph V) k).mult s(v₁, v₂)
          | _, _ => 0 := by
      intro a b
      cases a with
      | inl u₁ =>
        cases b <;> {
          apply mapEmb_mult_of_not_mem
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ r s =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with
            | inl h => exact Sum.inr_ne_inl (Prod.mk.inj h).1
            | inr h => exact Sum.inr_ne_inl (Prod.mk.inj h).2 }
      | inr v₁ =>
        cases b with
        | inl u₂ =>
          apply mapEmb_mult_of_not_mem
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ r s =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with
            | inl h => exact Sum.inr_ne_inl (Prod.mk.inj h).2
            | inr h => exact Sum.inr_ne_inl (Prod.mk.inj h).1
        | inr v₂ => exact mapEmb_mult_pair_apply Function.Embedding.inr _ v₁ v₂
    rw [add_mult, add_mult, hinl, hinr]
    cases x <;> cases y <;> simp [fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph]

/-- Splitting `K_{Option (U ⊕ V)}(λ)` around a shared hub vertex `none` into
`K_{Option U}(λ) ⊕ K_{Option V}(λ) ⊕ K_{U, V}(λ)`. -/
theorem fold_top_hub_split (U V : Type*) (k : ℕ) :
    fold (⊤ : SimpleGraph (Option (U ⊕ V))) k =
      (fold (⊤ : SimpleGraph (Option U)) k).mapEmb
        ⟨Option.map Sum.inl, Option.map_injective Sum.inl_injective⟩ +
      (fold (⊤ : SimpleGraph (Option V)) k).mapEmb
        ⟨Option.map Sum.inr, Option.map_injective Sum.inr_injective⟩ +
      (fold (completeBipartiteGraph U V) k).mapEmb ⟨ some, Option.some_injective _ ⟩ := by
  classical
  let eL : Option U ↪ Option (U ⊕ V) := ⟨Option.map Sum.inl, Option.map_injective Sum.inl_injective⟩
  let eR : Option V ↪ Option (U ⊕ V) := ⟨Option.map Sum.inr, Option.map_injective Sum.inr_injective⟩
  let eS : (U ⊕ V) ↪ Option (U ⊕ V) := ⟨some, Option.some_injective _⟩
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    have hL : ∀ a b : Option (U ⊕ V),
        ((fold (⊤ : SimpleGraph (Option U)) k).mapEmb eL).mult s(a, b) =
          match a, b with
          | none, some (Sum.inl _) => k
          | some (Sum.inl _), none => k
          | some (Sum.inl u₁), some (Sum.inl u₂) => if u₁ ≠ u₂ then k else 0
          | _, _ => 0 := by
      intro a b
      rcases a with _ | (u₁ | v₁) <;> rcases b with _ | (u₂ | v₂)
      · exact (fold _ k).mapEmb eL |>.loopless none
      · have h := mapEmb_mult_pair_apply eL (fold (⊤ : SimpleGraph (Option U)) k) none (some u₂)
        simpa [eL, fold_mult, ofSimpleGraph_mult_pair] using h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eL] at h
          | inr h => simp [eL] at h
      · have h := mapEmb_mult_pair_apply eL (fold (⊤ : SimpleGraph (Option U)) k) (some u₁) none
        simpa [eL, fold_mult, ofSimpleGraph_mult_pair] using h
      · have h := mapEmb_mult_pair_apply eL
          (fold (⊤ : SimpleGraph (Option U)) k) (some u₁) (some u₂)
        simpa [eL, fold_mult, ofSimpleGraph_mult_pair] using h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eL] at h
          | inr h => simp [eL] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eL] at h
          | inr h => simp [eL] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eL] at h
          | inr h => simp [eL] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eL] at h
          | inr h => simp [eL] at h
    have hR : ∀ a b : Option (U ⊕ V),
        ((fold (⊤ : SimpleGraph (Option V)) k).mapEmb eR).mult s(a, b) =
          match a, b with
          | none, some (Sum.inr _) => k
          | some (Sum.inr _), none => k
          | some (Sum.inr v₁), some (Sum.inr v₂) => if v₁ ≠ v₂ then k else 0
          | _, _ => 0 := by
      intro a b
      rcases a with _ | (u₁ | v₁) <;> rcases b with _ | (u₂ | v₂)
      · exact (fold _ k).mapEmb eR |>.loopless none
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eR] at h
          | inr h => simp [eR] at h
      · have h := mapEmb_mult_pair_apply eR (fold (⊤ : SimpleGraph (Option V)) k) none (some v₂)
        simpa [eR, fold_mult, ofSimpleGraph_mult_pair] using h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eR] at h
          | inr h => simp [eR] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eR] at h
          | inr h => simp [eR] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eR] at h
          | inr h => simp [eR] at h
      · have h := mapEmb_mult_pair_apply eR (fold (⊤ : SimpleGraph (Option V)) k) (some v₁) none
        simpa [eR, fold_mult, ofSimpleGraph_mult_pair] using h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with _ | r <;> rcases s with _ | s <;> cases hp with
          | inl h => simp [eR] at h
          | inr h => simp [eR] at h
      · have h := mapEmb_mult_pair_apply eR
          (fold (⊤ : SimpleGraph (Option V)) k) (some v₁) (some v₂)
        simpa [eR, fold_mult, ofSimpleGraph_mult_pair] using h
    have hS : ∀ a b : Option (U ⊕ V),
        ((fold (completeBipartiteGraph U V) k).mapEmb eS).mult s(a, b) =
          match a, b with
          | some (Sum.inl _), some (Sum.inr _) => k
          | some (Sum.inr _), some (Sum.inl _) => k
          | _, _ => 0 := by
      intro a b
      rcases a with _ | s₁ <;> rcases b with _ | s₂
      · exact (fold _ k).mapEmb eS |>.loopless none
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          cases hp with | inl h => simp [eS] at h | inr h => simp [eS] at h
      · rcases s₁ with u₁ | v₁ <;> {
          apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
          induction p using Sym2.ind with | _ r s =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with | inl h => simp [eS] at h | inr h => simp [eS] at h }
      · have h := mapEmb_mult_pair_apply eS (fold (completeBipartiteGraph U V) k) s₁ s₂
        rcases s₁ with u₁ | v₁ <;> rcases s₂ with u₂ | v₂ <;>
          simpa [eS, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
    rw [add_mult, add_mult, hL, hR, hS]
    rcases x with _ | (u₁ | v₁) <;> rcases y with _ | (u₂ | v₂) <;>
      simp [fold_mult, ofSimpleGraph_mult_pair]

/-- Splitting `K_{U₁ ⊕ U₂, V}(λ)` along the left part into `K_{U₁, V}(λ) ⊕ K_{U₂, V}(λ)`. -/
theorem fold_completeBipartite_split_left (U₁ U₂ V : Type*) (k : ℕ) :
    fold (completeBipartiteGraph (U₁ ⊕ U₂) V) k =
      (fold (completeBipartiteGraph U₁ V) k).mapEmb
        (Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl V)) +
      (fold (completeBipartiteGraph U₂ V) k).mapEmb
        (Function.Embedding.sumMap Function.Embedding.inr (Function.Embedding.refl V)) := by
  classical
  let e₁ : U₁ ⊕ V ↪ (U₁ ⊕ U₂) ⊕ V :=
    Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl V)
  let e₂ : U₂ ⊕ V ↪ (U₁ ⊕ U₂) ⊕ V :=
    Function.Embedding.sumMap Function.Embedding.inr (Function.Embedding.refl V)
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    have h1 : ∀ a b : (U₁ ⊕ U₂) ⊕ V,
        ((fold (completeBipartiteGraph U₁ V) k).mapEmb e₁).mult s(a, b) =
          match a, b with
          | Sum.inl (Sum.inl _), Sum.inr _ => k
          | Sum.inr _, Sum.inl (Sum.inl _) => k
          | _, _ => 0 := by
      intro a b
      rcases a with (u₁ | u₂) | v₁ <;> rcases b with (w₁ | w₂) | v₂
      · exact by
          have h := mapEmb_mult_pair_apply e₁ (fold (completeBipartiteGraph U₁ V) k)
            (Sum.inl u₁) (Sum.inl w₁)
          simpa [e₁, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₁] at h
          | inr h => simp [e₁] at h
      · have h := mapEmb_mult_pair_apply e₁ (fold (completeBipartiteGraph U₁ V) k)
          (Sum.inl u₁) (Sum.inr v₂)
        simpa [e₁, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₁] at h
          | inr h => simp [e₁] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₁] at h
          | inr h => simp [e₁] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₁] at h
          | inr h => simp [e₁] at h
      · have h := mapEmb_mult_pair_apply e₁ (fold (completeBipartiteGraph U₁ V) k)
          (Sum.inr v₁) (Sum.inl w₁)
        simpa [e₁, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₁] at h
          | inr h => simp [e₁] at h
      · have h := mapEmb_mult_pair_apply e₁ (fold (completeBipartiteGraph U₁ V) k)
          (Sum.inr v₁) (Sum.inr v₂)
        simpa [e₁, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
    have h2 : ∀ a b : (U₁ ⊕ U₂) ⊕ V,
        ((fold (completeBipartiteGraph U₂ V) k).mapEmb e₂).mult s(a, b) =
          match a, b with
          | Sum.inl (Sum.inr _), Sum.inr _ => k
          | Sum.inr _, Sum.inl (Sum.inr _) => k
          | _, _ => 0 := by
      intro a b
      rcases a with (u₁ | u₂) | v₁ <;> rcases b with (w₁ | w₂) | v₂
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₂] at h
          | inr h => simp [e₂] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₂] at h
          | inr h => simp [e₂] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₂] at h
          | inr h => simp [e₂] at h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₂] at h
          | inr h => simp [e₂] at h
      · have h := mapEmb_mult_pair_apply e₂ (fold (completeBipartiteGraph U₂ V) k)
          (Sum.inl u₂) (Sum.inl w₂)
        simpa [e₂, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
      · have h := mapEmb_mult_pair_apply e₂ (fold (completeBipartiteGraph U₂ V) k)
          (Sum.inl u₂) (Sum.inr v₂)
        simpa [e₂, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
      · apply mapEmb_mult_of_not_mem; rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          rcases r with r | r <;> rcases s with s | s <;> cases hp with
          | inl h => simp [e₂] at h
          | inr h => simp [e₂] at h
      · have h := mapEmb_mult_pair_apply e₂ (fold (completeBipartiteGraph U₂ V) k)
          (Sum.inr v₁) (Sum.inl w₂)
        simpa [e₂, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
      · have h := mapEmb_mult_pair_apply e₂ (fold (completeBipartiteGraph U₂ V) k)
          (Sum.inr v₁) (Sum.inr v₂)
        simpa [e₂, fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph] using h
    rw [add_mult, h1, h2]
    rcases x with (u₁ | u₂) | v₁ <;> rcases y with (w₁ | w₂) | v₂ <;>
      simp [fold_mult, ofSimpleGraph_mult_pair, completeBipartiteGraph]

/-- Wreath-edgeless product distributes over multigraph addition in the first argument. -/
@[simp]
theorem wreathBot_add_left (M₁ M₂ : MultiGraph V) (t : ℕ) :
    (M₁ + M₂).wreathBot t = M₁.wreathBot t + M₂.wreathBot t := by
  ext e
  induction e using Sym2.ind with
  | _ x y => simp

@[simp]
theorem wreathBot_zero_left (t : ℕ) :
    (0 : MultiGraph V).wreathBot t = 0 := by
  ext e
  induction e using Sym2.ind with
  | _ x y => simp

@[simp]
theorem wreathBot_sum_left {ι : Type*} (s : Finset ι) (f : ι → MultiGraph V) (t : ℕ) :
    (∑ i ∈ s, f i).wreathBot t = ∑ i ∈ s, (f i).wreathBot t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem wreathBot_scale_left (k : ℕ) (M : MultiGraph V) (t : ℕ) :
    (M.scale k).wreathBot t = (M.wreathBot t).scale k := by
  ext e
  induction e using Sym2.ind with
  | _ x y => simp

theorem wreathBot_mapEmb {U : Type*} (f : V ↪ U) (M : MultiGraph V) (t : ℕ) :
    (M.mapEmb f).wreathBot t =
      (M.wreathBot t).mapEmb (f.prodMap (Function.Embedding.refl (Fin t))) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨u₁, i⟩
    rcases y with ⟨u₂, j⟩
    rw [wreathBot_mult_pair]
    by_cases h1 : ∃ v₁, f v₁ = u₁
    · by_cases h2 : ∃ v₂, f v₂ = u₂
      · obtain ⟨v₁, rfl⟩ := h1
        obtain ⟨v₂, rfl⟩ := h2
        rw [mapEmb_mult_pair_apply]
        have hp : s((f v₁, i), (f v₂, j)) =
            s((v₁, i), (v₂, j)).map (f.prodMap (Function.Embedding.refl (Fin t))) := rfl
        rw [hp, mapEmb_mult_map, wreathBot_mult_pair]
      · have hne1 : ¬ ∃ p : Sym2 V, p.map f = s(u₁, u₂) := by
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with | _ a b =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with
            | inl h => exact h2 ⟨b, (Prod.mk.inj h).2⟩
            | inr h => exact h2 ⟨a, (Prod.mk.inj h).1⟩
        have hne2 : ¬ ∃ p : Sym2 (V × Fin t),
            p.map (f.prodMap (Function.Embedding.refl (Fin t))) = s((u₁, i), (u₂, j)) := by
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with | _ a b =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with
            | inl h => exact h2 ⟨b.1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
            | inr h => exact h2 ⟨a.1, (Prod.mk.inj (Prod.mk.inj h).1).1⟩
        rw [mapEmb_mult_of_not_mem _ _ hne1, mapEmb_mult_of_not_mem _ _ hne2]
    · have hne1 : ¬ ∃ p : Sym2 V, p.map f = s(u₁, u₂) := by
        rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ a b =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          cases hp with
          | inl h => exact h1 ⟨a, (Prod.mk.inj h).1⟩
          | inr h => exact h1 ⟨b, (Prod.mk.inj h).2⟩
      have hne2 : ¬ ∃ p : Sym2 (V × Fin t),
          p.map (f.prodMap (Function.Embedding.refl (Fin t))) = s((u₁, i), (u₂, j)) := by
        rintro ⟨p, hp⟩
        induction p using Sym2.ind with | _ a b =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          cases hp with
          | inl h => exact h1 ⟨a.1, (Prod.mk.inj (Prod.mk.inj h).1).1⟩
          | inr h => exact h1 ⟨b.1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
      rw [mapEmb_mult_of_not_mem _ _ hne1, mapEmb_mult_of_not_mem _ _ hne2]

/-- **Right-addition formula for `wreathBot`**:
`M.wreathBot (a + b)` decomposes on `V × Fin (a + b)` into `(M.wreathBot a)`, `(M.wreathBot b)`,
and `M.tensorSimple (completeBipartiteGraph (Fin a) (Fin b))`. -/
theorem wreathBot_add_right (M : MultiGraph V) (a b : ℕ) :
    M.wreathBot (a + b) =
      (M.wreathBot a).mapEmb
        ((Function.Embedding.refl V).prodMap ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩) +
      (M.wreathBot b).mapEmb
        ((Function.Embedding.refl V).prodMap ⟨Fin.natAdd a, Fin.natAdd_injective b a⟩) +
      (M.tensorSimple (completeBipartiteGraph (Fin a) (Fin b))).mapEquiv
        (Equiv.prodCongr (Equiv.refl V) finSumFinEquiv) := by
  classical
  let eA : V × Fin a ↪ V × Fin (a + b) :=
    (Function.Embedding.refl V).prodMap ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩
  let eB : V × Fin b ↪ V × Fin (a + b) :=
    (Function.Embedding.refl V).prodMap ⟨Fin.natAdd a, Fin.natAdd_injective b a⟩
  ext p
  induction p using Sym2.ind with
  | _ x y =>
    rcases x with ⟨u, i⟩
    rcases y with ⟨v, j⟩
    rw [add_mult, add_mult, wreathBot_mult_pair, mapEquiv_mult_pair, tensorSimple_mult_pair]
    have hA : ((M.wreathBot a).mapEmb eA).mult s((u, i), (v, j)) =
        if i.val < a ∧ j.val < a then M.mult s(u, v) else 0 := by
      by_cases hij : i.val < a ∧ j.val < a
      · simp only [hij, and_self, ↓reduceIte]
        have hi : Fin.castAdd b (⟨i.val, hij.1⟩ : Fin a) = i := Fin.ext rfl
        have hj : Fin.castAdd b (⟨j.val, hij.2⟩ : Fin a) = j := Fin.ext rfl
        have hp : s((u, i), (v, j)) = s((u, ⟨i.val, hij.1⟩), (v, ⟨j.val, hij.2⟩)).map eA := by
          simp [Sym2.map_mk, eA, hi, hj]
        rw [hp, mapEmb_mult_map, wreathBot_mult_pair]
      · simp only [hij, ↓reduceIte]
        apply mapEmb_mult_of_not_mem; rintro ⟨q, hq⟩
        induction q using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hq
          apply hij
          cases hq with
          | inl h =>
            have h1 : (r.2 : ℕ) = i.val := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).1).2
            have h2 : (s.2 : ℕ) = j.val := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).2).2
            exact ⟨h1 ▸ r.2.isLt, h2 ▸ s.2.isLt⟩
          | inr h =>
            have h1 : (r.2 : ℕ) = j.val := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).1).2
            have h2 : (s.2 : ℕ) = i.val := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).2).2
            exact ⟨h2 ▸ s.2.isLt, h1 ▸ r.2.isLt⟩
    have hB : ((M.wreathBot b).mapEmb eB).mult s((u, i), (v, j)) =
        if a ≤ i.val ∧ a ≤ j.val then M.mult s(u, v) else 0 := by
      by_cases hij : a ≤ i.val ∧ a ≤ j.val
      · simp only [hij, and_self, ↓reduceIte]
        have := i.isLt; have := j.isLt
        have hi : Fin.natAdd a (⟨i.val - a, by omega⟩ : Fin b) = i := Fin.ext (by simp; omega)
        have hj : Fin.natAdd a (⟨j.val - a, by omega⟩ : Fin b) = j := Fin.ext (by simp; omega)
        have hp : s((u, i), (v, j)) =
            s((u, ⟨i.val - a, by omega⟩), (v, ⟨j.val - a, by omega⟩)).map eB := by
          simp [Sym2.map_mk, eB, hi, hj]
        rw [hp, mapEmb_mult_map, wreathBot_mult_pair]
      · simp only [hij, ↓reduceIte]
        apply mapEmb_mult_of_not_mem; rintro ⟨q, hq⟩
        induction q using Sym2.ind with | _ r s =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hq
          apply hij
          cases hq with
          | inl h =>
            have h1 := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).1).2
            have h2 := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).2).2
            simp at h1 h2; omega
          | inr h =>
            have h1 := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).1).2
            have h2 := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).2).2
            simp at h1 h2; omega
    rw [hA, hB]
    obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply]
    rcases si with ia | ib <;> rcases sj with ja | jb
    · have ha1 := ia.isLt; have ha2 := ja.isLt
      simp [completeBipartiteGraph, ha1, ha2, show ¬ a ≤ ia.val by omega]
    · have ha1 := ia.isLt
      simp [completeBipartiteGraph, ha1]
    · have ha2 := ja.isLt
      simp [completeBipartiteGraph, ha2, show ¬ a + ib.val < a by omega]
    · simp [completeBipartiteGraph, show ¬ a + ib.val < a by omega]

end BlockSplits

end MultiGraph

end PaperLib.SimpleGraph
