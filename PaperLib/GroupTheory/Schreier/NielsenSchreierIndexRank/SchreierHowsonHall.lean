/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Geometric.SubgroupSeparability
public import PaperLib.GroupTheory.Pushout.RootSplitting
public import TauCeti.Combinatorics.Graph.Stallings.Intersection
public import TauCeti.GroupTheory.Schreier

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Serre.Basic
import TauCeti.Combinatorics.Graph.Serre.Card
import TauCeti.Combinatorics.Graph.Serre.Degree
import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import TauCeti.Combinatorics.Graph.Stallings.Basis
import TauCeti.Combinatorics.Graph.Stallings.Construction
import TauCeti.Combinatorics.Graph.Stallings.Coset.Basic
import TauCeti.Combinatorics.Graph.Stallings.Coset.FiniteIndex
import TauCeti.GroupTheory.FreeGroup.Howson
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Schreier Transversals, Nielsen–Schreier Rank, Howson's Property, and Marshall Hall's Theorem

This module develops Stallings folded-graph and Serre-graph methods for subgroups of free groups
under standard Lean axioms: Stallings core classification and Euler characteristic rank formula,
spanning-tree Schreier transversals, predecessor transversals, and the exact Schreier index-rank
formula, finite 2-core leaf-pruning, Howson's property, and Hanna Neumann's inequality, and finite
folded Stallings completion yielding Marshall Hall's virtual free-factor theorem, LERF, and
residual finiteness.

## Main definitions

* `PaperLib.GroupTheory.RAAGSchreierMorse.IsSchreierTransversal`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.IsSchreierLeftTransversal`: prefix-closed right and
  suffix-closed left Schreier transversals in free groups.
* `PaperLib.GroupTheory.RAAGSchreierMorse.twoCoreInducedSubgraph`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.twoCoreVertexDeg`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.twoCore_LeafPruned`: induced subgraphs, vertex degree,
  and inductive leaf-pruning for Serre graphs.
* `PaperLib.GroupTheory.RAAGSchreierMorse.stallingsCompletion`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.stallingsCompletionHom`: finite folded completion of
  Stallings graphs and canonical embedding.

## Main results

* `PaperLib.GroupTheory.RAAGSchreierMorse.stallings_core_classification`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.stallings_core_unique_iso`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.stallings_euler_rank_eq`: Stallings core classification
  and Euler characteristic rank formula.
* `PaperLib.GroupTheory.RAAGSchreierMorse.exists_isSchreierTransversal`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.isSchreierTransversal_isPredecessorTransversal`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.nielsenSchreier_finiteIndexSubgroup_rankEq`: existence
  of Schreier transversals and the exact Schreier index-rank formula.
* `PaperLib.GroupTheory.RAAGSchreierMorse.twoCore_leafPruning_exists`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.howson_fg_inf`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.stallingsCoreGraph_pullback_howsonInterBound`:
  two-core leaf-pruning, Howson's property, and Hanna Neumann's inequality.
* `PaperLib.GroupTheory.RAAGSchreierMorse.marshallHall_fgSubgroup_virtualFreeFactor`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.freeGroup_isLERF`,
  `PaperLib.GroupTheory.RAAGSchreierMorse.freeGroup_residuallyFinite`: Marshall Hall's virtual
  free-factor theorem, subgroup separability (LERF), and residual finiteness of free groups.

## References

* J. R. Stallings, *Topology of finite graphs*, Invent. Math. 71 (1983), 551–565,
  DOI 10.1007/bf02095993.
* I. Kapovich and A. Myasnikov, *Stallings Foldings and Subgroups of Free Groups*, J. Algebra 248
  (2002), 608–668, DOI 10.1006/jabr.2001.9033.
* A. G. Howson, *On the Intersection of Finitely Generated Free Groups*, J. London Math. Soc. 29
  (1954), 428–434, DOI 10.1112/jlms/s1-29.4.428.
* M. Hall Jr., *Coset Representations in Free Groups*, Trans. Amer. Math. Soc. 67 (1949),
  421–432, DOI 10.1090/s0002-9947-1949-0032642-4.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer (1977),
  ISBN 3-540-07642-5.
-/

public section

universe u v w

namespace PaperLib.GroupTheory.RAAGSchreierMorse

open TauCeti

private theorem rank_eq_of_subgroup_eq {G : Type*} [Group G] {H K : Subgroup G} (h : H = K)
    [Group.FG H] [Group.FG K] : Group.rank H = Group.rank K := by subst h; rfl

private theorem rank_eq_zero_of_eq_bot {G : Type*} [Group G] {H : Subgroup G} (h : H = ⊥)
    [Group.FG H] : Group.rank H = 0 := by
  have : Group.FG (⊥ : Subgroup G) := inferInstance
  rw [rank_eq_of_subgroup_eq h]; exact Group.rank_eq_zero_iff.mpr inferInstance

private theorem nontrivial_of_subgroup_ne_bot {G : Type*} [Group G] {H : Subgroup G}
    (h : H ≠ ⊥) : Nontrivial H := by
  by_contra hnot; apply h; rw [eq_bot_iff]; intro x hx
  have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnot
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1)

/-! ### 1. Stallings Folded Core Classification and Euler Characteristic Formula -/

/-- For any finitely generated subgroup `H` of `FreeGroup α`, the canonical Stallings subgroup graph
`H.subgroupGraph` has finitely many vertices and darts (without assuming `[Finite α]`). -/
theorem stallings_subgroupGraph_finite {α : Type u} (H : Subgroup (FreeGroup α)) (hH : H.FG) :
    Finite H.subgroupGraph.graph.V ∧ Finite H.subgroupGraph.graph.E := by
  obtain ⟨ws, hws⟩ := StallingsGraph.exists_subgroup_stallingsGraph_eq hH; subst hws
  have hfold := StallingsGraph.stallingsGraph_isFolded ws
  have hcore := StallingsGraph.stallingsGraph_isCore ws
  obtain ⟨f⟩ := (StallingsGraph.nonempty_hom_cosetGraph_iff
    ((SerreGraph.isCore_iff _ _).mp hcore).1).mpr le_rfl
  have hV := f.range_mapV_cosetGraph_eq_coreVertices hfold hcore
  have hE := f.range_mapE_cosetGraph_eq_coreDarts hfold hcore
  rw [Subgroup.subgroupGraph_def]
  exact ⟨Finite.of_surjective (fun v ↦ ⟨f.graphHom.mapV v, hV ▸ Set.mem_range_self v⟩)
      fun y ↦ let ⟨v, hv⟩ := (Set.ext_iff.mp hV y.1).mpr y.2; ⟨v, Subtype.ext hv⟩,
    Finite.of_surjective (fun e ↦ ⟨f.graphHom.mapE e, hE ▸ Set.mem_range_self e⟩)
      fun d ↦ let ⟨e, he⟩ := (Set.ext_iff.mp hE d.1).mpr d.2; ⟨e, Subtype.ext he⟩⟩

/-- **Stallings Folded Core Classification**: every finitely generated subgroup `H` of
`FreeGroup α` is represented by a finite connected folded core `StallingsGraph α`, unique up to
unique based labelled isomorphism. -/
theorem stallings_core_classification {α : Type u} (H : Subgroup (FreeGroup α)) (hH : H.FG) :
    ∃ S : StallingsGraph.{u, u, u} α,
      Finite S.graph.V ∧ Finite S.graph.E ∧ S.graph.Connected ∧
      S.IsFolded ∧ S.graph.IsCore S.base ∧ S.subgroup S.base = H ∧
      ∀ T : StallingsGraph.{u, u, u} α,
        T.IsFolded → T.graph.IsCore T.base → T.subgroup T.base = H →
        Nonempty (Unique (StallingsGraph.Iso S T)) := by
  obtain ⟨hV, hE⟩ := stallings_subgroupGraph_finite H hH
  exact ⟨H.subgroupGraph, hV, hE, H.subgroupGraph_connected, H.subgroupGraph_isFolded,
    H.subgroupGraph_isCore, H.subgroupGraph_subgroup, fun _ hTf hTc hTsub ↦
    StallingsGraph.nonempty_unique_iso_of_subgroup_eq H.subgroupGraph_isFolded hTf
      H.subgroupGraph_isCore hTc (H.subgroupGraph_subgroup.trans hTsub.symm)⟩

/-- Two folded based core Stallings graphs accepting the same subgroup admit a unique based
labelled isomorphism between them. -/
theorem stallings_core_unique_iso {α : Type u} {S T : StallingsGraph.{u, v, w} α}
    (hS : S.IsFolded) (hT : T.IsFolded) (hSc : S.graph.IsCore S.base)
    (hTc : T.graph.IsCore T.base) (h : S.subgroup S.base = T.subgroup T.base) :
    Nonempty (Unique (StallingsGraph.Iso S T)) :=
  StallingsGraph.nonempty_unique_iso_of_subgroup_eq hS hT hSc hTc h

/-- **Euler Characteristic Rank Formula (Integer Form)**: for any connected folded Stallings graph
`S` with finitely many vertices and finitely generated accepted subgroup, `(Group.rank _ : ℤ) - 1`
equals the number of positive darts minus the number of vertices. -/
theorem stallings_euler_rank_eq {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hS : S.IsFolded) (hc : S.graph.Connected) [Finite S.graph.V]
    [Group.FG (S.subgroup S.base)] :
    (Group.rank (S.subgroup S.base) : ℤ) - 1 =
      Nat.card {e : S.graph.E | (S.label e).2 = true} - Nat.card S.graph.V := by
  have := S.rank_subgroup_eq_card_sub_card_add_one S.base hS S.isOrientation_setOf_label_snd hc
  omega

/-- **Euler Characteristic Rank Formula (Additive Form)** for finite connected folded Stallings
graphs. -/
theorem stallings_euler_rank_add_card_eq {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hS : S.IsFolded) (hc : S.graph.Connected) [Finite S.graph.V]
    [Group.FG (S.subgroup S.base)] :
    Group.rank (S.subgroup S.base) + Nat.card S.graph.V =
      Nat.card {e : S.graph.E | (S.label e).2 = true} + 1 :=
  S.rank_subgroup_add_card S.base hS S.isOrientation_setOf_label_snd hc

/-! ### 2. Schreier Transversals and the Exact Schreier Index-Rank Formula -/

/-- A subset `T` of signed words in `α` is a **Schreier transversal** for `H ≤ FreeGroup α`
(prefix-closed right transversal, matching the coset action in `H.cosetGraph`) if every word in
`T` is freely reduced, `T` is closed under prefixes, and `t ↦ QuotientGroup.mk (FreeGroup.mk t)⁻¹`
induces a bijection `T → FreeGroup α ⧸ H`. -/
def IsSchreierTransversal {α : Type u} (H : Subgroup (FreeGroup α))
    (T : Set (List (α × Bool))) : Prop :=
  (∀ w ∈ T, FreeGroup.IsReduced w) ∧
  (∀ u v : List (α × Bool), u ++ v ∈ T → u ∈ T) ∧
  Function.Bijective (fun t : T ↦ (QuotientGroup.mk (FreeGroup.mk t.1)⁻¹ : FreeGroup α ⧸ H))

/-- Unfolding identity for `IsSchreierTransversal`. -/
theorem isSchreierTransversal_def {α : Type u} (H : Subgroup (FreeGroup α))
    (T : Set (List (α × Bool))) : IsSchreierTransversal H T =
    ((∀ w ∈ T, FreeGroup.IsReduced w) ∧ (∀ u v : List (α × Bool), u ++ v ∈ T → u ∈ T) ∧
      Function.Bijective
        (fun t : T ↦ (QuotientGroup.mk (FreeGroup.mk t.1)⁻¹ : FreeGroup α ⧸ H))) := by rfl

/-- Logical equivalence unfolding `IsSchreierTransversal`. -/
theorem isSchreierTransversal_iff {α : Type u} (H : Subgroup (FreeGroup α))
    (T : Set (List (α × Bool))) : IsSchreierTransversal H T ↔
    (∀ w ∈ T, FreeGroup.IsReduced w) ∧ (∀ u v : List (α × Bool), u ++ v ∈ T → u ∈ T) ∧
    Function.Bijective
      (fun t : T ↦ (QuotientGroup.mk (FreeGroup.mk t.1)⁻¹ : FreeGroup α ⧸ H)) := by rfl

/-- The empty word set cannot be a Schreier transversal for any subgroup. -/
@[simp] theorem not_isSchreierTransversal_empty {α : Type u} (H : Subgroup (FreeGroup α)) :
    ¬ IsSchreierTransversal H ∅ := fun h ↦ by
  obtain ⟨⟨_, ht⟩, _⟩ := h.2.2.2 (QuotientGroup.mk 1 : FreeGroup α ⧸ H); exact ht

/-- The singleton `{[]}` is a Schreier transversal for the full subgroup `⊤`. -/
@[simp] theorem isSchreierTransversal_top_singleton (α : Type u) :
    IsSchreierTransversal (⊤ : Subgroup (FreeGroup α)) {[]} := by
  refine ⟨by rintro w rfl; exact FreeGroup.IsReduced.nil, ?_, ?_⟩
  · rintro u v huv; rw [Set.mem_singleton_iff, List.append_eq_nil_iff] at huv; exact huv.1
  · refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ _ ↦ Subtype.ext (ha.trans hb.symm), fun q ↦ ?_⟩
    induction q using QuotientGroup.induction_on with
    | H _ => exact ⟨⟨[], Set.mem_singleton _⟩, QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩

/-- Every Schreier transversal contains the empty word `[]`. -/
theorem schreierTransversal_nil_mem {α : Type u} {H : Subgroup (FreeGroup α)}
    {T : Set (List (α × Bool))} (hT : IsSchreierTransversal H T) : [] ∈ T :=
  let ⟨t, _⟩ := hT.2.2.2 (QuotientGroup.mk 1 : FreeGroup α ⧸ H); hT.2.1 [] t.1 (by simp [t.2])

/-- A Schreier transversal `T` for `H` maps via `FreeGroup.mk` to a right complement of `H` in
`FreeGroup α`, i.e., multiplication `(h, t) ↦ h * t` is a bijection `H × (FreeGroup.mk '' T) →
FreeGroup α`. -/
theorem schreierTransversal_isComplement {α : Type u} {H : Subgroup (FreeGroup α)}
    {T : Set (List (α × Bool))} (hT : IsSchreierTransversal H T) :
    Function.Bijective (fun x : ↥H × ↥(FreeGroup.mk '' T) ↦ x.1.1 * x.2.1) := by
  classical
  change Subgroup.IsComplement H (FreeGroup.mk '' T)
  rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]; intro g
  obtain ⟨t, ht, huniq⟩ := hT.2.2.existsUnique (QuotientGroup.mk g⁻¹ : FreeGroup α ⧸ H)
  refine ⟨⟨FreeGroup.mk t.1, ⟨t.1, t.2, rfl⟩⟩,
    by simpa [inv_inv, mul_assoc] using H.inv_mem (QuotientGroup.eq.mp ht), fun ⟨_, ⟨w, hw,
      rfl⟩⟩ hgw ↦ Subtype.ext (congrArg (fun z : T ↦ FreeGroup.mk z.1) (huniq ⟨w, hw⟩
        (QuotientGroup.eq.mpr (by simpa [inv_inv] using H.inv_mem hgw))))⟩

/-- Every Schreier transversal `T` for `H ≤ FreeGroup α` projects via `FreeGroup.mk` to a
predecessor transversal (`Subgroup.IsPredecessorTransversal`) with respect to the signed
generators of `FreeGroup α`. -/
theorem isSchreierTransversal_isPredecessorTransversal {α : Type u}
    {H : Subgroup (FreeGroup α)} {T : Set (List (α × Bool))} (hT : IsSchreierTransversal H T) :
    H.IsPredecessorTransversal
      (Set.range FreeGroup.of ∪ Inv.inv '' Set.range FreeGroup.of) (FreeGroup.mk '' T) where
  isComplement := schreierTransversal_isComplement hT
  one_mem := ⟨[], schreierTransversal_nil_mem hT, FreeGroup.one_eq_mk.symm⟩
  exists_mul_eq := by
    intro r hr hr1; obtain ⟨w, hwT, rfl⟩ := hr
    have hw_ne : w ≠ [] := fun h ↦ hr1 (by rw [h, FreeGroup.one_eq_mk])
    obtain ⟨u, p, hwu⟩ := List.eq_nil_or_concat w |>.resolve_left hw_ne
    rw [List.concat_eq_append] at hwu; subst hwu
    refine ⟨FreeGroup.mk u, ⟨u, hT.2.1 u [p] hwT, rfl⟩, FreeGroup.mk [p], ?_, FreeGroup.mul_mk⟩
    rcases p with ⟨a, false | true⟩
    · refine Or.inr ⟨FreeGroup.of a, ⟨a, rfl⟩, ?_⟩
      change (FreeGroup.mk [(a, true)])⁻¹ = FreeGroup.mk [(a, false)]
      rw [FreeGroup.inv_mk]; rfl
    · exact Or.inl ⟨a, rfl⟩

/-- The cardinality of any Schreier transversal for `H` equals `H.index`. -/
theorem schreierTransversal_card_eq_index {α : Type u} {H : Subgroup (FreeGroup α)}
    {T : Set (List (α × Bool))} (hT : IsSchreierTransversal H T) : Nat.card T = H.index := by
  rw [H.index_eq_card]; exact Nat.card_congr (Equiv.ofBijective _ hT.2.2)

private theorem word_spanningTree_prefix_mem {α : Type u} {S : StallingsGraph α}
    (ST : S.graph.SpanningTree) :
    ∀ {v : S.graph.V} (p : S.graph.Path S.base v),
      SerreGraph.Path.IsReduced S.graph p →
      (∀ e ∈ SerreGraph.Path.darts S.graph p, e ∈ ST.darts) →
      ∀ u v' : List (α × Bool), u ++ v' = S.word p →
      ∃ w : S.graph.V, u = S.word (ST.path S.base w) := by
  intro v p hp hpT u v' huv
  induction v' using List.reverseRecOn generalizing v p u with
  | nil => rw [List.append_nil] at huv; exact ⟨v, huv.trans (congrArg S.word (ST.eq_path hp hpT))⟩
  | append_singleton v' x ih =>
    cases p with
    | nil => simp only [S.word_nil] at huv; have := congrArg List.length huv; simp at this
    | @cons b _ q e =>
      simp only [S.word_cons, ← List.append_assoc] at huv
      obtain ⟨hu, _⟩ := List.append_inj' huv (by simp)
      exact ih q hp.of_cons (fun d hd ↦ hpT d (by simp [hd])) u hu

/-- **Existence of Schreier Transversals via Spanning Trees**: every subgroup `H ≤ FreeGroup α`
admits a Schreier transversal constructed from a spanning tree of the coset graph `H.cosetGraph`. -/
theorem exists_isSchreierTransversal {α : Type u} (H : Subgroup (FreeGroup α)) :
    ∃ T : Set (List (α × Bool)), IsSchreierTransversal H T := by
  obtain ⟨ST⟩ := H.cosetGraph.graph.exists_spanningTree H.cosetGraph_connected
  have hmk : ∀ q : FreeGroup α ⧸ H,
      (QuotientGroup.mk (FreeGroup.mk (H.cosetGraph.word (ST.path H.cosetGraph.base q)))⁻¹ :
        FreeGroup α ⧸ H) = q := fun q ↦ by
    rw [← H.cosetGraph.read_eq_mk_word]
    have hq := H.cosetGraph_path_endpoint (ST.path H.cosetGraph.base q)
    rw [H.cosetGraph_base, Subgroup.cosetStep_mk, mul_one] at hq; exact hq.symm
  refine ⟨Set.range (fun q : FreeGroup α ⧸ H ↦ H.cosetGraph.word (ST.path H.cosetGraph.base q)),
    by rintro _ ⟨q, rfl⟩; exact H.cosetGraph_isFolded.isReduced_word _ _ (ST.isReduced_path _ q),
    by rintro u v ⟨q, hq⟩; exact ⟨_, (word_spanningTree_prefix_mem ST
      (ST.path H.cosetGraph.base q) (ST.isReduced_path _ q)
      (fun _ he ↦ ST.mem_of_mem_darts_path he) u v hq.symm).choose_spec.symm⟩,
    ⟨fun ⟨_, q₁, rfl⟩ ⟨_, q₂, rfl⟩ h ↦ by
       have hq : q₁ = q₂ := (hmk q₁).symm.trans (h.trans (hmk q₂)); subst hq; rfl,
     fun q ↦ ⟨⟨_, q, rfl⟩, hmk q⟩⟩⟩

private theorem isReduced_replicate_sign {α : Type u} (a : α) (b : Bool) (n : ℕ) :
    FreeGroup.IsReduced (List.replicate n (a, b)) := by
  induction n with
  | zero => exact FreeGroup.IsReduced.nil
  | succ n ih =>
    cases n <;> [exact FreeGroup.IsReduced.singleton;
      exact List.isChain_cons_cons.mpr ⟨fun _ ↦ rfl, ih⟩]

private theorem mk_replicate_true {α : Type u} (a : α) (n : ℕ) :
    FreeGroup.mk (List.replicate n (a, true)) = FreeGroup.of a ^ n := by
  induction n with
  | zero => simp [FreeGroup.one_eq_mk]
  | succ n ih => rw [List.replicate_succ]; exact (by
      change FreeGroup.mk ([(a, true)] ++ List.replicate n (a, true)) = _
      rw [← FreeGroup.mul_mk, ih, pow_succ']; rfl)

private theorem mk_replicate_false {α : Type u} (a : α) (n : ℕ) :
    FreeGroup.mk (List.replicate n (a, false)) = (FreeGroup.of a ^ n)⁻¹ := by
  induction n with
  | zero => simp [FreeGroup.one_eq_mk]
  | succ n ih => rw [List.replicate_succ]; exact (by
      change FreeGroup.mk ([(a, false)] ++ List.replicate n (a, false)) = _
      rw [← FreeGroup.mul_mk, ih, pow_succ, mul_inv_rev]; rfl)

/-- Why Schreier transversals for left cosets `FreeGroup α ⧸ H` are suffix-closed rather than
prefix-closed: for `H = Subgroup.zpowers (FreeGroup.of 0)` in `FreeGroup (Fin 2)`, no prefix-closed
set of reduced words maps bijectively onto `FreeGroup (Fin 2) ⧸ H` under
`t ↦ QuotientGroup.mk (FreeGroup.mk t)`. -/
theorem schreier_not_exists_prefixClosed_leftTransversal :
    let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.zpowers (FreeGroup.of 0)
    ¬ ∃ T : Set (List (Fin 2 × Bool)),
        (∀ w ∈ T, FreeGroup.IsReduced w) ∧
        (∀ u v : List (Fin 2 × Bool), u ++ v ∈ T → u ∈ T) ∧
        Function.Bijective
          (fun t : T ↦ (QuotientGroup.mk (FreeGroup.mk t.1) : FreeGroup (Fin 2) ⧸ H)) := by
  intro H ⟨T, hred, hpref, hbij⟩
  let a : FreeGroup (Fin 2) := FreeGroup.of 0; let b : FreeGroup (Fin 2) := FreeGroup.of 1
  have hnil : [] ∈ T := let ⟨t, _⟩ := hbij.2 (QuotientGroup.mk 1 : FreeGroup (Fin 2) ⧸ H)
    hpref [] t.1 (by simp [t.2])
  obtain ⟨t, ht⟩ := hbij.2 (QuotientGroup.mk (a * b))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp ht.symm)
  have hmk : FreeGroup.mk t.1 = a * b * a ^ k := by
    calc FreeGroup.mk t.1 = (a * b) * ((a * b)⁻¹ * FreeGroup.mk t.1) := by group
      _ = a * b * a ^ k := by rw [hk]
  let w0 : List (Fin 2 × Bool) := match k with
    | Int.ofNat n => [(0, true), (1, true)] ++ List.replicate n (0, true)
    | Int.negSucc n => [(0, true), (1, true)] ++ List.replicate (n + 1) (0, false)
  have hw0_mk : FreeGroup.mk w0 = a * b * a ^ k := by
    have h2 : FreeGroup.mk [(0, true), (1, true)] = a * b := by
      change FreeGroup.mk ([(0, true)] ++ [(1, true)]) = a * b; rw [← FreeGroup.mul_mk]; rfl
    cases k with
    | ofNat n => change FreeGroup.mk ([(0, true), (1, true)] ++ List.replicate n (0, true)) = _
                 rw [← FreeGroup.mul_mk, h2, mk_replicate_true]; rfl
    | negSucc n =>
      change FreeGroup.mk ([(0, true), (1, true)] ++ List.replicate (n + 1) (0, false)) = _
      rw [← FreeGroup.mul_mk, h2, mk_replicate_false, zpow_negSucc]
  have hw0_red : FreeGroup.IsReduced w0 := by
    cases k with
    | ofNat n => cases n with
      | zero => simp [w0, FreeGroup.IsReduced]
      | succ m =>
        change FreeGroup.IsReduced ((0, true) :: (1, true) :: List.replicate (m + 1) (0, true))
        exact List.isChain_cons_cons.mpr ⟨by simp, List.isChain_cons_cons.mpr
          ⟨by simp, isReduced_replicate_sign 0 true (m + 1)⟩⟩
    | negSucc n =>
      change FreeGroup.IsReduced ((0, true) :: (1, true) :: List.replicate (n + 1) (0, false))
      exact List.isChain_cons_cons.mpr ⟨by simp, List.isChain_cons_cons.mpr
        ⟨by simp, isReduced_replicate_sign 0 false (n + 1)⟩⟩
  have hteq : t.1 = w0 := by
    have htw := congrArg FreeGroup.toWord (hmk.trans hw0_mk.symm)
    rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, (hred t.1 t.2).reduce_eq,
      hw0_red.reduce_eq] at htw
  have hhead : [(0, true)] ∈ T := by
    have hsplit : ∃ v, [(0, true)] ++ v = w0 := by
      cases k <;> [exact ⟨(1, true) :: List.replicate _ (0, true), rfl⟩;
        exact ⟨(1, true) :: List.replicate (_ + 1) (0, false), rfl⟩]
    obtain ⟨v, hv⟩ := hsplit; exact hpref [(0, true)] v (hv.symm ▸ hteq ▸ t.2)
  have hsame : (QuotientGroup.mk (FreeGroup.mk [(0, true)]) : FreeGroup (Fin 2) ⧸ H) =
      QuotientGroup.mk (FreeGroup.mk []) := QuotientGroup.eq.mpr <| by
    rw [← FreeGroup.one_eq_mk, mul_one]; exact H.inv_mem (Subgroup.mem_zpowers a)
  exact absurd (congrArg Subtype.val (hbij.1 (a₁ := ⟨[(0, true)], hhead⟩) (a₂ := ⟨[], hnil⟩)
    hsame)) (by simp)

/-- A suffix-closed reduced-word left transversal for `H ≤ FreeGroup α`. -/
def IsSchreierLeftTransversal {α : Type u} (H : Subgroup (FreeGroup α))
    (S : Set (List (α × Bool))) : Prop :=
  (∀ w ∈ S, FreeGroup.IsReduced w) ∧
  (∀ u v : List (α × Bool), u ++ v ∈ S → v ∈ S) ∧
  Function.Bijective (fun s : S ↦ (QuotientGroup.mk (FreeGroup.mk s.1) : FreeGroup α ⧸ H))

/-- Unfolding identity for `IsSchreierLeftTransversal`. -/
theorem isSchreierLeftTransversal_def {α : Type u} (H : Subgroup (FreeGroup α))
    (S : Set (List (α × Bool))) : IsSchreierLeftTransversal H S =
      ((∀ w ∈ S, FreeGroup.IsReduced w) ∧ (∀ u v : List (α × Bool), u ++ v ∈ S → v ∈ S) ∧
        Function.Bijective
          (fun s : S ↦ (QuotientGroup.mk (FreeGroup.mk s.1) : FreeGroup α ⧸ H))) := by rfl

/-- Logical equivalence unfolding `IsSchreierLeftTransversal`. -/
theorem isSchreierLeftTransversal_iff {α : Type u} (H : Subgroup (FreeGroup α))
    (S : Set (List (α × Bool))) : IsSchreierLeftTransversal H S ↔
      (∀ w ∈ S, FreeGroup.IsReduced w) ∧ (∀ u v : List (α × Bool), u ++ v ∈ S → v ∈ S) ∧
      Function.Bijective
        (fun s : S ↦ (QuotientGroup.mk (FreeGroup.mk s.1) : FreeGroup α ⧸ H)) := by rfl

/-- The empty word set cannot be a suffix-closed left transversal for any subgroup. -/
@[simp] theorem not_isSchreierLeftTransversal_empty {α : Type u} (H : Subgroup (FreeGroup α)) :
    ¬ IsSchreierLeftTransversal H ∅ := fun h ↦ by
  obtain ⟨⟨_, hs⟩, _⟩ := h.2.2.2 (QuotientGroup.mk 1 : FreeGroup α ⧸ H); exact hs

/-- The singleton `{[]}` is a suffix-closed left transversal for the full subgroup `⊤`. -/
@[simp] theorem isSchreierLeftTransversal_top_singleton (α : Type u) :
    IsSchreierLeftTransversal (⊤ : Subgroup (FreeGroup α)) {[]} := by
  refine ⟨by rintro w rfl; exact FreeGroup.IsReduced.nil, ?_, ?_⟩
  · rintro u v huv; rw [Set.mem_singleton_iff, List.append_eq_nil_iff] at huv; exact huv.2
  · refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ _ ↦ Subtype.ext (ha.trans hb.symm), fun q ↦ ?_⟩
    induction q using QuotientGroup.induction_on with
    | H _ => exact ⟨⟨[], Set.mem_singleton _⟩, QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩

/-- Every suffix-closed left transversal contains the empty word `[]`. -/
theorem schreierLeftTransversal_nil_mem {α : Type u} {H : Subgroup (FreeGroup α)}
    {S : Set (List (α × Bool))} (hS : IsSchreierLeftTransversal H S) : [] ∈ S :=
  let ⟨s, _⟩ := hS.2.2.2 (QuotientGroup.mk 1 : FreeGroup α ⧸ H); hS.2.1 s.1 [] (by simp [s.2])

/-- Every subgroup `H ≤ FreeGroup α` admits a suffix-closed reduced-word left transversal
obtained by inverting a Schreier right transversal (`FreeGroup.invRev '' T`). -/
theorem schreier_exists_isLeftTransversal {α : Type u} (H : Subgroup (FreeGroup α)) :
    ∃ S : Set (List (α × Bool)), IsSchreierLeftTransversal H S := by
  obtain ⟨T, hred, hpref, hbij⟩ := exists_isSchreierTransversal H
  refine ⟨FreeGroup.invRev '' T,
    by rintro _ ⟨w, hw, rfl⟩; exact FreeGroup.isReduced_invRev.mpr (hred w hw),
    fun u v ⟨w, hw, hwuv⟩ ↦ by
      have hinv : FreeGroup.invRev (u ++ v) = w := by
        simpa [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hwuv.symm
      rw [FreeGroup.invRev_append] at hinv
      exact ⟨FreeGroup.invRev v, hpref _ _ (hinv ▸ hw), by simp⟩,
    ⟨fun ⟨_, w₁, hw₁, rfl⟩ ⟨_, w₂, hw₂, rfl⟩ heq ↦ by
       simp only [FreeGroup.inv_mk.symm] at heq
       have hq : w₁ = w₂ := congrArg Subtype.val (hbij.1 (a₁ := ⟨w₁, hw₁⟩) (a₂ := ⟨w₂, hw₂⟩) heq)
       subst hq; rfl,
     fun q ↦ let ⟨⟨w, hw⟩, hq⟩ := hbij.2 q
       ⟨⟨FreeGroup.invRev w, w, hw, rfl⟩, by simpa [← FreeGroup.inv_mk] using hq⟩⟩⟩

/-- **Exact Schreier Index-Rank Formula**: for a finite alphabet `α` and a finite-index subgroup
`H ≤ FreeGroup α`, `H` is finitely generated and `(Group.rank H : ℤ) - 1 = H.index * (|α| - 1)`. -/
theorem nielsenSchreier_finiteIndexSubgroup_rankEq {α : Type u} [Finite α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    H.FG ∧ ((Group.rank H : ℤ) - 1 = (H.index : ℤ) * ((Nat.card α : ℤ) - 1)) := by
  have hfg : H.FG := Subgroup.fg_of_index_ne_zero H; refine ⟨hfg, ?_⟩
  have hsub : H.cosetGraph.subgroup H.cosetGraph.base = H := H.cosetGraph_subgroup
  have hfg' : Group.FG (H.cosetGraph.subgroup H.cosetGraph.base) :=
    Eq.mp (congrArg (fun K : Subgroup (FreeGroup α) ↦ Group.FG K) hsub.symm) hfg
  have heuler := @stallings_euler_rank_eq _ H.cosetGraph H.cosetGraph_isFolded
    H.cosetGraph_connected Subgroup.finite_quotient_of_finiteIndex hfg'
  have hedge := H.cosetGraph_isComplete.natCard_setOf_label_snd H.cosetGraph_isFolded
  have hrk := @rank_eq_of_subgroup_eq _ _ (H.cosetGraph.subgroup H.cosetGraph.base) H hsub hfg' hfg
  rw [hrk, hedge, H.index_eq_card.symm] at heuler; push_cast at heuler; linarith

/-- Additive form of the Schreier index-rank formula:
`Group.rank H + H.index = 1 + H.index * Nat.card α` (valid even when `α` is empty). -/
theorem nielsenSchreier_rank_add_index_eq {α : Type u} [Finite α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Group.rank H + H.index = 1 + H.index * Nat.card α := by
  have := (nielsenSchreier_finiteIndexSubgroup_rankEq H).2
  exact_mod_cast (by linarith : (Group.rank H : ℤ) + H.index = 1 + H.index * Nat.card α)

/-- Natural-number form of the Schreier index-rank formula when `[Nonempty α]`:
`Group.rank H - 1 = H.index * (Nat.card α - 1)`. -/
theorem nielsenSchreier_rank_sub_one_eq {α : Type u} [Finite α] [Nonempty α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Group.rank H - 1 = H.index * (Nat.card α - 1) := by
  have hadd := nielsenSchreier_rank_add_index_eq H
  have hmul : H.index * Nat.card α = H.index * (Nat.card α - 1) + H.index := by
    rw [Nat.mul_sub_one]; have : H.index ≤ H.index * Nat.card α :=
      Nat.le_mul_of_pos_right _ Nat.card_pos; omega
  omega

/-! ### 3. 2-Core Leaf-Pruning, Fiber-Product Pullback, Howson's Property & Hanna Neumann's Bound -/

/-- Induced subgraph of `G` on a vertex subset `A : Set G.V`. -/
abbrev twoCoreInducedSubgraph (G : SerreGraph.{v, w}) (A : Set G.V) : SerreGraph.{v, w} :=
  G.subgraph A (G.inducedDarts A) (fun _ h ↦ (G.mem_inducedDarts_iff.mp h).1)
    (fun _ ↦ G.rev_mem_inducedDarts_iff.mpr)

/-- The vertex type of `twoCoreInducedSubgraph G A` is `↥A`. -/
@[simp] theorem twoCoreInducedSubgraph_V (G : SerreGraph.{v, w}) (A : Set G.V) :
    (twoCoreInducedSubgraph G A).V = ↥A := rfl

/-- The dart type of `twoCoreInducedSubgraph G A` is `↥(G.inducedDarts A)`. -/
@[simp] theorem twoCoreInducedSubgraph_E (G : SerreGraph.{v, w}) (A : Set G.V) :
    (twoCoreInducedSubgraph G A).E = ↥(G.inducedDarts A) := rfl

/-- Outgoing dart count (degree) of a vertex `a` in a `SerreGraph`. -/
noncomputable def twoCoreVertexDeg (G : SerreGraph.{v, w}) (a : G.V) : ℕ :=
  Nat.card {e : G.E | G.src e = a}

/-- Unfolding identity for `twoCoreVertexDeg`. -/
theorem twoCoreVertexDeg_def (G : SerreGraph.{v, w}) (a : G.V) :
    twoCoreVertexDeg G a = Nat.card {e : G.E | G.src e = a} := by rfl

/-- In a `SerreGraph` with no darts, every vertex has `twoCoreVertexDeg` equal to `0`. -/
@[simp] theorem twoCoreVertexDeg_eq_zero_of_isEmpty (G : SerreGraph.{v, w}) [IsEmpty G.E]
    (a : G.V) : twoCoreVertexDeg G a = 0 := by
  rw [twoCoreVertexDeg_def]
  have : IsEmpty {e : G.E | G.src e = a} := ⟨fun ⟨e, _⟩ ↦ IsEmpty.false e⟩
  exact Nat.card_of_isEmpty

/-- Compatibility between `twoCoreVertexDeg` and `SerreGraph.degree` for finite graphs. -/
theorem twoCore_degree_eq_cast (G : SerreGraph.{v, w}) [Finite G.E] (a : G.V) :
    G.degree a = (twoCoreVertexDeg G a : ℕ∞) := by
  rw [G.degree_def, twoCoreVertexDeg_def,
    (Set.toFinite {e : G.E | G.src e = a}).encard_eq_coe, ← Set.ncard_def, Nat.card_coe_set_eq]

/-- Handshaking lemma for finite `SerreGraph`s with an orientation `O`: the sum of vertex
degrees equals `2 * Nat.card O`. -/
theorem twoCore_handshaking_sum (G : SerreGraph.{v, w}) [Fintype G.V] [Finite G.E]
    {O : Set G.E} (hO : G.IsOrientation O) :
    ∑ a : G.V, twoCoreVertexDeg G a = 2 * Nat.card O := by
  classical
  let _ : Fintype G.E := Fintype.ofFinite G.E
  have hsum : ∑ a : G.V, twoCoreVertexDeg G a = Nat.card G.E := by
    have hcard : Nat.card (Σ a : G.V, {e : G.E | G.src e = a}) = Nat.card G.E :=
      Nat.card_congr (Equiv.sigmaFiberEquiv G.src)
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [twoCoreVertexDeg, Nat.card_eq_fintype_card]
  have hgeom := (Nat.card_congr (Equiv.ofBijective _ hO.bijective_toGeomEdge)).symm
  rw [hsum, G.card_E_eq_two_mul_card_geomEdge, hgeom]

/-- Inductive witness that `A : Set G.V` arises from `Set.univ` by iteratively deleting degree-1
vertices and their incident edges. -/
inductive twoCore_LeafPruned (G : SerreGraph.{v, w}) : Set G.V → Prop
  | init : twoCore_LeafPruned G Set.univ
  | step {A : Set G.V} {v : G.V} (hv : v ∈ A)
      (hdeg : twoCoreVertexDeg (twoCoreInducedSubgraph G A) ⟨v, hv⟩ = 1) :
      twoCore_LeafPruned G A → twoCore_LeafPruned G (A \ {v})

/-- The full vertex set `Set.univ` is leaf-pruned in any `SerreGraph`. -/
@[simp] theorem twoCore_LeafPruned_init (G : SerreGraph.{v, w}) : twoCore_LeafPruned G Set.univ :=
  twoCore_LeafPruned.init

private theorem twoCore_degree_subgraph_induced {G : SerreGraph.{v, w}} (A : Set G.V)
    {v : G.V} (hv : v ∈ A) :
    twoCoreVertexDeg (twoCoreInducedSubgraph G A) ⟨v, hv⟩ =
      Nat.card {e : G.E | e ∈ G.inducedDarts A ∧ G.src e = v} := by
  rw [twoCoreVertexDeg_def (twoCoreInducedSubgraph G A) ⟨v, hv⟩]
  exact Nat.card_congr
    { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, e.2, congrArg Subtype.val he⟩
      invFun := fun ⟨e, heD, hesrc⟩ ↦ ⟨⟨e, heD⟩, Subtype.ext hesrc⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private theorem twoCore_unique_dart_of_deg_one {G : SerreGraph.{v, w}} [Finite G.E]
    {A : Set G.V} {v : G.V} (hv : v ∈ A)
    (hdeg : twoCoreVertexDeg (twoCoreInducedSubgraph G A) ⟨v, hv⟩ = 1) :
    ∃ e : G.E, e ∈ G.inducedDarts A ∧ G.src e = v ∧ G.tgt e ≠ v ∧
      ∀ d ∈ G.inducedDarts A, G.src d = v → d = e := by
  let G_A := twoCoreInducedSubgraph G A
  have hdeg1 : G_A.degree ⟨v, hv⟩ = 1 := by rw [twoCore_degree_eq_cast G_A ⟨v, hv⟩, hdeg]; rfl
  obtain ⟨e, hesrc, heuniq⟩ := (G_A.degree_eq_one_iff).mp hdeg1
  have hne : G.tgt e.1 ≠ v := fun ht ↦ G_A.rev_ne e (heuniq (G_A.rev e) <| Subtype.ext <| by
    change G.src (G.rev e.1) = v; rw [G.src_rev]; exact ht)
  exact ⟨e.1, e.2, congrArg Subtype.val hesrc, hne,
    fun d hd hds ↦ congrArg Subtype.val (heuniq ⟨d, hd⟩ (Subtype.ext hds))⟩

private theorem twoCore_reduced_path_avoids_leaf {G : SerreGraph.{v, w}}
    {A : Set G.V} {v : G.V} (e0 : G.E) (he0_src : G.src e0 = v)
    (he0_uniq : ∀ d ∈ G.inducedDarts A, G.src d = v → d = e0) :
    let G_A := twoCoreInducedSubgraph G A
    ∀ {a b : G_A.V} (q : G_A.Path a b),
      a.1 ≠ v → b.1 ≠ v → SerreGraph.Path.IsReduced G_A q →
      ∀ d ∈ SerreGraph.Path.darts G_A q, d.1 ≠ e0 ∧ d.1 ≠ G.rev e0 := by
  intro G_A a b q ha hb hred d hd
  induction q with
  | nil => simp at hd
  | @cons u w q' f ih =>
    have hu : u.1 ≠ v := fun huv ↦ by
      cases q' with
      | nil => exact ha huv
      | @cons _ _ q'' g =>
        exact ((SerreGraph.Path.isReduced_cons_cons G_A q'' g f).mp hred).2 <| Subtype.ext <|
          (he0_uniq f.1.1 f.1.2 ((congrArg Subtype.val f.2.1).trans huv)).trans
            (he0_uniq (G.rev g.1.1) (G.rev_mem_inducedDarts_iff.mpr g.1.2)
              (by rw [G.src_rev]; exact (congrArg Subtype.val g.2.2).trans huv)).symm
    simp only [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact ih hu hred.of_cons hd
    · exact ⟨fun h ↦ hu ((congrArg Subtype.val f.2.1).symm.trans
          (by change G.src f.1.1 = v; rw [h, he0_src])),
        fun h ↦ hb ((congrArg Subtype.val f.2.2).symm.trans
          (by change G.tgt f.1.1 = v; rw [h, G.tgt_rev, he0_src]))⟩

private theorem card_sdiff_singleton_sub {α : Type*} {S₁ S₂ : Set α} (hsub : S₂ ⊆ S₁)
    (hfin : S₁.Finite) {x : α} (hdiff : S₁ \ S₂ = {x}) : Nat.card S₂ + 1 = Nat.card S₁ := by
  have hnc := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  rw [hdiff, Set.ncard_singleton, add_comm] at hnc; simpa only [Nat.card_coe_set_eq] using hnc

private theorem twoCore_step_invariant {G : SerreGraph.{v, w}} [Finite G.V] [Finite G.E]
    {O : Set G.E} (hO : G.IsOrientation O) {A : Set G.V} {v : G.V} (hv : v ∈ A)
    (hconn : (twoCoreInducedSubgraph G A).Connected)
    (hdeg : twoCoreVertexDeg (twoCoreInducedSubgraph G A) ⟨v, hv⟩ = 1) :
    let A' : Set G.V := A \ {v}
    A'.Nonempty ∧ (twoCoreInducedSubgraph G A').Connected ∧
    Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A'} + 1 =
      Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A} ∧
    Nat.card A' + 1 = Nat.card A := by
  classical
  intro A'
  let G_A := twoCoreInducedSubgraph G A; let G_A' := twoCoreInducedSubgraph G A'
  obtain ⟨e0, he0D, he0src, he0tgt_ne, he0uniq⟩ := twoCore_unique_dart_of_deg_one hv hdeg
  have htgtA' : G.tgt e0 ∈ A' := ⟨(G.mem_inducedDarts_iff.mp he0D).2, he0tgt_ne⟩
  have hD'_eq : G.inducedDarts A' = G.inducedDarts A \ {e0, G.rev e0} := by
    ext d; simp only [A', SerreGraph.mem_inducedDarts_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_insert_iff, not_or]
    refine ⟨fun ⟨⟨hsA, hsv⟩, ⟨htA, htv⟩⟩ ↦ ⟨⟨hsA, htA⟩, fun h ↦ hsv (h ▸ he0src),
        fun h ↦ htv (by rw [h, G.tgt_rev, he0src])⟩,
      fun ⟨⟨hsA, htA⟩, hne1, hne2⟩ ↦ ⟨⟨hsA, fun hsv ↦ hne1 (he0uniq d
        (G.mem_inducedDarts_iff.mpr ⟨hsA, htA⟩) hsv)⟩, ⟨htA, fun htv ↦ hne2 <| by
        simpa using congrArg G.rev (he0uniq (G.rev d)
          (G.rev_mem_inducedDarts_iff.mpr (G.mem_inducedDarts_iff.mpr ⟨hsA, htA⟩))
          (by simpa [G.src_rev] using htv))⟩⟩⟩
  have hconn' : G_A'.Connected := by
    rw [G_A'.connected_iff]; refine ⟨⟨⟨G.tgt e0, htgtA'⟩⟩, ?_⟩; rw [G_A'.preconnected_iff]
    intro ⟨x, hx'⟩ ⟨y, hy'⟩
    obtain ⟨p⟩ := (G_A.preconnected_iff.mp ((G_A.connected_iff.mp hconn).2)) ⟨x, hx'.1⟩ ⟨y, hy'.1⟩
    let q := SerreGraph.Path.reduce G_A p
    have hq0 : ∀ d ∈ SerreGraph.Path.darts G ((G.subgraphInclusion A _ _ _).toPrefunctor.mapPath q),
        d ∈ G.inducedDarts A' := fun d hd ↦ by
      rw [SerreGraph.Hom.darts_mapPath G_A (G.subgraphInclusion A _ _ _) q] at hd
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      obtain ⟨h1, h2⟩ := twoCore_reduced_path_avoids_leaf e0 he0src he0uniq q hx'.2 hy'.2
        (SerreGraph.Path.isReduced_reduce G_A p) d' hd'
      rw [hD'_eq]; exact ⟨d'.2, by simp [h1, h2]⟩
    exact ⟨(G.exists_subgraph_path A' (G.inducedDarts A')
      (fun _ h ↦ (G.mem_inducedDarts_iff.mp h).1) (fun _ ↦ G.rev_mem_inducedDarts_iff.mpr)
      ((G.subgraphInclusion A _ _ _).toPrefunctor.mapPath q) hq0 hx' hy').choose⟩
  have hO_card : Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A'} + 1 =
      Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A} := by
    let S_A : Set G.E := {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A}
    let S_A' : Set G.E := {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A'}
    have hS_sub : S_A' ⊆ S_A := fun e ⟨heO, heD'⟩ ↦ ⟨heO, (hD'_eq ▸ heD').1⟩
    have hOr := (G.isOrientation_iff O).mp hO
    have hdiff_of (e1 : G.E) (he1O : e1 ∈ O) (he1D : e1 ∈ G.inducedDarts A)
        (hp : e1 = e0 ∨ e1 = G.rev e0) : S_A \ S_A' = {e1} := by
      ext d; simp only [S_A, S_A', hD'_eq, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_insert_iff, not_and, not_not]
      refine ⟨fun ⟨⟨hdO, hdD⟩, hnot⟩ ↦ ?_, by rintro rfl; exact ⟨⟨he1O, he1D⟩, fun _ _ ↦ hp⟩⟩
      rcases hnot hdO hdD with heq | heq <;> rcases hp with rfl | rfl
      · exact heq
      · rw [heq] at hdO; exact False.elim (((hOr _).mp he1O) (by simpa using hdO))
      · rw [heq] at hdO; exact False.elim (((hOr _).mp he1O) hdO)
      · exact heq
    have hdiff : ∃ e1, S_A \ S_A' = {e1} := hO.mem_or_rev_mem e0 |>.elim
      (fun h ↦ ⟨e0, hdiff_of e0 h he0D (.inl rfl)⟩)
      (fun h ↦ ⟨G.rev e0, hdiff_of (G.rev e0) h (G.rev_mem_inducedDarts_iff.mpr he0D) (.inr rfl)⟩)
    exact card_sdiff_singleton_sub hS_sub (Set.toFinite S_A) hdiff.choose_spec
  have hA_card : Nat.card A' + 1 = Nat.card A := by
    have hdiff : A \ A' = {v} := by
      ext w; simp only [A', Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not]
      exact ⟨fun ⟨hwA, h⟩ ↦ h hwA, by rintro rfl; exact ⟨hv, fun _ ↦ rfl⟩⟩
    exact card_sdiff_singleton_sub Set.sdiff_subset (Set.toFinite A) hdiff
  exact ⟨⟨G.tgt e0, htgtA'⟩, hconn', hO_card, hA_card⟩

/-- **2-Core Leaf-Pruning Theorem on Finite `SerreGraph`s**: for any finite connected
`SerreGraph` `G` with `Nat.card G.V ≤ Nat.card O` (where `O` is an orientation), iterative
pruning of degree-1 vertices yields a nonempty connected 2-core subgraph `G₀` in which every vertex
has degree at least 2 and `∑ v, (deg_{G₀}(v) - 2) = 2 * (Nat.card O - Nat.card G.V)`. -/
theorem twoCore_leafPruning_exists (G : SerreGraph.{v, w}) [Finite G.V] [Finite G.E]
    {O : Set G.E} (hO : G.IsOrientation O) (hconn : G.Connected)
    (hcard : Nat.card G.V ≤ Nat.card O) :
    ∃ A : Set G.V, twoCore_LeafPruned G A ∧ A.Nonempty ∧ (twoCoreInducedSubgraph G A).Connected ∧
      Nat.card A ≤ Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A} ∧
      Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A} - Nat.card A =
        Nat.card O - Nat.card G.V ∧
      (∀ (a : A), 2 ≤ twoCoreVertexDeg (twoCoreInducedSubgraph G A) a) ∧
      ∀ (_ : Fintype A),
        ∑ a : A, (twoCoreVertexDeg (twoCoreInducedSubgraph G A) a - 2) =
          2 * (Nat.card O - Nat.card G.V) := by
  classical
  let inv (A : Set G.V) : Prop :=
    twoCore_LeafPruned G A ∧ A.Nonempty ∧ (twoCoreInducedSubgraph G A).Connected ∧
    Nat.card A ≤ Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A} ∧
    Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A} - Nat.card A = Nat.card O - Nat.card G.V
  have haux : ∀ n : ℕ, ∀ A : Set G.V, Nat.card A = n → inv A →
      ∃ A₀ : Set G.V, inv A₀ ∧
        ∀ (a : A₀), 2 ≤ twoCoreVertexDeg (twoCoreInducedSubgraph G A₀) a := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hAn ⟨hlp, hAne, hAconn, hAcard, hAdiff⟩
      by_cases hleaf : ∃ a : A, twoCoreVertexDeg (twoCoreInducedSubgraph G A) a = 1
      · obtain ⟨⟨v, hv⟩, hdeg⟩ := hleaf
        obtain ⟨hAne', hconn', hOcard', hAcard'⟩ := twoCore_step_invariant hO hv hAconn hdeg
        exact ih (Nat.card (A \ {v} : Set G.V)) (by omega) (A \ {v}) rfl
          ⟨twoCore_LeafPruned.step hv hdeg hlp, hAne', hconn', by omega, by omega⟩
      · refine ⟨A, ⟨hlp, hAne, hAconn, hAcard, hAdiff⟩, fun a ↦ ?_⟩
        let G_A := twoCoreInducedSubgraph G A; let _ : Quiver G_A.V := G_A.toQuiver
        by_contra hlt2
        have hlt2' : twoCoreVertexDeg G_A a < 2 := Nat.lt_of_not_le hlt2
        have hne1 : twoCoreVertexDeg G_A a ≠ 1 := fun h1 ↦ hleaf ⟨a, h1⟩
        have hzero : twoCoreVertexDeg G_A a = 0 := by omega
        have hno_out : ∀ e : G_A.E, G_A.src e ≠ a :=
          (G_A.degree_eq_zero_iff).mp (by rw [twoCore_degree_eq_cast G_A a, hzero]; rfl)
        have hAne_sub : ∃ b : A, b ≠ a := by
          by_contra hsub
          have hsub_A : Subsingleton A := ⟨fun x y ↦ by
            by_contra hxy; rcases eq_or_ne x a with rfl | hxa <;>
              [exact hsub ⟨y, Ne.symm hxy⟩; exact hsub ⟨x, hxa⟩]⟩
          have hcard1 : Nat.card A = 1 := @Nat.card_unique A ⟨a⟩ hsub_A
          obtain ⟨e, -, heD⟩ := (Nat.card_pos_iff.mp (by omega :
            0 < Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A})).1
          exact hno_out ⟨e, heD⟩ (Subsingleton.elim ⟨G.src e, (G.mem_inducedDarts_iff.mp heD).1⟩ a)
        obtain ⟨b, hba⟩ := hAne_sub
        obtain ⟨p⟩ := (G_A.preconnected_iff.mp ((G_A.connected_iff.mp hAconn).2)) a b
        have hfirst : ∀ {x y : G_A.V} (r : G_A.Path x y), x ≠ y → ∃ f : G_A.E, G_A.src f = x := by
          intro x y r hxy; induction r with
          | nil => exact (hxy rfl).elim
          | @cons z _ _ f ih' => by_cases hxz : x = z <;> [exact hxz ▸ ⟨f.1, f.2.1⟩; exact ih' hxz]
        exact hno_out (hfirst p (Ne.symm hba)).choose (hfirst p (Ne.symm hba)).choose_spec
  have huniv_O : {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts Set.univ} = O := by ext e; simp
  have hv_ne : Nonempty G.V := (G.connected_iff.mp hconn).1
  let iso : (twoCoreInducedSubgraph G Set.univ).Iso G :=
    { equivV := Equiv.Set.univ G.V
      equivE := ⟨fun e ↦ e.1, fun e ↦ ⟨e, G.mem_inducedDarts_iff.mpr ⟨trivial, trivial⟩⟩,
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
  obtain ⟨A₀, ⟨hlp, hAne, hAconn, hAcard, hAdiff⟩, hdeg2⟩ := haux (Nat.card (Set.univ : Set G.V))
    Set.univ rfl ⟨twoCore_LeafPruned.init, ⟨Classical.arbitrary G.V, Set.mem_univ _⟩,
      iso.connected_iff.mp hconn, by simpa [huniv_O] using hcard, by simp⟩
  refine ⟨A₀, hlp, hAne, hAconn, hAcard, hAdiff, hdeg2, fun hfin ↦ ?_⟩
  let G₀ := twoCoreInducedSubgraph G A₀; let _ : Fintype G₀.V := hfin
  let O₀ : Set G₀.E := {e : G₀.E | e.1 ∈ O}
  have hO₀ : G₀.IsOrientation O₀ :=
    (G₀.isOrientation_iff O₀).mpr fun e ↦ (G.isOrientation_iff O).mp hO e.1
  have hO₀_card : Nat.card O₀ = Nat.card {e : G.E | e ∈ O ∧ e ∈ G.inducedDarts A₀} :=
    Nat.card_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, he, e.2⟩, invFun := fun ⟨e, heO, heD⟩ ↦ ⟨⟨e, heD⟩, heO⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hshake := @twoCore_handshaking_sum G₀ hfin inferInstance O₀ hO₀
  have hfc : @Fintype.card G₀.V hfin = Nat.card A₀ := (@Nat.card_eq_fintype_card A₀ hfin).symm
  have hsum_add : (∑ a : G₀.V, (twoCoreVertexDeg G₀ a - 2)) + 2 * Nat.card A₀ =
      ∑ a : G₀.V, twoCoreVertexDeg G₀ a := calc
    _ = (∑ a : G₀.V, (twoCoreVertexDeg G₀ a - 2)) + ∑ _a : G₀.V, 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hfc, mul_comm]
    _ = ∑ a : G₀.V, ((twoCoreVertexDeg G₀ a - 2) + 2) := (Finset.sum_add_distrib).symm
    _ = ∑ a : G₀.V, twoCoreVertexDeg G₀ a := Finset.sum_congr rfl fun a _ ↦ by
        have : 2 ≤ twoCoreVertexDeg G₀ a := hdeg2 a; omega
  rw [hshake, hO₀_card] at hsum_add
  change ∑ a : G₀.V, (twoCoreVertexDeg G₀ a - 2) = 2 * (Nat.card O - Nat.card G.V); omega

/-- Any locally injective morphism of finite graphs `φ : Γ.Hom Δ` maps any 2-core subgraph `Γ₀`
into every leaf-pruned subgraph of `Δ`, preserving degree inequality
`deg_{Γ₀}(a) ≤ deg_{Δ₀}(φ(a))`. -/
theorem twoCore_map_locallyInjective {Γ Δ : SerreGraph} [Finite Γ.E] [Finite Δ.E]
    (φ : Γ.Hom Δ) (hφ : ∀ e₁ e₂ : Γ.E, Γ.src e₁ = Γ.src e₂ → φ.mapE e₁ = φ.mapE e₂ → e₁ = e₂)
    {A : Set Γ.V} (hdegA : ∀ a : A, 2 ≤ twoCoreVertexDeg (twoCoreInducedSubgraph Γ A) a)
    {B : Set Δ.V} (hB : twoCore_LeafPruned Δ B) :
    (∀ a ∈ A, φ.mapV a ∈ B) ∧
    ∀ (a : A) (haB : φ.mapV a.1 ∈ B),
      twoCoreVertexDeg (twoCoreInducedSubgraph Γ A) a ≤
      twoCoreVertexDeg (twoCoreInducedSubgraph Δ B) ⟨φ.mapV a.1, haB⟩ := by
  have hsub : ∀ a ∈ A, φ.mapV a ∈ B := by
    induction hB with
    | init => exact fun _ _ ↦ Set.mem_univ _
    | @step B' w hw hdegB _ ih =>
      intro a ha; refine ⟨ih a ha, fun haw ↦ ?_⟩
      let Γ₀ := twoCoreInducedSubgraph Γ A; let Δ' := twoCoreInducedSubgraph Δ B'
      have h2 : (2 : ℕ∞) ≤ Γ₀.degree ⟨a, ha⟩ := by
        rw [twoCore_degree_eq_cast Γ₀ ⟨a, ha⟩]; exact_mod_cast hdegA ⟨a, ha⟩
      obtain ⟨e₁, e₂, hs₁, hs₂, hne⟩ := (Γ₀.two_le_degree_iff).mp h2
      have hm : ∀ e : Γ₀.E, φ.mapE e.1 ∈ Δ.inducedDarts B' := fun e ↦
        Δ.mem_inducedDarts_iff.mpr
          ⟨by rw [φ.map_src]; exact ih _ (Γ.mem_inducedDarts_iff.mp e.2).1,
           by rw [φ.map_tgt]; exact ih _ (Γ.mem_inducedDarts_iff.mp e.2).2⟩
      have hsrc : ∀ e : Γ₀.E, Γ₀.src e = ⟨a, ha⟩ →
          Δ'.src ⟨φ.mapE e.1, hm e⟩ = ⟨w, hw⟩ := fun e hs ↦ Subtype.ext <| by
        change Δ.src (φ.mapE e.1) = w
        rw [φ.map_src, ← haw]; exact congrArg φ.mapV (congrArg Subtype.val hs)
      have hne' : (⟨φ.mapE e₁.1, hm e₁⟩ : Δ'.E) ≠ ⟨φ.mapE e₂.1, hm e₂⟩ := fun heq ↦
        hne (Subtype.ext (hφ e₁.1 e₂.1
          ((congrArg Subtype.val hs₁).trans (congrArg Subtype.val hs₂).symm)
          (congrArg Subtype.val heq)))
      have h2B : (2 : ℕ∞) ≤ Δ'.degree ⟨w, hw⟩ := (Δ'.two_le_degree_iff).mpr
        ⟨⟨φ.mapE e₁.1, hm e₁⟩, ⟨φ.mapE e₂.1, hm e₂⟩, hsrc e₁ hs₁, hsrc e₂ hs₂, hne'⟩
      rw [twoCore_degree_eq_cast Δ' ⟨w, hw⟩, hdegB] at h2B
      exact absurd (by exact_mod_cast h2B : 2 ≤ 1) (by omega)
  refine ⟨hsub, fun a haB ↦ ?_⟩
  rw [twoCore_degree_subgraph_induced, twoCore_degree_subgraph_induced]
  let f : {e : Γ.E | e ∈ Γ.inducedDarts A ∧ Γ.src e = a.1} →
      {d : Δ.E | d ∈ Δ.inducedDarts B ∧ Δ.src d = φ.mapV a.1} := fun ⟨e, heD, hes⟩ ↦
    ⟨φ.mapE e, Δ.mem_inducedDarts_iff.mpr
      ⟨by rw [φ.map_src]; exact hsub _ (Γ.mem_inducedDarts_iff.mp heD).1,
        by rw [φ.map_tgt]; exact hsub _ (Γ.mem_inducedDarts_iff.mp heD).2⟩, by rw [φ.map_src, hes]⟩
  exact Nat.card_le_card_of_injective f fun ⟨e₁, _, hes₁⟩ ⟨e₂, _, hes₂⟩ heq ↦
    Subtype.ext (hφ e₁ e₂ (hes₁.trans hes₂.symm) (congrArg Subtype.val heq))

/-- **Howson's Property**: the intersection of two finitely generated subgroups of a free group is
finitely generated. -/
theorem howson_fg_inf {α : Type u} (H K : Subgroup (FreeGroup α)) (hH : H.FG) (hK : K.FG) :
    (H ⊓ K).FG := Subgroup.FG.inf_of_isFreeGroup hH hK

private theorem min_le_mul_nat (x y : ℕ) : min x y ≤ x * y := by
  cases x with
  | zero => simp
  | succ _ =>
    cases y <;> [simp; exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))]

private theorem stallings_twoCore_sum {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (H : Subgroup (FreeGroup α)) (hH : H.FG) (hHne : H ≠ ⊥) (hSsub : S.subgroup S.base = H)
    (hSfold : S.IsFolded) (hSconn : S.graph.Connected) [Finite S.graph.V] [Finite S.graph.E] :
    ∃ A_S : Set S.graph.V, twoCore_LeafPruned S.graph A_S ∧
      (∀ a : A_S, 2 ≤ twoCoreVertexDeg (twoCoreInducedSubgraph S.graph A_S) a) ∧
      ∀ (_ : Fintype A_S),
        ∑ a : A_S, (twoCoreVertexDeg (twoCoreInducedSubgraph S.graph A_S) a - 2) =
          2 * (@Group.rank ↥H _ hH - 1) := by
  have hSfg : Group.FG (S.subgroup S.base) :=
    Eq.mp (congrArg (fun M : Subgroup (FreeGroup α) ↦ Group.FG M) hSsub.symm) hH
  have hrk_pos : 1 ≤ @Group.rank ↥H _ hH :=
    @Group.rank_pos ↥H _ (nontrivial_of_subgroup_ne_bot hHne) hH
  have heul := @stallings_euler_rank_eq _ S hSfold hSconn ‹_› hSfg
  rw [@rank_eq_of_subgroup_eq _ _ (S.subgroup S.base) H hSsub hSfg hH] at heul
  obtain ⟨A_S, hlp, _, _, hAcard, hAdiff, hdeg, hsum⟩ :=
    twoCore_leafPruning_exists S.graph S.isOrientation_setOf_label_snd hSconn (by omega)
  exact ⟨A_S, hlp, hdeg, fun hfin ↦ by
    have h1 := hsum hfin
    rwa [show Nat.card {e : S.graph.E | (S.label e).2 = true} - Nat.card S.graph.V =
      @Group.rank ↥H _ hH - 1 by omega] at h1⟩

private theorem howson_inter_bound_nat {α : Type u} (H K : Subgroup (FreeGroup α))
    (hH : H.FG) (hK : K.FG) :
    @Group.rank ↥(H ⊓ K) _ (howson_fg_inf H K hH hK) - 1 ≤
      2 * (@Group.rank ↥H _ hH - 1) * (@Group.rank ↥K _ hK - 1) := by
  classical
  have hHK : (H ⊓ K).FG := howson_fg_inf H K hH hK
  by_cases hHbot : H = ⊥
  · have h0 := rank_eq_zero_of_eq_bot (H := H ⊓ K) (by rw [hHbot, bot_inf_eq]); omega
  · by_cases hKbot : K = ⊥
    · have h0 := rank_eq_zero_of_eq_bot (H := H ⊓ K) (by rw [hKbot, inf_bot_eq]); omega
    · by_cases hHKbot : H ⊓ K = ⊥
      · have h0 := rank_eq_zero_of_eq_bot hHKbot; omega
      · let S := H.subgroupGraph; let T := K.subgroupGraph; let P := (S.prod T).core
        obtain ⟨hSV, hSE⟩ := stallings_subgroupGraph_finite H hH
        obtain ⟨hTV, hTE⟩ := stallings_subgroupGraph_finite K hK
        have : Finite S.graph.V := hSV; have : Finite S.graph.E := hSE
        have : Finite T.graph.V := hTV; have : Finite T.graph.E := hTE
        obtain ⟨A_P, _, hdegP, hsumP⟩ := stallings_twoCore_sum P (H ⊓ K) hHK hHKbot
          (@Subgroup.core_prod_subgroupGraph_subgroup _ H K)
          (H.subgroupGraph_isFolded.prod K.subgroupGraph_isFolded).core
          (StallingsGraph.core_isCore (S.prod T)).connected
        obtain ⟨A_S, hlpS, _, hsumS⟩ := stallings_twoCore_sum S H hH hHbot
          H.subgroupGraph_subgroup H.subgroupGraph_isFolded H.subgroupGraph_connected
        obtain ⟨A_T, hlpT, _, hsumT⟩ := stallings_twoCore_sum T K hK hKbot
          K.subgroupGraph_subgroup K.subgroupGraph_isFolded K.subgroupGraph_connected
        let f : P.Hom S := StallingsGraph.Hom.comp (S.prodFst T) (S.prod T).coreInclusion
        let g : P.Hom T := StallingsGraph.Hom.comp (S.prodSnd T) (S.prod T).coreInclusion
        have hfE : ∀ e : P.graph.E, f.graphHom.mapE e = e.1.1.1 := fun e ↦ by
          dsimp only [f]; rw [StallingsGraph.Hom.comp_graphHom, SerreGraph.Hom.comp_mapE,
            Function.comp_apply, (S.prod T).coreInclusion_graphHom, S.prodFst_mapE]; rfl
        have hgE : ∀ e : P.graph.E, g.graphHom.mapE e = e.1.1.2 := fun e ↦ by
          dsimp only [g]; rw [StallingsGraph.Hom.comp_graphHom, SerreGraph.Hom.comp_mapE,
            Function.comp_apply, (S.prod T).coreInclusion_graphHom, S.prodSnd_mapE]; rfl
        have hfV : ∀ p : P.graph.V, f.graphHom.mapV p = p.1.1 := fun p ↦ by
          dsimp only [f]; rw [StallingsGraph.Hom.comp_graphHom, SerreGraph.Hom.comp_mapV,
            Function.comp_apply, (S.prod T).coreInclusion_graphHom, S.prodFst_mapV]; rfl
        have hgV : ∀ p : P.graph.V, g.graphHom.mapV p = p.1.2 := fun p ↦ by
          dsimp only [g]; rw [StallingsGraph.Hom.comp_graphHom, SerreGraph.Hom.comp_mapV,
            Function.comp_apply, (S.prod T).coreInclusion_graphHom, S.prodSnd_mapV]; rfl
        have hf_inj : ∀ e₁ e₂ : P.graph.E, P.graph.src e₁ = P.graph.src e₂ →
            f.graphHom.mapE e₁ = f.graphHom.mapE e₂ → e₁ = e₂ := fun e₁ e₂ hs hm ↦ by
          have hm1 : e₁.1.1.1 = e₂.1.1.1 := by simpa [hfE] using hm
          have hTsrc : T.graph.src e₁.1.1.2 = T.graph.src e₂.1.1.2 := by
            have := congrArg g.graphHom.mapV hs
            rwa [← g.graphHom.map_src, ← g.graphHom.map_src, hgE, hgE] at this
          exact Subtype.ext (Subtype.ext (Prod.ext hm1
            ((StallingsGraph.isFolded_def T).mp K.subgroupGraph_isFolded _ _ hTsrc
              (by rw [← e₁.1.2, ← e₂.1.2, hm1]))))
        have hg_inj : ∀ e₁ e₂ : P.graph.E, P.graph.src e₁ = P.graph.src e₂ →
            g.graphHom.mapE e₁ = g.graphHom.mapE e₂ → e₁ = e₂ := fun e₁ e₂ hs hm ↦ by
          have hm2 : e₁.1.1.2 = e₂.1.1.2 := by simpa [hgE] using hm
          have hSsrc : S.graph.src e₁.1.1.1 = S.graph.src e₂.1.1.1 := by
            have := congrArg f.graphHom.mapV hs
            rwa [← f.graphHom.map_src, ← f.graphHom.map_src, hfE, hfE] at this
          exact Subtype.ext (Subtype.ext (Prod.ext
            ((StallingsGraph.isFolded_def S).mp H.subgroupGraph_isFolded _ _ hSsrc
              (by rw [e₁.1.2, e₂.1.2, hm2])) hm2))
        obtain ⟨hfsub, hfdeg⟩ := twoCore_map_locallyInjective f.graphHom hf_inj hdegP hlpS
        obtain ⟨hgsub, hgdeg⟩ := twoCore_map_locallyInjective g.graphHom hg_inj hdegP hlpT
        let _ : Fintype A_P := Fintype.ofFinite A_P; let _ : Fintype A_S := Fintype.ofFinite A_S
        let _ : Fintype A_T := Fintype.ofFinite A_T
        let GP₀ := twoCoreInducedSubgraph P.graph A_P
        let GS₀ := twoCoreInducedSubgraph S.graph A_S
        let GT₀ := twoCoreInducedSubgraph T.graph A_T
        let ι : A_P → A_S × A_T := fun p ↦
          (⟨f.graphHom.mapV p.1, hfsub p.1 p.2⟩, ⟨g.graphHom.mapV p.1, hgsub p.1 p.2⟩)
        have hι_inj : Function.Injective ι := fun p₁ p₂ h ↦ Subtype.ext (Subtype.ext (Prod.ext
          ((hfV p₁.1).symm.trans ((congrArg (fun z : A_S × A_T ↦ z.1.1) h).trans (hfV p₂.1)))
          ((hgV p₁.1).symm.trans ((congrArg (fun z : A_S × A_T ↦ z.2.1) h).trans (hgV p₂.1)))))
        have hsum_ineq : ∑ p : A_P, (twoCoreVertexDeg GP₀ p - 2) ≤
            (∑ u : A_S, (twoCoreVertexDeg GS₀ u - 2)) *
            (∑ v : A_T, (twoCoreVertexDeg GT₀ v - 2)) := calc
          ∑ p : A_P, (twoCoreVertexDeg GP₀ p - 2)
              ≤ ∑ p : A_P, (twoCoreVertexDeg GS₀ (ι p).1 - 2) *
                  (twoCoreVertexDeg GT₀ (ι p).2 - 2) := Finset.sum_le_sum fun p _ ↦ by
                have h1 : twoCoreVertexDeg GP₀ p ≤ twoCoreVertexDeg GS₀ (ι p).1 := hfdeg p _
                have h2 : twoCoreVertexDeg GP₀ p ≤ twoCoreVertexDeg GT₀ (ι p).2 := hgdeg p _
                exact (by omega : twoCoreVertexDeg GP₀ p - 2 ≤
                  min (twoCoreVertexDeg GS₀ (ι p).1 - 2)
                    (twoCoreVertexDeg GT₀ (ι p).2 - 2)).trans (min_le_mul_nat _ _)
          _ = ∑ q ∈ Finset.univ.image ι, (twoCoreVertexDeg GS₀ q.1 - 2) *
                (twoCoreVertexDeg GT₀ q.2 - 2) := by rw [Finset.sum_image fun _ _ _ _ h ↦ hι_inj h]
          _ ≤ ∑ q : A_S × A_T, (twoCoreVertexDeg GS₀ q.1 - 2) *
                (twoCoreVertexDeg GT₀ q.2 - 2) :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = (∑ u : A_S, (twoCoreVertexDeg GS₀ u - 2)) *
                (∑ v : A_T, (twoCoreVertexDeg GT₀ v - 2)) := by
                  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        have hmul2 : (2 * (@Group.rank ↥H _ hH - 1)) * (2 * (@Group.rank ↥K _ hK - 1)) =
            2 * (2 * (@Group.rank ↥H _ hH - 1) * (@Group.rank ↥K _ hK - 1)) := by ring
        rw [hsumP inferInstance, hsumS inferInstance, hsumT inferInstance, hmul2] at hsum_ineq
        omega

/-- **Hanna Neumann's Bound via Fiber-Product Pullback**: for any two finitely generated subgroups
`H, K ≤ FreeGroup α`, `H ⊓ K` is finitely generated and satisfies
`Group.rank (H ⊓ K) - 1 ≤ 2 * (Group.rank H - 1) * (Group.rank K - 1)`, as well as the integer
form whenever `H ≠ ⊥` and `K ≠ ⊥`. -/
theorem stallingsCoreGraph_pullback_howsonInterBound {α : Type u} (H K : Subgroup (FreeGroup α))
    (hH : H.FG) (hK : K.FG) :
    (H ⊓ K).FG ∧
    (@Group.rank ↥(H ⊓ K) _ (howson_fg_inf H K hH hK) - 1 ≤
      2 * (@Group.rank ↥H _ hH - 1) * (@Group.rank ↥K _ hK - 1)) ∧
    (H ≠ ⊥ → K ≠ ⊥ →
      ((@Group.rank ↥(H ⊓ K) _ (howson_fg_inf H K hH hK) : ℤ) - 1 ≤
        2 * ((@Group.rank ↥H _ hH : ℤ) - 1) * ((@Group.rank K _ hK : ℤ) - 1))) := by
  classical
  have hHK : (H ⊓ K).FG := howson_fg_inf H K hH hK
  refine ⟨hHK, howson_inter_bound_nat H K hH hK, fun hHbot hKbot ↦ ?_⟩
  have hrkS : 1 ≤ @Group.rank ↥H _ hH :=
    @Group.rank_pos ↥H _ (nontrivial_of_subgroup_ne_bot hHbot) hH
  have hrkT : 1 ≤ @Group.rank ↥K _ hK :=
    @Group.rank_pos ↥K _ (nontrivial_of_subgroup_ne_bot hKbot) hK
  by_cases hHKbot : H ⊓ K = ⊥
  · have h0 := rank_eq_zero_of_eq_bot hHKbot
    have hnn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 2)
      (by omega : (0 : ℤ) ≤ (@Group.rank ↥H _ hH : ℤ) - 1))
      (by omega : (0 : ℤ) ≤ (@Group.rank ↥K _ hK : ℤ) - 1)
    omega
  · have hrkP : 1 ≤ @Group.rank ↥(H ⊓ K) _ hHK :=
      @Group.rank_pos ↥(H ⊓ K) _ (nontrivial_of_subgroup_ne_bot hHKbot) hHK
    have hZ : ((@Group.rank ↥(H ⊓ K) _ hHK - 1 : ℕ) : ℤ) ≤
        ((2 * (@Group.rank ↥H _ hH - 1) * (@Group.rank ↥K _ hK - 1) : ℕ) : ℤ) := by
      exact_mod_cast howson_inter_bound_nat H K hH hK
    rw [Nat.cast_sub hrkP, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrkS, Nat.cast_sub hrkT] at hZ
    simpa [Nat.cast_ofNat, mul_assoc] using hZ

/-- **Hanna Neumann's Inequality (Natural Number Form)** for finitely generated subgroups of
`FreeGroup α`. -/
theorem hannaNeumann_interRank_bound {α : Type u} (H K : Subgroup (FreeGroup α))
    (hH : H.FG) (hK : K.FG) :
    @Group.rank ↥(H ⊓ K) _ (howson_fg_inf H K hH hK) - 1 ≤
      2 * (@Group.rank ↥H _ hH - 1) * (@Group.rank ↥K _ hK - 1) :=
  (stallingsCoreGraph_pullback_howsonInterBound H K hH hK).2.1

/-! ### 4. Finite Folded Completion, Marshall Hall's Theorem, LERF & Residual Finiteness -/

/-- **Finite Folded Completion** of any finite folded Stallings graph `S` (over an arbitrary
alphabet `α`) on the exact same vertex set `S.graph.V`, constructed by pairing unmatched outgoing
and incoming `a`-vertices for each `a : α`. -/
@[expose] noncomputable def stallingsCompletion {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) : StallingsGraph.{u, v, max u v w} α :=
  let unmatched (a : α) (b : Bool) : Set S.graph.V :=
    {v | ¬ ∃ e : S.graph.E, S.graph.src e = v ∧ S.label e = (a, b)}
  let pairing (a : α) : ↥(unmatched a true) ≃ ↥(unmatched a false) :=
    Classical.choice <| Finite.card_eq.mp <| by
      let equivSign (b : Bool) :
          {e : S.graph.E | S.label e = (a, b)} ≃ ↥(unmatched a b)ᶜ :=
        Equiv.ofBijective (fun ⟨e, he⟩ ↦ ⟨S.graph.src e, fun h ↦ h ⟨e, rfl, he⟩⟩)
          ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦ Subtype.ext ((S.isFolded_def).mp hfold e₁ e₂
            (congrArg Subtype.val h) (he₁.trans he₂.symm)),
           fun ⟨v, hv⟩ ↦ let ⟨e, hes, hel⟩ := not_not.mp hv; ⟨⟨e, hel⟩, Subtype.ext hes⟩⟩
      let ePN : {e : S.graph.E | S.label e = (a, true)} ≃
          {e : S.graph.E | S.label e = (a, false)} :=
        { toFun := fun ⟨e, he⟩ ↦ ⟨S.graph.rev e, by rw [Set.mem_ofPred_eq, S.label_rev, he]; rfl⟩
          invFun := fun ⟨e, he⟩ ↦ ⟨S.graph.rev e, by rw [Set.mem_ofPred_eq, S.label_rev, he]; rfl⟩
          left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (S.graph.rev_rev e)
          right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (S.graph.rev_rev e) }
      have hcomp := Nat.card_congr ((equivSign true).symm.trans (ePN.trans (equivSign false)))
      have h1 := Set.ncard_add_ncard_compl (unmatched a true)
      have h2 := Set.ncard_add_ncard_compl (unmatched a false)
      simp only [Nat.card_coe_set_eq] at h1 h2 hcomp ⊢; omega
  { graph :=
      { V := S.graph.V
        E := S.graph.E ⊕ Σ a : α, (↥(unmatched a true) ⊕ ↥(unmatched a false))
        src := Sum.elim S.graph.src fun ⟨_, x⟩ ↦ Sum.elim Subtype.val Subtype.val x
        rev := Sum.elim (fun e ↦ .inl (S.graph.rev e)) fun ⟨a, x⟩ ↦
          Sum.elim (fun v ↦ .inr ⟨a, .inr (pairing a v)⟩)
            (fun w ↦ .inr ⟨a, .inl ((pairing a).symm w)⟩) x
        rev_rev := fun d ↦ by
          rcases d with e | ⟨a, v | w⟩ <;> [exact congrArg Sum.inl (S.graph.rev_rev e); simp; simp]
        rev_ne := fun d ↦ by
          rcases d with e | ⟨a, v | w⟩ <;> [exact fun h ↦ S.graph.rev_ne e (Sum.inl.inj h);
            exact fun h ↦ absurd h (by simp); exact fun h ↦ absurd h (by simp)] }
    base := S.base
    label := Sum.elim S.label fun ⟨a, x⟩ ↦ Sum.elim (fun _ ↦ (a, true)) (fun _ ↦ (a, false)) x
    label_rev := fun d ↦ by rcases d with e | ⟨a, v | w⟩ <;> simp [S.label_rev] }

/-- Canonical embedding `S → stallingsCompletion S hfold` (identity on vertices). -/
@[expose] noncomputable def stallingsCompletionHom {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) : S.Hom (stallingsCompletion S hfold) where
  graphHom := { mapV := id, mapE := Sum.inl, map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
  map_base := rfl; map_label := fun _ ↦ rfl

/-- The vertex set of `stallingsCompletion S hfold` coincides with `S.graph.V`. -/
@[simp] theorem stallingsCompletion_V {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) :
    (stallingsCompletion S hfold).graph.V = S.graph.V := rfl

/-- The basepoint of `stallingsCompletion S hfold` is `S.base`. -/
@[simp] theorem stallingsCompletion_base {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) : (stallingsCompletion S hfold).base = S.base := rfl

/-- The vertex map of `stallingsCompletionHom S hfold` is the identity. -/
@[simp] theorem stallingsCompletionHom_mapV {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) (v : S.graph.V) :
    (stallingsCompletionHom S hfold).graphHom.mapV v = v := rfl

/-- The dart map of `stallingsCompletionHom S hfold` is the left inclusion `Sum.inl`. -/
@[simp] theorem stallingsCompletionHom_mapE {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) (e : S.graph.E) :
    (stallingsCompletionHom S hfold).graphHom.mapE e = Sum.inl e := rfl

/-- The completion `stallingsCompletion S hfold` has finitely many vertices. -/
theorem stallingsCompletion_finite_V {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) : Finite (stallingsCompletion S hfold).graph.V :=
  ‹Finite S.graph.V›

/-- The completion `stallingsCompletion S hfold` is folded. -/
@[simp] theorem stallingsCompletion_isFolded {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) : (stallingsCompletion S hfold).IsFolded := by
  rw [StallingsGraph.isFolded_def]; intro d₁ d₂ hsrc hlab
  rcases d₁ with e₁ | ⟨a₁, v₁ | w₁⟩ <;> rcases d₂ with e₂ | ⟨a₂, v₂ | w₂⟩
  · exact congrArg Sum.inl ((S.isFolded_def).mp hfold e₁ e₂ hsrc hlab)
  · dsimp only [stallingsCompletion] at hlab hsrc
    simp only [Sum.elim_inl, Sum.elim_inr] at hlab hsrc; exact absurd ⟨e₁, hsrc, hlab⟩ v₂.2
  · dsimp only [stallingsCompletion] at hlab hsrc
    simp only [Sum.elim_inl, Sum.elim_inr] at hlab hsrc; exact absurd ⟨e₁, hsrc, hlab⟩ w₂.2
  · dsimp only [stallingsCompletion] at hlab hsrc
    simp only [Sum.elim_inl, Sum.elim_inr] at hlab hsrc
    exact absurd ⟨e₂, hsrc.symm, hlab.symm⟩ v₁.2
  · dsimp only [stallingsCompletion] at hlab hsrc
    simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hlab hsrc
    obtain ⟨rfl, _⟩ := hlab; have : v₁ = v₂ := Subtype.ext hsrc; subst this; rfl
  · dsimp only [stallingsCompletion] at hlab
    simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hlab; exact Bool.noConfusion hlab.2
  · dsimp only [stallingsCompletion] at hlab hsrc
    simp only [Sum.elim_inl, Sum.elim_inr] at hlab hsrc
    exact absurd ⟨e₂, hsrc.symm, hlab.symm⟩ w₁.2
  · dsimp only [stallingsCompletion] at hlab
    simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hlab; exact Bool.noConfusion hlab.2
  · dsimp only [stallingsCompletion] at hlab hsrc
    simp only [Sum.elim_inr, Prod.mk.injEq] at hlab hsrc
    obtain ⟨rfl, _⟩ := hlab; have : w₁ = w₂ := Subtype.ext hsrc; subst this; rfl

/-- The completion `stallingsCompletion S hfold` is complete. -/
@[simp] theorem stallingsCompletion_isComplete {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) : (stallingsCompletion S hfold).IsComplete := by
  rw [StallingsGraph.isComplete_def]; intro v ⟨a, b⟩
  by_cases hv : ∃ e : S.graph.E, S.graph.src e = v ∧ S.label e = (a, b)
  · obtain ⟨e, hes, hel⟩ := hv; exact ⟨Sum.inl e, hes, hel⟩
  · cases b <;> [exact ⟨Sum.inr ⟨a, Sum.inr ⟨v, hv⟩⟩, rfl, rfl⟩;
      exact ⟨Sum.inr ⟨a, Sum.inl ⟨v, hv⟩⟩, rfl, rfl⟩]

/-- The completion `stallingsCompletion S hfold` accepts a finite-index subgroup of
`FreeGroup α`. -/
theorem stallingsCompletion_finiteIndex {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) :
    ((stallingsCompletion S hfold).subgroup (stallingsCompletion S hfold).base).FiniteIndex :=
  @StallingsGraph.IsComplete.finiteIndex_subgroup _ (stallingsCompletion S hfold)
    (stallingsCompletion_finite_V S hfold) (stallingsCompletion_isComplete S hfold)

/-- Any subset `b '' J` of a free basis `b : FreeGroupBasis ι G` (with `ι` in any universe)
generates a free factor (`Group.IsFreeFactor`) of `G`. -/
theorem marshallHall_freeGroupBasis_isFreeFactor_closure_image {G : Type u} [Group G] {ι : Type v}
    (b : FreeGroupBasis ι G) (J : Set ι) : Group.IsFreeFactor G (Subgroup.closure (b '' J)) := by
  classical
  let H := Subgroup.closure (b '' J); let K := Subgroup.closure (b '' Jᶜ)
  let f : Monoid.Coprod H K →* G := Monoid.Coprod.lift H.subtype K.subtype
  let g : G →* Monoid.Coprod H K := b.lift fun i ↦ if hi : i ∈ J
    then Monoid.Coprod.inl ⟨b i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩
    else Monoid.Coprod.inr ⟨b i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩
  have hgb : ∀ i, g (b i) = if hi : i ∈ J
      then Monoid.Coprod.inl ⟨b i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩
      else Monoid.Coprod.inr ⟨b i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩ := fun i ↦ by
    simp [g, FreeGroupBasis.lift]
  have hfg : f.comp g = MonoidHom.id G := b.ext_hom _ _ fun i ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hgb]; split_ifs <;> simp [f]
  have hL : ∀ x (hx : x ∈ H), g x = Monoid.Coprod.inl ⟨x, hx⟩ := fun x hx ↦
    Subgroup.closure_induction (fun _ ⟨i, hi, hy⟩ ↦ by subst hy; simp [hgb, hi])
      (map_one g |>.trans (map_one Monoid.Coprod.inl).symm)
      (fun _ _ _ _ h1 h2 ↦ (map_mul g _ _).trans <| by
        rw [h1, h2, ← map_mul (Monoid.Coprod.inl : H →* Monoid.Coprod H K)]; rfl)
      (fun _ _ h1 ↦ (map_inv g _).trans <| by
        rw [h1, ← map_inv (Monoid.Coprod.inl : H →* Monoid.Coprod H K)]; rfl) hx
  have hR : ∀ x (hx : x ∈ K), g x = Monoid.Coprod.inr ⟨x, hx⟩ := fun x hx ↦
    Subgroup.closure_induction
      (fun _ ⟨i, hi, hy⟩ ↦ by subst hy; rw [hgb]; split_ifs with h <;> [exact (hi h).elim; rfl])
      (map_one g |>.trans (map_one Monoid.Coprod.inr).symm)
      (fun _ _ _ _ h1 h2 ↦ (map_mul g _ _).trans <| by
        rw [h1, h2, ← map_mul (Monoid.Coprod.inr : K →* Monoid.Coprod H K)]; rfl)
      (fun _ _ h1 ↦ (map_inv g _).trans <| by
        rw [h1, ← map_inv (Monoid.Coprod.inr : K →* Monoid.Coprod H K)]; rfl) hx
  have hgf : g.comp f = MonoidHom.id _ := Monoid.Coprod.hom_ext
    (MonoidHom.ext fun ⟨x, hx⟩ ↦ by simpa [f] using hL x hx)
    (MonoidHom.ext fun ⟨x, hx⟩ ↦ by simpa [f] using hR x hx)
  exact Group.isFreeFactor_iff.mpr ⟨K, (MonoidHom.toMulEquiv f g hgf hfg).bijective⟩

/-- Any spanning tree of a finite connected folded graph `S` remains a spanning tree of its
completion `S_hat`, making `S.subgroup S.base` a free factor of `S_hat.subgroup S_hat.base`. -/
theorem stallingsCompletion_isFreeFactor {α : Type u} (S : StallingsGraph.{u, v, w} α)
    [Finite S.graph.V] (hfold : S.IsFolded) (hconn : S.graph.Connected) :
    Group.IsFreeFactor ↥((stallingsCompletion S hfold).subgroup (stallingsCompletion S hfold).base)
      ((S.subgroup S.base).subgroupOf
        ((stallingsCompletion S hfold).subgroup (stallingsCompletion S hfold).base)) := by
  classical
  let S' := stallingsCompletion S hfold; let ι : S.Hom S' := stallingsCompletionHom S hfold
  have hS'fold : S'.IsFolded := stallingsCompletion_isFolded S hfold
  obtain ⟨ST⟩ := S.graph.exists_spanningTree hconn
  let T' : Set S'.graph.E := Sum.inl '' ST.darts
  have hT'_rev : ∀ d ∈ T', S'.graph.rev d ∈ T' := by
    rintro _ ⟨e, he, rfl⟩; exact ⟨S.graph.rev e, ST.rev_mem e he, rfl⟩
  let treeIso : (S.graph.restrict ST.darts ST.rev_mem).Iso (S'.graph.restrict T' hT'_rev) :=
    { equivV := Equiv.refl S.graph.V
      equivE :=
        { toFun := fun ⟨e, he⟩ ↦ ⟨Sum.inl e, ⟨e, he, rfl⟩⟩
          invFun := fun ⟨d, hd⟩ ↦ match d with
            | .inl e => ⟨e, by rcases hd with ⟨_, he', h⟩; exact (Sum.inl.inj h) ▸ he'⟩
            | .inr _ => False.elim (by rcases hd with ⟨_, _, h⟩; exact absurd h (by simp))
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨d, hd⟩ ↦ by
            rcases d with _ | _ <;>
              [rfl; exact False.elim (by rcases hd with ⟨_, _, h⟩; exact absurd h (by simp))] }
      map_src := fun ⟨_, _⟩ ↦ rfl, map_rev := fun ⟨_, _⟩ ↦ rfl }
  let ST' : S'.graph.SpanningTree := ⟨T', hT'_rev, treeIso.isTree_iff.mp ST.isTree⟩
  have hmap_path : ∀ a b : S.graph.V, ι.graphHom.toPrefunctor.mapPath (ST.path a b) =
      ST'.path (ι.graphHom.mapV a) (ι.graphHom.mapV b) :=
    ST.mapPath_path_of_injective ι.graphHom ST' (fun e he ↦ ⟨e, he, rfl⟩)
      (fun _ _ _ h ↦ Sum.inl.inj h)
  have hread_fwd (v : S.graph.V) : S'.read (ST'.path S'.base v) = S.read (ST.path S.base v) :=
    hmap_path S.base v ▸ ι.read_mapPath (ST.path S.base v)
  have hread_bwd (v : S.graph.V) : S'.read (ST'.path v S'.base) = S.read (ST.path v S.base) :=
    hmap_path v S.base ▸ ι.read_mapPath (ST.path v S.base)
  have hloop_eq : ∀ e : S.graph.E,
      S'.treeLoopWord ST' S'.base (Sum.inl e) = S.treeLoopWord ST S.base e := fun e ↦ by
    rw [StallingsGraph.treeLoopWord_eq S' ST' S'.base (Sum.inl e),
      StallingsGraph.treeLoopWord_eq S ST S.base e]
    change S'.read (ST'.path S'.base (S.graph.src e)) * FreeGroup.mk [S.label e] *
        S'.read (ST'.path (S.graph.tgt e) S'.base) =
      S.read (ST.path S.base (S.graph.src e)) * FreeGroup.mk [S.label e] *
        S.read (ST.path (S.graph.tgt e) S.base)
    rw [hread_fwd, hread_bwd]
  let O : Set S.graph.E := {e : S.graph.E | (S.label e).2 = true}
  let O' : Set S'.graph.E := {d : S'.graph.E | (S'.label d).2 = true}
  let b' := S'.freeGroupBasis ST' S'.base hS'fold S'.isOrientation_setOf_label_snd
  let J : Set ↥(O' \ ST'.darts) := {d | ∃ e ∈ O \ ST.darts, d.1 = Sum.inl e}
  suffices heq : (S.subgroup S.base).subgroupOf (S'.subgroup S'.base) =
      Subgroup.closure (b' '' J) by
    rw [heq]; exact marshallHall_freeGroupBasis_isFreeFactor_closure_image b' J
  apply Subgroup.map_injective (S'.subgroup S'.base).subtype_injective
  rw [Subgroup.map_subgroupOf_eq_of_le ι.subgroup_le, MonoidHom.map_closure]
  have hb_eq (d : ↥(O' \ ST'.darts)) :
      (S'.subgroup S'.base).subtype (b' d) = S'.treeLoopWord ST' S'.base d.1 :=
    congrArg Subtype.val
      (S'.freeGroupBasis_apply ST' S'.base hS'fold S'.isOrientation_setOf_label_snd d)
  have himg : (S'.subgroup S'.base).subtype '' (b' '' J) =
      Set.range (fun e : ↥(O \ ST.darts) ↦ S.treeLoopWord ST S.base e.1) := by
    ext g; simp only [Set.mem_image, Set.mem_range]; constructor
    · rintro ⟨_, ⟨d, ⟨e, he, hde⟩, rfl⟩, rfl⟩; exact ⟨⟨e, he⟩, by rw [hb_eq d, hde, hloop_eq e]⟩
    · rintro ⟨⟨e, heO, heT⟩, rfl⟩
      have hdT' : Sum.inl e ∉ ST'.darts := fun ⟨_, he', h⟩ ↦ heT ((Sum.inl.inj h) ▸ he')
      exact ⟨b' ⟨Sum.inl e, heO, hdT'⟩, ⟨⟨Sum.inl e, heO, hdT'⟩, ⟨e, ⟨heO, heT⟩, rfl⟩, rfl⟩,
        by rw [hb_eq ⟨Sum.inl e, heO, hdT'⟩, hloop_eq e]⟩
  rw [himg, ← FreeGroup.range_lift_eq_closure]
  exact (S.range_lift_treeLoopWord ST S.base S.isOrientation_setOf_label_snd).symm

/-- **Marshall Hall's Virtual Free-Factor Theorem**: for any finitely generated subgroup
`H ≤ FreeGroup α` (arbitrary `α : Type u`) and any finite subset `F` disjoint from `H`, there
exists a finite-index subgroup `K ≤ FreeGroup α` containing `H` such that `H` is a free factor
of `K` and `K` is disjoint from `F`. -/
theorem marshallHall_fgSubgroup_virtualFreeFactor {α : Type u} (H : Subgroup (FreeGroup α))
    (hH : H.FG) (F : Finset (FreeGroup α)) (hF : ∀ g ∈ F, g ∉ H) :
    ∃ K : Subgroup (FreeGroup α),
      K.FiniteIndex ∧ H ≤ K ∧ Group.IsFreeFactor ↥K (H.subgroupOf K) ∧ ∀ g ∈ F, g ∉ K := by
  classical
  let Γ := H.cosetGraph; let _ : Quiver Γ.graph.V := Γ.graph.toQuiver
  have hpath_all : ∀ g : FreeGroup α, ∃ (w : Γ.graph.V) (p : Γ.graph.Path Γ.base w),
      Γ.read p = g ∧ w = Subgroup.cosetStep H Γ.base g := fun g ↦
    let ⟨p, hp⟩ := H.cosetGraph_exists_path_read Γ.base g; ⟨_, p, hp, rfl⟩
  choose w_of p_of hp_read hw_eq using hpath_all
  let D' : Set Γ.graph.E := Γ.graph.coreDarts Γ.base ∪ ⋃ g ∈ F,
    {e | e ∈ SerreGraph.Path.darts Γ.graph (p_of g) ∨
      Γ.graph.rev e ∈ SerreGraph.Path.darts Γ.graph (p_of g)}
  let A' : Set Γ.graph.V := Γ.graph.coreVertices Γ.base ∪ {Γ.graph.src e | e ∈ D'}
  have hD'_rev : ∀ e ∈ D', Γ.graph.rev e ∈ D' := fun e he ↦ he.elim
    (fun h ↦ Or.inl ((Γ.graph.rev_mem_coreDarts_iff Γ.base e).mpr h))
    (fun h ↦ let ⟨g, hgF, hg⟩ := Set.mem_iUnion₂.mp h; Or.inr (Set.mem_iUnion₂.mpr ⟨g, hgF,
      hg.elim (fun h1 ↦ Or.inr (by simpa [Γ.graph.rev_rev] using h1)) Or.inl⟩))
  have hD'_src : ∀ e ∈ D', Γ.graph.src e ∈ A' := fun e he ↦ Or.inr ⟨e, he, rfl⟩
  let S' : StallingsGraph.{u, u, u} α :=
    { graph := Γ.graph.subgraph A' D' hD'_src hD'_rev
      base := ⟨Γ.base, Or.inl ((Γ.graph.mem_coreVertices_iff Γ.base Γ.base).mpr (Or.inl rfl))⟩
      label := fun e ↦ Γ.label e.1, label_rev := fun e ↦ Γ.label_rev e.1 }
  let incl : S'.Hom Γ :=
    { graphHom := Γ.graph.subgraphInclusion A' D' hD'_src hD'_rev
      map_base := rfl, map_label := fun _ ↦ rfl }
  obtain ⟨hcoreV, hcoreE⟩ := stallings_subgroupGraph_finite H hH
  have hcoreV' : Finite ↥(Γ.graph.coreVertices Γ.base) := by
    rw [Subgroup.subgroupGraph_def] at hcoreV; exact hcoreV
  have hcoreE' : Finite ↥(Γ.graph.coreDarts Γ.base) := by
    rw [Subgroup.subgroupGraph_def] at hcoreE; exact hcoreE
  have hD'_fin : Set.Finite D' := Set.Finite.union hcoreE' (F.finite_toSet.biUnion fun g _ ↦
    (List.finite_toSet _).union
      (Set.Finite.preimage Γ.graph.rev_injective.injOn (List.finite_toSet _)))
  have hA'_fin : Finite S'.graph.V :=
    Set.Finite.to_subtype ((Set.toFinite _).union (hD'_fin.image Γ.graph.src))
  have hS'_fold : S'.IsFolded := (StallingsGraph.isFolded_def S').mpr fun e₁ e₂ hsrc hlab ↦
    Subtype.ext ((StallingsGraph.isFolded_def Γ).mp H.cosetGraph_isFolded e₁.1 e₂.1
      (congrArg Subtype.val hsrc) hlab)
  have hpath_lift : ∀ {u v : Γ.graph.V} (q : Γ.graph.Path u v) (hu : u ∈ A') (hv : v ∈ A'),
      (∀ d ∈ SerreGraph.Path.darts Γ.graph q, d ∈ D') → ∃ q' : S'.graph.Path ⟨u, hu⟩ ⟨v, hv⟩,
      incl.graphHom.toPrefunctor.mapPath q' = q :=
    fun q hu hv hq ↦ Γ.graph.exists_subgraph_path A' D' hD'_src hD'_rev q hq hu hv
  have hcore_lift : ∀ x : Γ.graph.coreVertices Γ.base,
      Nonempty (S'.graph.Path S'.base ⟨x.1, Or.inl x.2⟩) := fun ⟨x, hx⟩ ↦ by
    obtain ⟨p⟩ := Γ.graph.core_reachable Γ.base ⟨x, hx⟩
    have hcore_darts : ∀ {y : (Γ.graph.core Γ.base).V}
        (r : (Γ.graph.core Γ.base).Path (Γ.graph.coreBase Γ.base) y) {d : Γ.graph.E},
        d ∈ SerreGraph.Path.darts Γ.graph ((Γ.graph.coreInclusion Γ.base).toPrefunctor.mapPath r) →
        d ∈ D' := fun r d hr ↦ by
      induction r with
      | nil => simp at hr
      | @cons _ _ _ f ih =>
        simp only [Prefunctor.mapPath_cons, SerreGraph.Path.darts_cons, List.mem_append,
          List.mem_singleton] at hr
        rcases hr with hr | rfl <;> [exact ih hr; exact Or.inl f.1.2]
    exact ⟨(hpath_lift ((Γ.graph.coreInclusion Γ.base).toPrefunctor.mapPath p)
      S'.base.2 (Or.inl hx) fun _ hd ↦ hcore_darts p hd).choose⟩
  have hS'_reach : ∀ x : S'.graph.V, Nonempty (S'.graph.Path S'.base x) := fun ⟨x, hx⟩ ↦ by
    rcases hx with hx | ⟨e, heD', rfl⟩
    · exact hcore_lift ⟨x, hx⟩
    · rcases heD' with heC | heU
      · exact hcore_lift ⟨Γ.graph.src e, Γ.graph.src_mem_coreVertices Γ.base heC⟩
      · obtain ⟨g, hgF, hg⟩ := Set.mem_iUnion₂.mp heU
        have hpg : ∀ d ∈ SerreGraph.Path.darts Γ.graph (p_of g), d ∈ D' := fun d hd ↦
          Or.inr (Set.mem_iUnion₂.mpr ⟨g, hgF, Or.inl hd⟩)
        rcases hg with he_in | hrev_in
        · obtain ⟨q₁, _, hqeq⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts
            Γ.graph (p_of g) he_in
          exact ⟨(hpath_lift q₁ S'.base.2 (hD'_src e (hpg e he_in)) fun d hd ↦ hpg d <| by
            rw [hqeq, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons]
            exact List.mem_append_left _ (List.mem_append_left _ hd)).choose⟩
        · obtain ⟨q₁, _, hqeq⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts
            Γ.graph (p_of g) hrev_in
          have heD' : e ∈ D' := by
            have := hD'_rev _ (hpg _ hrev_in); rwa [Γ.graph.rev_rev] at this
          exact ⟨(hpath_lift (q₁.cons ⟨Γ.graph.rev e, rfl, Γ.graph.tgt_rev e⟩)
            S'.base.2 (hD'_src e heD') fun d hd ↦ by
              simp only [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd
              rcases hd with hd1 | rfl
              · exact hpg d <| by
                  rw [hqeq, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons]
                  exact List.mem_append_left _ (List.mem_append_left _ hd1)
              · exact hpg _ hrev_in).choose⟩
  have hS'_conn : S'.graph.Connected := (S'.graph.connected_iff).mpr ⟨⟨S'.base⟩,
    (S'.graph.preconnected_iff).mpr fun a b ↦
      let ⟨pa⟩ := hS'_reach a; let ⟨pb⟩ := hS'_reach b; ⟨pa.reverse.comp pb⟩⟩
  have hS'_sub : S'.subgroup S'.base = H := by
    apply le_antisymm (incl.subgroup_le.trans (H.cosetGraph_subgroup).le)
    let coreToS' : Γ.core.Hom S' :=
      { graphHom :=
          { mapV := fun v ↦ ⟨v.1, Or.inl v.2⟩, mapE := fun e ↦ ⟨e.1, Or.inl e.2⟩
            map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
        map_base := rfl, map_label := fun _ ↦ rfl }
    have hcore_sub : Γ.core.subgroup Γ.core.base = H := by
      rw [← Subgroup.subgroupGraph_def]; exact H.subgroupGraph_subgroup
    exact hcore_sub ▸ coreToS'.subgroup_le
  let S_hat := stallingsCompletion S' hS'_fold
  refine ⟨S_hat.subgroup S_hat.base, stallingsCompletion_finiteIndex S' hS'_fold,
    hS'_sub ▸ (stallingsCompletionHom S' hS'_fold).subgroup_le, ?_, ?_⟩
  · have hff := stallingsCompletion_isFreeFactor S' hS'_fold hS'_conn; rwa [hS'_sub] at hff
  · intro g hgF hgK
    have hw_ne : w_of g ≠ Γ.base := by
      rw [hw_eq g, H.cosetGraph_base]; exact fun h ↦ hF g hgF ((H.cosetStep_one_eq_iff g).mp h)
    have hpg_darts : ∀ d ∈ SerreGraph.Path.darts Γ.graph (p_of g), d ∈ D' := fun d hd ↦
      Or.inr (Set.mem_iUnion₂.mpr ⟨g, hgF, Or.inl hd⟩)
    have hpath_end : ∀ {v : Γ.graph.V} (p : Γ.graph.Path Γ.base v), v ≠ Γ.base →
        (∀ d ∈ SerreGraph.Path.darts Γ.graph p, d ∈ D') → v ∈ A' := by
      intro v p hne hpD; cases p with
      | nil => exact False.elim (hne rfl)
      | @cons _ _ _ f =>
        rw [← f.2.2, ← Γ.graph.src_rev]; exact hD'_src _ (hD'_rev _ (hpD f.1 (by simp)))
    have hw_in : w_of g ∈ A' := hpath_end (p_of g) hw_ne hpg_darts
    obtain ⟨p', hp'⟩ := hpath_lift (p_of g) S'.base.2 hw_in hpg_darts
    have hp'_read : S'.read p' = g := (incl.read_mapPath p').symm.trans (hp' ▸ hp_read g)
    let ι : S'.Hom S_hat := stallingsCompletionHom S' hS'_fold
    let p_hat : S_hat.graph.Path S_hat.base ⟨w_of g, hw_in⟩ := ι.graphHom.toPrefunctor.mapPath p'
    have hread_phat : S_hat.read p_hat = g := (ι.read_mapPath p').trans hp'_read
    have hmem : S_hat.read p_hat * (S_hat.read (.nil : S_hat.graph.Path S_hat.base S_hat.base))⁻¹ ∈
        S_hat.subgroup S_hat.base := by
      rw [hread_phat, S_hat.read_nil, inv_one, mul_one]; exact hgK
    exact hw_ne (congrArg Subtype.val
      (((stallingsCompletion_isFolded S' hS'_fold).eq_tgt_iff_read_mul_inv_mem
        S_hat p_hat (.nil : S_hat.graph.Path S_hat.base S_hat.base)).mpr hmem))

/-- Simpler form of Marshall Hall's theorem: every finitely generated subgroup of `FreeGroup α` is
a virtual free factor. -/
theorem marshallHall_fgSubgroup_isVirtualFreeFactor {α : Type u} (H : Subgroup (FreeGroup α))
    (hH : H.FG) :
    ∃ K : Subgroup (FreeGroup α), K.FiniteIndex ∧ H ≤ K ∧ Group.IsFreeFactor ↥K (H.subgroupOf K) :=
  let ⟨K, hfi, hHK, hff, _⟩ := marshallHall_fgSubgroup_virtualFreeFactor H hH ∅ (by simp)
  ⟨K, hfi, hHK, hff⟩

/-- **Marshall Hall's Subgroup Separability Theorem (LERF)**: every free group `FreeGroup α` is
subgroup separable (`Group.IsLERF`). -/
theorem freeGroup_isLERF (α : Type u) : Group.IsLERF (FreeGroup α) :=
  (Group.isLERF_iff).mpr fun H hH ↦ (Subgroup.isSeparable_iff H).mpr fun g hg ↦
    let ⟨K, hfi, hHK, _, hgK⟩ := marshallHall_fgSubgroup_virtualFreeFactor H hH {g} (by simpa)
    ⟨K, hfi, hHK, hgK g (Finset.mem_singleton_self g)⟩

/-- Every free group `FreeGroup α` is residually finite. -/
theorem freeGroup_residuallyFinite (α : Type u) : Group.ResiduallyFinite (FreeGroup α) :=
  @Group.IsLERF.toResiduallyFinite (FreeGroup α) _ (freeGroup_isLERF α)

/-! ### 5. Non-Vacuity Witnesses -/
private def evenParityHom : FreeGroup (Fin 2) →* ℤˣ := FreeGroup.lift fun _ ↦ (-1 : ℤˣ)

private theorem evenParityHom_surjective : Function.Surjective evenParityHom := fun u ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    [exact ⟨1, map_one evenParityHom⟩; exact ⟨FreeGroup.of 0, by simp [evenParityHom]⟩]

private noncomputable def lengthAddHom : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)

private theorem of_zero_pow_ne_one (k : ℕ) (hk : k ≠ 0) : FreeGroup.of (0 : Fin 2) ^ k ≠ 1 :=
  fun h ↦ hk <| by
    have hsum := congrArg (fun g ↦ Multiplicative.toAdd (lengthAddHom g)) h
    simpa [lengthAddHom] using hsum

private theorem fg_freeGroup_fin2 : Group.FG (FreeGroup (Fin 2)) :=
  Group.fg_iff.mpr ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of _, Set.finite_range _⟩

private theorem fg_zpowers {G : Type*} [Group G] (g : G) : (Subgroup.zpowers g).FG :=
  (Subgroup.fg_iff _).mpr ⟨{g}, by simp [Subgroup.zpowers_eq_closure], Set.finite_singleton g⟩

/-- The index-2 subgroup of words of even total length in `FreeGroup (Fin 2)`. -/
def schreierEvenLengthSubgroup : Subgroup (FreeGroup (Fin 2)) := evenParityHom.ker

/-- Membership characterization for `schreierEvenLengthSubgroup`. -/
@[simp] theorem schreierEvenLengthSubgroup_mem_iff (g : FreeGroup (Fin 2)) :
    g ∈ schreierEvenLengthSubgroup ↔ FreeGroup.lift (fun _ : Fin 2 ↦ (-1 : ℤˣ)) g = 1 := Iff.rfl

/-- Explicit Schreier transversal `{[], [(0, true)]}` for `schreierEvenLengthSubgroup`. -/
def schreierEvenLengthTransversal : Set (List (Fin 2 × Bool)) := {[], [(0, true)]}

/-- Membership characterization for `schreierEvenLengthTransversal`. -/
@[simp] theorem schreierEvenLengthTransversal_mem_iff (w : List (Fin 2 × Bool)) :
    w ∈ schreierEvenLengthTransversal ↔ w = [] ∨ w = [(0, true)] := Iff.rfl

/-- Concrete non-vacuity witness for Schreier transversals and the Schreier index-rank formula:
`schreierEvenLengthSubgroup ≤ FreeGroup (Fin 2)` has index `2`, explicit Schreier transversal
`{[], [(0, true)]}`, and rank `3`. -/
private theorem schreierEvenLengthSubgroup_witness :
    schreierEvenLengthSubgroup.FiniteIndex ∧ schreierEvenLengthSubgroup.index = 2 ∧
    IsSchreierTransversal schreierEvenLengthSubgroup schreierEvenLengthTransversal ∧
    schreierEvenLengthSubgroup.FG ∧
    ∀ [Group.FG schreierEvenLengthSubgroup], Group.rank schreierEvenLengthSubgroup = 3 := by
  have hfi : schreierEvenLengthSubgroup.FiniteIndex := Subgroup.finiteIndex_ker evenParityHom
  have hidx : schreierEvenLengthSubgroup.index = 2 := by
    rw [schreierEvenLengthSubgroup, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr evenParityHom_surjective]; simp [Nat.card_eq_fintype_card]
  have hfg : schreierEvenLengthSubgroup.FG :=
    @Subgroup.fg_of_index_ne_zero _ _ schreierEvenLengthSubgroup fg_freeGroup_fin2 hfi
  have htr : IsSchreierTransversal schreierEvenLengthSubgroup schreierEvenLengthTransversal := by
    refine ⟨by rintro w (rfl | rfl) <;> simp [FreeGroup.IsReduced], ?_, ?_⟩
    · rintro u v (h | h)
      · obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp h; exact Or.inl rfl
      · cases u with
        | nil => exact Or.inl rfl
        | cons _ _ => obtain ⟨rfl, hn⟩ := List.cons.inj h
                      obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp hn; exact Or.inr rfl
    · refine ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq ↦ ?_, fun q ↦ ?_⟩
      · have hker : evenParityHom (((FreeGroup.mk w₁)⁻¹)⁻¹ * (FreeGroup.mk w₂)⁻¹) = 1 :=
          QuotientGroup.eq.mp heq
        rw [inv_inv, map_mul, map_inv, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at hker
        rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;> simp [evenParityHom] at hker ⊢
      · induction q using QuotientGroup.induction_on with
        | H g =>
          rcases Int.units_eq_one_or (evenParityHom g) with h1 | hm1
          · refine ⟨⟨[], Or.inl rfl⟩, QuotientGroup.eq.mpr <| by
              change evenParityHom (((FreeGroup.mk [])⁻¹)⁻¹ * g) = 1
              rw [← FreeGroup.one_eq_mk]; simp [h1]⟩
          · refine ⟨⟨[(0, true)], Or.inr rfl⟩, QuotientGroup.eq.mpr <| by
              change evenParityHom (((FreeGroup.mk [(0, true)])⁻¹)⁻¹ * g) = 1
              rw [inv_inv, map_mul, hm1]; simp [evenParityHom]⟩
  refine ⟨hfi, hidx, htr, hfg, ?_⟩; intro _
  have hform := nielsenSchreier_rank_sub_one_eq schreierEvenLengthSubgroup
  rw [hidx, Nat.card_eq_fintype_card, Fintype.card_fin] at hform
  have hne : schreierEvenLengthSubgroup ≠ ⊥ := fun hbot ↦ of_zero_pow_ne_one 2 (by omega)
    (Subgroup.mem_bot.mp (hbot ▸
      (by change evenParityHom (FreeGroup.of (0 : Fin 2) ^ 2) = 1; simp [evenParityHom])))
  have : Nontrivial schreierEvenLengthSubgroup := nontrivial_of_subgroup_ne_bot hne
  have hpos : 0 < Group.rank ↥schreierEvenLengthSubgroup := Group.rank_pos _; omega

/-- Concrete non-vacuity witness for Hanna Neumann's bound: `H = schreierEvenLengthSubgroup`
(rank 3) and `K = Subgroup.zpowers (FreeGroup.of 0)` (rank 1) in `FreeGroup (Fin 2)` satisfy
`H ⊓ K ≠ ⊥` and the integer Hanna Neumann inequality. -/
private theorem hannaNeumann_intersection_witness :
    let H : Subgroup (FreeGroup (Fin 2)) := schreierEvenLengthSubgroup
    let K : Subgroup (FreeGroup (Fin 2)) := Subgroup.zpowers (FreeGroup.of 0)
    H ≠ ⊥ ∧ K ≠ ⊥ ∧ (H ⊓ K) ≠ ⊥ ∧ H.FG ∧ K.FG ∧ (H ⊓ K).FG ∧
    ∀ [Group.FG ↥H] [Group.FG ↥K] [Group.FG ↥(H ⊓ K)],
      ((Group.rank ↥(H ⊓ K) : ℤ) - 1 ≤
        2 * ((Group.rank ↥H : ℤ) - 1) * ((Group.rank ↥K : ℤ) - 1)) := by
  intro H K; let a : FreeGroup (Fin 2) := FreeGroup.of 0
  have ha2_ne : a ^ 2 ≠ 1 := of_zero_pow_ne_one 2 (by omega)
  have ha2_mem : a ^ 2 ∈ H ⊓ K := ⟨by change evenParityHom (a ^ 2) = 1; simp [evenParityHom, a],
    Subgroup.mem_zpowers_iff.mpr ⟨2, by simp [a]⟩⟩
  have hHne : H ≠ ⊥ := fun h ↦ ha2_ne (Subgroup.mem_bot.mp (h ▸ ha2_mem.1))
  have hKne : K ≠ ⊥ :=
    fun h ↦ (by simp [a] : a ≠ 1) (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers a))
  have hHKne : H ⊓ K ≠ ⊥ := fun h ↦ ha2_ne (Subgroup.mem_bot.mp (h ▸ ha2_mem))
  have hHfg : H.FG := schreierEvenLengthSubgroup_witness.2.2.2.1; have hKfg : K.FG := fg_zpowers a
  refine ⟨hHne, hKne, hHKne, hHfg, hKfg, howson_fg_inf H K hHfg hKfg, ?_⟩
  intro _ _ _; exact (stallingsCoreGraph_pullback_howsonInterBound H K hHfg hKfg).2.2 hHne hKne

/-- Concrete non-vacuity witness for Marshall Hall's virtual free-factor theorem on
`Subgroup.zpowers (FreeGroup.of 0 ^ 2)` in `FreeGroup (Fin 2)`. -/
private theorem marshallHall_virtualFreeFactor_witness :
    let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.zpowers (FreeGroup.of 0 ^ 2)
    H ≠ ⊥ ∧ H.FG ∧ FreeGroup.of (0 : Fin 2) ∉ H ∧
    ∃ K : Subgroup (FreeGroup (Fin 2)),
      K.FiniteIndex ∧ H ≤ K ∧ Group.IsFreeFactor ↥K (H.subgroupOf K) ∧
      FreeGroup.of (0 : Fin 2) ∉ K := by
  intro H
  have hHne : H ≠ ⊥ := fun h ↦
    of_zero_pow_ne_one 2 (by omega) (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers _))
  have hnot : FreeGroup.of (0 : Fin 2) ∉ H := fun hm ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
    have hsum := congrArg (fun g ↦ Multiplicative.toAdd (lengthAddHom g)) hk
    simp only [sq, map_zpow, map_mul, toAdd_zpow, toAdd_mul, lengthAddHom, FreeGroup.lift_apply_of,
      toAdd_ofAdd, smul_eq_mul] at hsum; omega
  obtain ⟨K, hfi, hHK, hff, hgK⟩ := marshallHall_fgSubgroup_virtualFreeFactor H (fg_zpowers _)
    {FreeGroup.of (0 : Fin 2)} (fun g hg ↦ by rw [Finset.mem_singleton] at hg; subst hg; exact hnot)
  exact ⟨hHne, fg_zpowers _, hnot, K, hfi, hHK, hff, hgK _ (Finset.mem_singleton_self _)⟩

end PaperLib.GroupTheory.RAAGSchreierMorse
