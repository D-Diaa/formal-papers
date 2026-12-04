/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.LabeledGraphFin

/-!
# Open Deduction and Deep Inference on Finite Vertex-Labeled Graphs

This module develops the graph-theoretic open-deduction framework for multiplicative linear logic
with graphical formulas represented as finite vertex-labeled simple graphs
`SimpleGraph.FinVertexLabeledGraph L` over an arbitrary label type `L : Type u`, including $n$-ary
parallel and tensor connectives, linear implication, involutive rule dualization, open-deduction
derivation trees closed under context composition, canonical deep-inference rules, and standard
graph proof systems (`GS`, `SGS↓`, `SGS↑`, `SGS`, `GS+`). All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `LinearLogic.graphBigPar`, `LinearLogic.graphBigTens`, `LinearLogic.graphImp`: $n$-ary parallel
  and tensor modular compositions into `⊥` and `⊤`, and linear implication `(G.dual inv).par H`.
* `LinearLogic.graphBigParZeroIso`, `LinearLogic.graphBigTensZeroIso`,
  `LinearLogic.graphBigParOneIso`, `LinearLogic.graphBigTensOneIso`,
  `LinearLogic.graphBigParTwoIso`, `LinearLogic.graphBigTensTwoIso`,
  `LinearLogic.graphBigParSuccIso`, `LinearLogic.graphBigTensSuccIso`: canonical labeled graph
  isomorphisms for $n$-ary compositions at arities `0`, `1`, `2`, and `n + 1`.
* `LinearLogic.GraphRule`, `LinearLogic.RuleSystem`, `LinearLogic.GraphRule.dual`: single-premise,
  single-conclusion graph inference rules, rule systems, and involutive rule dualization.
* `LinearLogic.OpenDeriv`, `LinearLogic.OpenDeriv.length`, `LinearLogic.OpenDeriv.AllGraphs`,
  `LinearLogic.OpenDeriv.mono`, `LinearLogic.OpenDeriv.dual`, `LinearLogic.OpenDeriv.isoLeft`,
  `LinearLogic.OpenDeriv.isoRight`, `LinearLogic.OpenDeriv.par`, `LinearLogic.OpenDeriv.tens`,
  `LinearLogic.OpenDeriv.plug`: open-deduction derivation trees, length, universal graph
  predicates, system monotonicity, dualization, and derived context-closure combinators.
* `LinearLogic.OpenDerives`, `LinearLogic.OpenProves`, `LinearLogic.RuleDerivable`,
  `LinearLogic.RuleAdmissible`: propositional derivability, provability, rule derivability, and
  rule admissibility.
* `LinearLogic.ruleAidr`, `LinearLogic.ruleAiur`, `LinearLogic.ruleIdr`, `LinearLogic.ruleIur`,
  `LinearLogic.ruleSsdr`, `LinearLogic.ruleSsur`, `LinearLogic.ruleSwir`, `LinearLogic.rulePdr`,
  `LinearLogic.rulePur`, `LinearLogic.ruleGdr`, `LinearLogic.ruleGur`: canonical deep-inference
  atomic identity/cut, general identity/cut, super-switch, classical switch, prime, and general
  graph rules.
* `LinearLogic.systemGS`, `LinearLogic.systemSGSd`, `LinearLogic.systemSGSu`,
  `LinearLogic.systemSGS`, `LinearLogic.systemGSplus`: cut-free, symmetric, and intermediate
  graphical proof systems.

## Main results

* `LinearLogic.dual_graphBigPar`, `LinearLogic.dual_graphBigTens`, `LinearLogic.dual_graphImp`:
  De Morgan duality identities for $n$-ary parallel/tensor compositions and linear implication.
* `LinearLogic.GraphRule.dual_dual`: involutivity of rule dualization under involutive label
  maps.
* `LinearLogic.OpenDeriv.AllGraphs.premise`, `LinearLogic.OpenDeriv.AllGraphs.conclusion`,
  `LinearLogic.OpenDeriv.AllGraphs.mono`, `LinearLogic.OpenDeriv.length_mono`,
  `LinearLogic.OpenDeriv.length_dual`, `LinearLogic.OpenDeriv.length_isoLeft`,
  `LinearLogic.OpenDeriv.length_isoRight`, `LinearLogic.OpenDeriv.length_par`,
  `LinearLogic.OpenDeriv.length_tens`, `LinearLogic.OpenDeriv.length_plug`: universal-predicate
  and length-preservation theorems for derivation combinators.
* `LinearLogic.OpenDerives.refl`, `LinearLogic.OpenDerives.of_iso`,
  `LinearLogic.OpenDerives.of_step`, `LinearLogic.OpenDerives.trans`,
  `LinearLogic.OpenDerives.mono`, `LinearLogic.OpenDerives.par`, `LinearLogic.OpenDerives.tens`,
  `LinearLogic.OpenDerives.plug`, `LinearLogic.OpenDerives.compose`,
  `LinearLogic.OpenProves.of_iso`, `LinearLogic.OpenProves.mono`,
  `LinearLogic.RuleDerivable.of_mem`, `LinearLogic.RuleAdmissible.of_derivable`,
  `LinearLogic.RuleAdmissible.of_mem`: structural closure of derivability, provability, and
  admissibility.
* `LinearLogic.rulePdr_imp_ruleGdr`, `LinearLogic.rulePur_imp_ruleGur`,
  `LinearLogic.dual_ruleAidr`, `LinearLogic.dual_ruleAiur`, `LinearLogic.dual_ruleIdr`,
  `LinearLogic.dual_ruleIur`, `LinearLogic.dual_ruleSsdr`, `LinearLogic.dual_ruleSsur`,
  `LinearLogic.dual_rulePdr`, `LinearLogic.dual_rulePur`, `LinearLogic.dual_ruleGdr`,
  `LinearLogic.dual_ruleGur`: prime-to-general implications and exact up/down rule dualities.
* `LinearLogic.systemGS_subset_systemSGS`, `LinearLogic.systemSGSu_subset_systemSGS`,
  `LinearLogic.systemGS_subset_systemGSplus`, `LinearLogic.systemGSplus_subset_systemSGS`,
  `LinearLogic.systemSGS_eq_union`: inclusions and union decomposition of `GS`, `GS+`, and `SGS`.

## References

* M. Acclavio, R. Horne, and L. Straßburger, *An Analytic Propositional Proof System on Graphs*,
  Logical Methods in Computer Science **18**(4:1) (2022), `doi:10.46298/lmcs-18(4:1)2022`,
  `arXiv:2012.01102`.
* A. Guglielmi, *A system of interaction and structure*, ACM Transactions on Computational Logic
  **8**(1) (2007), Article 1, `doi:10.1145/1182613.1182614`.
* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.

## Tags

linear logic, open deduction, deep inference, cograph, modular decomposition
-/

public section

universe u

namespace LinearLogic

open SimpleGraph

/-! ### N-ary parallel/tensor operations, linear implication, and structural isomorphisms -/

section NaryConnectives

variable {L : Type u}

/-- The $n$-ary parallel composition (disjoint union) of a finite family of finite
vertex-labeled graphs, defined as modular composition into the edgeless graph `⊥`. -/
@[expose] def graphBigPar {n : ℕ} (F : Fin n → FinVertexLabeledGraph L) :
    FinVertexLabeledGraph L :=
  FinVertexLabeledGraph.compose (⊥ : SimpleGraph (Fin n)) F

/-- Definitional unfolding of `LinearLogic.graphBigPar`. -/
theorem graphBigPar_def {n : ℕ} (F : Fin n → FinVertexLabeledGraph L) :
    graphBigPar F = FinVertexLabeledGraph.compose (⊥ : SimpleGraph (Fin n)) F := rfl

/-- Cardinality of an $n$-ary parallel composition. -/
@[simp] theorem graphBigPar_card {n : ℕ} (F : Fin n → FinVertexLabeledGraph L) :
    (graphBigPar F).card = ∑ i, (F i).card := rfl

/-- The $n$-ary tensor composition (complete join) of a finite family of finite
vertex-labeled graphs, defined as modular composition into the complete graph `⊤`. -/
@[expose] def graphBigTens {n : ℕ} (F : Fin n → FinVertexLabeledGraph L) :
    FinVertexLabeledGraph L :=
  FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin n)) F

/-- Definitional unfolding of `LinearLogic.graphBigTens`. -/
theorem graphBigTens_def {n : ℕ} (F : Fin n → FinVertexLabeledGraph L) :
    graphBigTens F = FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin n)) F := rfl

/-- Cardinality of an $n$-ary tensor composition. -/
@[simp] theorem graphBigTens_card {n : ℕ} (F : Fin n → FinVertexLabeledGraph L) :
    (graphBigTens F).card = ∑ i, (F i).card := rfl

/-- Linear implication `G ⊸ H` on finite vertex-labeled graphs with label map `inv`,
defined as `(G.dual inv).par H`. -/
@[expose] def graphImp (inv : L → L) (G H : FinVertexLabeledGraph L) : FinVertexLabeledGraph L :=
  (G.dual inv).par H

/-- Definitional unfolding of `LinearLogic.graphImp`. -/
theorem graphImp_def (inv : L → L) (G H : FinVertexLabeledGraph L) :
    graphImp inv G H = (G.dual inv).par H := rfl

/-- Cardinality of a linear implication graph. -/
@[simp] theorem graphImp_card (inv : L → L) (G H : FinVertexLabeledGraph L) :
    (graphImp inv G H).card = G.card + H.card := rfl

/-- De Morgan duality for $n$-ary parallel composition. -/
@[simp] theorem dual_graphBigPar {n : ℕ} (inv : L → L) (F : Fin n → FinVertexLabeledGraph L) :
    (graphBigPar F).dual inv = graphBigTens (fun i ↦ (F i).dual inv) := by
  rw [graphBigPar_def, FinVertexLabeledGraph.dual_compose, compl_bot]
  rfl

/-- De Morgan duality for $n$-ary tensor composition. -/
@[simp] theorem dual_graphBigTens {n : ℕ} (inv : L → L) (F : Fin n → FinVertexLabeledGraph L) :
    (graphBigTens F).dual inv = graphBigPar (fun i ↦ (F i).dual inv) := by
  rw [graphBigTens_def, FinVertexLabeledGraph.dual_compose, compl_top]
  rfl

/-- Dualizing a linear implication with an involutive label map yields `G.tens (H.dual inv)`. -/
@[simp] theorem dual_graphImp {inv : L → L} (hinv : Function.Involutive inv)
    (G H : FinVertexLabeledGraph L) :
    (graphImp inv G H).dual inv = G.tens (H.dual inv) := by
  rw [graphImp_def, FinVertexLabeledGraph.dual_par, FinVertexLabeledGraph.dual_dual hinv]

/-- Canonical isomorphism between a `0`-ary parallel composition and the empty graph. -/
@[expose] def graphBigParZeroIso (F : Fin 0 → FinVertexLabeledGraph L) :
    (graphBigPar F).Iso .empty :=
  let h0 : (graphBigPar F).card = 0 := Fin.sum_univ_zero (fun i ↦ (F i).card)
  LabeledGraph.Iso.ofEquiv (finCongr h0)
    (fun {u _} ↦ Fin.elim0 (finCongr h0 u)) (fun u ↦ Fin.elim0 (finCongr h0 u))

/-- Canonical isomorphism between a `0`-ary tensor composition and the empty graph. -/
@[expose] def graphBigTensZeroIso (F : Fin 0 → FinVertexLabeledGraph L) :
    (graphBigTens F).Iso .empty :=
  let h0 : (graphBigTens F).card = 0 := Fin.sum_univ_zero (fun i ↦ (F i).card)
  LabeledGraph.Iso.ofEquiv (finCongr h0)
    (fun {u _} ↦ Fin.elim0 (finCongr h0 u)) (fun u ↦ Fin.elim0 (finCongr h0 u))

/-- Canonical isomorphism between a `1`-ary parallel composition and its sole factor. -/
@[expose] def graphBigParOneIso (F : Fin 1 → FinVertexLabeledGraph L) : (graphBigPar F).Iso (F 0) :=
  (FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin 1)) F).trans <|
    LabeledGraph.Iso.ofEquiv
      { toFun := fun x ↦ (Fin.eq_zero x.1) ▸ x.2
        invFun := fun v ↦ ⟨0, v⟩
        left_inv := fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl
        right_inv := fun _ ↦ rfl }
      (fun {x y} ↦ by
        rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
        obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
        simp)
      (fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl)

/-- Canonical isomorphism between a `1`-ary tensor composition and its sole factor. -/
@[expose] def graphBigTensOneIso (F : Fin 1 → FinVertexLabeledGraph L) :
    (graphBigTens F).Iso (F 0) :=
  (FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin 1)) F).trans <|
    LabeledGraph.Iso.ofEquiv
      { toFun := fun x ↦ (Fin.eq_zero x.1) ▸ x.2
        invFun := fun v ↦ ⟨0, v⟩
        left_inv := fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl
        right_inv := fun _ ↦ rfl }
      (fun {x y} ↦ by
        rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
        obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
        simp)
      (fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl)

/-- Canonical isomorphism between a `2`-ary parallel composition and `(F 0).par (F 1)`. -/
@[expose] def graphBigParTwoIso (F : Fin 2 → FinVertexLabeledGraph L) :
    (graphBigPar F).Iso ((F 0).par (F 1)) :=
  let e : ((i : Fin 2) × Fin (F i).card) ≃ (Fin (F 0).card ⊕ Fin (F 1).card) :=
    { toFun := fun | ⟨⟨0, _⟩, u⟩ => Sum.inl u | ⟨⟨1, _⟩, v⟩ => Sum.inr v
      invFun := fun | Sum.inl u => ⟨0, u⟩ | Sum.inr v => ⟨1, v⟩
      left_inv := fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl }
  (FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin 2)) F).trans <|
    (LabeledGraph.Iso.ofEquiv e
      (fun {x y} ↦ by
        rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩ <;> rcases y with ⟨⟨_ | _ | _, hj⟩, v⟩ <;>
          try omega
        all_goals simp [LabeledGraph.par_graph, e])
      (fun x ↦ by rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩; exacts [rfl, rfl, by omega])).trans
      (FinVertexLabeledGraph.parIso (F 0) (F 1)).symm

/-- Canonical isomorphism between a `2`-ary tensor composition and `(F 0).tens (F 1)`. -/
@[expose] def graphBigTensTwoIso (F : Fin 2 → FinVertexLabeledGraph L) :
    (graphBigTens F).Iso ((F 0).tens (F 1)) :=
  let e : ((i : Fin 2) × Fin (F i).card) ≃ (Fin (F 0).card ⊕ Fin (F 1).card) :=
    { toFun := fun | ⟨⟨0, _⟩, u⟩ => Sum.inl u | ⟨⟨1, _⟩, v⟩ => Sum.inr v
      invFun := fun | Sum.inl u => ⟨0, u⟩ | Sum.inr v => ⟨1, v⟩
      left_inv := fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl }
  (FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin 2)) F).trans <|
    (LabeledGraph.Iso.ofEquiv e
      (fun {x y} ↦ by
        rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩ <;> rcases y with ⟨⟨_ | _ | _, hj⟩, v⟩ <;>
          try omega
        all_goals simp [LabeledGraph.tens_graph, e])
      (fun x ↦ by rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩; exacts [rfl, rfl, by omega])).trans
      (FinVertexLabeledGraph.tensIso (F 0) (F 1)).symm

/-- Canonical isomorphism splitting off the leading factor of an `(n + 1)`-ary parallel
composition. -/
@[expose] def graphBigParSuccIso {n : ℕ} (F : Fin (n + 1) → FinVertexLabeledGraph L) :
    (graphBigPar F).Iso ((F 0).par (graphBigPar (fun i ↦ F i.succ))) :=
  let e : ((i : Fin (n + 1)) × Fin (F i).card) ≃
      (Fin (F 0).card ⊕ ((i : Fin n) × Fin (F i.succ).card)) :=
    { toFun := fun x ↦ Fin.cases (fun u ↦ Sum.inl u) (fun i u ↦ Sum.inr ⟨i, u⟩) x.1 x.2
      invFun := fun | Sum.inl u => ⟨0, u⟩ | Sum.inr ⟨i, u⟩ => ⟨i.succ, u⟩
      left_inv := fun ⟨k, u⟩ ↦ by
        induction k using Fin.cases with
        | zero => rfl
        | succ _ => rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl }
  (FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin (n + 1))) F).trans <|
    (LabeledGraph.Iso.ofEquiv e
      (fun {x y} ↦ by
        rcases x with ⟨k₁, u₁⟩; rcases y with ⟨k₂, u₂⟩
        induction k₁ using Fin.cases with
        | zero =>
          induction k₂ using Fin.cases with
          | zero => simp [e, LabeledGraph.par_graph]
          | succ j =>
            simp [e, LabeledGraph.par_graph, (Fin.succ_ne_zero j).symm]
        | succ i =>
          induction k₂ using Fin.cases with
          | zero => simp [e, LabeledGraph.par_graph, Fin.succ_ne_zero]
          | succ j =>
            rcases eq_or_ne i j with rfl | hij
            · simp [e, LabeledGraph.par_graph]
            · simp [e, LabeledGraph.par_graph, hij, (Fin.succ_injective n).ne hij])
      (fun ⟨k, u⟩ ↦ by induction k using Fin.cases <;> rfl)).trans <|
      (LabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _)
        (FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin n)) (fun i ↦ F i.succ)).symm).trans
        (FinVertexLabeledGraph.parIso (F 0) (graphBigPar (fun i ↦ F i.succ))).symm

/-- Canonical isomorphism splitting off the leading factor of an `(n + 1)`-ary tensor
composition. -/
@[expose] def graphBigTensSuccIso {n : ℕ} (F : Fin (n + 1) → FinVertexLabeledGraph L) :
    (graphBigTens F).Iso ((F 0).tens (graphBigTens (fun i ↦ F i.succ))) :=
  let e : ((i : Fin (n + 1)) × Fin (F i).card) ≃
      (Fin (F 0).card ⊕ ((i : Fin n) × Fin (F i.succ).card)) :=
    { toFun := fun x ↦ Fin.cases (fun u ↦ Sum.inl u) (fun i u ↦ Sum.inr ⟨i, u⟩) x.1 x.2
      invFun := fun | Sum.inl u => ⟨0, u⟩ | Sum.inr ⟨i, u⟩ => ⟨i.succ, u⟩
      left_inv := fun ⟨k, u⟩ ↦ by
        induction k using Fin.cases with
        | zero => rfl
        | succ _ => rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl }
  (FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin (n + 1))) F).trans <|
    (LabeledGraph.Iso.ofEquiv e
      (fun {x y} ↦ by
        rcases x with ⟨k₁, u₁⟩; rcases y with ⟨k₂, u₂⟩
        induction k₁ using Fin.cases with
        | zero =>
          induction k₂ using Fin.cases with
          | zero => simp [e, LabeledGraph.tens_graph]
          | succ j =>
            simp [e, LabeledGraph.tens_graph, (Fin.succ_ne_zero j).symm]
        | succ i =>
          induction k₂ using Fin.cases with
          | zero => simp [e, LabeledGraph.tens_graph, Fin.succ_ne_zero]
          | succ j =>
            rcases eq_or_ne i j with rfl | hij
            · simp [e, LabeledGraph.tens_graph]
            · simp [e, LabeledGraph.tens_graph, hij, (Fin.succ_injective n).ne hij])
      (fun ⟨k, u⟩ ↦ by induction k using Fin.cases <;> rfl)).trans <|
      (LabeledGraph.Iso.tensCongr (LabeledGraph.Iso.refl _)
        (FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin n)) (fun i ↦ F i.succ)).symm).trans
        (FinVertexLabeledGraph.tensIso (F 0) (graphBigTens (fun i ↦ F i.succ))).symm

end NaryConnectives

/-! ### Inference rules, rule systems, and rule duality -/

section Rules

variable {L : Type u}

/-- A single-premise, single-conclusion inference rule on finite vertex-labeled graphs. -/
abbrev GraphRule (L : Type u) := FinVertexLabeledGraph L → FinVertexLabeledGraph L → Prop

/-- A graphical proof system, represented as a set of inference rules. -/
abbrev RuleSystem (L : Type u) := Set (GraphRule L)

/-- The dual (co-rule) of an inference rule `r` with respect to label map `inv`, reversing premise
and conclusion and dualizing both graphs. -/
@[expose] def GraphRule.dual (inv : L → L) (r : GraphRule L) : GraphRule L :=
  fun G H ↦ r (H.dual inv) (G.dual inv)

/-- Definitional unfolding of `LinearLogic.GraphRule.dual`. -/
theorem graphRule_dual_def (inv : L → L) (r : GraphRule L) :
    r.dual inv = fun G H ↦ r (H.dual inv) (G.dual inv) := rfl

/-- Characterization of rule dualization on a premise/conclusion pair. -/
@[simp, grind =] theorem graphRule_dual_iff (inv : L → L) (r : GraphRule L)
    (G H : FinVertexLabeledGraph L) :
    r.dual inv G H ↔ r (H.dual inv) (G.dual inv) := Iff.rfl

/-- Rule dualization is involutive whenever the label map `inv` is involutive. -/
theorem GraphRule.dual_dual {inv : L → L} (hinv : Function.Involutive inv) (r : GraphRule L) :
    (r.dual inv).dual inv = r := by
  funext G H
  rw [graphRule_dual_def, graphRule_dual_def]
  dsimp only
  rw [FinVertexLabeledGraph.dual_dual hinv, FinVertexLabeledGraph.dual_dual hinv]

end Rules

/-! ### Open-deduction derivations and derived context operations -/

section OpenDeduction

variable {L : Type u}

/-- An open-deduction derivation from premise `G` to conclusion `H` in a graphical rule system `S`,
closed under identities, graph isomorphisms, rule instances, sequential composition, and modular
composition into any quotient graph `Q`. -/
inductive OpenDeriv {L : Type u} (S : RuleSystem L) :
    FinVertexLabeledGraph L → FinVertexLabeledGraph L → Type (u + 1)
  | id (G : FinVertexLabeledGraph L) : OpenDeriv S G G
  | iso {G H : FinVertexLabeledGraph L} (e : G.Iso H) : OpenDeriv S G H
  | step {G H : FinVertexLabeledGraph L} (r : GraphRule L) (hr : r ∈ S)
      (h : r G H) : OpenDeriv S G H
  | comp {G H K : FinVertexLabeledGraph L}
      (d₁ : OpenDeriv S G H) (d₂ : OpenDeriv S H K) : OpenDeriv S G K
  | compose {n : ℕ} (Q : SimpleGraph (Fin n))
      {G H : Fin n → FinVertexLabeledGraph L}
      (d : ∀ i : Fin n, OpenDeriv S (G i) (H i)) :
      OpenDeriv S (FinVertexLabeledGraph.compose Q G)
        (FinVertexLabeledGraph.compose Q H)

/-- The number of inference rule steps in an open-deduction derivation. -/
@[expose] def OpenDeriv.length {S : RuleSystem L} {G H : FinVertexLabeledGraph L} :
    OpenDeriv S G H → ℕ
  | .id _ => 0
  | .iso _ => 0
  | .step _ _ _ => 1
  | .comp d₁ d₂ => d₁.length + d₂.length
  | .compose _ d => ∑ i, (d i).length

/-- The identity derivation has length `0`. -/
@[simp] theorem OpenDeriv.length_id (S : RuleSystem L) (G : FinVertexLabeledGraph L) :
    (OpenDeriv.id (S := S) G).length = 0 := rfl

/-- An isomorphism step has length `0`. -/
@[simp] theorem OpenDeriv.length_iso (S : RuleSystem L) {G H : FinVertexLabeledGraph L}
    (e : G.Iso H) : (OpenDeriv.iso (S := S) e).length = 0 := rfl

/-- A single inference rule step has length `1`. -/
@[simp] theorem OpenDeriv.length_step {S : RuleSystem L} {G H : FinVertexLabeledGraph L}
    (r : GraphRule L) (hr : r ∈ S) (h : r G H) :
    (OpenDeriv.step r hr h).length = 1 := rfl

/-- Sequential composition adds derivation lengths. -/
@[simp] theorem OpenDeriv.length_comp {S : RuleSystem L} {G H K : FinVertexLabeledGraph L}
    (d₁ : OpenDeriv S G H) (d₂ : OpenDeriv S H K) :
    (d₁.comp d₂).length = d₁.length + d₂.length := rfl

/-- Modular composition sums fiber derivation lengths. -/
@[simp] theorem OpenDeriv.length_compose {S : RuleSystem L} {n : ℕ} (Q : SimpleGraph (Fin n))
    {G H : Fin n → FinVertexLabeledGraph L} (d : ∀ i : Fin n, OpenDeriv S (G i) (H i)) :
    (OpenDeriv.compose Q d).length = ∑ i, (d i).length := rfl

/-- Universal graph predicate on an open-deduction derivation: `d.AllGraphs P` asserts that `P`
holds of every premise, conclusion, and intermediate graph occurring in the derivation tree. -/
@[expose] def OpenDeriv.AllGraphs {S : RuleSystem L} (P : FinVertexLabeledGraph L → Prop) :
    {G H : FinVertexLabeledGraph L} → OpenDeriv S G H → Prop
  | _, _, .id G => P G
  | G, H, .iso _ => P G ∧ P H
  | G, H, .step _ _ _ => P G ∧ P H
  | _, _, .comp d₁ d₂ => d₁.AllGraphs P ∧ d₂.AllGraphs P
  | _, _, .compose Q (G := G) (H := H) d =>
      P (FinVertexLabeledGraph.compose Q G) ∧ P (FinVertexLabeledGraph.compose Q H) ∧
        ∀ i, (d i).AllGraphs P

/-- Reduction of `OpenDeriv.AllGraphs` on an identity derivation. -/
@[simp] theorem OpenDeriv.allGraphs_id {S : RuleSystem L} (P : FinVertexLabeledGraph L → Prop)
    (G : FinVertexLabeledGraph L) :
    (OpenDeriv.id (S := S) G).AllGraphs P ↔ P G := Iff.rfl

/-- Reduction of `OpenDeriv.AllGraphs` on an isomorphism step. -/
@[simp] theorem OpenDeriv.allGraphs_iso {S : RuleSystem L} (P : FinVertexLabeledGraph L → Prop)
    {G H : FinVertexLabeledGraph L} (e : G.Iso H) :
    (OpenDeriv.iso (S := S) e).AllGraphs P ↔ P G ∧ P H := Iff.rfl

/-- Reduction of `OpenDeriv.AllGraphs` on a single rule step. -/
@[simp] theorem OpenDeriv.allGraphs_step {S : RuleSystem L} (P : FinVertexLabeledGraph L → Prop)
    {G H : FinVertexLabeledGraph L} (r : GraphRule L) (hr : r ∈ S) (h : r G H) :
    (OpenDeriv.step r hr h).AllGraphs P ↔ P G ∧ P H := Iff.rfl

/-- Reduction of `OpenDeriv.AllGraphs` on sequential composition. -/
@[simp] theorem OpenDeriv.allGraphs_comp {S : RuleSystem L} (P : FinVertexLabeledGraph L → Prop)
    {G H K : FinVertexLabeledGraph L} (d₁ : OpenDeriv S G H) (d₂ : OpenDeriv S H K) :
    (d₁.comp d₂).AllGraphs P ↔ d₁.AllGraphs P ∧ d₂.AllGraphs P := Iff.rfl

/-- Reduction of `OpenDeriv.AllGraphs` on modular composition. -/
@[simp] theorem OpenDeriv.allGraphs_compose {S : RuleSystem L}
    (P : FinVertexLabeledGraph L → Prop) {n : ℕ} (Q : SimpleGraph (Fin n))
    {G H : Fin n → FinVertexLabeledGraph L} (d : ∀ i : Fin n, OpenDeriv S (G i) (H i)) :
    (OpenDeriv.compose Q d).AllGraphs P ↔
      P (FinVertexLabeledGraph.compose Q G) ∧ P (FinVertexLabeledGraph.compose Q H) ∧
        ∀ i, (d i).AllGraphs P := Iff.rfl

/-- If `d.AllGraphs P` holds, then `P` holds for the premise of `d`. -/
theorem OpenDeriv.AllGraphs.premise {S : RuleSystem L} {P : FinVertexLabeledGraph L → Prop}
    {G H : FinVertexLabeledGraph L} {d : OpenDeriv S G H} (h : d.AllGraphs P) : P G := by
  induction d with
  | id _ => exact h
  | iso _ => exact h.1
  | step _ _ _ => exact h.1
  | comp _ _ ih₁ _ => exact ih₁ h.1
  | compose _ _ _ => exact h.1

/-- If `d.AllGraphs P` holds, then `P` holds for the conclusion of `d`. -/
theorem OpenDeriv.AllGraphs.conclusion {S : RuleSystem L} {P : FinVertexLabeledGraph L → Prop}
    {G H : FinVertexLabeledGraph L} {d : OpenDeriv S G H} (h : d.AllGraphs P) : P H := by
  induction d with
  | id _ => exact h
  | iso _ => exact h.2
  | step _ _ _ => exact h.2
  | comp _ _ _ ih₂ => exact ih₂ h.2
  | compose _ _ _ => exact h.2.1

/-- Monotonicity of `OpenDeriv.AllGraphs` in the graph predicate. -/
theorem OpenDeriv.AllGraphs.mono {S : RuleSystem L} {P Q : FinVertexLabeledGraph L → Prop}
    (hPQ : ∀ A, P A → Q A) {G H : FinVertexLabeledGraph L} {d : OpenDeriv S G H}
    (h : d.AllGraphs P) : d.AllGraphs Q := by
  induction d with
  | id G => exact hPQ G h
  | iso _ => exact ⟨hPQ _ h.1, hPQ _ h.2⟩
  | step _ _ _ => exact ⟨hPQ _ h.1, hPQ _ h.2⟩
  | comp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | compose _ _ ih => exact ⟨hPQ _ h.1, hPQ _ h.2.1, fun i ↦ ih i (h.2.2 i)⟩

/-- Monotonicity of open-deduction derivations with respect to system inclusion `S₁ ⊆ S₂`. -/
@[expose] def OpenDeriv.mono {S₁ S₂ : RuleSystem L} (hsub : S₁ ⊆ S₂) :
    {G H : FinVertexLabeledGraph L} → OpenDeriv S₁ G H → OpenDeriv S₂ G H
  | _, _, .id G => .id G
  | _, _, .iso e => .iso e
  | _, _, .step r hr h => .step r (hsub hr) h
  | _, _, .comp d₁ d₂ => .comp (d₁.mono hsub) (d₂.mono hsub)
  | _, _, .compose Q d => .compose Q (fun i ↦ (d i).mono hsub)

/-- System inclusion preserves derivation length. -/
@[simp] theorem OpenDeriv.length_mono {S₁ S₂ : RuleSystem L} (hsub : S₁ ⊆ S₂)
    {G H : FinVertexLabeledGraph L} (d : OpenDeriv S₁ G H) :
    (d.mono hsub).length = d.length := by
  induction d with
  | id _ => rfl
  | iso _ => rfl
  | step _ _ _ => rfl
  | comp _ _ ih₁ ih₂ => simp [mono, ih₁, ih₂]
  | compose _ _ ih => simp [mono, ih]

/-- System inclusion preserves `OpenDeriv.AllGraphs`. -/
@[simp] theorem OpenDeriv.allGraphs_mono {S₁ S₂ : RuleSystem L} (hsub : S₁ ⊆ S₂)
    (P : FinVertexLabeledGraph L → Prop) {G H : FinVertexLabeledGraph L} (d : OpenDeriv S₁ G H) :
    (d.mono hsub).AllGraphs P ↔ d.AllGraphs P := by
  induction d with
  | id _ => rfl
  | iso _ => rfl
  | step _ _ _ => rfl
  | comp _ _ ih₁ ih₂ => simp [mono, ih₁, ih₂]
  | compose _ _ ih => simp [mono, ih]

/-- Dualizing an open-deduction derivation in `S` yields a derivation of the same length in the
dualized rule system `GraphRule.dual inv '' S` with reversed premise and conclusion. -/
@[expose] def OpenDeriv.dual {S : RuleSystem L} {inv : L → L} (hinv : Function.Involutive inv) :
    {G H : FinVertexLabeledGraph L} → OpenDeriv S G H →
      OpenDeriv (GraphRule.dual inv '' S) (H.dual inv) (G.dual inv)
  | _, _, .id G => .id (G.dual inv)
  | _, _, .iso e => .iso (FinVertexLabeledGraph.Iso.dual inv e).symm
  | _, _, .step r hr h =>
      .step (r.dual inv) ⟨r, hr, rfl⟩
        (by simpa only [graphRule_dual_iff, FinVertexLabeledGraph.dual_dual hinv] using h)
  | _, _, .comp d₁ d₂ => .comp (d₂.dual hinv) (d₁.dual hinv)
  | _, _, .compose Q d =>
      (FinVertexLabeledGraph.dual_compose inv Q _).symm ▸
        (FinVertexLabeledGraph.dual_compose inv Q _).symm ▸
          OpenDeriv.compose Qᶜ (fun i ↦ (d i).dual hinv)

/-- Derivation dualization preserves derivation length. -/
@[simp] theorem OpenDeriv.length_dual {S : RuleSystem L} {inv : L → L}
    (hinv : Function.Involutive inv) {G H : FinVertexLabeledGraph L} (d : OpenDeriv S G H) :
    (d.dual hinv).length = d.length := by
  induction d with
  | id _ => rfl
  | iso _ => rfl
  | step _ _ _ => rfl
  | comp _ _ ih₁ ih₂ => simp [dual, ih₁, ih₂, Nat.add_comm]
  | compose Q f ih =>
    dsimp only [dual]
    have hlen : ∀ {A B A' B' : FinVertexLabeledGraph L} (hA : A = A') (hB : B = B')
        (d' : OpenDeriv (GraphRule.dual inv '' S) A B),
        (hA ▸ hB ▸ d' : OpenDeriv (GraphRule.dual inv '' S) A' B').length = d'.length := by
      rintro _ _ _ _ rfl rfl _; rfl
    rw [hlen]
    simp [ih]

/-- Pre-compose a derivation with a labeled graph isomorphism on the premise. -/
@[expose] def OpenDeriv.isoLeft {S : RuleSystem L} {G' G H : FinVertexLabeledGraph L}
    (e : G'.Iso G) (d : OpenDeriv S G H) : OpenDeriv S G' H :=
  .comp (.iso e) d

/-- Pre-composition with an isomorphism preserves derivation length. -/
@[simp] theorem OpenDeriv.length_isoLeft {S : RuleSystem L} {G' G H : FinVertexLabeledGraph L}
    (e : G'.Iso G) (d : OpenDeriv S G H) : (d.isoLeft e).length = d.length := by
  simp [isoLeft]

/-- Post-compose a derivation with a labeled graph isomorphism on the conclusion. -/
@[expose] def OpenDeriv.isoRight {S : RuleSystem L} {G H H' : FinVertexLabeledGraph L}
    (d : OpenDeriv S G H) (e : H.Iso H') : OpenDeriv S G H' :=
  .comp d (.iso e)

/-- Post-composition with an isomorphism preserves derivation length. -/
@[simp] theorem OpenDeriv.length_isoRight {S : RuleSystem L} {G H H' : FinVertexLabeledGraph L}
    (d : OpenDeriv S G H) (e : H.Iso H') : (d.isoRight e).length = d.length := by
  simp [isoRight]

/-- Parallel composition of two open-deduction derivations, built via `compose ⊥` and
`graphBigParTwoIso`. -/
@[expose] def OpenDeriv.par {S : RuleSystem L} {G₁ H₁ G₂ H₂ : FinVertexLabeledGraph L}
    (d₁ : OpenDeriv S G₁ H₁) (d₂ : OpenDeriv S G₂ H₂) :
    OpenDeriv S (G₁.par G₂) (H₁.par H₂) :=
  let F : Fin 2 → FinVertexLabeledGraph L | ⟨0, _⟩ => G₁ | ⟨1, _⟩ => G₂
  let F' : Fin 2 → FinVertexLabeledGraph L | ⟨0, _⟩ => H₁ | ⟨1, _⟩ => H₂
  let fam : ∀ i : Fin 2, OpenDeriv S (F i) (F' i) | ⟨0, _⟩ => d₁ | ⟨1, _⟩ => d₂
  ((OpenDeriv.compose (⊥ : SimpleGraph (Fin 2)) fam).isoLeft
    (graphBigParTwoIso F).symm).isoRight (graphBigParTwoIso F')

/-- Parallel composition adds derivation lengths. -/
@[simp] theorem OpenDeriv.length_par {S : RuleSystem L} {G₁ H₁ G₂ H₂ : FinVertexLabeledGraph L}
    (d₁ : OpenDeriv S G₁ H₁) (d₂ : OpenDeriv S G₂ H₂) :
    (d₁.par d₂).length = d₁.length + d₂.length := by
  dsimp only [OpenDeriv.par, OpenDeriv.isoRight, OpenDeriv.isoLeft, OpenDeriv.length]
  rw [Fin.sum_univ_two]
  change 0 + (d₁.length + d₂.length) + 0 = d₁.length + d₂.length
  omega

/-- Tensor composition of two open-deduction derivations, built via `compose ⊤` and
`graphBigTensTwoIso`. -/
@[expose] def OpenDeriv.tens {S : RuleSystem L} {G₁ H₁ G₂ H₂ : FinVertexLabeledGraph L}
    (d₁ : OpenDeriv S G₁ H₁) (d₂ : OpenDeriv S G₂ H₂) :
    OpenDeriv S (G₁.tens G₂) (H₁.tens H₂) :=
  let F : Fin 2 → FinVertexLabeledGraph L | ⟨0, _⟩ => G₁ | ⟨1, _⟩ => G₂
  let F' : Fin 2 → FinVertexLabeledGraph L | ⟨0, _⟩ => H₁ | ⟨1, _⟩ => H₂
  let fam : ∀ i : Fin 2, OpenDeriv S (F i) (F' i) | ⟨0, _⟩ => d₁ | ⟨1, _⟩ => d₂
  ((OpenDeriv.compose (⊤ : SimpleGraph (Fin 2)) fam).isoLeft
    (graphBigTensTwoIso F).symm).isoRight (graphBigTensTwoIso F')

/-- Tensor composition adds derivation lengths. -/
@[simp] theorem OpenDeriv.length_tens {S : RuleSystem L} {G₁ H₁ G₂ H₂ : FinVertexLabeledGraph L}
    (d₁ : OpenDeriv S G₁ H₁) (d₂ : OpenDeriv S G₂ H₂) :
    (d₁.tens d₂).length = d₁.length + d₂.length := by
  dsimp only [OpenDeriv.tens, OpenDeriv.isoRight, OpenDeriv.isoLeft, OpenDeriv.length]
  rw [Fin.sum_univ_two]
  change 0 + (d₁.length + d₂.length) + 0 = d₁.length + d₂.length
  omega

/-- Context plugging of an open-deduction derivation `d : OpenDeriv S G H` into a context `C`
along attachment set `R`, built via modular composition into the `(C.card + 1)`-vertex context
graph and preserving derivation length. -/
@[expose] def OpenDeriv.plug {S : RuleSystem L} (C : FinVertexLabeledGraph L)
    (R : Set (Fin C.card)) {G H : FinVertexLabeledGraph L} (d : OpenDeriv S G H) :
    OpenDeriv S (C.plug R G) (C.plug R H) :=
  let Q : SimpleGraph (Fin (C.card + 1)) :=
    { Adj
        | ⟨0, _⟩, ⟨0, _⟩ => False
        | ⟨0, _⟩, ⟨j + 1, hj⟩ => ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ∈ R
        | ⟨i + 1, hi⟩, ⟨0, _⟩ => ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ∈ R
        | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
            C.graph.Adj ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      symm.symm
        | ⟨0, _⟩, ⟨0, _⟩, h => h
        | ⟨0, _⟩, ⟨_ + 1, _⟩, h => h
        | ⟨_ + 1, _⟩, ⟨0, _⟩, h => h
        | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, h => C.graph.adj_symm h
      loopless.irrefl
        | ⟨0, _⟩, h => h
        | ⟨_ + 1, _⟩, h => C.graph.loopless.irrefl _ h }
  let fam (X : FinVertexLabeledGraph L) : Fin (C.card + 1) → FinVertexLabeledGraph L
    | ⟨0, _⟩ => X
    | ⟨k + 1, hk⟩ => .single (C.label ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
  let iso (X : FinVertexLabeledGraph L) :
      (FinVertexLabeledGraph.compose Q (fam X)).Iso (C.plug R X) :=
    let e : ((k : Fin (C.card + 1)) × Fin (fam X k).card) ≃ (Fin C.card ⊕ Fin X.card) :=
      { toFun
          | ⟨⟨0, _⟩, u⟩ => Sum.inr u
          | ⟨⟨v + 1, hv⟩, _⟩ => Sum.inl ⟨v, Nat.lt_of_succ_lt_succ hv⟩
        invFun
          | Sum.inl v => ⟨v.succ, (0 : Fin 1)⟩
          | Sum.inr u => ⟨0, u⟩
        left_inv
          | ⟨⟨0, _⟩, _⟩ => rfl
          | ⟨⟨_ + 1, _⟩, u⟩ => Sigma.ext rfl (heq_of_eq (Subsingleton.elim (0 : Fin 1) u))
        right_inv
          | Sum.inl _ => rfl
          | Sum.inr _ => rfl }
    (FinVertexLabeledGraph.composeIso Q (fam X)).trans <|
      (LabeledGraph.Iso.ofEquiv e
        (fun {x y} ↦ by
          rcases x with ⟨⟨_ | u, hu⟩, u₁⟩ <;> rcases y with ⟨⟨_ | v, hv⟩, u₂⟩
          · dsimp only [e, fam, LabeledGraph.compose_graph]
            rw [subst_adj_mk_same]; rfl
          · have hne : (⟨0, hu⟩ : Fin (C.card + 1)) ≠ ⟨v + 1, hv⟩ := by simp
            dsimp only [e, fam, LabeledGraph.compose_graph]
            rw [subst_adj_mk_of_ne hne]; rfl
          · have hne : (⟨u + 1, hu⟩ : Fin (C.card + 1)) ≠ ⟨0, hv⟩ := by simp
            dsimp only [e, fam, LabeledGraph.compose_graph]
            rw [subst_adj_mk_of_ne hne]; rfl
          · rcases eq_or_ne u v with rfl | huv
            · dsimp only [e, fam, LabeledGraph.compose_graph]
              rw [subst_adj_mk_same]
              simp only [FinVertexLabeledGraph.single_card, Fin.isValue, Equiv.coe_fn_mk,
                SimpleGraph.irrefl, FinVertexLabeledGraph.single_graph, false_iff]
              exact fun h ↦ h.ne (Subsingleton.elim _ _)
            · have hne : (⟨u + 1, hu⟩ : Fin (C.card + 1)) ≠ ⟨v + 1, hv⟩ := by
                intro h; exact huv (Nat.succ.inj (Fin.mk.inj h))
              dsimp only [e, fam, LabeledGraph.compose_graph]
              rw [subst_adj_mk_of_ne hne]; rfl)
        (fun x ↦ by rcases x with ⟨⟨_ | _, _⟩, _⟩ <;> rfl)).trans
        (FinVertexLabeledGraph.plugIso C R X).symm
  let dFam : ∀ k : Fin (C.card + 1), OpenDeriv S (fam G k) (fam H k)
    | ⟨0, _⟩ => d
    | ⟨k + 1, hk⟩ => OpenDeriv.id (.single (C.label ⟨k, Nat.lt_of_succ_lt_succ hk⟩))
  ((OpenDeriv.compose Q dFam).isoLeft (iso G).symm).isoRight (iso H)

/-- Context plugging preserves derivation length. -/
@[simp] theorem OpenDeriv.length_plug {S : RuleSystem L} (C : FinVertexLabeledGraph L)
    (R : Set (Fin C.card)) {G H : FinVertexLabeledGraph L} (d : OpenDeriv S G H) :
    (d.plug C R).length = d.length := by
  dsimp only [OpenDeriv.plug, OpenDeriv.isoRight, OpenDeriv.isoLeft, OpenDeriv.length]
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ, Fin.eta, length_id, Finset.sum_const_zero, add_zero, zero_add]
  rfl

/-- Propositional open-deduction derivability of `H` from `G` in rule system `S`. -/
@[expose] def OpenDerives (S : RuleSystem L) (G H : FinVertexLabeledGraph L) : Prop :=
  Nonempty (OpenDeriv S G H)

/-- Definitional unfolding of `LinearLogic.OpenDerives`. -/
theorem openDerives_def (S : RuleSystem L) (G H : FinVertexLabeledGraph L) :
    OpenDerives S G H = Nonempty (OpenDeriv S G H) := rfl

/-- Propositional open-deduction derivability characterization. -/
@[grind =] theorem openDerives_iff {S : RuleSystem L} {G H : FinVertexLabeledGraph L} :
    OpenDerives S G H ↔ Nonempty (OpenDeriv S G H) := Iff.rfl

/-- Propositional open-deduction provability of `G` in rule system `S` (derivability from the
empty graph). -/
@[expose] def OpenProves (S : RuleSystem L) (G : FinVertexLabeledGraph L) : Prop :=
  OpenDerives S .empty G

/-- Definitional unfolding of `LinearLogic.OpenProves`. -/
theorem openProves_def (S : RuleSystem L) (G : FinVertexLabeledGraph L) :
    OpenProves S G = OpenDerives S .empty G := rfl

/-- Propositional open-deduction provability characterization. -/
@[grind =] theorem openProves_iff {S : RuleSystem L} {G : FinVertexLabeledGraph L} :
    OpenProves S G ↔ OpenDerives S .empty G := Iff.rfl

/-- A rule `r` is *derivable* in `S` if every instance `r G H` admits an open-deduction
derivation from `G` to `H` in `S`. -/
@[expose] def RuleDerivable (S : RuleSystem L) (r : GraphRule L) : Prop :=
  ∀ G H, r G H → OpenDerives S G H

/-- Definitional unfolding of `LinearLogic.RuleDerivable`. -/
theorem ruleDerivable_def (S : RuleSystem L) (r : GraphRule L) :
    RuleDerivable S r = (∀ G H, r G H → OpenDerives S G H) := rfl

/-- Characterization of rule derivability in `S`. -/
@[grind =] theorem ruleDerivable_iff {S : RuleSystem L} {r : GraphRule L} :
    RuleDerivable S r ↔ ∀ G H, r G H → OpenDerives S G H := Iff.rfl

/-- A rule `r` is *admissible* in `S` if whenever `r G H` holds and `G` is provable in `S`,
then `H` is also provable in `S`. -/
@[expose] def RuleAdmissible (S : RuleSystem L) (r : GraphRule L) : Prop :=
  ∀ G H, r G H → OpenProves S G → OpenProves S H

/-- Definitional unfolding of `LinearLogic.RuleAdmissible`. -/
theorem ruleAdmissible_def (S : RuleSystem L) (r : GraphRule L) :
    RuleAdmissible S r = (∀ G H, r G H → OpenProves S G → OpenProves S H) := rfl

/-- Characterization of rule admissibility in `S`. -/
@[grind =] theorem ruleAdmissible_iff {S : RuleSystem L} {r : GraphRule L} :
    RuleAdmissible S r ↔ ∀ G H, r G H → OpenProves S G → OpenProves S H := Iff.rfl

/-- Reflexivity of propositional open-deduction derivability. -/
theorem OpenDerives.refl (S : RuleSystem L) (G : FinVertexLabeledGraph L) :
    OpenDerives S G G := ⟨.id G⟩

/-- Any labeled graph isomorphism yields a propositional open-deduction derivation. -/
theorem OpenDerives.of_iso {S : RuleSystem L} {G H : FinVertexLabeledGraph L} (e : G.Iso H) :
    OpenDerives S G H := ⟨.iso e⟩

/-- Any single rule step in `S` yields a propositional open-deduction derivation. -/
theorem OpenDerives.of_step {S : RuleSystem L} {G H : FinVertexLabeledGraph L}
    {r : GraphRule L} (hr : r ∈ S) (h : r G H) : OpenDerives S G H := ⟨.step r hr h⟩

/-- Transitivity of propositional open-deduction derivability. -/
theorem OpenDerives.trans {S : RuleSystem L} {G H K : FinVertexLabeledGraph L}
    (h₁ : OpenDerives S G H) (h₂ : OpenDerives S H K) : OpenDerives S G K :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨d₁.comp d₂⟩

/-- System monotonicity of propositional open-deduction derivability. -/
theorem OpenDerives.mono {S₁ S₂ : RuleSystem L} (hsub : S₁ ⊆ S₂)
    {G H : FinVertexLabeledGraph L} (h : OpenDerives S₁ G H) : OpenDerives S₂ G H :=
  h.elim fun d ↦ ⟨d.mono hsub⟩

/-- Congruence of propositional open-deduction derivability under `par`. -/
theorem OpenDerives.par {S : RuleSystem L} {G₁ H₁ G₂ H₂ : FinVertexLabeledGraph L}
    (h₁ : OpenDerives S G₁ H₁) (h₂ : OpenDerives S G₂ H₂) :
    OpenDerives S (G₁.par G₂) (H₁.par H₂) :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨d₁.par d₂⟩

/-- Congruence of propositional open-deduction derivability under `tens`. -/
theorem OpenDerives.tens {S : RuleSystem L} {G₁ H₁ G₂ H₂ : FinVertexLabeledGraph L}
    (h₁ : OpenDerives S G₁ H₁) (h₂ : OpenDerives S G₂ H₂) :
    OpenDerives S (G₁.tens G₂) (H₁.tens H₂) :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨d₁.tens d₂⟩

/-- Congruence of propositional open-deduction derivability under context plugging. -/
theorem OpenDerives.plug {S : RuleSystem L} (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    {G H : FinVertexLabeledGraph L} (h : OpenDerives S G H) :
    OpenDerives S (C.plug R G) (C.plug R H) :=
  h.elim fun d ↦ ⟨d.plug C R⟩

/-- Congruence of propositional open-deduction derivability under modular composition. -/
theorem OpenDerives.compose {S : RuleSystem L} {n : ℕ} (Q : SimpleGraph (Fin n))
    {G H : Fin n → FinVertexLabeledGraph L} (h : ∀ i, OpenDerives S (G i) (H i)) :
    OpenDerives S (FinVertexLabeledGraph.compose Q G) (FinVertexLabeledGraph.compose Q H) :=
  ⟨.compose Q (fun i ↦ Classical.choice (h i))⟩

/-- Propositional provability is invariant under labeled graph isomorphism. -/
theorem OpenProves.of_iso {S : RuleSystem L} {G H : FinVertexLabeledGraph L}
    (e : G.Iso H) (h : OpenProves S G) : OpenProves S H :=
  h.trans (OpenDerives.of_iso e)

/-- System monotonicity of propositional open-deduction provability. -/
theorem OpenProves.mono {S₁ S₂ : RuleSystem L} (hsub : S₁ ⊆ S₂)
    {G : FinVertexLabeledGraph L} (h : OpenProves S₁ G) : OpenProves S₂ G :=
  OpenDerives.mono hsub h

/-- Every rule belonging to `S` is derivable in `S`. -/
theorem RuleDerivable.of_mem {S : RuleSystem L} {r : GraphRule L} (hr : r ∈ S) :
    RuleDerivable S r := fun _ _ h ↦ OpenDerives.of_step hr h

/-- Every rule derivable in `S` is admissible in `S`. -/
theorem RuleAdmissible.of_derivable {S : RuleSystem L} {r : GraphRule L}
    (h : RuleDerivable S r) : RuleAdmissible S r := fun G H hr hG ↦ hG.trans (h G H hr)

/-- Every rule belonging to `S` is admissible in `S`. -/
theorem RuleAdmissible.of_mem {S : RuleSystem L} {r : GraphRule L} (hr : r ∈ S) :
    RuleAdmissible S r := RuleAdmissible.of_derivable (RuleDerivable.of_mem hr)

end OpenDeduction

/-! ### Canonical graphical deep-inference rules, systems, and rule duality -/

section CanonicalRules

variable {L : Type u}

/-- Atomic identity down-rule (`ai↓`): introduces `(single (inv a)).par (single a)` from `empty`. -/
@[expose] def ruleAidr (inv : L → L) : GraphRule L :=
  fun G H ↦ ∃ a : L, G = .empty ∧ H = (FinVertexLabeledGraph.single (inv a)).par (.single a)

/-- Definitional unfolding of `LinearLogic.ruleAidr`. -/
theorem ruleAidr_def (inv : L → L) :
    ruleAidr inv = fun G H ↦
      ∃ a : L, G = .empty ∧ H = (FinVertexLabeledGraph.single (inv a)).par (.single a) := rfl

/-- Membership characterization for `LinearLogic.ruleAidr`. -/
@[grind =] theorem ruleAidr_iff {inv : L → L} {G H : FinVertexLabeledGraph L} :
    ruleAidr inv G H ↔
      ∃ a : L, G = .empty ∧ H = (FinVertexLabeledGraph.single (inv a)).par (.single a) := Iff.rfl

/-- Atomic identity up-rule (`ai↑`, atomic cut): eliminates `(single a).tens (single (inv a))`
to `empty`. -/
@[expose] def ruleAiur (inv : L → L) : GraphRule L :=
  fun G H ↦ ∃ a : L, G = (FinVertexLabeledGraph.single a).tens (.single (inv a)) ∧ H = .empty

/-- Definitional unfolding of `LinearLogic.ruleAiur`. -/
theorem ruleAiur_def (inv : L → L) :
    ruleAiur inv = fun G H ↦
      ∃ a : L, G = (FinVertexLabeledGraph.single a).tens (.single (inv a)) ∧ H = .empty := rfl

/-- Membership characterization for `LinearLogic.ruleAiur`. -/
@[grind =] theorem ruleAiur_iff {inv : L → L} {G H : FinVertexLabeledGraph L} :
    ruleAiur inv G H ↔
      ∃ a : L, G = (FinVertexLabeledGraph.single a).tens (.single (inv a)) ∧ H = .empty := Iff.rfl

/-- General identity down-rule (`i↓`): introduces `(A.dual inv).par A` from `empty`. -/
@[expose] def ruleIdr (inv : L → L) : GraphRule L :=
  fun G H ↦ ∃ A : FinVertexLabeledGraph L, G = .empty ∧ H = (A.dual inv).par A

/-- Definitional unfolding of `LinearLogic.ruleIdr`. -/
theorem ruleIdr_def (inv : L → L) :
    ruleIdr inv = fun G H ↦ ∃ A : FinVertexLabeledGraph L, G = .empty ∧ H = (A.dual inv).par A :=
  rfl

/-- Membership characterization for `LinearLogic.ruleIdr`. -/
@[grind =] theorem ruleIdr_iff {inv : L → L} {G H : FinVertexLabeledGraph L} :
    ruleIdr inv G H ↔ ∃ A : FinVertexLabeledGraph L, G = .empty ∧ H = (A.dual inv).par A :=
  Iff.rfl

/-- General identity up-rule (`i↑`, general cut): eliminates `A.tens (A.dual inv)` to `empty`. -/
@[expose] def ruleIur (inv : L → L) : GraphRule L :=
  fun G H ↦ ∃ A : FinVertexLabeledGraph L, G = A.tens (A.dual inv) ∧ H = .empty

/-- Definitional unfolding of `LinearLogic.ruleIur`. -/
theorem ruleIur_def (inv : L → L) :
    ruleIur inv = fun G H ↦ ∃ A : FinVertexLabeledGraph L, G = A.tens (A.dual inv) ∧ H = .empty :=
  rfl

/-- Membership characterization for `LinearLogic.ruleIur`. -/
@[grind =] theorem ruleIur_iff {inv : L → L} {G H : FinVertexLabeledGraph L} :
    ruleIur inv G H ↔ ∃ A : FinVertexLabeledGraph L, G = A.tens (A.dual inv) ∧ H = .empty :=
  Iff.rfl

/-- Super-switch down-rule (`ss↓`): detaches a nonempty graph `A` from a nonempty attachment set
`S` in context `B`, transforming `B.plug S A` into `B.par A`. -/
@[expose] def ruleSsdr : GraphRule L :=
  fun G H ↦ ∃ (B : FinVertexLabeledGraph L) (S : Set (Fin B.card)) (A : FinVertexLabeledGraph L),
    S.Nonempty ∧ 0 < A.card ∧ G = B.plug S A ∧ H = B.par A

/-- Definitional unfolding of `LinearLogic.ruleSsdr`. -/
theorem ruleSsdr_def :
    (ruleSsdr : GraphRule L) = fun G H ↦
      ∃ (B : FinVertexLabeledGraph L) (S : Set (Fin B.card)) (A : FinVertexLabeledGraph L),
        S.Nonempty ∧ 0 < A.card ∧ G = B.plug S A ∧ H = B.par A := rfl

/-- Membership characterization for `LinearLogic.ruleSsdr`. -/
@[grind =] theorem ruleSsdr_iff {G H : FinVertexLabeledGraph L} :
    ruleSsdr G H ↔
      ∃ (B : FinVertexLabeledGraph L) (S : Set (Fin B.card)) (A : FinVertexLabeledGraph L),
        S.Nonempty ∧ 0 < A.card ∧ G = B.plug S A ∧ H = B.par A := Iff.rfl

/-- Super-switch up-rule (`ss↑`): dual to `ss↓`, transforming `B.tens A` into `B.plug S A` for a
proper attachment set `S ≠ Set.univ` and nonempty `A`. -/
@[expose] def ruleSsur : GraphRule L :=
  fun G H ↦ ∃ (B : FinVertexLabeledGraph L) (S : Set (Fin B.card)) (A : FinVertexLabeledGraph L),
    S ≠ Set.univ ∧ 0 < A.card ∧ G = B.tens A ∧ H = B.plug S A

/-- Definitional unfolding of `LinearLogic.ruleSsur`. -/
theorem ruleSsur_def :
    (ruleSsur : GraphRule L) = fun G H ↦
      ∃ (B : FinVertexLabeledGraph L) (S : Set (Fin B.card)) (A : FinVertexLabeledGraph L),
        S ≠ Set.univ ∧ 0 < A.card ∧ G = B.tens A ∧ H = B.plug S A := rfl

/-- Membership characterization for `LinearLogic.ruleSsur`. -/
@[grind =] theorem ruleSsur_iff {G H : FinVertexLabeledGraph L} :
    ruleSsur G H ↔
      ∃ (B : FinVertexLabeledGraph L) (S : Set (Fin B.card)) (A : FinVertexLabeledGraph L),
        S ≠ Set.univ ∧ 0 < A.card ∧ G = B.tens A ∧ H = B.plug S A := Iff.rfl

/-- Classical switch rule (`s`): transforms `(A.par B).tens C` into `A.par (B.tens C)`. -/
@[expose] def ruleSwir : GraphRule L :=
  fun G H ↦ ∃ A B C : FinVertexLabeledGraph L, G = (A.par B).tens C ∧ H = A.par (B.tens C)

/-- Definitional unfolding of `LinearLogic.ruleSwir`. -/
theorem ruleSwir_def :
    (ruleSwir : GraphRule L) = fun G H ↦
      ∃ A B C : FinVertexLabeledGraph L, G = (A.par B).tens C ∧ H = A.par (B.tens C) := rfl

/-- Membership characterization for `LinearLogic.ruleSwir`. -/
@[grind =] theorem ruleSwir_iff {G H : FinVertexLabeledGraph L} :
    ruleSwir G H ↔
      ∃ A B C : FinVertexLabeledGraph L, G = (A.par B).tens C ∧ H = A.par (B.tens C) := Iff.rfl

/-- Prime down-rule (`p↓`): for a prime graph `P` on `n ≥ 4` vertices and families `M, N` with
each `M i` nonempty, derives `(compose Pᶜ M).par (compose P N)` from
`graphBigTens (fun i ↦ (M i).par (N i))`. -/
@[expose] def rulePdr : GraphRule L :=
  fun G H ↦
    ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
      4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i, 0 < (M i).card) ∧
        G = graphBigTens (fun i ↦ (M i).par (N i)) ∧
        H = (FinVertexLabeledGraph.compose Pᶜ M).par (FinVertexLabeledGraph.compose P N)

/-- Definitional unfolding of `LinearLogic.rulePdr`. -/
theorem rulePdr_def :
    (rulePdr : GraphRule L) = fun G H ↦
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
        4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i, 0 < (M i).card) ∧
          G = graphBigTens (fun i ↦ (M i).par (N i)) ∧
          H = (FinVertexLabeledGraph.compose Pᶜ M).par (FinVertexLabeledGraph.compose P N) := rfl

/-- Membership characterization for `LinearLogic.rulePdr`. -/
@[grind =] theorem rulePdr_iff {G H : FinVertexLabeledGraph L} :
    rulePdr G H ↔
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
        4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i, 0 < (M i).card) ∧
          G = graphBigTens (fun i ↦ (M i).par (N i)) ∧
          H = (FinVertexLabeledGraph.compose Pᶜ M).par (FinVertexLabeledGraph.compose P N) :=
  Iff.rfl

/-- Prime up-rule (`p↑`): dual to `p↓`, deriving `graphBigPar (fun i ↦ (M i).tens (N i))` from
`(compose P M).tens (compose Pᶜ N)` for a prime graph `P` on `n ≥ 4` vertices with each `M i`
nonempty. -/
@[expose] def rulePur : GraphRule L :=
  fun G H ↦
    ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
      4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i, 0 < (M i).card) ∧
        G = (FinVertexLabeledGraph.compose P M).tens (FinVertexLabeledGraph.compose Pᶜ N) ∧
        H = graphBigPar (fun i ↦ (M i).tens (N i))

/-- Definitional unfolding of `LinearLogic.rulePur`. -/
theorem rulePur_def :
    (rulePur : GraphRule L) = fun G H ↦
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
        4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i, 0 < (M i).card) ∧
          G = (FinVertexLabeledGraph.compose P M).tens (FinVertexLabeledGraph.compose Pᶜ N) ∧
          H = graphBigPar (fun i ↦ (M i).tens (N i)) := rfl

/-- Membership characterization for `LinearLogic.rulePur`. -/
@[grind =] theorem rulePur_iff {G H : FinVertexLabeledGraph L} :
    rulePur G H ↔
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
        4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i, 0 < (M i).card) ∧
          G = (FinVertexLabeledGraph.compose P M).tens (FinVertexLabeledGraph.compose Pᶜ N) ∧
          H = graphBigPar (fun i ↦ (M i).tens (N i)) := Iff.rfl

/-- General graph down-rule (`g↓`): unrestricted version of `p↓` without primality, size, or
nonemptiness side conditions. -/
@[expose] def ruleGdr : GraphRule L :=
  fun G H ↦
    ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
      G = graphBigTens (fun i ↦ (M i).par (N i)) ∧
      H = (FinVertexLabeledGraph.compose Pᶜ M).par (FinVertexLabeledGraph.compose P N)

/-- Definitional unfolding of `LinearLogic.ruleGdr`. -/
theorem ruleGdr_def :
    (ruleGdr : GraphRule L) = fun G H ↦
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
        G = graphBigTens (fun i ↦ (M i).par (N i)) ∧
        H = (FinVertexLabeledGraph.compose Pᶜ M).par (FinVertexLabeledGraph.compose P N) := rfl

/-- Membership characterization for `LinearLogic.ruleGdr`. -/
@[grind =] theorem ruleGdr_iff {G H : FinVertexLabeledGraph L} :
    ruleGdr G H ↔
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
        G = graphBigTens (fun i ↦ (M i).par (N i)) ∧
        H = (FinVertexLabeledGraph.compose Pᶜ M).par (FinVertexLabeledGraph.compose P N) := Iff.rfl

/-- General graph up-rule (`g↑`): unrestricted version of `p↑` without primality, size, or
nonemptiness side conditions. -/
@[expose] def ruleGur : GraphRule L :=
  fun G H ↦
    ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
      G = (FinVertexLabeledGraph.compose P M).tens (FinVertexLabeledGraph.compose Pᶜ N) ∧
      H = graphBigPar (fun i ↦ (M i).tens (N i))

/-- Definitional unfolding of `LinearLogic.ruleGur`. -/
theorem ruleGur_def :
    (ruleGur : GraphRule L) = fun G H ↦
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
        G = (FinVertexLabeledGraph.compose P M).tens (FinVertexLabeledGraph.compose Pᶜ N) ∧
        H = graphBigPar (fun i ↦ (M i).tens (N i)) := rfl

/-- Membership characterization for `LinearLogic.ruleGur`. -/
@[grind =] theorem ruleGur_iff {G H : FinVertexLabeledGraph L} :
    ruleGur G H ↔
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L),
        G = (FinVertexLabeledGraph.compose P M).tens (FinVertexLabeledGraph.compose Pᶜ N) ∧
        H = graphBigPar (fun i ↦ (M i).tens (N i)) := Iff.rfl

/-- Every instance of the prime down-rule `rulePdr` is an instance of `ruleGdr`. -/
theorem rulePdr_imp_ruleGdr {G H : FinVertexLabeledGraph L} (h : rulePdr G H) : ruleGdr G H := by
  rcases h with ⟨n, P, M, N, _, _, _, hG, hH⟩; exact ⟨n, P, M, N, hG, hH⟩

/-- Every instance of the prime up-rule `rulePur` is an instance of `ruleGur`. -/
theorem rulePur_imp_ruleGur {G H : FinVertexLabeledGraph L} (h : rulePur G H) : ruleGur G H := by
  rcases h with ⟨n, P, M, N, _, _, _, hG, hH⟩; exact ⟨n, P, M, N, hG, hH⟩

/-- The cut-free graphical proof system `GS = {ai↓, ss↓, p↓}`. -/
@[expose] def systemGS (inv : L → L) : RuleSystem L := {ruleAidr inv, ruleSsdr, rulePdr}

/-- Definitional unfolding of `LinearLogic.systemGS`. -/
theorem systemGS_def (inv : L → L) : systemGS inv = {ruleAidr inv, ruleSsdr, rulePdr} := rfl

/-- The down-fragment `SGS↓` of the symmetric system `SGS`, equal to `systemGS`. -/
@[expose] def systemSGSd (inv : L → L) : RuleSystem L := systemGS inv

/-- Definitional unfolding of `LinearLogic.systemSGSd`. -/
theorem systemSGSd_def (inv : L → L) : systemSGSd inv = systemGS inv := rfl

/-- The up-fragment `SGS↑ = {ai↑, ss↑, p↑}` of the symmetric system `SGS`. -/
@[expose] def systemSGSu (inv : L → L) : RuleSystem L := {ruleAiur inv, ruleSsur, rulePur}

/-- Definitional unfolding of `LinearLogic.systemSGSu`. -/
theorem systemSGSu_def (inv : L → L) : systemSGSu inv = {ruleAiur inv, ruleSsur, rulePur} := rfl

/-- The symmetric graphical proof system `SGS = {ai↓, ss↓, p↓, p↑, ss↑, ai↑}`. -/
@[expose] def systemSGS (inv : L → L) : RuleSystem L :=
  {ruleAidr inv, ruleSsdr, rulePdr, rulePur, ruleSsur, ruleAiur inv}

/-- Definitional unfolding of `LinearLogic.systemSGS`. -/
theorem systemSGS_def (inv : L → L) :
    systemSGS inv = {ruleAidr inv, ruleSsdr, rulePdr, rulePur, ruleSsur, ruleAiur inv} := rfl

/-- The intermediate graphical system `GS+ = GS ∪ {ss↑}`. -/
@[expose] def systemGSplus (inv : L → L) : RuleSystem L := systemGS inv ∪ {ruleSsur}

/-- Definitional unfolding of `LinearLogic.systemGSplus`. -/
theorem systemGSplus_def (inv : L → L) : systemGSplus inv = systemGS inv ∪ {ruleSsur} := rfl

/-- Inclusion of the cut-free system `GS` into the symmetric system `SGS`. -/
theorem systemGS_subset_systemSGS (inv : L → L) : systemGS inv ⊆ systemSGS inv := by
  intro r hr; rcases hr with rfl | rfl | rfl <;> simp [systemSGS]

/-- Inclusion of the up-fragment `SGS↑` into the symmetric system `SGS`. -/
theorem systemSGSu_subset_systemSGS (inv : L → L) : systemSGSu inv ⊆ systemSGS inv := by
  intro r hr; rcases hr with rfl | rfl | rfl <;> simp [systemSGS]

/-- Inclusion of the cut-free system `GS` into the intermediate system `GS+`. -/
theorem systemGS_subset_systemGSplus (inv : L → L) : systemGS inv ⊆ systemGSplus inv :=
  Set.subset_union_left

/-- Inclusion of the intermediate system `GS+` into the symmetric system `SGS`. -/
theorem systemGSplus_subset_systemSGS (inv : L → L) : systemGSplus inv ⊆ systemSGS inv := by
  refine Set.union_subset (systemGS_subset_systemSGS inv) ?_
  intro r hr; rcases Set.mem_singleton_iff.mp hr with rfl; simp [systemSGS]

/-- Decomposition of the symmetric system `SGS` as the union `SGS↓ ∪ SGS↑`. -/
theorem systemSGS_eq_union (inv : L → L) :
    systemSGS inv = systemSGSd inv ∪ systemSGSu inv := by
  ext r
  simp only [systemSGS, systemSGSd, systemGS, systemSGSu, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

private theorem dual_empty (inv : L → L) :
    (FinVertexLabeledGraph.empty : FinVertexLabeledGraph L).dual inv = .empty := by
  rw [FinVertexLabeledGraph.empty_def, FinVertexLabeledGraph.dual_def]
  congr 1
  rw [LabeledGraph.dual_def]
  apply LabeledGraph.ext
  · ext u; exact Fin.elim0 u
  · funext u; exact Fin.elim0 u

private theorem dual_single (inv : L → L) (a : L) :
    (FinVertexLabeledGraph.single a).dual inv = .single (inv a) := by
  rw [FinVertexLabeledGraph.single_def, FinVertexLabeledGraph.dual_def]
  congr 1
  rw [LabeledGraph.dual_def]
  apply LabeledGraph.ext
  · ext u v; simp [Subsingleton.elim u v]
  · funext _; rfl

private theorem dual_ruleGdr_fwd_aux {inv : L → L} (hinv : Function.Involutive inv)
    {n : ℕ} {P : SimpleGraph (Fin n)} {M N : Fin n → FinVertexLabeledGraph L}
    {G H : FinVertexLabeledGraph L}
    (hH : H.dual inv = graphBigTens (fun i ↦ (M i).par (N i)))
    (hG : G.dual inv =
      (FinVertexLabeledGraph.compose Pᶜ M).par (FinVertexLabeledGraph.compose P N)) :
    G = (FinVertexLabeledGraph.compose P (fun i ↦ (M i).dual inv)).tens
        (FinVertexLabeledGraph.compose Pᶜ (fun i ↦ (N i).dual inv)) ∧
      H = graphBigPar (fun i ↦ ((M i).dual inv).tens ((N i).dual inv)) := by
  constructor
  · have hG' := congrArg (FinVertexLabeledGraph.dual inv) hG
    rw [FinVertexLabeledGraph.dual_dual hinv, FinVertexLabeledGraph.dual_par,
      FinVertexLabeledGraph.dual_compose, FinVertexLabeledGraph.dual_compose, compl_compl] at hG'
    exact hG'
  · have hH' := congrArg (FinVertexLabeledGraph.dual inv) hH
    rw [FinVertexLabeledGraph.dual_dual hinv, dual_graphBigTens] at hH'
    simpa only [FinVertexLabeledGraph.dual_par] using hH'

private theorem dual_ruleGdr_bwd_aux {inv : L → L}
    {n : ℕ} (P : SimpleGraph (Fin n)) (M N : Fin n → FinVertexLabeledGraph L) :
    (graphBigPar (fun i ↦ (M i).tens (N i))).dual inv =
        graphBigTens (fun i ↦ ((M i).dual inv).par ((N i).dual inv)) ∧
      ((FinVertexLabeledGraph.compose P M).tens
        (FinVertexLabeledGraph.compose Pᶜ N)).dual inv =
        (FinVertexLabeledGraph.compose Pᶜ (fun i ↦ (M i).dual inv)).par
          (FinVertexLabeledGraph.compose P (fun i ↦ (N i).dual inv)) := by
  constructor
  · rw [dual_graphBigPar]
    congr 1
    funext i
    rw [FinVertexLabeledGraph.dual_tens]
  · rw [FinVertexLabeledGraph.dual_tens, FinVertexLabeledGraph.dual_compose,
      FinVertexLabeledGraph.dual_compose, compl_compl]

/-- Exact duality between atomic identity down (`ruleAidr`) and atomic cut (`ruleAiur`). -/
theorem dual_ruleAidr {inv : L → L} (hinv : Function.Involutive inv) :
    (ruleAidr inv).dual inv = ruleAiur inv := by
  funext G H; apply propext; constructor
  · rintro ⟨a, hH, hG⟩
    refine ⟨a, ?_, ?_⟩
    · have hG' := congrArg (FinVertexLabeledGraph.dual inv) hG
      rw [FinVertexLabeledGraph.dual_dual hinv, FinVertexLabeledGraph.dual_par,
        dual_single, dual_single, hinv a] at hG'
      exact hG'
    · have hH' := congrArg (FinVertexLabeledGraph.dual inv) hH
      rw [FinVertexLabeledGraph.dual_dual hinv, dual_empty] at hH'
      exact hH'
  · rintro ⟨a, rfl, rfl⟩
    refine ⟨a, dual_empty inv, ?_⟩
    rw [FinVertexLabeledGraph.dual_tens, dual_single, dual_single, hinv a]

/-- Exact duality between atomic cut (`ruleAiur`) and atomic identity down (`ruleAidr`). -/
theorem dual_ruleAiur {inv : L → L} (hinv : Function.Involutive inv) :
    (ruleAiur inv).dual inv = ruleAidr inv := by
  rw [← dual_ruleAidr hinv, GraphRule.dual_dual hinv]

/-- Exact duality between general identity down (`ruleIdr`) and general cut (`ruleIur`). -/
theorem dual_ruleIdr {inv : L → L} (hinv : Function.Involutive inv) :
    (ruleIdr inv).dual inv = ruleIur inv := by
  funext G H; apply propext; constructor
  · rintro ⟨A, hH, hG⟩
    refine ⟨A, ?_, ?_⟩
    · have hG' := congrArg (FinVertexLabeledGraph.dual inv) hG
      rw [FinVertexLabeledGraph.dual_dual hinv, FinVertexLabeledGraph.dual_par,
        FinVertexLabeledGraph.dual_dual hinv] at hG'
      exact hG'
    · have hH' := congrArg (FinVertexLabeledGraph.dual inv) hH
      rw [FinVertexLabeledGraph.dual_dual hinv, dual_empty] at hH'
      exact hH'
  · rintro ⟨A, rfl, rfl⟩
    refine ⟨A, dual_empty inv, ?_⟩
    rw [FinVertexLabeledGraph.dual_tens, FinVertexLabeledGraph.dual_dual hinv]

/-- Exact duality between general cut (`ruleIur`) and general identity down (`ruleIdr`). -/
theorem dual_ruleIur {inv : L → L} (hinv : Function.Involutive inv) :
    (ruleIur inv).dual inv = ruleIdr inv := by
  rw [← dual_ruleIdr hinv, GraphRule.dual_dual hinv]

/-- Exact duality between super-switch down (`ruleSsdr`) and super-switch up (`ruleSsur`). -/
theorem dual_ruleSsdr {inv : L → L} (hinv : Function.Involutive inv) :
    (ruleSsdr : GraphRule L).dual inv = ruleSsur := by
  funext G H; apply propext; constructor
  · rintro ⟨B, S, A, hS, hA, hH, hG⟩
    refine ⟨B.dual inv, Sᶜ, A.dual inv, ?_, hA, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hS
      exact fun h ↦ (h ▸ Set.mem_univ v) hv
    · have hG' := congrArg (FinVertexLabeledGraph.dual inv) hG
      rw [FinVertexLabeledGraph.dual_dual hinv, FinVertexLabeledGraph.dual_par] at hG'
      exact hG'
    · have hH' := congrArg (FinVertexLabeledGraph.dual inv) hH
      rw [FinVertexLabeledGraph.dual_dual hinv, FinVertexLabeledGraph.dual_plug] at hH'
      exact hH'
  · rintro ⟨B, S, A, hS, hA, rfl, rfl⟩
    refine ⟨B.dual inv, Sᶜ, A.dual inv, ?_, hA, ?_, ?_⟩
    · exact Set.nonempty_compl.mpr hS
    · rw [FinVertexLabeledGraph.dual_plug]
    · rw [FinVertexLabeledGraph.dual_tens]

/-- Exact duality between super-switch up (`ruleSsur`) and super-switch down (`ruleSsdr`). -/
theorem dual_ruleSsur {inv : L → L} (hinv : Function.Involutive inv) :
    (ruleSsur : GraphRule L).dual inv = ruleSsdr := by
  rw [← dual_ruleSsdr hinv, GraphRule.dual_dual hinv]

/-- Exact duality between the prime down-rule (`rulePdr`) and the prime up-rule (`rulePur`). -/
theorem dual_rulePdr {inv : L → L} (hinv : Function.Involutive inv) :
    (rulePdr : GraphRule L).dual inv = rulePur := by
  funext G H; apply propext; constructor
  · rintro ⟨n, P, M, N, hn, hP, hM, hH, hG⟩
    obtain ⟨hG', hH'⟩ := dual_ruleGdr_fwd_aux hinv hH hG
    exact ⟨n, P, fun i ↦ (M i).dual inv, fun i ↦ (N i).dual inv, hn, hP, hM, hG', hH'⟩
  · rintro ⟨n, P, M, N, hn, hP, hM, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := dual_ruleGdr_bwd_aux (inv := inv) P M N
    exact ⟨n, P, fun i ↦ (M i).dual inv, fun i ↦ (N i).dual inv, hn, hP, hM, h1, h2⟩

/-- Exact duality between the prime up-rule (`rulePur`) and the prime down-rule (`rulePdr`). -/
theorem dual_rulePur {inv : L → L} (hinv : Function.Involutive inv) :
    (rulePur : GraphRule L).dual inv = rulePdr := by
  rw [← dual_rulePdr hinv, GraphRule.dual_dual hinv]

/-- Exact duality between the general graph down-rule (`ruleGdr`) and up-rule (`ruleGur`). -/
theorem dual_ruleGdr {inv : L → L} (hinv : Function.Involutive inv) :
    (ruleGdr : GraphRule L).dual inv = ruleGur := by
  funext G H; apply propext; constructor
  · rintro ⟨n, P, M, N, hH, hG⟩
    obtain ⟨hG', hH'⟩ := dual_ruleGdr_fwd_aux hinv hH hG
    exact ⟨n, P, fun i ↦ (M i).dual inv, fun i ↦ (N i).dual inv, hG', hH'⟩
  · rintro ⟨n, P, M, N, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := dual_ruleGdr_bwd_aux (inv := inv) P M N
    exact ⟨n, P, fun i ↦ (M i).dual inv, fun i ↦ (N i).dual inv, h1, h2⟩

/-- Exact duality between the general graph up-rule (`ruleGur`) and down-rule (`ruleGdr`). -/
theorem dual_ruleGur {inv : L → L} (hinv : Function.Involutive inv) :
    (ruleGur : GraphRule L).dual inv = ruleGdr := by
  rw [← dual_ruleGdr hinv, GraphRule.dual_dual hinv]

end CanonicalRules

end LinearLogic
