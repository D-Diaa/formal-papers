/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.TopologicalIndex.AtomBondSum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double Stars and Clique-Star Graphs for the Atom-Bond Sum-Connectivity Index

Reusable (under standard Lean axioms) dart-sum evaluation helpers, ABS formulas on canonical
double stars `SimpleGraph.doubleStar`, and standard clique-star graphs `SimpleGraph.cliqueStarGraph`
for `AtomBondSum`:

1. **Dart-sum evaluation (`DartSum`)**:
   - `SimpleGraph.two_mul_edgeWeightSum` and `SimpleGraph.two_mul_absIndex`: reducing any
     edge-weighted sum or ABS index to a double sum over `G.neighborFinset`.
2. **Canonical double stars (`DoubleStar`)**:
   - Exact ABS evaluation on `SimpleGraph.doubleStar` (`SimpleGraph.absIndex_doubleStar`),
     specialization to `SimpleGraph.doubleStar 1 k` (`SimpleGraph.absIndex_doubleStar_one_left`),
     and the $n$-vertex form `SimpleGraph.doubleStar 1 (n - 3)`
     (`SimpleGraph.absIndex_doubleStar_one_sub`).
3. **Clique-star graphs $K_m^p$ (`CliqueStar`)**:
   - `SimpleGraph.cliqueStarGraph` on `Fin m ⊕ Fin p`, `SimpleGraph.cliqueStarGraph_def`,
     decidability and adjacency lemmas, connectedness (`SimpleGraph.connected_cliqueStarGraph`),
     vertex degrees (`SimpleGraph.degree_cliqueStarGraph_inl_zero`,
     `SimpleGraph.degree_cliqueStarGraph_inl_ne`, `SimpleGraph.degree_cliqueStarGraph_inr`),
     pendant count (`SimpleGraph.card_pendant_cliqueStarGraph`), and exact ABS formula
     (`SimpleGraph.absIndex_cliqueStarGraph`).

## Main declarations

- `SimpleGraph.two_mul_edgeWeightSum`, `SimpleGraph.two_mul_absIndex`.
- `SimpleGraph.absIndex_doubleStar`, `SimpleGraph.absIndex_doubleStar_one_left`,
  `SimpleGraph.absIndex_doubleStar_one_sub`.
- `SimpleGraph.cliqueStarGraph`, `SimpleGraph.cliqueStarGraph_def`,
  `SimpleGraph.instDecidableRelCliqueStarGraphAdj`, `SimpleGraph.cliqueStarGraph_adj_inl_inl`,
  `SimpleGraph.cliqueStarGraph_adj_inl_inr`, `SimpleGraph.cliqueStarGraph_adj_inr_inl`,
  `SimpleGraph.cliqueStarGraph_adj_inr_inr`, `SimpleGraph.connected_cliqueStarGraph`,
  `SimpleGraph.degree_cliqueStarGraph_inl_zero`, `SimpleGraph.degree_cliqueStarGraph_inl_ne`,
  `SimpleGraph.degree_cliqueStarGraph_inr`, `SimpleGraph.card_pendant_cliqueStarGraph`,
  `SimpleGraph.absIndex_cliqueStarGraph`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Dart-Sum Evaluation Helper -/

section DartSum

private lemma dart_edge_fiber_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {u v : V} (huv : G.Adj u v) :
    (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · cases h; rfl
    · cases h; exact Sym2.eq_swap

/-- Double-counting identity for `SimpleGraph.edgeWeightSum`: twice the edge-weighted sum
equals the sum over all vertices `u` and neighbors `v ∈ G.neighborFinset u` of `w u v`. -/
theorem two_mul_edgeWeightSum {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    2 * G.edgeWeightSum w hw = ∑ u : V, ∑ v ∈ G.neighborFinset u, w u v := by
  classical
  have h1 : ∑ d : G.Dart, w d.fst d.snd = 2 * G.edgeWeightSum w hw := by
    rw [edgeWeightSum_def, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
        (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      rw [dart_edge_fiber_eq G huv, Finset.sum_pair hne]
      dsimp only [Sym2.lift_mk]
      rw [hw u v, two_mul]
  have h2 : ∑ d : G.Dart, w d.fst d.snd = ∑ u : V, ∑ v ∈ G.neighborFinset u, w u v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (G.mem_neighborFinset u d.snd).mpr <| by
        have hf : d.fst = u := (Finset.mem_filter.mp hd).2
        simpa [hf] using d.adj)
      (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
        have hf₁ : d₁.fst = u := (Finset.mem_filter.mp hd₁).2
        have hf₂ : d₂.fst = u := (Finset.mem_filter.mp hd₂).2
        rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩
        rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
        change a₁ = u at hf₁
        change a₂ = u at hf₂
        change b₁ = b₂ at hsnd
        subst hf₁ hf₂ hsnd
        rfl)
      (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun d hd ↦ by
        have hf : d.fst = u := (Finset.mem_filter.mp hd).2
        rw [hf])
  exact h1.symm.trans h2

/-- Double-counting identity for `SimpleGraph.absIndex`: twice $\mathrm{ABS}(G)$ equals
$\sum_{u \in V} \sum_{v \in N_G(u)} f(d_u, d_v)$. -/
theorem two_mul_absIndex {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    2 * G.absIndex =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, absWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
  rw [absIndex_def, edgeDegreeSum_def]
  exact two_mul_edgeWeightSum G _ _

end DartSum

/-! ### 2. Canonical Double Stars -/

section DoubleStar

private lemma neighborFinset_doubleStar_inl_none (m n : ℕ) :
    (doubleStar m n).neighborFinset (.inl none) =
      insert (.inr none) (Finset.univ.image fun i : Fin m ↦ .inl (some i)) := by
  ext ((_ | i) | (_ | j)) <;> simp

private lemma neighborFinset_doubleStar_inr_none (m n : ℕ) :
    (doubleStar m n).neighborFinset (.inr none) =
      insert (.inl none) (Finset.univ.image fun j : Fin n ↦ .inr (some j)) := by
  ext ((_ | i) | (_ | j)) <;> simp

private lemma neighborFinset_doubleStar_inl_some (m n : ℕ) (i : Fin m) :
    (doubleStar m n).neighborFinset (.inl (some i)) = {.inl none} := by
  ext ((_ | i') | (_ | j)) <;> simp

private lemma neighborFinset_doubleStar_inr_some (m n : ℕ) (j : Fin n) :
    (doubleStar m n).neighborFinset (.inr (some j)) = {.inr none} := by
  ext ((_ | i) | (_ | j')) <;> simp

/-- Exact ABS index of `SimpleGraph.doubleStar m n` for all $m, n \in \mathbb{N}$. -/
theorem absIndex_doubleStar (m n : ℕ) :
    (doubleStar m n).absIndex =
      (m : ℝ) * absWeight 1 ((m : ℝ) + 1) +
        absWeight ((m : ℝ) + 1) ((n : ℝ) + 1) +
        (n : ℝ) * absWeight 1 ((n : ℝ) + 1) := by
  have h2 := two_mul_absIndex (doubleStar m n)
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at h2
  have hinl_none :
      ∑ v ∈ (doubleStar m n).neighborFinset (.inl none),
        absWeight ((doubleStar m n).degree (.inl none) : ℝ)
          ((doubleStar m n).degree v : ℝ) =
      absWeight ((m : ℝ) + 1) ((n : ℝ) + 1) + (m : ℝ) * absWeight 1 ((m : ℝ) + 1) := by
    rw [neighborFinset_doubleStar_inl_none, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj (Sum.inl.inj h))]
    have hconst : ∑ i : Fin m,
        absWeight ((doubleStar m n).degree (.inl none) : ℝ)
          ((doubleStar m n).degree (.inl (some i)) : ℝ) =
        (m : ℝ) * absWeight 1 ((m : ℝ) + 1) := by
      have hterm : ∀ i : Fin m,
          absWeight ((doubleStar m n).degree (.inl none) : ℝ)
            ((doubleStar m n).degree (.inl (some i)) : ℝ) =
          absWeight 1 ((m : ℝ) + 1) := fun i ↦ by
        rw [degree_doubleStar_inl_none, degree_doubleStar_inl_some, absWeight_comm]
        push_cast
        rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, degree_doubleStar_inl_none, degree_doubleStar_inr_none]
    push_cast
    rfl
  have hinl_some : ∑ i : Fin m,
      ∑ v ∈ (doubleStar m n).neighborFinset (.inl (some i)),
        absWeight ((doubleStar m n).degree (.inl (some i)) : ℝ)
          ((doubleStar m n).degree v : ℝ) =
      (m : ℝ) * absWeight 1 ((m : ℝ) + 1) := by
    have hterm : ∀ i : Fin m,
        ∑ v ∈ (doubleStar m n).neighborFinset (.inl (some i)),
          absWeight ((doubleStar m n).degree (.inl (some i)) : ℝ)
            ((doubleStar m n).degree v : ℝ) =
        absWeight 1 ((m : ℝ) + 1) := fun i ↦ by
      rw [neighborFinset_doubleStar_inl_some, Finset.sum_singleton,
        degree_doubleStar_inl_some, degree_doubleStar_inl_none]
      push_cast
      rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinr_none :
      ∑ v ∈ (doubleStar m n).neighborFinset (.inr none),
        absWeight ((doubleStar m n).degree (.inr none) : ℝ)
          ((doubleStar m n).degree v : ℝ) =
      absWeight ((n : ℝ) + 1) ((m : ℝ) + 1) + (n : ℝ) * absWeight 1 ((n : ℝ) + 1) := by
    rw [neighborFinset_doubleStar_inr_none, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj (Sum.inr.inj h))]
    have hconst : ∑ j : Fin n,
        absWeight ((doubleStar m n).degree (.inr none) : ℝ)
          ((doubleStar m n).degree (.inr (some j)) : ℝ) =
        (n : ℝ) * absWeight 1 ((n : ℝ) + 1) := by
      have hterm : ∀ j : Fin n,
          absWeight ((doubleStar m n).degree (.inr none) : ℝ)
            ((doubleStar m n).degree (.inr (some j)) : ℝ) =
          absWeight 1 ((n : ℝ) + 1) := fun j ↦ by
        rw [degree_doubleStar_inr_none, degree_doubleStar_inr_some, absWeight_comm]
        push_cast
        rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, degree_doubleStar_inr_none, degree_doubleStar_inl_none]
    push_cast
    rfl
  have hinr_some : ∑ j : Fin n,
      ∑ v ∈ (doubleStar m n).neighborFinset (.inr (some j)),
        absWeight ((doubleStar m n).degree (.inr (some j)) : ℝ)
          ((doubleStar m n).degree v : ℝ) =
      (n : ℝ) * absWeight 1 ((n : ℝ) + 1) := by
    have hterm : ∀ j : Fin n,
        ∑ v ∈ (doubleStar m n).neighborFinset (.inr (some j)),
          absWeight ((doubleStar m n).degree (.inr (some j)) : ℝ)
            ((doubleStar m n).degree v : ℝ) =
        absWeight 1 ((n : ℝ) + 1) := fun j ↦ by
      rw [neighborFinset_doubleStar_inr_some, Finset.sum_singleton,
        degree_doubleStar_inr_some, degree_doubleStar_inr_none]
      push_cast
      rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinl_none, hinl_some, hinr_none, hinr_some,
    absWeight_comm ((n : ℝ) + 1) ((m : ℝ) + 1)] at h2
  linarith

/-- Exact ABS index of `SimpleGraph.doubleStar 1 k` for all $k \in \mathbb{N}$. -/
theorem absIndex_doubleStar_one_left (k : ℕ) :
    (doubleStar 1 k).absIndex =
      1 / Real.sqrt 3 + Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 3)) +
        (k : ℝ) * Real.sqrt ((k : ℝ) / ((k : ℝ) + 2)) := by
  rw [absIndex_doubleStar]
  have hw1 : absWeight 1 ((1 : ℝ) + 1) = 1 / Real.sqrt 3 := by
    rw [absWeight_def]
    norm_num [Real.sqrt_inv, div_eq_mul_inv]
  have hw2 : absWeight ((1 : ℝ) + 1) ((k : ℝ) + 1) =
      Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 3)) := by
    rw [absWeight_def]
    congr 1
    ring
  have hw3 : absWeight 1 ((k : ℝ) + 1) = Real.sqrt ((k : ℝ) / ((k : ℝ) + 2)) := by
    rw [absWeight_def]
    congr 1
    ring
  push_cast
  rw [hw1, hw2, hw3]
  ring

/-- Exact ABS index of the $n$-vertex double star `SimpleGraph.doubleStar 1 (n - 3)` for
$n \ge 4$. -/
theorem absIndex_doubleStar_one_sub {n : ℕ} (hn : 4 ≤ n) :
    (doubleStar 1 (n - 3)).absIndex =
      1 / Real.sqrt 3 + Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) +
        ((n : ℝ) - 3) * Real.sqrt (((n : ℝ) - 3) / ((n : ℝ) - 1)) := by
  rw [absIndex_doubleStar_one_left]
  have hsub : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    simp [Nat.cast_sub (by omega : 3 ≤ n)]
  rw [hsub]
  have h1 : (((n : ℝ) - 3) + 1) / (((n : ℝ) - 3) + 3) = ((n : ℝ) - 2) / (n : ℝ) := by ring
  have h2 : ((n : ℝ) - 3) / (((n : ℝ) - 3) + 2) = ((n : ℝ) - 3) / ((n : ℝ) - 1) := by ring
  rw [h1, h2]

end DoubleStar

/-! ### 3. Clique-Star Graphs $K_m^p$ -/

section CliqueStar

/-- The **clique-star graph** $K_m^p$ on `Fin m ⊕ Fin p`, obtained from the complete graph
$K_m$ on internal vertices `Sum.inl i` by attaching $p$ pendant vertices `Sum.inr k` all
adjacent to the single internal hub `Sum.inl 0`. -/
@[expose] def cliqueStarGraph (m p : ℕ) : SimpleGraph (Fin m ⊕ Fin p) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr _ => i.val = 0
    | .inr _, .inl i => i.val = 0
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => ne_comm.mp
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => id
  loopless.irrefl
    | .inl _ => by simp
    | .inr _ => by simp

/-- Definitional unfolding of `(SimpleGraph.cliqueStarGraph m p).Adj`. -/
theorem cliqueStarGraph_def (m p : ℕ) :
    (cliqueStarGraph m p).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => i ≠ j
      | .inl i, .inr _ => i.val = 0
      | .inr _, .inl i => i.val = 0
      | .inr _, .inr _ => False := rfl

/-- Decidable adjacency instance for `SimpleGraph.cliqueStarGraph`. -/
instance instDecidableRelCliqueStarGraphAdj (m p : ℕ) :
    DecidableRel (cliqueStarGraph m p).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr _ => inferInstanceAs (Decidable (i.val = 0))
  | .inr _, .inl i => inferInstanceAs (Decidable (i.val = 0))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Internal-internal adjacency characterization in `SimpleGraph.cliqueStarGraph`. -/
@[simp] theorem cliqueStarGraph_adj_inl_inl (m p : ℕ) (i j : Fin m) :
    (cliqueStarGraph m p).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

/-- Internal-pendant adjacency characterization in `SimpleGraph.cliqueStarGraph`. -/
@[simp] theorem cliqueStarGraph_adj_inl_inr (m p : ℕ) (i : Fin m) (k : Fin p) :
    (cliqueStarGraph m p).Adj (.inl i) (.inr k) ↔ i.val = 0 := Iff.rfl

/-- Pendant-internal adjacency characterization in `SimpleGraph.cliqueStarGraph`. -/
@[simp] theorem cliqueStarGraph_adj_inr_inl (m p : ℕ) (k : Fin p) (i : Fin m) :
    (cliqueStarGraph m p).Adj (.inr k) (.inl i) ↔ i.val = 0 := Iff.rfl

/-- Pendant-pendant non-adjacency in `SimpleGraph.cliqueStarGraph`. -/
@[simp] theorem cliqueStarGraph_adj_inr_inr (m p : ℕ) (k l : Fin p) :
    ¬ (cliqueStarGraph m p).Adj (.inr k) (.inr l) := id

/-- Connectedness of `SimpleGraph.cliqueStarGraph m p` whenever $m \ge 1$. -/
theorem connected_cliqueStarGraph {m p : ℕ} (hm : 1 ≤ m) :
    (cliqueStarGraph m p).Connected := by
  let u₀ : Fin m := ⟨0, hm⟩
  have hnonempty : Nonempty (Fin m ⊕ Fin p) := ⟨.inl u₀⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl u₀, fun x ↦ ?_⟩
  rcases x with i | k
  · by_cases hi : i = u₀
    · rw [hi]
    · exact Adj.reachable (by simp [Ne.symm hi])
  · exact Adj.reachable (by simp [u₀])

private lemma disjoint_image_inl_inr {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (t : Finset B) :
    Disjoint (s.image Sum.inl) (t.image Sum.inr) := by
  rw [Finset.disjoint_left]
  rintro x h1 h2
  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
  cases h

private lemma neighborFinset_cliqueStarGraph_inl_zero {m p : ℕ} (hm : 1 ≤ m) :
    (cliqueStarGraph m p).neighborFinset (.inl ⟨0, hm⟩) =
      (Finset.univ.erase ⟨0, hm⟩).image Sum.inl ∪ Finset.univ.image Sum.inr := by
  ext x
  rcases x with j | k
  · simp [ne_comm]
  · simp

private lemma neighborFinset_cliqueStarGraph_inl_ne {m p : ℕ} {i : Fin m} (hi : i.val ≠ 0) :
    (cliqueStarGraph m p).neighborFinset (.inl i) =
      (Finset.univ.erase i).image Sum.inl := by
  ext x
  rcases x with j | k
  · simp [ne_comm]
  · simp [hi]

private lemma neighborFinset_cliqueStarGraph_inr {m p : ℕ} (hm : 1 ≤ m) (k : Fin p) :
    (cliqueStarGraph m p).neighborFinset (.inr k) = {.inl ⟨0, hm⟩} := by
  ext x
  rcases x with i | l
  · simp [Fin.ext_iff]
  · simp

/-- Degree of the hub vertex `Sum.inl 0` in `SimpleGraph.cliqueStarGraph m p` ($m \ge 1$). -/
theorem degree_cliqueStarGraph_inl_zero {m p : ℕ} (hm : 1 ≤ m) :
    (cliqueStarGraph m p).degree (.inl ⟨0, hm⟩) = (m - 1) + p := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cliqueStarGraph_inl_zero hm,
    Finset.card_union_of_disjoint (disjoint_image_inl_inr _ _),
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

/-- Degree of a non-hub internal vertex `Sum.inl i` ($i \ne 0$) in
`SimpleGraph.cliqueStarGraph m p`. -/
theorem degree_cliqueStarGraph_inl_ne {m p : ℕ} {i : Fin m} (hi : i.val ≠ 0) :
    (cliqueStarGraph m p).degree (.inl i) = m - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cliqueStarGraph_inl_ne hi,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Degree of a pendant vertex `Sum.inr k` in `SimpleGraph.cliqueStarGraph m p` ($m \ge 1$). -/
theorem degree_cliqueStarGraph_inr {m p : ℕ} (hm : 1 ≤ m) (k : Fin p) :
    (cliqueStarGraph m p).degree (.inr k) = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cliqueStarGraph_inr hm k,
    Finset.card_singleton]

/-- Number of pendant vertices in `SimpleGraph.cliqueStarGraph m p` whenever $m \ge 3$. -/
theorem card_pendant_cliqueStarGraph {m p : ℕ} (hm : 3 ≤ m) :
    #(Finset.univ.filter fun v ↦ (cliqueStarGraph m p).degree v = 1) = p := by
  have hm1 : 1 ≤ m := by omega
  have hfilt : (Finset.univ.filter fun v : Fin m ⊕ Fin p ↦
      (cliqueStarGraph m p).degree v = 1) =
      Finset.univ.image Sum.inr := by
    ext x
    rcases x with i | k
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        reduceCtorEq, and_false, exists_false, iff_false]
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hm1⟩ := Fin.ext hi
        rw [hi0, degree_cliqueStarGraph_inl_zero hm1]
        omega
      · rw [degree_cliqueStarGraph_inl_ne hi]
        omega
    · simp [degree_cliqueStarGraph_inr hm1 k]
  rw [hfilt, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_fin]

/-- Exact ABS evaluation on `SimpleGraph.cliqueStarGraph (n - p) p` for $p + 3 \le n$. -/
theorem absIndex_cliqueStarGraph {n p : ℕ} (hnp : p + 3 ≤ n) :
    (cliqueStarGraph (n - p) p).absIndex =
      (p : ℝ) * Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) +
      ((n : ℝ) - (p : ℝ) - 1) *
        Real.sqrt ((2 * (n : ℝ) - (p : ℝ) - 4) / (2 * (n : ℝ) - (p : ℝ) - 2)) +
      (1 / 2) * Real.sqrt ((n : ℝ) - (p : ℝ) - 1) *
        ((n : ℝ) - (p : ℝ) - 2) ^ ((3 : ℝ) / 2) := by
  let m : ℕ := n - p
  have hm3 : 3 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  let u₀ : Fin m := ⟨0, hm1⟩
  have hdeg0 : (cliqueStarGraph m p).degree (.inl u₀) = n - 1 := by
    rw [degree_cliqueStarGraph_inl_zero hm1]
    omega
  have hdeg_ne : ∀ {i : Fin m}, i ≠ u₀ →
      (cliqueStarGraph m p).degree (.inl i) = m - 1 := fun {i} hi ↦
    degree_cliqueStarGraph_inl_ne (fun h ↦ hi (Fin.ext h))
  have h2 := two_mul_absIndex (cliqueStarGraph m p)
  change 2 * (cliqueStarGraph m p).absIndex = _ at h2
  rw [Fintype.sum_sum_type] at h2
  have hL : ∑ i : Fin m, ∑ v ∈ (cliqueStarGraph m p).neighborFinset (.inl i),
      absWeight ((cliqueStarGraph m p).degree (.inl i) : ℝ)
        ((cliqueStarGraph m p).degree v : ℝ) =
      (p : ℝ) * absWeight 1 ((n : ℝ) - 1) +
        2 * (((m : ℝ) - 1) * absWeight ((n : ℝ) - 1) ((m : ℝ) - 1)) +
        ((m : ℝ) - 1) * ((m : ℝ) - 2) * absWeight ((m : ℝ) - 1) ((m : ℝ) - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
    have hu₀ : ∑ v ∈ (cliqueStarGraph m p).neighborFinset (.inl u₀),
        absWeight ((cliqueStarGraph m p).degree (.inl u₀) : ℝ)
          ((cliqueStarGraph m p).degree v : ℝ) =
        ((m : ℝ) - 1) * absWeight ((n : ℝ) - 1) ((m : ℝ) - 1) +
          (p : ℝ) * absWeight 1 ((n : ℝ) - 1) := by
      rw [neighborFinset_cliqueStarGraph_inl_zero hm1,
        Finset.sum_union (disjoint_image_inl_inr _ _),
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]
      have hA : ∑ j ∈ Finset.univ.erase u₀,
          absWeight ((cliqueStarGraph m p).degree (.inl u₀) : ℝ)
            ((cliqueStarGraph m p).degree (.inl j) : ℝ) =
          ((m : ℝ) - 1) * absWeight ((n : ℝ) - 1) ((m : ℝ) - 1) := by
        have hconst : ∀ j ∈ Finset.univ.erase u₀,
            absWeight ((cliqueStarGraph m p).degree (.inl u₀) : ℝ)
              ((cliqueStarGraph m p).degree (.inl j) : ℝ) =
            absWeight ((n : ℝ) - 1) ((m : ℝ) - 1) := fun j hj ↦ by
          rw [hdeg0, hdeg_ne (Finset.mem_erase.mp hj).1,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hm1, Nat.cast_one]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
      have hB : ∑ k : Fin p,
          absWeight ((cliqueStarGraph m p).degree (.inl u₀) : ℝ)
            ((cliqueStarGraph m p).degree (.inr k) : ℝ) =
          (p : ℝ) * absWeight 1 ((n : ℝ) - 1) := by
        have hconst : ∀ k : Fin p,
            absWeight ((cliqueStarGraph m p).degree (.inl u₀) : ℝ)
              ((cliqueStarGraph m p).degree (.inr k) : ℝ) =
            absWeight 1 ((n : ℝ) - 1) := fun k ↦ by
          rw [hdeg0, degree_cliqueStarGraph_inr hm1 k,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, absWeight_comm]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hA, hB]
    have hother : ∑ i ∈ Finset.univ.erase u₀,
        ∑ v ∈ (cliqueStarGraph m p).neighborFinset (.inl i),
          absWeight ((cliqueStarGraph m p).degree (.inl i) : ℝ)
            ((cliqueStarGraph m p).degree v : ℝ) =
        ((m : ℝ) - 1) * absWeight ((n : ℝ) - 1) ((m : ℝ) - 1) +
          ((m : ℝ) - 1) * ((m : ℝ) - 2) * absWeight ((m : ℝ) - 1) ((m : ℝ) - 1) := by
      have hinner : ∀ i ∈ Finset.univ.erase u₀,
          (∑ v ∈ (cliqueStarGraph m p).neighborFinset (.inl i),
            absWeight ((cliqueStarGraph m p).degree (.inl i) : ℝ)
              ((cliqueStarGraph m p).degree v : ℝ)) =
          absWeight ((n : ℝ) - 1) ((m : ℝ) - 1) +
            ((m : ℝ) - 2) * absWeight ((m : ℝ) - 1) ((m : ℝ) - 1) := by
        intro i hi
        have hiu : i ≠ u₀ := (Finset.mem_erase.mp hi).1
        have hi0 : i.val ≠ 0 := fun h ↦ hiu (Fin.ext h)
        have hu_mem : u₀ ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hiu.symm, Finset.mem_univ _⟩
        rw [neighborFinset_cliqueStarGraph_inl_ne hi0,
          Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
          ← Finset.add_sum_erase _ _ hu_mem]
        have h1 : absWeight ((cliqueStarGraph m p).degree (.inl i) : ℝ)
            ((cliqueStarGraph m p).degree (.inl u₀) : ℝ) =
            absWeight ((n : ℝ) - 1) ((m : ℝ) - 1) := by
          rw [hdeg_ne hiu, hdeg0, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hm1,
            Nat.cast_one, absWeight_comm]
        have h2_sum : ∑ j ∈ (Finset.univ.erase i).erase u₀,
            absWeight ((cliqueStarGraph m p).degree (.inl i) : ℝ)
              ((cliqueStarGraph m p).degree (.inl j) : ℝ) =
            ((m : ℝ) - 2) * absWeight ((m : ℝ) - 1) ((m : ℝ) - 1) := by
          have hconst : ∀ j ∈ (Finset.univ.erase i).erase u₀,
              absWeight ((cliqueStarGraph m p).degree (.inl i) : ℝ)
                ((cliqueStarGraph m p).degree (.inl j) : ℝ) =
              absWeight ((m : ℝ) - 1) ((m : ℝ) - 1) := fun j hj ↦ by
            rw [hdeg_ne hiu, hdeg_ne (Finset.mem_erase.mp hj).1, Nat.cast_sub hm1,
              Nat.cast_one]
          have hcard : #((Finset.univ.erase i).erase u₀) = m - 2 := by
            rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul,
            Nat.cast_sub (by omega : 2 ≤ m)]
          norm_num
        rw [h1, h2_sum]
      have hcard_er : #(Finset.univ.erase u₀) = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
        hcard_er, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
      ring
    rw [hu₀, hother]
    ring
  have hR : ∑ k : Fin p, ∑ v ∈ (cliqueStarGraph m p).neighborFinset (.inr k),
      absWeight ((cliqueStarGraph m p).degree (.inr k) : ℝ)
        ((cliqueStarGraph m p).degree v : ℝ) =
      (p : ℝ) * absWeight 1 ((n : ℝ) - 1) := by
    have hterm : ∀ k : Fin p,
        ∑ v ∈ (cliqueStarGraph m p).neighborFinset (.inr k),
          absWeight ((cliqueStarGraph m p).degree (.inr k) : ℝ)
            ((cliqueStarGraph m p).degree v : ℝ) =
        absWeight 1 ((n : ℝ) - 1) := fun k ↦ by
      rw [neighborFinset_cliqueStarGraph_inr hm1 k, Finset.sum_singleton,
        degree_cliqueStarGraph_inr hm1 k, hdeg0,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hL, hR] at h2
  have hm_cast : (m : ℝ) = (n : ℝ) - (p : ℝ) := by
    simp only [m, Nat.cast_sub (by omega : p ≤ n)]
  have hw_pendant : absWeight 1 ((n : ℝ) - 1) = Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) := by
    rw [absWeight_def]
    congr 1
    ring
  have hw_mid : absWeight ((n : ℝ) - 1) ((m : ℝ) - 1) =
      Real.sqrt ((2 * (n : ℝ) - (p : ℝ) - 4) / (2 * (n : ℝ) - (p : ℝ) - 2)) := by
    rw [absWeight_def, hm_cast]
    congr 1
    ring
  have hw_clique : ((m : ℝ) - 1) * ((m : ℝ) - 2) * absWeight ((m : ℝ) - 1) ((m : ℝ) - 1) =
      Real.sqrt ((m : ℝ) - 1) * ((m : ℝ) - 2) ^ ((3 : ℝ) / 2) := by
    have hm1_pos : 0 < (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hm2_nonneg : 0 ≤ (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    rw [absWeight_self (by linarith : (1 : ℝ) ≤ (m : ℝ) - 1),
      show ((m : ℝ) - 1) - 1 = (m : ℝ) - 2 by ring,
      Real.sqrt_div hm2_nonneg]
    have hrpow : ((m : ℝ) - 2) ^ ((3 : ℝ) / 2) =
        ((m : ℝ) - 2) * Real.sqrt ((m : ℝ) - 2) := by
      have hm2_pos : 0 < (m : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        linarith
      rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num,
        Real.rpow_add_one hm2_pos.ne', Real.sqrt_eq_rpow, mul_comm]
    rw [hrpow]
    have hsq : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 :=
      Real.mul_self_sqrt hm1_pos.le
    calc ((m : ℝ) - 1) * ((m : ℝ) - 2) * (Real.sqrt ((m : ℝ) - 2) / Real.sqrt ((m : ℝ) - 1))
        = (Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1)) * ((m : ℝ) - 2) *
            (Real.sqrt ((m : ℝ) - 2) / Real.sqrt ((m : ℝ) - 1)) := by rw [hsq]
      _ = Real.sqrt ((m : ℝ) - 1) * (((m : ℝ) - 2) * Real.sqrt ((m : ℝ) - 2)) := by
          have hs0 : Real.sqrt ((m : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hm1_pos).ne'
          field_simp
  rw [hw_pendant, hw_mid, hw_clique, hm_cast] at h2
  linarith

end CliqueStar

end SimpleGraph
