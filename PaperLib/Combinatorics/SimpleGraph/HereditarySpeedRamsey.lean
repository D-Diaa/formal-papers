module

public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeed
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Ramsey Machinery and Obstruction Graphs for Hereditary Graph Speeds

This module develops finite Ramsey lemmas, canonical obstruction graphs, and the Twin-Free Ramsey
Theorem underlying the classification of hereditary graph families across the subfactorial,
factorial, and Bell-number speed thresholds:

1. **Finite multicolor pair and bipartite Ramsey lemmas** (`exists_ordered_pair_ramsey`,
   `exists_bipartite_ramsey`).
2. **Canonical obstruction graphs** (`canonicalCrossGraph`, `disjointCliquesGraph`,
   `bipartiteStarsGraph`), Bell-jump obstruction avoidance (`AvoidsBellObstructions`,
   `avoidsBellObstructions_compl`), and pure-subset extraction
   (`exists_pure_subset_against_finset`).
3. **Twin-equivalence decomposition and the Twin-Free Ramsey Theorem**
   (`exists_canonical_factorial_embedding_of_not_hasBoundedTwinClasses`): every finite graph with
   sufficiently many twin equivalence classes embeds one of the nine canonical factorial graphs
   (matching, co-matching, or chain across bipartite, split, and co-bipartite vertex types).

## Main definitions

* `PaperLib.SimpleGraph.canonicalCrossGraph`: the six matching and co-matching canonical factorial
  graphs on `Fin m ⊕ Fin m`.
* `PaperLib.SimpleGraph.disjointCliquesGraph`: the disjoint union of `t` cliques of size `t`.
* `PaperLib.SimpleGraph.bipartiteStarsGraph`: the eight uniform star and co-star obstruction graphs
  across homogeneous parts.
* `PaperLib.SimpleGraph.AvoidsBellObstructions`: avoidance of the thirteen Bell-jump obstruction
  patterns at parameters `(c, t)`.
* `PaperLib.SimpleGraph.IsHomogeneous`: homogeneity (clique or independent set) of a finite vertex
  subset.

## Main results

* `PaperLib.SimpleGraph.exists_ordered_pair_ramsey`: multicolor Ramsey theorem for ordered pairs.
* `PaperLib.SimpleGraph.exists_bipartite_ramsey`: multicolor bipartite Ramsey theorem.
* `PaperLib.SimpleGraph.exists_canonical_factorial_embedding_of_not_hasBoundedTwinClasses`:
  unbounded twin classes force one of the nine canonical factorial induced subgraphs.
* `PaperLib.SimpleGraph.avoidsBellObstructions_compl`: complementation preserves avoidance of
  Bell-jump obstructions (with chain bound incremented by `1`).
* `PaperLib.SimpleGraph.exists_pure_subset_against_finset`: shrinking a vertex subset so that each
  of `k` vertices is pure (complete or anticomplete) to the remaining subset.

## References

* V. E. Alekseev, "On Lower Layers of a Lattice of Hereditary Classes of Graphs",
  *Diskret. Anal. Issled. Oper.* **4**:1 (1997), 3–12, `MR1465596`.
* E. R. Scheinerman, "Local Representations Using Very Short Labels",
  *Discrete Math.* **203**:1–3 (1999), 237–244, `doi:10.1016/S0012-365X(99)00027-8`.
* J. Balogh, B. Bollob&#x00e1;s, and D. Weinreich, "A Jump to the Bell Number for Hereditary Graph
  Properties", *J. Combin. Theory Ser. B* **95**:1 (2005), 29–48,
  `doi:10.1016/j.jctb.2005.02.005`.
* A. Atminas, A. Collins, J. Foniok, and V. V. Lozin, "Deciding the Bell Number for Hereditary
  Graph Properties", *SIAM J. Discrete Math.* **30**:1 (2016), 322–338,
  `doi:10.1137/15M1009992`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped BigOperators

/-! ### 1. Multicolor Ordered-Pair and Bipartite Ramsey Lemmas -/

private theorem exists_pair_ramsey_aux {C : ℕ} (hC : 0 < C) :
    ∀ (M : ℕ) (ms : Fin C → ℕ), (∑ c : Fin C, ms c) = M →
      ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card → ∀ (col : ℕ → ℕ → Fin C),
        ∃ (c : Fin C) (T : Finset ℕ), T ⊆ S ∧ T.card = ms c ∧
          ∀ a ∈ T, ∀ b ∈ T, a < b → col a b = c := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
    intro ms hM
    by_cases hsmall : ∃ c : Fin C, ms c ≤ 1
    · obtain ⟨c₀, hc₀⟩ := hsmall
      refine ⟨ms c₀, fun S hS col ↦ ?_⟩
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
      refine ⟨c₀, T, hTS, hTcard, fun a ha b hb hab ↦ ?_⟩
      exfalso
      have hpair : ({a, b} : Finset ℕ) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : 2 ≤ T.card := by
        calc 2 = ({a, b} : Finset ℕ).card := (Finset.card_pair (ne_of_lt hab)).symm
          _ ≤ T.card := Finset.card_le_card hpair
      omega
    · push Not at hsmall
      have hprev : ∀ c : Fin C, ∃ N_c : ℕ, ∀ (S : Finset ℕ), N_c ≤ S.card →
          ∀ (col : ℕ → ℕ → Fin C),
            ∃ (c' : Fin C) (T : Finset ℕ), T ⊆ S ∧
              T.card = Function.update ms c (ms c - 1) c' ∧
              ∀ a ∈ T, ∀ b ∈ T, a < b → col a b = c' := by
        intro c
        have hsum_lt : (∑ d : Fin C, Function.update ms c (ms c - 1) d) < M := by
          rw [← hM]
          refine Finset.sum_lt_sum (fun d _ ↦ ?_) ⟨c, Finset.mem_univ c, ?_⟩
          · by_cases hdc : d = c
            · subst hdc; simp
            · simp [hdc]
          · simp; have := hsmall c; omega
        exact ihM _ hsum_lt (Function.update ms c (ms c - 1)) rfl
      choose N_c hN_c using hprev
      refine ⟨(∑ c : Fin C, N_c c) + 1, fun S hS col ↦ ?_⟩
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let x := S.min' hSne
      have hxS : x ∈ S := Finset.min'_mem S hSne
      have hxlt : ∀ y ∈ S.erase x, x < y := fun y hy ↦
        lt_of_le_of_ne (Finset.min'_le S y (Finset.mem_of_mem_erase hy))
          (Finset.ne_of_mem_erase hy).symm
      have hsum_fib : (∑ c : Fin C, ((S.erase x).filter fun y ↦ col x y = c).card) =
          (S.erase x).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun y ↦ col x y) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      have hcard_er : ∑ c : Fin C, N_c c ≤ (S.erase x).card := by
        rw [Finset.card_erase_of_mem hxS]; omega
      have hex_c : ∃ c₀ : Fin C, N_c c₀ ≤ ((S.erase x).filter fun y ↦ col x y = c₀).card := by
        by_contra hall
        push Not at hall
        have hlt : (∑ c : Fin C, ((S.erase x).filter fun y ↦ col x y = c).card) <
            ∑ c : Fin C, N_c c := by
          refine Finset.sum_lt_sum (fun c _ ↦ (hall c).le)
            ⟨⟨0, hC⟩, Finset.mem_univ _, hall ⟨0, hC⟩⟩
        omega
      obtain ⟨c₀, hc₀⟩ := hex_c
      let S₁ := (S.erase x).filter fun y ↦ col x y = c₀
      obtain ⟨c, T, hTS₁, hTcard, hTmono⟩ := hN_c c₀ S₁ hc₀ col
      have hTS : T ⊆ S := hTS₁.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset x S))
      by_cases hcc : c = c₀
      · subst hcc
        have hxT : x ∉ T := fun hx ↦
          (Finset.notMem_erase x S) ((Finset.mem_filter.mp (hTS₁ hx)).1)
        refine ⟨c, insert x T, Finset.insert_subset hxS hTS, ?_, fun a ha b hb hab ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem hxT, hTcard]
          simp only [Function.update_self]
          have := hsmall c; omega
        · rcases Finset.mem_insert.mp ha with rfl | haT
          · rcases Finset.mem_insert.mp hb with rfl | hbT
            · exact absurd hab (lt_irrefl _)
            · exact (Finset.mem_filter.mp (hTS₁ hbT)).2
          · rcases Finset.mem_insert.mp hb with rfl | hbT
            · have := hxlt a (Finset.mem_filter.mp (hTS₁ haT)).1; omega
            · exact hTmono a haT b hbT hab
      · refine ⟨c, T, hTS, ?_, hTmono⟩
        simpa [Function.update, hcc] using hTcard

/-- Multicolor Ramsey theorem for ordered pairs on `Fin n`. -/
theorem exists_ordered_pair_ramsey {C : ℕ} (hC : 0 < C) (m : ℕ) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (col : Fin n → Fin n → Fin C),
      ∃ (c : Fin C) (e : Fin m ↪o Fin n), ∀ i j : Fin m, i < j → col (e i) (e j) = c := by
  obtain ⟨N, hN⟩ := exists_pair_ramsey_aux hC (∑ _ : Fin C, m) (fun _ ↦ m) rfl
  refine ⟨N, fun n hn col ↦ ?_⟩
  let colN : ℕ → ℕ → Fin C := fun a b ↦
    if ha : a < n then if hb : b < n then col ⟨a, ha⟩ ⟨b, hb⟩ else ⟨0, hC⟩ else ⟨0, hC⟩
  have hrc : N ≤ (Finset.range n).card := by rw [Finset.card_range]; exact hn
  obtain ⟨c, T, hTsub, hTcard, hTmono⟩ := hN (Finset.range n) hrc colN
  let ordT := T.orderEmbOfFin hTcard
  have hlt : ∀ i : Fin m, ordT i < n := fun i ↦
    Finset.mem_range.mp (hTsub (T.orderEmbOfFin_mem hTcard i))
  let e : Fin m ↪o Fin n :=
    { toFun := fun i ↦ ⟨ordT i, hlt i⟩
      inj' := fun i j h ↦ ordT.injective (congrArg Fin.val h)
      map_rel_iff' := fun {i j} ↦ ordT.map_rel_iff }
  refine ⟨c, e, fun i j hij ↦ ?_⟩
  have h1 := hTmono (ordT i) (T.orderEmbOfFin_mem hTcard i) (ordT j)
    (T.orderEmbOfFin_mem hTcard j) (ordT.strictMono hij)
  change col ⟨ordT i, hlt i⟩ ⟨ordT j, hlt j⟩ = c
  simpa [colN, hlt i, hlt j] using h1

/-- Multicolor bipartite Ramsey lemma: any `C`-coloring of `A × B` with `|B| ≥ C * b` and
`|A| ≥ C ^ (C * b) * a` contains a monochromatic `A' × B'` of size `(a, b)`. -/
theorem exists_bipartite_ramsey {α β : Type*}
    {C : ℕ} (hC : 0 < C) (a b : ℕ) (A : Finset α) (B : Finset β)
    (hB : C * b ≤ B.card) (hA : C ^ (C * b) * a ≤ A.card) (col : α → β → Fin C) :
    ∃ (c : Fin C) (A' : Finset α) (B' : Finset β),
      A' ⊆ A ∧ B' ⊆ B ∧ A'.card = a ∧ B'.card = b ∧
      ∀ x ∈ A', ∀ y ∈ B', col x y = c := by
  classical
  obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hB
  let eB : Fin (C * b) ≃ B₀ := (Fintype.equivFinOfCardEq (by simp [hB₀card])).symm
  let prof : α → (Fin (C * b) → Fin C) := fun x j ↦ col x (eB j).1
  have hcard_prof : Fintype.card (Fin (C * b) → Fin C) = C ^ (C * b) := by
    simp
  have hfibA : ∃ p : Fin (C * b) → Fin C, a ≤ (A.filter fun x ↦ prof x = p).card := by
    by_cases ha : a = 0
    · exact ⟨fun _ ↦ ⟨0, hC⟩, by omega⟩
    · have hsum : (∑ p : Fin (C * b) → Fin C, (A.filter fun x ↦ prof x = p).card) = A.card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := prof) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      by_contra hall
      push Not at hall
      have hle : (∑ p : Fin (C * b) → Fin C, (A.filter fun x ↦ prof x = p).card) ≤
          ∑ _p : Fin (C * b) → Fin C, (a - 1) :=
        Finset.sum_le_sum fun p _ ↦ by have := hall p; omega
      simp only [Finset.sum_const, Finset.card_univ, hcard_prof, smul_eq_mul] at hle
      have hpos : 0 < C ^ (C * b) := Nat.pow_pos hC
      have hmul : C ^ (C * b) * (a - 1) < C ^ (C * b) * a :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      omega
  obtain ⟨p, hp⟩ := hfibA
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hp
  have hfibB : ∃ c : Fin C, b ≤ (Finset.univ.filter fun j : Fin (C * b) ↦ p j = c).card := by
    by_cases hb : b = 0
    · exact ⟨⟨0, hC⟩, by omega⟩
    · have hsum : (∑ c : Fin C, (Finset.univ.filter fun j : Fin (C * b) ↦ p j = c).card) =
          C * b := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := p) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      by_contra hall
      push Not at hall
      have hle : (∑ c : Fin C, (Finset.univ.filter fun j : Fin (C * b) ↦ p j = c).card) ≤
          ∑ _c : Fin C, (b - 1) :=
        Finset.sum_le_sum fun c _ ↦ by have := hall c; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      have hmul : C * (b - 1) < C * b := Nat.mul_lt_mul_of_pos_left (by omega) hC
      omega
  obtain ⟨c, hc⟩ := hfibB
  obtain ⟨J', hJ'sub, hJ'card⟩ := Finset.exists_subset_card_eq hc
  let B' : Finset β := J'.image (fun j ↦ (eB j).1)
  have hinj : Function.Injective (fun j : Fin (C * b) ↦ (eB j).1) :=
    Subtype.val_injective.comp eB.injective
  refine ⟨c, A', B', hA'sub.trans (Finset.filter_subset _ _), ?_, hA'card, ?_, fun x hx y hy ↦ ?_⟩
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hB₀sub (eB j).2
  · rw [Finset.card_image_of_injective _ hinj, hJ'card]
  · obtain ⟨j, hjJ', rfl⟩ := Finset.mem_image.mp hy
    have hpx : prof x = p := (Finset.mem_filter.mp (hA'sub hx)).2
    have hpj : p j = c := (Finset.mem_filter.mp (hJ'sub hjJ')).2
    calc col x (eB j).1 = prof x j := rfl
      _ = p j := congrFun hpx j
      _ = c := hpj

/-! ### 2. Canonical Obstruction Graphs -/

/-- The six canonical matching and co-matching graphs on `Fin m ⊕ Fin m`: `lc` and `rc` control
whether the left and right parts are cliques (`true`) or independent sets (`false`), while `cm`
selects matching (`false`, `i = j`) vs. co-matching (`true`, `i ≠ j`) across parts. -/
@[expose]
def canonicalCrossGraph (lc rc cm : Bool) (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j ∧ lc = true
    | Sum.inr i, Sum.inr j => i ≠ j ∧ rc = true
    | Sum.inl i, Sum.inr j => if cm then i ≠ j else i = j
    | Sum.inr j, Sum.inl i => if cm then i ≠ j else i = j
  symm := ⟨fun u v h ↦ by
    rcases u with i | i <;> rcases v with j | j
    · exact ⟨h.1.symm, h.2⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun u h ↦ by rcases u with i | i <;> exact h.1 rfl⟩

/-- Left-left adjacency in `canonicalCrossGraph`. -/
theorem canonicalCrossGraph_adj_inl_inl (lc rc cm : Bool) (m : ℕ) (i j : Fin m) :
    (canonicalCrossGraph lc rc cm m).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ lc = true :=
  Iff.rfl

/-- Right-right adjacency in `canonicalCrossGraph`. -/
theorem canonicalCrossGraph_adj_inr_inr (lc rc cm : Bool) (m : ℕ) (i j : Fin m) :
    (canonicalCrossGraph lc rc cm m).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ rc = true :=
  Iff.rfl

/-- Left-right adjacency in `canonicalCrossGraph`. -/
theorem canonicalCrossGraph_adj_inl_inr (lc rc cm : Bool) (m : ℕ) (i j : Fin m) :
    (canonicalCrossGraph lc rc cm m).Adj (Sum.inl i) (Sum.inr j) ↔
      if cm then i ≠ j else i = j :=
  Iff.rfl

/-- Right-left adjacency in `canonicalCrossGraph`. -/
theorem canonicalCrossGraph_adj_inr_inl (lc rc cm : Bool) (m : ℕ) (j i : Fin m) :
    (canonicalCrossGraph lc rc cm m).Adj (Sum.inr j) (Sum.inl i) ↔
      if cm then i ≠ j else i = j :=
  Iff.rfl

@[simp]
theorem canonicalCrossGraph_adj_inl_inl_false (rc cm : Bool) (m : ℕ) (i j : Fin m) :
    ¬(canonicalCrossGraph false rc cm m).Adj (Sum.inl i) (Sum.inl j) := by
  simp [canonicalCrossGraph]

@[simp]
theorem canonicalCrossGraph_adj_inl_inl_true (rc cm : Bool) (m : ℕ) (i j : Fin m) :
    (canonicalCrossGraph true rc cm m).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  simp [canonicalCrossGraph]

@[simp]
theorem canonicalCrossGraph_adj_inr_inr_false (lc cm : Bool) (m : ℕ) (i j : Fin m) :
    ¬(canonicalCrossGraph lc false cm m).Adj (Sum.inr i) (Sum.inr j) := by
  simp [canonicalCrossGraph]

@[simp]
theorem canonicalCrossGraph_adj_inr_inr_true (lc cm : Bool) (m : ℕ) (i j : Fin m) :
    (canonicalCrossGraph lc true cm m).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := by
  simp [canonicalCrossGraph]

@[simp]
theorem canonicalCrossGraph_adj_inl_inr_false (lc rc : Bool) (m : ℕ) (i j : Fin m) :
    (canonicalCrossGraph lc rc false m).Adj (Sum.inl i) (Sum.inr j) ↔ i = j :=
  Iff.rfl

@[simp]
theorem canonicalCrossGraph_adj_inl_inr_true (lc rc : Bool) (m : ℕ) (i j : Fin m) :
    (canonicalCrossGraph lc rc true m).Adj (Sum.inl i) (Sum.inr j) ↔ i ≠ j :=
  Iff.rfl

@[simp]
theorem canonicalCrossGraph_adj_inr_inl_false (lc rc : Bool) (m : ℕ) (j i : Fin m) :
    (canonicalCrossGraph lc rc false m).Adj (Sum.inr j) (Sum.inl i) ↔ i = j :=
  Iff.rfl

@[simp]
theorem canonicalCrossGraph_adj_inr_inl_true (lc rc : Bool) (m : ℕ) (j i : Fin m) :
    (canonicalCrossGraph lc rc true m).Adj (Sum.inr j) (Sum.inl i) ↔ i ≠ j :=
  Iff.rfl

/-- `canonicalCrossGraph lc rc cm m` admits a bounded cross-degree partition with parameters
`(lc, rc, cm)`. -/
theorem hasBoundedCrossDegreePartition_canonicalCrossGraph (lc rc cm : Bool) (m : ℕ) :
    HasBoundedCrossDegreePartition (canonicalCrossGraph lc rc cm m) lc rc cm := by
  classical
  refine ⟨fun u ↦ match u with | Sum.inl _ => false | Sum.inr _ => true, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j) huv hu hv
    · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inl h)
      simp [canonicalCrossGraph, hij]
    · cases hv
    · cases hu
    · cases hu
  · rintro (i | i) (j | j) huv hu hv
    · cases hu
    · cases hu
    · cases hv
    · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inr h)
      simp [canonicalCrossGraph, hij]
  · rintro (i | j)
    · have hsub : (Finset.univ.filter fun v : Fin m ⊕ Fin m ↦
          (match v with | Sum.inl _ => false | Sum.inr _ => true) = true ∧
          (if cm then ¬(canonicalCrossGraph lc rc cm m).Adj (Sum.inl i) v
            else (canonicalCrossGraph lc rc cm m).Adj (Sum.inl i) v)) ⊆ {Sum.inr i} := by
        intro v hv
        rcases v with k | k
        · simp at hv
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [Finset.mem_singleton, Sum.inr.injEq]
          cases cm <;> simp_all [canonicalCrossGraph]
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (Finset.univ.filter fun v : Fin m ⊕ Fin m ↦
          (match v with | Sum.inl _ => false | Sum.inr _ => true) = false ∧
          (if cm then ¬(canonicalCrossGraph lc rc cm m).Adj (Sum.inr j) v
            else (canonicalCrossGraph lc rc cm m).Adj (Sum.inr j) v)) ⊆ {Sum.inl j} := by
        intro v hv
        rcases v with k | k
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [Finset.mem_singleton, Sum.inl.injEq]
          cases cm <;> simp_all [canonicalCrossGraph]
        · simp at hv
      exact (Finset.card_le_card hsub).trans (by simp)

/-- Disjoint union of `t` cliques of size `t`, on `Fin t × Fin t`. -/
@[expose]
def disjointCliquesGraph (t : ℕ) : SimpleGraph (Fin t × Fin t) where
  Adj p q := p ≠ q ∧ p.1 = q.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `disjointCliquesGraph`. -/
theorem disjointCliquesGraph_adj_iff (t : ℕ) (p q : Fin t × Fin t) :
    (disjointCliquesGraph t).Adj p q ↔ p ≠ q ∧ p.1 = q.1 :=
  Iff.rfl

@[simp]
theorem disjointCliquesGraph_adj_mk_same (t : ℕ) (i a b : Fin t) :
    (disjointCliquesGraph t).Adj (i, a) (i, b) ↔ a ≠ b := by
  simp [disjointCliquesGraph]

/-- Vertices in different clique blocks of `disjointCliquesGraph` are non-adjacent. -/
theorem not_disjointCliquesGraph_adj_of_ne_fst {t : ℕ} {p q : Fin t × Fin t} (h : p.1 ≠ q.1) :
    ¬(disjointCliquesGraph t).Adj p q :=
  fun hadj ↦ h hadj.2

/-- Uniform family of eight star/co-star Bell-jump obstruction graphs on `Fin t ⊕ (Fin t × Fin t)`.
The left part `Fin t` holds `t` centers (clique if `τCenter = true`, independent set otherwise),
the right part `Fin t × Fin t` holds `t` disjoint leaf groups of size `t` (clique if `τLeaf = true`,
independent set otherwise), and cross-edges connect `i` to `(p, j)` iff `i = p` (when
`complCross = false`) or `i ≠ p` (when `complCross = true`). -/
@[expose]
def bipartiteStarsGraph (τCenter τLeaf complCross : Bool) (t : ℕ) :
    SimpleGraph (Fin t ⊕ (Fin t × Fin t)) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j ∧ τCenter = true
    | Sum.inr p, Sum.inr q => p ≠ q ∧ τLeaf = true
    | Sum.inl i, Sum.inr p => if complCross then i ≠ p.1 else i = p.1
    | Sum.inr p, Sum.inl i => if complCross then i ≠ p.1 else i = p.1
  symm := ⟨fun u v h ↦ by
    rcases u with i | p <;> rcases v with j | q
    · exact ⟨h.1.symm, h.2⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun u h ↦ by rcases u with i | p <;> exact h.1 rfl⟩

/-- Left-left adjacency in `bipartiteStarsGraph`. -/
theorem bipartiteStarsGraph_adj_inl_inl (a b e : Bool) (t : ℕ) (i j : Fin t) :
    (bipartiteStarsGraph a b e t).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ a = true :=
  Iff.rfl

/-- Right-right adjacency in `bipartiteStarsGraph`. -/
theorem bipartiteStarsGraph_adj_inr_inr (a b e : Bool) (t : ℕ) (p q : Fin t × Fin t) :
    (bipartiteStarsGraph a b e t).Adj (Sum.inr p) (Sum.inr q) ↔ p ≠ q ∧ b = true :=
  Iff.rfl

/-- Left-right adjacency in `bipartiteStarsGraph`. -/
theorem bipartiteStarsGraph_adj_inl_inr (a b e : Bool) (t : ℕ) (i : Fin t) (p : Fin t × Fin t) :
    (bipartiteStarsGraph a b e t).Adj (Sum.inl i) (Sum.inr p) ↔
      if e then i ≠ p.1 else i = p.1 :=
  Iff.rfl

/-- Right-left adjacency in `bipartiteStarsGraph`. -/
theorem bipartiteStarsGraph_adj_inr_inl (a b e : Bool) (t : ℕ) (p : Fin t × Fin t) (i : Fin t) :
    (bipartiteStarsGraph a b e t).Adj (Sum.inr p) (Sum.inl i) ↔
      if e then i ≠ p.1 else i = p.1 :=
  Iff.rfl

/-- Complementing `bipartiteStarsGraph a b e t` negates all three Boolean parameters. -/
theorem compl_bipartiteStarsGraph_eq (a b e : Bool) (t : ℕ) :
    (bipartiteStarsGraph a b e t)ᶜ = bipartiteStarsGraph (!a) (!b) (!e) t := by
  ext (i | p) (j | q) <;> cases a <;> cases b <;> cases e <;>
    simp [SimpleGraph.compl_adj, bipartiteStarsGraph]

/-! ### 3. Twin Equivalence and the Twin-Free Ramsey Theorem -/

private def AreTwins {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

private lemma areTwins_refl {V : Type*} (G : SimpleGraph V) (u : V) : AreTwins G u u :=
  fun _ _ _ ↦ Iff.rfl

private lemma areTwins_symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : AreTwins G u v) :
    AreTwins G v u :=
  fun w hwu hwv ↦ (h w hwv hwu).symm

private lemma areTwins_trans {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : AreTwins G u v) (hvw : AreTwins G v w) : AreTwins G u w := by
  by_cases h1 : u = v
  · subst h1; exact hvw
  by_cases h2 : v = w
  · subst h2; exact huv
  by_cases h3 : u = w
  · subst h3; exact areTwins_refl G u
  have hadj_eq : G.Adj u v ↔ G.Adj v w := by
    have h1' := huv w (Ne.symm h3) (Ne.symm h2)
    have h2' := hvw u h1 h3
    rw [G.adj_comm v u, G.adj_comm w u] at h2'
    tauto
  intro z hzu hzw
  by_cases hzv : z = v
  · subst hzv
    rw [G.adj_comm w z]
    exact hadj_eq
  · exact (huv z hzu hzv).trans (hvw z hzv hzw)

private lemma exists_pairwise_not_twins_of_not_hasBoundedTwinClasses {V : Type*} [Finite V]
    {G : SimpleGraph V} {K : ℕ} (hnot : ¬HasBoundedTwinClasses G K) :
    ∃ R : Finset V, K < R.card ∧ ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬AreTwins G u v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let s : Setoid V := ⟨AreTwins G, ⟨areTwins_refl G, areTwins_symm, areTwins_trans⟩⟩
  let Q := Quotient s
  have hQcard : K < Fintype.card Q := by
    by_contra hle
    push Not at hle
    apply hnot
    let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let c : V → Fin K := fun v ↦ ⟨(eQ (Quotient.mk s v)).1, lt_of_lt_of_le (eQ _).2 hle⟩
    let adj : Fin K → Fin K → Bool := fun i j ↦
      decide (∃ u v : V, c u = i ∧ c v = j ∧ u ≠ v ∧ G.Adj u v)
    refine ⟨c, adj, fun u v huv ↦ ?_⟩
    simp only [adj, decide_eq_true_eq]
    constructor
    · intro hG; exact ⟨u, v, rfl, rfl, huv, hG⟩
    · rintro ⟨u', v', hu', hv', hne', hG'⟩
      have heq_u : AreTwins G u u' := by
        have hq : eQ (Quotient.mk s u) = eQ (Quotient.mk s u') :=
          Fin.ext (congrArg Fin.val hu').symm
        exact Quotient.exact (eQ.injective hq)
      have heq_v : AreTwins G v v' := by
        have hq : eQ (Quotient.mk s v) = eQ (Quotient.mk s v') :=
          Fin.ext (congrArg Fin.val hv').symm
        exact Quotient.exact (eQ.injective hq)
      by_cases hcls : AreTwins G u v
      · have hstep : ∀ a b c d : V, AreTwins G a b → AreTwins G a c → AreTwins G a d →
            a ≠ b → c ≠ d → (G.Adj a b ↔ G.Adj c d) := by
          intro a b c d hab hac had h1 h2
          have hbc : AreTwins G b c := areTwins_trans (areTwins_symm hab) hac
          have hbd : AreTwins G b d := areTwins_trans (areTwins_symm hab) had
          by_cases hac_eq : a = c
          · subst hac_eq
            by_cases hbd_eq : b = d
            · subst hbd_eq; rfl
            · rw [G.adj_comm a b, G.adj_comm a d]; exact hbd a h1 h2
          · by_cases hbc_eq : b = c
            · subst hbc_eq
              by_cases had_eq : a = d
              · subst had_eq; exact G.adj_comm a b
              · rw [G.adj_comm b d]; exact had b h1.symm h2
            · have h1' : G.Adj a b ↔ G.Adj a c := by
                have := hbc a h1 hac_eq
                rwa [G.adj_comm b a, G.adj_comm c a] at this
              have h2' : G.Adj a c ↔ G.Adj c d := by
                by_cases had_eq : a = d
                · subst had_eq; exact G.adj_comm a c
                · have := had c (Ne.symm hac_eq) h2
                  rw [G.adj_comm d c] at this
                  exact this
              exact h1'.trans h2'
        exact (hstep u v u' v' hcls heq_u (areTwins_trans hcls heq_v) huv hne').mpr hG'
      · have hne_vu' : v ≠ u' := fun h ↦ hcls (h ▸ heq_u)
        have h1 : G.Adj u v ↔ G.Adj u' v := by
          by_cases hu : u = u'
          · subst hu; rfl
          · exact heq_u v huv.symm hne_vu'
        have h2 : G.Adj u' v ↔ G.Adj u' v' := by
          by_cases hv : v = v'
          · subst hv; rfl
          · rw [G.adj_comm u' v, G.adj_comm u' v']
            exact heq_v u' hne_vu'.symm hne'
        exact (h1.trans h2).mpr hG'
  let R : Finset V := Finset.univ.image (fun q : Q ↦ Quotient.out q)
  have hinj : Function.Injective (fun q : Q ↦ Quotient.out q) := fun q₁ q₂ h ↦ by
    have := congrArg (Quotient.mk s) h
    simpa [Quotient.out_eq] using this
  refine ⟨R, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; exact hQcard, ?_⟩
  intro u hu v hv huv htw
  obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hv
  have hq : q₁ = q₂ := by
    have : Quotient.mk s (Quotient.out q₁) = Quotient.mk s (Quotient.out q₂) := Quotient.sound htw
    simpa [Quotient.out_eq] using this
  exact huv (congrArg Quotient.out hq)

private lemma exists_splitting_sequence {V : Type*} (G : SimpleGraph V) :
    ∀ (T : ℕ) (U : Finset V), 2 ^ (T + 1) ≤ U.card →
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬AreTwins G u v) →
      ∃ (a b : Fin T → V),
        (∀ i : Fin T, a i ∈ U) ∧
        (∀ i : Fin T, ∃ x ∈ U, ∃ y ∈ U, G.Adj x (b i) ∧ ¬G.Adj y (b i)) ∧
        Function.Injective a ∧ Function.Injective b ∧
        (∀ i : Fin T, a i ≠ b i) ∧
        (∀ i j : Fin T, i < j → a j ≠ b i) ∧
        (∀ i j : Fin T, i < j → (G.Adj (a j) (b i) ↔ ¬G.Adj (a i) (b i)))
  | 0, _, _, _ => ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | T + 1, U, hUcard, hUtw => by
    classical
    have hU2 : 2 ≤ U.card := by
      have h2le : 2 ≤ 2 ^ (T + 1 + 1) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (T + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans h2le hUcard
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    have hnot := hUtw u hu v hv huv
    unfold AreTwins at hnot
    push Not at hnot
    obtain ⟨b₀, hb₀u, hb₀v, hsplit⟩ := hnot
    let U' := U.erase b₀
    let A := U'.filter fun x ↦ G.Adj x b₀
    let B := U'.filter fun x ↦ ¬G.Adj x b₀
    have hA_ne : A.Nonempty := by
      by_cases hu_adj : G.Adj u b₀
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb₀u.symm, hu⟩, hu_adj⟩⟩
      · have hv_adj : G.Adj v b₀ := by tauto
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb₀v.symm, hv⟩, hv_adj⟩⟩
    have hB_ne : B.Nonempty := by
      by_cases hu_adj : G.Adj u b₀
      · have hv_nadj : ¬G.Adj v b₀ := by tauto
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb₀v.symm, hv⟩, hv_nadj⟩⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb₀u.symm, hu⟩, hu_adj⟩⟩
    have hsum : A.card + B.card = U'.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro x hxA hxB
        exact (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxA).2
    have hU'card : 2 ^ (T + 2) - 1 ≤ U'.card := by
      have hUc : 2 ^ (T + 2) ≤ U.card := hUcard
      dsimp only [U']
      by_cases hb₀U : b₀ ∈ U
      · rw [Finset.card_erase_of_mem hb₀U]; omega
      · rw [Finset.erase_eq_of_notMem hb₀U]; omega
    have hpow : 2 ^ (T + 2) = 2 * 2 ^ (T + 1) := by rw [pow_succ, mul_comm]
    have hstep : ∃ (U₁ : Finset V) (a₀ : V),
        U₁ ⊆ U' ∧ 2 ^ (T + 1) ≤ U₁.card ∧ a₀ ∈ U' ∧ a₀ ∉ U₁ ∧
        (∀ x ∈ U₁, G.Adj x b₀ ↔ ¬G.Adj a₀ b₀) := by
      by_cases hAB : B.card ≤ A.card
      · obtain ⟨a₀, ha₀B⟩ := hB_ne
        refine ⟨A, a₀, Finset.filter_subset _ _, by omega,
          (Finset.mem_filter.mp ha₀B).1, fun h ↦ (Finset.mem_filter.mp ha₀B).2
            (Finset.mem_filter.mp h).2, fun x hx ↦ ?_⟩
        simp [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp ha₀B).2]
      · obtain ⟨a₀, ha₀A⟩ := hA_ne
        refine ⟨B, a₀, Finset.filter_subset _ _, by omega,
          (Finset.mem_filter.mp ha₀A).1, fun h ↦ (Finset.mem_filter.mp h).2
            (Finset.mem_filter.mp ha₀A).2, fun x hx ↦ ?_⟩
        simp [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp ha₀A).2]
    obtain ⟨U₁, a₀, hU₁sub, hU₁card, ha₀U', ha₀not, hU₁adj⟩ := hstep
    have hU₁subU : U₁ ⊆ U := hU₁sub.trans (Finset.erase_subset _ _)
    obtain ⟨a₁, b₁, ha₁_mem, hb₁_split, ha₁_inj, hb₁_inj, hab₁, hgt₁, hadj₁⟩ :=
      exists_splitting_sequence G T U₁ hU₁card (fun x hx y hy hxy ↦ hUtw x (hU₁subU hx) y
        (hU₁subU hy) hxy)
    refine ⟨Fin.cons a₀ a₁, Fin.cons b₀ b₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ hU₁subU (ha₁_mem j)) i
      exact Finset.mem_of_mem_erase ha₀U'
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · obtain ⟨x, hxA⟩ := hA_ne; obtain ⟨y, hyB⟩ := hB_ne
        exact ⟨x, Finset.mem_of_mem_erase (Finset.mem_filter.mp hxA).1,
          y, Finset.mem_of_mem_erase (Finset.mem_filter.mp hyB).1,
          (Finset.mem_filter.mp hxA).2, (Finset.mem_filter.mp hyB).2⟩
      · obtain ⟨x, hx, y, hy, h1, h2⟩ := hb₁_split j
        exact ⟨x, hU₁subU hx, y, hU₁subU hy, h1, h2⟩
    · intro i j hij
      refine Fin.cases (fun h ↦ Fin.cases (fun _ ↦ rfl) (fun k hk ↦ ?_) j h)
        (fun i' h ↦ Fin.cases (fun hk ↦ ?_) (fun j' hk ↦ congrArg Fin.succ (ha₁_inj hk)) j h) i hij
      · simp only [Fin.cons_zero, Fin.cons_succ] at hk
        exact False.elim (ha₀not (hk ▸ ha₁_mem k))
      · simp only [Fin.cons_zero, Fin.cons_succ] at hk
        exact False.elim (ha₀not (hk.symm ▸ ha₁_mem i'))
    · intro i j hij
      have hb₀_ne : ∀ k : Fin T, b₀ ≠ b₁ k := fun k heq ↦ by
        obtain ⟨x, hx, y, hy, h1, h2⟩ := hb₁_split k
        rw [← heq] at h1 h2
        exact h2 ((hU₁adj y hy).mpr ((hU₁adj x hx).mp h1))
      refine Fin.cases (fun h ↦ Fin.cases (fun _ ↦ rfl) (fun k hk ↦ (hb₀_ne k hk).elim) j h)
        (fun i' h ↦ Fin.cases (fun hk ↦ (hb₀_ne i' hk.symm).elim)
          (fun j' hk ↦ congrArg Fin.succ (hb₁_inj hk)) j h) i hij
    · intro i
      refine Fin.cases ?_ hab₁ i
      exact Finset.ne_of_mem_erase ha₀U'
    · intro i j hij
      refine Fin.cases (fun h ↦ Fin.cases (fun hlt ↦ absurd hlt (lt_irrefl _))
          (fun k _ ↦ Finset.ne_of_mem_erase (hU₁sub (ha₁_mem k))) j h)
        (fun i' h ↦ Fin.cases (fun hlt ↦ absurd hlt (Nat.not_lt_zero _))
          (fun j' hlt ↦ hgt₁ i' j' (Fin.succ_lt_succ_iff.mp hlt)) j h) i hij
    · intro i j hij
      refine Fin.cases (fun h ↦ Fin.cases (fun hlt ↦ absurd hlt (lt_irrefl _))
          (fun k _ ↦ hU₁adj (a₁ k) (ha₁_mem k)) j h)
        (fun i' h ↦ Fin.cases (fun hlt ↦ absurd hlt (Nat.not_lt_zero _))
          (fun j' hlt ↦ hadj₁ i' j' (Fin.succ_lt_succ_iff.mp hlt)) j h) i hij

/-- Any pair of injective sequences with `a i ≠ b i` admits a subsequence of size at least a third
with disjoint ranges. -/
theorem exists_disjoint_subsequence {V : Type*} {T : ℕ} (a b : Fin T → V)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i, a i ≠ b i) :
    ∀ S : Finset (Fin T), ∃ I ⊆ S, S.card ≤ 3 * I.card ∧ ∀ i ∈ I, ∀ j ∈ I, a i ≠ b j := by
  classical
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : S = ∅
    · subst hS
      exact ⟨∅, Finset.Subset.refl _, by simp [← hcard],
        fun _ h _ _ ↦ absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨x, hxS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let bad := S.filter fun y ↦ y = x ∨ a y = b x ∨ b y = a x
      have hbad_card : bad.card ≤ 3 := by
        let B1 := S.filter fun y ↦ y = x
        let B2 := S.filter fun y ↦ a y = b x
        let B3 := S.filter fun y ↦ b y = a x
        have hsub : bad ⊆ B1 ∪ B2 ∪ B3 := by
          intro y hy
          simp only [bad, B1, B2, B3, Finset.mem_union, Finset.mem_filter] at hy ⊢
          tauto
        have h1 : B1.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
          rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
        have h2 : B2.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
          ha ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
        have h3 : B3.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
          hb ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3))
      let S' := S \ bad
      have hxbad : x ∈ bad := Finset.mem_filter.mpr ⟨hxS, Or.inl rfl⟩
      have hbad_sub : bad ⊆ S := Finset.filter_subset _ _
      have hS'card : S'.card < n := by
        rw [← hcard, Finset.card_sdiff_of_subset hbad_sub]
        have hpos : 0 < bad.card := Finset.card_pos.mpr ⟨x, hxbad⟩
        have hle : bad.card ≤ S.card := Finset.card_le_card hbad_sub
        omega
      obtain ⟨I', hI'sub, hI'card, hI'disj⟩ := ih S'.card hS'card S' rfl
      have hxI' : x ∉ I' := fun hx ↦ (Finset.mem_sdiff.mp (hI'sub hx)).2 hxbad
      refine ⟨insert x I', Finset.insert_subset hxS (hI'sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxI']
        have hsdiff : S'.card = S.card - bad.card := Finset.card_sdiff_of_subset hbad_sub
        omega
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with hi0 | hi' <;>
          rcases Finset.mem_insert.mp hj with hj0 | hj'
        · rw [hi0, hj0]; exact hab x
        · rw [hi0]; intro heq
          have hjS := Finset.mem_sdiff.mp (hI'sub hj')
          exact hjS.2 (Finset.mem_filter.mpr ⟨hjS.1, Or.inr (Or.inr heq.symm)⟩)
        · rw [hj0]; intro heq
          have hiS := Finset.mem_sdiff.mp (hI'sub hi')
          exact hiS.2 (Finset.mem_filter.mpr ⟨hiS.1, Or.inr (Or.inl heq)⟩)
        · exact hI'disj i hi' j hj'

/-- **Twin-Free Ramsey Theorem**: for every `m : ℕ`, there exists a twin-class threshold `K` such
that every finite simple graph with more than `K` twin equivalence classes embeds at least one of
the nine canonical factorial `m`-graphs (`canonicalCrossGraph` across `{FF, TF, TT} × {F, T}`,
`halfGraph m`, `thresholdChainGraph m`, or `coHalfGraph m`) as an induced subgraph. -/
theorem exists_canonical_factorial_embedding_of_not_hasBoundedTwinClasses (m : ℕ) :
    ∃ K : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      ¬HasBoundedTwinClasses G K →
        Nonempty (canonicalCrossGraph false false false m ↪g G) ∨
        Nonempty (canonicalCrossGraph true false false m ↪g G) ∨
        Nonempty (canonicalCrossGraph true true false m ↪g G) ∨
        Nonempty (canonicalCrossGraph false false true m ↪g G) ∨
        Nonempty (canonicalCrossGraph true false true m ↪g G) ∨
        Nonempty (canonicalCrossGraph true true true m ↪g G) ∨
        Nonempty (halfGraph m ↪g G) ∨
        Nonempty (thresholdChainGraph m ↪g G) ∨
        Nonempty (coHalfGraph m ↪g G) := by
  obtain ⟨N, hN⟩ := exists_ordered_pair_ramsey (C := 8) (by decide) (m + 1)
  let T : ℕ := 6 * N
  refine ⟨2 ^ (T + 1), fun {V} _ G hnot ↦ ?_⟩
  classical
  obtain ⟨R, hRcard, hRtw⟩ := exists_pairwise_not_twins_of_not_hasBoundedTwinClasses hnot
  obtain ⟨a₀, b₀, _, _, ha₀_inj, hb₀_inj, hab₀, _, hadj₀⟩ :=
    exists_splitting_sequence G T R (by omega) hRtw
  obtain ⟨I, _, hIcard, hIdisj⟩ :=
    exists_disjoint_subsequence a₀ b₀ ha₀_inj hb₀_inj hab₀ Finset.univ
  have hIge : 2 * N ≤ I.card := by
    simp only [Finset.card_univ, Fintype.card_fin] at hIcard; omega
  let It := I.filter fun i ↦ G.Adj (a₀ i) (b₀ i)
  let If := I.filter fun i ↦ ¬G.Adj (a₀ i) (b₀ i)
  have hIsum : It.card + If.card = I.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [It, If, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hex_c₀ : ∃ (c₀ : Bool) (J : Finset (Fin T)),
      J ⊆ I ∧ N ≤ J.card ∧ ∀ i ∈ J, (G.Adj (a₀ i) (b₀ i) ↔ c₀ = true) := by
    by_cases h : N ≤ It.card
    · exact ⟨true, It, Finset.filter_subset _ _, h, fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]⟩
    · exact ⟨false, If, Finset.filter_subset _ _, by omega, fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]⟩
  obtain ⟨c₀, J, hJI, hJcard, hJc₀⟩ := hex_c₀
  let jOrd := J.orderEmbOfFin rfl
  let a₁ : Fin J.card → V := fun i ↦ a₀ (jOrd i)
  let b₁ : Fin J.card → V := fun i ↦ b₀ (jOrd i)
  let bool3ToFin8 : Bool × Bool × Bool → Fin 8 := fun ⟨x, y, z⟩ ↦
    ⟨(if x then 4 else 0) + (if y then 2 else 0) + (if z then 1 else 0), by
      cases x <;> cases y <;> cases z <;> decide⟩
  let col : Fin J.card → Fin J.card → Fin 8 := fun i j ↦
    bool3ToFin8 (decide (G.Adj (a₁ i) (a₁ j)), decide (G.Adj (b₁ i) (b₁ j)),
      decide (G.Adj (a₁ i) (b₁ j)))
  obtain ⟨code, e, he⟩ := hN J.card hJcard col
  obtain ⟨lc, rc, u₀, hcode_eq⟩ : ∃ lc rc u₀ : Bool,
      ∀ x y z : Bool, bool3ToFin8 (x, y, z) = code → x = lc ∧ y = rc ∧ z = u₀ := by
    refine ⟨decide (4 ≤ code.1), decide (2 ≤ code.1 % 4), decide (code.1 % 2 = 1), fun x y z h ↦ ?_⟩
    have hv := congrArg Fin.val h
    dsimp only [bool3ToFin8] at hv
    cases x <;> cases y <;> cases z <;> simp at hv <;> simp [← hv]
  let a : Fin (m + 1) → V := fun i ↦ a₁ (e i)
  let b : Fin (m + 1) → V := fun i ↦ b₁ (e i)
  have ha_inj : Function.Injective a := ha₀_inj.comp (jOrd.injective.comp e.injective)
  have hb_inj : Function.Injective b := hb₀_inj.comp (jOrd.injective.comp e.injective)
  have hab_disj : ∀ i j : Fin (m + 1), a i ≠ b j := fun i j ↦
    hIdisj _ (hJI (J.orderEmbOfFin_mem rfl (e i))) _ (hJI (J.orderEmbOfFin_mem rfl (e j)))
  have ha_adj : ∀ i j : Fin (m + 1), i ≠ j → (G.Adj (a i) (a j) ↔ lc = true) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 := (hcode_eq _ _ _ (he i j hlt)).1
      change G.Adj (a₁ (e i)) (a₁ (e j)) ↔ lc = true
      rw [← h1, decide_eq_true_iff]
    · rw [G.adj_comm]
      have h1 := (hcode_eq _ _ _ (he j i hgt)).1
      change G.Adj (a₁ (e j)) (a₁ (e i)) ↔ lc = true
      rw [← h1, decide_eq_true_iff]
  have hb_adj : ∀ i j : Fin (m + 1), i ≠ j → (G.Adj (b i) (b j) ↔ rc = true) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 := (hcode_eq _ _ _ (he i j hlt)).2.1
      change G.Adj (b₁ (e i)) (b₁ (e j)) ↔ rc = true
      rw [← h1, decide_eq_true_iff]
    · rw [G.adj_comm]
      have h1 := (hcode_eq _ _ _ (he j i hgt)).2.1
      change G.Adj (b₁ (e j)) (b₁ (e i)) ↔ rc = true
      rw [← h1, decide_eq_true_iff]
  have hab_diag : ∀ i : Fin (m + 1), G.Adj (a i) (b i) ↔ c₀ = true := fun i ↦
    hJc₀ _ (J.orderEmbOfFin_mem rfl (e i))
  have hab_upper : ∀ i j : Fin (m + 1), i < j → (G.Adj (a i) (b j) ↔ u₀ = true) := by
    intro i j hij
    have h1 := (hcode_eq _ _ _ (he i j hij)).2.2
    change G.Adj (a₁ (e i)) (b₁ (e j)) ↔ u₀ = true
    rw [← h1, decide_eq_true_iff]
  have hab_lower : ∀ i j : Fin (m + 1), j < i → (G.Adj (a i) (b j) ↔ (!c₀) = true) := by
    intro i j hij
    have h1 := hadj₀ (jOrd (e j)) (jOrd (e i)) (jOrd.strictMono (e.strictMono hij))
    have h2 := hab_diag j
    cases c₀ <;> simp_all [a, b, a₁, b₁]
  -- Helper to assemble induced embeddings from `(lc, rc)` and cross relation
  have hmkCross : ∀ (cm : Bool),
      (∀ i j : Fin m, G.Adj (a i.castSucc) (b j.castSucc) ↔ (if cm then i ≠ j else i = j)) →
      Nonempty (canonicalCrossGraph false false cm m ↪g G) ∨
      Nonempty (canonicalCrossGraph true false cm m ↪g G) ∨
      Nonempty (canonicalCrossGraph true true cm m ↪g G) := by
    intro cm hcross
    let mkDirect : ∀ (l r : Bool), l = lc → r = rc → canonicalCrossGraph l r cm m ↪g G :=
      fun l r hl hr ↦
      { toFun := Sum.elim (fun i ↦ a i.castSucc) (fun j ↦ b j.castSucc)
        inj' := by
          rintro (i | i) (j | j) h
          · exact congrArg Sum.inl (Fin.castSucc_injective m (ha_inj h))
          · exact (hab_disj _ _ h).elim
          · exact (hab_disj _ _ h.symm).elim
          · exact congrArg Sum.inr (Fin.castSucc_injective m (hb_inj h))
        map_rel_iff' := by
          rintro (i | i) (j | j)
          · change G.Adj (a i.castSucc) (a j.castSucc) ↔ i ≠ j ∧ l = true
            by_cases hij : i = j
            · subst hij; simp
            · rw [ha_adj _ _ (Fin.castSucc_injective m |>.ne hij), hl]; simp [hij]
          · exact hcross i j
          · rw [G.adj_comm]; exact hcross j i
          · change G.Adj (b i.castSucc) (b j.castSucc) ↔ i ≠ j ∧ r = true
            by_cases hij : i = j
            · subst hij; simp
            · rw [hb_adj _ _ (Fin.castSucc_injective m |>.ne hij), hr]; simp [hij] }
    let mkSwap : ∀ (l r : Bool), l = rc → r = lc → canonicalCrossGraph l r cm m ↪g G :=
      fun l r hl hr ↦
      { toFun := Sum.elim (fun i ↦ b i.castSucc) (fun j ↦ a j.castSucc)
        inj' := by
          rintro (i | i) (j | j) h
          · exact congrArg Sum.inl (Fin.castSucc_injective m (hb_inj h))
          · exact (hab_disj _ _ h.symm).elim
          · exact (hab_disj _ _ h).elim
          · exact congrArg Sum.inr (Fin.castSucc_injective m (ha_inj h))
        map_rel_iff' := by
          rintro (i | i) (j | j)
          · change G.Adj (b i.castSucc) (b j.castSucc) ↔ i ≠ j ∧ l = true
            by_cases hij : i = j
            · subst hij; simp
            · rw [hb_adj _ _ (Fin.castSucc_injective m |>.ne hij), hl]; simp [hij]
          · rw [G.adj_comm]
            change G.Adj (a j.castSucc) (b i.castSucc) ↔ if cm then i ≠ j else i = j
            rw [hcross j i]; cases cm <;> simp [eq_comm]
          · change G.Adj (a i.castSucc) (b j.castSucc) ↔ if cm then j ≠ i else j = i
            rw [hcross i j]; cases cm <;> simp [eq_comm]
          · change G.Adj (a i.castSucc) (a j.castSucc) ↔ i ≠ j ∧ r = true
            by_cases hij : i = j
            · subst hij; simp
            · rw [ha_adj _ _ (Fin.castSucc_injective m |>.ne hij), hr]; simp [hij] }
    cases hlc : lc <;> cases hrc : rc
    · exact Or.inl ⟨mkDirect false false hlc.symm hrc.symm⟩
    · exact Or.inr (Or.inl ⟨mkSwap true false hrc.symm hlc.symm⟩)
    · exact Or.inr (Or.inl ⟨mkDirect true false hlc.symm hrc.symm⟩)
    · exact Or.inr (Or.inr ⟨mkDirect true true hlc.symm hrc.symm⟩)
  have hmkChain : ∀ (a' b' : Fin m → V),
      Function.Injective a' → Function.Injective b' → (∀ i j, a' i ≠ b' j) →
      (∀ i j, i ≠ j → (G.Adj (a' i) (a' j) ↔ lc = true)) →
      (∀ i j, i ≠ j → (G.Adj (b' i) (b' j) ↔ rc = true)) →
      (∀ i j : Fin m, G.Adj (a' i) (b' j) ↔ i ≤ j) →
      Nonempty (halfGraph m ↪g G) ∨ Nonempty (thresholdChainGraph m ↪g G) ∨
      Nonempty (coHalfGraph m ↪g G) := by
    intro a' b' ha' hb' hdisj' ha'adj hb'adj hch
    have hsum_inj : Function.Injective (Sum.elim a' b') := by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (ha' h)
      · exact (hdisj' _ _ h).elim
      · exact (hdisj' _ _ h.symm).elim
      · exact congrArg Sum.inr (hb' h)
    cases hlc : lc <;> cases hrc : rc
    · refine Or.inl ⟨{ toFun := Sum.elim a' b', inj' := hsum_inj, map_rel_iff' := ?_ }⟩
      rintro (i | i) (j | j)
      · by_cases hij : i = j
        · subst hij; simp
        · simp [ha'adj i j hij, hlc]
      · exact hch i j
      · rw [G.adj_comm]; exact hch j i
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hb'adj i j hij, hrc]
    · let rev : Fin m → Fin m := fun i ↦ ⟨m - 1 - i.1, by have := i.2; omega⟩
      have hrev_inj : Function.Injective rev := fun i j h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only [rev] at hv; have := i.2; have := j.2; omega)
      refine Or.inr (Or.inl ⟨{
        toFun := Sum.elim (fun i ↦ b' (rev i)) (fun i ↦ a' (rev i))
        inj' := by
          rintro (i | i) (j | j) h
          · exact congrArg Sum.inl (hrev_inj (hb' h))
          · exact (hdisj' _ _ h.symm).elim
          · exact (hdisj' _ _ h).elim
          · exact congrArg Sum.inr (hrev_inj (ha' h))
        map_rel_iff' := by
          rintro (i | i) (j | j)
          · by_cases hij : i = j
            · subst hij; simp
            · change G.Adj (b' (rev i)) (b' (rev j)) ↔ i ≠ j
              simp [hb'adj _ _ (hrev_inj.ne hij), hrc, hij]
          · rw [G.adj_comm]; change G.Adj (a' (rev j)) (b' (rev i)) ↔ i ≤ j
            rw [hch (rev j) (rev i)]
            simp only [Fin.le_def, rev]; have := i.2; have := j.2; omega
          · change G.Adj (a' (rev i)) (b' (rev j)) ↔ j ≤ i
            rw [hch (rev i) (rev j)]
            simp only [Fin.le_def, rev]; have := i.2; have := j.2; omega
          · by_cases hij : i = j
            · subst hij; simp
            · change G.Adj (a' (rev i)) (a' (rev j)) ↔ False
              simp [ha'adj _ _ (hrev_inj.ne hij), hlc] }⟩)
    · refine Or.inr (Or.inl ⟨{ toFun := Sum.elim a' b', inj' := hsum_inj, map_rel_iff' := ?_ }⟩)
      rintro (i | i) (j | j)
      · by_cases hij : i = j
        · subst hij; simp
        · simp [ha'adj i j hij, hlc, hij]
      · exact hch i j
      · rw [G.adj_comm]; exact hch j i
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hb'adj i j hij, hrc]
    · refine Or.inr (Or.inr ⟨{ toFun := Sum.elim a' b', inj' := hsum_inj, map_rel_iff' := ?_ }⟩)
      rintro (i | i) (j | j)
      · by_cases hij : i = j
        · subst hij; simp
        · simp [ha'adj i j hij, hlc, hij]
      · exact hch i j
      · rw [G.adj_comm]; exact hch j i
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hb'adj i j hij, hrc, hij]
  cases hc₀ : c₀ <;> cases hu₀ : u₀
  · -- `(false, false)`: `G.Adj (a i) (b j) ↔ j < i`, shift & reverse to `i ≤ j`
    let rev : Fin m → Fin m := fun i ↦ ⟨m - 1 - i.1, by have := i.2; omega⟩
    have hrev_inj : Function.Injective rev := fun i j h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [rev] at hv; have := i.2; have := j.2; omega)
    have hch := hmkChain (fun i ↦ a (rev i).succ) (fun j ↦ b (rev j).castSucc)
      (ha_inj.comp ((Fin.succ_injective m).comp hrev_inj))
      (hb_inj.comp ((Fin.castSucc_injective m).comp hrev_inj))
      (fun i j ↦ hab_disj _ _)
      (fun i j hij ↦ ha_adj _ _ ((Fin.succ_injective m).comp hrev_inj |>.ne hij))
      (fun i j hij ↦ hb_adj _ _ ((Fin.castSucc_injective m).comp hrev_inj |>.ne hij))
      (fun i j ↦ by
        rcases lt_trichotomy (rev i).succ (rev j).castSucc with hlt | heq | hgt
        · have h1 := hab_upper _ _ hlt
          simp only [hu₀, Bool.false_eq_true, iff_false] at h1
          have h2 : ¬(i ≤ j) := by
            simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, rev] at hlt
            simp only [Fin.le_def]; have := i.2; have := j.2; omega
          simp [h1, h2]
        · have h1 : G.Adj (a (rev i).succ) (b (rev j).castSucc) ↔ c₀ = true :=
            heq ▸ hab_diag (rev i).succ
          simp only [hc₀, Bool.false_eq_true, iff_false] at h1
          have h2 : ¬(i ≤ j) := by
            have hv := congrArg Fin.val heq
            simp only [Fin.val_succ, Fin.val_castSucc, rev] at hv
            simp only [Fin.le_def]; have := i.2; have := j.2; omega
          simp [h1, h2]
        · have h1 := hab_lower _ _ hgt
          simp only [hc₀, Bool.not_false, iff_true] at h1
          have h2 : i ≤ j := by
            simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, rev] at hgt
            simp only [Fin.le_def]; have := i.2; have := j.2; omega
          simp [h1, h2])
    rcases hch with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  · -- `(false, true)`: co-matching (`i ≠ j`)
    have hcm := hmkCross true fun i j ↦ by
      rcases lt_trichotomy i.castSucc j.castSucc with hlt | heq | hgt
      · have hne : i ≠ j := fun h ↦ absurd (h ▸ hlt) (lt_irrefl _)
        simpa [hne, hu₀] using hab_upper _ _ hlt
      · have heq' : i = j := Fin.castSucc_injective m heq
        subst heq'; simpa [hc₀] using hab_diag i.castSucc
      · have hne : i ≠ j := fun h ↦ absurd (h ▸ hgt) (lt_irrefl _)
        simpa [hne, hc₀] using hab_lower _ _ hgt
    rcases hcm with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · -- `(true, false)`: matching (`i = j`)
    have hm := hmkCross false fun i j ↦ by
      rcases lt_trichotomy i.castSucc j.castSucc with hlt | heq | hgt
      · have hne : i ≠ j := fun h ↦ absurd (h ▸ hlt) (lt_irrefl _)
        simpa [hne, hu₀] using hab_upper _ _ hlt
      · have heq' : i = j := Fin.castSucc_injective m heq
        subst heq'; simpa [hc₀] using hab_diag i.castSucc
      · have hne : i ≠ j := fun h ↦ absurd (h ▸ hgt) (lt_irrefl _)
        simpa [hne, hc₀] using hab_lower _ _ hgt
    rcases hm with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · -- `(true, true)`: chain (`i ≤ j`)
    have hch := hmkChain (fun i ↦ a i.castSucc) (fun j ↦ b j.castSucc)
      (ha_inj.comp (Fin.castSucc_injective m)) (hb_inj.comp (Fin.castSucc_injective m))
      (fun i j ↦ hab_disj _ _)
      (fun i j hij ↦ ha_adj _ _ ((Fin.castSucc_injective m).ne hij))
      (fun i j hij ↦ hb_adj _ _ ((Fin.castSucc_injective m).ne hij))
      (fun i j ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have h1 := hab_upper i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt)
          simp [h1, hu₀, le_of_lt hlt]
        · simpa [hc₀] using hab_diag i.castSucc
        · have h1 := hab_lower i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hgt)
          simp [h1, hc₀, not_le_of_gt hgt])
    rcases hch with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))


/-- Avoiding all thirteen Bell-jump obstruction patterns at parameters `(c, t)`. -/
@[expose]
def AvoidsBellObstructions {V : Type*} (G : SimpleGraph V) (c t : ℕ) : Prop :=
  ¬HasChainOfLength G c ∧
  IsEmpty (disjointCliquesGraph t ↪g G) ∧
  IsEmpty ((disjointCliquesGraph t)ᶜ ↪g G) ∧
  ∀ a b e : Bool, IsEmpty (bipartiteStarsGraph a b e t ↪g G)

/-- Complementation preserves avoidance of Bell-jump obstructions with chain bound `c + 1`. -/
theorem avoidsBellObstructions_compl {V : Type*} {G : SimpleGraph V} {c t : ℕ}
    (h : AvoidsBellObstructions G c t) : AvoidsBellObstructions Gᶜ (c + 1) t := by
  obtain ⟨hch, hK1, hK1c, hS⟩ := h
  refine ⟨fun hc ↦ ?_, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩, fun a b e ↦ ⟨fun f ↦ ?_⟩⟩
  · rcases eq_or_ne c 0 with rfl | hc0
    · exact hch (hasChainOfLength_zero G)
    · obtain ⟨a, b, hdisj, hadj⟩ := hc
      refine hch ⟨Fin.castSuccEmb.trans b, (Fin.succEmb c).trans a, ?_, fun i j ↦ ?_⟩
      · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
        exact Set.disjoint_left.mp hdisj ⟨j.succ, rfl⟩ ⟨i.castSucc, heq.symm⟩
      · have hne : a j.succ ≠ b i.castSucc := fun heq ↦
          Set.disjoint_left.mp hdisj ⟨j.succ, rfl⟩ ⟨i.castSucc, heq.symm⟩
        have h1 := hadj j.succ i.castSucc
        rw [Gᶜ.adj_comm, SimpleGraph.compl_adj] at h1
        have h2 : G.Adj (b i.castSucc) (a j.succ) ↔ ¬(j.succ ≤ i.castSucc) := by
          tauto
        change G.Adj (b i.castSucc) (a j.succ) ↔ i ≤ j
        rw [h2]; simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
  · exact hK1c.false
      { toFun := f
        inj' := f.injective
        map_rel_iff' := fun {u v} ↦ by
          by_cases huv : u = v
          · subst huv; simp
          · have h1 := f.map_adj_iff (v := u) (w := v)
            rw [SimpleGraph.compl_adj] at h1
            change G.Adj (f u) (f v) ↔ (disjointCliquesGraph t)ᶜ.Adj u v
            rw [SimpleGraph.compl_adj]
            simp [huv, f.injective.ne huv] at h1 ⊢; tauto }
  · exact hK1.false
      { toFun := f
        inj' := f.injective
        map_rel_iff' := fun {u v} ↦ by
          by_cases huv : u = v
          · subst huv; simp
          · have h1 := f.map_adj_iff (v := u) (w := v)
            rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj] at h1
            simp [huv, f.injective.ne huv] at h1; tauto }
  · exact (hS (!a) (!b) (!e)).false
      { toFun := f
        inj' := f.injective
        map_rel_iff' := fun {u v} ↦ by
          by_cases huv : u = v
          · subst huv; simp
          · rw [← compl_bipartiteStarsGraph_eq, SimpleGraph.compl_adj]
            have h1 := f.map_adj_iff (v := u) (w := v)
            rw [SimpleGraph.compl_adj] at h1
            simp [huv, f.injective.ne huv] at h1 ⊢; tauto }

/-- A finite vertex subset `S` is *homogeneous* in `G` with parity `τ` (`true` = clique,
`false` = independent set). -/
@[expose]
def IsHomogeneous {V : Type*} (G : SimpleGraph V) (S : Finset V) (τ : Bool) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.Adj u v ↔ τ = true)


/-- Shrink a subset `W` against `k` vertices `v` so each `v i` is pure to `W'`. -/
theorem exists_pure_subset_against_finset {V : Type*} (G : SimpleGraph V) :
    ∀ (k t : ℕ) (vs : Fin k → V) (W : Finset V), 2 ^ k * t ≤ W.card →
      ∃ W' ⊆ W, t ≤ W'.card ∧ ∀ i : Fin k, ∃ b : Bool, ∀ w ∈ W', G.Adj (vs i) w ↔ b = true
  | 0, t, _, W, hW => ⟨W, Finset.Subset.rfl, by simpa using hW, fun i ↦ i.elim0⟩
  | k + 1, t, vs, W, hW => by
    classical
    let W1 := W.filter fun w ↦ G.Adj (vs 0) w
    let W0 := W.filter fun w ↦ ¬G.Adj (vs 0) w
    have hsum : W1.card + W0.card = W.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [W1, W0, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro w h1 h0
        exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    have hpow : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by rw [pow_succ]; ring
    have hex : ∃ (b₀ : Bool) (Wsub : Finset V), Wsub ⊆ W ∧ 2 ^ k * t ≤ Wsub.card ∧
        ∀ w ∈ Wsub, G.Adj (vs 0) w ↔ b₀ = true := by
      by_cases h : 2 ^ k * t ≤ W1.card
      · exact ⟨true, W1, Finset.filter_subset _ _, h, fun w hw ↦ by
          simp [(Finset.mem_filter.mp hw).2]⟩
      · exact ⟨false, W0, Finset.filter_subset _ _, by omega, fun w hw ↦ by
          simp [(Finset.mem_filter.mp hw).2]⟩
    obtain ⟨b₀, Wsub, hWsub, hWsub_card, hb₀⟩ := hex
    obtain ⟨W', hW'sub, hW'card, hW'pure⟩ :=
      exists_pure_subset_against_finset G k t (fun i ↦ vs i.succ) Wsub hWsub_card
    refine ⟨W', hW'sub.trans hWsub, hW'card, fun i ↦ Fin.cases ?_ (fun j ↦ hW'pure j) i⟩
    exact ⟨b₀, fun w hw ↦ hb₀ w (hW'sub hw)⟩

end PaperLib.SimpleGraph
