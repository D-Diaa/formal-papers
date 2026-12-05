module

public import PaperLib.Combinatorics.Domination.MultiDomination
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Data.Finset.Fold
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Regular Partitions of Hypercube Graphs

This module develops $(d_1, d_2)$-regular partitions of binary hypercube graphs
`SimpleGraph.hypercubeGraph n` ($Q_n$ on `Fin n → Bool`), also known as equitable bipartitions
or $2$-colorings of $Q_n$ with quotient matrix
$\begin{pmatrix} n - d_1 & d_1 \\ d_2 & n - d_2 \end{pmatrix}$:

1. **Definitions, characterizations, and degree-counting identities**:
   `PaperLib.SimpleGraph.IsRegularPartition` and `PaperLib.SimpleGraph.HasRegularPartition`,
   characterizations via `Set.ncard`, `Finset.filter`, and `SimpleGraph.relDegree`, symmetry and
   complementation, links to multiple domination (`SimpleGraph.IsMultiDominatingSet`), bipartite
   edge double counting (`PaperLib.SimpleGraph.IsRegularPartition.card_mul_eq_card_mul`,
   `PaperLib.SimpleGraph.IsRegularPartition.add_mul_card_eq`,
   `PaperLib.SimpleGraph.IsRegularPartition.card_eq_of_add_pos`), nonemptiness and degree upper
   bounds, and regularity of the induced subgraphs on the two parts.
2. **Necessary conditions and structural constructions**:
   - `PaperLib.SimpleGraph.exists_add_eq_gcd_mul_two_pow_of_hasRegularPartition`: divisibility
     necessary condition $d_1 + d_2 = \gcd(d_1, d_2) \cdot 2^s$ with $s \le n$.
   - `PaperLib.SimpleGraph.HasRegularPartition.mono`: coordinate-extension lifting from $Q_n$ to
     $Q_m$ for $n \le m$.
   - `PaperLib.SimpleGraph.HasRegularPartition.mul`: block-parity scaling $(n, d_1, d_2) \mapsto
     (t n, t d_1, t d_2)$.
   - `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_one`: syndrome-code construction
     realizing $(2^s - 1, t, 2^s - t)$ for $t \le 2^s$.
   - `PaperLib.SimpleGraph.hasRegularPartition_self` and
     `PaperLib.SimpleGraph.hasRegularPartition_zero_right`: bipartite parity partitions $(n, n, n)$
     and trivial partitions $(n, 0, d)$.
3. **Concrete witnesses**: positive witnesses on $Q_1$ (`(1, 1)`) and $Q_3$ (`(3, 1)` via
   antipodal all-constant vertices), and negative witnesses on $Q_2$ (`¬ HasRegularPartition 2 3 1`
   and `¬ HasRegularPartition 2 2 1`).

## Main definitions

* `PaperLib.SimpleGraph.IsRegularPartition`: `(d₁, d₂)`-regular bipartitions of $Q_n$.
* `PaperLib.SimpleGraph.HasRegularPartition`: existence predicate for `(d₁, d₂)`-regular
  bipartitions of $Q_n$.

## Main results

* `PaperLib.SimpleGraph.isRegularPartition_iff`,
  `PaperLib.SimpleGraph.isRegularPartition_iff_ncard`,
  `PaperLib.SimpleGraph.isRegularPartition_iff_card_filter`,
  `PaperLib.SimpleGraph.isRegularPartition_iff_card_filter_set`,
  `PaperLib.SimpleGraph.isRegularPartition_iff_relDegree`,
  `PaperLib.SimpleGraph.IsRegularPartition.symm`, `PaperLib.SimpleGraph.isRegularPartition_comm`,
  `PaperLib.SimpleGraph.IsRegularPartition.compl_eq`,
  `PaperLib.SimpleGraph.IsRegularPartition.isMultiDominatingSet`,
  `PaperLib.SimpleGraph.IsRegularPartition.card_mul_eq_card_mul`,
  `PaperLib.SimpleGraph.IsRegularPartition.add_mul_card_eq`,
  `PaperLib.SimpleGraph.IsRegularPartition.card_eq_of_add_pos`,
  `PaperLib.SimpleGraph.IsRegularPartition.induce_isRegularOfDegree_right`,
  `PaperLib.SimpleGraph.IsRegularPartition.induce_isRegularOfDegree_left`: characterizations,
  double-counting identities, domination links, and induced regularity.
* `PaperLib.SimpleGraph.HasRegularPartition.symm`, `PaperLib.SimpleGraph.hasRegularPartition_comm`,
  `PaperLib.SimpleGraph.hasRegularPartition_zero_right`,
  `PaperLib.SimpleGraph.hasRegularPartition_zero_left`,
  `PaperLib.SimpleGraph.hasRegularPartition_self`,
  `PaperLib.SimpleGraph.hasRegularPartition_zero_iff`: symmetry, trivial partitions, parity
  partitions, and the $Q_0$ characterization.
* `PaperLib.SimpleGraph.exists_add_eq_gcd_mul_two_pow_of_hasRegularPartition`,
  `PaperLib.SimpleGraph.HasRegularPartition.mono`,
  `PaperLib.SimpleGraph.HasRegularPartition.mul`,
  `PaperLib.SimpleGraph.hasRegularPartition_two_pow_sub_one`,
  `PaperLib.SimpleGraph.exists_isRegularPartition_two_pow_sub_one_nonempty`: power-of-two
  necessary condition, coordinate lifting, block-parity scaling, and syndrome-code partitions.
* `PaperLib.SimpleGraph.hasRegularPartition_one_one_one`,
  `PaperLib.SimpleGraph.isRegularPartition_three_three_one`,
  `PaperLib.SimpleGraph.hasRegularPartition_three_three_one`,
  `PaperLib.SimpleGraph.not_hasRegularPartition_two_three_one`,
  `PaperLib.SimpleGraph.not_hasRegularPartition_two_two_one`: positive and negative witnesses on
  $Q_1$, $Q_2$, and $Q_3$.

## References

* D. G. Fon-Der-Flaass, *Perfect 2-colorings of a hypercube*, Siberian Mathematical Journal 48
  (2007), no. 4, 740–745, doi:10.1007/s11202-007-0075-4.
* D. M. Cardoso, C. Delorme, and P. Rama, *Laplacian eigenvectors and eigenvalues and almost
  equitable partitions*, European Journal of Combinatorics 28 (2007), no. 3, 665–673,
  doi:10.1016/j.ejc.2005.03.006.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2011,
  doi:10.1007/978-1-4614-1939-6.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Vol. 184, Springer, New York,
  1998, doi:10.1007/978-1-4612-0619-4.
-/

public section

namespace PaperLib.SimpleGraph

open Finset Function _root_.SimpleGraph

/-! ### 1. Regular Partitions of Hypercube Graphs -/

section RegularPartition

/-- A partition `(V₁, V₂)` of the vertex set `Fin n → Bool` of `SimpleGraph.hypercubeGraph n` is
**`(d₁, d₂)`-regular** if `V₁` and `V₂` are disjoint sets covering `Set.univ`, every vertex in
`V₁` has exactly `d₁` neighbors in `V₂`, and every vertex in `V₂` has exactly `d₂` neighbors in
`V₁`. -/
@[expose] def IsRegularPartition (n d₁ d₂ : ℕ) (V₁ V₂ : Set (Fin n → Bool)) : Prop :=
  Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
    (∀ x ∈ V₁, ((hypercubeGraph n).neighborSet x ∩ V₂).encard = d₁) ∧
    (∀ x ∈ V₂, ((hypercubeGraph n).neighborSet x ∩ V₁).encard = d₂)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsRegularPartition`. -/
theorem isRegularPartition_def (n d₁ d₂ : ℕ) (V₁ V₂ : Set (Fin n → Bool)) :
    IsRegularPartition n d₁ d₂ V₁ V₂ =
      (Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        (∀ x ∈ V₁, ((hypercubeGraph n).neighborSet x ∩ V₂).encard = d₁) ∧
        (∀ x ∈ V₂, ((hypercubeGraph n).neighborSet x ∩ V₁).encard = d₂)) := rfl

/-- Logical equivalence unfolding `PaperLib.SimpleGraph.IsRegularPartition`. -/
theorem isRegularPartition_iff {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)} :
    IsRegularPartition n d₁ d₂ V₁ V₂ ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        (∀ x ∈ V₁, ((hypercubeGraph n).neighborSet x ∩ V₂).encard = d₁) ∧
        (∀ x ∈ V₂, ((hypercubeGraph n).neighborSet x ∩ V₁).encard = d₂) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsRegularPartition` using `Set.ncard` in place of
`Set.encard`. -/
theorem isRegularPartition_iff_ncard {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)} :
    IsRegularPartition n d₁ d₂ V₁ V₂ ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        (∀ x ∈ V₁, ((hypercubeGraph n).neighborSet x ∩ V₂).ncard = d₁) ∧
        (∀ x ∈ V₂, ((hypercubeGraph n).neighborSet x ∩ V₁).ncard = d₂) := by
  rw [isRegularPartition_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun x _ ↦ ?_
    rw [← ((hypercubeGraph n).neighborSet x ∩ V₂).toFinite.cast_ncard_eq, Nat.cast_inj]
  · refine forall₂_congr fun x _ ↦ ?_
    rw [← ((hypercubeGraph n).neighborSet x ∩ V₁).toFinite.cast_ncard_eq, Nat.cast_inj]

/-- Characterization of `PaperLib.SimpleGraph.IsRegularPartition` on decidable vertex subsets via
`Finset.filter` counts over `Finset.univ`. -/
theorem isRegularPartition_iff_card_filter_set {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)] :
    IsRegularPartition n d₁ d₂ V₁ V₂ ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        (∀ x ∈ V₁, #{y : Fin n → Bool | (hypercubeGraph n).Adj x y ∧ y ∈ V₂} = d₁) ∧
        (∀ x ∈ V₂, #{y : Fin n → Bool | (hypercubeGraph n).Adj x y ∧ y ∈ V₁} = d₂) := by
  rw [isRegularPartition_iff_ncard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun x _ ↦ ?_
    have hcoe : (↑(Finset.univ.filter fun y ↦ (hypercubeGraph n).Adj x y ∧ y ∈ V₂) :
        Set (Fin n → Bool)) = (hypercubeGraph n).neighborSet x ∩ V₂ := by
      ext y; simp [mem_neighborSet]
    rw [← Set.ncard_coe_finset, hcoe]
  · refine forall₂_congr fun x _ ↦ ?_
    have hcoe : (↑(Finset.univ.filter fun y ↦ (hypercubeGraph n).Adj x y ∧ y ∈ V₁) :
        Set (Fin n → Bool)) = (hypercubeGraph n).neighborSet x ∩ V₁ := by
      ext y; simp [mem_neighborSet]
    rw [← Set.ncard_coe_finset, hcoe]

/-- Characterization of `PaperLib.SimpleGraph.IsRegularPartition` for a pair of `Finset` vertex
parts via `SimpleGraph.relDegree`. -/
theorem isRegularPartition_iff_relDegree {n d₁ d₂ : ℕ} {V₁ V₂ : Finset (Fin n → Bool)} :
    IsRegularPartition n d₁ d₂ (V₁ : Set (Fin n → Bool)) (V₂ : Set (Fin n → Bool)) ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
        (∀ x ∈ V₁, (hypercubeGraph n).relDegree x V₂ = d₁) ∧
        (∀ x ∈ V₂, (hypercubeGraph n).relDegree x V₁ = d₂) := by
  rw [isRegularPartition_iff, Finset.disjoint_coe, ← Finset.coe_union, Finset.coe_eq_univ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun x _ ↦ ?_
    rw [← (hypercubeGraph n).coe_relDegree_eq_encard_inter x V₂, Nat.cast_inj]
  · refine forall₂_congr fun x _ ↦ ?_
    rw [← (hypercubeGraph n).coe_relDegree_eq_encard_inter x V₁, Nat.cast_inj]

/-- Characterization of `PaperLib.SimpleGraph.IsRegularPartition` for a pair of `Finset` vertex
parts via `Finset.filter` counts. -/
theorem isRegularPartition_iff_card_filter {n d₁ d₂ : ℕ} {V₁ V₂ : Finset (Fin n → Bool)} :
    IsRegularPartition n d₁ d₂ (V₁ : Set (Fin n → Bool)) (V₂ : Set (Fin n → Bool)) ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
        (∀ x ∈ V₁, #{y ∈ V₂ | (hypercubeGraph n).Adj x y} = d₁) ∧
        (∀ x ∈ V₂, #{y ∈ V₁ | (hypercubeGraph n).Adj x y} = d₂) := by
  rw [isRegularPartition_iff_relDegree]
  simp_rw [relDegree_eq_card_filter]

/-- Symmetry of `PaperLib.SimpleGraph.IsRegularPartition`: swapping the parts swaps `d₁` and
`d₂`. -/
theorem IsRegularPartition.symm {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) : IsRegularPartition n d₂ d₁ V₂ V₁ :=
  ⟨h.1.symm, Set.union_comm V₁ V₂ ▸ h.2.1, h.2.2.2, h.2.2.1⟩

/-- Commutativity equivalence for `PaperLib.SimpleGraph.IsRegularPartition`. -/
theorem isRegularPartition_comm {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)} :
    IsRegularPartition n d₁ d₂ V₁ V₂ ↔ IsRegularPartition n d₂ d₁ V₂ V₁ :=
  ⟨IsRegularPartition.symm, IsRegularPartition.symm⟩

/-- The parts of a regular partition form Boolean complements (`IsCompl V₁ V₂`). -/
theorem IsRegularPartition.isCompl {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) : IsCompl V₁ V₂ :=
  ⟨h.1, codisjoint_iff.mpr h.2.1⟩

/-- In a regular partition `(V₁, V₂)`, the second part equals the complement `V₁ᶜ`. -/
theorem IsRegularPartition.compl_eq {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) : V₁ᶜ = V₂ :=
  h.isCompl.compl_eq

/-- In a regular partition `(V₁, V₂)`, the first part equals the complement `V₂ᶜ`. -/
theorem IsRegularPartition.compl_eq_left {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) : V₂ᶜ = V₁ :=
  h.symm.compl_eq

@[simp, grind =]
theorem isRegularPartition_univ_empty_iff {n d₁ d₂ : ℕ} :
    IsRegularPartition n d₁ d₂ Set.univ ∅ ↔ d₁ = 0 := by
  rw [isRegularPartition_iff]
  refine ⟨fun ⟨_, _, h₁, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hx := h₁ (fun _ ↦ false) (Set.mem_univ _)
    simp only [Set.inter_empty, Set.encard_empty] at hx
    exact Nat.cast_eq_zero.mp hx.symm
  · subst h
    refine ⟨disjoint_bot_right, Set.union_empty _, fun _ _ ↦ by simp, fun _ hmem ↦ hmem.elim⟩

@[simp, grind =]
theorem isRegularPartition_empty_univ_iff {n d₁ d₂ : ℕ} :
    IsRegularPartition n d₁ d₂ ∅ Set.univ ↔ d₂ = 0 := by
  rw [isRegularPartition_comm, isRegularPartition_univ_empty_iff]

/-- In a `(d₁, d₂)`-regular partition `(V₁, V₂)`, the second part `V₂` is a `d₁`-dominating set
of `hypercubeGraph n`. -/
theorem IsRegularPartition.isMultiDominatingSet {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) :
    (hypercubeGraph n).IsMultiDominatingSet d₁ V₂ := fun x hx ↦ by
  have hx₁ : x ∈ V₁ := by rwa [← h.compl_eq_left]
  exact (h.2.2.1 x hx₁).ge

/-- In a `(d₁, d₂)`-regular partition `(V₁, V₂)`, the first part `V₁` is a `d₂`-dominating set
of `hypercubeGraph n`. -/
theorem IsRegularPartition.isMultiDominatingSet_left {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) :
    (hypercubeGraph n).IsMultiDominatingSet d₂ V₁ :=
  h.symm.isMultiDominatingSet

/-- If `0 < d₁` in a `(d₁, d₂)`-regular partition `(V₁, V₂)`, then `V₂` is nonempty. -/
theorem IsRegularPartition.nonempty_right_of_pos {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) (hd₁ : 0 < d₁) : V₂.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hV₁ : V₁ = Set.univ := by rw [← h.compl_eq_left, hempty, Set.compl_empty]
  subst hempty hV₁
  have hzero := isRegularPartition_univ_empty_iff.mp h
  omega

/-- If `0 < d₂` in a `(d₁, d₂)`-regular partition `(V₁, V₂)`, then `V₁` is nonempty. -/
theorem IsRegularPartition.nonempty_left_of_pos {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) (hd₂ : 0 < d₂) : V₁.Nonempty :=
  h.symm.nonempty_right_of_pos hd₂

/-- If `V₁` is nonempty in a `(d₁, d₂)`-regular partition of `Q_n`, then `d₁ ≤ n`. -/
theorem IsRegularPartition.le_left {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) (hV₁ : V₁.Nonempty) : d₁ ≤ n := by
  obtain ⟨x, hx⟩ := hV₁
  have hsub : (hypercubeGraph n).neighborSet x ∩ V₂ ⊆ (hypercubeGraph n).neighborSet x :=
    Set.inter_subset_left
  have hle := (h.2.2.1 x hx).symm.le.trans (Set.encard_le_encard hsub)
  rw [encard_neighborSet, degree_hypercubeGraph, Nat.cast_le] at hle
  exact hle

/-- If `V₂` is nonempty in a `(d₁, d₂)`-regular partition of `Q_n`, then `d₂ ≤ n`. -/
theorem IsRegularPartition.le_right {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) (hV₂ : V₂.Nonempty) : d₂ ≤ n :=
  h.symm.le_left hV₂

/-- If `0 < d₂` in a `(d₁, d₂)`-regular partition of `Q_n`, then `d₁ ≤ n`. -/
theorem IsRegularPartition.le_of_pos_right {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) (hd₂ : 0 < d₂) : d₁ ≤ n :=
  h.le_left (h.nonempty_left_of_pos hd₂)

/-- If `0 < d₁` in a `(d₁, d₂)`-regular partition of `Q_n`, then `d₂ ≤ n`. -/
theorem IsRegularPartition.le_of_pos_left {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) (hd₁ : 0 < d₁) : d₂ ≤ n :=
  h.le_right (h.nonempty_right_of_pos hd₁)

/-- **Bipartite edge double-counting identity**: for any `(d₁, d₂)`-regular partition `(V₁, V₂)`
given as `Finset`s, `d₁ * V₁.card = d₂ * V₂.card`. -/
theorem IsRegularPartition.card_mul_eq_card_mul {n d₁ d₂ : ℕ} {V₁ V₂ : Finset (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ (V₁ : Set (Fin n → Bool)) (V₂ : Set (Fin n → Bool))) :
    d₁ * V₁.card = d₂ * V₂.card := by
  obtain ⟨_, _, h₁, h₂⟩ := isRegularPartition_iff_card_filter.mp h
  have hdc := Finset.card_mul_eq_card_mul (hypercubeGraph n).Adj (s := V₁) (t := V₂)
    (m := d₁) (n := d₂)
    (fun x hx ↦ by simpa [Finset.bipartiteAbove] using h₁ x hx)
    (fun y hy ↦ by simpa [Finset.bipartiteBelow, adj_comm] using h₂ y hy)
  linarith

/-- `Set.ncard` form of the bipartite edge double-counting identity `d₁ * V₁.ncard = d₂ * V₂.ncard`.
-/
theorem IsRegularPartition.ncard_mul_eq_ncard_mul {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) :
    d₁ * V₁.ncard = d₂ * V₂.ncard := by
  classical
  have hfin : IsRegularPartition n d₁ d₂
      ((V₁.toFinset : Finset (Fin n → Bool)) : Set (Fin n → Bool))
      ((V₂.toFinset : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    simpa [Set.coe_toFinset] using h
  have hc₁ : V₁.toFinset.card = V₁.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hc₂ : V₂.toFinset.card = V₂.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [← hc₁, ← hc₂]
  exact hfin.card_mul_eq_card_mul

/-- Cleared-denominator cardinality identities `(d₁ + d₂) * V₂.card = d₁ * 2 ^ n` and
`(d₁ + d₂) * V₁.card = d₂ * 2 ^ n` for any `(d₁, d₂)`-regular partition `(V₁, V₂)`. -/
theorem IsRegularPartition.add_mul_card_eq {n d₁ d₂ : ℕ} {V₁ V₂ : Finset (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ (V₁ : Set (Fin n → Bool)) (V₂ : Set (Fin n → Bool))) :
    (d₁ + d₂) * V₂.card = d₁ * 2 ^ n ∧ (d₁ + d₂) * V₁.card = d₂ * 2 ^ n := by
  have hmul := h.card_mul_eq_card_mul
  obtain ⟨hdisj, huniv, _, _⟩ := isRegularPartition_iff_card_filter.mp h
  have hsum : V₁.card + V₂.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  constructor
  · calc
      (d₁ + d₂) * V₂.card = d₁ * V₂.card + d₂ * V₂.card := by ring
      _ = d₁ * V₂.card + d₁ * V₁.card := by rw [hmul]
      _ = d₁ * (V₁.card + V₂.card) := by ring
      _ = d₁ * 2 ^ n := by rw [hsum]
  · calc
      (d₁ + d₂) * V₁.card = d₁ * V₁.card + d₂ * V₁.card := by ring
      _ = d₂ * V₂.card + d₂ * V₁.card := by rw [hmul]
      _ = d₂ * (V₁.card + V₂.card) := by ring
      _ = d₂ * 2 ^ n := by rw [hsum]

/-- Exact part cardinalities when `0 < d₁ + d₂`: `V₂.card = d₁ * 2 ^ n / (d₁ + d₂)` and
`V₁.card = d₂ * 2 ^ n / (d₁ + d₂)`. -/
theorem IsRegularPartition.card_eq_of_add_pos {n d₁ d₂ : ℕ} {V₁ V₂ : Finset (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ (V₁ : Set (Fin n → Bool)) (V₂ : Set (Fin n → Bool)))
    (hpos : 0 < d₁ + d₂) :
    V₂.card = d₁ * 2 ^ n / (d₁ + d₂) ∧ V₁.card = d₂ * 2 ^ n / (d₁ + d₂) := by
  obtain ⟨h₂, h₁⟩ := h.add_mul_card_eq
  exact ⟨Nat.eq_div_of_mul_eq_right hpos.ne' h₂, Nat.eq_div_of_mul_eq_right hpos.ne' h₁⟩

/-- `Set.ncard` form of the cleared-denominator cardinality identities
`(d₁ + d₂) * V₂.ncard = d₁ * 2 ^ n` and `(d₁ + d₂) * V₁.ncard = d₂ * 2 ^ n`. -/
theorem IsRegularPartition.add_mul_ncard_eq {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) :
    (d₁ + d₂) * V₂.ncard = d₁ * 2 ^ n ∧ (d₁ + d₂) * V₁.ncard = d₂ * 2 ^ n := by
  classical
  have hfin : IsRegularPartition n d₁ d₂
      ((V₁.toFinset : Finset (Fin n → Bool)) : Set (Fin n → Bool))
      ((V₂.toFinset : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    simpa [Set.coe_toFinset] using h
  have hc₁ : V₁.toFinset.card = V₁.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hc₂ : V₂.toFinset.card = V₂.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [← hc₁, ← hc₂]
  exact hfin.add_mul_card_eq

/-- For any vertex `v` in `V₂`, its degree in the induced subgraph `(hypercubeGraph n).induce V₂`
satisfies `((hypercubeGraph n).induce V₂).degree v + d₂ = n`. -/
theorem IsRegularPartition.degree_induce_right_add {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) [((hypercubeGraph n).induce V₂).LocallyFinite]
    (v : V₂) : ((hypercubeGraph n).induce V₂).degree v + d₂ = n := by
  classical
  have hequiv : ((hypercubeGraph n).induce V₂).neighborSet v ≃
      ↑((hypercubeGraph n).neighborSet v.1 ∩ V₂) :=
    { toFun := fun w ↦ ⟨w.1.1, w.2, w.1.2⟩
      invFun := fun u ↦ ⟨⟨u.1, u.2.2⟩, u.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdeg_eq : ((hypercubeGraph n).induce V₂).degree v =
      ((hypercubeGraph n).neighborSet v.1 ∩ V₂).ncard := by
    rw [← card_neighborSet_eq_degree, Fintype.card_congr hequiv, Set.fintypeCard_eq_ncard]
  have hdisj : Disjoint ((hypercubeGraph n).neighborSet v.1 ∩ V₁)
      ((hypercubeGraph n).neighborSet v.1 ∩ V₂) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right h.1
  have hunion : ((hypercubeGraph n).neighborSet v.1 ∩ V₁) ∪
      ((hypercubeGraph n).neighborSet v.1 ∩ V₂) = (hypercubeGraph n).neighborSet v.1 := by
    rw [← Set.inter_union_distrib_left, h.2.1, Set.inter_univ]
  have hsum : ((hypercubeGraph n).neighborSet v.1 ∩ V₁).ncard +
      ((hypercubeGraph n).neighborSet v.1 ∩ V₂).ncard = n := by
    rw [← Set.ncard_union_eq hdisj, hunion, ncard_neighborSet, degree_hypercubeGraph]
  have hd₂ : ((hypercubeGraph n).neighborSet v.1 ∩ V₁).ncard = d₂ :=
    (isRegularPartition_iff_ncard.mp h).2.2.2 v.1 v.2
  omega

/-- For any vertex `v` in `V₁`, its degree in the induced subgraph `(hypercubeGraph n).induce V₁`
satisfies `((hypercubeGraph n).induce V₁).degree v + d₁ = n`. -/
theorem IsRegularPartition.degree_induce_left_add {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) [((hypercubeGraph n).induce V₁).LocallyFinite]
    (v : V₁) : ((hypercubeGraph n).induce V₁).degree v + d₁ = n :=
  h.symm.degree_induce_right_add v

/-- The induced subgraph `(hypercubeGraph n).induce V₂` on the second part of a `(d₁, d₂)`-regular
partition is `(n - d₂)`-regular (note that `d₂ ≤ n` holds whenever `V₂` is nonempty). -/
theorem IsRegularPartition.induce_isRegularOfDegree_right {n d₁ d₂ : ℕ}
    {V₁ V₂ : Set (Fin n → Bool)} (h : IsRegularPartition n d₁ d₂ V₁ V₂)
    [((hypercubeGraph n).induce V₂).LocallyFinite] :
    ((hypercubeGraph n).induce V₂).IsRegularOfDegree (n - d₂) := fun v ↦ by
  have hsum := h.degree_induce_right_add v
  omega

/-- The induced subgraph `(hypercubeGraph n).induce V₁` on the first part of a `(d₁, d₂)`-regular
partition is `(n - d₁)`-regular (note that `d₁ ≤ n` holds whenever `V₁` is nonempty). -/
theorem IsRegularPartition.induce_isRegularOfDegree_left {n d₁ d₂ : ℕ}
    {V₁ V₂ : Set (Fin n → Bool)} (h : IsRegularPartition n d₁ d₂ V₁ V₂)
    [((hypercubeGraph n).induce V₁).LocallyFinite] :
    ((hypercubeGraph n).induce V₁).IsRegularOfDegree (n - d₁) :=
  h.symm.induce_isRegularOfDegree_right

/-- Existence of a `(d₁, d₂)`-regular partition of the `n`-dimensional hypercube graph
`SimpleGraph.hypercubeGraph n`. -/
@[expose] def HasRegularPartition (n d₁ d₂ : ℕ) : Prop :=
  ∃ V₁ V₂, IsRegularPartition n d₁ d₂ V₁ V₂

/-- Definitional expansion of `PaperLib.SimpleGraph.HasRegularPartition`. -/
theorem hasRegularPartition_def (n d₁ d₂ : ℕ) :
    HasRegularPartition n d₁ d₂ = ∃ V₁ V₂, IsRegularPartition n d₁ d₂ V₁ V₂ := rfl

/-- Logical equivalence unfolding `PaperLib.SimpleGraph.HasRegularPartition`. -/
theorem hasRegularPartition_iff {n d₁ d₂ : ℕ} :
    HasRegularPartition n d₁ d₂ ↔ ∃ V₁ V₂, IsRegularPartition n d₁ d₂ V₁ V₂ := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.HasRegularPartition` via `Finset` parts. -/
theorem hasRegularPartition_iff_finset {n d₁ d₂ : ℕ} :
    HasRegularPartition n d₁ d₂ ↔
      ∃ V₁ V₂ : Finset (Fin n → Bool),
        IsRegularPartition n d₁ d₂ (V₁ : Set (Fin n → Bool)) (V₂ : Set (Fin n → Bool)) := by
  classical
  refine ⟨fun ⟨V₁, V₂, h⟩ ↦ ⟨V₁.toFinset, V₂.toFinset, by simpa [Set.coe_toFinset] using h⟩,
    fun ⟨V₁, V₂, h⟩ ↦ ⟨V₁, V₂, h⟩⟩

/-- Symmetry of `PaperLib.SimpleGraph.HasRegularPartition`: swapping `d₁` and `d₂`. -/
theorem HasRegularPartition.symm {n d₁ d₂ : ℕ} (h : HasRegularPartition n d₁ d₂) :
    HasRegularPartition n d₂ d₁ :=
  let ⟨V₁, V₂, hpart⟩ := h
  ⟨V₂, V₁, hpart.symm⟩

/-- Commutativity equivalence for `PaperLib.SimpleGraph.HasRegularPartition`. -/
theorem hasRegularPartition_comm {n d₁ d₂ : ℕ} :
    HasRegularPartition n d₁ d₂ ↔ HasRegularPartition n d₂ d₁ :=
  ⟨HasRegularPartition.symm, HasRegularPartition.symm⟩

/-- Every hypercube `Q_n` admits a trivial `(0, d)`-regular partition `(Set.univ, ∅)`. -/
@[simp]
theorem hasRegularPartition_zero_right (n d : ℕ) : HasRegularPartition n 0 d :=
  ⟨Set.univ, ∅, isRegularPartition_univ_empty_iff.mpr rfl⟩

/-- Every hypercube `Q_n` admits a trivial `(d, 0)`-regular partition `(∅, Set.univ)`. -/
@[simp]
theorem hasRegularPartition_zero_left (n d : ℕ) : HasRegularPartition n d 0 :=
  (hasRegularPartition_zero_right n d).symm

/-- `Q_0` admits a `(d₁, d₂)`-regular partition if and only if `d₁ = 0 ∨ d₂ = 0`. -/
@[simp, grind =]
theorem hasRegularPartition_zero_iff {d₁ d₂ : ℕ} :
    HasRegularPartition 0 d₁ d₂ ↔ d₁ = 0 ∨ d₂ = 0 := by
  refine ⟨fun ⟨V₁, V₂, h⟩ ↦ ?_, fun h ↦ h.elim
    (fun h₁ ↦ h₁ ▸ hasRegularPartition_zero_right 0 d₂)
    (fun h₂ ↦ h₂ ▸ hasRegularPartition_zero_left 0 d₁)⟩
  have huniv := Set.eq_univ_iff_forall.mp h.2.1 Fin.elim0
  rcases huniv with hmem₁ | hmem₂
  · left
    have hV₁ : V₁ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      have : x = Fin.elim0 := Subsingleton.elim x _
      exact this ▸ hmem₁
    have hV₂ : V₂ = ∅ := by rw [← h.compl_eq, hV₁, Set.compl_univ]
    rw [hV₁, hV₂, isRegularPartition_univ_empty_iff] at h
    exact h
  · right
    have hV₂ : V₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      have : x = Fin.elim0 := Subsingleton.elim x _
      exact this ▸ hmem₂
    have hV₁ : V₁ = ∅ := by rw [← h.compl_eq_left, hV₂, Set.compl_univ]
    rw [hV₁, hV₂, isRegularPartition_empty_univ_iff] at h
    exact h

/-- Every hypercube `Q_n` admits an `(n, n)`-regular partition by parity of Hamming weight. -/
@[simp]
theorem hasRegularPartition_self (n : ℕ) : HasRegularPartition n n n := by
  let V₁ : Set (Fin n → Bool) := {x | Even #{i : Fin n | x i = true}}
  let V₂ : Set (Fin n → Bool) := {x | Odd #{i : Fin n | x i = true}}
  have hflip : ∀ {x y : Fin n → Bool}, (hypercubeGraph n).Adj x y →
      (x ∈ V₁ ↔ y ∈ V₂) := by
    intro x y hadj
    obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
    change Even #{j | x j = true} ↔ Odd #{j | Function.update x i (!x i) j = true}
    by_cases hxi : x i = true
    · have herase : (Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
          (Finset.univ.filter fun j ↦ x j = true).erase i := by
        ext j; by_cases hji : j = i <;> simp_all
      have hmem : i ∈ Finset.univ.filter fun j ↦ x j = true := by simp [hxi]
      have hcard := Finset.card_erase_add_one hmem
      rw [herase, ← hcard, Nat.even_add_one, Nat.not_even_iff_odd]
    · have hxif : x i = false := Bool.eq_false_of_not_eq_true hxi
      have hins : (Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
          insert i (Finset.univ.filter fun j ↦ x j = true) := by
        ext j; by_cases hji : j = i <;> simp_all
      have hnot : i ∉ Finset.univ.filter fun j ↦ x j = true := by simp [hxif]
      rw [hins, Finset.card_insert_of_notMem hnot, Nat.odd_add_one, Nat.not_odd_iff_even.symm]
  refine ⟨V₁, V₂, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Nat.not_even_iff_odd.mpr hx₂ hx₁
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, V₁, V₂]
    exact Nat.even_or_odd _
  · have hinter : (hypercubeGraph n).neighborSet x ∩ V₂ = (hypercubeGraph n).neighborSet x :=
      Set.inter_eq_left.mpr fun y hy ↦ (hflip hy).mp hx
    rw [hinter, encard_neighborSet, degree_hypercubeGraph]
  · have hinter : (hypercubeGraph n).neighborSet x ∩ V₁ = (hypercubeGraph n).neighborSet x :=
      Set.inter_eq_left.mpr fun y hy ↦ (hflip hy.symm).mpr hx
    rw [hinter, encard_neighborSet, degree_hypercubeGraph]

end RegularPartition

/-! ### 2. Necessary Condition for Regular Partitions -/

section NecessaryCondition

/-- **Necessary condition for `(d₁, d₂)`-regular partitions**: if `Q_n` admits a
`(d₁, d₂)`-regular partition, then `d₁ + d₂ = Nat.gcd d₁ d₂ * 2 ^ s` for some `s ≤ n`. -/
theorem exists_add_eq_gcd_mul_two_pow_of_hasRegularPartition {n d₁ d₂ : ℕ}
    (h : HasRegularPartition n d₁ d₂) :
    ∃ s ≤ n, d₁ + d₂ = Nat.gcd d₁ d₂ * 2 ^ s := by
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · exact ⟨0, Nat.zero_le n, by simp⟩
  rcases Nat.eq_zero_or_pos d₂ with rfl | _hd₂
  · exact ⟨0, Nat.zero_le n, by simp⟩
  obtain ⟨V₁, V₂, hpart⟩ := hasRegularPartition_iff_finset.mp h
  have hcard := hpart.add_mul_card_eq.1
  set g := Nat.gcd d₁ d₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁
  have ha : g * (d₁ / g) = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
  have hb : g * (d₂ / g) = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
  set a := d₁ / g
  set b := d₂ / g
  have hmul : g * ((a + b) * V₂.card) = g * (a * 2 ^ n) := by
    calc
      g * ((a + b) * V₂.card) = (g * a + g * b) * V₂.card := by ring
      _ = (d₁ + d₂) * V₂.card := by rw [ha, hb]
      _ = d₁ * 2 ^ n := hcard
      _ = g * (a * 2 ^ n) := by rw [← ha, mul_assoc]
  have hdiv_eq : (a + b) * V₂.card = a * 2 ^ n := Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hdvd_mul : a + b ∣ a * 2 ^ n := ⟨V₂.card, hdiv_eq.symm⟩
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop : Nat.Coprime (a + b) a := Nat.coprime_self_add_left.mpr hcop_ab.symm
  have hdvd_pow : a + b ∣ 2 ^ n := hcop.dvd_of_dvd_mul_left hdvd_mul
  obtain ⟨s, hs, hs_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
  refine ⟨s, hs, ?_⟩
  calc
    d₁ + d₂ = g * a + g * b := by rw [ha, hb]
    _ = g * (a + b) := by ring
    _ = g * 2 ^ s := by rw [hs_eq]

end NecessaryCondition

/-! ### 3. Lifting, Block-Parity Scaling, and Syndrome Partitions -/

section Constructions

private noncomputable def neighborInterEquiv (n : ℕ) (x : Fin n → Bool) (S : Set (Fin n → Bool)) :
    { i : Fin n // Function.update x i (!x i) ∈ S } ≃
      ↑((hypercubeGraph n).neighborSet x ∩ S) :=
  Equiv.ofBijective
    (fun ⟨i, hi⟩ ↦ ⟨Function.update x i (!x i),
      adj_hypercubeGraph_update x i (Bool.not_ne_self (x i)), hi⟩)
    ⟨fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ by
      have heq : Function.update x i (!x i) = Function.update x j (!x j) := congrArg Subtype.val hij
      by_contra hne
      have hne' : i ≠ j := fun h ↦ hne (Subtype.ext h)
      have hval := congrFun heq i
      simp only [Function.update_self, Function.update_of_ne hne'] at hval
      exact Bool.not_ne_self (x i) hval,
     fun ⟨y, hy_adj, hy_S⟩ ↦ by
      obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hy_adj
      exact ⟨⟨i, hy_S⟩, rfl⟩⟩

private lemma encard_neighborSet_inter_eq_card_update (n : ℕ) (x : Fin n → Bool)
    (S : Set (Fin n → Bool)) :
    ((hypercubeGraph n).neighborSet x ∩ S).encard =
      ENat.card { i : Fin n // Function.update x i (!x i) ∈ S } := by
  classical
  rw [← Set.coe_fintypeCard, Fintype.card_congr (neighborInterEquiv n x S).symm,
    ENat.card_eq_coe_fintype_card]

private lemma lift_succ_step {n d₁ d₂ : ℕ} {V₁ V₂ : Set (Fin n → Bool)}
    (h : IsRegularPartition n d₁ d₂ V₁ V₂) :
    IsRegularPartition (n + 1) d₁ d₂ {x | Fin.init x ∈ V₁} {x | Fin.init x ∈ V₂} := by
  have hdisj : Disjoint {x : Fin (n + 1) → Bool | Fin.init x ∈ V₁}
      {x : Fin (n + 1) → Bool | Fin.init x ∈ V₂} := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp h.1 hx₁ hx₂
  have huniv : {x : Fin (n + 1) → Bool | Fin.init x ∈ V₁} ∪
      {x : Fin (n + 1) → Bool | Fin.init x ∈ V₂} = Set.univ := by
    ext x
    have hx := Set.eq_univ_iff_forall.mp h.2.1 (Fin.init x)
    simpa using hx
  have hinit_last : ∀ x : Fin (n + 1) → Bool,
      Fin.init (Function.update x (Fin.last n) (!x (Fin.last n))) = Fin.init x := fun x ↦ by
    ext i
    simp [Fin.init]
  have hinit_cast : ∀ (x : Fin (n + 1) → Bool) (i : Fin n),
      Fin.init (Function.update x i.castSucc (!x i.castSucc)) =
        Function.update (Fin.init x) i (!(Fin.init x i)) := fun x i ↦ by
    ext j
    by_cases hji : j = i
    · subst hji; simp [Fin.init]
    · have hjne : j.castSucc ≠ i.castSucc := fun hc ↦ hji (Fin.castSucc_injective n hc)
      simp [Fin.init, Function.update_of_ne hji, Function.update_of_ne hjne]
  have hdeg : ∀ (A B : Set (Fin n → Bool)) (d : ℕ),
      Disjoint A B → (∀ z ∈ A, ((hypercubeGraph n).neighborSet z ∩ B).encard = d) →
        ∀ x ∈ {x : Fin (n + 1) → Bool | Fin.init x ∈ A},
          ((hypercubeGraph (n + 1)).neighborSet x ∩
            {y : Fin (n + 1) → Bool | Fin.init y ∈ B}).encard = d := by
    intro A B d hAB hreg x hx
    rw [encard_neighborSet_inter_eq_card_update, ← hreg (Fin.init x) hx,
      encard_neighborSet_inter_eq_card_update]
    refine ENat.card_congr ?_
    refine
      { toFun := fun ⟨k, hk⟩ ↦
          if hlast : k = Fin.last n then
            False.elim (by
              subst hlast
              rw [Set.mem_ofPred_eq, hinit_last] at hk
              exact Set.disjoint_left.mp hAB hx hk)
          else
            ⟨k.castPred hlast, by
              rw [Set.mem_ofPred_eq, ← hinit_cast, Fin.castSucc_castPred]
              exact hk⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by rwa [Set.mem_ofPred_eq, hinit_cast]⟩
        left_inv := fun ⟨k, hk⟩ ↦ by
          by_cases hlast : k = Fin.last n
          · subst hlast
            exfalso
            rw [Set.mem_ofPred_eq, hinit_last] at hk
            exact Set.disjoint_left.mp hAB hx hk
          · simp [hlast]
        right_inv := fun ⟨i, _⟩ ↦ by simp }
  exact ⟨hdisj, huniv, hdeg V₁ V₂ d₁ h.1 h.2.2.1, hdeg V₂ V₁ d₂ h.1.symm h.2.2.2⟩

/-- Coordinate-extension lifting: if `Q_n` admits a `(d₁, d₂)`-regular partition, then so does
`Q_m` for every `n ≤ m`. -/
theorem HasRegularPartition.mono {n m d₁ d₂ : ℕ} (hnm : n ≤ m)
    (h : HasRegularPartition n d₁ d₂) : HasRegularPartition m d₁ d₂ := by
  induction hnm with
  | refl => exact h
  | @step k _ ih =>
    obtain ⟨V₁, V₂, hpart⟩ := ih
    exact ⟨_, _, lift_succ_step hpart⟩

section BlockScale

local instance instHypercubePartitionBasicBoolXorComm : Std.Commutative Bool.xor :=
  ⟨Bool.xor_comm⟩

local instance instHypercubePartitionBasicBoolXorAssoc : Std.Associative Bool.xor :=
  ⟨Bool.xor_assoc⟩

private def blockParity (t n : ℕ) (x : Fin (t * n) → Bool) : Fin n → Bool :=
  fun i ↦ Finset.univ.fold Bool.xor false fun j : Fin t ↦ x (finProdFinEquiv (j, i))

private lemma blockParity_update_not (t n : ℕ) (x : Fin (t * n) → Bool) (j₀ : Fin t)
    (i₀ : Fin n) :
    blockParity t n
        (Function.update x (finProdFinEquiv (j₀, i₀)) (!x (finProdFinEquiv (j₀, i₀)))) =
      Function.update (blockParity t n x) i₀ (!(blockParity t n x i₀)) := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    simp only [blockParity, Function.update_self]
    rw [← Finset.insert_erase (Finset.mem_univ j₀),
      Finset.fold_insert (Finset.notMem_erase j₀ _),
      Finset.fold_insert (Finset.notMem_erase j₀ _)]
    have hrest : (Finset.univ.erase j₀).fold Bool.xor false
        (fun j : Fin t ↦ Function.update x (finProdFinEquiv (j₀, i))
          (!x (finProdFinEquiv (j₀, i))) (finProdFinEquiv (j, i))) =
        (Finset.univ.erase j₀).fold Bool.xor false
          (fun j : Fin t ↦ x (finProdFinEquiv (j, i))) := by
      refine Finset.fold_congr fun j hj ↦ ?_
      have hjne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j₀, i) := by
        intro hc
        exact Finset.ne_of_mem_erase hj (congrArg Prod.fst (finProdFinEquiv.injective hc))
      rw [Function.update_of_ne hjne]
    rw [hrest, Function.update_self, Bool.not_xor]
  · simp only [blockParity, Function.update_of_ne hi]
    refine Finset.fold_congr fun j _ ↦ ?_
    have hjne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j₀, i₀) := by
      intro hc
      exact hi (congrArg Prod.snd (finProdFinEquiv.injective hc))
    rw [Function.update_of_ne hjne]

/-- Block-parity scaling: if `Q_n` admits a `(d₁, d₂)`-regular partition, then for every `t : ℕ`,
`Q_{t * n}` admits a `(t * d₁, t * d₂)`-regular partition. -/
theorem HasRegularPartition.mul {n d₁ d₂ : ℕ} (h : HasRegularPartition n d₁ d₂) (t : ℕ) :
    HasRegularPartition (t * n) (t * d₁) (t * d₂) := by
  obtain ⟨V₁, V₂, hpart⟩ := h
  let V₁' : Set (Fin (t * n) → Bool) := {x | blockParity t n x ∈ V₁}
  let V₂' : Set (Fin (t * n) → Bool) := {x | blockParity t n x ∈ V₂}
  have hdisj : Disjoint V₁' V₂' := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp hpart.1 hx₁ hx₂
  have huniv : V₁' ∪ V₂' = Set.univ := by
    ext x
    have hx := Set.eq_univ_iff_forall.mp hpart.2.1 (blockParity t n x)
    simpa [V₁', V₂'] using hx
  have hdeg : ∀ (A : Set (Fin n → Bool)) (d : ℕ),
      (∀ z ∈ A, ((hypercubeGraph n).neighborSet z ∩ Aᶜ).encard = d) →
        ∀ x ∈ {x : Fin (t * n) → Bool | blockParity t n x ∈ A},
          ((hypercubeGraph (t * n)).neighborSet x ∩
            {y : Fin (t * n) → Bool | blockParity t n y ∈ Aᶜ}).encard = t * d := by
    intro A d hreg x hx
    rw [encard_neighborSet_inter_eq_card_update]
    have heq : ENat.card { k : Fin (t * n) //
        Function.update x k (!x k) ∈ {y : Fin (t * n) → Bool | blockParity t n y ∈ Aᶜ} } =
        ENat.card (Fin t × { i : Fin n //
          Function.update (blockParity t n x) i (!(blockParity t n x i)) ∈ Aᶜ }) := by
      refine ENat.card_congr ?_
      refine
        { toFun := fun ⟨k, hk⟩ ↦
            ⟨(finProdFinEquiv.symm k).1, ⟨(finProdFinEquiv.symm k).2, by
              have hk' := hk
              rw [Set.mem_ofPred_eq, ← finProdFinEquiv.apply_symm_apply k,
                blockParity_update_not] at hk'
              exact hk'⟩⟩
          invFun := fun ⟨j, i, hi⟩ ↦
            ⟨finProdFinEquiv (j, i), by
              rw [Set.mem_ofPred_eq, blockParity_update_not]
              exact hi⟩
          left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (finProdFinEquiv.apply_symm_apply k)
          right_inv := fun ⟨j, i, _⟩ ↦ by simp }
    rw [heq, ENat.card_prod, ← encard_neighborSet_inter_eq_card_update, hreg (blockParity t n x) hx]
    simp
  refine ⟨V₁', V₂', hdisj, huniv, ?_, ?_⟩
  · have hA : ∀ z ∈ V₁, ((hypercubeGraph n).neighborSet z ∩ V₁ᶜ).encard = d₁ := by
      simpa [hpart.compl_eq] using hpart.2.2.1
    simpa [V₁', V₂', hpart.compl_eq] using hdeg V₁ d₁ hA
  · have hB : ∀ z ∈ V₂, ((hypercubeGraph n).neighborSet z ∩ V₂ᶜ).encard = d₂ := by
      simpa [hpart.compl_eq_left] using hpart.2.2.2
    simpa [V₁', V₂', hpart.compl_eq_left] using hdeg V₂ d₂ hB

end BlockScale

section Syndrome

private lemma finXor_eq {m : ℕ} (a b : Fin m) : XorOp.xor a b = a ^^^ b := rfl

private def syndromeCode (s : ℕ) (x : Fin (2 ^ s - 1) → Bool) : Fin (2 ^ s) :=
  Finset.univ.fold XorOp.xor (0 : Fin (2 ^ s)) fun i : Fin (2 ^ s - 1) ↦
    if x i then ⟨i.val + 1, by have := Nat.two_pow_pos s; omega⟩ else 0

private lemma syndromeCode_const_false (s : ℕ) :
    syndromeCode s (fun _ ↦ false) = 0 := by
  have h0 : (fun _ : Fin (2 ^ s - 1) ↦ (0 : Fin (2 ^ s))) =
      fun i ↦ if (fun _ ↦ false) i then
        ⟨i.val + 1, by have := Nat.two_pow_pos s; omega⟩ else 0 := rfl
  have hid : XorOp.xor (0 : Fin (2 ^ s)) (XorOp.xor 0 0) = XorOp.xor 0 0 := by
    simp only [finXor_eq, xor_zero]
  rw [syndromeCode, ← h0, Finset.fold_const (0 : Fin (2 ^ s)) hid]
  split_ifs <;> simp [finXor_eq]

private lemma syndromeCode_update_not (s : ℕ) (x : Fin (2 ^ s - 1) → Bool)
    (j : Fin (2 ^ s - 1)) :
    syndromeCode s (Function.update x j (!x j)) =
      ⟨j.val + 1, by have := Nat.two_pow_pos s; omega⟩ ^^^ syndromeCode s x := by
  rw [syndromeCode, syndromeCode, ← Finset.insert_erase (Finset.mem_univ j),
    Finset.fold_insert (Finset.notMem_erase j _),
    Finset.fold_insert (Finset.notMem_erase j _)]
  have hrest : (Finset.univ.erase j).fold XorOp.xor (0 : Fin (2 ^ s))
      (fun i : Fin (2 ^ s - 1) ↦
        if Function.update x j (!x j) i then
          ⟨i.val + 1, by have := Nat.two_pow_pos s; omega⟩ else 0) =
      (Finset.univ.erase j).fold XorOp.xor (0 : Fin (2 ^ s))
        (fun i : Fin (2 ^ s - 1) ↦
          if x i then ⟨i.val + 1, by have := Nat.two_pow_pos s; omega⟩ else 0) := by
    refine Finset.fold_congr fun i hi ↦ ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  simp only [finXor_eq]
  cases x j <;> simp [xor_cancel_left]

private lemma syndromeCode_surjective (s : ℕ) : Function.Surjective (syndromeCode s) := by
  intro v
  by_cases hv : v = 0
  · exact ⟨fun _ ↦ false, hv ▸ syndromeCode_const_false s⟩
  · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hv (Fin.ext h0)
    let j : Fin (2 ^ s - 1) := ⟨v.val - 1, by omega⟩
    refine ⟨Function.update (fun _ ↦ false) j true, ?_⟩
    have hup : Function.update (fun _ : Fin (2 ^ s - 1) ↦ false) j true =
        Function.update (fun _ ↦ false) j (!((fun _ ↦ false) j)) := rfl
    rw [hup, syndromeCode_update_not, syndromeCode_const_false, xor_zero]
    exact Fin.ext (by simp [j]; omega)

private lemma syndromeCode_update_not_ne (s : ℕ) (x : Fin (2 ^ s - 1) → Bool)
    (j : Fin (2 ^ s - 1)) :
    syndromeCode s (Function.update x j (!x j)) ≠ syndromeCode s x := by
  rw [syndromeCode_update_not]
  intro heq
  have h0 : (⟨j.val + 1, by have := Nat.two_pow_pos s; omega⟩ : Fin (2 ^ s)) = 0 :=
    xor_right_eq_self_iff.mp heq
  have hval := congrArg Fin.val h0
  simp at hval

private def syndromeNeighborEquiv (s : ℕ) (x : Fin (2 ^ s - 1) → Bool) :
    Fin (2 ^ s - 1) ≃ { v : Fin (2 ^ s) // v ≠ syndromeCode s x } where
  toFun j := ⟨syndromeCode s (Function.update x j (!x j)), syndromeCode_update_not_ne s x j⟩
  invFun v := ⟨(v.1 ^^^ syndromeCode s x).val - 1, by
    have hne : v.1 ^^^ syndromeCode s x ≠ 0 := by
      intro hc
      exact v.2 (xor_eq_zero_iff.mp hc)
    have hpos : 0 < (v.1 ^^^ syndromeCode s x).val :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    have _hlt := (v.1 ^^^ syndromeCode s x).isLt
    omega⟩
  left_inv j := by
    ext
    simp only [syndromeCode_update_not, xor_cancel_right]
    simp
  right_inv v := by
    apply Subtype.ext
    dsimp only
    rw [syndromeCode_update_not]
    have hne : v.1 ^^^ syndromeCode s x ≠ 0 := by
      intro hc
      exact v.2 (xor_eq_zero_iff.mp hc)
    have hpos : 0 < (v.1 ^^^ syndromeCode s x).val :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    have hfin : (⟨((v.1 ^^^ syndromeCode s x).val - 1) + 1,
        by have := Nat.two_pow_pos s; omega⟩ : Fin (2 ^ s)) = v.1 ^^^ syndromeCode s x :=
      Fin.ext (by dsimp; omega)
    rw [hfin, xor_cancel_right]

private lemma syndromeNeighborEquiv_val (s : ℕ) (x : Fin (2 ^ s - 1) → Bool)
    (j : Fin (2 ^ s - 1)) :
    (syndromeNeighborEquiv s x j).1 = syndromeCode s (Function.update x j (!x j)) := rfl

private lemma isRegularPartition_syndrome (s : ℕ) (K : Finset (Fin (2 ^ s))) :
    IsRegularPartition (2 ^ s - 1) K.card (2 ^ s - K.card)
      {x | syndromeCode s x ∉ K} {x | syndromeCode s x ∈ K} := by
  classical
  refine ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁ h₂, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact em' _
  · rw [encard_neighborSet_inter_eq_card_update]
    have heq : { i : Fin (2 ^ s - 1) //
        Function.update x i (!x i) ∈ {y : Fin (2 ^ s - 1) → Bool | syndromeCode s y ∈ K} } ≃
        ↥K :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨(syndromeNeighborEquiv s x i).1, hi⟩
        invFun := fun ⟨v, hv⟩ ↦
          ⟨(syndromeNeighborEquiv s x).symm ⟨v, fun hc ↦ hx (hc ▸ hv)⟩, by
            have hact := congrArg Subtype.val ((syndromeNeighborEquiv s x).apply_symm_apply
              ⟨v, fun hc ↦ hx (hc ▸ hv)⟩)
            rw [syndromeNeighborEquiv_val] at hact
            rw [Set.mem_ofPred_eq, hact]
            exact hv⟩
        left_inv := fun ⟨i, _⟩ ↦ by simp
        right_inv := fun ⟨v, _⟩ ↦ by simp }
    rw [ENat.card_congr heq, ENat.card_eq_coe_fintype_card, Fintype.card_coe]
  · rw [encard_neighborSet_inter_eq_card_update]
    have heq : { i : Fin (2 ^ s - 1) //
        Function.update x i (!x i) ∈ {y : Fin (2 ^ s - 1) → Bool | syndromeCode s y ∉ K} } ≃
        ↥(Finset.univ \ K) :=
      { toFun := fun ⟨i, hi⟩ ↦
          ⟨(syndromeNeighborEquiv s x i).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
        invFun := fun ⟨v, hv⟩ ↦
          ⟨(syndromeNeighborEquiv s x).symm ⟨v, fun hc ↦ (Finset.mem_sdiff.mp hv).2 (hc ▸ hx)⟩, by
            have hact := congrArg Subtype.val ((syndromeNeighborEquiv s x).apply_symm_apply
              ⟨v, fun hc ↦ (Finset.mem_sdiff.mp hv).2 (hc ▸ hx)⟩)
            rw [syndromeNeighborEquiv_val] at hact
            rw [Set.mem_ofPred_eq, hact]
            exact (Finset.mem_sdiff.mp hv).2⟩
        left_inv := fun ⟨i, _⟩ ↦ by simp
        right_inv := fun ⟨v, _⟩ ↦ by simp }
    rw [ENat.card_congr heq, ENat.card_eq_coe_fintype_card, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]

/-- **Syndrome-code construction**: for every `s : ℕ` and every `t ≤ 2 ^ s`, the hypercube
`Q_{2^s - 1}` admits a `(t, 2^s - t)`-regular partition. -/
theorem hasRegularPartition_two_pow_sub_one {s t : ℕ} (ht : t ≤ 2 ^ s) :
    HasRegularPartition (2 ^ s - 1) t (2 ^ s - t) := by
  have hcard : t ≤ (Finset.univ : Finset (Fin (2 ^ s))).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using ht
  obtain ⟨K, -, hK⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨_, _, hK ▸ isRegularPartition_syndrome s K⟩

/-- **Nontrivial syndrome-code partition**: when `0 < t < 2 ^ s`, the syndrome-code
`(t, 2^s - t)`-regular partition of `Q_{2^s - 1}` has both parts nonempty. -/
theorem exists_isRegularPartition_two_pow_sub_one_nonempty {s t : ℕ} (ht₀ : 0 < t)
    (ht : t < 2 ^ s) :
    ∃ V₁ V₂, V₁.Nonempty ∧ V₂.Nonempty ∧ IsRegularPartition (2 ^ s - 1) t (2 ^ s - t) V₁ V₂ := by
  have hcard : t ≤ (Finset.univ : Finset (Fin (2 ^ s))).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using ht.le
  obtain ⟨K, -, hK⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨{x | syndromeCode s x ∉ K}, {x | syndromeCode s x ∈ K}, ?_, ?_,
    hK ▸ isRegularPartition_syndrome s K⟩
  · have hne : (Finset.univ \ K).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ K),
        Finset.card_univ, Fintype.card_fin, hK]
      omega
    obtain ⟨v, hv⟩ := hne
    obtain ⟨x, rfl⟩ := syndromeCode_surjective s v
    exact ⟨x, (Finset.mem_sdiff.mp hv).2⟩
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (hK ▸ ht₀)
    obtain ⟨x, rfl⟩ := syndromeCode_surjective s v
    exact ⟨x, hv⟩

end Syndrome

end Constructions

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Positive witness on `Q_1`: `Q_1` admits a `(1, 1)`-regular partition. -/
theorem hasRegularPartition_one_one_one : HasRegularPartition 1 1 1 :=
  hasRegularPartition_self 1

/-- Positive witness on `Q_3`: the two-element antipodal set `{fun _ ↦ false, fun _ ↦ true}` and
its complement form a `(3, 1)`-regular partition of `Q_3`. -/
theorem isRegularPartition_three_three_one :
    IsRegularPartition 3 3 1 ({fun _ ↦ false, fun _ ↦ true} : Set (Fin 3 → Bool))
      ({fun _ ↦ false, fun _ ↦ true}ᶜ) := by
  let V₁ : Finset (Fin 3 → Bool) := {fun _ ↦ false, fun _ ↦ true}
  have hV₁ : (V₁ : Set (Fin 3 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext x; simp [V₁]
  rw [← hV₁, ← Finset.coe_compl V₁, isRegularPartition_iff_card_filter]
  decide

/-- Positive witness on `Q_3`: `Q_3` admits a `(3, 1)`-regular partition. -/
theorem hasRegularPartition_three_three_one : HasRegularPartition 3 3 1 :=
  ⟨_, _, isRegularPartition_three_three_one⟩

/-- Negative witness on `Q_2`: `Q_2` admits no `(3, 1)`-regular partition even though
`3 + 1 = Nat.gcd 3 1 * 2 ^ 2` with `2 ≤ 2`, because `3 > 2` violates the degree bound when `V₁` is
nonempty (forced by `0 < 1`). -/
theorem not_hasRegularPartition_two_three_one : ¬ HasRegularPartition 2 3 1 := by
  rintro ⟨V₁, V₂, h⟩
  have hV₁ : V₁.Nonempty := h.nonempty_left_of_pos (by decide)
  have hle : 3 ≤ 2 := h.le_left hV₁
  omega

/-- Negative witness on `Q_2`: `Q_2` admits no `(2, 1)`-regular partition, failing the power-of-two
necessary condition since `2 + 1 = 3` is not a power of `2`. -/
theorem not_hasRegularPartition_two_two_one : ¬ HasRegularPartition 2 2 1 := by
  intro h
  obtain ⟨s, hs, heq⟩ := exists_add_eq_gcd_mul_two_pow_of_hasRegularPartition h
  have hgcd : Nat.gcd 2 1 = 1 := by decide
  rw [hgcd, one_mul] at heq
  interval_cases s <;> norm_num at heq

end Witnesses

end PaperLib.SimpleGraph
