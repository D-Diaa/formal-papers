/-
Copyright (c) 2026 Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PaperLib.Combinatorics.Hall.Multiplicity

/-!
# Simultaneous Proportional Disjoint Subfamily Selection

Given an arbitrary family of finite sets `E : ι → Finset α` without any structural or expansion
assumptions on how the sets overlap, one can simultaneously extract pairwise disjoint subsets
`V i ⊆ E i` retaining a guaranteed proportional floor fraction `#(V i) = #(E i) / d` for any
divisor `d ≥ #S` over a finite index set `S : Finset ι` (and in particular `#(V i) = #(E i) / #S`,
or `#(V i) = #(E i) / Fintype.card ι` across a finite ambient index type `ι`), proved under
standard Lean axioms.

This module establishes the averaging Hall inequality `∑ i ∈ T, #(E i) / d ≤ #(T.biUnion E)` for
`#T ≤ d`, deduces relativized and global pairwise disjoint subfamily existence from the multiplicity
Hall marriage theorem (`Finset.exists_pairwiseDisjoint_subset_card_eq_of_sum_le`), packages
canonical classical-choice selection operators `PaperLib.Finset.disjointSubfamily` and
`PaperLib.Finset.disjointSubfamilyOn` together with their disjointness, subset, cardinality, and
union cardinality APIs, and establishes general pigeonhole sharpness bounds showing that no
pairwise disjoint selection can exceed `⌊|s| / |S|⌋` or `⌊|s| / Fintype.card ι⌋` across all
indices of a nonempty finite index domain.

### Boundary regimes

Whenever an index `i ∈ S` (or `i : ι` under `[Fintype ι]`) exists, the finite domain `S` (or `ι`)
is nonempty, so `#S ≥ 1` (`Fintype.card ι ≥ 1`) automatically and every floor quotient evaluated at
an active index has a strictly positive denominator. Conversely, when `S = ∅` (or `ι` is empty),
the unique subset `T ⊆ ∅` is `∅` with empty sum `0`, and universal quantification over `i ∈ ∅`
holds vacuously without invoking division by zero. Moreover, when `#(E i) < #S`, the floor demand
`#(E i) / #S = 0` assigns `V i = ∅` without impeding positive-size selections at indices `j ∈ S`
with `#(E j) ≥ #S`.

## Main definitions

- `PaperLib.Finset.disjointSubfamily`: canonical classical-choice pairwise disjoint subfamily
  `D(E) : ι → Finset α` over `[Fintype ι]` with `#(D(E) i) = #(E i) / Fintype.card ι`.
- `PaperLib.Finset.disjointSubfamilyOn`: canonical classical-choice subfamily
  `D_S(E) : ι → Finset α` pairwise disjoint on `S : Finset ι` with `#(D_S(E) i) = #(E i) / #S`
  for `i ∈ S`.

## Main results

- `PaperLib.Finset.sum_card_div_le_card_biUnion_of_card_le`,
  `PaperLib.Finset.sum_card_div_le_card_biUnion`: averaging Hall inequalities
  `∑ i ∈ T, #(E i) / d ≤ #(T.biUnion E)` for `#T ≤ d` and `T ⊆ S`.
- `PaperLib.Finset.exists_pairwiseDisjoint_subset_card_eq_div_of_card_le`,
  `PaperLib.Finset.exists_pairwiseDisjoint_subset_card_eq_div`: relativized pairwise disjoint
  subfamily selection on `S : Finset ι` with exact cardinalities `#(V i) = #(E i) / d` (`#S ≤ d`)
  and `#(V i) = #(E i) / #S`.
- `PaperLib.Finset.exists_disjoint_subset_card_eq_div`,
  `PaperLib.Finset.exists_disjoint_subset_card_div_le`: global pairwise disjoint subfamily selection
  on `[Fintype ι]` with `#(V i) = #(E i) / Fintype.card ι`.
- `PaperLib.Finset.not_exists_pairwiseDisjoint_subset_card_gt_div`,
  `PaperLib.Finset.not_exists_disjoint_subset_card_gt_div`: general pigeonhole sharpness showing no
  pairwise disjoint selection into `s : Finset α` can exceed `#s / #S` (for `S.Nonempty`) or
  `#s / Fintype.card ι` (for `[Nonempty ι]`) simultaneously at every index.

## References

- P. Hall, *On Representatives of Subsets*, J. London Math. Soc. **10** (1935), 26–30,
  doi:10.1112/jlms/s1-10.37.26.
- R. Rado, *A theorem on independence relations*, Quart. J. Math. Oxford Ser. **13** (1942), 83–89,
  doi:10.1093/qmath/os-13.1.83.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  doi:10.1090/chel/367.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons, 2000,
  doi:10.1002/0471722154.
-/

public section

namespace PaperLib.Finset

open _root_.Finset

section ProportionalSelection

variable {ι α : Type*}

/-- General divisor Hall bound: for any finite subset $T \subseteq \iota$, any natural number $d$
with $|T| \le d$, and any family $(E_i)_{i \in \iota}$ of finite subsets of $\alpha$, the sum of
the floor quotients $\lfloor |E_i| / d \rfloor$ over $i \in T$ is at most
$|\bigcup_{i \in T} E_i|$. When $T = \emptyset$, both sides vanish without invoking division by $d$;
when $T \ne \emptyset$, automatically $1 \le |T| \le d$. -/
theorem sum_card_div_le_card_biUnion_of_card_le [DecidableEq α] {T : Finset ι} {d : ℕ}
    (hTd : #T ≤ d) (E : ι → Finset α) :
    ∑ i ∈ T, #(E i) / d ≤ #(T.biUnion E) := by
  let N : ℕ := #(T.biUnion E)
  have h_each : ∀ i ∈ T, #(E i) / d ≤ N / d := fun i hi ↦
    Nat.div_le_div_right (card_le_card (subset_biUnion_of_mem E hi))
  calc
    ∑ i ∈ T, #(E i) / d ≤ ∑ _i ∈ T, N / d := sum_le_sum h_each
    _ = #T * (N / d) := by simp only [sum_const, Nat.nsmul_eq_mul]
    _ ≤ d * (N / d) := Nat.mul_le_mul_right _ hTd
    _ ≤ N := Nat.mul_div_le N d

/-- Averaging Hall bound for proportional subfamily selection: for any finite index set
$S \subseteq \iota$, any subset $T \subseteq S$, and any family $(E_i)_{i \in \iota}$ of finite
subsets of $\alpha$, $\sum_{i \in T} \lfloor |E_i| / |S| \rfloor \le |\bigcup_{i \in T} E_i|$. -/
theorem sum_card_div_le_card_biUnion [DecidableEq α] {S T : Finset ι} (hTS : T ⊆ S)
    (E : ι → Finset α) :
    ∑ i ∈ T, #(E i) / #S ≤ #(T.biUnion E) :=
  sum_card_div_le_card_biUnion_of_card_le (card_le_card hTS) E

/-- Relativized disjoint subfamily selection for a general divisor $d \ge |S|$: for any finite
subset $S \subseteq \iota$, any $d \in \mathbb{N}$ with $|S| \le d$, and any family
$(E_i)_{i \in \iota}$ of finite subsets of $\alpha$, there exists a family
$(V_i)_{i \in \iota}$ pairwise disjoint on $S$ such that $V_i \subseteq E_i$ and
$|V_i| = \lfloor |E_i| / d \rfloor$ for every $i \in S$. Whenever $i \in S$, automatically
$1 \le |S| \le d$. -/
theorem exists_pairwiseDisjoint_subset_card_eq_div_of_card_le {S : Finset ι} {d : ℕ}
    (hSd : #S ≤ d) (E : ι → Finset α) :
    ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, #(V i) = #(E i) / d := by
  classical
  exact exists_pairwiseDisjoint_subset_card_eq_of_sum_le fun T hTS ↦
    sum_card_div_le_card_biUnion_of_card_le ((card_le_card hTS).trans hSd) E

/-- Lower-bound form of relativized disjoint subfamily selection for a divisor $d \ge |S|$: for any
finite subset $S \subseteq \iota$, any $d \in \mathbb{N}$ with $|S| \le d$, and any family
$(E_i)_{i \in \iota}$ of finite subsets of $\alpha$, there exists a family $(V_i)_{i \in \iota}$
pairwise disjoint on $S$ such that $V_i \subseteq E_i$ and $\lfloor |E_i| / d \rfloor \le |V_i|$
for every $i \in S$. -/
theorem exists_pairwiseDisjoint_subset_card_div_le_of_card_le {S : Finset ι} {d : ℕ}
    (hSd : #S ≤ d) (E : ι → Finset α) :
    ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, #(E i) / d ≤ #(V i) := by
  obtain ⟨V, hdisj, hsub, hcard⟩ := exists_pairwiseDisjoint_subset_card_eq_div_of_card_le hSd E
  exact ⟨V, hdisj, hsub, fun i hi ↦ (hcard i hi).ge⟩

/-- `Finset`-indexed disjoint subfamily selection with exact proportional cardinalities: for any
finite index set $S \subseteq \iota$ and family $(E_i)_{i \in \iota}$ of finite subsets of $\alpha$,
there exists a family $(V_i)_{i \in \iota}$ pairwise disjoint on $S$ such that $V_i \subseteq E_i$
and $|V_i| = \lfloor |E_i| / |S| \rfloor$ for all $i \in S$. Whenever $i \in S$, $S$ is nonempty so
$|S| \ge 1$. -/
theorem exists_pairwiseDisjoint_subset_card_eq_div (S : Finset ι) (E : ι → Finset α) :
    ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, #(V i) = #(E i) / #S :=
  exists_pairwiseDisjoint_subset_card_eq_div_of_card_le le_rfl E

/-- `Finset`-indexed disjoint subfamily selection lower-bound form: for any finite index set
$S \subseteq \iota$ and family $(E_i)_{i \in \iota}$ of finite subsets of $\alpha$, there exists a
family $(V_i)_{i \in \iota}$ pairwise disjoint on $S$ such that $V_i \subseteq E_i$ and
$\lfloor |E_i| / |S| \rfloor \le |V_i|$ for all $i \in S$. -/
theorem exists_pairwiseDisjoint_subset_card_div_le (S : Finset ι) (E : ι → Finset α) :
    ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, #(E i) / #S ≤ #(V i) :=
  exists_pairwiseDisjoint_subset_card_div_le_of_card_le le_rfl E

/-- Global disjoint subfamily selection with exact proportional cardinalities: for any finite index
type $\iota$ and any family $(E_i)_{i \in \iota}$ of finite subsets of $\alpha$, there exists a
pairwise disjoint family $(V_i)_{i \in \iota}$ such that $V_i \subseteq E_i$ and
$|V_i| = \lfloor |E_i| / |\iota| \rfloor$ for all $i : \iota$. -/
theorem exists_disjoint_subset_card_eq_div [Fintype ι] (E : ι → Finset α) :
    ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ E i) ∧ ∀ i, #(V i) = #(E i) / Fintype.card ι := by
  obtain ⟨V, hdisj, hsub, hcard⟩ := exists_pairwiseDisjoint_subset_card_eq_div univ E
  refine ⟨V, fun i j hij ↦ hdisj (mem_univ i) (mem_univ j) hij,
    fun i ↦ hsub i (mem_univ i), fun i ↦ ?_⟩
  simpa only [card_univ] using hcard i (mem_univ i)

/-- Global disjoint subfamily selection lower-bound form: for any finite index type $\iota$ and
family $(E_i)_{i \in \iota}$ of finite subsets of $\alpha$, there exists a pairwise disjoint family
$(V_i)_{i \in \iota}$ such that $V_i \subseteq E_i$ and
$\lfloor |E_i| / |\iota| \rfloor \le |V_i|$ for all $i : \iota$. -/
theorem exists_disjoint_subset_card_div_le [Fintype ι] (E : ι → Finset α) :
    ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ E i) ∧ ∀ i, #(E i) / Fintype.card ι ≤ #(V i) := by
  obtain ⟨V, hdisj, hsub, hcard⟩ := exists_disjoint_subset_card_eq_div E
  exact ⟨V, hdisj, hsub, fun i ↦ (hcard i).ge⟩

end ProportionalSelection

section SelectionOperators

variable {ι α : Type*}

/-- Canonical pairwise disjoint subfamily $\mathcal{D}(E) : \iota \to \mathrm{Finset}\,\alpha$
selected via classical choice for a finite index type $\iota$, satisfying
$\mathcal{D}(E)_i \subseteq E_i$ and $|\mathcal{D}(E)_i| = \lfloor |E_i| / |\iota| \rfloor$ for
every $i : \iota$. -/
noncomputable def disjointSubfamily [Fintype ι] (E : ι → Finset α) : ι → Finset α :=
  (exists_disjoint_subset_card_eq_div E).choose

/-- The sets selected by `PaperLib.Finset.disjointSubfamily` are globally pairwise disjoint. -/
theorem pairwise_disjoint_disjointSubfamily [Fintype ι] (E : ι → Finset α) :
    Pairwise (Function.onFun Disjoint (disjointSubfamily E)) :=
  (exists_disjoint_subset_card_eq_div E).choose_spec.1

/-- For distinct indices $i \ne j$, the sets selected by `PaperLib.Finset.disjointSubfamily` at $i$
and $j$ are disjoint. -/
theorem disjoint_disjointSubfamily [Fintype ι] (E : ι → Finset α) {i j : ι} (hij : i ≠ j) :
    Disjoint (disjointSubfamily E i) (disjointSubfamily E j) :=
  pairwise_disjoint_disjointSubfamily E hij

/-- Every set selected by `PaperLib.Finset.disjointSubfamily` at $i$ is a subset of $E_i$. -/
theorem disjointSubfamily_subset [Fintype ι] (E : ι → Finset α) (i : ι) :
    disjointSubfamily E i ⊆ E i :=
  (exists_disjoint_subset_card_eq_div E).choose_spec.2.1 i

/-- Every set selected by `PaperLib.Finset.disjointSubfamily` at $i$ has exact cardinality
$\lfloor |E_i| / |\iota| \rfloor$. -/
@[simp, grind =]
theorem card_disjointSubfamily [Fintype ι] (E : ι → Finset α) (i : ι) :
    #(disjointSubfamily E i) = #(E i) / Fintype.card ι :=
  (exists_disjoint_subset_card_eq_div E).choose_spec.2.2 i

/-- Every set selected by `PaperLib.Finset.disjointSubfamily` at $i$ has cardinality at least
$\lfloor |E_i| / |\iota| \rfloor$. -/
theorem div_card_le_card_disjointSubfamily [Fintype ι] (E : ι → Finset α) (i : ι) :
    #(E i) / Fintype.card ι ≤ #(disjointSubfamily E i) :=
  (card_disjointSubfamily E i).ge

/-- For any finite subset $S \subseteq \iota$, the cardinality of the union
$\bigcup_{i \in S} \mathcal{D}(E)_i$ equals $\sum_{i \in S} \lfloor |E_i| / |\iota| \rfloor$. -/
theorem card_biUnion_disjointSubfamily [Fintype ι] [DecidableEq α] (E : ι → Finset α)
    (S : Finset ι) :
    #(S.biUnion (disjointSubfamily E)) = ∑ i ∈ S, #(E i) / Fintype.card ι := by
  rw [card_biUnion fun i _ j _ hij ↦ disjoint_disjointSubfamily E hij]
  exact sum_congr rfl fun i _ ↦ card_disjointSubfamily E i

/-- Canonical family $\mathcal{D}_S(E) : \iota \to \mathrm{Finset}\,\alpha$ selected via classical
choice for a finite index subset $S \subseteq \iota$, pairwise disjoint on $S$ and satisfying
$\mathcal{D}_S(E)_i \subseteq E_i$ and $|\mathcal{D}_S(E)_i| = \lfloor |E_i| / |S| \rfloor$ for
every $i \in S$. -/
noncomputable def disjointSubfamilyOn (S : Finset ι) (E : ι → Finset α) : ι → Finset α :=
  (exists_pairwiseDisjoint_subset_card_eq_div S E).choose

/-- The family selected by `PaperLib.Finset.disjointSubfamilyOn` is pairwise disjoint on $S$. -/
theorem pairwiseDisjoint_disjointSubfamilyOn (S : Finset ι) (E : ι → Finset α) :
    (S : Set ι).PairwiseDisjoint (disjointSubfamilyOn S E) :=
  (exists_pairwiseDisjoint_subset_card_eq_div S E).choose_spec.1

/-- For distinct indices $i, j \in S$ with $i \ne j$, the sets selected by
`PaperLib.Finset.disjointSubfamilyOn` at $i$ and $j$ are disjoint. -/
theorem disjoint_disjointSubfamilyOn (S : Finset ι) (E : ι → Finset α) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    Disjoint (disjointSubfamilyOn S E i) (disjointSubfamilyOn S E j) :=
  pairwiseDisjoint_disjointSubfamilyOn S E hi hj hij

/-- For every $i \in S$, the set selected by `PaperLib.Finset.disjointSubfamilyOn` at $i$ is a
subset of $E_i$. -/
theorem disjointSubfamilyOn_subset (S : Finset ι) (E : ι → Finset α) {i : ι} (hi : i ∈ S) :
    disjointSubfamilyOn S E i ⊆ E i :=
  (exists_pairwiseDisjoint_subset_card_eq_div S E).choose_spec.2.1 i hi

/-- For every $i \in S$, the set selected by `PaperLib.Finset.disjointSubfamilyOn` at $i$ has exact
cardinality $\lfloor |E_i| / |S| \rfloor$. -/
@[simp, grind =]
theorem card_disjointSubfamilyOn (S : Finset ι) (E : ι → Finset α) {i : ι} (hi : i ∈ S) :
    #(disjointSubfamilyOn S E i) = #(E i) / #S :=
  (exists_pairwiseDisjoint_subset_card_eq_div S E).choose_spec.2.2 i hi

/-- For every $i \in S$, the set selected by `PaperLib.Finset.disjointSubfamilyOn` at $i$ has
cardinality at least $\lfloor |E_i| / |S| \rfloor$. -/
theorem div_card_le_card_disjointSubfamilyOn (S : Finset ι) (E : ι → Finset α) {i : ι}
    (hi : i ∈ S) :
    #(E i) / #S ≤ #(disjointSubfamilyOn S E i) :=
  (card_disjointSubfamilyOn S E hi).ge

/-- For every subset $T \subseteq S$, the cardinality of the union
$\bigcup_{i \in T} \mathcal{D}_S(E)_i$ equals $\sum_{i \in T} \lfloor |E_i| / |S| \rfloor$. -/
theorem card_biUnion_disjointSubfamilyOn [DecidableEq α] {S T : Finset ι} (hTS : T ⊆ S)
    (E : ι → Finset α) :
    #(T.biUnion (disjointSubfamilyOn S E)) = ∑ i ∈ T, #(E i) / #S := by
  rw [card_biUnion ((pairwiseDisjoint_disjointSubfamilyOn S E).subset (coe_subset.mpr hTS))]
  exact sum_congr rfl fun i hi ↦ card_disjointSubfamilyOn S E (hTS hi)

end SelectionOperators

section Sharpness

variable {ι α : Type*}

/-- Relativized sharpness of proportional floor truncation: for any nonempty finite index set
$S \subseteq \iota$ and any finite subset $s$ of $\alpha$, there exists no family
$(V_i)_{i \in \iota}$ pairwise disjoint on $S$ satisfying $V_i \subseteq s$ and
$|V_i| > \lfloor |s| / |S| \rfloor$ for all $i \in S$. -/
theorem not_exists_pairwiseDisjoint_subset_card_gt_div {S : Finset ι} (hS : S.Nonempty)
    (s : Finset α) :
    ¬ ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ s) ∧ ∀ i ∈ S, #s / #S < #(V i) := by
  classical
  rintro ⟨V, hdisj, hsub, hlt⟩
  have hle : #S * (#s / #S + 1) ≤ #s := by
    calc
      #S * (#s / #S + 1) = ∑ _i ∈ S, (#s / #S + 1) := by
        simp only [sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, #(V i) := sum_le_sum fun i hi ↦ hlt i hi
      _ = #(S.biUnion V) := (card_biUnion hdisj).symm
      _ ≤ #s := card_le_card (biUnion_subset.mpr hsub)
  have hgt : #s < #S * (#s / #S + 1) := by
    calc
      #s = #S * (#s / #S) + #s % #S := (Nat.div_add_mod #s #S).symm
      _ < #S * (#s / #S) + #S := Nat.add_lt_add_left (Nat.mod_lt #s hS.card_pos) _
      _ = #S * (#s / #S + 1) := (Nat.mul_succ #S (#s / #S)).symm
  exact hgt.not_ge hle

/-- Global sharpness of proportional floor truncation: for any nonempty finite index type $\iota$
and any finite subset $s$ of $\alpha$, there exists no pairwise disjoint family
$(V_i)_{i \in \iota}$ satisfying $V_i \subseteq s$ and $|V_i| > \lfloor |s| / |\iota| \rfloor$ for
all $i : \iota$. -/
theorem not_exists_disjoint_subset_card_gt_div [Fintype ι] [Nonempty ι] (s : Finset α) :
    ¬ ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ s) ∧ ∀ i, #s / Fintype.card ι < #(V i) := by
  rintro ⟨V, hdisj, hsub, hlt⟩
  refine not_exists_pairwiseDisjoint_subset_card_gt_div (univ_nonempty (α := ι)) s ⟨V, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact hdisj hij
  · intro i _
    exact hsub i
  · intro i _
    simpa only [card_univ] using hlt i

end Sharpness

section Witnesses

variable {α : Type*}

private theorem disjoint_disjointSubfamily_const_fin_two (s : Finset α) :
    Disjoint (disjointSubfamily (fun _ : Fin 2 ↦ s) 0)
      (disjointSubfamily (fun _ : Fin 2 ↦ s) 1) :=
  disjoint_disjointSubfamily _ (by decide)

private theorem disjointSubfamily_const_fin_two_subset (s : Finset α) (i : Fin 2) :
    disjointSubfamily (fun _ : Fin 2 ↦ s) i ⊆ s :=
  disjointSubfamily_subset (fun _ : Fin 2 ↦ s) i

private theorem card_disjointSubfamily_of_card_eq_four {s : Finset α} (hs : #s = 4) (i : Fin 2) :
    #(disjointSubfamily (fun _ : Fin 2 ↦ s) i) = 2 := by
  simp only [card_disjointSubfamily, hs, Fintype.card_fin, Nat.reduceDiv]

private theorem nonempty_disjointSubfamily_of_card_eq_four {s : Finset α} (hs : #s = 4)
    (i : Fin 2) :
    (disjointSubfamily (fun _ : Fin 2 ↦ s) i).Nonempty := by
  rw [← card_pos, card_disjointSubfamily_of_card_eq_four hs]
  decide

private theorem disjoint_disjointSubfamily_fin_two :
    Disjoint (disjointSubfamily (fun _ : Fin 2 ↦ (univ : Finset (Fin 4))) 0)
      (disjointSubfamily (fun _ : Fin 2 ↦ (univ : Finset (Fin 4))) 1) :=
  disjoint_disjointSubfamily_const_fin_two univ

private theorem card_disjointSubfamily_fin_two (i : Fin 2) :
    #(disjointSubfamily (fun _ : Fin 2 ↦ (univ : Finset (Fin 4))) i) = 2 :=
  card_disjointSubfamily_of_card_eq_four (by decide) i

private theorem nonempty_disjointSubfamily_fin_two (i : Fin 2) :
    (disjointSubfamily (fun _ : Fin 2 ↦ (univ : Finset (Fin 4))) i).Nonempty :=
  nonempty_disjointSubfamily_of_card_eq_four (by decide) i

private theorem not_exists_disjoint_subset_card_gt_div_of_card_eq_three {s : Finset α}
    (_hs : #s = 3) :
    ¬ ∃ V : Fin 2 → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ s) ∧ ∀ i, #s / Fintype.card (Fin 2) < #(V i) :=
  not_exists_disjoint_subset_card_gt_div s

private theorem not_exists_disjoint_subset_card_gt_div_fin_two :
    ¬ ∃ V : Fin 2 → Finset (Fin 3), Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ (univ : Finset (Fin 3))) ∧
      ∀ i, #(univ : Finset (Fin 3)) / Fintype.card (Fin 2) < #(V i) :=
  not_exists_disjoint_subset_card_gt_div (univ : Finset (Fin 3))

end Witnesses

end PaperLib.Finset
