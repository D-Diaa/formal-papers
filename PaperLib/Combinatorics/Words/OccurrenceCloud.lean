module

public import PaperLib.Combinatorics.Words.SubwordComplexity
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Filtered Subword Occurrence Clouds, Sparsity Bounds, and Consecutive Position Gaps

This module develops domain-agnostic combinatorics for filtered length-$k$ subword occurrence
clouds on finite words over an extended alphabet $\beta$ equipped with a partial projection
$\pi : \beta \to \mathrm{Option}\,\alpha$, together with ordered position clouds and consecutive
gap sequences on finite subsets of $\mathbb{N}$:

1. **Filtered occurrence clouds and list/tuple bridges**:
   given a partial projection $\pi : \beta \to \mathrm{Option}\,\alpha$, a word
   $w : \mathrm{Fin}\,L \to \beta$, a window length $k \in \mathbb{N}$, and a target $k$-mer
   $u : \mathrm{Fin}\,k \to \alpha$, we define:
   - the validity predicate `Tuple.validWindowAt` and valid-window finset
     `Tuple.validSubwordWindows` of $0$-based starting offsets $i \in \mathbb{N}$ with
     $i + k \le L$ on which $\pi$ is defined across the window;
   - the matching predicate `Tuple.matchesSubwordAt` and filtered occurrence cloud
     `Tuple.filteredSubwordOccurrences` ($\mathrm{Occ}_\pi(w, u) \subseteq \mathbb{N}$), working
     uniformly for all $k, L \in \mathbb{N}$ (automatically empty when $L < k$);
   - non-standard character exclusion (`Tuple.notMem_filteredSubwordOccurrences_of_proj_eq_none`),
     the exact bridge to `Tuple.subwordOccurrences` when $\pi = \mathrm{Option.some}$
     (`Tuple.filteredSubwordOccurrences_some`), and the `List`-based counterpart
     `List.filteredSubwordOccurrences` bridging to `List.get`.
2. **Disjointness, exact partition, support sparsity, and zero-row lower bounds**:
   - pairwise disjointness across distinct $k$-mers (`Tuple.disjoint_filteredSubwordOccurrences`);
   - exact partition of `Tuple.validSubwordWindows` by `Tuple.filteredSubwordOccurrences`, giving
     $\sum_u |\mathrm{Occ}_\pi(w, u)| = |V_\pi(w, k)| \le L + 1 - k$ for $k \le L$ (and $0$ for
     $L < k$);
   - the occurring support `Tuple.filteredSubwordSet` ($\mathcal{S}_\pi(w, k)$) with cardinality
     bounds $|\mathcal{S}_\pi(w, k)| \le |V_\pi(w, k)| \le L + 1 - k$ (for $k \le L$) and
     $|\mathcal{S}_\pi(w, k)| \le |\alpha|^k$;
   - exact count and lower bound for empty-cloud $k$-mers (`Tuple.zeroOccurrenceSubwords`):
     $|\{u \in \alpha^k : \mathrm{Occ}_\pi(w, u) = \emptyset\}|$ equals
     $|\alpha|^k - |\mathcal{S}_\pi(w, k)|$, which is at least $|\alpha|^k - (L + 1 - k)$ for
     $k \le L$.
3. **Sorted position clouds, consecutive gaps, translation invariance, and reversal symmetry**:
   - for any finite set $P \subseteq \mathbb{N}$, its strictly increasing enumeration
     `Finset.sortedPositions` and consecutive gap sequence `Finset.consecutiveGap`;
   - strict monotonicity, positivity of every consecutive gap (`1 ≤ consecutiveGap P i`), and
     the telescoping span identity
     $\sum_i \mathrm{gap}_P(i) = \max P - \min P$;
   - translation invariance under $P \mapsto P + c$ (preserving cardinality and every consecutive
     gap identically) and reflection reversal under $x \mapsto M - x$ for upper bounds $M$;
   - word reversal symmetry (`w ∘ Fin.rev`): reflecting the filtered occurrence cloud of
     $u \circ \mathrm{Fin.rev}$, preserving cardinality, reversing `Finset.consecutiveGap`, and
     preserving the count of consecutive gaps exceeding any threshold $r \in \mathbb{N}$.
4. **Concrete nontrivial witnesses**:
   - explicit witness over `Option (Fin 2)` containing `none` demonstrating non-standard character
     exclusion, disjointness, exact partition, and consecutive gaps;
   - explicit sparsity witness showing strict inequality
     $|\mathcal{S}_\pi(w, k)| < |\alpha|^k$.

## Main declarations

* `Tuple.validWindowAt`, `Tuple.matchesSubwordAt`, `Tuple.validSubwordWindows`,
  `Tuple.filteredSubwordOccurrences`, `Tuple.filteredSubwordCount`,
  `List.filteredSubwordOccurrences`: filtered subword occurrence clouds and list bridge.
* `Tuple.notMem_filteredSubwordOccurrences_of_proj_eq_none`,
  `Tuple.filteredSubwordOccurrences_some`: non-standard symbol exclusion and total-alphabet bridge.
* `Tuple.disjoint_filteredSubwordOccurrences`, `Tuple.biUnion_filteredSubwordOccurrences`,
  `Tuple.sum_card_filteredSubwordOccurrences`, `Tuple.filteredSubwordSet`,
  `Tuple.card_filteredSubwordSet_le_validSubwordWindows`,
  `Tuple.card_filteredSubwordSet_le_sub`, `Tuple.card_filteredSubwordSet_le_pow`,
  `Tuple.zeroOccurrenceSubwords`, `Tuple.card_zeroOccurrenceSubwords`,
  `Tuple.le_card_zeroOccurrenceSubwords`: disjointness, partition, sparsity, and zero-row bounds.
* `Finset.sortedPositions`, `Finset.consecutiveGap`, `Finset.strictMono_sortedPositions`,
  `Finset.one_le_consecutiveGap`, `Finset.sum_consecutiveGap_eq_max'_sub_min'`,
  `Finset.consecutiveGap_image_add`, `Finset.consecutiveGap_image_sub_left`: ordered position
  clouds, telescoping span, translation invariance, and reflection reversal.
* `Tuple.filteredSubwordOccurrences_comp_rev`, `Tuple.card_filteredSubwordOccurrences_comp_rev`,
  `Tuple.consecutiveGap_filteredSubwordOccurrences_comp_rev`,
  `Tuple.card_filter_consecutiveGap_gt_comp_rev`: word-reversal symmetry of occurrence clouds and
  consecutive gap counts.
-/

@[expose] public section

section FilteredOccurrenceClouds

namespace Tuple

variable {α β : Type*}

/-- Given a partial projection $\pi : \beta \to \mathrm{Option}\,\alpha$, a word
$w : \mathrm{Fin}\,L \to \beta$, a window length $k \in \mathbb{N}$, and a $0$-based starting
offset $i \in \mathbb{N}$, `Tuple.validWindowAt proj w k i` asserts that $i + k \le L$ and every
letter in the length-$k$ window $[i, i + k)$ projects into `Option.some`. -/
def validWindowAt {L : ℕ} (proj : β → Option α) (w : Fin L → β) (k i : ℕ) : Prop :=
  ∃ hi : i + k ≤ L, ∀ j : Fin k, (proj (w ⟨i + j.val, by omega⟩)).isSome

/-- Definitional unfolding of `Tuple.validWindowAt`. -/
theorem validWindowAt_def {L : ℕ} (proj : β → Option α) (w : Fin L → β) (k i : ℕ) :
    validWindowAt proj w k i ↔
      ∃ hi : i + k ≤ L, ∀ j : Fin k, (proj (w ⟨i + j.val, by omega⟩)).isSome :=
  Iff.rfl

/-- `Tuple.validWindowAt proj w k i` holds if and only if $i + k \le L$ and there exists a
projected $k$-mer $u : \mathrm{Fin}\,k \to \alpha$ matching $w$ across $[i, i + k)$. -/
theorem validWindowAt_iff_exists_eq_some {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k i : ℕ) :
    validWindowAt proj w k i ↔
      ∃ (hi : i + k ≤ L) (u : Fin k → α),
        ∀ j : Fin k, proj (w ⟨i + j.val, by omega⟩) = some (u j) := by
  constructor
  · rintro ⟨hi, hsome⟩
    refine ⟨hi, fun j ↦ (proj (w ⟨i + j.val, by omega⟩)).get (hsome j), fun j ↦ ?_⟩
    exact (Option.some_get (hsome j)).symm
  · rintro ⟨hi, u, hu⟩
    exact ⟨hi, fun j ↦ by simp [hu j]⟩

/-- Given a partial projection $\pi : \beta \to \mathrm{Option}\,\alpha$, a word
$w : \mathrm{Fin}\,L \to \beta$, a window length $k \in \mathbb{N}$, a target $k$-mer
$u : \mathrm{Fin}\,k \to \alpha$, and a $0$-based starting offset $i \in \mathbb{N}$,
`Tuple.matchesSubwordAt proj w k u i` asserts that $i + k \le L$ and
$\pi(w(i + j)) = \mathrm{some}(u(j))$ for every $j \in \mathrm{Fin}\,k$. -/
def matchesSubwordAt {L : ℕ} (proj : β → Option α) (w : Fin L → β) (k : ℕ)
    (u : Fin k → α) (i : ℕ) : Prop :=
  ∃ hi : i + k ≤ L, ∀ j : Fin k, proj (w ⟨i + j.val, by omega⟩) = some (u j)

/-- Definitional unfolding of `Tuple.matchesSubwordAt`. -/
theorem matchesSubwordAt_def {L : ℕ} (proj : β → Option α) (w : Fin L → β) (k : ℕ)
    (u : Fin k → α) (i : ℕ) :
    matchesSubwordAt proj w k u i ↔
      ∃ hi : i + k ≤ L, ∀ j : Fin k, proj (w ⟨i + j.val, by omega⟩) = some (u j) :=
  Iff.rfl

/-- Every matching window is a valid window. -/
theorem validWindowAt_of_matchesSubwordAt {L k i : ℕ} {proj : β → Option α} {w : Fin L → β}
    {u : Fin k → α} (h : matchesSubwordAt proj w k u i) :
    validWindowAt proj w k i :=
  (validWindowAt_iff_exists_eq_some proj w k i).mpr ⟨h.1, u, h.2⟩

/-- Matching two target $k$-mers at the same starting offset forces the two $k$-mers to be equal. -/
theorem eq_of_matchesSubwordAt {L k i : ℕ} {proj : β → Option α} {w : Fin L → β}
    {u v : Fin k → α} (hu : matchesSubwordAt proj w k u i) (hv : matchesSubwordAt proj w k v i) :
    u = v := by
  ext j
  have h1 := hu.2 j
  have h2 := hv.2 j
  rw [h1] at h2
  exact Option.some.inj h2

/-- The finset $V_\pi(w, k) \subseteq \mathbb{N}$ of $0$-based starting indices $i$ with
$i + k \le L$ at which the length-$k$ window of $w$ is valid under $\pi$. When $L < k$, this
finset is automatically empty. -/
noncomputable def validSubwordWindows {L : ℕ} (proj : β → Option α) (w : Fin L → β) (k : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (L + 1 - k)).filter fun i ↦ validWindowAt proj w k i

/-- Definitional unfolding of `Tuple.validSubwordWindows`. -/
theorem validSubwordWindows_def {L : ℕ} (proj : β → Option α) (w : Fin L → β) (k : ℕ) :
    validSubwordWindows proj w k =
      let _ := Classical.decPred (validWindowAt proj w k)
      (Finset.range (L + 1 - k)).filter fun i ↦ validWindowAt proj w k i := by
  classical
  rfl

/-- Membership characterization for `Tuple.validSubwordWindows`: a natural number $i$ belongs to
`Tuple.validSubwordWindows proj w k` if and only if `Tuple.validWindowAt proj w k i` holds. -/
@[simp, grind =]
theorem mem_validSubwordWindows {L : ℕ} (proj : β → Option α) (w : Fin L → β) (k i : ℕ) :
    i ∈ validSubwordWindows proj w k ↔ validWindowAt proj w k i := by
  classical
  simp only [validSubwordWindows, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hi, _⟩
  omega

/-- When $L < k$, there are no valid length-$k$ windows in $w : \mathrm{Fin}\,L \to \beta$. -/
theorem validSubwordWindows_eq_empty_of_lt {L k : ℕ} (proj : β → Option α) (w : Fin L → β)
    (h : L < k) :
    validSubwordWindows proj w k = ∅ := by
  ext i
  simp only [mem_validSubwordWindows, Finset.notMem_empty, iff_false]
  rintro ⟨hi, _⟩
  omega

/-- The number of valid length-$k$ windows is at most $L + 1 - k$ (in particular $0$ when
$L < k$). -/
theorem card_validSubwordWindows_le {L : ℕ} (proj : β → Option α) (w : Fin L → β) (k : ℕ) :
    (validSubwordWindows proj w k).card ≤ L + 1 - k := by
  classical
  calc
    (validSubwordWindows proj w k).card ≤ (Finset.range (L + 1 - k)).card :=
      Finset.card_filter_le _ _
    _ = L + 1 - k := Finset.card_range _

/-- When $\pi = \mathrm{Option.some}$, the valid length-$k$ windows are precisely
`Finset.range (L + 1 - k)` (which is empty when $L < k$). -/
@[simp]
theorem validSubwordWindows_some {L : ℕ} (w : Fin L → α) (k : ℕ) :
    validSubwordWindows Option.some w k = Finset.range (L + 1 - k) := by
  ext i
  simp only [mem_validSubwordWindows, validWindowAt, Finset.mem_range, Option.isSome_some,
    implies_true, exists_prop, and_true]
  omega

/-- The filtered occurrence cloud $\mathrm{Occ}_\pi(w, u) \subseteq \mathbb{N}$ of $0$-based
starting indices $i$ with $i + k \le L$ at which the projected length-$k$ window of $w$ equals $u$.
Works uniformly for all $k, L \in \mathbb{N}$ and is automatically empty when $L < k$. -/
noncomputable def filteredSubwordOccurrences {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) : Finset ℕ := by
  classical
  exact (Finset.range (L + 1 - k)).filter fun i ↦ matchesSubwordAt proj w k u i

/-- Definitional unfolding of `Tuple.filteredSubwordOccurrences`. -/
theorem filteredSubwordOccurrences_def {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) :
    filteredSubwordOccurrences proj w k u =
      let _ := Classical.decPred (matchesSubwordAt proj w k u)
      (Finset.range (L + 1 - k)).filter fun i ↦ matchesSubwordAt proj w k u i := by
  classical
  rfl

/-- Membership characterization for `Tuple.filteredSubwordOccurrences`: a natural number $i$ belongs
to `Tuple.filteredSubwordOccurrences proj w k u` if and only if
`Tuple.matchesSubwordAt proj w k u i` holds. -/
@[simp, grind =]
theorem mem_filteredSubwordOccurrences {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) (i : ℕ) :
    i ∈ filteredSubwordOccurrences proj w k u ↔ matchesSubwordAt proj w k u i := by
  classical
  simp only [filteredSubwordOccurrences, Finset.mem_filter, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨hi, _⟩
  omega

/-- The filtered occurrence count $|\mathrm{Occ}_\pi(w, u)|$ of a target $k$-mer $u$ in $w$ under
partial projection $\pi$. -/
noncomputable def filteredSubwordCount {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) : ℕ :=
  (filteredSubwordOccurrences proj w k u).card

/-- Definitional unfolding of `Tuple.filteredSubwordCount`. -/
theorem filteredSubwordCount_def {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) :
    filteredSubwordCount proj w k u = (filteredSubwordOccurrences proj w k u).card :=
  rfl

/-- Every filtered occurrence cloud is a subset of `Tuple.validSubwordWindows proj w k`. -/
theorem filteredSubwordOccurrences_subset_validSubwordWindows {L : ℕ} (proj : β → Option α)
    (w : Fin L → β) (k : ℕ) (u : Fin k → α) :
    filteredSubwordOccurrences proj w k u ⊆ validSubwordWindows proj w k := by
  intro i hi
  exact (mem_validSubwordWindows proj w k i).mpr
    (validWindowAt_of_matchesSubwordAt ((mem_filteredSubwordOccurrences proj w k u i).mp hi))

/-- When $L < k$, every filtered occurrence cloud is empty. -/
theorem filteredSubwordOccurrences_eq_empty_of_lt {L k : ℕ} (proj : β → Option α)
    (w : Fin L → β) (u : Fin k → α) (h : L < k) :
    filteredSubwordOccurrences proj w k u = ∅ := by
  ext i
  simp only [mem_filteredSubwordOccurrences, Finset.notMem_empty, iff_false]
  rintro ⟨hi, _⟩
  omega

/-- Non-standard character exclusion: if $i + j < L$ for some offset $j < k$ whose letter projects
to `none`, then starting index $i$ cannot belong to `Tuple.filteredSubwordOccurrences proj w k u`
for any $k$-mer $u : \mathrm{Fin}\,k \to \alpha$. -/
theorem notMem_filteredSubwordOccurrences_of_proj_eq_none {L k i j : ℕ}
    (proj : β → Option α) (w : Fin L → β) (u : Fin k → α) (hj : j < k) (hij : i + j < L)
    (hnone : proj (w ⟨i + j, hij⟩) = none) :
    i ∉ filteredSubwordOccurrences proj w k u := by
  rw [mem_filteredSubwordOccurrences]
  rintro ⟨hi, hmatch⟩
  have hsome := hmatch ⟨j, hj⟩
  simp only [hnone, reduceCtorEq] at hsome

/-- Exact order-preserving bridge to `Tuple.subwordOccurrences`: when $\pi = \mathrm{Option.some}$,
`Tuple.filteredSubwordOccurrences Option.some w k u` is the image under `Fin.val` of
`Tuple.subwordOccurrences w u` (valid for all $L, k \in \mathbb{N}$). -/
theorem filteredSubwordOccurrences_some [DecidableEq α] {L : ℕ} (w : Fin L → α) (k : ℕ)
    (u : Fin k → α) :
    filteredSubwordOccurrences Option.some w k u =
      (subwordOccurrences w u).image Fin.val := by
  ext i
  simp only [mem_filteredSubwordOccurrences, matchesSubwordAt, Option.some.injEq,
    Finset.mem_image, mem_subwordOccurrences]
  constructor
  · rintro ⟨hi, hmatch⟩
    refine ⟨⟨i, by omega⟩, ?_, rfl⟩
    ext j
    exact hmatch j
  · rintro ⟨idx, hsub, rfl⟩
    refine ⟨by have := idx.isLt; omega, fun j ↦ ?_⟩
    simpa [subwordAt_apply] using congr_fun hsub j

/-- Cardinality bridge between `Tuple.filteredSubwordOccurrences Option.some` and
`Tuple.subwordCount`. -/
theorem card_filteredSubwordOccurrences_some [DecidableEq α] {L : ℕ} (w : Fin L → α) (k : ℕ)
    (u : Fin k → α) :
    (filteredSubwordOccurrences Option.some w k u).card = subwordCount w u := by
  rw [filteredSubwordOccurrences_some, Finset.card_image_of_injective _ Fin.val_injective,
    subwordCount_def]

end Tuple

namespace List

variable {α β : Type*}

/-- Filtered length-$k$ occurrence cloud of a target $k$-mer $u : \mathrm{Fin}\,k \to \alpha$ in a
finite list $w : \mathrm{List}\,\beta$ under partial projection
$\pi : \beta \to \mathrm{Option}\,\alpha$, defined via the canonical tuple view `w.get`. -/
noncomputable def filteredSubwordOccurrences (proj : β → Option α) (w : List β) (k : ℕ)
    (u : Fin k → α) : Finset ℕ :=
  Tuple.filteredSubwordOccurrences proj w.get k u

/-- Definitional unfolding of `List.filteredSubwordOccurrences`. -/
theorem filteredSubwordOccurrences_def (proj : β → Option α) (w : List β) (k : ℕ)
    (u : Fin k → α) :
    w.filteredSubwordOccurrences proj k u = Tuple.filteredSubwordOccurrences proj w.get k u :=
  rfl

/-- Membership characterization for `List.filteredSubwordOccurrences`: a natural number $i$ belongs
to `w.filteredSubwordOccurrences proj k u` if and only if $i + k \le |w|$ and
$\pi(w[i + j]) = \mathrm{some}(u(j))$ for every $j \in \mathrm{Fin}\,k$. -/
@[simp, grind =]
theorem mem_filteredSubwordOccurrences (proj : β → Option α) (w : List β) (k : ℕ)
    (u : Fin k → α) (i : ℕ) :
    i ∈ w.filteredSubwordOccurrences proj k u ↔
      ∃ hi : i + k ≤ w.length, ∀ j : Fin k, proj w[i + j.val] = some (u j) := by
  simp [filteredSubwordOccurrences, Tuple.mem_filteredSubwordOccurrences, Tuple.matchesSubwordAt]

/-- Compatibility bridge between `List.filteredSubwordOccurrences` on `List.ofFn w` and
`Tuple.filteredSubwordOccurrences` on $w : \mathrm{Fin}\,L \to \beta$. -/
@[simp, grind =]
theorem filteredSubwordOccurrences_ofFn {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) :
    (List.ofFn w).filteredSubwordOccurrences proj k u =
      Tuple.filteredSubwordOccurrences proj w k u := by
  ext i
  simp only [mem_filteredSubwordOccurrences, List.length_ofFn, List.getElem_ofFn,
    Tuple.mem_filteredSubwordOccurrences, Tuple.matchesSubwordAt]

end List

end FilteredOccurrenceClouds

section PartitionAndSparsity

namespace Tuple

variable {α β : Type*}

/-- Pairwise disjointness of filtered occurrence clouds across distinct $k$-mers: if $u \ne v$,
then `Tuple.filteredSubwordOccurrences proj w k u` and
`Tuple.filteredSubwordOccurrences proj w k v` are disjoint. -/
theorem disjoint_filteredSubwordOccurrences {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) {u v : Fin k → α} (huv : u ≠ v) :
    Disjoint (filteredSubwordOccurrences proj w k u) (filteredSubwordOccurrences proj w k v) := by
  rw [Finset.disjoint_left]
  intro i hu hv
  exact huv (eq_of_matchesSubwordAt
    ((mem_filteredSubwordOccurrences proj w k u i).mp hu)
    ((mem_filteredSubwordOccurrences proj w k v i).mp hv))

/-- Over a finite alphabet $\alpha$, the filtered occurrence clouds
$\{\mathrm{Occ}_\pi(w, u)\}_{u \in \alpha^k}$ partition `Tuple.validSubwordWindows proj w k`. -/
theorem biUnion_filteredSubwordOccurrences [Fintype α] {L : ℕ} (proj : β → Option α)
    (w : Fin L → β) (k : ℕ) :
    (Finset.univ : Finset (Fin k → α)).biUnion (filteredSubwordOccurrences proj w k) =
      validSubwordWindows proj w k := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_filteredSubwordOccurrences,
    mem_validSubwordWindows, validWindowAt_iff_exists_eq_some, matchesSubwordAt]
  constructor
  · rintro ⟨u, hi, hmatch⟩
    exact ⟨hi, u, hmatch⟩
  · rintro ⟨hi, u, hmatch⟩
    exact ⟨u, hi, hmatch⟩

/-- Exact partition cardinality identity: summing the filtered occurrence counts over all
$u \in \alpha^k$ equals the number of valid length-$k$ windows. -/
theorem sum_card_filteredSubwordOccurrences [Fintype α] {L : ℕ} (proj : β → Option α)
    (w : Fin L → β) (k : ℕ) :
    ∑ u : Fin k → α, (filteredSubwordOccurrences proj w k u).card =
      (validSubwordWindows proj w k).card := by
  rw [← biUnion_filteredSubwordOccurrences proj w k, Finset.card_biUnion]
  intro u _ v _ huv
  exact disjoint_filteredSubwordOccurrences proj w k huv

/-- Total occurrence count upper bound:
$\sum_{u \in \alpha^k} |\mathrm{Occ}_\pi(w, u)| \le L + 1 - k$ (and in particular equals $0$ when
$L < k$). -/
theorem sum_card_filteredSubwordOccurrences_le [Fintype α] {L : ℕ} (proj : β → Option α)
    (w : Fin L → β) (k : ℕ) :
    ∑ u : Fin k → α, (filteredSubwordOccurrences proj w k u).card ≤ L + 1 - k := by
  rw [sum_card_filteredSubwordOccurrences]
  exact card_validSubwordWindows_le proj w k

/-- When $L < k$, the total filtered occurrence count across all $u \in \alpha^k$ is $0$. -/
theorem sum_card_filteredSubwordOccurrences_eq_zero_of_lt [Fintype α] {L k : ℕ}
    (proj : β → Option α) (w : Fin L → β) (h : L < k) :
    ∑ u : Fin k → α, (filteredSubwordOccurrences proj w k u).card = 0 := by
  rw [sum_card_filteredSubwordOccurrences, validSubwordWindows_eq_empty_of_lt proj w h,
    Finset.card_empty]

/-- The support finset $\mathcal{S}_\pi(w, k) \subseteq \alpha^k$ of all length-$k$ words over
$\alpha$ whose filtered occurrence cloud in $w$ is nonempty. -/
noncomputable def filteredSubwordSet [Fintype α] {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) : Finset (Fin k → α) := by
  classical
  exact (Finset.univ : Finset (Fin k → α)).filter fun u ↦
    (filteredSubwordOccurrences proj w k u).Nonempty

/-- Definitional unfolding of `Tuple.filteredSubwordSet`. -/
theorem filteredSubwordSet_def [Fintype α] {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) :
    filteredSubwordSet proj w k =
      let _ := Classical.decPred fun u : Fin k → α ↦
        (filteredSubwordOccurrences proj w k u).Nonempty
      (Finset.univ : Finset (Fin k → α)).filter fun u ↦
        (filteredSubwordOccurrences proj w k u).Nonempty := by
  ext u
  classical
  simp [filteredSubwordSet]

/-- A $k$-mer $u : \mathrm{Fin}\,k \to \alpha$ belongs to `Tuple.filteredSubwordSet proj w k` if and
only if its filtered occurrence cloud is nonempty. -/
@[simp, grind =]
theorem mem_filteredSubwordSet [Fintype α] {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) :
    u ∈ filteredSubwordSet proj w k ↔ (filteredSubwordOccurrences proj w k u).Nonempty := by
  classical
  simp [filteredSubwordSet]

/-- When $\pi = \mathrm{Option.some}$, `Tuple.filteredSubwordSet Option.some w k` coincides with
`Tuple.subwordSet k w`. -/
theorem filteredSubwordSet_some [Fintype α] [DecidableEq α] {L : ℕ} (w : Fin L → α) (k : ℕ) :
    filteredSubwordSet Option.some w k = subwordSet k w := by
  ext u
  rw [mem_filteredSubwordSet, filteredSubwordOccurrences_some, Finset.image_nonempty,
    mem_subwordSet]
  simp [Finset.Nonempty]

/-- Sparsity bound by valid windows: the number of occurring $k$-mers is at most the number of
valid length-$k$ windows. -/
theorem card_filteredSubwordSet_le_validSubwordWindows [Fintype α] {L : ℕ}
    (proj : β → Option α) (w : Fin L → β) (k : ℕ) :
    (filteredSubwordSet proj w k).card ≤ (validSubwordWindows proj w k).card := by
  calc
    (filteredSubwordSet proj w k).card
      = ∑ _u ∈ filteredSubwordSet proj w k, 1 := by simp
    _ ≤ ∑ u ∈ filteredSubwordSet proj w k, (filteredSubwordOccurrences proj w k u).card := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      exact Finset.card_pos.mpr ((mem_filteredSubwordSet proj w k u).mp hu)
    _ ≤ ∑ u : Fin k → α, (filteredSubwordOccurrences proj w k u).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (validSubwordWindows proj w k).card := sum_card_filteredSubwordOccurrences proj w k

/-- Sparsity bound by window count: $|\mathcal{S}_\pi(w, k)| \le L + 1 - k$ (and in particular
equals $0$ when $L < k$). -/
theorem card_filteredSubwordSet_le_sub [Fintype α] {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) :
    (filteredSubwordSet proj w k).card ≤ L + 1 - k :=
  (card_filteredSubwordSet_le_validSubwordWindows proj w k).trans
    (card_validSubwordWindows_le proj w k)

/-- Alphabet-power upper bound: $|\mathcal{S}_\pi(w, k)| \le |\alpha|^k$. -/
theorem card_filteredSubwordSet_le_pow [Fintype α] {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) :
    (filteredSubwordSet proj w k).card ≤ (Fintype.card α) ^ k := by
  calc
    (filteredSubwordSet proj w k).card ≤ (Finset.univ : Finset (Fin k → α)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = (Fintype.card α) ^ k := by simp

/-- The finset of length-$k$ words over $\alpha$ whose filtered occurrence cloud in $w$ is empty. -/
noncomputable def zeroOccurrenceSubwords [Fintype α] {L : ℕ} (proj : β → Option α)
    (w : Fin L → β) (k : ℕ) : Finset (Fin k → α) := by
  classical
  exact (Finset.univ : Finset (Fin k → α)).filter fun u ↦
    filteredSubwordOccurrences proj w k u = ∅

/-- Definitional unfolding of `Tuple.zeroOccurrenceSubwords`. -/
theorem zeroOccurrenceSubwords_def [Fintype α] {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) :
    zeroOccurrenceSubwords proj w k =
      let _ := Classical.decPred fun u : Fin k → α ↦
        filteredSubwordOccurrences proj w k u = ∅
      (Finset.univ : Finset (Fin k → α)).filter fun u ↦
        filteredSubwordOccurrences proj w k u = ∅ := by
  ext u
  classical
  simp [zeroOccurrenceSubwords]

/-- Membership characterization for `Tuple.zeroOccurrenceSubwords`. -/
@[simp, grind =]
theorem mem_zeroOccurrenceSubwords [Fintype α] {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) :
    u ∈ zeroOccurrenceSubwords proj w k ↔ filteredSubwordOccurrences proj w k u = ∅ := by
  classical
  simp [zeroOccurrenceSubwords]

/-- Exact complement cardinality identity for empty-cloud $k$-mers:
$|\{u \in \alpha^k : \mathrm{Occ}_\pi(w, u) = \emptyset\}| = |\alpha|^k - |\mathcal{S}_\pi(w, k)|$.
-/
theorem card_zeroOccurrenceSubwords [Fintype α] {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) :
    (zeroOccurrenceSubwords proj w k).card =
      (Fintype.card α) ^ k - (filteredSubwordSet proj w k).card := by
  classical
  have hdisj : Disjoint (zeroOccurrenceSubwords proj w k) (filteredSubwordSet proj w k) := by
    rw [Finset.disjoint_left]
    intro u h0 hne
    rw [mem_zeroOccurrenceSubwords] at h0
    rw [mem_filteredSubwordSet, h0] at hne
    exact Finset.not_nonempty_empty hne
  have hunion : zeroOccurrenceSubwords proj w k ∪ filteredSubwordSet proj w k = Finset.univ := by
    ext u
    simp only [Finset.mem_union, mem_zeroOccurrenceSubwords, mem_filteredSubwordSet,
      Finset.mem_univ, iff_true, Finset.nonempty_iff_ne_empty]
    exact eq_or_ne _ _
  have hsum : (zeroOccurrenceSubwords proj w k).card + (filteredSubwordSet proj w k).card =
      (Fintype.card α) ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  omega

/-- Zero-row sparsity lower bound: the number of length-$k$ words with empty filtered occurrence
cloud is at least $|\alpha|^k - (L + 1 - k)$ (and equals $|\alpha|^k$ when $L < k$). -/
theorem le_card_zeroOccurrenceSubwords [Fintype α] {L : ℕ} (proj : β → Option α)
    (w : Fin L → β) (k : ℕ) :
    (Fintype.card α) ^ k - (L + 1 - k) ≤ (zeroOccurrenceSubwords proj w k).card := by
  rw [card_zeroOccurrenceSubwords]
  exact Nat.sub_le_sub_left (card_filteredSubwordSet_le_sub proj w k) _

end Tuple

end PartitionAndSparsity

section SortedPositionsAndGaps

namespace Finset

/-- The strictly increasing enumeration `Fin P.card → ℕ` of a finite set of natural positions
$P \subseteq \mathbb{N}$, realized by `Finset.orderEmbOfFin P rfl`. -/
def sortedPositions (P : Finset ℕ) : Fin P.card → ℕ :=
  P.orderEmbOfFin rfl

/-- Definitional unfolding of `Finset.sortedPositions`. -/
theorem sortedPositions_def (P : Finset ℕ) :
    sortedPositions P = P.orderEmbOfFin rfl :=
  rfl

/-- `Finset.sortedPositions P` is strictly increasing. -/
theorem strictMono_sortedPositions (P : Finset ℕ) : StrictMono (sortedPositions P) :=
  (P.orderEmbOfFin rfl).strictMono

/-- Every value of `Finset.sortedPositions P` lies in $P$. -/
@[simp]
theorem sortedPositions_mem (P : Finset ℕ) (i : Fin P.card) :
    sortedPositions P i ∈ P :=
  P.orderEmbOfFin_mem rfl i

/-- The image of `Finset.univ` under `Finset.sortedPositions P` equals $P$. -/
@[simp]
theorem image_sortedPositions_univ (P : Finset ℕ) :
    Finset.univ.image (sortedPositions P) = P :=
  P.image_orderEmbOfFin_univ rfl

/-- For nonempty $P \subseteq \mathbb{N}$, `sortedPositions P` at index $0$ equals `P.min'`. -/
theorem sortedPositions_zero {P : Finset ℕ} (hP : P.Nonempty) :
    sortedPositions P ⟨0, Finset.card_pos.mpr hP⟩ = P.min' hP :=
  P.orderEmbOfFin_zero rfl (Finset.card_pos.mpr hP)

/-- For nonempty $P \subseteq \mathbb{N}$, `sortedPositions P` at its last index equals `P.max'`. -/
theorem sortedPositions_last {P : Finset ℕ} (hP : P.Nonempty) :
    sortedPositions P ⟨P.card - 1, Nat.sub_lt (Finset.card_pos.mpr hP) Nat.zero_lt_one⟩ =
      P.max' hP :=
  P.orderEmbOfFin_last rfl (Finset.card_pos.mpr hP)

/-- The consecutive gap sequence $\Delta_P : \mathrm{Fin}(|P| - 1) \to \mathbb{N}$ of a finite set
of positions $P \subseteq \mathbb{N}$, given by
$\Delta_P(i) = p_{i+1} - p_i$ where $p_0 < p_1 < \dots < p_{|P|-1}$ enumerates $P$. -/
def consecutiveGap (P : Finset ℕ) (i : Fin (P.card - 1)) : ℕ :=
  sortedPositions P ⟨i.val + 1, by omega⟩ - sortedPositions P ⟨i.val, by omega⟩

/-- Definitional unfolding of `Finset.consecutiveGap`. -/
theorem consecutiveGap_def (P : Finset ℕ) (i : Fin (P.card - 1)) :
    consecutiveGap P i =
      sortedPositions P ⟨i.val + 1, by omega⟩ - sortedPositions P ⟨i.val, by omega⟩ :=
  rfl

/-- Every consecutive gap of a finite set of natural positions is at least $1$. -/
theorem one_le_consecutiveGap (P : Finset ℕ) (i : Fin (P.card - 1)) :
    1 ≤ consecutiveGap P i := by
  have hlt : sortedPositions P ⟨i.val, by omega⟩ < sortedPositions P ⟨i.val + 1, by omega⟩ :=
    strictMono_sortedPositions P (show (⟨i.val, by omega⟩ : Fin P.card) < ⟨i.val + 1, by omega⟩ by
      simp)
  rw [consecutiveGap_def]
  omega

/-- Every consecutive gap of a finite set of natural positions is strictly positive. -/
theorem consecutiveGap_pos (P : Finset ℕ) (i : Fin (P.card - 1)) :
    0 < consecutiveGap P i :=
  one_le_consecutiveGap P i

/-- Telescoping sum of consecutive gaps in terms of the first and last sorted positions. -/
theorem sum_consecutiveGap_eq_last_sub_zero {P : Finset ℕ} (hP : P.Nonempty) :
    ∑ i : Fin (P.card - 1), consecutiveGap P i =
      sortedPositions P ⟨P.card - 1, Nat.sub_lt (Finset.card_pos.mpr hP) Nat.zero_lt_one⟩ -
        sortedPositions P ⟨0, Finset.card_pos.mpr hP⟩ := by
  have hpos : 0 < P.card := Finset.card_pos.mpr hP
  let f : ℕ → ℕ := fun n ↦
    if hn : n < P.card then sortedPositions P ⟨n, hn⟩
    else sortedPositions P ⟨P.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  have hf_mono : Monotone f := by
    intro a b hab
    by_cases ha : a < P.card
    · by_cases hb : b < P.card
      · simp only [f, ha, hb, ↓reduceDIte]
        exact (strictMono_sortedPositions P).monotone
          (show (⟨a, ha⟩ : Fin P.card) ≤ ⟨b, hb⟩ from hab)
      · simp only [f, ha, hb, ↓reduceDIte]
        exact (strictMono_sortedPositions P).monotone
          (show (⟨a, ha⟩ : Fin P.card) ≤ ⟨P.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ by
            simp only [Fin.mk_le_mk]; omega)
    · have hb : ¬ b < P.card := by omega
      simp only [f, ha, hb, ↓reduceDIte, le_refl]
  have hsum :
      ∑ i : Fin (P.card - 1), consecutiveGap P i =
        ∑ i ∈ Finset.range (P.card - 1), (f (i + 1) - f i) := by
    have hfin : ∑ i : Fin (P.card - 1), consecutiveGap P i =
        ∑ i : Fin (P.card - 1), (f (i.val + 1) - f i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : i.val + 1 < P.card := by omega
      have h0 : i.val < P.card := by omega
      simp [f, h1, h0, consecutiveGap_def]
    rw [hfin, Fin.sum_univ_eq_sum_range (fun n ↦ f (n + 1) - f n)]
  rw [hsum, Finset.sum_range_tsub hf_mono]
  have hlast : P.card - 1 < P.card := Nat.sub_lt hpos Nat.zero_lt_one
  simp [f, hlast, hpos]

/-- Telescoping span identity: for any nonempty $P \subseteq \mathbb{N}$, the sum of all
consecutive gaps equals `P.max' hP - P.min' hP`. -/
theorem sum_consecutiveGap_eq_max'_sub_min' {P : Finset ℕ} (hP : P.Nonempty) :
    ∑ i : Fin (P.card - 1), consecutiveGap P i = P.max' hP - P.min' hP := by
  rw [sum_consecutiveGap_eq_last_sub_zero hP, sortedPositions_last hP, sortedPositions_zero hP]

/-- Shifting a finite set of natural positions by $c \in \mathbb{N}$ preserves its cardinality. -/
@[simp]
theorem card_image_add (P : Finset ℕ) (c : ℕ) :
    (P.image (· + c)).card = P.card :=
  Finset.card_image_of_injective P (add_left_injective c)

/-- Shifting a finite set of natural positions by $c \in \mathbb{N}$ shifts every sorted position
by $c$. -/
theorem sortedPositions_image_add (P : Finset ℕ) (c : ℕ) (i : Fin (P.image (· + c)).card) :
    sortedPositions (P.image (· + c)) i =
      sortedPositions P (i.cast (card_image_add P c)) + c := by
  let f : Fin (P.image (· + c)).card → ℕ :=
    fun j ↦ sortedPositions P (j.cast (card_image_add P c)) + c
  have hf_mem : ∀ j, f j ∈ P.image (· + c) := fun j ↦
    Finset.mem_image.mpr ⟨sortedPositions P (j.cast (card_image_add P c)),
      sortedPositions_mem P _, rfl⟩
  have hf_mono : StrictMono f := fun j₁ j₂ h ↦
    Nat.add_lt_add_right (strictMono_sortedPositions P (show j₁.cast _ < j₂.cast _ from h)) c
  have heq : f = sortedPositions (P.image (· + c)) :=
    Finset.orderEmbOfFin_unique rfl hf_mem hf_mono
  exact (congr_fun heq i).symm

/-- Translation invariance of consecutive gaps: shifting $P \subseteq \mathbb{N}$ by $c$ preserves
every consecutive gap identically. -/
theorem consecutiveGap_image_add (P : Finset ℕ) (c : ℕ)
    (i : Fin ((P.image (· + c)).card - 1)) :
    consecutiveGap (P.image (· + c)) i =
      consecutiveGap P ⟨i.val, by rw [← card_image_add P c]; exact i.isLt⟩ := by
  rw [consecutiveGap_def, consecutiveGap_def, sortedPositions_image_add,
    sortedPositions_image_add]
  change (sortedPositions P ⟨i.val + 1, _⟩ + c) - (sortedPositions P ⟨i.val, _⟩ + c) =
    sortedPositions P ⟨i.val + 1, _⟩ - sortedPositions P ⟨i.val, _⟩
  exact Nat.add_sub_add_right _ c _

/-- Reflecting a bounded finite set $P \subseteq \{0, \dots, M\}$ via $x \mapsto M - x$ preserves
cardinality. -/
theorem card_image_sub_left {P : Finset ℕ} {M : ℕ} (hM : ∀ x ∈ P, x ≤ M) :
    (P.image (M - ·)).card = P.card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
  have hx' := hM x hx
  have hy' := hM y hy
  change M - x = M - y at hxy
  omega

/-- Reflecting a bounded finite set $P \subseteq \{0, \dots, M\}$ via $x \mapsto M - x$ reverses
its sorted enumeration: the $i$-th sorted position of $M - P$ is
$M - \mathrm{sortedPositions}\,P\,(\mathrm{Fin.rev}\,i)$. -/
theorem sortedPositions_image_sub_left {P : Finset ℕ} {M : ℕ} (hM : ∀ x ∈ P, x ≤ M)
    (i : Fin (P.image (M - ·)).card) :
    sortedPositions (P.image (M - ·)) i =
      M - sortedPositions P ((i.cast (card_image_sub_left hM)).rev) := by
  let f : Fin (P.image (M - ·)).card → ℕ :=
    fun j ↦ M - sortedPositions P ((j.cast (card_image_sub_left hM)).rev)
  have hf_mem : ∀ j, f j ∈ P.image (M - ·) := fun j ↦
    Finset.mem_image.mpr ⟨sortedPositions P ((j.cast (card_image_sub_left hM)).rev),
      sortedPositions_mem P _, rfl⟩
  have hf_mono : StrictMono f := by
    intro j₁ j₂ h
    have hrev :
        (j₂.cast (card_image_sub_left hM)).rev < (j₁.cast (card_image_sub_left hM)).rev := by
      simp only [Fin.lt_def, Fin.val_rev, Fin.val_cast]
      have h1 := j₁.isLt
      have h2 := j₂.isLt
      have hlt : j₁.val < j₂.val := h
      have hcard := card_image_sub_left hM
      omega
    have hlt := strictMono_sortedPositions P hrev
    have hle1 := hM _ (sortedPositions_mem P ((j₁.cast (card_image_sub_left hM)).rev))
    have hle2 := hM _ (sortedPositions_mem P ((j₂.cast (card_image_sub_left hM)).rev))
    dsimp only [f]
    omega
  have heq : f = sortedPositions (P.image (M - ·)) :=
    Finset.orderEmbOfFin_unique rfl hf_mem hf_mono
  exact (congr_fun heq i).symm

/-- Reflecting a bounded finite set $P \subseteq \{0, \dots, M\}$ via $x \mapsto M - x$ reverses
its consecutive gap sequence. -/
theorem consecutiveGap_image_sub_left {P : Finset ℕ} {M : ℕ} (hM : ∀ x ∈ P, x ≤ M)
    (i : Fin ((P.image (M - ·)).card - 1)) :
    consecutiveGap (P.image (M - ·)) i =
      consecutiveGap P ((i.cast (by rw [card_image_sub_left hM])).rev) := by
  rw [consecutiveGap_def, consecutiveGap_def, sortedPositions_image_sub_left hM,
    sortedPositions_image_sub_left hM]
  have hcard : (P.image (M - ·)).card = P.card := card_image_sub_left hM
  have hi : i.val < P.card - 1 := by omega
  have hidx1 :
      ((⟨i.val + 1, by omega⟩ : Fin (P.image (M - ·)).card).cast hcard).rev =
        ⟨(P.card - 1) - 1 - i.val, by omega⟩ := by
    ext
    simp only [Fin.val_rev, Fin.val_cast]
    omega
  have hidx0 :
      ((⟨i.val, by omega⟩ : Fin (P.image (M - ·)).card).cast hcard).rev =
        ⟨(P.card - 1) - 1 - i.val + 1, by omega⟩ := by
    ext
    simp only [Fin.val_rev, Fin.val_cast]
    omega
  have hle0 := hM _ (sortedPositions_mem P ⟨(P.card - 1) - 1 - i.val + 1, by omega⟩)
  have hle1 := hM _ (sortedPositions_mem P ⟨(P.card - 1) - 1 - i.val, by omega⟩)
  have hlt : sortedPositions P ⟨(P.card - 1) - 1 - i.val, by omega⟩ <
      sortedPositions P ⟨(P.card - 1) - 1 - i.val + 1, by omega⟩ :=
    strictMono_sortedPositions P (by simp only [Fin.mk_lt_mk]; omega)
  rw [hidx1, hidx0]
  have hcongr1 : (⟨((i.cast (by rw [hcard])).rev).val + 1, by omega⟩ : Fin P.card) =
      ⟨(P.card - 1) - 1 - i.val + 1, by omega⟩ := by
    ext
    simp only [Fin.val_rev, Fin.val_cast]
    omega
  have hcongr0 : (⟨((i.cast (by rw [hcard])).rev).val, by omega⟩ : Fin P.card) =
      ⟨(P.card - 1) - 1 - i.val, by omega⟩ := by
    ext
    simp only [Fin.val_rev, Fin.val_cast]
    omega
  rw [hcongr1, hcongr0]
  omega

/-- Reflecting a bounded finite set $P \subseteq \{0, \dots, M\}$ preserves the count of
consecutive gaps strictly exceeding any threshold $r \in \mathbb{N}$. -/
theorem card_filter_consecutiveGap_gt_image_sub_left {P : Finset ℕ} {M : ℕ}
    (hM : ∀ x ∈ P, x ≤ M) (r : ℕ) :
    ((Finset.univ : Finset (Fin ((P.image (M - ·)).card - 1))).filter
        fun i ↦ r < consecutiveGap (P.image (M - ·)) i).card =
      ((Finset.univ : Finset (Fin (P.card - 1))).filter
        fun i ↦ r < consecutiveGap P i).card := by
  have hcard : (P.image (M - ·)).card - 1 = P.card - 1 := by rw [card_image_sub_left hM]
  refine Finset.card_bij (fun i _ ↦ (i.cast hcard).rev) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [← consecutiveGap_image_sub_left hM i]
  · intro i₁ _ i₂ _ h
    have h' : i₁.cast hcard = i₂.cast hcard := Fin.rev_injective h
    ext
    simpa [Fin.ext_iff] using h'
  · intro j hj
    refine ⟨(j.rev).cast hcard.symm, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [consecutiveGap_image_sub_left hM]
    simpa using hj

/-- Congruence for `Finset.consecutiveGap` across equal finsets. -/
theorem consecutiveGap_congr {P Q : Finset ℕ} (hPQ : P = Q) (i : Fin (P.card - 1)) :
    consecutiveGap P i = consecutiveGap Q (i.cast (by rw [hPQ])) := by
  subst hPQ
  rfl

end Finset

end SortedPositionsAndGaps

section ReversalSymmetry

namespace Tuple

variable {α β : Type*}

/-- Word-reversal reflection of filtered occurrence clouds: reversing $w$ via `Fin.rev` reflects
the occurrence cloud of $u \circ \mathrm{Fin.rev}$ by $i \mapsto (L - k) - i$. -/
theorem filteredSubwordOccurrences_comp_rev {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) :
    filteredSubwordOccurrences proj (w ∘ Fin.rev) k (u ∘ Fin.rev) =
      (filteredSubwordOccurrences proj w k u).image ((L - k) - ·) := by
  ext i
  simp only [mem_filteredSubwordOccurrences, Finset.mem_image, matchesSubwordAt,
    Function.comp_apply]
  constructor
  · rintro ⟨hi, hmatch⟩
    refine ⟨L - k - i, ⟨by omega, fun j ↦ ?_⟩, by omega⟩
    have hj := hmatch j.rev
    have hidx : (⟨i + j.rev.val, by omega⟩ : Fin L).rev = ⟨L - k - i + j.val, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      have := j.isLt
      omega
    rw [hidx, Fin.rev_rev] at hj
    exact hj
  · rintro ⟨m, ⟨hm, hmatch⟩, rfl⟩
    refine ⟨by omega, fun j ↦ ?_⟩
    have hj := hmatch j.rev
    have hidx : (⟨L - k - m + j.val, by omega⟩ : Fin L).rev = ⟨m + j.rev.val, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      have := j.isLt
      omega
    rw [hidx]
    exact hj

/-- Reversing a word preserves the cardinality of every filtered occurrence cloud (matching the
reversed $k$-mer $u \circ \mathrm{Fin.rev}$). -/
theorem card_filteredSubwordOccurrences_comp_rev {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) :
    (filteredSubwordOccurrences proj (w ∘ Fin.rev) k (u ∘ Fin.rev)).card =
      (filteredSubwordOccurrences proj w k u).card := by
  rw [filteredSubwordOccurrences_comp_rev]
  refine Finset.card_image_sub_left fun x hx ↦ ?_
  obtain ⟨hx', _⟩ := (mem_filteredSubwordOccurrences proj w k u x).mp hx
  omega

/-- Reversing a word reverses the consecutive gap sequence of every filtered occurrence cloud. -/
theorem consecutiveGap_filteredSubwordOccurrences_comp_rev {L : ℕ} (proj : β → Option α)
    (w : Fin L → β) (k : ℕ) (u : Fin k → α)
    (i : Fin ((filteredSubwordOccurrences proj (w ∘ Fin.rev) k (u ∘ Fin.rev)).card - 1)) :
    Finset.consecutiveGap (filteredSubwordOccurrences proj (w ∘ Fin.rev) k (u ∘ Fin.rev)) i =
      Finset.consecutiveGap (filteredSubwordOccurrences proj w k u)
        ((i.cast (by rw [card_filteredSubwordOccurrences_comp_rev])).rev) := by
  have hM : ∀ x ∈ filteredSubwordOccurrences proj w k u, x ≤ L - k := fun x hx ↦ by
    obtain ⟨hx', _⟩ := (mem_filteredSubwordOccurrences proj w k u x).mp hx
    omega
  rw [Finset.consecutiveGap_congr (filteredSubwordOccurrences_comp_rev proj w k u) i,
    Finset.consecutiveGap_image_sub_left hM]
  rfl

/-- Reversing a word preserves the number of consecutive occurrence gaps exceeding any threshold
$r \in \mathbb{N}$. -/
theorem card_filter_consecutiveGap_gt_comp_rev {L : ℕ} (proj : β → Option α) (w : Fin L → β)
    (k : ℕ) (u : Fin k → α) (r : ℕ) :
    ((Finset.univ : Finset
        (Fin ((filteredSubwordOccurrences proj (w ∘ Fin.rev) k (u ∘ Fin.rev)).card - 1))).filter
        fun i ↦ r < Finset.consecutiveGap
          (filteredSubwordOccurrences proj (w ∘ Fin.rev) k (u ∘ Fin.rev)) i).card =
      ((Finset.univ : Finset (Fin ((filteredSubwordOccurrences proj w k u).card - 1))).filter
        fun i ↦ r < Finset.consecutiveGap (filteredSubwordOccurrences proj w k u) i).card := by
  have hM : ∀ x ∈ filteredSubwordOccurrences proj w k u, x ≤ L - k := fun x hx ↦ by
    obtain ⟨hx', _⟩ := (mem_filteredSubwordOccurrences proj w k u x).mp hx
    omega
  rw [filteredSubwordOccurrences_comp_rev]
  exact Finset.card_filter_consecutiveGap_gt_image_sub_left hM r

end Tuple

end ReversalSymmetry

section Witnesses

namespace Tuple

/-- Concrete nontrivial witness over `Option (Fin 2)` containing `none` demonstrating non-standard
character exclusion, disjointness of distinct $2$-mer clouds, exact partition of valid windows,
and explicit consecutive gaps.

On the length-$6$ word $w = [\mathrm{some}\,0, \mathrm{some}\,1, \mathrm{none},
\mathrm{some}\,0, \mathrm{some}\,1, \mathrm{some}\,0]$ with $k = 2$:
- windows starting at indices $1$ and $2$ contain `none` and are excluded from every cloud;
- the valid windows are $\{0, 3, 4\}$;
- $u = (0, 1)$ has occurrence cloud $\{0, 3\}$ with unique consecutive gap $3$;
- $v = (1, 0)$ has occurrence cloud $\{4\}$, disjoint from $\{0, 3\}$. -/
theorem exists_filteredOccurrenceCloud_none_exclusion_witness :
    ∃ (w : Fin 6 → Option (Fin 2)) (u v : Fin 2 → Fin 2),
      u ≠ v ∧
      (∀ x : Fin 2 → Fin 2, 1 ∉ filteredSubwordOccurrences id w 2 x) ∧
      (∀ x : Fin 2 → Fin 2, 2 ∉ filteredSubwordOccurrences id w 2 x) ∧
      validSubwordWindows id w 2 = {0, 3, 4} ∧
      filteredSubwordOccurrences id w 2 u = {0, 3} ∧
      filteredSubwordOccurrences id w 2 v = {4} ∧
      Disjoint (filteredSubwordOccurrences id w 2 u) (filteredSubwordOccurrences id w 2 v) ∧
      ∑ i : Fin ((filteredSubwordOccurrences id w 2 u).card - 1),
        Finset.consecutiveGap (filteredSubwordOccurrences id w 2 u) i = 3 := by
  let w : Fin 6 → Option (Fin 2) := ![some 0, some 1, none, some 0, some 1, some 0]
  let u : Fin 2 → Fin 2 := ![0, 1]
  let v : Fin 2 → Fin 2 := ![1, 0]
  have huv : u ≠ v := by
    intro h
    have h0 := congr_fun h 0
    simp [u, v] at h0
  have h1 : ∀ x : Fin 2 → Fin 2, 1 ∉ filteredSubwordOccurrences id w 2 x := fun x ↦
    notMem_filteredSubwordOccurrences_of_proj_eq_none id w x (j := 1) (by omega) (by omega) rfl
  have h2 : ∀ x : Fin 2 → Fin 2, 2 ∉ filteredSubwordOccurrences id w 2 x := fun x ↦
    notMem_filteredSubwordOccurrences_of_proj_eq_none id w x (j := 0) (by omega) (by omega) rfl
  have hvalid : validSubwordWindows id w 2 = {0, 3, 4} := by
    ext i
    simp only [mem_validSubwordWindows, validWindowAt, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hsome⟩
      have hne1 : i ≠ 1 := by
        rintro rfl
        have := hsome 1
        simp [w] at this
      have hne2 : i ≠ 2 := by
        rintro rfl
        have := hsome 0
        simp [w] at this
      omega
    · rintro (rfl | rfl | rfl)
      · refine ⟨by omega, fun j ↦ ?_⟩
        fin_cases j <;> simp [w]
      · refine ⟨by omega, fun j ↦ ?_⟩
        fin_cases j <;> simp [w]
      · refine ⟨by omega, fun j ↦ ?_⟩
        fin_cases j <;> simp [w]
  have hu : filteredSubwordOccurrences id w 2 u = {0, 3} := by
    ext i
    simp only [mem_filteredSubwordOccurrences, matchesSubwordAt, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hmatch⟩
      have hne1 : i ≠ 1 := by
        rintro rfl
        have := hmatch 1
        simp [w] at this
      have hne2 : i ≠ 2 := by
        rintro rfl
        have := hmatch 0
        simp [w] at this
      have hne4 : i ≠ 4 := by
        rintro rfl
        have := hmatch 0
        simp [w, u] at this
      omega
    · rintro (rfl | rfl)
      · refine ⟨by omega, fun j ↦ ?_⟩
        fin_cases j <;> simp [w, u]
      · refine ⟨by omega, fun j ↦ ?_⟩
        fin_cases j <;> simp [w, u]
  have hv : filteredSubwordOccurrences id w 2 v = {4} := by
    ext i
    simp only [mem_filteredSubwordOccurrences, matchesSubwordAt, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hmatch⟩
      have hne0 : i ≠ 0 := by
        rintro rfl
        have := hmatch 0
        simp [w, v] at this
      have hne1 : i ≠ 1 := by
        rintro rfl
        have := hmatch 1
        simp [w] at this
      have hne2 : i ≠ 2 := by
        rintro rfl
        have := hmatch 0
        simp [w] at this
      have hne3 : i ≠ 3 := by
        rintro rfl
        have := hmatch 0
        simp [w, v] at this
      omega
    · rintro rfl
      refine ⟨by omega, fun j ↦ ?_⟩
      fin_cases j <;> simp [w, v]
  have hsum :
      ∑ i : Fin ((filteredSubwordOccurrences id w 2 u).card - 1),
        Finset.consecutiveGap (filteredSubwordOccurrences id w 2 u) i = 3 := by
    have hne : (filteredSubwordOccurrences id w 2 u).Nonempty := by
      rw [hu]; simp
    rw [Finset.sum_consecutiveGap_eq_max'_sub_min' hne]
    simp [hu]
  exact ⟨w, u, v, huv, h1, h2, hvalid, hu, hv, disjoint_filteredSubwordOccurrences id w 2 huv, hsum⟩

/-- Concrete sparsity witness showing strict inequality
$|\mathcal{S}_\pi(w, k)| < |\alpha|^k$ and strictly positive zero-occurrence row count:
for a length-$3$ word over `Option (Fin 2)` with $k = 2$, at most $3 + 1 - 2 = 2 < 2^2 = 4$
distinct $2$-mers can occur, leaving at least $2$ empty-cloud $2$-mers. -/
theorem exists_filteredSubwordSet_card_lt_pow_witness :
    ∃ w : Fin 3 → Option (Fin 2),
      (filteredSubwordSet id w 2).card < (Fintype.card (Fin 2)) ^ 2 ∧
      2 ≤ (zeroOccurrenceSubwords id w 2).card := by
  let w : Fin 3 → Option (Fin 2) := ![some 0, some 1, some 0]
  refine ⟨w, ?_, ?_⟩
  · have hle := card_filteredSubwordSet_le_sub id w 2
    simp only [Fintype.card_fin]
    omega
  · have hge := le_card_zeroOccurrenceSubwords id w 2
    simp only [Fintype.card_fin] at hge
    omega

end Tuple

end Witnesses

