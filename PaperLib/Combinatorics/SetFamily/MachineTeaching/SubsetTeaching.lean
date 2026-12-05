module

public import PaperLib.Combinatorics.SetFamily.MachineTeaching.RecursiveTeaching
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Subset Teaching Sequences and Minimum Subset-Teaching Dimension

Theory of subset teaching sequences (`PaperLib.Finset.IsSubsetTeachingSeq`) and the minimum
subset-teaching dimension `PaperLib.Finset.subsetTeachingDimMin` ($\mathrm{STD}_{\min}$,
Mansouri–Simon–Singla–Zilles 2022) for binary concept classes `C ⊆ X.powerset` over finite domains
`X : Finset α`.

A subset teaching sequence starts from `seq 0 c = fullSample X c` and iteratively shrinks each
concept's sample (`seq (k + 1) c ⊆ seq k c`) while avoiding inclusion into any other concept's
previous-step sample (`¬ seq (k + 1) c ⊆ seq k c'` for `c' ≠ c`). Every step automatically forms an
antichain saturating matching (`IsSubsetTeachingSeq.isAntichainMatching`) and stabilizes finitely
(`IsSubsetTeachingSeq.exists_stabilizes`, `PaperLib.Finset.subsetTeachingStab`,
`PaperLib.Finset.subsetTeachingCost`). We prove `subsetTeachingDimMin X C ≤ C.vcDim`, the recursive
teaching upper bound `subsetTeachingDimMin_le_recursiveTeachingDim`, class and domain
monotonicity, sub-additivity and strict non-additivity under disjoint free combinations, and
powerset rigidity `subsetTeachingDimMin X X.powerset = #X`.

## Main definitions

- `PaperLib.Finset.IsSubsetTeachingSeq`, `PaperLib.Finset.subsetTeachingStab`,
  `PaperLib.Finset.subsetTeachingCost`, `PaperLib.Finset.liftSubsetTeachingFin`,
  `PaperLib.Finset.subsetTeachingDimMin`.

## Main results

- `PaperLib.Finset.isSubsetTeachingSeq_of_steps`,
  `PaperLib.Finset.IsSubsetTeachingSeq.isAntichainMatching`,
  `PaperLib.Finset.IsSubsetTeachingSeq.exists_stabilizes`.
- `PaperLib.Finset.subsetTeachingStab_spec`, `PaperLib.Finset.subsetTeachingStab_le`,
  `PaperLib.Finset.IsSubsetTeachingSeq.subsetTeachingCost_eq_of_stabilizes`,
  `PaperLib.Finset.isSubsetTeachingSeq_liftSubsetTeachingFin`.
- `PaperLib.Finset.exists_isSubsetTeachingSeq_cost_eq`,
  `PaperLib.Finset.subsetTeachingDimMin_le_iff`,
  `PaperLib.Finset.subsetTeachingDimMin_le_card_domain`,
  `PaperLib.Finset.subsetTeachingDimMin_eq_zero_iff`,
  `PaperLib.Finset.exists_isAntichainMatching_matchingCost_eq_subsetTeachingDimMin`.
- `PaperLib.Finset.exists_isSubsetTeachingSeq_card_eq_min_of_vcDim_le`,
  `PaperLib.Finset.subsetTeachingDimMin_le_vcDim`,
  `PaperLib.Finset.subsetTeachingDimMin_le_of_forall_subset_exists_teaching`,
  `PaperLib.Finset.subsetTeachingDimMin_le_recursiveTeachingDim`.
- `PaperLib.Finset.IsClassExtension.subsetTeachingDimMin_le`,
  `PaperLib.Finset.IsDomainExtension.subsetTeachingDimMin_le`,
  `PaperLib.Finset.subsetTeachingDimMin_freeCombine_le`,
  `PaperLib.Finset.IsSubsetTeachingSeq.eq_fullSample_of_powerset`,
  `PaperLib.Finset.subsetTeachingDimMin_powerset`,
  `PaperLib.Finset.exists_subsetTeachingDimMin_freeCombine_lt`.

## References

- Thorsten Doliwa, Gaojian Fan, Hans Ulrich Simon, and Sandra Zilles,
  *Recursive teaching dimension, VC-dimension and sample compression*,
  Journal of Machine Learning Research, 2014, doi:10.5555/2627435.2697064.
- Farnam Mansouri, Hans Ulrich Simon, Adish Singla, and Sandra Zilles,
  subset teaching sequences and $\mathrm{STD}_{\min}$, NeurIPS, 2022.
- Norbert Sauer, *On the density of families of sets*,
  Journal of Combinatorial Theory, Series A, 1972, doi:10.1016/0097-3165(72)90019-2.
- Béla Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
- Stasys Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
-/

public section

open Finset

namespace PaperLib.Finset

/-! ### Subset teaching sequences, stabilization, and `subsetTeachingDimMin` -/

section SubsetTeachingSeq
variable {α : Type*}

section StabilizationAndCost
variable {C : Finset (Finset α)} {seq : ℕ → Finset α → Finset (α × Bool)} {k K : ℕ}

/-- A sequence `seq : ℕ → Finset α → Finset (α × Bool)` is a subset teaching sequence for `C` over
`X` if every step is a `C`-saturating matching over `X`, step `0` assigns `fullSample X c` on `C`,
each concept's sample shrinks monotonically, and no step shrinks into another concept's
previous-step sample. -/
@[expose] def IsSubsetTeachingSeq [DecidableEq α] (X : Finset α) (C : Finset (Finset α))
    (seq : ℕ → Finset α → Finset (α × Bool)) : Prop :=
  (∀ k, IsSaturatingMatching X C (seq k)) ∧ (∀ c ∈ C, seq 0 c = fullSample X c) ∧
    (∀ k, ∀ c ∈ C, seq (k + 1) c ⊆ seq k c) ∧
    ∀ k, ∀ c ∈ C, ∀ c' ∈ C, c' ≠ c → ¬ seq (k + 1) c ⊆ seq k c'

/-- Definitional unfolding of `PaperLib.Finset.IsSubsetTeachingSeq`. -/
theorem isSubsetTeachingSeq_def [DecidableEq α] (X : Finset α) (C : Finset (Finset α))
    (seq : ℕ → Finset α → Finset (α × Bool)) :
    IsSubsetTeachingSeq X C seq = ((∀ k, IsSaturatingMatching X C (seq k)) ∧
      (∀ c ∈ C, seq 0 c = fullSample X c) ∧ (∀ k, ∀ c ∈ C, seq (k + 1) c ⊆ seq k c) ∧
      ∀ k, ∀ c ∈ C, ∀ c' ∈ C, c' ≠ c → ¬ seq (k + 1) c ⊆ seq k c') := rfl

/-- Characterization of `PaperLib.Finset.IsSubsetTeachingSeq X C seq`. -/
@[grind =] theorem isSubsetTeachingSeq_iff [DecidableEq α] {X : Finset α} :
    IsSubsetTeachingSeq X C seq ↔ (∀ k, IsSaturatingMatching X C (seq k)) ∧
      (∀ c ∈ C, seq 0 c = fullSample X c) ∧ (∀ k, ∀ c ∈ C, seq (k + 1) c ⊆ seq k c) ∧
      ∀ k, ∀ c ∈ C, ∀ c' ∈ C, c' ≠ c → ¬ seq (k + 1) c ⊆ seq k c' := Iff.rfl

/-- Every step of a subset teaching sequence is a `C`-saturating matching over `X`. -/
theorem IsSubsetTeachingSeq.isSaturatingMatching [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) (k : ℕ) : IsSaturatingMatching X C (seq k) := h.1 k

/-- Initial condition `seq 0 c = fullSample X c` for `c ∈ C`. -/
theorem IsSubsetTeachingSeq.zero_eq [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) {c : Finset α} (hc : c ∈ C) :
    seq 0 c = fullSample X c := h.2.1 c hc

/-- Stepwise shrinking `seq (k + 1) c ⊆ seq k c` for `c ∈ C`. -/
theorem IsSubsetTeachingSeq.succ_subset [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) (k : ℕ) {c : Finset α} (hc : c ∈ C) :
    seq (k + 1) c ⊆ seq k c := h.2.2.1 k c hc

/-- Cross-inclusion avoidance `¬ seq (k + 1) c ⊆ seq k c'` for distinct `c, c' ∈ C`. -/
theorem IsSubsetTeachingSeq.not_succ_subset [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) (k : ℕ) {c c' : Finset α} (hc : c ∈ C) (hc' : c' ∈ C)
    (hne : c' ≠ c) : ¬ seq (k + 1) c ⊆ seq k c' := h.2.2.2 k c hc c' hc' hne

/-- For any `c ∈ C`, `k ↦ seq k c` is antitone with respect to set inclusion. -/
theorem IsSubsetTeachingSeq.antitone_mem [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) {c : Finset α} (hc : c ∈ C) : Antitone fun k ↦ seq k c :=
  antitone_nat_of_succ_le fun k ↦ h.succ_subset k hc

/-- Every assigned sample `seq k c` (`c ∈ C`) is contained in `fullSample X c`. -/
theorem IsSubsetTeachingSeq.subset_fullSample [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) (k : ℕ) {c : Finset α} (hc : c ∈ C) :
    seq k c ⊆ fullSample X c := (h.antitone_mem hc (Nat.zero_le k)).trans_eq (h.zero_eq hc)

/-- Every step of a subset teaching sequence on `C ⊆ X.powerset` has the antichain property. -/
theorem IsSubsetTeachingSeq.isAntichainMatching [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) (hC : C ⊆ X.powerset) (k : ℕ) :
    IsAntichainMatching C (seq k) := by
  cases k with
  | zero =>
      intro c hc c' hc' hne; rw [h.zero_eq hc, h.zero_eq hc']
      exact isAntichainMatching_fullSample hC c hc c' hc' hne
  | succ k => exact fun c hc c' hc' hne hsub ↦
      h.not_succ_subset k hc hc' hne.symm (hsub.trans (h.succ_subset k hc'))

/-- Constructor for `IsSubsetTeachingSeq`: when `C ⊆ X.powerset`, the saturating-matching condition
follows from the initial condition, stepwise shrinking, and cross-inclusion avoidance. -/
theorem isSubsetTeachingSeq_of_steps [DecidableEq α] {X : Finset α} (hC : C ⊆ X.powerset)
    (h0 : ∀ c ∈ C, seq 0 c = fullSample X c) (hmono : ∀ k, ∀ c ∈ C, seq (k + 1) c ⊆ seq k c)
    (havoid : ∀ k, ∀ c ∈ C, ∀ c' ∈ C, c' ≠ c → ¬ seq (k + 1) c ⊆ seq k c') :
    IsSubsetTeachingSeq X C seq := by
  have hsub : ∀ k, ∀ c ∈ C, seq k c ⊆ fullSample X c := fun k ↦ by
    induction k with
    | zero => intro c hc; rw [h0 c hc]
    | succ k ih => exact fun c hc ↦ (hmono k c hc).trans (ih c hc)
  have hanti : ∀ k, IsAntichainMatching C (seq k) := fun k ↦ by
    cases k with
    | zero =>
        intro c hc c' hc' hne; rw [h0 c hc, h0 c' hc']
        exact isAntichainMatching_fullSample hC c hc c' hc' hne
    | succ k =>
        exact fun c hc c' hc' hne hs ↦ havoid k c hc c' hc' hne.symm (hs.trans (hmono k c' hc'))
  exact ⟨fun k ↦ isSaturatingMatching_iff.2 ⟨fun c hc ↦ ⟨(isLabeledSample_fullSample X c).subset
    (hsub k c hc), (isConsistent_fullSample X c).subset (hsub k c hc)⟩, (hanti k).injOn⟩,
    h0, hmono, havoid⟩

/-- For any `C ⊆ X.powerset`, the constant sequence `fun _ ↦ fullSample X` is a subset teaching
sequence. -/
theorem isSubsetTeachingSeq_const_fullSample [DecidableEq α] {X : Finset α} (hC : C ⊆ X.powerset) :
    IsSubsetTeachingSeq X C (fun _ ↦ fullSample X) :=
  ⟨fun _ ↦ isSaturatingMatching_fullSample hC, fun _ _ ↦ rfl, fun _ _ _ ↦ Subset.rfl,
    fun _ c hc c' hc' hne ↦ isAntichainMatching_fullSample hC c hc c' hc' hne.symm⟩

/-- **Automatic stabilization**: every subset teaching sequence stabilizes on `C` at some finite
index `k : ℕ`, since the total cardinality `∑ c ∈ C, #(seq k c)` is non-increasing in `ℕ`. -/
theorem IsSubsetTeachingSeq.exists_stabilizes [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) : ∃ k, ∀ k' ≥ k, ∀ c ∈ C, seq k' c = seq k c := by
  let w : ℕ → ℕ := fun k ↦ ∑ c ∈ C, #(seq k c)
  have hw : Antitone w :=
    antitone_nat_of_succ_le fun k ↦ sum_le_sum fun c hc ↦ card_le_card (h.succ_subset k hc)
  obtain ⟨k, hk⟩ : sInf (Set.range w) ∈ Set.range w := Nat.sInf_mem ⟨w 0, 0, rfl⟩
  refine ⟨k, fun k' hk' c hc ↦ ?_⟩
  have hsum : w k' = w k := le_antisymm (hw hk') (hk.trans_le (Nat.sInf_le ⟨k', rfl⟩))
  have hle : ∀ c' ∈ C, #(seq k' c') ≤ #(seq k c') :=
    fun c' hc' ↦ card_le_card (h.antitone_mem hc' hk')
  exact eq_of_subset_of_card_le (h.antitone_mem hc hk') ((sum_eq_sum_iff_of_le hle).1 hsum c hc).ge

/-- The least stabilization step `sInf {k | ∀ k' ≥ k, ∀ c ∈ C, seq k' c = seq k c}` of `seq` on
`C`. -/
@[expose] noncomputable def subsetTeachingStab (C : Finset (Finset α))
    (seq : ℕ → Finset α → Finset (α × Bool)) : ℕ :=
  sInf {k : ℕ | ∀ k' ≥ k, ∀ c ∈ C, seq k' c = seq k c}

/-- Definitional unfolding of `PaperLib.Finset.subsetTeachingStab`. -/
theorem subsetTeachingStab_def (C : Finset (Finset α))
    (seq : ℕ → Finset α → Finset (α × Bool)) :
    subsetTeachingStab C seq = sInf {k : ℕ | ∀ k' ≥ k, ∀ c ∈ C, seq k' c = seq k c} := rfl

/-- Beyond `subsetTeachingStab C seq`, a subset teaching sequence `seq` is constant on `C`. -/
theorem subsetTeachingStab_spec [DecidableEq α] {X : Finset α} (h : IsSubsetTeachingSeq X C seq) :
    ∀ k' ≥ subsetTeachingStab C seq, ∀ c ∈ C, seq k' c = seq (subsetTeachingStab C seq) c := by
  obtain ⟨k, hk⟩ := h.exists_stabilizes
  exact Nat.sInf_mem (s := {k : ℕ | ∀ k' ≥ k, ∀ c ∈ C, seq k' c = seq k c}) ⟨k, hk⟩

/-- Any index `k` from which `seq` is constant on `C` upper-bounds `subsetTeachingStab C seq`. -/
theorem subsetTeachingStab_le (hk : ∀ k' ≥ k, ∀ c ∈ C, seq k' c = seq k c) :
    subsetTeachingStab C seq ≤ k := Nat.sInf_le hk

/-- The cost of a subset teaching sequence `seq` on `C`: the matching cost at its stabilization
index `subsetTeachingStab C seq`. -/
@[expose] noncomputable def subsetTeachingCost (C : Finset (Finset α))
    (seq : ℕ → Finset α → Finset (α × Bool)) : ℕ := matchingCost C (seq (subsetTeachingStab C seq))

/-- Definitional unfolding of `PaperLib.Finset.subsetTeachingCost`. -/
theorem subsetTeachingCost_def (C : Finset (Finset α))
    (seq : ℕ → Finset α → Finset (α × Bool)) :
    subsetTeachingCost C seq = matchingCost C (seq (subsetTeachingStab C seq)) := rfl

/-- Every sequence has subset-teaching cost `0` on the empty concept class. -/
@[simp] theorem subsetTeachingCost_empty (seq : ℕ → Finset α → Finset (α × Bool)) :
    subsetTeachingCost ∅ seq = 0 := matchingCost_empty _

/-- Whenever `seq` is a subset teaching sequence stabilizing on `C` by step `k`, its cost equals
`matchingCost C (seq k)`. -/
theorem IsSubsetTeachingSeq.subsetTeachingCost_eq_of_stabilizes [DecidableEq α] {X : Finset α}
    (h : IsSubsetTeachingSeq X C seq) (hk : ∀ k' ≥ k, ∀ c ∈ C, seq k' c = seq k c) :
    subsetTeachingCost C seq = matchingCost C (seq k) := by
  rw [subsetTeachingCost_def, matchingCost_def, matchingCost_def]
  exact sup_congr rfl fun c hc ↦
    congrArg Finset.card (subsetTeachingStab_spec h k (subsetTeachingStab_le hk) c hc).symm

/-- Lifting a finite `(K + 1)`-step sequence `f : Fin (K + 1) → Finset α → Finset (α × Bool)` to an
infinite sequence by clamping `k` to `min k K`. -/
@[expose] def liftSubsetTeachingFin {K : ℕ} (f : Fin (K + 1) → Finset α → Finset (α × Bool))
    (k : ℕ) : Finset α → Finset (α × Bool) := f ⟨min k K, Nat.lt_succ_of_le (min_le_right k K)⟩

/-- Definitional unfolding of `PaperLib.Finset.liftSubsetTeachingFin`. -/
theorem liftSubsetTeachingFin_def {K : ℕ} (f : Fin (K + 1) → Finset α → Finset (α × Bool))
    (k : ℕ) : liftSubsetTeachingFin f k = f ⟨min k K, Nat.lt_succ_of_le (min_le_right k K)⟩ := rfl

private theorem liftSubsetTeachingFin_of_lt {f : Fin (K + 1) → Finset α → Finset (α × Bool)}
    (hk : k < K) : liftSubsetTeachingFin f k = f (⟨k, hk⟩ : Fin K).castSucc :=
  congrArg f (Fin.ext (min_eq_left hk.le))

private theorem liftSubsetTeachingFin_succ_of_lt {f : Fin (K + 1) → Finset α → Finset (α × Bool)}
    (hk : k < K) : liftSubsetTeachingFin f (k + 1) = f (⟨k, hk⟩ : Fin K).succ :=
  congrArg f (Fin.ext (min_eq_left (Nat.succ_le_of_lt hk)))

private theorem liftSubsetTeachingFin_of_le {f : Fin (K + 1) → Finset α → Finset (α × Bool)}
    (hk : K ≤ k) : liftSubsetTeachingFin f k = f (Fin.last K) :=
  congrArg f (Fin.ext (min_eq_right hk))

/-- If `f : Fin (K + 1) → Finset α → Finset (α × Bool)` satisfies the initial, shrinking, and
cross-inclusion avoidance conditions on `C ⊆ X.powerset` for all `0 ≤ i < K`, then its constant
extension `liftSubsetTeachingFin f` is a subset teaching sequence for `C` over `X`. -/
theorem isSubsetTeachingSeq_liftSubsetTeachingFin [DecidableEq α] {X : Finset α}
    (hC : C ⊆ X.powerset) {f : Fin (K + 1) → Finset α → Finset (α × Bool)}
    (h0 : ∀ c ∈ C, f 0 c = fullSample X c)
    (hmono : ∀ i : Fin K, ∀ c ∈ C, f i.succ c ⊆ f i.castSucc c)
    (havoid : ∀ i : Fin K, ∀ c ∈ C, ∀ c' ∈ C, c' ≠ c → ¬ f i.succ c ⊆ f i.castSucc c') :
    IsSubsetTeachingSeq X C (liftSubsetTeachingFin f) := by
  have hanti : ∀ j : Fin (K + 1), IsAntichainMatching C (f j) := Fin.induction
    (fun c hc c' hc' hne ↦ by
      rw [h0 c hc, h0 c' hc']; exact isAntichainMatching_fullSample hC c hc c' hc' hne)
    (fun i _ c hc c' hc' hne hsub ↦ havoid i c hc c' hc' hne.symm (hsub.trans (hmono i c' hc')))
  refine isSubsetTeachingSeq_of_steps hC (fun c hc ↦ ?_) (fun k c hc ↦ ?_)
    (fun k c hc c' hc' hne ↦ ?_)
  · rw [show liftSubsetTeachingFin f 0 = f 0 from congrArg f (Fin.ext (Nat.zero_min K))]
    exact h0 c hc
  · by_cases hk : k < K
    · rw [liftSubsetTeachingFin_succ_of_lt hk, liftSubsetTeachingFin_of_lt hk]
      exact hmono ⟨k, hk⟩ c hc
    · have hkK := Nat.le_of_not_lt hk
      rw [liftSubsetTeachingFin_of_le (Nat.le_succ_of_le hkK), liftSubsetTeachingFin_of_le hkK]
  · by_cases hk : k < K
    · rw [liftSubsetTeachingFin_succ_of_lt hk, liftSubsetTeachingFin_of_lt hk]
      exact havoid ⟨k, hk⟩ c hc c' hc' hne
    · have hkK := Nat.le_of_not_lt hk
      rw [liftSubsetTeachingFin_of_le (Nat.le_succ_of_le hkK), liftSubsetTeachingFin_of_le hkK]
      exact hanti (Fin.last K) c hc c' hc' hne.symm

/-- The lifted sequence `liftSubsetTeachingFin f` has cost `matchingCost C (f (Fin.last K))`
whenever it forms a subset teaching sequence. -/
theorem subsetTeachingCost_liftSubsetTeachingFin_eq [DecidableEq α] {X : Finset α}
    {f : Fin (K + 1) → Finset α → Finset (α × Bool)}
    (h : IsSubsetTeachingSeq X C (liftSubsetTeachingFin f)) :
    subsetTeachingCost C (liftSubsetTeachingFin f) = matchingCost C (f (Fin.last K)) := by
  have hstab : ∀ k' ≥ K, ∀ c ∈ C, liftSubsetTeachingFin f k' c = liftSubsetTeachingFin f K c :=
    fun k' hk' c _ ↦ by rw [liftSubsetTeachingFin_of_le hk', liftSubsetTeachingFin_of_le le_rfl]
  rw [h.subsetTeachingCost_eq_of_stabilizes hstab, liftSubsetTeachingFin_of_le le_rfl]

/-- Cost upper bound `subsetTeachingCost C (liftSubsetTeachingFin f) ≤
matchingCost C (f (Fin.last K))`. -/
theorem subsetTeachingCost_liftSubsetTeachingFin_le [DecidableEq α] {X : Finset α}
    {f : Fin (K + 1) → Finset α → Finset (α × Bool)}
    (h : IsSubsetTeachingSeq X C (liftSubsetTeachingFin f)) :
    subsetTeachingCost C (liftSubsetTeachingFin f) ≤ matchingCost C (f (Fin.last K)) :=
  (subsetTeachingCost_liftSubsetTeachingFin_eq h).le

end StabilizationAndCost

section DimMin
variable [DecidableEq α] {X : Finset α} {C : Finset (Finset α)}
  {seq : ℕ → Finset α → Finset (α × Bool)} {d : ℕ}

/-- The minimum subset-teaching dimension $\mathrm{STD}_{\min}(C)$ over `X`: the minimum of
`subsetTeachingCost C seq` over all subset teaching sequences `seq` for `C` over `X`. -/
@[expose] noncomputable def subsetTeachingDimMin (X : Finset α) (C : Finset (Finset α)) : ℕ :=
  sInf (subsetTeachingCost C '' {seq | IsSubsetTeachingSeq X C seq})

/-- Definitional unfolding of `PaperLib.Finset.subsetTeachingDimMin`. -/
theorem subsetTeachingDimMin_def (X : Finset α) (C : Finset (Finset α)) :
    subsetTeachingDimMin X C =
      sInf (subsetTeachingCost C '' {seq | IsSubsetTeachingSeq X C seq}) := rfl

/-- Any subset teaching sequence `seq` for `C` over `X` witnesses
`subsetTeachingDimMin X C ≤ subsetTeachingCost C seq`. -/
theorem IsSubsetTeachingSeq.subsetTeachingDimMin_le (h : IsSubsetTeachingSeq X C seq) :
    subsetTeachingDimMin X C ≤ subsetTeachingCost C seq := Nat.sInf_le ⟨seq, h, rfl⟩

/-- Every concept class `C ⊆ X.powerset` admits a subset teaching sequence attaining
`subsetTeachingDimMin X C`. -/
theorem exists_isSubsetTeachingSeq_cost_eq (hC : C ⊆ X.powerset) :
    ∃ seq, IsSubsetTeachingSeq X C seq ∧ subsetTeachingCost C seq = subsetTeachingDimMin X C :=
  Nat.sInf_mem (s := subsetTeachingCost C '' {seq | IsSubsetTeachingSeq X C seq})
    ⟨_, fun _ ↦ fullSample X, isSubsetTeachingSeq_const_fullSample hC, rfl⟩

/-- Characterization of `subsetTeachingDimMin X C ≤ d` when `C ⊆ X.powerset`. -/
theorem subsetTeachingDimMin_le_iff (hC : C ⊆ X.powerset) : subsetTeachingDimMin X C ≤ d ↔
    ∃ seq, IsSubsetTeachingSeq X C seq ∧ subsetTeachingCost C seq ≤ d := by
  refine ⟨fun hd ↦ ?_, fun ⟨seq, hseq, hcost⟩ ↦ hseq.subsetTeachingDimMin_le.trans hcost⟩
  obtain ⟨seq, hseq, hcost⟩ := exists_isSubsetTeachingSeq_cost_eq hC
  exact ⟨seq, hseq, hcost.trans_le hd⟩

/-- For any `C ⊆ X.powerset`, the terminal matching of an optimal subset teaching sequence is an
antichain `C`-saturating matching of cost `subsetTeachingDimMin X C`. -/
theorem exists_isAntichainMatching_matchingCost_eq_subsetTeachingDimMin (hC : C ⊆ X.powerset) :
    ∃ M, IsSaturatingMatching X C M ∧ IsAntichainMatching C M ∧
      matchingCost C M = subsetTeachingDimMin X C := by
  obtain ⟨seq, hseq, hcost⟩ := exists_isSubsetTeachingSeq_cost_eq hC
  exact ⟨seq (subsetTeachingStab C seq), hseq.isSaturatingMatching _,
    hseq.isAntichainMatching hC _, hcost⟩

/-- Domain cardinality bound `subsetTeachingDimMin X C ≤ #X` for any `C ⊆ X.powerset`. -/
theorem subsetTeachingDimMin_le_card_domain (hC : C ⊆ X.powerset) :
    subsetTeachingDimMin X C ≤ #X := by
  have hseq := isSubsetTeachingSeq_const_fullSample hC
  exact hseq.subsetTeachingDimMin_le.trans
    ((hseq.subsetTeachingCost_eq_of_stabilizes (k := 0) (fun _ _ _ _ ↦ rfl)).le.trans
      (matchingCost_le_card_domain fun c _ ↦ isLabeledSample_fullSample X c))

/-- The minimum subset-teaching dimension of the empty concept class is `0`. -/
@[simp] theorem subsetTeachingDimMin_empty (X : Finset α) : subsetTeachingDimMin X ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((isSubsetTeachingSeq_const_fullSample
    (empty_subset _)).subsetTeachingDimMin_le.trans_eq (subsetTeachingCost_empty _))

/-- Any singleton concept class `{c}` (`c ⊆ X`) has minimum subset-teaching dimension `0`. -/
theorem subsetTeachingDimMin_singleton {c : Finset α} (hc : c ⊆ X) :
    subsetTeachingDimMin X {c} = 0 := by
  have hC : ({c} : Finset (Finset α)) ⊆ X.powerset := singleton_subset_iff.2 (mem_powerset.2 hc)
  let seq : ℕ → Finset α → Finset (α × Bool) | 0 => fullSample X | _ + 1 => fun _ ↦ ∅
  have hseq : IsSubsetTeachingSeq X {c} seq := isSubsetTeachingSeq_of_steps hC (fun _ _ ↦ rfl)
    (fun k _ _ ↦ by cases k <;> exact empty_subset _)
    (fun _ c₁ hc₁ c₂ hc₂ hne ↦
      (hne ((mem_singleton.1 hc₂).trans (mem_singleton.1 hc₁).symm)).elim)
  rw [← Nat.le_zero]; refine hseq.subsetTeachingDimMin_le.trans ?_
  rw [hseq.subsetTeachingCost_eq_of_stabilizes (k := 1) (fun k' hk' _ _ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'; rw [Nat.add_comm 1 m])]
  exact matchingCost_le_iff.2 fun _ _ ↦ by simp [seq]

/-- For `C ⊆ X.powerset`, `subsetTeachingDimMin X C = 0` if and only if `#C ≤ 1`. -/
theorem subsetTeachingDimMin_eq_zero_iff (hC : C ⊆ X.powerset) :
    subsetTeachingDimMin X C = 0 ↔ #C ≤ 1 := by
  refine ⟨fun h0 ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨seq, hseq, hcost⟩ := exists_isSubsetTeachingSeq_cost_eq hC
    let K := subsetTeachingStab C seq
    rw [h0, subsetTeachingCost_def, ← Nat.le_zero, matchingCost_le_iff] at hcost
    refine card_le_one.2 fun c₁ hc₁ c₂ hc₂ ↦ (hseq.isSaturatingMatching K).injOn hc₁ hc₂ ?_
    rw [card_eq_zero.1 (Nat.le_zero.1 (hcost c₁ hc₁)),
      card_eq_zero.1 (Nat.le_zero.1 (hcost c₂ hc₂))]
  · rcases card_le_one_iff_subset_singleton.1 hle with ⟨c, hcsub⟩
    rcases eq_empty_or_nonempty C with rfl | ⟨c', hc'⟩
    · exact subsetTeachingDimMin_empty X
    · have hCeq : C = {c'} := eq_singleton_iff_unique_mem.2 ⟨hc', fun y hy ↦
        (mem_singleton.1 (hcsub hy)).trans (mem_singleton.1 (hcsub hc')).symm⟩
      subst hCeq; exact subsetTeachingDimMin_singleton (mem_powerset.1 (hC (mem_singleton_self c')))

end DimMin
end SubsetTeachingSeq

/-! ### VC-dimension upper bound (`subsetTeachingDimMin X C ≤ C.vcDim`) -/

section VCDimBound
variable {α : Type*} [DecidableEq α]

private theorem fullSample_inter_self (U c : Finset α) :
    fullSample U (U ∩ c) = fullSample U c := by
  ext p; rw [mem_fullSample, mem_fullSample]
  exact ⟨fun ⟨hpU, hb⟩ ↦ ⟨hpU, (decide_eq_decide.2
      ⟨fun hm ↦ (mem_inter.1 hm).2, fun hm ↦ mem_inter.2 ⟨hpU, hm⟩⟩).symm.trans hb⟩,
    fun ⟨hpU, hb⟩ ↦ ⟨hpU, (decide_eq_decide.2
      ⟨fun hm ↦ (mem_inter.1 hm).2, fun hm ↦ mem_inter.2 ⟨hpU, hm⟩⟩).trans hb⟩⟩

private theorem fullSample_mono_left {U V : Finset α} (hUV : U ⊆ V) (c : Finset α) :
    fullSample U c ⊆ fullSample V c := fun _ hp ↦
  mem_fullSample.2 ⟨hUV (mem_fullSample.1 hp).1, (mem_fullSample.1 hp).2⟩

private theorem subset_fullSample_of_fst_mem {U V : Finset α} {S : Finset (α × Bool)}
    (hS : ∀ p ∈ S, p.1 ∈ U) {c : Finset α} (hsub : S ⊆ fullSample V c) :
    S ⊆ fullSample U c := fun p hp ↦
  mem_fullSample.2 ⟨hS p hp, (mem_fullSample.1 (hsub hp)).2⟩

private theorem erase_eq_inter_erase {X c : Finset α} {x : α} (hc : c ⊆ X) :
    c.erase x = X.erase x ∩ c := by
  ext y; simp only [mem_erase, mem_inter]
  exact ⟨fun ⟨hne, hyc⟩ ↦ ⟨⟨hne, hc hyc⟩, hyc⟩, fun ⟨⟨hne, _⟩, hyc⟩ ↦ ⟨hne, hyc⟩⟩

private theorem fullSample_eq_insert_erase {X : Finset α} {x : α} (hx : x ∈ X) (c : Finset α) :
    fullSample X c = insert (x, decide (x ∈ c)) (fullSample (X.erase x) (X.erase x ∩ c)) := by
  rw [fullSample_inter_self]; ext ⟨y, b⟩
  by_cases hyx : y = x
  · subst hyx; simp [mem_fullSample, hx, eq_comm]
  · simp [mem_insert, mem_fullSample, hyx]

private theorem subset_fullSample_erase_iff {X : Finset α} {x : α} {S : Finset (α × Bool)}
    (hS : ∀ p ∈ S, p.1 ∈ X.erase x) (c : Finset α) :
    S ⊆ fullSample X c ↔ S ⊆ fullSample (X.erase x) (X.erase x ∩ c) := by
  rw [fullSample_inter_self]
  exact ⟨subset_fullSample_of_fst_mem hS,
    fun h ↦ h.trans (fullSample_mono_left (erase_subset x X) c)⟩

private theorem inter_erase_ne_of_not_twin {X : Finset α} {C : Finset (Finset α)}
    (hC : C ⊆ X.powerset) {x : α} {c c' : Finset α} (hc : c ∈ C) (hc' : c' ∈ C) (hne : c ≠ c')
    (hnt : ¬ (c.erase x ∈ C ∧ insert x (c.erase x) ∈ C)) : X.erase x ∩ c ≠ X.erase x ∩ c' := by
  intro heq
  rw [← erase_eq_inter_erase (mem_powerset.1 (hC hc)),
    ← erase_eq_inter_erase (mem_powerset.1 (hC hc'))] at heq
  by_cases hxc : x ∈ c <;> by_cases hxc' : x ∈ c'
  · exact hne (by rw [← insert_erase hxc, heq, insert_erase hxc'])
  · exact hnt ⟨by rwa [heq, erase_eq_self.2 hxc'], by rwa [insert_erase hxc]⟩
  · exact hnt ⟨by rwa [erase_eq_self.2 hxc], by rwa [heq, insert_erase hxc']⟩
  · exact hne (by rwa [erase_eq_self.2 hxc, erase_eq_self.2 hxc'] at heq)

private theorem vcDim_twin_filter_le {X' : Finset α} {C : Finset (Finset α)} {x : α}
    (hx : x ∉ X') {d : ℕ} (hd : 1 ≤ d) (hvc : C.vcDim ≤ d) :
    ({g ∈ X'.powerset | g ∈ C ∧ insert x g ∈ C}).vcDim ≤ d - 1 := by
  let C₂ := {g ∈ X'.powerset | g ∈ C ∧ insert x g ∈ C}
  rw [vcDim]; refine Finset.sup_le fun U hU ↦ ?_
  have hshatU : C₂.Shatters U := mem_shatterer.1 hU
  obtain ⟨g₀, hg₀, hUg₀⟩ := hshatU.exists_superset
  have hxU : x ∉ U := fun h ↦ hx (hUg₀.trans (mem_powerset.1 (mem_filter.1 hg₀).1) h)
  have hshatC : C.Shatters (insert x U) := fun T hT ↦ by
    obtain ⟨g, hg, hUg⟩ := hshatU fun y hy ↦
      (mem_insert.1 (hT (mem_erase.1 hy).2)).resolve_left (mem_erase.1 hy).1
    obtain ⟨hgX', hgC, hinsC⟩ := mem_filter.1 hg
    have hxg : x ∉ g := fun h ↦ hx (mem_powerset.1 hgX' h)
    by_cases hxT : x ∈ T
    · exact ⟨insert x g, hinsC, by rw [← insert_inter_distrib, hUg, insert_erase hxT]⟩
    · refine ⟨g, hgC, ?_⟩
      have hins : insert x U ∩ g = U ∩ g := by
        ext y; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨h1, hg'⟩ ↦ ⟨h1.resolve_left fun h ↦ hxg (h ▸ hg'), hg'⟩,
          fun ⟨h1, hg'⟩ ↦ ⟨Or.inr h1, hg'⟩⟩
      rw [hins, hUg, erase_eq_self.2 hxT]
  have hcard : #(insert x U) ≤ d := hshatC.card_le_vcDim.trans hvc
  rw [card_insert_of_notMem hxU] at hcard; omega

private theorem exists_seq_vcDim_aux (n : ℕ) {d : ℕ} {X : Finset α} {C : Finset (Finset α)}
    (hXn : #X = n) (hC : C ⊆ X.powerset) (hvc : C.vcDim ≤ d) :
    ∃ seq K, IsSubsetTeachingSeq X C seq ∧ (∀ k' ≥ K, ∀ c ∈ C, seq k' c = seq K c) ∧
      ∀ c ∈ C, #(seq K c) = min #X d := by
  induction n generalizing d X C with
  | zero =>
      exact ⟨fun _ ↦ fullSample X, 0, isSubsetTeachingSeq_const_fullSample hC,
        fun _ _ _ _ ↦ rfl, fun _ _ ↦ by simp [hXn]⟩
  | succ n ih =>
      by_cases hXd : #X ≤ d
      · exact ⟨fun _ ↦ fullSample X, 0, isSubsetTeachingSeq_const_fullSample hC,
          fun _ _ _ _ ↦ rfl, fun c _ ↦ by rw [card_fullSample, min_eq_left hXd]⟩
      push Not at hXd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have htr : C.trace X = C := by
          ext c; simp only [mem_trace]
          exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ by rwa [inter_eq_right.2 (mem_powerset.1 (hC ha))],
            fun hc ↦ ⟨c, hc, inter_eq_right.2 (mem_powerset.1 (hC hc))⟩⟩
        have hCle : #C ≤ 1 := by
          have h1 := card_trace_le_sum_of_vcDim_le hvc X
          rwa [htr, show Iic 0 = {0} by ext; simp, sum_singleton, Nat.choose_zero_right] at h1
        obtain ⟨seq, hseq, hcost⟩ := exists_isSubsetTeachingSeq_cost_eq hC
        rw [(subsetTeachingDimMin_eq_zero_iff hC).2 hCle, subsetTeachingCost_def, ← Nat.le_zero,
          matchingCost_le_iff] at hcost
        exact ⟨seq, subsetTeachingStab C seq, hseq, subsetTeachingStab_spec hseq,
          fun c hc ↦ by simpa using Nat.le_zero.1 (hcost c hc)⟩
      · obtain ⟨x, hxX⟩ := card_pos.1 (Nat.lt_trans hdpos hXd)
        let X' := X.erase x
        have hxX' : x ∉ X' := notMem_erase x X
        have hcardX' : #(X.erase x) = #X - 1 := card_erase_of_mem hxX
        have hX'n : #X' = n := by rw [hcardX', hXn]; rfl
        have hdX' : d ≤ #(X.erase x) := by omega
        let C₁ := C.trace X'
        let C₂ := {g ∈ X'.powerset | g ∈ C ∧ insert x g ∈ C}
        obtain ⟨R, L, hR, hRstab, hRcard⟩ := ih hX'n (filter_subset _ _)
          (vcDim_twin_filter_le hxX' hdpos hvc)
        obtain ⟨Q, T, hQ, hQstab, hQcard⟩ := ih hX'n
          (trace_subset_powerset C X') ((vcDim_trace_le C X').trans hvc)
        have hmemC₁ : ∀ c ∈ C, X' ∩ c ∈ C₁ := fun c hc ↦ mem_trace.2 ⟨c, hc, rfl⟩
        have hmemC₂ : ∀ c ∈ C, c.erase x ∈ C ∧ insert x (c.erase x) ∈ C → X' ∩ c ∈ C₂ :=
          fun c hc hp ↦ by
            have heq := (erase_eq_inter_erase (x := x) (mem_powerset.1 (hC hc))).symm
            exact mem_filter.2 ⟨mem_powerset.2 inter_subset_left, heq ▸ hp.1, heq ▸ hp.2⟩
        have hxnotR : ∀ k {g}, g ∈ C₂ → ∀ b, (x, b) ∉ R k g := fun k _ hg _ hm ↦
          hxX' (mem_fullSample.1 (hR.subset_fullSample k hg hm)).1
        have hxnotQ : ∀ k {g}, g ∈ C₁ → ∀ b, (x, b) ∉ Q k g := fun k _ hg _ hm ↦
          hxX' (mem_fullSample.1 (hQ.subset_fullSample k hg hm)).1
        have hQcard_ge : ∀ k {g}, g ∈ C₁ → d ≤ #(Q k g) := fun k g hg ↦ by
          have hT : #(Q T g) = d := (hQcard g hg).trans (min_eq_right hdX')
          by_cases hkT : k ≤ T
          · exact hT ▸ card_le_card (hQ.antitone_mem hg hkT)
          · rw [hQstab k (Nat.le_of_not_le hkT) g hg, hT]
        let M : ℕ → Finset α → Finset (α × Bool)
          | 0, c => fullSample X c
          | m + 1, c => if c.erase x ∈ C ∧ insert x (c.erase x) ∈ C then
              insert (x, decide (x ∈ c)) (R m (X' ∩ c)) else Q (m - L) (X' ∩ c)
        have hM : IsSubsetTeachingSeq X C M := by
          refine isSubsetTeachingSeq_of_steps hC (fun _ _ ↦ rfl) (fun k c hc ↦ ?_)
            (fun k c hc c' hc' hne ↦ ?_)
          · cases k with
            | zero =>
                dsimp only [M]; split_ifs with hp
                · rw [hR.zero_eq (hmemC₂ c hc hp), ← fullSample_eq_insert_erase hxX c]
                · rw [Nat.zero_sub, hQ.zero_eq (hmemC₁ c hc), fullSample_eq_insert_erase hxX c]
                  exact subset_insert _ _
            | succ m =>
                dsimp only [M]; split_ifs with hp
                · exact insert_subset_insert _ (hR.succ_subset m (hmemC₂ c hc hp))
                · exact hQ.antitone_mem (hmemC₁ c hc) (Nat.sub_le_sub_right (Nat.le_succ m) L)
          · cases k with
            | zero =>
                dsimp only [M]; split_ifs with hp
                · rw [hR.zero_eq (hmemC₂ c hc hp), ← fullSample_eq_insert_erase hxX c]
                  exact not_fullSample_subset_of_ne (mem_powerset.1 (hC hc))
                    (mem_powerset.1 (hC hc')) hne.symm
                · rw [Nat.zero_sub, hQ.zero_eq (hmemC₁ c hc),
                    subset_fullSample_erase_iff (fun _ h ↦ (mem_fullSample.1 h).1) c']
                  exact not_fullSample_subset_of_ne inter_subset_left inter_subset_left
                    (inter_erase_ne_of_not_twin hC hc hc' hne.symm hp)
            | succ m =>
                dsimp only [M]
                by_cases hp : c.erase x ∈ C ∧ insert x (c.erase x) ∈ C <;>
                  by_cases hp' : c'.erase x ∈ C ∧ insert x (c'.erase x) ∈ C <;>
                  simp only [hp, hp', and_self, ↓reduceIte]
                · intro hsub
                  rcases mem_insert.1 (hsub (mem_insert_self (x, decide (x ∈ c)) _)) with hxeq | hxR
                  · have hdec : decide (x ∈ c) = decide (x ∈ c') := (Prod.ext_iff.1 hxeq).2
                    have hgne : X' ∩ c ≠ X' ∩ c' := fun hgeq ↦ hne.symm <| by
                      rw [← erase_eq_inter_erase (mem_powerset.1 (hC hc)),
                        ← erase_eq_inter_erase (mem_powerset.1 (hC hc'))] at hgeq
                      by_cases hxc : x ∈ c
                      · rw [← insert_erase hxc, hgeq,
                          insert_erase (of_decide_eq_true (hdec ▸ decide_eq_true hxc))]
                      · rwa [erase_eq_self.2 hxc,
                          erase_eq_self.2 (of_decide_eq_false (hdec ▸ decide_eq_false hxc))] at hgeq
                    have hRsub : R (m + 1) (X' ∩ c) ⊆ R m (X' ∩ c') := fun p hpR ↦
                      (mem_insert.1 (hsub (mem_insert_of_mem hpR))).resolve_left fun h ↦
                        hxnotR (m + 1) (hmemC₂ c hc hp) _ (h ▸ hpR)
                    exact hR.not_succ_subset m (hmemC₂ c hc hp) (hmemC₂ c' hc' hp') hgne.symm hRsub
                  · exact hxnotR m (hmemC₂ c' hc' hp') _ hxR
                · exact fun hsub ↦ hxnotQ (m - L) (hmemC₁ c' hc') _
                    (hsub (mem_insert_self (x, decide (x ∈ c)) _))
                · intro hsub
                  by_cases hmL : m < L
                  · rw [Nat.sub_eq_zero_of_le hmL, hQ.zero_eq (hmemC₁ c hc)] at hsub
                    have hsub' : fullSample X' (X' ∩ c) ⊆ fullSample X c' :=
                      hsub.trans ((insert_subset_insert _
                        (hR.subset_fullSample m (hmemC₂ c' hc' hp'))).trans_eq
                        (fullSample_eq_insert_erase hxX c').symm)
                    rw [subset_fullSample_erase_iff (fun _ h ↦ (mem_fullSample.1 h).1) c'] at hsub'
                    exact not_fullSample_subset_of_ne inter_subset_left inter_subset_left
                      (inter_erase_ne_of_not_twin hC hc hc' hne.symm hp) hsub'
                  · have hLm : L ≤ m := Nat.le_of_not_lt hmL
                    have hsubR : Q (m + 1 - L) (X' ∩ c) ⊆ R L (X' ∩ c') := by
                      rw [← hRstab m hLm (X' ∩ c') (hmemC₂ c' hc' hp')]
                      exact fun p hpQ ↦ (mem_insert.1 (hsub hpQ)).resolve_left fun h ↦
                        hxnotQ (m + 1 - L) (hmemC₁ c hc) _ (h ▸ hpQ)
                    have hle1 : d ≤ #(Q (m + 1 - L) (X' ∩ c)) := hQcard_ge _ (hmemC₁ c hc)
                    have hle2 : #(Q (m + 1 - L) (X' ∩ c)) ≤ #(R L (X' ∩ c')) := card_le_card hsubR
                    have hRL : #(R L (X' ∩ c')) = d - 1 :=
                      (hRcard _ (hmemC₂ c' hc' hp')).trans (min_eq_right (by omega))
                    omega
                · intro hsub
                  have hgne := inter_erase_ne_of_not_twin hC hc hc' hne.symm hp
                  by_cases hmL : m < L
                  · rw [Nat.sub_eq_zero_of_le hmL, Nat.sub_eq_zero_of_le hmL.le] at hsub
                    exact hQ.isAntichainMatching (trace_subset_powerset C X') 0
                      _ (hmemC₁ c hc) _ (hmemC₁ c' hc') hgne hsub
                  · rw [Nat.sub_add_comm (Nat.le_of_not_lt hmL)] at hsub
                    exact hQ.not_succ_subset (m - L) (hmemC₁ c hc) (hmemC₁ c' hc') hgne.symm hsub
        refine ⟨M, L + T + 1, hM, fun k' hk' c hc ↦ ?_, fun c hc ↦ ?_⟩
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk'
          rw [show L + T + 1 + t = (L + T + t) + 1 by omega]; dsimp only [M]
          split_ifs with hp
          · rw [hRstab (L + T + t) (by omega) _ (hmemC₂ c hc hp),
              hRstab (L + T) (Nat.le_add_right L T) _ (hmemC₂ c hc hp)]
          · rw [hQstab (L + T + t - L) (by omega) _ (hmemC₁ c hc), show L + T - L = T by omega]
        · rw [min_eq_right hXd.le]; dsimp only [M]
          split_ifs with hp
          · rw [hRstab (L + T) (Nat.le_add_right L T) _ (hmemC₂ c hc hp),
              card_insert_of_notMem (hxnotR L (hmemC₂ c hc hp) _),
              (hRcard _ (hmemC₂ c hc hp)).trans (min_eq_right (by omega))]
            omega
          · rw [show L + T - L = T by omega]
            exact (hQcard _ (hmemC₁ c hc)).trans (min_eq_right hdX')

/-- **Uniform-size subset teaching lemma**: for every `d : ℕ`, finite domain `X`, and concept
class `C ⊆ X.powerset` with `C.vcDim ≤ d`, there exists a subset teaching sequence `seq` for `C`
over `X` stabilizing at some step `K` where `#(seq K c) = min #X d` for every `c ∈ C`. -/
theorem exists_isSubsetTeachingSeq_card_eq_min_of_vcDim_le {d : ℕ} {X : Finset α}
    {C : Finset (Finset α)} (hC : C ⊆ X.powerset) (hvc : C.vcDim ≤ d) :
    ∃ seq K, IsSubsetTeachingSeq X C seq ∧ (∀ k' ≥ K, ∀ c ∈ C, seq k' c = seq K c) ∧
      ∀ c ∈ C, #(seq K c) = min #X d :=
  exists_seq_vcDim_aux #X rfl hC hvc

/-- **Mansouri–Simon–Singla–Zilles VC-dimension bound**: for every concept class
`C ⊆ X.powerset`, `subsetTeachingDimMin X C ≤ C.vcDim`. -/
theorem subsetTeachingDimMin_le_vcDim {X : Finset α} {C : Finset (Finset α)}
    (hC : C ⊆ X.powerset) : subsetTeachingDimMin X C ≤ C.vcDim := by
  obtain ⟨seq, K, hseq, hstab, hcard⟩ :=
    exists_isSubsetTeachingSeq_card_eq_min_of_vcDim_le hC le_rfl
  refine hseq.subsetTeachingDimMin_le.trans ?_
  rw [hseq.subsetTeachingCost_eq_of_stabilizes hstab, matchingCost_le_iff]
  exact fun c hc ↦ (hcard c hc).le.trans (min_le_right #X C.vcDim)

end VCDimBound

/-! ### Recursive teaching upper bound -/

section RecursiveTeachingBound
variable {α : Type*} [DecidableEq α]

private theorem exists_superset_subset_card_eq {β : Type*} {S U : Finset β} {d : ℕ}
    (hSU : S ⊆ U) (hSd : #S ≤ d) (hdU : d ≤ #U) : ∃ T, S ⊆ T ∧ T ⊆ U ∧ #T = d := by
  classical
  obtain ⟨P, hPU, hPcard⟩ :=
    exists_subset_card_eq (by rw [card_sdiff, inter_eq_left.2 hSU]; omega : d - #S ≤ #(U \ S))
  exact ⟨S ∪ P, subset_union_left, union_subset hSU (hPU.trans sdiff_subset),
    by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hPU), hPcard]; omega⟩

private theorem exists_padded_teaching_order {X : Finset α} {C D : Finset (Finset α)} {d : ℕ}
    (hdX : d ≤ #X)
    (hteach : ∀ D ⊆ C, D.Nonempty → ∃ c ∈ D, ∃ S, IsLabeledSample X S ∧ IsConsistent c S ∧
      #S ≤ d ∧ ∀ c' ∈ D, c' ≠ c → ¬ IsConsistent c' S)
    (m : ℕ) (hDm : #D = m) (hDC : D ⊆ C) :
    ∃ (cs : List (Finset α)) (T : Finset α → Finset (α × Bool)),
      cs.Nodup ∧ cs.toFinset = D ∧ (∀ c ∈ D, T c ⊆ fullSample X c ∧ #(T c) = d) ∧
        cs.Pairwise fun c c' ↦ ¬ T c ⊆ fullSample X c' := by
  induction m generalizing D with
  | zero => rw [card_eq_zero.1 hDm]; exact ⟨[], fun _ ↦ ∅, List.nodup_nil, rfl,
      fun _ h ↦ (notMem_empty _ h).elim, List.Pairwise.nil⟩
  | succ m ih =>
      obtain ⟨c₀, hc₀D, S, hS_lab, hS_cons, hSd, hS_uniq⟩ :=
        hteach D hDC (card_pos.1 (hDm ▸ Nat.succ_pos m))
      obtain ⟨T₀, hST₀, hT₀_sub, hT₀_card⟩ := exists_superset_subset_card_eq
        ((isConsistent_iff_subset_fullSample hS_lab.1).1 hS_cons) hSd
        (hdX.trans_eq (card_fullSample X c₀).symm)
      obtain ⟨cs', T', hcs'_nd, hcs'_set, hT', hpw'⟩ := ih
        (by rw [card_erase_of_mem hc₀D, hDm]; rfl) ((erase_subset c₀ D).trans hDC)
      have hc₀_notMem : c₀ ∉ cs' := by
        rw [← List.mem_toFinset, hcs'_set]; exact notMem_erase c₀ D
      let T := Function.update T' c₀ T₀
      refine ⟨c₀ :: cs', T, List.nodup_cons.2 ⟨hc₀_notMem, hcs'_nd⟩,
        by rw [List.toFinset_cons, hcs'_set, insert_erase hc₀D], fun c hc ↦ ?_, ?_⟩
      · dsimp only [T]; by_cases hcc₀ : c = c₀
        · subst hcc₀; rw [Function.update_self]; exact ⟨hT₀_sub, hT₀_card⟩
        · rw [Function.update_of_ne hcc₀]; exact hT' c (mem_erase.2 ⟨hcc₀, hc⟩)
      · rw [List.pairwise_cons]; refine ⟨fun c' hc' hsub ↦ ?_, ?_⟩
        · have hc'erase : c' ∈ D.erase c₀ := hcs'_set ▸ List.mem_toFinset.2 hc'
          exact hS_uniq c' (erase_subset c₀ D hc'erase) (mem_erase.1 hc'erase).1
            ((isConsistent_iff_subset_fullSample hS_lab.1).2
              (hST₀.trans ((Function.update_self c₀ T₀ T') ▸ hsub)))
        · rw [List.pairwise_iff_getElem] at hpw' ⊢
          intro i j hi hj hij
          have hne_i : cs'[i] ≠ c₀ := fun h ↦ hc₀_notMem (h ▸ List.getElem_mem hi)
          dsimp only [T]; rw [Function.update_of_ne hne_i]; exact hpw' i j hi hj hij

/-- **Recursive teaching upper bound for $\mathrm{STD}_{\min}$**: if every nonempty subclass
`D ⊆ C` (`C ⊆ X.powerset`) contains a concept `c ∈ D` uniquely identified in `D` by a consistent
labeled sample of cardinality at most `d`, then `subsetTeachingDimMin X C ≤ d`. -/
theorem subsetTeachingDimMin_le_of_forall_subset_exists_teaching {X : Finset α}
    {C : Finset (Finset α)} {d : ℕ} (hC : C ⊆ X.powerset)
    (hteach : ∀ D ⊆ C, D.Nonempty → ∃ c ∈ D, ∃ S, IsLabeledSample X S ∧ IsConsistent c S ∧
      #S ≤ d ∧ ∀ c' ∈ D, c' ≠ c → ¬ IsConsistent c' S) :
    subsetTeachingDimMin X C ≤ d := by
  by_cases hXd : #X ≤ d
  · exact (subsetTeachingDimMin_le_card_domain hC).trans hXd
  push Not at hXd
  obtain ⟨cs, T, _, hcs_set, hT, hpw⟩ :=
    exists_padded_teaching_order hXd.le hteach #C rfl Subset.rfl
  let seq : ℕ → Finset α → Finset (α × Bool) :=
    fun k c ↦ if cs.idxOf c < k then T c else fullSample X c
  have hmem_cs : ∀ {c}, c ∈ C → c ∈ cs := fun hc ↦ List.mem_toFinset.1 (hcs_set.symm ▸ hc)
  have hpw_idx : ∀ {c c'}, c ∈ C → c' ∈ C → cs.idxOf c < cs.idxOf c' →
      ¬ T c ⊆ fullSample X c' := fun hc hc' hlt ↦ by
    simpa only [List.getElem_idxOf] using (List.pairwise_iff_getElem.1 hpw) _ _
      (List.idxOf_lt_length_of_mem (hmem_cs hc)) (List.idxOf_lt_length_of_mem (hmem_cs hc')) hlt
  have hseq_sub : ∀ k {c}, c ∈ C → seq k c ⊆ fullSample X c := fun k _ hc ↦ by
    dsimp only [seq]; split_ifs <;> [exact (hT _ hc).1; exact Subset.rfl]
  have hseq : IsSubsetTeachingSeq X C seq := by
    refine isSubsetTeachingSeq_of_steps hC (fun c _ ↦ by simp [seq]) (fun k c hc ↦ ?_)
      (fun k c hc c' hc' hne ↦ ?_)
    · dsimp only [seq]
      by_cases hlt : cs.idxOf c < k
      · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
      · rw [ite_eq_right hlt]; split_ifs <;> [exact (hT c hc).1; exact Subset.rfl]
    · dsimp only [seq]
      by_cases hck : cs.idxOf c < k + 1
      · rw [ite_eq_left hck]
        have hidx_ne : cs.idxOf c ≠ cs.idxOf c' := fun heq ↦ hne.symm <| by
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_cs hc))
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_cs hc'))
          rw [← h1, ← h2]; simp [heq]
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · exact fun hsub ↦ hpw_idx hc hc' hlt (hsub.trans (hseq_sub k hc'))
        · rw [ite_eq_left (by omega : cs.idxOf c' < k)]
          exact fun hsub ↦ hpw_idx hc' hc hgt
            ((eq_of_subset_of_card_le hsub (by rw [(hT c hc).2, (hT c' hc').2])) ▸ (hT c hc).1)
      · rw [ite_eq_right hck]
        exact fun hsub ↦ not_fullSample_subset_of_ne (mem_powerset.1 (hC hc))
          (mem_powerset.1 (hC hc')) hne.symm (hsub.trans (hseq_sub k hc'))
  refine hseq.subsetTeachingDimMin_le.trans ?_
  have hstab : ∀ k' ≥ cs.length, ∀ c ∈ C, seq k' c = seq cs.length c := fun k' hk' c hc ↦ by
    have hlt := List.idxOf_lt_length_of_mem (hmem_cs hc)
    simp only [seq, ite_eq_left hlt, ite_eq_left (lt_of_lt_of_le hlt hk')]
  rw [hseq.subsetTeachingCost_eq_of_stabilizes hstab, matchingCost_le_iff]
  exact fun c hc ↦ by
    simp only [seq, ite_eq_left (List.idxOf_lt_length_of_mem (hmem_cs hc)), (hT c hc).2, le_rfl]

/-- **Recursive teaching upper bound for $\mathrm{STD}_{\min}$**: for every concept class
`C ⊆ X.powerset`, `subsetTeachingDimMin X C ≤ recursiveTeachingDim X C`. -/
theorem subsetTeachingDimMin_le_recursiveTeachingDim {X : Finset α} {C : Finset (Finset α)}
    (hC : C ⊆ X.powerset) : subsetTeachingDimMin X C ≤ recursiveTeachingDim X C := by
  refine subsetTeachingDimMin_le_of_forall_subset_exists_teaching hC fun D hDC hDne ↦ ?_
  obtain ⟨c, hcD, htd⟩ :=
    (recursiveTeachingDim_le_iff_forall_subset hC).1 le_rfl D hDC hDne
  obtain ⟨S, hS, hScard⟩ := (teachingDim_le_iff (hDC.trans hC) hcD).1 htd
  exact ⟨c, hcD, S, hS.1, hS.2.1, hScard, hS.2.2⟩

end RecursiveTeachingBound

/-! ### Monotonicity, free combinations, non-additivity, and powerset rigidity -/

section MonotonicityAndFreeCombine
variable {α : Type*} [DecidableEq α]

/-- **Class monotonicity of $\mathrm{STD}_{\min}$**: if `IsClassExtension X C C'`, then
`subsetTeachingDimMin X C ≤ subsetTeachingDimMin X C'`. -/
theorem IsClassExtension.subsetTeachingDimMin_le {X : Finset α} {C C' : Finset (Finset α)}
    (h : IsClassExtension X C C') : subsetTeachingDimMin X C ≤ subsetTeachingDimMin X C' := by
  obtain ⟨hCC', hC'⟩ := isClassExtension_iff.1 h
  obtain ⟨seq, hseq, hcost⟩ := exists_isSubsetTeachingSeq_cost_eq hC'
  have hseqC : IsSubsetTeachingSeq X C seq :=
    ⟨fun k ↦ isSaturatingMatching_iff.2 ⟨fun c hc ↦
        ⟨(hseq.isSaturatingMatching k).isLabeledSample (hCC' hc),
         (hseq.isSaturatingMatching k).isConsistent (hCC' hc)⟩,
        (hseq.isSaturatingMatching k).injOn.mono hCC'⟩,
     fun c hc ↦ hseq.zero_eq (hCC' hc), fun k c hc ↦ hseq.succ_subset k (hCC' hc),
     fun k c hc c' hc' hne ↦ hseq.not_succ_subset k (hCC' hc) (hCC' hc') hne⟩
  let K := subsetTeachingStab C' seq
  have hstabC : ∀ k' ≥ K, ∀ c ∈ C, seq k' c = seq K c :=
    fun k' hk' c hc ↦ subsetTeachingStab_spec hseq k' hk' c (hCC' hc)
  refine hseqC.subsetTeachingDimMin_le.trans ?_
  rw [hseqC.subsetTeachingCost_eq_of_stabilizes hstabC, ← hcost, subsetTeachingCost_def,
    matchingCost_def, matchingCost_def]
  exact sup_mono hCC'

/-- **Domain monotonicity of $\mathrm{STD}_{\min}$**: if `IsDomainExtension X C X' C'`, then
`subsetTeachingDimMin X' C' ≤ subsetTeachingDimMin X C`. -/
theorem IsDomainExtension.subsetTeachingDimMin_le {X X' : Finset α} {C C' : Finset (Finset α)}
    (h : IsDomainExtension X C X' C') : subsetTeachingDimMin X' C' ≤ subsetTeachingDimMin X C := by
  have hinj : Set.InjOn (fun c' ↦ X ∩ c') C' := h.injOn_inter
  obtain ⟨hXX', hC', hCeq, _⟩ := isDomainExtension_iff.1 h
  obtain ⟨seq, hseq, hcost⟩ :=
    exists_isSubsetTeachingSeq_cost_eq (hCeq ▸ trace_subset_powerset C' X)
  have hmemC : ∀ c' ∈ C', X ∩ c' ∈ C := fun c' hc' ↦ hCeq ▸ mem_trace.2 ⟨c', hc', rfl⟩
  let seq' : ℕ → Finset α → Finset (α × Bool)
    | 0, c' => fullSample X' c' | k + 1, c' => seq k (X ∩ c')
  have hseq' : IsSubsetTeachingSeq X' C' seq' := isSubsetTeachingSeq_of_steps hC'
    (fun _ _ ↦ rfl) (fun k c' hc' ↦ by
      cases k with
      | zero => dsimp only [seq']; rw [hseq.zero_eq (hmemC c' hc'), fullSample_inter_self]
                exact fullSample_mono_left hXX' c'
      | succ m => exact hseq.succ_subset m (hmemC c' hc'))
    (fun k c' hc' c'' hc'' hne ↦ by
      have hne_inter : X ∩ c' ≠ X ∩ c'' := fun heq ↦ hne.symm (hinj hc' hc'' heq)
      cases k with
      | zero => dsimp only [seq']; rw [hseq.zero_eq (hmemC c' hc')]
                exact fun hsub ↦ not_fullSample_subset_of_ne inter_subset_left inter_subset_left
                  hne_inter ((fullSample_inter_self X c'') ▸
                    subset_fullSample_of_fst_mem (fun _ hp ↦ (mem_fullSample.1 hp).1) hsub)
      | succ m => exact hseq.not_succ_subset m (hmemC c' hc') (hmemC c'' hc'') hne_inter.symm)
  let K := subsetTeachingStab C seq
  have hstab' : ∀ k' ≥ K + 1, ∀ c' ∈ C', seq' k' c' = seq' (K + 1) c' := fun k' hk' c' hc' ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk'
    rw [show K + 1 + t = (K + t) + 1 by omega]; dsimp only [seq']
    exact subsetTeachingStab_spec hseq (K + t) (Nat.le_add_right K t) _ (hmemC c' hc')
  refine hseq'.subsetTeachingDimMin_le.trans ?_
  rw [hseq'.subsetTeachingCost_eq_of_stabilizes hstab', ← hcost, subsetTeachingCost_def]
  exact matchingCost_le_iff.2 fun c' hc' ↦ card_le_matchingCost (hmemC c' hc')

private theorem inter_mem_of_mem_freeCombine {X₁ X₂ : Finset α} {C₁ C₂ : Finset (Finset α)}
    (hdisj : Disjoint X₁ X₂) (h₁ : C₁ ⊆ X₁.powerset) (h₂ : C₂ ⊆ X₂.powerset) {c : Finset α}
    (hc : c ∈ freeCombine C₁ C₂) :
    X₁ ∩ c ∈ C₁ ∧ X₂ ∩ c ∈ C₂ ∧ (X₁ ∩ c) ∪ (X₂ ∩ c) = c := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_freeCombine.1 hc
  have h1 : X₁ ∩ (c₁ ∪ c₂) = c₁ := by
    rw [inter_union_distrib_left, inter_eq_right.2 (mem_powerset.1 (h₁ hc₁)),
      disjoint_iff_inter_eq_empty.1 (hdisj.mono_right (mem_powerset.1 (h₂ hc₂))), union_empty]
  have h2 : X₂ ∩ (c₁ ∪ c₂) = c₂ := by
    rw [inter_union_distrib_left, inter_eq_right.2 (mem_powerset.1 (h₂ hc₂)),
      disjoint_iff_inter_eq_empty.1 (hdisj.symm.mono_right (mem_powerset.1 (h₁ hc₁))), empty_union]
  rw [h1, h2]; exact ⟨hc₁, hc₂, rfl⟩

/-- **Sub-additivity of $\mathrm{STD}_{\min}$ under free combination**: for concept classes
`C₁ ⊆ X₁.powerset` and `C₂ ⊆ X₂.powerset` on disjoint domains `X₁` and `X₂`,
`subsetTeachingDimMin (X₁ ∪ X₂) (freeCombine C₁ C₂) ≤
  subsetTeachingDimMin X₁ C₁ + subsetTeachingDimMin X₂ C₂`. -/
theorem subsetTeachingDimMin_freeCombine_le {X₁ X₂ : Finset α} {C₁ C₂ : Finset (Finset α)}
    (hdisj : Disjoint X₁ X₂) (h₁ : C₁ ⊆ X₁.powerset) (h₂ : C₂ ⊆ X₂.powerset) :
    subsetTeachingDimMin (X₁ ∪ X₂) (freeCombine C₁ C₂) ≤
      subsetTeachingDimMin X₁ C₁ + subsetTeachingDimMin X₂ C₂ := by
  have hC : freeCombine C₁ C₂ ⊆ (X₁ ∪ X₂).powerset := freeCombine_subset_powerset h₁ h₂
  obtain ⟨seq₁, hseq₁, hcost₁⟩ := exists_isSubsetTeachingSeq_cost_eq h₁
  obtain ⟨seq₂, hseq₂, hcost₂⟩ := exists_isSubsetTeachingSeq_cost_eq h₂
  let K₁ := subsetTeachingStab C₁ seq₁
  let K₂ := subsetTeachingStab C₂ seq₂
  let seq : ℕ → Finset α → Finset (α × Bool) :=
    fun k c ↦ seq₁ k (X₁ ∩ c) ∪ seq₂ (k - K₁) (X₂ ∩ c)
  have hf₁ : ∀ k {c₁}, c₁ ∈ C₁ → ∀ p ∈ seq₁ k c₁, p.1 ∈ X₁ := fun k _ hc₁ _ hp ↦
    (mem_fullSample.1 (hseq₁.subset_fullSample k hc₁ hp)).1
  have hf₂ : ∀ k {c₂}, c₂ ∈ C₂ → ∀ p ∈ seq₂ k c₂, p.1 ∈ X₂ := fun k _ hc₂ _ hp ↦
    (mem_fullSample.1 (hseq₂.subset_fullSample k hc₂ hp)).1
  have hseq : IsSubsetTeachingSeq (X₁ ∪ X₂) (freeCombine C₁ C₂) seq := by
    refine isSubsetTeachingSeq_of_steps hC (fun c hc ↦ ?_) (fun k c hc ↦ ?_)
      (fun k c hc c' hc' hne ↦ ?_)
    · obtain ⟨hc₁, hc₂, _⟩ := inter_mem_of_mem_freeCombine hdisj h₁ h₂ hc
      dsimp only [seq]; rw [Nat.zero_sub, hseq₁.zero_eq hc₁, hseq₂.zero_eq hc₂,
        fullSample_inter_self, fullSample_inter_self]
      ext ⟨x, b⟩; simp [mem_union, mem_fullSample, or_and_right]
    · obtain ⟨hc₁, hc₂, _⟩ := inter_mem_of_mem_freeCombine hdisj h₁ h₂ hc
      exact union_subset_union (hseq₁.succ_subset k hc₁)
        (hseq₂.antitone_mem hc₂ (Nat.sub_le_sub_right (Nat.le_succ k) K₁))
    · obtain ⟨hc₁, hc₂, hcu⟩ := inter_mem_of_mem_freeCombine hdisj h₁ h₂ hc
      obtain ⟨hc₁', hc₂', hcu'⟩ := inter_mem_of_mem_freeCombine hdisj h₁ h₂ hc'
      intro hsub
      have hsub₁ : seq₁ (k + 1) (X₁ ∩ c) ⊆ seq₁ k (X₁ ∩ c') := fun p hp ↦
        (mem_union.1 (hsub (mem_union_left _ hp))).resolve_right fun hp₂ ↦
          disjoint_left.1 hdisj (hf₁ (k + 1) hc₁ p hp) (hf₂ _ hc₂' p hp₂)
      have hsub₂ : seq₂ (k + 1 - K₁) (X₂ ∩ c) ⊆ seq₂ (k - K₁) (X₂ ∩ c') := fun p hp ↦
        (mem_union.1 (hsub (mem_union_right _ hp))).resolve_left fun hp₁ ↦
          disjoint_left.1 hdisj (hf₁ k hc₁' p hp₁) (hf₂ _ hc₂ p hp)
      by_cases heq₁ : X₁ ∩ c = X₁ ∩ c'
      · have hne₂ : X₂ ∩ c ≠ X₂ ∩ c' := fun heq₂ ↦
          hne.symm (by rw [← hcu, ← hcu', heq₁, heq₂])
        by_cases hkK₁ : k < K₁
        · rw [Nat.sub_eq_zero_of_le hkK₁, Nat.sub_eq_zero_of_le hkK₁.le] at hsub₂
          exact hseq₂.isAntichainMatching h₂ 0 _ hc₂ _ hc₂' hne₂ hsub₂
        · rw [Nat.sub_add_comm (Nat.le_of_not_lt hkK₁)] at hsub₂
          exact hseq₂.not_succ_subset (k - K₁) hc₂ hc₂' hne₂.symm hsub₂
      · exact hseq₁.not_succ_subset k hc₁ hc₁' (Ne.symm heq₁) hsub₁
  have hstab : ∀ k' ≥ K₁ + K₂, ∀ c ∈ freeCombine C₁ C₂, seq k' c = seq (K₁ + K₂) c := by
    intro k' hk' c hc
    obtain ⟨hc₁, hc₂, _⟩ := inter_mem_of_mem_freeCombine hdisj h₁ h₂ hc
    dsimp only [seq]
    rw [subsetTeachingStab_spec hseq₁ k' (by omega) _ hc₁,
      subsetTeachingStab_spec hseq₁ (K₁ + K₂) (Nat.le_add_right K₁ K₂) _ hc₁,
      subsetTeachingStab_spec hseq₂ (k' - K₁) (by omega) _ hc₂, show K₁ + K₂ - K₁ = K₂ by omega]
  refine hseq.subsetTeachingDimMin_le.trans ?_
  rw [hseq.subsetTeachingCost_eq_of_stabilizes hstab, matchingCost_le_iff]; intro c hc
  obtain ⟨hc₁, hc₂, _⟩ := inter_mem_of_mem_freeCombine hdisj h₁ h₂ hc
  refine (card_union_le _ _).trans ?_
  rw [subsetTeachingStab_spec hseq₁ (K₁ + K₂) (Nat.le_add_right K₁ K₂) _ hc₁,
    show K₁ + K₂ - K₁ = K₂ by omega, ← hcost₁, ← hcost₂]
  exact Nat.add_le_add (card_le_matchingCost hc₁) (card_le_matchingCost hc₂)

/-- **Powerset rigidity**: every subset teaching sequence on the full powerset `X.powerset` is
constant (`seq k c = fullSample X c` for all `k : ℕ` and `c ∈ X.powerset`). -/
theorem IsSubsetTeachingSeq.eq_fullSample_of_powerset {X : Finset α}
    {seq : ℕ → Finset α → Finset (α × Bool)} (h : IsSubsetTeachingSeq X X.powerset seq)
    (k : ℕ) {c : Finset α} (hc : c ∈ X.powerset) : seq k c = fullSample X c := by
  induction k generalizing c with
  | zero => exact h.zero_eq hc
  | succ k ih =>
      have hsub : seq (k + 1) c ⊆ fullSample X c := (h.succ_subset k hc).trans_eq (ih hc)
      by_contra hne
      obtain ⟨⟨x, b⟩, hxfull, hxnot⟩ :=
        exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      obtain ⟨hxX, hxb⟩ := mem_fullSample.1 hxfull
      let c' : Finset α := if x ∈ c then c.erase x else insert x c
      have hc' : c' ∈ X.powerset := mem_powerset.2 <| by
        dsimp only [c']; split_ifs <;> [exact (erase_subset x c).trans (mem_powerset.1 hc);
          exact insert_subset hxX (mem_powerset.1 hc)]
      have hc'ne : c' ≠ c := fun heq ↦ by
        dsimp only [c'] at heq; by_cases hxc : x ∈ c
        · rw [ite_eq_left hxc] at heq; exact notMem_erase x c (heq.symm ▸ hxc)
        · rw [ite_eq_right hxc] at heq; exact hxc (heq ▸ mem_insert_self x c)
      refine h.not_succ_subset k hc hc' hc'ne ?_; rw [ih hc']; intro ⟨y, b'⟩ hy
      obtain ⟨hyX, hyb⟩ := mem_fullSample.1 (hsub hy)
      have hyx : y ≠ x := fun hyx ↦ hxnot (by subst hyx; exact (hyb.symm.trans hxb : b' = b) ▸ hy)
      refine mem_fullSample.2 ⟨hyX, ?_⟩
      dsimp only [c']; split_ifs <;> simp [hyx, hyb]

/-- **Powerset evaluation**: for every finite domain `X : Finset α`,
`subsetTeachingDimMin X X.powerset = #X`. -/
@[simp] theorem subsetTeachingDimMin_powerset (X : Finset α) :
    subsetTeachingDimMin X X.powerset = #X := by
  apply le_antisymm (subsetTeachingDimMin_le_card_domain Subset.rfl)
  obtain ⟨seq, hseq, hcost⟩ :=
    exists_isSubsetTeachingSeq_cost_eq (Subset.rfl : X.powerset ⊆ X.powerset)
  rw [← hcost, subsetTeachingCost_def]
  have hem : ∅ ∈ X.powerset := empty_mem_powerset X
  exact (by rw [hseq.eq_fullSample_of_powerset _ hem, card_fullSample] :
    #(seq (subsetTeachingStab X.powerset seq) ∅) = #X) ▸ card_le_matchingCost hem

/-- **Non-additivity of $\mathrm{STD}_{\min}$ under free combination** (Simon–Telle): on `Fin 6`,
taking `X₁ = {0, 1}` with `C₁ = X₁.powerset` (`subsetTeachingDimMin X₁ C₁ = 2`) and
`X₂ = {2, 3, 4, 5}` with `C₂ = {X₂}` (`subsetTeachingDimMin X₂ C₂ = 0`), their disjoint free
combination satisfies `subsetTeachingDimMin (X₁ ∪ X₂) (freeCombine C₁ C₂) = 1 < 2 + 0`. -/
theorem exists_subsetTeachingDimMin_freeCombine_lt :
    ∃ (X₁ X₂ : Finset (Fin 6)) (C₁ C₂ : Finset (Finset (Fin 6))),
      Disjoint X₁ X₂ ∧ C₁ ⊆ X₁.powerset ∧ C₂ ⊆ X₂.powerset ∧ C₁.Nonempty ∧ C₂.Nonempty ∧
        subsetTeachingDimMin X₁ C₁ = 2 ∧ subsetTeachingDimMin X₂ C₂ = 0 ∧
        subsetTeachingDimMin (X₁ ∪ X₂) (freeCombine C₁ C₂) = 1 ∧
        subsetTeachingDimMin (X₁ ∪ X₂) (freeCombine C₁ C₂) <
          subsetTeachingDimMin X₁ C₁ + subsetTeachingDimMin X₂ C₂ := by
  let X₁ : Finset (Fin 6) := {0, 1}; have hX₁ : X₁ = {0, 1} := rfl
  let X₂ : Finset (Fin 6) := {2, 3, 4, 5}; have hdisj : Disjoint X₁ X₂ := by decide
  have hC₁ : X₁.powerset ⊆ X₁.powerset := Subset.rfl
  have hC₂ : ({X₂} : Finset (Finset (Fin 6))) ⊆ X₂.powerset :=
    singleton_subset_iff.2 (mem_powerset.2 Subset.rfl)
  have hC : freeCombine X₁.powerset {X₂} ⊆ (X₁ ∪ X₂).powerset := freeCombine_subset_powerset hC₁ hC₂
  have hdim₁ : subsetTeachingDimMin X₁ X₁.powerset = 2 := by
    rw [subsetTeachingDimMin_powerset]; decide
  have hdim₂ : subsetTeachingDimMin X₂ {X₂} = 0 := subsetTeachingDimMin_singleton Subset.rfl
  let tag : Finset (Fin 6) → Fin 6 :=
    fun c ↦ if 0 ∈ c then (if 1 ∈ c then 5 else 3) else (if 1 ∈ c then 4 else 2)
  have htag_mem : ∀ c, tag c ∈ X₂ := fun c ↦ by dsimp only [tag]; split_ifs <;> decide
  have hX₂_inter : ∀ {c}, c ∈ freeCombine X₁.powerset {X₂} → X₂ ∩ c = X₂ := fun hc ↦ by
    obtain ⟨a₁, _, a₂, ha₂, rfl⟩ := mem_freeCombine.1 hc
    rw [mem_singleton.1 ha₂]; exact inter_eq_left.2 subset_union_right
  have htag_inj : ∀ {c c'}, c ∈ freeCombine X₁.powerset {X₂} → c' ∈ freeCombine X₁.powerset {X₂} →
      tag c = tag c' → c = c' := fun {c c'} hc hc' hteq ↦ by
    obtain ⟨_, _, hcu⟩ := inter_mem_of_mem_freeCombine hdisj hC₁ hC₂ hc
    obtain ⟨_, _, hcu'⟩ := inter_mem_of_mem_freeCombine hdisj hC₁ hC₂ hc'
    have h01 : (0 ∈ c ↔ 0 ∈ c') ∧ (1 ∈ c ↔ 1 ∈ c') := by
      by_cases h0 : (0 : Fin 6) ∈ c <;> by_cases h0' : (0 : Fin 6) ∈ c' <;>
        by_cases h1 : (1 : Fin 6) ∈ c <;> by_cases h1' : (1 : Fin 6) ∈ c' <;>
        simp [tag, h0, h0', h1, h1'] at hteq ⊢
    have hX₁eq : X₁ ∩ c = X₁ ∩ c' := by
      ext x; simp only [mem_inter, hX₁, mem_insert, mem_singleton]
      refine ⟨fun ⟨hx, hxc⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxc'⟩ ↦ ⟨hx, ?_⟩⟩
      · rcases hx with rfl | rfl <;> [exact h01.1.1 hxc; exact h01.2.1 hxc]
      · rcases hx with rfl | rfl <;> [exact h01.1.2 hxc'; exact h01.2.2 hxc']
    rw [← hcu, ← hcu', hX₁eq, hX₂_inter hc, hX₂_inter hc']
  let f : Fin 3 → Finset (Fin 6) → Finset (Fin 6 × Bool)
    | 0, c => fullSample (X₁ ∪ X₂) c | 1, c => insert (tag c, true) (fullSample X₁ (X₁ ∩ c))
    | 2, c => {(tag c, true)}
  have hf_seq : IsSubsetTeachingSeq (X₁ ∪ X₂) (freeCombine X₁.powerset {X₂})
      (liftSubsetTeachingFin f) := by
    refine isSubsetTeachingSeq_liftSubsetTeachingFin hC (fun _ _ ↦ rfl) (fun i c hc ↦ ?_)
      (fun i c hc c' hc' hne ↦ ?_)
    · rcases i with ⟨_ | _ | i, hi⟩
      · change f 1 c ⊆ f 0 c; dsimp only [f]; rw [fullSample_inter_self]
        exact insert_subset (mem_fullSample.2 ⟨mem_union_right X₁ (htag_mem c),
          decide_eq_true ((mem_inter.1 ((hX₂_inter hc).symm ▸ htag_mem c)).2)⟩)
          (fullSample_mono_left subset_union_left c)
      · change f 2 c ⊆ f 1 c; exact singleton_subset_iff.2 (mem_insert_self _ _)
      · omega
    · rcases i with ⟨_ | _ | i, hi⟩
      · change ¬ f 1 c ⊆ f 0 c'; dsimp only [f]; intro hsub
        have hX₁ne : X₁ ∩ c ≠ X₁ ∩ c' := fun heq ↦ by
          obtain ⟨_, _, hcu⟩ := inter_mem_of_mem_freeCombine hdisj hC₁ hC₂ hc
          obtain ⟨_, _, hcu'⟩ := inter_mem_of_mem_freeCombine hdisj hC₁ hC₂ hc'
          exact hne.symm (by rw [← hcu, ← hcu', heq, hX₂_inter hc, hX₂_inter hc'])
        exact not_fullSample_subset_of_ne inter_subset_left inter_subset_left hX₁ne
          ((fullSample_inter_self X₁ c') ▸ subset_fullSample_of_fst_mem
            (fun _ hp ↦ (mem_fullSample.1 hp).1) ((subset_insert _ _).trans hsub))
      · change ¬ f 2 c ⊆ f 1 c'; dsimp only [f]
        rw [singleton_subset_iff, mem_insert, Prod.mk.injEq]
        rintro (⟨hteq, _⟩ | hmem)
        · exact hne.symm (htag_inj hc hc' hteq)
        · exact disjoint_left.1 hdisj (mem_fullSample.1 hmem).1 (htag_mem c)
      · omega
  have hle1 : subsetTeachingDimMin (X₁ ∪ X₂) (freeCombine X₁.powerset {X₂}) ≤ 1 :=
    hf_seq.subsetTeachingDimMin_le.trans <| by
      rw [subsetTeachingCost_liftSubsetTeachingFin_eq hf_seq, matchingCost_le_iff]
      intro c _; simp [f, Fin.last]
  have hne0 : subsetTeachingDimMin (X₁ ∪ X₂) (freeCombine X₁.powerset {X₂}) ≠ 0 := by
    rw [Ne, subsetTeachingDimMin_eq_zero_iff hC, card_freeCombine hdisj hC₁ hC₂]
    have hc1 : #X₁.powerset = 4 := by rw [card_powerset]; decide
    rw [hc1, card_singleton X₂]; omega
  have hdim_fc : subsetTeachingDimMin (X₁ ∪ X₂) (freeCombine X₁.powerset {X₂}) = 1 := by omega
  exact ⟨X₁, X₂, X₁.powerset, {X₂}, hdisj, hC₁, hC₂, X₁.powerset_nonempty, singleton_nonempty X₂,
    hdim₁, hdim₂, hdim_fc, by omega⟩

end MonotonicityAndFreeCombine

end PaperLib.Finset
