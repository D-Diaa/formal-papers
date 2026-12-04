/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.SourceCoding.LempelZiv.LZ77Code
public import PaperLib.InformationTheory.RateDistortion.EliasGamma

import Mathlib.InformationTheory.Coding.KraftMcMillan

/-!
# Sardinas–Patterson Unique Decodability, Elias γ/δ, and Golomb–Rice Codes

Self-contained theory of variable-length uniquely decodable and universal prefix codes under
standard Lean axioms:
1. The Sardinas–Patterson residual-suffix decision algorithm for unique decodability and McMillan's
   inequality (`PaperLib.InformationTheory.SourceCoding.spDecideUniquelyDecodable`,
   `PaperLib.InformationTheory.SourceCoding.sardinasPatterson_uniquelyDecodable_iff`).
2. Elias γ and δ universal prefix codes over `ℕ+`, exact lengths, finite Kraft inequalities, and
   asymptotic `1 + o(1)` universal length ratio for Elias δ
   (`PaperLib.InformationTheory.SourceCoding.tendsto_eliasDeltaPNat_length_div_logb`,
   `PaperLib.InformationTheory.SourceCoding.eliasGammaDelta_universalPrefix_asymptotic`).
3. Golomb and Rice prefix codes over `ℕ`, prefix-decoding bijection, complete Kraft partition
   (`∑' n, 2^(-ℓ(n)) = 1`), and exact expected code length under geometric sources
   (`PaperLib.InformationTheory.SourceCoding.golombEncode_kraft_tsum`,
   `PaperLib.InformationTheory.SourceCoding.golombEncode_geometric_expectedLength`).

## Main definitions

* `PaperLib.InformationTheory.SourceCoding.spQuotient`,
  `PaperLib.InformationTheory.SourceCoding.spDangling`,
  `PaperLib.InformationTheory.SourceCoding.spProperSuffixes`,
  `PaperLib.InformationTheory.SourceCoding.spCumulative`,
  `PaperLib.InformationTheory.SourceCoding.spDecideUniquelyDecodable`: left-quotient residuals,
  Sardinas–Patterson sequence, proper-suffix universe, and computable unique-decodability test.
* `PaperLib.InformationTheory.SourceCoding.eliasDeltaPNat`,
  `PaperLib.InformationTheory.SourceCoding.eliasDeltaPNatDecode`:
  Elias δ prefix code and stream prefix decoder on `ℕ+`.
* `PaperLib.InformationTheory.SourceCoding.golombTruncBin`,
  `PaperLib.InformationTheory.SourceCoding.golombTruncBinDecode`,
  `PaperLib.InformationTheory.SourceCoding.golombEncode`,
  `PaperLib.InformationTheory.SourceCoding.golombDecode`:
  truncated binary remainder coding and Golomb–Rice prefix code with stream decoder on `ℕ`.

## Main results

* `PaperLib.InformationTheory.SourceCoding.spDangling_subset_spCumulative_card`,
  `PaperLib.InformationTheory.SourceCoding.spDecide_eq_true_iff`,
  `PaperLib.InformationTheory.SourceCoding.sardinasPatterson_uniquelyDecodable_iff`,
  `PaperLib.InformationTheory.SourceCoding.isUniquelyDecodable_of_spDecide`,
  `PaperLib.InformationTheory.SourceCoding.spDecideUniquelyDecodable_eq_true_iff`,
  `PaperLib.InformationTheory.SourceCoding.sardinasPatterson_mcmillan_le_one`:
  Sardinas–Patterson finite stabilization, decision soundness/completeness, and McMillan bound.
* `PaperLib.InformationTheory.SourceCoding.eliasDeltaPNatDecode_append`,
  `PaperLib.InformationTheory.SourceCoding.isPrefixFreeCode_eliasDeltaPNat`,
  `PaperLib.InformationTheory.SourceCoding.eliasDeltaPNat_length`,
  `PaperLib.InformationTheory.SourceCoding.tendsto_eliasDeltaPNat_length_div_logb`,
  `PaperLib.InformationTheory.SourceCoding.eliasGammaDelta_universalPrefix_asymptotic`:
  Elias γ/δ stream decoding, exact lengths, finite Kraft bounds, and universal asymptotic ratio.
* `PaperLib.InformationTheory.SourceCoding.golombTruncBin_length`,
  `PaperLib.InformationTheory.SourceCoding.golombTruncBinDecode_append`,
  `PaperLib.InformationTheory.SourceCoding.truncBin_kraft_sum`,
  `PaperLib.InformationTheory.SourceCoding.golombDecode_append`,
  `PaperLib.InformationTheory.SourceCoding.isPrefixFreeCode_golombEncode`,
  `PaperLib.InformationTheory.SourceCoding.golombEncode_kraft_tsum`,
  `PaperLib.InformationTheory.SourceCoding.golombEncode_length_eq`,
  `PaperLib.InformationTheory.SourceCoding.golombEncode_geometric_summable`,
  `PaperLib.InformationTheory.SourceCoding.golombEncode_geometric_expectedLength`,
  `PaperLib.InformationTheory.SourceCoding.riceEncode_length`,
  `PaperLib.InformationTheory.SourceCoding.riceEncode_geometric_expectedLength`:
  Golomb–Rice prefix bijection, complete Kraft partition, and geometric-source expected length.

## References

* A. A. Sardinas and G. W. Patterson, *A necessary and sufficient condition for unique
  decomposition of coded messages*, IRE Convention Record, Part 8 (1953), 104–108.
* B. McMillan, *Two inequalities implied by unique decipherability*, IRE Transactions on
  Information Theory 2(4) (1956), 115–116.
* P. Elias, *Universal codeword sets and representations of the integers*, IEEE Transactions on
  Information Theory 21(2) (1975), 194–203.
* S. W. Golomb, *Run-length encodings*, IEEE Transactions on Information Theory 12(3) (1966),
  399–401.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, Chapter 5 and Chapter 13, doi:10.1002/047174882X,
  ISBN 978-0-471-24195-9.

## Tags

Sardinas–Patterson algorithm, uniquely decodable code, McMillan inequality, Elias gamma code,
Elias delta code, universal prefix code, Golomb code, Rice code, Kraft partition
-/

public section

open Filter Topology
open scoped BigOperators

namespace PaperLib.InformationTheory.SourceCoding

/-! ## Section 1: Sardinas–Patterson Residual-Suffix Algorithm & McMillan Inequality -/

section SardinasPatterson

/-- Left-quotient residual suffixes `{w ≠ [] | ∃ u ∈ U, u ++ w ∈ V}` for finite word sets. -/
@[expose] def spQuotient {A : Type*} [DecidableEq A] (U V : Finset (List A)) : Finset (List A) :=
  ((U ×ˢ V).filter fun p ↦ p.1.length < p.2.length ∧ p.2.take p.1.length = p.1).image
    fun p ↦ p.2.drop p.1.length

/-- Definitional unfolding of `spQuotient`. -/
lemma spQuotient_def {A : Type*} [DecidableEq A] (U V : Finset (List A)) :
    spQuotient U V =
      ((U ×ˢ V).filter fun p ↦ p.1.length < p.2.length ∧ p.2.take p.1.length = p.1).image
        fun p ↦ p.2.drop p.1.length := rfl

/-- Membership characterization for the left-quotient residual `spQuotient U V`. -/
lemma spQuotient_mem_iff {A : Type*} [DecidableEq A] {U V : Finset (List A)} {w : List A} :
    w ∈ spQuotient U V ↔ w ≠ [] ∧ ∃ u ∈ U, u ++ w ∈ V := by
  simp only [spQuotient, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  refine ⟨?_, fun ⟨hne, u, hu, huv⟩ ↦ ⟨u, u ++ w, ⟨⟨hu, huv⟩,
    by have := List.length_pos_of_ne_nil hne; simp; omega, List.take_left⟩, List.drop_left⟩⟩
  rintro ⟨u, v, ⟨⟨hu, hv⟩, hlt, htake⟩, rfl⟩
  refine ⟨fun h ↦ by have := congrArg List.length h; simp at this; omega, u, hu, ?_⟩
  have hvu : u ++ v.drop u.length = v := by
    conv_rhs => rw [← List.take_append_drop u.length v, htake]
  exact hvu.symm ▸ hv

/-- Sardinas–Patterson sequence `C_k` of dangling residual suffixes starting at `C_0 = C⁻¹ C`. -/
@[expose] def spDangling {A : Type*} [DecidableEq A] (C : Finset (List A)) : ℕ → Finset (List A)
  | 0 => spQuotient C C
  | k + 1 => spQuotient C (spDangling C k) ∪ spQuotient (spDangling C k) C

/-- Base step of the Sardinas–Patterson dangling-suffix sequence `spDangling C 0`. -/
@[simp] lemma spDangling_zero {A : Type*} [DecidableEq A] (C : Finset (List A)) :
    spDangling C 0 = spQuotient C C := by rfl

/-- Recursive step of the Sardinas–Patterson dangling-suffix sequence `spDangling C (k + 1)`. -/
@[simp] lemma spDangling_succ {A : Type*} [DecidableEq A] (C : Finset (List A)) (k : ℕ) :
    spDangling C (k + 1) =
      spQuotient C (spDangling C k) ∪ spQuotient (spDangling C k) C := by rfl

/-- Every residual word in `spDangling C k` is nonempty. -/
lemma spDangling_ne_nil {A : Type*} [DecidableEq A] {C : Finset (List A)} {k : ℕ}
    {w : List A} (hw : w ∈ spDangling C k) : w ≠ [] := by
  cases k with
  | zero => exact (spQuotient_mem_iff.mp hw).1
  | succ k => rcases Finset.mem_union.mp hw with h | h <;> exact (spQuotient_mem_iff.mp h).1

/-- Finite universe of nonempty proper suffixes of codewords in `C`. -/
@[expose] def spProperSuffixes {A : Type*} [DecidableEq A] (C : Finset (List A)) :
    Finset (List A) :=
  C.biUnion fun c ↦ (Finset.Ioo 0 c.length).image fun i ↦ c.drop i

/-- Definitional unfolding of `spProperSuffixes`. -/
lemma spProperSuffixes_def {A : Type*} [DecidableEq A] (C : Finset (List A)) :
    spProperSuffixes C =
      C.biUnion fun c ↦ (Finset.Ioo 0 c.length).image fun i ↦ c.drop i := rfl

/-- Membership characterization for the nonempty proper-suffix universe `spProperSuffixes C`. -/
lemma spProperSuffixes_mem_iff {A : Type*} [DecidableEq A] {C : Finset (List A)} {w : List A} :
    w ∈ spProperSuffixes C ↔ w ≠ [] ∧ ∃ c ∈ C, ∃ p : List A, p ≠ [] ∧ p ++ w = c := by
  simp only [spProperSuffixes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, i, ⟨hi0, hic⟩, rfl⟩
    refine ⟨fun h ↦ by have := congrArg List.length h; simp at this; omega, c, hc, c.take i,
      fun h ↦ by
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this; omega,
      List.take_append_drop i c⟩
  · rintro ⟨hwne, c, hc, p, hpne, rfl⟩
    exact ⟨p ++ w, hc, p.length,
      ⟨List.length_pos_of_ne_nil hpne, by have := List.length_pos_of_ne_nil hwne; simp; omega⟩,
      List.drop_left⟩

/-- When `[] ∉ C`, every dangling suffix set `spDangling C k` lies inside `spProperSuffixes C`. -/
lemma spDangling_subset_spProperSuffixes {A : Type*} [DecidableEq A] {C : Finset (List A)}
    (hε : [] ∉ C) : ∀ k : ℕ, spDangling C k ⊆ spProperSuffixes C
  | 0 => fun w hw ↦ by
    obtain ⟨hwne, u, hu, huv⟩ := spQuotient_mem_iff.mp hw
    exact spProperSuffixes_mem_iff.mpr ⟨hwne, u ++ w, huv, u, fun h ↦ hε (h ▸ hu), rfl⟩
  | k + 1 => fun w hw ↦ by
    have ih := spDangling_subset_spProperSuffixes hε k
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨hwne, u, _hu, huv⟩ := spQuotient_mem_iff.mp h
      obtain ⟨_, c, hc, p, hpne, hpc⟩ := spProperSuffixes_mem_iff.mp (ih huv)
      exact spProperSuffixes_mem_iff.mpr ⟨hwne, c, hc, p ++ u,
        fun heq ↦ hpne (List.append_eq_nil_iff.mp heq).1, by simpa [List.append_assoc] using hpc⟩
    · obtain ⟨hwne, x, hx, hxw⟩ := spQuotient_mem_iff.mp h
      exact spProperSuffixes_mem_iff.mpr ⟨hwne, x ++ w, hxw, x, spDangling_ne_nil hx, rfl⟩

/-- Cumulative union `⋃_{j ≤ k} spDangling C j`. -/
@[expose] def spCumulative {A : Type*} [DecidableEq A] (C : Finset (List A)) (k : ℕ) :
    Finset (List A) :=
  (Finset.range (k + 1)).biUnion (spDangling C)

/-- Definitional unfolding of `spCumulative`. -/
lemma spCumulative_def {A : Type*} [DecidableEq A] (C : Finset (List A)) (k : ℕ) :
    spCumulative C k = (Finset.range (k + 1)).biUnion (spDangling C) := rfl

/-- Membership characterization for the cumulative residual union `spCumulative C k`. -/
lemma spCumulative_mem_iff {A : Type*} [DecidableEq A] {C : Finset (List A)} {k : ℕ}
    {w : List A} :
    w ∈ spCumulative C k ↔ ∃ j ≤ k, w ∈ spDangling C j := by
  simp only [spCumulative_def, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

private lemma spCumulative_mono {A : Type*} [DecidableEq A] (C : Finset (List A)) {i j : ℕ}
    (hij : i ≤ j) : spCumulative C i ⊆ spCumulative C j :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))

private lemma spCumulative_stabilizes {A : Type*} [DecidableEq A] (C : Finset (List A))
    {j : ℕ} (heq : spCumulative C (j + 1) = spCumulative C j) :
    ∀ m : ℕ, spDangling C m ⊆ spCumulative C j := by
  have hstep : ∀ d : ℕ, spDangling C (j + d) ⊆ spCumulative C j := by
    intro d; induction d with
    | zero => exact fun _ hw ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hw⟩
    | succ d ih =>
      intro w hw; refine heq ▸ ?_
      rcases Finset.mem_union.mp (spDangling_succ C (j + d) ▸ hw) with h | h
      · obtain ⟨hwne, u, hu, huv⟩ := spQuotient_mem_iff.mp h
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (ih huv); rw [Finset.mem_range] at hi
        exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_range.mpr (by omega),
          Finset.mem_union_left _ (spQuotient_mem_iff.mpr ⟨hwne, u, hu, hxi⟩)⟩
      · obtain ⟨hwne, x, hx, hxw⟩ := spQuotient_mem_iff.mp h
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (ih hx); rw [Finset.mem_range] at hi
        exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_range.mpr (by omega),
          Finset.mem_union_right _ (spQuotient_mem_iff.mpr ⟨hwne, x, hxi, hxw⟩)⟩
  intro m; by_cases hm : m ≤ j
  · exact fun _ hw ↦ Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), hw⟩
  · simpa [show j + (m - j) = m by omega] using hstep (m - j)

/-- Stabilization of Sardinas–Patterson residual sets inside `spCumulative C N` at
`N = (spProperSuffixes C).card` whenever `[] ∉ C`. -/
theorem spDangling_subset_spCumulative_card {A : Type*} [DecidableEq A] {C : Finset (List A)}
    (hε : [] ∉ C) :
    ∀ k : ℕ, spDangling C k ⊆ spCumulative C (spProperSuffixes C).card := by
  set N := (spProperSuffixes C).card
  have hsub : ∀ k : ℕ, spCumulative C k ⊆ spProperSuffixes C := fun _ _ hw ↦ by
    obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hw
    exact spDangling_subset_spProperSuffixes hε j hwj
  -- Step 1: Handle the degenerate case where `spCumulative C 0` is already empty.
  by_cases h0 : spCumulative C 0 = ∅
  · have hzero : ∀ k : ℕ, spDangling C k = ∅ := by
      intro k; induction k with
      | zero =>
        ext w; simp only [Finset.notMem_empty, iff_false]; intro hw
        exact Finset.notMem_empty w
          (h0 ▸ Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), hw⟩)
      | succ k ih =>
        ext w; simp only [Finset.notMem_empty, iff_false]; intro hw
        rcases Finset.mem_union.mp hw with h | h <;>
          [obtain ⟨_, _, _, h1⟩ := spQuotient_mem_iff.mp h;
           obtain ⟨_, _, h1, _⟩ := spQuotient_mem_iff.mp h] <;> simp [ih] at h1
    exact fun k ↦ (hzero k).symm ▸ Finset.empty_subset _
  -- Step 2: By cardinality pigeonhole inside `spProperSuffixes C`, the chain stabilizes `< N`.
  · have h0_pos : 1 ≤ (spCumulative C 0).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    have hstep_eq : ∃ j < N, spCumulative C (j + 1) = spCumulative C j := by
      by_contra hno; push Not at hno
      have hcard : ∀ j ≤ N, (spCumulative C 0).card + j ≤ (spCumulative C j).card := by
        intro j hj; induction j with
        | zero => simp
        | succ j ih =>
          have hlt : (spCumulative C j).card < (spCumulative C (j + 1)).card :=
            Finset.card_lt_card ⟨spCumulative_mono C (Nat.le_succ j), fun hs ↦ hno j (by omega)
              (Finset.Subset.antisymm hs (spCumulative_mono C (Nat.le_succ j)))⟩
          have := ih (by omega); omega
      have := (hcard N le_rfl).trans (Finset.card_le_card (hsub N)); omega
    obtain ⟨j, hjN, heq⟩ := hstep_eq
    exact fun k ↦ (spCumulative_stabilizes C heq k).trans (spCumulative_mono C (by omega))

private lemma spDangling_concat_witness {A : Type*} [DecidableEq A] {C : Finset (List A)} :
    ∀ (k : ℕ) {w : List A}, w ∈ spDangling C k →
      ∃ L₁ L₂ : List (List A), L₁ ≠ [] ∧ L₂ ≠ [] ∧ L₁.head? ≠ L₂.head? ∧
        (∀ c ∈ L₁, c ∈ C) ∧ (∀ c ∈ L₂, c ∈ C) ∧ L₁.flatten ++ w = L₂.flatten
  | 0, w, hw => by
    obtain ⟨hwne, u, hu, huv⟩ := spQuotient_mem_iff.mp hw
    refine ⟨[u], [u ++ w], by simp, by simp, ?_, by simp [hu], by simp [huv], by simp⟩
    intro heq; simp only [List.head?_cons, Option.some.injEq] at heq
    have hlen := congrArg List.length heq
    simp only [List.length_append] at hlen
    have := List.length_pos_of_ne_nil hwne; omega
  | k + 1, w, hw => by
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨_, u, hu, huv⟩ := spQuotient_mem_iff.mp h
      obtain ⟨L₁, L₂, h1ne, h2ne, hhd, hL1, hL2, hflat⟩ := spDangling_concat_witness k huv
      refine ⟨L₁ ++ [u], L₂, by simp [h1ne], h2ne,
        by rcases L₁ with _ | ⟨x, xs⟩ <;> simp_all,
        fun c hc ↦ (List.mem_append.mp hc).elim (hL1 c) (fun h ↦ List.mem_singleton.mp h ▸ hu),
        hL2, by simpa [List.flatten_append, List.append_assoc] using hflat⟩
    · obtain ⟨_, x, hx, hxw⟩ := spQuotient_mem_iff.mp h
      obtain ⟨L₁, L₂, h1ne, h2ne, hhd, hL1, hL2, hflat⟩ := spDangling_concat_witness k hx
      refine ⟨L₂, L₁ ++ [x ++ w], h2ne, by simp [h1ne],
        by rcases L₁ with _ | ⟨y, ys⟩ <;> [exact absurd rfl h1ne; simpa using hhd.symm], hL2,
        fun c hc ↦ (List.mem_append.mp hc).elim (hL1 c) (fun h ↦ List.mem_singleton.mp h ▸ hxw),
        by simp only [List.flatten_append, List.flatten_singleton, ← hflat, List.append_assoc]⟩

private lemma spDangling_flatten_false {A : Type*} [DecidableEq A] {C : Finset (List A)}
    (hdisj : ∀ m : ℕ, Disjoint (spDangling C m) C) :
    ∀ (N k : ℕ) (w : List A) (R₁ R₂ : List (List A)),
      R₁.length + R₂.length ≤ N → w ∈ spDangling C k →
      (∀ c ∈ R₁, c ∈ C) → (∀ c ∈ R₂, c ∈ C) → R₁.flatten = w ++ R₂.flatten → False := by
  intro N; induction N using Nat.strongRecOn with | _ N ih =>
    intro k w R₁ R₂ hlen hw hR1 hR2 hflat
    cases R₁ with
    | nil => exact spDangling_ne_nil hw (List.append_eq_nil_iff.mp hflat.symm).1
    | cons u R₁' =>
      simp only [List.flatten_cons] at hflat
      have huC : u ∈ C := hR1 u List.mem_cons_self
      have hR1' : ∀ c ∈ R₁', c ∈ C := fun c hc ↦ hR1 c (List.mem_cons_of_mem u hc)
      rcases List.append_eq_append_iff.mp hflat with ⟨w', hw', hr'⟩ | ⟨w', hu', hr'⟩
      · by_cases hw'0 : w' = []
        · subst hw'0; simp only [List.append_nil] at hw'
          exact Finset.disjoint_left.mp (hdisj k) (hw'.symm ▸ hw) huC
        · exact ih (R₁'.length + R₂.length) (by simp only [List.length_cons] at hlen; omega)
            (k + 1) w' R₁' R₂ le_rfl
            (Finset.mem_union_left _ (spQuotient_mem_iff.mpr ⟨hw'0, u, huC, hw' ▸ hw⟩))
            hR1' hR2 hr'
      · by_cases hw'0 : w' = []
        · subst hw'0; simp only [List.append_nil] at hu'
          exact Finset.disjoint_left.mp (hdisj k) hw (hu' ▸ huC)
        · exact ih (R₂.length + R₁'.length) (by simp only [List.length_cons] at hlen; omega)
            (k + 1) w' R₂ R₁' le_rfl
            (Finset.mem_union_right _ (spQuotient_mem_iff.mpr ⟨hw'0, w, hw, hu' ▸ huC⟩))
            hR2 hR1' hr'

private lemma isUniquelyDecodable_iff_forall_disjoint_spDangling {A : Type*} [DecidableEq A]
    {C : Finset (List A)} (hε : [] ∉ C) :
    _root_.InformationTheory.IsUniquelyDecodable (C : Set (List A)) ↔
      ∀ k : ℕ, Disjoint (spDangling C k) C := by
  refine ⟨fun hud k ↦ Finset.disjoint_left.mpr fun w hw hwC ↦ ?_,
    fun hdisj L₁ L₂ hL1 hL2 hflat ↦ ?_⟩
  -- Step 1: A collision `w ∈ spDangling C k ∩ C` yields two distinct codeword lists.
  · obtain ⟨L₁, L₂, h1ne, _, hhd, hL1, hL2, hflat⟩ := spDangling_concat_witness k hw
    have heq := hud (L₁ ++ [w]) L₂ (fun c hc ↦
      (List.mem_append.mp hc).elim (hL1 c) (fun h ↦ List.mem_singleton.mp h ▸ hwC))
      hL2 (by simpa [List.flatten_append] using hflat)
    rcases L₁ with _ | ⟨x, xs⟩
    · exact absurd rfl h1ne
    · exact hhd (by simpa using congrArg List.head? heq)
  -- Step 2: Conversely, strip equal heads and refute any remaining prefix mismatch.
  · induction L₁ generalizing L₂ with
    | nil => cases L₂ with
      | nil => rfl
      | cons u _ =>
        exact absurd (List.append_eq_nil_iff.mp hflat.symm).1
          (fun h ↦ hε (h ▸ hL2 u List.mem_cons_self))
    | cons c₁ L₁' ih => cases L₂ with
      | nil =>
        exact absurd (List.append_eq_nil_iff.mp hflat).1
          (fun h ↦ hε (h ▸ hL1 c₁ List.mem_cons_self))
      | cons c₂ L₂' =>
        simp only [List.flatten_cons] at hflat
        by_cases hc : c₁ = c₂
        · subst hc; congr 1
          exact ih L₂' (fun c h ↦ hL1 c (List.mem_cons_of_mem _ h))
            (fun c h ↦ hL2 c (List.mem_cons_of_mem _ h)) (List.append_cancel_left hflat)
        · have hc₁ : c₁ ∈ C := hL1 c₁ List.mem_cons_self
          have hc₂ : c₂ ∈ C := hL2 c₂ List.mem_cons_self
          have hL1' := fun c h ↦ hL1 c (List.mem_cons_of_mem _ h)
          have hL2' := fun c h ↦ hL2 c (List.mem_cons_of_mem _ h)
          rcases List.append_eq_append_iff.mp hflat with ⟨w, hw, hr⟩ | ⟨w, hw, hr⟩
          · exact (spDangling_flatten_false hdisj (L₁'.length + L₂'.length) 0 w L₁' L₂' le_rfl
              (spQuotient_mem_iff.mpr ⟨fun h ↦ hc (by simpa [h] using hw.symm), c₁, hc₁,
                hw.symm ▸ hc₂⟩) hL1' hL2' hr).elim
          · exact (spDangling_flatten_false hdisj (L₂'.length + L₁'.length) 0 w L₂' L₁' le_rfl
              (spQuotient_mem_iff.mpr ⟨fun h ↦ hc (by simpa [h] using hw), c₂, hc₂,
                hw.symm ▸ hc₁⟩) hL2' hL1' hr).elim

/-- Computable Sardinas–Patterson decision procedure for unique decodability of `C`. -/
@[expose] def spDecideUniquelyDecodable {A : Type*} [DecidableEq A] (C : Finset (List A)) : Bool :=
  decide ([] ∉ C) &&
    (List.range ((spProperSuffixes C).card + 1)).all fun k ↦
      decide (∀ w ∈ spDangling C k, w ∉ C)

/-- Definitional unfolding of `spDecideUniquelyDecodable`. -/
lemma spDecideUniquelyDecodable_def {A : Type*} [DecidableEq A] (C : Finset (List A)) :
    spDecideUniquelyDecodable C = (decide ([] ∉ C) &&
      (List.range ((spProperSuffixes C).card + 1)).all fun k ↦
        decide (∀ w ∈ spDangling C k, w ∉ C)) := rfl

/-- Boolean soundness and completeness of `spDecideUniquelyDecodable` relative to `[] ∉ C` and
bounded residual disjointness. -/
lemma spDecide_eq_true_iff {A : Type*} [DecidableEq A] (C : Finset (List A)) :
    spDecideUniquelyDecodable C = true ↔
      [] ∉ C ∧ ∀ k ≤ (spProperSuffixes C).card, Disjoint (spDangling C k) C := by
  simp only [spDecideUniquelyDecodable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨hε, h⟩ ↦ ⟨hε, fun k hk ↦ Finset.disjoint_left.mpr (h k hk)⟩,
    fun ⟨hε, h⟩ ↦ ⟨hε, fun k hk w hw ↦ Finset.disjoint_left.mp (h k hk) hw⟩⟩

/-- **Sardinas–Patterson Theorem**: for `[] ∉ C`, unique decodability of `C` is equivalent to
disjointness of all residual sets `spDangling C k` from `C`, to bounded disjointness up to
`(spProperSuffixes C).card`, and to `spDecideUniquelyDecodable C = true`. -/
theorem sardinasPatterson_uniquelyDecodable_iff {A : Type*} [DecidableEq A]
    {C : Finset (List A)} (hε : [] ∉ C) :
    (_root_.InformationTheory.IsUniquelyDecodable (C : Set (List A)) ↔
        ∀ k : ℕ, Disjoint (spDangling C k) C) ∧
      (_root_.InformationTheory.IsUniquelyDecodable (C : Set (List A)) ↔
        ∀ k ≤ (spProperSuffixes C).card, Disjoint (spDangling C k) C) ∧
      (spDecideUniquelyDecodable C = true ↔
        _root_.InformationTheory.IsUniquelyDecodable (C : Set (List A))) := by
  have h1 := isUniquelyDecodable_iff_forall_disjoint_spDangling hε
  have h2 : _root_.InformationTheory.IsUniquelyDecodable (C : Set (List A)) ↔
      ∀ k ≤ (spProperSuffixes C).card, Disjoint (spDangling C k) C := by
    refine h1.trans ⟨fun h k _ ↦ h k, fun h k ↦ Finset.disjoint_left.mpr fun w hw hwC ↦ ?_⟩
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp (spDangling_subset_spCumulative_card hε k hw)
    exact Finset.disjoint_left.mp (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hwj hwC
  exact ⟨h1, h2, by
    rw [spDecide_eq_true_iff]
    simp only [hε, not_false_eq_true, true_and]
    exact h2.symm⟩

/-- Soundness of the computable Sardinas–Patterson test without pre-supplying `[] ∉ C`. -/
theorem isUniquelyDecodable_of_spDecide {A : Type*} [DecidableEq A] {C : Finset (List A)}
    (h : spDecideUniquelyDecodable C = true) :
    _root_.InformationTheory.IsUniquelyDecodable (C : Set (List A)) :=
  let ⟨hε, _⟩ := (spDecide_eq_true_iff C).mp h
  (sardinasPatterson_uniquelyDecodable_iff hε).2.2.mp h

/-- Unconditional equivalence between `spDecideUniquelyDecodable C = true` and unique
decodability of `C` (with `[] ∉ C` enforced directly by the decision check). -/
theorem spDecideUniquelyDecodable_eq_true_iff {A : Type*} [DecidableEq A] (C : Finset (List A)) :
    spDecideUniquelyDecodable C = true ↔
      _root_.InformationTheory.IsUniquelyDecodable (C : Set (List A)) := by
  refine ⟨isUniquelyDecodable_of_spDecide, fun hud ↦ ?_⟩
  have hε : [] ∉ C := fun hmem ↦ by
    have heq := hud [[]] [[], []]
      (fun _ hc ↦ (List.mem_singleton.mp hc).symm ▸ hmem)
      (fun _ hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hmem
        · exact (List.mem_singleton.mp hc).symm ▸ hmem)
      rfl
    simp at heq
  exact (sardinasPatterson_uniquelyDecodable_iff hε).2.2.mpr hud

/-- McMillan's inequality deduced directly from the bounded Sardinas–Patterson test. -/
theorem sardinasPatterson_mcmillan_le_one {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    [DecidableEq A] {c : X → List A} (hinj : Function.Injective c)
    (hsp : spDecideUniquelyDecodable (Finset.univ.image c) = true) :
    ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length ≤ 1 := by
  have hud := isUniquelyDecodable_of_spDecide hsp
  exact _root_.InformationTheory.IsUniquelyDecodableCode.sum_one_div_card_pow_length_le_one
    (c := c) ⟨hinj, by convert hud using 1; ext w; simp⟩

private theorem sardinasPatterson_witnesses :
    (let C₁ : Finset (List Bool) := {[false], [false, true], [true, true]};
      spDecideUniquelyDecodable C₁ = true ∧
      _root_.InformationTheory.IsUniquelyDecodable (C₁ : Set (List Bool)) ∧
      ¬ _root_.InformationTheory.IsPrefixFree (C₁ : Set (List Bool)) ∧
      ∑ w ∈ C₁, (1 / (Fintype.card Bool : ℝ)) ^ w.length ≤ 1) ∧
    (let C₂ : Finset (List Bool) := {[false], [false, true], [true, false]};
      [false] ∈ spDangling C₂ 1 ∧ [false] ∈ C₂ ∧
      spDecideUniquelyDecodable C₂ = false ∧
      ¬ _root_.InformationTheory.IsUniquelyDecodable (C₂ : Set (List Bool)) ∧
      [[false], [true, false]].flatten = [[false, true], [false]].flatten) := by
  refine ⟨?_, ?_⟩
  · dsimp only; set C₁ : Finset (List Bool) := {[false], [false, true], [true, true]}
    have hsp₁ : spDecideUniquelyDecodable C₁ = true := by decide
    have hud₁ := (sardinasPatterson_uniquelyDecodable_iff (by decide : [] ∉ C₁)).2.2.mp hsp₁
    refine ⟨hsp₁, hud₁, fun hpf ↦ ?_, hud₁.finsetSum_one_div_card_pow_length_le_one⟩
    have := hpf [false] (by simp [C₁]) [false, true] (by simp [C₁]) ⟨[true], rfl⟩; simp at this
  · dsimp only; set C₂ : Finset (List Bool) := {[false], [false, true], [true, false]}
    have hf1 : [false] ∈ spDangling C₂ 1 := by decide
    have hfC₂ : [false] ∈ C₂ := by decide
    have hsp₂ : spDecideUniquelyDecodable C₂ = false := by decide
    have hnot : ¬ _root_.InformationTheory.IsUniquelyDecodable (C₂ : Set (List Bool)) := fun hud ↦
      Finset.disjoint_left.mp
        ((sardinasPatterson_uniquelyDecodable_iff (by decide : [] ∉ C₂)).1.mp hud 1) hf1 hfC₂
    exact ⟨hf1, hfC₂, hsp₂, hnot, rfl⟩

end SardinasPatterson

/-! ## Section 2: Elias γ and δ Universal Prefix Codes and Asymptotic Optimality -/

section EliasGammaDelta

/-- Elias δ universal prefix code indexed by positive integers `ℕ+`. -/
@[expose] def eliasDeltaPNat (n : ℕ+) : List Bool :=
  PaperLib.InformationTheory.eliasDelta (n.1 - 1)

/-- Definitional unfolding of `eliasDeltaPNat`. -/
lemma eliasDeltaPNat_def (n : ℕ+) :
    eliasDeltaPNat n = PaperLib.InformationTheory.eliasDelta (n.1 - 1) := rfl

/-- Stream prefix decoder for `eliasDeltaPNat`. -/
@[expose] def eliasDeltaPNatDecode (bs : List Bool) : Option (ℕ+ × List Bool) :=
  (PaperLib.InformationTheory.decodeEliasDeltaPrefix bs).map fun p ↦
    (⟨p.1 + 1, Nat.succ_pos _⟩, p.2)

/-- Definitional unfolding of `eliasDeltaPNatDecode`. -/
lemma eliasDeltaPNatDecode_def (bs : List Bool) :
    eliasDeltaPNatDecode bs =
      (PaperLib.InformationTheory.decodeEliasDeltaPrefix bs).map fun p ↦
        (⟨p.1 + 1, Nat.succ_pos _⟩, p.2) := rfl

/-- Exact stream-prefix decoding round-trip for `eliasDeltaPNat`. -/
@[simp] theorem eliasDeltaPNatDecode_append (n : ℕ+) (rest : List Bool) :
    eliasDeltaPNatDecode (eliasDeltaPNat n ++ rest) = some (n, rest) := by
  simp only [eliasDeltaPNatDecode, eliasDeltaPNat,
    PaperLib.InformationTheory.decodeEliasDeltaPrefix_append, Option.map_some, Option.some.injEq]
  exact Prod.ext (Subtype.ext (Nat.sub_add_cancel n.2)) rfl

/-- `eliasDeltaPNat` is an injective prefix-free binary code on `ℕ+`. -/
theorem isPrefixFreeCode_eliasDeltaPNat :
    _root_.InformationTheory.IsPrefixFreeCode eliasDeltaPNat :=
  _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨r, hr⟩ ↦ by
    have h1 := eliasDeltaPNatDecode_append i r
    have h2 := eliasDeltaPNatDecode_append j []
    rw [hr] at h1; rw [List.append_nil] at h2
    exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1

/-- Exact codeword length of `eliasDeltaPNat n`: `⌊log₂ n⌋ + 2 ⌊log₂(⌊log₂ n⌋ + 1)⌋ + 1`. -/
theorem eliasDeltaPNat_length (n : ℕ+) :
    (eliasDeltaPNat n).length = Nat.log 2 n.1 + 2 * Nat.log 2 (Nat.log 2 n.1 + 1) + 1 := by
  rw [eliasDeltaPNat, PaperLib.InformationTheory.length_eliasDelta, Nat.sub_add_cancel n.2,
    Nat.log2_eq_log_two, Nat.log2_eq_log_two]

private lemma finset_kraft_of_prefixFree {ι : Type*} {c : ι → List Bool}
    (hc : _root_.InformationTheory.IsPrefixFreeCode c) (s : Finset ι) :
    ∑ i ∈ s, (1 / 2 : ℝ) ^ (c i).length ≤ 1 := by
  have hsub : _root_.InformationTheory.IsPrefixFreeCode (fun x : s ↦ c x.1) :=
    _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun x y hp ↦
      Subtype.ext (_root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc x.1 y.1 hp)
  have hK := hsub.sum_one_div_card_pow_length_le_one
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hK
  exact (Finset.sum_coe_sort s fun i ↦ (1 / 2 : ℝ) ^ (c i).length).symm.trans_le hK

private lemma real_log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y :=
    (Real.log_le_sub_one_of_pos hs).trans (by linarith)
  have h2 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    conv_lhs => rw [← Real.sq_sqrt hy.le, Real.log_pow]
    ring
  linarith

/-- Universal `1 + o(1)` asymptotic optimality of Elias δ: `|δ(n)| / log₂(n) → 1` as `n → ∞`. -/
theorem tendsto_eliasDeltaPNat_length_div_logb :
    Tendsto (fun n : ℕ ↦ ((eliasDeltaPNat ⟨n + 2, by omega⟩).length : ℝ) / Real.logb 2 (n + 2 : ℝ))
      atTop (𝓝 1) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Step 1: Establish `log₂(n + 2) → ∞` and show the upper-envelope error tends to `0`.
  have hlogb_tend : Tendsto (fun n : ℕ ↦ Real.logb 2 (n + 2 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp h1
    simpa [Real.logb] using h2.atTop_div_const hlog2_pos
  have hupper : Tendsto (fun n : ℕ ↦
      1 + (4 / Real.log 2 * Real.sqrt (Real.logb 2 (n + 2 : ℝ) + 2) + 3) /
        Real.logb 2 (n + 2 : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ (4 / Real.log 2 * Real.sqrt (x + 2) + 3) / x) atTop (𝓝 0) := by
      have hterm1 : Tendsto (fun x : ℝ ↦ Real.sqrt (x + 2) / x) atTop (𝓝 0) := by
        refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun x hx ↦ by positivity⟩)
          (eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩)
          (((tendsto_const_nhds (x := Real.sqrt 2)).div_atTop
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
            |>.congr' (eventually_atTop.mpr ⟨1, fun x _ ↦ by
              rw [← Real.sqrt_eq_rpow]⟩))
                : Tendsto (fun x : ℝ ↦ Real.sqrt 2 / Real.sqrt x) atTop (𝓝 0))
        have hx0 : 0 < x := by linarith
        have hsq : Real.sqrt (x + 2) ≤ Real.sqrt (2 * x) :=
          Real.sqrt_le_sqrt (by linarith)
        calc Real.sqrt (x + 2) / x ≤ Real.sqrt (2 * x) / x :=
              div_le_div_of_nonneg_right hsq hx0.le
          _ = Real.sqrt 2 / Real.sqrt x := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
                div_eq_div_iff hx0.ne' (Real.sqrt_pos.mpr hx0).ne',
                mul_assoc, Real.mul_self_sqrt hx0.le]
      have hterm2 : Tendsto (fun x : ℝ ↦ (3 : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [add_div, mul_div_assoc] using (hterm1.const_mul (4 / Real.log 2)).add hterm2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.comp hlogb_tend)
  -- Step 2: Squeeze `|δ(n + 2)| / log₂(n + 2)` between `1` and the `1 + o(1)` envelope.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
  · have hLpos : 0 < Real.logb 2 (n + 2 : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n + 2))
    rw [le_div_iff₀ hLpos, one_mul, eliasDeltaPNat_length ⟨n + 2, by omega⟩]
    have hlt : (n + 2 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
    have hlog_lt : Real.logb 2 (n + 2 : ℝ) < (Nat.log 2 (n + 2) : ℝ) + 1 := by
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_add, Nat.cast_one] at this
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Nat.log 2 (n + 2) + 1))]
  · have hLpos : 0 < Real.logb 2 (n + 2 : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n + 2))
    have hlen : ((eliasDeltaPNat ⟨n + 2, by omega⟩).length : ℝ) ≤
        Real.logb 2 (n + 2 : ℝ) + 2 * Real.logb 2 (Real.logb 2 (n + 2 : ℝ) + 2) + 3 := by
      have hle := PaperLib.InformationTheory.length_eliasDelta_le_real (n + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hle
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hle
      rw [eliasDeltaPNat_def ⟨n + 2, by omega⟩]
      simpa [Nat.add_sub_cancel] using hle
    have hlog_bd : Real.logb 2 (Real.logb 2 (n + 2 : ℝ) + 2) ≤
        2 / Real.log 2 * Real.sqrt (Real.logb 2 (n + 2 : ℝ) + 2) := by
      rw [Real.logb, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (real_log_le_two_sqrt (by linarith : 0 < Real.logb 2 (n + 2 : ℝ) + 2)) hlog2_pos.le
    have hmul : 2 * (2 / Real.log 2 * Real.sqrt (Real.logb 2 (n + 2 : ℝ) + 2)) =
        4 / Real.log 2 * Real.sqrt (Real.logb 2 (n + 2 : ℝ) + 2) := by ring
    rw [div_le_iff₀ hLpos, add_mul, one_mul, div_mul_cancel₀ _ hLpos.ne']
    linarith

/-- **Elias γ and δ Universal Prefix Codes**: prefix-freeness, stream round-trip decoding, exact
lengths, finite Kraft inequalities, universal `1 + o(1)` asymptotic optimality of Elias δ, and
concrete comparison values. -/
theorem eliasGammaDelta_universalPrefix_asymptotic :
    _root_.InformationTheory.IsPrefixFreeCode _root_.InformationTheory.eliasGamma ∧
    _root_.InformationTheory.IsPrefixFreeCode eliasDeltaPNat ∧
    (∀ (n : ℕ+) (rest : List Bool),
      _root_.InformationTheory.eliasGammaDecode (_root_.InformationTheory.eliasGamma n ++ rest) =
        some (n, rest) ∧
      eliasDeltaPNatDecode (eliasDeltaPNat n ++ rest) = some (n, rest)) ∧
    (∀ n : ℕ+,
      (_root_.InformationTheory.eliasGamma n).length = 1 + 2 * Nat.log 2 n.1 ∧
      (eliasDeltaPNat n).length = Nat.log 2 n.1 + 2 * Nat.log 2 (Nat.log 2 n.1 + 1) + 1) ∧
    (∀ s : Finset ℕ+,
      ∑ n ∈ s, (1 / 2 : ℝ) ^ (_root_.InformationTheory.eliasGamma n).length ≤ 1 ∧
      ∑ n ∈ s, (1 / 2 : ℝ) ^ (eliasDeltaPNat n).length ≤ 1) ∧
    Tendsto (fun n : ℕ ↦ ((eliasDeltaPNat ⟨n + 2, by omega⟩).length : ℝ) / Real.logb 2 (n + 2 : ℝ))
      atTop (𝓝 1) ∧
    ((_root_.InformationTheory.eliasGamma 1).length = 1 ∧ (eliasDeltaPNat 1).length = 1 ∧
      (eliasDeltaPNat ⟨32, by omega⟩).length = 10 ∧
      (_root_.InformationTheory.eliasGamma ⟨32, by omega⟩).length = 11) := by
  refine ⟨_root_.InformationTheory.isPrefixFreeCode_eliasGamma, isPrefixFreeCode_eliasDeltaPNat,
    fun n rest ↦ ⟨_root_.InformationTheory.eliasGammaDecode_eliasGamma_append n rest,
      eliasDeltaPNatDecode_append n rest⟩,
    fun n ↦ ⟨_root_.InformationTheory.eliasGamma_length n, eliasDeltaPNat_length n⟩,
    fun s ↦ ⟨finset_kraft_of_prefixFree _root_.InformationTheory.isPrefixFreeCode_eliasGamma s,
      finset_kraft_of_prefixFree isPrefixFreeCode_eliasDeltaPNat s⟩,
    tendsto_eliasDeltaPNat_length_div_logb, ?_⟩
  refine ⟨by rw [_root_.InformationTheory.eliasGamma_length]; decide,
    by rw [eliasDeltaPNat_length]; decide,
    by rw [eliasDeltaPNat_length ⟨32, by omega⟩]; decide,
    by rw [_root_.InformationTheory.eliasGamma_length ⟨32, by omega⟩]; decide⟩

end EliasGammaDelta

/-! ## Section 3: Golomb–Rice Prefix Bijection and Geometric Source Expected Length -/

section GolombRice

private def fixedBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => fixedBits w (x / 2) ++ [decide (x % 2 = 1)]

private lemma fixedBits_length (w x : ℕ) : (fixedBits w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [fixedBits, ih]

private lemma fixedBits_eq_rec (w x : ℕ) :
    fixedBits w x =
      Nat.rec (motive := fun _ ↦ ℕ → List Bool) (fun _ ↦ [])
        (fun _ ih y ↦ ih (y / 2) ++ [decide (y % 2 = 1)]) w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [fixedBits, ih]

private def decodeFixedBitsAux : ℕ → ℕ → List Bool → Option (ℕ × List Bool)
  | 0, acc, bs => some (acc, bs)
  | _ + 1, _, [] => none
  | w + 1, acc, b :: bs => decodeFixedBitsAux w (2 * acc + if b then 1 else 0) bs

private lemma decodeFixedBitsAux_eq_rec (w acc : ℕ) (bs : List Bool) :
    decodeFixedBitsAux w acc bs =
      Nat.rec (motive := fun _ ↦ ℕ → List Bool → Option (ℕ × List Bool))
        (fun a l ↦ some (a, l))
        (fun _ ih a l ↦
          List.casesOn l none fun bit rest ↦ ih (2 * a + if bit then 1 else 0) rest) w acc bs := by
  induction w generalizing acc bs with
  | zero => rfl
  | succ w ih => cases bs <;> simp [decodeFixedBitsAux, ih]

private lemma decodeFixedBitsAux_add (w₁ w₂ acc : ℕ) (bs : List Bool) :
    decodeFixedBitsAux (w₁ + w₂) acc bs =
      (decodeFixedBitsAux w₁ acc bs).bind fun p ↦ decodeFixedBitsAux w₂ p.1 p.2 := by
  induction w₁ generalizing acc bs with
  | zero => simp [decodeFixedBitsAux]
  | succ w₁ ih =>
    cases bs with
    | nil => simp [Nat.succ_add, decodeFixedBitsAux]
    | cons b bs =>
      simpa [Nat.succ_add, decodeFixedBitsAux] using ih (2 * acc + if b then 1 else 0) bs

private lemma decodeFixedBitsAux_append (w x acc : ℕ) (rest : List Bool) (hx : x < 2 ^ w) :
    decodeFixedBitsAux w acc (fixedBits w x ++ rest) = some (acc * 2 ^ w + x, rest) := by
  induction w generalizing x acc rest with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [fixedBits, decodeFixedBitsAux]
  | succ w ih =>
    rw [fixedBits, List.append_assoc, List.singleton_append, decodeFixedBitsAux_add w 1,
      ih (x / 2) acc _ (by rw [Nat.pow_succ] at hx; omega)]
    simp only [Option.bind_some, decodeFixedBitsAux, Option.some.injEq, Prod.mk.injEq, and_true]
    have hbit : (if decide (x % 2 = 1) then 1 else 0) = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [hbit, Nat.pow_succ, ← mul_assoc]; omega

private def unaryEncode (q : ℕ) : List Bool := List.replicate q false ++ [true]

private def unaryDecodeAux (q : ℕ) : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: bs => some (q, bs)
  | false :: bs => unaryDecodeAux (q + 1) bs

private lemma unaryDecodeAux_eq_rec (bs : List Bool) (q : ℕ) :
    unaryDecodeAux q bs =
      List.rec (motive := fun _ ↦ ℕ → Option (ℕ × List Bool)) (fun _ ↦ none)
        (fun bit rest ih acc ↦ if bit then some (acc, rest) else ih (acc + 1)) bs q := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [unaryDecodeAux, ih]

private lemma unaryDecodeAux_append (a q : ℕ) (rest : List Bool) :
    unaryDecodeAux a (unaryEncode q ++ rest) = some (a + q, rest) := by
  induction q generalizing a with
  | zero => simp [unaryEncode, unaryDecodeAux]
  | succ q ih =>
    simp only [unaryEncode, List.replicate_succ, List.cons_append, unaryDecodeAux]
    have ih' := ih (a + 1); simp only [unaryEncode] at ih'
    rw [ih']; congr 2; omega

private lemma two_pow_clog_two_lt_two_mul {m : ℕ} (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m < 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have h1 : 1 < m := by omega
    have hb : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by omega) h1
    have hpred := Nat.pow_pred_clog_lt_self 2 h1
    rw [Nat.pred_eq_sub_one] at hpred
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, Nat.pow_succ]
      ring
    omega

private lemma clog_two_pos_of_sub_ne_zero {m : ℕ} (hm : 1 ≤ m)
    (hc : 2 ^ Nat.clog 2 m - m ≠ 0) : 1 ≤ Nat.clog 2 m := by
  by_contra h0; push Not at h0
  have hb0 : Nat.clog 2 m = 0 := by omega
  have : 2 ^ Nat.clog 2 m = 1 := by simp [hb0]
  omega

/-- Truncated binary encoding of remainder `r < m` with bit-width `b = Nat.clog 2 m`. -/
@[expose] def golombTruncBin (m r : ℕ) : List Bool :=
  let b := Nat.clog 2 m
  let c := 2 ^ b - m
  let bits : ℕ → ℕ → List Bool :=
    Nat.rec (fun _ ↦ []) fun _ ih x ↦ ih (x / 2) ++ [decide (x % 2 = 1)]
  if r < c then bits (b - 1) r else bits b (r + c)

/-- Definitional unfolding of `golombTruncBin`. -/
lemma golombTruncBin_def (m r : ℕ) :
    golombTruncBin m r =
      let b := Nat.clog 2 m
      let c := 2 ^ b - m
      let bits : ℕ → ℕ → List Bool :=
        Nat.rec (fun _ ↦ []) fun _ ih x ↦ ih (x / 2) ++ [decide (x % 2 = 1)]
      if r < c then bits (b - 1) r else bits b (r + c) := rfl

/-- Exact codeword length of the truncated binary encoding `golombTruncBin m r`. -/
lemma golombTruncBin_length (m r : ℕ) :
    (golombTruncBin m r).length =
      if r < 2 ^ Nat.clog 2 m - m then Nat.clog 2 m - 1 else Nat.clog 2 m := by
  dsimp only [golombTruncBin]; rw [← fixedBits_eq_rec, ← fixedBits_eq_rec]
  split_ifs <;> simp [fixedBits_length]

/-- Stream prefix decoder for `golombTruncBin m`. -/
@[expose] def golombTruncBinDecode (m : ℕ) (bs : List Bool) : Option (ℕ × List Bool) :=
  let b := Nat.clog 2 m
  let c := 2 ^ b - m
  let dec : ℕ → ℕ → List Bool → Option (ℕ × List Bool) :=
    Nat.rec (fun acc l ↦ some (acc, l)) fun _ ih acc l ↦
      List.casesOn l none fun bit rest ↦ ih (2 * acc + if bit then 1 else 0) rest
  if c = 0 then dec b 0 bs
  else match dec (b - 1) 0 bs with
    | none => none
    | some (v, rest) =>
      if v < c then some (v, rest)
      else match rest with
        | [] => none
        | bit :: rest' => some (2 * v + (if bit then 1 else 0) - c, rest')

/-- Definitional unfolding of `golombTruncBinDecode`. -/
lemma golombTruncBinDecode_def (m : ℕ) (bs : List Bool) :
    golombTruncBinDecode m bs =
      let b := Nat.clog 2 m
      let c := 2 ^ b - m
      let dec : ℕ → ℕ → List Bool → Option (ℕ × List Bool) :=
        Nat.rec (fun acc l ↦ some (acc, l)) fun _ ih acc l ↦
          List.casesOn l none fun bit rest ↦ ih (2 * acc + if bit then 1 else 0) rest
      if c = 0 then dec b 0 bs
      else match dec (b - 1) 0 bs with
        | none => none
        | some (v, rest) =>
          if v < c then some (v, rest)
          else match rest with
            | [] => none
            | bit :: rest' => some (2 * v + (if bit then 1 else 0) - c, rest') := rfl

/-- Exact stream-prefix decoding round-trip for the truncated binary code `golombTruncBin m`. -/
lemma golombTruncBinDecode_append {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) (rest : List Bool) :
    golombTruncBinDecode m (golombTruncBin m r ++ rest) = some (r, rest) := by
  set b := Nat.clog 2 m; set c := 2 ^ b - m
  have hle : m ≤ 2 ^ b := Nat.le_pow_clog (by omega) m
  have hlt2 : 2 ^ b < 2 * m := two_pow_clog_two_lt_two_mul hm
  dsimp only [golombTruncBinDecode, golombTruncBin]
  rw [← fixedBits_eq_rec, ← fixedBits_eq_rec, ← decodeFixedBitsAux_eq_rec,
    ← decodeFixedBitsAux_eq_rec]
  by_cases hc0 : c = 0
  · have hc0' : 2 ^ Nat.clog 2 m - m = 0 := hc0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ r < c)), hc0', add_zero]
    simpa using decodeFixedBitsAux_append b r 0 rest (by omega)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc0)]
    have hb1 : 1 ≤ b := clog_two_pos_of_sub_ne_zero hm hc0
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]
      ring
    by_cases hrc : r < c
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrc h),
        decodeFixedBitsAux_append (b - 1) r 0 rest (by omega), zero_mul, zero_add]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrc h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc)]
      have hfb : fixedBits b (r + c) =
          fixedBits (b - 1) ((r + c) / 2) ++ [decide ((r + c) % 2 = 1)] := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, fixedBits]
      rw [hfb, List.append_assoc, List.singleton_append,
        decodeFixedBitsAux_append (b - 1) ((r + c) / 2) 0 _ (by omega), zero_mul, zero_add]
      dsimp only
      have hge : ¬ (r + c) / 2 < c := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hge)]
      have hbit : (if decide ((r + c) % 2 = 1) then 1 else 0) = (r + c) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (r + c) with h | h <;> simp [h]
      simp only [hbit, Option.some.injEq, Prod.mk.injEq, and_true]
      have hb_eq : Nat.clog 2 m = b := rfl
      rw [hb_eq]; omega

/-- Golomb prefix code with parameter `m ≥ 1` (specializing to Rice code at `m = 2 ^ k`). -/
@[expose] def golombEncode (m n : ℕ) : List Bool :=
  List.replicate (n / m) false ++ [true] ++ golombTruncBin m (n % m)

/-- Definitional unfolding of `golombEncode`. -/
lemma golombEncode_def (m n : ℕ) :
    golombEncode m n = List.replicate (n / m) false ++ [true] ++ golombTruncBin m (n % m) := rfl

/-- Stream prefix decoder for `golombEncode m`. -/
@[expose] def golombDecode (m : ℕ) (bs : List Bool) : Option (ℕ × List Bool) :=
  let unaryDec : List Bool → ℕ → Option (ℕ × List Bool) :=
    List.rec (fun _ ↦ none) fun bit rest ih q ↦
      if bit then some (q, rest) else ih (q + 1)
  match unaryDec bs 0 with
  | none => none
  | some (q, rest) => (golombTruncBinDecode m rest).map fun p ↦ (q * m + p.1, p.2)

/-- Definitional unfolding of `golombDecode`. -/
lemma golombDecode_def (m : ℕ) (bs : List Bool) :
    golombDecode m bs =
      let unaryDec : List Bool → ℕ → Option (ℕ × List Bool) :=
        List.rec (fun _ ↦ none) fun bit rest ih q ↦
          if bit then some (q, rest) else ih (q + 1)
      match unaryDec bs 0 with
      | none => none
      | some (q, rest) => (golombTruncBinDecode m rest).map fun p ↦ (q * m + p.1, p.2) := rfl

/-- Decoding an empty bitstream with `golombDecode m` returns `none`. -/
@[simp] lemma golombDecode_nil (m : ℕ) : golombDecode m [] = none := rfl

/-- Exact stream-prefix decoding round-trip for `golombEncode m` (`1 ≤ m`). -/
theorem golombDecode_append {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (rest : List Bool) :
    golombDecode m (golombEncode m n ++ rest) = some (n, rest) := by
  dsimp only [golombDecode, golombEncode]
  rw [← unaryDecodeAux_eq_rec, show List.replicate (n / m) false ++ [true] = unaryEncode (n / m)
    from rfl, List.append_assoc, unaryDecodeAux_append, zero_add]
  simp only [golombTruncBinDecode_append hm (Nat.mod_lt n hm), Option.map_some, Option.some.injEq,
    Prod.mk.injEq, and_true]
  linarith [Nat.div_add_mod n m]

/-- `golombEncode m` is an injective prefix-free binary code for every `m ≥ 1`. -/
theorem isPrefixFreeCode_golombEncode {m : ℕ} (hm : 1 ≤ m) :
    _root_.InformationTheory.IsPrefixFreeCode (golombEncode m) :=
  _root_.InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨r, hr⟩ ↦ by
    have h1 := golombDecode_append hm i r
    have h2 := golombDecode_append hm j []
    rw [hr] at h1; rw [List.append_nil] at h2
    exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1

/-- Finite Kraft sum equality `∑ r : Fin m, 2^(-|golombTruncBin m r|) = 1` for truncated binary
coding of `m ≥ 1` symbols. -/
lemma truncBin_kraft_sum {m : ℕ} (hm : 1 ≤ m) :
    ∑ r : Fin m, (1 / 2 : ℝ) ^ (golombTruncBin m r.val).length = 1 := by
  set b := Nat.clog 2 m; set c := 2 ^ b - m
  have hle : m ≤ 2 ^ b := Nat.le_pow_clog (by omega) m
  have hlt2 : 2 ^ b < 2 * m := two_pow_clog_two_lt_two_mul hm
  have hcm : c < m := by omega
  have hlen : ∀ r : Fin m, (golombTruncBin m r.val).length = if r.val < c then b - 1 else b :=
    fun r ↦ golombTruncBin_length m r.val
  simp_rw [hlen]
  by_cases hc0 : c = 0
  · have hm_eq : m = 2 ^ b := by omega
    simp only [hc0, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm_eq, Nat.cast_pow, Nat.cast_ofNat]
    rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  · have hb1 : 1 ≤ b := clog_two_pos_of_sub_ne_zero hm hc0
    have hpow : (1 / 2 : ℝ) ^ (b - 1) = 2 * (1 / 2 : ℝ) ^ b := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      ring
    -- Step 1: Partition `Fin m` into short words (`r < c`, length `b - 1`) and long words.
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (1 / 2 : ℝ) ^ if r < c then b - 1 else b)]
    have hsplit : Finset.range m = Finset.range c ∪ Finset.Ico c m := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have h1 : ∑ r ∈ Finset.range c, (1 / 2 : ℝ) ^ (if r < c then b - 1 else b) =
        (c : ℝ) * (2 * (1 / 2 : ℝ) ^ b) := by
      rw [Finset.sum_congr rfl fun r hr ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hr) h), hpow],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ r ∈ Finset.Ico c m, (1 / 2 : ℝ) ^ (if r < c then b - 1 else b) =
        ((m - c : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b := by
      rw [Finset.sum_congr rfl fun r hr ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (Finset.mem_Ico.mp hr).1))],
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    -- Step 2: Combine `2c + (m - c) = 2 ^ b` to conclude the sum equals `1`.
    rw [h1, h2]
    have hmc : (c : ℝ) * 2 + ((m - c : ℕ) : ℝ) = (2 : ℝ) ^ b := by
      have : c * 2 + (m - c) = 2 ^ b := by omega
      exact_mod_cast this
    calc (c : ℝ) * (2 * (1 / 2 : ℝ) ^ b) + ((m - c : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b
        = ((c : ℝ) * 2 + ((m - c : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ b := by ring
      _ = (2 : ℝ) ^ b * (1 / 2 : ℝ) ^ b := by rw [hmc]
      _ = 1 := by rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]

private lemma mul_add_fin_div {m : ℕ} (hm : 1 ≤ m) (q : ℕ) (r : Fin m) :
    (q * m + r.val) / m = q := by
  rw [Nat.mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero]

private lemma mul_add_fin_mod {m : ℕ} (q : ℕ) (r : Fin m) :
    (q * m + r.val) % m = r.val := by
  rw [Nat.mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

private def divModEquiv {m : ℕ} (hm : 1 ≤ m) : ℕ × Fin m ≃ ℕ where
  toFun p := p.1 * m + p.2.val
  invFun n := (n / m, ⟨n % m, Nat.mod_lt n hm⟩)
  left_inv := fun ⟨q, ⟨r, hr⟩⟩ ↦ by
    ext
    · exact mul_add_fin_div hm q ⟨r, hr⟩
    · exact mul_add_fin_mod q ⟨r, hr⟩
  right_inv n := by dsimp only; linarith [Nat.div_add_mod n m]

/-- Complete Kraft sum for Golomb code: `∑' n : ℕ, (1/2) ^ (golombEncode m n).length = 1`. -/
theorem golombEncode_kraft_tsum {m : ℕ} (hm : 1 ≤ m) :
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (golombEncode m n).length = 1 := by
  let f : ℕ × Fin m → ℝ := fun p ↦ (1 / 2 : ℝ) ^ (golombEncode m (divModEquiv hm p)).length
  have hf_eq : ∀ p : ℕ × Fin m,
      f p = (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (golombTruncBin m p.2.val).length :=
        fun ⟨q, r⟩ ↦ by
    simp only [f, divModEquiv, Equiv.coe_fn_mk, golombEncode, mul_add_fin_div hm q r,
      mul_add_fin_mod q r, List.length_append, List.length_replicate, List.length_singleton,
      pow_add]
  have hsum_q : ∀ q : ℕ, ∑ r : Fin m, f (q, r) = (1 / 2 : ℝ) ^ (q + 1) := fun q ↦ by
    simp_rw [hf_eq, ← Finset.mul_sum, truncBin_kraft_sum hm, mul_one]
  have hgeom : Summable fun q : ℕ ↦ (1 / 2 : ℝ) ^ (q + 1) := by
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (1 / 2 : ℝ)
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
      ((summable_prod_of_nonneg (f := fun p : ℕ × Fin m ↦ (1 / 2 : ℝ) ^ (p.1 + 1))
        (fun _ ↦ by positivity)).mpr ?_)
    · rw [hf_eq]; exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))
    · exact ⟨fun _ ↦ hasSum_fintype _ |>.summable, by
        simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul] using hgeom.mul_left (m : ℝ)⟩
  rw [← (divModEquiv hm).tsum_eq, hf_sum.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  simp_rw [tsum_fintype, hsum_q, pow_succ', tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

/-- Exact Rice codeword length at `m = 2 ^ k`: `n / 2 ^ k + 1 + k`. -/
theorem riceEncode_length (k n : ℕ) : (golombEncode (2 ^ k) n).length = n / 2 ^ k + 1 + k := by
  have hclog : Nat.clog 2 (2 ^ k) = k := Nat.clog_pow 2 k (by omega)
  simp [golombEncode, golombTruncBin_length, hclog]; omega

private lemma golombTruncBin_length_eq {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    (golombTruncBin m r).length =
      Nat.log 2 m + if r < 2 ^ (Nat.log 2 m + 1) - m then 0 else 1 := by
  set l := Nat.log 2 m
  have hlo : 2 ^ l ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hhi : m < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega) m
  rw [golombTruncBin_length]
  by_cases heq : m = 2 ^ l
  · have hclog : Nat.clog 2 m = l := by rw [heq]; exact Nat.clog_pow 2 l (by omega)
    have ht : 2 ^ (l + 1) - m = m := by rw [heq, Nat.pow_succ]; omega
    rw [hclog, ht, heq, Nat.sub_self, ite_eq_left_iff.mpr (fun h ↦ absurd hr (heq ▸ h)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt_zero _)), add_zero]
  · have hclog : Nat.clog 2 m = l + 1 := by
      refine le_antisymm ((Nat.clog_le_iff_le_pow (by omega)).mpr hhi.le) ?_
      by_contra hlt
      exact heq (le_antisymm ((Nat.clog_le_iff_le_pow (by omega)).mp (by omega)) hlo)
    rw [hclog, Nat.add_sub_cancel]; split_ifs <;> omega

/-- Exact codeword length of `golombEncode m n` expressed via `Nat.log 2 m`. -/
theorem golombEncode_length_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (golombEncode m n).length =
      n / m + (Nat.log 2 m + 1) + if n % m < 2 ^ (Nat.log 2 m + 1) - m then 0 else 1 := by
  simp [golombEncode, golombTruncBin_length_eq hm (Nat.mod_lt n hm)]; omega

private lemma golomb_geom_block_sum (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (q : ℕ) :
    ∑ r : Fin m, (1 - p) * p ^ (q * m + r.val) * ((golombEncode m (q * m + r.val)).length : ℝ) =
      (1 - p ^ m) * ((q : ℝ) * (p ^ m) ^ q) +
        ((1 - p ^ m) * ((Nat.log 2 m + 1 : ℕ) : ℝ) +
          (p ^ (2 ^ (Nat.log 2 m + 1) - m) - p ^ m)) * (p ^ m) ^ q := by
  set l := Nat.log 2 m
  set t := 2 ^ (l + 1) - m
  have hlo : 2 ^ l ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hhi : m < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have htm : t ≤ m := by dsimp only [t]; rw [Nat.pow_succ] at hhi ⊢; omega
  have hgeom_m : (1 - p) * ∑ r ∈ Finset.range m, p ^ r = 1 - p ^ m := by
    have := geom_sum_mul_neg p m; linarith
  have hgeom_t : (1 - p) * ∑ r ∈ Finset.range t, p ^ r = 1 - p ^ t := by
    have := geom_sum_mul_neg p t; linarith
  have hterm : ∀ r : Fin m,
      (1 - p) * p ^ (q * m + r.val) * ((golombEncode m (q * m + r.val)).length : ℝ) =
        (p ^ m) ^ q * (((q : ℝ) + ((l + 1 : ℕ) : ℝ)) * ((1 - p) * p ^ r.val) +
          if r.val < t then (0 : ℝ) else (1 - p) * p ^ r.val) := fun r ↦ by
    rw [golombEncode_length_eq hm, mul_add_fin_div hm q r, mul_add_fin_mod q r,
      pow_add, mul_comm q m, pow_mul]
    dsimp only [l, t]
    split_ifs <;> push_cast <;> ring
  have hsplit : ∑ r : Fin m,
      (1 - p) * p ^ (q * m + r.val) * ((golombEncode m (q * m + r.val)).length : ℝ) =
      (p ^ m) ^ q * (((q : ℝ) + ((l + 1 : ℕ) : ℝ)) * ((1 - p) * ∑ r ∈ Finset.range m, p ^ r) +
        ((1 - p) * ∑ r ∈ Finset.range m, p ^ r -
          (1 - p) * ∑ r ∈ Finset.range t, p ^ r)) := by
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun r ↦ p ^ r)]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r < t then (0 : ℝ) else (1 - p) * p ^ r),
      ← Finset.sum_range_add_sum_Ico (fun r ↦ p ^ r) htm,
      ← Finset.sum_range_add_sum_Ico (fun r ↦ if r < t then (0 : ℝ) else (1 - p) * p ^ r) htm]
    have h0 : ∑ r ∈ Finset.range t, (if r < t then (0 : ℝ) else (1 - p) * p ^ r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [Finset.mem_range.mp hr]
    have h1 : ∑ r ∈ Finset.Ico t m, (if r < t then (0 : ℝ) else (1 - p) * p ^ r) =
        (1 - p) * ∑ r ∈ Finset.Ico t m, p ^ r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hr).1]
    rw [h0, zero_add, h1]; ring
  rw [hsplit, hgeom_m, hgeom_t]; ring

private lemma golomb_geom_summable_eq (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Summable (fun n : ℕ ↦ (1 - p) * p ^ n * ((golombEncode m n).length : ℝ)) ∧
      ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) =
        ((Nat.log 2 m + 1 : ℕ) : ℝ) + p ^ (2 ^ (Nat.log 2 m + 1) - m) / (1 - p ^ m) := by
  set l := Nat.log 2 m; set t := 2 ^ (l + 1) - m
  set P := p ^ m
  have hP0 : 0 ≤ P := pow_nonneg hp0 m
  have hP1 : P < 1 := pow_lt_one₀ hp0 hp1 (by omega)
  have hPnorm : ‖P‖ < 1 := by rw [Real.norm_of_nonneg hP0]; exact hP1
  let g : ℕ → ℝ := fun n ↦ (1 - p) * p ^ n * ((golombEncode m n).length : ℝ)
  let f : ℕ × Fin m → ℝ := fun x ↦ g (divModEquiv hm x)
  -- Step 1: Establish summability of the blockwise-reindexed series `f` on `ℕ × Fin m`.
  have hsum_P : Summable fun q : ℕ ↦ P ^ q := summable_geometric_of_lt_one hP0 hP1
  have hsum_qP : Summable fun q : ℕ ↦ (q : ℝ) * P ^ q :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hPnorm).summable
  have hf_sum : Summable f := by
    refine (summable_prod_of_nonneg (fun x ↦ mul_nonneg (mul_nonneg (by linarith)
      (pow_nonneg hp0 _)) (Nat.cast_nonneg _))).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have heq : (fun q : ℕ ↦ ∑' r : Fin m, f (q, r)) = fun q : ℕ ↦
        (1 - P) * ((q : ℝ) * P ^ q) + ((1 - P) * ((l + 1 : ℕ) : ℝ) + (p ^ t - P)) * P ^ q := by
      funext q; rw [tsum_fintype]; exact golomb_geom_block_sum m hm p q
    rw [heq]
    exact (hsum_qP.mul_left _).add (hsum_P.mul_left _)
  -- Step 2: Evaluate the double `tsum` via Fubini and standard geometric-series formulas.
  refine ⟨(divModEquiv hm).summable_iff.mp hf_sum, ?_⟩
  rw [show (∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ)) = ∑' n, g n from rfl,
    ← (divModEquiv hm).tsum_eq, hf_sum.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  simp_rw [tsum_fintype]
  have hblock : (fun q : ℕ ↦ ∑ r : Fin m, f (q, r)) = fun q : ℕ ↦
      (1 - P) * ((q : ℝ) * P ^ q) + ((1 - P) * ((l + 1 : ℕ) : ℝ) + (p ^ t - P)) * P ^ q :=
    funext fun q ↦ golomb_geom_block_sum m hm p q
  rw [hblock, (hsum_qP.mul_left _).tsum_add (hsum_P.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_coe_mul_geometric_of_norm_lt_one hPnorm, tsum_geometric_of_lt_one hP0 hP1]
  have hne : (1 - P : ℝ) ≠ 0 := by linarith
  field_simp [hne]; ring

/-- Exact expected length of the general parameter-`m` Golomb code (`1 ≤ m`) under `Geom(p)`. -/
theorem golombEncode_geometric_expectedLength (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) :
    ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) =
      ((Nat.log 2 m + 1 : ℕ) : ℝ) + p ^ (2 ^ (Nat.log 2 m + 1) - m) / (1 - p ^ m) :=
  (golomb_geom_summable_eq m hm hp0 hp1).2

/-- Exact expected length of the Rice code (`m = 2 ^ k`) under a geometric source `Geom(p)`. -/
theorem riceEncode_geometric_expectedLength (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode (2 ^ k) n).length : ℝ) =
      (k + 1 : ℝ) + p ^ (2 ^ k) / (1 - p ^ (2 ^ k)) := by
  have hm : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  rw [golombEncode_geometric_expectedLength (2 ^ k) hm hp0 hp1, Nat.log_pow (by omega) k,
    show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [Nat.pow_succ]; omega]
  push_cast; rfl

/-- Summability of the geometric expected-length series for `golombEncode m` (`1 ≤ m`). -/
theorem golombEncode_geometric_summable (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Summable fun n : ℕ ↦ (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) :=
  (golomb_geom_summable_eq m hm hp0 hp1).1

end GolombRice

end PaperLib.InformationTheory.SourceCoding

end
