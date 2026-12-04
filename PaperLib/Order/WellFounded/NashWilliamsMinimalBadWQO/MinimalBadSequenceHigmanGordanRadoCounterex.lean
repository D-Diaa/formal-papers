/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.WellQuasiOrder.Higman
public import PaperLib.Order.WellQuasiOrder.RadoJancar
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Well-Quasi-Orders, Nash–Williams Minimal Bad Sequences, Higman, Dickson–Gordan, and Rado

This module develops four classical pillars of well-quasi-order (WQO) theory in
`PaperLib.Order.WellFounded` under standard Lean axioms, building on canonical carriers from
`Mathlib` and `PaperLib` (`WellQuasiOrdered`, `WellQuasiOrderedLE`, `Order.IsGoodSeq`,
`Order.IsBadSeq`, `Order.DominatedSubword`, `Order.RadoPoset`, `Order.radoIdeal`, `Order.SmythLE`,
`MvPolynomial.IsMonomialIdeal`, `MvPolynomial.monomialUpperSet`, and
`MvPolynomial.minimalMonomialFinset`):

1. **Five-way characterization of well-quasi-orders**: We define the finite upper-basis property
   `PaperLib.Order.WellFounded.HasFiniteUpperBasis` and the ascending chain condition on
   upward-closed sets `PaperLib.Order.WellFounded.HasUpperSetACC`, establish their basic API,
   transport laws, and witnesses on `ℕ` and `ℕᵒᵈ`, and prove the full five-way equivalence
   `PaperLib.Order.WellFounded.wqoCharacterization_goodSeq_finiteAntichainWF` for an arbitrary
   preorder `(Q, ≤)` via a five-step cycle using infinite Ramsey extraction
   (`WellQuasiOrdered.exists_strictMono_subseq`).
2. **Nash–Williams minimal bad sequences and Higman's lemma**: We define
   `PaperLib.Order.WellFounded.IsMinimalBadSeq` along an arbitrary comparison relation, prove its
   existence for every well-founded comparison relation (`exists_isMinimalBadSeq`) together with
   positive and negative witnesses, execute Nash–Williams's minimal-bad-sequence proof of Higman's
   lemma (`nashWilliams_higman_dominatedSubword`), and deduce
   `higmanLemma_subwordEmbed_preservesWQO` and the finite-alphabet sublist specialization
   `higmanLemma_finiteAlphabet_sublist`.
3. **Dickson's tuple lemma and Hilbert–Gordan monomial ideal finiteness**: We deduce Dickson's
   lemma on `Fin d → ℕ` and `σ →₀ ℕ` (`[Finite σ]`) from Higman's lemma, establish the
   Hilbert–Gordan finite minimal antichain basis and ascending chain condition for monomial ideals
   in `MvPolynomial σ R`, and package these with a concrete three-generator two-variable monomial
   ideal witness and a negative non-WQO witness on `ℕᵒᵈ` in
   `dicksonLemma_monomialIdeal_finiteGen`.
4. **Hoare powerset quasi-order and Rado's 1954 counterexample**: We define the Hoare
   downward-domination quasi-order `PaperLib.Order.WellFounded.HoareLE`, prove its preorder,
   lower-closure, and `LowerSet` equivalence API, prove the positive contrast that finite subsets
   `Finset Q` remain WQO under `HoareLE` via Higman's lemma, and formalize Rado's 1954
   counterexample on `Order.RadoPoset` showing in `radoStructure_wqoWhosePowerset_isNotWQO` that
   `Order.RadoPoset` is WQO while `HoareLE`, `LowerSet Order.RadoPoset`, and `Order.SmythLE` all
   fail to be WQO (witnessed explicitly by the canonical ideal antichain `Order.radoIdeal`).

## Main definitions

* `PaperLib.Order.WellFounded.HasFiniteUpperBasis`: finite upper-basis property for upward-closed
  subsets of a preorder.
* `PaperLib.Order.WellFounded.HasUpperSetACC`: ascending chain condition on `UpperSet Q`.
* `PaperLib.Order.WellFounded.IsMinimalBadSeq`: `lt`-minimal `r`-bad sequence.
* `PaperLib.Order.WellFounded.twoVarWitnessBasis`: explicit minimal monomial exponent basis
  `{(2, 0), (1, 1), (0, 3)} ⊆ (Fin 2 →₀ ℕ)` for `MvPolynomial.monomialWitnessIdeal`.
* `PaperLib.Order.WellFounded.HoareLE`: Hoare (downward-domination) powerset quasi-order on
  `Set α`.

## Main results

* `PaperLib.Order.WellFounded.wqoCharacterization_goodSeq_finiteAntichainWF`,
  `PaperLib.Order.WellFounded.wellQuasiOrderedLE_iff_hasFiniteUpperBasis`,
  `PaperLib.Order.WellFounded.wellQuasiOrderedLE_iff_hasUpperSetACC`: five-way characterization of
  well-quasi-orders on preorders.
* `PaperLib.Order.WellFounded.exists_isMinimalBadSeq`,
  `PaperLib.Order.WellFounded.exists_isMinimalBadSeq_measure`,
  `PaperLib.Order.WellFounded.nashWilliams_higman_dominatedSubword`,
  `PaperLib.Order.WellFounded.higmanLemma_subwordEmbed_preservesWQO`,
  `PaperLib.Order.WellFounded.higmanLemma_finiteAlphabet_sublist`: Nash–Williams minimal bad
  sequence existence and Higman's subword lemma.
* `PaperLib.Order.WellFounded.dickson_fin_nat`,
  `PaperLib.Order.WellFounded.dickson_finsupp_nat`,
  `PaperLib.Order.WellFounded.hilbertGordan_monomialIdeal_minimalBasis`,
  `PaperLib.Order.WellFounded.monomialIdeal_acc`,
  `PaperLib.Order.WellFounded.dicksonLemma_monomialIdeal_finiteGen`: Dickson's tuple lemma and
  Hilbert–Gordan monomial ideal finiteness.
* `PaperLib.Order.WellFounded.instIsPreorderHoareLE`,
  `PaperLib.Order.WellFounded.wellQuasiOrdered_hoareLE_iff_wellQuasiOrderedLE_lowerSet`,
  `PaperLib.Order.WellFounded.wellQuasiOrdered_finset_hoareLE`,
  `PaperLib.Order.WellFounded.radoStructure_wqoWhosePowerset_isNotWQO`: Hoare powerset preorder,
  finite-subset WQO contrast, and Rado's 1954 counterexample.

## References

* L. E. Dickson, *Finiteness of the Odd Perfect and Primitive Abundant Numbers with n Distinct
  Prime Factors* (1913), American Journal of Mathematics **35**(4), 413–422,
  doi:10.2307/2370405.
* [G. Higman, *Ordering by Divisibility in Abstract Algebras*][Higman52] (1952), Proceedings of
  the London Mathematical Society **s3-2**(1), 326–336, doi:10.1112/plms/s3-2.1.326.
* R. Rado, *Partial well-ordering of sets of vectors* (1954), Mathematika **1**(2), 89–95,
  doi:10.1112/s0025579300000565.
* [C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*][Nash-Williams63] (1963),
  Mathematical Proceedings of the Cambridge Philosophical Society **59**(4), 833–835,
  doi:10.1017/s0305004100003844.

## Tags

well-quasi-order, minimal bad sequence, Higman's lemma, Dickson's lemma, Hilbert–Gordan,
monomial ideal, Hoare preorder, Rado's counterexample
-/

public section

open Order (IsGoodSeq IsBadSeq DominatedSubword RadoPoset radoIdeal SmythLE
  wellQuasiOrderedLE_iff_forall_isGoodSeq wellQuasiOrdered_iff_not_exists_isBadSeq
  isBadSeq_iff exists_minimal_isBadSeq dominatedSubword_nil_left
  dominatedSubword_iff_sublistForall₂ dominatedSubword_eq_iff_sublist
  not_wellQuasiOrderedLE_orderDual_nat radoIdeal_le_radoIdeal_iff
  wellQuasiOrderedLE_radoPoset not_wellQuasiOrderedLE_lowerSet_radoPoset
  not_wellQuasiOrdered_smythLE_radoPoset)

namespace PaperLib.Order.WellFounded

/-! ### Section 1: Finite Upper Bases, Upper-Set ACC, and 5-Way WQO Characterization -/

section UpperSetProperties

/-- A preorder `Q` has the **finite upper-basis property** if every upward-closed subset
`U : UpperSet Q` is the upward closure of a finite subset `B : Finset Q`. -/
def HasFiniteUpperBasis (Q : Type*) [Preorder Q] : Prop :=
  ∀ U : UpperSet Q, ∃ B : Finset Q, U = upperClosure (B : Set Q)

/-- Definitional characterization of `HasFiniteUpperBasis`. -/
theorem hasFiniteUpperBasis_def (Q : Type*) [Preorder Q] :
    HasFiniteUpperBasis Q ↔ ∀ U : UpperSet Q, ∃ B : Finset Q, U = upperClosure (B : Set Q) :=
  Iff.rfl

/-- Elementwise characterization of `HasFiniteUpperBasis`. -/
theorem hasFiniteUpperBasis_iff {Q : Type*} [Preorder Q] :
    HasFiniteUpperBasis Q ↔ ∀ U : UpperSet Q, ∃ B : Finset Q, U = upperClosure (B : Set Q) :=
  Iff.rfl

/-- `HasFiniteUpperBasis Q` holds if and only if every `U : UpperSet Q` contains a finite subset
`B` whose upward cones cover `U`. -/
theorem hasFiniteUpperBasis_iff_exists_subset {Q : Type*} [Preorder Q] :
    HasFiniteUpperBasis Q ↔
      ∀ U : UpperSet Q, ∃ B : Finset Q, (B : Set Q) ⊆ (U : Set Q) ∧ ∀ x ∈ U, ∃ b ∈ B, b ≤ x := by
  constructor
  · intro h U
    obtain ⟨B, hB⟩ := h U
    refine ⟨B, ?_, ?_⟩
    · intro b hb
      rw [hB]
      exact subset_upperClosure hb
    · intro x hx
      rw [hB] at hx
      simpa [mem_upperClosure] using hx
  · intro h U
    obtain ⟨B, hBU, hcov⟩ := h U
    refine ⟨B, UpperSet.ext (Set.Subset.antisymm (fun x hx ↦ ?_) ?_)⟩
    · obtain ⟨b, hb, hbx⟩ := hcov x hx
      exact ⟨b, hb, hbx⟩
    · exact upperClosure_min hBU U.upper'

/-- A monotone surjection preserves `HasFiniteUpperBasis`. -/
theorem HasFiniteUpperBasis.of_monotone_surjective {P Q : Type*} [Preorder P] [Preorder Q]
    (hP : HasFiniteUpperBasis P) {φ : P → Q} (hφ : Monotone φ) (hsurj : Function.Surjective φ) :
    HasFiniteUpperBasis Q := by
  classical
  rw [hasFiniteUpperBasis_iff_exists_subset] at hP ⊢
  intro U
  let V : UpperSet P := ⟨φ ⁻¹' (U : Set Q), U.upper'.preimage hφ⟩
  obtain ⟨B, hBV, hcov⟩ := hP V
  refine ⟨B.image φ, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    exact hBV hb
  · intro q hq
    obtain ⟨p, rfl⟩ := hsurj q
    obtain ⟨b, hb, hbp⟩ := hcov p hq
    exact ⟨φ b, Finset.mem_image_of_mem φ hb, hφ hbp⟩

/-- `HasFiniteUpperBasis` is invariant under order isomorphism. -/
theorem hasFiniteUpperBasis_congr {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    HasFiniteUpperBasis P ↔ HasFiniteUpperBasis Q :=
  ⟨fun hP ↦ hP.of_monotone_surjective e.monotone e.surjective,
   fun hQ ↦ hQ.of_monotone_surjective e.symm.monotone e.symm.surjective⟩

/-- A preorder `Q` satisfies the **ascending chain condition on upper sets** if every
inclusion-increasing sequence of upward-closed subsets stabilizes. -/
def HasUpperSetACC (Q : Type*) [Preorder Q] : Prop :=
  ∀ U : ℕ → UpperSet Q, (∀ n : ℕ, (U n : Set Q) ⊆ (U (n + 1) : Set Q)) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → U n = U N

/-- Definitional characterization of `HasUpperSetACC`. -/
theorem hasUpperSetACC_def (Q : Type*) [Preorder Q] :
    HasUpperSetACC Q ↔
      ∀ U : ℕ → UpperSet Q, (∀ n : ℕ, (U n : Set Q) ⊆ (U (n + 1) : Set Q)) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → U n = U N :=
  Iff.rfl

/-- Elementwise characterization of `HasUpperSetACC`. -/
theorem hasUpperSetACC_iff {Q : Type*} [Preorder Q] :
    HasUpperSetACC Q ↔
      ∀ U : ℕ → UpperSet Q, (∀ n : ℕ, (U n : Set Q) ⊆ (U (n + 1) : Set Q)) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → U n = U N :=
  Iff.rfl

private lemma upperSet_subset_of_step {Q : Type*} [Preorder Q] {U : ℕ → UpperSet Q}
    (hstep : ∀ n : ℕ, (U n : Set Q) ⊆ (U (n + 1) : Set Q)) {m n : ℕ} (hmn : m ≤ n) :
    (U m : Set Q) ⊆ (U n : Set Q) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm
    exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (hstep n)

private lemma wellFoundedLT_iff_no_strictAnti {α : Type*} [Preorder α] :
    WellFoundedLT α ↔ ¬ ∃ f : ℕ → α, StrictAnti f := by
  change WellFounded (· < · : α → α → Prop) ↔ _
  rw [wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype]
  constructor
  · rintro hno ⟨f, hf⟩
    exact hno f fun n ↦ hf (Nat.lt_succ_self n)
  · intro hno f hf
    exact hno ⟨f, strictAnti_nat_of_succ_lt hf⟩

/-- `HasUpperSetACC Q` is equivalent to the absence of strictly increasing inclusion chains of
upward-closed subsets of `Q`. -/
theorem hasUpperSetACC_iff_not_exists_strict_chain {Q : Type*} [Preorder Q] :
    HasUpperSetACC Q ↔ ¬ ∃ U : ℕ → UpperSet Q, ∀ n : ℕ, (U n : Set Q) ⊂ (U (n + 1) : Set Q) := by
  constructor
  · rintro hACC ⟨U, hU⟩
    obtain ⟨N, hN⟩ := hACC U (fun n ↦ (hU n).subset)
    have heq : U (N + 1) = U N := hN (N + 1) (Nat.le_succ N)
    exact (hU N).ne (congrArg SetLike.coe heq).symm
  · intro hno U hstep
    by_contra hnot
    push Not at hnot
    have hnext : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ (U k : Set Q) ⊂ (U m : Set Q) := by
      intro k
      obtain ⟨m, hkm, hne⟩ := hnot k
      have hsub : (U k : Set Q) ⊆ (U m : Set Q) := upperSet_subset_of_step hstep hkm
      have hlt : k < m := lt_of_le_of_ne hkm (fun h ↦ hne (h ▸ rfl))
      refine ⟨m, hlt, Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne (UpperSet.ext h.symm)⟩⟩
    classical
    let idx : ℕ → ℕ := Nat.rec 0 (fun _ k ↦ (hnext k).choose)
    refine hno ⟨fun n ↦ U (idx n), fun n ↦ ?_⟩
    exact (hnext (idx n)).choose_spec.2

/-- Because `UpperSet Q` is ordered by reverse inclusion, `HasUpperSetACC Q` is equivalent to
`WellFoundedLT (UpperSet Q)`. -/
theorem hasUpperSetACC_iff_wellFoundedLT {Q : Type*} [Preorder Q] :
    HasUpperSetACC Q ↔ WellFoundedLT (UpperSet Q) := by
  rw [hasUpperSetACC_iff_not_exists_strict_chain, wellFoundedLT_iff_no_strictAnti]
  have hlt_iff : ∀ {U V : UpperSet Q}, V < U ↔ (U : Set Q) ⊂ (V : Set Q) := by
    intro U V
    rw [lt_iff_le_not_ge]
    rfl
  constructor
  · rintro hno ⟨U, hU⟩
    exact hno ⟨U, fun n ↦ hlt_iff.mp (hU (Nat.lt_succ_self n))⟩
  · rintro hno ⟨U, hU⟩
    exact hno ⟨U, strictAnti_nat_of_succ_lt fun n ↦ hlt_iff.mpr (hU n)⟩

/-- A monotone surjection preserves `HasUpperSetACC`. -/
theorem HasUpperSetACC.of_monotone_surjective {P Q : Type*} [Preorder P] [Preorder Q]
    (hP : HasUpperSetACC P) {φ : P → Q} (hφ : Monotone φ) (hsurj : Function.Surjective φ) :
    HasUpperSetACC Q := by
  intro U hstep
  let V : ℕ → UpperSet P := fun n ↦ ⟨φ ⁻¹' (U n : Set Q), (U n).upper'.preimage hφ⟩
  obtain ⟨N, hN⟩ := hP V (fun n p hp ↦ hstep n hp)
  refine ⟨N, fun n hn ↦ UpperSet.ext (Set.ext fun q ↦ ?_)⟩
  obtain ⟨p, rfl⟩ := hsurj q
  have heq : (V n : Set P) = (V N : Set P) := congrArg SetLike.coe (hN n hn)
  exact Set.ext_iff.mp heq p

/-- `HasUpperSetACC` is invariant under order isomorphism. -/
theorem hasUpperSetACC_congr {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    HasUpperSetACC P ↔ HasUpperSetACC Q :=
  ⟨fun hP ↦ hP.of_monotone_surjective e.monotone e.surjective,
   fun hQ ↦ hQ.of_monotone_surjective e.symm.monotone e.symm.surjective⟩

/-- Positive witness: `ℕ` has `HasFiniteUpperBasis`. -/
theorem hasFiniteUpperBasis_nat : HasFiniteUpperBasis ℕ := by
  classical
  rw [hasFiniteUpperBasis_iff_exists_subset]
  intro U
  by_cases hne : (U : Set ℕ).Nonempty
  · let m : ℕ := Nat.find hne
    have hm : m ∈ U := Nat.find_spec hne
    refine ⟨{m}, by simpa using hm, fun x hx ↦
      ⟨m, Finset.mem_singleton_self m, Nat.find_min' hne hx⟩⟩
  · refine ⟨∅, by simp, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

/-- Negative witness: `ℕᵒᵈ` fails `HasFiniteUpperBasis`. -/
theorem not_hasFiniteUpperBasis_orderDual_nat : ¬ HasFiniteUpperBasis ℕᵒᵈ := by
  rw [hasFiniteUpperBasis_iff_exists_subset]
  intro h
  obtain ⟨B, -, hcov⟩ := h (⊥ : UpperSet ℕᵒᵈ)
  let M : ℕ := B.sup OrderDual.ofDual
  obtain ⟨b, hbB, hble⟩ := hcov (OrderDual.toDual (M + 1)) (Set.mem_univ _)
  have hleM : OrderDual.ofDual b ≤ M := Finset.le_sup (f := OrderDual.ofDual) hbB
  have hM1 : M + 1 ≤ OrderDual.ofDual b := hble
  omega

/-- Positive witness: `ℕ` satisfies `HasUpperSetACC`. -/
theorem hasUpperSetACC_nat : HasUpperSetACC ℕ := by
  intro U hstep
  by_cases hne : ∃ k : ℕ, (U k : Set ℕ).Nonempty
  · classical
    let k₀ : ℕ := Nat.find hne
    let S : Set ℕ := ⋃ n : ℕ, (U n : Set ℕ)
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := Nat.find_spec hne
      exact ⟨x, Set.mem_iUnion.mpr ⟨k₀, hx⟩⟩
    let m : ℕ := Nat.find hSne
    have hmS : m ∈ S := Nat.find_spec hSne
    obtain ⟨N, hNm⟩ := Set.mem_iUnion.mp hmS
    refine ⟨N, fun n hn ↦ UpperSet.ext (Set.Subset.antisymm (fun x hx ↦ ?_)
      (upperSet_subset_of_step hstep hn))⟩
    have hmx : m ≤ x := Nat.find_min' hSne (Set.mem_iUnion.mpr ⟨n, hx⟩)
    exact (U N).upper' hmx hNm
  · refine ⟨0, fun n _ ↦ UpperSet.ext (Set.ext fun x ↦ ?_)⟩
    simp only [SetLike.mem_coe]
    constructor
    · intro hx
      exact (hne ⟨n, x, hx⟩).elim
    · intro hx
      exact (hne ⟨0, x, hx⟩).elim

/-- Negative witness: `ℕᵒᵈ` fails `HasUpperSetACC`. -/
theorem not_hasUpperSetACC_orderDual_nat : ¬ HasUpperSetACC ℕᵒᵈ := by
  rw [hasUpperSetACC_iff_not_exists_strict_chain]
  push Not
  let U : ℕ → UpperSet ℕᵒᵈ := fun n ↦
    ⟨{x : ℕᵒᵈ | OrderDual.ofDual x ≤ n}, fun _ _ hab ha ↦
      le_trans (OrderDual.ofDual_le_ofDual.mpr hab) ha⟩
  refine ⟨U, fun n ↦ Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ Nat.le_succ_of_le hx, fun h ↦ ?_⟩⟩
  have hmem : OrderDual.toDual (n + 1) ∈ (U (n + 1) : Set ℕᵒᵈ) :=
    show OrderDual.ofDual (OrderDual.toDual (n + 1)) ≤ n + 1 from le_rfl
  rw [← h] at hmem
  exact Nat.not_succ_le_self n hmem

private lemma goodSeq_imp_exists_monotone_subseq {Q : Type*} [Preorder Q]
    (hgood : ∀ f : ℕ → Q, IsGoodSeq f) (f : ℕ → Q) :
    ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g) := by
  have hwqo : WellQuasiOrdered (· ≤ · : Q → Q → Prop) := hgood
  obtain ⟨g, hg⟩ := hwqo.exists_strictMono_subseq f
  refine ⟨g, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact hg hlt

private lemma exists_monotone_subseq_imp_wf_and_finite_antichain {Q : Type*} [Preorder Q]
    (hmono : ∀ f : ℕ → Q, ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g)) :
    WellFoundedLT Q ∧ ∀ A : Set Q, IsAntichain (· ≤ ·) A → A.Finite := by
  constructor
  · rw [wellFoundedLT_iff_no_strictAnti]
    rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := hmono f
    have hle : f (g 0) ≤ f (g 1) := hg (Nat.zero_le 1)
    have hlt : f (g 1) < f (g 0) := hf (g.strictMono Nat.zero_lt_one)
    exact not_lt_of_ge hle hlt
  · intro A hA
    by_contra hinf
    have hAinf : A.Infinite := hinf
    let emb : ℕ ↪ A := hAinf.natEmbedding
    let f : ℕ → Q := fun n ↦ (emb n).1
    obtain ⟨g, hg⟩ := hmono f
    have hle : f (g 0) ≤ f (g 1) := hg (Nat.zero_le 1)
    have hne : f (g 0) ≠ f (g 1) := by
      intro heq
      have h01 : g 0 = g 1 := emb.injective (Subtype.ext heq)
      exact (g.strictMono Nat.zero_lt_one).ne h01
    exact hA (emb (g 0)).2 (emb (g 1)).2 hne hle

private lemma wf_and_finite_antichain_imp_hasFiniteUpperBasis {Q : Type*} [Preorder Q]
    (hWF : WellFoundedLT Q) (hAnti : ∀ A : Set Q, IsAntichain (· ≤ ·) A → A.Finite) :
    HasFiniteUpperBasis Q := by
  classical
  rw [hasFiniteUpperBasis_iff_exists_subset]
  intro U
  by_cases hUne : (U : Set Q).Nonempty
  · obtain ⟨x₀, -⟩ := hUne
    -- Step 1: Select one representative from each mutual-domination class of minimal elements.
    let M : Set Q := {x : Q | x ∈ (U : Set Q) ∧ ∀ y ∈ (U : Set Q), y ≤ x → x ≤ y}
    let cls : Q → Set Q := fun x ↦ {y : Q | x ≤ y ∧ y ≤ x}
    let C : Set (Set Q) := cls '' M
    have hC_ne : ∀ c ∈ C, ∃ y ∈ M, y ∈ c := by
      rintro _ ⟨x, hxM, rfl⟩
      exact ⟨x, hxM, le_rfl, le_rfl⟩
    let rep : Set Q → Q := fun c ↦ if h : c ∈ C then (hC_ne c h).choose else x₀
    have hrep_M : ∀ c ∈ C, rep c ∈ M := by
      intro c hc
      simp only [rep, hc, ↓reduceDIte]
      exact (hC_ne c hc).choose_spec.1
    have hrep_mem : ∀ c ∈ C, rep c ∈ c := by
      intro c hc
      simp only [rep, hc, ↓reduceDIte]
      exact (hC_ne c hc).choose_spec.2
    have hcls_eq : ∀ {x y : Q}, x ≤ y → y ≤ x → cls x = cls y := by
      intro x y hxy hyx
      ext z
      exact ⟨fun ⟨hxz, hzx⟩ ↦ ⟨hyx.trans hxz, hzx.trans hxy⟩,
        fun ⟨hyz, hzy⟩ ↦ ⟨hxy.trans hyz, hzy.trans hyx⟩⟩
    -- Step 2: Distinct class representatives form an antichain, hence a finite set `A`.
    let A : Set Q := rep '' C
    have hA_anti : IsAntichain (· ≤ ·) A := by
      rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne hle
      have h₁M : rep c₁ ∈ M := hrep_M c₁ hc₁
      have h₂M : rep c₂ ∈ M := hrep_M c₂ hc₂
      have hge : rep c₂ ≤ rep c₁ := h₂M.2 (rep c₁) h₁M.1 hle
      have hm₁ : rep c₁ ∈ c₁ := hrep_mem c₁ hc₁
      have hm₂ : rep c₂ ∈ c₂ := hrep_mem c₂ hc₂
      obtain ⟨x₁, -, rfl⟩ := hc₁
      obtain ⟨x₂, -, rfl⟩ := hc₂
      have hceq : cls x₁ = cls x₂ := by
        have hx₁x₂ : x₁ ≤ x₂ := (hm₁.1.trans hle).trans hm₂.2
        have hx₂x₁ : x₂ ≤ x₁ := (hm₂.1.trans hge).trans hm₁.2
        exact hcls_eq hx₁x₂ hx₂x₁
      exact hne (congrArg rep hceq)
    have hA_fin : A.Finite := hAnti A hA_anti
    -- Step 3: Every `x ∈ U` lies above a `<`-minimal element of `U`, hence above its class rep.
    refine ⟨hA_fin.toFinset, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      exact (hrep_M c hc).1
    · intro x hxU
      let S : Set Q := {y : Q | y ∈ (U : Set Q) ∧ y ≤ x}
      have hSne : S.Nonempty := ⟨x, hxU, le_rfl⟩
      let m : Q := hWF.min S hSne
      have hmS : m ∈ S := hWF.min_mem S hSne
      have hmM : m ∈ M := by
        refine ⟨hmS.1, fun y hyU hym ↦ ?_⟩
        by_contra hnot
        have hlt : y < m := lt_iff_le_not_ge.mpr ⟨hym, hnot⟩
        exact hWF.not_lt_min S ⟨hyU, hym.trans hmS.2⟩ hlt
      have hcm : cls m ∈ C := ⟨m, hmM, rfl⟩
      refine ⟨rep (cls m), ?_, ?_⟩
      · exact hA_fin.mem_toFinset.mpr ⟨cls m, hcm, rfl⟩
      · exact (hrep_mem (cls m) hcm).2.trans hmS.2
  · exact ⟨∅, by simp, fun x hx ↦ (hUne ⟨x, hx⟩).elim⟩

private lemma hasFiniteUpperBasis_imp_hasUpperSetACC {Q : Type*} [Preorder Q]
    (hbasis : HasFiniteUpperBasis Q) : HasUpperSetACC Q := by
  classical
  rw [hasFiniteUpperBasis_iff_exists_subset] at hbasis
  intro U hstep
  let V : UpperSet Q := ⟨⋃ n : ℕ, (U n : Set Q), isUpperSet_iUnion fun n ↦ (U n).upper'⟩
  obtain ⟨B, hBV, hcov⟩ := hbasis V
  have hidx : ∀ b : Q, b ∈ B → ∃ k : ℕ, b ∈ U k := fun b hb ↦
    Set.mem_iUnion.mp (hBV hb)
  let idx : Q → ℕ := fun b ↦ if h : b ∈ B then (hidx b h).choose else 0
  let N : ℕ := B.sup idx
  have hBUN : (B : Set Q) ⊆ (U N : Set Q) := by
    intro b hb
    have hb' : b ∈ B := Finset.mem_coe.mp hb
    have hbk : b ∈ U (idx b) := by
      simp only [idx, hb', ↓reduceDIte]
      exact (hidx b hb').choose_spec
    exact upperSet_subset_of_step hstep (Finset.le_sup (f := idx) hb') hbk
  refine ⟨N, fun n hn ↦ UpperSet.ext (Set.Subset.antisymm (fun x hx ↦ ?_)
    (upperSet_subset_of_step hstep hn))⟩
  obtain ⟨b, hbB, hbx⟩ := hcov x (Set.mem_iUnion.mpr ⟨n, hx⟩)
  exact (U N).upper' hbx (hBUN hbB)

private lemma hasUpperSetACC_imp_goodSeq {Q : Type*} [Preorder Q]
    (hACC : HasUpperSetACC Q) (f : ℕ → Q) : IsGoodSeq f := by
  let U : ℕ → UpperSet Q := fun n ↦ upperClosure (f '' Set.Iio n)
  have hstep : ∀ n : ℕ, (U n : Set Q) ⊆ (U (n + 1) : Set Q) := by
    intro n x hx
    rw [SetLike.mem_coe, mem_upperClosure] at hx ⊢
    obtain ⟨y, ⟨k, hk, rfl⟩, hyx⟩ := hx
    exact ⟨f k, ⟨k, Nat.lt_succ_of_lt hk, rfl⟩, hyx⟩
  obtain ⟨N, hN⟩ := hACC U hstep
  have hmem : f N ∈ U (N + 1) :=
    mem_upperClosure.mpr ⟨f N, ⟨N, Nat.lt_succ_self N, rfl⟩, le_rfl⟩
  rw [hN (N + 1) (Nat.le_succ N)] at hmem
  obtain ⟨_, ⟨k, hkN, rfl⟩, hle⟩ := mem_upperClosure.mp hmem
  exact ⟨k, N, hkN, hle⟩

/-- **Five-way characterization of well-quasi-orders.** For every preorder `Q`, the following five
conditions are equivalent:
1. Every infinite sequence `f : ℕ → Q` is good (`Order.IsGoodSeq f`).
2. Every infinite sequence `f : ℕ → Q` admits a monotone subsequence `f ∘ g` along an order
   embedding `g : ℕ ↪o ℕ`.
3. `Q` is well-founded (`WellFoundedLT Q`) and has no infinite antichain.
4. Every upward-closed subset of `Q` has a finite basis (`HasFiniteUpperBasis Q`).
5. Upward-closed subsets of `Q` satisfy the ascending chain condition (`HasUpperSetACC Q`). -/
theorem wqoCharacterization_goodSeq_finiteAntichainWF (Q : Type*) [Preorder Q] :
    List.TFAE
      [ ∀ f : ℕ → Q, IsGoodSeq f,
        ∀ f : ℕ → Q, ∃ g : ℕ ↪o ℕ, Monotone (f ∘ g),
        WellFoundedLT Q ∧ ∀ A : Set Q, IsAntichain (· ≤ ·) A → A.Finite,
        HasFiniteUpperBasis Q,
        HasUpperSetACC Q ] := by
  tfae_have 1 → 2 := goodSeq_imp_exists_monotone_subseq
  tfae_have 2 → 3 := exists_monotone_subseq_imp_wf_and_finite_antichain
  tfae_have 3 → 4 := fun ⟨hWF, hAnti⟩ ↦ wf_and_finite_antichain_imp_hasFiniteUpperBasis hWF hAnti
  tfae_have 4 → 5 := hasFiniteUpperBasis_imp_hasUpperSetACC
  tfae_have 5 → 1 := hasUpperSetACC_imp_goodSeq
  tfae_finish

/-- Equivalence between `WellQuasiOrderedLE Q` and `HasFiniteUpperBasis Q`. -/
theorem wellQuasiOrderedLE_iff_hasFiniteUpperBasis (Q : Type*) [Preorder Q] :
    WellQuasiOrderedLE Q ↔ HasFiniteUpperBasis Q := by
  rw [wellQuasiOrderedLE_iff_forall_isGoodSeq]
  exact (wqoCharacterization_goodSeq_finiteAntichainWF Q).out 1 4

/-- Equivalence between `WellQuasiOrderedLE Q` and `HasUpperSetACC Q`. -/
theorem wellQuasiOrderedLE_iff_hasUpperSetACC (Q : Type*) [Preorder Q] :
    WellQuasiOrderedLE Q ↔ HasUpperSetACC Q := by
  rw [wellQuasiOrderedLE_iff_forall_isGoodSeq]
  exact (wqoCharacterization_goodSeq_finiteAntichainWF Q).out 1 5

end UpperSetProperties

/-! ### Section 2: Nash–Williams Minimal Bad Sequences and Higman's Lemma -/

section MinimalBadAndHigman

/-- Given a binary relation `r` and a comparison relation `lt` on `α`, a sequence `f : ℕ → α` is a
**`lt`-minimal `r`-bad sequence** if `f` is `r`-bad and no `r`-bad sequence `h : ℕ → α` agrees
with `f` on indices `< n` while satisfying `lt (h n) (f n)`. -/
def IsMinimalBadSeq {α : Type*} (r lt : α → α → Prop) (f : ℕ → α) : Prop :=
  IsBadSeq r f ∧
    ∀ (n : ℕ) (h : ℕ → α), (∀ k < n, h k = f k) → lt (h n) (f n) → ¬ IsBadSeq r h

/-- Definitional characterization of `IsMinimalBadSeq`. -/
theorem isMinimalBadSeq_def {α : Type*} (r lt : α → α → Prop) (f : ℕ → α) :
    IsMinimalBadSeq r lt f ↔
      IsBadSeq r f ∧
        ∀ (n : ℕ) (h : ℕ → α), (∀ k < n, h k = f k) → lt (h n) (f n) → ¬ IsBadSeq r h :=
  Iff.rfl

/-- Elementwise characterization of `IsMinimalBadSeq`. -/
theorem isMinimalBadSeq_iff {α : Type*} {r lt : α → α → Prop} {f : ℕ → α} :
    IsMinimalBadSeq r lt f ↔
      IsBadSeq r f ∧
        ∀ (n : ℕ) (h : ℕ → α), (∀ k < n, h k = f k) → lt (h n) (f n) → ¬ IsBadSeq r h :=
  Iff.rfl

/-- Every minimal bad sequence is bad. -/
theorem IsMinimalBadSeq.isBadSeq {α : Type*} {r lt : α → α → Prop} {f : ℕ → α}
    (hf : IsMinimalBadSeq r lt f) : IsBadSeq r f :=
  hf.1

/-- No bad sequence can strictly improve a minimal bad sequence at the first index where it
deviates. -/
theorem IsMinimalBadSeq.not_isBadSeq_of_lt {α : Type*} {r lt : α → α → Prop} {f : ℕ → α}
    (hf : IsMinimalBadSeq r lt f) {n : ℕ} {h : ℕ → α}
    (hpref : ∀ k < n, h k = f k) (hlt : lt (h n) (f n)) : ¬ IsBadSeq r h :=
  hf.2 n h hpref hlt

/-- **Nash–Williams minimal bad sequence existence theorem.** For any binary relation `r` and any
well-founded comparison relation `lt`, every existence of an `r`-bad sequence yields a
`lt`-minimal `r`-bad sequence. -/
theorem exists_isMinimalBadSeq {α : Type*} {r lt : α → α → Prop}
    (hwf : WellFounded lt) (hbad : ∃ f : ℕ → α, IsBadSeq r f) :
    ∃ f : ℕ → α, IsMinimalBadSeq r lt f :=
  exists_minimal_isBadSeq hwf hbad

/-- Measure-based specialization of `exists_isMinimalBadSeq` for `μ : α → ℕ`. -/
theorem exists_isMinimalBadSeq_measure {α : Type*} {r : α → α → Prop} (μ : α → ℕ)
    (hbad : ∃ f : ℕ → α, IsBadSeq r f) :
    ∃ f : ℕ → α, IsMinimalBadSeq r (fun x y ↦ μ x < μ y) f :=
  exists_isMinimalBadSeq (InvImage.wf μ Nat.lt_wfRel.wf) hbad

/-- Concrete positive witness: `id : ℕ → ℕ` is a `<`-minimal `(· ≥ ·)`-bad sequence. -/
theorem isMinimalBadSeq_ge_lt_id_nat :
    IsMinimalBadSeq (fun a b : ℕ ↦ b ≤ a) (· < ·) (id : ℕ → ℕ) := by
  refine ⟨fun m n hmn hge ↦ Nat.not_le_of_lt hmn hge, fun n h hpref hlt hbad ↦ ?_⟩
  have hk : h (h n) = h n := hpref (h n) hlt
  exact hbad hlt (show h n ≤ h (h n) by rw [hk])

/-- Concrete negative witness: `Nat.succ : ℕ → ℕ` is not a `<`-minimal `(· ≥ ·)`-bad sequence. -/
theorem not_isMinimalBadSeq_ge_lt_succ_nat :
    ¬ IsMinimalBadSeq (fun a b : ℕ ↦ b ≤ a) (· < ·) (Nat.succ : ℕ → ℕ) := by
  intro hmin
  exact hmin.not_isBadSeq_of_lt (n := 0) (h := id) (fun _ hk ↦ (Nat.not_lt_zero _ hk).elim)
    Nat.zero_lt_one isMinimalBadSeq_ge_lt_id_nat.isBadSeq

/-- **Nash–Williams minimal-bad-sequence proof of Higman's lemma.** If `r` is well-quasi-ordered
on `α`, then the dominated subword relation `Order.DominatedSubword r` is well-quasi-ordered on
`List α`. -/
theorem nashWilliams_higman_dominatedSubword (α : Type*) {r : α → α → Prop}
    (hr : WellQuasiOrdered r) : WellQuasiOrdered (DominatedSubword r) := by
  rw [wellQuasiOrdered_iff_not_exists_isBadSeq]
  intro hbad
  -- Step 1: Take a length-minimal bad sequence `f` and split each term `f n = hd n :: tl n`.
  obtain ⟨f, hf⟩ := exists_isMinimalBadSeq_measure List.length hbad
  have hne : ∀ n : ℕ, f n ≠ [] := by
    intro n hnil
    exact hf.isBadSeq (Nat.lt_succ_self n) (hnil ▸ dominatedSubword_nil_left r (f (n + 1)))
  let hd : ℕ → α := fun n ↦ (f n).head (hne n)
  let tl : ℕ → List α := fun n ↦ (f n).tail
  have hcons : ∀ n : ℕ, hd n :: tl n = f n := fun n ↦ List.cons_head_tail (hne n)
  -- Step 2: Extract a head-increasing subsequence and splice tails starting at `g 0`.
  obtain ⟨g, hg⟩ := hr.exists_strictMono_subseq hd
  let h : ℕ → List α := fun k ↦ if k < g 0 then f k else tl (g (k - g 0))
  have hpref : ∀ k < g 0, h k = f k := fun k hk ↦ by simp only [h, hk, ↓reduceIte]
  have hlen : (h (g 0)).length < (f (g 0)).length := by
    have hhg0 : h (g 0) = tl (g 0) := by
      simp only [h, lt_irrefl, ↓reduceIte, Nat.sub_self]
    rw [hhg0, ← hcons (g 0)]
    exact Nat.lt_succ_self _
  -- Step 3: Minimality gives a good pair `i < j` in `h`, contradicting badness of `f`.
  have hnotbad : ¬ IsBadSeq (DominatedSubword r) h :=
    hf.not_isBadSeq_of_lt hpref hlen
  rw [isBadSeq_iff] at hnotbad
  push Not at hnotbad
  obtain ⟨i, j, hij, hdom⟩ := hnotbad
  by_cases hj : j < g 0
  · have hi : i < g 0 := hij.trans hj
    rw [hpref i hi, hpref j hj] at hdom
    exact hf.isBadSeq hij hdom
  · have hhj : h j = tl (g (j - g 0)) := by simp only [h, hj, ↓reduceIte]
    by_cases hi : i < g 0
    · rw [hpref i hi, hhj] at hdom
      have hig : i < g (j - g 0) := lt_of_lt_of_le hi (g.monotone (Nat.zero_le _))
      have hdom' : DominatedSubword r (f i) (f (g (j - g 0))) := by
        rw [← hcons (g (j - g 0))]
        exact DominatedSubword.cons_right (hd (g (j - g 0))) hdom
      exact hf.isBadSeq hig hdom'
    · have hige : g 0 ≤ i := Nat.le_of_not_lt hi
      have hhi : h i = tl (g (i - g 0)) := by simp only [h, hi, ↓reduceIte]
      rw [hhi, hhj] at hdom
      have hsublt : i - g 0 < j - g 0 := Nat.sub_lt_sub_right hige hij
      have hhd : r (hd (g (i - g 0))) (hd (g (j - g 0))) := hg hsublt
      have hdom' : DominatedSubword r (f (g (i - g 0))) (f (g (j - g 0))) := by
        rw [← hcons (g (i - g 0)), ← hcons (g (j - g 0))]
        exact DominatedSubword.cons₂ hhd hdom
      exact hf.isBadSeq (g.strictMono hsublt) hdom'

/-- **Higman's subword lemma.** For every well-quasi-ordered preorder `Q`, both
`Order.DominatedSubword (· ≤ ·)` and `List.SublistForall₂ (· ≤ ·)` are well-quasi-ordered on
`List Q`. -/
theorem higmanLemma_subwordEmbed_preservesWQO (Q : Type*) [Preorder Q] [WellQuasiOrderedLE Q] :
    WellQuasiOrdered (DominatedSubword (· ≤ · : Q → Q → Prop)) ∧
      WellQuasiOrdered (List.SublistForall₂ (· ≤ · : Q → Q → Prop)) := by
  have hdom : WellQuasiOrdered (DominatedSubword (· ≤ · : Q → Q → Prop)) :=
    nashWilliams_higman_dominatedSubword Q wellQuasiOrdered_le
  refine ⟨hdom, hdom.mono fun _ _ h ↦ dominatedSubword_iff_sublistForall₂.mp h⟩

/-- **Finite-alphabet Higman sublist theorem.** Over any finite alphabet `Q`, the sublist relation
`List.Sublist` is well-quasi-ordered on `List Q`. -/
theorem higmanLemma_finiteAlphabet_sublist (Q : Type*) [Finite Q] :
    WellQuasiOrdered (List.Sublist (α := Q)) := by
  have heq : WellQuasiOrdered (· = · : Q → Q → Prop) := Finite.wellQuasiOrdered (· = ·)
  exact (nashWilliams_higman_dominatedSubword Q heq).mono fun _ _ h ↦
    dominatedSubword_eq_iff_sublist.mp h

end MinimalBadAndHigman

/-! ### Section 3: Dickson's Tuple Lemma and Hilbert–Gordan Monomial Ideal Finiteness -/

section DicksonAndGordan

/-- **Dickson's tuple lemma on `Fin d → ℕ`**, derived from Higman's lemma by encoding tuples as
length-`d` lists via `List.ofFn`. -/
theorem dickson_fin_nat (d : ℕ) : WellQuasiOrderedLE (Fin d → ℕ) := by
  refine ⟨fun f ↦ ?_⟩
  have hdom := (higmanLemma_subwordEmbed_preservesWQO ℕ).1 (fun n ↦ List.ofFn (f n))
  obtain ⟨m, n, hmn, hsub⟩ := hdom
  have hlen : (List.ofFn (f n)).length ≤ (List.ofFn (f m)).length := by
    simp only [List.length_ofFn, le_refl]
  have hfa : List.Forall₂ (· ≤ ·) (List.ofFn (f m)) (List.ofFn (f n)) :=
    hsub.forall₂_of_length_le hlen
  refine ⟨m, n, hmn, fun i ↦ ?_⟩
  have hget := (List.forall₂_iff_get.mp hfa).2 i.val
    (by simp [List.length_ofFn]) (by simp [List.length_ofFn])
  simpa [List.get_ofFn] using hget

/-- **Dickson's lemma for finitely supported exponent vectors `σ →₀ ℕ`** over any finite variable
type `σ`. -/
theorem dickson_finsupp_nat (σ : Type*) [Finite σ] : WellQuasiOrderedLE (σ →₀ ℕ) := by
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have : WellQuasiOrderedLE (Fin d → ℕ) := dickson_fin_nat d
  let emb : (σ →₀ ℕ) ↪o (Fin d → ℕ) :=
    { toFun := fun α i ↦ α (e.symm i)
      inj' := fun α β h ↦ by
        ext s
        have hi := congrFun h (e s)
        simpa using hi
      map_rel_iff' := by
        intro α β
        constructor
        · intro h s
          have hs : α (e.symm (e s)) ≤ β (e.symm (e s)) := h (e s)
          simpa using hs
        · intro h i
          exact h (e.symm i) }
  exact emb.wellQuasiOrderedLE

/-- **Hilbert–Gordan finite minimal antichain basis for monomial ideals.** Every monomial ideal
`I` in finitely many variables over a commutative semiring `R` is generated by the finite
antichain `MvPolynomial.minimalMonomialFinset I`, is finitely generated, and its exponent upper
set equals the upward closure of that finite basis. -/
theorem hilbertGordan_monomialIdeal_minimalBasis {σ R : Type*} [Finite σ] [CommSemiring R]
    {I : Ideal (MvPolynomial σ R)} (hI : MvPolynomial.IsMonomialIdeal I) :
    IsAntichain (· ≤ ·) (MvPolynomial.minimalMonomialFinset I : Set (σ →₀ ℕ)) ∧
      I = Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        (MvPolynomial.minimalMonomialFinset I : Set (σ →₀ ℕ))) ∧
      I.FG ∧
      MvPolynomial.monomialUpperSet I =
        upperClosure (MvPolynomial.minimalMonomialFinset I : Set (σ →₀ ℕ)) := by
  refine ⟨?_, hI.eq_span_minimalMonomialFinset, hI.fg, ?_⟩
  · rw [MvPolynomial.coe_minimalMonomialFinset]
    exact MvPolynomial.isAntichain_minimalMonomialExponents I
  · refine UpperSet.ext (Set.Subset.antisymm (fun β hβ ↦ ?_) ?_)
    · obtain ⟨α, hα, hαβ⟩ := MvPolynomial.exists_minimalMonomialExponents_le hβ
      exact mem_upperClosure.mpr ⟨α, MvPolynomial.mem_minimalMonomialFinset_iff.mpr hα, hαβ⟩
    · refine upperClosure_min ?_ (MvPolynomial.monomialUpperSet I).upper'
      rw [MvPolynomial.coe_minimalMonomialFinset]
      exact MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I

/-- **Ascending chain condition for monomial ideals.** Every ascending chain of monomial ideals in
finitely many variables stabilizes. -/
theorem monomialIdeal_acc {σ R : Type*} [Finite σ] [CommSemiring R]
    (I : ℕ → Ideal (MvPolynomial σ R))
    (hmono : ∀ n : ℕ, MvPolynomial.IsMonomialIdeal (I n))
    (hinc : ∀ n : ℕ, I n ≤ I (n + 1)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → I n = I N := by
  have hACC : HasUpperSetACC (σ →₀ ℕ) :=
    (wellQuasiOrderedLE_iff_hasUpperSetACC (σ →₀ ℕ)).mp (dickson_finsupp_nat σ)
  obtain ⟨N, hN⟩ := hACC (fun n ↦ MvPolynomial.monomialUpperSet (I n))
    (fun n ↦ MvPolynomial.monomialUpperSet_subset_of_le (hinc n))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← (hmono n).idealOfUpperSet_monomialUpperSet, ← (hmono N).idealOfUpperSet_monomialUpperSet,
    hN n hn]

/-- Concrete three-element minimal monomial exponent basis
`{(2, 0), (1, 1), (0, 3)} ⊆ (Fin 2 →₀ ℕ)` for `MvPolynomial.monomialWitnessIdeal`. -/
@[expose] noncomputable def twoVarWitnessBasis : Finset (Fin 2 →₀ ℕ) :=
  {Finsupp.single (0 : Fin 2) 2,
   Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
   Finsupp.single (1 : Fin 2) 3}

/-- Definitional characterization of `twoVarWitnessBasis`. -/
theorem twoVarWitnessBasis_def :
    twoVarWitnessBasis =
      {Finsupp.single (0 : Fin 2) 2,
       Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
       Finsupp.single (1 : Fin 2) 3} :=
  rfl

private lemma twoVarWitnessBasis_card : twoVarWitnessBasis.card = 3 := by
  rw [twoVarWitnessBasis_def]
  have h12 : Finsupp.single (0 : Fin 2) 2 ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have h0 := DFunLike.congr_fun h (0 : Fin 2)
    simp at h0
  have h13 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 3 := by
    intro h
    have h0 := DFunLike.congr_fun h (0 : Fin 2)
    simp at h0
  have h23 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠
      Finsupp.single (1 : Fin 2) 3 := by
    intro h
    have h0 := DFunLike.congr_fun h (0 : Fin 2)
    simp at h0
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma isAntichain_twoVarWitnessBasis :
    IsAntichain (· ≤ ·) (twoVarWitnessBasis : Set (Fin 2 →₀ ℕ)) := by
  rw [twoVarWitnessBasis_def]
  intro a ha b hb hne hle
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  have h0 : a 0 ≤ b 0 := hle 0
  have h1 : a 1 ≤ b 1 := hle 1
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact hne rfl
  · simp at h0
  · simp at h0
  · simp at h1
  · exact hne rfl
  · simp at h0
  · simp at h1
  · simp at h1
  · exact hne rfl

private lemma monomialWitnessIdeal_eq_span_twoVarWitnessBasis :
    MvPolynomial.monomialWitnessIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℤ)) ''
        (twoVarWitnessBasis : Set (Fin 2 →₀ ℕ))) := by
  rw [MvPolynomial.monomialWitnessIdeal_def, twoVarWitnessBasis_def]
  have hset :
      ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℤ)) ''
        ({Finsupp.single (0 : Fin 2) 2,
          Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
          Finsupp.single (1 : Fin 2) 3} : Finset (Fin 2 →₀ ℕ))) =
      ({MvPolynomial.X (0 : Fin 2) ^ 2,
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
        MvPolynomial.X (1 : Fin 2) ^ 3} : Set (MvPolynomial (Fin 2) ℤ)) := by
    have hx02 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℤ) =
        MvPolynomial.X (0 : Fin 2) ^ 2 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have hx01 : MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : ℤ) =
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hx13 : MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 3) (1 : ℤ) =
        MvPolynomial.X (1 : Fin 2) ^ 3 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    simp [Set.image_insert_eq, hx02, hx01, hx13]
  rw [hset]

/-- The minimal monomial basis of `MvPolynomial.monomialWitnessIdeal` is exactly
`twoVarWitnessBasis`, of cardinality `3`. -/
theorem minimalMonomialFinset_monomialWitnessIdeal :
    MvPolynomial.minimalMonomialFinset MvPolynomial.monomialWitnessIdeal = twoVarWitnessBasis ∧
      (MvPolynomial.minimalMonomialFinset MvPolynomial.monomialWitnessIdeal).card = 3 := by
  have heqSet : (twoVarWitnessBasis : Set (Fin 2 →₀ ℕ)) =
      MvPolynomial.minimalMonomialExponents MvPolynomial.monomialWitnessIdeal :=
    (MvPolynomial.isMonomialIdeal_monomialWitnessIdeal.eq_minimalMonomialExponents_iff).mpr
      ⟨isAntichain_twoVarWitnessBasis, monomialWitnessIdeal_eq_span_twoVarWitnessBasis⟩
  have heq : MvPolynomial.minimalMonomialFinset MvPolynomial.monomialWitnessIdeal =
      twoVarWitnessBasis := by
    apply Finset.coe_injective
    rw [MvPolynomial.coe_minimalMonomialFinset, heqSet]
  exact ⟨heq, heq ▸ twoVarWitnessBasis_card⟩

/-- **Dickson–Hilbert–Gordan monomial ideal finiteness package**, combining Dickson's tuple
lemma, Hilbert–Gordan finite minimal antichain generation, monomial-ideal ACC, a concrete
nontrivial two-variable monomial ideal basis, and a negative non-WQO witness on `ℕᵒᵈ`. -/
theorem dicksonLemma_monomialIdeal_finiteGen.{u, v} :
    (∀ d : ℕ, WellQuasiOrderedLE (Fin d → ℕ)) ∧
      (∀ (σ : Type u) [Finite σ], WellQuasiOrderedLE (σ →₀ ℕ)) ∧
      (∀ (σ : Type u) [Finite σ] (R : Type v) [CommSemiring R] (I : Ideal (MvPolynomial σ R)),
        MvPolynomial.IsMonomialIdeal I →
          IsAntichain (· ≤ ·) (MvPolynomial.minimalMonomialFinset I : Set (σ →₀ ℕ)) ∧
            I = Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
              (MvPolynomial.minimalMonomialFinset I : Set (σ →₀ ℕ))) ∧
            I.FG) ∧
      (∀ (σ : Type u) [Finite σ] (R : Type v) [CommSemiring R]
        (I : ℕ → Ideal (MvPolynomial σ R)),
        (∀ n : ℕ, MvPolynomial.IsMonomialIdeal (I n)) →
          (∀ n : ℕ, I n ≤ I (n + 1)) → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → I n = I N) ∧
      (MvPolynomial.IsMonomialIdeal MvPolynomial.monomialWitnessIdeal ∧
        MvPolynomial.minimalMonomialFinset MvPolynomial.monomialWitnessIdeal = twoVarWitnessBasis ∧
        (MvPolynomial.minimalMonomialFinset MvPolynomial.monomialWitnessIdeal).card = 3) ∧
      (¬ WellQuasiOrderedLE ℕᵒᵈ ∧ ¬ HasFiniteUpperBasis ℕᵒᵈ ∧ ¬ HasUpperSetACC ℕᵒᵈ) := by
  refine ⟨dickson_fin_nat, fun σ _ ↦ dickson_finsupp_nat σ,
    fun σ _ R _ I hI ↦ ?_,
    fun σ _ R _ I hmono hinc ↦ monomialIdeal_acc I hmono hinc,
    ⟨MvPolynomial.isMonomialIdeal_monomialWitnessIdeal,
      minimalMonomialFinset_monomialWitnessIdeal.1,
      minimalMonomialFinset_monomialWitnessIdeal.2⟩,
    ⟨not_wellQuasiOrderedLE_orderDual_nat,
      not_hasFiniteUpperBasis_orderDual_nat,
      not_hasUpperSetACC_orderDual_nat⟩⟩
  obtain ⟨hanti, hspan, hfg, -⟩ := hilbertGordan_monomialIdeal_minimalBasis hI
  exact ⟨hanti, hspan, hfg⟩

end DicksonAndGordan

/-! ### Section 4: Hoare Powerset Quasi-Order and Rado's 1954 Counterexample -/

section HoareAndRado

/-- The **Hoare (downward-domination) powerset quasi-order** on `Set α`: `HoareLE X Y` holds if
every `x ∈ X` is bounded above by some `y ∈ Y`. -/
def HoareLE {α : Type*} [LE α] (X Y : Set α) : Prop :=
  ∀ x ∈ X, ∃ y ∈ Y, x ≤ y

/-- Definitional characterization of `HoareLE`. -/
theorem hoareLE_def {α : Type*} [LE α] (X Y : Set α) :
    HoareLE X Y ↔ ∀ x ∈ X, ∃ y ∈ Y, x ≤ y :=
  Iff.rfl

/-- Elementwise characterization of `HoareLE`. -/
theorem hoareLE_iff {α : Type*} [LE α] {X Y : Set α} :
    HoareLE X Y ↔ ∀ x ∈ X, ∃ y ∈ Y, x ≤ y :=
  Iff.rfl

/-- The empty set is Hoare-dominated by every subset. -/
@[simp]
theorem hoareLE_empty_left {α : Type*} [LE α] (Y : Set α) : HoareLE (∅ : Set α) Y :=
  fun _ hx ↦ False.elim hx

/-- `HoareLE X ∅` holds if and only if `X = ∅`. -/
@[simp]
theorem hoareLE_empty_right_iff {α : Type*} [LE α] {X : Set α} :
    HoareLE X (∅ : Set α) ↔ X = ∅ := by
  simp [hoareLE_iff, Set.eq_empty_iff_forall_notMem]

/-- Characterization of `HoareLE {x} Y`. -/
theorem hoareLE_singleton_left_iff {α : Type*} [LE α] {x : α} {Y : Set α} :
    HoareLE ({x} : Set α) Y ↔ ∃ y ∈ Y, x ≤ y := by
  simp [hoareLE_iff]

/-- Characterization of `HoareLE X {y}`. -/
theorem hoareLE_singleton_right_iff {α : Type*} [LE α] {X : Set α} {y : α} :
    HoareLE X ({y} : Set α) ↔ ∀ x ∈ X, x ≤ y := by
  simp [hoareLE_iff]

/-- On singletons, `HoareLE {x} {y}` reduces to `x ≤ y`. -/
@[simp]
theorem hoareLE_singleton_singleton_iff {α : Type*} [LE α] {x y : α} :
    HoareLE ({x} : Set α) ({y} : Set α) ↔ x ≤ y := by
  simp [hoareLE_iff]

/-- Reflexivity of `HoareLE` on preorders. -/
theorem HoareLE.refl {α : Type*} [Preorder α] (X : Set α) : HoareLE X X :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of `HoareLE` on preorders. -/
theorem HoareLE.trans {α : Type*} [Preorder α] {X Y Z : Set α}
    (hXY : HoareLE X Y) (hYZ : HoareLE Y Z) : HoareLE X Z :=
  fun x hx ↦
    let ⟨y, hy, hxy⟩ := hXY x hx
    let ⟨z, hz, hyz⟩ := hYZ y hy
    ⟨z, hz, hxy.trans hyz⟩

/-- Scoped preorder instance for `HoareLE` on `Set α`. -/
scoped instance instIsPreorderHoareLE {α : Type*} [Preorder α] :
    IsPreorder (Set α) (HoareLE (α := α)) where
  refl := HoareLE.refl
  trans _ _ _ := HoareLE.trans

/-- Subset inclusion implies `HoareLE`. -/
theorem hoareLE_of_subset {α : Type*} [Preorder α] {X Y : Set α} (hXY : X ⊆ Y) :
    HoareLE X Y :=
  fun x hx ↦ ⟨x, hXY hx, le_rfl⟩

/-- `HoareLE X Y` holds if and only if `(lowerClosure X : Set α) ⊆ (lowerClosure Y : Set α)`. -/
theorem hoareLE_iff_lowerClosure_subset {α : Type*} [Preorder α] {X Y : Set α} :
    HoareLE X Y ↔ (lowerClosure X : Set α) ⊆ (lowerClosure Y : Set α) := by
  refine ⟨fun h z ⟨x, hx, hzx⟩ ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := h x hx
    exact ⟨y, hy, hzx.trans hxy⟩
  · exact h (subset_lowerClosure hx)

/-- `HoareLE X Y` holds if and only if `lowerClosure X ≤ lowerClosure Y` in `LowerSet α`. -/
theorem hoareLE_iff_lowerClosure_le {α : Type*} [Preorder α] {X Y : Set α} :
    HoareLE X Y ↔ lowerClosure X ≤ lowerClosure Y :=
  hoareLE_iff_lowerClosure_subset

/-- On lower sets, `HoareLE` coincides with `LowerSet` inclusion. -/
@[simp]
theorem hoareLE_lowerSet_iff {α : Type*} [Preorder α] {L₁ L₂ : LowerSet α} :
    HoareLE (L₁ : Set α) (L₂ : Set α) ↔ L₁ ≤ L₂ := by
  rw [hoareLE_iff_lowerClosure_le, L₁.lowerClosure, L₂.lowerClosure]

/-- Direct image along an order isomorphism preserves and reflects `HoareLE`. -/
theorem hoareLE_image_iff {α β : Type*} [LE α] [LE β] (e : α ≃o β) {X Y : Set α} :
    HoareLE (e '' X) (e '' Y) ↔ HoareLE X Y := by
  simp only [hoareLE_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hle⟩
    exact ⟨y, hy, e.map_rel_iff.mp hle⟩
  · rintro ⟨y, hy, hle⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, e.map_rel_iff.mpr hle⟩

/-- `HoareLE` is well-quasi-ordered on `Set α` if and only if `LowerSet α` is well-quasi-ordered. -/
theorem wellQuasiOrdered_hoareLE_iff_wellQuasiOrderedLE_lowerSet (α : Type*) [Preorder α] :
    WellQuasiOrdered (HoareLE (α := α)) ↔ WellQuasiOrderedLE (LowerSet α) := by
  constructor
  · intro hH
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨m, n, hmn, hle⟩ := hH (fun k ↦ (f k : Set α))
    exact ⟨m, n, hmn, hoareLE_lowerSet_iff.mp hle⟩
  · intro hL f
    obtain ⟨m, n, hmn, hle⟩ := @wellQuasiOrdered_le (LowerSet α) _ hL (fun k ↦ lowerClosure (f k))
    exact ⟨m, n, hmn, hoareLE_iff_lowerClosure_le.mpr hle⟩

private theorem hoareLE_nat_witness : HoareLE ({0, 2} : Set ℕ) ({3} : Set ℕ) := by
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨3, rfl, by decide⟩
  · exact ⟨3, rfl, by decide⟩

private theorem not_hoareLE_nat_witness : ¬ HoareLE ({3} : Set ℕ) ({0, 2} : Set ℕ) := by
  intro h
  obtain ⟨y, hy, hle⟩ := h 3 rfl
  rcases hy with rfl | rfl <;> omega

/-- **Positive finite-subset contrast via Higman's lemma.** For every well-quasi-ordered preorder
`Q`, the finite powerset `Finset Q` is well-quasi-ordered under `HoareLE`. -/
theorem wellQuasiOrdered_finset_hoareLE (Q : Type*) [Preorder Q] [WellQuasiOrderedLE Q] :
    WellQuasiOrdered (fun A B : Finset Q ↦ HoareLE (A : Set Q) (B : Set Q)) := by
  have hdom : WellQuasiOrdered (DominatedSubword (· ≤ · : Q → Q → Prop)) :=
    (higmanLemma_subwordEmbed_preservesWQO Q).1
  refine hdom.onFun Finset.toList ?_
  intro A B hAB x hxA
  obtain ⟨y, hyL, hxy⟩ := hAB.exists_mem_right (Finset.mem_toList.mpr hxA)
  exact ⟨y, Finset.mem_toList.mp hyL, hxy⟩

/-- On Rado's canonical ideals `Order.radoIdeal i`, `HoareLE` holds if and only if `i = j`. -/
theorem radoIdeal_hoareLE_iff {i j : ℕ} :
    HoareLE (radoIdeal i : Set RadoPoset)
      (radoIdeal j : Set RadoPoset) ↔ i = j := by
  have hL : HoareLE ((radoIdeal i).toLowerSet : Set RadoPoset)
      ((radoIdeal j).toLowerSet : Set RadoPoset) ↔
      (radoIdeal i).toLowerSet ≤ (radoIdeal j).toLowerSet :=
    hoareLE_lowerSet_iff
  exact hL.trans radoIdeal_le_radoIdeal_iff

/-- The sequence `i ↦ (Order.radoIdeal i : Set Order.RadoPoset)` is `HoareLE`-bad. -/
theorem isBadSeq_hoareLE_radoIdeal :
    IsBadSeq (HoareLE (α := RadoPoset))
      (fun i : ℕ ↦ (radoIdeal i : Set RadoPoset)) :=
  fun _ _ hmn hle ↦ hmn.ne (radoIdeal_hoareLE_iff.mp hle)

/-- The canonical Rado ideals form an infinite `HoareLE`-antichain in `Set Order.RadoPoset`. -/
theorem isAntichain_hoareLE_radoIdeal :
    IsAntichain (HoareLE (α := RadoPoset))
      (Set.range fun i : ℕ ↦ (radoIdeal i : Set RadoPoset)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
  exact hne (congrArg (fun k ↦ (radoIdeal k : Set RadoPoset))
    (radoIdeal_hoareLE_iff.mp hle))

/-- `HoareLE` fails to be well-quasi-ordered on `Set Order.RadoPoset`. -/
theorem not_wellQuasiOrdered_hoareLE_radoPoset :
    ¬ WellQuasiOrdered (HoareLE (α := RadoPoset)) := by
  rw [wellQuasiOrdered_iff_not_exists_isBadSeq]
  push Not
  exact ⟨fun i ↦ (radoIdeal i : Set RadoPoset), isBadSeq_hoareLE_radoIdeal⟩

/-- **Rado's 1954 counterexample and finite-subset contrast.** Rado's poset `Order.RadoPoset` is
well-quasi-ordered under `≤`, yet its infinite powerset fails to be well-quasi-ordered under
`HoareLE`, `LowerSet` inclusion, and `Order.SmythLE` (witnessed explicitly by the canonical ideal
antichain `Order.radoIdeal`), whereas its finite powerset `Finset Order.RadoPoset` remains
well-quasi-ordered under `HoareLE`. -/
theorem radoStructure_wqoWhosePowerset_isNotWQO :
    WellQuasiOrderedLE RadoPoset ∧
      (∀ i j : ℕ,
        HoareLE (radoIdeal i : Set RadoPoset)
          (radoIdeal j : Set RadoPoset) ↔ i = j) ∧
      IsBadSeq (HoareLE (α := RadoPoset))
        (fun i : ℕ ↦ (radoIdeal i : Set RadoPoset)) ∧
      IsAntichain (HoareLE (α := RadoPoset))
        (Set.range fun i : ℕ ↦ (radoIdeal i : Set RadoPoset)) ∧
      ¬ WellQuasiOrdered (HoareLE (α := RadoPoset)) ∧
      ¬ WellQuasiOrderedLE (LowerSet RadoPoset) ∧
      ¬ WellQuasiOrdered (SmythLE (α := RadoPoset)) ∧
      WellQuasiOrdered
        (fun A B : Finset RadoPoset ↦
          HoareLE (A : Set RadoPoset) (B : Set RadoPoset)) := by
  have : WellQuasiOrderedLE RadoPoset := wellQuasiOrderedLE_radoPoset
  exact ⟨wellQuasiOrderedLE_radoPoset,
    fun _ _ ↦ radoIdeal_hoareLE_iff,
    isBadSeq_hoareLE_radoIdeal,
    isAntichain_hoareLE_radoIdeal,
    not_wellQuasiOrdered_hoareLE_radoPoset,
    not_wellQuasiOrderedLE_lowerSet_radoPoset,
    not_wellQuasiOrdered_smythLE_radoPoset,
    wellQuasiOrdered_finset_hoareLE RadoPoset⟩

end HoareAndRado

end PaperLib.Order.WellFounded
