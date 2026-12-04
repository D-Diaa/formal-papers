/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.Katona
public import PaperLib.Combinatorics.SetFamily.Wilson

/-!
# Union-Bounded Set Families and Katona's Theorem

This module develops the theory of $s$-union set families (`Set.IsUnionBounded s 𝒜`),
complementarity duality with $t$-intersecting families (`Set.IsTIntersecting`), Katona's exact
complementary-layer pairing inequality with its equality rigidity characterization, and Katona's
1964 non-uniform $s$-union theorem together with full extremal equality rigidity. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Set.IsUnionBounded`: the $s$-union property `#(A ∪ B) ≤ s` for all `A, B ∈ 𝒜`.
* `Finset.katonaUnionBound`: Katona's extremal size bound for $s$-union families on an $n$-element
  ground set (`2 ≤ s ≤ n - 2`).
* `Finset.katonaUnionEvenFamily`: extremal $(2d)$-union family `{A : Finset α | #A ≤ d}`.
* `Finset.katonaUnionOddFamily`: extremal $(2d + 1)$-union family centered at `y : α`, consisting of
  all subsets of size at most `d` together with all `(d + 1)`-subsets containing `y`.

## Main results

* `Finset.isUnionBounded_compls_iff_isTIntersecting`,
  `Finset.isTIntersecting_compls_iff_isUnionBounded`,
  `Finset.IsUnionBounded.slice_isTIntersecting`,
  `Finset.IsUnionBounded.crossIntersecting_slices`: complement duality with $(n - s)$-intersecting
  families and slice intersection properties.
* `Finset.card_slice_add_card_slice_le_choose_of_isUnionBounded`,
  `Finset.card_slice_add_card_slice_eq_choose_iff_of_isUnionBounded`: Katona's $s$-union
  complementary-layer pairing bound `#(ℱ # i) + #(ℱ # (s + 1 - i)) ≤ n.choose i` and its exact
  equality characterization `ℱ # i = univ.powersetCard i ∧ ℱ # (s + 1 - i) = ∅`.
* `Finset.card_le_katonaUnionBound_of_isUnionBounded`,
  `Finset.card_eq_katonaUnionBound_iff_of_isUnionBounded`: Katona's 1964 non-uniform $s$-union
  theorem for $2 \le s \le n - 2$ and its complete extremal equality rigidity.
* `Finset.exists_unionBounded_witness_fin_four`,
  `Finset.exists_unionBounded_witness_fin_five`,
  `Finset.exists_unionBounded_threshold_counterexample_fin_four`: concrete even attainment, odd
  attainment, and `s + 2 ≤ n` sharpness witnesses on `Fin 4` and `Fin 5`.

## References

* Gy. Katona, *Intersection theorems for systems of finite sets*, Acta Math. Acad. Sci. Hungar. 15
  (1964), no. 3–4, 329–337, doi:10.1007/bf01897141.
* D. J. Kleitman, *Families of non-disjoint subsets*, J. Combin. Theory 1 (1966), no. 1, 153–155,
  doi:10.1016/s0021-9800(66)80012-1.
* K. Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications 65, Cambridge
  University Press, 1997, doi:10.1017/cbo9780511574719.
* P. Frankl and N. Tokushige, *Extremal Problems for Finite Sets*, Student Mathematical Library
  86, American Mathematical Society, 2018, doi:10.1090/stml/086.

## Tags

set family, union-bounded, Katona theorem, t-intersecting, extremal combinatorics
-/

public section

open Finset
open scoped FinsetFamily

/-! ### 1. Union-bounded set families and complement duality -/

namespace Set

section UnionBounded

variable {α : Type*} [DecidableEq α] {s : ℕ} {𝒜 : Set (Finset α)}

/-- A set family `𝒜` has the *`s`-union property* (`IsUnionBounded s`) if `#(A ∪ B) ≤ s` for all
`A, B ∈ 𝒜`. -/
@[expose] def IsUnionBounded (s : ℕ) (𝒜 : Set (Finset α)) : Prop :=
  ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → #(A ∪ B) ≤ s

/-- Definitional unfolding of `Set.IsUnionBounded`. -/
theorem isUnionBounded_def (s : ℕ) (𝒜 : Set (Finset α)) :
    IsUnionBounded s 𝒜 = (∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → #(A ∪ B) ≤ s) := rfl

/-- Characterization of `Set.IsUnionBounded`. -/
@[grind =] theorem isUnionBounded_iff :
    𝒜.IsUnionBounded s ↔ ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → #(A ∪ B) ≤ s := Iff.rfl

/-- The empty family is `s`-union for every `s`. -/
@[simp] theorem isUnionBounded_empty (s : ℕ) :
    (∅ : Set (Finset α)).IsUnionBounded s := fun _ hA ↦ (Set.notMem_empty _ hA).elim

/-- Antitonicity of `Set.IsUnionBounded` in the family argument. -/
theorem IsUnionBounded.mono_right {ℬ : Set (Finset α)} (hsub : ℬ ⊆ 𝒜)
    (h𝒜 : 𝒜.IsUnionBounded s) : ℬ.IsUnionBounded s :=
  fun _A hA _B hB ↦ h𝒜 (hsub hA) (hsub hB)

/-- Monotonicity of `Set.IsUnionBounded` in the bound `s`. -/
theorem IsUnionBounded.mono {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (h𝒜 : 𝒜.IsUnionBounded s₁) :
    𝒜.IsUnionBounded s₂ :=
  fun _A hA _B hB ↦ (h𝒜 hA hB).trans hle

/-- Every member of an `s`-union family has cardinality at most `s`. -/
theorem IsUnionBounded.card_le_of_mem (h𝒜 : 𝒜.IsUnionBounded s) {A : Finset α} (hA : A ∈ 𝒜) :
    #A ≤ s := by
  simpa [Finset.union_self] using h𝒜 hA hA

end UnionBounded

end Set

namespace Finset

section DualityAndSlices

variable {α : Type*} [DecidableEq α]

/-- Complement duality: `ℱᶜˢ` is `s`-union iff `ℱ` is `(Fintype.card α - s)`-intersecting
(when `s ≤ Fintype.card α`). -/
theorem isUnionBounded_compls_iff_isTIntersecting [Fintype α] {s : ℕ} (hs : s ≤ Fintype.card α)
    {ℱ : Finset (Finset α)} :
    (ℱᶜˢ : Set (Finset α)).IsUnionBounded s ↔
      (ℱ : Set (Finset α)).IsTIntersecting (Fintype.card α - s) := by
  constructor
  · intro hu A hA B hB
    have hAc : Aᶜ ∈ ℱᶜˢ := by rw [mem_compls, compl_compl]; exact hA
    have hBc : Bᶜ ∈ ℱᶜˢ := by rw [mem_compls, compl_compl]; exact hB
    have hle := hu hAc hBc
    rw [← compl_inter, card_compl] at hle
    have hinter : #(A ∩ B) ≤ Fintype.card α := (A ∩ B).card_le_univ
    omega
  · intro ht A' hA' B' hB'
    have hA : A'ᶜ ∈ ℱ := by simpa [compl_compl] using mem_compls.mp hA'
    have hB : B'ᶜ ∈ ℱ := by simpa [compl_compl] using mem_compls.mp hB'
    have hge := ht hA hB
    rw [← compl_union, card_compl] at hge
    have hu : #(A' ∪ B') ≤ Fintype.card α := (A' ∪ B').card_le_univ
    omega

/-- Complement duality: `ℱᶜˢ` is `(Fintype.card α - s)`-intersecting iff `ℱ` is `s`-union
(when `s ≤ Fintype.card α`). -/
theorem isTIntersecting_compls_iff_isUnionBounded [Fintype α] {s : ℕ} (hs : s ≤ Fintype.card α)
    {ℱ : Finset (Finset α)} :
    (ℱᶜˢ : Set (Finset α)).IsTIntersecting (Fintype.card α - s) ↔
      (ℱ : Set (Finset α)).IsUnionBounded s := by
  have h := isUnionBounded_compls_iff_isTIntersecting hs (ℱ := ℱᶜˢ)
  simpa [compls_compls] using h.symm

/-- Any `k`-slice of an `s`-union family with `s + t ≤ 2 * k` is `t`-intersecting. -/
theorem IsUnionBounded.slice_isTIntersecting {s t k : ℕ} (hst : s + t ≤ 2 * k)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    ((ℱ # k : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t := by
  intro A hA B hB
  obtain ⟨hAℱ, hAk⟩ := mem_slice.mp hA
  obtain ⟨hBℱ, hBk⟩ := mem_slice.mp hB
  have hu := hℱ hAℱ hBℱ
  have hcu := card_union_add_card_inter A B
  rw [hAk, hBk] at hcu
  omega

/-- Slices `ℱ # i` and `ℱ # j` of an `s`-union family with `s < i + j` are cross-intersecting. -/
theorem IsUnionBounded.crossIntersecting_slices {s i j : ℕ} (hs : s < i + j)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    Set.CrossIntersecting ((ℱ # i : Finset (Finset α)) : Set (Finset α))
      ((ℱ # j : Finset (Finset α)) : Set (Finset α)) := by
  intro A hA B hB hdisj
  obtain ⟨hAℱ, hAi⟩ := mem_slice.mp hA
  obtain ⟨hBℱ, hBj⟩ := mem_slice.mp hB
  have hu := hℱ hAℱ hBℱ
  rw [card_union_of_disjoint hdisj, hAi, hBj] at hu
  omega

end DualityAndSlices

/-! ### 2. Katona's `s`-union layer pairing inequality and equality rigidity -/

section KatonaUnionPairing

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma card_slice_add_card_slice_and_strict {s i : ℕ}
    (hsn : s + 2 ≤ Fintype.card α) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ s) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    #(ℱ # i) + #(ℱ # (s + 1 - i)) ≤ (Fintype.card α).choose i ∧
      ((ℱ # (s + 1 - i)).Nonempty →
        #(ℱ # i) + #(ℱ # (s + 1 - i)) < (Fintype.card α).choose i) := by
  -- Step 1: dualize the upper slice `ℱ # (s + 1 - i)` into a `k`-uniform `t`-intersecting family.
  set n := Fintype.card α
  set t := n - s
  set j := s + 1 - i
  set k := n - j
  have ht2 : 2 ≤ t := by omega
  have htk : t ≤ k := by omega
  have hℱc_tint : (ℱᶜˢ : Set (Finset α)).IsTIntersecting t :=
    (isTIntersecting_compls_iff_isUnionBounded (by omega : s ≤ n)).mpr hℱ
  let 𝒜 : Finset (Finset α) := (ℱ # j)ᶜˢ
  have h𝒜_sz : (𝒜 : Set (Finset α)).Sized k := by
    intro C hC
    have hFc : Cᶜ ∈ ℱ # j := mem_compls.mp hC
    rw [mem_slice] at hFc
    rw [← compl_compl C, card_compl, hFc.2]
  have h𝒜_tint : (𝒜 : Set (Finset α)).IsTIntersecting t :=
    hℱc_tint.mono_right fun C hC ↦ by
      rw [mem_coe, mem_compls]
      exact slice_subset (mem_compls.mp (mem_coe.mp hC))
  -- Step 2: apply Katona's intersection shadow bound to `𝒜`.
  have hkat := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting
    (by omega : 1 ≤ t) htk h𝒜_sz h𝒜_tint
  have hk_sub : k - t + 1 = i := by omega
  rw [hk_sub, show #𝒜 = #(ℱ # j) from card_compls (ℱ # j)] at hkat
  have hle_shad : #(ℱ # j) ≤ #(∂^[t - 1] 𝒜) :=
    Nat.le_of_mul_le_mul_left (hkat.trans (Nat.mul_le_mul_right _ (by omega : i ≤ k)))
      (by omega : 0 < k)
  -- Step 3: show `∂^[t - 1] 𝒜` is `i`-uniform and disjoint from `ℱ # i`.
  have hshad_sz : (∂^[t - 1] 𝒜 : Set (Finset α)).Sized i := by
    have h := h𝒜_sz.shadow_iterate (k := t - 1)
    rwa [show k - (t - 1) = i by omega] at h
  have hdisj : Disjoint (ℱ # i) (∂^[t - 1] 𝒜) := by
    rw [disjoint_left]
    intro A hA hS
    obtain ⟨B, hB, hAB, -⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hS
    have hBc : Bᶜ ∈ ℱ # j := by simpa [𝒜, mem_compls, compl_compl] using hB
    have hu := hℱ (slice_subset hA) (slice_subset hBc)
    have hdisj_AB : Disjoint A (Bᶜ) := disjoint_compl_right.mono_left hAB
    rw [card_union_of_disjoint hdisj_AB, (mem_slice.mp hA).2, (mem_slice.mp hBc).2] at hu
    omega
  have hunion_le : #(ℱ # i) + #(∂^[t - 1] 𝒜) ≤ n.choose i := by
    have hsz : ((ℱ # i ∪ ∂^[t - 1] 𝒜 : Finset (Finset α)) : Set (Finset α)).Sized i := by
      rw [coe_union, Set.sized_union]
      exact ⟨sized_slice, hshad_sz⟩
    rw [← card_union_of_disjoint hdisj]
    exact hsz.card_le
  -- Step 4: conclude the pairing bound and strictness when `ℱ # j` is nonempty (since `i < k`).
  refine ⟨by omega, fun hne ↦ ?_⟩
  have hpos : 0 < #(ℱ # j) := hne.card_pos
  have hik : i < k := by omega
  have hlt_shad : #(ℱ # j) < #(∂^[t - 1] 𝒜) := by
    by_contra! hge
    nlinarith
  omega

/-- **Katona's $s$-Union Layer Pairing Inequality**: for `s + 2 ≤ Fintype.card α`,
`1 ≤ i`, `2 * i ≤ s`, and any `s`-union family `ℱ : Finset (Finset α)`,
`#(ℱ # i) + #(ℱ # (s + 1 - i)) ≤ (Fintype.card α).choose i`. -/
theorem card_slice_add_card_slice_le_choose_of_isUnionBounded {s i : ℕ}
    (hsn : s + 2 ≤ Fintype.card α) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ s) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    #(ℱ # i) + #(ℱ # (s + 1 - i)) ≤ (Fintype.card α).choose i :=
  (card_slice_add_card_slice_and_strict hsn hi1 hi2 hℱ).1

/-- **Katona's $s$-Union Layer Pairing Equality Rigidity**: under the hypotheses of
`card_slice_add_card_slice_le_choose_of_isUnionBounded`, equality holds iff `ℱ # i` is the entire
`i`-slice `univ.powersetCard i` and `ℱ # (s + 1 - i) = ∅`. -/
theorem card_slice_add_card_slice_eq_choose_iff_of_isUnionBounded {s i : ℕ}
    (hsn : s + 2 ≤ Fintype.card α) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ s) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    #(ℱ # i) + #(ℱ # (s + 1 - i)) = (Fintype.card α).choose i ↔
      ℱ # i = univ.powersetCard i ∧ ℱ # (s + 1 - i) = ∅ := by
  have hpair := card_slice_add_card_slice_and_strict hsn hi1 hi2 hℱ
  constructor
  · intro heq
    have hemp : ℱ # (s + 1 - i) = ∅ := by
      by_contra hne
      exact (hpair.2 (nonempty_iff_ne_empty.mpr hne)).ne heq
    have hcard_i : #(ℱ # i) = (Fintype.card α).choose i := by
      rw [hemp, card_empty, add_zero] at heq; exact heq
    have hsub : ℱ # i ⊆ univ.powersetCard i := fun A hA ↦
      mem_powersetCard.mpr ⟨subset_univ A, (mem_slice.mp hA).2⟩
    refine ⟨eq_of_subset_of_card_le hsub ?_, hemp⟩
    rw [card_powersetCard, card_univ, hcard_i]
  · rintro ⟨hfull, hemp⟩
    rw [hfull, hemp, card_powersetCard, card_univ, card_empty, add_zero]

end KatonaUnionPairing

/-! ### 3. Katona's $s$-union theorem and equality rigidity -/

section KatonaUnionTheorem

/-- Katona's extremal bound `katonaUnionBound n s` for `s`-union families on an `n`-element ground
set (`2 ≤ s ≤ n - 2`): `∑ i ∈ Icc 0 (s / 2), n.choose i` when `s` is even, and
`(∑ i ∈ Icc 0 (s / 2), n.choose i) + (n - 1).choose (s / 2)` when `s` is odd. -/
@[expose] def katonaUnionBound (n s : ℕ) : ℕ :=
  if Even s then ∑ i ∈ Icc 0 (s / 2), n.choose i
  else (∑ i ∈ Icc 0 (s / 2), n.choose i) + (n - 1).choose (s / 2)

/-- Definitional unfolding of `Finset.katonaUnionBound`. -/
theorem katonaUnionBound_def (n s : ℕ) :
    katonaUnionBound n s =
      if Even s then ∑ i ∈ Icc 0 (s / 2), n.choose i
      else (∑ i ∈ Icc 0 (s / 2), n.choose i) + (n - 1).choose (s / 2) := rfl

/-- Evaluation of `Finset.katonaUnionBound` when `s` is even. -/
theorem katonaUnionBound_of_even {n s : ℕ} (h : Even s) :
    katonaUnionBound n s = ∑ i ∈ Icc 0 (s / 2), n.choose i := by
  rw [katonaUnionBound_def, ite_eq_left h]

/-- Evaluation of `Finset.katonaUnionBound` when `s` is odd. -/
theorem katonaUnionBound_of_odd {n s : ℕ} (h : Odd s) :
    katonaUnionBound n s = (∑ i ∈ Icc 0 (s / 2), n.choose i) + (n - 1).choose (s / 2) := by
  rw [katonaUnionBound_def, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

/-- Katona's extremal `2d`-union family on `α`: all subsets `A : Finset α` with `#A ≤ d`. -/
@[expose] def katonaUnionEvenFamily (α : Type*) [Fintype α] (d : ℕ) : Finset (Finset α) :=
  {A : Finset α | #A ≤ d}

/-- Definitional unfolding of `Finset.katonaUnionEvenFamily`. -/
theorem katonaUnionEvenFamily_def (α : Type*) [Fintype α] (d : ℕ) :
    katonaUnionEvenFamily α d = ({A : Finset α | #A ≤ d} : Finset (Finset α)) := rfl

/-- Membership characterization for `Finset.katonaUnionEvenFamily`. -/
@[simp, grind =] theorem mem_katonaUnionEvenFamily {α : Type*} [Fintype α] {d : ℕ}
    {A : Finset α} :
    A ∈ katonaUnionEvenFamily α d ↔ #A ≤ d := by
  simp [katonaUnionEvenFamily_def]

/-- `katonaUnionEvenFamily α d` has the `(2 * d)`-union property. -/
theorem isUnionBounded_katonaUnionEvenFamily (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) :
    (katonaUnionEvenFamily α d : Set (Finset α)).IsUnionBounded (2 * d) := by
  intro A hA B hB
  rw [mem_coe, mem_katonaUnionEvenFamily] at hA hB
  have hcu := card_union_le A B
  omega

/-- Exact cardinality of `Finset.katonaUnionEvenFamily α d`. -/
theorem card_katonaUnionEvenFamily (α : Type*) [Fintype α] (d : ℕ) :
    #(katonaUnionEvenFamily α d) = ∑ i ∈ Icc 0 d, (Fintype.card α).choose i := by
  classical
  have hbi : katonaUnionEvenFamily α d = (Icc 0 d).biUnion fun i ↦ univ.powersetCard i := by
    ext A
    simp only [mem_katonaUnionEvenFamily, mem_biUnion, mem_Icc, mem_powersetCard_univ]
    exact ⟨fun h ↦ ⟨#A, ⟨Nat.zero_le _, h⟩, rfl⟩, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi.2⟩
  rw [hbi, card_biUnion]
  · exact sum_congr rfl fun i _ ↦ by rw [card_powersetCard, card_univ]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [disjoint_left]; intro A hAi hAj
    rw [mem_powersetCard_univ] at hAi hAj
    exact hij (hAi.symm.trans hAj)

/-- Katona's extremal `(2d + 1)`-union family on `α` centered at `y : α`: all subsets of size at
most `d` together with all `(d + 1)`-subsets containing `y`. -/
@[expose] def katonaUnionOddFamily {α : Type*} [Fintype α] [DecidableEq α] (y : α) (d : ℕ) :
    Finset (Finset α) :=
  katonaUnionEvenFamily α d ∪ PaperLib.Finset.starFamily y (d + 1)

/-- Definitional unfolding of `Finset.katonaUnionOddFamily`. -/
theorem katonaUnionOddFamily_def {α : Type*} [Fintype α] [DecidableEq α] (y : α) (d : ℕ) :
    katonaUnionOddFamily y d =
      katonaUnionEvenFamily α d ∪ PaperLib.Finset.starFamily y (d + 1) := rfl

/-- Membership characterization for `Finset.katonaUnionOddFamily`. -/
@[simp, grind =] theorem mem_katonaUnionOddFamily {α : Type*} [Fintype α] [DecidableEq α]
    {y : α} {d : ℕ} {A : Finset α} :
    A ∈ katonaUnionOddFamily y d ↔ #A ≤ d ∨ (#A = d + 1 ∧ y ∈ A) := by
  simp [katonaUnionOddFamily_def, mem_katonaUnionEvenFamily, PaperLib.Finset.mem_starFamily]

/-- `katonaUnionOddFamily y d` has the `(2 * d + 1)`-union property. -/
theorem isUnionBounded_katonaUnionOddFamily {α : Type*} [Fintype α] [DecidableEq α]
    (y : α) (d : ℕ) :
    (katonaUnionOddFamily y d : Set (Finset α)).IsUnionBounded (2 * d + 1) := by
  intro A hA B hB
  rw [mem_coe, mem_katonaUnionOddFamily] at hA hB
  have hle : #(A ∪ B) ≤ #A + #B := card_union_le A B
  rcases hA with hAd | ⟨hA1, hyA⟩ <;> rcases hB with hBd | ⟨hB1, hyB⟩
  · omega
  · omega
  · omega
  · have hy_inter : y ∈ A ∩ B := mem_inter.mpr ⟨hyA, hyB⟩
    have hpos : 1 ≤ #(A ∩ B) := card_pos.mpr ⟨y, hy_inter⟩
    have hcu := card_union_add_card_inter A B
    omega

/-- Exact cardinality of `Finset.katonaUnionOddFamily y d`. -/
theorem card_katonaUnionOddFamily {α : Type*} [Fintype α] [DecidableEq α] (y : α) (d : ℕ) :
    #(katonaUnionOddFamily y d) =
      (∑ i ∈ Icc 0 d, (Fintype.card α).choose i) + (Fintype.card α - 1).choose d := by
  have hdisj : Disjoint (katonaUnionEvenFamily α d) (PaperLib.Finset.starFamily y (d + 1)) := by
    rw [disjoint_left]; intro A h1 h2
    rw [mem_katonaUnionEvenFamily] at h1
    rw [PaperLib.Finset.mem_starFamily] at h2
    omega
  rw [katonaUnionOddFamily_def, card_union_of_disjoint hdisj,
    card_katonaUnionEvenFamily α d,
    PaperLib.Finset.card_starFamily y (by omega : 1 ≤ d + 1)]
  rfl

section RigidityProof

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma sum_choose_Icc_zero (n d : ℕ) :
    ∑ i ∈ Icc 0 d, n.choose i = 1 + ∑ i ∈ Icc 1 d, n.choose i := by
  have h0d : insert 0 (Icc 1 d) = Icc 0 d := by
    ext i; simp only [mem_insert, mem_Icc]; omega
  rw [← h0d, sum_insert (by simp), Nat.choose_zero_right]

private lemma sum_card_slice_eq_of_isUnionBounded {s : ℕ} {ℱ : Finset (Finset α)}
    (hs : s ≤ Fintype.card α) (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    #ℱ = #(ℱ # 0) + ∑ i ∈ Icc 1 s, #(ℱ # i) := by
  have htot := sum_card_slice ℱ
  have hzero : ∀ j, s < j → #(ℱ # j) = 0 := fun j hj ↦ by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro A hA
    have hcard := hℱ.card_le_of_mem (slice_subset hA)
    rw [(mem_slice.mp hA).2] at hcard
    omega
  have hunion : Icc 0 s ∪ Ioo s (Fintype.card α + 1) = Iic (Fintype.card α) := by
    ext j; simp only [mem_union, mem_Icc, mem_Ioo, mem_Iic]; omega
  have hdisj : Disjoint (Icc 0 s) (Ioo s (Fintype.card α + 1)) := by
    rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1; rw [mem_Ioo] at h2; omega
  have hrest : ∑ j ∈ Ioo s (Fintype.card α + 1), #(ℱ # j) = 0 :=
    sum_eq_zero fun j hj ↦ hzero j (mem_Ioo.mp hj).1
  rw [← hunion, sum_union hdisj, hrest, add_zero] at htot
  have h0s : insert 0 (Icc 1 s) = Icc 0 s := by
    ext j; simp only [mem_insert, mem_Icc]; omega
  rw [← h0s, sum_insert (by simp)] at htot
  exact htot.symm

omit [Fintype α] [DecidableEq α] in
private lemma sum_slice_reflect (ℱ : Finset (Finset α)) {d m : ℕ} (hdm : d + 1 ≤ m) :
    ∑ j ∈ Icc (m - d) (m - 1), #(ℱ # j) = ∑ i ∈ Icc 1 d, #(ℱ # (m - i)) := by
  refine sum_nbij' (fun j ↦ m - j) (fun i ↦ m - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_Icc] at hj ⊢; omega
  · intro i hi; rw [mem_Icc] at hi ⊢; omega
  · intro j hj; rw [mem_Icc] at hj; exact Nat.sub_sub_self (by omega)
  · intro i hi; rw [mem_Icc] at hi; exact Nat.sub_sub_self (by omega)
  · intro j hj; rw [mem_Icc] at hj; rw [Nat.sub_sub_self (by omega)]

private lemma sum_slice_even_decomp {d : ℕ} {ℱ : Finset (Finset α)}
    (h2d : 2 * d ≤ Fintype.card α) (hℱ : (ℱ : Set (Finset α)).IsUnionBounded (2 * d)) :
    #ℱ = #(ℱ # 0) + ∑ i ∈ Icc 1 d, (#(ℱ # i) + #(ℱ # (2 * d + 1 - i))) := by
  have hbase := sum_card_slice_eq_of_isUnionBounded h2d hℱ
  have hsplit : Icc 1 d ∪ Icc (d + 1) (2 * d) = Icc 1 (2 * d) := by
    ext j; simp only [mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 d) (Icc (d + 1) (2 * d)) := by
    rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
  have hbij : ∑ j ∈ Icc (d + 1) (2 * d), #(ℱ # j) =
      ∑ i ∈ Icc 1 d, #(ℱ # (2 * d + 1 - i)) := by
    simpa [show 2 * d + 1 - d = d + 1 by omega] using
      sum_slice_reflect ℱ (d := d) (m := 2 * d + 1) (by omega)
  rw [hbase, ← hsplit, sum_union hdisj, hbij, ← sum_add_distrib]

private lemma sum_slice_odd_decomp {d : ℕ} {ℱ : Finset (Finset α)}
    (h2d : 2 * d + 1 ≤ Fintype.card α) (hℱ : (ℱ : Set (Finset α)).IsUnionBounded (2 * d + 1)) :
    #ℱ = #(ℱ # 0) + ∑ i ∈ Icc 1 d, (#(ℱ # i) + #(ℱ # (2 * d + 1 + 1 - i))) +
      #(ℱ # (d + 1)) := by
  have hbase := sum_card_slice_eq_of_isUnionBounded h2d hℱ
  have h1 : Icc 1 d ∪ Icc (d + 2) (2 * d + 1) = (Icc 1 (2 * d + 1)).erase (d + 1) := by
    ext j; simp only [mem_union, mem_Icc, mem_erase]; omega
  have hdisj : Disjoint (Icc 1 d) (Icc (d + 2) (2 * d + 1)) := by
    rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
  have hd1_mem : d + 1 ∈ Icc 1 (2 * d + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hbij : ∑ j ∈ Icc (d + 2) (2 * d + 1), #(ℱ # j) =
      ∑ i ∈ Icc 1 d, #(ℱ # (2 * d + 1 + 1 - i)) := by
    simpa [show 2 * d + 1 + 1 - d = d + 2 by omega] using
      sum_slice_reflect ℱ (d := d) (m := 2 * d + 1 + 1) (by omega)
  rw [hbase, ← add_sum_erase (Icc 1 (2 * d + 1)) (fun i ↦ #(ℱ # i)) hd1_mem,
    ← h1, sum_union hdisj, hbij, ← sum_add_distrib]
  omega

omit [Fintype α] [DecidableEq α] in
private lemma card_slice_zero_le_one (ℱ : Finset (Finset α)) : #(ℱ # 0) ≤ 1 :=
  card_le_one.mpr fun _A hA _B hB ↦
    (card_eq_zero.mp (mem_slice.mp hA).2).trans (card_eq_zero.mp (mem_slice.mp hB).2).symm

omit [DecidableEq α] in
private lemma slice_zero_eq_iff (ℱ : Finset (Finset α)) :
    #(ℱ # 0) = 1 ↔ ℱ # 0 = univ.powersetCard 0 := by
  have hsub : ℱ # 0 ⊆ univ.powersetCard 0 := fun A hA ↦
    mem_powersetCard.mpr ⟨subset_univ A, (mem_slice.mp hA).2⟩
  refine ⟨fun h ↦ eq_of_subset_of_card_le hsub (by simpa using h.ge), fun h ↦ by simp [h]⟩

private lemma sum_paired_slices_le {s d : ℕ} (hsn : s + 2 ≤ Fintype.card α) (h2d : 2 * d ≤ s)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    ∑ i ∈ Icc 1 d, (#(ℱ # i) + #(ℱ # (s + 1 - i))) ≤ ∑ i ∈ Icc 1 d, (Fintype.card α).choose i :=
  sum_le_sum fun i hi ↦ card_slice_add_card_slice_le_choose_of_isUnionBounded hsn
    (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hℱ

private lemma eq_powersetCard_and_empty_of_sum_paired_slices_eq {s d : ℕ}
    (hsn : s + 2 ≤ Fintype.card α) (h2d : 2 * d ≤ s) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s)
    (hsum : ∑ i ∈ Icc 1 d, (#(ℱ # i) + #(ℱ # (s + 1 - i))) =
      ∑ i ∈ Icc 1 d, (Fintype.card α).choose i) :
    ∀ i ∈ Icc 1 d, ℱ # i = univ.powersetCard i ∧ ℱ # (s + 1 - i) = ∅ := by
  have hle_i : ∀ i ∈ Icc 1 d, #(ℱ # i) + #(ℱ # (s + 1 - i)) ≤ (Fintype.card α).choose i :=
    fun i hi ↦ card_slice_add_card_slice_le_choose_of_isUnionBounded hsn (mem_Icc.mp hi).1
      (by have := (mem_Icc.mp hi).2; omega) hℱ
  intro i hi
  have hi_eq : #(ℱ # i) + #(ℱ # (s + 1 - i)) = (Fintype.card α).choose i :=
    (sum_eq_sum_iff_of_le (s := Icc 1 d) hle_i).mp hsum i hi
  exact (card_slice_add_card_slice_eq_choose_iff_of_isUnionBounded hsn
    (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hℱ).mp hi_eq

private lemma card_slice_middle_le {d : ℕ} (hsn : 2 * d + 1 + 2 ≤ Fintype.card α)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).IsUnionBounded (2 * d + 1)) :
    #(ℱ # (d + 1)) ≤ (Fintype.card α - 1).choose d := by
  have hmid_int : ((ℱ # (d + 1) : Finset (Finset α)) : Set (Finset α)).Intersecting :=
    Set.isTIntersecting_one_iff.mp (IsUnionBounded.slice_isTIntersecting (by omega) hℱ)
  have hmid := PaperLib.Finset.card_le_choose_pred_of_sized_intersecting (by omega : 1 ≤ d + 1)
    (by omega : 2 * (d + 1) ≤ Fintype.card α) (sized_slice (𝒜 := ℱ) (r := d + 1)) hmid_int
  simpa only [Nat.add_sub_cancel] using hmid

omit [DecidableEq α] in
private lemma mem_of_card_le_of_slices_full {d : ℕ} {ℱ : Finset (Finset α)}
    (h0_eq : #(ℱ # 0) = 1) (hfull : ∀ i ∈ Icc 1 d, ℱ # i = univ.powersetCard i)
    {A : Finset α} (hAd : #A ≤ d) : A ∈ ℱ := by
  rcases Nat.eq_zero_or_pos #A with hA0 | hApos
  · have hA_sl : A ∈ ℱ # 0 := by
      rw [(slice_zero_eq_iff ℱ).mp h0_eq, mem_powersetCard_univ]; exact hA0
    exact slice_subset hA_sl
  · have hA_sl : A ∈ ℱ # #A := by
      rw [hfull #A (mem_Icc.mpr ⟨hApos, hAd⟩), mem_powersetCard_univ]
    exact slice_subset hA_sl

omit [Fintype α] [DecidableEq α] in
private lemma notMem_of_card_range_of_slices_empty {s d : ℕ} {ℱ : Finset (Finset α)}
    (hemp : ∀ i ∈ Icc 1 d, ℱ # (s + 1 - i) = ∅)
    {A : Finset α} (hlo : s + 1 - d ≤ #A) (hhi : #A ≤ s) : A ∉ ℱ := by
  intro hA
  have hi_mem : s + 1 - #A ∈ Icc 1 d := mem_Icc.mpr ⟨by omega, by omega⟩
  have hmem_sl : A ∈ ℱ # (s + 1 - (s + 1 - #A)) := by
    rw [show s + 1 - (s + 1 - #A) = #A by omega]
    exact mem_slice.mpr ⟨hA, rfl⟩
  rw [hemp _ hi_mem] at hmem_sl
  exact notMem_empty A hmem_sl

private lemma eq_katonaUnionEvenFamily_of_card_eq {d : ℕ}
    (hsn : 2 * d + 2 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsUnionBounded (2 * d))
    (heq : #ℱ = ∑ i ∈ Icc 0 d, (Fintype.card α).choose i) :
    ℱ = katonaUnionEvenFamily α d := by
  -- Step 1: force equality in the `0`-slice and every paired layer `1 ≤ i ≤ d`.
  have hdec := sum_slice_even_decomp (by omega : 2 * d ≤ Fintype.card α) hℱ
  have h0 := card_slice_zero_le_one ℱ
  have hsum_le := sum_paired_slices_le hsn (le_refl (2 * d)) hℱ
  rw [sum_choose_Icc_zero] at heq
  have h0_eq : #(ℱ # 0) = 1 := by omega
  have hsum_eq : ∑ i ∈ Icc 1 d, (#(ℱ # i) + #(ℱ # (2 * d + 1 - i))) =
      ∑ i ∈ Icc 1 d, (Fintype.card α).choose i := by omega
  have h_each := eq_powersetCard_and_empty_of_sum_paired_slices_eq hsn (le_refl (2 * d)) hℱ hsum_eq
  -- Step 2: identify `ℱ` elementwise with `{A | #A ≤ d}`.
  ext A
  rw [mem_katonaUnionEvenFamily]
  refine ⟨fun hA ↦ ?_, mem_of_card_le_of_slices_full h0_eq (fun i hi ↦ (h_each i hi).1)⟩
  by_contra! hlt
  exact notMem_of_card_range_of_slices_empty (fun i hi ↦ (h_each i hi).2)
    (by omega) (hℱ.card_le_of_mem hA) hA

private lemma exists_eq_katonaUnionOddFamily_of_card_eq {d : ℕ}
    (hsn : 2 * d + 1 + 2 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsUnionBounded (2 * d + 1))
    (heq : #ℱ = (∑ i ∈ Icc 0 d, (Fintype.card α).choose i) + (Fintype.card α - 1).choose d) :
    ∃ y : α, ℱ = katonaUnionOddFamily y d := by
  -- Step 1: force equality in the `0`-slice, every paired layer `1 ≤ i ≤ d`, and the middle slice.
  have hdec := sum_slice_odd_decomp (by omega : 2 * d + 1 ≤ Fintype.card α) hℱ
  have h0 := card_slice_zero_le_one ℱ
  have hsum_le := sum_paired_slices_le hsn (by omega : 2 * d ≤ 2 * d + 1) hℱ
  have hmid := card_slice_middle_le hsn hℱ
  rw [sum_choose_Icc_zero] at heq
  have h0_eq : #(ℱ # 0) = 1 := by omega
  have hsum_eq : ∑ i ∈ Icc 1 d, (#(ℱ # i) + #(ℱ # (2 * d + 1 + 1 - i))) =
      ∑ i ∈ Icc 1 d, (Fintype.card α).choose i := by omega
  have hmid_eq : #(ℱ # (d + 1)) = (Fintype.card α - 1).choose d := by omega
  have h_each := eq_powersetCard_and_empty_of_sum_paired_slices_eq hsn
    (by omega : 2 * d ≤ 2 * d + 1) hℱ hsum_eq
  -- Step 2: apply EKR star rigidity to the middle slice `ℱ # (d + 1)`.
  have hmid_int : ((ℱ # (d + 1) : Finset (Finset α)) : Set (Finset α)).Intersecting :=
    Set.isTIntersecting_one_iff.mp (IsUnionBounded.slice_isTIntersecting (by omega) hℱ)
  obtain ⟨y, hy_star⟩ := (card_eq_choose_pred_iff_exists_starFamily (by omega : 1 ≤ d + 1)
    (by omega : 2 * (d + 1) < Fintype.card α) (sized_slice (𝒜 := ℱ) (r := d + 1)) hmid_int).mp
    (by simpa using hmid_eq)
  -- Step 3: identify `ℱ` elementwise with `katonaUnionOddFamily y d`.
  refine ⟨y, ?_⟩
  ext A
  rw [mem_katonaUnionOddFamily]
  constructor
  · intro hA
    rcases le_or_gt #A d with hAd | hAd
    · exact Or.inl hAd
    · rcases eq_or_lt_of_le (by omega : d + 1 ≤ #A) with hA1 | hAgt
      · have hA_sl : A ∈ ℱ # (d + 1) := mem_slice.mpr ⟨hA, hA1.symm⟩
        rw [hy_star, PaperLib.Finset.mem_starFamily] at hA_sl
        exact Or.inr hA_sl
      · exact (notMem_of_card_range_of_slices_empty (fun i hi ↦ (h_each i hi).2)
          (by omega) (hℱ.card_le_of_mem hA) hA).elim
  · rintro (hAd | ⟨hA1, hyA⟩)
    · exact mem_of_card_le_of_slices_full h0_eq (fun i hi ↦ (h_each i hi).1) hAd
    · have hA_sl : A ∈ ℱ # (d + 1) := by
        rw [hy_star, PaperLib.Finset.mem_starFamily]; exact ⟨hA1, hyA⟩
      exact slice_subset hA_sl

/-- **Katona's Non-Uniform $s$-Union Theorem (1964)**: for `2 ≤ s` and
`s + 2 ≤ Fintype.card α`, every `s`-union family `ℱ : Finset (Finset α)` satisfies
`#ℱ ≤ katonaUnionBound (Fintype.card α) s`. -/
theorem card_le_katonaUnionBound_of_isUnionBounded {s : ℕ} (hs : 2 ≤ s)
    (hsn : s + 2 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    #ℱ ≤ katonaUnionBound (Fintype.card α) s := by
  rcases Nat.even_or_odd s with heven | hodd
  · obtain ⟨d, rfl⟩ := heven
    rw [show d + d = 2 * d by omega] at hs hsn hℱ ⊢
    rw [katonaUnionBound_of_even (even_two_mul d), show (2 * d) / 2 = d by omega,
      sum_choose_Icc_zero]
    have hdec := sum_slice_even_decomp (by omega : 2 * d ≤ Fintype.card α) hℱ
    have h0 := card_slice_zero_le_one ℱ
    have hpair := sum_paired_slices_le hsn (le_refl (2 * d)) hℱ
    omega
  · obtain ⟨d, rfl⟩ := hodd
    rw [katonaUnionBound_of_odd ⟨d, rfl⟩, show (2 * d + 1) / 2 = d by omega, sum_choose_Icc_zero]
    have hdec := sum_slice_odd_decomp (by omega : 2 * d + 1 ≤ Fintype.card α) hℱ
    have h0 := card_slice_zero_le_one ℱ
    have hpair := sum_paired_slices_le hsn (by omega : 2 * d ≤ 2 * d + 1) hℱ
    have hmid := card_slice_middle_le hsn hℱ
    omega

/-- **Katona's $s$-Union Equality Rigidity**: for `2 ≤ s` and `s + 2 ≤ Fintype.card α`, an
`s`-union family `ℱ : Finset (Finset α)` attains `#ℱ = katonaUnionBound (Fintype.card α) s` if and
only if either `Even s ∧ ℱ = katonaUnionEvenFamily α (s / 2)` or
`Odd s ∧ ∃ y : α, ℱ = katonaUnionOddFamily y (s / 2)`. -/
theorem card_eq_katonaUnionBound_iff_of_isUnionBounded {s : ℕ} (hs : 2 ≤ s)
    (hsn : s + 2 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsUnionBounded s) :
    #ℱ = katonaUnionBound (Fintype.card α) s ↔
      (Even s ∧ ℱ = katonaUnionEvenFamily α (s / 2)) ∨
        (Odd s ∧ ∃ y : α, ℱ = katonaUnionOddFamily y (s / 2)) := by
  constructor
  · intro heq
    rcases Nat.even_or_odd s with heven | hodd
    · left; refine ⟨heven, ?_⟩
      obtain ⟨d, rfl⟩ := heven
      rw [show d + d = 2 * d by omega] at hs hsn hℱ heq ⊢
      rw [katonaUnionBound_of_even (even_two_mul d)] at heq
      rw [show (2 * d) / 2 = d by omega] at heq ⊢
      exact eq_katonaUnionEvenFamily_of_card_eq hsn hℱ heq
    · right; refine ⟨hodd, ?_⟩
      obtain ⟨d, rfl⟩ := hodd
      rw [katonaUnionBound_of_odd ⟨d, rfl⟩] at heq
      rw [show (2 * d + 1) / 2 = d by omega] at heq ⊢
      exact exists_eq_katonaUnionOddFamily_of_card_eq hsn hℱ heq
  · rintro (⟨heven, rfl⟩ | ⟨hodd, y, rfl⟩)
    · rw [katonaUnionBound_of_even heven, card_katonaUnionEvenFamily α]
    · rw [katonaUnionBound_of_odd hodd, card_katonaUnionOddFamily y]

end RigidityProof

end KatonaUnionTheorem

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` even-parity witness on `Fin 4` (`s = 2`, `d = 1`):
`katonaUnionEvenFamily (Fin 4) 1` is `2`-union of cardinality `5 = katonaUnionBound 4 2`. -/
theorem exists_unionBounded_witness_fin_four :
    let ℱ := katonaUnionEvenFamily (Fin 4) 1
    Nontrivial (Fin 4) ∧ (ℱ : Set (Finset (Fin 4))).IsUnionBounded 2 ∧
      ¬ (ℱ : Set (Finset (Fin 4))).IsUnionBounded 1 ∧
      #ℱ = katonaUnionBound (Fintype.card (Fin 4)) 2 ∧ #ℱ = 5 := by
  dsimp only
  have heven : Even 2 := ⟨1, rfl⟩
  have hcard : #(katonaUnionEvenFamily (Fin 4) 1) = 5 := by
    rw [card_katonaUnionEvenFamily (Fin 4) 1, Fintype.card_fin]
    decide
  have hbound : katonaUnionBound (Fintype.card (Fin 4)) 2 = 5 := by
    rw [katonaUnionBound_of_even heven, Fintype.card_fin]; decide
  refine ⟨inferInstance, ?_, ?_, hcard.trans hbound.symm, hcard⟩
  · simpa using isUnionBounded_katonaUnionEvenFamily (Fin 4) 1
  · intro h1
    have hle := h1
      (mem_coe.mpr (mem_katonaUnionEvenFamily.mpr (by decide : #({0} : Finset (Fin 4)) ≤ 1)))
      (mem_coe.mpr (mem_katonaUnionEvenFamily.mpr (by decide : #({1} : Finset (Fin 4)) ≤ 1)))
    revert hle; decide

/-- Concrete `[Nontrivial]` odd-parity witness on `Fin 5` (`s = 3`, `d = 1`, `y = 0`):
`katonaUnionOddFamily (0 : Fin 5) 1` is `3`-union of cardinality `10 = katonaUnionBound 5 3`. -/
theorem exists_unionBounded_witness_fin_five :
    let ℱ := katonaUnionOddFamily (0 : Fin 5) 1
    Nontrivial (Fin 5) ∧ (ℱ : Set (Finset (Fin 5))).IsUnionBounded 3 ∧
      ¬ (ℱ : Set (Finset (Fin 5))).IsUnionBounded 2 ∧
      #ℱ = katonaUnionBound (Fintype.card (Fin 5)) 3 ∧ #ℱ = 10 := by
  dsimp only
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hcard : #(katonaUnionOddFamily (0 : Fin 5) 1) = 10 := by
    rw [card_katonaUnionOddFamily (0 : Fin 5) 1, Fintype.card_fin]
    decide
  have hbound : katonaUnionBound (Fintype.card (Fin 5)) 3 = 10 := by
    rw [katonaUnionBound_of_odd hodd, Fintype.card_fin]; decide
  refine ⟨inferInstance, ?_, ?_, hcard.trans hbound.symm, hcard⟩
  · simpa using isUnionBounded_katonaUnionOddFamily (0 : Fin 5) 1
  · intro h2
    have hle := h2
      (mem_coe.mpr (mem_katonaUnionOddFamily.mpr
        (Or.inr ⟨(by decide : #({0, 1} : Finset (Fin 5)) = 1 + 1), by simp⟩)))
      (mem_coe.mpr (mem_katonaUnionOddFamily.mpr
        (Or.inr ⟨(by decide : #({0, 2} : Finset (Fin 5)) = 1 + 1), by simp⟩)))
    revert hle; decide

/-- Sharpness witness on `Fin 4` (`s = 3`, where `s + 2 ≤ n` fails): the family of all subsets of
`{0, 1, 2}` has size `8 = 2^3` and is `3`-union, whereas `katonaUnionBound 4 3 = 8` is tied by a
family not of the form `katonaUnionOddFamily y 1`. -/
theorem exists_unionBounded_threshold_counterexample_fin_four :
    let ℱ : Finset (Finset (Fin 4)) := ({0, 1, 2} : Finset (Fin 4)).powerset
    Nontrivial (Fin 4) ∧ (ℱ : Set (Finset (Fin 4))).IsUnionBounded 3 ∧
      #ℱ = katonaUnionBound (Fintype.card (Fin 4)) 3 ∧
      ∀ y : Fin 4, ℱ ≠ katonaUnionOddFamily y 1 := by
  dsimp only
  refine ⟨inferInstance, ?_, by decide, ?_⟩
  · intro A hA B hB
    rw [mem_coe, mem_powerset] at hA hB
    exact (card_le_card (union_subset hA hB)).trans (by decide)
  · intro y heq
    have h3 : ({3} : Finset (Fin 4)) ∈ katonaUnionOddFamily y 1 :=
      mem_katonaUnionOddFamily.mpr (Or.inl (by decide : #({3} : Finset (Fin 4)) ≤ 1))
    rw [← heq, mem_powerset] at h3
    revert h3; decide

end Witnesses

end Finset
