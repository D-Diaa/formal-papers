/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Polynomial.InterlacingFamilies.Fisk

/-!
# Product-Indexed Interlacing Families and Largest-Root Tree Averaging

This module develops product-indexed **interlacing families** of univariate real polynomials,
proves the convex-branch real-rootedness criterion via Fisk's convexity theorem, and establishes the
Marcus–Spielman–Srivastava tree-averaging theorem showing that every nonempty positive-degree
interlacing family contains a leaf whose largest root is at most the largest root of the total sum,
proved entirely under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.interlacingPartialSum`: partial sum over completions of a length-`k` prefix.
* `PaperLib.Polynomial.interlacingTotalSum`: total sum over the full product domain.
* `PaperLib.Polynomial.extendInterlacingPrefix`: one-step prefix extension.
* `PaperLib.Polynomial.IsInterlacingFamily`: product-indexed interlacing family predicate.

## Main results

* `PaperLib.Polynomial.isInterlacingFamily_of_convex_branch_splits`: convex-branch real-rootedness
  implies `PaperLib.Polynomial.IsInterlacingFamily` via Fisk's convexity criterion.
* `PaperLib.Polynomial.IsInterlacingFamily.splits_totalSum`,
  `PaperLib.Polynomial.IsInterlacingFamily.exists_forall_isRoot_le_totalSum`,
  `PaperLib.Polynomial.IsInterlacingFamily.exists_maxRoot_le_totalSum`: Marcus–Spielman–Srivastava
  interlacing family theorem.
* `PaperLib.Polynomial.cubic_sum_maxRoot_lt_summands`: degree-`3` sharpness counterexample showing
  that real-rootedness of `f₁ + f₂` without a common interlacing fails to control `maxRoot`.

## References

* A. Marcus, D. Spielman, and N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison-Singer problem*, Annals of Mathematics 182 (2015), 327--350,
  `doi:10.4007/annals.2015.182.1.8`.
* S. Fisk, *Polynomials, roots, and interlacing*, `doi:10.48550/arxiv.math/0612833`.
* M. Chudnovsky and P. Seymour, *The roots of the independence polynomial of a clawfree graph*,
  Journal of Combinatorial Theory, Series B 97 (2006), 350--357,
  `doi:10.1016/j.jctb.2006.06.001`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  `doi:10.1093/oso/9780198534938.001.0001`.
* M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  `doi:10.1090/surv/003`.
-/

public section

open scoped Finset
open _root_.Polynomial

namespace PaperLib.Polynomial

section InterlacingFamily

/-- Partial sum `f_{s₁, …, s_k}` of a product-indexed polynomial family
`f : (∀ i : Fin m, S i) → ℝ[X]` given a prefix `pref : ∀ i : Fin k, S (Fin.castLE hk i)`, summing
over all completions `(s_{k+1}, …, s_m)`. -/
@[expose] noncomputable def interlacingPartialSum {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
    (f : (∀ i : Fin m, S i) → ℝ[X]) {k : ℕ} (hk : k ≤ m)
    (pref : ∀ i : Fin k, S (Fin.castLE hk i)) : ℝ[X] :=
  ∑ tail : (∀ j : {i : Fin m // k ≤ i.1}, S j.1),
    f (fun i ↦ if h : i.1 < k then
      cast (congrArg S (Fin.ext rfl)) (pref ⟨i.1, h⟩)
    else tail ⟨i, not_lt.mp h⟩)

/-- Explicit sum formula for `interlacingPartialSum` over all tail completions. -/
lemma interlacingPartialSum_def {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
    (f : (∀ i : Fin m, S i) → ℝ[X]) {k : ℕ} (hk : k ≤ m)
    (pref : ∀ i : Fin k, S (Fin.castLE hk i)) :
    interlacingPartialSum f hk pref =
      ∑ tail : (∀ j : {i : Fin m // k ≤ i.1}, S j.1),
        f (fun i ↦ if h : i.1 < k then
          cast (congrArg S (Fin.ext rfl)) (pref ⟨i.1, h⟩)
        else tail ⟨i, not_lt.mp h⟩) := rfl

/-- Total sum `f_∅ = ∑ s, f s` of a product-indexed polynomial family. -/
@[expose] noncomputable def interlacingTotalSum {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
    (f : (∀ i : Fin m, S i) → ℝ[X]) : ℝ[X] :=
  ∑ s : (∀ i : Fin m, S i), f s

/-- Explicit sum formula for `interlacingTotalSum` over the full product domain. -/
lemma interlacingTotalSum_def {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
    (f : (∀ i : Fin m, S i) → ℝ[X]) :
    interlacingTotalSum f = ∑ s : (∀ i : Fin m, S i), f s := rfl

/-- At prefix length `0`, `interlacingPartialSum` equals `interlacingTotalSum`. -/
@[simp]
lemma interlacingPartialSum_zero {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
    (f : (∀ i : Fin m, S i) → ℝ[X]) (pref : ∀ i : Fin 0, S (Fin.castLE (Nat.zero_le m) i)) :
    interlacingPartialSum f (Nat.zero_le m) pref = interlacingTotalSum f := by
  rw [interlacingPartialSum_def, interlacingTotalSum_def]
  refine Fintype.sum_equiv
    { toFun := fun (tail : ∀ j : {i : Fin m // 0 ≤ i.1}, S j.1) (i : Fin m) ↦
        tail ⟨i, Nat.zero_le i.1⟩
      invFun := fun (s : ∀ i : Fin m, S i) (j : {i : Fin m // 0 ≤ i.1}) ↦ s j.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun tail ↦ by simp

/-- At full prefix length `m`, `interlacingPartialSum` recovers the leaf polynomial `f s`. -/
@[simp]
lemma interlacingPartialSum_self {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
    (f : (∀ i : Fin m, S i) → ℝ[X]) (s : ∀ i : Fin m, S i) :
    interlacingPartialSum f le_rfl s = f s := by
  rw [interlacingPartialSum_def]
  let tEmpty : ∀ j : {i : Fin m // m ≤ i.1}, S j.1 :=
    fun j ↦ (Nat.not_lt_of_ge j.2 j.1.2).elim
  have huniv : (Finset.univ : Finset (∀ j : {i : Fin m // m ≤ i.1}, S j.1)) = {tEmpty} := by
    ext g
    have hg : g = tEmpty := _root_.funext fun j ↦ (Nat.not_lt_of_ge j.2 j.1.2).elim
    simp [hg]
  rw [huniv, Finset.sum_singleton]
  congr 1; ext i
  simp [i.2]

/-- Extends a length-`k` prefix `(s₁, …, s_k)` by one element `t ∈ S_{k+1}`. -/
@[expose] noncomputable def extendInterlacingPrefix {m : ℕ} {S : Fin m → Type*} {k : ℕ} (hk : k < m)
    (pref : ∀ i : Fin k, S (Fin.castLE hk.le i)) (t : S ⟨k, hk⟩) :
    ∀ i : Fin (k + 1), S (Fin.castLE (Nat.succ_le_of_lt hk) i) :=
  fun i ↦ if hi : i.1 < k then
    cast (congrArg S (Fin.ext rfl)) (pref ⟨i.1, hi⟩)
  else
    cast (congrArg S (Fin.ext (by dsimp; omega))) t

/-- Evaluating `extendInterlacingPrefix` strictly before index `k` returns the prefix entry. -/
lemma extendInterlacingPrefix_lt {m : ℕ} {S : Fin m → Type*} {k : ℕ} (hk : k < m)
    (pref : ∀ i : Fin k, S (Fin.castLE hk.le i)) (t : S ⟨k, hk⟩)
    {i : Fin (k + 1)} (hi : i.1 < k) :
    extendInterlacingPrefix hk pref t i =
      cast (congrArg S (Fin.ext rfl)) (pref ⟨i.1, hi⟩) := by
  simp [extendInterlacingPrefix, hi]

/-- Evaluating `extendInterlacingPrefix` at index `i` with `¬ i.1 < k` returns `t`. -/
lemma extendInterlacingPrefix_of_not_lt {m : ℕ} {S : Fin m → Type*} {k : ℕ} (hk : k < m)
    (pref : ∀ i : Fin k, S (Fin.castLE hk.le i)) (t : S ⟨k, hk⟩)
    {i : Fin (k + 1)} (hi : ¬ i.1 < k) :
    extendInterlacingPrefix hk pref t i =
      cast (congrArg S (Fin.ext (by dsimp; omega))) t := by
  simp [extendInterlacingPrefix, hi]

/-- Evaluating `extendInterlacingPrefix` at the newly appended index `k` returns `t`. -/
@[simp]
lemma extendInterlacingPrefix_last {m : ℕ} {S : Fin m → Type*} {k : ℕ} (hk : k < m)
    (pref : ∀ i : Fin k, S (Fin.castLE hk.le i)) (t : S ⟨k, hk⟩) :
    extendInterlacingPrefix hk pref t ⟨k, Nat.lt_succ_self k⟩ =
      cast (congrArg S (Fin.ext rfl)) t := by
  simp [extendInterlacingPrefix]

/-- Branching decomposition of `interlacingPartialSum` along the `(k + 1)`-st coordinate. -/
lemma interlacingPartialSum_step {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
    (f : (∀ i : Fin m, S i) → ℝ[X]) {k : ℕ} (hk : k < m)
    (pref : ∀ i : Fin k, S (Fin.castLE hk.le i)) :
    interlacingPartialSum f hk.le pref =
      ∑ t : S ⟨k, hk⟩,
        interlacingPartialSum f (Nat.succ_le_of_lt hk) (extendInterlacingPrefix hk pref t) := by
  classical
  rw [interlacingPartialSum_def]
  simp_rw [interlacingPartialSum_def]
  have hsig := Finset.sum_sigma (s := (Finset.univ : Finset (S ⟨k, hk⟩)))
    (t := fun _ ↦ (Finset.univ : Finset (∀ j : {i : Fin m // k + 1 ≤ i.1}, S j.1)))
    (f := fun p ↦ f (fun i ↦ if h : i.1 < k + 1 then
      cast (congrArg S (Fin.ext rfl)) (extendInterlacingPrefix hk pref p.1 ⟨i.1, h⟩)
    else p.2 ⟨i, not_lt.mp h⟩))
  have huniv_sig :
      (Finset.univ : Finset (Σ (_ : S ⟨k, hk⟩), (∀ j : {i : Fin m // k + 1 ≤ i.1}, S j.1))) =
      (Finset.univ : Finset (S ⟨k, hk⟩)).sigma (fun _ ↦ Finset.univ) := by
    ext ⟨_, _⟩; simp
  rw [← hsig, ← huniv_sig]
  let e : (∀ j : {i : Fin m // k ≤ i.1}, S j.1) ≃
      Σ (_ : S ⟨k, hk⟩), (∀ j : {i : Fin m // k + 1 ≤ i.1}, S j.1) :=
    { toFun := fun tail ↦ ⟨tail ⟨⟨k, hk⟩, le_rfl⟩,
        fun j ↦ tail ⟨j.1, le_trans (Nat.le_succ k) j.2⟩⟩
      invFun := fun p j ↦ if hjk : j.1.1 = k then
          cast (congrArg S (Fin.ext hjk.symm)) p.1
        else p.2 ⟨j.1, by have := j.2; omega⟩
      left_inv := fun tail ↦ _root_.funext fun j ↦ by
        dsimp
        split_ifs with hjk
        · cases j with | mk idx hge =>
          have hidx : idx = ⟨k, hk⟩ := Fin.ext hjk
          subst hidx; rfl
        · rfl
      right_inv := fun ⟨t, tail'⟩ ↦ Sigma.ext (by simp) (heq_of_eq (_root_.funext fun j ↦ by
        have hne : j.1.1 ≠ k := by have := j.2; omega
        simp [hne])) }
  refine Fintype.sum_equiv e _ _ fun tail ↦ ?_
  congr 1; ext i
  by_cases hik : i.1 < k
  · have hik1 : i.1 < k + 1 := by omega
    simp [hik, hik1, extendInterlacingPrefix]
  · by_cases heq : i.1 = k
    · have hik1 : i.1 < k + 1 := by omega
      simp only [hik, ↓reduceDIte, hik1, extendInterlacingPrefix, e]
      cases i with | mk val isLt =>
      dsimp at heq
      subst heq
      rfl
    · have hnot1 : ¬ i.1 < k + 1 := by omega
      simp [hik, hnot1, e]

/-- A product-indexed polynomial family `f : (∀ i : Fin m, S i) → ℝ[X]` is an **interlacing family**
of degree `n` if every factor `S i` is nonempty, every leaf polynomial `f s` splits over `ℝ` of
degree `n` with positive leading coefficient, and for every `k < m` and every partial assignment
`(s₁, …, s_k)`, the one-step extensions `{f_{s₁, …, s_k, t}}_{t ∈ S_{k+1}}` have a common
interlacing. -/
@[expose] def IsInterlacingFamily {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)] (n : ℕ)
    (f : (∀ i : Fin m, S i) → ℝ[X]) : Prop :=
  (∀ i : Fin m, Nonempty (S i)) ∧
  (∀ s : (∀ i : Fin m, S i), (f s).Splits ∧ 0 < (f s).leadingCoeff ∧
    (f s).degree = (n : WithBot ℕ)) ∧
  ∀ (k : ℕ) (hk : k < m) (pref : ∀ i : Fin k, S (Fin.castLE hk.le i)),
    HaveCommonInterlacing n (fun t : S ⟨k, hk⟩ ↦
      interlacingPartialSum f (Nat.succ_le_of_lt hk) (extendInterlacingPrefix hk pref t))

/-- Unfolded characterization of `PaperLib.Polynomial.IsInterlacingFamily`. -/
lemma isInterlacingFamily_def {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)] (n : ℕ)
    (f : (∀ i : Fin m, S i) → ℝ[X]) :
    IsInterlacingFamily n f ↔
      (∀ i : Fin m, Nonempty (S i)) ∧
      (∀ s : (∀ i : Fin m, S i), (f s).Splits ∧ 0 < (f s).leadingCoeff ∧
        (f s).degree = (n : WithBot ℕ)) ∧
      ∀ (k : ℕ) (hk : k < m) (pref : ∀ i : Fin k, S (Fin.castLE hk.le i)),
        HaveCommonInterlacing n (fun t : S ⟨k, hk⟩ ↦
          interlacingPartialSum f (Nat.succ_le_of_lt hk) (extendInterlacingPrefix hk pref t)) :=
  Iff.rfl

/-- **Sufficient single-step convexity criterion for `IsInterlacingFamily`** (via Fisk's theorem):
if every factor `S i` is nonempty, every leaf `f s` splits of degree `n` with positive leading
coefficient, and at every branching step `k < m` all convex combinations of the partial sums split
over `ℝ`, then `f` is an interlacing family. -/
theorem isInterlacingFamily_of_convex_branch_splits {m : ℕ} {S : Fin m → Type*}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] {n : ℕ} {f : (∀ i : Fin m, S i) → ℝ[X]}
    (hleaf : ∀ s, (f s).Splits ∧ 0 < (f s).leadingCoeff ∧ (f s).degree = (n : WithBot ℕ))
    (hbranch : ∀ (k : ℕ) (hk : k < m) (pref : ∀ i : Fin k, S (Fin.castLE hk.le i))
      (lam : S ⟨k, hk⟩ → ℝ), (∀ t, 0 ≤ lam t) → ∑ t, lam t = 1 →
        (∑ t : S ⟨k, hk⟩, C (lam t) *
          interlacingPartialSum f (Nat.succ_le_of_lt hk)
            (extendInterlacingPrefix hk pref t)).Splits) :
    IsInterlacingFamily n f := by
  have hpart_deg_lc : ∀ (k : ℕ) (hk : k ≤ m) (pref : ∀ i : Fin k, S (Fin.castLE hk i)),
      (interlacingPartialSum f hk pref).degree = (n : WithBot ℕ) ∧
      0 < (interlacingPartialSum f hk pref).leadingCoeff := fun k hk pref ↦ by
    let t₀ : ∀ j : {i : Fin m // k ≤ i.1}, S j.1 := fun j ↦ Classical.arbitrary (S j.1)
    let leafAt (tail : ∀ j : {i : Fin m // k ≤ i.1}, S j.1) : ℝ[X] :=
      f (fun i ↦ if h : i.1 < k then
        cast (congrArg S (Fin.ext rfl)) (pref ⟨i.1, h⟩) else tail ⟨i, not_lt.mp h⟩)
    have hsum1 : interlacingPartialSum f hk pref = ∑ tail, C 1 * leafAt tail := by
      rw [interlacingPartialSum_def]; simp [leafAt]
    obtain ⟨hd, _, hlc⟩ := degree_and_leadingCoeff_sum_pos (n := n) (f := leafAt)
      (fun tail ↦ (hleaf _).2.2) (fun tail ↦ (hleaf _).2.1)
      (fun _ ↦ zero_le_one) ⟨t₀, zero_lt_one⟩
    rw [← hsum1] at hd hlc
    exact ⟨hd, hlc⟩
  refine ⟨fun i ↦ inferInstance, hleaf, fun k hk pref ↦ ?_⟩
  exact (haveCommonInterlacing_iff_convex_splits
    (fun t ↦ (hpart_deg_lc (k + 1) (Nat.succ_le_of_lt hk) (extendInterlacingPrefix hk pref t)).1)
    (fun t ↦ (hpart_deg_lc (k + 1) (Nat.succ_le_of_lt hk)
      (extendInterlacingPrefix hk pref t)).2)).mpr (hbranch k hk pref)

/-- Total sum `interlacingTotalSum f` of an interlacing family splits over `ℝ` with degree `n`
and positive leading coefficient. -/
theorem IsInterlacingFamily.splits_totalSum {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
    {n : ℕ} {f : (∀ i : Fin m, S i) → ℝ[X]} (hf : IsInterlacingFamily n f) :
    (interlacingTotalSum f).Splits ∧ 0 < (interlacingTotalSum f).leadingCoeff ∧
      (interlacingTotalSum f).degree = (n : WithBot ℕ) := by
  have hne_S : ∀ i, Nonempty (S i) := hf.1
  let s₀ : ∀ i : Fin m, S i := fun i ↦ Classical.choice (hne_S i)
  have htot1 : interlacingTotalSum f = ∑ s : (∀ i : Fin m, S i), C 1 * f s := by
    simp [interlacingTotalSum_def]
  obtain ⟨hdeg_tot, _, hlc_tot⟩ := degree_and_leadingCoeff_sum_pos
    (fun s ↦ (hf.2.1 s).2.2) (fun s ↦ (hf.2.1 s).2.1) (fun _ ↦ zero_le_one) ⟨s₀, zero_lt_one⟩
  rw [← htot1] at hdeg_tot hlc_tot
  refine ⟨?_, hlc_tot, hdeg_tot⟩
  by_cases hm : m = 0
  · subst hm
    let sEmpty : ∀ i : Fin 0, S i := fun i ↦ Fin.elim0 i
    have huniv : (Finset.univ : Finset (∀ i : Fin 0, S i)) = {sEmpty} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact _root_.funext fun i ↦ Fin.elim0 i
    rw [interlacingTotalSum_def, huniv, Finset.sum_singleton]
    exact (hf.2.1 sEmpty).1
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let pref0 : ∀ i : Fin 0, S (Fin.castLE (Nat.zero_le m) i) := fun i ↦ Fin.elim0 i
    have hci := hf.2.2 0 hm_pos pref0
    have hne0 : Nonempty (S ⟨0, hm_pos⟩) := hne_S ⟨0, hm_pos⟩
    let card0 : ℝ := (Fintype.card (S ⟨0, hm_pos⟩) : ℝ)
    have hcard_pos : 0 < card0 := Nat.cast_pos.mpr (@Fintype.card_pos (S ⟨0, hm_pos⟩) _ hne0)
    have hsp_conv := hci.splits_convex (lam := fun _ ↦ 1 / card0)
      (fun _ ↦ by positivity) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_one_div_cancel hcard_pos.ne')
    have heq_tot : interlacingTotalSum f = C card0 *
        ∑ t : S ⟨0, hm_pos⟩, C (1 / card0) *
          interlacingPartialSum f (Nat.succ_le_of_lt hm_pos)
            (extendInterlacingPrefix hm_pos pref0 t) := by
      rw [← interlacingPartialSum_zero f pref0, interlacingPartialSum_step f hm_pos pref0,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← mul_assoc, ← C_mul, mul_one_div_cancel hcard_pos.ne', C_1, one_mul]
    rw [heq_tot]
    exact hsp_conv.C_mul card0

/-- **Marcus–Spielman–Srivastava Interlacing Family Theorem** (junk-free root form, valid for all
`n : ℕ`): every interlacing family `f` admits an assignment `s` whose real roots are bounded above
by a real root of `interlacingTotalSum f`. -/
theorem IsInterlacingFamily.exists_forall_isRoot_le_totalSum {m : ℕ} {S : Fin m → Type*}
    [∀ i, Fintype (S i)] {n : ℕ} {f : (∀ i : Fin m, S i) → ℝ[X]}
    (hf : IsInterlacingFamily n f) :
    ∃ s : (∀ i : Fin m, S i), ∀ r : ℝ, (f s).IsRoot r →
      ∃ r₀ : ℝ, (interlacingTotalSum f).IsRoot r₀ ∧ r ≤ r₀ := by
  have hne_S : ∀ i, Nonempty (S i) := hf.1
  have hind : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ pref : (∀ i : Fin k, S (Fin.castLE hk i)),
        ∀ r : ℝ, (interlacingPartialSum f hk pref).IsRoot r →
          ∃ r₀ : ℝ, (interlacingTotalSum f).IsRoot r₀ ∧ r ≤ r₀ := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨fun i ↦ Fin.elim0 i, fun r hr ↦ ⟨r, ?_, le_rfl⟩⟩
      rwa [interlacingPartialSum_zero] at hr
    | succ k ih =>
      intro hk
      have hk_lt : k < m := hk
      obtain ⟨pref, hpref⟩ := ih hk_lt.le
      have hci := hf.2.2 k hk_lt pref
      have hne_k : Nonempty (S ⟨k, hk_lt⟩) := hne_S ⟨k, hk_lt⟩
      obtain ⟨t₀, ht₀⟩ := @HaveCommonInterlacing.exists_forall_isRoot_le_sum
        (S ⟨k, hk_lt⟩) _ hne_k n _ hci
      refine ⟨extendInterlacingPrefix hk_lt pref t₀, fun r hr ↦ ?_⟩
      obtain ⟨r₁, hr₁_sum, hr_le_r₁⟩ := ht₀ r hr
      rw [← interlacingPartialSum_step f hk_lt pref] at hr₁_sum
      obtain ⟨r₀, hr₀_tot, hr₁_le_r₀⟩ := hpref r₁ hr₁_sum
      exact ⟨r₀, hr₀_tot, le_trans hr_le_r₁ hr₁_le_r₀⟩
  obtain ⟨pref_m, hpref_m⟩ := hind m le_rfl
  refine ⟨pref_m, fun r hr ↦ hpref_m r ?_⟩
  rwa [interlacingPartialSum_self]

/-- **Marcus–Spielman–Srivastava Interlacing Family Theorem** (`maxRoot` form for `1 ≤ n`):
for any interlacing family `f` of positive degree `n ≥ 1`, there exists `s` such that
`maxRoot (f s) ≤ maxRoot (interlacingTotalSum f)`. -/
theorem IsInterlacingFamily.exists_maxRoot_le_totalSum {m : ℕ} {S : Fin m → Type*}
    [∀ i, Fintype (S i)] {n : ℕ} (hn : 1 ≤ n) {f : (∀ i : Fin m, S i) → ℝ[X]}
    (hf : IsInterlacingFamily n f) :
    IsGreatest {r : ℝ | (interlacingTotalSum f).IsRoot r} (maxRoot (interlacingTotalSum f)) ∧
      ∃ s : (∀ i : Fin m, S i), maxRoot (f s) ≤ maxRoot (interlacingTotalSum f) := by
  obtain ⟨s₀, hs₀⟩ := hf.exists_forall_isRoot_le_totalSum
  obtain ⟨hsp_tot, _, hdeg_tot⟩ := hf.splits_totalSum
  have hgr_tot := (maxRoot_eq_sortedRoot_last hn hsp_tot hdeg_tot).2
  have hgr_s₀ := (maxRoot_eq_sortedRoot_last hn (hf.2.1 s₀).1 (hf.2.1 s₀).2.2).2
  obtain ⟨r₀, hr₀_tot, hr₀_le⟩ := hs₀ (maxRoot (f s₀)) hgr_s₀.1
  exact ⟨hgr_tot, s₀, le_trans hr₀_le (hgr_tot.2 hr₀_tot)⟩

/-- Sharpness witness: `f₁ = (X + 5)(X - 9)(X - 10)` and `f₂ = (X + 6)(X - 1)(X - 8)` have
real-rooted sum `f₁ + f₂`, yet `maxRoot (f₁ + f₂) < 8` is strictly smaller than both
`maxRoot f₁ = 10` and `maxRoot f₂ = 8` when common interlacing fails. -/
theorem cubic_sum_maxRoot_lt_summands :
    let f₁ : ℝ[X] := (X + C 5) * (X - C 9) * (X - C 10)
    let f₂ : ℝ[X] := (X + C 6) * (X - C 1) * (X - C 8)
    (f₁ + f₂).Splits ∧ maxRoot (f₁ + f₂) < maxRoot f₁ ∧ maxRoot (f₁ + f₂) < maxRoot f₂ := by
  intro f₁ f₂
  have hf₁_eq : f₁ = (X - C (-5)) * (X - C 9) * (X - C 10) := by simp [f₁, sub_neg_eq_add]
  have hf₂_eq : f₂ = (X - C (-6)) * (X - C 1) * (X - C 8) := by simp [f₂, sub_neg_eq_add]
  have hs₁ := sortedRoot_prod_X_sub_C (α := ![(-5 : ℝ), 9, 10])
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num)
  have hs₂ := sortedRoot_prod_X_sub_C (α := ![(-6 : ℝ), 1, 8])
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num)
  have hp₁ : (∏ i : Fin 3, (X - C (![(-5 : ℝ), 9, 10] i))) = f₁ := by
    rw [Fin.prod_univ_three, hf₁_eq]; simp [mul_assoc]
  have hp₂ : (∏ i : Fin 3, (X - C (![(-6 : ℝ), 1, 8] i))) = f₂ := by
    rw [Fin.prod_univ_three, hf₂_eq]; simp [mul_assoc]
  rw [hp₁] at hs₁; rw [hp₂] at hs₂
  have hmax₁ : maxRoot f₁ = 10 := by
    rw [(maxRoot_eq_sortedRoot_last (by omega) hs₁.1 hs₁.2.2.1).1, hs₁.2.2.2]; rfl
  have hmax₂ : maxRoot f₂ = 8 := by
    rw [(maxRoot_eq_sortedRoot_last (by omega) hs₂.1 hs₂.2.2.1).1, hs₂.2.2.2]; rfl
  let s : ℝ[X] := f₁ + f₂
  have hs_eval : ∀ x : ℝ, s.eval x =
      (x + 5) * (x - 9) * (x - 10) + (x + 6) * (x - 1) * (x - 8) := fun x ↦ by
    simp [s, f₁, f₂]
  have hs_deg : s.degree = (3 : WithBot ℕ) := by
    have hsum_s : s = ∑ i : Fin 2, C 1 * (![f₁, f₂] i) := by simp [s, Fin.sum_univ_two]
    obtain ⟨hd, _, _⟩ := degree_and_leadingCoeff_sum_pos (n := 3) (f := ![f₁, f₂]) (w := fun _ ↦ 1)
      (fun i ↦ by
        fin_cases i
        · exact hs₁.2.2.1
        · exact hs₂.2.2.1)
      (fun i ↦ by
        fin_cases i
        · change 0 < f₁.leadingCoeff; rw [hs₁.2.1.leadingCoeff]; exact zero_lt_one
        · change 0 < f₂.leadingCoeff; rw [hs₂.2.1.leadingCoeff]; exact zero_lt_one)
      (fun _ ↦ zero_le_one) ⟨0, zero_lt_one⟩
    rwa [← hsum_s] at hd
  let γ : Fin 4 → ℝ := ![-6, 0, 7, 8]
  have hγ_strict : StrictMono γ :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k <;> norm_num [γ]
  have hsp_s : s.Splits := splits_of_strict_sign_changes hs_deg hγ_strict fun j ↦ by
    fin_cases j <;> norm_num [γ, hs_eval]
  have hmax_s_lt : maxRoot s < 8 := by
    have hgr_s := (maxRoot_eq_sortedRoot_last (by decide) hsp_s hs_deg).2
    have hroot_s : s.eval (maxRoot s) = 0 := hgr_s.1
    by_contra hge8
    push Not at hge8
    have hpos8 : 0 < s.eval (maxRoot s) := by
      rw [hs_eval]
      set u := maxRoot s - 8
      have hu : 0 ≤ u := by linarith
      have hid : (maxRoot s + 5) * (maxRoot s - 9) * (maxRoot s - 10) +
          (maxRoot s + 6) * (maxRoot s - 1) * (maxRoot s - 8) =
          2 * u ^ 3 + 31 * u ^ 2 + 61 * u + 26 := by
        have hx : maxRoot s = u + 8 := by linarith
        rw [hx]; ring
      rw [hid]; positivity
    linarith
  exact ⟨hsp_s, by linarith, by linarith⟩

end InterlacingFamily

end PaperLib.Polynomial
