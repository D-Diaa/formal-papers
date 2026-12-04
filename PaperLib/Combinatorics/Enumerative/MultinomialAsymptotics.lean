/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Combinatorial Word-Count Identities and Stirling Asymptotics for Multinomial Coefficients

This module develops combinatorial word-count representations of multinomial coefficients,
block-word lower bounds for powers of multinomial coefficients, non-asymptotic two-sided
Stirling-entropy bounds for multinomial coefficients, and Lipschitz and Hölder regularity
estimates for the entropy function $x \mapsto x \log x$ on compact intervals, all proved under
standard Lean axioms.

## Main results

- `PaperLib.Nat.card_filter_list_count_eq_multinomial`: the number of length-$m$ words over a
  finite alphabet $\iota$ with prescribed letter multiplicities $k : \iota \to \mathbb{N}$
  satisfying $\sum_i k(i) = m$ equals `Nat.multinomial Finset.univ k`.
- `PaperLib.Nat.pow_multinomial_le_card_block_list`: for $m, q \in \mathbb{N}$ and
  $\sum_i k(i) = q$, the $m$-th power of `Nat.multinomial Finset.univ k` is bounded above by the
  number of length-$m q$ words whose $m$ consecutive length-$q$ blocks each have letter
  multiplicities $k$.
- `PaperLib.Real.multinomial_le_two_sqrt_mul_prod_rpow`,
  `PaperLib.Real.multinomial_le_two_sqrt_mul_prod_pow_rpow`: non-asymptotic upper bounds on
  `Nat.multinomial Finset.univ k` in terms of $2\sqrt{m}$ times the empirical-entropy product
  $\prod_i (k(i) / m)^{-k(i)} = (\prod_i (k(i) / m)^{-k(i) / m})^m$.
- `PaperLib.Real.inv_pow_mul_prod_rpow_le_multinomial`: non-asymptotic Stirling lower bound
  $((e\sqrt{q})^{|\iota|})^{-1} \prod_i (k(i) / q)^{-k(i)} \le \text{multinomial}(k)$.
- `PaperLib.Real.abs_mul_log_sub_mul_log_le_of_one_le`,
  `PaperLib.Real.abs_mul_log_sub_mul_log_le_sqrt`: quantitative Lipschitz bound on $[1, M]$ and
  Hölder-$1/2$ plus Lipschitz bound on $[0, M]$ for $x \mapsto x \log x$.

## References

- L. Comtet, *Advanced Combinatorics*, Reidel / Springer, 1974, doi:10.1007/978-94-010-2196-8.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  doi:10.1017/CBO9780511801655.
- D. K. Kazarinoff, "On Wallis' formula", *Edinburgh Mathematical Notes* **40** (1956), 19–21,
  doi:10.1017/S095018430000029X.
- H. Robbins, "A remark on Stirling's formula", *The American Mathematical Monthly* **62**
  (1955), 26–29.

## Tags

multinomial coefficient, Stirling's formula, empirical entropy, word count
-/

public section

open scoped BigOperators Nat Topology

namespace PaperLib

namespace Nat

/-! ### Word-count identities and block-word lower bounds -/

private def listsOfLength (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (List ι) :=
  (Finset.univ : Finset (Fin m → ι)).image List.ofFn

private lemma mem_listsOfLength {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {w : List ι} :
    w ∈ listsOfLength ι m ↔ w.length = m := by
  simp only [listsOfLength, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; exact List.length_ofFn
  · intro hw
    refine ⟨fun j : Fin m ↦ w[j.1]'(hw ▸ j.2), List.ext_getElem (by simp [hw]) ?_⟩
    intro i _ _; simp

private lemma sum_update_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ} {m : ℕ}
    (hk : ∑ i : ι, k i = m + 1) {a : ι} (ha : 1 ≤ k a) :
    ∑ i : ι, Function.update k a (k a - 1) i = m := by
  have h1 : ∑ i : ι, Function.update k a (k a - 1) i + k a = ∑ i : ι, k i + (k a - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ k (Finset.mem_univ a), Function.update_self]
    have hEq : ∑ x ∈ Finset.univ.erase a, Function.update k a (k a - 1) x =
        ∑ x ∈ Finset.univ.erase a, k x :=
      Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ k
    rw [hEq]; omega
  omega

private lemma prod_factorial_eq_mul_update {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    {a : ι} (ha : 1 ≤ k a) :
    ∏ i : ι, (k i)! = k a * ∏ i : ι, (Function.update k a (k a - 1) i)! := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (fun i ↦ (Function.update k a (k a - 1) i)!) (Finset.mem_univ a),
    Function.update_self]
  have hEq : ∏ x ∈ Finset.univ.erase a, (Function.update k a (k a - 1) x)! =
      ∏ x ∈ Finset.univ.erase a, (k x)! :=
    Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hEq, ← mul_assoc, Nat.mul_factorial_pred (by omega)]

private lemma sum_multinomial_update {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ} {m : ℕ}
    (hk : ∑ i : ι, k i = m + 1) :
    ∑ a ∈ Finset.univ.filter (fun a : ι ↦ 1 ≤ k a),
        Nat.multinomial Finset.univ (Function.update k a (k a - 1)) =
      Nat.multinomial Finset.univ k := by
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (k i))
  rw [Nat.multinomial_spec, hk, Finset.mul_sum]
  have hterm :
      ∑ a ∈ Finset.univ.filter (fun a : ι ↦ 1 ≤ k a),
          (∏ i : ι, (k i)!) * Nat.multinomial Finset.univ (Function.update k a (k a - 1)) =
        ∑ a ∈ Finset.univ.filter (fun a : ι ↦ 1 ≤ k a), k a * m ! := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hka : 1 ≤ k a := (Finset.mem_filter.mp ha).2
    rw [prod_factorial_eq_mul_update hka, mul_assoc, Nat.multinomial_spec,
      sum_update_sub_one hk hka]
  have hsum : ∑ a ∈ Finset.univ.filter (fun a : ι ↦ 1 ≤ k a), k a = ∑ a : ι, k a := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha; omega
  rw [hterm, ← Finset.sum_mul, hsum, hk, Nat.factorial_succ]

/-- The number of words of length $m$ over a finite alphabet $\iota$ whose letter multiplicities
equal $k : \iota \to \mathbb{N}$ (with $\sum_i k(i) = m$) is `Nat.multinomial Finset.univ k`. -/
theorem card_filter_list_count_eq_multinomial {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (s : Finset (List ι)) (hs : ∀ w : List ι, w ∈ s ↔ w.length = m) (k : ι → ℕ)
    (hk : ∑ i : ι, k i = m) :
    (s.filter (fun w ↦ ∀ i : ι, w.count i = k i)).card = Nat.multinomial Finset.univ k := by
  induction m generalizing s k with
  | zero =>
    have hk0 : ∀ i : ι, k i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.mp hk) i (Finset.mem_univ i)
    have hfilt : s.filter (fun w ↦ ∀ i : ι, w.count i = k i) = {[]} := by
      ext w; simp only [Finset.mem_filter, hs, Finset.mem_singleton]
      exact ⟨fun hw ↦ List.eq_nil_of_length_eq_zero hw.1,
        by rintro rfl; exact ⟨rfl, fun i ↦ by simp [hk0 i]⟩⟩
    rw [hfilt, Finset.card_singleton]
    have hspec := Nat.multinomial_spec Finset.univ k
    rw [Finset.prod_eq_one (fun i _ ↦ by simp [hk0 i]), hk, one_mul, Nat.factorial_zero] at hspec
    exact hspec.symm
  | succ m ih =>
    let S : Finset ι := Finset.univ.filter (fun a : ι ↦ 1 ≤ k a)
    let block (a : ι) : Finset (List ι) :=
      ((listsOfLength ι m).filter
        (fun w' ↦ ∀ i : ι, w'.count i = Function.update k a (k a - 1) i)).image (List.cons a)
    have hpart : s.filter (fun w ↦ ∀ i : ι, w.count i = k i) = S.biUnion block := by
      ext w
      simp only [Finset.mem_filter, hs, Finset.mem_biUnion, Finset.mem_image, S, block,
        mem_listsOfLength]
      constructor
      · rintro ⟨hlen, hcnt⟩
        cases w with
        | nil => simp at hlen
        | cons a w' =>
          have hka : 1 ≤ k a := by
            have := hcnt a; simp only [List.count_cons_self] at this; omega
          refine ⟨a, ⟨Finset.mem_univ a, hka⟩, w', ⟨by simpa using hlen, fun i ↦ ?_⟩, rfl⟩
          have hi := hcnt i
          by_cases hia : i = a
          · subst hia; simp only [List.count_cons_self] at hi; rw [Function.update_self]; omega
          · rw [List.count_cons_of_ne (Ne.symm hia)] at hi
            rw [Function.update_of_ne hia]; exact hi
      · rintro ⟨a, ⟨_, hka⟩, w', ⟨hlen', hcnt'⟩, rfl⟩
        refine ⟨by simp [hlen'], fun i ↦ ?_⟩
        have hi := hcnt' i
        by_cases hia : i = a
        · subst hia; rw [Function.update_self] at hi; simp only [List.count_cons_self]; omega
        · rw [Function.update_of_ne hia] at hi; rw [List.count_cons_of_ne (Ne.symm hia)]; exact hi
    have hdisj : (S : Set ι).PairwiseDisjoint block := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwa hwb
      simp only [block, Finset.mem_image] at hwa hwb
      rcases hwa with ⟨w₁, _, rfl⟩
      rcases hwb with ⟨w₂, _, hEq⟩
      exact hab (List.cons.inj hEq).1.symm
    rw [hpart, Finset.card_biUnion hdisj]
    have hcard : ∀ a ∈ S,
        (block a).card = Nat.multinomial Finset.univ (Function.update k a (k a - 1)) := by
      intro a ha
      have hka : 1 ≤ k a := (Finset.mem_filter.mp ha).2
      rw [Finset.card_image_of_injective _ (List.cons_injective (a := a))]
      exact ih (listsOfLength ι m) (fun _ ↦ mem_listsOfLength)
        (Function.update k a (k a - 1)) (sum_update_sub_one hk hka)
    rw [Finset.sum_congr rfl hcard]
    exact sum_multinomial_update hk

private lemma length_flatten_ofFn_const {ι : Type*} {m q : ℕ} {f : Fin m → List ι}
    (hf : ∀ l : Fin m, (f l).length = q) :
    (List.ofFn f).flatten.length = m * q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0, ih (fun j ↦ hf j.succ)]
    ring

private lemma take_drop_flatten_ofFn {ι : Type*} {m q : ℕ} {f : Fin m → List ι}
    (hf : ∀ l : Fin m, (f l).length = q) (l : Fin m) :
    ((List.ofFn f).flatten.drop (l.1 * q)).take q = f l := by
  induction m with
  | zero => exact Fin.elim0 l
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · simp only [Fin.val_zero, zero_mul, List.drop_zero]
      exact List.take_left' (hf 0)
    · have hmul : j.succ.1 * q = q + j.1 * q := by simp [Nat.succ_mul, add_comm]
      rw [hmul, ← List.drop_drop, List.drop_left' (hf 0)]
      exact ih (fun r ↦ hf r.succ) j

/-- The $m$-th power of a multinomial coefficient is bounded above by the number of length-$m q$
words over a finite alphabet $\iota$ whose $m$ consecutive blocks of length $q$ each have letter
multiplicities $k : \iota \to \mathbb{N}$ (with $\sum_i k(i) = q$). -/
theorem pow_multinomial_le_card_block_list {ι : Type*} [Fintype ι] [DecidableEq ι] {m q : ℕ}
    (s : Finset (List ι)) (hs : ∀ w : List ι, w ∈ s ↔ w.length = m * q) (k : ι → ℕ)
    (hk : ∑ i : ι, k i = q) :
    (Nat.multinomial Finset.univ k) ^ m ≤
      (s.filter (fun w ↦ ∀ (l : Fin m) (i : ι),
        ((w.drop (l.1 * q)).take q).count i = k i)).card := by
  let B : Finset (List ι) :=
    (listsOfLength ι q).filter (fun b ↦ ∀ i : ι, b.count i = k i)
  have hBcard : B.card = Nat.multinomial Finset.univ k :=
    card_filter_list_count_eq_multinomial (listsOfLength ι q) (fun _ ↦ mem_listsOfLength) k hk
  let F : Finset (Fin m → List ι) := Fintype.piFinset fun _ : Fin m ↦ B
  have hFcard : F.card = (Nat.multinomial Finset.univ k) ^ m := by
    rw [Fintype.card_piFinset_const, hBcard]
  rw [← hFcard]
  let flattenBlocks : (Fin m → List ι) → List ι := fun f ↦ (List.ofFn f).flatten
  refine Finset.card_le_card_of_injOn flattenBlocks ?_ ?_
  · intro f hf
    have hfl : ∀ l : Fin m, (f l).length = q := fun l ↦
      mem_listsOfLength.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) l)).1
    have hfc : ∀ (l : Fin m) (i : ι), (f l).count i = k i := fun l ↦
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) l)).2
    rw [Finset.mem_coe, Finset.mem_filter, hs]
    refine ⟨length_flatten_ofFn_const hfl, fun l i ↦ ?_⟩
    rw [take_drop_flatten_ofFn hfl l]
    exact hfc l i
  · intro f hf g hg hfg
    have hfl : ∀ l : Fin m, (f l).length = q := fun l ↦
      mem_listsOfLength.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) l)).1
    have hgl : ∀ l : Fin m, (g l).length = q := fun l ↦
      mem_listsOfLength.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hg) l)).1
    funext l
    calc
      f l = ((flattenBlocks f).drop (l.1 * q)).take q := (take_drop_flatten_ofFn hfl l).symm
      _ = ((flattenBlocks g).drop (l.1 * q)).take q := by rw [hfg]
      _ = g l := take_drop_flatten_ofFn hgl l

end Nat

namespace Real

/-! ### Non-asymptotic Stirling bounds for multinomial coefficients -/

private lemma factorial_le_exp_mul_sqrt_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hanti : Stirling.stirlingSeq (r + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le r)
  rw [Stirling.stirlingSeq_one] at hanti
  have hpos :
      0 < Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by
    positivity
  have hdef : Stirling.stirlingSeq (r + 1) =
      ((r + 1)! : ℝ) /
        (Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) := by
    rw [Stirling.stirlingSeq]
  rw [hdef, div_le_iff₀ hpos] at hanti
  have hsqrt : Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) =
      Real.exp 1 * Real.sqrt ((r + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
  calc
    ((r + 1)! : ℝ) ≤
        Real.exp 1 / Real.sqrt 2 *
          (Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) *
            (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) := hanti
    _ = Real.exp 1 * Real.sqrt ((r + 1 : ℕ) : ℝ) *
          (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by
      rw [← mul_assoc, hsqrt]

private lemma div_exp_pow_div_prod_eq_prod_rpow {ι : Type*} [Fintype ι] {m : ℕ}
    {k : ι → ℕ} (hk : ∑ i : ι, k i = m) :
    ((m : ℝ) / Real.exp 1) ^ m / ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i) =
      ∏ i : ι, ((k i : ℝ) / m) ^ (-(k i : ℝ)) := by
  have hpow_sum : ((m : ℝ) / Real.exp 1) ^ m = ∏ i : ι, ((m : ℝ) / Real.exp 1) ^ (k i) := by
    rw [← hk, Finset.prod_pow_eq_pow_sum]
  rw [hpow_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← div_pow, div_div_div_cancel_right₀ (Real.exp_ne_zero 1), Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← inv_pow, inv_div]

private lemma multinomial_cast_eq_div {ι : Type*} [Fintype ι] {m : ℕ} {k : ι → ℕ}
    (hk : ∑ i : ι, k i = m) :
    (Nat.multinomial Finset.univ k : ℝ) = (m ! : ℝ) / ∏ i : ι, ((k i)! : ℝ) := by
  have hprod_ne : (∏ i : ι, ((k i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  rw [eq_div_iff hprod_ne, mul_comm]
  have hspec := Nat.multinomial_spec Finset.univ k
  rw [hk] at hspec
  exact_mod_cast hspec

/-- Non-asymptotic Stirling upper bound on a multinomial coefficient in terms of the empirical
entropy product $\prod_i (k(i) / m)^{-k(i)}$. -/
theorem multinomial_le_two_sqrt_mul_prod_rpow {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    {k : ι → ℕ} (hk : ∑ i : ι, k i = m) :
    (Nat.multinomial Finset.univ k : ℝ) ≤
      2 * Real.sqrt m * ∏ i : ι, ((k i : ℝ) / m) ^ (-(k i : ℝ)) := by
  let S : Finset ι := Finset.univ.filter (fun i : ι ↦ 1 ≤ k i)
  have hS_nonempty : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hm0 : m = 0 := by
      rw [← hk]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i ∉ S := by simp [hEmpty]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi; omega
    omega
  by_cases hcard : S.card = 1
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    have hzero : ∀ i : ι, i ≠ i₀ → k i = 0 := by
      intro i hi
      have hni : i ∉ S := by simp [hi₀, hi]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hni; omega
    have hki₀ : k i₀ = m := by
      have hsumS : ∑ i ∈ S, k i = m := by
        rw [← hk]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi; omega
      simpa [hi₀] using hsumS
    have hprod_fact : ∏ i : ι, ((k i)! : ℝ) = (m ! : ℝ) := by
      rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [hzero i hi])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi), hki₀]
    have hprod_rpow : ∏ i : ι, ((k i : ℝ) / m) ^ (-(k i : ℝ)) = 1 := by
      rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [hzero i hi])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi), hki₀,
        div_self (by exact_mod_cast (by omega : m ≠ 0)), Real.one_rpow]
    rw [multinomial_cast_eq_div hk, hprod_fact, div_self (by positivity), hprod_rpow, mul_one]
    have h1m : (1 : ℝ) ≤ Real.sqrt m := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    linarith
  · have h2le : 2 ≤ S.card := by
      have h1le : 1 ≤ S.card := Finset.one_le_card.mpr hS_nonempty; omega
    have hnum : (m ! : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m :=
      factorial_le_exp_mul_sqrt_mul_pow hm
    have hden_S :
        (Real.sqrt (2 * Real.pi)) ^ S.card * ∏ i ∈ S, ((k i : ℝ) / Real.exp 1) ^ (k i) ≤
          ∏ i ∈ S, ((k i)! : ℝ) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
      have h1k : (1 : ℝ) ≤ k i := by exact_mod_cast (Finset.mem_filter.mp hi).2
      have hsq : Real.sqrt (2 * Real.pi) ≤ Real.sqrt (2 * Real.pi * (k i : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      exact le_trans (mul_le_mul_of_nonneg_right hsq (by positivity))
        (Stirling.le_factorial_stirling (k i))
    have hprod_fact_eq : ∏ i ∈ S, ((k i)! : ℝ) = ∏ i : ι, ((k i)! : ℝ) := by
      refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      have hk0 : k i = 0 := by omega
      simp [hk0]
    have hprod_pow_eq :
        ∏ i ∈ S, ((k i : ℝ) / Real.exp 1) ^ (k i) =
          ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i) := by
      refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      have hk0 : k i = 0 := by omega
      simp [hk0]
    have hpow_ge : 2 * Real.pi ≤ (Real.sqrt (2 * Real.pi)) ^ S.card := by
      have hsq1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
      calc
        2 * Real.pi = (Real.sqrt (2 * Real.pi)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ ≤ (Real.sqrt (2 * Real.pi)) ^ S.card := pow_le_pow_right₀ hsq1 h2le
    have hden_pos : 0 < 2 * Real.pi * ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i) := by
      refine mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ ?_)
      rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
      · simp [h0]
      · positivity
    have hden :
        2 * Real.pi * ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i) ≤ ∏ i : ι, ((k i)! : ℝ) := by
      rw [← hprod_fact_eq, ← hprod_pow_eq]
      exact le_trans (mul_le_mul_of_nonneg_right hpow_ge
        (Finset.prod_nonneg fun i _ ↦ by positivity)) hden_S
    have hexp_le : Real.exp 1 ≤ 4 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
      have hle2 : Real.exp (1 / 2) ≤ 2 := by
        rw [neg_div, Real.exp_neg, le_inv_comm₀ (by norm_num) hpos] at hhalf
        linarith
      have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [h1]; nlinarith
    have hconst : Real.exp 1 / (2 * Real.pi) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [hexp_le, Real.two_le_pi]
    rw [multinomial_cast_eq_div hk]
    calc
      (m ! : ℝ) / ∏ i : ι, ((k i)! : ℝ) ≤
          (Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m) /
            (2 * Real.pi * ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
      _ = (Real.exp 1 / (2 * Real.pi)) * Real.sqrt m *
            (((m : ℝ) / Real.exp 1) ^ m / ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i)) := by ring
      _ = (Real.exp 1 / (2 * Real.pi)) * Real.sqrt m *
            ∏ i : ι, ((k i : ℝ) / m) ^ (-(k i : ℝ)) := by
        rw [div_exp_pow_div_prod_eq_prod_rpow hk]
      _ ≤ 2 * Real.sqrt m * ∏ i : ι, ((k i : ℝ) / m) ^ (-(k i : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _))
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _)

/-- Non-asymptotic Stirling upper bound on a multinomial coefficient written as the $m$-th power
of the per-symbol empirical entropy factor. -/
theorem multinomial_le_two_sqrt_mul_prod_pow_rpow {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    {k : ι → ℕ} (hk : ∑ i : ι, k i = m) :
    (Nat.multinomial Finset.univ k : ℝ) ≤
      2 * Real.sqrt m * (∏ i : ι, ((k i : ℝ) / m) ^ (-((k i : ℝ) / m))) ^ m := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hpow :
      (∏ i : ι, ((k i : ℝ) / m) ^ (-((k i : ℝ) / m))) ^ m =
        ∏ i : ι, ((k i : ℝ) / m) ^ (-(k i : ℝ)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hm_ne]
  rw [hpow]
  exact multinomial_le_two_sqrt_mul_prod_rpow hm hk

/-- Non-asymptotic Stirling lower bound on a multinomial coefficient with a polynomial prefactor
depending on the alphabet cardinality $|\iota|$ and block length $q$. -/
theorem inv_pow_mul_prod_rpow_le_multinomial {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 ≤ q)
    {k : ι → ℕ} (hk : ∑ i : ι, k i = q) :
    ((Real.exp 1 * Real.sqrt q) ^ Fintype.card ι)⁻¹ *
        ∏ i : ι, ((k i : ℝ) / q) ^ (-(k i : ℝ)) ≤
      (Nat.multinomial Finset.univ k : ℝ) := by
  have hnum : ((q : ℝ) / Real.exp 1) ^ q ≤ (q ! : ℝ) := by
    have hsq : 1 ≤ Real.sqrt (2 * Real.pi * (q : ℝ)) := by
      rw [← Real.sqrt_one]
      have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
      exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    calc
      ((q : ℝ) / Real.exp 1) ^ q = 1 * ((q : ℝ) / Real.exp 1) ^ q := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ (q ! : ℝ) := Stirling.le_factorial_stirling q
  have hden :
      ∏ i : ι, ((k i)! : ℝ) ≤
        (Real.exp 1 * Real.sqrt q) ^ Fintype.card ι *
          ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i) := by
    have hcard : (Real.exp 1 * Real.sqrt q) ^ Fintype.card ι =
        ∏ _i : ι, (Real.exp 1 * Real.sqrt q) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
    · simp only [h0, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_div, pow_zero, mul_one]
      have h1q : (1 : ℝ) ≤ Real.sqrt q := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
      have h1e : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    · have hki_le : k i ≤ q := by
        rw [← hk]
        exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)
      have hsq : Real.sqrt (k i) ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast hki_le)
      exact le_trans (factorial_le_exp_mul_sqrt_mul_pow hpos)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (le_of_lt (Real.exp_pos 1))) (by positivity))
  have hden_pos : 0 < ∏ i : ι, ((k i)! : ℝ) := Finset.prod_pos fun i _ ↦ by positivity
  rw [multinomial_cast_eq_div hk, ← div_exp_pow_div_prod_eq_prod_rpow hk]
  calc
    ((Real.exp 1 * Real.sqrt q) ^ Fintype.card ι)⁻¹ *
        (((q : ℝ) / Real.exp 1) ^ q / ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i)) =
        ((q : ℝ) / Real.exp 1) ^ q /
          ((Real.exp 1 * Real.sqrt q) ^ Fintype.card ι *
            ∏ i : ι, ((k i : ℝ) / Real.exp 1) ^ (k i)) := by ring
    _ ≤ (q ! : ℝ) / ∏ i : ι, ((k i)! : ℝ) := div_le_div₀ (by positivity) hnum hden_pos hden

/-! ### Regularity of $x \mapsto x \log x$ on compact intervals -/

private lemma hasDerivAt_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
  have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx)
  have hEq : (fun t : ℝ ↦ t * Real.log t) = (fun t : ℝ ↦ t) * Real.log := by
    funext t; exact (Pi.mul_apply (fun t : ℝ ↦ t) Real.log t).symm
  rw [hEq]
  simpa [one_mul, mul_inv_cancel₀ hx] using h

/-- On $[1, M]$, the entropy function $x \mapsto x \log x$ is $(\log M + 1)$-Lipschitz. -/
theorem abs_mul_log_sub_mul_log_le_of_one_le {u v M : ℝ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (huM : u ≤ M) (hvM : v ≤ M) :
    |u * Real.log u - v * Real.log v| ≤ (Real.log M + 1) * |u - v| := by
  have hderiv : ∀ x ∈ Set.Icc (1 : ℝ) M,
      HasDerivWithinAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) (Set.Icc 1 M) x :=
    fun x hx ↦ (hasDerivAt_mul_log (by linarith [hx.1])).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (1 : ℝ) M, ‖Real.log x + 1‖ ≤ Real.log M + 1 := by
    intro x hx
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.1
    have hlogM : Real.log x ≤ Real.log M := Real.log_le_log (by linarith [hx.1]) hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 1 M)
    ⟨hv1, hvM⟩ ⟨hu1, huM⟩
  simpa [Real.norm_eq_abs] using h

private lemma neg_log_le_two_div_sqrt {x : ℝ} (hx : 0 < x) :
    -Real.log x ≤ 2 / Real.sqrt x := by
  have hinv : 0 < (Real.sqrt x)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hx)
  have hlog : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv
  have h2 : -Real.log x = 2 * Real.log (Real.sqrt x)⁻¹ := by
    rw [Real.log_inv, Real.log_sqrt (le_of_lt hx)]; ring
  rw [h2, div_eq_mul_inv]; linarith

private lemma sqrt_sub_sqrt_le_sqrt_sub {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.sqrt v - Real.sqrt u ≤ Real.sqrt (v - u) := by
  rw [← Real.sqrt_sq (sub_nonneg.mpr (Real.sqrt_le_sqrt huv))]
  apply Real.sqrt_le_sqrt
  have hprod : u ≤ Real.sqrt v * Real.sqrt u := by
    calc
      u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu).symm
      _ ≤ Real.sqrt v * Real.sqrt u :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt huv) (Real.sqrt_nonneg u)
  nlinarith [Real.sq_sqrt (le_trans hu huv), Real.sq_sqrt hu]

private lemma abs_mul_log_sub_mul_log_le_four_sqrt_unit {u v : ℝ} (hu0 : 0 ≤ u) (hv1 : v ≤ 1)
    (huv : u ≤ v) :
    |u * Real.log u - v * Real.log v| ≤ 4 * Real.sqrt (v - u) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rcases eq_or_lt_of_le huv with rfl | hv_pos
    · simp
    · have hv_nonpos : v * Real.log v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv_pos) (Real.log_nonpos (le_of_lt hv_pos) hv1)
      rw [zero_mul, zero_sub, abs_neg, abs_of_nonpos hv_nonpos, sub_zero]
      have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      have hv_eq : v * (2 / Real.sqrt v) = 2 * Real.sqrt v := by
        rw [mul_div_assoc', div_eq_iff hsq_pos.ne']
        nlinarith [Real.mul_self_sqrt (le_of_lt hv_pos)]
      calc
        -(v * Real.log v) = v * (-Real.log v) := by ring
        _ ≤ v * (2 / Real.sqrt v) :=
          mul_le_mul_of_nonneg_left (neg_log_le_two_div_sqrt hv_pos) (le_of_lt hv_pos)
        _ = 2 * Real.sqrt v := hv_eq
        _ ≤ 4 * Real.sqrt v := by linarith [Real.sqrt_nonneg v]
  · have h4sqrt : ∀ x ∈ Set.Icc u v,
        HasDerivAt (fun t : ℝ ↦ 4 * Real.sqrt t) (2 / Real.sqrt x) x := by
      intro x hx
      have hs := (Real.hasDerivAt_sqrt (lt_of_lt_of_le hu_pos hx.1).ne').const_mul 4
      have hEq : 4 * (1 / (2 * Real.sqrt x)) = 2 / Real.sqrt x := by ring
      rwa [hEq] at hs
    have hmono_sub : MonotoneOn (fun x : ℝ ↦ 4 * Real.sqrt x - x * Real.log x) (Set.Icc u v) := by
      have hd : ∀ x ∈ Set.Icc u v,
          HasDerivAt (fun t : ℝ ↦ 4 * Real.sqrt t - t * Real.log t)
            (2 / Real.sqrt x - (Real.log x + 1)) x :=
        fun x hx ↦ (h4sqrt x hx).sub (hasDerivAt_mul_log (lt_of_lt_of_le hu_pos hx.1).ne')
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
        (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
      have hx' := interior_subset hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu_pos hx'.1
      have hx_le : x ≤ 1 := le_trans hx'.2 hv1
      have hlog : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx_pos) hx_le
      have hsq : Real.sqrt x ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx_le
      have h1div : (1 : ℝ) ≤ 2 / Real.sqrt x := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hx_pos)]; linarith
      linarith
    have hmono_add : MonotoneOn (fun x : ℝ ↦ 4 * Real.sqrt x + x * Real.log x) (Set.Icc u v) := by
      have hd : ∀ x ∈ Set.Icc u v,
          HasDerivAt (fun t : ℝ ↦ 4 * Real.sqrt t + t * Real.log t)
            (2 / Real.sqrt x + (Real.log x + 1)) x :=
        fun x hx ↦ (h4sqrt x hx).add (hasDerivAt_mul_log (lt_of_lt_of_le hu_pos hx.1).ne')
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
        (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hu_pos (interior_subset hx).1
      linarith [neg_log_le_two_div_sqrt hx_pos]
    have h1 := hmono_sub ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    have h2 := hmono_add ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    have habs : |u * Real.log u - v * Real.log v| ≤ 4 * (Real.sqrt v - Real.sqrt u) := by
      rw [abs_le]; constructor <;> linarith
    exact le_trans habs
      (mul_le_mul_of_nonneg_left (sqrt_sub_sqrt_le_sqrt_sub hu0 huv) (by norm_num))

/-- Quantitative Hölder-$1/2$ plus Lipschitz modulus of continuity for $x \mapsto x \log x$ on
$[0, M]$ ($M \ge 1$). -/
theorem abs_mul_log_sub_mul_log_le_sqrt {u v M : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (huM : u ≤ M) (hvM : v ≤ M) (hM1 : 1 ≤ M) :
    |u * Real.log u - v * Real.log v| ≤
      (6 + 4 * M * Real.log M) * (Real.sqrt |u - v| + |u - v|) := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (u * Real.log u), abs_sub_comm u v]
    exact this hv0 hu0 hvM huM (le_of_not_ge huv)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hC_ge_four : 4 ≤ 6 + 4 * M * Real.log M := by nlinarith
  have hC_ge_lip : Real.log M + 1 ≤ 6 + 4 * M * Real.log M := by nlinarith
  have hdiff : |u - v| = v - u := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
  rw [hdiff]
  by_cases hv1 : v ≤ 1
  · calc
      |u * Real.log u - v * Real.log v| ≤ 4 * Real.sqrt (v - u) :=
        abs_mul_log_sub_mul_log_le_four_sqrt_unit hu0 hv1 huv
      _ ≤ (6 + 4 * M * Real.log M) * Real.sqrt (v - u) :=
        mul_le_mul_of_nonneg_right hC_ge_four (Real.sqrt_nonneg _)
      _ ≤ (6 + 4 * M * Real.log M) * (Real.sqrt (v - u) + (v - u)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sub_nonneg.mpr huv)) (by linarith)
  · push Not at hv1
    by_cases hu1 : 1 ≤ u
    · have hlip := abs_mul_log_sub_mul_log_le_of_one_le hu1 (le_of_lt hv1) huM hvM
      rw [hdiff] at hlip
      calc
        |u * Real.log u - v * Real.log v| ≤ (Real.log M + 1) * (v - u) := hlip
        _ ≤ (6 + 4 * M * Real.log M) * (v - u) :=
          mul_le_mul_of_nonneg_right hC_ge_lip (sub_nonneg.mpr huv)
        _ ≤ (6 + 4 * M * Real.log M) * (Real.sqrt (v - u) + (v - u)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by linarith)
    · push Not at hu1
      have hleft : |u * Real.log u - 1 * Real.log 1| ≤ 4 * Real.sqrt (1 - u) :=
        abs_mul_log_sub_mul_log_le_four_sqrt_unit hu0 le_rfl (le_of_lt hu1)
      have hright : |1 * Real.log 1 - v * Real.log v| ≤ (Real.log M + 1) * (v - 1) := by
        have h := abs_mul_log_sub_mul_log_le_of_one_le le_rfl (le_of_lt hv1) hM1 hvM
        rwa [abs_sub_comm (1 : ℝ) v, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hv1))] at h
      have htri : |u * Real.log u - v * Real.log v| ≤
          |u * Real.log u - 1 * Real.log 1| + |1 * Real.log 1 - v * Real.log v| := by
        calc
          |u * Real.log u - v * Real.log v| =
              |(u * Real.log u - 1 * Real.log 1) + (1 * Real.log 1 - v * Real.log v)| := by
            ring_nf
          _ ≤ |u * Real.log u - 1 * Real.log 1| + |1 * Real.log 1 - v * Real.log v| :=
            abs_add_le _ _
      calc
        |u * Real.log u - v * Real.log v| ≤
            4 * Real.sqrt (1 - u) + (Real.log M + 1) * (v - 1) :=
          le_trans htri (add_le_add hleft hright)
        _ ≤ 4 * Real.sqrt (v - u) + (Real.log M + 1) * (v - u) := by
          gcongr
        _ ≤ (6 + 4 * M * Real.log M) * Real.sqrt (v - u) +
              (6 + 4 * M * Real.log M) * (v - u) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hC_ge_four (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right hC_ge_lip (sub_nonneg.mpr huv))
        _ = (6 + 4 * M * Real.log M) * (Real.sqrt (v - u) + (v - u)) := by ring

/-! ### Non-vacuity witness -/

-- Concrete non-vacuity witness on `Fin 2` with `m = 3` and `k = (2, 1)`.
private theorem multinomialAsymptotics_witness_three_two_one :
    Nat.multinomial Finset.univ (![2, 1] : Fin 2 → ℕ) = 3 ∧
      ((Real.exp 1 * Real.sqrt 3) ^ Fintype.card (Fin 2))⁻¹ *
          ∏ i : Fin 2, (((![2, 1] : Fin 2 → ℕ) i : ℝ) / 3) ^
            (-((![2, 1] : Fin 2 → ℕ) i : ℝ)) ≤
        (Nat.multinomial Finset.univ (![2, 1] : Fin 2 → ℕ) : ℝ) ∧
      (Nat.multinomial Finset.univ (![2, 1] : Fin 2 → ℕ) : ℝ) ≤
        2 * Real.sqrt 3 *
          ∏ i : Fin 2, (((![2, 1] : Fin 2 → ℕ) i : ℝ) / 3) ^
            (-((![2, 1] : Fin 2 → ℕ) i : ℝ)) ∧
      (Nat.multinomial Finset.univ (![2, 1] : Fin 2 → ℕ) : ℝ) ≤
        2 * Real.sqrt 3 *
          (∏ i : Fin 2, (((![2, 1] : Fin 2 → ℕ) i : ℝ) / 3) ^
            (-(((![2, 1] : Fin 2 → ℕ) i : ℝ) / 3))) ^ 3 := by
  have hk : ∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i = 3 := by simp [Fin.sum_univ_two]
  have hm : 1 ≤ 3 := by decide
  refine ⟨?_, inv_pow_mul_prod_rpow_le_multinomial hm hk,
    multinomial_le_two_sqrt_mul_prod_rpow hm hk,
    multinomial_le_two_sqrt_mul_prod_pow_rpow hm hk⟩
  rw [Nat.multinomial_univ_two]
  decide

end Real

end PaperLib
