/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Pseudoquotient
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercubes: $Q$-Sequences, $Q$-Polynomiality, and Non-Pseudoquotients

This module establishes, under standard Lean axioms, the Bose–Mesner $Q$-polynomial structure and
Lewis non-pseudoquotient theorem for the $d$-dimensional hypercube graph `hypercubeGraph d` ($Q_d$)
via Walsh characters on `Fin d → Bool` and binary Krawtchouk polynomials:

1. At $d = 0$, `hypercubeGraph 0` admits the trivial $Q$-sequence `fun _ ↦ 1`.
2. For every `0 < d`, `hypercubeGraph d` admits the linear $Q$-sequence
   `fun i ↦ ((d : ℝ) - 2 * (i.val : ℝ)) / 2 ^ d`, obtained by grouping Walsh characters by Hamming
   weight and proving the binary Krawtchouk three-term recurrence.
3. Consequently, `hypercubeGraph d` is $Q$-polynomial of diameter `d` for every `d : ℕ`.
4. For every `3 ≤ d`, `hypercubeGraph d` is not a Lewis pseudoquotient of diameter `d`, because
   its linear $Q$-sequence satisfies the Leonard recurrence with parameter `1 / 3` whose symmetric
   extensions to `2 * d` and `2 * d + 1` both fail the recurrence at index `d + 1`.

## Main results

- `PaperLib.SimpleGraph.isQSequence_hypercubeGraph_zero`
- `PaperLib.SimpleGraph.isQSequence_hypercubeGraph`
- `PaperLib.SimpleGraph.isQPolynomial_hypercubeGraph`
- `PaperLib.SimpleGraph.not_isPseudoquotient_hypercubeGraph`

## References

- A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer (1989),
  doi:10.1007/978-3-642-74341-2.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer (2011),
  doi:10.1007/978-1-4614-1939-6.
- P. Terwilliger, *The subconstituent algebra of an association scheme, (Part I)*,
  *Journal of Algebraic Combinatorics* **1**(4) (1992), 363–388, doi:10.1023/a:1022494701663.
- H. A. Lewis, *Homotopy in $Q$-polynomial distance-regular graphs*, *Discrete Mathematics*
  **223**(1–3) (2000), 189–206, doi:10.1016/s0012-365x(00)00045-5.

## Tags

simple graph, hypercube, Walsh character, Krawtchouk polynomial, Q-polynomial, Q-sequence,
Lewis pseudoquotient
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Walsh Characters, Hamming Weights, and Bitwise Operations -/

section WalshCharacters

private def cubeWeight {d : ℕ} (w : Fin d → Bool) : ℕ :=
  hammingDist (fun _ ↦ false) w

private lemma cubeWeight_le {d : ℕ} (w : Fin d → Bool) : cubeWeight w ≤ d :=
  (hammingDist_le_card_fintype (x := fun _ ↦ false) (y := w)).trans_eq (Fintype.card_fin d)

private lemma cubeWeight_eq_card_true {d : ℕ} (w : Fin d → Bool) :
    cubeWeight w = (Finset.univ.filter fun t : Fin d ↦ w t = true).card := by
  simp only [cubeWeight, hammingDist]
  exact congrArg Finset.card (Finset.filter_congr fun t _ ↦ by cases w t <;> simp)

private lemma cubeWeight_eq_zero_iff {d : ℕ} (w : Fin d → Bool) :
    cubeWeight w = 0 ↔ w = (fun _ ↦ false) := by
  rw [cubeWeight, hammingDist_eq_zero, eq_comm]

private def xorVec {d : ℕ} (u v : Fin d → Bool) : Fin d → Bool :=
  fun t ↦ xor (u t) (v t)

private lemma xorVec_comm {d : ℕ} (u v : Fin d → Bool) : xorVec u v = xorVec v u :=
  funext fun t ↦ Bool.xor_comm (u t) (v t)

private lemma xorVec_self {d : ℕ} (u : Fin d → Bool) : xorVec u u = (fun _ ↦ false) :=
  funext fun t ↦ Bool.xor_self (u t)

private lemma xorVec_eq_false_iff {d : ℕ} (u v : Fin d → Bool) :
    xorVec u v = (fun _ ↦ false) ↔ u = v :=
  ⟨fun h ↦ funext fun t ↦ by
      have ht := congrFun h t
      dsimp only [xorVec] at ht
      cases hu : u t <;> cases hv : v t <;> simp_all,
   fun h ↦ h ▸ xorVec_self u⟩

private lemma hammingDist_eq_cubeWeight_xorVec {d : ℕ} (u v : Fin d → Bool) :
    hammingDist u v = cubeWeight (xorVec u v) := by
  simp only [hammingDist, cubeWeight, xorVec]
  exact congrArg Finset.card (Finset.filter_congr fun t _ ↦ by cases u t <;> cases v t <;> simp)

private def singleBit {d : ℕ} (t : Fin d) : Fin d → Bool :=
  fun r ↦ decide (r = t)

private lemma singleBit_injective {d : ℕ} : Function.Injective (singleBit (d := d)) := by
  intro t₁ t₂ h
  have ht := congrFun h t₁
  simp only [singleBit, decide_true] at ht
  exact of_decide_eq_true ht.symm

private lemma cubeWeight_singleBit {d : ℕ} (t : Fin d) : cubeWeight (singleBit t) = 1 := by
  rw [cubeWeight_eq_card_true]
  have hfilt : (Finset.univ.filter fun r : Fin d ↦ singleBit t r = true) = {t} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, singleBit,
      decide_eq_true_eq]
  rw [hfilt, Finset.card_singleton]

private lemma cubeWeight_eq_one_iff {d : ℕ} (s : Fin d → Bool) :
    cubeWeight s = 1 ↔ ∃ t : Fin d, s = singleBit t := by
  constructor
  · intro h
    rw [cubeWeight_eq_card_true, Finset.card_eq_one] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨t, funext fun r ↦ ?_⟩
    have hmem : r ∈ Finset.univ.filter (fun x : Fin d ↦ s x = true) ↔ r = t := by
      rw [ht, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hrt : r = t
    · subst hrt; simp only [singleBit, decide_true]; exact hmem.mpr rfl
    · simp only [singleBit, hrt, decide_false]
      cases hsr : s r with
      | false => rfl
      | true => exact (hrt (hmem.mp hsr)).elim
  · rintro ⟨t, rfl⟩
    exact cubeWeight_singleBit t

private lemma xorVec_singleBit_involutive {d : ℕ} (t : Fin d) (s : Fin d → Bool) :
    xorVec (xorVec s (singleBit t)) (singleBit t) = s := by
  funext r
  simp only [xorVec]
  cases s r <;> cases singleBit t r <;> rfl

private lemma xorVec_singleBit_apply_self {d : ℕ} (s : Fin d → Bool) (t : Fin d) :
    xorVec s (singleBit t) t = !s t := by
  simp only [xorVec, singleBit, decide_true, Bool.xor_true]

private lemma cubeWeight_xorVec_singleBit_of_false {d : ℕ} {s : Fin d → Bool} {t : Fin d}
    (ht : s t = false) :
    cubeWeight (xorVec s (singleBit t)) = cubeWeight s + 1 := by
  rw [cubeWeight_eq_card_true, cubeWeight_eq_card_true]
  have hnot : t ∉ Finset.univ.filter (fun r : Fin d ↦ s r = true) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht, Bool.false_eq_true,
      not_false_eq_true]
  have hins : (Finset.univ.filter fun r : Fin d ↦ xorVec s (singleBit t) r = true) =
      insert t (Finset.univ.filter fun r : Fin d ↦ s r = true) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, xorVec, singleBit]
    by_cases hrt : r = t
    · subst hrt; simp [ht]
    · simp [hrt]
  rw [hins, Finset.card_insert_of_notMem hnot]

private lemma cubeWeight_xorVec_singleBit_of_true {d : ℕ} {s : Fin d → Bool} {t : Fin d}
    (ht : s t = true) :
    cubeWeight (xorVec s (singleBit t)) + 1 = cubeWeight s := by
  have hf : xorVec s (singleBit t) t = false := by
    rw [xorVec_singleBit_apply_self, ht]; rfl
  have h := cubeWeight_xorVec_singleBit_of_false hf
  rw [xorVec_singleBit_involutive] at h
  exact h.symm

private def canonVec (d : ℕ) (i : Fin (d + 1)) : Fin d → Bool :=
  fun t ↦ decide (t.val < i.val)

private lemma card_filter_lt_fin (d m : ℕ) (hm : m ≤ d) :
    (Finset.univ.filter fun t : Fin d ↦ t.val < m).card = m := by
  refine (Finset.card_bij (t := Finset.range m) (fun (t : Fin d) _ ↦ t.val) ?_ ?_ ?_).trans
    (Finset.card_range m)
  · intro t ht
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).right
  · intro t₁ _ t₂ _ h
    exact Fin.ext h
  · intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    exact ⟨⟨k, Nat.lt_of_lt_of_le hkm hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩

private lemma cubeWeight_canonVec (d : ℕ) (i : Fin (d + 1)) :
    cubeWeight (canonVec d i) = i.val := by
  rw [cubeWeight_eq_card_true]
  have hcongr : (Finset.univ.filter fun t : Fin d ↦ canonVec d i t = true) =
      Finset.univ.filter fun t : Fin d ↦ t.val < i.val :=
    Finset.filter_congr fun t _ ↦ by simp only [canonVec, decide_eq_true_eq]
  rw [hcongr]
  exact card_filter_lt_fin d i.val (Nat.le_of_lt_succ i.isLt)

private lemma exists_perm_eq_canonVec {d : ℕ} (w : Fin d → Bool) :
    ∃ σ : Equiv.Perm (Fin d),
      (fun t ↦ w (σ t)) = canonVec d ⟨cubeWeight w, Nat.lt_succ_of_le (cubeWeight_le w)⟩ := by
  let S : Finset (Fin d) := Finset.univ.filter fun t ↦ w t = true
  let T : Finset (Fin d) := Finset.univ.filter fun t ↦ t.val < cubeWeight w
  have hS : S.card = cubeWeight w := (cubeWeight_eq_card_true w).symm
  have hT : T.card = cubeWeight w := card_filter_lt_fin d (cubeWeight w) (cubeWeight_le w)
  have hc_card : (Tᶜ : Finset (Fin d)).card = (Sᶜ : Finset (Fin d)).card := by
    have h1 := Finset.card_add_card_compl T
    have h2 := Finset.card_add_card_compl S
    omega
  let e₁ : T ≃ S := Finset.equivOfCardEq (hT.trans hS.symm)
  let e₂ : (Tᶜ : Finset (Fin d)) ≃ (Sᶜ : Finset (Fin d)) := Finset.equivOfCardEq hc_card
  refine ⟨{
    toFun := fun i ↦
      if h : i ∈ T then (e₁ ⟨i, h⟩).val else (e₂ ⟨i, Finset.mem_compl.mpr h⟩).val
    invFun := fun j ↦
      if h : j ∈ S then (e₁.symm ⟨j, h⟩).val else (e₂.symm ⟨j, Finset.mem_compl.mpr h⟩).val
    left_inv := fun i ↦ by
      by_cases h : i ∈ T
      · simp only [h, ↓reduceDIte]
        have hmem : (e₁ ⟨i, h⟩).val ∈ S := (e₁ ⟨i, h⟩).property
        simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      · simp only [h, ↓reduceDIte]
        have hnot : (e₂ ⟨i, Finset.mem_compl.mpr h⟩).val ∉ S :=
          Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr h⟩).property
        simp only [hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    right_inv := fun j ↦ by
      by_cases h : j ∈ S
      · simp only [h, ↓reduceDIte]
        have hmem : (e₁.symm ⟨j, h⟩).val ∈ T := (e₁.symm ⟨j, h⟩).property
        simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [h, ↓reduceDIte]
        have hnot : (e₂.symm ⟨j, Finset.mem_compl.mpr h⟩).val ∉ T :=
          Finset.mem_compl.mp (e₂.symm ⟨j, Finset.mem_compl.mpr h⟩).property
        simp only [hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] },
    funext fun t ↦ ?_⟩
  simp only [canonVec, Equiv.coe_fn_mk]
  by_cases ht : t.val < cubeWeight w
  · have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
    simp only [htT, ↓reduceDIte, decide_eq_true_eq.mpr ht]
    exact (Finset.mem_filter.mp (e₁ ⟨t, htT⟩).property).right
  · have htT : t ∉ T := fun hm ↦ ht (Finset.mem_filter.mp hm).right
    have hnotS := Finset.mem_compl.mp (e₂ ⟨t, Finset.mem_compl.mpr htT⟩).property
    have hwf : w (e₂ ⟨t, Finset.mem_compl.mpr htT⟩).val = false :=
      Bool.eq_false_iff.mpr fun htr ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩)
    simp only [htT, ↓reduceDIte, hwf, decide_eq_false ht]

private def walshBit (b c : Bool) : ℝ :=
  if b && c then -1 else 1

private def walsh {d : ℕ} (s u : Fin d → Bool) : ℝ :=
  ∏ t : Fin d, walshBit (s t) (u t)

private lemma walsh_comm {d : ℕ} (s u : Fin d → Bool) : walsh s u = walsh u s :=
  Finset.prod_congr rfl fun t _ ↦ by cases s t <;> cases u t <;> rfl

private lemma walsh_mul_left {d : ℕ} (s₁ s₂ u : Fin d → Bool) :
    walsh s₁ u * walsh s₂ u = walsh (xorVec s₁ s₂) u := by
  simp only [walsh, xorVec, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ ↦ by
    cases s₁ t <;> cases s₂ t <;> cases u t <;> norm_num [walshBit]

private lemma walsh_mul_right {d : ℕ} (s u v : Fin d → Bool) :
    walsh s u * walsh s v = walsh (xorVec u v) s := by
  rw [walsh_comm s u, walsh_comm s v, walsh_mul_left]

private lemma walsh_false_right {d : ℕ} (s : Fin d → Bool) :
    walsh s (fun _ ↦ false) = 1 := by
  simp only [walsh, walshBit, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one]

private lemma walsh_false_left {d : ℕ} (u : Fin d → Bool) :
    walsh (fun _ ↦ false) u = 1 := by
  rw [walsh_comm, walsh_false_right]

private lemma walsh_singleBit {d : ℕ} (w : Fin d → Bool) (t : Fin d) :
    walsh w (singleBit t) = if w t then -1 else 1 := by
  rw [walsh, Finset.prod_eq_single t]
  · simp only [singleBit, decide_true, walshBit, Bool.and_true]
  · intro r _ hrt
    simp only [singleBit, hrt, decide_false, walshBit, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
  · intro hm; exact (hm (Finset.mem_univ t)).elim

private lemma sum_walsh {d : ℕ} (s : Fin d → Bool) :
    ∑ u : Fin d → Bool, walsh s u = if s = (fun _ ↦ false) then (2 : ℝ) ^ d else 0 := by
  have hprod : ∑ u : Fin d → Bool, ∏ t : Fin d, walshBit (s t) (u t) =
      ∏ t : Fin d, ∑ b : Bool, walshBit (s t) b := by
    simpa only using (Fintype.prod_sum (fun t b ↦ walshBit (s t) b)).symm
  rw [show (∑ u : Fin d → Bool, walsh s u) =
      ∑ u : Fin d → Bool, ∏ t : Fin d, walshBit (s t) (u t) from rfl, hprod]
  by_cases hs : s = (fun _ ↦ false)
  · subst hs
    simp only [↓reduceIte, Fintype.sum_bool, walshBit, Bool.false_and, Bool.false_eq_true,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [hs, ↓reduceIte]
    obtain ⟨t₀, ht₀⟩ : ∃ t : Fin d, s t = true := by
      by_contra hall
      exact hs (funext fun t ↦ by
        cases h : s t with
        | false => rfl
        | true => exact (hall ⟨t, h⟩).elim)
    refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
    simp only [Fintype.sum_bool, walshBit, ht₀, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    ring

private lemma cubeWeight_piCongrLeft {d : ℕ} (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) :
    cubeWeight (Equiv.piCongrLeft' (fun _ ↦ Bool) σ s) = cubeWeight s := by
  simp only [cubeWeight, hammingDist]
  refine Finset.card_bij (fun t _ ↦ σ.symm t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.piCongrLeft'_apply] at ht ⊢
    exact ht
  · intro t₁ _ t₂ _ h
    exact σ.symm.injective h
  · intro r hr
    refine ⟨σ r, ?_, σ.symm_apply_apply r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.piCongrLeft'_apply,
      Equiv.symm_apply_apply] at hr ⊢
    exact hr

end WalshCharacters

/-! ### 2. Krawtchouk Sums, Recurrence, and Orthogonal Polynomials -/

section Krawtchouk

private def cubeKrawtchouk (d : ℕ) (w : Fin d → Bool) (m : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = m), walsh w s

private lemma cubeKrawtchouk_zero {d : ℕ} (w : Fin d → Bool) :
    cubeKrawtchouk d w 0 = 1 := by
  simp only [cubeKrawtchouk]
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · exact walsh_false_right w
  · intro s hs hne
    exfalso
    exact hne ((cubeWeight_eq_zero_iff s).mp (Finset.mem_filter.mp hs).right)
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cubeWeight_eq_zero_iff _).mpr rfl⟩)

private lemma cubeKrawtchouk_one {d : ℕ} (w : Fin d → Bool) :
    cubeKrawtchouk d w 1 = (d : ℝ) - 2 * (cubeWeight w : ℝ) := by
  have hsum : cubeKrawtchouk d w 1 = ∑ t : Fin d, walsh w (singleBit t) := by
    simp only [cubeKrawtchouk]
    refine (Finset.sum_bij (fun t _ ↦ singleBit t) ?_ ?_ ?_ ?_).symm
    · intro t _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cubeWeight_singleBit t⟩
    · intro t₁ _ t₂ _ h
      exact singleBit_injective h
    · intro s hs
      obtain ⟨t, rfl⟩ := (cubeWeight_eq_one_iff s).mp (Finset.mem_filter.mp hs).right
      exact ⟨t, Finset.mem_univ t, rfl⟩
    · intro _ _; rfl
  rw [hsum]
  have heval : ∑ t : Fin d, walsh w (singleBit t) =
      ∑ t : Fin d, ((1 : ℝ) - 2 * if w t = true then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [walsh_singleBit]; cases w t <;> norm_num
  rw [heval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, ← cubeWeight_eq_card_true]

private lemma cubeKrawtchouk_eq_zero_of_gt {d : ℕ} (w : Fin d → Bool) {m : ℕ} (hm : d < m) :
    cubeKrawtchouk d w m = 0 := by
  simp only [cubeKrawtchouk]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hle := cubeWeight_le s
  have heq := (Finset.mem_filter.mp hs).right
  omega

private lemma cubeKrawtchouk_eq_canonVec {d : ℕ} (w : Fin d → Bool) (m : ℕ) :
    cubeKrawtchouk d w m =
      cubeKrawtchouk d (canonVec d ⟨cubeWeight w, Nat.lt_succ_of_le (cubeWeight_le w)⟩) m := by
  obtain ⟨σ, hσ⟩ := exists_perm_eq_canonVec w
  let π : (Fin d → Bool) ≃ (Fin d → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) σ
  have hwt : ∀ s : Fin d → Bool, cubeWeight (π s) = cubeWeight s := cubeWeight_piCongrLeft σ
  have hwalsh : ∀ s : Fin d → Bool,
      walsh w (π s) =
        walsh (canonVec d ⟨cubeWeight w, Nat.lt_succ_of_le (cubeWeight_le w)⟩) s := fun s ↦ by
    rw [← hσ]
    simp only [walsh]
    refine (Equiv.prod_comp σ (fun t ↦ walshBit (w t) ((π s) t))).symm.trans ?_
    exact Finset.prod_congr rfl fun t _ ↦ by simp only [π, Equiv.piCongrLeft'_apply,
      Equiv.symm_apply_apply]
  simp only [cubeKrawtchouk]
  refine Finset.sum_bij (fun s _ ↦ π.symm s) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have h := hwt (π.symm s)
    rw [π.apply_symm_apply] at h
    exact h.symm.trans hs
  · intro _ _ _ _ h
    exact π.symm.injective h
  · intro t ht
    refine ⟨π t, ?_, π.symm_apply_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rwa [hwt]
  · intro s _
    have h := hwalsh (π.symm s)
    rwa [π.apply_symm_apply] at h

private lemma cubeKrawtchouk_three_term {d : ℕ} (w : Fin d → Bool) (k : ℕ) :
    ((d : ℝ) - 2 * (cubeWeight w : ℝ)) * cubeKrawtchouk d w (k + 1) =
      ((k + 2 : ℕ) : ℝ) * cubeKrawtchouk d w (k + 2) +
        ((d : ℝ) - (k : ℝ)) * cubeKrawtchouk d w k := by
  by_cases hkd : d < k
  · rw [cubeKrawtchouk_eq_zero_of_gt w hkd,
      cubeKrawtchouk_eq_zero_of_gt w (by omega : d < k + 1),
      cubeKrawtchouk_eq_zero_of_gt w (by omega : d < k + 2)]
    ring
  have hk_le : k ≤ d := Nat.le_of_not_lt hkd
  let Wk1 : Finset (Fin d → Bool) := Finset.univ.filter fun s ↦ cubeWeight s = k + 1
  let Wk2 : Finset (Fin d → Bool) := Finset.univ.filter fun s ↦ cubeWeight s = k + 2
  let Wk0 : Finset (Fin d → Bool) := Finset.univ.filter fun s ↦ cubeWeight s = k
  have h1 : ((d : ℝ) - 2 * (cubeWeight w : ℝ)) * cubeKrawtchouk d w (k + 1) =
      ∑ s ∈ Wk1, ∑ t : Fin d, walsh w (xorVec s (singleBit t)) := by
    rw [← cubeKrawtchouk_one w]
    have hone : cubeKrawtchouk d w 1 = ∑ t : Fin d, walsh w (singleBit t) := by
      simp only [cubeKrawtchouk]
      refine (Finset.sum_bij (fun t _ ↦ singleBit t) ?_ ?_ ?_ ?_).symm
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cubeWeight_singleBit t⟩
      · intro t₁ _ t₂ _ h; exact singleBit_injective h
      · intro s hs
        obtain ⟨t, rfl⟩ := (cubeWeight_eq_one_iff s).mp (Finset.mem_filter.mp hs).right
        exact ⟨t, Finset.mem_univ t, rfl⟩
      · intro _ _; rfl
    rw [hone, cubeKrawtchouk, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [walsh_comm w (singleBit t), walsh_comm w s, walsh_mul_left, walsh_comm, xorVec_comm]
  have hsplit : ∑ s ∈ Wk1, ∑ t : Fin d, walsh w (xorVec s (singleBit t)) =
      (∑ p ∈ (Wk1 ×ˢ Finset.univ).filter (fun p : (Fin d → Bool) × Fin d ↦ p.fst p.snd = false),
          walsh w (xorVec p.fst (singleBit p.snd))) +
      (∑ p ∈ (Wk1 ×ˢ Finset.univ).filter (fun p : (Fin d → Bool) × Fin d ↦ p.fst p.snd = true),
          walsh w (xorVec p.fst (singleBit p.snd))) := by
    rw [← Finset.sum_product']
    have hpart := (Finset.sum_filter_add_sum_filter_not (Wk1 ×ˢ (Finset.univ : Finset (Fin d)))
      (fun p : (Fin d → Bool) × Fin d ↦ p.fst p.snd = false)
      (fun p ↦ walsh w (xorVec p.fst (singleBit p.snd)))).symm
    rw [hpart]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Bool.eq_false_iff, not_not]
  have hup :
      (∑ p ∈ (Wk1 ×ˢ Finset.univ).filter (fun p : (Fin d → Bool) × Fin d ↦ p.fst p.snd = false),
          walsh w (xorVec p.fst (singleBit p.snd))) =
      ((k + 2 : ℕ) : ℝ) * cubeKrawtchouk d w (k + 2) := by
    have hbij :
        (∑ p ∈ (Wk1 ×ˢ Finset.univ).filter (fun p : (Fin d → Bool) × Fin d ↦ p.fst p.snd = false),
            walsh w (xorVec p.fst (singleBit p.snd))) =
        ∑ q ∈ (Wk2 ×ˢ Finset.univ).filter (fun q : (Fin d → Bool) × Fin d ↦ q.fst q.snd = true),
            walsh w q.fst := by
      refine Finset.sum_bij
        (fun (p : (Fin d → Bool) × Fin d) _ ↦ (xorVec p.fst (singleBit p.snd), p.snd)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hmem, hf⟩ := Finset.mem_filter.mp hp
        obtain ⟨hs, _⟩ := Finset.mem_product.mp hmem
        have hwt := (Finset.mem_filter.mp hs).right
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩, ?_⟩
        · dsimp only; rw [cubeWeight_xorVec_singleBit_of_false hf, hwt]
        · dsimp only; rw [xorVec_singleBit_apply_self, hf]; rfl
      · intro p₁ _ p₂ _ h
        obtain ⟨h1', h2⟩ := Prod.mk.inj h
        rw [← h2] at h1'
        have hf1 := congrArg (fun v ↦ xorVec v (singleBit p₁.snd)) h1'
        simp only [xorVec_singleBit_involutive] at hf1
        exact Prod.ext hf1 h2
      · intro q hq
        obtain ⟨hmem, ht⟩ := Finset.mem_filter.mp hq
        obtain ⟨hs, _⟩ := Finset.mem_product.mp hmem
        have hwt := (Finset.mem_filter.mp hs).right
        refine ⟨(xorVec q.fst (singleBit q.snd), q.snd), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩, ?_⟩
          · dsimp only
            have hsub := cubeWeight_xorVec_singleBit_of_true ht
            omega
          · dsimp only; rw [xorVec_singleBit_apply_self, ht]; rfl
        · exact Prod.ext (xorVec_singleBit_involutive q.snd q.fst) rfl
      · intro _ _; rfl
    rw [hbij]
    have hgrp :
        (∑ q ∈ (Wk2 ×ˢ Finset.univ).filter (fun q : (Fin d → Bool) × Fin d ↦ q.fst q.snd = true),
            walsh w q.fst) =
        ∑ s ∈ Wk2, ∑ t ∈ Finset.univ.filter (fun t : Fin d ↦ s t = true), walsh w s := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hgrp, cubeKrawtchouk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← cubeWeight_eq_card_true s,
      (Finset.mem_filter.mp hs).right]
  have hdown :
      (∑ p ∈ (Wk1 ×ˢ Finset.univ).filter (fun p : (Fin d → Bool) × Fin d ↦ p.fst p.snd = true),
          walsh w (xorVec p.fst (singleBit p.snd))) =
      ((d : ℝ) - (k : ℝ)) * cubeKrawtchouk d w k := by
    have hbij :
        (∑ p ∈ (Wk1 ×ˢ Finset.univ).filter (fun p : (Fin d → Bool) × Fin d ↦ p.fst p.snd = true),
            walsh w (xorVec p.fst (singleBit p.snd))) =
        ∑ q ∈ (Wk0 ×ˢ Finset.univ).filter (fun q : (Fin d → Bool) × Fin d ↦ q.fst q.snd = false),
            walsh w q.fst := by
      refine Finset.sum_bij
        (fun (p : (Fin d → Bool) × Fin d) _ ↦ (xorVec p.fst (singleBit p.snd), p.snd)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hmem, ht⟩ := Finset.mem_filter.mp hp
        obtain ⟨hs, _⟩ := Finset.mem_product.mp hmem
        have hwt := (Finset.mem_filter.mp hs).right
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩, ?_⟩
        · dsimp only
          have hsub := cubeWeight_xorVec_singleBit_of_true ht
          omega
        · dsimp only; rw [xorVec_singleBit_apply_self, ht]; rfl
      · intro p₁ _ p₂ _ h
        obtain ⟨h1', h2⟩ := Prod.mk.inj h
        rw [← h2] at h1'
        have hf1 := congrArg (fun v ↦ xorVec v (singleBit p₁.snd)) h1'
        simp only [xorVec_singleBit_involutive] at hf1
        exact Prod.ext hf1 h2
      · intro q hq
        obtain ⟨hmem, hf⟩ := Finset.mem_filter.mp hq
        obtain ⟨hs, _⟩ := Finset.mem_product.mp hmem
        have hwt := (Finset.mem_filter.mp hs).right
        refine ⟨(xorVec q.fst (singleBit q.snd), q.snd), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩, ?_⟩
          · dsimp only; rw [cubeWeight_xorVec_singleBit_of_false hf, hwt]
          · dsimp only; rw [xorVec_singleBit_apply_self, hf]; rfl
        · exact Prod.ext (xorVec_singleBit_involutive q.snd q.fst) rfl
      · intro _ _; rfl
    rw [hbij]
    have hgrp :
        (∑ q ∈ (Wk0 ×ˢ Finset.univ).filter (fun q : (Fin d → Bool) × Fin d ↦ q.fst q.snd = false),
            walsh w q.fst) =
        ∑ s ∈ Wk0, ∑ t ∈ Finset.univ.filter (fun t : Fin d ↦ s t = false), walsh w s := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hgrp, cubeKrawtchouk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard_false : (Finset.univ.filter fun t : Fin d ↦ s t = false).card = d - k := by
      have hcompl : (Finset.univ.filter fun t : Fin d ↦ s t = true)ᶜ =
          Finset.univ.filter fun t : Fin d ↦ s t = false := by
        ext t
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.eq_false_iff]
      have htot := Finset.card_add_card_compl (Finset.univ.filter fun t : Fin d ↦ s t = true)
      rw [hcompl, ← cubeWeight_eq_card_true s, (Finset.mem_filter.mp hs).right,
        Fintype.card_fin] at htot
      omega
    rw [Finset.sum_const, nsmul_eq_mul, hcard_false, Nat.cast_sub hk_le]
  rw [h1, hsplit, hup, hdown]

private noncomputable def krawtchoukPoly (d : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
      Polynomial.C (((k + 2 : ℕ) : ℝ)⁻¹) *
        (Polynomial.X * krawtchoukPoly d (k + 1) -
          Polynomial.C ((d : ℝ) - (k : ℝ)) * krawtchoukPoly d k)

private lemma natDegree_krawtchoukPoly (d : ℕ) :
    ∀ m : ℕ, (krawtchoukPoly d m).natDegree = m
  | 0 => by simp [krawtchoukPoly]
  | 1 => by simp [krawtchoukPoly]
  | k + 2 => by
      have hk := natDegree_krawtchoukPoly d k
      have hk1 := natDegree_krawtchoukPoly d (k + 1)
      have hne1 : krawtchoukPoly d (k + 1) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hk1; omega
      have hdegP : (Polynomial.X * krawtchoukPoly d (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_X_mul hne1, hk1]
      have hdegR : (Polynomial.C ((d : ℝ) - (k : ℝ)) * krawtchoukPoly d k).natDegree ≤ k :=
        (Polynomial.natDegree_C_mul_le _ _).trans_eq hk
      have hsub : (Polynomial.X * krawtchoukPoly d (k + 1) -
          Polynomial.C ((d : ℝ) - (k : ℝ)) * krawtchoukPoly d k).natDegree = k + 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdegP]
      have hc : (((k + 2 : ℕ) : ℝ)⁻¹) ≠ 0 := by positivity
      simp only [krawtchoukPoly]
      rw [Polynomial.natDegree_C_mul hc, hsub]

private lemma eval_krawtchoukPoly {d : ℕ} (w : Fin d → Bool) :
    ∀ m : ℕ, (krawtchoukPoly d m).eval ((d : ℝ) - 2 * (cubeWeight w : ℝ)) =
      cubeKrawtchouk d w m
  | 0 => by simp [krawtchoukPoly, cubeKrawtchouk_zero]
  | 1 => by simp [krawtchoukPoly, cubeKrawtchouk_one]
  | k + 2 => by
      have ih0 := eval_krawtchoukPoly w k
      have ih1 := eval_krawtchoukPoly w (k + 1)
      have hrec := cubeKrawtchouk_three_term w k
      have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [krawtchoukPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, ih0, ih1]
      have hdiff : ((d : ℝ) - 2 * (cubeWeight w : ℝ)) * cubeKrawtchouk d w (k + 1) -
          ((d : ℝ) - (k : ℝ)) * cubeKrawtchouk d w k =
          ((k + 2 : ℕ) : ℝ) * cubeKrawtchouk d w (k + 2) := by linarith
      rw [hdiff, inv_mul_cancel_left₀ hne]

end Krawtchouk

/-! ### 3. Bose–Mesner Idempotents and $Q$-Sequences for `hypercubeGraph d` -/

section HypercubeQSequence

private noncomputable def cubeIdem (d : ℕ) (j : Fin (d + 1)) :
    Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  Matrix.of fun u v ↦
    ((2 : ℝ) ^ d)⁻¹ *
      ∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = j.val),
        walsh s u * walsh s v

private def cubeQMat (d : ℕ) (i j : Fin (d + 1)) : ℝ :=
  cubeKrawtchouk d (canonVec d i) j.val

private lemma card_fin_bool_real (d : ℕ) :
    (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private lemma cubeIdem_ne_zero (d : ℕ) (j : Fin (d + 1)) : cubeIdem d j ≠ 0 := by
  intro h0
  have h := congrFun (congrFun h0 (fun _ ↦ false)) (fun _ ↦ false)
  simp only [cubeIdem, Matrix.of_apply, Matrix.zero_apply] at h
  have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = j.val),
      walsh s (fun _ ↦ false) * walsh s (fun _ ↦ false) = 1 := fun s _ ↦ by
    rw [walsh_false_right, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hmem : canonVec d j ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cubeWeight_canonVec d j⟩
  have hcard_pos : (0 : ℝ) <
      ((Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = j.val)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨canonVec d j, hmem⟩)
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ *
      ((Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = j.val)).card : ℝ) :=
    mul_pos (by positivity) hcard_pos
  linarith

private lemma cubeIdem_transpose (d : ℕ) (j : Fin (d + 1)) :
    (cubeIdem d j).transpose = cubeIdem d j := by
  ext u v
  simp only [Matrix.transpose_apply, cubeIdem, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma cubeIdem_mul (d : ℕ) (j k : Fin (d + 1)) :
    cubeIdem d j * cubeIdem d k = if j = k then cubeIdem d j else 0 := by
  let Sj : Finset (Fin d → Bool) := Finset.univ.filter fun s ↦ cubeWeight s = j.val
  let Sk : Finset (Fin d → Bool) := Finset.univ.filter fun s ↦ cubeWeight s = k.val
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  ext u v
  have hstep : (cubeIdem d j * cubeIdem d k) u v =
      (((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d)⁻¹) *
        ∑ s ∈ Sj, ∑ t ∈ Sk, walsh s u * walsh t v * (if s = t then (2 : ℝ) ^ d else 0) := by
    simp only [Matrix.mul_apply, cubeIdem, Matrix.of_apply]
    have hmul : ∀ x : Fin d → Bool,
        (((2 : ℝ) ^ d)⁻¹ * ∑ s ∈ Sj, walsh s u * walsh s x) *
        (((2 : ℝ) ^ d)⁻¹ * ∑ t ∈ Sk, walsh t x * walsh t v) =
        (((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d)⁻¹) *
          ∑ s ∈ Sj, ∑ t ∈ Sk, walsh s u * walsh t v * walsh (xorVec s t) x := fun x ↦ by
      rw [mul_mul_mul_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← walsh_mul_left]
      ring
    rw [Finset.sum_congr rfl fun x _ ↦ hmul x, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hreord :
        (∑ s ∈ Sj, ∑ x : Fin d → Bool, ∑ t ∈ Sk, walsh s u * walsh t v * walsh (xorVec s t) x) =
        ∑ s ∈ Sj, ∑ t ∈ Sk, walsh s u * walsh t v * ∑ x : Fin d → Bool, walsh (xorVec s t) x :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hreord]
    simp_rw [sum_walsh, xorVec_eq_false_iff]
  rw [hstep]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, cubeIdem, Matrix.of_apply]
    have hinner :
        (∑ s ∈ Sj, ∑ t ∈ Sj, walsh s u * walsh t v * (if s = t then (2 : ℝ) ^ d else 0)) =
        (2 : ℝ) ^ d * ∑ s ∈ Sj, walsh s u * walsh s v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte, mul_comm]
      · intro t _ hts; simp only [hts.symm, ↓reduceIte, mul_zero]
      · intro hnot; exact (hnot hs).elim
    rw [hinner]
    calc (((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d)⁻¹) * ((2 : ℝ) ^ d * ∑ s ∈ Sj, walsh s u * walsh s v)
        = ((2 : ℝ) ^ d)⁻¹ * ((((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ d) *
            ∑ s ∈ Sj, walsh s u * walsh s v) := by ring
      _ = ((2 : ℝ) ^ d)⁻¹ * ∑ s ∈ Sj, walsh s u * walsh s v := by
            rw [inv_mul_cancel₀ h2ne, one_mul]
  · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
    have hzero : ∑ s ∈ Sj, ∑ t ∈ Sk, walsh s u * walsh t v * (if s = t then (2 : ℝ) ^ d else 0) =
        0 := by
      refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
      have hst : s ≠ t := fun h ↦ by
        apply hjk
        exact Fin.ext ((Finset.mem_filter.mp hs).right.symm.trans
          (h ▸ (Finset.mem_filter.mp ht).right))
      simp only [hst, ↓reduceIte, mul_zero]
    rw [hzero, mul_zero]

private lemma cubeIdem_sum (d : ℕ) :
    ∑ j : Fin (d + 1), cubeIdem d j = (hypercubeGraph d).distMatrix 0 := by
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  ext u v
  simp only [Matrix.sum_apply, cubeIdem, Matrix.of_apply, ← Finset.mul_sum]
  have hpart :
      (∑ j : Fin (d + 1),
        ∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = j.val),
          walsh s u * walsh s v) =
      ∑ s : Fin d → Bool, walsh s u * walsh s v := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
      exact ⟨⟨cubeWeight s, Nat.lt_succ_of_le (cubeWeight_le s)⟩, rfl⟩
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hsa hsb
      exact hab (Fin.ext ((Finset.mem_filter.mp hsa).right.symm.trans
        (Finset.mem_filter.mp hsb).right))
  rw [hpart]
  simp_rw [walsh_mul_right, sum_walsh, xorVec_eq_false_iff]
  rw [distMatrix_zero, Matrix.one_apply]
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte, inv_mul_cancel₀ h2ne]
  · simp only [huv, ↓reduceIte, mul_zero]

private lemma cubeIdem_zero (d : ℕ) :
    cubeIdem d ⟨0, Nat.zero_lt_succ d⟩ =
      ((Fintype.card (Fin d → Bool) : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [card_fin_bool_real]
  ext u v
  simp only [cubeIdem, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  have hsum : (∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = 0),
      walsh s u * walsh s v) = 1 := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · rw [walsh_false_left, walsh_false_left, mul_one]
    · intro s hs hne
      exfalso
      exact hne ((cubeWeight_eq_zero_iff s).mp (Finset.mem_filter.mp hs).right)
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cubeWeight_eq_zero_iff _).mpr rfl⟩)
  rw [hsum, mul_one]

private lemma cubeIdem_expand (d : ℕ) (j : Fin (d + 1)) :
    (Fintype.card (Fin d → Bool) : ℝ) • cubeIdem d j =
      ∑ i : Fin (d + 1), cubeQMat d i j • (hypercubeGraph d).distMatrix i.val := by
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [card_fin_bool_real]
  ext u v
  simp only [Matrix.smul_apply, smul_eq_mul, cubeIdem, Matrix.of_apply]
  have hlhs : (2 : ℝ) ^ d * (((2 : ℝ) ^ d)⁻¹ *
      ∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ cubeWeight s = j.val),
        walsh s u * walsh s v) =
      cubeQMat d ⟨hammingDist u v,
        Nat.lt_succ_of_le ((hammingDist_le_card_fintype (x := u) (y := v)).trans_eq
          (Fintype.card_fin d))⟩ j := by
    rw [mul_inv_cancel_left₀ h2ne]
    simp_rw [walsh_mul_right]
    change cubeKrawtchouk d (xorVec u v) j.val = _
    rw [cubeKrawtchouk_eq_canonVec (xorVec u v) j.val, cubeQMat]
    congr 1
    exact congrArg (canonVec d) (Fin.ext (hammingDist_eq_cubeWeight_xorVec u v).symm)
  rw [hlhs]
  have hrhs :
      (∑ i : Fin (d + 1), cubeQMat d i j • (hypercubeGraph d).distMatrix i.val) u v =
      ∑ i : Fin (d + 1), cubeQMat d i j * (hypercubeGraph d).distMatrix i.val u v := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hrhs]
  have hlt : hammingDist u v < d + 1 :=
    Nat.lt_succ_of_le ((hammingDist_le_card_fintype (x := u) (y := v)).trans_eq
      (Fintype.card_fin d))
  rw [Finset.sum_eq_single ⟨hammingDist u v, hlt⟩]
  · rw [distMatrix_apply_of_edist_eq (edist_hypercubeGraph u v), mul_one]
  · intro i _ hi
    have hne : (hypercubeGraph d).edist u v ≠ (i.val : ℕ∞) := by
      rw [edist_hypercubeGraph]
      intro heq
      exact hi (Fin.ext (Nat.cast_injective heq).symm)
    rw [distMatrix_apply_of_edist_ne hne, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma cubeQMat_one {d : ℕ} (hd : 0 < d) (i : Fin (d + 1)) :
    cubeQMat d i ⟨1, Nat.succ_lt_succ hd⟩ = (d : ℝ) - 2 * (i.val : ℝ) := by
  rw [cubeQMat, cubeKrawtchouk_one, cubeWeight_canonVec]

private lemma qPolynomialOrdering_hypercubeGraph (d : ℕ) :
    QPolynomialOrdering (hypercubeGraph d) d (cubeIdem d) (cubeQMat d) := by
  refine ⟨cubeIdem_ne_zero d, cubeIdem_transpose d, cubeIdem_mul d, cubeIdem_sum d,
    cubeIdem_zero d, cubeIdem_expand d, fun hd j ↦ ⟨krawtchoukPoly d j.val,
      natDegree_krawtchoukPoly d j.val, fun i ↦ ?_⟩⟩
  rw [cubeQMat_one hd i, cubeQMat, ← cubeWeight_canonVec d i, eval_krawtchoukPoly]

/-- The $0$-dimensional hypercube `hypercubeGraph 0` admits the $Q$-sequence `fun _ ↦ 1`. -/
theorem isQSequence_hypercubeGraph_zero :
    IsQSequence (hypercubeGraph 0) 0 (fun _ ↦ 1) := by
  refine ⟨connected_hypercubeGraph 0, diam_hypercubeGraph 0, cubeIdem 0, cubeQMat 0,
    qPolynomialOrdering_hypercubeGraph 0, ?_⟩
  have h0 := cubeIdem_expand 0 ⟨0, Nat.zero_lt_succ 0⟩
  rw [card_fin_bool_real 0, pow_zero, one_smul] at h0
  rw [show (⟨min 1 0, Nat.lt_succ_of_le (Nat.min_le_right 1 0)⟩ : Fin 1) = ⟨0, by decide⟩ from
    Fin.ext rfl, h0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cubeQMat, cubeKrawtchouk_zero]

/-- For every `0 < d`, the $d$-dimensional hypercube `hypercubeGraph d` admits the linear
$Q$-sequence `i ↦ (d - 2 * i) / 2 ^ d`. -/
theorem isQSequence_hypercubeGraph {d : ℕ} (hd : 0 < d) :
    IsQSequence (hypercubeGraph d) d (fun i ↦ ((d : ℝ) - 2 * (i.val : ℝ)) / 2 ^ d) := by
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  refine ⟨connected_hypercubeGraph d, diam_hypercubeGraph d, cubeIdem d, cubeQMat d,
    qPolynomialOrdering_hypercubeGraph d, ?_⟩
  have h1 := congrArg (((2 : ℝ) ^ d)⁻¹ • ·) (cubeIdem_expand d ⟨1, Nat.succ_lt_succ hd⟩)
  rw [card_fin_bool_real d, smul_smul, inv_mul_cancel₀ h2ne, one_smul, Finset.smul_sum] at h1
  have hmin : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
      ⟨1, Nat.succ_lt_succ hd⟩ := Fin.ext (by dsimp only; omega)
  rw [hmin, h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, cubeQMat_one hd i, inv_mul_eq_div]

/-- Every $d$-dimensional hypercube `hypercubeGraph d` is $Q$-polynomial of diameter `d`. -/
theorem isQPolynomial_hypercubeGraph (d : ℕ) : (hypercubeGraph d).IsQPolynomial d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact isQSequence_hypercubeGraph_zero.isQPolynomial
  · exact (isQSequence_hypercubeGraph hd).isQPolynomial

end HypercubeQSequence

/-! ### 4. Non-Pseudoquotient Theorem for `hypercubeGraph d` (`3 ≤ d`) -/

section NotPseudoquotient

/-- For every `3 ≤ d`, the $d$-dimensional hypercube `hypercubeGraph d` is not a Lewis
pseudoquotient of diameter `d`. -/
theorem not_isPseudoquotient_hypercubeGraph {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsPseudoquotient (hypercubeGraph d) d := by
  intro hpq
  let θ : Fin (d + 1) → ℝ := fun i ↦ ((d : ℝ) - 2 * (i.val : ℝ)) / 2 ^ d
  have hθ : IsQSequence (hypercubeGraph d) d θ := isQSequence_hypercubeGraph (by omega)
  have hrec : SatisfiesLeonardRecurrence d θ (1 / 3) := by
    rw [satisfiesLeonardRecurrence_iff]
    refine ⟨by norm_num, fun k hk ↦ ?_⟩
    simp only [θ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [isPseudoquotient_iff] at hpq
  rcases hpq with h2d | h2d1
  · have hext := h2d.extend_leonard hθ hrec
    have hstep := hext.right (d + 1) (by omega) (by omega)
    have he1 : extendQSequence d (2 * d) h2d.target_diam_eq θ ⟨d + 1 - 2, by omega⟩ =
        θ ⟨d - 1, by omega⟩ := by
      rw [extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega)]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    have he2 : extendQSequence d (2 * d) h2d.target_diam_eq θ ⟨d + 1 - 1, by omega⟩ =
        θ ⟨d, by omega⟩ := by
      rw [extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega)]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    have he3 : extendQSequence d (2 * d) h2d.target_diam_eq θ ⟨d + 1 - 3, by omega⟩ =
        θ ⟨d - 2, by omega⟩ := by
      rw [extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega)]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    have he4 : extendQSequence d (2 * d) h2d.target_diam_eq θ ⟨d + 1, by omega⟩ =
        θ ⟨d - 1, by omega⟩ := by
      rw [extendQSequence_of_gt _ _ _ _ _ (by dsimp only; omega)]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    rw [he1, he2, he3, he4] at hstep
    simp only [θ, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d),
      Nat.cast_one, Nat.cast_ofNat] at hstep
    have hscaled : ((2 : ℝ) ^ d) * ((((d : ℝ) - 2 * ((d : ℝ) - 1)) / (2 : ℝ) ^ d) -
        (((d : ℝ) - 2 * (d : ℝ)) / (2 : ℝ) ^ d)) =
        ((2 : ℝ) ^ d) * ((1 / 3 : ℝ) * ((((d : ℝ) - 2 * ((d : ℝ) - 2)) / (2 : ℝ) ^ d) -
          (((d : ℝ) - 2 * ((d : ℝ) - 1)) / (2 : ℝ) ^ d))) :=
      congrArg ((2 : ℝ) ^ d * ·) hstep
    have h2ne : (2 : ℝ) ^ d ≠ 0 := h2pos.ne'
    have hfin : (2 : ℝ) = 2 / 3 := by
      have hl : ((2 : ℝ) ^ d) * ((((d : ℝ) - 2 * ((d : ℝ) - 1)) / (2 : ℝ) ^ d) -
          (((d : ℝ) - 2 * (d : ℝ)) / (2 : ℝ) ^ d)) = 2 := by
        rw [← sub_div, mul_div_cancel₀ _ h2ne]; ring
      have hr : ((2 : ℝ) ^ d) * ((1 / 3 : ℝ) * ((((d : ℝ) - 2 * ((d : ℝ) - 2)) / (2 : ℝ) ^ d) -
          (((d : ℝ) - 2 * ((d : ℝ) - 1)) / (2 : ℝ) ^ d))) = 2 / 3 := by
        rw [← sub_div, ← mul_assoc, mul_comm ((2 : ℝ) ^ d) (1 / 3 : ℝ), mul_assoc,
          mul_div_cancel₀ _ h2ne]
        ring
      linarith
    norm_num at hfin
  · have hext := h2d1.extend_leonard hθ hrec
    have hstep := hext.right (d + 1) (by omega) (by omega)
    have he1 : extendQSequence d (2 * d + 1) h2d1.target_diam_eq θ ⟨d + 1 - 2, by omega⟩ =
        θ ⟨d - 1, by omega⟩ := by
      rw [extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega)]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    have he2 : extendQSequence d (2 * d + 1) h2d1.target_diam_eq θ ⟨d + 1 - 1, by omega⟩ =
        θ ⟨d, by omega⟩ := by
      rw [extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega)]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    have he3 : extendQSequence d (2 * d + 1) h2d1.target_diam_eq θ ⟨d + 1 - 3, by omega⟩ =
        θ ⟨d - 2, by omega⟩ := by
      rw [extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega)]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    have he4 : extendQSequence d (2 * d + 1) h2d1.target_diam_eq θ ⟨d + 1, by omega⟩ =
        θ ⟨d, by omega⟩ := by
      rw [extendQSequence_of_gt _ _ _ _ _ (by dsimp only; omega)]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    rw [he1, he2, he3, he4] at hstep
    simp only [θ, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d),
      Nat.cast_one, Nat.cast_ofNat] at hstep
    have hscaled : ((2 : ℝ) ^ d) * ((((d : ℝ) - 2 * ((d : ℝ) - 1)) / (2 : ℝ) ^ d) -
        (((d : ℝ) - 2 * (d : ℝ)) / (2 : ℝ) ^ d)) =
        ((2 : ℝ) ^ d) * ((1 / 3 : ℝ) * ((((d : ℝ) - 2 * ((d : ℝ) - 2)) / (2 : ℝ) ^ d) -
          (((d : ℝ) - 2 * (d : ℝ)) / (2 : ℝ) ^ d))) :=
      congrArg ((2 : ℝ) ^ d * ·) hstep
    have h2ne : (2 : ℝ) ^ d ≠ 0 := h2pos.ne'
    have hfin : (2 : ℝ) = 4 / 3 := by
      have hl : ((2 : ℝ) ^ d) * ((((d : ℝ) - 2 * ((d : ℝ) - 1)) / (2 : ℝ) ^ d) -
          (((d : ℝ) - 2 * (d : ℝ)) / (2 : ℝ) ^ d)) = 2 := by
        rw [← sub_div, mul_div_cancel₀ _ h2ne]; ring
      have hr : ((2 : ℝ) ^ d) * ((1 / 3 : ℝ) * ((((d : ℝ) - 2 * ((d : ℝ) - 2)) / (2 : ℝ) ^ d) -
          (((d : ℝ) - 2 * (d : ℝ)) / (2 : ℝ) ^ d))) = 4 / 3 := by
        rw [← sub_div, ← mul_assoc, mul_comm ((2 : ℝ) ^ d) (1 / 3 : ℝ), mul_assoc,
          mul_div_cancel₀ _ h2ne]
        ring
      linarith
    norm_num at hfin

end NotPseudoquotient

end PaperLib.SimpleGraph

end
