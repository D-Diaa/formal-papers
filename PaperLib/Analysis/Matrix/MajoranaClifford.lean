module

public import PaperLib.Analysis.Matrix.FermionicFock
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.SymmDiff
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Majorana Clifford Isomorphism, Reversal Involution, and Trace Determinant Formula

This module constructs the canonical `ℂ`-algebra isomorphism between the complex Clifford algebra
`CliffordAlgebra (majoranaQuadraticForm ι)` and the fermionic Fock-space matrix algebra
`Matrix (Finset ι) (Finset ι) ℂ` under standard Lean axioms, transports `CliffordAlgebra.reverse`
to `majoranaReverse`, and proves the spinor endomorphism trace-determinant identity
`trace_linearMap_eq_det_one_add_of_majorana`.

## Main definitions

- `PaperLib.FermionicFock.majoranaQuadraticForm` and `PaperLib.FermionicFock.majoranaHom`: the
  standard sum-of-squares quadratic form on `(ι × Bool) → ℂ` and the canonical Clifford-algebra
  homomorphism into `Matrix (Finset ι) (Finset ι) ℂ`.
- `PaperLib.FermionicFock.majoranaMonomial`, `PaperLib.FermionicFock.majoranaMonomialBasis`, and
  `PaperLib.FermionicFock.cliffordMonomial`: lexicographically ordered Majorana and Clifford
  monomials and the induced Fock-space basis.
- `PaperLib.FermionicFock.majoranaCliffordEquiv`: the canonical `ℂ`-algebra isomorphism
  `CliffordAlgebra (majoranaQuadraticForm ι) ≃ₐ[ℂ] Matrix (Finset ι) (Finset ι) ℂ`.
- `PaperLib.FermionicFock.majoranaReverse`: the transported Clifford reversal involution on
  `Matrix (Finset ι) (Finset ι) ℂ`.

## Main results

- `PaperLib.FermionicFock.trace_majoranaMonomial_mul` and
  `PaperLib.FermionicFock.linearIndependent_majoranaMonomial`: trace orthogonality and linear
  independence of Majorana monomials.
- `PaperLib.FermionicFock.trace_majoranaReverse` and `PaperLib.FermionicFock.majoranaReverse_exp`:
  trace invariance and matrix-exponential equivariance of `majoranaReverse`.
- `PaperLib.FermionicFock.trace_linearMap_eq_det_one_add_of_majorana`: for any unital
  multiplicative linear endomorphism `Φ` stabilizing the Majorana span with matrix `M`,
  `LinearMap.trace ℂ _ Φ = (1 + M).det`.

## References

- C. Chevalley, *The Algebraic Theory of Spinors and Clifford Algebras*, Collected Works, Vol. 2,
  Springer (1997), `ISBN 978-3-540-57063-9`.
- I. Klich, *A note on the full counting statistics of paired fermions*, J. Stat. Mech. Theory Exp.
  (2014), P11006, `doi:10.1088/1742-5468/2014/11/P11006`.
-/

public section

noncomputable section

namespace PaperLib.FermionicFock

open scoped Matrix ComplexOrder

/-! ### 0. Generic Lexicographic Monomial Algebra for Anticommuting Involutions -/

section GenericClifford

private def genMonomial {α A : Type*} [LinearOrder α] [Ring A] (γ : α → A) (S : Finset α) : A :=
  ((S.sort (· ≤ ·)).map γ).prod

private lemma pairwise_lt_of_le_nodup {α : Type*} [LinearOrder α] :
    ∀ {l : List α}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢; obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    exact ⟨fun y hy ↦ lt_of_le_of_ne (hle.1 y hy) (fun h ↦ hx (h ▸ hy)),
      pairwise_lt_of_le_nodup hle.2 hxs⟩

private lemma gen_mul_list_of_notMem {α A : Type*} [Ring A] [Algebra ℂ A]
    {γ : α → A} (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0)
    {a : α} {l : List α} (ha : a ∉ l) :
    γ a * (l.map γ).prod = (-1 : ℂ) ^ l.length • ((l.map γ).prod * γ a) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at ha
    have hax : γ a * γ x = -(γ x * γ a) := eq_neg_of_add_eq_zero_left (hanti a x ha.1)
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', mul_smul, neg_one_smul,
      ← mul_assoc, hax, neg_mul, mul_assoc (γ x), ih ha.2, mul_smul_comm, ← mul_assoc (γ x)]

private lemma gen_mul_list_of_mem_nodup {α A : Type*} [Ring A] [Algebra ℂ A]
    {γ : α → A} (hsq : ∀ a, γ a * γ a = 1)
    (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0)
    {a : α} {l : List α} (ha : a ∈ l) (hl : l.Nodup) :
    γ a * (l.map γ).prod = (-1 : ℂ) ^ (l.length - 1) • ((l.map γ).prod * γ a) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp ha with rfl | hmem
    · rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel,
        ← mul_assoc, hsq a, one_mul]
      conv_rhs =>
        rw [gen_mul_list_of_notMem hanti hx, smul_mul_assoc, mul_assoc, hsq a, mul_one,
          ← smul_assoc, smul_eq_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    · have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      have hlen : (x :: xs).length - 1 = (xs.length - 1) + 1 := by simp; omega
      have hax : γ a * γ x = -(γ x * γ a) :=
        eq_neg_of_add_eq_zero_left (hanti a x (fun h ↦ hx (h ▸ hmem)))
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hax, neg_mul, mul_assoc (γ x),
        ih hmem hxs, mul_smul_comm, hlen, pow_succ, mul_smul, neg_one_smul, smul_neg, ← mul_assoc]

private lemma half_tri_add (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, show (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m by ring,
      Nat.mul_add_div (by decide : 0 < 2)]

private lemma gen_list_mul_self {α A : Type*} [Ring A] [Algebra ℂ A]
    {γ : α → A} (hsq : ∀ a, γ a * γ a = 1)
    (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0) {l : List α} (hl : l.Nodup) :
    (l.map γ).prod * (l.map γ).prod = (-1 : ℂ) ^ (l.length * (l.length - 1) / 2) • 1 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hl
    have hinv : (xs.map γ).prod * γ a = (-1 : ℂ) ^ xs.length • (γ a * (xs.map γ).prod) := by
      rw [gen_mul_list_of_notMem hanti ha, ← smul_assoc, smul_eq_mul, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_smul]
    calc ((a :: xs).map γ).prod * ((a :: xs).map γ).prod
        = γ a * ((xs.map γ).prod * γ a) * (xs.map γ).prod := by simp [mul_assoc]
      _ = (-1 : ℂ) ^ xs.length • ((γ a * γ a) * ((xs.map γ).prod * (xs.map γ).prod)) := by
          rw [hinv]; simp [mul_assoc]
      _ = (-1 : ℂ) ^ ((a :: xs).length * ((a :: xs).length - 1) / 2) • 1 := by
          rw [hsq, one_mul, ih hxs, ← smul_assoc, smul_eq_mul, ← pow_add, half_tri_add]; simp

private lemma gen_list_reverse {α A : Type*} [Ring A] [Algebra ℂ A]
    {γ : α → A} (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0)
    {l : List α} (hl : l.Nodup) :
    (l.reverse.map γ).prod = (-1 : ℂ) ^ (l.length * (l.length - 1) / 2) • (l.map γ).prod := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hl
    have hinv : (xs.map γ).prod * γ a = (-1 : ℂ) ^ xs.length • (γ a * (xs.map γ).prod) := by
      rw [gen_mul_list_of_notMem hanti ha, ← smul_assoc, smul_eq_mul, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_smul]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih hxs, smul_mul_assoc, hinv, ← smul_assoc,
      smul_eq_mul, ← pow_add, add_comm (xs.length * (xs.length - 1) / 2) xs.length, half_tri_add,
      List.length_cons, Nat.succ_sub_one]

private lemma gen_mul_sorted {α A : Type*} [LinearOrder α] [Ring A] [Algebra ℂ A]
    {γ : α → A} (hsq : ∀ a, γ a * γ a = 1)
    (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0) (a : α) :
    ∀ {l : List α}, l.Pairwise (· < ·) →
      ∃ (c : ℂ) (l' : List α), c ^ 2 = 1 ∧ l'.Pairwise (· < ·) ∧
        l'.toFinset = symmDiff {a} l.toFinset ∧ γ a * (l.map γ).prod = c • (l'.map γ).prod
  | [], _ => ⟨1, [a], by norm_num, by simp,
      by ext y; simp [Finset.mem_symmDiff, eq_comm], by simp⟩
  | x :: xs, hl => by
    rw [List.pairwise_cons] at hl
    rcases lt_trichotomy a x with hlt | rfl | hgt
    · refine ⟨1, a :: x :: xs, by norm_num, List.pairwise_cons.mpr
        ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hlt) (fun h ↦ hlt.trans (hl.1 y h)),
         List.pairwise_cons.mpr hl⟩, ?_, by simp⟩
      have hna : a ∉ x :: xs := fun h ↦
        (List.mem_cons.mp h).elim (fun e ↦ hlt.ne e) (fun hm ↦ (hlt.trans (hl.1 a hm)).false)
      ext y; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
        Finset.mem_symmDiff, Finset.mem_singleton]
      rcases eq_or_ne y a with rfl | hya <;> simp_all
    · have hax : a ∉ xs := fun h ↦ (hl.1 a h).false
      refine ⟨1, xs, by norm_num, hl.2, ?_, by simp [← mul_assoc, hsq a]⟩
      ext y; simp only [List.mem_toFinset, List.toFinset_cons, Finset.mem_symmDiff,
        Finset.mem_singleton, Finset.mem_insert]
      rcases eq_or_ne y a with rfl | hya <;> simp_all
    · obtain ⟨c, l', hc, hl', hfin, hmul⟩ := gen_mul_sorted hsq hanti a hl.2
      have hax : γ a * γ x = -(γ x * γ a) := eq_neg_of_add_eq_zero_left (hanti a x hgt.ne')
      have hpw : (x :: l').Pairwise (· < ·) := List.pairwise_cons.mpr ⟨fun y hy ↦ by
        have hy' := (Finset.ext_iff.mp hfin y).mp (List.mem_toFinset.mpr hy)
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.mem_toFinset] at hy'
        rcases hy' with ⟨rfl, _⟩ | ⟨hyxs, _⟩ <;> [exact hgt; exact hl.1 y hyxs], hl'⟩
      refine ⟨-c, x :: l', by simp [hc], hpw, ?_, ?_⟩
      · have hxa : x ≠ a := hgt.ne
        have hxs : x ∉ xs := fun h ↦ (hl.1 x h).false
        ext y; have hy' := Finset.ext_iff.mp hfin y
        rcases eq_or_ne y x with rfl | hyx <;> rcases eq_or_ne y a with rfl | hya <;>
          simp_all [List.mem_toFinset, Finset.mem_symmDiff]
      · simp only [List.map_cons, List.prod_cons, ← mul_assoc, hax, neg_mul, mul_assoc (γ x),
          hmul, mul_smul_comm, neg_smul]

private lemma gen_mul_genMonomial {α A : Type*} [LinearOrder α] [Ring A] [Algebra ℂ A]
    {γ : α → A} (hsq : ∀ a, γ a * γ a = 1)
    (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0) (a : α) (S : Finset α) :
    ∃ c : ℂ, c ^ 2 = 1 ∧ γ a * genMonomial γ S = c • genMonomial γ (symmDiff {a} S) := by
  have hpw := pairwise_lt_of_le_nodup (S.pairwise_sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
  obtain ⟨c, l', hc, hl', hfin, hmul⟩ := gen_mul_sorted hsq hanti a hpw
  rw [Finset.sort_toFinset] at hfin
  have hsort : (symmDiff {a} S).sort (· ≤ ·) = l' := by
    rw [← hfin]; exact (List.toFinset_sort (· ≤ ·) hl'.nodup).mpr (hl'.imp le_of_lt)
  exact ⟨c, hc, by simpa [genMonomial, hsort] using hmul⟩

private lemma foldr_symmDiff_eq {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (T : Finset α) : l.foldr (fun a U ↦ symmDiff {a} U) T = symmDiff l.toFinset T := by
  induction l with
  | nil => ext y; simp [Finset.mem_symmDiff]
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hl
    simp only [List.foldr_cons, ih hxs, List.toFinset_cons]
    rw [← symmDiff_assoc, Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr (by
      simpa using ha))]; simp

private lemma genMonomial_foldr {α A : Type*} [LinearOrder α] [Ring A] [Algebra ℂ A]
    {γ : α → A} (hsq : ∀ a, γ a * γ a = 1)
    (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0) :
    ∀ (l : List α) (U : Finset α), ∃ c : ℂ, c ^ 2 = 1 ∧
      (l.map γ).prod * genMonomial γ U =
        c • genMonomial γ (l.foldr (fun a V ↦ symmDiff {a} V) U)
  | [], U => ⟨1, by norm_num, by simp⟩
  | a :: xs, U => by
    obtain ⟨c₁, hc₁, h1⟩ := genMonomial_foldr hsq hanti xs U
    obtain ⟨c₂, hc₂, h2⟩ :=
      gen_mul_genMonomial hsq hanti a (xs.foldr (fun b V ↦ symmDiff {b} V) U)
    refine ⟨c₁ * c₂, by rw [mul_pow, hc₁, hc₂, one_mul], ?_⟩
    simp only [List.map_cons, List.prod_cons, mul_assoc, h1, mul_smul_comm, h2,
      ← smul_assoc, smul_eq_mul, List.foldr_cons]

private lemma genMonomial_mul_genMonomial {α A : Type*} [LinearOrder α] [Ring A] [Algebra ℂ A]
    {γ : α → A} (hsq : ∀ a, γ a * γ a = 1)
    (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0) (S T : Finset α) :
    ∃ c : ℂ, c ^ 2 = 1 ∧
      genMonomial γ S * genMonomial γ T = c • genMonomial γ (symmDiff S T) := by
  obtain ⟨c, hc, h⟩ := genMonomial_foldr hsq hanti (S.sort (· ≤ ·)) T
  rw [foldr_symmDiff_eq (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·)) T, Finset.sort_toFinset] at h
  exact ⟨c, hc, h⟩

private lemma gen_list_reduce {α A : Type*} [LinearOrder α] [Ring A] [Algebra ℂ A]
    {γ : α → A} (hsq : ∀ a, γ a * γ a = 1)
    (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0) :
    ∀ l : List α, ∃ (c : ℂ) (T : Finset α), T.card ≤ l.length ∧
      (¬ l.Nodup → T.card < l.length) ∧ (l.Nodup → T = l.toFinset) ∧
      (l.map γ).prod = c • genMonomial γ T
  | [] => ⟨1, ∅, by simp [genMonomial]⟩
  | x :: xs => by
    obtain ⟨c', T', hle, hlt, hnd, heq⟩ := gen_list_reduce hsq hanti xs
    obtain ⟨s, _, hs⟩ := gen_mul_genMonomial hsq hanti x T'
    refine ⟨c' * s, symmDiff {x} T', ?_, ?_, ?_, ?_⟩
    · calc (symmDiff {x} T').card ≤ ({x} ∪ T').card :=
            Finset.card_le_card Finset.symmDiff_subset_union
        _ ≤ T'.card + 1 := (Finset.card_union_le _ _).trans (by simp [add_comm])
        _ ≤ (x :: xs).length := by simp; omega
    · intro hnot
      by_cases hxs : xs.Nodup
      · have hxT : x ∈ T' := (hnd hxs) ▸ List.mem_toFinset.mpr (by
          by_contra hxn; exact hnot (List.nodup_cons.mpr ⟨hxn, hxs⟩))
        have hsub : symmDiff {x} T' = T'.erase x := by
          ext y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          rcases eq_or_ne y x with rfl | hne
          · simp [hxT]
          · simp [hne]
        rw [hsub, Finset.card_erase_of_mem hxT]; simp; omega
      · calc (symmDiff {x} T').card ≤ ({x} ∪ T').card :=
              Finset.card_le_card Finset.symmDiff_subset_union
          _ ≤ T'.card + 1 := (Finset.card_union_le _ _).trans (by simp [add_comm])
          _ < (x :: xs).length := by have := hlt hxs; simp; omega
    · intro hnd_cons; obtain ⟨hxn, hxs⟩ := List.nodup_cons.mp hnd_cons; rw [hnd hxs]
      ext y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.toFinset_cons,
        Finset.mem_insert, List.mem_toFinset]
      rcases eq_or_ne y x with rfl | hne
      · simp [hxn]
      · simp [hne]
    · simp only [List.map_cons, List.prod_cons, heq, mul_smul_comm, hs, ← smul_assoc, smul_eq_mul]

private lemma swap_zero_eq {k : ℕ} {j : Fin (k + 1)} (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    Equiv.swap (0 : Fin (k + 1)) j = Equiv.swap 1 j * Equiv.swap 0 1 * Equiv.swap 1 j := by
  match k with
  | 0 => exact absurd (Fin.eq_zero j) hj0
  | m + 1 =>
    ext x; simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all

private lemma gen_list_swap_ofFn {α A : Type*} [Ring A]
    {γ : α → A} (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0)
    {k : ℕ} (b : Fin k → α) (hb : Function.Injective b) {i j : Fin k} (hij : i ≠ j) :
    (List.ofFn fun r ↦ γ (b (Equiv.swap i j r))).prod = -(List.ofFn fun r ↦ γ (b r)).prod := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    wlog hlt : i < j generalizing i j
    · rw [Equiv.swap_comm]; exact this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hsucc : ∀ (c : Fin (k + 1) → α) (hc : Function.Injective c) (s t : Fin k), s ≠ t →
        (List.ofFn fun r ↦ γ (c (Equiv.swap s.succ t.succ r))).prod =
          -(List.ofFn fun r ↦ γ (c r)).prod := fun c hc s t hst ↦ by
      have hsw0 : Equiv.swap s.succ t.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne s.succ_ne_zero.symm t.succ_ne_zero.symm
      have hswS : ∀ r : Fin k, Equiv.swap s.succ t.succ r.succ = (Equiv.swap s t r).succ :=
        fun r ↦ by
          by_cases hrs : r = s <;> by_cases hrt : r = t <;>
            simp [*, Equiv.swap_apply_of_ne_of_ne, Fin.succ_inj.ne.mpr]
      simp only [List.ofFn_succ, hsw0, hswS, List.prod_cons]
      have hsub := ih (c ∘ Fin.succ) (hc.comp (Fin.succ_injective k)) hst
      change _ * (List.ofFn fun i ↦ γ ((c ∘ Fin.succ) (Equiv.swap s t i))).prod =
        -(_ * (List.ofFn fun i ↦ γ ((c ∘ Fin.succ) i)).prod)
      rw [hsub, mul_neg]
    cases k with
    | zero => omega
    | succ m =>
      have h01 : ∀ (c : Fin (m + 2) → α), Function.Injective c →
          (List.ofFn fun r ↦ γ (c (Equiv.swap (0 : Fin (m + 2)) 1 r))).prod =
            -(List.ofFn fun r ↦ γ (c r)).prod := fun c hc ↦ by
        have hsw : γ (c 1) * γ (c 0) = -(γ (c 0) * γ (c 1)) :=
          eq_neg_of_add_eq_zero_left (hanti _ _ fun h ↦ Fin.zero_ne_one (hc h.symm))
        have hr : ∀ r : Fin m, Equiv.swap (0 : Fin (m + 2)) 1 r.succ.succ = r.succ.succ :=
          fun r ↦ Equiv.swap_apply_of_ne_of_ne r.succ.succ_ne_zero
            (fun h ↦ r.succ_ne_zero (Fin.succ_inj.mp h))
        rw [List.ofFn_succ,
          List.ofFn_succ (f := fun r : Fin (m + 1) ↦ γ (c (Equiv.swap 0 1 r.succ))),
          List.ofFn_succ, List.ofFn_succ (f := fun r : Fin (m + 1) ↦ γ (c r.succ))]
        simp only [Fin.succ_zero_eq_one, Equiv.swap_apply_left, Equiv.swap_apply_right, hr,
          List.prod_cons, ← mul_assoc, hsw, neg_mul]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hlt (lt_irrefl 0)
        · by_cases hj1 : j'.succ = 1
          · rw [hj1]; exact h01 b hb
          · have h0j' : (0 : Fin (m + 1)) ≠ j' := fun h ↦ hj1 (by subst h; rfl)
            let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 j'.succ
            let τ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
            have hstep1 : (List.ofFn fun r ↦ γ (b ((τ₁ * τ₂ * τ₁) r))).prod =
                -(List.ofFn fun r ↦ γ (b ((τ₁ * τ₂) r))).prod :=
              hsucc (b ∘ ⇑(τ₁ * τ₂)) (hb.comp (τ₁ * τ₂).injective) 0 j' h0j'
            have hstep2 : (List.ofFn fun r ↦ γ (b ((τ₁ * τ₂) r))).prod =
                -(List.ofFn fun r ↦ γ (b (τ₁ r))).prod :=
              h01 (b ∘ ⇑τ₁) (hb.comp τ₁.injective)
            have hstep3 : (List.ofFn fun r ↦ γ (b (τ₁ r))).prod =
                -(List.ofFn fun r ↦ γ (b r)).prod :=
              hsucc b hb 0 j' h0j'
            calc (List.ofFn fun r ↦ γ (b (Equiv.swap 0 j'.succ r))).prod
                = (List.ofFn fun r ↦ γ (b ((τ₁ * τ₂ * τ₁) r))).prod := by
                  rw [swap_zero_eq j'.succ_ne_zero hj1]
              _ = -(List.ofFn fun r ↦ γ (b ((τ₁ * τ₂) r))).prod := hstep1
              _ = -(-(List.ofFn fun r ↦ γ (b (τ₁ r))).prod) := by rw [hstep2]
              _ = -(List.ofFn fun r ↦ γ (b r)).prod := by rw [hstep3, neg_neg]
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j'', rfl⟩
        · exact absurd hlt (Fin.not_lt_zero _)
        · exact hsucc b hb i' j'' (Fin.succ_lt_succ_iff.mp hlt).ne

private lemma gen_list_perm_ofFn {α A : Type*} [Ring A] [Algebra ℂ A]
    {γ : α → A} (hanti : ∀ a b, a ≠ b → γ a * γ b + γ b * γ a = 0)
    {k : ℕ} (a : Fin k → α) (ha : Function.Injective a) (σ : Equiv.Perm (Fin k)) :
    (List.ofFn fun r ↦ γ (a (σ r))).prod =
      (Equiv.Perm.sign σ : ℂ) • (List.ofFn fun r ↦ γ (a r)).prod := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap f x y hxy ih =>
    have hcomp : (fun r ↦ γ (a ((f * Equiv.swap x y) r))) =
        (fun r ↦ γ ((a ∘ f) (Equiv.swap x y r))) := rfl
    rw [hcomp, gen_list_swap_ofFn hanti (a ∘ f) (ha.comp f.injective) hxy]
    change -(List.ofFn fun r ↦ γ (a (f r))).prod = _; rw [ih]; simp [Equiv.Perm.sign_swap hxy]

end GenericClifford

/-! ### 1. Majorana Clifford Algebra and Fock-Space Matrix Isomorphism -/

section CliffordIsomorphism

/-- Standard sum-of-squares quadratic form `v ↦ ∑ a, v a * v a` on `(ι × Bool) → ℂ`. -/
def majoranaQuadraticForm (ι : Type*) [Fintype ι] : QuadraticForm ℂ ((ι × Bool) → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ fun _ ↦ (1 : ℂ)

/-- Evaluation formula for `PaperLib.FermionicFock.majoranaQuadraticForm`. -/
@[simp] theorem majoranaQuadraticForm_apply {ι : Type*} [Fintype ι] (v : (ι × Bool) → ℂ) :
    majoranaQuadraticForm ι v = ∑ a : ι × Bool, v a * v a := by
  rw [majoranaQuadraticForm, QuadraticMap.weightedSumSquares_apply]; simp

private def majoranaVecMap (ι : Type*) [Fintype ι] [LinearOrder ι] :
    ((ι × Bool) → ℂ) →ₗ[ℂ] Matrix (Finset ι) (Finset ι) ℂ where
  toFun v := ∑ a : ι × Bool, v a • majoranaOp a
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, ← smul_assoc, Finset.smul_sum]; rfl

private lemma majoranaVecMap_mul_self {ι : Type*} [Fintype ι] [LinearOrder ι]
    (v : (ι × Bool) → ℂ) : majoranaVecMap ι v * majoranaVecMap ι v =
      algebraMap ℂ (Matrix (Finset ι) (Finset ι) ℂ) (majoranaQuadraticForm ι v) := by
  have hanti : ∀ a b : ι × Bool, majoranaOp a * majoranaOp b + majoranaOp b * majoranaOp a =
      if a = b then (2 : ℂ) • (1 : Matrix (Finset ι) (Finset ι) ℂ) else 0 := fun a b ↦ by
    by_cases hab : a = b <;> [subst hab; skip] <;> simp [*, majoranaOp_anticomm, two_smul]
  have h2 : (2 : ℂ) • (majoranaVecMap ι v * majoranaVecMap ι v) =
      (2 : ℂ) • ((∑ a : ι × Bool, v a * v a) • (1 : Matrix (Finset ι) (Finset ι) ℂ)) := by
    calc (2 : ℂ) • (majoranaVecMap ι v * majoranaVecMap ι v)
        = majoranaVecMap ι v * majoranaVecMap ι v + majoranaVecMap ι v * majoranaVecMap ι v :=
          two_smul _ _
      _ = ∑ a, ∑ b, (v a * v b) • (majoranaOp a * majoranaOp b + majoranaOp b * majoranaOp a) := by
          simp only [majoranaVecMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
          simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← smul_assoc, smul_eq_mul]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm (v b) (v a), smul_add]
      _ = (2 : ℂ) • ((∑ a : ι × Bool, v a * v a) • (1 : Matrix (Finset ι) (Finset ι) ℂ)) := by
          simp_rw [hanti]; simp [smul_comm _ (2 : ℂ), ← Finset.smul_sum, Finset.sum_smul]
  have h := congr_arg (fun M ↦ (1 / 2 : ℂ) • M) h2
  simp only [← smul_assoc, smul_eq_mul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h
  rw [h, Algebra.algebraMap_eq_smul_one, majoranaQuadraticForm_apply]
  congr 1; ring

/-- Canonical `ℂ`-algebra homomorphism from `CliffordAlgebra (majoranaQuadraticForm ι)` to
`Matrix (Finset ι) (Finset ι) ℂ`. -/
def majoranaHom {ι : Type*} [Fintype ι] [LinearOrder ι] :
    CliffordAlgebra (majoranaQuadraticForm ι) →ₐ[ℂ] Matrix (Finset ι) (Finset ι) ℂ :=
  CliffordAlgebra.lift (majoranaQuadraticForm ι) ⟨majoranaVecMap ι, majoranaVecMap_mul_self⟩

/-- Image of a Clifford generator `CliffordAlgebra.ι _ v` under `majoranaHom`. -/
@[simp] theorem majoranaHom_ι {ι : Type*} [Fintype ι] [LinearOrder ι] (v : (ι × Bool) → ℂ) :
    majoranaHom (CliffordAlgebra.ι (majoranaQuadraticForm ι) v) =
      ∑ a : ι × Bool, v a • majoranaOp a := by simp [majoranaHom, majoranaVecMap]

/-- `majoranaHom` maps the basis vector `Pi.single a 1` to `majoranaOp a`. -/
theorem majoranaHom_ι_single {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι × Bool) :
    majoranaHom (CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single a 1)) = majoranaOp a := by
  simp

private def toLexSet {ι : Type*} (S : Finset (ι × Bool)) : Finset (ι ×ₗ Bool) :=
  S.map toLex.toEmbedding

private lemma toLexSet_symmDiff {ι : Type*} [DecidableEq ι] (S T : Finset (ι × Bool)) :
    toLexSet (symmDiff S T) = symmDiff (toLexSet S) (toLexSet T) := by
  ext x; simp only [toLexSet, Finset.mem_map, Finset.mem_symmDiff]
  constructor
  · rintro ⟨a, (⟨ha, hna⟩ | ⟨ha, hna⟩), rfl⟩
    · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ hna ((toLex.injective hba) ▸ hb)⟩
    · exact Or.inr ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ hna ((toLex.injective hba) ▸ hb)⟩
  · rintro (⟨⟨a, ha, rfl⟩, hna⟩ | ⟨⟨a, ha, rfl⟩, hna⟩)
    · exact ⟨a, Or.inl ⟨ha, fun h ↦ hna ⟨a, h, rfl⟩⟩, rfl⟩
    · exact ⟨a, Or.inr ⟨ha, fun h ↦ hna ⟨a, h, rfl⟩⟩, rfl⟩

/-- Lexicographically ordered Majorana monomial `γ_{a₁} ⋯ γ_{aₖ}` for `S : Finset (ι × Bool)`. -/
def majoranaMonomial {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset (ι × Bool)) :
    Matrix (Finset ι) (Finset ι) ℂ :=
  genMonomial (fun x : ι ×ₗ Bool ↦ majoranaOp (ofLex x)) (toLexSet S)

/-- Sorted-list product formula for `PaperLib.FermionicFock.majoranaMonomial`. -/
theorem majoranaMonomial_eq_prod {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset (ι × Bool)) :
    majoranaMonomial S =
      (((S.map toLex.toEmbedding).sort (· ≤ ·)).map fun a ↦ majoranaOp (ofLex a)).prod := by rfl

/-- The empty Majorana monomial is the identity matrix. -/
@[simp] theorem majoranaMonomial_empty {ι : Type*} [Fintype ι] [LinearOrder ι] :
    majoranaMonomial (∅ : Finset (ι × Bool)) = 1 := by
  simp [majoranaMonomial, genMonomial, toLexSet]

/-- The singleton Majorana monomial equals the corresponding Majorana operator. -/
@[simp] theorem majoranaMonomial_singleton {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι × Bool) : majoranaMonomial ({a} : Finset (ι × Bool)) = majoranaOp a := by
  simp [majoranaMonomial, genMonomial, toLexSet]

/-- Fermionic parity anticommutes with every Majorana operator. -/
theorem fermionicParity_mul_majoranaOp {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι × Bool) :
    fermionicParity ι * majoranaOp a = -(majoranaOp a * fermionicParity ι) := by
  rcases a with ⟨i, b⟩; cases b
  · simp [majoranaOp_false, add_mul, mul_add, fermionicParity_mul_creationOp,
      fermionicParity_mul_annihilationOp]; module
  · simp [majoranaOp_true, sub_mul, mul_sub, fermionicParity_mul_creationOp,
      fermionicParity_mul_annihilationOp]; module

private lemma fermionicParity_mul_majorana_list {ι : Type*} [Fintype ι] [LinearOrder ι] :
    ∀ l : List (ι ×ₗ Bool), fermionicParity ι * (l.map fun x ↦ majoranaOp (ofLex x)).prod =
      (-1 : ℂ) ^ l.length • ((l.map fun x ↦ majoranaOp (ofLex x)).prod * fermionicParity ι)
  | [] => by simp
  | a :: xs => by
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', mul_smul, neg_one_smul,
      ← mul_assoc, fermionicParity_mul_majoranaOp, neg_mul, mul_assoc,
      fermionicParity_mul_majorana_list xs, mul_smul_comm, ← mul_assoc (majoranaOp (ofLex a))]

private lemma fermionicParity_mul_majoranaMonomial {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset (ι × Bool)) : fermionicParity ι * majoranaMonomial S =
      (-1 : ℂ) ^ S.card • (majoranaMonomial S * fermionicParity ι) := by
  rw [majoranaMonomial, genMonomial, fermionicParity_mul_majorana_list]; simp [toLexSet]

/-- Every nontrivial lexicographic Majorana monomial is traceless, and `majoranaMonomial ∅ = 1`
has trace `2 ^ Fintype.card ι`. -/
theorem trace_majoranaMonomial {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset (ι × Bool)) :
    (majoranaMonomial S).trace = if S = ∅ then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [majoranaMonomial_empty]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]
    have hneg : -(majoranaMonomial S).trace = (majoranaMonomial S).trace := by
      rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have ha' : toLex a ∈ (toLexSet S).sort (· ≤ ·) :=
          (Finset.mem_sort _).mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        have hcomm := gen_mul_list_of_mem_nodup
          (fun x : ι ×ₗ Bool ↦ majoranaOp_mul_self (ofLex x))
          (fun x y hxy ↦ majoranaOp_anticomm (fun h ↦ hxy (ofLex.injective h)))
          ha' ((toLexSet S).sort_nodup (· ≤ ·))
        have hodd : Odd (((toLexSet S).sort (· ≤ ·)).length - 1) := by
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
          simp only [Finset.length_sort, toLexSet, Finset.card_map]; exact ⟨k - 1, by omega⟩
        rw [hodd.neg_one_pow, neg_one_smul] at hcomm
        have hconj : majoranaOp a * majoranaMonomial S * majoranaOp a = -majoranaMonomial S := by
          rw [majoranaMonomial, genMonomial]
          have hcomm' : majoranaOp a * (List.map (fun x ↦ majoranaOp (ofLex x))
              ((toLexSet S).sort (· ≤ ·))).prod = -((List.map (fun x ↦ majoranaOp (ofLex x))
              ((toLexSet S).sort (· ≤ ·))).prod * majoranaOp a) := hcomm
          rw [hcomm', neg_mul, mul_assoc, majoranaOp_mul_self, mul_one]
        calc -(majoranaMonomial S).trace
            = (majoranaOp a * majoranaMonomial S * majoranaOp a).trace := by
              rw [hconj, Matrix.trace_neg]
          _ = (majoranaOp a * majoranaOp a * majoranaMonomial S).trace := by
              rw [Matrix.trace_mul_cycle, mul_assoc]
          _ = (majoranaMonomial S).trace := by rw [majoranaOp_mul_self, one_mul]
      · have hcomm := fermionicParity_mul_majoranaMonomial S
        have hodd : Odd S.card := ⟨k, hk⟩; rw [hodd.neg_one_pow, neg_one_smul] at hcomm
        have hconj : fermionicParity ι * majoranaMonomial S * fermionicParity ι =
            -majoranaMonomial S := by
          rw [hcomm, neg_mul, mul_assoc, fermionicParity_mul_self, mul_one]
        calc -(majoranaMonomial S).trace
            = (fermionicParity ι * majoranaMonomial S * fermionicParity ι).trace := by
              rw [hconj, Matrix.trace_neg]
          _ = (fermionicParity ι * fermionicParity ι * majoranaMonomial S).trace := by
              rw [Matrix.trace_mul_cycle, mul_assoc]
          _ = (majoranaMonomial S).trace := by rw [fermionicParity_mul_self, one_mul]
    have h2 : (2 : ℂ) * (majoranaMonomial S).trace = 0 := by
      calc (2 : ℂ) * (majoranaMonomial S).trace
          = (majoranaMonomial S).trace + (majoranaMonomial S).trace := two_mul _
        _ = (majoranaMonomial S).trace + -(majoranaMonomial S).trace := by nth_rw 2 [← hneg]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Squaring a lexicographic Majorana monomial yields `(-1)^(|S|*(|S|-1)/2) • 1`. -/
theorem majoranaMonomial_mul_self {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset (ι × Bool)) : majoranaMonomial S * majoranaMonomial S =
      ((-1 : ℂ) ^ (S.card * (S.card - 1) / 2)) • (1 : Matrix (Finset ι) (Finset ι) ℂ) := by
  rw [majoranaMonomial, genMonomial, gen_list_mul_self
    (fun x : ι ×ₗ Bool ↦ majoranaOp_mul_self (ofLex x))
    (fun _ _ h ↦ majoranaOp_anticomm (fun heq ↦ h (ofLex.injective heq)))
    ((toLexSet S).sort_nodup (· ≤ ·))]; simp [toLexSet]

/-- Trace orthogonality of lexicographic Majorana monomials under matrix multiplication. -/
theorem trace_majoranaMonomial_mul {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S T : Finset (ι × Bool)) : (majoranaMonomial S * majoranaMonomial T).trace =
      if S = T then ((-1 : ℂ) ^ (S.card * (S.card - 1) / 2)) * (2 ^ Fintype.card ι : ℂ)
      else 0 := by
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), majoranaMonomial_mul_self, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_finset, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hST)]
    obtain ⟨c, _, hmul⟩ := genMonomial_mul_genMonomial
      (fun x : ι ×ₗ Bool ↦ majoranaOp_mul_self (ofLex x))
      (fun _ _ h ↦ majoranaOp_anticomm (fun heq ↦ h (ofLex.injective heq)))
      (toLexSet S) (toLexSet T)
    rw [← toLexSet_symmDiff] at hmul
    change majoranaMonomial S * majoranaMonomial T = c • majoranaMonomial (symmDiff S T) at hmul
    rw [hmul, Matrix.trace_smul, trace_majoranaMonomial,
      ite_eq_right_iff.mpr (fun h ↦ absurd h fun h0 ↦ hST (Finset.symmDiff_eq_empty.mp h0)),
      smul_zero]

/-- The Majorana monomials `{majoranaMonomial S}` are linearly independent over `ℂ`. -/
theorem linearIndependent_majoranaMonomial {ι : Type*} [Fintype ι] [LinearOrder ι] :
    LinearIndependent ℂ (majoranaMonomial (ι := ι)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc S
  have htr : (majoranaMonomial S * ∑ T : Finset (ι × Bool), c T • majoranaMonomial T).trace =
      0 := by rw [hc, mul_zero, Matrix.trace_zero]
  simp only [Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    trace_majoranaMonomial_mul] at htr
  rw [Finset.sum_eq_single S] at htr
  · simp only [ite_true] at htr
    exact (mul_eq_zero.mp htr).resolve_right
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
  · intro T _ hTS; simp [Ne.symm hTS]
  · intro hS; exact (hS (Finset.mem_univ S)).elim

/-- The single-mode Majorana operators `{majoranaOp a}` are linearly independent over `ℂ`. -/
theorem linearIndependent_majoranaOp {ι : Type*} [Finite ι] [LinearOrder ι] :
    LinearIndependent ℂ (majoranaOp (ι := ι)) := by
  let _ := Fintype.ofFinite ι
  simpa [Function.comp_def, majoranaMonomial_singleton] using
    (linearIndependent_majoranaMonomial (ι := ι)).comp
      (fun a : ι × Bool ↦ ({a} : Finset (ι × Bool))) Finset.singleton_injective

/-- Lexicographic Majorana monomial basis of `Matrix (Finset ι) (Finset ι) ℂ`. -/
def majoranaMonomialBasis (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Module.Basis (Finset (ι × Bool)) ℂ (Matrix (Finset ι) (Finset ι) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_majoranaMonomial (ι := ι)) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_finset,
      Fintype.card_finset, Fintype.card_prod, Fintype.card_bool, mul_comm, pow_mul, sq, mul_pow])

/-- Evaluating `majoranaMonomialBasis ι` on `S` recovers `majoranaMonomial S`. -/
@[simp] theorem majoranaMonomialBasis_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset (ι × Bool)) : majoranaMonomialBasis ι S = majoranaMonomial S := by
  simp [majoranaMonomialBasis]

/-- Lexicographically ordered monomial in `CliffordAlgebra (majoranaQuadraticForm ι)`. -/
def cliffordMonomial {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset (ι × Bool)) :
    CliffordAlgebra (majoranaQuadraticForm ι) :=
  genMonomial (fun x : ι ×ₗ Bool ↦ CliffordAlgebra.ι (majoranaQuadraticForm ι)
    (Pi.single (ofLex x) 1)) (toLexSet S)

/-- The empty Clifford monomial is `1`. -/
@[simp] theorem cliffordMonomial_empty {ι : Type*} [Fintype ι] [LinearOrder ι] :
    cliffordMonomial (ι := ι) ∅ = 1 := by simp [cliffordMonomial, genMonomial, toLexSet]

/-- Singleton Clifford monomial agrees with the generator `CliffordAlgebra.ι`. -/
@[simp] theorem cliffordMonomial_singleton {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι × Bool) : cliffordMonomial (ι := ι) {a} =
      CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single a 1) := by
  simp [cliffordMonomial, genMonomial, toLexSet]

/-- `majoranaHom` carries `cliffordMonomial S` to `majoranaMonomial S`. -/
@[simp] theorem majoranaHom_cliffordMonomial {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset (ι × Bool)) : majoranaHom (cliffordMonomial S) = majoranaMonomial S := by
  rw [cliffordMonomial, majoranaMonomial, genMonomial, genMonomial, map_list_prod, List.map_map]
  congr 1; exact List.map_congr_left fun a _ ↦ by simp

private lemma clifford_ι_single_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι × Bool) :
    CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single a 1) *
      CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single a 1) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, majoranaQuadraticForm_apply,
    Finset.sum_eq_single a (fun _ _ h ↦ by simp [h])
      (fun h ↦ (h (Finset.mem_univ a)).elim)]
  simp

private lemma clifford_ι_single_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι × Bool} (hab : a ≠ b) :
    CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single a 1) *
        CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single b 1) +
      CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single b 1) *
        CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single a 1) = 0 := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have hpol :
      QuadraticMap.polar (majoranaQuadraticForm ι) (Pi.single a 1) (Pi.single b 1) = 0 := by
    rw [QuadraticMap.polar]; simp only [majoranaQuadraticForm_apply, Pi.add_apply]
    let ea : (ι × Bool) → ℂ := Pi.single a (1 : ℂ)
    let eb : (ι × Bool) → ℂ := Pi.single b (1 : ℂ)
    have hsum : ∀ x : ι × Bool, (ea x + eb x) * (ea x + eb x) = ea x * ea x + eb x * eb x :=
      fun x ↦ by
        by_cases hxa : x = a <;> by_cases hxb : x = b
        · exact absurd (hxa.symm.trans hxb) hab
        · subst hxa; simp [ea, eb, hab]
        · subst hxb; simp [ea, eb, hab.symm]
        · simp [ea, eb, hxa, hxb]
    change (∑ x : ι × Bool, (ea x + eb x) * (ea x + eb x)) -
      (∑ x : ι × Bool, ea x * ea x) - (∑ x : ι × Bool, eb x * eb x) = 0
    simp_rw [hsum, Finset.sum_add_distrib]; ring
  rw [hpol, map_zero]

/-- The Clifford monomials span `CliffordAlgebra (majoranaQuadraticForm ι)` over `ℂ`. -/
theorem span_cliffordMonomial_eq_top {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Submodule.span ℂ (Set.range (cliffordMonomial (ι := ι))) = ⊤ := by
  set M : Submodule ℂ (CliffordAlgebra (majoranaQuadraticForm ι)) :=
    Submodule.span ℂ (Set.range (cliffordMonomial (ι := ι)))
  let e : ι × Bool → CliffordAlgebra (majoranaQuadraticForm ι) :=
    fun a ↦ CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single a 1)
  have he_mul : ∀ a y, y ∈ M → e a * y ∈ M := fun a y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨S, rfl⟩ := hx
      obtain ⟨c, _, hc⟩ := gen_mul_genMonomial
        (fun x : ι ×ₗ Bool ↦ clifford_ι_single_sq (ι := ι) (ofLex x))
        (fun _ _ h ↦ clifford_ι_single_anticomm (fun heq ↦ h (ofLex.injective heq)))
        (toLex a) (toLexSet S)
      rw [show ({toLex a} : Finset (ι ×ₗ Bool)) = toLexSet {a} by simp [toLexSet],
        ← toLexSet_symmDiff] at hc
      change e a * cliffordMonomial S = c • cliffordMonomial (symmDiff {a} S) at hc
      rw [hc]; exact M.smul_mem c (Submodule.subset_span ⟨symmDiff {a} S, rfl⟩)
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add]; exact M.add_mem hx hy
    | smul c _ _ hx => rw [mul_smul_comm]; exact M.smul_mem c hx
  have hι_mul : ∀ v y, y ∈ M →
      CliffordAlgebra.ι (majoranaQuadraticForm ι) v * y ∈ M := fun v y hy ↦ by
    have hv : CliffordAlgebra.ι (majoranaQuadraticForm ι) v = ∑ a : ι × Bool, v a • e a := by
      conv_lhs => rw [show v = ∑ a : ι × Bool, v a • Pi.single a (1 : ℂ) from by
        ext b; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, e]
    rw [hv, Finset.sum_mul]; exact M.sum_mem fun a _ ↦ by
      rw [smul_mul_assoc]; exact M.smul_mem (v a) (he_mul a y hy)
  have hmul : ∀ x : CliffordAlgebra (majoranaQuadraticForm ι), ∀ y ∈ M, x * y ∈ M := fun x ↦ by
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      intro y hy
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact M.smul_mem r hy
    | ι v => exact hι_mul v
    | mul _ _ ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
    | add _ _ ha hb => intro y hy; rw [add_mul]; exact M.add_mem (ha y hy) (hb y hy)
  rw [eq_top_iff]; intro x _
  simpa using hmul x 1 (cliffordMonomial_empty (ι := ι) ▸ Submodule.subset_span ⟨∅, rfl⟩)

/-- Canonical `ℂ`-algebra equivalence between `CliffordAlgebra (majoranaQuadraticForm ι)` and
`Matrix (Finset ι) (Finset ι) ℂ`. -/
def majoranaCliffordEquiv {ι : Type*} [Fintype ι] [LinearOrder ι] :
    CliffordAlgebra (majoranaQuadraticForm ι) ≃ₐ[ℂ] Matrix (Finset ι) (Finset ι) ℂ :=
  AlgEquiv.ofBijective majoranaHom
    ⟨by
      rw [injective_iff_map_eq_zero]; intro x hx
      have hx_mem : x ∈ Submodule.span ℂ (Set.range (cliffordMonomial (ι := ι))) := by
        rw [span_cliffordMonomial_eq_top]; trivial
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_mem
      have h0 : ∑ S ∈ c.support, c S • majoranaMonomial S = 0 := by
        calc ∑ S ∈ c.support, c S • majoranaMonomial S
            = majoranaHom (∑ S ∈ c.support, c S • cliffordMonomial S) := by simp [map_sum, map_smul]
          _ = majoranaHom x := by rw [Finsupp.sum] at hc; rw [hc]
          _ = 0 := hx
      have hc0 : ∀ S, c S = 0 := Fintype.linearIndependent_iff.mp
        (linearIndependent_majoranaMonomial (ι := ι)) c (by
          rw [← h0]; symm; exact Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ by
            simp [Finsupp.notMem_support_iff.mp hS])
      rw [← hc, Finsupp.sum]; exact Finset.sum_eq_zero fun S _ ↦ by simp [hc0 S],
     fun X ↦ by
      refine ⟨∑ S : Finset (ι × Bool),
        (majoranaMonomialBasis ι).repr X S • cliffordMonomial S, ?_⟩
      simp only [map_sum, map_smul, majoranaHom_cliffordMonomial, ← majoranaMonomialBasis_apply]
      exact (majoranaMonomialBasis ι).sum_repr X⟩

/-- Coercion of `majoranaCliffordEquiv` agrees with `majoranaHom`. -/
@[simp] theorem majoranaCliffordEquiv_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x : CliffordAlgebra (majoranaQuadraticForm ι)) :
    majoranaCliffordEquiv x = majoranaHom x :=
  AlgEquiv.ofBijective_apply _ _ _

/-- Inverse image of `majoranaOp a` under `majoranaCliffordEquiv`. -/
@[simp] theorem majoranaCliffordEquiv_symm_majoranaOp {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι × Bool) : majoranaCliffordEquiv.symm (majoranaOp a) =
      CliffordAlgebra.ι (majoranaQuadraticForm ι) (Pi.single a 1) := by
  apply majoranaCliffordEquiv.injective; simp

/-- Inverse image of `majoranaMonomial S` under `majoranaCliffordEquiv`. -/
@[simp] theorem majoranaCliffordEquiv_symm_majoranaMonomial {ι : Type*} [Fintype ι]
    [LinearOrder ι] (S : Finset (ι × Bool)) :
    majoranaCliffordEquiv.symm (majoranaMonomial S) = cliffordMonomial S := by
  apply majoranaCliffordEquiv.injective; simp

end CliffordIsomorphism

/-! ### 2. Transported Clifford Reversal on Fock Space -/

section MajoranaReverse

/-- Transport of `CliffordAlgebra.reverse` to `Matrix (Finset ι) (Finset ι) ℂ` across
`majoranaCliffordEquiv`. -/
def majoranaReverse {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Matrix (Finset ι) (Finset ι) ℂ →ₗ[ℂ] Matrix (Finset ι) (Finset ι) ℂ :=
  majoranaCliffordEquiv.toLinearEquiv.toLinearMap ∘ₗ CliffordAlgebra.reverse ∘ₗ
    majoranaCliffordEquiv.symm.toLinearEquiv.toLinearMap

/-- Pointwise evaluation of `PaperLib.FermionicFock.majoranaReverse`. -/
theorem majoranaReverse_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix (Finset ι) (Finset ι) ℂ) : majoranaReverse M =
      majoranaCliffordEquiv (CliffordAlgebra.reverse (majoranaCliffordEquiv.symm M)) := by rfl

/-- `majoranaReverse` fixes the identity matrix `1`. -/
@[simp] theorem majoranaReverse_one {ι : Type*} [Fintype ι] [LinearOrder ι] :
    majoranaReverse (1 : Matrix (Finset ι) (Finset ι) ℂ) = 1 := by
  rw [majoranaReverse_apply, map_one, CliffordAlgebra.reverse.map_one, map_one]

/-- `majoranaReverse` reverses matrix multiplication. -/
theorem majoranaReverse_mul {ι : Type*} [Fintype ι] [LinearOrder ι]
    (X Y : Matrix (Finset ι) (Finset ι) ℂ) :
    majoranaReverse (X * Y) = majoranaReverse Y * majoranaReverse X := by
  rw [majoranaReverse_apply, majoranaReverse_apply, majoranaReverse_apply, map_mul,
    CliffordAlgebra.reverse.map_mul, map_mul]

/-- `majoranaReverse` commutes with matrix powers. -/
theorem majoranaReverse_pow {ι : Type*} [Fintype ι] [LinearOrder ι]
    (X : Matrix (Finset ι) (Finset ι) ℂ) (n : ℕ) :
    majoranaReverse (X ^ n) = majoranaReverse X ^ n := by
  induction n with | zero => simp | succ _ ih => rw [pow_succ, pow_succ', majoranaReverse_mul, ih]

/-- `majoranaReverse` is an involution. -/
@[simp] theorem majoranaReverse_involutive {ι : Type*} [Fintype ι] [LinearOrder ι]
    (X : Matrix (Finset ι) (Finset ι) ℂ) : majoranaReverse (majoranaReverse X) = X := by
  rw [majoranaReverse_apply, majoranaReverse_apply, majoranaCliffordEquiv.symm_apply_apply,
    CliffordAlgebra.reverse_reverse, majoranaCliffordEquiv.apply_symm_apply]

/-- `majoranaReverse` fixes every Majorana operator. -/
@[simp] theorem majoranaReverse_majoranaOp {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : ι × Bool) : majoranaReverse (majoranaOp a) = majoranaOp a := by
  rw [majoranaReverse_apply, majoranaCliffordEquiv_symm_majoranaOp, CliffordAlgebra.reverse_ι,
    majoranaCliffordEquiv_apply, majoranaHom_ι_single]

/-- `majoranaReverse` fixes every annihilation operator. -/
@[simp] theorem majoranaReverse_annihilationOp {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) :
    majoranaReverse (annihilationOp i) = annihilationOp i := by
  have ha : annihilationOp i =
      (1 / 2 : ℂ) • (majoranaOp (i, false) + Complex.I • majoranaOp (i, true)) := by
    simp only [majoranaOp_false, majoranaOp_true, smul_sub, smul_smul, Complex.I_mul_I,
      neg_one_smul]; ext S T; simp; ring
  rw [ha, map_smul, map_add, map_smul, majoranaReverse_majoranaOp, majoranaReverse_majoranaOp]

/-- `majoranaReverse` fixes every creation operator. -/
@[simp] theorem majoranaReverse_creationOp {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) :
    majoranaReverse (creationOp i) = creationOp i := by
  have hc : creationOp i =
      (1 / 2 : ℂ) • (majoranaOp (i, false) - Complex.I • majoranaOp (i, true)) := by
    simp only [majoranaOp_false, majoranaOp_true, smul_sub, smul_smul, Complex.I_mul_I,
      neg_one_smul]; ext S T; simp; ring
  rw [hc, map_smul, map_sub, map_smul, majoranaReverse_majoranaOp, majoranaReverse_majoranaOp]

/-- `majoranaReverse` fixes every Nambu spinor operator `nambuOp μ`. -/
@[simp] theorem majoranaReverse_nambuOp {ι : Type*} [Fintype ι] [LinearOrder ι] (μ : ι ⊕ ι) :
    majoranaReverse (nambuOp μ) = nambuOp μ := by cases μ <;> simp

/-- `majoranaReverse` fixes every adjoint Nambu spinor operator `nambuAdjOp μ`. -/
@[simp] theorem majoranaReverse_nambuAdjOp {ι : Type*} [Fintype ι] [LinearOrder ι] (μ : ι ⊕ ι) :
    majoranaReverse (nambuAdjOp μ) = nambuAdjOp μ := by cases μ <;> simp

private lemma majoranaReverse_list {ι : Type*} [Fintype ι] [LinearOrder ι] :
    ∀ l : List (ι ×ₗ Bool), majoranaReverse (l.map fun x ↦ majoranaOp (ofLex x)).prod =
      (l.reverse.map fun x ↦ majoranaOp (ofLex x)).prod
  | [] => by simp
  | a :: xs => by
    simp [List.map_cons, List.prod_cons, majoranaReverse_mul, majoranaReverse_list xs]

/-- Action of `majoranaReverse` on a lexicographic Majorana monomial. -/
theorem majoranaReverse_majoranaMonomial {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset (ι × Bool)) : majoranaReverse (majoranaMonomial S) =
      ((-1 : ℂ) ^ (S.card * (S.card - 1) / 2)) • majoranaMonomial S := by
  rw [majoranaMonomial, genMonomial, majoranaReverse_list,
    gen_list_reverse (fun _ _ h ↦ majoranaOp_anticomm (fun heq ↦ h (ofLex.injective heq)))
      ((toLexSet S).sort_nodup (· ≤ ·))]; simp [toLexSet]

/-- `majoranaReverse` preserves matrix trace. -/
@[simp] theorem trace_majoranaReverse {ι : Type*} [Fintype ι] [LinearOrder ι]
    (M : Matrix (Finset ι) (Finset ι) ℂ) : (majoranaReverse M).trace = M.trace := by
  have hlin : (Matrix.traceLinearMap (Finset ι) ℂ ℂ).comp majoranaReverse =
      Matrix.traceLinearMap (Finset ι) ℂ ℂ := by
    refine (majoranaMonomialBasis ι).ext fun S ↦ ?_
    simp only [LinearMap.comp_apply, Matrix.traceLinearMap_apply, majoranaMonomialBasis_apply,
      majoranaReverse_majoranaMonomial, Matrix.trace_smul, smul_eq_mul, trace_majoranaMonomial]
    split_ifs with hS <;> simp [*]
  exact LinearMap.congr_fun hlin M

private lemma hasSum_exp_series_pi_rat {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℚ)⁻¹) • X ^ n) (NormedSpace.exp X) := by
  have h_op : ∀ i j : m, Summable (fun n : ℕ ↦ ((Nat.factorial n : ℚ)⁻¹ • (X ^ n)) i j) :=
    fun i j ↦ by
      open scoped Matrix.Norms.Operator in
      exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) X).map
        (Matrix.entryLinearMap ℂ ℂ i j).toAddMonoidHom
        (Matrix.entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional).summable
  rw [NormedSpace.exp_eq_tsum_rat]
  exact (Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ h_op i j).hasSum

/-- `majoranaReverse` commutes with `NormedSpace.exp`. -/
theorem majoranaReverse_exp {ι : Type*} [Fintype ι] [LinearOrder ι]
    (X : Matrix (Finset ι) (Finset ι) ℂ) :
    majoranaReverse (NormedSpace.exp X) = NormedSpace.exp (majoranaReverse X) := by
  have h1 := hasSum_exp_series_pi_rat X
  have h2 := hasSum_exp_series_pi_rat (majoranaReverse X)
  have hmap := h1.map (majoranaReverse : Matrix (Finset ι) (Finset ι) ℂ →ₗ[ℂ] _).toAddMonoidHom
    majoranaReverse.continuous_of_finiteDimensional
  have hsum : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℚ)⁻¹ • (majoranaReverse X) ^ n)
      (majoranaReverse (NormedSpace.exp X)) :=
    hmap.congr_fun fun n ↦ by
      symm
      change majoranaReverse ((Nat.factorial n : ℚ)⁻¹ • X ^ n) =
        (Nat.factorial n : ℚ)⁻¹ • (majoranaReverse X) ^ n
      rw [← algebraMap_smul ℂ ((Nat.factorial n : ℚ)⁻¹),
        ← algebraMap_smul ℂ ((Nat.factorial n : ℚ)⁻¹), map_smul, majoranaReverse_pow]
  exact hsum.unique h2

end MajoranaReverse

/-! ### 3. Spinor Trace-Determinant Formula for Majorana Endomorphisms -/

section MajoranaEndomorphismTrace

private lemma det_one_add {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℂ) :
    (1 + L).det = ∑ S : Finset κ, (L.submatrix ((↑) : S → κ) (↑)).det := by
  let D := (Matrix.detRowAlternating : (κ → ℂ) [⋀^κ]→ₗ[ℂ] ℂ)
  rw [add_comm]; change D (fun i ↦ L i + (1 : Matrix κ κ ℂ) i) = _
  rw [show (fun i ↦ L i + (1 : Matrix κ κ ℂ) i) = (fun i ↦ L i) + (fun i ↦ (1 : Matrix κ κ ℂ) i)
    from rfl, D.map_add_univ]
  exact Finset.sum_congr rfl fun S _ ↦ Matrix.det_piecewise_one_eq_submatrix_det L S

private lemma list_ofFn_sum_smul {α R A : Type*} [Fintype α] [CommSemiring R] [Semiring A]
    [Algebra R A] (k : ℕ) (c : Fin k → α → R) (g : α → A) :
    (List.ofFn fun r : Fin k ↦ ∑ b : α, c r b • g b).prod =
      ∑ f : Fin k → α, (∏ r : Fin k, c r (f r)) • (List.ofFn fun r : Fin k ↦ g (f r)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun r ↦ c r.succ), Finset.sum_mul]
    simp_rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, ← smul_assoc,
      smul_eq_mul]
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun f ↦ (f 0, fun r ↦ f r.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e.symm _ _ fun ⟨b, f⟩ ↦ by
      simp [e, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]

private lemma map_list_prod_of_mul {A : Type*} [Ring A] (Φ : A → A)
    (h1 : Φ 1 = 1) (hm : ∀ X Y, Φ (X * Y) = Φ X * Φ Y) :
    ∀ xs : List A, Φ xs.prod = (xs.map Φ).prod
  | [] => by simp [h1]
  | x :: xs => by simp [hm, map_list_prod_of_mul Φ h1 hm xs]

/-- For any multiplicative `ℂ`-linear endomorphism `Φ` of `Matrix (Finset ι) (Finset ι) ℂ`
stabilizing the Majorana operator span with transition matrix `M`, the operator trace
`LinearMap.trace ℂ _ Φ` equals `(1 + M).det`. -/
theorem trace_linearMap_eq_det_one_add_of_majorana {ι : Type*} [Fintype ι] [LinearOrder ι]
    (Φ : Matrix (Finset ι) (Finset ι) ℂ →ₗ[ℂ] Matrix (Finset ι) (Finset ι) ℂ)
    (hΦ_one : Φ 1 = 1) (hΦ_mul : ∀ X Y, Φ (X * Y) = Φ X * Φ Y)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ)
    (hΦ_maj : ∀ a : ι × Bool, Φ (majoranaOp a) = ∑ b : ι × Bool, M b a • majoranaOp b) :
    LinearMap.trace ℂ (Matrix (Finset ι) (Finset ι) ℂ) Φ = (1 + M).det := by
  have hΦ_mono : ∀ S : Finset (ι × Bool),
      ((majoranaMonomialBasis ι).repr (Φ (majoranaMonomial S))) S =
        (M.submatrix ((↑) : S → ι × Bool) (↑)).det := by
    intro S
    let l : List (ι ×ₗ Bool) := (toLexSet S).sort (· ≤ ·)
    let a : Fin l.length → ι × Bool := fun r ↦ ofLex (l.get r)
    have ha_inj : Function.Injective a := fun r₁ r₂ h ↦
      ((toLexSet S).sort_nodup (· ≤ ·)).get_inj_iff.mp (ofLex.injective h)
    have ha_mem : ∀ r : Fin l.length, a r ∈ S := fun r ↦ by
      simpa [a, toLexSet] using (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l r)
    have hofFn : (List.ofFn a).map toLex = l := by
      rw [List.map_ofFn]; simp [a, Function.comp_def]
    have hprod_Φ : Φ (majoranaMonomial S) =
        (List.ofFn fun r : Fin l.length ↦ ∑ b : ι × Bool, M b (a r) • majoranaOp b).prod := by
      rw [majoranaMonomial, genMonomial, map_list_prod_of_mul Φ hΦ_one hΦ_mul, List.map_map]
      have hl_eq : l = List.ofFn (fun r : Fin l.length ↦ l.get r) := (List.ofFn_get l).symm
      conv_lhs => rw [show (toLexSet S).sort (· ≤ ·) = l from rfl, hl_eq, List.map_ofFn]
      congr 1; ext r; simp [Function.comp_def, a, hΦ_maj]
    rw [hprod_Φ, list_ofFn_sum_smul, ← (majoranaMonomialBasis ι).coord_apply, map_sum]
    simp_rw [map_smul, Module.Basis.coord_apply, smul_eq_mul]
    let g : (Fin l.length → ι × Bool) → ℂ := fun f ↦
      (∏ r : Fin l.length, M (f r) (a r)) *
        ((majoranaMonomialBasis ι).repr (List.ofFn fun r ↦ majoranaOp (f r)).prod) S
    have hg0 : ∀ f ∉ Set.range (fun σ : Equiv.Perm (Fin l.length) ↦ a ∘ σ), g f = 0 := by
      intro f hf
      have hof : (List.ofFn fun r ↦ majoranaOp (f r)).prod =
          ((List.ofFn (fun r ↦ toLex (f r))).map fun x ↦ majoranaOp (ofLex x)).prod := by
        rw [List.map_ofFn]; rfl
      obtain ⟨c, T, _, hlt, hnd, heq⟩ := gen_list_reduce
        (fun x : ι ×ₗ Bool ↦ majoranaOp_mul_self (ofLex x))
        (fun _ _ h ↦ majoranaOp_anticomm (fun he ↦ h (ofLex.injective he)))
        (List.ofFn fun r ↦ toLex (f r))
      have heq' : (List.ofFn fun r ↦ majoranaOp (f r)).prod =
          c • majoranaMonomial (T.map ofLex.toEmbedding) := by
        rw [hof, heq]; congr 1; simp only [majoranaMonomial, toLexSet, Finset.map_map]
        congr 1; ext x; simp
      have hTS : T.map ofLex.toEmbedding ≠ S := by
        intro hTeq
        by_cases hnod : (List.ofFn fun r ↦ toLex (f r)).Nodup
        · have hfinj : Function.Injective f :=
            fun r₁ r₂ h ↦ List.nodup_ofFn.mp hnod (congr_arg toLex h)
          have hf_mem : ∀ r : Fin l.length, f r ∈ S := fun r ↦ by
            have hm : toLex (f r) ∈ T := by
              rw [hnd hnod, List.mem_toFinset, List.mem_ofFn]; exact ⟨r, rfl⟩
            rw [← hTeq, Finset.mem_map]; exact ⟨toLex (f r), hm, rfl⟩
          have hcard : l.length = S.card := by simp [l, toLexSet]
          let ea := Equiv.ofBijective (fun r : Fin l.length ↦ (⟨a r, ha_mem r⟩ : S))
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun _ _ h ↦ ha_inj (congr_arg Subtype.val h), by simp [hcard]⟩)
          let ef := Equiv.ofBijective (fun r : Fin l.length ↦ (⟨f r, hf_mem r⟩ : S))
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun _ _ h ↦ hfinj (congr_arg Subtype.val h), by simp [hcard]⟩)
          refine hf ⟨ef.trans ea.symm, funext fun r ↦ ?_⟩
          exact congr_arg Subtype.val (ea.apply_symm_apply (ef r))
        · have hcard := hlt hnod
          have hlen : (List.ofFn fun r ↦ toLex (f r)).length = S.card := by simp [l, toLexSet]
          rw [hlen, ← Finset.card_map ofLex.toEmbedding, hTeq] at hcard; exact lt_irrefl _ hcard
      have hrep : ((majoranaMonomialBasis ι).repr
          (majoranaMonomial (T.map ofLex.toEmbedding))) S = 0 := by
        rw [← majoranaMonomialBasis_apply, (majoranaMonomialBasis ι).repr_self_apply]; simp [hTS]
      change g f = 0; simp only [g, heq', map_smul, Finsupp.smul_apply, smul_eq_mul, hrep, mul_zero]
    have hsum_perm : ∑ f : Fin l.length → ι × Bool, g f =
        ∑ σ : Equiv.Perm (Fin l.length), g (a ∘ σ) := by
      let s : Finset (Fin l.length → ι × Bool) :=
        Finset.univ.image (fun σ : Equiv.Perm (Fin l.length) ↦ a ∘ σ)
      rw [show ∑ f : Fin l.length → ι × Bool, g f = ∑ f ∈ s, g f from symm
        (Finset.sum_subset (Finset.subset_univ s) fun f _ hfs ↦
          hg0 f fun ⟨σ, hσ⟩ ↦ hfs (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩)),
        Finset.sum_image]
      intro σ₁ _ σ₂ _ h; exact Equiv.ext fun r ↦ ha_inj (congr_fun h r)
    have hperm_val : ∀ σ : Equiv.Perm (Fin l.length),
        g (a ∘ σ) = (Equiv.Perm.sign σ : ℂ) * ∏ r : Fin l.length, M (a (σ r)) (a r) := fun σ ↦ by
      have hperm := gen_list_perm_ofFn (fun _ _ h ↦ majoranaOp_anticomm h) a ha_inj σ
      have hl_prod : (List.ofFn fun r ↦ majoranaOp (a r)).prod = majoranaMonomial S := by
        rw [majoranaMonomial, genMonomial]
        have : (List.ofFn fun r ↦ majoranaOp (a r)) = l.map fun x ↦ majoranaOp (ofLex x) := by
          conv_rhs => rw [← hofFn, List.map_map, List.map_ofFn]
          rfl
        rw [this]
      have hself : ((majoranaMonomialBasis ι).repr (majoranaMonomial S)) S = 1 := by
        rw [← majoranaMonomialBasis_apply, (majoranaMonomialBasis ι).repr_self_apply]; simp
      change (∏ r, M (a (σ r)) (a r)) *
          ((majoranaMonomialBasis ι).repr (List.ofFn fun r ↦ majoranaOp (a (σ r))).prod) S = _
      rw [hperm, hl_prod, map_smul, Finsupp.smul_apply, smul_eq_mul, hself, mul_one, mul_comm]
    change ∑ f : Fin l.length → ι × Bool, g f = _
    simp_rw [hsum_perm, hperm_val]
    let ea : Fin l.length ≃ S := Equiv.ofBijective (fun r : Fin l.length ↦ (⟨a r, ha_mem r⟩ : S))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ ha_inj (congr_arg Subtype.val h), by simp [l, toLexSet]⟩)
    rw [← Matrix.det_submatrix_equiv_self ea (M.submatrix ((↑) : S → ι × Bool) (↑))]
    have hsub : (M.submatrix ((↑) : S → ι × Bool) (↑)).submatrix ea ea = M.submatrix a a := rfl
    rw [hsub, Matrix.det_apply']; rfl
  rw [LinearMap.trace_eq_matrix_trace ℂ (majoranaMonomialBasis ι) Φ]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    majoranaMonomialBasis_apply, hΦ_mono]
  exact (det_one_add M).symm

end MajoranaEndomorphismTrace

end PaperLib.FermionicFock

end
