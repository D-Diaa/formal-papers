/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Data.Nat.Zeckendorf
public import TauCeti.Computability.DFAO

/-!
# Greedy Binary Fibonacci Representations and $\varphi$-Morphisms

This module develops the greedy binary Zeckendorf representation
`PaperLib.Nat.fibRep : ℕ → List Bool` (using `false` for `0` and `true` for `1`, most significant
digit first, with `fibRep 0 = []` and weights $F^{\mathrm{rep}}_i = \mathrm{Nat.fib}(i + 2)$),
together with Fibonacci-automatic sequences and Cobham-type $\varphi$-morphisms
(`PaperLib.FreeMonoid.PhiMorphism`). All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Nat.fibValStep`, `PaperLib.Nat.fibRepVal`: linear-time `foldl` evaluation of MSD-first
  binary words under Fibonacci positional weights.
* `PaperLib.Nat.noAdjTrueBool`, `PaperLib.Nat.ValidFibWord`, `PaperLib.Nat.fibRep`: canonical
  greedy binary Fibonacci words (avoiding adjacent `true` bits) and the canonical binary
  representation map `ℕ → List Bool`.
* `PaperLib.Nat.IsFibAutomatic`: sequences computed by a finite `TauCeti.DFAO` on `fibRep n`.
* `PaperLib.FreeMonoid.PhiMorphism`, `PaperLib.FreeMonoid.PhiMorphism.morphism`,
  `PaperLib.FreeMonoid.PhiMorphism.word`, `PaperLib.FreeMonoid.PhiMorphism.toDFAO`: word morphisms
  compatible with the Fibonacci length coding `{long, short}`, their infinite fixed points, and
  their associated DFAOs.
* `PaperLib.Nat.fibPhiMorphism`: the binary Fibonacci morphism realized as a `PhiMorphism Bool`.

## Main results

* `PaperLib.Nat.fibRepVal_fibRep`, `PaperLib.Nat.validFibWord_iff_exists_fibRep`,
  `PaperLib.Nat.fibRep_eq_iff`, `PaperLib.Nat.fibRep_injective`: bijective correspondence between
  `ℕ` and valid greedy binary Fibonacci words.
* `PaperLib.Nat.fibRep_fibSuccShift`, `PaperLib.Nat.fibRep_fibSuccShift_add_one`,
  `PaperLib.Nat.fibRep_getLast?_eq_false_iff`, `PaperLib.Nat.fibRep_eq_append_true_iff`,
  `PaperLib.Nat.fibRep_getLast?_false_and_eq_append_true_iff`: least-significant bit shift laws
  relating `fibRep` to the Carlitz–Knuth successor shift `Nat.fibSuccShift`.
* `PaperLib.DFAO.eval_replicate_false_append`, `PaperLib.DFAO.isFibAutomatic`,
  `PaperLib.Nat.IsFibAutomatic.map`, `PaperLib.Nat.IsFibAutomatic.prodMk`,
  `PaperLib.Nat.IsFibAutomatic.finite_range`: closure and finiteness properties of
  Fibonacci-automatic sequences.
* `PaperLib.FreeMonoid.PhiMorphism.toDFAO_eval_fibRep`,
  `PaperLib.FreeMonoid.PhiMorphism.isFibAutomatic_comp_word`: Cobham's DFAO–morphism correspondence
  for $\varphi$-morphisms.
* `PaperLib.Nat.fibonacciWord_isFibAutomatic`, `PaperLib.Nat.not_isFibAutomatic_id`: automaticity
  of the infinite Fibonacci word and non-automaticity of `id : ℕ → ℕ`.

## References

* J. L. Brown, *Zeckendorf's Theorem and Some Applications*, The Fibonacci Quarterly **2** (1964),
  163–168, doi:10.1080/00150517.1964.12431482.
* L. Carlitz, R. Scoville, and V. E. Hoggatt, *Fibonacci Representations*, The Fibonacci Quarterly
  **10** (1972), 1–28, doi:10.1080/00150517.1972.12430967.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  doi:10.1002/9781118033067.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, doi:10.1017/cbo9780511546563.

## Tags

Zeckendorf representation, Fibonacci numeration, Fibonacci-automatic sequence, DFAO,
Cobham theorem, phi-morphism, Fibonacci word
-/

public section

namespace PaperLib

/-! ### 1. Fibonacci Word Valuation and Greedy Binary Representation -/

namespace Nat

open _root_.Nat

/-- One step of the Fibonacci positional-value fold on MSD-first binary words, maintaining
`(∑ b_i F_{i+2}, ∑ b_i F_{i+1})`. -/
@[expose] def fibValStep (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (p.1 + p.2 + b.toNat, p.1 + b.toNat)

/-- Definitional unfolding of `PaperLib.Nat.fibValStep`. -/
theorem fibValStep_def (p : ℕ × ℕ) (b : Bool) :
    fibValStep p b = (p.1 + p.2 + b.toNat, p.1 + b.toNat) := rfl

/-- The natural number represented by an MSD-first binary word `w : List Bool` under Fibonacci
weights $F^{\mathrm{rep}}_i = \mathrm{Nat.fib}(i + 2)$. -/
@[expose] def fibRepVal (w : List Bool) : ℕ :=
  (w.foldl fibValStep (0, 0)).1

/-- Definitional unfolding of `PaperLib.Nat.fibRepVal`. -/
theorem fibRepVal_def (w : List Bool) :
    fibRepVal w = (w.foldl fibValStep (0, 0)).1 := rfl

private lemma foldl_fibValStep_fst (p : ℕ × ℕ) (w : List Bool) :
    (w.foldl fibValStep p).1 =
      p.1 * fib (w.length + 1) + p.2 * fib w.length + (w.foldl fibValStep (0, 0)).1 := by
  induction w generalizing p with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, _root_.Nat.zero_add, fib_one, fib_zero, mul_one,
      mul_zero, add_zero]
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ihp := ih (fibValStep p b)
    have ihz := ih (fibValStep (0, 0) b)
    have hf : fib (t.length + 1 + 1) = fib (t.length + 1) + fib t.length := by
      rw [fib_add_two (n := t.length), add_comm]
    rw [ihp, ihz, hf]
    simp only [fibValStep, _root_.Nat.zero_add]
    ring

/-- The empty word evaluates to `0`. -/
@[simp, grind =] theorem fibRepVal_nil : fibRepVal [] = 0 := rfl

/-- A singleton binary word evaluates to its bit value (`0` or `1`). -/
@[grind =] theorem fibRepVal_singleton (b : Bool) : fibRepVal [b] = b.toNat := by
  cases b <;> rfl

/-- Prepending a bit `b` to `w` adds `b.toNat * fib (w.length + 2)` to `fibRepVal w`. -/
@[simp] theorem fibRepVal_cons (b : Bool) (w : List Bool) :
    fibRepVal (b :: w) = b.toNat * fib (w.length + 2) + fibRepVal w := by
  rw [fibRepVal, List.foldl_cons, foldl_fibValStep_fst, fibRepVal_def]
  simp only [fibValStep, _root_.Nat.zero_add]
  have hf : fib (w.length + 2) = fib (w.length + 1) + fib w.length := by
    rw [fib_add_two, add_comm]
  cases b <;> simp [hf]

/-- Leading `false` bits do not change `fibRepVal`. -/
theorem fibRepVal_false_cons (w : List Bool) :
    fibRepVal (false :: w) = fibRepVal w := by
  simp

/-- Prepending `true` to `w` adds `fib (w.length + 2)` to `fibRepVal w`. -/
theorem fibRepVal_true_cons (w : List Bool) :
    fibRepVal (true :: w) = fib (w.length + 2) + fibRepVal w := by
  simp

/-- Replicating leading `false` bits does not change `fibRepVal`. -/
@[simp] theorem fibRepVal_replicate_false_append (k : ℕ) (w : List Bool) :
    fibRepVal (List.replicate k false ++ w) = fibRepVal w := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- Appending `false` at the least-significant end shifts `fibRepVal` by adding `(foldl ...).2`. -/
theorem fibRepVal_append_false (w : List Bool) :
    fibRepVal (w ++ [false]) = fibRepVal w + (w.foldl fibValStep (0, 0)).2 := by
  simp [fibRepVal, List.foldl_append, fibValStep]

/-- Appending `true` at the least-significant end adds `1` to `fibRepVal (w ++ [false])`. -/
theorem fibRepVal_append_true (w : List Bool) :
    fibRepVal (w ++ [true]) = fibRepVal w + (w.foldl fibValStep (0, 0)).2 + 1 := by
  simp [fibRepVal, List.foldl_append, fibValStep, _root_.Nat.add_assoc]

private lemma reverse_range_succ_map {α : Type*} (K : ℕ) (f : ℕ → α) :
    (List.range (K + 1)).reverse.map f = f K :: (List.range K).reverse.map f := by
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons]

private def zeckOfFibWord : List Bool → List ℕ
  | [] => []
  | true :: t => (t.length + 2) :: zeckOfFibWord t
  | false :: t => zeckOfFibWord t

private lemma sum_map_fib_zeckOfFibWord (w : List Bool) :
    ((zeckOfFibWord w).map fib).sum = fibRepVal w := by
  induction w with
  | nil => simp [zeckOfFibWord]
  | cons b t ih =>
    cases b <;> simp [zeckOfFibWord, ih]

private lemma mem_zeckOfFibWord_le {w : List Bool} {k : ℕ} (hk : k ∈ zeckOfFibWord w) :
    2 ≤ k ∧ k ≤ w.length + 1 := by
  induction w with
  | nil => simp [zeckOfFibWord] at hk
  | cons b t ih =>
    cases b
    · obtain ⟨h1, h2⟩ := ih hk
      simp only [List.length_cons]
      exact ⟨h1, by omega⟩
    · simp only [zeckOfFibWord, List.mem_cons, List.length_cons] at hk ⊢
      rcases hk with rfl | hk
      · exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := ih hk
        exact ⟨h1, by omega⟩

private lemma isZeckendorfRep_zeckOfFibWord {w : List Bool}
    (hw : w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true))) :
    (zeckOfFibWord w).IsZeckendorfRep := by
  induction w with
  | nil => simp [zeckOfFibWord]
  | cons b t ih =>
    have ht : t.IsChain (fun a b ↦ ¬ (a = true ∧ b = true)) := hw.tail
    cases b
    · exact ih ht
    · rw [zeckOfFibWord, List.isZeckendorfRep_cons_iff]
      refine ⟨by omega, ?_, ih ht⟩
      intro c hc
      cases t with
      | nil => simp [zeckOfFibWord] at hc
      | cons b2 t2 =>
        cases b2
        · have hc_mem : c ∈ zeckOfFibWord t2 := List.mem_of_mem_head? hc
          have hle := (mem_zeckOfFibWord_le hc_mem).2
          simp only [List.length_cons]
          omega
        · rw [List.isChain_cons_cons] at hw
          exact absurd ⟨rfl, rfl⟩ hw.1

/-- Boolean decision procedure checking that a binary word contains no adjacent `true` bits. -/
@[expose] def noAdjTrueBool : List Bool → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => !(a && b) && noAdjTrueBool (b :: t)

/-- `noAdjTrueBool [] = true`. -/
@[simp, grind =] theorem noAdjTrueBool_nil : noAdjTrueBool [] = true := rfl

/-- `noAdjTrueBool [b] = true`. -/
@[simp, grind =] theorem noAdjTrueBool_singleton (b : Bool) : noAdjTrueBool [b] = true := rfl

/-- Step equation for `noAdjTrueBool` on lists of length at least `2`. -/
@[simp] theorem noAdjTrueBool_cons_cons (a b : Bool) (t : List Bool) :
    noAdjTrueBool (a :: b :: t) = (!(a && b) && noAdjTrueBool (b :: t)) := rfl

/-- Definitional unfolding of `PaperLib.Nat.noAdjTrueBool`. -/
theorem noAdjTrueBool_def (w : List Bool) :
    noAdjTrueBool w =
      match w with
      | [] => true
      | [_] => true
      | a :: b :: t => !(a && b) && noAdjTrueBool (b :: t) := by
  cases w with
  | nil => rfl
  | cons a t => cases t <;> rfl

private lemma isChain_noAdjTrue_iff (w : List Bool) :
    w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true)) ↔ noAdjTrueBool w = true := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t2 =>
      rw [List.isChain_cons_cons, ih]
      cases a <;> cases b <;> simp

/-- Predicate characterizing canonical greedy binary Fibonacci words: either `[]` (representing `0`)
or starting with `true` and containing no two adjacent `true` entries. -/
@[expose] def ValidFibWord (w : List Bool) : Prop :=
  w = [] ∨ (w.head? = some true ∧ w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true)))

instance instDecidableValidFibWord (w : List Bool) : Decidable (ValidFibWord w) :=
  decidable_of_iff (w = [] ∨ (w.head? = some true ∧ noAdjTrueBool w = true)) <| by
    rw [ValidFibWord, isChain_noAdjTrue_iff]

/-- Definitional unfolding of `PaperLib.Nat.ValidFibWord`. -/
theorem validFibWord_def (w : List Bool) :
    ValidFibWord w =
      (w = [] ∨ (w.head? = some true ∧ w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true)))) := rfl

/-- The canonical greedy MSD-first binary Fibonacci representation of `n : ℕ`
(`fibRep 0 = []`, and `fibRep n` for `n > 0` has MSB `true`, no adjacent `true`s, and value `n`). -/
@[expose] def fibRep (n : ℕ) : List Bool :=
  if n = 0 then []
  else ((List.range (n.greatestFib - 1)).reverse.map fun i ↦ decide ((i + 2) ∈ n.zeckendorf))

/-- Definitional unfolding of `PaperLib.Nat.fibRep`. -/
theorem fibRep_def (n : ℕ) :
    fibRep n =
      if n = 0 then []
      else ((List.range (n.greatestFib - 1)).reverse.map fun i ↦
        decide ((i + 2) ∈ n.zeckendorf)) := rfl

/-- The greedy binary Fibonacci representation of `0` is the empty list `[]`. -/
@[simp, grind =] theorem fibRep_zero : fibRep 0 = [] := rfl

private lemma zeckOfFibWord_range_map (K : ℕ) (l : List ℕ) (hl : l.Pairwise (· > ·))
    (hl2 : ∀ k ∈ l, 2 ≤ k ∧ k < K + 2) :
    zeckOfFibWord ((List.range K).reverse.map fun i ↦ decide ((i + 2) ∈ l)) = l := by
  induction K generalizing l with
  | zero =>
    simp only [List.range_zero, List.reverse_nil, List.map_nil, zeckOfFibWord]
    cases l with
    | nil => rfl
    | cons a t =>
      exfalso
      have ha := hl2 a List.mem_cons_self
      omega
  | succ K ih =>
    rw [reverse_range_succ_map]
    by_cases hmem : (K + 2) ∈ l
    · cases l with
      | nil => simp at hmem
      | cons a t =>
        have ha_eq : a = K + 2 := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · rfl
          · have hgt : a > K + 2 := List.rel_of_pairwise_cons hl ht
            have ha_lt := (hl2 a List.mem_cons_self).2
            omega
        subst ha_eq
        have hmap_eq : ((List.range K).reverse.map fun i ↦ decide ((i + 2) ∈ (K + 2) :: t)) =
            ((List.range K).reverse.map fun i ↦ decide ((i + 2) ∈ t)) := by
          refine List.map_congr_left fun i hi ↦ ?_
          rw [List.mem_reverse, List.mem_range] at hi
          have hiff : (i + 2 ∈ (K + 2) :: t) ↔ (i + 2 ∈ t) := by
            simp only [List.mem_cons, or_iff_right_iff_imp]
            omega
          simp only [hiff]
        rw [decide_eq_true hmem, zeckOfFibWord]
        simp only [List.length_map, List.length_reverse, List.length_range]
        rw [hmap_eq]
        congr 1
        refine ih t hl.tail fun c hc ↦ ⟨(hl2 c (List.mem_cons_of_mem _ hc)).1, ?_⟩
        exact List.rel_of_pairwise_cons hl hc
    · rw [decide_eq_false hmem]
      simp only [zeckOfFibWord]
      refine ih l hl fun c hc ↦ ⟨(hl2 c hc).1, ?_⟩
      have hne : c ≠ K + 2 := fun h ↦ hmem (h ▸ hc)
      have hlt := (hl2 c hc).2
      omega

private lemma zeckOfFibWord_fibRep (n : ℕ) : zeckOfFibWord (fibRep n) = n.zeckendorf := by
  rcases _root_.eq_zero_or_pos n with rfl | hn
  · simp [zeckOfFibWord]
  · rw [fibRep, ite_eq_right hn.ne']
    refine zeckOfFibWord_range_map (n.greatestFib - 1) n.zeckendorf
      (isZeckendorfRep_zeckendorf n).pairwise_gt fun k hk ↦ ⟨?_, ?_⟩
    · exact (isZeckendorfRep_zeckendorf n).two_le_of_mem hk
    · have hgf : 2 ≤ n.greatestFib := le_greatestFib.mpr hn
      rw [zeckendorf_of_pos hn, List.mem_cons] at hk
      rcases hk with rfl | hk_tail
      · omega
      · have hgt : n.greatestFib > k := by
          have hp := (isZeckendorfRep_zeckendorf n).pairwise_gt
          rw [zeckendorf_of_pos hn] at hp
          exact List.rel_of_pairwise_cons hp hk_tail
        omega

/-- Evaluating `fibRepVal` on `fibRep n` recovers `n` for every `n : ℕ`. -/
@[simp, grind =] theorem fibRepVal_fibRep (n : ℕ) : fibRepVal (fibRep n) = n := by
  rw [← sum_map_fib_zeckOfFibWord, zeckOfFibWord_fibRep, sum_zeckendorf_fib]

/-- `PaperLib.Nat.fibRep` is injective on `ℕ`. -/
theorem fibRep_injective : Function.Injective fibRep := by
  intro m n h
  have hv := congrArg fibRepVal h
  simpa using hv

/-- For `n > 0`, the head of `fibRep n` is `true`. -/
theorem fibRep_pos_head? {n : ℕ} (hn : 0 < n) : (fibRep n).head? = some true := by
  have hgf : 2 ≤ n.greatestFib := le_greatestFib.mpr hn
  obtain ⟨K, hK⟩ : ∃ K, n.greatestFib - 1 = K + 1 := ⟨n.greatestFib - 2, by omega⟩
  rw [fibRep, ite_eq_right hn.ne', hK, reverse_range_succ_map, List.head?_cons]
  have hmem : K + 2 ∈ n.zeckendorf := by
    have : K + 2 = n.greatestFib := by omega
    rw [this, zeckendorf_of_pos hn]
    exact List.mem_cons_self
  simp [hmem]

/-- For `n > 0`, `fibRep n` is nonempty. -/
theorem fibRep_ne_nil {n : ℕ} (hn : 0 < n) : fibRep n ≠ [] := by
  intro h
  have hp := fibRep_pos_head? hn
  simp [h] at hp

private lemma isChain_no_adj_true_range_map (K : ℕ) (l : List ℕ) (hl : l.IsZeckendorfRep) :
    ((List.range K).reverse.map fun i ↦ decide ((i + 2) ∈ l)).IsChain
      (fun a b ↦ ¬ (a = true ∧ b = true)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [reverse_range_succ_map]
    cases K with
    | zero => simp
    | succ K' =>
      rw [reverse_range_succ_map] at ih ⊢
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih⟩
      rintro ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2
      have hpair := hl.pairwise_add_two_le
      rcases List.mem_iff_getElem.mp h1 with ⟨i₁, hi₁, e₁⟩
      rcases List.mem_iff_getElem.mp h2 with ⟨i₂, hi₂, e₂⟩
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hgap := List.pairwise_iff_getElem.mp hpair i₁ i₂ hi₁ hi₂ hlt
        omega
      · omega
      · have hgap := List.pairwise_iff_getElem.mp hpair i₂ i₁ hi₂ hi₁ hgt
        omega

/-- Every `fibRep n` is a valid canonical greedy Fibonacci word (`ValidFibWord (fibRep n)`). -/
theorem validFibWord_fibRep (n : ℕ) : ValidFibWord (fibRep n) := by
  rcases _root_.eq_zero_or_pos n with rfl | hn
  · exact .inl rfl
  · refine .inr ⟨fibRep_pos_head? hn, ?_⟩
    rw [fibRep, ite_eq_right hn.ne']
    exact isChain_no_adj_true_range_map _ _ (isZeckendorfRep_zeckendorf n)

private lemma range_map_mem_zeckOfFibWord (K : ℕ) (w : List Bool) (hw_len : w.length ≤ K)
    (hchain : w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true))) :
    ((List.range K).reverse.map fun i ↦ decide ((i + 2) ∈ zeckOfFibWord w)) =
      List.replicate (K - w.length) false ++ w := by
  induction K generalizing w with
  | zero =>
    have hw0 : w = [] := List.length_eq_zero_iff.mp (_root_.Nat.le_zero.mp hw_len)
    subst hw0
    rfl
  | succ K ih =>
    rw [reverse_range_succ_map]
    by_cases hlt : w.length ≤ K
    · have hnot : (K + 2) ∉ zeckOfFibWord w := fun hmem ↦ by
        have hle := (mem_zeckOfFibWord_le hmem).2
        omega
      have hrep : K + 1 - w.length = (K - w.length) + 1 := by omega
      rw [decide_eq_false hnot, ih w hlt hchain, hrep, List.replicate_succ, List.cons_append]
    · have hlen : w.length = K + 1 := by omega
      have hsub0 : K + 1 - w.length = 0 := by omega
      rw [hsub0, List.replicate_zero, List.nil_append]
      cases w with
      | nil => simp at hlen
      | cons b t =>
        simp only [List.length_cons] at hlen
        have ht_len : t.length = K := by omega
        cases b
        · have hnot : (K + 2) ∉ zeckOfFibWord (false :: t) := fun hmem ↦ by
            have hmem' : (K + 2) ∈ zeckOfFibWord t := hmem
            have hle := (mem_zeckOfFibWord_le hmem').2
            omega
          have iht := ih t ht_len.le hchain.tail
          rw [ht_len, _root_.Nat.sub_self, List.replicate_zero, List.nil_append] at iht
          change decide ((K + 2) ∈ zeckOfFibWord (false :: t)) ::
            ((List.range K).reverse.map fun i ↦ decide ((i + 2) ∈ zeckOfFibWord t)) = false :: t
          rw [decide_eq_false hnot, iht]
        · have hmem : (K + 2) ∈ zeckOfFibWord (true :: t) := by
            simp [zeckOfFibWord, ht_len]
          have hmap : ((List.range K).reverse.map fun i ↦
              decide ((i + 2) ∈ zeckOfFibWord (true :: t))) =
              ((List.range K).reverse.map fun i ↦ decide ((i + 2) ∈ zeckOfFibWord t)) := by
            refine List.map_congr_left fun i hi ↦ ?_
            rw [List.mem_reverse, List.mem_range] at hi
            have hiff : (i + 2 ∈ zeckOfFibWord (true :: t)) ↔ (i + 2 ∈ zeckOfFibWord t) := by
              simp only [zeckOfFibWord, ht_len, List.mem_cons, or_iff_right_iff_imp]
              omega
            simp only [hiff]
          have iht := ih t ht_len.le hchain.tail
          rw [ht_len, _root_.Nat.sub_self, List.replicate_zero, List.nil_append] at iht
          rw [decide_eq_true hmem, hmap, iht]

private lemma fibRep_eq_of_validFibWord {w : List Bool} (hw : ValidFibWord w) :
    fibRep (fibRepVal w) = w := by
  rcases hw with rfl | ⟨hhead, hchain⟩
  · rfl
  · cases w with
    | nil => simp at hhead
    | cons b t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hz : (zeckOfFibWord (true :: t)).IsZeckendorfRep :=
        isZeckendorfRep_zeckOfFibWord hchain
      have hn_pos : 0 < fibRepVal (true :: t) := by
        have hpos : 0 < fib (t.length + 2) := fib_pos.mpr (by omega)
        rw [fibRepVal_true_cons]
        omega
      have hzeck_eq : (fibRepVal (true :: t)).zeckendorf = zeckOfFibWord (true :: t) := by
        rw [← sum_map_fib_zeckOfFibWord (true :: t)]
        exact zeckendorf_sum_fib hz
      have hgf_eq : (fibRepVal (true :: t)).greatestFib = t.length + 2 := by
        have h1 : (fibRepVal (true :: t)).zeckendorf = (t.length + 2) :: zeckOfFibWord t :=
          hzeck_eq
        rw [zeckendorf_of_pos hn_pos, List.cons.injEq] at h1
        exact h1.1
      rw [fibRep, ite_eq_right hn_pos.ne', hgf_eq, hzeck_eq]
      have hrange := range_map_mem_zeckOfFibWord (t.length + 1) (true :: t) le_rfl hchain
      simpa using hrange

/-- A binary word `w` equals `fibRep n` for some `n : ℕ` if and only if `ValidFibWord w`. -/
theorem validFibWord_iff_exists_fibRep {w : List Bool} :
    ValidFibWord w ↔ ∃ n : ℕ, fibRep n = w :=
  ⟨fun hw ↦ ⟨fibRepVal w, fibRep_eq_of_validFibWord hw⟩,
   fun ⟨n, hn⟩ ↦ hn ▸ validFibWord_fibRep n⟩

/-- Characterization of `fibRep n = w`: `w` is a valid greedy Fibonacci word with
`fibRepVal w = n`. -/
theorem fibRep_eq_iff {n : ℕ} {w : List Bool} :
    fibRep n = w ↔ ValidFibWord w ∧ fibRepVal w = n := by
  constructor
  · rintro rfl
    exact ⟨validFibWord_fibRep n, fibRepVal_fibRep n⟩
  · rintro ⟨hw, rfl⟩
    exact fibRep_eq_of_validFibWord hw

/-- The greedy binary Fibonacci representation of `1` is `[true]`. -/
@[simp, grind =] theorem fibRep_one : fibRep 1 = [true] := by
  rw [fibRep_eq_iff]
  decide

/-- The greedy binary Fibonacci representation of `2` is `[true, false]`. -/
@[simp, grind =] theorem fibRep_two : fibRep 2 = [true, false] := by
  rw [fibRep_eq_iff]
  decide

private lemma zeckOfFibWord_append_false (w : List Bool) :
    zeckOfFibWord (w ++ [false]) = (zeckOfFibWord w).map (· + 1) := by
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> simp [zeckOfFibWord, ih]

private lemma zeckOfFibWord_append_true (w : List Bool) :
    zeckOfFibWord (w ++ [true]) = (zeckOfFibWord w).map (· + 1) ++ [2] := by
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> simp [zeckOfFibWord, ih]

/-- Appending `false` to `fibRep n` evaluates to `fibSuccShift n`. -/
theorem fibRepVal_fibRep_append_false (n : ℕ) :
    fibRepVal (fibRep n ++ [false]) = fibSuccShift n := by
  rw [← sum_map_fib_zeckOfFibWord, zeckOfFibWord_append_false, zeckOfFibWord_fibRep,
    List.map_map, fibSuccShift_def]
  rfl

/-- Appending `true` to `fibRep n` evaluates to `fibSuccShift n + 1`. -/
theorem fibRepVal_fibRep_append_true (n : ℕ) :
    fibRepVal (fibRep n ++ [true]) = fibSuccShift n + 1 := by
  rw [← sum_map_fib_zeckOfFibWord, zeckOfFibWord_append_true, List.map_append, List.sum_append,
    zeckOfFibWord_fibRep, List.map_map, fibSuccShift_def]
  rfl

private lemma isChain_no_adj_true_append_false {w : List Bool}
    (hw : w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true))) :
    (w ++ [false]).IsChain (fun a b ↦ ¬ (a = true ∧ b = true)) := by
  rw [List.isChain_append]
  refine ⟨hw, List.isChain_singleton _, fun a _ b hb ↦ ?_⟩
  rw [List.head?_cons, Option.mem_some_iff] at hb
  subst hb
  simp

private lemma isChain_no_adj_true_append_true {w : List Bool}
    (hw : w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true)))
    (hlast : ∀ a ∈ w.getLast?, a = false) :
    (w ++ [true]).IsChain (fun a b ↦ ¬ (a = true ∧ b = true)) := by
  rw [List.isChain_append]
  refine ⟨hw, List.isChain_singleton _, fun a ha b hb ↦ ?_⟩
  rw [List.head?_cons, Option.mem_some_iff] at hb
  subst hb
  have ha0 : a = false := hlast a ha
  subst ha0
  simp

private lemma head?_append_singleton_of_head?_eq_some {α : Type*} {w : List α} {x y : α}
    (h : w.head? = some x) : (w ++ [y]).head? = some x := by
  cases w with
  | nil => simp at h
  | cons a t => simpa using h

/-- Right-shifting a positive integer `n` by appending `false` to `fibRep n` computes
`fibSuccShift n`. -/
theorem fibRep_fibSuccShift {n : ℕ} (hn : 0 < n) :
    fibRep (fibSuccShift n) = fibRep n ++ [false] := by
  rw [fibRep_eq_iff]
  refine ⟨?_, fibRepVal_fibRep_append_false n⟩
  rcases validFibWord_fibRep n with hnil | ⟨hhead, hchain⟩
  · exact absurd hnil (fibRep_ne_nil hn)
  · exact .inr ⟨head?_append_singleton_of_head?_eq_some hhead,
      isChain_no_adj_true_append_false hchain⟩

private lemma not_mem_two_zeckOfFibWord_append_false (u : List Bool) :
    2 ∉ zeckOfFibWord (u ++ [false]) := by
  rw [zeckOfFibWord_append_false, List.mem_map]
  rintro ⟨k, hk, hk2⟩
  have hle := (mem_zeckOfFibWord_le hk).1
  omega

private lemma mem_two_zeckOfFibWord_append_true (u : List Bool) :
    2 ∈ zeckOfFibWord (u ++ [true]) := by
  rw [zeckOfFibWord_append_true, List.mem_append, List.mem_singleton]
  exact .inr rfl

/-- For any `n : ℕ`, `(fibRep n).getLast? = some false` holds if and only if `0 < n` and
`2 ∉ n.zeckendorf`. -/
theorem fibRep_getLast?_eq_false_iff {n : ℕ} :
    (fibRep n).getLast? = some false ↔ 0 < n ∧ 2 ∉ n.zeckendorf := by
  rcases _root_.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : fibRep n ≠ [] := fibRep_ne_nil hn
    obtain ⟨u, b, hub⟩ : ∃ u b, fibRep n = u ++ [b] :=
      ⟨(fibRep n).dropLast, (fibRep n).getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hzeck : n.zeckendorf = zeckOfFibWord (u ++ [b]) := by
      rw [← hub, zeckOfFibWord_fibRep]
    cases b
    · rw [hub, List.getLast?_concat, hzeck]
      simp [hn, not_mem_two_zeckOfFibWord_append_false u]
    · rw [hub, List.getLast?_concat, hzeck]
      simp only [Option.some.injEq, Bool.true_eq_false, hn, true_and, false_iff, not_not]
      exact mem_two_zeckOfFibWord_append_true u

/-- Whenever `2 ∉ n.zeckendorf`, `fibRep (fibSuccShift n + 1) = fibRep n ++ [true]`. -/
theorem fibRep_fibSuccShift_add_one {n : ℕ} (h2 : 2 ∉ n.zeckendorf) :
    fibRep (fibSuccShift n + 1) = fibRep n ++ [true] := by
  rcases _root_.eq_zero_or_pos n with rfl | hn
  · rw [fibSuccShift_zero, _root_.Nat.zero_add, fibRep_one]
    rfl
  · have hlast : (fibRep n).getLast? = some false :=
      fibRep_getLast?_eq_false_iff.mpr ⟨hn, h2⟩
    rw [fibRep_eq_iff]
    refine ⟨?_, fibRepVal_fibRep_append_true n⟩
    rcases validFibWord_fibRep n with hnil | ⟨hhead, hchain⟩
    · exact absurd hnil (fibRep_ne_nil hn)
    · refine .inr ⟨head?_append_singleton_of_head?_eq_some hhead,
        isChain_no_adj_true_append_true hchain fun a ha ↦ ?_⟩
      rw [hlast, Option.mem_some_iff] at ha
      exact ha.symm

/-- Exact arithmetic characterization of `fibRep b = fibRep a ++ [true]` for all `a, b : ℕ`. -/
theorem fibRep_eq_append_true_iff {a b : ℕ} :
    fibRep b = fibRep a ++ [true] ↔ 2 ∉ a.zeckendorf ∧ b = fibSuccShift a + 1 := by
  constructor
  · intro hab
    have hval : b = fibSuccShift a + 1 := by
      have h := congrArg fibRepVal hab
      rw [fibRepVal_fibRep, fibRepVal_fibRep_append_true] at h
      exact h
    refine ⟨?_, hval⟩
    rcases _root_.eq_zero_or_pos a with rfl | ha
    · simp
    · have hne : fibRep a ≠ [] := fibRep_ne_nil ha
      obtain ⟨u, c, huc⟩ : ∃ u c, fibRep a = u ++ [c] :=
        ⟨(fibRep a).dropLast, (fibRep a).getLast hne, (List.dropLast_append_getLast hne).symm⟩
      have hvalid : ValidFibWord ((u ++ [c]) ++ [true]) := by
        rw [← huc, ← hab]
        exact validFibWord_fibRep b
      rcases hvalid with hnil | ⟨_, hchain⟩
      · simp at hnil
      · rw [List.append_assoc, List.singleton_append, List.isChain_append] at hchain
        rcases hchain.2.1 with hcc
        rw [List.isChain_cons_cons] at hcc
        cases c
        · exact (fibRep_getLast?_eq_false_iff.mp (by rw [huc, List.getLast?_concat])).2
        · exact absurd ⟨rfl, rfl⟩ hcc.1
  · rintro ⟨h2, rfl⟩
    exact fibRep_fibSuccShift_add_one h2

/-- Exact arithmetic characterization of
`((fibRep a).getLast? = some false ∧ fibRep b = fibRep a ++ [true])`. -/
theorem fibRep_getLast?_false_and_eq_append_true_iff {a b : ℕ} :
    ((fibRep a).getLast? = some false ∧ fibRep b = fibRep a ++ [true]) ↔
      0 < a ∧ 2 ∉ a.zeckendorf ∧ b = fibSuccShift a + 1 := by
  rw [fibRep_getLast?_eq_false_iff, fibRep_eq_append_true_iff]
  tauto

end Nat

/-! ### 2. Fibonacci-Automatic Sequences and $\varphi$-Morphisms -/

namespace DFAO

/-- If `M.step M.start false = M.start`, prepending arbitrary leading `false` bits does not
change `M.eval`. -/
theorem eval_replicate_false_append {σ Δ : Type*} (M : TauCeti.DFAO Bool σ Δ)
    (h0 : M.step M.start false = M.start) (k : ℕ) (w : List Bool) :
    M.eval (List.replicate k false ++ w) = M.eval w := by
  rw [TauCeti.DFAO.eval_append]
  have hrep : ∀ m : ℕ, M.eval (List.replicate m false) = M.start := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ', TauCeti.DFAO.eval_append_singleton, ih, h0]
  rw [hrep k, TauCeti.DFAO.eval_eq_evalFrom]

end DFAO

namespace Nat

/-- A sequence `f : ℕ → Δ` is *Fibonacci-automatic* if there exists a finite deterministic
automaton with output `M : TauCeti.DFAO Bool σ Δ` whose output on `PaperLib.Nat.fibRep n` equals
`f n` for all `n : ℕ`. -/
@[expose] def IsFibAutomatic {Δ : Type*} (f : ℕ → Δ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO Bool σ Δ),
    ∀ n : ℕ, M.output (M.eval (fibRep n)) = f n

/-- Definitional unfolding of `PaperLib.Nat.IsFibAutomatic`. -/
theorem isFibAutomatic_def {Δ : Type*} (f : ℕ → Δ) :
    IsFibAutomatic f =
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO Bool σ Δ),
        ∀ n : ℕ, M.output (M.eval (fibRep n)) = f n := rfl

end Nat

namespace DFAO

private lemma evalFrom_reindex {α σ σ' Δ : Type*} (M : TauCeti.DFAO α σ Δ) (e : σ ≃ σ')
    (q : σ) (w : List α) :
    ({ step := fun s a ↦ e (M.step (e.symm s) a),
       start := e M.start,
       output := fun s ↦ M.output (e.symm s) } : TauCeti.DFAO α σ' Δ).evalFrom (e q) w =
      e (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => simp [TauCeti.DFAO.evalFrom_nil]
  | cons a t ih =>
    simp only [TauCeti.DFAO.evalFrom_cons, Equiv.symm_apply_apply]
    exact ih (M.step q a)

/-- The sequence computed by any finite `TauCeti.DFAO Bool σ Δ` on `PaperLib.Nat.fibRep` is
Fibonacci-automatic. -/
theorem isFibAutomatic {σ Δ : Type*} [Finite σ] (M : TauCeti.DFAO Bool σ Δ) :
    PaperLib.Nat.IsFibAutomatic (fun n ↦ M.output (M.eval (PaperLib.Nat.fibRep n))) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  refine ⟨Fin k, inferInstance,
    { step := fun s b ↦ e (M.step (e.symm s) b),
      start := e M.start,
      output := fun s ↦ M.output (e.symm s) },
    fun n ↦ ?_⟩
  dsimp only
  rw [TauCeti.DFAO.eval_eq_evalFrom, TauCeti.DFAO.eval_eq_evalFrom]
  rw [evalFrom_reindex M e M.start (PaperLib.Nat.fibRep n), Equiv.symm_apply_apply]

end DFAO

namespace Nat

/-- Post-composing a Fibonacci-automatic sequence with any map preserves `IsFibAutomatic`. -/
theorem IsFibAutomatic.map {Δ Δ' : Type*} {f : ℕ → Δ} (hf : IsFibAutomatic f) (g : Δ → Δ') :
    IsFibAutomatic (g ∘ f) := by
  obtain ⟨σ, hfin, M, hM⟩ := hf
  exact ⟨σ, hfin, M.mapOutput g, fun n ↦ by simp [hM n]⟩

/-- Pairing two Fibonacci-automatic sequences preserves `IsFibAutomatic`. -/
theorem IsFibAutomatic.prodMk {Δ₁ Δ₂ : Type*} {f₁ : ℕ → Δ₁} {f₂ : ℕ → Δ₂}
    (h₁ : IsFibAutomatic f₁) (h₂ : IsFibAutomatic f₂) :
    IsFibAutomatic (fun n ↦ (f₁ n, f₂ n)) := by
  obtain ⟨σ₁, hfin₁, M₁, hM₁⟩ := h₁
  obtain ⟨σ₂, hfin₂, M₂, hM₂⟩ := h₂
  exact ⟨σ₁ × σ₂, inferInstance, M₁.prod M₂, fun n ↦ by simp [hM₁ n, hM₂ n]⟩

/-- Every Fibonacci-automatic sequence has finite range. -/
theorem IsFibAutomatic.finite_range {Δ : Type*} {f : ℕ → Δ} (hf : IsFibAutomatic f) :
    (Set.range f).Finite := by
  obtain ⟨σ, _, M, hM⟩ := hf
  refine (Set.finite_range M.output).subset ?_
  rintro y ⟨n, rfl⟩
  exact ⟨M.eval (fibRep n), hM n⟩

end Nat

namespace FreeMonoid

open _root_.FreeMonoid

/-- A $\varphi$-morphism on an alphabet `Q`: a word morphism `μ` where each letter `q` maps to
`[step0 q, step1 q]` if `isLong q = true` (with `isLong (step0 q) = true`,
`isLong (step1 q) = false`) and `[step0 q]` if `isLong q = false`, anchored at `start` with
`isLong start = true` and `step0 start = start`. -/
@[ext] structure PhiMorphism (Q : Type*) where
  /-- Initial letter of the infinite fixed point. -/
  start : Q
  /-- Indicator distinguishing length-`2` (`a`-type) letters from length-`1` (`b`-type) letters. -/
  isLong : Q → Bool
  /-- First (or sole) image letter under `μ` (transition on input `false`). -/
  step0 : Q → Q
  /-- Second image letter under `μ` when `isLong q = true` (transition on input `true`). -/
  step1 : Q → Q
  /-- The initial letter has image of length `2`. -/
  isLong_start : isLong start = true
  /-- The image of `start` begins with `start`. -/
  step0_start : step0 start = start
  /-- Every first image letter has image of length `2`. -/
  isLong_step0 : ∀ q : Q, isLong (step0 q) = true
  /-- Every second image letter of a long letter has image of length `1`. -/
  isLong_step1 : ∀ q : Q, isLong q = true → isLong (step1 q) = false

namespace PhiMorphism

variable {Q : Type*} (μ : PhiMorphism Q)

/-- The free-monoid endomorphism `Monoid.End (_root_.FreeMonoid Q)` induced by a `PhiMorphism`. -/
@[expose] def morphism : Monoid.End (_root_.FreeMonoid Q) :=
  _root_.FreeMonoid.lift fun q ↦
    if μ.isLong q then _root_.FreeMonoid.of (μ.step0 q) * _root_.FreeMonoid.of (μ.step1 q)
    else _root_.FreeMonoid.of (μ.step0 q)

/-- Action of `μ.morphism` on a single generator `.of q`. -/
@[simp] theorem morphism_of (q : Q) :
    μ.morphism (.of q) =
      if μ.isLong q then _root_.FreeMonoid.of (μ.step0 q) * _root_.FreeMonoid.of (μ.step1 q)
      else _root_.FreeMonoid.of (μ.step0 q) :=
  _root_.FreeMonoid.lift_eval_of _ q

/-- Every `PhiMorphism` is prolongable at `μ.start`. -/
theorem isProlongableAt : IsProlongableAt μ.morphism μ.start := by
  refine IsProlongableAt.of_nonErasing (fun q ↦ ?_) ?_ ?_
  · rw [morphism_of]
    cases μ.isLong q <;> simp
  · rw [morphism_of, ite_eq_left μ.isLong_start, μ.step0_start]
    exact ⟨[μ.step1 μ.start], rfl⟩
  · rw [morphism_of, ite_eq_left μ.isLong_start, μ.step0_start]
    simp

/-- The unique right-infinite fixed point `μ^ω(start) : ℕ → Q` of a `PhiMorphism`. -/
@[expose] noncomputable def word : ℕ → Q :=
  morphicFixedPoint μ.morphism μ.start μ.isProlongableAt

/-- The initial letter of `μ.word` is `μ.start`. -/
@[simp] theorem word_zero : μ.word 0 = μ.start :=
  morphicFixedPoint_zero μ.morphism μ.start μ.isProlongableAt

/-- The DFAO associated with a `PhiMorphism` by Cobham's construction (`step0` on `false`,
`step1` on `true`, starting at `μ.start` with identity output). -/
@[expose] def toDFAO : TauCeti.DFAO Bool Q Q where
  step q b := if b then μ.step1 q else μ.step0 q
  start := μ.start
  output := id

/-- Transition of `μ.toDFAO` on `false` is `μ.step0`. -/
@[simp] theorem toDFAO_step_false (q : Q) : μ.toDFAO.step q false = μ.step0 q := rfl

/-- Transition of `μ.toDFAO` on `true` is `μ.step1`. -/
@[simp] theorem toDFAO_step_true (q : Q) : μ.toDFAO.step q true = μ.step1 q := rfl

/-- Start state of `μ.toDFAO` is `μ.start`. -/
@[simp] theorem toDFAO_start : μ.toDFAO.start = μ.start := rfl

/-- Output map of `μ.toDFAO` is the identity. -/
@[simp] theorem toDFAO_output (q : Q) : μ.toDFAO.output q = q := rfl

private def iterWord : ℕ → Q → List Q
  | 0, q => [q]
  | k + 1, q =>
    if μ.isLong q then iterWord k (μ.step0 q) ++ iterWord k (μ.step1 q)
    else iterWord k (μ.step0 q)

private lemma toList_morphism_pow (k : ℕ) (q : Q) :
    ((μ.morphism ^ k) (.of q)).toList = μ.iterWord k q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    have hpow : (μ.morphism ^ (k + 1)) (.of q) = (μ.morphism ^ k) (μ.morphism (.of q)) := by
      rw [pow_succ, Monoid.End.coe_mul, Function.comp_apply]
    rw [hpow, morphism_of]
    cases h : μ.isLong q
    · simp only [iterWord, h, Bool.false_eq_true, ↓reduceIte]
      exact ih (μ.step0 q)
    · simp only [iterWord, h, ↓reduceIte, map_mul, toList_mul]
      rw [ih (μ.step0 q), ih (μ.step1 q)]

private lemma length_iterWord (k : ℕ) (q : Q) :
    (μ.iterWord k q).length = if μ.isLong q then _root_.Nat.fib (k + 2)
      else _root_.Nat.fib (k + 1) := by
  induction k generalizing q with
  | zero =>
    cases h : μ.isLong q <;> simp [iterWord]
  | succ k ih =>
    cases h : μ.isLong q
    · simp only [iterWord, h, Bool.false_eq_true, ↓reduceIte]
      rw [ih (μ.step0 q), μ.isLong_step0 q]
      rfl
    · simp only [iterWord, h, ↓reduceIte, List.length_append]
      rw [ih (μ.step0 q), ih (μ.step1 q), μ.isLong_step0 q, μ.isLong_step1 q h]
      have h1 : _root_.Nat.fib (k + 1 + 2) = _root_.Nat.fib (k + 2) + _root_.Nat.fib (k + 1) := by
        rw [_root_.Nat.fib_add_two (n := k + 1), add_comm]
      simpa using h1.symm

private def CanRead (q : Q) : List Bool → Prop
  | [] => True
  | false :: t => CanRead (μ.step0 q) t
  | true :: t => μ.isLong q = true ∧ CanRead (μ.step1 q) t

private lemma canRead_of_isLong :
    ∀ (w : List Bool), w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true)) →
      ∀ (q : Q), μ.isLong q = true → μ.CanRead q w
  | [], _, _, _ => trivial
  | false :: t, hw, q, _ => canRead_of_isLong t hw.tail (μ.step0 q) (μ.isLong_step0 q)
  | true :: [], _, q, hq => ⟨hq, trivial⟩
  | true :: false :: t2, hw, q, hq =>
    ⟨hq, canRead_of_isLong t2 hw.tail.tail (μ.step0 (μ.step1 q)) (μ.isLong_step0 _)⟩
  | true :: true :: _, hw, _, _ => by
    rw [List.isChain_cons_cons] at hw
    exact absurd ⟨rfl, rfl⟩ hw.1

private lemma iterWord_getElem_fibRepVal :
    ∀ (w : List Bool) (q : Q), μ.CanRead q w →
      ∃ h : PaperLib.Nat.fibRepVal w < (μ.iterWord w.length q).length,
        (μ.iterWord w.length q)[PaperLib.Nat.fibRepVal w]'h = μ.toDFAO.evalFrom q w
  | [], q, _ => ⟨_root_.Nat.zero_lt_one, by simp [iterWord, TauCeti.DFAO.evalFrom_nil]⟩
  | false :: t, q, hcan => by
    obtain ⟨ht_lt, ht_eq⟩ := iterWord_getElem_fibRepVal t (μ.step0 q) hcan
    simp only [PaperLib.Nat.fibRepVal_false_cons, List.length_cons, TauCeti.DFAO.evalFrom_cons,
      toDFAO_step_false]
    cases h : μ.isLong q
    · simp only [iterWord, h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ht_lt, ht_eq⟩
    · simp only [iterWord, h, ↓reduceIte]
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left ht_lt, ht_eq]
  | true :: t, q, ⟨hq, hcan⟩ => by
    obtain ⟨ht_lt, ht_eq⟩ := iterWord_getElem_fibRepVal t (μ.step1 q) hcan
    have hlen0 : (μ.iterWord t.length (μ.step0 q)).length = _root_.Nat.fib (t.length + 2) := by
      rw [length_iterWord, ite_eq_left (μ.isLong_step0 q)]
    simp only [PaperLib.Nat.fibRepVal_true_cons, List.length_cons, iterWord, hq, ↓reduceIte,
      TauCeti.DFAO.evalFrom_cons, toDFAO_step_true]
    refine ⟨by rw [List.length_append, hlen0]; omega, ?_⟩
    have hge : (μ.iterWord t.length (μ.step0 q)).length ≤
        _root_.Nat.fib (t.length + 2) + PaperLib.Nat.fibRepVal t := by
      rw [hlen0]
      exact _root_.Nat.le_add_right _ _
    rw [List.getElem_append_right hge]
    have hsub : _root_.Nat.fib (t.length + 2) + PaperLib.Nat.fibRepVal t -
        (μ.iterWord t.length (μ.step0 q)).length = PaperLib.Nat.fibRepVal t := by
      rw [hlen0]
      omega
    simp_rw [hsub]
    exact ht_eq

private lemma getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h
  rfl

/-- **Cobham's DFAO–Morphism Correspondence.** For any `PhiMorphism μ` and any `n : ℕ`, running
`μ.toDFAO` on `PaperLib.Nat.fibRep n` outputs `μ.word n`. -/
theorem toDFAO_eval_fibRep (n : ℕ) : μ.toDFAO.eval (PaperLib.Nat.fibRep n) = μ.word n := by
  set w := PaperLib.Nat.fibRep n
  have hchain : w.IsChain (fun a b ↦ ¬ (a = true ∧ b = true)) := by
    rcases PaperLib.Nat.validFibWord_fibRep n with hnil | ⟨_, hch⟩
    · simp [w, hnil]
    · exact hch
  obtain ⟨hlt, heq⟩ := iterWord_getElem_fibRepVal μ w μ.start
    (canRead_of_isLong μ w hchain μ.start μ.isLong_start)
  have hval : PaperLib.Nat.fibRepVal w = n := PaperLib.Nat.fibRepVal_fibRep n
  have hiter : ((μ.morphism ^ w.length) (.of μ.start)).toList = μ.iterWord w.length μ.start :=
    toList_morphism_pow μ w.length μ.start
  have hpref := infPrefix_morphicFixedPoint μ.morphism μ.start μ.isProlongableAt w.length
  rw [hiter] at hpref
  have hn_lt : n < (μ.iterWord w.length μ.start).length := hval ▸ hlt
  have hget := congrArg (fun l ↦ l[n]?) hpref
  rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr fun h' ↦ absurd hn_lt h',
    List.getElem?_eq_getElem hn_lt, Option.some.injEq] at hget
  rw [TauCeti.DFAO.eval_eq_evalFrom]
  change μ.toDFAO.evalFrom μ.start w = μ.word n
  rw [← heq, getElem_congr_idx hval hlt, ← hget]
  rfl

/-- Any letter-to-letter coding `ρ : Q → Δ` of a finite `PhiMorphism` yields a
Fibonacci-automatic sequence `fun n ↦ ρ (μ.word n)`. -/
theorem isFibAutomatic_comp_word {Q : Type*} (μ : PhiMorphism Q) [Finite Q]
    {Δ : Type*} (ρ : Q → Δ) :
    PaperLib.Nat.IsFibAutomatic (fun n ↦ ρ (μ.word n)) := by
  have h := PaperLib.DFAO.isFibAutomatic (μ.toDFAO.mapOutput ρ)
  convert h using 1
  funext n
  simp [toDFAO_eval_fibRep]

end PhiMorphism

end FreeMonoid

/-! ### 3. Concrete Examples: Evaluation, Fibonacci Word, and Identity -/

namespace Nat

open _root_.Nat

/-- Explicit evaluation: `PaperLib.Nat.fibRep 12 = [true, false, true, false, true]`
(`8 + 3 + 1 = 12`, with `PaperLib.Nat.fibRepVal [true, false, true, false, true] = 12`). -/
theorem fibRep_twelve :
    fibRep 12 = [true, false, true, false, true] ∧
      fibRepVal [true, false, true, false, true] = 12 := by
  rw [fibRep_eq_iff]
  decide

/-- The binary Fibonacci morphism `false ↦ [false, true]`, `true ↦ [false]` realized as a
`PaperLib.FreeMonoid.PhiMorphism Bool`. -/
@[expose] def fibPhiMorphism : PaperLib.FreeMonoid.PhiMorphism Bool where
  start := false
  isLong := not
  step0 _ := false
  step1 _ := true
  isLong_start := rfl
  step0_start := rfl
  isLong_step0 _ := rfl
  isLong_step1 _ _ := rfl

private lemma iterWord_fibPhiMorphism_eq (k : ℕ) :
    fibPhiMorphism.iterWord k false = List.fibonacciWordIter k := by
  have hsub : ∀ l : List Bool,
      (l.flatMap fun b ↦ if !b then [false, true] else [false]) = List.fibonacciSubst l := by
    intro l
    rw [List.fibonacciSubst_def]
    congr 1
    ext b
    cases b <;> rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp1 : (fibPhiMorphism.morphism ^ (k + 1)) (.of false) =
        fibPhiMorphism.morphism ((fibPhiMorphism.morphism ^ k) (.of false)) :=
      Function.iterate_succ_apply' _ k _
    rw [← PaperLib.FreeMonoid.PhiMorphism.toList_morphism_pow, hp1]
    have hflat : ∀ x : _root_.FreeMonoid Bool,
        (fibPhiMorphism.morphism x).toList =
          x.toList.flatMap fun b ↦ if !b then [false, true] else [false] := by
      intro x
      induction x using _root_.FreeMonoid.inductionOn' with
      | one => rfl
      | of_mul b w ihw =>
        rw [map_mul, _root_.FreeMonoid.toList_mul, _root_.FreeMonoid.toList_of_mul,
          List.flatMap_cons, PaperLib.FreeMonoid.PhiMorphism.morphism_of, ihw]
        cases b <;> rfl
    rw [hflat, PaperLib.FreeMonoid.PhiMorphism.toList_morphism_pow, ih, hsub,
      List.fibonacciWordIter_succ]

/-- The infinite Fibonacci word `List.fibonacciWord : ℕ → Bool` coincides with `fibPhiMorphism.word`
and is therefore Fibonacci-automatic (`PaperLib.Nat.IsFibAutomatic`). -/
theorem fibonacciWord_isFibAutomatic : IsFibAutomatic List.fibonacciWord := by
  have hword : (fun n ↦ fibPhiMorphism.word n) = List.fibonacciWord := by
    funext n
    have hn_lt : n < (List.fibonacciWordIter n).length := by
      rw [List.length_fibonacciWordIter]
      induction n with
      | zero => decide
      | succ k ih =>
        have hlt : fib (k + 2) < fib (k + 1 + 2) :=
          fib_add_two_strictMono (_root_.Nat.lt_succ_self k)
        omega
    have hiter : ((fibPhiMorphism.morphism ^ n) (.of fibPhiMorphism.start)).toList =
        List.fibonacciWordIter n := by
      rw [PaperLib.FreeMonoid.PhiMorphism.toList_morphism_pow]
      exact iterWord_fibPhiMorphism_eq n
    have hpref := _root_.FreeMonoid.infPrefix_morphicFixedPoint fibPhiMorphism.morphism
      fibPhiMorphism.start fibPhiMorphism.isProlongableAt n
    rw [hiter] at hpref
    have hget := congrArg (fun l ↦ l[n]?) hpref
    rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr fun h' ↦ absurd hn_lt h',
      List.getElem?_eq_getElem hn_lt, Option.some.injEq] at hget
    rw [← List.fibonacciWord_eq_getElem hn_lt] at hget
    exact hget
  rw [← hword]
  exact fibPhiMorphism.isFibAutomatic_comp_word id

/-- The identity function `id : ℕ → ℕ` has infinite range and is therefore not
Fibonacci-automatic. -/
theorem not_isFibAutomatic_id : ¬ IsFibAutomatic (id : ℕ → ℕ) := by
  intro hid
  have hfin : (Set.range (id : ℕ → ℕ)).Finite := hid.finite_range
  rw [Set.range_id] at hfin
  exact Set.infinite_univ hfin

end Nat

end PaperLib
