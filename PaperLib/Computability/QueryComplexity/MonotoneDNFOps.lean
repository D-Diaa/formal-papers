module

public import CslibFrontier.Logics.Propositional.DNF
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual
public import PaperLib.Computability.QueryComplexity.FrequencySymmetrization

import Mathlib.Tactic.Linarith

/-!
# Monotone DNF Operations, Frequency Threshold Gadgets, and Variable Padding

This module provides constructive operations on monotone DNF formulas:
the explicit two-level $\mathrm{AND}_q \circ \mathrm{OR}_M^q$ DNF, monotone DNF composition
$g \circ h$ over arbitrary variable types (and its `Fin N` specialization), base-$B$ unary
threshold-$r$ frequency DNF gadgets over arbitrary target symbol lists (and their threshold-$3$
block specialization), and coordinate padding along `Fin.castLE` with exact approximate-degree
invariance for Boolean functions and DNFs.

## Main definitions

* `PaperLib.QueryComplexity.IsMonotoneDNF`: predicate for DNF formulas with only positive literals.
* `PaperLib.QueryComplexity.andOrDNF`: explicit monotone $q$-DNF computing
  $\mathrm{AND}_q \circ \mathrm{OR}_M^q$.
* `PaperLib.QueryComplexity.composeMonotoneDNF`: monotone DNF substitution $g \circ h$ over
  arbitrary variable types `U` and `V`.
* `PaperLib.QueryComplexity.substMonotoneDNF`: specialization of `composeMonotoneDNF` to outer
  variables `Fin N`.
* `PaperLib.QueryComplexity.freqThrDNF`: monotone $(rt)$-DNF checking whether a base-$B$ unary
  encoded tuple contains a symbol from a target list with frequency at least $r$.
* `PaperLib.QueryComplexity.blockThr3DNF`: specialization of `freqThrDNF` to threshold $3$ on a
  block of $L$ symbols.
* `PaperLib.QueryComplexity.padDNF`: variable-count padding of a DNF along `Fin.castLE`.

## Main results

* `PaperLib.QueryComplexity.eval_andOrDNF`: exact evaluation of `andOrDNF`.
* `PaperLib.QueryComplexity.eval_composeMonotoneDNF`: exact evaluation of `composeMonotoneDNF`
  (with specialization `PaperLib.QueryComplexity.eval_substMonotoneDNF`).
* `PaperLib.QueryComplexity.eval_freqThrDNF_encTuple`: exact evaluation of `freqThrDNF` on
  base-$B$ unary encoded tuples (with specialization
  `PaperLib.QueryComplexity.eval_blockThr3DNF_encTuple`).
* `PaperLib.QueryComplexity.signApproxDegree_pad`: coordinate padding along `Fin.castLE` preserves
  the approximate degree of any Boolean function (with DNF corollaries
  `PaperLib.QueryComplexity.signApproxDegree_padDNF` and
  `PaperLib.QueryComplexity.signApproxDegree_le_padDNF`).

## References

* [A. A. Sherstov, *The approximate degree of DNF and CNF formulas*, SIAM J. Comput. 54(3) (2025),
  pp. 702–774; DOI: 10.1137/23M1614536]
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString Cslib.Logic.PL

namespace PaperLib.QueryComplexity

/-! ### Monotone DNF operations -/

/-- A DNF formula is monotone when every literal occurring in every term is positive (`true`). -/
def IsMonotoneDNF {V : Type*} (φ : DNF V) : Prop :=
  ∀ t ∈ φ, ∀ l ∈ t, l.2 = true

private def allFuncs (q M : ℕ) : List (Fin q → Fin M) :=
  match q with
  | 0 => [Fin.elim0]
  | q + 1 =>
    (List.finRange M).flatMap fun j =>
      (allFuncs q M).map fun f => Fin.cons j f

private lemma length_allFuncs (q M : ℕ) : (allFuncs q M).length = M ^ q := by
  induction q with
  | zero => simp [allFuncs]
  | succ q ih =>
    simp only [allFuncs, List.length_flatMap, List.length_map, ih]
    have hconst : (List.finRange M).map (fun _ => M ^ q) = List.replicate M (M ^ q) := by
      refine List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hconst, List.sum_replicate, smul_eq_mul, pow_succ']

private lemma mem_allFuncs {q M : ℕ} (f : Fin q → Fin M) : f ∈ allFuncs q M := by
  induction q with
  | zero =>
    simp only [allFuncs, List.mem_singleton]
    funext i; exact i.elim0
  | succ q ih =>
    simp only [allFuncs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨f 0, Fin.tail f, ih (Fin.tail f), ?_⟩
    exact Fin.cons_self_tail f

/-- Explicit monotone `q`-DNF computing $\mathrm{AND}_q \circ \mathrm{OR}_M^q$ on `Fin (q * M)`. -/
def andOrDNF (q M : ℕ) : DNF (Fin (q * M)) :=
  (allFuncs q M).map fun f =>
    List.ofFn fun i : Fin q => (finProdFinEquiv (i, f i), true)

lemma isMonotoneDNF_andOrDNF (q M : ℕ) : IsMonotoneDNF (andOrDNF q M) := by
  intro t ht l hl
  simp only [andOrDNF, List.mem_map] at ht
  obtain ⟨f, _, rfl⟩ := ht
  simp only [List.mem_ofFn] at hl
  obtain ⟨i, rfl⟩ := hl
  rfl

lemma length_andOrDNF (q M : ℕ) : (andOrDNF q M).length = M ^ q := by
  simp [andOrDNF, length_allFuncs]

lemma width_andOrDNF (q M : ℕ) : ∀ t ∈ andOrDNF q M, t.length = q := by
  intro t ht
  simp only [andOrDNF, List.mem_map] at ht
  obtain ⟨f, _, rfl⟩ := ht
  simp

lemma eval_andOrDNF (q M : ℕ) (x : BitString (q * M)) :
    (andOrDNF q M).eval x =
      decide (∀ i : Fin q, ∃ j : Fin M, x (finProdFinEquiv (i, j)) = true) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hte⟩ i
    simp only [andOrDNF, List.mem_map] at ht
    obtain ⟨f, _, rfl⟩ := ht
    rw [Term.eval_eq_true_iff] at hte
    exact ⟨f i, hte (finProdFinEquiv (i, f i), true) (by simp)⟩
  · intro hall
    choose f hf using hall
    refine ⟨List.ofFn fun i : Fin q => (finProdFinEquiv (i, f i), true), ?_, ?_⟩
    · simp only [andOrDNF, List.mem_map]
      exact ⟨f, mem_allFuncs f, rfl⟩
    · rw [Term.eval_eq_true_iff]
      intro l hl
      simp only [List.mem_ofFn] at hl
      obtain ⟨i, rfl⟩ := hl
      exact hf i

private def substTerm {U V : Type*} (h : U → DNF V) : Term U → DNF V
  | [] => [[]]
  | l :: ts =>
    (h l.1).flatMap fun u => (substTerm h ts).map fun us => u ++ us

private lemma isMonotoneDNF_substTerm {U V : Type*} {h : U → DNF V}
    (hh : ∀ v, IsMonotoneDNF (h v)) (t : Term U) : IsMonotoneDNF (substTerm h t) := by
  induction t with
  | nil => intro u hu l hl; simp only [substTerm, List.mem_singleton] at hu; subst hu; cases hl
  | cons l₀ ts ih =>
    intro u hu l hl
    simp only [substTerm, List.mem_flatMap, List.mem_map] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
    rcases List.mem_append.mp hl with h1 | h2
    · exact hh l₀.1 u₁ hu₁ l h1
    · exact ih u₂ hu₂ l h2

private lemma length_substTerm_le {S_h : ℕ} {U V : Type*} {h : U → DNF V}
    (hS : ∀ v, (h v).length ≤ S_h) (t : Term U) :
    (substTerm h t).length ≤ S_h ^ t.length := by
  induction t with
  | nil => simp [substTerm]
  | cons l₀ ts ih =>
    simp only [substTerm, List.length_flatMap, List.length_map, List.length_cons, pow_succ']
    have hconst : (h l₀.1).map (fun _ => (substTerm h ts).length) =
        List.replicate (h l₀.1).length (substTerm h ts).length := by
      refine List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [hconst, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul (hS l₀.1) ih

private lemma width_substTerm_le {w_h : ℕ} {U V : Type*} {h : U → DNF V}
    (hw : ∀ v, ∀ u ∈ h v, u.length ≤ w_h) (t : Term U) :
    ∀ u ∈ substTerm h t, u.length ≤ t.length * w_h := by
  induction t with
  | nil =>
    intro u hu; simp only [substTerm, List.mem_singleton] at hu; subst hu; simp
  | cons l₀ ts ih =>
    intro u hu
    simp only [substTerm, List.mem_flatMap, List.mem_map] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
    have h1 := hw l₀.1 u₁ hu₁
    have h2 := ih u₂ hu₂
    simp only [List.length_append, List.length_cons]
    linarith

private lemma eval_substTerm {U V : Type*} (h : U → DNF V) {t : Term U}
    (ht : ∀ l ∈ t, l.2 = true) (x : V → Bool) :
    (substTerm h t).eval x = t.eval (fun v => (h v).eval x) := by
  induction t with
  | nil => simp [substTerm, DNF.eval_cons, DNF.eval_nil, Term.eval_nil]
  | cons l₀ ts ih =>
    have hl₀ : l₀.2 = true := ht l₀ (by simp)
    have hts : ∀ l ∈ ts, l.2 = true := fun l hl => ht l (by simp [hl])
    rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, Term.eval_cons, Bool.and_eq_true]
    have hlit : Literal.eval (fun v => (h v).eval x) l₀ = true ↔ (h l₀.1).eval x = true := by
      cases l₀ with
      | mk v b =>
        dsimp only at hl₀; subst hl₀
        simp [Literal.eval]
    rw [hlit, ← ih hts, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨u, hu, hue⟩
      simp only [substTerm, List.mem_flatMap, List.mem_map] at hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
      rw [Term.eval_eq_true_iff] at hue
      refine ⟨⟨u₁, hu₁, Term.eval_eq_true_iff _ _ |>.mpr fun l hl => hue l (by simp [hl])⟩,
        ⟨u₂, hu₂, Term.eval_eq_true_iff _ _ |>.mpr fun l hl => hue l (by simp [hl])⟩⟩
    · rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
      rw [Term.eval_eq_true_iff] at h1 h2
      refine ⟨u₁ ++ u₂, ?_, Term.eval_eq_true_iff _ _ |>.mpr fun l hl => ?_⟩
      · simp only [substTerm, List.mem_flatMap, List.mem_map]
        exact ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      · rcases List.mem_append.mp hl with h' | h'
        · exact h1 l h'
        · exact h2 l h'

/-- Monotone DNF substitution `g ∘ h` over arbitrary outer and inner variable types `U` and `V`. -/
def composeMonotoneDNF {U V : Type*} (g : DNF U) (h : U → DNF V) : DNF V :=
  g.flatMap (substTerm h)

lemma isMonotoneDNF_composeMonotoneDNF {U V : Type*} {g : DNF U} {h : U → DNF V}
    (hh : ∀ v, IsMonotoneDNF (h v)) : IsMonotoneDNF (composeMonotoneDNF g h) := by
  intro u hu l hl
  simp only [composeMonotoneDNF, List.mem_flatMap] at hu
  obtain ⟨t, _, hut⟩ := hu
  exact isMonotoneDNF_substTerm hh t u hut l hl

lemma length_composeMonotoneDNF_le {k S_h : ℕ} {U V : Type*} {g : DNF U} {h : U → DNF V}
    (hS1 : 1 ≤ S_h) (hg_w : ∀ t ∈ g, t.length ≤ k) (hS : ∀ v, (h v).length ≤ S_h) :
    (composeMonotoneDNF g h).length ≤ g.length * S_h ^ k := by
  simp only [composeMonotoneDNF, List.length_flatMap]
  have hle : ∀ t ∈ g, (substTerm h t).length ≤ S_h ^ k := fun t ht =>
    (length_substTerm_le hS t).trans (Nat.pow_le_pow_right hS1 (hg_w t ht))
  calc (g.map fun t => (substTerm h t).length).sum
      ≤ (g.map fun _ => S_h ^ k).sum := by
        clear hg_w
        induction g with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hle t (by simp)) (ih fun u hu => hle u (by simp [hu]))
    _ = g.length * S_h ^ k := by
        have hconst : (g.map fun _ => S_h ^ k) = List.replicate g.length (S_h ^ k) := by
          refine List.ext_getElem (by simp) fun _ _ _ => by simp
        rw [hconst, List.sum_replicate, smul_eq_mul]

lemma width_composeMonotoneDNF_le {k w_h : ℕ} {U V : Type*} {g : DNF U} {h : U → DNF V}
    (hg_w : ∀ t ∈ g, t.length ≤ k) (hw : ∀ v, ∀ u ∈ h v, u.length ≤ w_h) :
    ∀ u ∈ composeMonotoneDNF g h, u.length ≤ k * w_h := by
  intro u hu
  simp only [composeMonotoneDNF, List.mem_flatMap] at hu
  obtain ⟨t, ht, hut⟩ := hu
  exact (width_substTerm_le hw t u hut).trans (Nat.mul_le_mul_right w_h (hg_w t ht))

lemma eval_composeMonotoneDNF {U V : Type*} {g : DNF U} (hg : IsMonotoneDNF g)
    (h : U → DNF V) (x : V → Bool) :
    (composeMonotoneDNF g h).eval x = g.eval (fun v => (h v).eval x) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨u, hu, hue⟩
    simp only [composeMonotoneDNF, List.mem_flatMap] at hu
    obtain ⟨t, ht, hut⟩ := hu
    refine ⟨t, ht, ?_⟩
    rw [← eval_substTerm h (hg t ht) x, DNF.eval_eq_true_iff]
    exact ⟨u, hut, hue⟩
  · rintro ⟨t, ht, hte⟩
    rw [← eval_substTerm h (hg t ht) x, DNF.eval_eq_true_iff] at hte
    obtain ⟨u, hut, hue⟩ := hte
    exact ⟨u, List.mem_flatMap.mpr ⟨t, ht, hut⟩, hue⟩

/-- Monotone DNF substitution $g \circ (h_0, \dots, h_{N-1})$ specialized to outer variables
`Fin N`. -/
def substMonotoneDNF {N : ℕ} {V : Type*} (g : DNF (Fin N)) (h : Fin N → DNF V) : DNF V :=
  composeMonotoneDNF g h

lemma isMonotoneDNF_substMonotoneDNF {N : ℕ} {V : Type*} {g : DNF (Fin N)} {h : Fin N → DNF V}
    (hh : ∀ v, IsMonotoneDNF (h v)) : IsMonotoneDNF (substMonotoneDNF g h) :=
  isMonotoneDNF_composeMonotoneDNF hh

lemma length_substMonotoneDNF_le {N k S_h : ℕ} {V : Type*} {g : DNF (Fin N)} {h : Fin N → DNF V}
    (hS1 : 1 ≤ S_h) (hg_w : ∀ t ∈ g, t.length ≤ k) (hS : ∀ v, (h v).length ≤ S_h) :
    (substMonotoneDNF g h).length ≤ g.length * S_h ^ k :=
  length_composeMonotoneDNF_le hS1 hg_w hS

lemma width_substMonotoneDNF_le {N k w_h : ℕ} {V : Type*} {g : DNF (Fin N)} {h : Fin N → DNF V}
    (hg_w : ∀ t ∈ g, t.length ≤ k) (hw : ∀ v, ∀ u ∈ h v, u.length ≤ w_h) :
    ∀ u ∈ substMonotoneDNF g h, u.length ≤ k * w_h :=
  width_composeMonotoneDNF_le hg_w hw

lemma eval_substMonotoneDNF {N : ℕ} {V : Type*} {g : DNF (Fin N)} (hg : IsMonotoneDNF g)
    (h : Fin N → DNF V) (x : V → Bool) :
    (substMonotoneDNF g h).eval x = g.eval (fun v => (h v).eval x) :=
  eval_composeMonotoneDNF hg h x

/-! ### Base-`B` unary frequency-threshold DNFs -/

private def symTerm {B : ℕ} (hB : 1 ≤ B) (m t M : ℕ) (i : Fin m) (s : Fin M) :
    Term (Fin (m * (t * B))) :=
  List.ofFn fun j : Fin t =>
    (finProdFinEquiv (i, finProdFinEquiv (j, baseBDigit hB s.1 j.1)), true)

private lemma eval_symTerm_encTuple {B m t M : ℕ} (hB : 1 ≤ B) (hM : M + 1 ≤ B ^ t)
    (i : Fin m) (s : Fin M) (f : Fin m → Fin (M + 1)) :
    (symTerm hB m t M i s).eval (encTuple (baseBCode hB t M) f) =
      decide (f i = s.castSucc) := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, decide_eq_true_eq,
    ← baseBCode_all_digits_true_iff hB hM (f i) s.castSucc]
  constructor
  · intro hall j
    have h1 := hall (finProdFinEquiv (i, finProdFinEquiv (j, baseBDigit hB s.1 j.1)), true)
      (by simp [symTerm])
    simpa [encTuple_apply] using h1
  · intro hall l hl
    simp only [symTerm, List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    simpa [encTuple_apply] using hall j

private lemma length_flatMap_le_mul {α β : Type*} (l : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ a ∈ l, (f a).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hK a (by simp)
    have h2 := ih fun b hb => hK b (by simp [hb])
    omega

private def strictIncLists (m : ℕ) : ℕ → ℕ → List (List (Fin m))
  | 0, _ => [[]]
  | r + 1, lo =>
    ((List.finRange m).filter fun i => decide (lo ≤ i.1)).flatMap fun i =>
      (strictIncLists m r (i.1 + 1)).map fun is => i :: is

private lemma length_strictIncLists_le (m r lo : ℕ) :
    (strictIncLists m r lo).length ≤ m ^ r := by
  induction r generalizing lo with
  | zero => simp [strictIncLists]
  | succ r ih =>
    simp only [strictIncLists, pow_succ']
    refine (length_flatMap_le_mul _ _ (m ^ r) fun i _ => ?_).trans ?_
    · simp only [List.length_map]
      exact ih (i.1 + 1)
    · exact Nat.mul_le_mul_right (m ^ r) ((List.length_filter_le _ _).trans (by simp))

private lemma mem_strictIncLists_iff {m r lo : ℕ} {is : List (Fin m)} :
    is ∈ strictIncLists m r lo ↔
      is.length = r ∧ is.Pairwise (fun a b => a.1 < b.1) ∧ ∀ i ∈ is, lo ≤ i.1 := by
  induction r generalizing lo is with
  | zero =>
    cases is with
    | nil => simp [strictIncLists]
    | cons i rest => simp [strictIncLists]
  | succ r ih =>
    cases is with
    | nil =>
      simp only [strictIncLists, List.mem_flatMap, List.mem_map, List.length_nil]
      constructor
      · rintro ⟨_, _, _, _, h⟩
        cases h
      · rintro ⟨h, _, _⟩
        cases h
    | cons i rest =>
      simp only [strictIncLists, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_map, List.length_cons, Nat.add_right_cancel_iff,
        List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨i', hi', rest', hrest', hcons⟩
        injection hcons with hi_eq hrest_eq
        subst hi_eq hrest_eq
        obtain ⟨hlen, hpw, hlo⟩ := ih.mp hrest'
        refine ⟨hlen, ⟨fun j hj => ?_, hpw⟩, hi', fun j hj => ?_⟩
        · have := hlo j hj
          omega
        · have := hlo j hj
          omega
      · rintro ⟨hlen, ⟨hhead, hpw⟩, hi_lo, _⟩
        refine ⟨i, hi_lo, rest, ih.mpr ⟨hlen, hpw, fun j hj => ?_⟩, rfl⟩
        have := hhead j hj
        omega

/-- Monotone `(r * t)`-DNF on `Fin (m * (t * B))` testing, on base-`B` unary encoded tuples
`f : Fin m → Fin (M + 1)`, whether some symbol `s ∈ syms` appears at least `r` times. -/
def freqThrDNF {B : ℕ} (hB : 1 ≤ B) (m t M r : ℕ) (syms : List (Fin M)) :
    DNF (Fin (m * (t * B))) :=
  syms.flatMap fun s =>
    (strictIncLists m r 0).map fun is =>
      is.flatMap fun i => symTerm hB m t M i s

lemma isMonotoneDNF_freqThrDNF {B : ℕ} (hB : 1 ≤ B) (m t M r : ℕ) (syms : List (Fin M)) :
    IsMonotoneDNF (freqThrDNF hB m t M r syms) := by
  intro u hu l hl
  simp only [freqThrDNF, List.mem_flatMap, List.mem_map] at hu
  obtain ⟨s, _, is, _, rfl⟩ := hu
  simp only [List.mem_flatMap, symTerm, List.mem_ofFn] at hl
  obtain ⟨_, _, _, rfl⟩ := hl
  rfl

lemma width_freqThrDNF {B : ℕ} (hB : 1 ≤ B) (m t M r : ℕ) (syms : List (Fin M)) :
    ∀ u ∈ freqThrDNF hB m t M r syms, u.length = r * t := by
  intro u hu
  simp only [freqThrDNF, List.mem_flatMap, List.mem_map] at hu
  obtain ⟨s, _, is, his, rfl⟩ := hu
  have hlen : is.length = r := (mem_strictIncLists_iff.mp his).1
  simp only [List.length_flatMap, symTerm, List.length_ofFn]
  have hconst : (is.map fun _ => t) = List.replicate is.length t := by
    refine List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [hconst, List.sum_replicate, smul_eq_mul, hlen]

lemma length_freqThrDNF_le {B : ℕ} (hB : 1 ≤ B) (m t M r : ℕ) (syms : List (Fin M)) :
    (freqThrDNF hB m t M r syms).length ≤ syms.length * m ^ r := by
  simp only [freqThrDNF]
  refine length_flatMap_le_mul _ _ (m ^ r) fun s _ => ?_
  simp only [List.length_map]
  exact length_strictIncLists_le m r 0

lemma eval_freqThrDNF_encTuple {B m t M r : ℕ} (hB : 1 ≤ B) (hM : M + 1 ≤ B ^ t)
    (syms : List (Fin M)) (f : Fin m → Fin (M + 1)) :
    (freqThrDNF hB m t M r syms).eval (encTuple (baseBCode hB t M) f) =
      decide (∃ s ∈ syms, r ≤ tupleFreq f s.castSucc) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, hue⟩
    simp only [freqThrDNF, List.mem_flatMap, List.mem_map] at hu
    obtain ⟨s, hs, is, his, rfl⟩ := hu
    obtain ⟨hlen, hpw, _⟩ := mem_strictIncLists_iff.mp his
    rw [Term.eval_eq_true_iff] at hue
    have hnodup : is.Nodup := hpw.imp fun h hab => Nat.ne_of_lt h (congrArg Fin.val hab)
    refine ⟨s, hs, ?_⟩
    rw [tupleFreq_eq_card_filter]
    have hsub : is.toFinset ⊆ Finset.univ.filter (fun i : Fin m => f i = s.castSucc) := by
      intro i hi
      rw [List.mem_toFinset] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hterm : (symTerm hB m t M i s).eval (encTuple (baseBCode hB t M) f) = true := by
        rw [Term.eval_eq_true_iff]
        intro l hl
        exact hue l (List.mem_flatMap.mpr ⟨i, hi, hl⟩)
      rwa [eval_symTerm_encTuple hB hM, decide_eq_true_eq] at hterm
    have hcard : is.toFinset.card = r := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    exact hcard ▸ Finset.card_le_card hsub
  · rintro ⟨s, hs, hfreq⟩
    set A := Finset.univ.filter (fun i : Fin m => f i = s.castSucc)
    have hA : r ≤ A.card := by rwa [tupleFreq_eq_card_filter] at hfreq
    let eA : Fin A.card ↪o Fin m := A.orderEmbOfFin rfl
    let is : List (Fin m) := List.ofFn fun k : Fin r => eA ⟨k.1, Nat.lt_of_lt_of_le k.2 hA⟩
    have his : is ∈ strictIncLists m r 0 := by
      rw [mem_strictIncLists_iff]
      refine ⟨by simp [is], ?_, fun _ _ => Nat.zero_le _⟩
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have ha' : a < r := by simpa [is] using ha
      have hb' : b < r := by simpa [is] using hb
      simp only [is, List.getElem_ofFn]
      exact eA.strictMono
        (show (⟨a, Nat.lt_of_lt_of_le ha' hA⟩ : Fin A.card) <
            ⟨b, Nat.lt_of_lt_of_le hb' hA⟩ by
          simpa [Fin.lt_def] using hab)
    refine ⟨is.flatMap (fun i => symTerm hB m t M i s), ?_, ?_⟩
    · simp only [freqThrDNF, List.mem_flatMap, List.mem_map]
      exact ⟨s, hs, is, his, rfl⟩
    · rw [Term.eval_eq_true_iff]
      intro l hl
      obtain ⟨i, hi, hli⟩ := List.mem_flatMap.mp hl
      simp only [is, List.mem_ofFn] at hi
      obtain ⟨k, rfl⟩ := hi
      have hfk : f (eA ⟨k.1, Nat.lt_of_lt_of_le k.2 hA⟩) = s.castSucc :=
        (Finset.mem_filter.mp
          (Finset.orderEmbOfFin_mem A rfl ⟨k.1, Nat.lt_of_lt_of_le k.2 hA⟩)).2
      have hterm :
          (symTerm hB m t M (eA ⟨k.1, Nat.lt_of_lt_of_le k.2 hA⟩) s).eval
            (encTuple (baseBCode hB t M) f) = true := by
        rw [eval_symTerm_encTuple hB hM, decide_eq_true_eq]
        exact hfk
      exact (Term.eval_eq_true_iff _ _).mp hterm l hli

/-- Monotone $(3t)$-DNF on `Fin (W_max * (t * B))` testing, on base-`B` unary encoded tuples
`f : Fin W_max → Fin (N * L + 1)`, whether some symbol `(v, q)` in block `v` appears at least
`3` times. This specializes `freqThrDNF` to threshold `3` and block `v`. -/
def blockThr3DNF {B : ℕ} (hB : 1 ≤ B) (W_max t N L : ℕ) (v : Fin N) :
    DNF (Fin (W_max * (t * B))) :=
  freqThrDNF hB W_max t (N * L) 3 ((List.finRange L).map fun q => finProdFinEquiv (v, q))

lemma isMonotoneDNF_blockThr3DNF {B : ℕ} (hB : 1 ≤ B) (W_max t N L : ℕ) (v : Fin N) :
    IsMonotoneDNF (blockThr3DNF hB W_max t N L v) :=
  isMonotoneDNF_freqThrDNF hB W_max t (N * L) 3 _

lemma width_blockThr3DNF_le {B : ℕ} (hB : 1 ≤ B) (W_max t N L : ℕ) (v : Fin N) :
    ∀ u ∈ blockThr3DNF hB W_max t N L v, u.length ≤ 3 * t := fun u hu =>
  le_of_eq (width_freqThrDNF hB W_max t (N * L) 3 _ u hu)

lemma length_blockThr3DNF_le {B : ℕ} (hB : 1 ≤ B) (W_max t N L : ℕ) (v : Fin N) :
    (blockThr3DNF hB W_max t N L v).length ≤ L * W_max ^ 3 := by
  simpa [blockThr3DNF] using
    length_freqThrDNF_le hB W_max t (N * L) 3
      ((List.finRange L).map fun q => finProdFinEquiv (v, q))

lemma eval_blockThr3DNF_encTuple {B W_max t N L : ℕ} (hB : 1 ≤ B) (hM : N * L + 1 ≤ B ^ t)
    (v : Fin N) (f : Fin W_max → Fin (N * L + 1)) :
    (blockThr3DNF hB W_max t N L v).eval (encTuple (baseBCode hB t (N * L)) f) =
      decide (∃ q : Fin L, 3 ≤ tupleFreq f (finProdFinEquiv (v, q)).castSucc) := by
  rw [blockThr3DNF, eval_freqThrDNF_encTuple hB hM, Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, h3⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at hs
    obtain ⟨q, rfl⟩ := hs
    exact ⟨q, h3⟩
  · rintro ⟨q, h3⟩
    exact ⟨finProdFinEquiv (v, q), List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩, h3⟩

/-! ### Variable-count padding for DNFs -/

/-- Pads a DNF formula on `Fin m` to `Fin n` (`m ≤ n`) by embedding variable indices via
`Fin.castLE hle`. -/
def padDNF {m n : ℕ} (hle : m ≤ n) (φ : DNF (Fin m)) : DNF (Fin n) :=
  φ.map fun t => t.map fun l => (Fin.castLE hle l.1, l.2)

@[simp]
lemma length_padDNF {m n : ℕ} (hle : m ≤ n) (φ : DNF (Fin m)) :
    (padDNF hle φ).length = φ.length := by
  simp [padDNF]

lemma width_padDNF_le {m n k : ℕ} (hle : m ≤ n) {φ : DNF (Fin m)} (h : ∀ t ∈ φ, t.length ≤ k) :
    ∀ t ∈ padDNF hle φ, t.length ≤ k := by
  intro t ht
  simp only [padDNF, List.mem_map] at ht
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  simpa using h t₀ ht₀

@[simp]
lemma eval_padDNF {m n : ℕ} (hle : m ≤ n) (φ : DNF (Fin m)) (x : BitString n) :
    (padDNF hle φ).eval x = φ.eval (fun i => x (Fin.castLE hle i)) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hte⟩
    simp only [padDNF, List.mem_map] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    rw [Term.eval_eq_true_iff] at hte
    refine ⟨t₀, ht₀, (Term.eval_eq_true_iff _ _).mpr fun l hl => ?_⟩
    exact hte (Fin.castLE hle l.1, l.2) (List.mem_map.mpr ⟨l, hl, rfl⟩)
  · rintro ⟨t₀, ht₀, hte⟩
    rw [Term.eval_eq_true_iff] at hte
    refine ⟨t₀.map fun l => (Fin.castLE hle l.1, l.2), List.mem_map.mpr ⟨t₀, ht₀, rfl⟩,
      (Term.eval_eq_true_iff _ _).mpr fun l hl => ?_⟩
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    exact hte l₀ hl₀

/-- Padding a Boolean function with unused coordinates cannot decrease its approximate degree. -/
theorem signApproxDegree_le_pad {m n : ℕ} (hle : m ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (f : BitString m → Bool) :
    signApproxDegree ε f ≤
      signApproxDegree ε (fun x : BitString n => f (fun i => x (Fin.castLE hle i))) := by
  obtain ⟨p, hp_deg, hp_err⟩ :=
    exists_mem_lowDegree_signApproxDegree hε
      (fun x : BitString n => f (fun i => x (Fin.castLE hle i)))
  set d := signApproxDegree ε (fun x : BitString n => f (fun i => x (Fin.castLE hle i)))
  let padFalse : BitString m → BitString n := fun y j =>
    if h : j.1 < m then y ⟨j.1, h⟩ else false
  have hpad_cast : ∀ y i, padFalse y (Fin.castLE hle i) = y i := fun y i => by
    simp [padFalse, i.2]
  let q : BitString m → ℝ := fun y => p (padFalse y)
  have hq_deg : q ∈ lowDegree ℝ (Fin m) d := by
    have hlow := (mem_lowDegree_iff_fourierCoeff_eq_zero (f := p)).mp hp_deg
    have hq_exp : q = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => #S ≤ d),
        fourierCoeff p S • fun y : BitString m => chi ℝ S (padFalse y) := by
      funext y
      simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← sum_fourierCoeff_mul_chi p (padFalse y)]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
      have hgt : d < #S :=
        Nat.lt_of_not_ge (fun hleS => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleS⟩))
      rw [hlow S hgt, zero_mul]
    rw [hq_exp]
    refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
    have hS_card : #S ≤ d := (Finset.mem_filter.mp hS).2
    let S' : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => Fin.castLE hle i ∈ S)
    have hS'_card : #S' ≤ d := by
      have hsub : S'.image (Fin.castLE hle) ⊆ S := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact (Finset.mem_filter.mp hi).2
      have hinj : (S'.image (Fin.castLE hle)).card = #S' :=
        Finset.card_image_of_injective S' (Fin.castLE_injective hle)
      exact (hinj ▸ Finset.card_le_card hsub).trans hS_card
    have hchi_eq : (fun y : BitString m => chi ℝ S (padFalse y)) = chi ℝ S' := by
      funext y
      simp only [chi_eq_prod_signVal]
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun j : Fin n => j.1 < m)]
      have hhi : ∏ j ∈ S.filter (fun j : Fin n => ¬ j.1 < m), signVal (padFalse y j) = 1 :=
        Finset.prod_eq_one fun j hj => by
          simp [padFalse, (Finset.mem_filter.mp hj).2]
      rw [hhi, mul_one]
      symm
      refine Finset.prod_bij (fun i _ => Fin.castLE hle i)
        (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
        (fun _ _ _ _ h => Fin.castLE_injective hle h)
        (fun j hj => by
          have hjS := (Finset.mem_filter.mp hj).1
          have hjm := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hjS⟩,
            Fin.ext rfl⟩)
        (fun i _ => by rw [hpad_cast])
    rw [hchi_eq]
    exact lowDegree_mono hS'_card (chi_mem_lowDegree S')
  refine signApproxDegree_le_of_mem_lowDegree hq_deg fun y => ?_
  have hev : (fun i => padFalse y (Fin.castLE hle i)) = y := by
    funext i
    exact hpad_cast y i
  simpa only [q, hev] using hp_err (padFalse y)

/-- Padding a Boolean function with unused coordinates cannot increase its approximate degree. -/
theorem signApproxDegree_pad_le {m n : ℕ} (hle : m ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (f : BitString m → Bool) :
    signApproxDegree ε (fun x : BitString n => f (fun i => x (Fin.castLE hle i))) ≤
      signApproxDegree ε f := by
  obtain ⟨p, hp_deg, hp_err⟩ := exists_mem_lowDegree_signApproxDegree hε f
  set d := signApproxDegree ε f
  let q : BitString n → ℝ := fun x => p (fun i => x (Fin.castLE hle i))
  have hq_deg : q ∈ lowDegree ℝ (Fin n) d := by
    have hlow := (mem_lowDegree_iff_fourierCoeff_eq_zero (f := p)).mp hp_deg
    have hq_exp : q = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => #S ≤ d),
        fourierCoeff p S • fun x : BitString n => chi ℝ S (fun i => x (Fin.castLE hle i)) := by
      funext x
      simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← sum_fourierCoeff_mul_chi p (fun i => x (Fin.castLE hle i))]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
      have hgt : d < #S :=
        Nat.lt_of_not_ge (fun hleS => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleS⟩))
      rw [hlow S hgt, zero_mul]
    rw [hq_exp]
    refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
    have hS_card : #S ≤ d := (Finset.mem_filter.mp hS).2
    let S' : Finset (Fin n) := S.image (Fin.castLE hle)
    have hS'_card : #S' ≤ d := by
      have hinj : #S' = #S := Finset.card_image_of_injective S (Fin.castLE_injective hle)
      rw [hinj]
      exact hS_card
    have hchi_eq : (fun x : BitString n => chi ℝ S (fun i => x (Fin.castLE hle i))) =
        chi ℝ S' := by
      funext x
      simp only [chi_eq_prod_signVal, S']
      rw [Finset.prod_image (by intro a _ b _ h; exact Fin.castLE_injective hle h)]
    rw [hchi_eq]
    exact lowDegree_mono hS'_card (chi_mem_lowDegree S')
  exact signApproxDegree_le_of_mem_lowDegree hq_deg fun x =>
    hp_err (fun i => x (Fin.castLE hle i))

/-- Padding a Boolean function with unused coordinates preserves its approximate degree. -/
theorem signApproxDegree_pad {m n : ℕ} (hle : m ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (f : BitString m → Bool) :
    signApproxDegree ε (fun x : BitString n => f (fun i => x (Fin.castLE hle i))) =
      signApproxDegree ε f :=
  le_antisymm (signApproxDegree_pad_le hle hε f) (signApproxDegree_le_pad hle hε f)

/-- Padding a DNF with unused variables preserves its approximate degree. -/
theorem signApproxDegree_padDNF {m n : ℕ} (hle : m ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (φ : DNF (Fin m)) :
    signApproxDegree ε (fun x => (padDNF hle φ).eval x) =
      signApproxDegree ε (fun x => φ.eval x) := by
  have heq : (fun x : BitString n => (padDNF hle φ).eval x) =
      fun x : BitString n => φ.eval (fun i => x (Fin.castLE hle i)) := by
    funext x
    exact eval_padDNF hle φ x
  rw [heq]
  exact signApproxDegree_pad hle hε (fun x => φ.eval x)

/-- Padding a DNF with unused variables cannot decrease its approximate degree. -/
theorem signApproxDegree_le_padDNF {m n : ℕ} (hle : m ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (φ : DNF (Fin m)) :
    signApproxDegree ε (fun x => φ.eval x) ≤
      signApproxDegree ε (fun x => (padDNF hle φ).eval x) :=
  (signApproxDegree_padDNF hle hε φ).ge

end PaperLib.QueryComplexity
