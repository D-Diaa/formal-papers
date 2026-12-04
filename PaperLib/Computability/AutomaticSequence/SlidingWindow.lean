/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Computability.AutomaticSequence.ReadingDirection

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Data.Nat.Digits

/-!
# Sliding-Window Automaticity and Geometric-Progression Periodicity

This module establishes two general tools for `k`-automatic sequences on top of
`TauCeti.Computability.AutomaticSequence.ReadingDirection`:

- **Allouche–Shallit sliding-window criterion**: a finite-range sequence `U : ℕ → Δ` satisfying
  eventual radix-`r` recurrences `U (r * n + i) = f i (fun j ↦ U (n + j - a))` for `n ≥ n₀`
  and `i : Fin r` (`2 ≤ r`) is `r`-automatic.
- **Geometric-progression ultimate periodicity**: for any finite-state output automaton `M` over
  `α`, any prefix/suffix words `P, Q : List α`, and any letter `z : α`, the sequence
  `k ↦ M.output (M.eval (P ++ List.replicate k z ++ Q))` is eventually periodic; consequently,
  for any `b`-automatic sequence `u` (`2 ≤ b`), both
  `k ↦ u (Nat.ofDigits b ((P ++ List.replicate k 0 ++ Q).map Fin.val).reverse)` and
  `k ↦ u (c * b ^ k + d)` are eventually periodic.

## Main results

- `Computability.isAutomatic_of_sliding_window`, `Computability.isAutomatic_of_sliding_window_nat`:
  the Allouche–Shallit (2012) finite-range sliding-window automaticity criterion.
- `TauCeti.DFAO.eventuallyPeriodic_eval_append_replicate_append`,
  `TauCeti.IsAutomatic.eventuallyPeriodic_ofDigits_reverse`,
  `TauCeti.IsAutomatic.eventuallyPeriodic_mul_pow_add`: ultimate periodicity of finite automata
  and `b`-automatic sequences along geometric-progression patterns.

## References

- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, ISBN 978-0-521-82332-6, `doi:10.1017/cbo9780511546563`.
- J.-P. Allouche, N. Rampersad, and J. Shallit, *Periodicity, repetitions, and orbits of an
  automatic sequence*, Theoretical Computer Science (2009), `doi:10.1016/j.tcs.2009.02.006`.
- J.-P. Allouche and J. Shallit, *A variant of Hofstadter's sequence and finite automata*, Journal
  of the Australian Mathematical Society (2012), `doi:10.1017/s1446788713000074`.

## Tags

automatic sequence, sliding window, DFAO, eventual periodicity, geometric progression
-/

public section

namespace Computability

open TauCeti

/-! ### Allouche–Shallit sliding-window criterion -/

section SlidingWindow

private def windowAt {Δ : Type*} (U : ℕ → Δ) (A B n : ℕ) :
    Fin (A + B + 1) → Set.range U :=
  fun s ↦ ⟨U (n + s.val - A), Set.mem_range_self _⟩

private lemma window_step_index {r a b A B n i s : ℕ} (hr : 2 ≤ r)
    (hA : A = 2 * a) (hB : B = 2 * b + 1)
    (hn : n ≥ 3 * a) (hi : i < r) (hs : s ≤ A + B) :
    let q : ℤ := ((i : ℤ) + (s : ℤ) - (A : ℤ)) / (r : ℤ)
    let i' : ℕ := Int.toNat (((i : ℤ) + (s : ℤ) - (A : ℤ)) % (r : ℤ))
    r * n + i + s - A = r * Int.toNat ((n : ℤ) + q) + i' ∧
      i' < r ∧
      (a : ℤ) ≤ (n : ℤ) + q ∧
      -(a : ℤ) ≤ q ∧
      ∀ j : ℕ, j ≤ a + b →
        0 ≤ q + (j : ℤ) - (a : ℤ) + (A : ℤ) ∧
        q + (j : ℤ) - (a : ℤ) + (A : ℤ) ≤ (A + B : ℤ) ∧
        Int.toNat ((n : ℤ) + q) + j - a =
          n + Int.toNat (q + (j : ℤ) - (a : ℤ) + (A : ℤ)) - A := by
  have hr_pos : (0 : ℤ) < r := by omega
  let num : ℤ := (i : ℤ) + (s : ℤ) - (A : ℤ)
  let q : ℤ := num / (r : ℤ)
  let rem : ℤ := num % (r : ℤ)
  have hdiv : (r : ℤ) * q + rem = num := Int.mul_ediv_add_emod num r
  have hrem0 : 0 ≤ rem := Int.emod_nonneg num hr_pos.ne'
  have hrem_lt : rem < r := Int.emod_lt_of_pos num hr_pos
  have hq_lo : -(a : ℤ) ≤ q := by
    have hmul_a : (2 : ℤ) * a ≤ (r : ℤ) * a := by
      nlinarith [show (2 : ℤ) ≤ r by omega]
    exact Int.le_ediv_of_mul_le hr_pos (by linarith)
  have hq_hi : q ≤ (b : ℤ) + 1 := by
    have hmul_b : (2 : ℤ) * b ≤ (r : ℤ) * b := by
      nlinarith [show (2 : ℤ) ≤ r by omega]
    have hlt : num < ((b : ℤ) + 2) * (r : ℤ) := by
      nlinarith [show (2 : ℤ) ≤ r by omega]
    have hle : q < (b : ℤ) + 2 := Int.ediv_lt_of_lt_mul hr_pos hlt
    omega
  have hnq_pos : (a : ℤ) ≤ (n : ℤ) + q := by omega
  have hto_nq : (Int.toNat ((n : ℤ) + q) : ℤ) = (n : ℤ) + q :=
    Int.toNat_of_nonneg (by omega)
  have hto_rem : (Int.toNat rem : ℤ) = rem := Int.toNat_of_nonneg hrem0
  have hLHS : A ≤ r * n + i + s := by
    have hmul_n : 2 * a ≤ r * n := by nlinarith
    omega
  refine ⟨?_, (Int.toNat_lt hrem0).mpr hrem_lt, hnq_pos, hq_lo, fun j hj ↦ ?_⟩
  · rw [← Int.ofNat_inj]
    change ((r * n + i + s - A : ℕ) : ℤ) =
      ((r * Int.toNat ((n : ℤ) + q) + Int.toNat rem : ℕ) : ℤ)
    rw [Nat.cast_sub hLHS, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul, hto_nq, hto_rem]
    linarith [hdiv]
  · have hlo : 0 ≤ q + (j : ℤ) - (a : ℤ) + (A : ℤ) := by omega
    have hhi : q + (j : ℤ) - (a : ℤ) + (A : ℤ) ≤ (A + B : ℤ) := by omega
    refine ⟨hlo, hhi, ?_⟩
    have hnq_ge_a : a ≤ Int.toNat ((n : ℤ) + q) + j := by omega
    have hn_ge_A : A ≤ n + Int.toNat (q + (j : ℤ) - (a : ℤ) + (A : ℤ)) := by omega
    rw [← Int.ofNat_inj]
    change ((Int.toNat ((n : ℤ) + q) + j - a : ℕ) : ℤ) =
      ((n + Int.toNat (q + (j : ℤ) - (a : ℤ) + (A : ℤ)) - A : ℕ) : ℤ)
    rw [Nat.cast_sub hnq_ge_a, Nat.cast_sub hn_ge_A, Nat.cast_add, Nat.cast_add,
      hto_nq, Int.toNat_of_nonneg hlo]
    ring

private def windowStepArg {Δ : Type*} {U : ℕ → Δ} {a b A B : ℕ}
    (w : Fin (A + B + 1) → Set.range U) (q : ℤ) (j : Fin (a + b + 1)) : Δ :=
  let idx : ℤ := q + (j.val : ℤ) - (a : ℤ) + (A : ℤ)
  if _ : 0 ≤ idx ∧ idx ≤ (A + B : ℤ) then
    (w ⟨Int.toNat idx, by omega⟩).val
  else (w ⟨0, by omega⟩).val

private def windowStep {Δ : Type*} {r a b A B : ℕ} (U : ℕ → Δ)
    [DecidablePred (· ∈ Set.range U)]
    (f : Fin r → (Fin (a + b + 1) → Δ) → Δ)
    (i : Fin r) (w : Fin (A + B + 1) → Set.range U) (s : Fin (A + B + 1)) :
    Set.range U :=
  let num : ℤ := (i.val : ℤ) + (s.val : ℤ) - (A : ℤ)
  let q : ℤ := num / (r : ℤ)
  let rem : ℤ := num % (r : ℤ)
  if hrem : 0 ≤ rem ∧ rem < r then
    let i' : Fin r := ⟨Int.toNat rem, (Int.toNat_lt hrem.1).mpr hrem.2⟩
    let y := f i' (windowStepArg (a := a) (b := b) w q)
    if hy : y ∈ Set.range U then ⟨y, hy⟩ else w s
  else w s

private lemma windowAt_step {Δ : Type*} {r a b n₀ : ℕ} (hr : 2 ≤ r) (U : ℕ → Δ)
    [DecidablePred (· ∈ Set.range U)]
    (f : Fin r → (Fin (a + b + 1) → Δ) → Δ)
    (hrec : ∀ n ≥ n₀, ∀ i : Fin r,
      U (r * n + i.1) = f i (fun j ↦ U (n + j.1 - a)))
    {n : ℕ} (hn : n ≥ n₀ + 3 * a + 1) (i : Fin r) :
    windowAt U (2 * a) (2 * b + 1) (r * n + i.val) =
      windowStep U f i (windowAt U (2 * a) (2 * b + 1) n) := by
  ext s
  have hn_ge : n ≥ 3 * a := by omega
  rcases window_step_index hr rfl rfl hn_ge i.isLt (Nat.lt_succ_iff.mp s.isLt) with
    ⟨hmain, hi'_lt, _, hq_lo, hj_all⟩
  have hr_pos : (0 : ℤ) < r := by omega
  let num : ℤ := (i.val : ℤ) + (s.val : ℤ) - ((2 * a : ℕ) : ℤ)
  let q : ℤ := num / (r : ℤ)
  let rem : ℤ := num % (r : ℤ)
  have hrem : 0 ≤ rem ∧ rem < r :=
    ⟨Int.emod_nonneg num hr_pos.ne', Int.emod_lt_of_pos num hr_pos⟩
  have hq_lo' : -(a : ℤ) ≤ q := hq_lo
  have hnq_n0 : Int.toNat ((n : ℤ) + q) ≥ n₀ := by
    have : (n : ℤ) + q ≥ (n₀ : ℤ) := by omega
    omega
  let i' : Fin r := ⟨Int.toNat rem, hi'_lt⟩
  have harg : windowStepArg (a := a) (b := b) (windowAt U (2 * a) (2 * b + 1) n) q =
      (fun j : Fin (a + b + 1) ↦ U (Int.toNat ((n : ℤ) + q) + j.val - a)) := by
    funext j
    have hjj := hj_all j.val (Nat.lt_succ_iff.mp j.isLt)
    dsimp only [windowStepArg]
    rw [dite_eq_left ⟨hjj.1, hjj.2.1⟩]
    dsimp only [windowAt]
    rw [hjj.2.2]
  have hU_eq : U (r * n + i.val + s.val - 2 * a) =
      f i' (fun j ↦ U (Int.toNat ((n : ℤ) + q) + j.val - a)) := by
    rw [hmain, hrec _ hnq_n0 i']
  have hmem : f i' (windowStepArg (a := a) (b := b) (windowAt U (2 * a) (2 * b + 1) n) q) ∈
      Set.range U := by
    rw [harg, ← hU_eq]
    exact Set.mem_range_self _
  change (windowAt U (2 * a) (2 * b + 1) (r * n + i.val) s).val =
    (windowStep U f i (windowAt U (2 * a) (2 * b + 1) n) s).val
  dsimp only [windowStep]
  rw [dite_eq_left hrem, dite_eq_left hmem]
  change U (r * n + i.val + s.val - 2 * a) = f i' _
  rw [harg, hU_eq]

private def slidingWindowDFAO {Δ : Type*} {r : ℕ} (a b n₀ : ℕ) (U : ℕ → Δ)
    [DecidablePred (· ∈ Set.range U)]
    (f : Fin r → (Fin (a + b + 1) → Δ) → Δ) :
    DFAO (Fin r) (Fin (n₀ + 3 * a + 1) ⊕ (Fin (2 * a + (2 * b + 1) + 1) → Set.range U))
      (Fin (2 * a + (2 * b + 1) + 1) → Set.range U) where
  step q i := match q with
    | Sum.inl m =>
      let m' := r * m.val + i.val
      if h : m' < n₀ + 3 * a + 1 then Sum.inl ⟨m', h⟩
      else Sum.inr (windowAt U (2 * a) (2 * b + 1) m')
    | Sum.inr w => Sum.inr (windowStep U f i w)
  start := Sum.inl ⟨0, Nat.succ_pos _⟩
  output q := match q with
    | Sum.inl m => windowAt U (2 * a) (2 * b + 1) m.val
    | Sum.inr w => w

private lemma eval_slidingWindowDFAO {Δ : Type*} {r a b n₀ : ℕ} (hr : 2 ≤ r) (U : ℕ → Δ)
    [DecidablePred (· ∈ Set.range U)]
    (f : Fin r → (Fin (a + b + 1) → Δ) → Δ)
    (hrec : ∀ n ≥ n₀, ∀ i : Fin r,
      U (r * n + i.1) = f i (fun j ↦ U (n + j.1 - a)))
    (L : List (Fin r)) :
    let N₀ := n₀ + 3 * a + 1
    let v := Nat.ofDigits r (L.map Fin.val).reverse
    (slidingWindowDFAO a b n₀ U f).eval L =
      if hv : v < N₀ then Sum.inl ⟨v, hv⟩
      else Sum.inr (windowAt U (2 * a) (2 * b + 1) v) := by
  induction L using List.reverseRecOn with
  | nil => simp [slidingWindowDFAO]
  | append_singleton L i ih =>
    have hv_step : Nat.ofDigits r (((L ++ [i]).map Fin.val).reverse) =
        r * Nat.ofDigits r (L.map Fin.val).reverse + i.val := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        Nat.ofDigits_cons]
      ring
    rw [DFAO.eval_append_singleton, ih, hv_step]
    dsimp only
    by_cases hv : Nat.ofDigits r (L.map Fin.val).reverse < n₀ + 3 * a + 1
    · rw [dite_eq_left hv]
      rfl
    · rw [dite_eq_right hv]
      have hnotlt : ¬ r * Nat.ofDigits r (L.map Fin.val).reverse + i.val < n₀ + 3 * a + 1 := by
        have hmul : 2 * Nat.ofDigits r (L.map Fin.val).reverse ≤
            r * Nat.ofDigits r (L.map Fin.val).reverse :=
          Nat.mul_le_mul_right _ hr
        omega
      rw [dite_eq_right hnotlt]
      dsimp only [slidingWindowDFAO]
      congr 1
      exact (windowAt_step hr U f hrec (Nat.not_lt.mp hv) i).symm

/-- **Allouche–Shallit sliding-window criterion (2012)**: if `U : ℕ → Δ` has finite range,
`2 ≤ r`, and there exist `a, b, n₀ : ℕ` and functions `f i : (Fin (a + b + 1) → Δ) → Δ` such
that `U (r * n + i) = f i (fun j ↦ U (n + j - a))` for all `n ≥ n₀` and `i : Fin r`, then `U`
is `r`-automatic. -/
theorem isAutomatic_of_sliding_window {Δ : Type*} {r : ℕ} [NeZero r] (hr : 2 ≤ r) {U : ℕ → Δ}
    (hfin : (Set.range U).Finite) {a b n₀ : ℕ}
    (f : Fin r → (Fin (a + b + 1) → Δ) → Δ)
    (hrec : ∀ n ≥ n₀, ∀ i : Fin r,
      U (r * n + i.1) = f i (fun j ↦ U (n + j.1 - a))) :
    IsAutomatic r U := by
  classical
  have : Finite (Set.range U) := hfin.to_subtype
  -- Step 1: Build the finite-state MSD-first automaton tracking extended windows `W`.
  let A : ℕ := 2 * a
  let B : ℕ := 2 * b + 1
  let W : ℕ → Fin (A + B + 1) → Set.range U := windowAt U A B
  let M := slidingWindowDFAO a b n₀ U f
  -- Step 2: Reverse the reading direction to obtain `r`-automaticity of `W`.
  have hW_auto : IsAutomatic r W := by
    have hM_rev : ∀ n, W n =
        M.reverse.output (M.reverse.eval ((Nat.digits r n).map (Fin.ofNat r))) := by
      intro n
      rw [DFAO.output_eval_reverse]
      have hspec :=
        eval_slidingWindowDFAO hr U f hrec (((Nat.digits r n).map (Fin.ofNat r)).reverse)
      have hval : Nat.ofDigits r
          ((((Nat.digits r n).map (Fin.ofNat r)).reverse.map Fin.val).reverse) = n := by
        rw [List.map_reverse, List.reverse_reverse, Nat.map_val_map_ofNat_digits hr,
          Nat.ofDigits_digits]
      rw [hval] at hspec
      dsimp only at hspec
      rw [hspec]
      split_ifs <;> rfl
    have : Finite (Fin (A + B + 1) → Set.range U) := Pi.finite
    have : Finite (Fin (n₀ + 3 * a + 1) ⊕ (Fin (A + B + 1) → Set.range U)) := inferInstance
    simpa only [← hM_rev] using M.reverse.isAutomatic
  -- Step 3: Project coordinate `A` from `W` to recover `U`.
  have hproj : (fun n ↦ (W n ⟨A, by omega⟩).val) = U := by
    funext n
    simp only [W, windowAt, A, Nat.add_sub_cancel]
  rw [← hproj]
  exact hW_auto.map (fun w ↦ (w ⟨A, by omega⟩).val)

/-- `ℕ`-indexed variant of `Computability.isAutomatic_of_sliding_window` taking `∀ i < r` and a map
`f : ℕ → (Fin (a + b + 1) → Δ) → Δ`. -/
theorem isAutomatic_of_sliding_window_nat {Δ : Type*} {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {U : ℕ → Δ} (hfin : (Set.range U).Finite) {a b n₀ : ℕ}
    (f : ℕ → (Fin (a + b + 1) → Δ) → Δ)
    (hrec : ∀ n ≥ n₀, ∀ i < r,
      U (r * n + i) = f i (fun j ↦ U (n + j.1 - a))) :
    IsAutomatic r U :=
  isAutomatic_of_sliding_window hr hfin (fun i w ↦ f i.val w) fun n hn i ↦
    hrec n hn i.val i.isLt

end SlidingWindow

end Computability

/-! ### Geometric-progression ultimate periodicity -/

section GeometricPeriodicity

namespace TauCeti.DFAO

/-- For any finite-state output automaton `M`, fixed prefix and suffix words `P, Q`, and letter
`z`, the sequence `k ↦ M.output (M.eval (P ++ List.replicate k z ++ Q))` is eventually
periodic. -/
theorem eventuallyPeriodic_eval_append_replicate_append {α σ Δ : Type*} [Finite σ]
    (M : DFAO α σ Δ) (P Q : List α) (z : α) :
    ∃ N₀ p : ℕ, 0 < p ∧ ∀ k ≥ N₀,
      M.output (M.eval (P ++ List.replicate (k + p) z ++ Q)) =
        M.output (M.eval (P ++ List.replicate k z ++ Q)) := by
  let step0 : σ → σ := fun q ↦ M.step q z
  obtain ⟨k₁, k₂, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ step0^[k] (M.eval P))
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
  let p := k₂ - k₁
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hper_iter : ∀ k ≥ k₁, step0^[k + p] (M.eval P) = step0^[k] (M.eval P) := by
    intro k hk
    have hsplit : k + p = (k - k₁) + k₂ := by omega
    have hsplit2 : k = (k - k₁) + k₁ := by omega
    rw [hsplit, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, ← hsplit2]
  have heval_rep : ∀ (q : σ) (k : ℕ), M.evalFrom q (List.replicate k z) = step0^[k] q := by
    intro q k
    induction k generalizing q with
    | zero => simp only [List.replicate_zero, evalFrom_nil, Function.iterate_zero, id_eq]
    | succ k ih =>
      rw [List.replicate_succ, DFAO.evalFrom_cons, Function.iterate_succ_apply]
      exact ih (M.step q z)
  refine ⟨k₁, p, hp, fun k hk ↦ ?_⟩
  rw [DFAO.eval_eq_evalFrom, DFAO.evalFrom_append, DFAO.evalFrom_append,
    DFAO.eval_eq_evalFrom, DFAO.evalFrom_append, DFAO.evalFrom_append,
    ← DFAO.eval_eq_evalFrom, heval_rep, heval_rep, hper_iter k hk]

end TauCeti.DFAO

namespace TauCeti.IsAutomatic

private lemma ofDigits_pattern_eq {b : ℕ} [NeZero b] (P Q : List (Fin b)) (k : ℕ) :
    Nat.ofDigits b ((P ++ List.replicate k (0 : Fin b) ++ Q).map Fin.val).reverse =
      Nat.ofDigits b (P.map Fin.val).reverse * b ^ (k + Q.length) +
        Nat.ofDigits b (Q.map Fin.val).reverse := by
  rw [List.append_assoc, List.map_append, List.reverse_append, List.map_append,
    List.reverse_append, List.map_replicate, List.reverse_replicate, Fin.val_zero,
    Nat.ofDigits_append, Nat.ofDigits_append_replicate_zero, List.length_append,
    List.length_reverse, List.length_map, List.length_replicate]
  ring

/-- **Geometric-progression ultimate periodicity**: for `2 ≤ b`, any `b`-automatic sequence `u`,
and any fixed base-`b` digit words `P, Q : List (Fin b)`, the sequence
`k ↦ u (Nat.ofDigits b ((P ++ List.replicate k 0 ++ Q).map Fin.val).reverse)` is eventually
periodic. -/
theorem eventuallyPeriodic_ofDigits_reverse {Δ : Type*} {b : ℕ} [NeZero b]
    (hb : 2 ≤ b) {u : ℕ → Δ} (hu : IsAutomatic b u) (P Q : List (Fin b)) :
    ∃ N₀ p : ℕ, 0 < p ∧ ∀ k ≥ N₀,
      u (Nat.ofDigits b ((P ++ List.replicate (k + p) 0 ++ Q).map Fin.val).reverse) =
        u (Nat.ofDigits b ((P ++ List.replicate k 0 ++ Q).map Fin.val).reverse) := by
  obtain ⟨σ, _, M, hM⟩ :=
    (isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (d := b - 1) hb
      (by omega)).mp hu
  let M' : DFAO (Fin b) σ Δ := M.comap (Fin.cast (by omega))
  have hM' : ∀ w : List (Fin b),
      M'.output (M'.eval w) = u (Nat.ofDigits b (w.map Fin.val).reverse) := by
    intro w
    rw [DFAO.comap_output, DFAO.eval_comap, hM]
    congr 2
    rw [List.map_map]
    simp only [Function.comp_def, Fin.val_cast]
  obtain ⟨N₀, p, hp, hper⟩ := M'.eventuallyPeriodic_eval_append_replicate_append P Q 0
  refine ⟨N₀, p, hp, fun k hk ↦ ?_⟩
  rw [← hM' (P ++ List.replicate (k + p) 0 ++ Q), ← hM' (P ++ List.replicate k 0 ++ Q), hper k hk]

/-- For `2 ≤ b`, any `b`-automatic sequence `u`, and any constants `c, d : ℕ`, the geometric
progression sequence `k ↦ u (c * b ^ k + d)` is eventually periodic. -/
theorem eventuallyPeriodic_mul_pow_add {Δ : Type*} {b : ℕ} [NeZero b]
    (hb : 2 ≤ b) {u : ℕ → Δ} (hu : IsAutomatic b u) (c d : ℕ) :
    ∃ N₀ p : ℕ, 0 < p ∧ ∀ k ≥ N₀, u (c * b ^ (k + p) + d) = u (c * b ^ k + d) := by
  let P : List (Fin b) := ((Nat.digits b c).map (Fin.ofNat b)).reverse
  let Q : List (Fin b) := ((Nat.digits b d).map (Fin.ofNat b)).reverse
  have hP : Nat.ofDigits b (P.map Fin.val).reverse = c := by
    simp only [P, List.map_reverse, List.reverse_reverse, Nat.map_val_map_ofNat_digits hb,
      Nat.ofDigits_digits]
  have hQ : Nat.ofDigits b (Q.map Fin.val).reverse = d := by
    simp only [Q, List.map_reverse, List.reverse_reverse, Nat.map_val_map_ofNat_digits hb,
      Nat.ofDigits_digits]
  obtain ⟨N₀, p, hp, hper⟩ := hu.eventuallyPeriodic_ofDigits_reverse hb P Q
  refine ⟨N₀ + Q.length, p, hp, fun k hk ↦ ?_⟩
  have hk_ge : k - Q.length ≥ N₀ := by omega
  have hspec := hper (k - Q.length) hk_ge
  rw [ofDigits_pattern_eq, ofDigits_pattern_eq, hP, hQ] at hspec
  have heq1 : k - Q.length + p + Q.length = k + p := by omega
  have heq2 : k - Q.length + Q.length = k := by omega
  rw [heq1, heq2] at hspec
  exact hspec

end TauCeti.IsAutomatic

end GeometricPeriodicity
