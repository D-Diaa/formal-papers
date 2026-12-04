/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomKeyGraph.KeyRingLaw
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Binomial-Ratio Bounds, Edge-Probability Asymptotics, and Scaling Reduction

This module develops the combinatorial binomial-ratio estimates, asymptotic edge-probability
equivalences, and strong-admissibility truncation reduction for uniform random key graphs:

1. **Falling-factorial binomial-ratio inequalities** (`SimpleGraph.choose_sub_div_choose_bounds`,
   `SimpleGraph.choose_div_choose_le_pow`, `SimpleGraph.choose_sub_two_mul_div_choose_le_sq`,
   `SimpleGraph.one_sub_keyRingDisjointProb_bounds`): proves
   $(1 - L / (P - K))^K \le \binom{P - L}{K} / \binom{P}{K} \le (1 - L / P)^K \le e^{-K L / P}$,
   subset-containment ratio upper bound $\binom{x}{K} / \binom{P}{K} \le (x / P)^K$, negative
   correlation $\binom{P - 2K}{K} / \binom{P}{K} \le q(K, P)^2$, and the sandwich
   $1 - e^{-K^2 / P} \le 1 - q(K, P) \le K^2 / (P - K)$.
2. **Key-ring scalings and asymptotic edge-probability equivalence** (`SimpleGraph.IsKeyScaling`,
   `SimpleGraph.keyDeviationSeq`, `SimpleGraph.IsAdmissibleKeyScaling`,
   `SimpleGraph.IsStronglyAdmissibleKeyScaling`,
   `SimpleGraph.tendsto_keyRingDisjointProb_one_iff`,
   `SimpleGraph.tendsto_one_sub_keyRingDisjointProb_div`): proves $q(K_n, P_n) \to 1 \iff
   K_n^2 / P_n \to 0$ and the asymptotic equivalence $1 - q(K_n, P_n) \sim K_n^2 / P_n$.
3. **Truncation reduction to strongly admissible scalings**
   (`SimpleGraph.exists_stronglyAdmissibleKeyScaling_le`): given any admissible scaling $(K_n, P_n)$
   with $P_n \ge \sigma n$ ($\sigma > 0$) and $\alpha_n \to +\infty$, constructs an admissible
   scaling $(\tilde K_n, P_n)$ with $\tilde K_n \le K_n$, $\tilde \alpha_n \to +\infty$, and
   $\tilde \alpha_n = o(n)$.

## Main declarations

* `SimpleGraph.choose_sub_div_choose_bounds`,
  `SimpleGraph.choose_sub_div_choose_le_exp`,
  `SimpleGraph.choose_div_choose_le_pow`,
  `SimpleGraph.choose_sub_two_mul_div_choose_le_sq`.
* `SimpleGraph.one_sub_keyRingDisjointProb_bounds`.
* `SimpleGraph.IsKeyScaling`, `SimpleGraph.keyDeviationSeq`,
  `SimpleGraph.IsAdmissibleKeyScaling`, `SimpleGraph.IsStronglyAdmissibleKeyScaling`.
* `SimpleGraph.tendsto_keyRingDisjointProb_one_iff`,
  `SimpleGraph.tendsto_one_sub_keyRingDisjointProb_div`,
  `SimpleGraph.eventually_one_sub_keyRingDisjointProb_bounds`.
* `SimpleGraph.exists_stronglyAdmissibleKeyScaling_le`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace SimpleGraph

section BinomialRatios

private lemma choose_ratio_eq_prod {A B K : ℕ} (hAB : A ≤ B) (hAK : K ≤ A) :
    (A.choose K : ℝ) / (B.choose K : ℝ) =
      ∏ j ∈ Finset.range K, (((A - j : ℕ) : ℝ) / ((B - j : ℕ) : ℝ)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hkA : k ≤ A := by omega
    have hkB : k ≤ B := by omega
    have hstep : ∀ N : ℕ, k + 1 ≤ N →
        ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) =
          ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by
      intro N hN
      have h1 := Nat.descFactorial_eq_factorial_mul_choose N (k + 1)
      have h2 := Nat.descFactorial_succ N k
      have h3 := Nat.descFactorial_eq_factorial_mul_choose N k
      rw [h1, h3, Nat.factorial_succ] at h2
      have hkf : 0 < k.factorial := Nat.factorial_pos k
      have hnat : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
        nlinarith
      exact_mod_cast hnat
    have hA_eq := hstep A hAK
    have hB_eq := hstep B (hAK.trans hAB)
    have hBk_ne : (B.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkB).ne'
    have hBk1_ne : (B.choose (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (hAK.trans hAB)).ne'
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hBsub_ne : ((B - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.prod_range_succ, ← ih hkA]
    rw [div_mul_div_comm, div_eq_div_iff hBk1_ne (mul_ne_zero hBk_ne hBsub_ne)]
    calc (A.choose (k + 1) : ℝ) * ((B.choose k : ℝ) * ((B - k : ℕ) : ℝ))
        = (((k + 1 : ℕ) : ℝ) * (A.choose (k + 1) : ℝ)) *
            ((B.choose k : ℝ) * ((B - k : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
          field_simp [hk1_ne]
      _ = (((A - k : ℕ) : ℝ) * (A.choose k : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * (B.choose (k + 1) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
          rw [hA_eq, mul_comm (B.choose k : ℝ), ← hB_eq]
      _ = (A.choose k : ℝ) * ((A - k : ℕ) : ℝ) * (B.choose (k + 1) : ℝ) := by
          field_simp [hk1_ne]

/-- **Combinatorial Binomial-Ratio Sandwich**: for positive integers `K, L, P` with `K + L ≤ P`,
`(1 - L / (P - K))^K ≤ (P - L).choose K / P.choose K ≤ (1 - L / P)^K`. -/
theorem choose_sub_div_choose_bounds {K L P : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hKLP : K + L ≤ P) :
    (1 - (L : ℝ) / ((P : ℝ) - (K : ℝ))) ^ K ≤
        ((P - L).choose K : ℝ) / (P.choose K : ℝ) ∧
      ((P - L).choose K : ℝ) / (P.choose K : ℝ) ≤ (1 - (L : ℝ) / (P : ℝ)) ^ K := by
  rw [choose_ratio_eq_prod (Nat.sub_le P L) (by omega)]
  have hPK_pos : 0 < (P : ℝ) - (K : ℝ) := by
    have : (K : ℝ) < (P : ℝ) := by exact_mod_cast (show K < P by omega)
    linarith
  have hlo_nn : 0 ≤ 1 - (L : ℝ) / ((P : ℝ) - (K : ℝ)) := by
    rw [sub_nonneg, div_le_one hPK_pos]
    have : (K : ℝ) + (L : ℝ) ≤ (P : ℝ) := by exact_mod_cast hKLP
    linarith
  have hfactor : ∀ j ∈ Finset.range K,
      1 - (L : ℝ) / ((P : ℝ) - (K : ℝ)) ≤ ((P - L - j : ℕ) : ℝ) / ((P - j : ℕ) : ℝ) ∧
        ((P - L - j : ℕ) : ℝ) / ((P - j : ℕ) : ℝ) ≤ 1 - (L : ℝ) / (P : ℝ) ∧
        0 ≤ ((P - L - j : ℕ) : ℝ) / ((P - j : ℕ) : ℝ) := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have hPj_pos : 0 < (P : ℝ) - (j : ℝ) := by
      have : (j : ℝ) < (P : ℝ) := by exact_mod_cast (show j < P by omega)
      linarith
    have hrew : ((P - L - j : ℕ) : ℝ) / ((P - j : ℕ) : ℝ) =
        1 - (L : ℝ) / ((P - j : ℝ)) := by
      rw [Nat.cast_sub (by omega : j ≤ P - L), Nat.cast_sub (by omega : L ≤ P),
        Nat.cast_sub (by omega : j ≤ P)]
      field_simp [hPj_pos.ne']
      ring
    refine ⟨?_, ?_, by positivity⟩
    · rw [hrew]
      have hd : (L : ℝ) / ((P : ℝ) - (j : ℝ)) ≤ (L : ℝ) / ((P : ℝ) - (K : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) hPK_pos (by
          have : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK.le
          linarith)
      linarith
    · rw [hrew]
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd : (L : ℝ) / (P : ℝ) ≤ (L : ℝ) / ((P : ℝ) - (j : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) hPj_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
  refine ⟨?_, ?_⟩
  · calc (1 - (L : ℝ) / ((P : ℝ) - (K : ℝ))) ^ K
        = ∏ _j ∈ Finset.range K, (1 - (L : ℝ) / ((P : ℝ) - (K : ℝ))) := by simp
      _ ≤ ∏ j ∈ Finset.range K, (((P - L - j : ℕ) : ℝ) / ((P - j : ℕ) : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hlo_nn) fun j hj ↦ (hfactor j hj).1
  · calc ∏ j ∈ Finset.range K, (((P - L - j : ℕ) : ℝ) / ((P - j : ℕ) : ℝ))
        ≤ ∏ _j ∈ Finset.range K, (1 - (L : ℝ) / (P : ℝ)) :=
          Finset.prod_le_prod₀ (fun j hj ↦ (hfactor j hj).2.2) fun j hj ↦ (hfactor j hj).2.1
      _ = (1 - (L : ℝ) / (P : ℝ)) ^ K := by simp

/-- **Exponential Upper Bound on Binomial Disjointness Ratio**: for `K + L ≤ P` (`1 ≤ P`),
`(P - L).choose K / P.choose K ≤ exp (-K * (L / P))`. -/
theorem choose_sub_div_choose_le_exp {K L P : ℕ} (hP : 1 ≤ P) (hKP : K ≤ P) :
    ((P - L).choose K : ℝ) / (P.choose K : ℝ) ≤
      Real.exp (-(K : ℝ) * ((L : ℝ) / (P : ℝ))) := by
  by_cases hK0 : K = 0
  · subst hK0; simp
  by_cases hL0 : L = 0
  · subst hL0
    simp only [tsub_zero, Nat.cast_zero, zero_div, mul_zero, Real.exp_zero]
    exact div_self_le_one _
  by_cases hKLP : K + L ≤ P
  · have h1 := (choose_sub_div_choose_bounds (by omega) (by omega) hKLP).2
    have hLP_le : (L : ℝ) / (P : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (show L ≤ P by omega)) (by positivity)
    have hexp : 1 - (L : ℝ) / (P : ℝ) ≤ Real.exp (-((L : ℝ) / (P : ℝ))) := by
      linarith [Real.add_one_le_exp (-((L : ℝ) / (P : ℝ)))]
    calc ((P - L).choose K : ℝ) / (P.choose K : ℝ)
        ≤ (1 - (L : ℝ) / (P : ℝ)) ^ K := h1
      _ ≤ (Real.exp (-((L : ℝ) / (P : ℝ)))) ^ K :=
          pow_le_pow_left₀ (by linarith) hexp K
      _ = Real.exp (-(K : ℝ) * ((L : ℝ) / (P : ℝ))) := by
          rw [← Real.exp_nat_mul]; ring_nf
  · have hlt : P - L < K := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- **Subset-Containment Binomial Ratio Bound**: for `x ≤ P` (`1 ≤ P`) and any `K : ℕ`,
`x.choose K / P.choose K ≤ (x / P) ^ K`. -/
theorem choose_div_choose_le_pow {x K P : ℕ} (hP : 1 ≤ P) (hxP : x ≤ P) :
    (x.choose K : ℝ) / (P.choose K : ℝ) ≤ ((x : ℝ) / (P : ℝ)) ^ K := by
  by_cases hKx : K ≤ x
  · rw [choose_ratio_eq_prod hxP hKx]
    calc ∏ j ∈ Finset.range K, (((x - j : ℕ) : ℝ) / ((P - j : ℕ) : ℝ))
        ≤ ∏ _j ∈ Finset.range K, ((x : ℝ) / (P : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
          have hjK : j < K := Finset.mem_range.mp hj
          have hPj_pos : (0 : ℝ) < ((P - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
          rw [div_le_div_iff₀ hPj_pos hP_pos, Nat.cast_sub (by omega : j ≤ x),
            Nat.cast_sub (by omega : j ≤ P)]
          have hxR : (x : ℝ) ≤ (P : ℝ) := by exact_mod_cast hxP
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
      _ = ((x : ℝ) / (P : ℝ)) ^ K := by rw [Finset.prod_const, Finset.card_range]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hKx), Nat.cast_zero, zero_div]
    positivity

/-- **Negative-Correlation Binomial Ratio Bound**: for all `K ≤ P`,
`(P - 2 * K).choose K / P.choose K ≤ (keyRingDisjointProb K P) ^ 2`. -/
theorem choose_sub_two_mul_div_choose_le_sq {K P : ℕ} (hKP : K ≤ P) :
    ((P - 2 * K).choose K : ℝ) / (P.choose K : ℝ) ≤ (keyRingDisjointProb K P) ^ (2 : ℕ) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [keyRingDisjointProb_def]
  by_cases h3K : 3 * K ≤ P
  · have h2K : 2 * K ≤ P := by omega
    have hq_pos : 0 < ((P - K).choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hP_pos : 0 < (P.choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hKP)
    have hsplit : ((P - 2 * K).choose K : ℝ) / (P.choose K : ℝ) =
        (((P - 2 * K).choose K : ℝ) / ((P - K).choose K : ℝ)) *
          (((P - K).choose K : ℝ) / (P.choose K : ℝ)) := by
      field_simp [hq_pos.ne', hP_pos.ne']
    rw [hsplit, keyRingDisjointProb_def, sq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [choose_ratio_eq_prod (by omega : P - 2 * K ≤ P - K) (by omega : K ≤ P - 2 * K),
      choose_ratio_eq_prod (Nat.sub_le P K) (by omega : K ≤ P - K)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hjK : j < K := Finset.mem_range.mp hj
    have hd1 : (0 : ℝ) < ((P - K - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2 : (0 : ℝ) < ((P - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hd1 hd2,
      Nat.cast_sub (by omega : j ≤ P - 2 * K), Nat.cast_sub (by omega : 2 * K ≤ P),
      Nat.cast_sub (by omega : j ≤ P - K), Nat.cast_sub (by omega : K ≤ P),
      Nat.cast_sub (by omega : j ≤ P), Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
  · have hlt : P - 2 * K < K := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    positivity

private lemma one_sub_mul_le_pow_nonneg {x : ℝ} (hx1 : x ≤ 1) (K : ℕ) :
    1 - (K : ℝ) * x ≤ (1 - x) ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((k : ℝ) + 1) * x
        ≤ 1 - ((k : ℝ) + 1) * x + (k : ℝ) * x ^ (2 : ℕ) :=
          le_add_of_nonneg_right (by positivity)
      _ = (1 - (k : ℝ) * x) * (1 - x) := by ring
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1x

/-- **Edge-Probability Sandwich (`1 - q(K, P)`)**: for `1 ≤ K` and `2 * K ≤ P`,
`1 - exp (-K^2 / P) ≤ 1 - keyRingDisjointProb K P ≤ K^2 / (P - K)`. -/
theorem one_sub_keyRingDisjointProb_bounds {K P : ℕ} (hK : 1 ≤ K) (h2K : 2 * K ≤ P) :
    1 - Real.exp (-((K : ℝ) ^ (2 : ℕ) / (P : ℝ))) ≤ 1 - keyRingDisjointProb K P ∧
      1 - keyRingDisjointProb K P ≤ (K : ℝ) ^ (2 : ℕ) / ((P : ℝ) - (K : ℝ)) := by
  have hKLP : K + K ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  refine ⟨?_, ?_⟩
  · have hexp := choose_sub_div_choose_le_exp (K := K) (L := K) hP1 (by omega)
    rw [← keyRingDisjointProb_def] at hexp
    have hrew : -(K : ℝ) * ((K : ℝ) / (P : ℝ)) = -((K : ℝ) ^ (2 : ℕ) / (P : ℝ)) := by ring
    rw [hrew] at hexp
    linarith
  · have hlo := (choose_sub_div_choose_bounds hK hK hKLP).1
    rw [← keyRingDisjointProb_def] at hlo
    have hPK_pos : 0 < (P : ℝ) - (K : ℝ) := by
      have : (K : ℝ) < (P : ℝ) := by exact_mod_cast (show K < P by omega)
      linarith
    have hx1 : (K : ℝ) / ((P : ℝ) - (K : ℝ)) ≤ 1 := by
      rw [div_le_one hPK_pos]
      have : 2 * (K : ℝ) ≤ (P : ℝ) := by exact_mod_cast h2K
      linarith
    have hbern := one_sub_mul_le_pow_nonneg hx1 K
    have hrew : (K : ℝ) * ((K : ℝ) / ((P : ℝ) - (K : ℝ))) =
        (K : ℝ) ^ (2 : ℕ) / ((P : ℝ) - (K : ℝ)) := by ring
    linarith

end BinomialRatios

section ScalingsAndAsymptotics

/-- A **key-ring scaling** `(K, P)` assigns positive integers `1 ≤ K n ≤ P n` for every `n ≥ 1`. -/
def IsKeyScaling (K P : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ K n ∧ K n ≤ P n

/-- Definitional unfolding of `SimpleGraph.IsKeyScaling`. -/
theorem isKeyScaling_def (K P : ℕ → ℕ) :
    IsKeyScaling K P = ∀ n : ℕ, 1 ≤ n → 1 ≤ K n ∧ K n ≤ P n := rfl

/-- Deviation sequence `α_n = n * (K_n^2 / P_n) - log n` measuring deviation from the connectivity
threshold `(log n) / n`. -/
noncomputable def keyDeviationSeq (K P : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) - Real.log (n : ℝ)

/-- Definitional unfolding of `SimpleGraph.keyDeviationSeq`. -/
theorem keyDeviationSeq_def (K P : ℕ → ℕ) (n : ℕ) :
    keyDeviationSeq K P n =
      (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) - Real.log (n : ℝ) := rfl

/-- Fundamental scaling identity `K_n^2 / P_n = (log n + α_n) / n` for all `n ≥ 1`. -/
theorem sq_div_eq_log_add_keyDeviationSeq {K P : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) :
    (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) =
      (Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [keyDeviationSeq_def]
  field_simp [hn_ne]
  ring

/-- An **admissible key-ring scaling** satisfies `IsKeyScaling K P` and eventually `2 ≤ K n`. -/
def IsAdmissibleKeyScaling (K P : ℕ → ℕ) : Prop :=
  IsKeyScaling K P ∧ ∀ᶠ n in atTop, 2 ≤ K n

/-- Definitional unfolding of `SimpleGraph.IsAdmissibleKeyScaling`. -/
theorem isAdmissibleKeyScaling_def (K P : ℕ → ℕ) :
    IsAdmissibleKeyScaling K P = (IsKeyScaling K P ∧ ∀ᶠ n in atTop, 2 ≤ K n) := rfl

/-- A **strongly admissible key-ring scaling** is an admissible scaling whose deviation sequence
satisfies `α_n = o(n)` (`α_n / n → 0`). -/
def IsStronglyAdmissibleKeyScaling (K P : ℕ → ℕ) : Prop :=
  IsAdmissibleKeyScaling K P ∧
    Tendsto (fun n : ℕ ↦ keyDeviationSeq K P n / (n : ℝ)) atTop (nhds 0)

/-- Definitional unfolding of `SimpleGraph.IsStronglyAdmissibleKeyScaling`. -/
theorem isStronglyAdmissibleKeyScaling_def (K P : ℕ → ℕ) :
    IsStronglyAdmissibleKeyScaling K P =
      (IsAdmissibleKeyScaling K P ∧
        Tendsto (fun n : ℕ ↦ keyDeviationSeq K P n / (n : ℝ)) atTop (nhds 0)) := rfl

/-- Equivalence between `IsStronglyAdmissibleKeyScaling` and `Asymptotics.IsLittleO` (`α_n = o(n)`).
-/
theorem isStronglyAdmissibleKeyScaling_iff_isLittleO {K P : ℕ → ℕ} :
    IsStronglyAdmissibleKeyScaling K P ↔
      IsAdmissibleKeyScaling K P ∧
        (keyDeviationSeq K P =o[atTop] fun n : ℕ ↦ (n : ℝ)) := by
  rw [isStronglyAdmissibleKeyScaling_def, Asymptotics.isLittleO_iff_tendsto'
    (by filter_upwards [eventually_ge_atTop 1] with n hn h0
        exact absurd (Nat.cast_eq_zero.mp h0) (by omega))]

private lemma tendsto_log_div_self_nat :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- Under any strongly admissible scaling, `K_n^2 / P_n → 0`, `K_n / P_n → 0`, `P_n → ∞`, and
eventually `2 * K_n ≤ P_n`. -/
theorem IsStronglyAdmissibleKeyScaling.consequences {K P : ℕ → ℕ}
    (h : IsStronglyAdmissibleKeyScaling K P) :
    Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ (K n : ℝ) / (P n : ℝ)) atTop (nhds 0) ∧
      Tendsto P atTop atTop ∧
      (∀ᶠ n in atTop, 2 * K n ≤ P n) := by
  have hsq : Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) atTop (nhds 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) + keyDeviationSeq K P n / (n : ℝ))
        atTop (nhds (0 + 0)) := tendsto_log_div_self_nat.add h.2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sq_div_eq_log_add_keyDeviationSeq hn, add_div]
  have hlin : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (P n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' (by filter_upwards with n; positivity) ?_ hsq
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hK1, _⟩ := h.1.1 n hn
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hK1R : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
    nlinarith
  have hP_top : Tendsto P atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    by_cases hb0 : b = 0
    · subst hb0; exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    have hlt : ∀ᶠ n in atTop, (K n : ℝ) / (P n : ℝ) < 1 / (b : ℝ) :=
      hlin.eventually (Iio_mem_nhds (div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlt.and (eventually_ge_atTop 1))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlt_n, hn1⟩ := hN n hn
    obtain ⟨hK1, hKP⟩ := h.1.1 n hn1
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (1 : ℝ) / (P n : ℝ) < 1 / (b : ℝ) :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hK1) hP_pos.le) hlt_n
    have h2 : (b : ℝ) < (P n : ℝ) := (one_div_lt_one_div hP_pos hb_pos).mp h1
    exact le_of_lt (by exact_mod_cast h2)
  have h2K : ∀ᶠ n in atTop, 2 * K n ≤ P n := by
    filter_upwards [hlin.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hlt hn1
    obtain ⟨hK1, hKP⟩ := h.1.1 n hn1
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have : 2 * (K n : ℝ) < (P n : ℝ) := by
      have := (div_lt_iff₀ hP_pos).mp hlt; linarith
    exact le_of_lt (by exact_mod_cast this)
  exact ⟨hsq, hlin, hP_top, h2K⟩

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlo : Tendsto (fun x : ℝ ↦ (1 + x)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 + x)⁻¹) 0 := by
      refine ContinuousAt.inv₀ ?_ (by norm_num)
      exact continuousAt_const.add continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h1x : 0 < 1 + x := by linarith
    have hexp_inv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ h1x (by linarith [Real.add_one_le_exp x])
    calc (1 + x)⁻¹ = (1 - (1 + x)⁻¹) / x := by field_simp [h1x.ne', hx.ne']; ring
      _ ≤ (1 - Real.exp (-x)) / x := div_le_div_of_nonneg_right (by linarith) hx.le
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [div_le_one hx]
    linarith [Real.add_one_le_exp (-x)]

/-- **Asymptotic Equivalence of `1 - q(K_n, P_n)` and `K_n^2 / P_n`**: for any key-ring scaling
`(K, P)` with `K_n^2 / P_n → 0`, `(1 - keyRingDisjointProb (K n) (P n)) / (K_n^2 / P_n) → 1`. -/
theorem tendsto_one_sub_keyRingDisjointProb_div {K P : ℕ → ℕ} (hS : IsKeyScaling K P)
    (h0 : Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
      (1 - keyRingDisjointProb (K n) (P n)) / ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))
      atTop (nhds 1) := by
  have hlin : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (P n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' (by filter_upwards with n; positivity) ?_ h0
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hK1, _⟩ := hS n hn
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
    nlinarith
  have h2K : ∀ᶠ n in atTop, 2 * K n ≤ P n := by
    filter_upwards [hlin.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hlt hn1
    obtain ⟨hK1, hKP⟩ := hS n hn1
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have := (div_lt_iff₀ hP_pos).mp hlt
    exact le_of_lt (by exact_mod_cast (show 2 * (K n : ℝ) < (P n : ℝ) by linarith))
  have ht_nhds : Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hK1, hKP⟩ := hS n hn
    exact Set.mem_Ioi.mpr (div_pos (pow_pos (Nat.cast_pos.mpr hK1) 2)
      (Nat.cast_pos.mpr (by omega)))
  have hlo_lim : Tendsto (fun n : ℕ ↦
      (1 - Real.exp (-((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))) /
        ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) atTop (nhds 1) :=
    tendsto_one_sub_exp_neg_div.comp ht_nhds
  have hhi_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - (K n : ℝ) / (P n : ℝ))) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (K n : ℝ) / (P n : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hlin
    rw [sub_zero] at hsub
    simpa [one_div] using hsub.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [h2K, eventually_ge_atTop 1] with n h2Kn hn1
    obtain ⟨hK1, _⟩ := hS n hn1
    exact div_le_div_of_nonneg_right (one_sub_keyRingDisjointProb_bounds hK1 h2Kn).1
      (by positivity)
  · filter_upwards [h2K, eventually_ge_atTop 1] with n h2Kn hn1
    obtain ⟨hK1, hKP⟩ := hS n hn1
    have hhi := (one_sub_keyRingDisjointProb_bounds hK1 h2Kn).2
    have ht_pos : 0 < (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) :=
      div_pos (pow_pos (Nat.cast_pos.mpr hK1) 2) (Nat.cast_pos.mpr (by omega))
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hPK_pos : 0 < (P n : ℝ) - (K n : ℝ) := by
      have : 2 * (K n : ℝ) ≤ (P n : ℝ) := by exact_mod_cast h2Kn
      have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
      linarith
    calc (1 - keyRingDisjointProb (K n) (P n)) / ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))
        ≤ ((K n : ℝ) ^ (2 : ℕ) / ((P n : ℝ) - (K n : ℝ))) /
            ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) :=
          div_le_div_of_nonneg_right hhi ht_pos.le
      _ = 1 / (1 - (K n : ℝ) / (P n : ℝ)) := by
          have hK_ne : (K n : ℝ) ^ (2 : ℕ) ≠ 0 := (pow_pos (Nat.cast_pos.mpr hK1) 2).ne'
          have h1_ne : 1 - (K n : ℝ) / (P n : ℝ) ≠ 0 := by
            rw [sub_ne_zero]
            intro heq
            have := (div_eq_iff hP_pos.ne').mp heq.symm
            linarith
          field_simp [hK_ne, hP_pos.ne', hPK_pos.ne', h1_ne]

/-- **Equivalence Characterization of `q(K_n, P_n) → 1`**: for any key-ring scaling `(K, P)`,
`keyRingDisjointProb (K n) (P n) → 1 ↔ K_n^2 / P_n → 0`. -/
theorem tendsto_keyRingDisjointProb_one_iff {K P : ℕ → ℕ} (hS : IsKeyScaling K P) :
    Tendsto (fun n : ℕ ↦ keyRingDisjointProb (K n) (P n)) atTop (nhds 1) ↔
      Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) atTop (nhds 0) := by
  refine ⟨fun hq ↦ ?_, fun h0 ↦ ?_⟩
  · have hpos : ∀ᶠ n in atTop, 0 < keyRingDisjointProb (K n) (P n) :=
      hq.eventually (Ioi_mem_nhds zero_lt_one)
    have h2K : ∀ᶠ n in atTop, 2 * K n ≤ P n := by
      filter_upwards [hpos, eventually_ge_atTop 1] with n hp hn1
      exact (keyRingDisjointProb_pos_iff (hS n hn1).2).mp hp
    have hexp_one : Tendsto (fun n : ℕ ↦ Real.exp (-((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))))
        atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq tendsto_const_nhds ?_ ?_
      · filter_upwards [h2K, eventually_ge_atTop 1] with n h2Kn hn1
        have hlo := (one_sub_keyRingDisjointProb_bounds (hS n hn1).1 h2Kn).1
        linarith
      · filter_upwards with n
        have hnn : 0 ≤ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) := by positivity
        exact Real.exp_le_one_iff.mpr (by linarith)
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_one
    simp only [Function.comp_def, Real.log_exp, Real.log_one] at hlog
    simpa using hlog.neg
  · have hdiv := tendsto_one_sub_keyRingDisjointProb_div hS h0
    have hmul : Tendsto (fun n : ℕ ↦
        ((1 - keyRingDisjointProb (K n) (P n)) / ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) *
          ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) atTop (nhds (1 * 0)) := hdiv.mul h0
    rw [mul_zero] at hmul
    have h1q : Tendsto (fun n : ℕ ↦ 1 - keyRingDisjointProb (K n) (P n)) atTop (nhds 0) := by
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      obtain ⟨hK1, hKP⟩ := hS n hn1
      have ht_ne : (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) ≠ 0 :=
        (div_pos (pow_pos (Nat.cast_pos.mpr hK1) 2) (Nat.cast_pos.mpr (by omega))).ne'
      exact div_mul_cancel₀ _ ht_ne
    have hq : Tendsto (fun n : ℕ ↦ 1 - (1 - keyRingDisjointProb (K n) (P n)))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h1q
    simpa using hq

/-- **Two-Sided `(1 ± δ) * (K_n^2 / P_n)` Eventual Sandwich**: for any scaling `(K, P)` with
`K_n^2 / P_n → 0` and any `δ ∈ (0, 1)`, eventually
`(1 - δ) * (K_n^2 / P_n) ≤ 1 - keyRingDisjointProb (K n) (P n) ≤ (1 + δ) * (K_n^2 / P_n)`. -/
theorem eventually_one_sub_keyRingDisjointProb_bounds {K P : ℕ → ℕ} (hS : IsKeyScaling K P)
    (h0 : Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) atTop (nhds 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      (1 - δ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) ≤ 1 - keyRingDisjointProb (K n) (P n) ∧
        1 - keyRingDisjointProb (K n) (P n) ≤ (1 + δ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) := by
  have hdiv := tendsto_one_sub_keyRingDisjointProb_div hS h0
  have hmem : Set.Ioo (1 - δ) (1 + δ) ∈ nhds (1 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hdiv.eventually hmem, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨hK1, hKP⟩ := hS n hn1
  have ht_pos : 0 < (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) :=
    div_pos (pow_pos (Nat.cast_pos.mpr hK1) 2) (Nat.cast_pos.mpr (by omega))
  exact ⟨((lt_div_iff₀ ht_pos).mp hn.1).le, ((div_lt_iff₀ ht_pos).mp hn.2).le⟩

private lemma tendsto_min_atTop {α : Type*} {f g : α → ℝ} {l : Filter α}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ min (f x) (g x)) l atTop :=
  Filter.tendsto_atTop.mpr fun b ↦
    ((Filter.tendsto_atTop.mp hf b).and (Filter.tendsto_atTop.mp hg b)).mono fun _ ⟨h1, h2⟩ ↦
      le_min h1 h2

private lemma truncKey_admissible_and_le {K P : ℕ → ℕ}
    (hAdm : IsAdmissibleKeyScaling K P)
    (hα_top : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) :
    let αStar : ℕ → ℝ := fun n ↦ min (keyDeviationSeq K P n) (Real.log (n : ℝ))
    let KStar : ℕ → ℝ := fun n ↦ Real.sqrt ((P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)))
    let K' : ℕ → ℕ := fun n ↦ max 1 (Nat.ceil (KStar n))
    IsAdmissibleKeyScaling K' P ∧ ∀ n : ℕ, 1 ≤ n → K' n ≤ K n ∧ P n = P n := by
  intro αStar KStar K'
  have hle : ∀ n : ℕ, 1 ≤ n → K' n ≤ K n := fun n hn1 ↦ by
    obtain ⟨hK1, _⟩ := hAdm.1 n hn1
    refine max_le hK1 (Nat.ceil_le.mpr ?_)
    have ha : αStar n ≤ keyDeviationSeq K P n := min_le_left _ _
    have h1 : (Real.log (n : ℝ) + αStar n) / (n : ℝ) ≤
        (Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [← sq_div_eq_log_add_keyDeviationSeq hn1] at h1
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm := mul_le_mul_of_nonneg_left h1 hP_pos.le
    rw [mul_div_cancel₀ _ hP_pos.ne'] at hm
    exact (Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  refine ⟨⟨fun n hn1 ↦ ⟨le_max_left 1 _, (hle n hn1).trans (hAdm.1 n hn1).2⟩, ?_⟩,
    fun n hn1 ↦ ⟨hle n hn1, rfl⟩⟩
  have hαS_top : Tendsto αStar atTop atTop :=
    tendsto_min_atTop hα_top (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hP_lin, hαS_top.eventually (eventually_gt_atTop (1 / σ)),
    eventually_ge_atTop 2] with n hPn hαn hn2
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have h1_lt : 1 < σ * (Real.log (n : ℝ) + αStar n) := by
    have := mul_lt_mul_of_pos_left (show 1 / σ < Real.log (n : ℝ) + αStar n by linarith) hσ
    rwa [mul_one_div_cancel hσ.ne'] at this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_gt1 : 1 < (P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)) := by
    calc (1 : ℝ) < σ * (Real.log (n : ℝ) + αStar n) := h1_lt
      _ = (σ * (n : ℝ)) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ (P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hPn
            (div_nonneg (by linarith [div_pos zero_lt_one hσ]) hn_pos.le)
  have hKS_gt1 : 1 < KStar n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hprod_gt1
  have hceil_ge2 : 2 ≤ Nat.ceil (KStar n) := by
    by_contra hlt2
    have hle1 : Nat.ceil (KStar n) ≤ 1 := by omega
    have : KStar n ≤ (1 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle1)
    linarith
  exact le_trans hceil_ge2 (le_max_right 1 _)

/-- **Strong-Admissibility Truncation Reduction**: given an admissible scaling `(K, P)` with
`keyDeviationSeq K P → +∞` and `P_n ≥ σ * n` eventually (`σ > 0`), there exists a strongly
admissible scaling `(K', P')` such that `K' n ≤ K n` and `P' n = P n` for all `n ≥ 1`, and
`keyDeviationSeq K' P' → +∞`. -/
theorem exists_stronglyAdmissibleKeyScaling_le {K P : ℕ → ℕ}
    (hAdm : IsAdmissibleKeyScaling K P)
    (hα_top : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) :
    ∃ K' P' : ℕ → ℕ,
      IsStronglyAdmissibleKeyScaling K' P' ∧
      (∀ n : ℕ, 1 ≤ n → K' n ≤ K n ∧ P' n = P n) ∧
      Tendsto (keyDeviationSeq K' P') atTop atTop := by
  let αStar : ℕ → ℝ := fun n ↦ min (keyDeviationSeq K P n) (Real.log (n : ℝ))
  let KStar : ℕ → ℝ := fun n ↦ Real.sqrt ((P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)))
  let K' : ℕ → ℕ := fun n ↦ max 1 (Nat.ceil (KStar n))
  obtain ⟨hAdm', hle⟩ := truncKey_admissible_and_le hAdm hα_top hσ hP_lin
  have hαS_top : Tendsto αStar atTop atTop :=
    tendsto_min_atTop hα_top (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hα_ge_ev : ∀ᶠ n : ℕ in atTop, αStar n ≤ keyDeviationSeq K' P n := by
    filter_upwards [hαS_top.eventually (eventually_gt_atTop 0),
      eventually_ge_atTop 2] with n hαpos hn2
    obtain ⟨hK1, hKP⟩ := hAdm.1 n (by omega)
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hrad_nn : 0 ≤ (P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)) := by positivity
    have hKS_le : KStar n ≤ (K' n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (KStar n)))
    have hsq_ge : (P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)) ≤ (K' n : ℝ) ^ (2 : ℕ) :=
      (Real.sq_sqrt hrad_nn).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hKS_le 2)
    rw [keyDeviationSeq_def]
    have hm := mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right hP_pos).mpr hsq_ge) hn_pos.le
    have hrew : (n : ℝ) * (((P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ))) / (P n : ℝ)) =
        Real.log (n : ℝ) + αStar n := by field_simp [hP_pos.ne', hn_pos.ne']
    linarith
  refine ⟨K', P, ⟨hAdm', ?_⟩, hle, tendsto_atTop_mono' atTop hα_ge_ev hαS_top⟩
  have hαS_div : Tendsto (fun n : ℕ ↦ αStar n / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_log_div_self_nat ?_ ?_
    · filter_upwards [hαS_top.eventually (eventually_ge_atTop 0)] with n hn
      exact div_nonneg hn (Nat.cast_nonneg n)
    · filter_upwards with n
      exact div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
  have hinvP : Tendsto (fun n : ℕ ↦ 1 / (P n : ℝ)) atTop (nhds 0) := by
    have hinv_n : Tendsto (fun n : ℕ ↦ (1 / σ) * (1 / (n : ℝ))) atTop (nhds 0) := by
      simpa [one_div] using
        (tendsto_const_nhds (x := (1 / σ : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
    refine squeeze_zero' (by filter_upwards with n; positivity) ?_ hinv_n
    filter_upwards [hP_lin, eventually_ge_atTop 1] with n hPn hn1
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hσ (Nat.cast_pos.mpr hn1)) hPn
  have hupper : Tendsto (fun n : ℕ ↦
      1 / (P n : ℝ) +
        2 * Real.sqrt ((1 / (P n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) + αStar n / (n : ℝ))) +
        αStar n / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) + αStar n / (n : ℝ))
        atTop (nhds 0) := by simpa using tendsto_log_div_self_nat.add hαS_div
    have h2 : Tendsto (fun n : ℕ ↦
        (1 / (P n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) + αStar n / (n : ℝ)))
        atTop (nhds 0) := by simpa using hinvP.mul h1
    have h3 : Tendsto (fun n : ℕ ↦
        2 * Real.sqrt ((1 / (P n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) + αStar n / (n : ℝ))))
        atTop (nhds 0) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp h2
      rw [Real.sqrt_zero] at hs
      simpa using tendsto_const_nhds.mul hs
    simpa using (hinvP.add h3).add hαS_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hαS_div hupper ?_ ?_
  · filter_upwards [hα_ge_ev] with n hge
    exact div_le_div_of_nonneg_right hge (Nat.cast_nonneg n)
  · filter_upwards [hαS_top.eventually (eventually_gt_atTop 1),
      hP_lin, eventually_ge_atTop 2] with n hα1 hPn hn2
    obtain ⟨hK1, hKP⟩ := hAdm.1 n (by omega)
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hKS_pos : 0 < KStar n := Real.sqrt_pos.mpr (by positivity)
    have hK'_lt : (K' n : ℝ) ≤ KStar n + 1 := by
      rw [show K' n = Nat.ceil (KStar n) from max_eq_right (Nat.ceil_pos.mpr hKS_pos)]
      exact (Nat.ceil_lt_add_one hKS_pos.le).le
    have hrad_nn : 0 ≤ (P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)) := by positivity
    have hsq_le : (K' n : ℝ) ^ (2 : ℕ) ≤
        1 + 2 * KStar n + (P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ)) := by
      have h1 : (K' n : ℝ) ^ (2 : ℕ) ≤ (KStar n + 1) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hK'_lt 2
      have h2 := Real.sq_sqrt hrad_nn
      nlinarith
    have hKS_div : KStar n / (P n : ℝ) =
        Real.sqrt ((1 / (P n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) + αStar n / (n : ℝ))) := by
      rw [← Real.sqrt_sq hP_pos.le]
      conv_lhs => rw [show KStar n / Real.sqrt ((P n : ℝ) ^ (2 : ℕ)) =
        Real.sqrt (((P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ))) /
          ((P n : ℝ) ^ (2 : ℕ))) from (Real.sqrt_div hrad_nn _).symm]
      rw [Real.sqrt_sq hP_pos.le]
      congr 1
      field_simp [hP_pos.ne', hn_pos.ne']
    have hdiv_le : keyDeviationSeq K' P n / (n : ℝ) ≤
        1 / (P n : ℝ) + 2 * (KStar n / (P n : ℝ)) + αStar n / (n : ℝ) := by
      rw [keyDeviationSeq_def]
      have h3 := div_le_div_of_nonneg_right hsq_le hP_pos.le
      have hrew : (1 + 2 * KStar n +
          (P n : ℝ) * ((Real.log (n : ℝ) + αStar n) / (n : ℝ))) / (P n : ℝ) =
          1 / (P n : ℝ) + 2 * (KStar n / (P n : ℝ)) +
            (Real.log (n : ℝ) + αStar n) / (n : ℝ) := by field_simp [hP_pos.ne']
      rw [hrew, add_div] at h3
      have h4 : ((n : ℝ) * ((K' n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) - Real.log (n : ℝ)) / (n : ℝ) =
          (K' n : ℝ) ^ (2 : ℕ) / (P n : ℝ) - Real.log (n : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [h4]
      linarith
    rwa [hKS_div] at hdiv_le

end ScalingsAndAsymptotics

end SimpleGraph
