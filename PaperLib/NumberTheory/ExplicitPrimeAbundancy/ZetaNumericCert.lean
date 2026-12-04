/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaEulerMaclaurin
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint

/-!
# Certified Fixed-Point Numerical Euler–Maclaurin Evaluator for `riemannZeta`

This module provides a fixed-point order-10 Euler–Maclaurin evaluator (`fpS = 10^9`) for
`zetaEMMain 5 N s` backed by a kernel-reducible table checker `checkZTree` on any index range
`[1, hi)` and height bound `T` satisfying `T * (6 * fpS) ≤ 10^13`, together with verified
soundness bounds under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZTree` — balanced binary tree of precomputed
  `(n, ⌊fpS / √n⌋, round(fpS * log n))` table entries.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTableEntry`, `checkZTree` — decidable
  table-entry and tree-structure checkers.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.emTerm`, `sumZTree`, `lookupZTree` —
  fixed-point Dirichlet term evaluator, tree partial sum, and entry lookup.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.emBernFactor`, `emBernSum`, `zetaEM5Combine`,
  `zetaEM5CoreAux` — fixed-point order-10 Bernoulli correction and Euler–Maclaurin core.

## Main results

* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTableEntry_sound` — certifies `1 / √n` and
  `log n` approximations from `checkTableEntry`.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.emTerm_sound`, `sumZTree_sound`,
  `lookupZTree_sound` — parametric error bounds in terms of height `T` and table range `[lo, hi)`.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.zetaEM5CoreAux_sound` — full error bound for
  `zetaEM5CoreAux` relative to `zetaEMMain 5 N s`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford Univ. Press, 1986.
* W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton Univ.
  Press, 2011, DOI `10.1515/9781400838974`.
* A. M. Turing, "Some Calculations of the Riemann Zeta-Function", *Proc. London Math. Soc.* (3)
  **3** (1953), 99–117, DOI `10.1112/plms/s3-3.1.99`.
* A. M. Odlyzko and A. Schönhage, "Fast Algorithms for Multiple Evaluations of the Riemann Zeta
  Function", *Trans. Amer. Math. Soc.* **309** (1988), 797–809,
  DOI `10.1090/S0002-9947-1988-0961614-2`.
* D. J. Platt, "Isolating some non-trivial zeros of zeta", *Math. Comp.* **86** (2017),
  2449–2467, DOI `10.1090/mcom/3198`.
-/

open Complex

namespace PaperLib.NumberTheory.ExplicitPrimeAbundancy

public section

/-- Balanced binary tree storing precomputed `(n, ⌊fpS / √n⌋, round(fpS * log n))` tables. -/
inductive ZTree where
  /-- Leaf entry for integer `n` with fixed-point `1 / √n` and `log n`. -/
  | leaf (n invSq lg : ℕ) : ZTree
  /-- Internal node covering the half-open index range `[lo, hi)`. -/
  | node (lo hi : ℕ) (l r : ZTree) : ZTree

/-- Verify that a single `(n, invSq, lg)` table entry satisfies the required fixed-point bounds. -/
@[expose] def checkTableEntry (n invSq lg : ℕ) : Bool :=
  decide (invSq * invSq * n ≤ fpS * fpS) &&
  decide (fpS * fpS < (invSq + 1) * (invSq + 1) * n) &&
  if n == 1 then lg == 0
  else
    decide (50 ≤ lg) &&
    decide (lg + 50 ≤ 6 * fpS) &&
    decide (expPosSplit (lg - 50) < (n : ℤ) * ((fpS - 40 : ℕ) : ℤ)) &&
    decide ((n : ℤ) * ((fpS + 40 : ℕ) : ℤ) < expPosSplit (lg + 50))

/-- Recursively verify structure and table entries of a `ZTree` covering `[lo, hi)`. -/
@[expose] def checkZTree (lo hi : ℕ) : ZTree → Bool
  | .leaf n invSq lg => decide (n = lo) && decide (hi = lo + 1) && checkTableEntry n invSq lg
  | .node a b l r =>
    let mid := (lo + hi) / 2
    decide (a = lo) && decide (b = hi) && checkZTree lo mid l && checkZTree mid hi r

/-- Fixed-point approximation to `n^(-s)` at `s = sigNum/sigDen + i * (tNum/tDen)`. -/
def emTerm (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (invSq lg : ℕ) : ℤ × ℤ :=
  let mag : ℤ := if useInvSqrt then (invSq : ℤ) else expNegSplit ((sigNum * lg) / sigDen)
  strictInt mag fun m =>
  match cosSinS (((tNum * lg) / tDen : ℕ) : ℤ) with
  | (c, s) => (fpMul m c, -fpMul m s)

/-- Fixed-point approximation to `∑_{n=1}^{N-1} n^(-s)` summed over a `ZTree`. -/
def sumZTree (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (N : ℕ) : ZTree → ℤ × ℤ
  | .leaf n invSq lg =>
    if n < N then emTerm sigNum sigDen tNum tDen useInvSqrt invSq lg else (0, 0)
  | .node lo _ l r =>
    if N ≤ lo then (0, 0)
    else
      match sumZTree sigNum sigDen tNum tDen useInvSqrt N l,
            sumZTree sigNum sigDen tNum tDen useInvSqrt N r with
      | (l1, l2), (r1, r2) => (l1 + r1, l2 + r2)

/-- Look up the `(invSq, lg)` entry for `N` in a balanced `ZTree`. -/
def lookupZTree (N : ℕ) : ZTree → ℕ × ℕ
  | .leaf _ invSq lg => (invSq, lg)
  | .node lo hi l r =>
    if N < (lo + hi) / 2 then lookupZTree N l else lookupZTree N r

/-- Fixed-point approximation to `(s + m - 1) / (N * m)`. -/
def emBernFactor (sigNum sigDen tNum tDen N m : ℕ) : ℤ × ℤ :=
  ((((sigNum + (m - 1) * sigDen) * fpS) / (sigDen * N * m) : ℕ),
   (((tNum * fpS) / (tDen * N * m) : ℕ) : ℤ))

/-- Fixed-point approximation to the order-10 Euler–Maclaurin Bernoulli correction sum. -/
def emBernSum (sigNum sigDen tNum tDen N : ℕ) : ℤ × ℤ :=
  let (q1a, q1b) := emBernFactor sigNum sigDen tNum tDen N 1
  strictInt q1a fun q11 => strictInt q1b fun q12 =>
  let q2 := fpCMul (q11, q12) (emBernFactor sigNum sigDen tNum tDen N 2)
  let (q3a, q3b) := fpCMul q2 (emBernFactor sigNum sigDen tNum tDen N 3)
  strictInt q3a fun q31 => strictInt q3b fun q32 =>
  let q4 := fpCMul (q31, q32) (emBernFactor sigNum sigDen tNum tDen N 4)
  let (q5a, q5b) := fpCMul q4 (emBernFactor sigNum sigDen tNum tDen N 5)
  strictInt q5a fun q51 => strictInt q5b fun q52 =>
  let q6 := fpCMul (q51, q52) (emBernFactor sigNum sigDen tNum tDen N 6)
  let (q7a, q7b) := fpCMul q6 (emBernFactor sigNum sigDen tNum tDen N 7)
  strictInt q7a fun q71 => strictInt q7b fun q72 =>
  let q8 := fpCMul (q71, q72) (emBernFactor sigNum sigDen tNum tDen N 8)
  let (q9a, q9b) := fpCMul q8 (emBernFactor sigNum sigDen tNum tDen N 9)
  (q11 / 12 - q31 / 120 + q51 / 252 - q71 / 240 + q9a / 132,
   q12 / 12 - q32 / 120 + q52 / 252 - q72 / 240 + q9b / 132)

/-- Combine partial sum, `N`-th term, pole factor, and Bernoulli sum into `zetaEM5CoreAux`. -/
def zetaEM5Combine (N : ℕ) (sPair nPair invSm1 bernPair : ℤ × ℤ) (invSqN : ℕ) :
    (ℤ × ℤ) × ℕ :=
  match sPair, nPair with
  | (s1, s2), (n1, n2) =>
    strictInt n1 fun nms1 => strictInt n2 fun nms2 =>
    match fpCMul ((N : ℤ) * nms1, (N : ℤ) * nms2) invSm1, fpCMul (nms1, nms2) bernPair with
    | (p1, p2), (b1, b2) =>
      ((s1 + nms1 / 2 + p1 + b1, s2 + nms2 / 2 + p2 + b2), invSqN)

/-- Fixed-point order-10 Euler–Maclaurin approximation `zetaEMMain 5 N s` over a table tree `t`. -/
def zetaEM5CoreAux (t : ZTree) (sigNum sigDen tNum tDen N : ℕ) (useInvSqrt : Bool) :
    (ℤ × ℤ) × ℕ :=
  match sumZTree sigNum sigDen tNum tDen useInvSqrt N t, lookupZTree N t with
  | sPair, (invSqN, lgN) =>
    let nPair := emTerm sigNum sigDen tNum tDen useInvSqrt invSqN lgN
    let a : ℤ := ((sigNum : ℤ) - (sigDen : ℤ)) * (tDen : ℤ)
    let b : ℤ := ((tNum * sigDen : ℕ) : ℤ)
    let d : ℤ := ((sigDen * tDen : ℕ) : ℤ)
    let den : ℤ := a * a + b * b
    let invSm1 : ℤ × ℤ := ((a * d * (fpS : ℤ)) / den, (-(b * d * (fpS : ℤ))) / den)
    zetaEM5Combine N sPair nPair invSm1 (emBernSum sigNum sigDen tNum tDen N) invSqN

/-- Unfolding lemma for `emTerm`. -/
theorem emTerm_def (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (invSq lg : ℕ) :
    emTerm sigNum sigDen tNum tDen useInvSqrt invSq lg =
      let mag : ℤ := if useInvSqrt then (invSq : ℤ) else expNegSplit ((sigNum * lg) / sigDen)
      match cosSinS (((tNum * lg) / tDen : ℕ) : ℤ) with
      | (c, s) => (fpMul mag c, -fpMul mag s) := by
  simp only [emTerm, strictInt_eq]

/-- Leaf equation for `sumZTree`. -/
theorem sumZTree_leaf (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (N n invSq lg : ℕ) :
    sumZTree sigNum sigDen tNum tDen useInvSqrt N (.leaf n invSq lg) =
      if n < N then emTerm sigNum sigDen tNum tDen useInvSqrt invSq lg else (0, 0) := by
  simp only [sumZTree]

/-- Node equation for `sumZTree`. -/
theorem sumZTree_node (sigNum sigDen tNum tDen : ℕ) (useInvSqrt : Bool) (N lo hi : ℕ)
    (l r : ZTree) :
    sumZTree sigNum sigDen tNum tDen useInvSqrt N (.node lo hi l r) =
      if N ≤ lo then (0, 0)
      else
        match sumZTree sigNum sigDen tNum tDen useInvSqrt N l,
              sumZTree sigNum sigDen tNum tDen useInvSqrt N r with
        | (l1, l2), (r1, r2) => (l1 + r1, l2 + r2) := by
  simp only [sumZTree]

/-- Leaf equation for `lookupZTree`. -/
@[simp] theorem lookupZTree_leaf (N n invSq lg : ℕ) :
    lookupZTree N (.leaf n invSq lg) = (invSq, lg) := by
  simp only [lookupZTree]

/-- Node equation for `lookupZTree`. -/
theorem lookupZTree_node (N lo hi : ℕ) (l r : ZTree) :
    lookupZTree N (.node lo hi l r) =
      if N < (lo + hi) / 2 then lookupZTree N l else lookupZTree N r := by
  simp only [lookupZTree]

/-- Unfolding lemma for `emBernFactor`. -/
theorem emBernFactor_def (sigNum sigDen tNum tDen N m : ℕ) :
    emBernFactor sigNum sigDen tNum tDen N m =
      (((((sigNum + (m - 1) * sigDen) * fpS) / (sigDen * N * m) : ℕ) : ℤ),
       (((tNum * fpS) / (tDen * N * m) : ℕ) : ℤ)) := by
  simp only [emBernFactor]

/-- Unfolding lemma for `emBernSum`. -/
theorem emBernSum_def (sigNum sigDen tNum tDen N : ℕ) :
    emBernSum sigNum sigDen tNum tDen N =
      let (q1a, q1b) := emBernFactor sigNum sigDen tNum tDen N 1
      strictInt q1a fun q11 => strictInt q1b fun q12 =>
      let q2 := fpCMul (q11, q12) (emBernFactor sigNum sigDen tNum tDen N 2)
      let (q3a, q3b) := fpCMul q2 (emBernFactor sigNum sigDen tNum tDen N 3)
      strictInt q3a fun q31 => strictInt q3b fun q32 =>
      let q4 := fpCMul (q31, q32) (emBernFactor sigNum sigDen tNum tDen N 4)
      let (q5a, q5b) := fpCMul q4 (emBernFactor sigNum sigDen tNum tDen N 5)
      strictInt q5a fun q51 => strictInt q5b fun q52 =>
      let q6 := fpCMul (q51, q52) (emBernFactor sigNum sigDen tNum tDen N 6)
      let (q7a, q7b) := fpCMul q6 (emBernFactor sigNum sigDen tNum tDen N 7)
      strictInt q7a fun q71 => strictInt q7b fun q72 =>
      let q8 := fpCMul (q71, q72) (emBernFactor sigNum sigDen tNum tDen N 8)
      let (q9a, q9b) := fpCMul q8 (emBernFactor sigNum sigDen tNum tDen N 9)
      (q11 / 12 - q31 / 120 + q51 / 252 - q71 / 240 + q9a / 132,
       q12 / 12 - q32 / 120 + q52 / 252 - q72 / 240 + q9b / 132) := by
  simp only [emBernSum]

/-- Unfolding lemma for `zetaEM5Combine`. -/
theorem zetaEM5Combine_def (N : ℕ) (s1 s2 n1 n2 : ℤ) (invSm1 bernPair : ℤ × ℤ)
    (invSqN : ℕ) :
    zetaEM5Combine N (s1, s2) (n1, n2) invSm1 bernPair invSqN =
      match fpCMul ((N : ℤ) * n1, (N : ℤ) * n2) invSm1, fpCMul (n1, n2) bernPair with
      | (p1, p2), (b1, b2) =>
        ((s1 + n1 / 2 + p1 + b1, s2 + n2 / 2 + p2 + b2), invSqN) := by
  simp only [zetaEM5Combine, strictInt_eq]

/-- Unfolding lemma for `zetaEM5CoreAux`. -/
theorem zetaEM5CoreAux_def (t : ZTree) (sigNum sigDen tNum tDen N : ℕ) (useInvSqrt : Bool) :
    zetaEM5CoreAux t sigNum sigDen tNum tDen N useInvSqrt =
      match sumZTree sigNum sigDen tNum tDen useInvSqrt N t, lookupZTree N t with
      | sPair, (invSqN, lgN) =>
        let nPair := emTerm sigNum sigDen tNum tDen useInvSqrt invSqN lgN
        let a : ℤ := ((sigNum : ℤ) - (sigDen : ℤ)) * (tDen : ℤ)
        let b : ℤ := ((tNum * sigDen : ℕ) : ℤ)
        let d : ℤ := ((sigDen * tDen : ℕ) : ℤ)
        let den : ℤ := a * a + b * b
        let invSm1 : ℤ × ℤ := ((a * d * (fpS : ℤ)) / den, (-(b * d * (fpS : ℤ))) / den)
        zetaEM5Combine N sPair nPair invSm1 (emBernSum sigNum sigDen tNum tDen N) invSqN := by
  simp only [zetaEM5CoreAux]

/-! ### 1. Precomputed Table and `ZTree` Soundness -/

private lemma abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      have := Real.add_one_le_exp (-(b - a)); linarith
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    have h4 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
    nlinarith
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (by linarith)]
    linarith [hstep u v hu h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonneg (by linarith)]
    linarith [hstep v u hv h]

/-- Soundness of `checkTableEntry`: certifies `1 / √n` and `log n` approximations. -/
theorem checkTableEntry_sound {n invSq lg : ℕ} (hn : 1 ≤ n)
    (h : checkTableEntry n invSq lg = true) :
    fpVal (invSq : ℤ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (n : ℝ) ^ (-(1 / 2 : ℝ)) < fpVal ((invSq + 1 : ℕ) : ℤ) ∧
    |fpVal (lg : ℤ) - Real.log (n : ℝ)| ≤ 50 / (fpS : ℝ) ∧
    lg ≤ 6 * fpS := by
  simp only [checkTableEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hsq1, hsq2⟩, hlg⟩ := h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn_pos.le _
  have hrpow_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact Real.rpow_neg_one (n : ℝ)
  have hinv_le : fpVal (invSq : ℤ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (invSq : ℝ) ^ 2 * (n : ℝ) ≤ (fpS : ℝ) ^ 2 := by
      have : ((invSq * invSq * n : ℕ) : ℝ) ≤ ((fpS * fpS : ℕ) : ℝ) := by exact_mod_cast hsq1
      push_cast at this; linarith
    have h2 : (fpVal (invSq : ℤ)) ^ 2 ≤ ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [hrpow_sq, fpVal_def, Int.cast_natCast, div_pow, div_le_iff₀ (sq_pos_of_pos fpS_pos_real)]
      rw [← mul_le_mul_iff_left₀ hn_pos]
      calc (invSq : ℝ) ^ 2 * (n : ℝ) ≤ (fpS : ℝ) ^ 2 := h1
        _ = (n : ℝ)⁻¹ * (fpS : ℝ) ^ 2 * (n : ℝ) := by field_simp [hn_pos.ne']
    have hnn : 0 ≤ fpVal (invSq : ℤ) := by simp only [fpVal_def]; positivity
    nlinarith
  have hinv_lt : (n : ℝ) ^ (-(1 / 2 : ℝ)) < fpVal ((invSq + 1 : ℕ) : ℤ) := by
    have h1 : (fpS : ℝ) ^ 2 < ((invSq + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) := by
      have : ((fpS * fpS : ℕ) : ℝ) < (((invSq + 1) * (invSq + 1) * n : ℕ) : ℝ) := by
        exact_mod_cast hsq2
      push_cast at this ⊢; nlinarith
    have h2 : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 < (fpVal ((invSq + 1 : ℕ) : ℤ)) ^ 2 := by
      rw [hrpow_sq, fpVal_def, Int.cast_natCast, div_pow, lt_div_iff₀ (sq_pos_of_pos fpS_pos_real)]
      rw [← mul_lt_mul_iff_left₀ hn_pos]
      calc (n : ℝ)⁻¹ * (fpS : ℝ) ^ 2 * (n : ℝ) = (fpS : ℝ) ^ 2 := by field_simp [hn_pos.ne']
        _ < ((invSq + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) := h1
    have hnn : 0 ≤ fpVal ((invSq + 1 : ℕ) : ℤ) := by simp only [fpVal_def]; positivity
    nlinarith
  refine ⟨hinv_le, hinv_lt, ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hlg
    subst hlg
    refine ⟨?_, Nat.zero_le _⟩
    simp only [Nat.cast_zero, fpVal_zero, Nat.cast_one, Real.log_one, sub_self, abs_zero]
    positivity
  · simp only [beq_iff_eq, hn1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hlg
    obtain ⟨⟨⟨hlg50, hlg6S⟩, hexp_lo⟩, hexp_hi⟩ := hlg
    have hlo_err := abs_fpVal_expPosSplit_sub_le (x := lg - 50) (by omega)
    have hhi_err := abs_fpVal_expPosSplit_sub_le (x := lg + 50) hlg6S
    have hSpos := fpS_pos_real
    have hlo_lt : fpVal (expPosSplit (lg - 50)) < (n : ℝ) * (1 - 40 / (fpS : ℝ)) := by
      have h1 : (expPosSplit (lg - 50) : ℝ) < (n : ℝ) * ((fpS - 40 : ℕ) : ℝ) := by
        exact_mod_cast hexp_lo
      have hsub : ((fpS - 40 : ℕ) : ℝ) = (fpS : ℝ) - 40 := by
        have : 40 ≤ fpS := by norm_num [fpS]
        rw [Nat.cast_sub this]; norm_num
      rw [fpVal_def, div_lt_iff₀ hSpos]
      rw [hsub] at h1
      have : (n : ℝ) * (1 - 40 / (fpS : ℝ)) * (fpS : ℝ) = (n : ℝ) * ((fpS : ℝ) - 40) := by
        field_simp [hSpos.ne']
      linarith
    have hhi_gt : (n : ℝ) * (1 + 40 / (fpS : ℝ)) < fpVal (expPosSplit (lg + 50)) := by
      have h1 : (n : ℝ) * ((fpS + 40 : ℕ) : ℝ) < (expPosSplit (lg + 50) : ℝ) := by
        exact_mod_cast hexp_hi
      rw [fpVal_def, lt_div_iff₀ hSpos]
      have : (n : ℝ) * (1 + 40 / (fpS : ℝ)) * (fpS : ℝ) = (n : ℝ) * ((fpS + 40 : ℕ) : ℝ) := by
        push_cast; field_simp [hSpos.ne']
      linarith
    have hlo_exp : Real.exp (((lg - 50 : ℕ) : ℝ) / (fpS : ℝ)) < (n : ℝ) := by
      have h1 : (1 - 37 / (fpS : ℝ)) * Real.exp (((lg - 50 : ℕ) : ℝ) / (fpS : ℝ)) ≤
          fpVal (expPosSplit (lg - 50)) := by linarith [(abs_le.mp hlo_err).1]
      have h2 : (n : ℝ) * (1 - 40 / (fpS : ℝ)) < (n : ℝ) * (1 - 37 / (fpS : ℝ)) := by
        have : 37 / (fpS : ℝ) < 40 / (fpS : ℝ) := div_lt_div_of_pos_right (by norm_num) hSpos
        nlinarith
      have hc_pos : 0 < 1 - 37 / (fpS : ℝ) := by norm_num [fpS]
      nlinarith
    have hhi_exp : (n : ℝ) < Real.exp (((lg + 50 : ℕ) : ℝ) / (fpS : ℝ)) := by
      have h1 : fpVal (expPosSplit (lg + 50)) ≤
          (1 + 37 / (fpS : ℝ)) * Real.exp (((lg + 50 : ℕ) : ℝ) / (fpS : ℝ)) := by
        linarith [(abs_le.mp hhi_err).2]
      have h2 : (n : ℝ) * (1 + 37 / (fpS : ℝ)) < (n : ℝ) * (1 + 40 / (fpS : ℝ)) := by
        have : 37 / (fpS : ℝ) < 40 / (fpS : ℝ) := div_lt_div_of_pos_right (by norm_num) hSpos
        nlinarith
      have hc_pos : 0 < 1 + 37 / (fpS : ℝ) := by positivity
      nlinarith
    have hlog_gt : fpVal (lg : ℤ) - 50 / (fpS : ℝ) < Real.log (n : ℝ) := by
      have h1 := (Real.lt_log_iff_exp_lt hn_pos).mpr hlo_exp
      have h2 : (((lg - 50 : ℕ) : ℝ) / (fpS : ℝ)) = fpVal (lg : ℤ) - 50 / (fpS : ℝ) := by
        rw [Nat.cast_sub hlg50]
        simp only [fpVal_def, Int.cast_natCast, Nat.cast_ofNat, sub_div]
      linarith
    have hlog_lt : Real.log (n : ℝ) < fpVal (lg : ℤ) + 50 / (fpS : ℝ) := by
      have h1 := (Real.log_lt_iff_lt_exp hn_pos).mpr hhi_exp
      have h2 : (((lg + 50 : ℕ) : ℝ) / (fpS : ℝ)) = fpVal (lg : ℤ) + 50 / (fpS : ℝ) := by
        push_cast; simp only [fpVal_def, Int.cast_natCast, add_div]
      linarith
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by omega⟩

/-- Soundness of `emTerm`: approximates `n^(-s)` to within `(51 * T + 2700) / fpS`. -/
theorem emTerm_sound {n invSq lg sigNum sigDen tNum tDen : ℕ} {useInvSqrt : Bool} {T : ℝ}
    (hn : 1 ≤ n) (htab : checkTableEntry n invSq lg = true)
    (hσd : 0 < sigDen) (hσ_lo : sigDen ≤ 2 * sigNum) (hσ_hi : sigNum ≤ 2 * sigDen)
    (htd : 0 < tDen) (ht_hi : (tNum : ℝ) / (tDen : ℝ) ≤ T)
    (hT : T * (6 * (fpS : ℝ)) ≤ (10 ^ 13 : ℝ))
    (hsqrt : useInvSqrt = true → 2 * sigNum = sigDen) :
    ‖fpCVal (emTerm sigNum sigDen tNum tDen useInvSqrt invSq lg) -
      (n : ℂ) ^ (-((((sigNum : ℝ) / (sigDen : ℝ)) : ℂ) +
        (((tNum : ℝ) / (tDen : ℝ)) : ℂ) * I))‖ ≤ (51 * T + 2700) / (fpS : ℝ) := by
  obtain ⟨hinv_le, hinv_lt, hlg_err, hlg_le⟩ := checkTableEntry_sound hn htab
  set σ : ℝ := (sigNum : ℝ) / (sigDen : ℝ)
  set t : ℝ := (tNum : ℝ) / (tDen : ℝ)
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hσd_pos : (0 : ℝ) < (sigDen : ℝ) := by exact_mod_cast hσd
  have htd_pos : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htd
  have hσ_ge : (1 / 2 : ℝ) ≤ σ := by
    simp only [σ, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hσd_pos]
    have : (sigDen : ℝ) ≤ 2 * (sigNum : ℝ) := by exact_mod_cast hσ_lo
    linarith
  have hσ_le : σ ≤ 2 := by
    simp only [σ, div_le_iff₀ hσd_pos]
    have : (sigNum : ℝ) ≤ 2 * (sigDen : ℝ) := by exact_mod_cast hσ_hi
    linarith
  have ht_nn : 0 ≤ t := by positivity
  have hT_nn : 0 ≤ T := ht_nn.trans ht_hi
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hcpow : (n : ℂ) ^ (-s) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) := by
    have hnC : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    rw [hnC, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
      ← Complex.ofReal_log hn_pos.le, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; simp only [s]; push_cast; ring
  simp only [emTerm, strictInt_eq]
  set mag : ℤ := if useInvSqrt then (invSq : ℤ) else expNegSplit ((sigNum * lg) / sigDen)
  set ang : ℕ := (tNum * lg) / tDen
  rcases hcs : cosSinS (ang : ℤ) with ⟨c, sn⟩
  -- 1. Magnitude bound: |fpVal mag - n^(-σ)| ≤ 126 / fpS and |fpVal mag| ≤ 101 / 100
  have hmag_err : |fpVal mag - (n : ℝ) ^ (-σ)| ≤ 126 / (fpS : ℝ) := by
    by_cases hu : useInvSqrt = true
    · simp only [mag, hu, ↓reduceIte]
      have hσ_eq : σ = 1 / 2 := by
        have h2 := hsqrt hu
        have h2R : 2 * (sigNum : ℝ) = (sigDen : ℝ) := by exact_mod_cast h2
        simp only [σ]; field_simp [hσd_pos.ne']; linarith
      rw [hσ_eq]
      have h1 : fpVal ((invSq + 1 : ℕ) : ℤ) = fpVal (invSq : ℤ) + 1 / (fpS : ℝ) := by
        simp only [fpVal_def]; push_cast; ring
      have hle1 : |fpVal (invSq : ℤ) - (n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ 1 / (fpS : ℝ) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact hle1.trans (div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le)
    · have huf : useInvSqrt = false := Bool.eq_false_iff.mpr hu
      simp only [mag, huf, Bool.false_eq_true, ↓reduceIte]
      set x : ℕ := (sigNum * lg) / sigDen
      have hexp_err := abs_fpVal_expNegSplit_sub_le x
      have hx_diff : |(x : ℝ) / (fpS : ℝ) - σ * Real.log (n : ℝ)| ≤ 101 / (fpS : ℝ) := by
        have hnd := abs_natDiv_sub_le (sigNum * lg) hσd
        have hsplit : (x : ℝ) / (fpS : ℝ) - σ * Real.log (n : ℝ) =
            (((x : ℝ) - ((sigNum * lg : ℕ) : ℝ) / (sigDen : ℝ)) / (fpS : ℝ)) +
              σ * (fpVal (lg : ℤ) - Real.log (n : ℝ)) := by
          simp only [σ, fpVal_def, Int.cast_natCast, Nat.cast_mul]; ring
        rw [hsplit]
        have ht := abs_add_le
          (((x : ℝ) - ((sigNum * lg : ℕ) : ℝ) / (sigDen : ℝ)) / (fpS : ℝ))
          (σ * (fpVal (lg : ℤ) - Real.log (n : ℝ)))
        rw [abs_div, abs_of_pos fpS_pos_real, abs_mul, abs_of_nonneg (by linarith : 0 ≤ σ)] at ht
        have h1 : |(x : ℝ) - ((sigNum * lg : ℕ) : ℝ) / (sigDen : ℝ)| / (fpS : ℝ) ≤
            1 / (fpS : ℝ) := div_le_div_of_nonneg_right hnd fpS_pos_real.le
        have h2 : σ * |fpVal (lg : ℤ) - Real.log (n : ℝ)| ≤ 2 * (50 / (fpS : ℝ)) :=
          mul_le_mul hσ_le hlg_err (abs_nonneg _) (by norm_num)
        have h101 : 1 / (fpS : ℝ) + 2 * (50 / (fpS : ℝ)) = 101 / (fpS : ℝ) := by ring
        linarith
      have hrpow_eq : (n : ℝ) ^ (-σ) = Real.exp (-(σ * Real.log (n : ℝ))) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      rw [hrpow_eq]
      have hlip := (abs_exp_neg_sub_le (by positivity : 0 ≤ (x : ℝ) / (fpS : ℝ))
        (by positivity : 0 ≤ σ * Real.log (n : ℝ))).trans hx_diff
      have htri := abs_sub_le (fpVal (expNegSplit x)) (Real.exp (-((x : ℝ) / (fpS : ℝ))))
        (Real.exp (-(σ * Real.log (n : ℝ))))
      have h126 : 25 / (fpS : ℝ) + 101 / (fpS : ℝ) = 126 / (fpS : ℝ) := by ring
      linarith
  have hrpow_le1 : (n : ℝ) ^ (-σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have hmag_le : |fpVal mag| ≤ 1 + 126 / (fpS : ℝ) := by
    have h := abs_sub_abs_le_abs_sub (fpVal mag) ((n : ℝ) ^ (-σ))
    rw [abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h
    linarith
  -- 2. Phase bound: ‖fpCVal (c, -sn) - exp(-i t log n)‖ ≤ (50 * T + 2501) / fpS
  have hang_le : (ang : ℤ) ≤ (10 ^ 13 : ℤ) := by
    have hang_mul : (ang : ℝ) * (tDen : ℝ) ≤ (tNum : ℝ) * (lg : ℝ) := by
      have hnat : ang * tDen ≤ tNum * lg := Nat.div_mul_le_self (tNum * lg) tDen
      exact_mod_cast hnat
    have hang_le_t : (ang : ℝ) ≤ t * (lg : ℝ) := by
      rw [show t * (lg : ℝ) = ((tNum : ℝ) * (lg : ℝ)) / (tDen : ℝ) by simp only [t]; ring]
      exact (le_div_iff₀ htd_pos).mpr hang_mul
    have hlgR : (lg : ℝ) ≤ 6 * (fpS : ℝ) := by exact_mod_cast hlg_le
    have hang_leR : (ang : ℝ) ≤ (10 ^ 13 : ℝ) := calc
      (ang : ℝ) ≤ t * (lg : ℝ) := hang_le_t
      _ ≤ T * (6 * (fpS : ℝ)) := mul_le_mul ht_hi hlgR (Nat.cast_nonneg _) hT_nn
      _ ≤ (10 ^ 13 : ℝ) := hT
    have hang_leZ : ((ang : ℤ) : ℝ) ≤ ((10 ^ 13 : ℤ) : ℝ) := by
      simp only [Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
      exact hang_leR
    exact_mod_cast hang_leZ
  have hcs_err := cosSinS_sound (a := (ang : ℤ))
    (le_trans (by norm_num) (Int.natCast_nonneg ang)) hang_le
  rw [hcs] at hcs_err
  have hconj_err : ‖fpCVal (c, -sn) - Complex.exp ((-(fpVal (ang : ℤ)) : ℝ) * I)‖ ≤
      2500 / (fpS : ℝ) := by
    have h1 : fpCVal (c, -sn) = starRingEnd ℂ (fpCVal (c, sn)) := by
      apply Complex.ext <;> simp [fpCVal_def]
    have h2 : Complex.exp ((-(fpVal (ang : ℤ)) : ℝ) * I) =
        starRingEnd ℂ (Complex.exp ((fpVal (ang : ℤ) : ℂ) * I)) := by
      rw [← Complex.exp_conj]; congr 1; simp
    rw [h1, h2, ← map_sub, Complex.norm_conj]
    exact hcs_err
  have hang_diff : |(-(fpVal (ang : ℤ))) - (-(t * Real.log (n : ℝ)))| ≤
      (50 * T + 1) / (fpS : ℝ) := by
    rw [show -(fpVal (ang : ℤ)) - -(t * Real.log (n : ℝ)) =
        -(fpVal (ang : ℤ) - t * Real.log (n : ℝ)) by ring, abs_neg]
    have hnd := abs_natDiv_sub_le (tNum * lg) htd
    have hsplit : fpVal (ang : ℤ) - t * Real.log (n : ℝ) =
        (((ang : ℝ) - ((tNum * lg : ℕ) : ℝ) / (tDen : ℝ)) / (fpS : ℝ)) +
          t * (fpVal (lg : ℤ) - Real.log (n : ℝ)) := by
      simp only [t, fpVal_def, Int.cast_natCast, Nat.cast_mul]; ring
    rw [hsplit]
    have ht := abs_add_le
      (((ang : ℝ) - ((tNum * lg : ℕ) : ℝ) / (tDen : ℝ)) / (fpS : ℝ))
      (t * (fpVal (lg : ℤ) - Real.log (n : ℝ)))
    rw [abs_div, abs_of_pos fpS_pos_real, abs_mul, abs_of_nonneg ht_nn] at ht
    have h1 : |(ang : ℝ) - ((tNum * lg : ℕ) : ℝ) / (tDen : ℝ)| / (fpS : ℝ) ≤ 1 / (fpS : ℝ) :=
      div_le_div_of_nonneg_right hnd fpS_pos_real.le
    have h2 : t * |fpVal (lg : ℤ) - Real.log (n : ℝ)| ≤ T * (50 / (fpS : ℝ)) :=
      mul_le_mul ht_hi hlg_err (abs_nonneg _) hT_nn
    have hnum : 1 / (fpS : ℝ) + T * (50 / (fpS : ℝ)) = (50 * T + 1) / (fpS : ℝ) := by ring
    linarith
  have hphase_err : ‖fpCVal (c, -sn) - Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I)‖ ≤
      (50 * T + 2501) / (fpS : ℝ) := by
    have hlip :=
      (norm_exp_ofReal_mul_I_sub_le (-(fpVal (ang : ℤ))) (-(t * Real.log (n : ℝ)))).trans
        hang_diff
    have htri := norm_add_le
      (fpCVal (c, -sn) - Complex.exp ((-(fpVal (ang : ℤ)) : ℝ) * I))
      (Complex.exp ((-(fpVal (ang : ℤ)) : ℝ) * I) -
        Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I))
    simp only [sub_add_sub_cancel] at htri
    have hnum : 2500 / (fpS : ℝ) + (50 * T + 1) / (fpS : ℝ) = (50 * T + 2501) / (fpS : ℝ) := by
      ring
    linarith
  -- 3. Combine magnitude and phase
  have hmul_round : ‖fpCVal (fpMul mag c, -fpMul mag sn) -
      (fpVal mag : ℂ) * fpCVal (c, -sn)‖ ≤ 2 / (fpS : ℝ) := by
    have h1 := norm_fpCVal_sub_le (fpMul mag c, -fpMul mag sn) ((fpVal mag : ℂ) * fpCVal (c, -sn))
    have hre : ((fpVal mag : ℂ) * fpCVal (c, -sn)).re = fpVal mag * fpVal c := by
      simp [fpCVal_def]
    have him : ((fpVal mag : ℂ) * fpCVal (c, -sn)).im = -(fpVal mag * fpVal sn) := by
      simp [fpCVal_def]
    rw [hre, him, fpVal_neg] at h1
    have hmc := abs_fpVal_fpMul_sub_le mag c
    have hms := abs_fpVal_fpMul_sub_le mag sn
    rw [show -fpVal (fpMul mag sn) - -(fpVal mag * fpVal sn) =
        -(fpVal (fpMul mag sn) - fpVal mag * fpVal sn) by ring, abs_neg] at h1
    have h2S : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
    linarith
  have hprod_err : ‖(fpVal mag : ℂ) * fpCVal (c, -sn) -
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I)‖ ≤
      (51 * T + 2690) / (fpS : ℝ) := by
    have hsplit : (fpVal mag : ℂ) * fpCVal (c, -sn) -
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) =
        ((fpVal mag - (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) +
          (fpVal mag : ℂ) *
            (fpCVal (c, -sn) - Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I)) := by
      push_cast; ring
    rw [hsplit]
    have htri := norm_add_le
      (((fpVal mag - (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I))
      ((fpVal mag : ℂ) *
        (fpCVal (c, -sn) - Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I)))
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri
    have hmag_le2 : |fpVal mag| ≤ 101 / 100 := by
      have : 126 / (fpS : ℝ) ≤ 1 / 100 := by norm_num [fpS]
      linarith
    have hm2 : |fpVal mag| * ‖fpCVal (c, -sn) -
        Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I)‖ ≤
        (101 / 100) * ((50 * T + 2501) / (fpS : ℝ)) :=
      mul_le_mul hmag_le2 hphase_err (norm_nonneg _) (by norm_num)
    have hnum : 126 / (fpS : ℝ) + (101 / 100) * ((50 * T + 2501) / (fpS : ℝ)) ≤
        (51 * T + 2690) / (fpS : ℝ) := by
      rw [show 126 / (fpS : ℝ) + (101 / 100) * ((50 * T + 2501) / (fpS : ℝ)) =
          (505 / 10 * T + 265201 / 100) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) fpS_pos_real.le
    linarith
  have hs_eq : ((((sigNum : ℝ) / (sigDen : ℝ)) : ℂ) +
      (((tNum : ℝ) / (tDen : ℝ)) : ℂ) * I) = s := by
    simp only [s, σ, t, Complex.ofReal_div]
  rw [hs_eq, hcpow]
  have htri := norm_add_le
    (fpCVal (fpMul mag c, -fpMul mag sn) - (fpVal mag : ℂ) * fpCVal (c, -sn))
    ((fpVal mag : ℂ) * fpCVal (c, -sn) -
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I))
  simp only [sub_add_sub_cancel] at htri
  have hbound : 2 / (fpS : ℝ) + (51 * T + 2690) / (fpS : ℝ) ≤ (51 * T + 2700) / (fpS : ℝ) := by
    rw [show 2 / (fpS : ℝ) + (51 * T + 2690) / (fpS : ℝ) = (51 * T + 2692) / (fpS : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) fpS_pos_real.le
  linarith

/-- Soundness of `sumZTree`: approximates `∑_{lo ≤ n < min hi N} n^(-s)` with error
`≤ (min hi N - lo) * ((51 * T + 2700) / fpS)`. -/
theorem sumZTree_sound {sigNum sigDen tNum tDen N : ℕ} {useInvSqrt : Bool} {T : ℝ}
    (hσd : 0 < sigDen) (hσ_lo : sigDen ≤ 2 * sigNum) (hσ_hi : sigNum ≤ 2 * sigDen)
    (htd : 0 < tDen) (ht_hi : (tNum : ℝ) / (tDen : ℝ) ≤ T)
    (hT : T * (6 * (fpS : ℝ)) ≤ (10 ^ 13 : ℝ))
    (hsqrt : useInvSqrt = true → 2 * sigNum = sigDen) :
    ∀ (tr : ZTree) (lo hi : ℕ), 1 ≤ lo → checkZTree lo hi tr = true →
      ‖fpCVal (sumZTree sigNum sigDen tNum tDen useInvSqrt N tr) -
        ∑ n ∈ Finset.Ico lo (min hi N),
          (n : ℂ) ^ (-((((sigNum : ℝ) / (sigDen : ℝ)) : ℂ) +
            (((tNum : ℝ) / (tDen : ℝ)) : ℂ) * I))‖ ≤
        ((min hi N - lo : ℕ) : ℝ) * ((51 * T + 2700) / (fpS : ℝ)) := by
  have hT_nn : 0 ≤ T := le_trans (by positivity) ht_hi
  have herr_nn : 0 ≤ (51 * T + 2700) / (fpS : ℝ) := by positivity
  intro tr
  induction tr with
  | leaf n invSq lg =>
    intro lo hi hlo hchk
    simp only [checkZTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨rfl, rfl⟩, htab⟩ := hchk
    simp only [sumZTree]
    by_cases hlt : n < N
    · simp only [hlt, ↓reduceIte]
      have hmin : min (n + 1) N = n + 1 := Nat.min_eq_left hlt
      rw [hmin, Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.add_sub_cancel_left]
      simp only [Nat.cast_one, one_mul]
      exact emTerm_sound hlo htab hσd hσ_lo hσ_hi htd ht_hi hT hsqrt
    · simp only [hlt, ↓reduceIte, fpCVal_zero]
      have hle : min (n + 1) N ≤ n := le_trans (min_le_right _ _) (by omega)
      rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty, sub_zero, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) herr_nn
  | node a b l r ihl ihr =>
    intro lo hi hlo hchk
    simp only [checkZTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨ha, hb⟩, hcl⟩, hcr⟩ := hchk
    subst a; subst b
    set mid : ℕ := (lo + hi) / 2
    have hlo_hi : lo ≤ hi := by
      have hnonempty : ∀ (tr' : ZTree) (u v : ℕ), checkZTree u v tr' = true → u ≤ v := by
        intro tr'; induction tr' with
        | leaf n' _ _ =>
          intro u v hc
          simp only [checkZTree, Bool.and_eq_true, decide_eq_true_eq] at hc; omega
        | node a' b' l' r' ih1 _ =>
          intro u v hc
          simp only [checkZTree, Bool.and_eq_true, decide_eq_true_eq] at hc
          have := ih1 u ((u + v) / 2) hc.1.2; omega
      have h1 := hnonempty l lo mid hcl
      have h2 := hnonempty r mid hi hcr
      omega
    have hlo_mid : lo ≤ mid := by omega
    have hmid_hi : mid ≤ hi := by omega
    simp only [sumZTree]
    by_cases hN : N ≤ lo
    · simp only [hN, ↓reduceIte, fpCVal_zero]
      have hle : min hi N ≤ lo := le_trans (min_le_right _ _) hN
      rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty, sub_zero, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) herr_nn
    · simp only [hN, ↓reduceIte]
      have hl := ihl lo mid hlo hcl
      have hr := ihr mid hi (by omega) hcr
      rcases hpl : sumZTree sigNum sigDen tNum tDen useInvSqrt N l with ⟨l1, l2⟩
      rcases hpr : sumZTree sigNum sigDen tNum tDen useInvSqrt N r with ⟨r1, r2⟩
      rw [hpl] at hl; rw [hpr] at hr
      have hsum_split :
          ∑ n ∈ Finset.Ico lo (min hi N),
            (n : ℂ) ^ (-((((sigNum : ℝ) / (sigDen : ℝ)) : ℂ) +
              (((tNum : ℝ) / (tDen : ℝ)) : ℂ) * I)) =
          (∑ n ∈ Finset.Ico lo (min mid N),
            (n : ℂ) ^ (-((((sigNum : ℝ) / (sigDen : ℝ)) : ℂ) +
              (((tNum : ℝ) / (tDen : ℝ)) : ℂ) * I))) +
          (∑ n ∈ Finset.Ico mid (min hi N),
            (n : ℂ) ^ (-((((sigNum : ℝ) / (sigDen : ℝ)) : ℂ) +
              (((tNum : ℝ) / (tDen : ℝ)) : ℂ) * I))) := by
        by_cases hm : N ≤ mid
        · have h1 : min hi N = N := Nat.min_eq_right (by omega)
          have h2 : min mid N = N := Nat.min_eq_right hm
          rw [h1, h2, Finset.Ico_eq_empty_of_le hm, Finset.sum_empty, add_zero]
        · have h1 : min mid N = mid := Nat.min_eq_left (by omega)
          rw [h1]
          exact (Finset.sum_Ico_consecutive _ hlo_mid (by omega)).symm
      have hcnt : (min mid N - lo) + (min hi N - mid) = min hi N - lo := by omega
      rw [hsum_split]
      have hadd : fpCVal (l1 + r1, l2 + r2) = fpCVal (l1, l2) + fpCVal (r1, r2) :=
        fpCVal_add (l1, l2) (r1, r2)
      rw [hadd, add_sub_add_comm]
      calc ‖(fpCVal (l1, l2) - _) + (fpCVal (r1, r2) - _)‖
          ≤ ‖fpCVal (l1, l2) - _‖ + ‖fpCVal (r1, r2) - _‖ := norm_add_le _ _
        _ ≤ ((min mid N - lo : ℕ) : ℝ) * ((51 * T + 2700) / (fpS : ℝ)) +
              ((min hi N - mid : ℕ) : ℝ) * ((51 * T + 2700) / (fpS : ℝ)) := add_le_add hl hr
        _ = ((min hi N - lo : ℕ) : ℝ) * ((51 * T + 2700) / (fpS : ℝ)) := by
            rw [← add_mul, ← Nat.cast_add, hcnt]

/-- Soundness of `lookupZTree`: returns a verified table entry for every `N ∈ [lo, hi)`. -/
theorem lookupZTree_sound :
    ∀ (tr : ZTree) (lo hi N : ℕ), checkZTree lo hi tr = true → lo ≤ N → N < hi →
      checkTableEntry N (lookupZTree N tr).1 (lookupZTree N tr).2 = true := by
  intro tr
  induction tr with
  | leaf n invSq lg =>
    intro lo hi N hchk hlo hhi
    simp only [checkZTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨rfl, rfl⟩, htab⟩ := hchk
    have hN : N = n := by omega
    subst hN
    rw [lookupZTree_leaf]
    exact htab
  | node a b l r ihl ihr =>
    intro lo hi N hchk hlo hhi
    simp only [checkZTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨ha, hb⟩, hcl⟩, hcr⟩ := hchk
    subst a; subst b
    simp only [lookupZTree]
    by_cases hm : N < (lo + hi) / 2
    · simp only [hm, ↓reduceIte]
      exact ihl lo ((lo + hi) / 2) N hcl hlo hm
    · simp only [hm, ↓reduceIte]
      exact ihr ((lo + hi) / 2) hi N hcr (by omega) hhi

/-! ### 2. Bernoulli Correction Sum and `zetaEM5CoreAux` Soundness -/

private noncomputable def emQ (s : ℂ) (N m : ℕ) : ℂ :=
  Complex.ascPochhammer s m / ((m.factorial : ℂ) * (N : ℂ) ^ m)

private lemma emQ_one (s : ℂ) (N : ℕ) :
    emQ s N 1 = (s + ((0 : ℕ) : ℂ)) / ((N * 1 : ℕ) : ℂ) := by
  simp [emQ, Complex.ascPochhammer_succ, Complex.ascPochhammer_zero]

private lemma emQ_succ (s : ℂ) (N m : ℕ) :
    emQ s N (m + 1) = emQ s N m * ((s + (m : ℂ)) / ((N * (m + 1) : ℕ) : ℂ)) := by
  simp only [emQ, Complex.ascPochhammer_succ, Nat.factorial_succ, pow_succ, Nat.cast_mul]
  ring

private lemma norm_fpCVal_div_sub_le (q : ℤ × ℤ) (Q : ℂ) {d : ℤ} (hd : 0 < d) {e : ℝ}
    (hq : ‖fpCVal q - Q‖ ≤ e) :
    ‖fpCVal (q.1 / d, q.2 / d) - Q / (d : ℂ)‖ ≤ e / (d : ℝ) + 2 / (fpS : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hre := abs_fpVal_intDiv_sub_le q.1 hd
  have him := abs_fpVal_intDiv_sub_le q.2 hd
  have h1 : ‖fpCVal (q.1 / d, q.2 / d) - fpCVal q / (d : ℂ)‖ ≤ 2 / (fpS : ℝ) := by
    have hre' : (fpCVal q / (d : ℂ)).re = fpVal q.1 / (d : ℝ) := by
      have : (d : ℂ) = ((d : ℝ) : ℂ) := by norm_cast
      rw [this, div_ofReal_re]; simp [fpCVal_def]
    have him' : (fpCVal q / (d : ℂ)).im = fpVal q.2 / (d : ℝ) := by
      have : (d : ℂ) = ((d : ℝ) : ℂ) := by norm_cast
      rw [this, div_ofReal_im]; simp [fpCVal_def]
    have h2S : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
    calc ‖fpCVal (q.1 / d, q.2 / d) - fpCVal q / (d : ℂ)‖
        ≤ |fpVal (q.1 / d) - (fpCVal q / (d : ℂ)).re| +
            |fpVal (q.2 / d) - (fpCVal q / (d : ℂ)).im| := norm_fpCVal_sub_le _ _
      _ ≤ 2 / (fpS : ℝ) := by rw [hre', him']; linarith
  have h2 : ‖fpCVal q / (d : ℂ) - Q / (d : ℂ)‖ ≤ e / (d : ℝ) := by
    rw [← sub_div, norm_div, Complex.norm_intCast, abs_of_pos hdR]
    exact div_le_div_of_nonneg_right hq hdR.le
  calc ‖fpCVal (q.1 / d, q.2 / d) - Q / (d : ℂ)‖
      = ‖(fpCVal (q.1 / d, q.2 / d) - fpCVal q / (d : ℂ)) +
          (fpCVal q / (d : ℂ) - Q / (d : ℂ))‖ := by ring_nf
    _ ≤ ‖fpCVal (q.1 / d, q.2 / d) - fpCVal q / (d : ℂ)‖ +
          ‖fpCVal q / (d : ℂ) - Q / (d : ℂ)‖ := norm_add_le _ _
    _ ≤ e / (d : ℝ) + 2 / (fpS : ℝ) := by linarith

private lemma emBernFactor_sound {sigNum sigDen tNum tDen N m : ℕ}
    (hσd : 0 < sigDen) (hσ_hi : sigNum ≤ 2 * sigDen)
    (htd : 0 < tDen) (htN : 2 * tNum ≤ 9 * N * tDen)
    (hN : 8 ≤ N) (hm1 : 1 ≤ m) (hm9 : m ≤ 9) :
    let s : ℂ := ((sigNum : ℝ) / (sigDen : ℝ) : ℂ) + ((tNum : ℝ) / (tDen : ℝ) : ℂ) * I
    let F : ℂ := (s + ((m - 1 : ℕ) : ℂ)) / ((N * m : ℕ) : ℂ)
    ‖fpCVal (emBernFactor sigNum sigDen tNum tDen N m) - F‖ ≤ 2 / (fpS : ℝ) ∧
      ‖F‖ ≤ (23 / 4 : ℝ) / (m : ℝ) := by
  intro s F
  have hσdR : (0 : ℝ) < (sigDen : ℝ) := by exact_mod_cast hσd
  have htdR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htd
  have hNR : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hNm_pos : (0 : ℝ) < (N : ℝ) * (m : ℝ) := by positivity
  have hFre : F.re = ((sigNum : ℝ) / (sigDen : ℝ) + ((m - 1 : ℕ) : ℝ)) / ((N : ℝ) * (m : ℝ)) := by
    have h1 : ((N * m : ℕ) : ℂ) = (((N : ℝ) * (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [show F = (s + ((m - 1 : ℕ) : ℂ)) / (((N : ℝ) * (m : ℝ) : ℝ) : ℂ) by rw [← h1],
      div_ofReal_re]
    simp only [s, ← Complex.ofReal_div, add_re, mul_re, I_re, I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, mul_zero]
    ring
  have hFim : F.im = ((tNum : ℝ) / (tDen : ℝ)) / ((N : ℝ) * (m : ℝ)) := by
    have h1 : ((N * m : ℕ) : ℂ) = (((N : ℝ) * (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [show F = (s + ((m - 1 : ℕ) : ℂ)) / (((N : ℝ) * (m : ℝ) : ℝ) : ℂ) by rw [← h1],
      div_ofReal_im]
    simp only [s, ← Complex.ofReal_div, add_im, mul_im, I_re, I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_im, mul_zero, mul_one, zero_add, add_zero]
  constructor
  · have hd1 : 0 < sigDen * N * m := by positivity
    have hd2 : 0 < tDen * N * m := by positivity
    have h1 := abs_natDiv_sub_le ((sigNum + (m - 1) * sigDen) * fpS) hd1
    have h2 := abs_natDiv_sub_le (tNum * fpS) hd2
    have h1' : |fpVal ((((sigNum + (m - 1) * sigDen) * fpS) / (sigDen * N * m) : ℕ) : ℤ) -
        F.re| ≤ 1 / (fpS : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right h1 fpS_pos_real.le
      have heq : ((((sigNum + (m - 1) * sigDen) * fpS) / (sigDen * N * m) : ℕ) : ℝ) / (fpS : ℝ) -
          (((sigNum + (m - 1) * sigDen) * fpS : ℕ) : ℝ) / ((sigDen * N * m : ℕ) : ℝ) /
            (fpS : ℝ) =
          fpVal ((((sigNum + (m - 1) * sigDen) * fpS) / (sigDen * N * m) : ℕ) : ℤ) - F.re := by
        rw [hFre]; simp only [fpVal_def, Int.cast_natCast, Nat.cast_mul, Nat.cast_add]
        field_simp [fpS_pos_real.ne', hσdR.ne', hNm_pos.ne']
      calc |fpVal ((((sigNum + (m - 1) * sigDen) * fpS) / (sigDen * N * m) : ℕ) : ℤ) - F.re|
          = |((((sigNum + (m - 1) * sigDen) * fpS) / (sigDen * N * m) : ℕ) : ℝ) -
              (((sigNum + (m - 1) * sigDen) * fpS : ℕ) : ℝ) /
                ((sigDen * N * m : ℕ) : ℝ)| / (fpS : ℝ) := by
            rw [← abs_of_pos fpS_pos_real, ← abs_div, sub_div, heq]
        _ ≤ 1 / (fpS : ℝ) := hdiv
    have h2' : |fpVal (((tNum * fpS) / (tDen * N * m) : ℕ) : ℤ) - F.im| ≤ 1 / (fpS : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right h2 fpS_pos_real.le
      have heq : (((tNum * fpS) / (tDen * N * m) : ℕ) : ℝ) / (fpS : ℝ) -
          ((tNum * fpS : ℕ) : ℝ) / ((tDen * N * m : ℕ) : ℝ) / (fpS : ℝ) =
          fpVal (((tNum * fpS) / (tDen * N * m) : ℕ) : ℤ) - F.im := by
        rw [hFim]; simp only [fpVal_def, Int.cast_natCast, Nat.cast_mul]
        field_simp [fpS_pos_real.ne', htdR.ne', hNm_pos.ne']
      calc |fpVal (((tNum * fpS) / (tDen * N * m) : ℕ) : ℤ) - F.im|
          = |(((tNum * fpS) / (tDen * N * m) : ℕ) : ℝ) -
              ((tNum * fpS : ℕ) : ℝ) / ((tDen * N * m : ℕ) : ℝ)| / (fpS : ℝ) := by
            rw [← abs_of_pos fpS_pos_real, ← abs_div, sub_div, heq]
        _ ≤ 1 / (fpS : ℝ) := hdiv
    have h2S : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
    exact (norm_fpCVal_sub_le _ F).trans (by dsimp only [emBernFactor]; linarith)
  · have hσ_le : (sigNum : ℝ) / (sigDen : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hσdR]; exact_mod_cast hσ_hi
    have ht_le : (tNum : ℝ) / (tDen : ℝ) ≤ (9 / 2 : ℝ) * (N : ℝ) := by
      rw [div_le_iff₀ htdR]
      have : (2 : ℝ) * (tNum : ℝ) ≤ 9 * (N : ℝ) * (tDen : ℝ) := by exact_mod_cast htN
      linarith
    have hm_sub : ((m - 1 : ℕ) : ℝ) ≤ 8 := by
      have : m - 1 ≤ 8 := by omega
      exact_mod_cast this
    have hre_nn : 0 ≤ F.re := by rw [hFre]; positivity
    have him_nn : 0 ≤ F.im := by rw [hFim]; positivity
    have hnorm : ‖F‖ ≤ |F.re| + |F.im| := Complex.norm_le_abs_re_add_abs_im F
    rw [abs_of_nonneg hre_nn, abs_of_nonneg him_nn, hFre, hFim] at hnorm
    have hsum : ((sigNum : ℝ) / (sigDen : ℝ) + ((m - 1 : ℕ) : ℝ)) / ((N : ℝ) * (m : ℝ)) +
        ((tNum : ℝ) / (tDen : ℝ)) / ((N : ℝ) * (m : ℝ)) ≤ (23 / 4 : ℝ) / (m : ℝ) := by
      rw [← add_div, div_le_div_iff₀ hNm_pos (by positivity)]
      nlinarith
    exact hnorm.trans hsum

private lemma emBern_step {p f : ℤ × ℤ} {P F : ℂ} {ePrev MPrev Mf eNext MNext : ℝ}
    (he_le : ePrev ≤ 500)
    (hp : ‖fpCVal p - P‖ ≤ ePrev / (fpS : ℝ)) (hP : ‖P‖ ≤ MPrev)
    (hf : ‖fpCVal f - F‖ ≤ 2 / (fpS : ℝ)) (hF : ‖F‖ ≤ Mf)
    (heN : 5 + ePrev * Mf + 2 * MPrev ≤ eNext) (hMN : MPrev * Mf ≤ MNext) :
    ‖fpCVal (fpCMul p f) - P * F‖ ≤ eNext / (fpS : ℝ) ∧ ‖P * F‖ ≤ MNext := by
  have h1 := norm_fpCMul_approx_le p f P F hp hf hP hF
  have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS]
  have he_nn : 0 ≤ ePrev := by
    have h1 : 0 ≤ (ePrev / (fpS : ℝ)) * (fpS : ℝ) :=
      mul_nonneg (le_trans (norm_nonneg _) hp) fpS_pos_real.le
    rwa [div_mul_cancel₀ _ fpS_pos_real.ne'] at h1
  have hsmall : (ePrev / (fpS : ℝ)) * (2 / (fpS : ℝ)) ≤ 1 / (fpS : ℝ) := by
    rw [hS]; nlinarith
  have hcomb : 4 / (fpS : ℝ) + (ePrev / (fpS : ℝ)) * (Mf + 2 / (fpS : ℝ)) +
      MPrev * (2 / (fpS : ℝ)) ≤ eNext / (fpS : ℝ) := by
    have hsplit : 4 / (fpS : ℝ) + (ePrev / (fpS : ℝ)) * (Mf + 2 / (fpS : ℝ)) +
        MPrev * (2 / (fpS : ℝ)) =
        (4 + ePrev * Mf + 2 * MPrev) / (fpS : ℝ) + (ePrev / (fpS : ℝ)) * (2 / (fpS : ℝ)) := by
      ring
    have h5 : (4 + ePrev * Mf + 2 * MPrev) / (fpS : ℝ) + 1 / (fpS : ℝ) =
        (5 + ePrev * Mf + 2 * MPrev) / (fpS : ℝ) := by ring
    have hdiv := div_le_div_of_nonneg_right heN fpS_pos_real.le
    linarith
  refine ⟨h1.trans hcomb, ?_⟩
  rw [norm_mul]
  exact (mul_le_mul hP hF (norm_nonneg _) (le_trans (norm_nonneg _) hP)).trans hMN

private noncomputable def bernSumExact (s : ℂ) (N : ℕ) : ℂ :=
  emQ s N 1 / 12 - emQ s N 3 / 120 + emQ s N 5 / 252 - emQ s N 7 / 240 + emQ s N 9 / 132

private lemma emBernSum_sound {sigNum sigDen tNum tDen N : ℕ}
    (hσd : 0 < sigDen) (hσ_hi : sigNum ≤ 2 * sigDen)
    (htd : 0 < tDen) (htN : 2 * tNum ≤ 9 * N * tDen) (hN : 8 ≤ N) :
    let s : ℂ := ((sigNum : ℝ) / (sigDen : ℝ) : ℂ) + ((tNum : ℝ) / (tDen : ℝ) : ℂ) * I
    ‖fpCVal (emBernSum sigNum sigDen tNum tDen N) - bernSumExact s N‖ ≤ 20 / (fpS : ℝ) ∧
      ‖bernSumExact s N‖ ≤ 2 := by
  intro s
  have hf := fun m (hm1 : 1 ≤ m) (hm9 : m ≤ 9) =>
    emBernFactor_sound hσd hσ_hi htd htN hN hm1 hm9
  obtain ⟨hf1, hM1⟩ := hf 1 (by omega) (by omega)
  obtain ⟨hf2, hM2⟩ := hf 2 (by omega) (by omega)
  obtain ⟨hf3, hM3⟩ := hf 3 (by omega) (by omega)
  obtain ⟨hf4, hM4⟩ := hf 4 (by omega) (by omega)
  obtain ⟨hf5, hM5⟩ := hf 5 (by omega) (by omega)
  obtain ⟨hf6, hM6⟩ := hf 6 (by omega) (by omega)
  obtain ⟨hf7, hM7⟩ := hf 7 (by omega) (by omega)
  obtain ⟨hf8, hM8⟩ := hf 8 (by omega) (by omega)
  obtain ⟨hf9, hM9⟩ := hf 9 (by omega) (by omega)
  rcases hp1 : emBernFactor sigNum sigDen tNum tDen N 1 with ⟨q1a, q1b⟩
  rcases hp2 : fpCMul (q1a, q1b) (emBernFactor sigNum sigDen tNum tDen N 2) with ⟨q2a, q2b⟩
  rcases hp3 : fpCMul (q2a, q2b) (emBernFactor sigNum sigDen tNum tDen N 3) with ⟨q3a, q3b⟩
  rcases hp4 : fpCMul (q3a, q3b) (emBernFactor sigNum sigDen tNum tDen N 4) with ⟨q4a, q4b⟩
  rcases hp5 : fpCMul (q4a, q4b) (emBernFactor sigNum sigDen tNum tDen N 5) with ⟨q5a, q5b⟩
  rcases hp6 : fpCMul (q5a, q5b) (emBernFactor sigNum sigDen tNum tDen N 6) with ⟨q6a, q6b⟩
  rcases hp7 : fpCMul (q6a, q6b) (emBernFactor sigNum sigDen tNum tDen N 7) with ⟨q7a, q7b⟩
  rcases hp8 : fpCMul (q7a, q7b) (emBernFactor sigNum sigDen tNum tDen N 8) with ⟨q8a, q8b⟩
  rcases hp9 : fpCMul (q8a, q8b) (emBernFactor sigNum sigDen tNum tDen N 9) with ⟨q9a, q9b⟩
  let p1 : ℤ × ℤ := (q1a, q1b)
  let p3 : ℤ × ℤ := (q3a, q3b)
  let p5 : ℤ × ℤ := (q5a, q5b)
  let p7 : ℤ × ℤ := (q7a, q7b)
  let p9 : ℤ × ℤ := (q9a, q9b)
  have hq1 : ‖fpCVal (q1a, q1b) - emQ s N 1‖ ≤ 2 / (fpS : ℝ) ∧ ‖emQ s N 1‖ ≤ 6 := by
    rw [emQ_one, ← hp1]; exact ⟨hf1, hM1.trans (by norm_num)⟩
  have hq2 : ‖fpCVal (q2a, q2b) - emQ s N 2‖ ≤ 25 / (fpS : ℝ) ∧ ‖emQ s N 2‖ ≤ 18 := by
    rw [emQ_succ, ← hp2]
    exact emBern_step (by norm_num) hq1.1 hq1.2 hf2 hM2 (by norm_num) (by norm_num)
  have hq3 : ‖fpCVal (q3a, q3b) - emQ s N 3‖ ≤ 90 / (fpS : ℝ) ∧ ‖emQ s N 3‖ ≤ 35 := by
    rw [emQ_succ, ← hp3]
    exact emBern_step (by norm_num) hq2.1 hq2.2 hf3 hM3 (by norm_num) (by norm_num)
  have hq4 : ‖fpCVal (q4a, q4b) - emQ s N 4‖ ≤ 206 / (fpS : ℝ) ∧ ‖emQ s N 4‖ ≤ 51 := by
    rw [emQ_succ, ← hp4]
    exact emBern_step (by norm_num) hq3.1 hq3.2 hf4 hM4 (by norm_num) (by norm_num)
  have hq5 : ‖fpCVal (q5a, q5b) - emQ s N 5‖ ≤ 345 / (fpS : ℝ) ∧ ‖emQ s N 5‖ ≤ 59 := by
    rw [emQ_succ, ← hp5]
    exact emBern_step (by norm_num) hq4.1 hq4.2 hf5 hM5 (by norm_num) (by norm_num)
  have hq6 : ‖fpCVal (q6a, q6b) - emQ s N 6‖ ≤ 455 / (fpS : ℝ) ∧ ‖emQ s N 6‖ ≤ 57 := by
    rw [emQ_succ, ← hp6]
    exact emBern_step (by norm_num) hq5.1 hq5.2 hf6 hM6 (by norm_num) (by norm_num)
  have hq7 : ‖fpCVal (q7a, q7b) - emQ s N 7‖ ≤ 495 / (fpS : ℝ) ∧ ‖emQ s N 7‖ ≤ 47 := by
    rw [emQ_succ, ← hp7]
    exact emBern_step (by norm_num) hq6.1 hq6.2 hf7 hM7 (by norm_num) (by norm_num)
  have hq8 : ‖fpCVal (q8a, q8b) - emQ s N 8‖ ≤ 456 / (fpS : ℝ) ∧ ‖emQ s N 8‖ ≤ 34 := by
    rw [emQ_succ, ← hp8]
    exact emBern_step (by norm_num) hq7.1 hq7.2 hf8 hM8 (by norm_num) (by norm_num)
  have hq9 : ‖fpCVal (q9a, q9b) - emQ s N 9‖ ≤ 365 / (fpS : ℝ) ∧ ‖emQ s N 9‖ ≤ 22 := by
    rw [emQ_succ, ← hp9]
    exact emBern_step (by norm_num) hq8.1 hq8.2 hf9 hM9 (by norm_num) (by norm_num)
  have hd1 := norm_fpCVal_div_sub_le p1 (emQ s N 1) (d := 12) (by norm_num) hq1.1
  have hd3 := norm_fpCVal_div_sub_le p3 (emQ s N 3) (d := 120) (by norm_num) hq3.1
  have hd5 := norm_fpCVal_div_sub_le p5 (emQ s N 5) (d := 252) (by norm_num) hq5.1
  have hd7 := norm_fpCVal_div_sub_le p7 (emQ s N 7) (d := 240) (by norm_num) hq7.1
  have hd9 := norm_fpCVal_div_sub_le p9 (emQ s N 9) (d := 132) (by norm_num) hq9.1
  have hsum_eq : emBernSum sigNum sigDen tNum tDen N =
      (q1a / 12 - q3a / 120 + q5a / 252 - q7a / 240 + q9a / 132,
       q1b / 12 - q3b / 120 + q5b / 252 - q7b / 240 + q9b / 132) := by
    simp only [emBernSum, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, strictInt_eq]
  have hval : fpCVal (emBernSum sigNum sigDen tNum tDen N) =
      fpCVal (p1.1 / 12, p1.2 / 12) - fpCVal (p3.1 / 120, p3.2 / 120) +
        fpCVal (p5.1 / 252, p5.2 / 252) - fpCVal (p7.1 / 240, p7.2 / 240) +
        fpCVal (p9.1 / 132, p9.2 / 132) := by
    rw [hsum_eq]
    apply Complex.ext <;> simp [fpCVal_def, fpVal_def, p1, p3, p5, p7, p9] <;> ring
  constructor
  · rw [hval, bernSumExact]
    have hsplit :
        (fpCVal (p1.1 / 12, p1.2 / 12) - fpCVal (p3.1 / 120, p3.2 / 120) +
            fpCVal (p5.1 / 252, p5.2 / 252) - fpCVal (p7.1 / 240, p7.2 / 240) +
            fpCVal (p9.1 / 132, p9.2 / 132)) -
          (emQ s N 1 / 12 - emQ s N 3 / 120 + emQ s N 5 / 252 -
            emQ s N 7 / 240 + emQ s N 9 / 132) =
        (fpCVal (p1.1 / 12, p1.2 / 12) - emQ s N 1 / 12) -
          (fpCVal (p3.1 / 120, p3.2 / 120) - emQ s N 3 / 120) +
          (fpCVal (p5.1 / 252, p5.2 / 252) - emQ s N 5 / 252) -
          (fpCVal (p7.1 / 240, p7.2 / 240) - emQ s N 7 / 240) +
          (fpCVal (p9.1 / 132, p9.2 / 132) - emQ s N 9 / 132) := by ring
    rw [hsplit]
    have htri : ‖(fpCVal (p1.1 / 12, p1.2 / 12) - emQ s N 1 / 12) -
          (fpCVal (p3.1 / 120, p3.2 / 120) - emQ s N 3 / 120) +
          (fpCVal (p5.1 / 252, p5.2 / 252) - emQ s N 5 / 252) -
          (fpCVal (p7.1 / 240, p7.2 / 240) - emQ s N 7 / 240) +
          (fpCVal (p9.1 / 132, p9.2 / 132) - emQ s N 9 / 132)‖ ≤
        ‖fpCVal (p1.1 / 12, p1.2 / 12) - emQ s N 1 / 12‖ +
          ‖fpCVal (p3.1 / 120, p3.2 / 120) - emQ s N 3 / 120‖ +
          ‖fpCVal (p5.1 / 252, p5.2 / 252) - emQ s N 5 / 252‖ +
          ‖fpCVal (p7.1 / 240, p7.2 / 240) - emQ s N 7 / 240‖ +
          ‖fpCVal (p9.1 / 132, p9.2 / 132) - emQ s N 9 / 132‖ := by
      have t1 := norm_add_le
        ((fpCVal (p1.1 / 12, p1.2 / 12) - emQ s N 1 / 12) -
          (fpCVal (p3.1 / 120, p3.2 / 120) - emQ s N 3 / 120) +
          (fpCVal (p5.1 / 252, p5.2 / 252) - emQ s N 5 / 252) -
          (fpCVal (p7.1 / 240, p7.2 / 240) - emQ s N 7 / 240))
        (fpCVal (p9.1 / 132, p9.2 / 132) - emQ s N 9 / 132)
      have t2 := norm_sub_le
        ((fpCVal (p1.1 / 12, p1.2 / 12) - emQ s N 1 / 12) -
          (fpCVal (p3.1 / 120, p3.2 / 120) - emQ s N 3 / 120) +
          (fpCVal (p5.1 / 252, p5.2 / 252) - emQ s N 5 / 252))
        (fpCVal (p7.1 / 240, p7.2 / 240) - emQ s N 7 / 240)
      have t3 := norm_add_le
        ((fpCVal (p1.1 / 12, p1.2 / 12) - emQ s N 1 / 12) -
          (fpCVal (p3.1 / 120, p3.2 / 120) - emQ s N 3 / 120))
        (fpCVal (p5.1 / 252, p5.2 / 252) - emQ s N 5 / 252)
      have t4 := norm_sub_le
        (fpCVal (p1.1 / 12, p1.2 / 12) - emQ s N 1 / 12)
        (fpCVal (p3.1 / 120, p3.2 / 120) - emQ s N 3 / 120)
      linarith
    have hnum : (2 / (fpS : ℝ)) / 12 + 2 / (fpS : ℝ) +
        ((90 / (fpS : ℝ)) / 120 + 2 / (fpS : ℝ)) +
        ((345 / (fpS : ℝ)) / 252 + 2 / (fpS : ℝ)) +
        ((495 / (fpS : ℝ)) / 240 + 2 / (fpS : ℝ)) +
        ((365 / (fpS : ℝ)) / 132 + 2 / (fpS : ℝ)) ≤ 20 / (fpS : ℝ) := by
      have hS := fpS_pos_real
      rw [show (2 / (fpS : ℝ)) / 12 + 2 / (fpS : ℝ) +
          ((90 / (fpS : ℝ)) / 120 + 2 / (fpS : ℝ)) +
          ((345 / (fpS : ℝ)) / 252 + 2 / (fpS : ℝ)) +
          ((495 / (fpS : ℝ)) / 240 + 2 / (fpS : ℝ)) +
          ((365 / (fpS : ℝ)) / 132 + 2 / (fpS : ℝ)) =
          (10 + 2 / 12 + 90 / 120 + 345 / 252 + 495 / 240 + 365 / 132) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS.le
    norm_num at hd1 hd3 hd5 hd7 hd9
    linarith
  · rw [bernSumExact]
    have t1 := norm_add_le
      (emQ s N 1 / 12 - emQ s N 3 / 120 + emQ s N 5 / 252 - emQ s N 7 / 240)
      (emQ s N 9 / 132)
    have t2 := norm_sub_le
      (emQ s N 1 / 12 - emQ s N 3 / 120 + emQ s N 5 / 252) (emQ s N 7 / 240)
    have t3 := norm_add_le (emQ s N 1 / 12 - emQ s N 3 / 120) (emQ s N 5 / 252)
    have t4 := norm_sub_le (emQ s N 1 / 12) (emQ s N 3 / 120)
    simp only [norm_div, Complex.norm_ofNat] at t1 t2 t3 t4
    linarith [hq1.2, hq3.2, hq5.2, hq7.2, hq9.2]

private lemma bernoulli_sum_five_eq (s : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 5,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        Complex.ascPochhammer s (2 * k - 1) * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) =
    (N : ℂ) ^ (-s) * bernSumExact s N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∀ m : ℕ, (N : ℂ) ^ (-(s + (m : ℕ))) = (N : ℂ) ^ (-s) / (N : ℂ) ^ m := by
    intro m
    rw [neg_add, Complex.cpow_add _ _ hN0, Complex.cpow_neg _ (m : ℂ),
      Complex.cpow_natCast, div_eq_mul_inv]
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
    show (2 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide,
    show (4 : ℕ) ≠ 5 by decide, or_self, not_false_eq_true]
  simp only [show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl, show 2 * 3 = 6 by rfl,
    show 2 * 4 = 8 by rfl, show 2 * 5 = 10 by rfl,
    show 2 - 1 = 1 by rfl, show 4 - 1 = 3 by rfl, show 6 - 1 = 5 by rfl,
    show 8 - 1 = 7 by rfl, show 10 - 1 = 9 by rfl]
  rw [hpow 1, hpow 3, hpow 5, hpow 7, hpow 9]
  have hb2 : (bernoulli 2 : ℂ) = 1 / 6 := by rw [bernoulli_two]; norm_num
  have hb4 : (bernoulli 4 : ℂ) = -1 / 30 := by rw [bernoulli_four_eq]; norm_num
  have hb6 : (bernoulli 6 : ℂ) = 1 / 42 := by rw [bernoulli_six_eq]; norm_num
  have hb8 : (bernoulli 8 : ℂ) = -1 / 30 := by rw [bernoulli_eight_eq]; norm_num
  have hb10 : (bernoulli 10 : ℂ) = 5 / 66 := by rw [bernoulli_ten_eq]; norm_num
  rw [hb2, hb4, hb6, hb8, hb10]
  simp only [bernSumExact, emQ, Nat.factorial]
  push_cast
  ring

/-- Soundness of `zetaEM5CoreAux`: approximates `zetaEMMain 5 N s` within
`((N : ℝ) * (102 * T + 5410) + (128 * T + 6790)) / fpS` and certifies the `invSqN` entry. -/
theorem zetaEM5CoreAux_sound {t : ZTree} {hi : ℕ} (ht : checkZTree 1 hi t = true)
    {sigNum sigDen tNum tDen N : ℕ} {useInvSqrt : Bool} {T : ℝ}
    (hσd : 0 < sigDen) (hσ_lo : sigDen ≤ 2 * sigNum) (hσ_hi : sigNum ≤ 2 * sigDen)
    (htd : 0 < tDen) (ht_lo : tDen ≤ tNum) (ht_hi : (tNum : ℝ) / (tDen : ℝ) ≤ T)
    (hT : T * (6 * (fpS : ℝ)) ≤ (10 ^ 13 : ℝ))
    (hN_lo : 8 ≤ N) (hN_hi : N < hi) (htN : 2 * tNum ≤ 9 * N * tDen)
    (hsqrt : useInvSqrt = true → 2 * sigNum = sigDen) :
    let s : ℂ := ((sigNum : ℝ) / (sigDen : ℝ) : ℂ) + ((tNum : ℝ) / (tDen : ℝ) : ℂ) * I
    ‖fpCVal (zetaEM5CoreAux t sigNum sigDen tNum tDen N useInvSqrt).1 - zetaEMMain 5 N s‖ ≤
      ((N : ℝ) * (102 * T + 5410) + (128 * T + 6790)) / (fpS : ℝ) ∧
    checkTableEntry N (zetaEM5CoreAux t sigNum sigDen tNum tDen N useInvSqrt).2
      (lookupZTree N t).2 = true := by
  intro s
  have hσdR : (0 : ℝ) < (sigDen : ℝ) := by exact_mod_cast hσd
  have htdR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htd
  have hσ_ge : (1 / 2 : ℝ) ≤ (sigNum : ℝ) / (sigDen : ℝ) := by
    rw [le_div_iff₀ hσdR]
    have : (sigDen : ℝ) ≤ 2 * (sigNum : ℝ) := by exact_mod_cast hσ_lo
    linarith
  have ht_ge : (1 : ℝ) ≤ (tNum : ℝ) / (tDen : ℝ) := by
    rw [le_div_iff₀ htdR, one_mul]; exact_mod_cast ht_lo
  have hT_nn : 0 ≤ T := by linarith
  have hT_le : T ≤ (10 ^ 4 : ℝ) / 6 := by
    have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS_def]
    rw [hS] at hT
    linarith
  have hNR : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htabN : checkTableEntry N (lookupZTree N t).1 (lookupZTree N t).2 = true :=
    lookupZTree_sound t 1 hi N ht (by omega) hN_hi
  have hsum := sumZTree_sound hσd hσ_lo hσ_hi htd ht_hi hT hsqrt t 1 hi (by omega) ht (N := N)
  have hmin : min hi N = N := Nat.min_eq_right (by omega)
  rw [hmin] at hsum
  have hnms := emTerm_sound (by omega : 1 ≤ N) htabN hσd hσ_lo hσ_hi htd ht_hi hT hsqrt
  have hbern := emBernSum_sound hσd hσ_hi htd htN hN_lo
  rcases hps : sumZTree sigNum sigDen tNum tDen useInvSqrt N t with ⟨s1, s2⟩
  rcases hpl : lookupZTree N t with ⟨invSqN, lgN⟩
  rcases hpn : emTerm sigNum sigDen tNum tDen useInvSqrt invSqN lgN with ⟨n1, n2⟩
  rw [hps] at hsum
  rw [hpl] at htabN hnms
  rw [hpn] at hnms
  set a : ℤ := ((sigNum : ℤ) - (sigDen : ℤ)) * (tDen : ℤ)
  set b : ℤ := ((tNum * sigDen : ℕ) : ℤ)
  set d : ℤ := ((sigDen * tDen : ℕ) : ℤ)
  set den : ℤ := a * a + b * b
  set invSm1 : ℤ × ℤ := ((a * d * (fpS : ℤ)) / den, (-(b * d * (fpS : ℤ))) / den)
  have hden_pos : 0 < den := by
    have htN_pos : 0 < tNum := by omega
    have hb_pos : (0 : ℤ) < b := by
      simp only [b]; exact_mod_cast Nat.mul_pos htN_pos hσd
    have : 0 < b * b := mul_pos hb_pos hb_pos
    nlinarith [sq_nonneg a]
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hs_re : s.re = (sigNum : ℝ) / (sigDen : ℝ) := by
    simp only [s, ← Complex.ofReal_div, add_re, mul_re, I_re, I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero]
    ring
  have hs_im : s.im = (tNum : ℝ) / (tDen : ℝ) := by
    simp only [s, ← Complex.ofReal_div, add_im, mul_im, I_re, I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
  have hinvSm1_err : ‖fpCVal invSm1 - (s - 1)⁻¹‖ ≤ 2 / (fpS : ℝ) := by
    have hs1_re : (s - 1).re = (a : ℝ) / (d : ℝ) := by
      rw [sub_re, hs_re, one_re]
      simp only [a, d, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]
      field_simp [hσdR.ne', htdR.ne']
    have hs1_im : (s - 1).im = (b : ℝ) / (d : ℝ) := by
      rw [sub_im, hs_im, one_im, sub_zero]
      simp only [b, d]
      push_cast
      field_simp [hσdR.ne', htdR.ne']
    have hnsq : Complex.normSq (s - 1) = (den : ℝ) / ((d : ℝ) * (d : ℝ)) := by
      rw [Complex.normSq_apply, hs1_re, hs1_im]
      simp only [den, Int.cast_add, Int.cast_mul]
      ring
    have hdR_ne : (d : ℝ) ≠ 0 := by simp only [d, Nat.cast_mul]; positivity
    have hinv_re : ((s - 1)⁻¹).re = (a : ℝ) * (d : ℝ) / (den : ℝ) := by
      rw [Complex.inv_re, hs1_re, hnsq]
      field_simp [hdR_ne, hdenR.ne']
    have hinv_im : ((s - 1)⁻¹).im = -((b : ℝ) * (d : ℝ)) / (den : ℝ) := by
      rw [Complex.inv_im, hs1_im, hnsq]
      field_simp [hdR_ne, hdenR.ne']
    have h1 := abs_intDiv_sub_le (a * d * (fpS : ℤ)) hden_pos
    have h2 := abs_intDiv_sub_le (-(b * d * (fpS : ℤ))) hden_pos
    have h1' : |fpVal ((a * d * (fpS : ℤ)) / den) - ((s - 1)⁻¹).re| ≤ 1 / (fpS : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right h1 fpS_pos_real.le
      have heq : (((a * d * (fpS : ℤ)) / den : ℤ) : ℝ) / (fpS : ℝ) -
          ((a * d * (fpS : ℤ) : ℤ) : ℝ) / (den : ℝ) / (fpS : ℝ) =
          fpVal ((a * d * (fpS : ℤ)) / den) - ((s - 1)⁻¹).re := by
        rw [hinv_re]; simp only [fpVal_def, Int.cast_mul, Int.cast_natCast]
        field_simp [fpS_pos_real.ne', hdenR.ne']
      calc |fpVal ((a * d * (fpS : ℤ)) / den) - ((s - 1)⁻¹).re|
          = |(((a * d * (fpS : ℤ)) / den : ℤ) : ℝ) -
              ((a * d * (fpS : ℤ) : ℤ) : ℝ) / (den : ℝ)| / (fpS : ℝ) := by
            rw [← abs_of_pos fpS_pos_real, ← abs_div, sub_div, heq]
        _ ≤ 1 / (fpS : ℝ) := hdiv
    have h2' : |fpVal ((-(b * d * (fpS : ℤ))) / den) - ((s - 1)⁻¹).im| ≤ 1 / (fpS : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right h2 fpS_pos_real.le
      have heq : (((-(b * d * (fpS : ℤ))) / den : ℤ) : ℝ) / (fpS : ℝ) -
          ((-(b * d * (fpS : ℤ)) : ℤ) : ℝ) / (den : ℝ) / (fpS : ℝ) =
          fpVal ((-(b * d * (fpS : ℤ))) / den) - ((s - 1)⁻¹).im := by
        rw [hinv_im]; simp only [fpVal_def, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
        field_simp [fpS_pos_real.ne', hdenR.ne']
      calc |fpVal ((-(b * d * (fpS : ℤ))) / den) - ((s - 1)⁻¹).im|
          = |(((-(b * d * (fpS : ℤ))) / den : ℤ) : ℝ) -
              ((-(b * d * (fpS : ℤ)) : ℤ) : ℝ) / (den : ℝ)| / (fpS : ℝ) := by
            rw [← abs_of_pos fpS_pos_real, ← abs_div, sub_div, heq]
        _ ≤ 1 / (fpS : ℝ) := hdiv
    have h2S : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
    exact (norm_fpCVal_sub_le invSm1 (s - 1)⁻¹).trans (by dsimp only [invSm1]; linarith)
  have hinvSm1_norm : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have him : 1 ≤ |(s - 1).im| := by
      rw [sub_im, hs_im, one_im, sub_zero, abs_of_nonneg (by positivity)]; exact ht_ge
    have hns : 1 ≤ ‖s - 1‖ := him.trans (Complex.abs_im_le_norm (s - 1))
    rw [inv_eq_one_div]
    exact div_le_one_of_le₀ hns (by positivity)
  have hnms_norm : ‖(N : ℂ) ^ (-s)‖ ≤ 1 / Real.sqrt (N : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), neg_re, hs_re, Real.sqrt_eq_rpow, one_div,
      ← Real.rpow_neg hN_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hnms_norm_le1 : ‖(N : ℂ) ^ (-s)‖ ≤ 1 := by
    have hsq : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]; linarith
    exact hnms_norm.trans (div_le_one_of_le₀ hsq (Real.sqrt_nonneg _))
  have hN1s_eq : (N : ℂ) ^ (1 - s) = (N : ℂ) * (N : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hN0, Complex.cpow_one]
  have hN1s_norm : ‖(N : ℂ) ^ (1 - s)‖ ≤ (N : ℝ) := by
    rw [hN1s_eq, norm_mul, Complex.norm_natCast]
    have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      rw [Real.sqrt_le_left hN_pos.le]; nlinarith
    calc (N : ℝ) * ‖(N : ℂ) ^ (-s)‖ ≤ (N : ℝ) * (1 / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hnms_norm hN_pos.le
      _ = Real.sqrt (N : ℝ) := by
          rw [mul_one_div, Real.div_sqrt]
      _ ≤ (N : ℝ) := hsq
  have hNnms_err : ‖fpCVal ((N : ℤ) * n1, (N : ℤ) * n2) - (N : ℂ) ^ (1 - s)‖ ≤
      ((N : ℝ) * (51 * T + 2700)) / (fpS : ℝ) := by
    have heq : fpCVal ((N : ℤ) * n1, (N : ℤ) * n2) = (N : ℂ) * fpCVal (n1, n2) := by
      apply Complex.ext <;> simp [fpCVal_def, fpVal_def] <;> ring
    rw [heq, hN1s_eq, ← mul_sub, norm_mul, Complex.norm_natCast]
    calc (N : ℝ) * ‖fpCVal (n1, n2) - (N : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * ((51 * T + 2700) / (fpS : ℝ)) := mul_le_mul_of_nonneg_left hnms hN_pos.le
      _ = ((N : ℝ) * (51 * T + 2700)) / (fpS : ℝ) := by ring
  have hp_err : ‖fpCVal (fpCMul ((N : ℤ) * n1, (N : ℤ) * n2) invSm1) -
      (N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ ((N : ℝ) * (51 * T + 2703) + 4) / (fpS : ℝ) := by
    rw [div_eq_mul_inv]
    have h1 := norm_fpCMul_approx_le ((N : ℤ) * n1, (N : ℤ) * n2) invSm1
      ((N : ℂ) ^ (1 - s)) (s - 1)⁻¹ hNnms_err hinvSm1_err hN1s_norm hinvSm1_norm
    have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS_def]
    have hprod : ((N : ℝ) * (51 * T + 2700) / (fpS : ℝ)) * (2 / (fpS : ℝ)) ≤
        (N : ℝ) / (fpS : ℝ) := by
      have h2 : (51 * T + 2700) * 2 ≤ (fpS : ℝ) := by rw [hS]; linarith
      rw [show ((N : ℝ) * (51 * T + 2700) / (fpS : ℝ)) * (2 / (fpS : ℝ)) =
          (N : ℝ) * ((51 * T + 2700) * 2 / (fpS : ℝ)) / (fpS : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ fpS_pos_real.le
      exact mul_le_of_le_one_right hN_pos.le (div_le_one_of_le₀ h2 fpS_pos_real.le)
    calc ‖fpCVal (fpCMul ((N : ℤ) * n1, (N : ℤ) * n2) invSm1) -
            (N : ℂ) ^ (1 - s) * (s - 1)⁻¹‖
        ≤ 4 / (fpS : ℝ) + ((N : ℝ) * (51 * T + 2700) / (fpS : ℝ)) * (1 + 2 / (fpS : ℝ)) +
            (N : ℝ) * (2 / (fpS : ℝ)) := h1
      _ = ((N : ℝ) * (51 * T + 2702) + 4) / (fpS : ℝ) +
            ((N : ℝ) * (51 * T + 2700) / (fpS : ℝ)) * (2 / (fpS : ℝ)) := by ring
      _ ≤ ((N : ℝ) * (51 * T + 2702) + 4) / (fpS : ℝ) + (N : ℝ) / (fpS : ℝ) :=
            add_le_add le_rfl hprod
      _ = ((N : ℝ) * (51 * T + 2703) + 4) / (fpS : ℝ) := by ring
  have hb_err : ‖fpCVal (fpCMul (n1, n2) (emBernSum sigNum sigDen tNum tDen N)) -
      (N : ℂ) ^ (-s) * bernSumExact s N‖ ≤ (102 * T + 5425) / (fpS : ℝ) := by
    have h1 := norm_fpCMul_approx_le (n1, n2) (emBernSum sigNum sigDen tNum tDen N)
      ((N : ℂ) ^ (-s)) (bernSumExact s N) hnms hbern.1 hnms_norm_le1 hbern.2
    have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS_def]
    have hprod : ((51 * T + 2700) / (fpS : ℝ)) * (20 / (fpS : ℝ)) ≤ 1 / (fpS : ℝ) := by
      have h20 : (51 * T + 2700) * 20 ≤ (fpS : ℝ) := by rw [hS]; linarith
      rw [show ((51 * T + 2700) / (fpS : ℝ)) * (20 / (fpS : ℝ)) =
          ((51 * T + 2700) * 20 / (fpS : ℝ)) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (div_le_one_of_le₀ h20 fpS_pos_real.le) fpS_pos_real.le
    calc ‖fpCVal (fpCMul (n1, n2) (emBernSum sigNum sigDen tNum tDen N)) -
            (N : ℂ) ^ (-s) * bernSumExact s N‖
        ≤ 4 / (fpS : ℝ) + ((51 * T + 2700) / (fpS : ℝ)) * (2 + 20 / (fpS : ℝ)) +
            1 * (20 / (fpS : ℝ)) := h1
      _ = (102 * T + 5424) / (fpS : ℝ) +
            ((51 * T + 2700) / (fpS : ℝ)) * (20 / (fpS : ℝ)) := by ring
      _ ≤ (102 * T + 5424) / (fpS : ℝ) + 1 / (fpS : ℝ) := add_le_add le_rfl hprod
      _ = (102 * T + 5425) / (fpS : ℝ) := by ring
  have hhalf_err : ‖fpCVal (n1 / 2, n2 / 2) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ ≤
      (26 * T + 1352) / (fpS : ℝ) := by
    have h1 := norm_fpCVal_div_sub_le (n1, n2) ((N : ℂ) ^ (-s)) (d := 2) (by norm_num) hnms
    have heq : (N : ℂ) ^ (-s) / ((2 : ℤ) : ℂ) = (1 / 2 : ℂ) * (N : ℂ) ^ (-s) := by
      push_cast; ring
    rw [heq] at h1
    have hcalc : ((51 * T + 2700) / (fpS : ℝ)) / ((2 : ℤ) : ℝ) + 2 / (fpS : ℝ) ≤
        (26 * T + 1352) / (fpS : ℝ) := by
      push_cast
      rw [show (51 * T + 2700) / (fpS : ℝ) / 2 + 2 / (fpS : ℝ) =
          (51 / 2 * T + 1352) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) fpS_pos_real.le
    linarith
  rcases hpPair : fpCMul ((N : ℤ) * n1, (N : ℤ) * n2) invSm1 with ⟨p1, p2⟩
  rcases hbPair : fpCMul (n1, n2) (emBernSum sigNum sigDen tNum tDen N) with ⟨b1, b2⟩
  rw [hpPair] at hp_err
  rw [hbPair] at hb_err
  have hcore_eq : zetaEM5CoreAux t sigNum sigDen tNum tDen N useInvSqrt =
      ((s1 + n1 / 2 + p1 + b1, s2 + n2 / 2 + p2 + b2), invSqN) := by
    dsimp only [zetaEM5CoreAux]
    rw [hps, hpl]
    dsimp only
    rw [hpn]
    have hcomb : ∀ (invS bern : ℤ × ℤ),
        fpCMul ((N : ℤ) * n1, (N : ℤ) * n2) invS = (p1, p2) →
        fpCMul (n1, n2) bern = (b1, b2) →
        zetaEM5Combine N (s1, s2) (n1, n2) invS bern invSqN =
          ((s1 + n1 / 2 + p1 + b1, s2 + n2 / 2 + p2 + b2), invSqN) := by
      intro invS bern hp hb
      simp only [zetaEM5Combine, strictInt_eq, hp, hb]
    exact hcomb invSm1 (emBernSum sigNum sigDen tNum tDen N) hpPair hbPair
  rw [hcore_eq]
  refine ⟨?_, htabN⟩
  rw [zetaEMMain_eq, bernoulli_sum_five_eq s (by omega)]
  let pPair : ℤ × ℤ := (p1, p2)
  let bPair : ℤ × ℤ := (b1, b2)
  have hval : fpCVal (s1 + n1 / 2 + p1 + b1, s2 + n2 / 2 + p2 + b2) =
      fpCVal (s1, s2) + fpCVal (n1 / 2, n2 / 2) + fpCVal pPair + fpCVal bPair := by
    apply Complex.ext <;> simp [fpCVal_def, fpVal_def, pPair, bPair] <;> ring
  rw [hval]
  have hrearr :
      (fpCVal (s1, s2) + fpCVal (n1 / 2, n2 / 2) + fpCVal pPair + fpCVal bPair) -
        ((∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) +
          (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (N : ℂ) ^ (-s) * bernSumExact s N) =
      (fpCVal (s1, s2) - ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
        (fpCVal (n1 / 2, n2 / 2) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) +
        (fpCVal pPair - (N : ℂ) ^ (1 - s) / (s - 1)) +
        (fpCVal bPair - (N : ℂ) ^ (-s) * bernSumExact s N) := by ring
  rw [hrearr]
  have htri :
      ‖(fpCVal (s1, s2) - ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
        (fpCVal (n1 / 2, n2 / 2) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) +
        (fpCVal pPair - (N : ℂ) ^ (1 - s) / (s - 1)) +
        (fpCVal bPair - (N : ℂ) ^ (-s) * bernSumExact s N)‖ ≤
      ‖fpCVal (s1, s2) - ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)‖ +
        ‖fpCVal (n1 / 2, n2 / 2) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ +
        ‖fpCVal pPair - (N : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖fpCVal bPair - (N : ℂ) ^ (-s) * bernSumExact s N‖ := by
    have t1 := norm_add_le
      ((fpCVal (s1, s2) - ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
        (fpCVal (n1 / 2, n2 / 2) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) +
        (fpCVal pPair - (N : ℂ) ^ (1 - s) / (s - 1)))
      (fpCVal bPair - (N : ℂ) ^ (-s) * bernSumExact s N)
    have t2 := norm_add_le
      ((fpCVal (s1, s2) - ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
        (fpCVal (n1 / 2, n2 / 2) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s)))
      (fpCVal pPair - (N : ℂ) ^ (1 - s) / (s - 1))
    have t3 := norm_add_le
      (fpCVal (s1, s2) - ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s))
      (fpCVal (n1 / 2, n2 / 2) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s))
    linarith
  have hsum_le : ((N - 1 : ℕ) : ℝ) * ((51 * T + 2700) / (fpS : ℝ)) ≤
      ((N : ℝ) * (51 * T + 2700)) / (fpS : ℝ) := by
    have h1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    calc ((N - 1 : ℕ) : ℝ) * ((51 * T + 2700) / (fpS : ℝ))
        ≤ (N : ℝ) * ((51 * T + 2700) / (fpS : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((N : ℝ) * (51 * T + 2700)) / (fpS : ℝ) := by ring
  have htot : ((N : ℝ) * (51 * T + 2700)) / (fpS : ℝ) + (26 * T + 1352) / (fpS : ℝ) +
      ((N : ℝ) * (51 * T + 2703) + 4) / (fpS : ℝ) + (102 * T + 5425) / (fpS : ℝ) ≤
      ((N : ℝ) * (102 * T + 5410) + (128 * T + 6790)) / (fpS : ℝ) := by
    rw [show ((N : ℝ) * (51 * T + 2700)) / (fpS : ℝ) + (26 * T + 1352) / (fpS : ℝ) +
        ((N : ℝ) * (51 * T + 2703) + 4) / (fpS : ℝ) + (102 * T + 5425) / (fpS : ℝ) =
        ((N : ℝ) * (102 * T + 5403) + (128 * T + 6781)) / (fpS : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) fpS_pos_real.le
  linarith

/-! ### 3. Non-Vacuity Verification -/

private def sampleZTree : ZTree :=
  .node 1 9
    (.node 1 5
      (.node 1 3 (.leaf 1 1000000000 0) (.leaf 2 707106781 693147181))
      (.node 3 5 (.leaf 3 577350269 1098612289) (.leaf 4 500000000 1386294361)))
    (.node 5 9
      (.node 5 7 (.leaf 5 447213595 1609437912) (.leaf 6 408248290 1791759469))
      (.node 7 9 (.leaf 7 377964473 1945910149) (.leaf 8 353553390 2079441542)))

private lemma checkTableEntry_one : checkTableEntry 1 fpS 0 = true := by decide

private lemma checkZTree_sampleZTree : checkZTree 1 9 sampleZTree = true := by decide

example :
    checkTableEntry 1 fpS 0 = true ∧
    let s : ℂ := ((1 : ℝ) / (2 : ℝ) : ℂ) + ((14 : ℝ) / (1 : ℝ) : ℂ) * I
    ‖fpCVal (zetaEM5CoreAux sampleZTree 1 2 14 1 8 true).1 - zetaEMMain 5 8 s‖ ≤
      ((8 : ℝ) * (102 * (14 : ℝ) + 5410) + (128 * (14 : ℝ) + 6790)) / (fpS : ℝ) ∧
    checkTableEntry 8 (zetaEM5CoreAux sampleZTree 1 2 14 1 8 true).2
      (lookupZTree 8 sampleZTree).2 = true := by
  refine ⟨checkTableEntry_one, ?_⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    zetaEM5CoreAux_sound (sigNum := 1) (sigDen := 2) (tNum := 14) (tDen := 1) (N := 8)
      (useInvSqrt := true) (T := (14 : ℝ)) checkZTree_sampleZTree (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [fpS_def]) (by norm_num)
      (by norm_num) (by norm_num) (fun _ => rfl)

example :
    let s : ℂ := ((3 : ℝ) / (4 : ℝ) : ℂ) + ((1 : ℝ) / (1 : ℝ) : ℂ) * I
    ‖fpCVal (zetaEM5CoreAux sampleZTree 3 4 1 1 8 false).1 - zetaEMMain 5 8 s‖ ≤
      ((8 : ℝ) * (102 * (1 : ℝ) + 5410) + (128 * (1 : ℝ) + 6790)) / (fpS : ℝ) ∧
    checkTableEntry 8 (zetaEM5CoreAux sampleZTree 3 4 1 1 8 false).2
      (lookupZTree 8 sampleZTree).2 = true := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    zetaEM5CoreAux_sound (sigNum := 3) (sigDen := 4) (tNum := 1) (tDen := 1) (N := 8)
      (useInvSqrt := false) (T := (1 : ℝ)) checkZTree_sampleZTree (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [fpS_def]) (by norm_num)
      (by norm_num) (by norm_num) (fun h => Bool.noConfusion h)

end

end PaperLib.NumberTheory.ExplicitPrimeAbundancy
