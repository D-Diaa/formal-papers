/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.GeneralPoints

import PaperLib.AlgebraicGeometry.ProjectiveSpace.WaldschmidtDecomposition
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Waldschmidt Bounds, Demailly's Bound at Order Three, and Grid Point Ideals

This module establishes explicit lower bounds on the very general Waldschmidt constant,
unconditional proofs of Demailly's bound at order `m = 3` for large point configurations, and
grid-point symbolic-power initial-degree bounds over arbitrary fields. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Projectivization.gridPointsTuple`: coordinate tuple embedding a `k ^ N`-point affine
  grid into `Fin s → Fin (N + 1) → K` (padding excess indices with the first grid point when
  `k ^ N > 0`).

## Main results

* `PaperLib.Projectivization.holdsForVeryGeneralPoints_satisfiesDemaillyBound_of_binom`: binomial
  criterion reducing Demailly's bound at very general points to a lower bound on
  `veryGeneralWaldschmidt K N s`.
* `PaperLib.Projectivization.holdsForVeryGeneralPoints_demaillyThree_of_pow_three_le`: Demailly's
  bound at order `m = 3` for `s ≥ 3 ^ N` very general points in `ℙ^N_K` (`N ≥ 3`, `K` uncountable).
* `PaperLib.Projectivization.veryGeneralWaldschmidt_two_pow_mul_add_one`: inductive dyadic-multiple
  lower bound `2 * (N + 1) / N ≤ veryGeneralWaldschmidt K N ((N + 1) * 2 ^ N)` for `N ≥ 2`.
* `PaperLib.Projectivization.gridPointsTuple_zero`,
  `PaperLib.Projectivization.gridPointsTuple_castLE`,
  `PaperLib.Projectivization.isNonzeroCoordTuple_gridPointsTuple`: basic evaluation and
  nondegeneracy properties of grid point tuples.
* `PaperLib.Projectivization.le_initialDegree_minimalSymbolicPow_grid`,
  `PaperLib.Projectivization.pow_le_waldschmidtConstant_grid`: grid point-ideal lower bounds
  `k * m ≤ α(I(X)^{(m)})` and `k ≤ \widehat{α}(I(X))` over arbitrary fields.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics **52**,
  Springer-Verlag, New York–Heidelberg, Ch. I, §7 and Ch. II, §7, ISBN 0-387-90244-9, MR463157.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics
  **150**, Springer, Chapters 3 and 19, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I: Classical Setting: Line Bundles and Linear
  Series* (2004), Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer,
  doi:10.1007/978-3-642-18808-4.
* J.-P. Demailly, *Formules de Jensen en plusieurs variables et applications arithmétiques*,
  Bull. Soc. Math. France **110** (1982), no. 1, 75–102.
* M. Waldschmidt, *Propriétés arithmétiques de fonctions de plusieurs variables. II*,
  Séminaire Pierre Lelong (Analyse) année 1975/76, Lecture Notes in Math. **578**,
  Springer, Berlin, 1977, pp. 108–135, doi:10.1007/bfb0091465.
* C. Bocci and B. Harbourne, *Comparing powers and symbolic powers of ideals*,
  J. Algebraic Geom. **19** (2010), no. 3, 399–417, doi:10.1090/s1056-3911-09-00530-x.
* M. Dumnicki and H. Tutaj-Gasińska, *A containment result in `ℙ^n` and the Chudnovsky
  conjecture*, Proc. Amer. Math. Soc. **145** (2017), no. 9, 3689–3694,
  doi:10.1090/proc/13582.

## Tags

Waldschmidt constant, Demailly's bound, symbolic powers, very general points, grid configurations,
projective space
-/

open Projectivization

namespace PaperLib.Projectivization

public section

universe u

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Binomial Criterion and Demailly's Bound at Order Three for `s ≥ 3 ^ N` -/

section DemaillyThreePow

/-- **Binomial criterion for Demailly's bound at very general points**: over an uncountable field
`K` (`1 ≤ N`, `1 ≤ m`), if `s * (N + m - 1).choose N < (N + d).choose N` and
`(d + N - 1) / (m + N - 1) ≤ veryGeneralWaldschmidt K N s`, then very general `s`-tuples of
points in `ℙ^N_K` satisfy `Ideal.SatisfiesDemaillyBound N (pointSetIdeal a) m`. -/
theorem holdsForVeryGeneralPoints_satisfiesDemaillyBound_of_binom
    {K : Type u} [Field K] [Uncountable K] {N s m d : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hlt : s * (N + m - 1).choose N < (N + d).choose N)
    (hwal : ((d : ℝ) + (N : ℝ) - 1) / ((m : ℝ) + (N : ℝ) - 1) ≤
      veryGeneralWaldschmidt K N s) :
    HoldsForVeryGeneralPoints K N s
      (fun a ↦ Ideal.SatisfiesDemaillyBound N (pointSetIdeal a) m) := by
  refine (le_veryGeneralWaldschmidt_iff.mp hwal).mono fun a ha ↦ ?_
  rw [Ideal.satisfiesDemaillyBound_iff]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hden_pos : (0 : ℝ) < (m : ℝ) + (N : ℝ) - 1 := by linarith
  have hinit :
      ((((pointSetIdeal a).minimalSymbolicPow m).initialDegree
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat : ℝ) ≤ (d : ℝ) :=
    Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast
      (initialDegree_minimalSymbolicPow_le_of_lt_choose a hlt))
  have hdiv :
      (((((pointSetIdeal a).minimalSymbolicPow m).initialDegree
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat : ℝ) + (N : ℝ) - 1) /
        ((m : ℝ) + (N : ℝ) - 1) ≤
        ((d : ℝ) + (N : ℝ) - 1) / ((m : ℝ) + (N : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) hden_pos.le
  exact hdiv.trans ha

private lemma choose_three_mul_six (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hfact : Nat.factorial 3 = 6 := by decide
  have hdesc : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  rw [hfact, hdesc] at h
  linarith

private lemma choose_four_mul_twentyfour (n : ℕ) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  have hfact : Nat.factorial 4 = 24 := by decide
  have hdesc : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  rw [hfact, hdesc] at h
  linarith

private lemma binomial_demailly_three_dim_three {k : ℕ} (hk : 4 ≤ k) :
    (k + 1) ^ 3 * (3 + 2).choose 3 < (k * (3 + 2) + 1).choose 3 := by
  have hc5 : (3 + 2).choose 3 = 10 := by decide
  rw [hc5, show k * (3 + 2) + 1 = 5 * k + 1 by omega]
  rw [← Nat.mul_lt_mul_left (by decide : 0 < 6)]
  have hrhs := choose_three_mul_six (5 * k + 1)
  rw [show 5 * k + 1 - 1 = 5 * k by omega, show 5 * k + 1 - 2 = 5 * k - 1 by omega] at hrhs
  rw [hrhs]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 5 * (t + 4) - 1 = 5 * t + 19 by omega]
  have hid : (5 * (t + 4) + 1) * (5 * (t + 4)) * (5 * t + 19) =
      6 * ((t + 4 + 1) ^ 3 * 10) + (65 * t ^ 3 + 600 * t ^ 2 + 1495 * t + 480) := by ring
  omega

private lemma binomial_demailly_three_dim_four {k : ℕ} (hk : 3 ≤ k) :
    (k + 1) ^ 4 * (4 + 2).choose 4 < (k * (4 + 2) + 1).choose 4 := by
  have hc6 : (4 + 2).choose 4 = 15 := by decide
  rw [hc6, show k * (4 + 2) + 1 = 6 * k + 1 by omega]
  rw [← Nat.mul_lt_mul_left (by decide : 0 < 24)]
  have hrhs := choose_four_mul_twentyfour (6 * k + 1)
  rw [show 6 * k + 1 - 1 = 6 * k by omega,
    show 6 * k + 1 - 2 = 6 * k - 1 by omega,
    show 6 * k + 1 - 3 = 6 * k - 2 by omega] at hrhs
  rw [hrhs]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 6 * (t + 3) - 1 = 6 * t + 17 by omega,
    show 6 * (t + 3) - 2 = 6 * t + 16 by omega]
  have hid : (6 * (t + 3) + 1) * (6 * (t + 3)) * (6 * t + 17) * (6 * t + 16) =
      24 * ((t + 3 + 1) ^ 4 * 15) +
        (936 * t ^ 4 + 9360 * t ^ 3 + 31500 * t ^ 2 + 35940 * t + 864) := by ring
  omega

private lemma binomial_demailly_three_poly_step {N k : ℕ} (hN : 4 ≤ N) (hk : 3 ≤ k) :
    (k + 1) * (N + 3) * (k * (N + 2) + 3 - N) * (k * (N + 2) + 2 - N) ≤
      (k * (N + 3) + 1) * (k * (N + 2) + 3) * (k * (N + 2) + 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hge1 : n + 4 ≤ (m + 3) * (n + 4 + 2) + 3 := by nlinarith
  have hge2 : n + 4 ≤ (m + 3) * (n + 4 + 2) + 2 := by nlinarith
  zify [hge1, hge2]
  have hdiff :
      (((m + 3 : ℤ) * (n + 4 + 3) + 1) * ((m + 3) * (n + 4 + 2) + 3) *
          ((m + 3) * (n + 4 + 2) + 2)) -
        ((m + 3 + 1) * (n + 4 + 3) * ((m + 3) * (n + 4 + 2) + 3 - (n + 4)) *
          ((m + 3) * (n + 4 + 2) + 2 - (n + 4))) =
        (m : ℤ) ^ 2 * n ^ 3 + 16 * m ^ 2 * n ^ 2 + 80 * m ^ 2 * n + 120 * m ^ 2 +
          7 * m * n ^ 3 + 115 * m * n ^ 2 + 591 * m * n + 904 * m +
          11 * n ^ 3 + 191 * n ^ 2 + 1030 * n + 1624 := by ring
  have hpos : (0 : ℤ) ≤
      (m : ℤ) ^ 2 * n ^ 3 + 16 * m ^ 2 * n ^ 2 + 80 * m ^ 2 * n + 120 * m ^ 2 +
        7 * m * n ^ 3 + 115 * m * n ^ 2 + 591 * m * n + 904 * m +
        11 * n ^ 3 + 191 * n ^ 2 + 1030 * n + 1624 := by positivity
  linarith [hdiff, hpos]

private lemma binomial_demailly_three_four_le {N k : ℕ} (hN : 4 ≤ N) (hk : 3 ≤ k) :
    (k + 1) ^ N * (N + 2).choose N < (k * (N + 2) + 1).choose N := by
  induction N, hN using Nat.le_induction with
  | base => exact binomial_demailly_three_dim_four hk
  | succ N hN ih =>
    set A : ℕ := k * (N + 2) + 1
    set B : ℕ := k * (N + 3)
    have hNA : N + 2 ≤ A := by
      have : 3 * (N + 2) ≤ k * (N + 2) := Nat.mul_le_mul_right (N + 2) hk
      omega
    have hA2_pos : 0 < A + 2 - N := by omega
    have hA1_pos : 0 < A + 1 - N := by omega
    have hscale_pos : 0 < (N + 1) * (A + 2 - N) * (A + 1 - N) := by positivity
    rw [← Nat.mul_lt_mul_right hscale_pos]
    -- Step 1: relate `(A + 2).choose N` and `(B + 1).choose (N + 1)` to `A.choose N`, `B.choose N`.
    have hchoose_A1 : (A + 1).choose N * (A + 1 - N) = (A + 1) * A.choose N :=
      (Nat.choose_mul_succ_eq A N).symm.trans (mul_comm _ _)
    have hchoose_A2 : (A + 2).choose N * (A + 2 - N) = (A + 2) * (A + 1).choose N :=
      (Nat.choose_mul_succ_eq (A + 1) N).symm.trans (mul_comm _ _)
    have hchoose_prod : (A + 2 - N) * (A + 1 - N) * (A + 2).choose N =
        (A + 2) * (A + 1) * A.choose N := by
      calc (A + 2 - N) * (A + 1 - N) * (A + 2).choose N
          = (A + 1 - N) * ((A + 2).choose N * (A + 2 - N)) := by ring
        _ = (A + 1 - N) * ((A + 2) * (A + 1).choose N) := by rw [hchoose_A2]
        _ = (A + 2) * ((A + 1).choose N * (A + 1 - N)) := by ring
        _ = (A + 2) * ((A + 1) * A.choose N) := by rw [hchoose_A1]
        _ = (A + 2) * (A + 1) * A.choose N := by ring
    have hAB : A + 2 ≤ B := by
      have hk_mul : k * (N + 2) + 3 ≤ k * (N + 2) + k := Nat.add_le_add_left hk (k * (N + 2))
      have hB_eq : B = k * (N + 2) + k := by dsimp [B]; ring
      rw [hB_eq]
      omega
    have hle_AB : (A + 2).choose N ≤ B.choose N := Nat.choose_le_choose N hAB
    have hchoose_B1 : (B + 1).choose (N + 1) * (N + 1) = (B + 1) * B.choose N :=
      (Nat.add_one_mul_choose_eq B N).symm
    -- Step 2: apply the polynomial inequality comparing the `(N + 1)`-st step multipliers.
    have hpoly := binomial_demailly_three_poly_step hN hk
    have hpoly' : (k + 1) * (N + 3) * (A + 2 - N) * (A + 1 - N) ≤
        (B + 1) * (A + 2) * (A + 1) := by
      simpa only [A, B, show k * (N + 2) + 1 + 2 - N = k * (N + 2) + 3 - N by omega,
        show k * (N + 2) + 1 + 1 - N = k * (N + 2) + 2 - N by omega,
        show k * (N + 2) + 1 + 2 = k * (N + 2) + 3 by omega,
        show k * (N + 2) + 1 + 1 = k * (N + 2) + 2 by omega] using hpoly
    have hfactor_pos : 0 < (k + 1) * (N + 3) * (A + 2 - N) * (A + 1 - N) := by positivity
    have hstep1 :
        (k + 1) ^ (N + 1) * (N + 1 + 2).choose (N + 1) * ((N + 1) * (A + 2 - N) * (A + 1 - N)) =
          ((k + 1) ^ N * (N + 2).choose N) *
            ((k + 1) * (N + 3) * (A + 2 - N) * (A + 1 - N)) := by
      rw [show N + 1 + 2 = N + 3 by omega, pow_succ]
      calc ((k + 1) ^ N * (k + 1)) * (N + 3).choose (N + 1) *
              ((N + 1) * (A + 2 - N) * (A + 1 - N))
          = (k + 1) ^ N * ((N + 3).choose (N + 1) * (N + 1)) *
              ((k + 1) * (A + 2 - N) * (A + 1 - N)) := by ring
        _ = (k + 1) ^ N * ((N + 3) * (N + 2).choose N) *
              ((k + 1) * (A + 2 - N) * (A + 1 - N)) := by
            rw [← Nat.add_one_mul_choose_eq (N + 2) N]
        _ = ((k + 1) ^ N * (N + 2).choose N) *
              ((k + 1) * (N + 3) * (A + 2 - N) * (A + 1 - N)) := by ring
    have hstep2 :
        A.choose N * ((B + 1) * (A + 2) * (A + 1)) ≤
          (B + 1).choose (N + 1) * ((N + 1) * (A + 2 - N) * (A + 1 - N)) := by
      calc A.choose N * ((B + 1) * (A + 2) * (A + 1))
          = (B + 1) * ((A + 2) * (A + 1) * A.choose N) := by ring
        _ = (B + 1) * ((A + 2 - N) * (A + 1 - N) * (A + 2).choose N) := by rw [← hchoose_prod]
        _ ≤ (B + 1) * ((A + 2 - N) * (A + 1 - N) * B.choose N) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle_AB)
        _ = ((B + 1) * B.choose N) * ((A + 2 - N) * (A + 1 - N)) := by ring
        _ = ((B + 1).choose (N + 1) * (N + 1)) * ((A + 2 - N) * (A + 1 - N)) := by
            rw [← hchoose_B1]
        _ = (B + 1).choose (N + 1) * ((N + 1) * (A + 2 - N) * (A + 1 - N)) := by ring
    -- Step 3: chain the induction hypothesis with the polynomial comparison.
    have hlt_mid :
        ((k + 1) ^ N * (N + 2).choose N) * ((k + 1) * (N + 3) * (A + 2 - N) * (A + 1 - N)) <
          A.choose N * ((k + 1) * (N + 3) * (A + 2 - N) * (A + 1 - N)) :=
      Nat.mul_lt_mul_of_pos_right ih hfactor_pos
    have hle_mid :
        A.choose N * ((k + 1) * (N + 3) * (A + 2 - N) * (A + 1 - N)) ≤
          A.choose N * ((B + 1) * (A + 2) * (A + 1)) :=
      Nat.mul_le_mul_left _ hpoly'
    rw [show k * (N + 1 + 2) + 1 = B + 1 by dsimp [B]]
    exact hstep1.symm ▸ (hlt_mid.trans_le (hle_mid.trans hstep2))

private lemma binomial_demailly_three_ineq {N k : ℕ} (hN : 3 ≤ N) (hk : 3 ≤ k)
    (hne : ¬ (N = 3 ∧ k = 3)) :
    (k + 1) ^ N * (N + 2).choose N < (k * (N + 2) + 1).choose N := by
  rcases eq_or_lt_of_le hN with rfl | hN4
  · have hk4 : 4 ≤ k := by omega
    exact binomial_demailly_three_dim_three hk4
  · exact binomial_demailly_three_four_le hN4 hk

/-- **Demailly's bound at order `3` for `s ≥ 3 ^ N` very general points**: over an uncountable field
`K`, whenever `3 ≤ N` and `3 ^ N ≤ s`, very general `s`-tuples of points in `ℙ^N_K` satisfy
`Ideal.SatisfiesDemaillyBound N (pointSetIdeal a) 3`. -/
theorem holdsForVeryGeneralPoints_demaillyThree_of_pow_three_le
    {K : Type u} [Field K] [Uncountable K] {N s : ℕ}
    (hN : 3 ≤ N) (hs : 3 ^ N ≤ s) :
    HoldsForVeryGeneralPoints K N s
      (fun a ↦ Ideal.SatisfiesDemaillyBound N (pointSetIdeal a) 3) := by
  classical
  -- Step 1: pick maximal `k ≥ 3` with `k ^ N ≤ s`, giving `k ≤ veryGeneralWaldschmidt K N s`.
  let S : Finset ℕ := (Finset.range (s + 1)).filter fun j ↦ j ^ N ≤ s
  have h3_le_s : 3 ≤ s := le_trans (by omega : 3 ≤ 3 ^ 3)
    ((Nat.pow_le_pow_right (by omega) hN).trans hs)
  have h3_mem : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs⟩
  let k : ℕ := S.max' ⟨3, h3_mem⟩
  have hk_mem := Finset.max'_mem S ⟨3, h3_mem⟩
  have hk3 : 3 ≤ k := Finset.le_max' S 3 h3_mem
  have hks : k ^ N ≤ s := (Finset.mem_filter.mp hk_mem).2
  have hs_lt : s < (k + 1) ^ N := by
    by_contra! hle
    have hk1_le_s : k + 1 ≤ s :=
      (Nat.le_self_pow (by omega : N ≠ 0) (k + 1)).trans hle
    have hk1_mem : k + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have hle_max := Finset.le_max' S (k + 1) hk1_mem
    omega
  have hk_wal : (k : ℝ) ≤ veryGeneralWaldschmidt K N s :=
    veryGeneralWaldschmidt_pow_ge (by omega : 1 ≤ N) hks
  -- Step 2: handle the exceptional pair `(N, k) = (3, 3)` (`27 ≤ s ≤ 63`), splitting at `s = 55`.
  by_cases h33 : N = 3 ∧ k = 3
  · rcases h33 with ⟨rfl, hk_eq⟩
    rw [hk_eq] at hk_wal hs_lt
    by_cases hs55 : s ≤ 55
    · refine holdsForVeryGeneralPoints_satisfiesDemaillyBound_of_binom (d := 13)
        (by omega) (by omega) ?_ ?_
      · have hc5 : (3 + 3 - 1).choose 3 = 10 := by decide
        have hc16 : (3 + 13).choose 3 = 560 := by decide
        rw [hc5, hc16]
        omega
      · norm_num
        exact hk_wal
    · refine holdsForVeryGeneralPoints_satisfiesDemaillyBound_of_binom (d := 14)
        (by omega) (by omega) ?_ ?_
      · have hc5 : (3 + 3 - 1).choose 3 = 10 := by decide
        have hc17 : (3 + 14).choose 3 = 680 := by decide
        have : s < 64 := by simpa using hs_lt
        rw [hc5, hc17]
        omega
      · let r : Fin 4 → ℕ := ![16, 16, 16, 1]
        let a : Fin 4 → ℝ := ![4, 4, 4, 1]
        have hdecomp := veryGeneralWaldschmidt_decomposition (K := K) (N := 3) (k := 3)
          (by omega) (by omega) r a
          (fun j ↦ by
            fin_cases j
            · exact veryGeneralWaldschmidt_pow_ge (by omega : 1 ≤ 2) (by norm_num : 4 ^ 2 ≤ 16)
            · exact veryGeneralWaldschmidt_pow_ge (by omega : 1 ≤ 2) (by norm_num : 4 ^ 2 ≤ 16)
            · exact veryGeneralWaldschmidt_pow_ge (by omega : 1 ≤ 2) (by norm_num : 4 ^ 2 ≤ 16)
            · exact (veryGeneralWaldschmidt_one (K := K) (by omega : 1 ≤ 2)).ge)
          (fun j ↦ by fin_cases j <;> norm_num [a])
          (by norm_num [a])
        have hsum_r : ∑ j : Fin 4, r j = 49 := by
          simp [r, Fin.sum_univ_four]
        have hsum_a : (1 - ∑ j : Fin 3, (a j.castSucc)⁻¹) * a (Fin.last 3) + ((3 : ℕ) : ℝ) =
            13 / 4 := by
          norm_num [a, Fin.sum_univ_three]
        rw [hsum_r, hsum_a] at hdecomp
        have hmono := hdecomp.trans (veryGeneralWaldschmidt_mono_points (by omega : 1 ≤ 3)
          (by omega : 49 ≤ s))
        linarith
  -- Step 3: deduce the general case `(N, k) ≠ (3, 3)` from the inductive binomial inequality.
  · have hineq := binomial_demailly_three_ineq hN hk3 h33
    have hNk_le : N ≤ k * (N + 2) + 1 := by
      have : 3 * (N + 2) ≤ k * (N + 2) := Nat.mul_le_mul_right (N + 2) hk3
      omega
    let d : ℕ := k * (N + 2) + 1 - N
    have hNd : N + d = k * (N + 2) + 1 := by omega
    refine holdsForVeryGeneralPoints_satisfiesDemaillyBound_of_binom (d := d)
      (by omega) (by omega) ?_ ?_
    · rw [show N + 3 - 1 = N + 2 by omega, hNd]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hs_lt.le) hineq
    · have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hd_cast : (d : ℝ) + (N : ℝ) - 1 = (k : ℝ) * ((N : ℝ) + 2) := by
        have h1 : ((d + N : ℕ) : ℝ) = ((k * (N + 2) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show d + N = k * (N + 2) + 1 by omega)
        push_cast at h1 ⊢
        linarith
      have hden_eq : ((3 : ℕ) : ℝ) + (N : ℝ) - 1 = (N : ℝ) + 2 := by
        norm_num
        ring
      rw [hden_eq, hd_cast, mul_div_cancel_right₀ _ hN2_pos.ne']
      exact hk_wal

end DemaillyThreePow

/-! ### 2. Inductive Dyadic-Multiple Waldschmidt Lower Bound -/

section TwoPowMulAddOne

/-- **Dyadic-multiple lower bound on the very general Waldschmidt constant**: over an uncountable
field `K`, for every `N ≥ 2`, `2 * (N + 1) / N ≤ veryGeneralWaldschmidt K N ((N + 1) * 2 ^ N)`. -/
theorem veryGeneralWaldschmidt_two_pow_mul_add_one
    {K : Type u} [Field K] [Uncountable K] {N : ℕ} (hN : 2 ≤ N) :
    (2 : ℝ) * ((N : ℝ) + 1) / (N : ℝ) ≤ veryGeneralWaldschmidt K N ((N + 1) * 2 ^ N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h9 : 3 ^ 2 ≤ (2 + 1) * 2 ^ 2 := by decide
    have h3 : (3 : ℝ) ≤ veryGeneralWaldschmidt K 2 ((2 + 1) * 2 ^ 2) := by
      simpa using veryGeneralWaldschmidt_pow_ge (K := K) (by omega : 1 ≤ 2) h9
    have hval : (2 : ℝ) * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = 3 := by norm_num
    rw [hval]
    exact h3
  | succ M hM ih =>
    -- Step 1: decompose across three blocks of sizes `(M + 1) * 2^M`, `(M + 1) * 2^M`, and `2^M`.
    let r : Fin 3 → ℕ := ![(M + 1) * 2 ^ M, (M + 1) * 2 ^ M, 2 ^ M]
    let a : Fin 3 → ℝ := ![2 * ((M : ℝ) + 1) / (M : ℝ), 2 * ((M : ℝ) + 1) / (M : ℝ), 2]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
      linarith
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    have ha_bounds : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) / (M : ℝ) ∧
        2 * ((M : ℝ) + 1) / (M : ℝ) ≤ 3 := by
      constructor
      · rw [le_div_iff₀ hM_pos]; linarith
      · rw [div_le_iff₀ hM_pos]; linarith
    have hdecomp := veryGeneralWaldschmidt_decomposition (K := K) (N := M + 1) (k := 2)
      (by omega) (by omega) r a
      (fun j ↦ by
        fin_cases j
        · exact ih
        · exact ih
        · exact veryGeneralWaldschmidt_pow_ge (by omega : 1 ≤ M) le_rfl)
      (fun j ↦ by
        fin_cases j
        · simpa [a, show (2 : ℝ) + 1 = 3 by norm_num] using ha_bounds
        · simpa [a, show (2 : ℝ) + 1 = 3 by norm_num] using ha_bounds)
      (by norm_num [a])
    -- Step 2: simplify the LHS to `2(M + 2)/(M + 1)` and apply point-count monotonicity.
    have hsum_r : ∑ j : Fin 3, r j ≤ (M + 1 + 1) * 2 ^ (M + 1) := by
      simp only [r, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [pow_succ']
      nlinarith [Nat.one_le_pow M 2 (by decide : 0 < 2)]
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hlhs : (1 - ∑ j : Fin 2, (a j.castSucc)⁻¹) * a (Fin.last 2) + ((2 : ℕ) : ℝ) =
        (2 : ℝ) * (((M + 1 : ℕ) : ℝ) + 1) / ((M + 1 : ℕ) : ℝ) := by
      simp only [a, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, Fin.last,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      field_simp [hM_pos.ne', hM1_pos.ne']
      ring
    rw [hlhs] at hdecomp
    exact hdecomp.trans (veryGeneralWaldschmidt_mono_points (by omega : 1 ≤ M + 1) hsum_r)

end TwoPowMulAddOne

/-! ### 3. Grid Point Configurations over Arbitrary Fields -/

section GridPoints

/-- Coordinate tuple of `s` projective points in `ℙ^N_K` embedding the `k ^ N`-point affine grid
`{ (1, t (c 0), ..., t (c (N - 1))) | c : Fin N → Fin k }` via `finFunctionFinEquiv` in the
first `k ^ N` positions and padding the remaining `s - k ^ N` positions with the first grid point
when `0 < k ^ N` (or `(1, 0, ..., 0)` when `k ^ N = 0`). -/
noncomputable def gridPointsTuple {K : Type u} [Field K] (N k s : ℕ) (t : Fin k → K)
    (hk : k ^ N ≤ s) : Fin s → Fin (N + 1) → K :=
  let g : Fin (k ^ N) → Fin (N + 1) → K := fun idx ↦
    Fin.cons (1 : K) (fun j ↦ t (finFunctionFinEquiv.symm idx j))
  fun i ↦
    match finSumFinEquiv.symm (Fin.cast (Nat.add_sub_cancel' hk).symm i) with
    | Sum.inl idx => g idx
    | Sum.inr _ => if h0 : 0 < k ^ N then g ⟨0, h0⟩ else Fin.cons (1 : K) (fun _ ↦ 0)

/-- Every row of `PaperLib.Projectivization.gridPointsTuple` has coordinate `0` equal to `1`. -/
@[simp]
theorem gridPointsTuple_zero {K : Type u} [Field K] (N k s : ℕ) (t : Fin k → K)
    (hk : k ^ N ≤ s) (i : Fin s) :
    gridPointsTuple N k s t hk i 0 = 1 := by
  dsimp only [gridPointsTuple]
  cases finSumFinEquiv.symm (Fin.cast (Nat.add_sub_cancel' hk).symm i) with
  | inl idx => simp
  | inr _ =>
    split_ifs <;> simp

/-- Every `PaperLib.Projectivization.gridPointsTuple` is a nonzero coordinate tuple. -/
theorem isNonzeroCoordTuple_gridPointsTuple {K : Type u} [Field K] (N k s : ℕ) (t : Fin k → K)
    (hk : k ^ N ≤ s) :
    IsNonzeroCoordTuple (gridPointsTuple N k s t hk) :=
  isNonzeroCoordTuple_iff.mpr fun i h0 ↦ by
    have h := congrFun h0 0
    simp at h

/-- On the first `k ^ N` indices, `PaperLib.Projectivization.gridPointsTuple` evaluates at the
grid index `c : Fin N → Fin k` to the homogeneous coordinate vector
`Fin.cons 1 (fun j ↦ t (c j))`. -/
theorem gridPointsTuple_castLE {K : Type u} [Field K] (N k s : ℕ) (t : Fin k → K)
    (hk : k ^ N ≤ s) (c : Fin N → Fin k) :
    gridPointsTuple N k s t hk (Fin.castLE hk (finFunctionFinEquiv c)) =
      Fin.cons (1 : K) (fun j ↦ t (c j)) := by
  dsimp only [gridPointsTuple]
  have hcast : Fin.cast (Nat.add_sub_cancel' hk).symm
      (Fin.castLE hk (finFunctionFinEquiv c)) =
      finSumFinEquiv (Sum.inl (finFunctionFinEquiv c)) := by
    ext
    simp
  rw [hcast, Equiv.symm_apply_apply]
  simp

private lemma totalDegree_prod_of_isDomain {ι σ R : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hfi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hprod : ∏ j ∈ s, f j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [MvPolynomial.totalDegree_mul_of_isDomain hfi hprod,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma totalDegree_pow_of_isDomain {σ R : Type*} [CommRing R] [IsDomain R]
    {f : MvPolynomial σ R} (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).totalDegree = n * f.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero n hf) hf, ih,
      Nat.succ_mul]

private lemma eval_finSuccEquiv_C {K : Type u} [Field K] {N : ℕ} (a : K)
    (f : MvPolynomial (Fin (N + 1)) K) :
    (MvPolynomial.finSuccEquiv K N f).eval (MvPolynomial.C a) =
      MvPolynomial.aeval (Fin.cases (MvPolynomial.C a) MvPolynomial.X) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg => simp [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, Polynomial.eval_mul, hf]
    cases i using Fin.cases with
    | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma totalDegree_aeval_le_of_totalDegree_le_one {σ τ R : Type*} [CommSemiring R]
    (φ : σ → MvPolynomial τ R) (hφ : ∀ i, (φ i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (MvPolynomial.aeval φ f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ α.support, ((φ i) ^ α i).totalDegree
      ≤ ∑ i ∈ α.support, α i * (φ i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ α.support, α i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa using Nat.mul_le_mul_left (α i) (hφ i)
    _ = α.degree := (Finsupp.degree_apply α).symm
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hα

private lemma linear_sub_C_ne_zero {K : Type u} [Field K] {N : ℕ} (a : K) :
    (MvPolynomial.X (0 : Fin (N + 1)) - MvPolynomial.C a) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin (N + 1) ↦ a + 1)) h0
  simp at hev

private lemma linear_sub_C_totalDegree {K : Type u} [Field K] {N : ℕ} (a : K) :
    (MvPolynomial.X (0 : Fin (N + 1)) - MvPolynomial.C a).totalDegree = 1 := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · simp
  · have hne : (0 : Fin (N + 1) →₀ ℕ) ≠ Finsupp.single 0 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    have hsupp : Finsupp.single (0 : Fin (N + 1)) 1 ∈
        (MvPolynomial.X (0 : Fin (N + 1)) - MvPolynomial.C a).support := by
      rw [MvPolynomial.mem_support_iff]
      simp [MvPolynomial.coeff_X, hne]
    simpa using MvPolynomial.le_totalDegree hsupp

private lemma finSuccEquiv_symm_X_sub_C_pow {K : Type u} [Field K] {N : ℕ} (a : K) (r : ℕ) :
    (MvPolynomial.finSuccEquiv K N).symm
        ((Polynomial.X - Polynomial.C (MvPolynomial.C a)) ^ r) =
      (MvPolynomial.X 0 - MvPolynomial.C a) ^ r := by
  let e := MvPolynomial.finSuccEquiv K N
  rw [map_pow, map_sub]
  have hX : e.symm Polynomial.X = MvPolynomial.X (0 : Fin (N + 1)) := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]
  have hC : e.symm (Polynomial.C (MvPolynomial.C a)) = MvPolynomial.C a := by
    change e.symm (algebraMap K (Polynomial (MvPolynomial (Fin N) K)) a) =
      algebraMap K (MvPolynomial (Fin (N + 1)) K) a
    exact e.symm.commutes a
  rw [hX, hC]

private lemma rootMultiplicity_factor_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} (c : Fin k → R) {p q : Polynomial R} (hp0 : p ≠ 0)
    (hpq : p = (∏ i : Fin k, (Polynomial.X - Polynomial.C (c i)) ^ p.rootMultiplicity (c i)) * q)
    (i : Fin k) : q.eval (c i) ≠ 0 := by
  intro h0
  let fac : Fin k → Polynomial R :=
    fun j ↦ (Polynomial.X - Polynomial.C (c j)) ^ p.rootMultiplicity (c j)
  have hq0 : q ≠ 0 := fun h ↦ hp0 (by rw [hpq, h, mul_zero])
  have hpos : 0 < q.rootMultiplicity (c i) := (Polynomial.rootMultiplicity_pos hq0).mpr h0
  have hp_split : p = fac i * ((∏ j ∈ Finset.univ.erase i, fac j) * q) := by
    rw [hpq, ← Finset.mul_prod_erase Finset.univ fac (Finset.mem_univ i), mul_assoc]
  have hmul_ne1 : fac i * ((∏ j ∈ Finset.univ.erase i, fac j) * q) ≠ 0 := by
    rw [← hp_split]; exact hp0
  have hmul_ne2 : (∏ j ∈ Finset.univ.erase i, fac j) * q ≠ 0 :=
    right_ne_zero_of_mul hmul_ne1
  have hmult := Polynomial.rootMultiplicity_mul (x := c i) hmul_ne1
  rw [← hp_split, Polynomial.rootMultiplicity_mul hmul_ne2,
    Polynomial.rootMultiplicity_X_sub_C_pow] at hmult
  omega

private lemma orderAt_prod_linear_sub_C {K : Type u} [Field K] {N k : ℕ} {t : Fin k → K}
    (ht : Function.Injective t) (r : Fin k → ℕ) (i₀ : Fin k) (y : Fin N → K) :
    (∏ i : Fin k, (MvPolynomial.X (0 : Fin (N + 1)) - MvPolynomial.C (t i)) ^ r i).orderAt
        (Fin.cons (t i₀) y) = (r i₀ : ℕ∞) := by
  set x : Fin (N + 1) → K := Fin.cons (t i₀) y
  have hx0 : x 0 = t i₀ := Fin.cons_zero _ _
  rw [MvPolynomial.orderAt_prod]
  have hterm : ∀ i : Fin k,
      ((MvPolynomial.X (0 : Fin (N + 1)) - MvPolynomial.C (t i)) ^ r i).orderAt x =
        if i = i₀ then (r i₀ : ℕ∞) else 0 := fun i ↦ by
    rw [MvPolynomial.orderAt_pow]
    split_ifs with hii
    · subst hii
      rw [← hx0, MvPolynomial.orderAt_X_sub_C, nsmul_one]
    · have hev_ne :
          MvPolynomial.eval x (MvPolynomial.X (0 : Fin (N + 1)) - MvPolynomial.C (t i)) ≠ 0 := by
        simp only [x, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.cons_zero]
        exact sub_ne_zero.mpr (ht.ne (Ne.symm hii))
      rw [MvPolynomial.orderAt_eq_zero_iff.mpr hev_ne, smul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma affine_grid_totalDegree_ge {K : Type u} [Field K] :
    ∀ (N k m : ℕ), 1 ≤ k → ∀ (t : Fin k → K), Function.Injective t →
      ∀ g : MvPolynomial (Fin N) K, g ≠ 0 →
        (∀ c : Fin N → Fin k, (m : ℕ∞) ≤ g.orderAt (fun j ↦ t (c j))) →
        k * m ≤ g.totalDegree
  | 0, k, m, _, t, _, g, hg0, hvanish => by
    obtain ⟨c₀, rfl⟩ := MvPolynomial.C_surjective (Fin 0) g
    have hc₀ : c₀ ≠ 0 := fun h ↦ hg0 (by simp [h])
    have hord := hvanish Fin.elim0
    rw [MvPolynomial.orderAt_C_of_ne_zero hc₀] at hord
    have hm0 : m = 0 := by exact_mod_cast le_antisymm hord bot_le
    simp [hm0]
  | N + 1, k, m, hk1, t, ht, g, hg0, hvanish => by
    classical
    -- Step 1: view `g` as a univariate polynomial in `X 0` and extract `(X 0 - t i) ^ r i`.
    let e := MvPolynomial.finSuccEquiv K N
    let p : Polynomial (MvPolynomial (Fin N) K) := e g
    have hp0 : p ≠ 0 := fun h ↦ hg0 (e.injective (by simp [p, h]))
    let c : Fin k → MvPolynomial (Fin N) K := fun i ↦ MvPolynomial.C (t i)
    let r : Fin k → ℕ := fun i ↦ p.rootMultiplicity (c i)
    let fac : Fin k → Polynomial (MvPolynomial (Fin N) K) :=
      fun i ↦ (Polynomial.X - Polynomial.C (c i)) ^ r i
    have hcop : Pairwise fun i j : Fin k ↦ IsCoprime (fac i) (fac j) := fun i j hij ↦ by
      refine IsCoprime.pow (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_)
      have hne : t i - t j ≠ 0 := sub_ne_zero.mpr (ht.ne hij)
      change IsUnit (MvPolynomial.C (t i) - MvPolynomial.C (t j))
      rw [← map_sub]
      exact (IsUnit.mk0 (t i - t j) hne).map MvPolynomial.C
    have hdvd : (∏ i : Fin k, fac i) ∣ p :=
      Finset.prod_dvd_of_coprime (hcop.set_pairwise _)
        fun i _ ↦ Polynomial.pow_rootMultiplicity_dvd p (c i)
    obtain ⟨q, hpq⟩ := hdvd
    have hq_eval_ne : ∀ i : Fin k, q.eval (c i) ≠ 0 :=
      rootMultiplicity_factor_eval_ne_zero c hp0 hpq
    -- Step 2: pull the factorization `g = A * B` back to `MvPolynomial (Fin (N + 1)) K`.
    let L : Fin k → MvPolynomial (Fin (N + 1)) K :=
      fun i ↦ MvPolynomial.X 0 - MvPolynomial.C (t i)
    let A : MvPolynomial (Fin (N + 1)) K := ∏ i : Fin k, L i ^ r i
    let B : MvPolynomial (Fin (N + 1)) K := e.symm q
    have hg_eq : g = A * B := by
      have h1 := congrArg e.symm hpq
      rw [AlgEquiv.symm_apply_apply, map_mul, map_prod] at h1
      simpa only [A, B, L, fac, c, e, finSuccEquiv_symm_X_sub_C_pow] using h1
    have hA0 : A ≠ 0 := fun h ↦ hg0 (by rw [hg_eq, h, zero_mul])
    have hB0 : B ≠ 0 := fun h ↦ hg0 (by rw [hg_eq, h, mul_zero])
    have hA_deg : A.totalDegree = ∑ i : Fin k, r i := by
      rw [totalDegree_prod_of_isDomain fun i _ ↦ pow_ne_zero (r i) (linear_sub_C_ne_zero (t i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [totalDegree_pow_of_isDomain (linear_sub_C_ne_zero (t i)),
        linear_sub_C_totalDegree (t i), mul_one]
    have hg_deg : g.totalDegree = (∑ i : Fin k, r i) + B.totalDegree := by
      rw [hg_eq, MvPolynomial.totalDegree_mul_of_isDomain hA0 hB0, hA_deg]
    -- Step 3: pick `i₀` minimizing `r i`; either `m ≤ r i₀` or specialize `B` at `X 0 = t i₀`.
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin k)) r ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
    have hk_ri₀ : k * r i₀ ≤ ∑ i : Fin k, r i := by
      calc k * r i₀ = ∑ _i : Fin k, r i₀ := by simp
        _ ≤ ∑ i : Fin k, r i := Finset.sum_le_sum fun i _ ↦ hi₀_min i (Finset.mem_univ i)
    by_cases hm_le : m ≤ r i₀
    · calc k * m ≤ k * r i₀ := Nat.mul_le_mul_left k hm_le
        _ ≤ ∑ i : Fin k, r i := hk_ri₀
        _ ≤ g.totalDegree := by rw [hg_deg]; exact Nat.le_add_right _ _
    · have hlt : r i₀ < m := Nat.lt_of_not_ge hm_le
      let h : MvPolynomial (Fin N) K := q.eval (c i₀)
      have hh0 : h ≠ 0 := hq_eval_ne i₀
      have hh_eq : h = MvPolynomial.aeval (Fin.cases (c i₀) MvPolynomial.X) B := by
        dsimp only [h, B, c]
        rw [← eval_finSuccEquiv_C, AlgEquiv.apply_symm_apply]
      have hh_deg : h.totalDegree ≤ B.totalDegree := by
        rw [hh_eq]
        refine totalDegree_aeval_le_of_totalDegree_le_one _ (fun i ↦ ?_) B
        cases i using Fin.cases with
        | zero => simp [c]
        | succ j => simp [MvPolynomial.totalDegree_X]
      have hh_vanish : ∀ d : Fin N → Fin k,
          ((m - r i₀ : ℕ) : ℕ∞) ≤ h.orderAt (fun j ↦ t (d j)) := fun d ↦ by
        let y : Fin N → K := fun j ↦ t (d j)
        let x : Fin (N + 1) → K := Fin.cons (t i₀) y
        have hx_grid : x = fun j ↦ t ((Fin.cons i₀ d : Fin (N + 1) → Fin k) j) := by
          ext j; cases j using Fin.cases <;> simp [x, y]
        have hg_ord : (m : ℕ∞) ≤ g.orderAt x :=
          hx_grid ▸ hvanish (Fin.cons i₀ d : Fin (N + 1) → Fin k)
        have hA_ord : A.orderAt x = (r i₀ : ℕ∞) :=
          orderAt_prod_linear_sub_C ht r i₀ y
        have hB_ge : ((m - r i₀ : ℕ) : ℕ∞) ≤ B.orderAt x := by
          rw [hg_eq, MvPolynomial.orderAt_mul, hA_ord] at hg_ord
          cases hB_ord : B.orderAt x with
          | top => exact le_top
          | coe n =>
            rw [hB_ord] at hg_ord
            norm_cast at hg_ord ⊢
            omega
        have hB_le_h : B.orderAt x ≤ h.orderAt y := by
          rw [hh_eq]
          have h1 := MvPolynomial.orderAt_le_orderAt_aeval
            (Fin.cases (c i₀) MvPolynomial.X) y B
          have hev : (fun i : Fin (N + 1) ↦ MvPolynomial.eval y
              (Fin.cases (c i₀) MvPolynomial.X i)) = x := by
            ext i; cases i using Fin.cases with
            | zero => simp [c, x]
            | succ j => simp [x, y]
          rwa [hev] at h1
        exact hB_ge.trans hB_le_h
      -- Step 4: combine the `N`-variable induction hypothesis with the degree decomposition.
      have hih := affine_grid_totalDegree_ge N k (m - r i₀) hk1 t ht h hh0 hh_vanish
      have hmul_eq : k * m = k * r i₀ + k * (m - r i₀) := by
        obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le hlt.le
        rw [hδ, Nat.add_sub_cancel_left, mul_add]
      calc k * m = k * r i₀ + k * (m - r i₀) := hmul_eq
        _ ≤ (∑ i : Fin k, r i) + h.totalDegree := Nat.add_le_add hk_ri₀ hih
        _ ≤ (∑ i : Fin k, r i) + B.totalDegree := Nat.add_le_add_left hh_deg _
        _ = g.totalDegree := hg_deg.symm

private noncomputable def dehomExp {N : ℕ} (α : Fin (N + 1) →₀ ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ α j.succ

private lemma dehomExp_apply {N : ℕ} (α : Fin (N + 1) →₀ ℕ) (j : Fin N) :
    dehomExp α j = α j.succ := rfl

private lemma dehomExp_degree_le {N : ℕ} (α : Fin (N + 1) →₀ ℕ) :
    (dehomExp α).degree ≤ α.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  refine Nat.le_add_left _ _

private lemma dehom_monomial {K : Type u} [Field K] {N : ℕ} (α : Fin (N + 1) →₀ ℕ) (c : K) :
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin N) K) MvPolynomial.X)
        (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (dehomExp α) c := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
  simp [dehomExp_apply]

private lemma dehom_sum {K : Type u} [Field K] {N : ℕ} (F : MvPolynomial (Fin (N + 1)) K) :
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin N) K) MvPolynomial.X) F =
      ∑ α ∈ F.support, MvPolynomial.monomial (dehomExp α) (F.coeff α) := by
  conv_lhs => rw [F.as_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ dehom_monomial α (F.coeff α)

private lemma dehom_isHomogeneous_ne_zero {K : Type u} [Field K] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) K} (hF0 : F ≠ 0) (hF_hom : F.IsHomogeneous d) :
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin N) K) MvPolynomial.X) F ≠ 0 := by
  set g := MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin N) K) MvPolynomial.X) F
  have hg_sum : g = ∑ α ∈ F.support, MvPolynomial.monomial (dehomExp α) (F.coeff α) :=
    dehom_sum F
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hF0
  have hα₀_deg : α₀.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF_hom (MvPolynomial.mem_support_iff.mp hα₀)
  have hcoeff : g.coeff (dehomExp α₀) = F.coeff α₀ := by
    rw [hg_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single α₀]
    · simp
    · intro α hα hne
      have hα_deg : α.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact hF_hom (MvPolynomial.mem_support_iff.mp hα)
      rw [MvPolynomial.coeff_monomial]
      refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hne ?_)
      have hsucc : ∀ j : Fin N, α j.succ = α₀ j.succ := fun j ↦ by
        simpa [dehomExp_apply] using DFunLike.congr_fun heq j
      have hsum_eq : ∑ j : Fin N, α j.succ = ∑ j : Fin N, α₀ j.succ :=
        Finset.sum_congr rfl fun j _ ↦ hsucc j
      have hα_sum := Finsupp.degree_eq_sum α
      have hα₀_sum := Finsupp.degree_eq_sum α₀
      rw [Fin.sum_univ_succ] at hα_sum hα₀_sum
      have h0 : α 0 = α₀ 0 := by omega
      ext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact hsucc j
    · intro hnot; exact False.elim (hnot hα₀)
  intro h0
  rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hα₀ hcoeff.symm

private lemma dehom_isHomogeneous_totalDegree_le {K : Type u} [Field K] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) K} (hF_hom : F.IsHomogeneous d) :
    (MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin N) K) MvPolynomial.X) F).totalDegree ≤
      d := by
  rw [dehom_sum F]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hα_deg : α.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF_hom (MvPolynomial.mem_support_iff.mp hα)
  exact (dehomExp_degree_le α).trans hα_deg.le

/-- **Grid point-ideal initial-degree lower bound**: over any field `K`, for `1 ≤ N`, `1 ≤ k`,
`k ^ N ≤ s`, and any injective parameter map `t : Fin k → K`, the `m`-th minimal symbolic power of
the grid point ideal `pointSetIdeal (gridPointsTuple N k s t hkN)` has initial degree at least
`k * m`. -/
theorem le_initialDegree_minimalSymbolicPow_grid
    {K : Type u} [Field K] {N k s m : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ^ N ≤ s)
    {t : Fin k → K} (ht : Function.Injective t) :
    ((k * m : ℕ) : ℕ∞) ≤
      ((pointSetIdeal (gridPointsTuple N k s t hkN)).minimalSymbolicPow m).initialDegree
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) := by
  classical
  -- Step 1: pick a nonzero homogeneous form `F` realizing the initial degree `d`.
  let a := gridPointsTuple N k s t hkN
  have ha_nz : ∀ i : Fin s, a i ≠ 0 :=
    isNonzeroCoordTuple_iff.mp (isNonzeroCoordTuple_gridPointsTuple N k s t hkN)
  have hne_top := Ideal.initialDegree_homogeneousSubmodule_ne_top
    (isHomogeneous_minimalSymbolicPow_pointSetIdeal a m)
    (minimalSymbolicPow_pointSetIdeal_ne_bot hN a m)
  obtain ⟨F, hF_mem, hF0, hF_hom⟩ :=
    Ideal.exists_mem_isHomogeneous_initialDegree
      (isHomogeneous_minimalSymbolicPow_pointSetIdeal a m)
      (minimalSymbolicPow_pointSetIdeal_ne_bot hN a m)
  set d : ℕ :=
    (((pointSetIdeal a).minimalSymbolicPow m).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat
  -- Step 2: dehomogenize `F` at `X 0 = 1` and propagate vanishing orders to the affine grid.
  let dehom : MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin N) K :=
    MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin N) K) MvPolynomial.X)
  let g : MvPolynomial (Fin N) K := dehom F
  have hg0 : g ≠ 0 := dehom_isHomogeneous_ne_zero hF0 hF_hom
  have hg_deg : g.totalDegree ≤ d := dehom_isHomogeneous_totalDegree_le hF_hom
  have hg_vanish : ∀ c : Fin N → Fin k, (m : ℕ∞) ≤ g.orderAt (fun j ↦ t (c j)) := fun c ↦ by
    let idx : Fin s := Fin.castLE hkN (finFunctionFinEquiv c)
    have ha_eq : a idx = Fin.cons (1 : K) (fun j ↦ t (c j)) :=
      gridPointsTuple_castLE N k s t hkN c
    have hP : pointOfTuple (a idx) (ha_nz idx) ∈ pointSetOfTuple a :=
      mem_pointSetOfTuple_iff.mpr ⟨idx, ha_nz idx, rfl⟩
    have hF_ord := (MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
      (pointSetOfTuple a) hF_hom m).mp (by simpa [pointSetIdeal_def] using hF_mem) _ hP
    rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq (ha_nz idx) rfl hF_hom, ha_eq]
      at hF_ord
    have hord_aeval := MvPolynomial.orderAt_le_orderAt_aeval
      (Fin.cases (1 : MvPolynomial (Fin N) K) MvPolynomial.X) (fun j ↦ t (c j)) F
    have hev : (fun i : Fin (N + 1) ↦ MvPolynomial.eval (fun j ↦ t (c j))
        (Fin.cases (1 : MvPolynomial (Fin N) K) MvPolynomial.X i)) =
        Fin.cons (1 : K) (fun j ↦ t (c j)) := by
      ext i
      cases i using Fin.cases <;> simp
    rw [hev] at hord_aeval
    exact hF_ord.trans hord_aeval
  -- Step 3: apply the affine grid degree lower bound `k * m ≤ g.totalDegree ≤ d`.
  have hle_nat : k * m ≤ d :=
    (affine_grid_totalDegree_ge N k m hk1 t ht g hg0 hg_vanish).trans hg_deg
  exact (Nat.cast_le.mpr hle_nat).trans (ENat.natCast_toNat hne_top).le

/-- **Grid point-ideal Waldschmidt lower bound**: over any field `K`, for `1 ≤ N`, `1 ≤ k`,
`k ^ N ≤ s`, and any injective parameter map `t : Fin k → K`, the Waldschmidt constant of the
grid point ideal `pointSetIdeal (gridPointsTuple N k s t hkN)` is at least `k`. -/
theorem pow_le_waldschmidtConstant_grid
    {K : Type u} [Field K] {N k s : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ^ N ≤ s)
    {t : Fin k → K} (ht : Function.Injective t) :
    (k : ℝ) ≤ (pointSetIdeal (gridPointsTuple N k s t hkN)).waldschmidtConstant
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) := by
  rw [Ideal.le_waldschmidtConstant_iff]
  intro m hm
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
  have hne_top := Ideal.initialDegree_homogeneousSubmodule_ne_top
    (isHomogeneous_minimalSymbolicPow_pointSetIdeal (gridPointsTuple N k s t hkN) m)
    (minimalSymbolicPow_pointSetIdeal_ne_bot hN (gridPointsTuple N k s t hkN) m)
  have hle := le_initialDegree_minimalSymbolicPow_grid (m := m) hN hk1 hkN ht
  rw [← ENat.natCast_toNat hne_top, Nat.cast_le] at hle
  exact_mod_cast hle

end GridPoints

end

end PaperLib.Projectivization
