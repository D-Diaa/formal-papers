/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import PaperLib.InformationTheory.Coding.RelaxedLocalDecoder

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotically Good Linear-Time Encodable Expander Codes and Square Tensor Codes

Under standard Lean axioms, this module constructs asymptotically good linear-time encodable
error-correcting codes over arbitrary finite fields (and, in fact, over every field with decidable
equality) via Spielman's recursive bipartite-expander construction, together with base cases,
Singleton sharpness, and square tensor-product codes:

1. **Base cases, square-grid arithmetic, and Singleton sharpness**: one-symbol repetition
   `PaperLib.Coding.LinearEncodableCode.repeatOne` (`0` gates, relative distance `1`), the integer
   square-grid side `PaperLib.Coding.squareSide` (`k ≤ s^2 ≤ 4 k`), and the finite-alphabet
   Singleton bound `PaperLib.Coding.encodingRelDist_le_singleton_bound` showing that rate-`1` codes
   cannot achieve constant positive relative distance
   (`PaperLib.Coding.not_exists_rate_one_constant_dist`).
2. **Lossless bipartite expanders and sparse adjacency circuits**:
   `PaperLib.Coding.exists_bipartite_expander` proves via an elementary probabilistic counting
   argument that for every `N ≥ 2` there exists a bipartite graph `G : Fin N → Fin (N / 2) → Prop`
   with left degree at most `8` and vertex expansion factor `5` on all subsets of size at most
   `N / 2500`. Applying `Cslib.Bipartite.IsVertexExpander.le_card_uniqueNeighbors` yields a
   unique-neighbor weight-doubling `F`-linear map computable by an arithmetic circuit of at most
   `9 * N` gates over every field `F` (of arbitrary characteristic).
3. **Spielman recursive linear-time encodable codes**:
   `PaperLib.Coding.spielman_linear_encodable_code` constructs explicit universal constants
   `cLen = 4`, `cSize = 60`, and `δ₀ = 1 / 10000` such that over every field `F` and message length
   `m ≥ 1`, there is an injective linear code `E : LinearEncodableCode F m (4 * m)` of arithmetic
   circuit size at most `60 * m` and relative minimum distance at least `1 / 10000`.
4. **Square tensor-product linear-time encodable codes**:
   `PaperLib.Coding.exists_squareTensorBaseCode` instantiates `E₀.tensor E₀` on `s = squareSide k`
   and its zero-padded restriction to `k`, achieving `O(k)` block length, `O(k)` arithmetic-circuit
   size, and constant positive relative minimum distance `δ₀ ^ 2`.

## Main definitions

* `PaperLib.Coding.LinearEncodableCode.repeatOne`: `0`-gate repetition encoding of `1` symbol into
  `cLen ≥ 1` coordinates.
* `PaperLib.Coding.squareSide`: minimal positive integer `s = ⌊√(k - 1)⌋ + 1` satisfying
  `k ≤ s * s ≤ 4 * k` for `k ≥ 1`.

## Main results

* `PaperLib.Coding.exists_linearEncodableCode_one`: `m = 1` base case with `0` gates and relative
  distance `1`.
* `PaperLib.Coding.encodingRelDist_le_singleton_bound`,
  `PaperLib.Coding.not_exists_rate_one_constant_dist`: Singleton bound and impossibility of
  rate-`1` constant-distance codes over finite nontrivial commutative semirings.
* `PaperLib.Coding.one_le_squareSide`, `PaperLib.Coding.le_squareSide_mul_self`,
  `PaperLib.Coding.squareSide_mul_self_le_four_mul`: quadratic bounds
  `k ≤ squareSide k ^ 2 ≤ 4 * k`.
* `PaperLib.Coding.exists_bipartite_expander`: existence of `(8, 1/2500, 5)` lossless bipartite
  vertex expanders from `Fin N` to `Fin (N / 2)`.
* `PaperLib.Coding.spielman_linear_encodable_code`: unconditional construction of asymptotically
  good linear-size arithmetic codes over finite fields (Spielman 1996).
* `PaperLib.Coding.exists_squareTensorBaseCode`: constant-rate, constant-distance, `O(k)`-gate
  square tensor code over any finite field.

## References

* D. A. Spielman, *Linear-time encodable and decodable error-correcting codes*, IEEE Transactions
  on Information Theory **42**(6) (1996), 1723–1731, `doi:10.1109/18.556668`.
* V. Guruswami and P. Indyk, *Linear-time encodable/decodable codes with near-optimal rate*, IEEE
  Transactions on Information Theory **51**(10) (2005), 3393–3400, `doi:10.1109/TIT.2005.855587`.
* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Transactions on Information Theory
  **42**(6) (1996), 1710–1722, `doi:10.1109/18.556667`.

## Tags

coding theory, Spielman codes, expander codes, bipartite expanders, Singleton bound, tensor codes
-/

public section

open Cslib.Circuits

namespace PaperLib.Coding

universe u

/-! ### 1. Base Case, Square-Grid Arithmetic, and Singleton Sharpness -/

/-- `0`-gate repetition code encoding `1` message symbol into `cLen ≥ 1` identical coordinates. -/
def LinearEncodableCode.repeatOne (F : Type u) [CommSemiring F] {cLen : ℕ} (hc : 1 ≤ cLen) :
    LinearEncodableCode F 1 cLen where
  encode :=
    { toFun := fun x _ ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  injective x y h := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact congrFun h ⟨0, hc⟩
  circuit := Circuit.wiring (arithSignature F) fun _ ↦ 0
  eval_circuit _ := rfl

/-- Unconditional `m = 1` base case: for every `cLen ≥ 1`, `repeatOne` uses `0` gates and achieves
relative minimum distance `1`. -/
theorem exists_linearEncodableCode_one {F : Type u} [CommSemiring F] [DecidableEq F]
    {cLen : ℕ} (hc : 1 ≤ cLen) :
    ∃ E : LinearEncodableCode F 1 cLen,
      E.circuit.size = 0 ∧ encodingRelDist E.encode = 1 := by
  refine ⟨LinearEncodableCode.repeatOne F hc, rfl, ?_⟩
  refine le_antisymm (codeMinRelDist_le_one hc _) ?_
  refine le_codeMinRelDist_of_forall le_rfl ?_
  rintro cw ⟨x, rfl⟩ cw' ⟨y, rfl⟩ hne
  have h0 : x 0 ≠ y 0 := fun hEq ↦ hne (by ext _; exact hEq)
  have hhd : hammingDist ((LinearEncodableCode.repeatOne F hc).encode x)
      ((LinearEncodableCode.repeatOne F hc).encode y) = cLen := by
    unfold hammingDist
    have hfilt : (Finset.univ.filter fun i : Fin cLen ↦
        (LinearEncodableCode.repeatOne F hc).encode x i ≠
        (LinearEncodableCode.repeatOne F hc).encode y i) = Finset.univ := by
      ext i
      simp [LinearEncodableCode.repeatOne, h0]
    rw [hfilt, Finset.card_fin]
  exact (relHammingDist_eq_one_of_hammingDist_eq hc hhd).ge

/-- **Singleton bound for linear encodable codes**: over any finite nontrivial commutative semiring
`F`, every `E : LinearEncodableCode F m ℓ` with `1 ≤ m` satisfies
`encodingRelDist E.encode ≤ ((ℓ + 1 - m : ℕ) : ℝ) / (ℓ : ℝ)`. -/
theorem encodingRelDist_le_singleton_bound {F : Type u} [CommSemiring F] [DecidableEq F]
    [Finite F] [Nontrivial F] {m ℓ : ℕ} (hm : 1 ≤ m)
    (E : LinearEncodableCode F m ℓ) :
    encodingRelDist E.encode ≤ ((ℓ + 1 - m : ℕ) : ℝ) / (ℓ : ℝ) := by
  cases nonempty_fintype F
  have hmℓ : m ≤ ℓ := le_of_not_gt fun hlt ↦ (not_exists_linearEncodableCode_length_lt hlt).false E
  let proj : (Fin m → F) → (Fin (m - 1) → F) := fun x i ↦ E.encode x ⟨i.val, by omega⟩
  have hcard : Fintype.card (Fin (m - 1) → F) < Fintype.card (Fin m → F) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
  obtain ⟨x, y, hxy, hproj⟩ := Fintype.exists_ne_map_eq_of_card_lt proj hcard
  have hcw_ne : E.encode x ≠ E.encode y := fun hEq ↦ hxy (E.injective hEq)
  have hdist : encodingRelDist E.encode ≤ finRelHammingDist (E.encode x) (E.encode y) :=
    codeMinRelDist_le_finRelHammingDist ⟨x, rfl⟩ ⟨y, rfl⟩ hcw_ne
  have hsub : (Finset.univ.filter fun j : Fin ℓ ↦ E.encode x j ≠ E.encode y j).map
        Fin.valEmbedding ⊆ Finset.Ico (m - 1) ℓ := by
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Ico]
    refine ⟨?_, j.isLt⟩
    by_contra hlt
    push Not at hlt
    exact hj.2 (congrFun hproj ⟨j.val, hlt⟩)
  have hhd_le : hammingDist (E.encode x) (E.encode y) ≤ ℓ + 1 - m := by
    calc hammingDist (E.encode x) (E.encode y)
        = ((Finset.univ.filter fun j : Fin ℓ ↦ E.encode x j ≠ E.encode y j).map
            Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ (Finset.Ico (m - 1) ℓ).card := Finset.card_le_card hsub
      _ = ℓ + 1 - m := by rw [Nat.card_Ico]; omega
  exact hdist.trans (relHammingDist_le_div_of_hammingDist_le hhd_le)

/-- **Sharpness of nontrivial expansion (`cLen ≥ 2`)**: over a finite nontrivial commutative
semiring `F`, no family of rate-`1` codes (`ℓ = m`) achieves a positive constant lower bound `δ₀` on
relative minimum distance for all `m ≥ 1`. -/
theorem not_exists_rate_one_constant_dist {F : Type u} [CommSemiring F] [DecidableEq F]
    [Finite F] [Nontrivial F] {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ¬ ∀ m : ℕ, 1 ≤ m → ∃ E : LinearEncodableCode F m m, δ₀ ≤ encodingRelDist E.encode := by
  intro hfam
  let m : ℕ := ⌊(1 : ℝ) / δ₀⌋₊ + 2
  have hm1 : 1 ≤ m := by unfold m; omega
  obtain ⟨E, hE⟩ := hfam m hm1
  have hsing := encodingRelDist_le_singleton_bound hm1 E
  have hsub : m + 1 - m = 1 := by omega
  rw [hsub, Nat.cast_one] at hsing
  have hle : δ₀ ≤ (1 : ℝ) / (m : ℝ) := hE.trans hsing
  have hm_gt : (1 : ℝ) / δ₀ < (m : ℝ) := by
    unfold m
    calc (1 : ℝ) / δ₀ < (⌊(1 : ℝ) / δ₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ < ((⌊(1 : ℝ) / δ₀⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlt : (1 : ℝ) / (m : ℝ) < δ₀ := (div_lt_iff₀ hm_pos).mpr
    ((div_lt_iff₀ hδ₀).mp hm_gt |>.trans_eq (mul_comm _ _))
  linarith

/-- Minimal positive side length `s = ⌊√(k - 1)⌋ + 1` of a square grid covering `k` entries. -/
@[expose]
def squareSide (k : ℕ) : ℕ :=
  Nat.sqrt (k - 1) + 1

/-- `squareSide k` is always at least `1`. -/
theorem one_le_squareSide (k : ℕ) : 1 ≤ squareSide k := by
  unfold squareSide
  omega

/-- Every `k : ℕ` fits inside a `squareSide k × squareSide k` grid:
`k ≤ squareSide k * squareSide k`. -/
theorem le_squareSide_mul_self (k : ℕ) : k ≤ squareSide k * squareSide k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [squareSide]
  · unfold squareSide
    have hlt := Nat.lt_succ_sqrt (k - 1)
    rw [Nat.succ_eq_add_one] at hlt
    omega

/-- For `1 ≤ k`, `squareSide k * squareSide k ≤ 4 * k`. -/
theorem squareSide_mul_self_le_four_mul {k : ℕ} (hk : 1 ≤ k) :
    squareSide k * squareSide k ≤ 4 * k := by
  unfold squareSide
  set r := Nat.sqrt (k - 1)
  have hr : r * r ≤ k - 1 := Nat.sqrt_le (k - 1)
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · rw [hr0]
    omega
  · have hrk : r * r + 1 ≤ k := by omega
    have hr2 : r ≤ r * r := Nat.le_mul_self r
    calc (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
      _ ≤ r * r + 2 * (r * r) + 1 := by omega
      _ ≤ 4 * (r * r + 1) := by omega
      _ ≤ 4 * k := Nat.mul_le_mul_left 4 hrk

/-! ### 2. Probabilistic Existence of Lossless Bipartite Expanders -/

private lemma two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    have hsub : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
    rw [hsub, pow_succ, Nat.factorial_succ]
    have h2 : 2 ≤ k + 2 := by omega
    calc 2 ^ (k + 1 - 1) * 2 ≤ (k + 1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (k + 1).factorial * (k + 2) := Nat.mul_le_mul_left _ h2
      _ = (k + 2) * (k + 1).factorial := Nat.mul_comm _ _

private lemma choose_mul_factorial_le_pow (n k : ℕ) :
    Nat.choose n k * k.factorial ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

private lemma sum_two_pow_sub_add_two (r : ℕ) :
    (∑ k ∈ Finset.Icc 1 r, 2 ^ (r + 1 - k)) + 2 = 2 * 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hshift : ∑ k ∈ Finset.Icc 1 r, 2 ^ (r + 1 + 1 - k) =
        2 * ∑ k ∈ Finset.Icc 1 r, 2 ^ (r + 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ r := (Finset.mem_Icc.mp hk).2
      have hsub : r + 1 + 1 - k = (r + 1 - k) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    have hlast : r + 1 + 1 - (r + 1) = 1 := by omega
    rw [hlast, pow_one, hshift, pow_succ]
    linarith

private lemma sum_two_pow_sub_le (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r, 2 ^ (r + 1 - k) ≤ 2 * 2 ^ r := by
  have := sum_two_pow_sub_add_two r
  omega

private lemma succ_pow_le_three_mul_pow (r : ℕ) :
    (r + 1) ^ r ≤ 3 * r ^ r := by
  have h2pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  suffices hmul : (r + 1) ^ r * 2 ^ r ≤ 3 * r ^ r * 2 ^ r from
    Nat.le_of_mul_le_mul_right hmul h2pos
  have hbin : (r + 1) ^ r = ∑ k ∈ Finset.range (r + 1), r ^ (r - k) * Nat.choose r k := by
    have h := add_pow 1 r r
    rw [add_comm] at h
    simpa [one_pow, one_mul] using h
  rw [hbin, Finset.sum_mul, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos r)]
  have h0 : r ^ (r - 0) * Nat.choose r 0 * 2 ^ r = r ^ r * 2 ^ r := by simp
  rw [h0]
  have hIco_eq : Finset.Ico 1 (r + 1) = Finset.Icc 1 r := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco_eq]
  have hterm : ∀ k ∈ Finset.Icc 1 r,
      r ^ (r - k) * Nat.choose r k * 2 ^ r ≤ r ^ r * 2 ^ (r + 1 - k) := by
    intro k hk
    obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
    have hfac : 2 ^ (k - 1) ≤ k.factorial := two_pow_pred_le_factorial k hk1
    have hch : Nat.choose r k * 2 ^ (k - 1) ≤ r ^ k :=
      (Nat.mul_le_mul_left _ hfac).trans (choose_mul_factorial_le_pow r k)
    have hpow2 : 2 ^ r = 2 ^ (k - 1) * 2 ^ (r + 1 - k) := by
      rw [← pow_add]
      congr 1
      omega
    have hpowr : r ^ (r - k) * r ^ k = r ^ r := by
      rw [← pow_add]
      congr 1
      omega
    calc r ^ (r - k) * Nat.choose r k * 2 ^ r
        = r ^ (r - k) * (Nat.choose r k * 2 ^ (k - 1)) * 2 ^ (r + 1 - k) := by
          rw [hpow2]; ring
      _ ≤ r ^ (r - k) * r ^ k * 2 ^ (r + 1 - k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
      _ = r ^ r * 2 ^ (r + 1 - k) := by rw [hpowr]
  calc r ^ r * 2 ^ r + ∑ k ∈ Finset.Icc 1 r, r ^ (r - k) * Nat.choose r k * 2 ^ r
      ≤ r ^ r * 2 ^ r + ∑ k ∈ Finset.Icc 1 r, r ^ r * 2 ^ (r + 1 - k) :=
        Nat.add_le_add_left (Finset.sum_le_sum hterm) _
    _ = r ^ r * 2 ^ r + r ^ r * ∑ k ∈ Finset.Icc 1 r, 2 ^ (r + 1 - k) := by
        rw [Finset.mul_sum]
    _ ≤ r ^ r * 2 ^ r + r ^ r * (2 * 2 ^ r) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_two_pow_sub_le r)) _
    _ = 3 * r ^ r * 2 ^ r := by ring

private lemma pow_self_le_three_pow_mul_factorial : ∀ r : ℕ, r ^ r ≤ 3 ^ r * r.factorial
  | 0 => by decide
  | r + 1 => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · decide
    · have ih := pow_self_le_three_pow_mul_factorial r
      have hstep := succ_pow_le_three_mul_pow r
      calc (r + 1) ^ (r + 1) = (r + 1) * (r + 1) ^ r := by rw [pow_succ, mul_comm]
        _ ≤ (r + 1) * (3 * r ^ r) := Nat.mul_le_mul_left _ hstep
        _ ≤ (r + 1) * (3 * (3 ^ r * r.factorial)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (r + 1) * (r + 1).factorial := by
            rw [pow_succ, Nat.factorial_succ]; ring

private lemma choose_mul_pow_self_le (n r : ℕ) :
    Nat.choose n r * r ^ r ≤ (3 * n) ^ r := by
  have h1 := choose_mul_factorial_le_pow n r
  have h2 := pow_self_le_three_pow_mul_factorial r
  have hfac_pos : 0 < r.factorial := Nat.factorial_pos r
  suffices hmul : (Nat.choose n r * r ^ r) * r.factorial ≤ (3 * n) ^ r * r.factorial from
    Nat.le_of_mul_le_mul_right hmul hfac_pos
  calc (Nat.choose n r * r ^ r) * r.factorial
      = (Nat.choose n r * r.factorial) * r ^ r := by ring
    _ ≤ n ^ r * (3 ^ r * r.factorial) := Nat.mul_le_mul h1 h2
    _ = (3 * n) ^ r * r.factorial := by rw [mul_pow]; ring

private lemma bad_term_bound {N m s : ℕ} (hNm : N ≤ 3 * m) (hs1 : 1 ≤ s) (hs : 2500 * s ≤ N) :
    2 ^ s * (Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s)) ≤ m ^ (8 * s) := by
  have hs_pos : 0 < s := by omega
  have hdenom_pos : 0 < s ^ s * (5 * s) ^ (5 * s) :=
    Nat.mul_pos (pow_pos hs_pos s) (pow_pos (by omega) (5 * s))
  suffices hmul :
      2 ^ s * (Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s)) *
          (s ^ s * (5 * s) ^ (5 * s)) ≤
        m ^ (8 * s) * (s ^ s * (5 * s) ^ (5 * s)) from
    Nat.le_of_mul_le_mul_right hmul hdenom_pos
  have hc1 := choose_mul_pow_self_le N s
  have hc2 := choose_mul_pow_self_le m (5 * s)
  have hbase : 2 * (3 * N) * (3 * m) ^ 5 * (5 * s) ^ 8 ≤ m ^ 8 * (s * (5 * s) ^ 5) := by
    have hsm : 2500 * s ≤ 3 * m := le_trans hs hNm
    have h1 : 182250 * N * s ^ 2 ≤ m ^ 3 := by
      have hbig : (182250 * N * s ^ 2) * 2500 ^ 2 ≤ m ^ 3 * 2500 ^ 2 := by
        calc (182250 * N * s ^ 2) * 2500 ^ 2
            = 182250 * N * (2500 * s) ^ 2 := by ring
          _ ≤ 182250 * (3 * m) * (3 * m) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hNm) (Nat.pow_le_pow_left hsm 2)
          _ = 4920750 * m ^ 3 := by ring
          _ ≤ 6250000 * m ^ 3 := Nat.mul_le_mul_right _ (by decide)
          _ = m ^ 3 * 2500 ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right hbig (by decide)
    calc 2 * (3 * N) * (3 * m) ^ 5 * (5 * s) ^ 8
        = (182250 * N * s ^ 2) * (m ^ 5 * s * (5 * s) ^ 5) := by ring
      _ ≤ m ^ 3 * (m ^ 5 * s * (5 * s) ^ 5) := Nat.mul_le_mul_right _ h1
      _ = m ^ 8 * (s * (5 * s) ^ 5) := by ring
  calc 2 ^ s * (Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s)) *
          (s ^ s * (5 * s) ^ (5 * s))
      = 2 ^ s * (Nat.choose N s * s ^ s) * (Nat.choose m (5 * s) * (5 * s) ^ (5 * s)) *
          (5 * s) ^ (8 * s) := by ring
    _ ≤ 2 ^ s * (3 * N) ^ s * (3 * m) ^ (5 * s) * (5 * s) ^ (8 * s) := by
        exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) hc2)
    _ = (2 * (3 * N) * (3 * m) ^ 5 * (5 * s) ^ 8) ^ s := by
        simp only [mul_pow, ← pow_mul]
    _ ≤ (m ^ 8 * (s * (5 * s) ^ 5)) ^ s := Nat.pow_le_pow_left hbase s
    _ = m ^ (8 * s) * (s ^ s * (5 * s) ^ (5 * s)) := by
        simp only [mul_pow, ← pow_mul]

private lemma sum_two_pow_sub_lt (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, 2 ^ (k - s) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hshift : ∑ s ∈ Finset.Icc 1 k, 2 ^ (k + 1 - s) =
        2 * ∑ s ∈ Finset.Icc 1 k, 2 ^ (k - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
      have hsub : k + 1 - s = (k - s) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    have hlast : k + 1 - (k + 1) = 0 := by omega
    rw [hlast, pow_zero, hshift, pow_succ]
    omega

private lemma card_maps_into_subset {N m : ℕ} (S : Finset (Fin N)) (T : Finset (Fin m)) :
    (Finset.univ.filter fun f : Fin N × Fin 8 → Fin m ↦
        ∀ i ∈ S, ∀ t : Fin 8, f (i, t) ∈ T).card =
      T.card ^ (8 * S.card) * m ^ (8 * (N - S.card)) := by
  classical
  let A : Finset (Fin N × Fin 8) := S ×ˢ Finset.univ
  have hA_card : A.card = 8 * S.card := by
    simp [A, Finset.card_product, mul_comm]
  have hAc_card : Aᶜ.card = 8 * (N - S.card) := by
    have htot : A.card + Aᶜ.card = Fintype.card (Fin N × Fin 8) := Finset.card_add_card_compl A
    have hfn : Fintype.card (Fin N × Fin 8) = 8 * N := by simp [mul_comm]
    have hSN : S.card ≤ N := by
      simpa using Finset.card_le_univ S
    omega
  let e : {f : Fin N × Fin 8 → Fin m // ∀ i ∈ S, ∀ t : Fin 8, f (i, t) ∈ T} ≃
      ({p : Fin N × Fin 8 // p ∈ A} → {j : Fin m // j ∈ T}) ×
      ({p : Fin N × Fin 8 // p ∈ Aᶜ} → Fin m) :=
    { toFun := fun ⟨f, hf⟩ ↦
        (fun ⟨p, hp⟩ ↦ ⟨f p, hf p.1 (Finset.mem_product.mp hp).1 p.2⟩,
         fun ⟨p, _⟩ ↦ f p)
      invFun := fun ⟨g₁, g₂⟩ ↦
        ⟨fun p ↦ if hp : p ∈ A then (g₁ ⟨p, hp⟩).1 else g₂ ⟨p, Finset.mem_compl.mpr hp⟩,
         fun i hi t ↦ by
           have hp : (i, t) ∈ A := Finset.mem_product.mpr ⟨hi, Finset.mem_univ t⟩
           simp [hp]⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        ext p
        by_cases hp : p ∈ A <;> simp [hp]
      right_inv := fun ⟨g₁, g₂⟩ ↦ by
        ext ⟨p, hp⟩
        · simp [hp]
        · have hnot : p ∉ A := Finset.mem_compl.mp hp
          simp [hnot] }
  have hcard_eq : (Finset.univ.filter fun f : Fin N × Fin 8 → Fin m ↦
      ∀ i ∈ S, ∀ t : Fin 8, f (i, t) ∈ T).card =
      Fintype.card {f : Fin N × Fin 8 → Fin m // ∀ i ∈ S, ∀ t : Fin 8, f (i, t) ∈ T} := by
    rw [Fintype.card_subtype]
  rw [hcard_eq, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, hA_card, hAc_card]

/-- **Probabilistic existence of lossless bipartite vertex expanders**: for every `N ≥ 2`, there
exists a bipartite graph `G : Fin N → Fin (N / 2) → Prop` with left degrees at most `8` and vertex
expansion factor `5` on all subsets of size at most `N / 2500`. -/
theorem exists_bipartite_expander (N : ℕ) (hN : 2 ≤ N) :
    ∃ (G : Fin N → Fin (N / 2) → Prop) (_ : ∀ i j, Decidable (G i j)),
      Cslib.Bipartite.IsLeftBounded G 8 ∧
      Cslib.Bipartite.IsVertexExpander G (N / 2500) 5 := by
  classical
  set m := N / 2
  have hm_pos : 1 ≤ m := by omega
  have hNm : N ≤ 3 * m := by omega
  set k := N / 2500
  let Gf (f : Fin N × Fin 8 → Fin m) (i : Fin N) (j : Fin m) : Prop :=
    ∃ t : Fin 8, f (i, t) = j
  let BadPair (S : Finset (Fin N)) (T : Finset (Fin m)) : Finset (Fin N × Fin 8 → Fin m) :=
    Finset.univ.filter fun f ↦ ∀ i ∈ S, ∀ t : Fin 8, f (i, t) ∈ T
  let BadAll : Finset (Fin N × Fin 8 → Fin m) :=
    (Finset.Icc 1 k).biUnion fun s ↦
      ((Finset.univ : Finset (Fin N)).powersetCard s).biUnion fun S ↦
        ((Finset.univ : Finset (Fin m)).powersetCard (5 * s)).biUnion fun T ↦
          BadPair S T
  have hcard_le : BadAll.card ≤
      ∑ s ∈ Finset.Icc 1 k,
        Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s) * m ^ (8 * (N - s)) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            (((Finset.univ : Finset (Fin m)).powersetCard (5 * s)).biUnion (BadPair S)).card
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (5 * s), (BadPair S T).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            ∑ _T ∈ (Finset.univ : Finset (Fin m)).powersetCard (5 * s),
              (5 * s) ^ (8 * s) * m ^ (8 * (N - s)) := by
          refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun T hT ↦ ?_
          have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
          have hTc : T.card = 5 * s := (Finset.mem_powersetCard.mp hT).2
          rw [card_maps_into_subset, hSc, hTc]
      _ = Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s) * m ^ (8 * (N - s)) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          ring
  have hcard_lt : BadAll.card < m ^ (8 * N) := by
    have h2k_pos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    suffices hmul : 2 ^ k * BadAll.card < 2 ^ k * m ^ (8 * N) from
      Nat.lt_of_mul_lt_mul_left hmul
    have hterm_le : ∀ s ∈ Finset.Icc 1 k,
        2 ^ k * (Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s) * m ^ (8 * (N - s))) ≤
          2 ^ (k - s) * m ^ (8 * N) := by
      intro s hs
      obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
      have hsN : 2500 * s ≤ N := by omega
      have hs_le_N : s ≤ N := by omega
      have hpow2 : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by
        rw [← pow_add]; congr 1; omega
      have hpowm : m ^ (8 * s) * m ^ (8 * (N - s)) = m ^ (8 * N) := by
        rw [← pow_add]; congr 1; omega
      have hb := bad_term_bound hNm hs1 hsN
      calc 2 ^ k * (Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s) * m ^ (8 * (N - s)))
          = 2 ^ (k - s) *
              ((2 ^ s * (Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s))) *
                m ^ (8 * (N - s))) := by rw [hpow2]; ring
        _ ≤ 2 ^ (k - s) * (m ^ (8 * s) * m ^ (8 * (N - s))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
        _ = 2 ^ (k - s) * m ^ (8 * N) := by rw [hpowm]
    calc 2 ^ k * BadAll.card
        ≤ 2 ^ k * ∑ s ∈ Finset.Icc 1 k,
            Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s) * m ^ (8 * (N - s)) :=
          Nat.mul_le_mul_left _ hcard_le
      _ = ∑ s ∈ Finset.Icc 1 k,
            2 ^ k *
              (Nat.choose N s * Nat.choose m (5 * s) * (5 * s) ^ (8 * s) * m ^ (8 * (N - s))) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ Finset.Icc 1 k, 2 ^ (k - s) * m ^ (8 * N) := Finset.sum_le_sum hterm_le
      _ = (∑ s ∈ Finset.Icc 1 k, 2 ^ (k - s)) * m ^ (8 * N) := (Finset.sum_mul _ _ _).symm
      _ < 2 ^ k * m ^ (8 * N) :=
          Nat.mul_lt_mul_of_pos_right (sum_two_pow_sub_lt k) (pow_pos hm_pos (8 * N))
  have huniv_card : (Finset.univ : Finset (Fin N × Fin 8 → Fin m)).card = m ^ (8 * N) := by
    simp [mul_comm]
  have hne : (Finset.univ \ BadAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin N × Fin 8 → Fin m)) ⊆ BadAll :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hge := Finset.card_le_card hsub
    omega
  obtain ⟨f, hf⟩ := hne
  have hf_not_bad : f ∉ BadAll := (Finset.mem_sdiff.mp hf).2
  refine ⟨Gf f, inferInstance, ?_, ?_⟩
  · intro i
    have hsub : Finset.univ.bipartiteAbove (Gf f) i ⊆
        Finset.univ.image (fun t : Fin 8 ↦ f (i, t)) := by
      intro j hj
      obtain ⟨_, t, rfl⟩ := (Finset.mem_bipartiteAbove (Gf f)).mp hj
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · intro S hS
    rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · simp [hS0]
    · by_contra hlt
      push Not at hlt
      have hlt_nat : (Cslib.Bipartite.neighbors (Gf f) S).card < 5 * S.card := by
        exact_mod_cast hlt
      have h5s_le : 5 * S.card ≤ Fintype.card (Fin m) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨T, hsubT, hTcard⟩ :=
        Finset.exists_superset_card_eq (Nat.le_of_lt hlt_nat) h5s_le
      have hf_bad : f ∈ BadAll := by
        refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hSpos, hS⟩, ?_⟩
        refine Finset.mem_biUnion.mpr
          ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
        refine Finset.mem_biUnion.mpr
          ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun i hi t ↦ ?_⟩
        exact hsubT (Cslib.Bipartite.mem_neighbors.mpr ⟨i, hi, t, rfl⟩)
      exact hf_not_bad hf_bad

/-! ### 3. Sparse Adjacency Arithmetic Circuits and Spielman Recursive Codes -/

/-- Single-gate constant-zero arithmetic circuit on `N` inputs. -/
private def zeroGateCircuit (F : Type u) [CommSemiring F] (N : ℕ) :
    Circuit (arithSignature F) N 1 where
  size := 1
  program := Program.empty.gate ⟨.const 0, Fin.elim0⟩
  outputs := fun _ ↦ .gate (Fin.last 0)

private lemma eval_zeroGateCircuit {F : Type u} [CommSemiring F] (N : ℕ) (x : Fin N → F)
    (o : Fin 1) : (zeroGateCircuit F N).eval (arithInterpretation F) x o = 0 := by
  have ho : o = 0 := Subsingleton.elim o 0
  subst ho
  change (Program.empty.gate ⟨ArithOp.const 0, Fin.elim0⟩).eval (arithInterpretation F) x
    (Fin.last 0) = 0
  rw [Program.eval_gate_last]
  rfl

/-- Arithmetic circuit summing a list `L : List (Fin N)` of input coordinates. -/
private def sumInputsCircuit (F : Type u) [CommSemiring F] (N : ℕ) :
    List (Fin N) → Circuit (arithSignature F) N 1
  | [] => zeroGateCircuit F N
  | [i] => Circuit.wiring (arithSignature F) fun _ ↦ i
  | i :: j :: rest =>
    let tail := sumInputsCircuit F N (j :: rest)
    { size := tail.size + 1
      program := tail.program.gate ⟨.add, Fin.cases (.input i) fun _ ↦ tail.outputs 0⟩
      outputs := fun _ ↦ .gate (Fin.last tail.size) }

private lemma size_sumInputsCircuit_le {F : Type u} [CommSemiring F] (N : ℕ) :
    ∀ L : List (Fin N), (sumInputsCircuit F N L).size ≤ L.length + 1
  | [] => by simp [sumInputsCircuit, zeroGateCircuit]
  | [_] => by simp [sumInputsCircuit]
  | _ :: j :: rest => by
    have ih := size_sumInputsCircuit_le (F := F) N (j :: rest)
    simp only [sumInputsCircuit, List.length_cons] at ih ⊢
    omega

private lemma eval_sumInputsCircuit {F : Type u} [CommSemiring F] (N : ℕ) (x : Fin N → F) :
    ∀ L : List (Fin N), (sumInputsCircuit F N L).eval (arithInterpretation F) x 0 = (L.map x).sum
  | [] => eval_zeroGateCircuit N x 0
  | [i] => by simp [sumInputsCircuit]
  | i :: j :: rest => by
    have ih := eval_sumInputsCircuit N x (j :: rest)
    let tail := sumInputsCircuit F N (j :: rest)
    change (tail.program.gate ⟨.add, Fin.cases (.input i) fun _ ↦ tail.outputs 0⟩).eval
        (arithInterpretation F) x (Fin.last tail.size) = x i + ((j :: rest).map x).sum
    rw [Program.eval_gate_last]
    change (tail.program.trace (arithInterpretation F) x (.input i)) +
      (tail.program.trace (arithInterpretation F) x (tail.outputs 0)) =
        x i + ((j :: rest).map x).sum
    rw [Program.trace_input]
    exact congrArg (x i + ·) ih

/-- Combine `m` single-output circuits on shared `N` inputs into an `m`-output circuit. -/
private def combineSingleCircuits {σ : Signature.{u}} {N : ℕ} :
    (m : ℕ) → (Fin m → Circuit σ N 1) → Circuit σ N m
  | 0, _ => Circuit.wiring σ Fin.elim0
  | m + 1, cs =>
    ((cs 0).append (combineSingleCircuits m fun j ↦ cs j.succ)).comapOutputs
      (Fin.cast (by omega : m + 1 = 1 + m))

private lemma size_combineSingleCircuits {σ : Signature.{u}} {N : ℕ} :
    ∀ (m : ℕ) (cs : Fin m → Circuit σ N 1),
      (combineSingleCircuits m cs).size = ∑ j : Fin m, (cs j).size
  | 0, _ => by simp [combineSingleCircuits]
  | m + 1, cs => by
    simp only [combineSingleCircuits, Circuit.comapOutputs_size, Circuit.size_append,
      size_combineSingleCircuits m, Fin.sum_univ_succ]

private lemma eval_combineSingleCircuits {σ : Signature.{u}} {U : Type*} (I : Interpretation σ U)
    {N : ℕ} :
    ∀ (m : ℕ) (cs : Fin m → Circuit σ N 1) (x : Fin N → U) (j : Fin m),
      (combineSingleCircuits m cs).eval I x j = (cs j).eval I x 0
  | 0, _, _, j => j.elim0
  | m + 1, cs, x, j => by
    simp only [combineSingleCircuits, Circuit.eval_comapOutputs, Function.comp_apply,
      Circuit.eval_append]
    induction j using Fin.cases with
    | zero =>
      have h0 : Fin.cast (by omega : m + 1 = 1 + m) (0 : Fin (m + 1)) = Fin.castAdd m 0 := by
        ext; simp
      rw [h0, Fin.append_left]
    | succ j' =>
      have hs : Fin.cast (by omega : m + 1 = 1 + m) j'.succ = Fin.natAdd 1 j' := by
        ext; simp; omega
      rw [hs, Fin.append_right]
      exact eval_combineSingleCircuits I m (fun k ↦ cs k.succ) x j'

private lemma exists_expander_linearMap (F : Type u) [Field F] [DecidableEq F]
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ (B : (Fin N → F) →ₗ[F] (Fin (N / 2) → F)) (cB : Circuit (arithSignature F) N (N / 2)),
      cB.size ≤ 9 * N ∧
      (∀ x : Fin N → F, cB.eval (arithInterpretation F) x = B x) ∧
      (∀ x : Fin N → F, hammingNorm x ≤ N / 2500 → 2 * hammingNorm x ≤ hammingNorm (B x)) := by
  obtain ⟨G, hdec, hdeg, hexp⟩ := exists_bipartite_expander N hN
  let _ : ∀ i j, Decidable (G i j) := hdec
  let adj (j : Fin (N / 2)) : Finset (Fin N) := Finset.univ.filter fun i ↦ G i j
  let B : (Fin N → F) →ₗ[F] (Fin (N / 2) → F) :=
    { toFun := fun x j ↦ ∑ i ∈ adj j, x i
      map_add' := fun x y ↦ by funext j; simp [Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by funext j; simp [Finset.mul_sum] }
  let cB : Circuit (arithSignature F) N (N / 2) :=
    combineSingleCircuits (N / 2) fun j ↦ sumInputsCircuit F N (adj j).toList
  refine ⟨B, cB, ?_, ?_, ?_⟩
  · have hsz : cB.size ≤ ∑ j : Fin (N / 2), ((adj j).card + 1) := by
      rw [size_combineSingleCircuits]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (size_sumInputsCircuit_le (F := F) N (adj j).toList).trans_eq (by simp)
    have hdouble : ∑ j : Fin (N / 2), (adj j).card =
        ∑ i : Fin N, (Finset.univ.bipartiteAbove G i).card := by
      have h1 : ∀ j : Fin (N / 2), (adj j).card = (Finset.univ.bipartiteBelow G j).card :=
        fun _ ↦ rfl
      simp_rw [h1]
      exact (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G).symm
    have hsum_deg : ∑ i : Fin N, (Finset.univ.bipartiteAbove G i).card ≤ 8 * N := by
      calc ∑ i : Fin N, (Finset.univ.bipartiteAbove G i).card
          ≤ ∑ _i : Fin N, 8 := Finset.sum_le_sum fun i _ ↦ hdeg i
        _ = 8 * N := by simp [mul_comm]
    have hm_le : N / 2 ≤ N := Nat.div_le_self N 2
    calc cB.size ≤ ∑ j : Fin (N / 2), ((adj j).card + 1) := hsz
      _ = (∑ j : Fin (N / 2), (adj j).card) + N / 2 := by rw [Finset.sum_add_distrib]; simp
      _ ≤ 8 * N + N / 2 := Nat.add_le_add_right (hdouble ▸ hsum_deg) (N / 2)
      _ ≤ 9 * N := by omega
  · intro x
    funext j
    rw [eval_combineSingleCircuits, eval_sumInputsCircuit]
    simp [B]
  · intro x hx
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hScard : S.card = hammingNorm x := rfl
    have huniq_real := hexp.le_card_uniqueNeighbors hdeg (hScard.symm ▸ hx)
    have huniq_nat : 2 * S.card ≤ (Cslib.Bipartite.uniqueNeighbors G S).card := by
      have h2 : (2 * S.card : ℝ) ≤ ((Cslib.Bipartite.uniqueNeighbors G S).card : ℝ) := by
        linarith
      exact_mod_cast h2
    have hsub : Cslib.Bipartite.uniqueNeighbors G S ⊆
        Finset.univ.filter fun j : Fin (N / 2) ↦ B x j ≠ 0 := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (Cslib.Bipartite.mem_uniqueNeighbors.mp hj)
      have hi₀_mem : i₀ ∈ S.bipartiteBelow G j := hi₀ ▸ Finset.mem_singleton_self i₀
      obtain ⟨hi₀S, hi₀G⟩ := (Finset.mem_bipartiteBelow G).mp hi₀_mem
      have hi₀_adj : i₀ ∈ adj j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀G⟩
      have hzero : ∀ i ∈ adj j, i ≠ i₀ → x i = 0 := by
        intro i hi hne
        by_contra hxi
        have hi_mem : i ∈ S.bipartiteBelow G j :=
          (Finset.mem_bipartiteBelow G).mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, (Finset.mem_filter.mp hi).2⟩
        rw [hi₀, Finset.mem_singleton] at hi_mem
        exact hne hi_mem
      have hBx : B x j = x i₀ := Finset.sum_eq_single i₀ hzero (fun h ↦ absurd hi₀_adj h)
      rw [hBx]
      exact (Finset.mem_filter.mp hi₀S).2
    exact (hScard ▸ huniq_nat).trans (Finset.card_le_card hsub)

/-- Base `0`-gate four-fold repetition code `x ↦ (x, x, x, x)` of length `4 * N`. -/
private def repeatFourCode (F : Type u) [CommSemiring F] (N : ℕ) (hN : 1 ≤ N) :
    LinearEncodableCode F N (4 * N) where
  encode :=
    { toFun := fun x i ↦ x ⟨i.val % N, Nat.mod_lt _ (by omega)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  injective x y h := by
    funext i
    have hlt : i.val < 4 * N := by omega
    have hi := congrFun h ⟨i.val, hlt⟩
    simpa [Nat.mod_eq_of_lt i.isLt] using hi
  circuit := Circuit.wiring (arithSignature F) fun i ↦ ⟨i.val % N, Nat.mod_lt _ (by omega)⟩
  eval_circuit _ := rfl

private lemma four_le_hammingNorm_repeatFour {F : Type u} [CommSemiring F] [DecidableEq F]
    {N : ℕ} (hN : 1 ≤ N) {x : Fin N → F} (hx : x ≠ 0) :
    4 ≤ hammingNorm ((repeatFourCode F N hN).encode x) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  let f : Fin 4 → Fin (4 * N) := fun q ↦ ⟨q.val * N + i₀.val, by nlinarith [q.isLt, i₀.isLt]⟩
  have hinj : Function.Injective f := by
    intro q₁ q₂ hEq
    have hv : q₁.val * N + i₀.val = q₂.val * N + i₀.val := congrArg Fin.val hEq
    have hmul : q₁.val * N = q₂.val * N := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) hmul)
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter fun j : Fin (4 * N) ↦ (repeatFourCode F N hN).encode x j ≠ 0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨q, -, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hmod : (q.val * N + i₀.val) % N = i₀.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₀.isLt]
    simpa [repeatFourCode, f, hmod] using hi₀
  calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ hammingNorm ((repeatFourCode F N hN).encode x) := Finset.card_le_card hsub

private theorem exists_spielman_code_aux {F : Type u} [Field F] [DecidableEq F] :
    ∀ N : ℕ, 1 ≤ N →
      ∃ E : LinearEncodableCode F N (4 * N),
        E.circuit.size ≤ 60 * N ∧
        ∀ x : Fin N → F, x ≠ 0 → N ≤ 2500 * hammingNorm (E.encode x) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    by_cases hsmall : N ≤ 2500
    · refine ⟨repeatFourCode F N hN, by simp [repeatFourCode], fun x hx ↦ ?_⟩
      have h4 := four_le_hammingNorm_repeatFour hN hx
      omega
    · set m := N / 2
      have hm1 : 1 ≤ m := by omega
      have hm_lt : m < N := by omega
      have h6m_le : N + (4 * m + 2 * m) ≤ 4 * N := by omega
      have h4m_ge2 : 2 ≤ 4 * m := by omega
      obtain ⟨B₁, cB₁, hcB₁_sz, hcB₁_ev, hB₁_exp⟩ := exists_expander_linearMap F N (by omega)
      obtain ⟨Em, hEm_sz, hEm_dist⟩ := ih m hm_lt hm1
      obtain ⟨B₂', cB₂', hcB₂_sz, hcB₂_ev, hB₂_exp⟩ := exists_expander_linearMap F (4 * m) h4m_ge2
      have hdiv4m : 4 * m / 2 = 2 * m := by omega
      let cB₂ : Circuit (arithSignature F) (4 * m) (2 * m) :=
        cB₂'.comapOutputs (Fin.cast hdiv4m.symm)
      let B₂ : (Fin (4 * m) → F) →ₗ[F] (Fin (2 * m) → F) :=
        { toFun := fun z j ↦ B₂' z (Fin.cast hdiv4m.symm j)
          map_add' := fun z₁ z₂ ↦ by funext j; simp
          map_smul' := fun a z ↦ by funext j; simp }
      have hcB₂_eval : ∀ z, cB₂.eval (arithInterpretation F) z = B₂ z := fun z ↦ by
        funext j
        simpa [cB₂, B₂] using congrFun (hcB₂_ev z) (Fin.cast hdiv4m.symm j)
      have hB₂_hn : ∀ z, hammingNorm (B₂ z) = hammingNorm (B₂' z) := fun z ↦ by
        unfold hammingNorm
        rw [Finset.card_filter, Finset.card_filter]
        exact Fintype.sum_equiv (Fin.castOrderIso hdiv4m.symm).toEquiv _ _ fun _ ↦ rfl
      let c₁ : Circuit (arithSignature F) N (4 * m) := Em.circuit.comp cB₁
      let c_zw : Circuit (arithSignature F) N (4 * m + 2 * m) :=
        ((Circuit.id (arithSignature F) (4 * m)).append cB₂).comp c₁
      let c_xzw : Circuit (arithSignature F) N (N + (4 * m + 2 * m)) :=
        (Circuit.id (arithSignature F) N).append c_zw
      let padSel : Fin (4 * N) → Fin (N + (4 * m + 2 * m)) := fun idx ↦
        if h : idx.val < N + (4 * m + 2 * m) then ⟨idx.val, h⟩ else ⟨0, by omega⟩
      let cFull : Circuit (arithSignature F) N (4 * N) := c_xzw.comapOutputs padSel
      let rawMap : (Fin N → F) →ₗ[F] (Fin (N + (4 * m + 2 * m)) → F) :=
        { toFun := fun x ↦
            let z := Em.encode (B₁ x)
            Fin.append x (Fin.append z (B₂ z))
          map_add' := fun x y ↦ by
            funext idx
            refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) idx
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
            · simp [Fin.append_right, Fin.append_left]
            · simp [Fin.append_right]
          map_smul' := fun a x ↦ by
            funext idx
            refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) idx
            refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) j
            · simp [Fin.append_right, Fin.append_left]
            · simp [Fin.append_right] }
      let encMap : (Fin N → F) →ₗ[F] (Fin (4 * N) → F) :=
        { toFun := fun x idx ↦ rawMap x (padSel idx)
          map_add' := fun x y ↦ by funext idx; rw [map_add]; rfl
          map_smul' := fun a x ↦ by funext idx; rw [map_smul]; rfl }
      have heval_xzw : ∀ x, c_xzw.eval (arithInterpretation F) x = rawMap x := by
        intro x
        simp only [c_xzw, c_zw, c₁, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring,
          Function.comp_id, hcB₁_ev, Em.eval_circuit, hcB₂_eval, rawMap, LinearMap.coe_mk,
          AddHom.coe_mk]
      let E : LinearEncodableCode F N (4 * N) :=
        { encode := encMap
          injective := fun x y hEq ↦ by
            funext i
            have hi_lt1 : i.val < 4 * N := by omega
            have hi_lt2 : i.val < N + (4 * m + 2 * m) := by omega
            have hval := congrFun hEq ⟨i.val, hi_lt1⟩
            have hsel : padSel ⟨i.val, hi_lt1⟩ = Fin.castAdd (4 * m + 2 * m) i := by
              ext; simp [padSel, hi_lt2]
            simpa [encMap, rawMap, hsel, Fin.append_left] using hval
          circuit := cFull
          eval_circuit := fun x ↦ by
            funext idx
            simp only [cFull, Circuit.eval_comapOutputs, Function.comp_apply, heval_xzw,
              encMap, LinearMap.coe_mk, AddHom.coe_mk] }
      refine ⟨E, ?_, ?_⟩
      · have hcB₂_sz' : cB₂.size ≤ 9 * (4 * m) := hcB₂_sz
        have hsz : E.circuit.size = cB₁.size + Em.circuit.size + cB₂.size := by
          simp only [E, cFull, c_xzw, c_zw, c₁, Circuit.comapOutputs_size, Circuit.size_append,
            Circuit.size_comp, Circuit.size_wiring, zero_add]
        omega
      · intro x hx
        set z := Em.encode (B₁ x)
        set w := B₂ z
        have hhn_ge_x : hammingNorm x ≤ hammingNorm (E.encode x) := by
          let embX : Fin N ↪ Fin (4 * N) :=
            ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ by
              have hv : a.val = b.val := congrArg (Fin.val (n := 4 * N)) h
              exact Fin.ext hv⟩
          have hsub : (Finset.univ.filter fun i : Fin N ↦ x i ≠ 0).map embX ⊆
              Finset.univ.filter fun idx : Fin (4 * N) ↦ E.encode x idx ≠ 0 := by
            intro idx hidx
            rcases Finset.mem_map.mp hidx with ⟨i, hi, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hi_lt : i.val < N + (4 * m + 2 * m) := by omega
            have hsel : padSel (embX i) = Fin.castAdd (4 * m + 2 * m) i := by
              ext
              change (padSel ⟨i.val, by omega⟩).val = i.val
              simp [padSel, hi_lt]
            have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
            simpa [E, encMap, rawMap, hsel, Fin.append_left] using hxi
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_map] at hcard
          exact hcard
        have hhn_ge_zw : hammingNorm z + hammingNorm w ≤ hammingNorm (E.encode x) := by
          let embZ : Fin (4 * m) ↪ Fin (4 * N) :=
            ⟨fun i ↦ ⟨N + i.val, by omega⟩, fun a b h ↦ by
              have hv : N + a.val = N + b.val := congrArg Fin.val h
              exact Fin.ext (by omega)⟩
          let embW : Fin (2 * m) ↪ Fin (4 * N) :=
            ⟨fun i ↦ ⟨N + 4 * m + i.val, by omega⟩, fun a b h ↦ by
              have hv : N + 4 * m + a.val = N + 4 * m + b.val := congrArg Fin.val h
              exact Fin.ext (by omega)⟩
          let SZ := (Finset.univ.filter fun i : Fin (4 * m) ↦ z i ≠ 0).map embZ
          let SW := (Finset.univ.filter fun i : Fin (2 * m) ↦ w i ≠ 0).map embW
          have hdisj : Disjoint SZ SW := by
            rw [Finset.disjoint_left]
            intro idx h1 h2
            rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
            rcases Finset.mem_map.mp h2 with ⟨j, _, hEq⟩
            have hv : N + 4 * m + j.val = N + i.val := congrArg Fin.val hEq
            omega
          have hsubZ : SZ ⊆ Finset.univ.filter fun idx : Fin (4 * N) ↦ E.encode x idx ≠ 0 := by
            intro idx hidx
            rcases Finset.mem_map.mp hidx with ⟨i, hi, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hi_lt : N + i.val < N + (4 * m + 2 * m) := by omega
            have hsel : padSel (embZ i) = Fin.natAdd N (Fin.castAdd (2 * m) i) := by
              ext
              change (padSel ⟨N + i.val, by omega⟩).val = N + i.val
              simp [padSel, hi_lt]
            have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
            simpa [E, encMap, rawMap, hsel, Fin.append_right, Fin.append_left, z] using hzi
          have hsubW : SW ⊆ Finset.univ.filter fun idx : Fin (4 * N) ↦ E.encode x idx ≠ 0 := by
            intro idx hidx
            rcases Finset.mem_map.mp hidx with ⟨j, hj, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hj_lt : N + 4 * m + j.val < N + (4 * m + 2 * m) := by omega
            have hsel : padSel (embW j) = Fin.natAdd N (Fin.natAdd (4 * m) j) := by
              ext
              change (padSel ⟨N + 4 * m + j.val, by omega⟩).val = N + (4 * m + j.val)
              simp only [padSel, hj_lt, ↓reduceDIte]
              omega
            have hwj : w j ≠ 0 := (Finset.mem_filter.mp hj).2
            simpa [E, encMap, rawMap, hsel, Fin.append_right, z, w] using hwj
          have hcard : SZ.card + SW.card ≤ hammingNorm (E.encode x) := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card (Finset.union_subset hsubZ hsubW)
          have hSZ : SZ.card = hammingNorm z := Finset.card_map embZ
          have hSW : SW.card = hammingNorm w := Finset.card_map embW
          omega
        by_cases hx_big : N / 2500 < hammingNorm x
        · omega
        · have hx_le : hammingNorm x ≤ N / 2500 := Nat.le_of_not_lt hx_big
          have hx_pos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx
          have hB₁_pos : 0 < hammingNorm (B₁ x) := lt_of_lt_of_le (by omega) (hB₁_exp x hx_le)
          have hB₁_ne : B₁ x ≠ 0 := hammingNorm_pos_iff.mp hB₁_pos
          have hz_dist : m ≤ 2500 * hammingNorm z := hEm_dist (B₁ x) hB₁_ne
          by_cases hz_big : 4 * m / 2500 < hammingNorm z
          · omega
          · have hz_le : hammingNorm z ≤ 4 * m / 2500 := Nat.le_of_not_lt hz_big
            have hw_ge : 2 * hammingNorm z ≤ hammingNorm w := by
              rw [show hammingNorm w = hammingNorm (B₂' z) from hB₂_hn z]
              exact hB₂_exp z hz_le
            omega

/-- **Asymptotically good linear-time encodable codes over finite fields** (D. A. Spielman,
*Linear-time encodable and decodable error-correcting codes*, IEEE Trans. Inform. Theory
**42**(6) (1996), Theorem 19, `doi:10.1109/18.556668`): with explicit universal constants
`cLen = 4`, `cSize = 60`, and `δ₀ = 1 / 10000`, over every finite field `F` and message length
`m ≥ 1`, there exists an injective `F`-linear code `E : LinearEncodableCode F m (4 * m)` with
arithmetic-circuit size at most `60 * m` and relative minimum distance at least `1 / 10000`. -/
theorem spielman_linear_encodable_code :
    ∃ (cLen cSize : ℕ) (δ₀ : ℝ),
      2 ≤ cLen ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [Finite F] (m : ℕ), 1 ≤ m →
        ∃ E : LinearEncodableCode F m (cLen * m),
          E.circuit.size ≤ cSize * m ∧ δ₀ ≤ encodingRelDist E.encode := by
  refine ⟨4, 60, (1 : ℝ) / 10000, by decide, by norm_num, by norm_num, ?_⟩
  intro F _ _ _ m hm
  obtain ⟨E, hsz, hdist⟩ := exists_spielman_code_aux (F := F) m hm
  refine ⟨E, hsz, ?_⟩
  refine le_codeMinRelDist_of_forall (by norm_num) ?_
  rintro cw ⟨x, rfl⟩ cw' ⟨y, rfl⟩ hne
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hne (congrArg E.encode hEq)
  have hhd_eq : hammingDist (E.encode x) (E.encode y) = hammingNorm (E.encode (x - y)) := by
    unfold hammingDist hammingNorm
    congr 1
    ext i
    simp [map_sub, sub_eq_zero]
  have hnat : m ≤ 2500 * hammingDist (E.encode x) (E.encode y) := hhd_eq ▸ hdist (x - y) hxy
  have hreal : (m : ℝ) ≤ 2500 * (hammingDist (E.encode x) (E.encode y) : ℝ) := by
    exact_mod_cast hnat
  rw [finRelHammingDist_eq_div]
  have h4m_pos : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10000) h4m_pos]
  push_cast
  linarith

/-- **Square tensor-product linear-time encodable code**: there exist universal constants
`cLen ≥ 2`, `cBaseSize`, `cTensorSize : ℕ`, and `δ₀, δTensor ∈ (0, 1)` (`δTensor = δ₀ ^ 2`) such
that for every finite field `F` and every message length `k ≥ 1`, letting `s := squareSide k`,
there is a base code `E₀ : LinearEncodableCode F s (cLen * s)` with
`E₀.circuit.size ≤ cBaseSize * s`, `δ₀ ≤ encodingRelDist E₀.encode`, and zero-padded restriction
`E := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self k)` satisfying block-length bound
`(cLen * s) * (cLen * s) ≤ 4 * cLen ^ 2 * k`, circuit-size bound
`E.circuit.size ≤ cTensorSize * k`, and relative-distance bound
`δTensor ≤ encodingRelDist E.encode`. -/
theorem exists_squareTensorBaseCode :
    ∃ (cLen cBaseSize cTensorSize : ℕ) (δ₀ δTensor : ℝ),
      2 ≤ cLen ∧ 0 < δ₀ ∧ δTensor = δ₀ ^ 2 ∧ 0 < δTensor ∧ δTensor < 1 ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] [Finite F] (k : ℕ), 1 ≤ k →
        let s := squareSide k
        ∃ E₀ : LinearEncodableCode F s (cLen * s),
          E₀.circuit.size ≤ cBaseSize * s ∧
          δ₀ ≤ encodingRelDist E₀.encode ∧
          (cLen * s) * (cLen * s) ≤ 4 * cLen ^ 2 * k ∧
          ((E₀.tensor E₀).padRestrict (le_squareSide_mul_self k)).circuit.size ≤
            cTensorSize * k ∧
          δTensor ≤
            encodingRelDist ((E₀.tensor E₀).padRestrict (le_squareSide_mul_self k)).encode := by
  obtain ⟨cLen, cSize, δ₀, hcLen, hδ₀_pos, hδ₀_lt, hcode⟩ := spielman_linear_encodable_code.{u}
  refine ⟨cLen, cSize, 4 * cSize * (1 + cLen) + 1, δ₀, δ₀ ^ 2, hcLen, hδ₀_pos, rfl,
    pow_pos hδ₀_pos 2, pow_lt_one₀ hδ₀_pos.le hδ₀_lt (by omega), ?_⟩
  intro F _ _ _ k hk
  set s := squareSide k
  have hs1 : 1 ≤ s := one_le_squareSide k
  have hss4 : s * s ≤ 4 * k := squareSide_mul_self_le_four_mul hk
  obtain ⟨E₀, hE₀_size, hE₀_dist⟩ := hcode F s hs1
  refine ⟨E₀, hE₀_size, hE₀_dist, ?_, ?_, ?_⟩
  · calc (cLen * s) * (cLen * s) = cLen ^ 2 * (s * s) := by ring
      _ ≤ cLen ^ 2 * (4 * k) := Nat.mul_le_mul_left _ hss4
      _ = 4 * cLen ^ 2 * k := by ring
  · have hpad := LinearEncodableCode.size_padRestrict_le (le_squareSide_mul_self k) (E₀.tensor E₀)
    have hten := LinearEncodableCode.size_tensor_le E₀ E₀
    have hten2 : (E₀.tensor E₀).circuit.size ≤ cSize * (1 + cLen) * (s * s) := by
      calc (E₀.tensor E₀).circuit.size
          ≤ s * E₀.circuit.size + (cLen * s) * E₀.circuit.size := hten
        _ ≤ s * (cSize * s) + (cLen * s) * (cSize * s) := by gcongr
        _ = cSize * (1 + cLen) * (s * s) := by ring
    calc ((E₀.tensor E₀).padRestrict (le_squareSide_mul_self k)).circuit.size
        ≤ (E₀.tensor E₀).circuit.size + 1 := hpad
      _ ≤ cSize * (1 + cLen) * (s * s) + 1 := Nat.add_le_add_right hten2 1
      _ ≤ cSize * (1 + cLen) * (4 * k) + 1 := by gcongr
      _ ≤ (4 * cSize * (1 + cLen) + 1) * k := by nlinarith
  · have hℓ_pos : 0 < cLen * s := Nat.mul_pos (by omega) (by omega)
    have hmul := LinearEncodableCode.mul_le_encodingRelDist_tensor hℓ_pos hℓ_pos E₀ E₀
    have hpad_dist :=
      LinearEncodableCode.encodingRelDist_le_padRestrict (le_squareSide_mul_self k) (E₀.tensor E₀)
    have hsq : δ₀ ^ 2 ≤ encodingRelDist E₀.encode * encodingRelDist E₀.encode := by
      rw [sq]
      exact mul_le_mul hE₀_dist hE₀_dist hδ₀_pos.le (codeMinRelDist_nonneg _)
    exact (hsq.trans hmul).trans hpad_dist

end PaperLib.Coding
