module

public import PaperLib.InformationTheory.Coding.CyclicBCHDuality

import PaperLib.InformationTheory.Coding.BCHCode.Bounds
import Mathlib.Data.Nat.Log

/-!
# Defining-Set Consecutive Runs and Minimum Distance Bounds for Euclidean Dual BCH Codes

Consecutive-zero run structure of the defining set of the Euclidean dual of a narrow-sense
primitive BCH code `Coding.bchCode F n β δ 1` of block length `n = q ^ m - 1` over `F`
(`q = Fintype.card F`), following Gong–Ding–Li (2022) and establishing the sharpened case boundary
`3 ≤ q` on Case 4, under standard Lean axioms:

1. **Modular congruence criterion and symmetry/remainder reductions (`Coding`)**:
   `Coding.mem_definingSet_euclideanDual_bchCode_one_iff`,
   `Coding.dvd_mul_pow_sub_add_of_dvd`, `Coding.not_dvd_mul_pow_add_of_not_dvd_symm`, and
   `Coding.dvd_mul_pow_add_iff_dvd_rem`.
2. **Gong–Ding–Li consecutive-zero run function (`Coding`)**:
   `Coding.euclideanDualBchRun`, `Coding.euclideanDualBchRun_def`, exact branch characterizations
   `Coding.euclideanDualBchRun_case1` through `Coding.euclideanDualBchRun_case5`, exhaustive case
   classification `Coding.euclideanDualBchRun_cases`, and tight bounds
   `Coding.two_le_euclideanDualBchRun_of_lt` and `Coding.euclideanDualBchRun_lt_pow_sub_one`.
3. **Consecutive defining-set theorem and BCH distance lower bound (`Coding`)**:
   `Coding.definingSet_euclideanDual_bchCode_one_consecutive` showing that every residue `j` with
   `0 ≤ j < euclideanDualBchRun q m δ` lies in `definingSet β (Submodule.euclideanDual
   (bchCode F n β δ 1))` while `euclideanDualBchRun q m δ` does not, together with
   `Coding.bch_bound_euclideanDual_bchCode_of_run`.
4. **Concrete non-vacuity and sharpness witnesses (`Coding`)**:
   explicit witnesses at `q = 3, m = 3, δ = 9` (Case 4 giving run `2`), `q = 2, m = 4, δ = 3`
   (Case 2 giving run `7`, witnessing the necessity of `3 ≤ q` in Case 4), and `q = 7, m = 1,
   δ = 3` (Case 3 at `m = 1` giving run `4`).

## Main declarations

* `Coding.mem_definingSet_euclideanDual_bchCode_one_iff`,
  `Coding.dvd_mul_pow_sub_add_of_dvd`, `Coding.not_dvd_mul_pow_add_of_not_dvd_symm`,
  `Coding.dvd_mul_pow_add_iff_dvd_rem`.
* `Coding.euclideanDualBchRun`, `Coding.euclideanDualBchRun_def`,
  `Coding.euclideanDualBchRun_case1`, `Coding.euclideanDualBchRun_case2`,
  `Coding.euclideanDualBchRun_case3`, `Coding.euclideanDualBchRun_case4`,
  `Coding.euclideanDualBchRun_case5`, `Coding.euclideanDualBchRun_cases`,
  `Coding.two_le_euclideanDualBchRun_of_lt`, `Coding.euclideanDualBchRun_lt_pow_sub_one`.
* `Coding.definingSet_euclideanDual_bchCode_one_consecutive`,
  `Coding.bch_bound_euclideanDual_bchCode_of_run`.
* `Coding.euclideanDualBchRun_three_three_nine`, `Coding.euclideanDualBchRun_two_four_three`,
  `Coding.euclideanDualBchRun_seven_one_three`,
  `Coding.euclideanDual_bchCode_zmod_three_26_9`, `Coding.euclideanDual_bchCode_zmod_two_15_3`,
  `Coding.euclideanDual_bchCode_zmod_seven_6_3`.
-/

public section

open Finset Polynomial TauCeti

namespace Coding

/-! ### 1. Modular Congruence Criterion and Reduction Lemmas -/

section ModularCriterion

private lemma le_pow_of_pos {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) : q ≤ q ^ k := by
  calc
    q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ k := Nat.pow_le_pow_right hq hk

private lemma pow_le_pow_both {a b k m : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hkm : k ≤ m) :
    a ^ k ≤ b ^ m :=
  (Nat.pow_le_pow_left hab k).trans (Nat.pow_le_pow_right (le_trans ha hab) hkm)

private lemma pos_of_eq_pow_sub_one {q n m : ℕ} [NeZero n] (hn : n = q ^ m - 1) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  rw [pow_zero, Nat.sub_self] at hn
  exact NeZero.ne n hn

private lemma two_le_of_eq_pow_sub_one {q n m : ℕ} [NeZero n] (hn : n = q ^ m - 1) : 2 ≤ q := by
  by_contra hq
  have hpow : q ^ m ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : q ≤ 1) with rfl | rfl
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · rw [zero_pow hm_pos.ne']
        decide
    · simp
  have hn0 : n = 0 := by omega
  exact NeZero.ne n hn0

private lemma zmod_pow_eq_one_of_eq_pow_sub_one {q n m : ℕ} [NeZero n] (hn : n = q ^ m - 1) :
    (q : ZMod n) ^ m = 1 := by
  have hq : 2 ≤ q := two_le_of_eq_pow_sub_one hn
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hqm : q ^ m = n + 1 := by omega
  rw [← Nat.cast_pow, hqm, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma zmod_pow_mod_of_pow_eq_one {n q m : ℕ} (hqm : (q : ZMod n) ^ m = 1) (k : ℕ) :
    (q : ZMod n) ^ k = (q : ZMod n) ^ (k % m) := by
  conv_lhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, hqm, one_pow, one_mul]

/-- **Modular congruence criterion for Euclidean dual BCH defining sets**: when
`n = Fintype.card F ^ m - 1` (`n ≠ 0`) and `hβ : IsPrimitiveRoot β n`, an index `j : ZMod n` lies
in `definingSet β (Submodule.euclideanDual (bchCode F n β δ 1))` if and only if
`¬ (n ∣ x * Fintype.card F ^ k + j.val)` for all `1 ≤ x < δ` and `k < m`. -/
theorem mem_definingSet_euclideanDual_bchCode_one_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n m : ℕ} [NeZero n] (hn : n = Fintype.card F ^ m - 1) {β : E}
    (hβ : IsPrimitiveRoot β n) (δ : ℕ) (j : ZMod n) :
    j ∈ definingSet β (Submodule.euclideanDual (bchCode F n β δ 1)) ↔
      ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * Fintype.card F ^ k + j.val) := by
  set q : ℕ := Fintype.card F
  have hm : 1 ≤ m := pos_of_eq_pow_sub_one hn
  have hqm : (q : ZMod n) ^ m = 1 := zmod_pow_eq_one_of_eq_pow_sub_one hn
  rw [bchCode_def, mem_definingSet_euclideanDual_cyclicCodeOfGenPoly_iff hβ
      (bchGenPoly_dvd_X_pow_sub_one F hβ δ 1),
    ← bchCode_def, definingSet_bchCode F hβ δ 1, mem_bchDefiningSet]
  have hequiv :
      (∃ c < δ - 1, -j ∈ ZMod.cyclotomicCoset n q ((1 + (c : ℤ) : ℤ) : ZMod n)) ↔
        ∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q ^ k + j.val := by
    constructor
    · rintro ⟨c, hc, hmem⟩
      rcases ZMod.mem_cyclotomicCoset.mp hmem with ⟨a, ha⟩
      refine ⟨c + 1, by omega, by omega, a % m, Nat.mod_lt a hm, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have ha' : (c + 1 : ZMod n) * (q : ZMod n) ^ (a % m) = -j := by
        rw [← zmod_pow_mod_of_pow_eq_one hqm a, add_comm (c : ZMod n) 1]
        simpa [Int.cast_add] using ha.symm
      push_cast
      rw [ZMod.natCast_zmod_val, ha', neg_add_cancel]
    · rintro ⟨x, hx1, hxδ, k, _, hdvd⟩
      refine ⟨x - 1, by omega, ZMod.mem_cyclotomicCoset.mpr ⟨k, ?_⟩⟩
      rw [← ZMod.natCast_eq_zero_iff] at hdvd
      push_cast at hdvd
      rw [ZMod.natCast_zmod_val] at hdvd
      have hx_cast : ((1 + ((x - 1 : ℕ) : ℤ) : ℤ) : ZMod n) = (x : ZMod n) := by
        have h1 : (1 : ℤ) + ((x - 1 : ℕ) : ℤ) = (x : ℤ) := by omega
        rw [h1, Int.cast_natCast]
      rw [hx_cast]
      exact (eq_neg_of_add_eq_zero_left hdvd).symm
  rw [hequiv]
  push Not
  rfl

/-- **Exponent-complement symmetry modulo `q ^ m - 1`**: if `n = q ^ m - 1` (`n ≠ 0`), `k ≤ m`,
and `n ∣ x * q ^ k + j`, then `n ∣ j * q ^ (m - k) + x`. -/
theorem dvd_mul_pow_sub_add_of_dvd {n q m k x j : ℕ} [NeZero n] (hn : n = q ^ m - 1)
    (hk : k ≤ m) (hdvd : n ∣ x * q ^ k + j) : n ∣ j * q ^ (m - k) + x := by
  have hqm : (q : ZMod n) ^ m = 1 := zmod_pow_eq_one_of_eq_pow_sub_one hn
  rw [← ZMod.natCast_eq_zero_iff] at hdvd ⊢
  push_cast at hdvd ⊢
  calc
    (j : ZMod n) * (q : ZMod n) ^ (m - k) + (x : ZMod n)
        = (x : ZMod n) * ((q : ZMod n) ^ (m - k) * (q : ZMod n) ^ k) +
          (j : ZMod n) * (q : ZMod n) ^ (m - k) := by
            rw [← pow_add, Nat.sub_add_cancel hk, hqm, mul_one, add_comm]
    _ = (q : ZMod n) ^ (m - k) * ((x : ZMod n) * (q : ZMod n) ^ k + (j : ZMod n)) := by ring
    _ = 0 := by rw [hdvd, mul_zero]

/-- **Contrapositive symmetry reduction**: if `n = q ^ m - 1` (`n ≠ 0`), `k ≤ m`, and
`¬ (n ∣ j * q ^ (m - k) + x)`, then `¬ (n ∣ x * q ^ k + j)`. -/
theorem not_dvd_mul_pow_add_of_not_dvd_symm {n q m k x j : ℕ} [NeZero n]
    (hn : n = q ^ m - 1) (hk : k ≤ m) (hndvd : ¬ (n ∣ j * q ^ (m - k) + x)) :
    ¬ (n ∣ x * q ^ k + j) :=
  fun hdvd ↦ hndvd (dvd_mul_pow_sub_add_of_dvd hn hk hdvd)

/-- **Euclidean-quotient remainder reduction modulo `q ^ m - 1`**: if `n = q ^ m - 1` (`n ≠ 0`),
`t ≤ m`, and `j = c * q ^ (m - t) + r`, then `n ∣ j * q ^ t + x` if and only if
`n ∣ r * q ^ t + x + c`. -/
theorem dvd_mul_pow_add_iff_dvd_rem {n q m t c r x j : ℕ} [NeZero n] (hn : n = q ^ m - 1)
    (ht : t ≤ m) (hj : j = c * q ^ (m - t) + r) :
    n ∣ j * q ^ t + x ↔ n ∣ r * q ^ t + x + c := by
  have hq : 2 ≤ q := two_le_of_eq_pow_sub_one hn
  have hpow_ge : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hqm : q ^ m = n + 1 := by omega
  have hid : j * q ^ t + x = c * n + (r * q ^ t + x + c) := by
    calc
      j * q ^ t + x = (c * q ^ (m - t) + r) * q ^ t + x := by rw [hj]
      _ = c * (q ^ (m - t) * q ^ t) + r * q ^ t + x := by ring
      _ = c * q ^ m + r * q ^ t + x := by rw [← pow_add, Nat.sub_add_cancel ht]
      _ = c * (n + 1) + r * q ^ t + x := by rw [hqm]
      _ = c * n + (r * q ^ t + x + c) := by ring
  rw [hid, Nat.dvd_add_right (dvd_mul_left n c)]

private lemma not_dvd_of_pos_of_lt {n a : ℕ} (ha_pos : 0 < a) (ha_lt : a < n) : ¬ (n ∣ a) :=
  fun hdvd ↦ absurd (Nat.le_of_dvd ha_pos hdvd) (not_le.mpr ha_lt)

private lemma zero_not_dvd_mul_pow {n q m x k : ℕ} [NeZero n] (hn : n = q ^ m - 1)
    (hx1 : 1 ≤ x) (hxn : x < n) (hk : k ≤ m) : ¬ (n ∣ x * q ^ k + 0) :=
  not_dvd_mul_pow_add_of_not_dvd_symm hn hk (by
    simpa only [zero_mul, zero_add] using not_dvd_of_pos_of_lt hx1 hxn)

end ModularCriterion

/-! ### 2. Gong–Ding–Li Consecutive-Zero Run Function -/

section RunFunction

/-- The **Gong–Ding–Li consecutive-zero run length** `I(q, m, δ)` for the Euclidean dual of
`bchCode F (q ^ m - 1) β δ 1` over a finite field of order `q`, in the range
`3 ≤ δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)`. It returns `q - a` (Case 3), `2` (Case 4,
requiring `3 ≤ q`), `q ^ (m - t) - a` (Case 1), `q ^ (m - t) - q + 1` (Case 2), or
`(b + 1) * q ^ (m - t) - 1` (Case 5), and `0` outside those regimes. -/
def euclideanDualBchRun (q m δ : ℕ) : ℕ :=
  if 1 ≤ m ∧ q ^ (m - 1) ≤ δ ∧ δ < (q - 2) * q ^ (m - 1) then
    q - δ / q ^ (m - 1)
  else if 2 ≤ m ∧ 3 ≤ q ∧ (q - 2) * q ^ (m - 1) ≤ δ ∧
      δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2) then
    2
  else
    match (List.range' 1 (m - 2)).findSome? fun t ↦
      if q ^ t ≤ δ ∧ δ < (q - 1) * q ^ t then
        some (q ^ (m - t) - δ / q ^ t)
      else if (q - 1) * q ^ t ≤ δ ∧ δ ≤ q ^ (t + 1) - q + 1 then
        some (q ^ (m - t) - q + 1)
      else none with
    | some r => r
    | none =>
      match (List.range' 1 (m - 1)).findSome? fun t ↦
        if 3 ≤ q ∧ q ^ t - (q - 2) ≤ δ ∧ δ ≤ q ^ t - 1 then
          some ((q ^ t - δ + 1) * q ^ (m - t) - 1)
        else none with
      | some r => r
      | none => 0

/-- Definitional unfolding of `Coding.euclideanDualBchRun`. -/
theorem euclideanDualBchRun_def (q m δ : ℕ) :
    euclideanDualBchRun q m δ =
      if 1 ≤ m ∧ q ^ (m - 1) ≤ δ ∧ δ < (q - 2) * q ^ (m - 1) then
        q - δ / q ^ (m - 1)
      else if 2 ≤ m ∧ 3 ≤ q ∧ (q - 2) * q ^ (m - 1) ≤ δ ∧
          δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2) then
        2
      else
        match (List.range' 1 (m - 2)).findSome? fun t ↦
          if q ^ t ≤ δ ∧ δ < (q - 1) * q ^ t then
            some (q ^ (m - t) - δ / q ^ t)
          else if (q - 1) * q ^ t ≤ δ ∧ δ ≤ q ^ (t + 1) - q + 1 then
            some (q ^ (m - t) - q + 1)
          else none with
        | some r => r
        | none =>
          match (List.range' 1 (m - 1)).findSome? fun t ↦
            if 3 ≤ q ∧ q ^ t - (q - 2) ≤ δ ∧ δ ≤ q ^ t - 1 then
              some ((q ^ t - δ + 1) * q ^ (m - t) - 1)
            else none with
          | some r => r
          | none => 0 := by
  rfl

private lemma list_findSome?_eq_of_unique {α β : Type*} {l : List α} {f : α → Option β}
    {x : α} {y : β} (hx : x ∈ l) (hfx : f x = some y)
    (huniq : ∀ z ∈ l, f z ≠ none → z = x) :
    l.findSome? f = some y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.findSome?_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp [hfx]
    · cases ha : f a with
      | none => simp [ih hxt fun z hz ↦ huniq z (List.mem_cons_of_mem a hz)]
      | some b =>
        have hax : a = x := huniq a List.mem_cons_self (by simp [ha])
        subst hax
        rw [hfx] at ha
        dsimp only
        exact ha.symm

private lemma div_pow_eq_of_bounds {q t a δ : ℕ} (hq : 2 ≤ q) (ha_lo : a * q ^ t ≤ δ)
    (ha_hi : δ ≤ (a + 1) * q ^ t - 1) : δ / q ^ t = a := by
  have hqt_pos : 0 < q ^ t := Nat.one_le_pow t q (by omega)
  have hle : a ≤ δ / q ^ t := (Nat.le_div_iff_mul_le hqt_pos).mpr ha_lo
  have hprod_pos : 0 < (a + 1) * q ^ t := Nat.mul_pos (Nat.succ_pos a) hqt_pos
  have hmul : δ < (a + 1) * q ^ t := by omega
  have hlt : δ / q ^ t < a + 1 := (Nat.div_lt_iff_lt_mul hqt_pos).mpr hmul
  omega

private lemma mem_range'_one_iff {k t : ℕ} :
    t ∈ List.range' 1 k ↔ 1 ≤ t ∧ t ≤ k := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨ht1, htk⟩
    exact ⟨t - 1, by omega, by omega⟩

/-- **Case 1 of `euclideanDualBchRun`**: if `1 ≤ t ≤ m - 2`, `1 ≤ a < q - 1`, and
`a * q ^ t ≤ δ ≤ (a + 1) * q ^ t - 1`, then `euclideanDualBchRun q m δ = q ^ (m - t) - a`. -/
theorem euclideanDualBchRun_case1 {q m δ t a : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m - 2)
    (ha1 : 1 ≤ a) (haq : a < q - 1) (hlo : a * q ^ t ≤ δ) (hhi : δ ≤ (a + 1) * q ^ t - 1) :
    euclideanDualBchRun q m δ = q ^ (m - t) - a := by
  have hq : 3 ≤ q := by omega
  have hm : 3 ≤ m := by omega
  have hqt_pos : 0 < q ^ t := Nat.one_le_pow t q (by omega)
  have hδ_lo : q ^ t ≤ δ := le_trans (by simpa using Nat.mul_le_mul_right (q ^ t) ha1) hlo
  have hδ_hi : δ < (q - 1) * q ^ t := by
    have hmul : (a + 1) * q ^ t ≤ (q - 1) * q ^ t := Nat.mul_le_mul_right (q ^ t) (by omega)
    omega
  have hδ_lt_pow : δ < q ^ (t + 1) := by
    calc
      δ < (q - 1) * q ^ t := hδ_hi
      _ ≤ q * q ^ t := Nat.mul_le_mul_right (q ^ t) (by omega)
      _ = q ^ (t + 1) := (pow_succ' q t).symm
  have hδ_lt_top : δ < q ^ (m - 1) :=
    lt_of_lt_of_le hδ_lt_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have h3_false : ¬ (1 ≤ m ∧ q ^ (m - 1) ≤ δ ∧ δ < (q - 2) * q ^ (m - 1)) := by
    intro h; omega
  have h4_false : ¬ (2 ≤ m ∧ 3 ≤ q ∧ (q - 2) * q ^ (m - 1) ≤ δ ∧
      δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) := by
    intro ⟨_, _, hle, _⟩
    have hpow_le : q ^ (m - 1) ≤ (q - 2) * q ^ (m - 1) :=
      Nat.le_mul_of_pos_left (q ^ (m - 1)) (by omega)
    omega
  have hdiv : δ / q ^ t = a := div_pow_eq_of_bounds (by omega) hlo hhi
  let f : ℕ → Option ℕ := fun s ↦
    if q ^ s ≤ δ ∧ δ < (q - 1) * q ^ s then some (q ^ (m - s) - δ / q ^ s)
    else if (q - 1) * q ^ s ≤ δ ∧ δ ≤ q ^ (s + 1) - q + 1 then some (q ^ (m - s) - q + 1)
    else none
  have hfind : (List.range' 1 (m - 2)).findSome? f = some (q ^ (m - t) - a) := by
    refine list_findSome?_eq_of_unique (mem_range'_one_iff.mpr ⟨ht1, htm⟩) ?_ ?_
    · simp only [f, hδ_lo, hδ_hi, and_self, ↓reduceIte, hdiv]
    · intro s hs hne
      rw [mem_range'_one_iff] at hs
      have hbounds : q ^ s ≤ δ ∧ δ < q ^ (s + 1) := by
        dsimp only [f] at hne
        split_ifs at hne with hs1 hs2
        · refine ⟨hs1.1, lt_of_lt_of_le hs1.2 ?_⟩
          rw [pow_succ']
          exact Nat.mul_le_mul_right (q ^ s) (by omega)
        · have hqs_ge : q ≤ q ^ (s + 1) := le_pow_of_pos (by omega) (by omega)
          refine ⟨le_trans (Nat.le_mul_of_pos_left (q ^ s) (by omega)) hs2.1, by omega⟩
        · contradiction
      have hlt1 : q ^ s < q ^ (t + 1) := lt_of_le_of_lt hbounds.1 hδ_lt_pow
      have hlt2 : q ^ t < q ^ (s + 1) := lt_of_le_of_lt hδ_lo hbounds.2
      rw [Nat.pow_lt_pow_iff_right (by omega)] at hlt1 hlt2
      omega
  rw [euclideanDualBchRun_def]
  simp only [h3_false, h4_false, ↓reduceIte]
  change (match (List.range' 1 (m - 2)).findSome? f with | some r => r | none => _) =
    q ^ (m - t) - a
  rw [hfind]

/-- **Case 2 of `euclideanDualBchRun`**: if `2 ≤ q`, `1 ≤ t ≤ m - 2`, and
`(q - 1) * q ^ t ≤ δ ≤ q ^ (t + 1) - q + 1`, then
`euclideanDualBchRun q m δ = q ^ (m - t) - q + 1`. -/
theorem euclideanDualBchRun_case2 {q m δ t : ℕ} (hq : 2 ≤ q) (ht1 : 1 ≤ t) (htm : t ≤ m - 2)
    (hlo : (q - 1) * q ^ t ≤ δ) (hhi : δ ≤ q ^ (t + 1) - q + 1) :
    euclideanDualBchRun q m δ = q ^ (m - t) - q + 1 := by
  have hm : 3 ≤ m := by omega
  have hqt_pos : 0 < q ^ t := Nat.one_le_pow t q (by omega)
  have hδ_lo : q ^ t ≤ δ := le_trans (Nat.le_mul_of_pos_left (q ^ t) (by omega)) hlo
  have hqs_ge : q ≤ q ^ (t + 1) := le_pow_of_pos (by omega) (by omega)
  have hδ_lt_pow : δ < q ^ (t + 1) := by omega
  have hδ_lt_top : δ < q ^ (m - 1) :=
    lt_of_lt_of_le hδ_lt_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have h3_false : ¬ (1 ≤ m ∧ q ^ (m - 1) ≤ δ ∧ δ < (q - 2) * q ^ (m - 1)) := by
    intro h; omega
  have h4_false : ¬ (2 ≤ m ∧ 3 ≤ q ∧ (q - 2) * q ^ (m - 1) ≤ δ ∧
      δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) := by
    intro ⟨_, hq3, hle, _⟩
    have hpow_le : q ^ (m - 1) ≤ (q - 2) * q ^ (m - 1) :=
      Nat.le_mul_of_pos_left (q ^ (m - 1)) (by omega)
    omega
  let f : ℕ → Option ℕ := fun s ↦
    if q ^ s ≤ δ ∧ δ < (q - 1) * q ^ s then some (q ^ (m - s) - δ / q ^ s)
    else if (q - 1) * q ^ s ≤ δ ∧ δ ≤ q ^ (s + 1) - q + 1 then some (q ^ (m - s) - q + 1)
    else none
  have hfind : (List.range' 1 (m - 2)).findSome? f = some (q ^ (m - t) - q + 1) := by
    refine list_findSome?_eq_of_unique (mem_range'_one_iff.mpr ⟨ht1, htm⟩) ?_ ?_
    · have hnot : ¬ (q ^ t ≤ δ ∧ δ < (q - 1) * q ^ t) := by omega
      simp only [f, hnot, ↓reduceIte, hlo, hhi, and_self]
    · intro s hs hne
      rw [mem_range'_one_iff] at hs
      have hbounds : q ^ s ≤ δ ∧ δ < q ^ (s + 1) := by
        dsimp only [f] at hne
        split_ifs at hne with hs1 hs2
        · refine ⟨hs1.1, lt_of_lt_of_le hs1.2 ?_⟩
          rw [pow_succ']
          exact Nat.mul_le_mul_right (q ^ s) (by omega)
        · have hqs_ge' : q ≤ q ^ (s + 1) := le_pow_of_pos (by omega) (by omega)
          refine ⟨le_trans (Nat.le_mul_of_pos_left (q ^ s) (by omega)) hs2.1, by omega⟩
        · contradiction
      have hlt1 : q ^ s < q ^ (t + 1) := lt_of_le_of_lt hbounds.1 hδ_lt_pow
      have hlt2 : q ^ t < q ^ (s + 1) := lt_of_le_of_lt hδ_lo hbounds.2
      rw [Nat.pow_lt_pow_iff_right (by omega)] at hlt1 hlt2
      omega
  rw [euclideanDualBchRun_def]
  simp only [h3_false, h4_false, ↓reduceIte]
  change (match (List.range' 1 (m - 2)).findSome? f with | some r => r | none => _) =
    q ^ (m - t) - q + 1
  rw [hfind]

/-- **Case 3 of `euclideanDualBchRun`**: for `1 ≤ m`, `1 ≤ a < q - 2`, and
`a * q ^ (m - 1) ≤ δ ≤ (a + 1) * q ^ (m - 1) - 1`, `euclideanDualBchRun q m δ = q - a`. -/
theorem euclideanDualBchRun_case3 {q m δ a : ℕ} (hm : 1 ≤ m) (ha1 : 1 ≤ a) (haq : a < q - 2)
    (hlo : a * q ^ (m - 1) ≤ δ) (hhi : δ ≤ (a + 1) * q ^ (m - 1) - 1) :
    euclideanDualBchRun q m δ = q - a := by
  have hq : 4 ≤ q := by omega
  have hqm1_pos : 0 < q ^ (m - 1) := Nat.one_le_pow (m - 1) q (by omega)
  have hδ_lo : q ^ (m - 1) ≤ δ :=
    le_trans (by simpa using Nat.mul_le_mul_right (q ^ (m - 1)) ha1) hlo
  have hδ_hi : δ < (q - 2) * q ^ (m - 1) := by
    have hmul : (a + 1) * q ^ (m - 1) ≤ (q - 2) * q ^ (m - 1) :=
      Nat.mul_le_mul_right (q ^ (m - 1)) (by omega)
    omega
  have h3_true : 1 ≤ m ∧ q ^ (m - 1) ≤ δ ∧ δ < (q - 2) * q ^ (m - 1) := ⟨hm, hδ_lo, hδ_hi⟩
  rw [euclideanDualBchRun_def]
  simp only [h3_true.1, h3_true.2.1, h3_true.2.2, and_self, ↓reduceIte,
    div_pow_eq_of_bounds (by omega) hlo hhi]

/-- **Case 4 of `euclideanDualBchRun`**: if `2 ≤ m`, `3 ≤ q`, and
`(q - 2) * q ^ (m - 1) ≤ δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)`, then
`euclideanDualBchRun q m δ = 2`. -/
theorem euclideanDualBchRun_case4 {q m δ : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q)
    (hlo : (q - 2) * q ^ (m - 1) ≤ δ)
    (hhi : δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) :
    euclideanDualBchRun q m δ = 2 := by
  have h3_false : ¬ (1 ≤ m ∧ q ^ (m - 1) ≤ δ ∧ δ < (q - 2) * q ^ (m - 1)) := by omega
  have h4_true : 2 ≤ m ∧ 3 ≤ q ∧ (q - 2) * q ^ (m - 1) ≤ δ ∧
      δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2) := ⟨hm, hq, hlo, hhi⟩
  rw [euclideanDualBchRun_def]
  simp only [h3_false, h4_true.1, h4_true.2.1, h4_true.2.2.1, h4_true.2.2.2, and_self, ↓reduceIte]

/-- **Case 5 of `euclideanDualBchRun`**: if `1 ≤ t ≤ m - 1`, `1 ≤ b ≤ q - 2`, `3 ≤ q ^ t - b`, and
`δ = q ^ t - b`, then `euclideanDualBchRun q m δ = (b + 1) * q ^ (m - t) - 1`. -/
theorem euclideanDualBchRun_case5 {q m δ t b : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m - 1) (hb1 : 1 ≤ b)
    (hbq : b ≤ q - 2) (_hδ3 : 3 ≤ q ^ t - b) (hδ : δ = q ^ t - b) :
    euclideanDualBchRun q m δ = (b + 1) * q ^ (m - t) - 1 := by
  have hq : 3 ≤ q := by omega
  have hm : 2 ≤ m := by omega
  have hqt_ge : q ≤ q ^ t := le_pow_of_pos (by omega) ht1
  have hb_lt_qt : b < q ^ t := by omega
  have hδ_lt_qt : δ < q ^ t := by omega
  have hδ_lt_top : δ < q ^ (m - 1) :=
    lt_of_lt_of_le hδ_lt_qt (Nat.pow_le_pow_right (by omega) htm)
  have h3_false : ¬ (1 ≤ m ∧ q ^ (m - 1) ≤ δ ∧ δ < (q - 2) * q ^ (m - 1)) := by omega
  have h4_false : ¬ (2 ≤ m ∧ 3 ≤ q ∧ (q - 2) * q ^ (m - 1) ≤ δ ∧
      δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) := by
    intro ⟨_, _, hle, _⟩
    have hpow_le : q ^ (m - 1) ≤ (q - 2) * q ^ (m - 1) :=
      Nat.le_mul_of_pos_left (q ^ (m - 1)) (by omega)
    omega
  let f₁ : ℕ → Option ℕ := fun s ↦
    if q ^ s ≤ δ ∧ δ < (q - 1) * q ^ s then some (q ^ (m - s) - δ / q ^ s)
    else if (q - 1) * q ^ s ≤ δ ∧ δ ≤ q ^ (s + 1) - q + 1 then some (q ^ (m - s) - q + 1)
    else none
  have hfind₁ : (List.range' 1 (m - 2)).findSome? f₁ = none := by
    rw [List.findSome?_eq_none_iff]
    intro s hs
    rw [mem_range'_one_iff] at hs
    have hqs_ge : q ≤ q ^ (s + 1) := le_pow_of_pos (by omega) (by omega)
    have hs_false1 : ¬ (q ^ s ≤ δ ∧ δ < (q - 1) * q ^ s) := by
      intro ⟨hlo, hhi⟩
      rcases le_or_gt t s with hts | hst
      · have : q ^ t ≤ q ^ s := Nat.pow_le_pow_right (by omega) hts
        omega
      · have hle_qt : q ^ (s + 1) ≤ q ^ t := Nat.pow_le_pow_right (by omega) hst
        have hqs_le : q ≤ q ^ s := le_pow_of_pos (by omega) hs.1
        have hsum : (q - 1) * q ^ s + q ^ s = q ^ (s + 1) := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega), ← pow_succ']
        omega
    have hs_false2 : ¬ ((q - 1) * q ^ s ≤ δ ∧ δ ≤ q ^ (s + 1) - q + 1) := by
      intro ⟨hlo, hhi⟩
      have hqs_le : q ^ s ≤ (q - 1) * q ^ s := Nat.le_mul_of_pos_left (q ^ s) (by omega)
      rcases le_or_gt t s with hts | hst
      · have : q ^ t ≤ q ^ s := Nat.pow_le_pow_right (by omega) hts
        omega
      · have : q ^ (s + 1) ≤ q ^ t := Nat.pow_le_pow_right (by omega) hst
        omega
    simp only [f₁, hs_false1, hs_false2, ↓reduceIte]
  let f₂ : ℕ → Option ℕ := fun s ↦
    if 3 ≤ q ∧ q ^ s - (q - 2) ≤ δ ∧ δ ≤ q ^ s - 1 then
      some ((q ^ s - δ + 1) * q ^ (m - s) - 1)
    else none
  have hprev_lt : ∀ s : ℕ, 1 ≤ s → q ^ (s - 1) < q ^ s - (q - 2) := by
    intro s hs1
    have hmul : (q - 1) * q ^ (s - 1) + q ^ (s - 1) = q ^ s := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega), ← pow_succ', Nat.sub_add_cancel hs1]
    have hqm1_ge : 1 ≤ q ^ (s - 1) := Nat.one_le_pow (s - 1) q (by omega)
    have hge : q - 1 ≤ (q - 1) * q ^ (s - 1) := by
      simpa using Nat.mul_le_mul_left (q - 1) hqm1_ge
    omega
  have hδ_gt_prev : q ^ (t - 1) < δ := lt_of_lt_of_le (hprev_lt t ht1) (by omega)
  have hfind₂ : (List.range' 1 (m - 1)).findSome? f₂ = some ((b + 1) * q ^ (m - t) - 1) := by
    refine list_findSome?_eq_of_unique (mem_range'_one_iff.mpr ⟨ht1, htm⟩) ?_ ?_
    · have hsub : q ^ t - δ = b := by omega
      simp only [f₂, hq, show q ^ t - (q - 2) ≤ δ by omega, show δ ≤ q ^ t - 1 by omega,
        and_self, ↓reduceIte, hsub]
    · intro s hs hne
      rw [mem_range'_one_iff] at hs
      dsimp only [f₂] at hne
      split_ifs at hne with hs_cond
      · have hs_lo : q ^ (s - 1) < δ := lt_of_lt_of_le (hprev_lt s hs.1) hs_cond.2.1
        have hs_hi : δ < q ^ s := by
          have : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
          omega
        by_contra hne_st
        rcases lt_or_gt_of_ne hne_st with hlt | hgt
        · have : q ^ s ≤ q ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have : q ^ t ≤ q ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      · contradiction
  rw [euclideanDualBchRun_def]
  simp only [h3_false, h4_false, ↓reduceIte]
  change (match (List.range' 1 (m - 2)).findSome? f₁ with
    | some r => r
    | none =>
      match (List.range' 1 (m - 1)).findSome? f₂ with
      | some r => r
      | none => 0) = (b + 1) * q ^ (m - t) - 1
  rw [hfind₁, hfind₂]

/-- **Exhaustive case classification for Gong–Ding–Li runs**: whenever `2 ≤ q`, `1 ≤ m`, and
`3 ≤ δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)`, `(q, m, δ)` falls into one of Cases 1–5. -/
theorem euclideanDualBchRun_cases {q m δ : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hδ_low : 3 ≤ δ)
    (hδ_high : δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) :
    (∃ t a : ℕ, 1 ≤ t ∧ t ≤ m - 2 ∧ 1 ≤ a ∧ a < q - 1 ∧
      a * q ^ t ≤ δ ∧ δ ≤ (a + 1) * q ^ t - 1) ∨
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ m - 2 ∧ (q - 1) * q ^ t ≤ δ ∧ δ ≤ q ^ (t + 1) - q + 1) ∨
    (∃ a : ℕ, 1 ≤ a ∧ a < q - 2 ∧ a * q ^ (m - 1) ≤ δ ∧ δ ≤ (a + 1) * q ^ (m - 1) - 1) ∨
    (2 ≤ m ∧ 3 ≤ q ∧ (q - 2) * q ^ (m - 1) ≤ δ) ∨
    (∃ t b : ℕ, 1 ≤ t ∧ t ≤ m - 1 ∧ 1 ≤ b ∧ b ≤ q - 2 ∧ 3 ≤ q ^ t - b ∧ δ = q ^ t - b) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hz : (1 - 1 : ℕ) / 2 = 0 := rfl
    rw [hz] at hδ_high
    simp only [Nat.sub_self, pow_zero, mul_one] at hδ_high
    right; right; left
    exact ⟨δ, by omega, by omega, by simp, by simp⟩
  have hm2 : 2 ≤ m := by omega
  by_cases hq2 : q = 2
  · subst hq2
    have hpow_half : 1 ≤ 2 ^ ((m - 1) / 2) := Nat.one_le_pow _ 2 (by decide)
    have hδ_lt_pow : δ < 2 ^ (m - 1) := by
      simp only [show 2 - 1 = 1 by decide, one_mul] at hδ_high
      omega
    have hm3 : 3 ≤ m := by
      by_contra hm3
      have hm2' : m = 2 := by omega
      subst hm2'
      simp at hδ_high
      omega
    set t : ℕ := Nat.log 2 δ
    have ht_lo : 2 ^ t ≤ δ := Nat.pow_log_le_self 2 (by omega)
    have ht_hi : δ < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) δ
    have ht1 : 1 ≤ t := by
      by_contra ht0
      have ht0' : t = 0 := by omega
      rw [ht0', pow_one] at ht_hi
      omega
    have htm : t ≤ m - 2 := by
      have : 2 ^ t < 2 ^ (m - 1) := lt_of_le_of_lt ht_lo hδ_lt_pow
      rw [Nat.pow_lt_pow_iff_right (by decide)] at this
      omega
    have h2t1 : 2 ≤ 2 ^ (t + 1) := le_pow_of_pos (by decide) (by omega)
    right; left
    exact ⟨t, ht1, htm, by simpa using ht_lo, by omega⟩
  have hq3 : 3 ≤ q := by omega
  by_cases hδ_q : δ < q
  · right; right; right; right
    exact ⟨1, q - δ, le_rfl, by omega, by omega, by omega, by rw [pow_one]; omega,
      by rw [pow_one]; omega⟩
  have hq_le_δ : q ≤ δ := by omega
  by_cases hδ_top : q ^ (m - 1) ≤ δ
  · by_cases hδ_c3 : δ < (q - 2) * q ^ (m - 1)
    · right; right; left
      set a : ℕ := δ / q ^ (m - 1)
      have hqm1_pos : 0 < q ^ (m - 1) := Nat.one_le_pow (m - 1) q (by omega)
      have ha_lo : a * q ^ (m - 1) ≤ δ := Nat.div_mul_le_self δ (q ^ (m - 1))
      have ha_hi : δ ≤ (a + 1) * q ^ (m - 1) - 1 := by
        have hlt : δ < (δ / q ^ (m - 1)) * q ^ (m - 1) + q ^ (m - 1) :=
          Nat.lt_div_mul_add hqm1_pos (a := δ)
        change δ < a * q ^ (m - 1) + q ^ (m - 1) at hlt
        rw [add_mul, one_mul]
        omega
      have ha1 : 1 ≤ a := (Nat.le_div_iff_mul_le hqm1_pos).mpr (by simpa using hδ_top)
      have haq : a < q - 2 := (Nat.div_lt_iff_lt_mul hqm1_pos).mpr hδ_c3
      exact ⟨a, ha1, haq, ha_lo, ha_hi⟩
    · right; right; right; left
      exact ⟨hm2, hq3, by omega⟩
  · have hδ_lt_top : δ < q ^ (m - 1) := by omega
    set t : ℕ := Nat.log q δ
    have ht_lo : q ^ t ≤ δ := Nat.pow_log_le_self q (by omega)
    have ht_hi : δ < q ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) δ
    have ht1 : 1 ≤ t := by
      by_contra ht0
      have ht0' : t = 0 := by omega
      rw [ht0', pow_one] at ht_hi
      omega
    have htm : t ≤ m - 2 := by
      have : q ^ t < q ^ (m - 1) := lt_of_le_of_lt ht_lo hδ_lt_top
      rw [Nat.pow_lt_pow_iff_right (by omega)] at this
      omega
    have hqt_pos : 0 < q ^ t := Nat.one_le_pow t q (by omega)
    by_cases hδ_c1 : δ < (q - 1) * q ^ t
    · left
      set a : ℕ := δ / q ^ t
      have ha_lo : a * q ^ t ≤ δ := Nat.div_mul_le_self δ (q ^ t)
      have ha_hi : δ ≤ (a + 1) * q ^ t - 1 := by
        have hlt : δ < (δ / q ^ t) * q ^ t + q ^ t := Nat.lt_div_mul_add hqt_pos (a := δ)
        change δ < a * q ^ t + q ^ t at hlt
        rw [add_mul, one_mul]
        omega
      have ha1 : 1 ≤ a := (Nat.le_div_iff_mul_le hqt_pos).mpr (by simpa using ht_lo)
      have haq : a < q - 1 := (Nat.div_lt_iff_lt_mul hqt_pos).mpr hδ_c1
      exact ⟨t, a, ht1, htm, ha1, haq, ha_lo, ha_hi⟩
    · have hqt1_ge : q ≤ q ^ (t + 1) := le_pow_of_pos (by omega) (by omega)
      by_cases hδ_c2 : δ ≤ q ^ (t + 1) - q + 1
      · right; left
        exact ⟨t, ht1, htm, by omega, hδ_c2⟩
      · right; right; right; right
        refine ⟨t + 1, q ^ (t + 1) - δ, by omega, by omega, by omega, by omega, ?_, ?_⟩
        · omega
        · omega

private lemma euclideanDualBchRun_elim {q m δ : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hδ_low : 3 ≤ δ)
    (hδ_high : δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) (P : ℕ → Prop)
    (h1 : ∀ t a : ℕ, 1 ≤ t → t ≤ m - 2 → 1 ≤ a → a < q - 1 →
      a * q ^ t ≤ δ → δ ≤ (a + 1) * q ^ t - 1 → P (q ^ (m - t) - a))
    (h2 : ∀ t : ℕ, 1 ≤ t → t ≤ m - 2 → (q - 1) * q ^ t ≤ δ → δ ≤ q ^ (t + 1) - q + 1 →
      P (q ^ (m - t) - q + 1))
    (h3 : ∀ a : ℕ, 1 ≤ a → a < q - 2 → a * q ^ (m - 1) ≤ δ → δ ≤ (a + 1) * q ^ (m - 1) - 1 →
      P (q - a))
    (h4 : 2 ≤ m → 3 ≤ q → (q - 2) * q ^ (m - 1) ≤ δ → P 2)
    (h5 : ∀ t b : ℕ, 1 ≤ t → t ≤ m - 1 → 1 ≤ b → b ≤ q - 2 → 3 ≤ q ^ t - b → δ = q ^ t - b →
      P ((b + 1) * q ^ (m - t) - 1)) :
    P (euclideanDualBchRun q m δ) := by
  rcases euclideanDualBchRun_cases hq hm hδ_low hδ_high with
    ⟨t, a, ht1, htm, ha1, haq, hlo, hhi⟩ |
    ⟨t, ht1, htm, hlo, hhi⟩ |
    ⟨a, ha1, haq, hlo, hhi⟩ |
    ⟨hm2, hq3, hlo⟩ |
    ⟨t, b, ht1, htm, hb1, hbq, h3, hδ⟩
  · rw [euclideanDualBchRun_case1 ht1 htm ha1 haq hlo hhi]
    exact h1 t a ht1 htm ha1 haq hlo hhi
  · rw [euclideanDualBchRun_case2 hq ht1 htm hlo hhi]
    exact h2 t ht1 htm hlo hhi
  · rw [euclideanDualBchRun_case3 hm ha1 haq hlo hhi]
    exact h3 a ha1 haq hlo hhi
  · rw [euclideanDualBchRun_case4 hm2 hq3 hlo hδ_high]
    exact h4 hm2 hq3 hlo
  · rw [euclideanDualBchRun_case5 ht1 htm hb1 hbq h3 hδ]
    exact h5 t b ht1 htm hb1 hbq h3 hδ

/-- Lower bound `2 ≤ euclideanDualBchRun q m δ` in the Gong–Ding–Li range. -/
theorem two_le_euclideanDualBchRun_of_lt {q m δ : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hδ_low : 3 ≤ δ) (hδ_high : δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) :
    2 ≤ euclideanDualBchRun q m δ := by
  refine euclideanDualBchRun_elim hq hm hδ_low hδ_high (fun r ↦ 2 ≤ r) ?_ ?_ ?_ ?_ ?_
  · intro t a ht1 htm ha1 haq _ _
    have hq3 : 3 ≤ q := by omega
    have hpow : q ^ 2 ≤ q ^ (m - t) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : q + 1 ≤ q ^ 2 := by
      have : q * 2 ≤ q * q := Nat.mul_le_mul_left q (by omega)
      nlinarith
    omega
  · intro t ht1 htm _ _
    have hpow : q ^ 2 ≤ q ^ (m - t) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : 2 * q ≤ q ^ 2 := by
      have : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq
      nlinarith
    omega
  · intro a ha1 haq _ _
    omega
  · intro _ _ _
    exact le_rfl
  · intro t b ht1 htm hb1 hbq _ _
    have hq3 : 3 ≤ q := by omega
    have hpow : 3 ≤ q ^ (m - t) := le_trans hq3 (le_pow_of_pos (by omega) (by omega))
    have hmul : 2 * 3 ≤ (b + 1) * q ^ (m - t) := Nat.mul_le_mul (by omega) hpow
    omega

/-- Strict upper bound `euclideanDualBchRun q m δ < q ^ m - 1` in the Gong–Ding–Li range. -/
theorem euclideanDualBchRun_lt_pow_sub_one {q m δ : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hδ_low : 3 ≤ δ) (hδ_high : δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) :
    euclideanDualBchRun q m δ < q ^ m - 1 := by
  refine euclideanDualBchRun_elim hq hm hδ_low hδ_high (fun r ↦ r < q ^ m - 1) ?_ ?_ ?_ ?_ ?_
  · intro t a ht1 htm ha1 _ _ _
    have hq3 : 3 ≤ q := by omega
    have hpow0 : 1 ≤ q ^ (m - t) := Nat.one_le_pow (m - t) q (by omega)
    have hpow1 : q ^ (m - t) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : q ^ (m - 1) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · intro t ht1 htm _ _
    have hpow1 : q ^ (m - t) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : q ^ (m - 1) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow_ge : q ≤ q ^ (m - t) := le_pow_of_pos (by omega) (by omega)
    omega
  · intro a ha1 haq hlo hhi
    have hq4 : 4 ≤ q := by omega
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at hlo hhi ⊢
      omega
    · have hm2 : 2 ≤ m := by omega
      have hpow : q ^ 2 ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm2
      have hsq : q + 1 < q ^ 2 := by nlinarith
      omega
  · intro hm2 hq3 _
    have hpow : 3 ^ 2 ≤ q ^ m := pow_le_pow_both (by decide) hq3 hm2
    omega
  · intro t b ht1 htm hb1 hbq _ _
    have hq3 : 3 ≤ q := by omega
    have hpow1 : q ^ (m - t) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (b + 1) * q ^ (m - t) ≤ (q - 1) * q ^ (m - 1) :=
      Nat.mul_le_mul (by omega) hpow1
    have hmul_sub : (q - 1) * q ^ (m - 1) = q ^ m - q ^ (m - 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hm]
    have hqm1_ge : 3 ≤ q ^ (m - 1) := le_trans hq3 (le_pow_of_pos (by omega) (by omega))
    have hqm1_le : q ^ (m - 1) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    omega

end RunFunction

/-! ### 3. Main Gong–Ding–Li Consecutive-Zero Theorem and BCH Distance Bound -/

section MainTheorem

private lemma val_natCast_lt {n j : ℕ} (hj : j < n) : (j : ZMod n).val = j := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]

private lemma case1_mem_and_not_mem {q n m δ t a : ℕ} [NeZero n] (hn : n = q ^ m - 1)
    (ht1 : 1 ≤ t) (htm : t ≤ m - 2) (ha1 : 1 ≤ a) (haq : a < q - 1)
    (hlo : a * q ^ t ≤ δ) (hhi : δ ≤ (a + 1) * q ^ t - 1) :
    let run := q ^ (m - t) - a
    (∀ j < run, ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q ^ k + j)) ∧
    (∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q ^ k + run) := by
  have hq : 3 ≤ q := by omega
  have hm : 3 ≤ m := by omega
  have hqm_ge : 27 ≤ q ^ m := pow_le_pow_both (by decide) hq hm
  have hqm1_lt : q ^ (m - 1) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  have hqmt_le : q ^ (m - t) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqmt_ge : q ^ 2 ≤ q ^ (m - t) := Nat.pow_le_pow_right (by omega) (by omega)
  have ha1_le_qmt : a + 1 ≤ q ^ (m - t) := by
    have : q ≤ q ^ 2 := by nlinarith
    omega
  have hrun_lt_n : q ^ (m - t) - a < n := by
    rw [hn]
    omega
  have hδ_lt_n : δ < n := by
    have hmul : (a + 1) * q ^ t ≤ (q - 1) * q ^ t := Nat.mul_le_mul_right (q ^ t) (by omega)
    have hlt_qt1 : (q - 1) * q ^ t < q ^ (t + 1) := by
      have hqt_pos : 0 < q ^ t := Nat.one_le_pow t q (by omega)
      rw [pow_succ']
      have : (q - 1) * q ^ t + q ^ t = q * q ^ t := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hqt1_le : q ^ (t + 1) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hn]
    omega
  refine ⟨fun j hj x hx1 hxδ k hk ↦ ?_, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · exact zero_not_dvd_mul_pow hn hx1 (lt_trans hxδ hδ_lt_n) hk.le
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_ub : j ≤ q ^ (m - t) - a - 1 := by omega
      have hx_ub : x ≤ (a + 1) * q ^ t - 2 := by omega
      rcases lt_trichotomy k (m - t) with hk_lt | rfl | hk_gt
      · have hqk : q ^ k ≤ q ^ (m - t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hqt_ge : 3 ≤ q ^ t := le_trans hq (le_pow_of_pos (by omega) ht1)
        have h2_le : 2 ≤ (q - 1) * q ^ t := by
          have : 2 * 3 ≤ (q - 1) * q ^ t := Nat.mul_le_mul (by omega) hqt_ge
          omega
        have hx_le_qm1 : x ≤ (q - 1) * q ^ t - 2 := by
          have : (a + 1) * q ^ t ≤ (q - 1) * q ^ t := Nat.mul_le_mul_right (q ^ t) (by omega)
          omega
        have hmul_ub : x * q ^ k ≤ ((q - 1) * q ^ t - 2) * q ^ (m - t - 1) :=
          Nat.mul_le_mul hx_le_qm1 hqk
        have hpow_prod : q ^ t * q ^ (m - t - 1) = q ^ (m - 1) := by
          rw [← pow_add, show t + (m - t - 1) = m - 1 by omega]
        have h2qm : 2 * q ^ (m - t - 1) ≤ (q - 1) * q ^ (m - 1) := by
          rw [← hpow_prod, ← mul_assoc]
          exact Nat.mul_le_mul_right _ h2_le
        have hq_exp : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega), ← pow_succ',
            Nat.sub_add_cancel (by omega)]
        have hmul_eq : ((q - 1) * q ^ t - 2) * q ^ (m - t - 1) =
            (q - 1) * q ^ (m - 1) - 2 * q ^ (m - t - 1) := by
          rw [Nat.sub_mul, mul_assoc, hpow_prod]
        have hj_le2 : j ≤ q ^ (m - 1) - 2 := by omega
        have h1_le_pow : 1 ≤ q ^ (m - t - 1) := Nat.one_le_pow _ q (by omega)
        have hpos : 0 < x * q ^ k + j := by
          have : 1 ≤ x * q ^ k := Nat.mul_pos hx1 (Nat.one_le_pow k q (by omega))
          omega
        have hlt_n : x * q ^ k + j < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
      · apply not_dvd_mul_pow_add_of_not_dvd_symm hn hk.le
        have hmul_ub : j * q ^ (m - (m - t)) ≤ (q ^ (m - t) - (a + 1)) * q ^ t := by
          rw [show m - (m - t) = t by omega]
          exact Nat.mul_le_mul_right (q ^ t) (by omega)
        have hprod : (q ^ (m - t) - (a + 1)) * q ^ t + (a + 1) * q ^ t = q ^ m := by
          rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right (q ^ t) ha1_le_qmt),
            ← pow_add, show m - t + t = m by omega]
        have hpos : 0 < j * q ^ (m - (m - t)) + x := by
          have : 1 ≤ j * q ^ (m - (m - t)) := Nat.mul_pos hj1 (Nat.one_le_pow _ q (by omega))
          omega
        have hlt_n : j * q ^ (m - (m - t)) + x < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
      · apply not_dvd_mul_pow_add_of_not_dvd_symm hn hk.le
        have hmk : m - k ≤ t - 1 := by omega
        have hqmk : q ^ (m - k) ≤ q ^ (t - 1) := Nat.pow_le_pow_right (by omega) hmk
        have hqt_le : q ^ t ≤ q ^ (m - 2) := Nat.pow_le_pow_right (by omega) htm
        have hmul_j : j * q ^ (m - k) ≤ q ^ (m - t) * q ^ (t - 1) :=
          Nat.mul_le_mul (by omega) hqmk
        have hpow_j : q ^ (m - t) * q ^ (t - 1) = q ^ (m - 1) := by
          rw [← pow_add, show m - t + (t - 1) = m - 1 by omega]
        have hx_le : x ≤ (q - 1) * q ^ (m - 2) := by
          have h1 : (a + 1) * q ^ t ≤ (q - 1) * q ^ (m - 2) :=
            Nat.mul_le_mul (by omega) hqt_le
          omega
        have hqm_2 : q ^ (m - 1) + (q - 1) * q ^ (m - 2) = (2 * q - 1) * q ^ (m - 2) := by
          have hqm1_eq : q ^ (m - 1) = q * q ^ (m - 2) := by
            rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
          rw [hqm1_eq, ← add_mul]
          congr 1
          omega
        have hq_sq0 : 2 * q + 3 ≤ q ^ 2 := by nlinarith
        have hq_sq : 2 * q - 1 ≤ q ^ 2 - 4 := by omega
        have hqm_eq : q ^ 2 * q ^ (m - 2) = q ^ m := by
          rw [← pow_add, show 2 + (m - 2) = m by omega]
        have h4_le : 4 ≤ q ^ 2 := by nlinarith
        have h4qm2 : 4 ≤ 4 * q ^ (m - 2) := by
          have : 1 ≤ q ^ (m - 2) := Nat.one_le_pow (m - 2) q (by omega)
          omega
        have hlt_qm : (2 * q - 1) * q ^ (m - 2) ≤ q ^ m - 4 := by
          calc
            (2 * q - 1) * q ^ (m - 2) ≤ (q ^ 2 - 4) * q ^ (m - 2) :=
              Nat.mul_le_mul_right _ hq_sq
            _ = q ^ m - 4 * q ^ (m - 2) := by rw [Nat.sub_mul, hqm_eq]
            _ ≤ q ^ m - 4 := by omega
        have hpos : 0 < j * q ^ (m - k) + x := by
          have : 1 ≤ j * q ^ (m - k) := Nat.mul_pos hj1 (Nat.one_le_pow _ q (by omega))
          omega
        have hlt_n : j * q ^ (m - k) + x < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
  · have hqt : 3 ≤ q ^ t := le_trans hq (le_pow_of_pos (by omega) ht1)
    have h3_le_aqt : 3 ≤ a * q ^ t := by
      have : 1 * 3 ≤ a * q ^ t := Nat.mul_le_mul ha1 hqt
      omega
    refine ⟨a * q ^ t - 1, by omega, by omega, m - t, by omega, ⟨a, ?_⟩⟩
    have hpow : q ^ t * q ^ (m - t) = q ^ m := by
      rw [← pow_add, show t + (m - t) = m by omega]
    have hqm_ge1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have ha_le : a * q ^ (m - t) ≤ a * q ^ m :=
      Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (by omega))
    have hqmt_le_aqm : q ^ (m - t) ≤ a * q ^ m :=
      le_trans (Nat.le_mul_of_pos_left _ ha1) ha_le
    calc
      (a * q ^ t - 1) * q ^ (m - t) + (q ^ (m - t) - a)
          = a * q ^ m - q ^ (m - t) + (q ^ (m - t) - a) := by
            rw [Nat.sub_mul, one_mul, mul_assoc, hpow]
      _ = a * q ^ m - a := by omega
      _ = a * (q ^ m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ = n * a := by rw [← hn, mul_comm]

private lemma case2_mem_and_not_mem {q n m δ t : ℕ} [NeZero n] (hn : n = q ^ m - 1)
    (hq : 2 ≤ q) (ht1 : 1 ≤ t) (htm : t ≤ m - 2)
    (hlo : (q - 1) * q ^ t ≤ δ) (hhi : δ ≤ q ^ (t + 1) - q + 1) :
    let run := q ^ (m - t) - q + 1
    (∀ j < run, ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q ^ k + j)) ∧
    (∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q ^ k + run) := by
  have hm : 3 ≤ m := by omega
  have hqmt_le : q ^ (m - t) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqmt_ge : q ^ 2 ≤ q ^ (m - t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqt1_ge : q ^ 2 ≤ q ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_sq : q ≤ q ^ 2 := by nlinarith
  have hqm1_lt : q ^ (m - 1) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  have hrun_lt_n : q ^ (m - t) - q + 1 < n := by
    rw [hn]
    omega
  have hδ_lt_n : δ < n := by
    have hqt1_le : q ^ (t + 1) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hn]
    omega
  refine ⟨fun j hj x hx1 hxδ k hk ↦ ?_, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · exact zero_not_dvd_mul_pow hn hx1 (lt_trans hxδ hδ_lt_n) hk.le
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_ub : j ≤ q ^ (m - t) - q := by omega
      have hx_ub : x ≤ q ^ (t + 1) - q := by omega
      rcases lt_trichotomy k (m - t) with hk_lt | rfl | hk_gt
      · have hqk : q ^ k ≤ q ^ (m - t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : x * q ^ k ≤ (q ^ (t + 1) - q) * q ^ (m - t - 1) := Nat.mul_le_mul hx_ub hqk
        have hprod1 : q ^ (t + 1) * q ^ (m - t - 1) = q ^ m := by
          rw [← pow_add, show t + 1 + (m - t - 1) = m by omega]
        have hprod2 : q * q ^ (m - t - 1) = q ^ (m - t) := by
          rw [← pow_succ', show m - t - 1 + 1 = m - t by omega]
        have hexp : (q ^ (t + 1) - q) * q ^ (m - t - 1) + (q ^ (m - t) - q) = q ^ m - q := by
          rw [Nat.sub_mul, hprod1, hprod2]
          have hqmt_le_qm : q ^ (m - t) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hpos : 0 < x * q ^ k + j := by
          have : 1 ≤ x * q ^ k := Nat.mul_pos hx1 (Nat.one_le_pow k q (by omega))
          omega
        have hlt_n : x * q ^ k + j < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
      · apply not_dvd_mul_pow_add_of_not_dvd_symm hn hk.le
        have hmul : j * q ^ (m - (m - t)) ≤ (q ^ (m - t) - q) * q ^ t := by
          rw [show m - (m - t) = t by omega]
          exact Nat.mul_le_mul_right (q ^ t) hj_ub
        have hprod1 : q ^ (m - t) * q ^ t = q ^ m := by
          rw [← pow_add, show m - t + t = m by omega]
        have hprod2 : q * q ^ t = q ^ (t + 1) := (pow_succ' q t).symm
        have hexp : (q ^ (m - t) - q) * q ^ t + (q ^ (t + 1) - q) = q ^ m - q := by
          rw [Nat.sub_mul, hprod1, hprod2]
          have hqt1_le_qm : q ^ (t + 1) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hpos : 0 < j * q ^ (m - (m - t)) + x := by
          have : 1 ≤ j * q ^ (m - (m - t)) := Nat.mul_pos hj1 (Nat.one_le_pow _ q (by omega))
          omega
        have hlt_n : j * q ^ (m - (m - t)) + x < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
      · apply not_dvd_mul_pow_add_of_not_dvd_symm hn hk.le
        have hmk : m - k ≤ t - 1 := by omega
        have hqmk : q ^ (m - k) ≤ q ^ (t - 1) := Nat.pow_le_pow_right (by omega) hmk
        have hmul : j * q ^ (m - k) ≤ (q ^ (m - t) - q) * q ^ (t - 1) :=
          Nat.mul_le_mul hj_ub hqmk
        have hprod1 : q ^ (m - t) * q ^ (t - 1) = q ^ (m - 1) := by
          rw [← pow_add, show m - t + (t - 1) = m - 1 by omega]
        have hprod2 : q * q ^ (t - 1) = q ^ t := by
          rw [← pow_succ', show t - 1 + 1 = t by omega]
        have hqt_le_qm1 : q ^ t ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hqt_le_qt1 : q ^ t ≤ q ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hqt1_le : q ^ (t + 1) ≤ (q - 1) * q ^ (m - 2) + q ^ t := by
          have h1 : q ^ (t + 1) - q ^ t = (q - 1) * q ^ t := by
            rw [Nat.sub_mul, one_mul, ← pow_succ']
          have h2 : (q - 1) * q ^ t ≤ (q - 1) * q ^ (m - 2) :=
            Nat.mul_le_mul_left (q - 1) (Nat.pow_le_pow_right (by omega) htm)
          omega
        have hqm_2 : q ^ (m - 1) + (q - 1) * q ^ (m - 2) = (2 * q - 1) * q ^ (m - 2) := by
          have hqm1_eq : q ^ (m - 1) = q * q ^ (m - 2) := by
            rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
          rw [hqm1_eq, ← add_mul]
          congr 1
          omega
        have hq_sq0 : 2 * q ≤ q ^ 2 := by nlinarith
        have hq_sq_le : 2 * q - 1 ≤ q ^ 2 - 1 := by omega
        have hqm_eq : q ^ 2 * q ^ (m - 2) = q ^ m := by
          rw [← pow_add, show 2 + (m - 2) = m by omega]
        have h1_le_qm2 : 1 ≤ q ^ (m - 2) := Nat.one_le_pow (m - 2) q (by omega)
        have hlt_qm : (2 * q - 1) * q ^ (m - 2) ≤ q ^ m - 1 := by
          calc
            (2 * q - 1) * q ^ (m - 2) ≤ (q ^ 2 - 1) * q ^ (m - 2) :=
              Nat.mul_le_mul_right _ hq_sq_le
            _ = q ^ m - q ^ (m - 2) := by rw [Nat.sub_mul, one_mul, hqm_eq]
            _ ≤ q ^ m - 1 := by omega
        have hcomb : (q ^ (m - t) - q) * q ^ (t - 1) + (q ^ (t + 1) - q) ≤
            (2 * q - 1) * q ^ (m - 2) - q := by
          rw [Nat.sub_mul, hprod1, hprod2, ← hqm_2]
          omega
        have hpos : 0 < j * q ^ (m - k) + x := by
          have : 1 ≤ j * q ^ (m - k) := Nat.mul_pos hj1 (Nat.one_le_pow _ q (by omega))
          omega
        have hlt_n : j * q ^ (m - k) + x < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
  · have hqt : 2 ≤ q ^ t := le_trans hq (le_pow_of_pos (by omega) ht1)
    have h2_le_x : 2 ≤ (q - 1) * q ^ t := by
      have : 1 * 2 ≤ (q - 1) * q ^ t := Nat.mul_le_mul (by omega) hqt
      omega
    refine ⟨(q - 1) * q ^ t - 1, by omega, by omega, m - t, by omega, ⟨q - 1, ?_⟩⟩
    have hpow : q ^ t * q ^ (m - t) = q ^ m := by
      rw [← pow_add, show t + (m - t) = m by omega]
    have hle_qm : (q - 1) * q ^ (m - t) ≤ (q - 1) * q ^ m :=
      Nat.mul_le_mul_left (q - 1) (Nat.pow_le_pow_right (by omega) (by omega))
    have hqmt_le_qm : q ^ (m - t) ≤ (q - 1) * q ^ m :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega)) hle_qm
    have hq_le_qmt : q ≤ q ^ (m - t) := le_trans hq_sq hqmt_ge
    have hq_le_qm : q ≤ (q - 1) * q ^ m := by
      have h1 : 1 * q ≤ (q - 1) * q ^ m :=
        Nat.mul_le_mul (by omega) (le_pow_of_pos (by omega) (by omega))
      omega
    have hqm_ge1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    calc
      ((q - 1) * q ^ t - 1) * q ^ (m - t) + (q ^ (m - t) - q + 1)
          = (q - 1) * q ^ m - q ^ (m - t) + (q ^ (m - t) - q + 1) := by
            rw [Nat.sub_mul, one_mul, mul_assoc, hpow]
      _ = (q - 1) * q ^ m - (q - 1) := by omega
      _ = (q - 1) * (q ^ m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ = n * (q - 1) := by rw [← hn, mul_comm]

private lemma case3_mem_and_not_mem {q n m δ a : ℕ} [NeZero n] (hn : n = q ^ m - 1)
    (hm : 1 ≤ m) (hδ_low : 3 ≤ δ) (ha1 : 1 ≤ a) (haq : a < q - 2)
    (hlo : a * q ^ (m - 1) ≤ δ) (hhi : δ ≤ (a + 1) * q ^ (m - 1) - 1) :
    let run := q - a
    (∀ j < run, ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q ^ k + j)) ∧
    (∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q ^ k + run) := by
  have hq : 4 ≤ q := by omega
  have hrun_lt_n : q - a < n := by
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at hlo hhi hn
      omega
    · have hm2 : 2 ≤ m := by omega
      have hpow : q ^ 2 ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm2
      have hsq : q + 1 < q ^ 2 := by nlinarith
      rw [hn]
      omega
  have hδ_lt_n : δ < n := by
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at hlo hhi hn
      omega
    · have hm2 : 2 ≤ m := by omega
      have hqm1_ge : q ≤ q ^ (m - 1) := le_pow_of_pos (by omega) (by omega)
      have hqm_eq : (q - 2) * q ^ (m - 1) + 2 * q ^ (m - 1) = q ^ m := by
        rw [← add_mul, show q - 2 + 2 = q by omega, ← pow_succ', Nat.sub_add_cancel hm]
      have hmul_le : (a + 1) * q ^ (m - 1) ≤ (q - 2) * q ^ (m - 1) :=
        Nat.mul_le_mul_right (q ^ (m - 1)) (by omega)
      rw [hn]
      omega
  refine ⟨fun j hj x hx1 hxδ k hk ↦ ?_, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · exact zero_not_dvd_mul_pow hn hx1 (lt_trans hxδ hδ_lt_n) hk.le
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_ub : j ≤ q - a - 1 := by omega
      rcases eq_or_ne k 0 with rfl | hk0
      · by_cases hm1 : m = 1
        · subst hm1
          simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at hlo hhi hn
          have hx_ub : x ≤ a - 1 := by omega
          have hpos : 0 < x * q ^ 0 + j := by omega
          have hlt_n : x * q ^ 0 + j < n := by
            rw [pow_zero, mul_one, hn]
            omega
          exact not_dvd_of_pos_of_lt hpos hlt_n
        · have hm2 : 2 ≤ m := by omega
          have hx_ub : x ≤ (q - 2) * q ^ (m - 1) - 2 := by
            have : (a + 1) * q ^ (m - 1) ≤ (q - 2) * q ^ (m - 1) :=
              Nat.mul_le_mul_right (q ^ (m - 1)) (by omega)
            omega
          have hqm1_ge : q ≤ q ^ (m - 1) := le_pow_of_pos (by omega) (by omega)
          have hqm_eq : (q - 2) * q ^ (m - 1) + 2 * q ^ (m - 1) = q ^ m := by
            rw [← add_mul, show q - 2 + 2 = q by omega, ← pow_succ',
              Nat.sub_add_cancel hm]
          have hpos : 0 < x * q ^ 0 + j := by omega
          have hlt_n : x * q ^ 0 + j < n := by
            rw [pow_zero, mul_one, hn]
            omega
          exact not_dvd_of_pos_of_lt hpos hlt_n
      · have hm2 : 2 ≤ m := by omega
        apply not_dvd_mul_pow_add_of_not_dvd_symm hn hk.le
        have hmk_le : m - k ≤ m - 1 := by omega
        have hqmk : q ^ (m - k) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) hmk_le
        have hmul : j * q ^ (m - k) ≤ (q - (a + 1)) * q ^ (m - 1) :=
          Nat.mul_le_mul (by omega) hqmk
        have hprod : (q - (a + 1)) * q ^ (m - 1) + (a + 1) * q ^ (m - 1) = q ^ m := by
          rw [← add_mul, show q - (a + 1) + (a + 1) = q by omega, ← pow_succ',
            Nat.sub_add_cancel hm]
        have hx_ub : x ≤ (a + 1) * q ^ (m - 1) - 2 := by omega
        have hpos : 0 < j * q ^ (m - k) + x := by
          have : 1 ≤ j * q ^ (m - k) := Nat.mul_pos hj1 (Nat.one_le_pow _ q (by omega))
          omega
        have hlt_n : j * q ^ (m - k) + x < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at hlo hhi hn
      refine ⟨a - 1, by omega, by omega, 0, by decide, ⟨1, ?_⟩⟩
      rw [pow_zero, mul_one, hn]
      omega
    · have hm2 : 2 ≤ m := by omega
      have hqm1_ge : q ≤ q ^ (m - 1) := le_pow_of_pos (by omega) (by omega)
      refine ⟨a * q ^ (m - 1) - 1, ?_, by omega, 1, hm2, ⟨a, ?_⟩⟩
      · have : 1 * q ≤ a * q ^ (m - 1) := Nat.mul_le_mul ha1 hqm1_ge
        omega
      · rw [pow_one]
        have hpow : q ^ (m - 1) * q = q ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
        have hqm_ge1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
        have h1_le : 1 ≤ a * q ^ (m - 1) :=
          Nat.mul_pos ha1 (Nat.one_le_pow (m - 1) q (by omega))
        have hq_le_aqm : q ≤ a * q ^ m := by
          have hqm_ge_q : q ≤ q ^ m := le_pow_of_pos (by omega) hm
          have : 1 * q ≤ a * q ^ m := Nat.mul_le_mul ha1 hqm_ge_q
          omega
        calc
          (a * q ^ (m - 1) - 1) * q + (q - a)
              = a * q ^ m - q + (q - a) := by rw [Nat.sub_mul, one_mul, mul_assoc, hpow]
          _ = a * q ^ m - a := by omega
          _ = a * (q ^ m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          _ = n * a := by rw [← hn, mul_comm]

private lemma case4_mem_and_not_mem {q n m δ : ℕ} [NeZero n] (hn : n = q ^ m - 1)
    (hm : 2 ≤ m) (hq : 3 ≤ q) (hlo : (q - 2) * q ^ (m - 1) ≤ δ)
    (hhi : δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)) :
    (∀ j < 2, ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q ^ k + j)) ∧
    (∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q ^ k + 2) := by
  have hqm1_ge : q ≤ q ^ (m - 1) := le_pow_of_pos (by omega) (by omega)
  have hhalf_ge : 1 ≤ q ^ ((m - 1) / 2) := Nat.one_le_pow _ q (by omega)
  have hqm_eq : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega), ← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2_lt_n : 2 < n := by
    have : 3 ^ 2 ≤ q ^ m := pow_le_pow_both (by decide) hq hm
    rw [hn]
    omega
  have hδ_lt_n : δ < n := by
    rw [hn]
    omega
  refine ⟨fun j hj x hx1 hxδ k hk ↦ ?_, ?_⟩
  · have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · exact zero_not_dvd_mul_pow hn hx1 (lt_trans hxδ hδ_lt_n) hk.le
    · have hx_ub : x ≤ (q - 1) * q ^ (m - 1) - 2 := by omega
      rcases eq_or_ne k 0 with rfl | hk0
      · have hpos : 0 < x * q ^ 0 + 1 := by omega
        have hlt_n : x * q ^ 0 + 1 < n := by
          rw [pow_zero, mul_one, hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
      · apply not_dvd_mul_pow_add_of_not_dvd_symm hn hk.le
        have hmk : m - k ≤ m - 1 := by omega
        have hqmk : q ^ (m - k) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) hmk
        have hpos : 0 < 1 * q ^ (m - k) + x := by omega
        have hlt_n : 1 * q ^ (m - k) + x < n := by
          rw [one_mul, hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
  · have h3_le : 3 ≤ q ^ (m - 1) := le_trans hq hqm1_ge
    have h3_le_x : 3 ≤ (q - 2) * q ^ (m - 1) := by
      have : 1 * 3 ≤ (q - 2) * q ^ (m - 1) := Nat.mul_le_mul (by omega) h3_le
      omega
    refine ⟨(q - 2) * q ^ (m - 1) - 1, by omega, by omega, 1, hm, ⟨q - 2, ?_⟩⟩
    · rw [pow_one]
      have hpow : q ^ (m - 1) * q = q ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hqm_ge1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
      have h1_le : 1 ≤ (q - 2) * q ^ (m - 1) :=
        Nat.mul_pos (by omega) (Nat.one_le_pow (m - 1) q (by omega))
      have hq_le_qm : q ≤ (q - 2) * q ^ m := by
        have h1 : q ≤ q ^ m := le_pow_of_pos (by omega) (by omega)
        have h2 : 1 * q ≤ (q - 2) * q ^ m := Nat.mul_le_mul (by omega) h1
        omega
      calc
        ((q - 2) * q ^ (m - 1) - 1) * q + 2
            = (q - 2) * q ^ m - q + 2 := by rw [Nat.sub_mul, one_mul, mul_assoc, hpow]
        _ = (q - 2) * q ^ m - (q - 2) := by omega
        _ = (q - 2) * (q ^ m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        _ = n * (q - 2) := by rw [← hn, mul_comm]

private lemma case5_mem_and_not_mem {q n m δ t b : ℕ} [NeZero n] (hn : n = q ^ m - 1)
    (ht1 : 1 ≤ t) (htm : t ≤ m - 1) (hb1 : 1 ≤ b) (hbq : b ≤ q - 2)
    (hδ3 : 3 ≤ q ^ t - b) (hδ : δ = q ^ t - b) :
    let run := (b + 1) * q ^ (m - t) - 1
    (∀ j < run, ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q ^ k + j)) ∧
    (∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q ^ k + run) := by
  have hq : 3 ≤ q := by omega
  have hm : 2 ≤ m := by omega
  have hqmt_le : q ^ (m - t) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqt_le : q ^ t ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) htm
  have hqm1_ge : q ≤ q ^ (m - 1) := le_pow_of_pos (by omega) (by omega)
  have hqm_eq : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega), ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hqmt_pos : 0 < q ^ (m - t) := Nat.one_le_pow (m - t) q (by omega)
  have hrun_lt_n : (b + 1) * q ^ (m - t) - 1 < n := by
    have : (b + 1) * q ^ (m - t) ≤ (q - 1) * q ^ (m - 1) :=
      Nat.mul_le_mul (by omega) hqmt_le
    rw [hn]
    omega
  refine ⟨fun j hj x hx1 hxδ k hk ↦ ?_, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · exact zero_not_dvd_mul_pow hn hx1 (by omega) hk.le
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_ub : j ≤ (b + 1) * q ^ (m - t) - 2 := by omega
      have hx_ub : x ≤ q ^ t - b - 1 := by omega
      rcases lt_trichotomy k (m - t) with hk_lt | rfl | hk_gt
      · have hqk : q ^ k ≤ q ^ (m - t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hx_lt_qt : x ≤ q ^ t - 1 := by omega
        have hmul : x * q ^ k ≤ (q ^ t - 1) * q ^ (m - t - 1) := Nat.mul_le_mul hx_lt_qt hqk
        have hprod : q ^ t * q ^ (m - t - 1) = q ^ (m - 1) := by
          rw [← pow_add, show t + (m - t - 1) = m - 1 by omega]
        have h1_le_pow : 1 ≤ q ^ (m - t - 1) := Nat.one_le_pow _ q (by omega)
        have hmul' : x * q ^ k ≤ q ^ (m - 1) - 1 := by
          rw [Nat.sub_mul, one_mul, hprod] at hmul
          omega
        have hj_le : j ≤ (q - 1) * q ^ (m - 1) - 2 := by
          have : (b + 1) * q ^ (m - t) ≤ (q - 1) * q ^ (m - 1) :=
            Nat.mul_le_mul (by omega) hqmt_le
          omega
        have hpos : 0 < x * q ^ k + j := by
          have : 1 ≤ x * q ^ k := Nat.mul_pos hx1 (Nat.one_le_pow k q (by omega))
          omega
        have hlt_n : x * q ^ k + j < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
      · apply not_dvd_mul_pow_add_of_not_dvd_symm hn hk.le
        rw [show m - (m - t) = t by omega]
        set c : ℕ := j / q ^ (m - t)
        set r : ℕ := j % q ^ (m - t)
        have hj_eq : j = c * q ^ (m - t) + r := by
          rw [mul_comm]
          exact (Nat.div_add_mod j (q ^ (m - t))).symm
        rw [dvd_mul_pow_add_iff_dvd_rem hn (by omega : t ≤ m) hj_eq]
        have hr_lt : r < q ^ (m - t) := Nat.mod_lt j hqmt_pos
        have hc_le : c ≤ b := by
          have : j < (b + 1) * q ^ (m - t) := by omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hqmt_pos).mpr this)
        have hprod : q ^ (m - t) * q ^ t = q ^ m := by
          rw [← pow_add, show m - t + t = m by omega]
        have hqt_le_qm : q ^ t ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hqmt_ge3 : 3 ≤ q ^ (m - t) := le_trans hq (le_pow_of_pos (by omega) (by omega))
        have hqt_ge3 : 3 ≤ q ^ t := le_trans hq (le_pow_of_pos (by omega) ht1)
        have hpos : 0 < r * q ^ t + x + c :=
          Nat.add_pos_left (Nat.add_pos_right (r * q ^ t) hx1) c
        have hlt_n : r * q ^ t + x + c < n := by
          rw [hn]
          rcases lt_or_eq_of_le hc_le with hlt_c | rfl
          · have hrmul : r * q ^ t ≤ (q ^ (m - t) - 1) * q ^ t :=
              Nat.mul_le_mul_right (q ^ t) (by omega)
            rw [Nat.sub_mul, one_mul, hprod] at hrmul
            omega
          · have hr_lt2 : r < q ^ (m - t) - 1 := by
              rw [add_mul, one_mul] at hj_ub
              omega
            have hrmul : r * q ^ t ≤ (q ^ (m - t) - 2) * q ^ t :=
              Nat.mul_le_mul_right (q ^ t) (by omega)
            rw [Nat.sub_mul, hprod] at hrmul
            have h2qt : 2 * q ^ t ≤ q ^ m := by
              calc
                2 * q ^ t ≤ q ^ (m - t) * q ^ t := Nat.mul_le_mul_right (q ^ t) (by omega)
                _ = q ^ m := hprod
            omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
      · apply not_dvd_mul_pow_add_of_not_dvd_symm hn hk.le
        have hmk : m - k ≤ t - 1 := by omega
        have hqmk : q ^ (m - k) ≤ q ^ (t - 1) := Nat.pow_le_pow_right (by omega) hmk
        have hj_le : j ≤ (q - 1) * q ^ (m - t) - 2 := by
          have : (b + 1) * q ^ (m - t) ≤ (q - 1) * q ^ (m - t) :=
            Nat.mul_le_mul_right (q ^ (m - t)) (by omega)
          omega
        have hmul : j * q ^ (m - k) ≤ ((q - 1) * q ^ (m - t) - 2) * q ^ (t - 1) :=
          Nat.mul_le_mul hj_le hqmk
        have hprod : q ^ (m - t) * q ^ (t - 1) = q ^ (m - 1) := by
          rw [← pow_add, show m - t + (t - 1) = m - 1 by omega]
        have hqmt_ge3 : 3 ≤ q ^ (m - t) := le_trans hq (le_pow_of_pos (by omega) (by omega))
        have h2_le : 2 ≤ (q - 1) * q ^ (m - t) := by
          have : 2 * 3 ≤ (q - 1) * q ^ (m - t) := Nat.mul_le_mul (by omega) hqmt_ge3
          omega
        have h1_le_pow : 1 ≤ q ^ (t - 1) := Nat.one_le_pow (t - 1) q (by omega)
        have hmul' : j * q ^ (m - k) ≤ (q - 1) * q ^ (m - 1) - 2 * q ^ (t - 1) := by
          rw [Nat.sub_mul, mul_assoc, hprod] at hmul
          have : 2 * q ^ (t - 1) ≤ (q - 1) * q ^ (m - 1) := by
            rw [← hprod, ← mul_assoc]
            exact Nat.mul_le_mul_right _ h2_le
          omega
        have hx_le : x ≤ q ^ (m - 1) - 2 := by omega
        have hpos : 0 < j * q ^ (m - k) + x := by
          have : 1 ≤ j * q ^ (m - k) := Nat.mul_pos hj1 (Nat.one_le_pow _ q (by omega))
          omega
        have hlt_n : j * q ^ (m - k) + x < n := by
          rw [hn]
          omega
        exact not_dvd_of_pos_of_lt hpos hlt_n
  · refine ⟨q ^ t - b - 1, by omega, by omega, m - t, by omega, ⟨1, ?_⟩⟩
    rw [mul_one]
    have hprod : q ^ t * q ^ (m - t) = q ^ m := by
      rw [← pow_add, show t + (m - t) = m by omega]
    have hmul : (q ^ t - b - 1) * q ^ (m - t) = q ^ m - (b + 1) * q ^ (m - t) := by
      rw [show q ^ t - b - 1 = q ^ t - (b + 1) by omega, Nat.sub_mul, hprod]
    have hsub : (b + 1) * q ^ (m - t) ≤ q ^ m := by
      calc
        (b + 1) * q ^ (m - t) ≤ q ^ t * q ^ (m - t) := Nat.mul_le_mul_right _ (by omega)
        _ = q ^ m := hprod
    have h1_le : 1 ≤ (b + 1) * q ^ (m - t) := Nat.mul_pos (by omega) hqmt_pos
    rw [hmul, hn]
    omega

/-- **Gong–Ding–Li consecutive-zero run theorem**: for `n = Fintype.card F ^ m - 1` (`n ≠ 0`),
`hβ : IsPrimitiveRoot β n`, and `3 ≤ δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)` (with
`q = Fintype.card F`), the defining set
`definingSet β (Submodule.euclideanDual (bchCode F n β δ 1))` contains every residue
`0, 1, ..., euclideanDualBchRun q m δ - 1` and excludes `euclideanDualBchRun q m δ`. -/
theorem definingSet_euclideanDual_bchCode_one_consecutive {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n m δ : ℕ} [NeZero n] (hn : n = Fintype.card F ^ m - 1)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ_low : 3 ≤ δ)
    (hδ_high : δ < (Fintype.card F - 1) * Fintype.card F ^ (m - 1) -
      Fintype.card F ^ ((m - 1) / 2)) :
    (∀ j < euclideanDualBchRun (Fintype.card F) m δ,
      (j : ZMod n) ∈ definingSet β (Submodule.euclideanDual (bchCode F n β δ 1))) ∧
    ((euclideanDualBchRun (Fintype.card F) m δ : ZMod n) ∉
      definingSet β (Submodule.euclideanDual (bchCode F n β δ 1))) := by
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hm : 1 ≤ m := pos_of_eq_pow_sub_one hn
  have hrun_lt : euclideanDualBchRun q m δ < n := by
    rw [hn]
    exact euclideanDualBchRun_lt_pow_sub_one hq hm hδ_low hδ_high
  suffices hcore :
      (∀ j < euclideanDualBchRun q m δ,
        ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q ^ k + j)) ∧
      (∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q ^ k + euclideanDualBchRun q m δ) by
    refine ⟨fun j hj ↦ ?_, fun hmem ↦ ?_⟩
    · rw [mem_definingSet_euclideanDual_bchCode_one_iff hn hβ,
        val_natCast_lt (lt_trans hj hrun_lt)]
      exact hcore.1 j hj
    · rw [mem_definingSet_euclideanDual_bchCode_one_iff hn hβ, val_natCast_lt hrun_lt] at hmem
      rcases hcore.2 with ⟨x, hx1, hxδ, k, hk, hdvd⟩
      exact hmem x hx1 hxδ k hk hdvd
  refine euclideanDualBchRun_elim hq hm hδ_low hδ_high
    (fun r ↦ (∀ j < r, ∀ x : ℕ, 1 ≤ x → x < δ → ∀ k < m, ¬ (n ∣ x * q ^ k + j)) ∧
      (∃ x : ℕ, 1 ≤ x ∧ x < δ ∧ ∃ k < m, n ∣ x * q ^ k + r))
    (fun t a ht1 htm ha1 haq hlo hhi ↦
      case1_mem_and_not_mem hn ht1 htm ha1 haq hlo hhi)
    (fun t ht1 htm hlo hhi ↦ case2_mem_and_not_mem hn hq ht1 htm hlo hhi)
    (fun a ha1 haq hlo hhi ↦ case3_mem_and_not_mem hn hm hδ_low ha1 haq hlo hhi)
    (fun hm2 hq3 hlo ↦ case4_mem_and_not_mem hn hm2 hq3 hlo hδ_high)
    (fun t b ht1 htm hb1 hbq h3 hδ ↦ case5_mem_and_not_mem hn ht1 htm hb1 hbq h3 hδ)

/-- **BCH lower bound for Euclidean dual BCH codes**: in the Gong–Ding–Li range
`3 ≤ δ < (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)` with `n = q ^ m - 1` (`n ≠ 0`), the minimum
Hamming distance of `Submodule.euclideanDual (bchCode F n β δ 1)` is at least
`euclideanDualBchRun (Fintype.card F) m δ + 1`. -/
theorem bch_bound_euclideanDual_bchCode_of_run {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] {n m δ : ℕ} [NeZero n]
    (hn : n = Fintype.card F ^ m - 1) {β : E} (hβ : IsPrimitiveRoot β n) (hδ_low : 3 ≤ δ)
    (hδ_high : δ < (Fintype.card F - 1) * Fintype.card F ^ (m - 1) -
      Fintype.card F ^ ((m - 1) / 2)) :
    euclideanDualBchRun (Fintype.card F) m δ + 1 ≤
      (Submodule.euclideanDual (bchCode F n β δ 1) : Set (Fin n → F)).hammingMinDist := by
  have hne : Submodule.euclideanDual (bchCode F n β δ 1) ≠ ⊥ :=
    euclideanDual_bchCode_ne_bot_of_two_le F hβ (by omega : 2 ≤ δ) 1
  have hconsec := (definingSet_euclideanDual_bchCode_one_consecutive hn hβ hδ_low hδ_high).1
  refine bch_bound_of_definingSet hβ hne (b := 0)
    (δ := euclideanDualBchRun (Fintype.card F) m δ + 1) fun k hk ↦ ?_
  simpa using hconsec k (by omega)

end MainTheorem

/-! ### 4. Concrete Witnesses and Sharpness of the `3 ≤ q` Guard -/

section ConcreteWitnesses

/-- Local primality instance for `2` in `EuclideanDualBCH` witnesses. -/
local instance instFactPrimeTwoEuclideanDualBCH : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Local primality instance for `3` in `EuclideanDualBCH` witnesses. -/
local instance instFactPrimeThreeEuclideanDualBCH : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Local primality instance for `7` in `EuclideanDualBCH` witnesses. -/
local instance instFactPrimeSevenEuclideanDualBCH : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Case 4 parameter evaluation: `euclideanDualBchRun 3 3 9 = 2`. -/
theorem euclideanDualBchRun_three_three_nine : euclideanDualBchRun 3 3 9 = 2 := by
  exact euclideanDualBchRun_case4 (by decide) (by decide) (by decide) (by decide)

/-- Case 2 sharpness evaluation at `q = 2`: `euclideanDualBchRun 2 4 3 = 7`, witnessing why `3 ≤ q`
is essential in Case 4 (since `(2 - 2) * 2 ^ 3 ≤ 3 < (2 - 1) * 2 ^ 3 - 2 ^ 1 = 6`). -/
theorem euclideanDualBchRun_two_four_three : euclideanDualBchRun 2 4 3 = 7 := by
  simpa using euclideanDualBchRun_case2 (q := 2) (m := 4) (δ := 3) (t := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Case 3 parameter evaluation at `m = 1`: `euclideanDualBchRun 7 1 3 = 4`. -/
theorem euclideanDualBchRun_seven_one_three : euclideanDualBchRun 7 1 3 = 4 := by
  simpa using euclideanDualBchRun_case3 (q := 7) (m := 1) (δ := 3) (a := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Ternary Case 4 witness (`q = 3, m = 3, n = 26, δ = 9`): the dual defining set has exact
initial consecutive run `0, 1` (excluding `2`) and minimum Hamming distance at least `3`. -/
theorem euclideanDual_bchCode_zmod_three_26_9 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 26) :
    (∀ j : ℕ, j < 2 →
      (j : ZMod 26) ∈ definingSet β (Submodule.euclideanDual (bchCode (ZMod 3) 26 β 9 1))) ∧
    ((2 : ZMod 26) ∉ definingSet β (Submodule.euclideanDual (bchCode (ZMod 3) 26 β 9 1))) ∧
    3 ≤ (Submodule.euclideanDual (bchCode (ZMod 3) 26 β 9 1) :
      Set (Fin 26 → ZMod 3)).hammingMinDist := by
  have hrun : euclideanDualBchRun (Fintype.card (ZMod 3)) 3 9 = 2 := by
    rw [ZMod.card, euclideanDualBchRun_three_three_nine]
  have hconsec := definingSet_euclideanDual_bchCode_one_consecutive (F := ZMod 3) (n := 26)
    (m := 3) (δ := 9) (by rw [ZMod.card]; decide) hβ (by decide) (by rw [ZMod.card]; decide)
  have hdist := bch_bound_euclideanDual_bchCode_of_run (F := ZMod 3) (n := 26) (m := 3) (δ := 9)
    (by rw [ZMod.card]; decide) hβ (by decide) (by rw [ZMod.card]; decide)
  rw [hrun] at hconsec hdist
  exact ⟨hconsec.1, hconsec.2, hdist⟩

/-- Binary Case 2 witness (`q = 2, m = 4, n = 15, δ = 3`): the dual defining set has exact initial
consecutive run `0, 1, ..., 6` (excluding `7`) and minimum Hamming distance at least `8`,
witnessing the necessity of `3 ≤ q` in Case 4. -/
theorem euclideanDual_bchCode_zmod_two_15_3 {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 15) :
    (∀ j : ℕ, j < 7 →
      (j : ZMod 15) ∈ definingSet β (Submodule.euclideanDual (bchCode (ZMod 2) 15 β 3 1))) ∧
    ((7 : ZMod 15) ∉ definingSet β (Submodule.euclideanDual (bchCode (ZMod 2) 15 β 3 1))) ∧
    8 ≤ (Submodule.euclideanDual (bchCode (ZMod 2) 15 β 3 1) :
      Set (Fin 15 → ZMod 2)).hammingMinDist := by
  have hrun : euclideanDualBchRun (Fintype.card (ZMod 2)) 4 3 = 7 := by
    rw [ZMod.card, euclideanDualBchRun_two_four_three]
  have hconsec := definingSet_euclideanDual_bchCode_one_consecutive (F := ZMod 2) (n := 15)
    (m := 4) (δ := 3) (by rw [ZMod.card]; decide) hβ (by decide) (by rw [ZMod.card]; decide)
  have hdist := bch_bound_euclideanDual_bchCode_of_run (F := ZMod 2) (n := 15) (m := 4) (δ := 3)
    (by rw [ZMod.card]; decide) hβ (by decide) (by rw [ZMod.card]; decide)
  rw [hrun] at hconsec hdist
  exact ⟨hconsec.1, hconsec.2, hdist⟩

/-- Septenary `m = 1` Case 3 witness (`q = 7, m = 1, n = 6, δ = 3`): the dual defining set has
exact initial consecutive run `0, 1, 2, 3` (excluding `4`) and minimum Hamming distance at least
`5`. -/
theorem euclideanDual_bchCode_zmod_seven_6_3 {E : Type*} [Field E] [Algebra (ZMod 7) E]
    {β : E} (hβ : IsPrimitiveRoot β 6) :
    (∀ j : ℕ, j < 4 →
      (j : ZMod 6) ∈ definingSet β (Submodule.euclideanDual (bchCode (ZMod 7) 6 β 3 1))) ∧
    ((4 : ZMod 6) ∉ definingSet β (Submodule.euclideanDual (bchCode (ZMod 7) 6 β 3 1))) ∧
    5 ≤ (Submodule.euclideanDual (bchCode (ZMod 7) 6 β 3 1) :
      Set (Fin 6 → ZMod 7)).hammingMinDist := by
  have hrun : euclideanDualBchRun (Fintype.card (ZMod 7)) 1 3 = 4 := by
    rw [ZMod.card, euclideanDualBchRun_seven_one_three]
  have hconsec := definingSet_euclideanDual_bchCode_one_consecutive (F := ZMod 7) (n := 6)
    (m := 1) (δ := 3) (by rw [ZMod.card]; decide) hβ (by decide) (by rw [ZMod.card]; decide)
  have hdist := bch_bound_euclideanDual_bchCode_of_run (F := ZMod 7) (n := 6) (m := 1) (δ := 3)
    (by rw [ZMod.card]; decide) hβ (by decide) (by rw [ZMod.card]; decide)
  rw [hrun] at hconsec hdist
  exact ⟨hconsec.1, hconsec.2, hdist⟩

end ConcreteWitnesses

end Coding
