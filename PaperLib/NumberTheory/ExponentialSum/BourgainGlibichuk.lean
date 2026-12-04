module

public import PaperLib.NumberTheory.ExponentialSum.SubgroupTraceChar
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Unconditional Base Cases and Sharpness Counterexamples for Subgroup Exponential Sums

This module formalizes unconditional base cases and hypothesis-sharpness counterexamples under
standard Lean axioms for the Bourgain–Glibichuk (2011) exponential sum estimate over
multiplicative subgroups of finite fields.

## Main results

- `PaperLib.AddChar.bourgainGlibichuk_top_unitsFinset`: unconditional Bourgain–Glibichuk bound
  for the full unit subgroup `H = ⊤` over any finite field `F` with `4 ≤ Fintype.card F` and
  `ψ ≠ 1`.
- `PaperLib.AddChar.bourgainGlibichuk_of_moderate_card`: unconditional Bourgain–Glibichuk bound
  in the moderate-cardinality regime `(45 / 10000) * (log₂ |F|) ^ (1 / 10) < log₂ 100` for every
  `H : Subgroup Fˣ` and every `ψ : AddChar F ℂ`.
- `PaperLib.AddChar.exists_counterexample_bourgainGlibichuk_trivial_char`: sharpness counterexample
  refuting the bound at the trivial character `ψ = 1` even when `H = ⊤ ≤ (GaloisField 2 n)ˣ`
  satisfies both the cardinality and proper-subfield hypotheses at `η = 1 / 2`.
- `PaperLib.AddChar.exists_counterexample_bourgainGlibichuk_subfield`: sharpness counterexample
  refuting the bound at a nontrivial trace character (`a ≠ 0`) on `GaloisField p 2` when the
  proper-subfield avoidance hypothesis is omitted (`H = 𝔽_pˣ`, `#H.unitsFinset = p - 1`).
- `PaperLib.AddChar.exists_counterexample_bourgainGlibichuk_unparenthesized_log`: sharpness
  counterexample via Dirichlet's theorem on primes in arithmetic progressions (`M = 3 ^ 230000`)
  refuting the misquoted unparenthesized threshold `log₂ n * log₂ p` in place of
  `log₂ (n * log₂ p)`.

## References

- J. Bourgain and A. A. Glibichuk, *Exponential sum estimates over a subgroup in an arbitrary
  finite field*, J. Anal. Math. 115 (2011), 51–70, DOI:10.1007/s11854-011-0023-x.
- J. Bourgain, A. A. Glibichuk, and S. V. Konyagin, *Estimates for the number of sums and
  products and for exponential sums in fields of prime order*, J. London Math. Soc. 73 (2006),
  380–398, DOI:10.1112/s0024610706022721.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  DOI:10.1017/cbo9780511755149.
- R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996,
  DOI:10.1017/cbo9780511525926.
-/

public section

open scoped Finset PaperLib.GaloisField

universe u

namespace PaperLib

namespace AddChar

/-!
### Section 1: Unconditional Base Cases and Hypothesis-Sharpness Counterexamples
-/

/-- For every proper subfield `S ≠ ⊤` of a finite field `F`, `Nat.card S ^ 2 ≤ Nat.card F`. -/
private lemma natCard_subfield_sq_le_of_ne_top {F : Type*} [Field F] [Finite F]
    {S : Subfield F} (hS : S ≠ ⊤) :
    Nat.card S ^ 2 ≤ Nat.card F := by
  have hpow : Nat.card F = Nat.card S ^ Module.finrank S F :=
    Module.natCard_eq_pow_finrank (K := S) (V := F)
  have hS1 : 1 < Nat.card S := Finite.one_lt_card
  have hk_pos : 0 < Module.finrank S F := Module.finrank_pos
  have hk_ne_one : Module.finrank S F ≠ 1 := by
    intro hk1
    rw [hk1, pow_one] at hpow
    let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype S := Fintype.ofFinite S
    have hcard_eq : Fintype.card S = Fintype.card F := by
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hpow]
    have hbij : Function.Bijective S.subtype :=
      (Fintype.bijective_iff_injective_and_card S.subtype).mpr ⟨S.subtype_injective, hcard_eq⟩
    refine hS ?_
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hbij.2 x
    exact y.2
  have hk2 : 2 ≤ Module.finrank S F := by omega
  rw [hpow]
  exact Nat.pow_le_pow_right hS1.pos hk2

/-- Odd integer `M = 3 ^ 230000` sandwiched strictly between `2 ^ 360000` and `2 ^ 460000`. -/
private lemma exists_odd_nat_between_two_rpow :
    ∃ M : ℕ, 3 ≤ M ∧ Odd M ∧
      (2 : ℝ) ^ (360000 : ℝ) < (M : ℝ) ∧ (M : ℝ) < (2 : ℝ) ^ (460000 : ℝ) := by
  refine ⟨3 ^ 230000, Nat.le_self_pow (by omega) 3, Odd.pow ⟨1, rfl⟩, ?_, ?_⟩
  · have h36_23 : (2 : ℝ) ^ (36 : ℕ) < (3 : ℝ) ^ (23 : ℕ) := by norm_num
    have hpow : ((2 : ℝ) ^ (36 : ℕ)) ^ (10000 : ℕ) < ((3 : ℝ) ^ (23 : ℕ)) ^ (10000 : ℕ) :=
      pow_lt_pow_left₀ h36_23 (pow_nonneg zero_le_two 36) (Nat.succ_ne_zero _)
    rw [← pow_mul, ← pow_mul, show 36 * 10000 = 360000 by norm_num,
      show 23 * 10000 = 230000 by norm_num] at hpow
    have hlhs : (2 : ℝ) ^ (360000 : ℝ) = (2 : ℝ) ^ (360000 : ℕ) := by simp
    calc (2 : ℝ) ^ (360000 : ℝ) = (2 : ℝ) ^ (360000 : ℕ) := hlhs
      _ < (3 : ℝ) ^ (230000 : ℕ) := hpow
      _ = ((3 ^ 230000 : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  · have h34 : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hpow : (3 : ℝ) ^ (230000 : ℕ) < ((2 : ℝ) ^ (2 : ℕ)) ^ (230000 : ℕ) :=
      pow_lt_pow_left₀ h34 (by norm_num) (Nat.succ_ne_zero _)
    rw [← pow_mul, show 2 * 230000 = 460000 by norm_num] at hpow
    have hrhs : (2 : ℝ) ^ (460000 : ℕ) = (2 : ℝ) ^ (460000 : ℝ) := by simp
    calc ((3 ^ 230000 : ℕ) : ℝ) = (3 : ℝ) ^ (230000 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
      _ < (2 : ℝ) ^ (460000 : ℕ) := hpow
      _ = (2 : ℝ) ^ (460000 : ℝ) := hrhs

/-- Whenever `0 ≤ m` and `2 ^ 110 ≤ L`, `100 * m * 2 ^ (-(45 / 10000) * L ^ (1 / 10)) ≤ m`. -/
private lemma mul_rpow_le_self_of_two_rpow_le {m L : ℝ} (hm : 0 ≤ m)
    (hL : (2 : ℝ) ^ (110 : ℝ) ≤ L) :
    100 * m * (2 : ℝ) ^ (-(45 / 10000 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ m := by
  have hrpow10 : (2000 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have h11 : ((2 : ℝ) ^ (110 : ℝ)) ^ (1 / 10 : ℝ) = (2 : ℝ) ^ (11 : ℝ) := by
      rw [← Real.rpow_mul zero_le_two]; norm_num
    calc (2000 : ℝ) ≤ (2 : ℝ) ^ (11 : ℝ) := by norm_num
      _ = ((2 : ℝ) ^ (110 : ℝ)) ^ (1 / 10 : ℝ) := h11.symm
      _ ≤ L ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have hexp_le : -(45 / 10000 : ℝ) * L ^ (1 / 10 : ℝ) ≤ -9 := by linarith only [hrpow10]
  have hfac : 100 * (2 : ℝ) ^ (-(45 / 10000 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ 1 := by
    calc 100 * (2 : ℝ) ^ (-(45 / 10000 : ℝ) * L ^ (1 / 10 : ℝ))
        ≤ 100 * (2 : ℝ) ^ (-9 : ℝ) := by gcongr; exact one_le_two
      _ ≤ 1 := by norm_num
  calc 100 * m * (2 : ℝ) ^ (-(45 / 10000 : ℝ) * L ^ (1 / 10 : ℝ))
      = m * (100 * (2 : ℝ) ^ (-(45 / 10000 : ℝ) * L ^ (1 / 10 : ℝ))) := by ring
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left hfac hm
    _ = m := mul_one m

/-- Unconditional base case (`H = ⊤`) of the Bourgain–Glibichuk inequality: for any finite field
`F` with `4 ≤ Fintype.card F` and any nontrivial additive character `ψ : AddChar F ℂ` (`ψ ≠ 1`),
`‖∑ x ∈ (⊤ : Subgroup Fˣ).unitsFinset, ψ x‖ <
  100 * #(⊤ : Subgroup Fˣ).unitsFinset * 2 ^ (-(45 / 10000) * (log₂ |F|) ^ (1 / 10))`. -/
theorem bourgainGlibichuk_top_unitsFinset {F : Type u} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {ψ : _root_.AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ x ∈ (⊤ : _root_.Subgroup Fˣ).unitsFinset, ψ x‖ <
      100 * (#(⊤ : _root_.Subgroup Fˣ).unitsFinset : ℝ) *
        (2 : ℝ) ^ (-(45 / 10000 : ℝ) * (Real.logb 2 (Fintype.card F)) ^ (1 / 10 : ℝ)) := by
  rw [sum_unitsFinset_top_eq_neg_one hψ, norm_neg, norm_one]
  have htop_card : (#(⊤ : _root_.Subgroup Fˣ).unitsFinset : ℝ) = (Fintype.card F : ℝ) - 1 := by
    classical
    rw [_root_.Subgroup.unitsFinset_top, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  rw [htop_card]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
  have hq_pos : 0 < q := by linarith
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hq_pos]
    norm_num
    linarith
  have hrpow_le : (Real.logb 2 q) ^ (1 / 10 : ℝ) ≤ Real.logb 2 q := by
    calc (Real.logb 2 q) ^ (1 / 10 : ℝ)
        ≤ (Real.logb 2 q) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge (by norm_num)
      _ = Real.logb 2 q := Real.rpow_one _
  have hexp_lt : -Real.logb 2 q < -(45 / 10000 : ℝ) * (Real.logb 2 q) ^ (1 / 10 : ℝ) := by
    linarith
  have h2pow_gt : q⁻¹ < (2 : ℝ) ^ (-(45 / 10000 : ℝ) * (Real.logb 2 q) ^ (1 / 10 : ℝ)) := by
    have h2inv : (2 : ℝ) ^ (-Real.logb 2 q) = q⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hq_pos]
    rw [← h2inv]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
  have hmul_pos : 0 < 100 * (q - 1) := by linarith
  calc (1 : ℝ) < 100 * (q - 1) * q⁻¹ := by
        rw [lt_mul_inv_iff₀ hq_pos]
        linarith
    _ < 100 * (q - 1) * (2 : ℝ) ^ (-(45 / 10000 : ℝ) * (Real.logb 2 q) ^ (1 / 10 : ℝ)) :=
        mul_lt_mul_of_pos_left h2pow_gt hmul_pos

/-- Unconditional moderate-cardinality base case of the Bourgain–Glibichuk inequality: whenever
`(45 / 10000) * (Real.logb 2 (Fintype.card F)) ^ (1 / 10) < Real.logb 2 100`, the upper bound holds
for every subgroup `H : Subgroup Fˣ` and every additive character `ψ : AddChar F ℂ`. -/
theorem bourgainGlibichuk_of_moderate_card {F : Type u} [Field F] [Fintype F]
    (hmod : (45 / 10000 : ℝ) * (Real.logb 2 (Fintype.card F)) ^ (1 / 10 : ℝ) < Real.logb 2 100)
    (H : _root_.Subgroup Fˣ) (ψ : _root_.AddChar F ℂ) :
    ‖∑ x ∈ H.unitsFinset, ψ x‖ <
      100 * (#H.unitsFinset : ℝ) *
        (2 : ℝ) ^ (-(45 / 10000 : ℝ) * (Real.logb 2 (Fintype.card F)) ^ (1 / 10 : ℝ)) := by
  have htri : ‖∑ x ∈ H.unitsFinset, ψ x‖ ≤ (#H.unitsFinset : ℝ) := by
    calc ‖∑ x ∈ H.unitsFinset, ψ x‖
        ≤ ∑ x ∈ H.unitsFinset, ‖ψ x‖ := norm_sum_le _ _
      _ = (#H.unitsFinset : ℝ) := by simp
  have h2pow :
      (100 : ℝ)⁻¹ <
        (2 : ℝ) ^ (-(45 / 10000 : ℝ) * (Real.logb 2 (Fintype.card F)) ^ (1 / 10 : ℝ)) := by
    have hinv : (2 : ℝ) ^ (-Real.logb 2 100) = (100 : ℝ)⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)]
    have hexp :
        -Real.logb 2 100 <
          -(45 / 10000 : ℝ) * (Real.logb 2 (Fintype.card F)) ^ (1 / 10 : ℝ) := by
      linarith
    rw [← hinv]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  have hH_pos : (0 : ℝ) < (#H.unitsFinset : ℝ) := Nat.cast_pos.mpr H.card_unitsFinset_pos
  calc ‖∑ x ∈ H.unitsFinset, ψ x‖
      ≤ (#H.unitsFinset : ℝ) := htri
    _ = 100 * (#H.unitsFinset : ℝ) * (100 : ℝ)⁻¹ := by ring
    _ < 100 * (#H.unitsFinset : ℝ) *
          (2 : ℝ) ^ (-(45 / 10000 : ℝ) * (Real.logb 2 (Fintype.card F)) ^ (1 / 10 : ℝ)) :=
        mul_lt_mul_of_pos_left h2pow (by positivity)

/-- Sharpness counterexample 1 (necessity of `ψ ≠ 1`): there exist `n : ℕ` (`2 ≤ n`, `4 ≤ 2 ^ n`)
and `H : Subgroup (GaloisField 2 n)ˣ` (`H = ⊤`) satisfying both the Bourgain–Glibichuk cardinality
lower bound and the proper-subfield intersection bound at `η = 1 / 2`, such that the upper bound
fails at the trivial character `ψ = 1`. -/
theorem exists_counterexample_bourgainGlibichuk_trivial_char :
    ∃ n : ℕ, 2 ≤ n ∧ 4 ≤ 2 ^ n ∧
      ∃ H : _root_.Subgroup (_root_.GaloisField 2 n)ˣ, H = ⊤ ∧
        (Fintype.card (_root_.GaloisField 2 n) : ℝ) ^
            (max (135 / (1 / 2 : ℝ)) 180000 /
              Real.logb 2 (Real.logb 2 (Fintype.card (_root_.GaloisField 2 n)))) ≤
          (#H.unitsFinset : ℝ) ∧
        (∀ S : Subfield (_root_.GaloisField 2 n), S ≠ ⊤ →
          (#(Subgroup.subfieldInterFinset H S) : ℝ) ≤
            (#H.unitsFinset : ℝ) ^ (1 - (1 / 2 : ℝ))) ∧
        ¬ (‖∑ x ∈ H.unitsFinset, (1 : _root_.AddChar (_root_.GaloisField 2 n) ℂ) x‖ <
          100 * (#H.unitsFinset : ℝ) *
            (2 : ℝ) ^ (-(45 / 10000 : ℝ) *
              (Real.logb 2 (Fintype.card (_root_.GaloisField 2 n))) ^ (1 / 10 : ℝ))) := by
  let n : ℕ := ⌈(2 : ℝ) ^ (360000 : ℝ)⌉₊
  have hn_rpow : (2 : ℝ) ^ (360000 : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_real_ge4 : (4 : ℝ) ≤ (n : ℝ) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (360000 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ ≤ (n : ℝ) := hn_rpow
  have hn_ge4 : 4 ≤ n := by exact_mod_cast hn_real_ge4
  have hn_ge2 : 2 ≤ n := le_trans (by norm_num) hn_ge4
  have hn_ne : n ≠ 0 := by omega
  have h2n_ge4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn_ge2
  refine ⟨n, hn_ge2, h2n_ge4, ⊤, rfl, ?_, ?_, ?_⟩
  · have hcard : (Fintype.card (_root_.GaloisField 2 n) : ℝ) = (2 : ℝ) ^ n := by
      rw [GaloisField.fintypeCard_eq_pow 2 hn_ne, Nat.cast_pow, Nat.cast_ofNat]
    have hlog1 : Real.logb 2 (Fintype.card (_root_.GaloisField 2 n)) = (n : ℝ) := by
      rw [hcard, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hlog2_ge :
        (360000 : ℝ) ≤ Real.logb 2 (Real.logb 2 (Fintype.card (_root_.GaloisField 2 n))) := by
      rw [hlog1]
      calc (360000 : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ (360000 : ℝ)) :=
            (Real.logb_rpow zero_lt_two (by norm_num)).symm
        _ ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hn_rpow
    have hexp_le :
        max (135 / (1 / 2 : ℝ)) 180000 /
            Real.logb 2 (Real.logb 2 (Fintype.card (_root_.GaloisField 2 n))) ≤
          (1 / 2 : ℝ) := by
      have hmax : max (135 / (1 / 2 : ℝ)) 180000 = (180000 : ℝ) := by norm_num
      have hpos : 0 < Real.logb 2 (Real.logb 2 (Fintype.card (_root_.GaloisField 2 n))) := by
        linarith
      rw [hmax, div_le_iff₀ hpos]
      linarith
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card (_root_.GaloisField 2 n) : ℝ) := by
      have : 1 ≤ 2 ^ n := le_trans (by norm_num) h2n_ge4
      rw [GaloisField.fintypeCard_eq_pow 2 hn_ne]
      exact_mod_cast this
    have hrpow1 :
        (Fintype.card (_root_.GaloisField 2 n) : ℝ) ^
            (max (135 / (1 / 2 : ℝ)) 180000 /
              Real.logb 2 (Real.logb 2 (Fintype.card (_root_.GaloisField 2 n)))) ≤
          (2 : ℝ) ^ ((n : ℝ) * (1 / 2 : ℝ)) := by
      calc (Fintype.card (_root_.GaloisField 2 n) : ℝ) ^
              (max (135 / (1 / 2 : ℝ)) 180000 /
                Real.logb 2 (Real.logb 2 (Fintype.card (_root_.GaloisField 2 n))))
          ≤ (Fintype.card (_root_.GaloisField 2 n) : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hcard_ge1 hexp_le
        _ = (2 : ℝ) ^ ((n : ℝ) * (1 / 2 : ℝ)) := by
          rw [hcard, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two]
    have htop :
        (#(⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ).unitsFinset : ℝ) = (2 : ℝ) ^ n - 1 := by
      classical
      have h2n1 : 1 ≤ 2 ^ n := le_trans (by norm_num) h2n_ge4
      rw [_root_.Subgroup.unitsFinset_top, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, GaloisField.fintypeCard_eq_pow 2 hn_ne,
        Nat.cast_sub h2n1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [htop]
    have hexp_n : (n : ℝ) * (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_trans (by norm_num) hn_ge4), Nat.cast_one]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn_ge4
      linarith only [hn4]
    have hrpow_le : (2 : ℝ) ^ ((n : ℝ) * (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (n - 1 : ℕ) := by
      rw [← Real.rpow_natCast (2 : ℝ) (n - 1)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_n
    have h2sub : (2 : ℝ) ^ (n - 1 : ℕ) ≤ (2 : ℝ) ^ n - 1 := by
      have h1 : 1 ≤ (2 : ℝ) ^ (n - 1 : ℕ) := one_le_pow₀ one_le_two
      have hmul : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1 : ℕ) := by
        conv_lhs => rw [← Nat.sub_add_cancel (le_trans (by norm_num) hn_ge4 : 1 ≤ n), pow_succ']
      linarith
    exact hrpow1.trans (hrpow_le.trans h2sub)
  · intro S hS
    have hsq_nat : Nat.card S ^ 2 ≤ 2 ^ n :=
      _root_.GaloisField.card 2 n hn_ne ▸ natCard_subfield_sq_le_of_ne_top hS
    have hS_gt1 : 1 < Nat.card S := Finite.one_lt_card
    have hinter_le :
        #(Subgroup.subfieldInterFinset (⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ) S) ≤
          Nat.card S - 1 := by
      have hdvd := Subgroup.card_subfieldInterFinset_dvd_natCard_sub_one
        (⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ) S
      exact Nat.le_of_dvd (Nat.sub_pos_of_lt hS_gt1) hdvd
    have htop_nat : #(⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ).unitsFinset = 2 ^ n - 1 := by
      classical
      rw [_root_.Subgroup.unitsFinset_top, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, GaloisField.fintypeCard_eq_pow 2 hn_ne]
    have hsq_lt :
        #(Subgroup.subfieldInterFinset (⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ) S) ^ 2 ≤
          #(⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ).unitsFinset := by
      rw [htop_nat]
      have h1 :
          #(Subgroup.subfieldInterFinset (⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ) S) ^ 2 ≤
            (Nat.card S - 1) ^ 2 := Nat.pow_le_pow_left hinter_le 2
      have h2n1 : 1 ≤ 2 ^ n := le_trans (by norm_num) h2n_ge4
      have h2 : (Nat.card S - 1) ^ 2 ≤ 2 ^ n - 1 := by
        zify [hS_gt1.le, h2n1] at hsq_nat ⊢
        nlinarith
      exact h1.trans h2
    have hsq_real :
        (#(Subgroup.subfieldInterFinset
            (⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ) S) : ℝ) ^ 2 ≤
          (#(⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ).unitsFinset : ℝ) := by
      exact_mod_cast hsq_lt
    have hrpow := Real.rpow_le_rpow (by positivity) hsq_real (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs :
        ((#(Subgroup.subfieldInterFinset
            (⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ) S) : ℝ) ^ 2) ^
            (1 / 2 : ℝ) =
          (#(Subgroup.subfieldInterFinset
            (⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ) S) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hlhs] at hrpow
    rw [show (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact hrpow
  · rw [not_lt]
    have hlhs :
        ‖∑ x ∈ (⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ).unitsFinset,
            (1 : _root_.AddChar (_root_.GaloisField 2 n) ℂ) x‖ =
          (#(⊤ : _root_.Subgroup (_root_.GaloisField 2 n)ˣ).unitsFinset : ℝ) := by
      simp
    rw [hlhs]
    have hlog1 : Real.logb 2 (Fintype.card (_root_.GaloisField 2 n)) = (n : ℝ) := by
      rw [GaloisField.fintypeCard_eq_pow 2 hn_ne, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
    have hlog_110 : (2 : ℝ) ^ (110 : ℝ) ≤ Real.logb 2 (Fintype.card (_root_.GaloisField 2 n)) := by
      rw [hlog1]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans hn_rpow
    exact mul_rpow_le_self_of_two_rpow_le (Nat.cast_nonneg _) hlog_110

/-- Sharpness counterexample 2 (necessity of proper-subfield avoidance): on `GaloisField p 2`,
for `S₀ := (⊥ : Subfield (GaloisField p 2))` and
`H := Subgroup.map (Units.map S₀.subtype.toMonoidHom) ⊤` (`#H.unitsFinset = p - 1`), there exist a
prime `p` (`Fact p.Prime`) and `a : GaloisField p 2` (`a ≠ 0`) such that `H` satisfies the
Bourgain–Glibichuk cardinality lower bound, yet the exponential sum upper bound fails. -/
theorem exists_counterexample_bourgainGlibichuk_subfield :
    ∃ (p : ℕ) (_ : Fact p.Prime) (a : _root_.GaloisField p 2),
      a ≠ 0 ∧
      let S₀ : Subfield (_root_.GaloisField p 2) := ⊥
      let H : _root_.Subgroup (_root_.GaloisField p 2)ˣ :=
        _root_.Subgroup.map (Units.map S₀.subtype.toMonoidHom) ⊤
      #H.unitsFinset = p - 1 ∧
      (Fintype.card (_root_.GaloisField p 2) : ℝ) ^
          (180000 / Real.logb 2 (Real.logb 2 (Fintype.card (_root_.GaloisField p 2)))) ≤
        (#H.unitsFinset : ℝ) ∧
      ¬ (‖∑ x ∈ H.unitsFinset, traceComplexAddChar p (_root_.GaloisField p 2) a x‖ <
        100 * (#H.unitsFinset : ℝ) *
          (2 : ℝ) ^ (-(45 / 10000 : ℝ) *
            (Real.logb 2 (Fintype.card (_root_.GaloisField p 2))) ^ (1 / 10 : ℝ))) := by
  let B : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (720000 : ℝ))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ⌈B⌉₊
  let hp : Fact p.Prime := ⟨hp_prime⟩
  set F := _root_.GaloisField p 2
  let T : F →ₗ[_root_.ZMod p] _root_.ZMod p := Algebra.trace (_root_.ZMod p) F
  have hdimF : Module.finrank (_root_.ZMod p) F = 2 := _root_.GaloisField.finrank p two_ne_zero
  have hrang : Module.finrank (_root_.ZMod p) (LinearMap.range T) ≤ 1 := by
    calc Module.finrank (_root_.ZMod p) (LinearMap.range T)
        ≤ Module.finrank (_root_.ZMod p) (_root_.ZMod p) := Submodule.finrank_le _
      _ = 1 := Module.finrank_self (_root_.ZMod p)
  have hker_pos : 0 < Module.finrank (_root_.ZMod p) (LinearMap.ker T) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    omega
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨a, ha_ker, ha_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne_bot
  refine ⟨p, hp, a, ha_ne, ?_⟩
  dsimp only
  let S₀ : Subfield F := ⊥
  let φ : S₀ˣ →* Fˣ := Units.map S₀.subtype.toMonoidHom
  let H : _root_.Subgroup Fˣ := _root_.Subgroup.map φ ⊤
  have hS₀_eq : S₀ = (algebraMap (_root_.ZMod p) F).fieldRange := by
    refine le_antisymm bot_le ?_
    rintro y ⟨c, rfl⟩
    rw [← _root_.ZMod.natCast_zmod_val c, map_natCast]
    exact natCast_mem S₀ c.val
  have hcard_S₀ : Nat.card S₀ = p := by
    rw [hS₀_eq]
    have hinj : Function.Injective (algebraMap (_root_.ZMod p) F) :=
      (algebraMap (_root_.ZMod p) F).injective
    have heq : Nat.card ↥(algebraMap (_root_.ZMod p) F).fieldRange = Nat.card (_root_.ZMod p) :=
      Nat.card_congr (Equiv.ofInjective (algebraMap (_root_.ZMod p) F) hinj).symm
    simpa [Nat.card_zmod] using heq
  have hH_card_nat : #H.unitsFinset = p - 1 := by
    have hφ_inj : Function.Injective φ := Units.map_injective S₀.subtype_injective
    let e : S₀ˣ ≃ ↥H :=
      Equiv.ofBijective (fun u ↦ ⟨φ u, _root_.Subgroup.mem_map.mpr ⟨u, trivial, rfl⟩⟩)
        ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h),
          fun ⟨_, hu⟩ ↦
            let ⟨u, _, hu'⟩ := _root_.Subgroup.mem_map.mp hu
            ⟨u, Subtype.ext hu'⟩⟩
    rw [H.card_unitsFinset, Nat.card_congr e.symm, Nat.card_units, hcard_S₀]
  have hp_B : B ≤ (p : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr hp_ge)
  have hp4_real : (4 : ℝ) ≤ (p : ℝ) := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (720000 : ℝ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (720000 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (720000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two h1
      _ ≤ (p : ℝ) := hp_B
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hF_card : (Fintype.card F : ℝ) = (p : ℝ) ^ 2 := by
    rw [GaloisField.fintypeCard_eq_pow p two_ne_zero, Nat.cast_pow]
  have hlogp_ge : (2 : ℝ) ^ (720000 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hp_pos]
    exact hp_B
  have hlogF_ge : (2 : ℝ) ^ (720000 : ℝ) ≤ Real.logb 2 (Fintype.card F) := by
    rw [hF_card, Real.logb_pow, Nat.cast_ofNat]
    have hlogp_nn : 0 ≤ Real.logb 2 (p : ℝ) :=
      Real.logb_nonneg one_lt_two (by linarith only [hp4_real])
    calc (2 : ℝ) ^ (720000 : ℝ) ≤ Real.logb 2 (p : ℝ) := hlogp_ge
      _ ≤ 2 * Real.logb 2 (p : ℝ) := by linarith only [hlogp_nn]
  refine ⟨hH_card_nat, ?_, ?_⟩
  · have hlog2_ge : (720000 : ℝ) ≤ Real.logb 2 (Real.logb 2 (Fintype.card F)) := by
      calc (720000 : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ (720000 : ℝ)) :=
            (Real.logb_rpow zero_lt_two (by norm_num)).symm
        _ ≤ Real.logb 2 (Real.logb 2 (Fintype.card F)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hlogF_ge
    have hexp_le : 180000 / Real.logb 2 (Real.logb 2 (Fintype.card F)) ≤ (1 / 4 : ℝ) := by
      have hpos : 0 < Real.logb 2 (Real.logb 2 (Fintype.card F)) := by linarith
      rw [div_le_iff₀ hpos]
      linarith
    have hF_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
      rw [hF_card]
      nlinarith
    have hrpow1 :
        (Fintype.card F : ℝ) ^ (180000 / Real.logb 2 (Real.logb 2 (Fintype.card F))) ≤
          (p : ℝ) ^ (1 / 2 : ℝ) := by
      calc (Fintype.card F : ℝ) ^ (180000 / Real.logb 2 (Real.logb 2 (Fintype.card F)))
          ≤ (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hF_ge1 hexp_le
        _ = (p : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hF_card, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]
          norm_num
    rw [hH_card_nat, Nat.cast_sub hp_prime.pos, Nat.cast_one]
    have hsq_p : (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hp_half : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) - 1 := by
      have hr := Real.rpow_le_rpow hp_pos.le hsq_p (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hrhs : (((p : ℝ) - 1) ^ 2) ^ (1 / 2 : ℝ) = (p : ℝ) - 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      rwa [hrhs] at hr
    exact hrpow1.trans hp_half
  · rw [not_lt]
    have hsum_eq :
        ∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x = (#H.unitsFinset : ℂ) := by
      have hterm : ∀ x ∈ H.unitsFinset, traceComplexAddChar p F a x = 1 := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := H.mem_unitsFinset_iff.mp hx
        obtain ⟨u₀, -, rfl⟩ := _root_.Subgroup.mem_map.mp hu
        have hxS : ((φ u₀ : Fˣ) : F) ∈ (algebraMap (_root_.ZMod p) F).fieldRange := by
          rw [← hS₀_eq]
          exact (u₀ : S₀).2
        obtain ⟨c, hc⟩ := hxS
        have hax : a * ((φ u₀ : Fˣ) : F) = c • a := by
          rw [← hc, Algebra.smul_def, mul_comm]
        have htr0 : Algebra.trace (_root_.ZMod p) F (a * ((φ u₀ : Fˣ) : F)) = 0 := by
          rw [hax, LinearMap.map_smul, show Algebra.trace (_root_.ZMod p) F a = 0 from ha_ker,
            smul_zero]
        rw [traceComplexAddChar_def, htr0, _root_.AddChar.map_zero_eq_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnorm_eq :
        ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ = (#H.unitsFinset : ℝ) := by
      rw [hsum_eq, Complex.norm_natCast]
    rw [hnorm_eq]
    have hlog_110 : (2 : ℝ) ^ (110 : ℝ) ≤ Real.logb 2 (Fintype.card F) :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans hlogF_ge
    exact mul_rpow_le_self_of_two_rpow_le (Nat.cast_nonneg _) hlog_110

/-- Sharpness counterexample 3 (refuting unparenthesized `log₂ n * log₂ p` in place of
`log₂ (n * log₂ p)`): at `n = 2` and `η = 1`, there exist a prime `p` (`Fact p.Prime`), a
subgroup `H : Subgroup (GaloisField p 2)ˣ`, and `a : GaloisField p 2` (`a ≠ 0`) satisfying the
unparenthesized cardinality inequality and proper-subfield bound while violating the
Bourgain–Glibichuk exponential sum upper bound. -/
theorem exists_counterexample_bourgainGlibichuk_unparenthesized_log :
    ∃ (p : ℕ) (_ : Fact p.Prime) (H : _root_.Subgroup (_root_.GaloisField p 2)ˣ)
      (a : _root_.GaloisField p 2),
      a ≠ 0 ∧
      (p : ℝ) ^ ((2 : ℝ) * max (135 / (1 : ℝ)) 180000 / (Real.logb 2 2 * Real.logb 2 p)) ≤
        (#H.unitsFinset : ℝ) ∧
      (∀ S : Subfield (_root_.GaloisField p 2), S ≠ ⊤ →
        (#(Subgroup.subfieldInterFinset H S) : ℝ) ≤ (#H.unitsFinset : ℝ) ^ (1 - (1 : ℝ))) ∧
      ¬ (‖∑ x ∈ H.unitsFinset, traceComplexAddChar p (_root_.GaloisField p 2) a x‖ <
        100 * (#H.unitsFinset : ℝ) *
          (2 : ℝ) ^ (-(45 / 10000 : ℝ) * ((2 : ℝ) * Real.logb 2 p) ^ (1 / 10 : ℝ))) := by
  obtain ⟨M, hM_ge3, hodd_M, hM_gt_360, hM_real_lt⟩ := exists_odd_nat_between_two_rpow
  have hM_ne : M ≠ 0 := by omega
  have hcop : (M - 1).Coprime M := by
    have h1 : (M - 1 + 1).Coprime (M - 1) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    rw [Nat.sub_add_cancel (by omega)] at h1
    exact h1.symm
  let B₀ : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (280 : ℝ))
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq ⌈B₀⌉₊ hM_ne hcop
  let hp : Fact p.Prime := ⟨hp_prime⟩
  set F := _root_.GaloisField p 2
  have hM_dvd_p1 : M ∣ p + 1 := by
    have hmod1 : p + 1 ≡ (M - 1) + 1 [MOD M] := hp_mod.add_right 1
    rw [Nat.sub_add_cancel (by omega), Nat.ModEq, Nat.mod_self] at hmod1
    exact Nat.dvd_of_mod_eq_zero hmod1
  have hF_units_card : Nat.card Fˣ = p ^ 2 - 1 := by
    rw [Nat.card_units, _root_.GaloisField.card p 2 two_ne_zero]
  have hM_dvd_Funits : M ∣ Nat.card Fˣ := by
    rw [hF_units_card]
    have hp1 : 1 ≤ p := hp_prime.pos
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      zify [hp1, (by nlinarith : 1 ≤ p ^ 2)]
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hM_dvd_p1 (p - 1)
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  let H : _root_.Subgroup Fˣ := _root_.Subgroup.zpowers (g₀ ^ (Nat.card Fˣ / M))
  have hH_card : #H.unitsFinset = M := by
    have hG_pos : 0 < Nat.card Fˣ := Nat.card_pos
    rw [H.card_unitsFinset, Nat.card_zpowers, orderOf_pow, hg₀,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hM_dvd_Funits),
      Nat.div_div_self hM_dvd_Funits hG_pos.ne']
  have hp_B₀ : B₀ < (p : ℝ) :=
    (Nat.le_ceil B₀).trans_lt (Nat.cast_lt.mpr hp_gt)
  have hp_real : (2 : ℝ) * (M : ℝ) < (p : ℝ) := by
    have hexp_280 : (460001 : ℝ) ≤ (2 : ℝ) ^ (280 : ℝ) := by
      calc (460001 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (280 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    calc (2 : ℝ) * (M : ℝ)
        < (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (460000 : ℝ) := by
          rw [Real.rpow_one]
          linarith
      _ = (2 : ℝ) ^ (460001 : ℝ) := by
          rw [← Real.rpow_add zero_lt_two]
          norm_num
      _ ≤ B₀ := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_280
      _ < (p : ℝ) := hp_B₀
  obtain ⟨a, ha_ne, ha_parseval⟩ :=
    exists_ne_zero_le_norm_sum_unitsFinset_traceComplexAddChar_sq p (F := F) H
  refine ⟨p, hp, H, a, ha_ne, ?_, ?_, ?_⟩
  · have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_prime.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hlogp_pos : 0 < Real.logb 2 (p : ℝ) := Real.logb_pos one_lt_two hp_gt1
    have hlhs :
        (p : ℝ) ^ ((2 : ℝ) * max (135 / (1 : ℝ)) 180000 / (Real.logb 2 2 * Real.logb 2 p)) =
          (2 : ℝ) ^ (360000 : ℝ) := by
      have hexp :
          (2 : ℝ) * max (135 / (1 : ℝ)) 180000 / (Real.logb 2 2 * Real.logb 2 p) =
            360000 / Real.logb 2 p := by
        rw [Real.logb_self_eq_one one_lt_two, one_mul]
        norm_num
      rw [hexp]
      conv_lhs =>
        enter [1]
        rw [← Real.rpow_logb zero_lt_two (by norm_num) hp_pos]
      rw [← Real.rpow_mul zero_le_two, mul_div_cancel₀ _ hlogp_pos.ne']
    rw [hlhs, hH_card]
    exact hM_gt_360.le
  · intro S hS
    have hsq_le : Nat.card S ^ 2 ≤ p ^ 2 :=
      _root_.GaloisField.card p 2 two_ne_zero ▸ natCard_subfield_sq_le_of_ne_top hS
    have hS_le_p : Nat.card S ≤ p := by nlinarith
    have hS_gt1 : 1 < Nat.card S := Finite.one_lt_card
    have hS_dvd_p2 : Nat.card S ∣ p ^ 2 := by
      have hpow := Module.natCard_eq_pow_finrank (K := S) (V := F)
      rw [_root_.GaloisField.card p 2 two_ne_zero] at hpow
      have hk_pos : 0 < Module.finrank S F := Module.finrank_pos
      refine ⟨Nat.card S ^ (Module.finrank S F - 1), ?_⟩
      rw [← pow_succ', Nat.sub_add_cancel hk_pos]
      exact hpow
    obtain ⟨i, -, hSi⟩ := (Nat.dvd_prime_pow hp_prime).mp hS_dvd_p2
    have hi_ne0 : i ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hSi
      omega
    have hi_le1 : i ≤ 1 := by
      by_contra! hi2
      have hp2 : p ^ 2 ≤ p ^ i := Nat.pow_le_pow_right hp_prime.pos hi2
      have : p < p ^ 2 := by
        have := hp_prime.one_lt
        nlinarith
      omega
    have hi1 : i = 1 := by omega
    have hcard_S : Nat.card S = p := by simpa [hi1] using hSi
    set d : ℕ := #(Subgroup.subfieldInterFinset H S)
    have hd_M : d ∣ M := hH_card ▸ Subgroup.card_subfieldInterFinset_dvd_card_unitsFinset H S
    have hd_pm1 : d ∣ p - 1 := hcard_S ▸ Subgroup.card_subfieldInterFinset_dvd_natCard_sub_one H S
    have hd_pp1 : d ∣ p + 1 := dvd_trans hd_M hM_dvd_p1
    have hd_two : d ∣ 2 := by
      have hsub : d ∣ (p + 1) - (p - 1) := Nat.dvd_sub hd_pp1 hd_pm1
      have h2eq : (p + 1) - (p - 1) = 2 := by
        have := hp_prime.pos
        omega
      rwa [h2eq] at hsub
    have hd_odd : Odd d := hodd_M.of_dvd_nat hd_M
    have hd1 : d = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hd_two with hd1 | hd2
      · exact hd1
      · exfalso
        obtain ⟨k, hk⟩ := hd_odd
        omega
    change (d : ℝ) ≤ (#H.unitsFinset : ℝ) ^ (1 - (1 : ℝ))
    rw [hd1, sub_self, Real.rpow_zero]
    norm_num
  · rw [not_lt]
    have hF_card : (Fintype.card F : ℝ) = (p : ℝ) ^ 2 := by
      rw [GaloisField.fintypeCard_eq_pow p two_ne_zero, Nat.cast_pow]
    have hM_real_ge3 : (3 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM_ge3
    have hnorm_sq_gt1 :
        1 < ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ ^ 2 := by
      rw [hH_card, hF_card] at ha_parseval
      have hden_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith only [hp_real, hM_real_ge3]
      have h1_lt_lhs : 1 < (M : ℝ) * ((p : ℝ) ^ 2 - (M : ℝ)) / ((p : ℝ) ^ 2 - 1) := by
        rw [one_lt_div hden_pos]
        nlinarith only [hp_real, hM_real_ge3]
      exact h1_lt_lhs.trans_le ha_parseval
    have hnorm_ge1 : 1 ≤ ‖∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x‖ := by
      have hnn := norm_nonneg (∑ x ∈ H.unitsFinset, traceComplexAddChar p F a x)
      nlinarith only [hnorm_sq_gt1, hnn]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hlogp_ge : (2 : ℝ) ^ (280 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hp_pos]
      exact hp_B₀.le
    have h2logp_ge : (2 : ℝ) ^ (280 : ℝ) ≤ (2 : ℝ) * Real.logb 2 (p : ℝ) := by
      have hlogp_nn : 0 ≤ Real.logb 2 (p : ℝ) :=
        Real.logb_nonneg one_lt_two (by linarith only [hp_real, hM_real_ge3])
      calc (2 : ℝ) ^ (280 : ℝ) ≤ Real.logb 2 (p : ℝ) := hlogp_ge
        _ ≤ (2 : ℝ) * Real.logb 2 (p : ℝ) := by linarith only [hlogp_nn]
    have hrpow10 :
        (200000000 : ℝ) ≤ ((2 : ℝ) * Real.logb 2 (p : ℝ)) ^ (1 / 10 : ℝ) := by
      have h28 : (((2 : ℝ) ^ (280 : ℝ)) ^ (1 / 10 : ℝ)) = (2 : ℝ) ^ (28 : ℝ) := by
        rw [← Real.rpow_mul zero_le_two]
        norm_num
      calc (200000000 : ℝ)
          ≤ (2 : ℝ) ^ (28 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ (280 : ℝ)) ^ (1 / 10 : ℝ) := h28.symm
        _ ≤ ((2 : ℝ) * Real.logb 2 (p : ℝ)) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2logp_ge (by norm_num)
    have hexp_le :
        -(45 / 10000 : ℝ) * ((2 : ℝ) * Real.logb 2 (p : ℝ)) ^ (1 / 10 : ℝ) ≤ -900000 := by
      linarith
    have h100M_le : 100 * (#H.unitsFinset : ℝ) ≤ (2 : ℝ) ^ (900000 : ℝ) := by
      rw [hH_card]
      have h100 : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by norm_num
      calc 100 * (M : ℝ)
          ≤ (2 : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ (460000 : ℝ) := by
            have := hM_real_lt.le
            gcongr
        _ = (2 : ℝ) ^ (460007 : ℝ) := by
          rw [← Real.rpow_add zero_lt_two]
          norm_num
        _ ≤ (2 : ℝ) ^ (900000 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hrhs_le1 :
        100 * (#H.unitsFinset : ℝ) *
            (2 : ℝ) ^ (-(45 / 10000 : ℝ) * ((2 : ℝ) * Real.logb 2 p) ^ (1 / 10 : ℝ)) ≤ 1 := by
      calc 100 * (#H.unitsFinset : ℝ) *
              (2 : ℝ) ^ (-(45 / 10000 : ℝ) * ((2 : ℝ) * Real.logb 2 p) ^ (1 / 10 : ℝ))
          ≤ (2 : ℝ) ^ (900000 : ℝ) * (2 : ℝ) ^ (-900000 : ℝ) := by
            gcongr
            exact one_le_two
        _ = 1 := by
          rw [← Real.rpow_add zero_lt_two]
          norm_num
    exact hrhs_le1.trans hnorm_ge1

end AddChar

end PaperLib
