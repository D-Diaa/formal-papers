module

public import PaperLib.NumberTheory.UnitEquation.RatSUnit
public import TauCeti.NumberTheory.AbcConjecture

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Data.Rat.AbcTriple

/-!
# Stewart–Yu Effective `abc` Inequality and Rational `S`-Unit Height Bounds

This module formalizes the canonical predicate interface for the Stewart–Yu (2001, Theorem 1)
effective `abc` inequality in `namespace TauCeti`, establishes unconditional base cases,
sharpness obstructions, and the implication from `TauCeti.AbcConjecture`, and deduces uniform
logarithmic height bounds for signed coprime `S`-smooth integer triples `a + b = c` and rational
`S`-unit solutions.

## Main declarations

- `TauCeti.SatisfiesStewartYuAbcBoundAt`, `TauCeti.SatisfiesStewartYuAbcBoundWith`,
  `TauCeti.SatisfiesStewartYuAbcBound`, `TauCeti.SatisfiesStewartYuAbcBoundAt.mono`,
  `TauCeti.SatisfiesStewartYuAbcBoundWith.mono`: canonical pointwise, explicit-constant, and
  existential Stewart–Yu `abc` bound predicates asserting `0 < C₀` and
  `log c < C₀ * (rad (a * b * c)) ^ (1 / 3) * (log (rad (a * b * c))) ^ 3` for coprime positive
  integer triples `a + b = c`, with `_def`/`_iff` API and monotonicity.
- `TauCeti.stewartYu_log_lt_five_of_le_radical_sq`,
  `TauCeti.satisfiesStewartYuAbcBoundAt_five_of_le_radical_sq`,
  `TauCeti.satisfiesStewartYuAbcBoundAt_five_one_one_two`,
  `TauCeti.satisfiesStewartYuAbcBoundAt_five_one_two_three`,
  `TauCeti.stewartYu_log_lt_five_one_one_two`, `TauCeti.stewartYu_log_lt_five_one_two_three`,
  `TauCeti.not_satisfiesStewartYuAbcBoundAt_one_div_hundred_one_one_two`,
  `TauCeti.not_satisfiesStewartYuAbcBoundWith_of_nonpos`,
  `TauCeti.not_satisfiesStewartYuAbcBoundWith_zero`,
  `TauCeti.not_satisfiesStewartYuAbcBoundWith_one_div_hundred`: unconditional positive
  pointwise base-case witnesses (`c ≤ rad (a * b * c) ^ 2`, `(1, 1, 2)`, `(1, 2, 3)`) at `C₀ = 5`
  and non-tautology obstructions at `C₀ ≤ 0` and `C₀ = 1 / 100`.
- `TauCeti.AbcConjecture.satisfiesStewartYuAbcBound`: derivation of
  `TauCeti.SatisfiesStewartYuAbcBound` from `TauCeti.AbcConjecture`.
- `TauCeti.SatisfiesStewartYuAbcBoundWith.log_max_lt_of_int_triple_radical`,
  `TauCeti.SatisfiesStewartYuAbcBoundWith.log_max_lt_of_int_triple`,
  `TauCeti.SatisfiesStewartYuAbcBound.exists_log_max_lt_of_int_triple`: signed coprime integer
  triple reductions bounding `log (max |a| |b| |c|)` in terms of `∏ p ∈ S, p` and
  `∑ p ∈ S, log p`.
- `TauCeti.SatisfiesStewartYuAbcBoundWith.logHeight₁_lt_of_rat_sunit`,
  `TauCeti.SatisfiesStewartYuAbcBound.exists_logHeight₁_lt_of_rat_sunit`,
  `TauCeti.SatisfiesStewartYuAbcBoundWith.max_logHeight₁_lt_of_mem_ratSUnitSolutionSet`,
  `TauCeti.SatisfiesStewartYuAbcBound.exists_max_logHeight₁_lt_of_mem_ratSUnitSolutionSet`:
  uniform logarithmic Weil height bounds for rational `S`-unit solutions.

## Source correspondence

- Reference: C. L. Stewart and Kunrui Yu (2001), *On the abc conjecture, II*, Duke Math. J. 108,
  169–181.
-/

open UniqueFactorizationMonoid

namespace TauCeti

/-! ### Canonical Stewart–Yu Effective `abc` Predicates -/

section Definitions

/-- **Pointwise Stewart–Yu effective `abc` bound at a triple `(a, b, c)` with constant `C₀`**:
`0 < C₀` and `log c < C₀ * rad(a b c) ^ (1 / 3) * (log rad(a b c)) ^ 3`. -/
@[expose]
public def SatisfiesStewartYuAbcBoundAt (C₀ : ℝ) (a b c : ℕ) : Prop :=
  0 < C₀ ∧
    Real.log (c : ℝ) <
      C₀ * ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log ((radical (a * b * c) : ℕ) : ℝ)) ^ 3

/-- Definitional equality for `TauCeti.SatisfiesStewartYuAbcBoundAt`. -/
public theorem satisfiesStewartYuAbcBoundAt_def (C₀ : ℝ) (a b c : ℕ) :
    SatisfiesStewartYuAbcBoundAt C₀ a b c =
      (0 < C₀ ∧
        Real.log (c : ℝ) <
          C₀ * ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.log ((radical (a * b * c) : ℕ) : ℝ)) ^ 3) := rfl

/-- Unfolding characterization of `TauCeti.SatisfiesStewartYuAbcBoundAt`. -/
@[grind =]
public theorem satisfiesStewartYuAbcBoundAt_iff (C₀ : ℝ) (a b c : ℕ) :
    SatisfiesStewartYuAbcBoundAt C₀ a b c ↔
      0 < C₀ ∧
        Real.log (c : ℝ) <
          C₀ * ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.log ((radical (a * b * c) : ℕ) : ℝ)) ^ 3 := Iff.rfl

/-- **Stewart–Yu effective `abc` bound with explicit constant `C₀`**: `0 < C₀` and every coprime
positive integer triple `a + b = c` satisfies
`log c < C₀ * rad(a b c) ^ (1 / 3) * (log rad(a b c)) ^ 3`. -/
@[expose]
public def SatisfiesStewartYuAbcBoundWith (C₀ : ℝ) : Prop :=
  0 < C₀ ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    Real.log (c : ℝ) <
      C₀ * ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log ((radical (a * b * c) : ℕ) : ℝ)) ^ 3

/-- Definitional equality for `TauCeti.SatisfiesStewartYuAbcBoundWith`. -/
public theorem satisfiesStewartYuAbcBoundWith_def (C₀ : ℝ) :
    SatisfiesStewartYuAbcBoundWith C₀ =
      (0 < C₀ ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        Real.log (c : ℝ) <
          C₀ * ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.log ((radical (a * b * c) : ℕ) : ℝ)) ^ 3) := rfl

/-- Unfolding characterization of `TauCeti.SatisfiesStewartYuAbcBoundWith`. -/
@[grind =]
public theorem satisfiesStewartYuAbcBoundWith_iff (C₀ : ℝ) :
    SatisfiesStewartYuAbcBoundWith C₀ ↔
      0 < C₀ ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        Real.log (c : ℝ) <
          C₀ * ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.log ((radical (a * b * c) : ℕ) : ℝ)) ^ 3 := Iff.rfl

/-- Characterization of `TauCeti.SatisfiesStewartYuAbcBoundWith` via the pointwise predicate
`TauCeti.SatisfiesStewartYuAbcBoundAt`. -/
public theorem satisfiesStewartYuAbcBoundWith_iff_forall_at (C₀ : ℝ) :
    SatisfiesStewartYuAbcBoundWith C₀ ↔
      0 < C₀ ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        SatisfiesStewartYuAbcBoundAt C₀ a b c :=
  ⟨fun h ↦ ⟨h.1, fun a b c ha hb habc hcop ↦ ⟨h.1, h.2 a b c ha hb habc hcop⟩⟩,
    fun h ↦ ⟨h.1, fun a b c ha hb habc hcop ↦ (h.2 a b c ha hb habc hcop).2⟩⟩

/-- **Stewart–Yu effective `abc` bound**: there exists an effective constant `C₀ > 0` such that
every coprime positive integer triple `a + b = c` satisfies
`log c < C₀ * rad(a b c) ^ (1 / 3) * (log rad(a b c)) ^ 3`. -/
@[expose]
public def SatisfiesStewartYuAbcBound : Prop :=
  ∃ C₀ : ℝ, SatisfiesStewartYuAbcBoundWith C₀

/-- Definitional equality for `TauCeti.SatisfiesStewartYuAbcBound`. -/
public theorem satisfiesStewartYuAbcBound_def :
    SatisfiesStewartYuAbcBound = ∃ C₀ : ℝ, SatisfiesStewartYuAbcBoundWith C₀ := rfl

/-- Unfolding characterization of `TauCeti.SatisfiesStewartYuAbcBound`. -/
@[grind =]
public theorem satisfiesStewartYuAbcBound_iff :
    SatisfiesStewartYuAbcBound ↔ ∃ C₀ : ℝ, SatisfiesStewartYuAbcBoundWith C₀ := Iff.rfl

private theorem two_le_radical_mul_mul {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) :
    2 ≤ radical (a * b * c) := by
  rw [Nat.two_le_radical_iff]
  have hc : 2 ≤ c := by omega
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  calc 2 ≤ 1 * c := by omega
    _ ≤ a * b * c := Nat.mul_le_mul_right c hab

/-- Positivity of the constant `C₀` in `TauCeti.SatisfiesStewartYuAbcBoundAt C₀ a b c`. -/
public theorem SatisfiesStewartYuAbcBoundAt.pos {C₀ : ℝ} {a b c : ℕ}
    (h : SatisfiesStewartYuAbcBoundAt C₀ a b c) : 0 < C₀ := h.1

/-- Upward monotonicity of `TauCeti.SatisfiesStewartYuAbcBoundAt` in `C₀ ≤ C₁` for any positive
triple `a + b = c`. -/
public theorem SatisfiesStewartYuAbcBoundAt.mono {C₀ C₁ : ℝ} {a b c : ℕ}
    (h : SatisfiesStewartYuAbcBoundAt C₀ a b c) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hC : C₀ ≤ C₁) : SatisfiesStewartYuAbcBoundAt C₁ a b c := by
  refine ⟨h.1.trans_le hC, h.2.trans_le ?_⟩
  have hR2 : (2 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast two_le_radical_mul_mul ha hb habc
  have hlog : 0 ≤ Real.log ((radical (a * b * c) : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hrpow : 0 ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hrpow) (pow_nonneg hlog 3)

/-- Positivity of the constant `C₀` in `TauCeti.SatisfiesStewartYuAbcBoundWith C₀`. -/
public theorem SatisfiesStewartYuAbcBoundWith.pos {C₀ : ℝ}
    (h : SatisfiesStewartYuAbcBoundWith C₀) : 0 < C₀ := h.1

/-- Direct application of `TauCeti.SatisfiesStewartYuAbcBoundWith` to a coprime positive triple. -/
public theorem SatisfiesStewartYuAbcBoundWith.log_lt {C₀ : ℝ}
    (h : SatisfiesStewartYuAbcBoundWith C₀) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hcop : Nat.Coprime a b) :
    Real.log (c : ℝ) <
      C₀ * ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log ((radical (a * b * c) : ℕ) : ℝ)) ^ 3 :=
  h.2 a b c ha hb habc hcop

/-- Upward monotonicity of `TauCeti.SatisfiesStewartYuAbcBoundWith` in `C₀ ≤ C₁`. -/
public theorem SatisfiesStewartYuAbcBoundWith.mono {C₀ C₁ : ℝ}
    (h : SatisfiesStewartYuAbcBoundWith C₀) (hC : C₀ ≤ C₁) :
    SatisfiesStewartYuAbcBoundWith C₁ :=
  (satisfiesStewartYuAbcBoundWith_iff_forall_at C₁).mpr
    ⟨h.1.trans_le hC, fun a b c ha hb habc hcop ↦
      ((satisfiesStewartYuAbcBoundWith_iff_forall_at C₀).mp h |>.2 a b c ha hb habc hcop).mono
        ha hb habc hC⟩

/-- Any explicit witness `SatisfiesStewartYuAbcBoundWith C₀` implies
`SatisfiesStewartYuAbcBound`. -/
public theorem SatisfiesStewartYuAbcBoundWith.satisfiesStewartYuAbcBound {C₀ : ℝ}
    (h : SatisfiesStewartYuAbcBoundWith C₀) : SatisfiesStewartYuAbcBound := ⟨C₀, h⟩

end Definitions

/-! ### Unconditional Base Cases, Sharpness Obstructions, and ABC Implication -/

section BaseCasesAndAbc

private theorem radical_two : radical 2 = 2 := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.prime_two.primeFactors, Finset.prod_singleton]

private theorem radical_six : radical 6 = 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.radical_eq_prod_primeFactors,
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors, Finset.prod_union (by decide),
    Finset.prod_singleton, Finset.prod_singleton]

/-- **Unconditional base case (`c ≤ rad(a b c)^2`)**: every positive integer triple `a + b = c`
with `c ≤ rad(a b c)^2` satisfies the Stewart–Yu inequality unconditionally with constant `C₀ = 5`.
-/
theorem stewartYu_log_lt_five_of_le_radical_sq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hle : c ≤ radical (a * b * c) ^ 2) :
    Real.log (c : ℝ) <
      5 * ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log ((radical (a * b * c) : ℕ) : ℝ)) ^ 3 := by
  set R : ℝ := ((radical (a * b * c) : ℕ) : ℝ)
  have hR2 : (2 : ℝ) ≤ R := Nat.ofNat_le_cast.mpr (two_le_radical_mul_mul ha hb habc)
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_le_R2 : (c : ℝ) ≤ R ^ (2 : ℕ) := by
    simpa only [R, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hle
  have hlog_c : Real.log (c : ℝ) ≤ 2 * Real.log R := by
    calc Real.log (c : ℝ) ≤ Real.log (R ^ (2 : ℕ)) := Real.log_le_log hc_pos hc_le_R2
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogR : (69 / 100 : ℝ) < Real.log R :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hR2)
  have hrpow : (1 : ℝ) ≤ R ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hmul : 2 * Real.log R < 5 * (Real.log R) ^ 3 := by
    have hsq : (2 : ℝ) < 5 * (Real.log R) ^ 2 := by nlinarith
    have h1 : 2 * Real.log R < (5 * (Real.log R) ^ 2) * Real.log R :=
      mul_lt_mul_of_pos_right hsq (by linarith)
    linarith
  have hpow3 : 0 ≤ (Real.log R) ^ 3 := pow_nonneg (by linarith) 3
  have hrhs : 5 * (Real.log R) ^ 3 ≤ 5 * R ^ ((1 : ℝ) / 3) * (Real.log R) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hpow3
  exact hlog_c.trans_lt (hmul.trans_le hrhs)

/-- **Unconditional pointwise witness (`c ≤ rad(a b c)^2`)**: every positive triple `a + b = c`
with `c ≤ rad(a b c)^2` satisfies `SatisfiesStewartYuAbcBoundAt 5 a b c`. -/
theorem satisfiesStewartYuAbcBoundAt_five_of_le_radical_sq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hle : c ≤ radical (a * b * c) ^ 2) :
    SatisfiesStewartYuAbcBoundAt 5 a b c :=
  ⟨by norm_num, stewartYu_log_lt_five_of_le_radical_sq ha hb habc hle⟩

/-- **Concrete base-case witness at `(1, 1, 2)`**: the triple `1 + 1 = 2` satisfies the Stewart–Yu
inequality with `C₀ = 5`. -/
theorem stewartYu_log_lt_five_one_one_two :
    Real.log (2 : ℝ) <
      5 * ((radical (1 * 1 * 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log ((radical (1 * 1 * 2) : ℕ) : ℝ)) ^ 3 := by
  have hrad : radical (1 * 1 * 2) = 2 := by simpa using radical_two
  simpa using stewartYu_log_lt_five_of_le_radical_sq (a := 1) (b := 1) (c := 2)
    (by decide) (by decide) rfl (by rw [hrad]; decide)

/-- **Pointwise positive witness at `(1, 1, 2)`**: `SatisfiesStewartYuAbcBoundAt 5 1 1 2`. -/
theorem satisfiesStewartYuAbcBoundAt_five_one_one_two :
    SatisfiesStewartYuAbcBoundAt 5 1 1 2 :=
  ⟨by norm_num, by simpa using stewartYu_log_lt_five_one_one_two⟩

/-- **Concrete base-case witness at `(1, 2, 3)`**: the triple `1 + 2 = 3` satisfies the Stewart–Yu
inequality with `C₀ = 5`. -/
theorem stewartYu_log_lt_five_one_two_three :
    Real.log (3 : ℝ) <
      5 * ((radical (1 * 2 * 3) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log ((radical (1 * 2 * 3) : ℕ) : ℝ)) ^ 3 := by
  have hrad : radical (1 * 2 * 3) = 6 := by simpa using radical_six
  simpa using stewartYu_log_lt_five_of_le_radical_sq (a := 1) (b := 2) (c := 3)
    (by decide) (by decide) rfl (by rw [hrad]; decide)

/-- **Pointwise positive witness at `(1, 2, 3)`**: `SatisfiesStewartYuAbcBoundAt 5 1 2 3`. -/
theorem satisfiesStewartYuAbcBoundAt_five_one_two_three :
    SatisfiesStewartYuAbcBoundAt 5 1 2 3 :=
  ⟨by norm_num, by simpa using stewartYu_log_lt_five_one_two_three⟩

/-- **Pointwise negative witness at `C₀ = 1 / 100` and `(1, 1, 2)`**:
`¬ SatisfiesStewartYuAbcBoundAt (1 / 100) 1 1 2`. -/
theorem not_satisfiesStewartYuAbcBoundAt_one_div_hundred_one_one_two :
    ¬ SatisfiesStewartYuAbcBoundAt (1 / 100) 1 1 2 := fun h ↦ by
  have hlt := h.2
  have hrad : radical (1 * 1 * 2) = 2 := by simpa using radical_two
  rw [hrad] at hlt
  norm_num only [Nat.cast_ofNat] at hlt
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3_le : (Real.log 2) ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hlog2_pos.le hlog2_lt.le 3
  have hrhs : (1 / 100 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) * (Real.log 2) ^ 3 ≤ 2 / 100 := by
    calc (1 / 100 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) * (Real.log 2) ^ 3
        ≤ (1 / 100 : ℝ) * 2 * 1 :=
          mul_le_mul (by linarith) hlog3_le (pow_nonneg hlog2_pos.le 3) (by norm_num)
      _ = 2 / 100 := by norm_num
  linarith

/-- **Non-tautology obstruction (`C₀ ≤ 0`)**: no nonpositive constant satisfies
`TauCeti.SatisfiesStewartYuAbcBoundWith`. -/
theorem not_satisfiesStewartYuAbcBoundWith_of_nonpos {C₀ : ℝ} (hC : C₀ ≤ 0) :
    ¬ SatisfiesStewartYuAbcBoundWith C₀ := fun h ↦ not_lt_of_ge hC h.1

/-- **Non-tautology obstruction at `C₀ = 0`**: `SatisfiesStewartYuAbcBoundWith 0` is false. -/
theorem not_satisfiesStewartYuAbcBoundWith_zero : ¬ SatisfiesStewartYuAbcBoundWith 0 :=
  not_satisfiesStewartYuAbcBoundWith_of_nonpos le_rfl

/-- **Sharpness witness at `C₀ = 1 / 100`**: the coprime triple `(1, 1, 2)` refutes
`SatisfiesStewartYuAbcBoundWith (1 / 100)`. -/
theorem not_satisfiesStewartYuAbcBoundWith_one_div_hundred :
    ¬ SatisfiesStewartYuAbcBoundWith (1 / 100) := fun h ↦
  not_satisfiesStewartYuAbcBoundAt_one_div_hundred_one_one_two
    ((satisfiesStewartYuAbcBoundWith_iff_forall_at _).mp h |>.2 1 1 2
      (by decide) (by decide) rfl (by decide))

/-- **Implication from the `abc` conjecture**: `TauCeti.AbcConjecture` implies
`TauCeti.SatisfiesStewartYuAbcBound`. -/
theorem AbcConjecture.satisfiesStewartYuAbcBound (h : AbcConjecture) :
    SatisfiesStewartYuAbcBound := by
  obtain ⟨C, hC⟩ := (abcConjecture_iff_nat.mp h) 1 zero_lt_one
  set C₁ : ℝ := max C 1
  have hC₁_ge : (1 : ℝ) ≤ C₁ := le_max_right C 1
  have hlogC₁ : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge
  refine ⟨10 * (Real.log C₁ + 2), by linarith, fun a b c ha hb habc hcop ↦ ?_⟩
  set R : ℝ := ((radical (a * b * c) : ℕ) : ℝ)
  have hR2 : (2 : ℝ) ≤ R := Nat.ofNat_le_cast.mpr (two_le_radical_mul_mul ha hb habc)
  have hR_pos : 0 < R := by linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_le : (c : ℝ) ≤ C₁ * R ^ ((1 : ℝ) + 1) :=
    (hC a b c ha hb hcop habc).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hR_pos.le _))
  have hlog_c : Real.log (c : ℝ) ≤ Real.log C₁ + 2 * Real.log R := by
    calc Real.log (c : ℝ) ≤ Real.log (C₁ * R ^ ((1 : ℝ) + 1)) :=
          Real.log_le_log hc_pos hc_le
      _ = Real.log C₁ + Real.log (R ^ ((1 : ℝ) + 1)) :=
          Real.log_mul (by linarith) (Real.rpow_pos_of_pos hR_pos _).ne'
      _ = Real.log C₁ + 2 * Real.log R := by
          rw [Real.log_rpow hR_pos]; ring
  have hlogR : (1 / 2 : ℝ) < Real.log R := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans_le (Real.log_le_log (by norm_num) hR2)
  have hsq : (1 / 4 : ℝ) < (Real.log R) ^ 2 := by nlinarith
  have hcube : (1 / 8 : ℝ) < (Real.log R) ^ 3 := by
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ < (Real.log R) ^ 3 := pow_lt_pow_left₀ hlogR (by norm_num) (by norm_num)
  have hterm1 : Real.log C₁ ≤ 10 * Real.log C₁ * (Real.log R) ^ 3 := by nlinarith
  have hterm2 : 2 * Real.log R < 20 * (Real.log R) ^ 3 := by
    have : 2 * Real.log R < (20 * (Real.log R) ^ 2) * Real.log R :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith
  have hrpow : (1 : ℝ) ≤ R ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hC₀_pos : 0 < 10 * (Real.log C₁ + 2) := by linarith
  have hbound : Real.log C₁ + 2 * Real.log R < 10 * (Real.log C₁ + 2) * (Real.log R) ^ 3 := by
    linarith
  have hrhs : 10 * (Real.log C₁ + 2) * (Real.log R) ^ 3 ≤
      10 * (Real.log C₁ + 2) * R ^ ((1 : ℝ) / 3) * (Real.log R) ^ 3 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₀_pos.le hrpow) (by positivity)
  exact hlog_c.trans_lt (hbound.trans_le hrhs)

end BaseCasesAndAbc

/-! ### Signed Coprime Integer Triples and Rational `S`-Unit Height Consequences -/

section SignedTriplesAndSUnits

private theorem radical_le_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ}
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    radical n ≤ ∏ p ∈ S, p := by
  rw [Nat.radical_eq_prod_primeFactors]
  have hsub : n.primeFactors ⊆ S := fun p hp ↦
    hdiv p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ ∏ p ∈ S, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  exact Nat.le_of_dvd hpos hdvd

private theorem log_prod_primes_eq_sum_log {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (hS p hp).ne_zero]

private theorem two_le_radical_int_triple {a b c : ℤ} (habc : a + b = c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    2 ≤ radical (a.natAbs * b.natAbs * c.natAbs) := by
  have ha0 : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hb0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hc0 : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  rcases (by omega : a.natAbs + b.natAbs = c.natAbs ∨ a.natAbs + c.natAbs = b.natAbs ∨
      b.natAbs + c.natAbs = a.natAbs) with h | h | h
  · exact two_le_radical_mul_mul ha0 hb0 h
  · rw [show a.natAbs * b.natAbs * c.natAbs = a.natAbs * c.natAbs * b.natAbs by ring]
    exact two_le_radical_mul_mul ha0 hc0 h
  · rw [show a.natAbs * b.natAbs * c.natAbs = b.natAbs * c.natAbs * a.natAbs by ring]
    exact two_le_radical_mul_mul hb0 hc0 h

/-- **Signed coprime integer triple reduction (radical form)**: under
`SatisfiesStewartYuAbcBoundWith C₀`, every nonzero coprime integer triple `a + b = c` satisfies
`log (max |a| |b| |c|) < C₀ * rad(|a| |b| |c|) ^ (1 / 3) * (log rad(|a| |b| |c|)) ^ 3`. -/
theorem SatisfiesStewartYuAbcBoundWith.log_max_lt_of_int_triple_radical {C₀ : ℝ}
    (hSY : SatisfiesStewartYuAbcBoundWith C₀) {a b c : ℤ} (habc : a + b = c)
    (hcop : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Real.log ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) <
      C₀ * ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ)) ^ 3 := by
  have hxy : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have ha0 : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hb0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hc0 : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  rcases (by omega : a.natAbs + b.natAbs = c.natAbs ∨ a.natAbs + c.natAbs = b.natAbs ∨
      b.natAbs + c.natAbs = a.natAbs) with h | h | h
  · rw [show max (max a.natAbs b.natAbs) c.natAbs = c.natAbs by omega]
    exact hSY.2 _ _ _ ha0 hb0 h hxy
  · rw [← h, add_comm, Nat.coprime_add_self_right] at hxy
    rw [show max (max a.natAbs b.natAbs) c.natAbs = b.natAbs by omega,
      show a.natAbs * b.natAbs * c.natAbs = a.natAbs * c.natAbs * b.natAbs by ring]
    exact hSY.2 _ _ _ ha0 hc0 h hxy
  · rw [Nat.coprime_comm, ← h, add_comm, Nat.coprime_add_self_right] at hxy
    rw [show max (max a.natAbs b.natAbs) c.natAbs = a.natAbs by omega,
      show a.natAbs * b.natAbs * c.natAbs = b.natAbs * c.natAbs * a.natAbs by ring]
    exact hSY.2 _ _ _ hb0 hc0 h hxy

/-- **Signed coprime integer triple bound on a finite prime set `S`** (explicit constant `C₀`):
under `SatisfiesStewartYuAbcBoundWith C₀`, every nonzero coprime integer triple `a + b = c` whose
prime factors all lie in a finite prime set `S` satisfies
`log (max |a| |b| |c|) < C₀ * (∏ p ∈ S, p) ^ (1 / 3) * (∑ p ∈ S, log p) ^ 3`. -/
theorem SatisfiesStewartYuAbcBoundWith.log_max_lt_of_int_triple {C₀ : ℝ}
    (hSY : SatisfiesStewartYuAbcBoundWith C₀) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {a b c : ℤ} (habc : a + b = c) (hcop : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ a.natAbs * b.natAbs * c.natAbs → p ∈ S) :
    Real.log ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) <
      C₀ * ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (∑ p ∈ S, Real.log (p : ℝ)) ^ 3 := by
  have hbase := hSY.log_max_lt_of_int_triple_radical habc hcop ha hb hc
  set n := a.natAbs * b.natAbs * c.natAbs
  have hR_le_P : ((radical n : ℕ) : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact_mod_cast radical_le_prod_primes hS hdiv
  have hR2 : (2 : ℝ) ≤ ((radical n : ℕ) : ℝ) := by
    exact_mod_cast two_le_radical_int_triple habc ha hb hc
  have hR_pos : (0 : ℝ) < ((radical n : ℕ) : ℝ) := by linarith
  have hlogR_nonneg : 0 ≤ Real.log ((radical n : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log ((radical n : ℕ) : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [← log_prod_primes_eq_sum_log hS]
    exact Real.log_le_log hR_pos hR_le_P
  have hrpow_le : ((radical n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤
      ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hR_pos.le hR_le_P (by norm_num)
  have hpow3_le : (Real.log ((radical n : ℕ) : ℝ)) ^ 3 ≤ (∑ p ∈ S, Real.log (p : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hlogR_nonneg hlog_le 3
  refine hbase.trans_le ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hSY.1.le) hpow3_le
    (pow_nonneg hlogR_nonneg 3) (mul_nonneg hSY.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- **Uniform signed coprime integer triple consequence**: under `SatisfiesStewartYuAbcBound`,
there exists a uniform constant `C₀ > 0` such that for every finite prime set `S` and every nonzero
coprime integer triple `a + b = c` with all prime divisors of `|a| |b| |c|` in `S`,
`log (max |a| |b| |c|) < C₀ * (∏ p ∈ S, p) ^ (1 / 3) * (∑ p ∈ S, log p) ^ 3`. -/
theorem SatisfiesStewartYuAbcBound.exists_log_max_lt_of_int_triple
    (hSY : SatisfiesStewartYuAbcBound) :
    ∃ C₀ > (0 : ℝ), ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ a b c : ℤ, a + b = c → IsCoprime a b → a ≠ 0 → b ≠ 0 → c ≠ 0 →
        (∀ p : ℕ, p.Prime → p ∣ a.natAbs * b.natAbs * c.natAbs → p ∈ S) →
        Real.log ((max (max a.natAbs b.natAbs) c.natAbs : ℕ) : ℝ) <
          C₀ * ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (∑ p ∈ S, Real.log (p : ℝ)) ^ 3 := by
  obtain ⟨C₀, hC₀⟩ := hSY
  exact ⟨C₀, hC₀.1, fun S hS a b c habc hcop ha hb hc hdiv ↦
    hC₀.log_max_lt_of_int_triple hS habc hcop ha hb hc hdiv⟩

/-- **Rational `S`-unit logarithmic height bound (explicit constant `C₀`)**: under
`SatisfiesStewartYuAbcBoundWith C₀`, for every finite prime set `S` and every `t : ℚ` with `t ≠ 0`,
`t + 1 ≠ 0`, and `|num t|, den t, |num (t + 1)| ∈ Nat.factoredNumbers S`,
`Height.logHeight₁ t < C₀ * (∏ p ∈ S, p) ^ (1 / 3) * (∑ p ∈ S, log p) ^ 3`. -/
theorem SatisfiesStewartYuAbcBoundWith.logHeight₁_lt_of_rat_sunit {C₀ : ℝ}
    (hSY : SatisfiesStewartYuAbcBoundWith C₀) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {t : ℚ} (ht : t ≠ 0) (ht1 : t + 1 ≠ 0)
    (hnum : t.num.natAbs ∈ Nat.factoredNumbers S)
    (hden : t.den ∈ Nat.factoredNumbers S)
    (hnum1 : (t + 1).num.natAbs ∈ Nat.factoredNumbers S) :
    Height.logHeight₁ t <
      C₀ * ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (∑ p ∈ S, Real.log (p : ℝ)) ^ 3 := by
  have hsum : t.num + (t.den : ℤ) = (t + 1).num := by
    have h1 := Rat.num_one_sub (-t)
    simp only [sub_neg_eq_add, add_comm (1 : ℚ) t, Rat.den_neg_eq_den, Rat.num_neg_eq_neg_num] at h1
    omega
  have hcop : IsCoprime t.num (t.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact t.reduced
  have ha : t.num ≠ 0 := Rat.num_ne_zero.mpr ht
  have hb : (t.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_ne_zero
  have hc : (t + 1).num ≠ 0 := Rat.num_ne_zero.mpr ht1
  have hprod_mem : t.num.natAbs * (t.den : ℤ).natAbs * (t + 1).num.natAbs ∈
      Nat.factoredNumbers S := by
    rw [Int.natAbs_natCast]
    exact Nat.mul_mem_factoredNumbers (Nat.mul_mem_factoredNumbers hnum hden) hnum1
  have hdiv : ∀ p : ℕ, p.Prime →
      p ∣ t.num.natAbs * (t.den : ℤ).natAbs * (t + 1).num.natAbs → p ∈ S :=
    Nat.mem_factoredNumbers'.mp hprod_mem
  have hlt := hSY.log_max_lt_of_int_triple hS hsum hcop ha hb hc hdiv
  have hle : Height.logHeight₁ t ≤
      Real.log ((max (max t.num.natAbs (t.den : ℤ).natAbs) (t + 1).num.natAbs : ℕ) : ℝ) := by
    rw [Rat.logHeight₁_eq_log_max, Int.natAbs_natCast]
    refine Real.log_le_log ?_ ?_
    · exact_mod_cast lt_of_lt_of_le t.den_pos (le_max_right _ _)
    · exact_mod_cast le_max_left (max t.num.natAbs t.den) (t + 1).num.natAbs
  exact hle.trans_lt hlt

/-- **Uniform rational `S`-unit logarithmic height bound**: under `SatisfiesStewartYuAbcBound`,
there exists a uniform constant `C₀ > 0` such that for every finite prime set `S` and every `t : ℚ`
with `t ≠ 0`, `t + 1 ≠ 0`, and `|num t|, den t, |num (t + 1)| ∈ Nat.factoredNumbers S`,
`Height.logHeight₁ t < C₀ * (∏ p ∈ S, p) ^ (1 / 3) * (∑ p ∈ S, log p) ^ 3`. -/
theorem SatisfiesStewartYuAbcBound.exists_logHeight₁_lt_of_rat_sunit
    (hSY : SatisfiesStewartYuAbcBound) :
    ∃ C₀ > (0 : ℝ), ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ t : ℚ, t ≠ 0 → t + 1 ≠ 0 →
        t.num.natAbs ∈ Nat.factoredNumbers S → t.den ∈ Nat.factoredNumbers S →
        (t + 1).num.natAbs ∈ Nat.factoredNumbers S →
        Height.logHeight₁ t <
          C₀ * ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (∑ p ∈ S, Real.log (p : ℝ)) ^ 3 := by
  obtain ⟨C₀, hC₀⟩ := hSY
  exact ⟨C₀, hC₀.1, fun S hS t ht ht1 hnum hden hnum1 ↦
    hC₀.logHeight₁_lt_of_rat_sunit hS ht ht1 hnum hden hnum1⟩

/-- **Logarithmic height bound on `TauCeti.ratSUnitSolutionSet S` (explicit constant `C₀`)**: under
`SatisfiesStewartYuAbcBoundWith C₀`, every solution `p = (x, y) ∈ ratSUnitSolutionSet S` over a
finite prime set `S` satisfies `max (Height.logHeight₁ x) (Height.logHeight₁ y) <`
`C₀ * (∏ q ∈ S, q) ^ (1 / 3) * (∑ q ∈ S, log q) ^ 3`. -/
theorem SatisfiesStewartYuAbcBoundWith.max_logHeight₁_lt_of_mem_ratSUnitSolutionSet {C₀ : ℝ}
    (hSY : SatisfiesStewartYuAbcBoundWith C₀) {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℚˣ × ℚˣ} (hp : p ∈ ratSUnitSolutionSet S) :
    max (Height.logHeight₁ (p.1 : ℚ)) (Height.logHeight₁ (p.2 : ℚ)) <
      C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (∑ q ∈ S, Real.log (q : ℝ)) ^ 3 := by
  have ht : ((p.1 : ℚ).num, (p.2 : ℚ).num, ((p.1 : ℚ).den : ℤ)) ∈ ratSUnitAbcTripleSet S :=
    (bijOn_ratSUnitSolutionSet_ratSUnitAbcTripleSet S).mapsTo hp
  have hprod_mem : (p.1 : ℚ).num.natAbs * (p.2 : ℚ).num.natAbs *
      (((p.1 : ℚ).den : ℤ)).natAbs ∈ Nat.factoredNumbers S :=
    Nat.mul_mem_factoredNumbers (Nat.mul_mem_factoredNumbers ht.2.2.2.1 ht.2.2.2.2.1)
      ht.2.2.2.2.2
  have hlt := hSY.log_max_lt_of_int_triple hS ht.1 ht.2.2.1
    (fst_ne_zero_of_mem_ratSUnitAbcTripleSet ht) (snd_ne_zero_of_mem_ratSUnitAbcTripleSet ht)
    (thd_ne_zero_of_mem_ratSUnitAbcTripleSet ht) (Nat.mem_factoredNumbers'.mp hprod_mem)
  have hden2 : (p.2 : ℚ).den = (p.1 : ℚ).den := den_snd_eq_den_fst_of_mem_ratSUnitSolutionSet hp
  refine max_lt ?_ ?_
  · refine lt_of_le_of_lt ?_ hlt
    rw [Rat.logHeight₁_eq_log_max, Int.natAbs_natCast]
    refine Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le (p.1 : ℚ).den_pos (le_max_right _ _)))
      ?_
    exact_mod_cast max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  · refine lt_of_le_of_lt ?_ hlt
    rw [Rat.logHeight₁_eq_log_max, hden2, Int.natAbs_natCast]
    refine Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le (p.1 : ℚ).den_pos (le_max_right _ _)))
      ?_
    exact_mod_cast max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)

/-- **Uniform logarithmic height bound on `TauCeti.ratSUnitSolutionSet`**: under
`SatisfiesStewartYuAbcBound`, there exists a uniform constant `C₀ > 0` such that for every finite
prime set `S` and every `p = (x, y) ∈ ratSUnitSolutionSet S`,
`max (Height.logHeight₁ x) (Height.logHeight₁ y) <`
`C₀ * (∏ q ∈ S, q) ^ (1 / 3) * (∑ q ∈ S, log q) ^ 3`. -/
theorem SatisfiesStewartYuAbcBound.exists_max_logHeight₁_lt_of_mem_ratSUnitSolutionSet
    (hSY : SatisfiesStewartYuAbcBound) :
    ∃ C₀ > (0 : ℝ), ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime) →
      ∀ p ∈ ratSUnitSolutionSet S,
        max (Height.logHeight₁ (p.1 : ℚ)) (Height.logHeight₁ (p.2 : ℚ)) <
          C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (∑ q ∈ S, Real.log (q : ℝ)) ^ 3 := by
  obtain ⟨C₀, hC₀⟩ := hSY
  exact ⟨C₀, hC₀.1, fun S hS p hp ↦
    hC₀.max_logHeight₁_lt_of_mem_ratSUnitSolutionSet hS hp⟩

end SignedTriplesAndSUnits

end TauCeti
