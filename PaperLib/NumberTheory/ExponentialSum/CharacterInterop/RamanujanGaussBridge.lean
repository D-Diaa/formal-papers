module

public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanSum
public import PaperLib.NumberTheory.GaussSum.Basic
public import PaperLib.NumberTheory.GaussSum.QuadraticFiniteField
public import PaperLib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Interoperability Bridges for Ramanujan Sums and Quadratic Gauss Sums

This module establishes cross-stack interoperability bridges connecting the distinct
representations of Ramanujan sums and quadratic Gauss sums across `Mathlib`, `TauCeti`, and
`PaperLib`. All results are proved under standard Lean axioms.

## Main results

### Section 1: Ramanujan Sum Cross-Stack Identities
- `NumberTheory.ExpSumInterop.natRamanujanSum_eq_intRamanujanSum`,
  `NumberTheory.ExpSumInterop.natRamanujanSum_eq_arithmeticFunction_ramanujanSum`, and
  `NumberTheory.ExpSumInterop.intRamanujanSum_natCast_eq_arithmeticFunction`:
  identify the integer-valued Ramanujan sums `PaperLib.Nat.ramanujanSum`,
  `ZMod.intRamanujanSum`, and `ArithmeticFunction.ramanujanSum`.
- `NumberTheory.ExpSumInterop.cast_natRamanujanSum_eq_zmodRamanujanSum`,
  `NumberTheory.ExpSumInterop.cast_arithmeticFunction_ramanujanSum_eq_zmodRamanujanSum`, and
  `NumberTheory.ExpSumInterop.ramanujanExpSum_eq_zmodRamanujanSum`:
  identify their complex coercions and `PaperLib.Complex.ramanujanExpSum` with
  `ZMod.ramanujanSum`.
- `NumberTheory.ExpSumInterop.natRamanujanSum_eq_holder`,
  `NumberTheory.ExpSumInterop.arithmeticFunction_ramanujanSum_eq_holder`, and
  `NumberTheory.ExpSumInterop.ramanujanSum_holder_kluyver_bridge`:
  transfer Hölder's closed form and Kluyver's divisor-Möbius expansion across all five forms.
- `NumberTheory.ExpSumInterop.natRamanujanSum_mul_of_coprime`,
  `NumberTheory.ExpSumInterop.arithmeticFunction_ramanujanSum_mul_of_coprime`, and
  `NumberTheory.ExpSumInterop.ramanujanExpSum_mul_of_coprime`:
  transfer multiplicativity in the modulus across the three non-`ZMod` stacks.

### Section 2: Carmichael Orthogonality and Convolution Transfer
- `NumberTheory.ExpSumInterop.sum_zmodRamanujanSum_mul_eq_ite`,
  `NumberTheory.ExpSumInterop.ramanujanSum_orthogonality_bridge`,
  `NumberTheory.ExpSumInterop.sum_arithmeticFunction_ramanujanSum_mul_eq_ite`, and
  `NumberTheory.ExpSumInterop.sum_natRamanujanSum_sq`:
  prove Carmichael's orthogonality relation
  $\sum_{a=0}^{N-1} c_{q_1}(a) c_{q_2}(a) = \delta_{q_1, q_2} N \varphi(q_1)$ for divisors
  $q_1, q_2 \mid N$ across `ZMod.ramanujanSum`, `PaperLib.Nat.ramanujanSum`, and
  `ArithmeticFunction.ramanujanSum`.
- `NumberTheory.ExpSumInterop.sum_natRamanujanSum_val_mul_sub` and
  `NumberTheory.ExpSumInterop.sum_arithmeticFunction_ramanujanSum_val_mul_sub`:
  transfer the cyclic self-convolution identity from `ZMod.ramanujanSum` to the integer stacks.

### Section 3: Quadratic Gauss Sum Cross-Stack Bridges
- `NumberTheory.ExpSumInterop.isPrimitive_quadraticChar_zmod_prime` and
  `NumberTheory.ExpSumInterop.isQuadratic_quadraticChar_zmod_prime`:
  establish primitivity (for odd primes) and quadraticity of the complex-valued Legendre
  Dirichlet character on `ZMod p`.
- `NumberTheory.ExpSumInterop.quadraticGaussSum_eq_dirichletGaussSum` and
  `NumberTheory.ExpSumInterop.genQuadGaussSum_eq_dirichletGaussSum_mulShift`:
  bridge `GaussSum.genQuadGaussSum a 0 p` with the Dirichlet-character Gauss sum against
  `ZMod.stdAddChar` and its multiplicative shifts.
- `NumberTheory.ExpSumInterop.genQuadGaussSum_sq_eq_quadraticChar_neg_one_mul`,
  `NumberTheory.ExpSumInterop.quadraticGaussSum_norm_sq_transfer`,
  `NumberTheory.ExpSumInterop.finiteField_quadraticGaussSum_norm_sq`, and
  `NumberTheory.ExpSumInterop.finiteField_sum_addChar_sq_norm_sq`:
  transfer exact square and norm-squared evaluations across integer, Dirichlet-character, and
  general odd-characteristic finite-field quadratic Gauss sums.

### Section 4: Concrete Non-Degenerate Witnesses
- Composite modulus `q = 12` Ramanujan bridge, `N = 6` (`q₁ = 2, q₂ = 3` and `q₁ = q₂ = 3`)
  orthogonality witnesses, and odd-prime `p = 3, 5` quadratic Gauss sum bridge witnesses.
-/

public section

namespace NumberTheory.ExpSumInterop

open scoped ArithmeticFunction.Moebius

/-! ### Section 1: Ramanujan Sum Cross-Stack Identities -/

section RamanujanStack

/-- Identifies `PaperLib.Nat.ramanujanSum q n` with `ZMod.intRamanujanSum q (n : ℤ)`. -/
theorem natRamanujanSum_eq_intRamanujanSum (q n : ℕ) :
    PaperLib.Nat.ramanujanSum q n = ZMod.intRamanujanSum q (n : ℤ) := by
  rw [PaperLib.Nat.ramanujanSum_def, ZMod.intRamanujanSum_def]
  have hgcd : Int.gcd (n : ℤ) q = q.gcd n := by
    rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
  rw [hgcd]

/-- Identifies `PaperLib.Nat.ramanujanSum q n` with `ArithmeticFunction.ramanujanSum n q`. -/
theorem natRamanujanSum_eq_arithmeticFunction_ramanujanSum (q n : ℕ) :
    PaperLib.Nat.ramanujanSum q n = ArithmeticFunction.ramanujanSum n q := by
  rw [PaperLib.Nat.ramanujanSum_def, ArithmeticFunction.ramanujanSum_apply]

/-- Identifies `ZMod.intRamanujanSum q (n : ℤ)` with `ArithmeticFunction.ramanujanSum n q`. -/
theorem intRamanujanSum_natCast_eq_arithmeticFunction (q n : ℕ) :
    ZMod.intRamanujanSum q (n : ℤ) = ArithmeticFunction.ramanujanSum n q := by
  rw [← natRamanujanSum_eq_intRamanujanSum, natRamanujanSum_eq_arithmeticFunction_ramanujanSum]

/-- Coercing `PaperLib.Nat.ramanujanSum q n` to `ℂ` agrees with
`ZMod.ramanujanSum q (n : ZMod q)`. -/
theorem cast_natRamanujanSum_eq_zmodRamanujanSum (q : ℕ) [NeZero q] (n : ℕ) :
    (PaperLib.Nat.ramanujanSum q n : ℂ) = ZMod.ramanujanSum q (n : ZMod q) := by
  rw [natRamanujanSum_eq_intRamanujanSum, ZMod.ramanujanSum_natCast_eq_intRamanujanSum]

/-- Coercing `ArithmeticFunction.ramanujanSum n q` to `ℂ` agrees with
`ZMod.ramanujanSum q (n : ZMod q)`. -/
theorem cast_arithmeticFunction_ramanujanSum_eq_zmodRamanujanSum (q : ℕ) [NeZero q] (n : ℕ) :
    (ArithmeticFunction.ramanujanSum n q : ℂ) = ZMod.ramanujanSum q (n : ZMod q) := by
  rw [← natRamanujanSum_eq_arithmeticFunction_ramanujanSum,
    cast_natRamanujanSum_eq_zmodRamanujanSum]

/-- Identifies the exponential sum `PaperLib.Complex.ramanujanExpSum q n` with
`ZMod.ramanujanSum q (n : ZMod q)`. -/
theorem ramanujanExpSum_eq_zmodRamanujanSum (q : ℕ) [NeZero q] (n : ℕ) :
    PaperLib.Complex.ramanujanExpSum q n = ZMod.ramanujanSum q (n : ZMod q) := by
  rw [PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum, cast_natRamanujanSum_eq_zmodRamanujanSum]

/-- Hölder's closed form for `PaperLib.Nat.ramanujanSum q n`. -/
theorem natRamanujanSum_eq_holder (q : ℕ) [NeZero q] (n : ℕ) :
    PaperLib.Nat.ramanujanSum q n =
      μ (q / Nat.gcd n q) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℤ) := by
  rw [natRamanujanSum_eq_intRamanujanSum, ZMod.intRamanujanSum_eq_holder,
    Int.gcd_natCast_natCast]

/-- Hölder's closed form for `ArithmeticFunction.ramanujanSum n q`. -/
theorem arithmeticFunction_ramanujanSum_eq_holder (q : ℕ) [NeZero q] (n : ℕ) :
    ArithmeticFunction.ramanujanSum n q =
      μ (q / Nat.gcd n q) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℤ) := by
  rw [← natRamanujanSum_eq_arithmeticFunction_ramanujanSum, natRamanujanSum_eq_holder]

/-- Simultaneous Kluyver--Hölder bridge equating Kluyver's divisor-Möbius sum,
`PaperLib.Nat.ramanujanSum`, `ArithmeticFunction.ramanujanSum`,
`PaperLib.Complex.ramanujanExpSum`, and `ZMod.ramanujanSum` to Hölder's closed form in `ℂ`. -/
theorem ramanujanSum_holder_kluyver_bridge (q : ℕ) [NeZero q] (n : ℕ) :
    (∑ d ∈ (q.gcd n).divisors, (d : ℂ) * (μ (q / d) : ℂ)) =
      (μ (q / Nat.gcd n q) : ℂ) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℂ) ∧
    (PaperLib.Nat.ramanujanSum q n : ℂ) =
      (μ (q / Nat.gcd n q) : ℂ) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℂ) ∧
    (ArithmeticFunction.ramanujanSum n q : ℂ) =
      (μ (q / Nat.gcd n q) : ℂ) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℂ) ∧
    PaperLib.Complex.ramanujanExpSum q n =
      (μ (q / Nat.gcd n q) : ℂ) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℂ) ∧
    ZMod.ramanujanSum q (n : ZMod q) =
      (μ (q / Nat.gcd n q) : ℂ) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℂ) := by
  have hz : ZMod.ramanujanSum q (n : ZMod q) =
      (μ (q / Nat.gcd n q) : ℂ) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℂ) :=
    ZMod.ramanujanSum_natCast_eq_holder n
  have hnat : (PaperLib.Nat.ramanujanSum q n : ℂ) =
      (μ (q / Nat.gcd n q) : ℂ) * ((q.totient / (q / Nat.gcd n q).totient : ℕ) : ℂ) := by
    rw [cast_natRamanujanSum_eq_zmodRamanujanSum, hz]
  have hkluyver : (∑ d ∈ (q.gcd n).divisors, (d : ℂ) * (μ (q / d) : ℂ)) =
      (PaperLib.Nat.ramanujanSum q n : ℂ) := by
    rw [PaperLib.Nat.ramanujanSum_def]
    push_cast
    rfl
  refine ⟨hkluyver.trans hnat, hnat, ?_, ?_, hz⟩
  · rw [cast_arithmeticFunction_ramanujanSum_eq_zmodRamanujanSum, hz]
  · rw [ramanujanExpSum_eq_zmodRamanujanSum, hz]

/-- Multiplicativity of `PaperLib.Nat.ramanujanSum` in coprime moduli. -/
theorem natRamanujanSum_mul_of_coprime {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    PaperLib.Nat.ramanujanSum (m * n) k =
      PaperLib.Nat.ramanujanSum m k * PaperLib.Nat.ramanujanSum n k := by
  rw [natRamanujanSum_eq_intRamanujanSum, natRamanujanSum_eq_intRamanujanSum,
    natRamanujanSum_eq_intRamanujanSum, ZMod.intRamanujanSum_mul_of_coprime h]

/-- Multiplicativity of `ArithmeticFunction.ramanujanSum` in coprime moduli. -/
theorem arithmeticFunction_ramanujanSum_mul_of_coprime {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    ArithmeticFunction.ramanujanSum k (m * n) =
      ArithmeticFunction.ramanujanSum k m * ArithmeticFunction.ramanujanSum k n := by
  rw [← natRamanujanSum_eq_arithmeticFunction_ramanujanSum,
    ← natRamanujanSum_eq_arithmeticFunction_ramanujanSum,
    ← natRamanujanSum_eq_arithmeticFunction_ramanujanSum,
    natRamanujanSum_mul_of_coprime h]

/-- Multiplicativity of `PaperLib.Complex.ramanujanExpSum` in coprime moduli. -/
theorem ramanujanExpSum_mul_of_coprime {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    PaperLib.Complex.ramanujanExpSum (m * n) k =
      PaperLib.Complex.ramanujanExpSum m k * PaperLib.Complex.ramanujanExpSum n k := by
  rw [PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum,
    PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum,
    PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum,
    natRamanujanSum_mul_of_coprime h, Int.cast_mul]

end RamanujanStack

/-! ### Section 2: Carmichael Orthogonality and Convolution Transfer -/

section CarmichaelOrthogonality

private lemma stdAddChar_natCast_eq_exp (N : ℕ) [NeZero N] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  have hk : ((k : ℤ) : ZMod N) = (k : ZMod N) := Int.cast_natCast k
  rw [← hk, ← GaussSum.modAddExp_natCast_eq_stdAddChar N (k : ℤ), GaussSum.modAddExp_def]
  push_cast
  rfl

private lemma stdAddChar_scale_of_dvd {N q : ℕ} [NeZero N] [NeZero q] (hq : q ∣ N)
    (a : ZMod N) (u : (ZMod q)ˣ) :
    ZMod.stdAddChar ((a.val : ZMod q) * (u : ZMod q)) =
      ZMod.stdAddChar (a * (((N / q) * (u : ZMod q).val : ℕ) : ZMod N)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqN : (N / q : ℕ) * q = N := Nat.div_mul_cancel hq
  have hlhs : (a.val : ZMod q) * (u : ZMod q) = ((a.val * (u : ZMod q).val : ℕ) : ZMod q) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hrhs : a * (((N / q) * (u : ZMod q).val : ℕ) : ZMod N) =
      ((a.val * ((N / q) * (u : ZMod q).val) : ℕ) : ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [← Nat.cast_mul]
  rw [hlhs, hrhs, stdAddChar_natCast_eq_exp, stdAddChar_natCast_eq_exp]
  congr 1
  have hqN_c : ((N / q : ℕ) : ℂ) * (q : ℂ) = (N : ℂ) := by exact_mod_cast hqN
  push_cast
  field_simp [hN0, hq0]
  rw [← hqN_c]
  ring

private lemma sum_stdAddChar_mul_eq_ite {N : ℕ} [NeZero N] (b : ZMod N) :
    ∑ a : ZMod N, ZMod.stdAddChar (a * b) = if b = 0 then (N : ℂ) else 0 := by
  have hmul : (fun a : ZMod N ↦ ZMod.stdAddChar (a * b)) =
      fun a : ZMod N ↦ (ZMod.stdAddChar.mulShift b) a := by
    ext a
    simp [AddChar.mulShift_apply, mul_comm]
  rw [hmul]
  by_cases hb : b = 0
  · subst hb
    simp [ZMod.card]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
    refine AddChar.sum_eq_zero_of_ne_one ?_
    intro h1
    have hval := DFunLike.congr_fun h1 1
    simp only [AddChar.mulShift_apply, mul_one, one_apply] at hval
    have hzero : b = 0 := by
      have h1_eq : ZMod.stdAddChar b =
          Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (N : ℂ)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val b]
        rw [stdAddChar_natCast_eq_exp]
      rw [h1_eq] at hval
      have hdvd : N ∣ b.val := by
        have hpow : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ b.val = 1 := by
          rw [← Complex.exp_nat_mul]
          convert hval using 2
          ring
        exact (PaperLib.Complex.exp_two_pi_I_div_pow_eq_one_iff
          (Nat.pos_of_ne_zero (NeZero.ne N)) b.val).mp hpow
      have hlt : b.val < N := ZMod.val_lt b
      have hb0 : b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero b).mp hb0
    exact hb hzero

private lemma scaled_units_sum_zero_iff {N q₁ q₂ : ℕ} [NeZero N] [NeZero q₁] [NeZero q₂]
    (hq₁ : q₁ ∣ N) (hq₂ : q₂ ∣ N) (u₁ : (ZMod q₁)ˣ) (u₂ : (ZMod q₂)ˣ) :
    (((N / q₁) * (u₁ : ZMod q₁).val : ℕ) : ZMod N) +
        (((N / q₂) * (u₂ : ZMod q₂).val : ℕ) : ZMod N) = 0 ↔
      ∃ hq : q₁ = q₂, hq ▸ u₁ = -u₂ := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hq₁pos : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  have hq₁N : (N / q₁) * q₁ = N := Nat.div_mul_cancel hq₁
  have hq₂N : (N / q₂) * q₂ = N := Nat.div_mul_cancel hq₂
  set v₁ : ℕ := (u₁ : ZMod q₁).val
  set v₂ : ℕ := (u₂ : ZMod q₂).val
  have hcop₁ : v₁.Coprime q₁ := by
    have : IsUnit (v₁ : ZMod q₁) := by
      rw [ZMod.natCast_zmod_val]
      exact u₁.isUnit
    exact (ZMod.isUnit_iff_coprime v₁ q₁).mp this
  have hcop₂ : v₂.Coprime q₂ := by
    have : IsUnit (v₂ : ZMod q₂) := by
      rw [ZMod.natCast_zmod_val]
      exact u₂.isUnit
    exact (ZMod.isUnit_iff_coprime v₂ q₂).mp this
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hmul : N * (q₂ * v₁ + q₁ * v₂) = q₁ * q₂ * ((N / q₁) * v₁ + (N / q₂) * v₂) := by
      calc
        N * (q₂ * v₁ + q₁ * v₂) = q₂ * (N * v₁) + q₁ * (N * v₂) := by ring
        _ = q₂ * (((N / q₁) * q₁) * v₁) + q₁ * (((N / q₂) * q₂) * v₂) := by rw [hq₁N, hq₂N]
        _ = q₁ * q₂ * ((N / q₁) * v₁ + (N / q₂) * v₂) := by ring
    have heq : q₂ * v₁ + q₁ * v₂ = q₁ * q₂ * k := by
      have h1 : N * (q₂ * v₁ + q₁ * v₂) = N * (q₁ * q₂ * k) := by
        rw [hmul, hk]
        ring
      exact Nat.eq_of_mul_eq_mul_left hNpos h1
    have hdvd₁ : q₁ ∣ q₂ * v₁ := by
      have hsum : q₁ ∣ q₂ * v₁ + q₁ * v₂ := ⟨q₂ * k, by linarith⟩
      exact (Nat.dvd_add_left (dvd_mul_right q₁ v₂)).mp hsum
    have hq₁_dvd_q₂ : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_right hdvd₁
    have hdvd₂ : q₂ ∣ q₁ * v₂ := by
      have hsum : q₂ ∣ q₂ * v₁ + q₁ * v₂ := ⟨q₁ * k, by linarith⟩
      exact (Nat.dvd_add_right (dvd_mul_right q₂ v₁)).mp hsum
    have hq₂_dvd_q₁ : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_right hdvd₂
    have hq : q₁ = q₂ := Nat.dvd_antisymm hq₁_dvd_q₂ hq₂_dvd_q₁
    refine ⟨hq, ?_⟩
    subst hq
    have hq_dvd_add : q₁ ∣ v₁ + v₂ := by
      refine ⟨k, ?_⟩
      have h2 : q₁ * (v₁ + v₂) = q₁ * (q₁ * k) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hq₁pos h2
    apply Units.ext
    have hzero : (u₁ : ZMod q₁) + (u₂ : ZMod q₁) = 0 := by
      rw [← ZMod.natCast_zmod_val (u₁ : ZMod q₁), ← ZMod.natCast_zmod_val (u₂ : ZMod q₁),
        ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact hq_dvd_add
    exact eq_neg_of_add_eq_zero_left hzero
  · rintro ⟨rfl, hu⟩
    dsimp at hu
    have hsum_zero : (u₁ : ZMod q₁) + (u₂ : ZMod q₁) = 0 := by
      rw [hu, Units.val_neg, neg_add_cancel]
    have hdvd : q₁ ∣ v₁ + v₂ := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hsum_zero
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    calc
      (N / q₁) * v₁ + (N / q₁) * v₂ = (N / q₁) * (v₁ + v₂) := by ring
      _ = (N / q₁) * (q₁ * k) := by rw [hk]
      _ = ((N / q₁) * q₁) * k := by ring
      _ = N * k := by rw [hq₁N]

/-- Carmichael's orthogonality relation for `ZMod.ramanujanSum` over all divisors `q₁, q₂ ∣ N`. -/
theorem sum_zmodRamanujanSum_mul_eq_ite {N q₁ q₂ : ℕ} [NeZero N] [NeZero q₁] [NeZero q₂]
    (hq₁ : q₁ ∣ N) (hq₂ : q₂ ∣ N) :
    ∑ a : ZMod N, ZMod.ramanujanSum q₁ (a.val : ZMod q₁) *
        ZMod.ramanujanSum q₂ (a.val : ZMod q₂) =
      if q₁ = q₂ then (N : ℂ) * (q₁.totient : ℂ) else 0 := by
  have hexpand :
      ∑ a : ZMod N, ZMod.ramanujanSum q₁ (a.val : ZMod q₁) *
          ZMod.ramanujanSum q₂ (a.val : ZMod q₂) =
        ∑ u₁ : (ZMod q₁)ˣ, ∑ u₂ : (ZMod q₂)ˣ,
          ∑ a : ZMod N,
            ZMod.stdAddChar
              (a * ((((N / q₁) * (u₁ : ZMod q₁).val : ℕ) : ZMod N) +
                (((N / q₂) * (u₂ : ZMod q₂).val : ℕ) : ZMod N))) := by
    calc
      ∑ a : ZMod N, ZMod.ramanujanSum q₁ (a.val : ZMod q₁) *
            ZMod.ramanujanSum q₂ (a.val : ZMod q₂)
          = ∑ a : ZMod N, ∑ u₁ : (ZMod q₁)ˣ, ∑ u₂ : (ZMod q₂)ˣ,
              ZMod.stdAddChar ((a.val : ZMod q₁) * (u₁ : ZMod q₁)) *
                ZMod.stdAddChar ((a.val : ZMod q₂) * (u₂ : ZMod q₂)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [ZMod.ramanujanSum_eq_sum_units, ZMod.ramanujanSum_eq_sum_units,
              Finset.sum_mul_sum]
      _ = ∑ a : ZMod N, ∑ u₁ : (ZMod q₁)ˣ, ∑ u₂ : (ZMod q₂)ˣ,
            ZMod.stdAddChar
              (a * ((((N / q₁) * (u₁ : ZMod q₁).val : ℕ) : ZMod N) +
                (((N / q₂) * (u₂ : ZMod q₂).val : ℕ) : ZMod N))) := by
            refine Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
            rw [stdAddChar_scale_of_dvd hq₁ a u₁, stdAddChar_scale_of_dvd hq₂ a u₂,
              ← AddChar.map_add_eq_mul, ← mul_add]
      _ = ∑ u₁ : (ZMod q₁)ˣ, ∑ u₂ : (ZMod q₂)ˣ,
            ∑ a : ZMod N,
              ZMod.stdAddChar
                (a * ((((N / q₁) * (u₁ : ZMod q₁).val : ℕ) : ZMod N) +
                  (((N / q₂) * (u₂ : ZMod q₂).val : ℕ) : ZMod N))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_comm
  rw [hexpand]
  by_cases hq : q₁ = q₂
  · subst hq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    calc
      ∑ u₁ : (ZMod q₁)ˣ, ∑ u₂ : (ZMod q₁)ˣ,
            ∑ a : ZMod N,
              ZMod.stdAddChar
                (a * ((((N / q₁) * (u₁ : ZMod q₁).val : ℕ) : ZMod N) +
                  (((N / q₁) * (u₂ : ZMod q₁).val : ℕ) : ZMod N)))
          = ∑ u₁ : (ZMod q₁)ˣ, ∑ u₂ : (ZMod q₁)ˣ, if u₂ = -u₁ then (N : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
            rw [sum_stdAddChar_mul_eq_ite]
            have hiff :
                (((N / q₁) * (u₁ : ZMod q₁).val : ℕ) : ZMod N) +
                    (((N / q₁) * (u₂ : ZMod q₁).val : ℕ) : ZMod N) = 0 ↔
                  u₂ = -u₁ := by
              rw [scaled_units_sum_zero_iff hq₁ hq₁ u₁ u₂]
              constructor
              · rintro ⟨_, hu⟩
                dsimp at hu
                rw [hu, neg_neg]
              · rintro rfl
                exact ⟨rfl, (neg_neg u₁).symm⟩
            by_cases hu : u₂ = -u₁
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hu) h,
                ite_eq_left_iff.mpr fun h ↦ absurd hu h]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hu,
                ite_eq_right_iff.mpr fun h ↦ absurd h hu]
      _ = ∑ _u₁ : (ZMod q₁)ˣ, (N : ℂ) := by
            refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
            simp
      _ = (N : ℂ) * (q₁.totient : ℂ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
              nsmul_eq_mul, mul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ ?_
    rw [sum_stdAddChar_mul_eq_ite]
    refine ite_eq_right_iff.mpr fun h0 ↦ ?_
    obtain ⟨heq, _⟩ := (scaled_units_sum_zero_iff hq₁ hq₂ u₁ u₂).mp h0
    exact absurd heq hq

/-- Carmichael's orthogonality relation for `PaperLib.Nat.ramanujanSum` over divisors
`q₁, q₂ ∣ N`. -/
theorem ramanujanSum_orthogonality_bridge {N q₁ q₂ : ℕ} [NeZero N]
    (hq₁ : q₁ ∣ N) (hq₂ : q₂ ∣ N) :
    ∑ a ∈ Finset.range N, PaperLib.Nat.ramanujanSum q₁ a * PaperLib.Nat.ramanujanSum q₂ a =
      if q₁ = q₂ then (N : ℤ) * (q₁.totient : ℤ) else 0 := by
  have : NeZero q₁ := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hq₁⟩
  have : NeZero q₂ := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hq₂⟩
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hreindex :
      ∑ a ∈ Finset.range N,
          (PaperLib.Nat.ramanujanSum q₁ a : ℂ) * (PaperLib.Nat.ramanujanSum q₂ a : ℂ) =
        ∑ a : ZMod N,
          ZMod.ramanujanSum q₁ (a.val : ZMod q₁) * ZMod.ramanujanSum q₂ (a.val : ZMod q₂) := by
    symm
    refine Finset.sum_bij (fun (a : ZMod N) _ ↦ a.val) ?_ ?_ ?_ ?_
    · exact fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a)
    · exact fun _ _ _ _ h ↦ ZMod.val_injective N h
    · intro i hi
      exact ⟨(i : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
    · intro a _
      rw [cast_natRamanujanSum_eq_zmodRamanujanSum, cast_natRamanujanSum_eq_zmodRamanujanSum]
  rw [hreindex, sum_zmodRamanujanSum_mul_eq_ite hq₁ hq₂]

/-- Carmichael's orthogonality relation transferred to `ArithmeticFunction.ramanujanSum`. -/
theorem sum_arithmeticFunction_ramanujanSum_mul_eq_ite {N q₁ q₂ : ℕ} [NeZero N]
    (hq₁ : q₁ ∣ N) (hq₂ : q₂ ∣ N) :
    ∑ a ∈ Finset.range N,
        ArithmeticFunction.ramanujanSum a q₁ * ArithmeticFunction.ramanujanSum a q₂ =
      if q₁ = q₂ then (N : ℤ) * (q₁.totient : ℤ) else 0 := by
  simpa only [← natRamanujanSum_eq_arithmeticFunction_ramanujanSum] using
    ramanujanSum_orthogonality_bridge hq₁ hq₂

/-- Squared `L²` norm of `PaperLib.Nat.ramanujanSum q` over a full period `0 ≤ a < q`. -/
theorem sum_natRamanujanSum_sq (q : ℕ) [NeZero q] :
    ∑ a ∈ Finset.range q, PaperLib.Nat.ramanujanSum q a ^ 2 = (q : ℤ) * (q.totient : ℤ) := by
  have h := ramanujanSum_orthogonality_bridge (N := q) dvd_rfl dvd_rfl
  simpa only [sq, ite_true] using h

/-- Cyclic self-convolution identity transferred from `ZMod.ramanujanSum` to
`PaperLib.Nat.ramanujanSum`. -/
theorem sum_natRamanujanSum_val_mul_sub (q : ℕ) [NeZero q] (k : ZMod q) :
    ∑ a : ZMod q, PaperLib.Nat.ramanujanSum q a.val * PaperLib.Nat.ramanujanSum q (k - a).val =
      (q : ℤ) * PaperLib.Nat.ramanujanSum q k.val := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hlhs :
      ∑ a : ZMod q, (PaperLib.Nat.ramanujanSum q a.val : ℂ) *
          (PaperLib.Nat.ramanujanSum q (k - a).val : ℂ) =
        ∑ a : ZMod q, ZMod.ramanujanSum q a * ZMod.ramanujanSum q (k - a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [cast_natRamanujanSum_eq_zmodRamanujanSum, cast_natRamanujanSum_eq_zmodRamanujanSum,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hlhs, ZMod.sum_ramanujanSum_mul_sub, cast_natRamanujanSum_eq_zmodRamanujanSum,
    ZMod.natCast_zmod_val]

/-- Cyclic self-convolution identity transferred to `ArithmeticFunction.ramanujanSum`. -/
theorem sum_arithmeticFunction_ramanujanSum_val_mul_sub (q : ℕ) [NeZero q] (k : ZMod q) :
    ∑ a : ZMod q, ArithmeticFunction.ramanujanSum a.val q *
        ArithmeticFunction.ramanujanSum (k - a).val q =
      (q : ℤ) * ArithmeticFunction.ramanujanSum k.val q := by
  simpa only [← natRamanujanSum_eq_arithmeticFunction_ramanujanSum] using
    sum_natRamanujanSum_val_mul_sub q k

end CarmichaelOrthogonality

/-! ### Section 3: Quadratic Gauss Sums ↔ Dirichlet-Character and Finite-Field Gauss Sums -/

section QuadraticGaussBridge

private lemma stdAddChar_isPrimitive_zmod_prime (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar (N := p)).IsPrimitive := by
  intro b hb h1
  have hval := DFunLike.congr_fun h1 b⁻¹
  simp only [AddChar.mulShift_apply, one_apply] at hval
  rw [mul_inv_cancel₀ hb] at hval
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne_one : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have h1_eq : ZMod.stdAddChar (1 : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ 1 := by
    rw [pow_one, ← Nat.cast_one, stdAddChar_natCast_eq_exp]
    simp
  rw [h1_eq] at hval
  have hdvd : p ∣ 1 :=
    (PaperLib.Complex.exp_two_pi_I_div_pow_eq_one_iff hp_pos 1).mp hval
  exact hp_ne_one (Nat.dvd_one.mp hdvd)

private lemma mulShift_stdAddChar_isPrimitive_zmod_prime {p : ℕ} [Fact p.Prime]
    {a : ZMod p} (ha : a ≠ 0) :
    (ZMod.stdAddChar.mulShift a).IsPrimitive := by
  intro b hb
  rw [AddChar.mulShift_mulShift]
  exact stdAddChar_isPrimitive_zmod_prime p (mul_ne_zero ha hb)

/-- For an odd prime `p`, the complex-valued Legendre character on `ZMod p` is a primitive
Dirichlet character modulo `p`. -/
theorem isPrimitive_quadraticChar_zmod_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    DirichletCharacter.IsPrimitive
      ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ p) := by
  set χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  rw [DirichletCharacter.isPrimitive_def]
  have hcond_dvd : χ.conductor ∣ p := DirichletCharacter.conductor_dvd_level χ
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hcond_dvd with h1 | hp_eq
  · exfalso
    have htriv : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
    have hrc : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hrc
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, MulChar.map_zero] at ha
      norm_num at ha
    have hval := DFunLike.congr_fun htriv a
    rw [MulChar.one_apply (IsUnit.mk0 a ha_ne)] at hval
    have hval' : χ a = (-1 : ℂ) := by
      simp [χ, ha]
    rw [hval'] at hval
    norm_num at hval
  · exact hp_eq

/-- For every prime `p`, the complex-valued Legendre character on `ZMod p` is quadratic. -/
theorem isQuadratic_quadraticChar_zmod_prime {p : ℕ} [Fact p.Prime] :
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) :
      DirichletCharacter ℂ p).IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one]
  ext x
  rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
  simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
  have hq := MulChar.isQuadratic_iff_sq_eq_one.mp (quadraticChar_isQuadratic (F := ZMod p))
  have hxq := DFunLike.congr_fun hq (x : ZMod p)
  rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit] at hxq
  exact_mod_cast hxq

/-- Bridges `GaussSum.genQuadGaussSum a 0 p` for `a ≢ 0 (mod p)` with the Dirichlet-character
Gauss sum of the complex Legendre character against `ZMod.stdAddChar.mulShift a`. -/
theorem genQuadGaussSum_eq_dirichletGaussSum_mulShift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    GaussSum.genQuadGaussSum a 0 (p : ℤ) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) :
        DirichletCharacter ℂ p) (ZMod.stdAddChar.mulShift (a : ZMod p)) := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hφ : (ZMod.stdAddChar.mulShift (a : ZMod p)).IsPrimitive :=
    mulShift_stdAddChar_isPrimitive_zmod_prime ha
  rw [GaussSum.genQuadGaussSum_natCast_eq_sum_zmod]
  have hsum :
      ∑ x : ZMod p, ZMod.stdAddChar ((a : ZMod p) * x ^ 2 + ((0 : ℤ) : ZMod p) * x) =
        ∑ x : ZMod p, (ZMod.stdAddChar.mulShift (a : ZMod p)) (x ^ 2) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [AddChar.mulShift_apply, mul_comm]
  rw [hsum]
  exact FiniteField.sum_addChar_sq_eq_gaussSum hrc hφ

/-- Bridges `GaussSum.genQuadGaussSum 1 0 p` for an odd prime `p` with the Dirichlet-character
Gauss sum of the complex Legendre character against `ZMod.stdAddChar`. -/
theorem quadraticGaussSum_eq_dirichletGaussSum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    GaussSum.genQuadGaussSum 1 0 (p : ℤ) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) :
        DirichletCharacter ℂ p) ZMod.stdAddChar := by
  have h1 : ((1 : ℤ) : ZMod p) ≠ 0 := by simp
  have h := genQuadGaussSum_eq_dirichletGaussSum_mulShift hp h1
  simpa using h

/-- Exact square of `GaussSum.genQuadGaussSum 1 0 p` for an odd prime `p`. -/
theorem genQuadGaussSum_sq_eq_quadraticChar_neg_one_mul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    GaussSum.genQuadGaussSum 1 0 (p : ℤ) ^ 2 =
      (quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ) := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  rw [quadraticGaussSum_eq_dirichletGaussSum hp,
    FiniteField.gaussSum_quadraticChar_sq hrc (stdAddChar_isPrimitive_zmod_prime p),
    ZMod.card]

/-- Squared norm of the quadratic Gauss sum over any finite field of odd characteristic against
any primitive complex additive character. -/
theorem finiteField_quadraticGaussSum_norm_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {φ : AddChar F ℂ} (hφ : φ.IsPrimitive) :
    ‖gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) φ‖ ^ 2 =
      (Fintype.card F : ℝ) := by
  have hsq := FiniteField.gaussSum_quadraticChar_sq hF hφ
  have hnorm_sq : ‖gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) φ‖ ^ 2 =
      ‖(quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ)‖ := by
    rw [← norm_pow, hsq]
  rw [hnorm_sq, norm_mul, Complex.norm_natCast]
  have hchi : quadraticChar F (-1) = 1 ∨ quadraticChar F (-1) = -1 := by
    have hq := MulChar.isQuadratic_iff_sq_eq_one.mp (quadraticChar_isQuadratic (F := F))
    have h1 := DFunLike.congr_fun hq (-1)
    rw [sq, MulChar.mul_apply, MulChar.one_apply isUnit_one.neg, ← sq] at h1
    exact sq_eq_one_iff.mp h1
  have hnorm_chi : ‖(quadraticChar F (-1) : ℂ)‖ = 1 := by
    rcases hchi with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rw [hnorm_chi, one_mul]

/-- Squared norm of the complete quadratic additive character sum `∑ x : F, φ (x ^ 2)` over any
finite field of odd characteristic against any primitive complex additive character. -/
theorem finiteField_sum_addChar_sq_norm_sq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {φ : AddChar F ℂ} (hφ : φ.IsPrimitive) :
    ‖∑ x : F, φ (x ^ 2)‖ ^ 2 = (Fintype.card F : ℝ) := by
  classical
  rw [FiniteField.sum_addChar_sq_eq_gaussSum hF hφ,
    finiteField_quadraticGaussSum_norm_sq hF hφ]

/-- Simultaneous norm-squared transfer for `GaussSum.genQuadGaussSum 1 0 p` and the complex
Legendre Dirichlet-character Gauss sum modulo an odd prime `p`. -/
theorem quadraticGaussSum_norm_sq_transfer {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ‖GaussSum.genQuadGaussSum 1 0 (p : ℤ)‖ ^ 2 = (p : ℝ) ∧
    ‖gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) :
      DirichletCharacter ℂ p) ZMod.stdAddChar‖ ^ 2 = (p : ℝ) := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hdir :
      ‖gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) :
        DirichletCharacter ℂ p) ZMod.stdAddChar‖ ^ 2 = (p : ℝ) := by
    simpa [ZMod.card] using
      finiteField_quadraticGaussSum_norm_sq hrc (stdAddChar_isPrimitive_zmod_prime p)
  refine ⟨?_, hdir⟩
  rw [quadraticGaussSum_eq_dirichletGaussSum hp, hdir]

end QuadraticGaussBridge

/-! ### Section 4: Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

/-- Composite-modulus Ramanujan sum witness at `q = 12`, `n = 2`, where `gcd(2, 12) = 2` is a
nontrivial divisor and all five representations evaluate to `2`. -/
theorem ramanujanSum_twelve_two_bridge :
    PaperLib.Nat.ramanujanSum 12 2 = 2 ∧
    ZMod.intRamanujanSum 12 2 = 2 ∧
    ArithmeticFunction.ramanujanSum 2 12 = 2 ∧
    PaperLib.Complex.ramanujanExpSum 12 2 = 2 ∧
    ZMod.ramanujanSum 12 (2 : ZMod 12) = 2 := by
  have hz : ZMod.ramanujanSum 12 (2 : ZMod 12) = 2 := ZMod.ramanujanSum_twelve_two
  have hnat : PaperLib.Nat.ramanujanSum 12 2 = 2 := by
    apply Int.cast_injective (α := ℂ)
    rw [cast_natRamanujanSum_eq_zmodRamanujanSum]
    simpa using hz
  refine ⟨hnat, ?_, ?_, ?_, hz⟩
  · have h := natRamanujanSum_eq_intRamanujanSum 12 2
    simpa [hnat] using h.symm
  · rw [← natRamanujanSum_eq_arithmeticFunction_ramanujanSum, hnat]
  · rw [ramanujanExpSum_eq_zmodRamanujanSum]
    simpa using hz

/-- Concrete Carmichael orthogonality witness at `N = 6`: off-diagonal `(q₁, q₂) = (2, 3)` vanishes
while diagonal `(q₁, q₂) = (3, 3)` equals `6 * φ(3) = 12`. -/
theorem ramanujanSum_orthogonality_six_witness :
    (∑ a ∈ Finset.range 6, PaperLib.Nat.ramanujanSum 2 a * PaperLib.Nat.ramanujanSum 3 a = 0) ∧
    (∑ a ∈ Finset.range 6,
      PaperLib.Nat.ramanujanSum 3 a * PaperLib.Nat.ramanujanSum 3 a = 12) := by
  have h26 : 2 ∣ 6 := by decide
  have h36 : 3 ∣ 6 := by decide
  have hoff := ramanujanSum_orthogonality_bridge (N := 6) h26 h36
  have hdiag := ramanujanSum_orthogonality_bridge (N := 6) h36 h36
  have htot : Nat.totient 3 = 2 := by decide
  refine ⟨?_, ?_⟩
  · simpa using hoff
  · simpa [htot] using hdiag

/-- Concrete odd-prime quadratic Gauss sum bridge witness at `p = 3` (`3 ≡ 3 mod 4`). -/
theorem quadraticGaussSum_prime_three_witness :
    GaussSum.genQuadGaussSum 1 0 3 =
      gaussSum ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ) :
        DirichletCharacter ℂ 3) ZMod.stdAddChar ∧
    GaussSum.genQuadGaussSum 1 0 3 ^ 2 = -3 ∧
    ‖GaussSum.genQuadGaussSum 1 0 3‖ ^ 2 = 3 := by
  have h3 : (3 : ℕ) ≠ 2 := by decide
  have hbridge := quadraticGaussSum_eq_dirichletGaussSum (p := 3) h3
  have hsq := genQuadGaussSum_sq_eq_quadraticChar_neg_one_mul (p := 3) h3
  have hnorm := (quadraticGaussSum_norm_sq_transfer (p := 3) h3).1
  have hchi : quadraticChar (ZMod 3) (-1) = -1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simpa using hbridge
  · simpa [hchi] using hsq
  · simpa using hnorm

/-- Concrete odd-prime quadratic Gauss sum bridge witness at `p = 5` (`5 ≡ 1 mod 4`). -/
theorem quadraticGaussSum_prime_five_witness :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    GaussSum.genQuadGaussSum 1 0 5 =
      gaussSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ) :
        DirichletCharacter ℂ 5) ZMod.stdAddChar ∧
    GaussSum.genQuadGaussSum 1 0 5 ^ 2 = 5 ∧
    ‖GaussSum.genQuadGaussSum 1 0 5‖ ^ 2 = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ℕ) ≠ 2 := by decide
  have hbridge := quadraticGaussSum_eq_dirichletGaussSum (p := 5) h5
  have hsq := genQuadGaussSum_sq_eq_quadraticChar_neg_one_mul (p := 5) h5
  have hnorm := (quadraticGaussSum_norm_sq_transfer (p := 5) h5).1
  have hchi : quadraticChar (ZMod 5) (-1) = 1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; exact h5), ZMod.card]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa using hbridge
  · simpa [hchi] using hsq
  · simpa using hnorm

end ConcreteWitnesses

end NumberTheory.ExpSumInterop
