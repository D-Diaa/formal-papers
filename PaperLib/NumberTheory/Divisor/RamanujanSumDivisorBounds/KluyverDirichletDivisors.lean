module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.ArithmeticFunction.WigertDivisor
import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Basic

/-!
# Ramanujan Sums, Kluyver–Hölder Evaluations, Dirichlet's Hyperbola Method, and Divisor Bounds

This module develops classical analytic and arithmetic identities for Ramanujan's trigonometric
sums and the divisor functions `σ₀` (divisor count `τ`) and `σ₁` (sum of divisors `σ`), all proved
under standard Lean axioms:

1. **Ramanujan's trigonometric sum** `ramanujanTrigSum q n`: real-integer-valuedness,
   multiplicativity in coprime moduli, and identification with unit-group sums.
2. **Kluyver's Möbius formula** (`kluyver_ramanujanSum_mobiusFormula`) and **Hölder's closed
   form** (`ramanujanTrigSum_eq_holder`), together with **Carmichael orthogonality**
   (`ramanujanTrigSum_carmichael_orthogonality`) and discrete convolution orthogonality
   (`sum_ramanujanTrigSum_mul_sub`), bundled in `ramanujanSum_orthogonality_holderEval`.
3. **Dirichlet's hyperbola method** (`sum_divisorCount_eq_hyperbola`) yielding explicit `O(√x)`
   and `O(x log x)` asymptotics for `∑_{n ≤ x} τ(n)` and `∑_{n ≤ x} σ(n)`
   (`abs_sum_divisorCount_sub_mainTerm_le`, `abs_sum_divisorSum_sub_mainTerm_le`, and
   `dirichletHyperbola_divisorAverage_eulerGamma`).
4. **Subpolynomial divisor bound** (`exists_divisorCount_le_rpow`): for every `ε > 0`, there is
   `C > 0` with `τ(n) ≤ C * n ^ ε` for all `n ≥ 1`.
5. **Concrete evaluations**: `ramanujanTrigSum_twelve_two`, `ramanujanTrigSum_twelve_four`,
   `sum_divisorCount_six`, and `sum_divisorSum_four`.
-/

public section

namespace PaperLib.NumberTheory.ChebyshevRamanujanRabin

open Finset

/-! ## Section 1: Ramanujan's Trigonometric Sum and Basic Properties -/

/-- Ramanujan's trigonometric sum `c_q(n) = ∑_{(a, q) = 1, 0 ≤ a < q} exp(2πi a n / q)`. -/
noncomputable def ramanujanTrigSum (q : ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (n : ℂ) / (q : ℂ)))

/-- Unfolding formula for `ramanujanTrigSum`. -/
theorem ramanujanTrigSum_def (q : ℕ) (n : ℤ) :
    ramanujanTrigSum q n =
      ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q),
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (n : ℂ) / (q : ℂ))) := by
  rfl

private theorem ramanujanTrigSum_eq_zmod (q : ℕ) [NeZero q] (n : ℤ) :
    ramanujanTrigSum q n = ZMod.ramanujanSum q (n : ZMod q) := by
  rw [ramanujanTrigSum_def, ZMod.ramanujanSum_eq_sum_coprime]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcast : ((n : ZMod q) * (a : ZMod q)) = (((n * (a : ℤ) : ℤ)) : ZMod q) := by
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The Ramanujan sum at modulus `0` vanishes. -/
@[simp]
theorem ramanujanTrigSum_zero_left (n : ℤ) : ramanujanTrigSum 0 n = 0 := by
  simp [ramanujanTrigSum_def]

/-- The Ramanujan sum at modulus `1` equals `1`. -/
@[simp]
theorem ramanujanTrigSum_one_left (n : ℤ) : ramanujanTrigSum 1 n = 1 := by
  have : NeZero (1 : ℕ) := inferInstance
  rw [ramanujanTrigSum_eq_zmod, ZMod.ramanujanSum_modOne]

/-- Evaluating `ramanujanTrigSum q 0` for positive `q` yields Euler's totient `φ(q)`. -/
theorem ramanujanTrigSum_zero_right {q : ℕ} (hq : 0 < q) :
    ramanujanTrigSum q 0 = (q.totient : ℂ) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [ramanujanTrigSum_eq_zmod, Int.cast_zero, ZMod.ramanujanSum_zero]

/-- Ramanujan's trigonometric sum is even in its second argument. -/
@[simp]
theorem ramanujanTrigSum_neg_right (q : ℕ) (n : ℤ) :
    ramanujanTrigSum q (-n) = ramanujanTrigSum q n := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have : NeZero q := ⟨hq.ne'⟩
    rw [ramanujanTrigSum_eq_zmod, ramanujanTrigSum_eq_zmod, Int.cast_neg, ZMod.ramanujanSum_neg]

/-- For nonzero modulus `q`, `ramanujanTrigSum q n` equals the sum over units `(ZMod q)ˣ`. -/
theorem ramanujanTrigSum_eq_sum_units (q : ℕ) [NeZero q] (n : ℤ) :
    ramanujanTrigSum q n =
      ∑ u : (ZMod q)ˣ,
        Complex.exp (2 * Real.pi * Complex.I * (((u : ZMod q).val : ℂ) * (n : ℂ) / (q : ℂ))) := by
  rw [ramanujanTrigSum_eq_zmod, ZMod.ramanujanSum_eq_sum_units]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcast :
      ((n : ZMod q) * (u : ZMod q)) = (((n * ((u : ZMod q).val : ℤ) : ℤ)) : ZMod q) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-! ## Section 2: Real-Integer-Valuedness and Multiplicativity -/

/-- Ramanujan's trigonometric sum is real-valued. -/
theorem ramanujanTrigSum_im_eq_zero (q : ℕ) (n : ℤ) :
    (ramanujanTrigSum q n).im = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have : NeZero q := ⟨hq.ne'⟩
    rw [ramanujanTrigSum_eq_zmod]
    exact ZMod.ramanujanSum_im (n : ZMod q)

/-- Ramanujan's trigonometric sum takes integer values. -/
theorem exists_int_eq_ramanujanTrigSum (q : ℕ) (n : ℤ) :
    ∃ k : ℤ, (k : ℂ) = ramanujanTrigSum q n := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨0, by simp⟩
  · have : NeZero q := ⟨hq.ne'⟩
    refine ⟨ZMod.intRamanujanSum q n, ?_⟩
    rw [ramanujanTrigSum_eq_zmod, ZMod.ramanujanSum_intCast_eq_intRamanujanSum]

/-- Multiplicativity of `ramanujanTrigSum` in coprime moduli. -/
theorem ramanujanTrigSum_mul_of_coprime {q₁ q₂ : ℕ} (hq : q₁.Coprime q₂) (n : ℤ) :
    ramanujanTrigSum (q₁ * q₂) n = ramanujanTrigSum q₁ n * ramanujanTrigSum q₂ n := by
  rcases Nat.eq_zero_or_pos q₁ with rfl | hq₁
  · simp
  rcases Nat.eq_zero_or_pos q₂ with rfl | hq₂
  · simp
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have : NeZero q₂ := ⟨hq₂.ne'⟩
  have : NeZero (q₁ * q₂) := ⟨(Nat.mul_pos hq₁ hq₂).ne'⟩
  rw [ramanujanTrigSum_eq_zmod, ramanujanTrigSum_eq_zmod, ramanujanTrigSum_eq_zmod]
  exact ZMod.ramanujanSum_mul_of_coprime hq n

/-! ## Section 3: Kluyver's Möbius Formula -/

/-- **Kluyver's formula**: for `q > 0` and `n : ℤ`,
`c_q(n) = ∑_{d ∣ gcd(n, q)} d * μ(q / d)`. -/
theorem kluyver_ramanujanSum_mobiusFormula {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ramanujanTrigSum q n =
      ∑ d ∈ (Int.gcd n q).divisors,
        ((d : ℤ) * ArithmeticFunction.moebius (q / d) : ℂ) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [ramanujanTrigSum_eq_zmod, ZMod.ramanujanSum_intCast_eq_intRamanujanSum,
    ZMod.intRamanujanSum_def]
  push_cast
  rfl

/-- Kluyver's formula specialized to nonnegative integers `n : ℕ`. -/
theorem kluyver_ramanujanSum_nat {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ramanujanTrigSum q n =
      ∑ d ∈ (Nat.gcd n q).divisors,
        ((d : ℤ) * ArithmeticFunction.moebius (q / d) : ℂ) := by
  simpa [Int.gcd_natCast_natCast] using kluyver_ramanujanSum_mobiusFormula hq (n : ℤ)

/-! ## Section 4: Hölder's Closed Form and Carmichael / Convolution Orthogonality -/

/-- **Hölder's formula**: for `q > 0` and `n : ℤ`,
`c_q(n) = φ(q) * μ(q / gcd(n, q)) / φ(q / gcd(n, q))`. -/
theorem ramanujanTrigSum_eq_holder {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ramanujanTrigSum q n =
      (q.totient : ℂ) * (ArithmeticFunction.moebius (q / Int.gcd n q) : ℂ) /
        ((q / Int.gcd n q).totient : ℂ) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [ramanujanTrigSum_eq_zmod, ZMod.ramanujanSum_intCast_eq_holder]
  set m : ℕ := q / Int.gcd n q
  have hdvd : m ∣ q := Nat.div_dvd_of_dvd (Int.ofNat_dvd.mp (Int.gcd_dvd_right (a := n) (b := q)))
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdvd hq
  have htot_dvd : m.totient ∣ q.totient := Nat.totient_dvd_of_dvd hdvd
  have htot_ne : (m.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hm_pos).ne'
  rw [Nat.cast_div htot_dvd htot_ne]
  ring

private theorem sum_range_exp_int_div {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ n ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (n : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (N : ℂ)))
  have hterm : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (n : ℂ) / (N : ℂ))) = ζ ^ n := by
    intro n
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with hdiv
  · rcases hdiv with ⟨m, rfl⟩
    have hζ : ζ = 1 := by
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have harg :
          2 * Real.pi * Complex.I * (((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      have harg' :
          2 * Real.pi * Complex.I * ((((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ)) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← mul_div_assoc, harg]
      rw [show ζ = Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) by
        dsimp [ζ]; rw [harg']]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have hkm : (k : ℂ) / (N : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc
          2 * Real.pi * Complex.I * ((k : ℂ) / (N : ℂ)) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
      have hkm' : (k : ℂ) = ((N : ℤ) * m : ℤ) := by
        push_cast
        rw [← hkm]
        field_simp [hN_ne]
      exact hdiv ⟨m, Int.cast_injective hkm'⟩
    have hζN : ζ ^ N = 1 := by
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [← Complex.exp_nat_mul]
      have harg :
          (N : ℂ) * (2 * Real.pi * Complex.I * ((k : ℂ) / (N : ℂ))) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [geom_sum_eq hζ_ne, hζN, sub_self, zero_div]

private theorem coprime_mul_eq_iff {q₁ q₂ N m₁ m₂ a₁ a₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hN : 0 < N)
    (hN₁ : N = q₁ * m₁) (hN₂ : N = q₂ * m₂)
    (ha₁ : a₁ < q₁) (hc₁ : Nat.Coprime a₁ q₁)
    (ha₂ : a₂ < q₂) (hc₂ : Nat.Coprime a₂ q₂) :
    ((N : ℤ) ∣ ((a₁ * m₁ : ℕ) : ℤ) - ((a₂ * m₂ : ℕ) : ℤ)) ↔ q₁ = q₂ ∧ a₁ = a₂ := by
  have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero fun h ↦ by
    simp [h] at hN₁
    omega
  have hlt₁ : a₁ * m₁ < N := by
    rw [hN₁]
    exact Nat.mul_lt_mul_of_pos_right ha₁ hm₁
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by
    simp [h] at hN₂
    omega
  have hlt₂ : a₂ * m₂ < N := by
    rw [hN₂]
    exact Nat.mul_lt_mul_of_pos_right ha₂ hm₂
  constructor
  · intro hdiv
    have heq_int : ((a₁ * m₁ : ℕ) : ℤ) = ((a₂ * m₂ : ℕ) : ℤ) := by
      rcases hdiv with ⟨t, ht⟩
      have hlt₁' : ((a₁ * m₁ : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast hlt₁
      have hlt₂' : ((a₂ * m₂ : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast hlt₂
      have ht0 : t = 0 := by nlinarith
      subst ht0
      linarith
    have heq : a₁ * m₁ = a₂ * m₂ := by exact_mod_cast heq_int
    have hcross : a₁ * q₂ = a₂ * q₁ := by
      have h1 : a₁ * m₁ * q₂ = a₂ * m₂ * q₂ := congrArg (· * q₂) heq
      have h2 : a₂ * m₂ * q₂ = a₂ * (q₁ * m₁) := by
        calc
          a₂ * m₂ * q₂ = a₂ * (q₂ * m₂) := by ring
          _ = a₂ * N := by rw [← hN₂]
          _ = a₂ * (q₁ * m₁) := by rw [hN₁]
      have h3 : a₁ * q₂ * m₁ = a₂ * q₁ * m₁ := by linarith
      exact Nat.eq_of_mul_eq_mul_right hm₁ h3
    have hdvd₁₂ : q₁ ∣ q₂ := by
      have hq1_dvd : q₁ ∣ a₁ * q₂ := ⟨a₂, by linarith⟩
      exact hc₁.symm.dvd_of_dvd_mul_left hq1_dvd
    have hdvd₂₁ : q₂ ∣ q₁ := by
      have hq2_dvd : q₂ ∣ a₂ * q₁ := ⟨a₁, by linarith⟩
      exact hc₂.symm.dvd_of_dvd_mul_left hq2_dvd
    have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hdvd₁₂ hdvd₂₁
    refine ⟨hq_eq, ?_⟩
    subst hq_eq
    exact Nat.eq_of_mul_eq_mul_right hq₁ hcross
  · rintro ⟨rfl, rfl⟩
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hq₁ (hN₁.symm.trans hN₂)
    subst hm_eq
    simp

/-- **Carmichael orthogonality**: for positive divisors `q₁, q₂ ∣ N`,
`∑_{n=0}^{N-1} c_{q₁}(n) c_{q₂}(n) = N φ(q₁)` if `q₁ = q₂` and `0` otherwise. -/
theorem ramanujanTrigSum_carmichael_orthogonality {q₁ q₂ N : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hN : 0 < N) (h₁ : q₁ ∣ N) (h₂ : q₂ ∣ N) :
    ∑ n ∈ Finset.range N, ramanujanTrigSum q₁ n * ramanujanTrigSum q₂ n =
      if q₁ = q₂ then (N : ℂ) * (q₁.totient : ℂ) else 0 := by
  rcases h₁ with ⟨m₁, hN₁⟩
  rcases h₂ with ⟨m₂, hN₂⟩
  have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hN₁; omega
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hN₂; omega
  set S₁ := (Finset.range q₁).filter (fun a ↦ Nat.Coprime a q₁)
  set S₂ := (Finset.range q₂).filter (fun a ↦ Nat.Coprime a q₂)
  have hrewrite :
      ∑ n ∈ Finset.range N, ramanujanTrigSum q₁ n * ramanujanTrigSum q₂ n =
        ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂,
          ∑ n ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I *
              (((((a₁ * m₁ : ℕ) : ℤ) - ((a₂ * m₂ : ℕ) : ℤ) : ℤ) : ℂ) * (n : ℂ) / (N : ℂ))) := by
    have hstep1 :
        ∑ n ∈ Finset.range N, ramanujanTrigSum q₁ n * ramanujanTrigSum q₂ n =
          ∑ n ∈ Finset.range N, ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂,
            Complex.exp (2 * Real.pi * Complex.I *
              (((((a₁ * m₁ : ℕ) : ℤ) - ((a₂ * m₂ : ℕ) : ℤ) : ℤ) : ℂ) *
                (n : ℂ) / (N : ℂ))) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← ramanujanTrigSum_neg_right q₂ n, ramanujanTrigSum_def, ramanujanTrigSum_def,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      have hq₁_ne : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq₁.ne'
      have hq₂_ne : (q₂ : ℂ) ≠ 0 := by exact_mod_cast hq₂.ne'
      have hm₁_ne : (m₁ : ℂ) ≠ 0 := by exact_mod_cast hm₁.ne'
      have hm₂_ne : (m₂ : ℂ) ≠ 0 := by exact_mod_cast hm₂.ne'
      have hN₁' : (N : ℂ) = (q₁ : ℂ) * (m₁ : ℂ) := by exact_mod_cast hN₁
      have hN₂' : (N : ℂ) = (q₂ : ℂ) * (m₂ : ℂ) := by exact_mod_cast hN₂
      have hf₁ : (a₁ : ℂ) * (n : ℂ) / (q₁ : ℂ) =
          (a₁ : ℂ) * (m₁ : ℂ) * (n : ℂ) / (N : ℂ) := by
        rw [hN₁']
        field_simp [hq₁_ne, hm₁_ne]
      have hf₂ : (a₂ : ℂ) * (-(n : ℂ)) / (q₂ : ℂ) =
          -((a₂ : ℂ) * (m₂ : ℂ) * (n : ℂ) / (N : ℂ)) := by
        rw [hN₂']
        field_simp [hq₂_ne, hm₂_ne]
      push_cast
      rw [hf₁, hf₂]
      ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
  rw [hrewrite]
  have hinner :
      ∀ a₁ ∈ S₁, ∀ a₂ ∈ S₂,
        ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I *
            (((((a₁ * m₁ : ℕ) : ℤ) - ((a₂ * m₂ : ℕ) : ℤ) : ℤ) : ℂ) * (n : ℂ) / (N : ℂ))) =
          if q₁ = q₂ ∧ a₁ = a₂ then (N : ℂ) else 0 := by
    intro a₁ ha₁ a₂ ha₂
    rw [sum_range_exp_int_div hN]
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    simp only [coprime_mul_eq_iff hq₁ hq₂ hN hN₁ hN₂ ha₁.1 ha₁.2 ha₂.1 ha₂.2]
  have hdouble :
      ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂,
          ∑ n ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I *
              (((((a₁ * m₁ : ℕ) : ℤ) - ((a₂ * m₂ : ℕ) : ℤ) : ℤ) : ℂ) * (n : ℂ) / (N : ℂ))) =
        ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂, if q₁ = q₂ ∧ a₁ = a₂ then (N : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    exact hinner a₁ ha₁ a₂ ha₂
  rw [hdouble]
  split_ifs with hq
  · subst hq
    have hsum :
        ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₁, (if a₁ = a₂ then (N : ℂ) else 0) =
          (S₁.card : ℂ) * (N : ℂ) := by
      have hrow : ∀ a₁ ∈ S₁, ∑ a₂ ∈ S₁, (if a₁ = a₂ then (N : ℂ) else 0) = (N : ℂ) := by
        intro a₁ ha₁
        simp [ha₁]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
    simp only [true_and]
    rw [hsum]
    have hcard : S₁.card = q₁.totient := by
      dsimp [S₁]
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp [Nat.coprime_comm]
    rw [hcard]
    ring
  · simp [hq]

/-- Discrete convolution orthogonality of Ramanujan's trigonometric sum modulo `q`. -/
theorem sum_ramanujanTrigSum_mul_sub {q : ℕ} (hq : 0 < q) (k : ℤ) :
    ∑ a ∈ Finset.range q, ramanujanTrigSum q a * ramanujanTrigSum q (k - a) =
      (q : ℂ) * ramanujanTrigSum q k := by
  have : NeZero q := ⟨hq.ne'⟩
  have hbridge : ∀ m : ℤ, ramanujanTrigSum q m = (ZMod.intRamanujanSum q m : ℂ) := fun m ↦ by
    rw [ramanujanTrigSum_eq_zmod, ZMod.ramanujanSum_intCast_eq_intRamanujanSum]
  simp_rw [hbridge]
  have hint := ZMod.sum_intRamanujanSum_mul_sub q k
  have hcast := congrArg (Int.cast (R := ℂ)) hint
  simpa using hcast

/-- Headline combination of Hölder's closed form and Carmichael orthogonality for
`ramanujanTrigSum`. -/
theorem ramanujanSum_orthogonality_holderEval :
    (∀ {q : ℕ}, 0 < q → ∀ n : ℤ,
      ramanujanTrigSum q n =
        (q.totient : ℂ) * (ArithmeticFunction.moebius (q / Int.gcd n q) : ℂ) /
          ((q / Int.gcd n q).totient : ℂ)) ∧
    (∀ {q₁ q₂ N : ℕ}, 0 < q₁ → 0 < q₂ → 0 < N → q₁ ∣ N → q₂ ∣ N →
      ∑ n ∈ Finset.range N, ramanujanTrigSum q₁ n * ramanujanTrigSum q₂ n =
        if q₁ = q₂ then (N : ℂ) * (q₁.totient : ℂ) else 0) :=
  ⟨fun hq n ↦ ramanujanTrigSum_eq_holder hq n,
    fun hq₁ hq₂ hN h₁ h₂ ↦ ramanujanTrigSum_carmichael_orthogonality hq₁ hq₂ hN h₁ h₂⟩

/-! ## Section 5: Dirichlet's Hyperbola Method and Divisor-Moment Asymptotics -/

private theorem sum_divisorCount_add_sqrt_sq (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.sigma 0 n) + (Nat.sqrt N) ^ 2 =
      2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (N / d) := by
  set s := Nat.sqrt N
  have hIcc_eq : Finset.Icc 1 N = Finset.Ioc 0 N := rfl
  have hIcc_s : Finset.Icc 1 s = Finset.Ioc 0 s := rfl
  have hsigma :
      ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.sigma 0 n =
        ((Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N).filter (fun x ↦ x.1 * x.2 ≤ N)).card := by
    have hmul :
        (ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) =
          ArithmeticFunction.sigma 0 := by
      conv_lhs => rhs; rw [← ArithmeticFunction.pow_zero_eq_zeta]
      exact ArithmeticFunction.zeta_mul_pow_eq_sigma
    rw [← hmul, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hx
    simp [ArithmeticFunction.zeta_apply, hx.1.1.1.ne', hx.1.2.1.ne']
  set S := (Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N).filter (fun x ↦ x.1 * x.2 ≤ N)
  set A := S.filter (fun x ↦ x.1 ≤ s)
  set B := S.filter (fun x ↦ x.2 ≤ s)
  have hAB_union : A ∪ B = S := by
    ext x
    simp only [Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h1 : x.1 ≤ s
      · exact Or.inl ⟨hx, h1⟩
      · refine Or.inr ⟨hx, ?_⟩
        by_contra h2
        have hgt1 : s + 1 ≤ x.1 := by omega
        have hgt2 : s + 1 ≤ x.2 := by omega
        have hmul_le : (s + 1) * (s + 1) ≤ x.1 * x.2 := Nat.mul_le_mul hgt1 hgt2
        have hleN : x.1 * x.2 ≤ N := (Finset.mem_filter.mp hx).2
        have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
        omega
  have hAB_inter : A ∩ B = Finset.Ioc 0 s ×ˢ Finset.Ioc 0 s := by
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨⟨ha0, _⟩, ⟨hb0, _⟩⟩, _⟩, ha⟩, ⟨_, hb⟩⟩
      exact ⟨⟨ha0, ha⟩, ⟨hb0, hb⟩⟩
    · rintro ⟨⟨ha0, ha⟩, ⟨hb0, hb⟩⟩
      have hsN : s ≤ N := Nat.sqrt_le_self N
      have habN : a * b ≤ N :=
        (Nat.mul_le_mul ha hb).trans (Nat.sqrt_le N)
      have hS : ((0 < a ∧ a ≤ N) ∧ 0 < b ∧ b ≤ N) ∧ a * b ≤ N :=
        ⟨⟨⟨ha0, ha.trans hsN⟩, ⟨hb0, hb.trans hsN⟩⟩, habN⟩
      exact ⟨⟨hS, ha⟩, ⟨hS, hb⟩⟩
  have hcard_inter : (A ∩ B).card = s ^ 2 := by
    rw [hAB_inter, Finset.card_product, Nat.card_Ioc, Nat.sub_zero, sq]
  have hcard_AB : A.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hx ⊢
      exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, by simpa [Nat.mul_comm] using hx.1.2⟩, hx.2⟩
    · intro x _ y _ hxy
      exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
    · intro y hy
      refine ⟨(y.2, y.1), ?_, Prod.ext rfl rfl⟩
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hy ⊢
      exact ⟨⟨⟨hy.1.1.2, hy.1.1.1⟩, by simpa [Nat.mul_comm] using hy.1.2⟩, hy.2⟩
  have hcard_A : A.card = ∑ d ∈ Finset.Ioc 0 s, (N / d) := by
    let emb : ((_ : ℕ) × ℕ) ↪ ℕ × ℕ :=
      ⟨fun p ↦ (p.1, p.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
        injection h with h1 h2
        subst h1; subst h2; rfl⟩
    have hA_eq : A = ((Finset.Ioc 0 s).sigma (fun d ↦ Finset.Ioc 0 (N / d))).map emb := by
      ext ⟨a, b⟩
      simp only [A, S, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_map,
        Finset.mem_sigma]
      constructor
      · rintro ⟨⟨⟨⟨ha0, _⟩, ⟨hb0, _⟩⟩, hab⟩, has⟩
        refine ⟨⟨a, b⟩, ⟨⟨ha0, has⟩, ⟨hb0, ?_⟩⟩, rfl⟩
        exact (Nat.le_div_iff_mul_le ha0).mpr (by simpa [Nat.mul_comm] using hab)
      · rintro ⟨⟨a', b'⟩, ⟨⟨ha0, has⟩, ⟨hb0, hbdiv⟩⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        have hab : a' * b' ≤ N := by
          simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha0).mp hbdiv
        have hsN : s ≤ N := Nat.sqrt_le_self N
        have hbN : b' ≤ N := (Nat.le_mul_of_pos_left b' ha0).trans hab
        exact ⟨⟨⟨⟨ha0, has.trans hsN⟩, ⟨hb0, hbN⟩⟩, hab⟩, has⟩
    rw [hA_eq, Finset.card_map, Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp
  have hpie := Finset.card_union_add_card_inter A B
  rw [hAB_union, hcard_inter, ← hcard_AB, hcard_A] at hpie
  rw [hIcc_eq, hIcc_s, hsigma]
  omega

/-- **Dirichlet's hyperbola identity**: for every `N : ℕ`,
`∑_{n=1}^N τ(n) = 2 ∑_{d=1}^{⌊√N⌋} ⌊N / d⌋ - ⌊√N⌋²`. -/
theorem sum_divisorCount_eq_hyperbola (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℤ)) =
      2 * (∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (N / d : ℤ)) - (Nat.sqrt N : ℤ) ^ 2 := by
  have hnat := sum_divisorCount_add_sqrt_sq N
  have hint := congrArg (Nat.cast (R := ℤ)) hnat
  push_cast at hint
  linarith

private theorem harmonic_eq_sum_Icc (m : ℕ) :
    (harmonic m : ℝ) = ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) := by
  induction m with
  | zero =>
    simp [harmonic_zero]
  | succ k ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, add_comm, one_div]

private theorem nat_div_floor_eq_floor_div {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    ⌊x⌋₊ / d = ⌊x / (d : ℝ)⌋₊ := by
  apply le_antisymm
  · rw [Nat.le_floor_iff (div_nonneg hx (Nat.cast_nonneg d))]
    have h1 : ((⌊x⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [le_div_iff₀ hd_pos]
    push_cast at h1
    linarith
  · rw [Nat.le_div_iff_mul_le hd, Nat.le_floor_iff hx]
    have h1 : (⌊x / (d : ℝ)⌋₊ : ℝ) ≤ x / (d : ℝ) :=
      Nat.floor_le (div_nonneg hx (Nat.cast_nonneg d))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h2 : (⌊x / (d : ℝ)⌋₊ : ℝ) * (d : ℝ) ≤ x := (le_div_iff₀ hd_pos).mp h1
    exact_mod_cast h2

/-- Explicit Dirichlet hyperbola asymptotic for the divisor-counting function:
for every `x ≥ 1`,
`|∑_{1 ≤ n ≤ x} τ(n) - (x log x + (2γ - 1) x)| ≤ 12 √x`. -/
theorem abs_sum_divisorCount_sub_mainTerm_le {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 0 n : ℝ)) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤
      12 * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊
  set m : ℕ := Nat.sqrt N
  have hN_ge : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hm_ge : 1 ≤ m := by
    have : 1 ≤ Nat.sqrt 1 := by norm_num
    exact this.trans (Nat.sqrt_le_sqrt hN_ge)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (Nat.cast_nonneg m) hx0]
    have h1 : ((m ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
    have h2 : (N : ℝ) ≤ x := Nat.floor_le hx0
    push_cast at h1
    linarith
  have hsqrt_lt_m1 : Real.sqrt x < (m : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have h1 : N < (m + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt N
    have h2 : N + 1 ≤ (m + 1) ^ 2 := h1
    have h3 : (N : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast h2
    have h4 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hsqrt_le_2m : Real.sqrt x ≤ 2 * (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hx_div_m : x / (m : ℝ) ≤ 2 * Real.sqrt x := by
    rw [div_le_iff₀ hm_pos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    nlinarith
  have hx_sub_msq : 0 ≤ x - (m : ℝ) ^ 2 ∧ x - (m : ℝ) ^ 2 ≤ 2 * Real.sqrt x := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    constructor
    · nlinarith
    · nlinarith
  have hhyp :
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℝ)) =
        2 * (∑ d ∈ Finset.Icc 1 m, ((N / d : ℕ) : ℝ)) - (m : ℝ) ^ 2 := by
    have hint := sum_divisorCount_eq_hyperbola N
    have hcast := congrArg (Int.cast (R := ℝ)) hint
    push_cast at hcast
    exact hcast
  set R : ℝ := ∑ d ∈ Finset.Icc 1 m, (x / (d : ℝ) - ((N / d : ℕ) : ℝ))
  have hR_bounds : 0 ≤ R ∧ R ≤ Real.sqrt x := by
    have hterm : ∀ d ∈ Finset.Icc 1 m,
        0 ≤ x / (d : ℝ) - ((N / d : ℕ) : ℝ) ∧ x / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 1 := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [nat_div_floor_eq_floor_div hx0 hd_pos]
      have hdiv_nonneg : 0 ≤ x / (d : ℝ) := div_nonneg hx0 (Nat.cast_nonneg d)
      constructor
      · linarith [Nat.floor_le hdiv_nonneg]
      · linarith [Nat.lt_floor_add_one (x / (d : ℝ))]
    constructor
    · exact Finset.sum_nonneg fun d hd ↦ (hterm d hd).1
    · calc
        R ≤ ∑ _d ∈ Finset.Icc 1 m, (1 : ℝ) :=
          Finset.sum_le_sum fun d hd ↦ (hterm d hd).2
        _ = (m : ℝ) := by simp
        _ ≤ Real.sqrt x := hm_le_sqrt
  have hsum_div :
      ∑ d ∈ Finset.Icc 1 m, ((N / d : ℕ) : ℝ) = x * (harmonic m : ℝ) - R := by
    rw [harmonic_eq_sum_Icc, Finset.mul_sum]
    dsimp [R]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx0]
    ring
  have hdecomp :
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℝ)) -
          (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x) =
        2 * x * (((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) -
          (Real.log (Real.sqrt x) - Real.log m)) - 2 * R + (x - (m : ℝ) ^ 2) := by
    rw [hhyp, hsum_div, hlog_x]
    ring
  have hA : 0 ≤ (harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant ∧
      (harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant ≤ 1 / (m : ℝ) := by
    have hlow := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
    have hhigh := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
    have hm_ne : m ≠ 0 := by omega
    rw [Real.eulerMascheroniSeq] at hlow
    rw [Real.eulerMascheroniSeq', ite_eq_right_iff.mpr fun h ↦ (hm_ne h).elim] at hhigh
    have hlog_diff : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      rw [← Real.log_div (by positivity) hm_pos.ne']
      have hstep := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < m + 1) hm_pos)
      have hsimp : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
        field_simp [hm_pos.ne']
        ring
      linarith
    constructor <;> linarith
  have hB : 0 ≤ Real.log (Real.sqrt x) - Real.log m ∧
      Real.log (Real.sqrt x) - Real.log m ≤ 1 / (m : ℝ) := by
    constructor
    · linarith [Real.log_le_log hm_pos hm_le_sqrt]
    · rw [← Real.log_div hsqrt_pos.ne' hm_pos.ne']
      have hstep := Real.log_le_sub_one_of_pos (div_pos hsqrt_pos hm_pos)
      have hle : Real.sqrt x / (m : ℝ) - 1 ≤ 1 / (m : ℝ) := by
        rw [div_sub_one hm_pos.ne', div_le_div_iff_of_pos_right hm_pos]
        linarith
      linarith
  have hAB :
      |((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) -
          (Real.log (Real.sqrt x) - Real.log m)| ≤ 1 / (m : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  rw [hdecomp]
  have htri1 := abs_add_le
    (2 * x * (((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) -
      (Real.log (Real.sqrt x) - Real.log m)) - 2 * R)
    (x - (m : ℝ) ^ 2)
  have htri2 := abs_sub
    (2 * x * (((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) -
      (Real.log (Real.sqrt x) - Real.log m)))
    (2 * R)
  have hterm1 :
      |2 * x * (((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) -
          (Real.log (Real.sqrt x) - Real.log m))| ≤ 4 * Real.sqrt x := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * x)]
    have h1 :
        2 * x * |((harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant) -
            (Real.log (Real.sqrt x) - Real.log m)| ≤ 2 * x * (1 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hAB (by linarith)
    have h2 : 2 * x * (1 / (m : ℝ)) = 2 * (x / (m : ℝ)) := by ring
    linarith
  have hterm2 : |2 * R| ≤ 2 * Real.sqrt x := by
    rw [abs_of_nonneg (by linarith [hR_bounds.1])]
    linarith [hR_bounds.2]
  have hterm3 : |x - (m : ℝ) ^ 2| ≤ 2 * Real.sqrt x := by
    rw [abs_of_nonneg hx_sub_msq.1]
    exact hx_sub_msq.2
  linarith

private theorem sum_Icc_nat_real (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

private theorem sum_divisorSum_eq_sum_tri (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 1 n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N,
        ((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 := by
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := rfl
  have hmul :
      (ArithmeticFunction.zeta * ArithmeticFunction.id : ArithmeticFunction ℕ) =
        ArithmeticFunction.sigma 1 := by
    rw [← ArithmeticFunction.pow_one_eq_id, ArithmeticFunction.zeta_mul_pow_eq_sigma]
  have hnat :
      ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.sigma 1 n =
        ∑ d ∈ Finset.Ioc 0 N, ∑ m ∈ Finset.Ioc 0 (N / d), m := by
    rw [← hmul, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Finset.mem_Ioc.mp hd).1.ne'
    simp [ArithmeticFunction.zeta_apply, hd0]
  rw [hIcc]
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact sum_Icc_nat_real (N / d)

private theorem zeta_two_tail_le {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ∧
      Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  have hsum : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hshift :
      HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2)
        (Real.pi ^ 2 / 6 - ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) :=
    (hasSum_nat_add_iff' (N + 1)).mpr hsum
  have hrange_eq :
      ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 := by
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : 0 ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    simp
  rw [hrange_eq] at hshift
  have htele_sum :
      HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ))
        (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ n : ℕ,
          ∑ k ∈ Finset.range n,
            ((1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ)) =
            1 / (N : ℝ) - 1 / ((n + N : ℕ) : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      simp_rw [hpart]
      have htend :
          Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + N : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have hnat_tend :
            Filter.Tendsto (fun n : ℕ ↦ ((n + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
          exact_mod_cast Nat.le_add_right n N
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnat_tend
      simpa using tendsto_const_nhds.sub htend
    · intro k
      have hk1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by
        have : 0 < k + N := by omega
        exact_mod_cast this
      have hle : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (k + N)
      have hinv : (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((k + N : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hk1 hle
      linarith
  have hle_term : ∀ k : ℕ,
      (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 ≤
        (1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) := by
    intro k
    have ha : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by
      have : 0 < k + N := by omega
      exact_mod_cast this
    have hb : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
    have hcast_eq : ((k + (N + 1) : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast_eq]
    have hdiff :
        (1 : ℝ) / ((k + N : ℕ) : ℝ) - (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) =
          1 / (((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ)) := by
      field_simp [ha.ne', hb.ne']
      push_cast
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
    rw [sq]
    have hle : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (k + N)
    exact mul_le_mul_of_nonneg_right hle hb.le
  constructor
  · exact hshift.nonneg fun k ↦ by positivity
  · exact hasSum_le hle_term hshift htele_sum

/-- Explicit asymptotic for the sum-of-divisors function:
for every `x ≥ 2`,
`|∑_{1 ≤ n ≤ x} σ(n) - (π² / 12) x²| ≤ 4 x log x`. -/
theorem abs_sum_divisorSum_sub_mainTerm_le {x : ℝ} (hx : 2 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 n : ℝ)) -
        (Real.pi ^ 2 / 12) * x ^ 2| ≤
      4 * x * Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  set N : ℕ := ⌊x⌋₊
  have hN_ge2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [sum_divisorSum_eq_sum_tri]
  have hterm_bound : ∀ d ∈ Finset.Icc 1 N,
      |((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - (x / (d : ℝ)) ^ 2 / 2| ≤
        (x / (d : ℝ)) / 2 := by
    intro d hd
    have hd_mem := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := hd_mem.1
    have hd_pos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hd_le_x : (d : ℝ) ≤ x := (by exact_mod_cast hd_mem.2 : (d : ℝ) ≤ (N : ℝ)).trans hN_le_x
    set t : ℝ := x / (d : ℝ)
    have ht1 : 1 ≤ t := (one_le_div hd_pos').mpr hd_le_x
    rw [nat_div_floor_eq_floor_div hx0 hd_pos]
    set q : ℝ := (⌊t⌋₊ : ℝ)
    set r : ℝ := t - q
    have hr0 : 0 ≤ r := by
      dsimp [r, q]
      linarith [Nat.floor_le (by linarith : 0 ≤ t)]
    have hr1 : r ≤ 1 := by
      dsimp [r, q]
      linarith [Nat.lt_floor_add_one t]
    have hq_eq : q = t - r := by dsimp [r]; ring
    rw [hq_eq, abs_le]
    constructor <;> nlinarith
  have hmain_split :
      (∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) -
          (Real.pi ^ 2 / 12) * x ^ 2 =
        (∑ d ∈ Finset.Icc 1 N,
            (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - (x / (d : ℝ)) ^ 2 / 2)) -
          (x ^ 2 / 2) * (Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2) := by
    rw [Finset.sum_sub_distrib]
    have hsum_sq :
        ∑ d ∈ Finset.Icc 1 N, (x / (d : ℝ)) ^ 2 / 2 =
          (x ^ 2 / 2) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [hsum_sq]
    ring
  rw [hmain_split]
  have hpart1 :
      |∑ d ∈ Finset.Icc 1 N,
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - (x / (d : ℝ)) ^ 2 / 2)| ≤
        (x / 2) * (harmonic N : ℝ) := by
    calc
      |∑ d ∈ Finset.Icc 1 N,
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - (x / (d : ℝ)) ^ 2 / 2)|
        ≤ ∑ d ∈ Finset.Icc 1 N,
            |((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - (x / (d : ℝ)) ^ 2 / 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (x / (d : ℝ)) / 2 :=
          Finset.sum_le_sum hterm_bound
      _ = (x / 2) * (harmonic N : ℝ) := by
          rw [harmonic_eq_sum_Icc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          ring
  have htail := zeta_two_tail_le hN_ge1
  have hpart2 :
      |(x ^ 2 / 2) * (Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2)| ≤ x := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) htail.1)]
    have h1 : (x ^ 2 / 2) * (Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤
        (x ^ 2 / 2) * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left htail.2 (by positivity)
    have h2 : (x ^ 2 / 2) * (1 / (N : ℝ)) ≤ x := by
      have hinv : 1 / (N : ℝ) ≤ 2 / x := by
        rw [div_le_div_iff₀ hN_pos (by linarith)]
        linarith
      calc
        (x ^ 2 / 2) * (1 / (N : ℝ)) ≤ (x ^ 2 / 2) * (2 / x) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = x := by
          have hx_ne : x ≠ 0 := by linarith
          field_simp [hx_ne]
    linarith
  have hharm : (harmonic N : ℝ) ≤ Real.log x + 1 := by
    have hanti : Real.eulerMascheroniSeq' N ≤ Real.eulerMascheroniSeq' 1 :=
      Real.strictAnti_eulerMascheroniSeq'.antitone hN_ge1
    have hN_ne : N ≠ 0 := by omega
    rw [Real.eulerMascheroniSeq', ite_eq_right_iff.mpr fun h ↦ (hN_ne h).elim,
      Real.eulerMascheroniSeq'_one] at hanti
    have hlog_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le_x
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log x := by
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hle : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have htri := abs_sub
    (∑ d ∈ Finset.Icc 1 N,
      (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - (x / (d : ℝ)) ^ 2 / 2))
    ((x ^ 2 / 2) * (Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2))
  nlinarith

/-- Headline Dirichlet hyperbola theorem combining the explicit `O(√x)` divisor-count asymptotic
and the explicit `O(x log x)` sum-of-divisors asymptotic. -/
theorem dirichletHyperbola_divisorAverage_eulerGamma :
    (∀ {x : ℝ}, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 0 n : ℝ)) -
          (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤
        12 * Real.sqrt x) ∧
    (∀ {x : ℝ}, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 n : ℝ)) -
          (Real.pi ^ 2 / 12) * x ^ 2| ≤
        4 * x * Real.log x) :=
  ⟨fun hx ↦ abs_sum_divisorCount_sub_mainTerm_le hx,
    fun hx ↦ abs_sum_divisorSum_sub_mainTerm_le hx⟩

/-! ## Section 6: Subpolynomial Divisor Bound and Concrete Non-Vacuity Evaluations -/

/-- **Subpolynomial divisor bound**: for every `ε > 0`, there exists `C > 0` such that
`τ(n) ≤ C * n ^ ε` for all `n ≥ 1`. -/
theorem exists_divisorCount_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set ζ : ℝ := Real.log 2 + 1
  have hζ : Real.log 2 < ζ := by dsimp [ζ]; linarith
  rcases Nat.exists_card_divisors_le_wigertWeight hζ with ⟨C₁, hC₁, hwig⟩
  have htend := Real.tendsto_wigertWeight_div_rpow ζ hε
  have hev : ∀ᶠ t : ℝ in Filter.atTop, Real.wigertWeight ζ t / t ^ ε ≤ 1 := by
    have hmem : Set.Iic (1 : ℝ) ∈ nhds (0 : ℝ) := Iic_mem_nhds (by norm_num)
    exact htend.eventually hmem
  rcases Filter.eventually_atTop.mp hev with ⟨T₀, hT₀⟩
  set N₀ : ℕ := max 3 ⌈max T₀ 0⌉₊
  refine ⟨max C₁ (N₀ : ℝ), lt_of_lt_of_le hC₁ (le_max_left _ _), fun n hn ↦ ?_⟩
  rw [ArithmeticFunction.sigma_zero_apply]
  by_cases hbig : N₀ ≤ n
  · have hn3 : 3 ≤ n := (le_max_left 3 _).trans hbig
    have hnT : T₀ ≤ (n : ℝ) := by
      have h1 : T₀ ≤ max T₀ 0 := le_max_left _ _
      have h2 : max T₀ 0 ≤ (⌈max T₀ 0⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈max T₀ 0⌉₊ : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right 3 _
      have h4 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
      linarith
    have hdiv_le : Real.wigertWeight ζ (n : ℝ) / (n : ℝ) ^ ε ≤ 1 := hT₀ (n : ℝ) hnT
    have hrpow_pos : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos (by exact_mod_cast hn) ε
    have hwig_le : Real.wigertWeight ζ (n : ℝ) ≤ (n : ℝ) ^ ε :=
      (div_le_one hrpow_pos).mp hdiv_le
    calc
      (n.divisors.card : ℝ) ≤ C₁ * Real.wigertWeight ζ (n : ℝ) := hwig n hn3
      _ ≤ C₁ * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hwig_le hC₁.le
      _ ≤ max C₁ (N₀ : ℝ) * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le
  · have hlt : n < N₀ := not_le.mp hbig
    have hcard_le : n.divisors.card ≤ n := by
      have hsub : n.divisors ⊆ Finset.Icc 1 n := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), Nat.le_of_dvd (by omega) hd.1⟩
      simpa using Finset.card_le_card hsub
    have hcard_le_N₀ : (n.divisors.card : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast hcard_le.trans hlt.le
    have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hn) hε.le
    have hC_pos : 0 ≤ max C₁ (N₀ : ℝ) := le_trans hC₁.le (le_max_left _ _)
    calc
      (n.divisors.card : ℝ) ≤ (N₀ : ℝ) := hcard_le_N₀
      _ ≤ max C₁ (N₀ : ℝ) := le_max_right _ _
      _ = max C₁ (N₀ : ℝ) * 1 := (mul_one _).symm
      _ ≤ max C₁ (N₀ : ℝ) * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left h1_le_rpow hC_pos

/-- Concrete non-vacuity evaluation `c_{12}(2) = 2`. -/
theorem ramanujanTrigSum_twelve_two : ramanujanTrigSum 12 2 = 2 := by
  simpa using (ramanujanTrigSum_eq_zmod 12 2).trans ZMod.ramanujanSum_twelve_two

/-- Concrete non-vacuity evaluation `c_{12}(4) = -2`. -/
theorem ramanujanTrigSum_twelve_four : ramanujanTrigSum 12 4 = -2 := by
  simpa using (ramanujanTrigSum_eq_zmod 12 4).trans ZMod.ramanujanSum_twelve_four

/-- Concrete non-vacuity evaluation `∑_{n=1}^6 τ(n) = 14`. -/
theorem sum_divisorCount_six :
    ∑ n ∈ Finset.Icc 1 6, ArithmeticFunction.sigma 0 n = 14 := by
  decide

/-- Concrete non-vacuity evaluation `∑_{n=1}^4 σ(n) = 15`. -/
theorem sum_divisorSum_four :
    ∑ n ∈ Finset.Icc 1 4, ArithmeticFunction.sigma 1 n = 15 := by
  decide

end PaperLib.NumberTheory.ChebyshevRamanujanRabin
