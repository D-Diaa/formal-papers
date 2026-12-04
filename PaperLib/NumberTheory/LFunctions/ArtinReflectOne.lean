module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pierre Colmez's Artin Logarithmic-Derivative Distribution and Zero-One Reflection

This module develops the functional-equation reflection between $s = 0$ and $s = 1$ for the
logarithmic derivatives of odd Dirichlet and Artin $L$-functions, Pierre Colmez's linear
distribution $Z(a, s)$ on Galois class functions, and explicit two-sided bounds on the Faltings
height of abelian varieties with complex multiplication:

1. **Odd Dirichlet characters and primitivity**: `IsOddDirichletChar`, `IsEvenDirichletChar`,
   `conjDirichletChar`, `IsPrimitiveMod`, `neg_one_eq_one_of_le_two`,
   `isPrimitive_of_prime_of_ne_one`, orthogonality, and conductor lower bound $f_\chi \ge 3$.
2. **Archimedean gamma derivatives**: `oddGammaFactor`, `oddArchimedeanConst`,
   `oddArchimedeanShift`, and exact complex derivatives at $s = 0, 1$.
3. **Zero-one functional-equation reflection**: `completedOddArtin`, `OddArtinPair`,
   `HasOddFunctionalEq`, `rootNumber_ne_zero_of_isPrimitive`, Stark's Lemma 3, and unconditional
   reflection (`dirichletOddArtinPair`, `dirichlet_logDeriv_reflect_zero_one`).
4. **Colmez distribution and CM Faltings height**: `colmezWeightedMap`, `AbelianCMArtinFamily`,
   `cmFaltingsHeight`, `cmMainHeight`, `quadCMHeight`, two-sided bounds, and large-conductor
   positivity, together with explicit examples modulo $3, 4, 5$ and sharpness counterexamples.

## References

- P. Colmez (1993), *Périodes des variétés abéliennes à multiplication complexe*,
  *Ann. of Math.* (2) **138**, 625-683, Section 0 and Theorems 0.2-0.3.
- H. M. Stark (1974), *Some effective cases of the Brauer-Siegel theorem*,
  *Invent. Math.* **23**, 135-152, Lemma 3 and Theorem 1.
-/

@[expose] public section

open scoped BigOperators

namespace NumberTheory.LFunctions.ArtinReflectOne

scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Section 1: Odd Dirichlet characters, conjugation, conductor bounds, and orthogonality -/

/-- A complex multiplicative character modulo `q` is **odd** if it maps `-1` to `-1`
(definitionally equal to `DirichletCharacter.Odd χ`). -/
def IsOddDirichletChar {q : ℕ} (χ : MulChar (ZMod q) ℂ) : Prop := χ (-1 : ZMod q) = -1

/-- Definitional characterization of `IsOddDirichletChar`. -/
@[scoped simp] theorem isOddDirichletChar_iff {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    IsOddDirichletChar χ ↔ χ (-1 : ZMod q) = -1 := Iff.rfl

/-- A complex multiplicative character modulo `q` is **even** if it maps `-1` to `1`
(definitionally equal to `DirichletCharacter.Even χ`). -/
def IsEvenDirichletChar {q : ℕ} (χ : MulChar (ZMod q) ℂ) : Prop := χ (-1 : ZMod q) = 1

/-- Definitional characterization of `IsEvenDirichletChar`. -/
@[scoped simp] theorem isEvenDirichletChar_iff {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    IsEvenDirichletChar χ ↔ χ (-1 : ZMod q) = 1 := Iff.rfl

/-- Equivalence of `IsOddDirichletChar` and `IsEvenDirichletChar` with Mathlib parity predicates. -/
theorem isOdd_and_isEven_iff_mathlib {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    (IsOddDirichletChar χ ↔ DirichletCharacter.Odd χ) ∧
      (IsEvenDirichletChar χ ↔ DirichletCharacter.Even χ) := ⟨Iff.rfl, Iff.rfl⟩

/-- Every complex Dirichlet character modulo `q` is either even or odd. -/
theorem isEvenDirichletChar_or_isOddDirichletChar {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    IsEvenDirichletChar χ ∨ IsOddDirichletChar χ := by
  rw [isEvenDirichletChar_iff, isOddDirichletChar_iff, ← sq_eq_one_iff, ← map_pow]
  rw [show (-1 : ZMod q) ^ 2 = 1 by ring, map_one]

/-- Mutual exclusion between `IsEvenDirichletChar` and `IsOddDirichletChar`. -/
theorem not_isEven_and_isOdd_dirichletChar {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    ¬ (IsEvenDirichletChar χ ∧ IsOddDirichletChar χ) := by
  rintro ⟨he, ho⟩
  rw [isOddDirichletChar_iff, he] at ho
  norm_num at ho

/-- Every odd complex Dirichlet character is nonprincipal (`χ ≠ 1`). -/
theorem ne_one_of_isOddDirichletChar {q : ℕ} {χ : MulChar (ZMod q) ℂ}
    (hodd : IsOddDirichletChar χ) : χ ≠ 1 := fun h1 ↦ by
  have hval : χ (-1 : ZMod q) = 1 := by
    rw [h1]
    exact MulChar.one_apply isUnit_neg_one
  rw [hodd] at hval
  norm_num at hval

/-- An odd Dirichlet character negates values under additive negation in `ZMod q`. -/
theorem apply_neg_of_isOddDirichletChar {q : ℕ} {χ : MulChar (ZMod q) ℂ}
    (hodd : IsOddDirichletChar χ) (a : ZMod q) : χ (-a) = -χ a := by
  rw [show (-a : ZMod q) = (-1 : ZMod q) * a by ring, map_mul, hodd, neg_one_mul]

/-- Opposite residue classes cancel pairwise under any odd Dirichlet character. -/
theorem add_apply_neg_eq_zero_of_isOddDirichletChar {q : ℕ} {χ : MulChar (ZMod q) ℂ}
    (hodd : IsOddDirichletChar χ) (a : ZMod q) : χ a + χ (-a) = 0 := by
  rw [apply_neg_of_isOddDirichletChar hodd a, add_neg_cancel]

/-- Complete character orthogonality sum `∑ a : ZMod q, χ a = 0` for any odd character `χ`. -/
theorem sum_eq_zero_of_isOddDirichletChar {q : ℕ} [NeZero q] {χ : MulChar (ZMod q) ℂ}
    (hodd : IsOddDirichletChar χ) : ∑ a : ZMod q, χ a = 0 :=
  MulChar.sum_eq_zero_of_ne_one (ne_one_of_isOddDirichletChar hodd)

/-- For any positive modulus `q ≤ 2`, `-1` coincides with `1` in `ZMod q`. -/
theorem neg_one_eq_one_of_le_two {q : ℕ} [NeZero q] (hq : q ≤ 2) : (-1 : ZMod q) = 1 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hdvd : q ∣ 2 := by
    rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  have hzero : ((2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff 2 q).mpr hdvd
  have htwo : (-1 : ZMod q) + 1 + 1 = 1 := by ring
  have h11 : (1 : ZMod q) + 1 = ((2 : ℕ) : ZMod q) := by norm_num
  rw [add_assoc, h11, hzero, add_zero] at htwo
  exact htwo

/-- Every odd Dirichlet character modulo a positive integer `q` forces `3 ≤ q`. -/
theorem three_le_of_isOddDirichletChar {q : ℕ} [NeZero q] {χ : MulChar (ZMod q) ℂ}
    (hodd : IsOddDirichletChar χ) : 3 ≤ q := by
  by_contra hlt
  have hval : χ (-1 : ZMod q) = 1 := by
    rw [neg_one_eq_one_of_le_two (by omega), map_one]
  rw [hodd] at hval
  norm_num at hval

/-- Positivity of `Real.log q` for the modulus of any odd Dirichlet character (`q ≠ 0`). -/
theorem log_modulus_pos_of_isOddDirichletChar {q : ℕ} [NeZero q] {χ : MulChar (ZMod q) ℂ}
    (hodd : IsOddDirichletChar χ) : 0 < Real.log (q : ℝ) := by
  have h3 : 3 ≤ q := three_le_of_isOddDirichletChar hodd
  exact Real.log_pos (by exact_mod_cast (by omega : 1 < q))

/-- Complex conjugate Dirichlet character `χ̄(a) = conj(χ(a))` defined via `starRingEnd ℂ`. -/
def conjDirichletChar {q : ℕ} (χ : MulChar (ZMod q) ℂ) : MulChar (ZMod q) ℂ :=
  χ.ringHomComp (starRingEnd ℂ)

/-- Pointwise evaluation of `conjDirichletChar` as complex conjugation. -/
@[scoped simp] theorem conjDirichletChar_apply {q : ℕ} (χ : MulChar (ZMod q) ℂ) (a : ZMod q) :
    conjDirichletChar χ a = starRingEnd ℂ (χ a) := rfl

/-- Complex conjugation on `MulChar (ZMod q) ℂ` is an exact involution. -/
@[scoped simp] theorem conjDirichletChar_involutive {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    conjDirichletChar (conjDirichletChar χ) = χ := by
  ext u
  simp

/-- Complex conjugation fixes the principal character `1 : MulChar (ZMod q) ℂ`. -/
@[scoped simp] theorem conjDirichletChar_one {q : ℕ} :
    conjDirichletChar (1 : MulChar (ZMod q) ℂ) = 1 := by
  ext u
  simp

/-- Complex conjugation distributes over character multiplication. -/
theorem conjDirichletChar_mul {q : ℕ} (χ₁ χ₂ : MulChar (ZMod q) ℂ) :
    conjDirichletChar (χ₁ * χ₂) = conjDirichletChar χ₁ * conjDirichletChar χ₂ := by
  ext u
  simp

/-- For any modulus `q : ℕ`, `conjDirichletChar χ * χ = 1` in `MulChar (ZMod q) ℂ`. -/
theorem conjDirichletChar_mul_self {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    conjDirichletChar χ * χ = 1 := by
  ext u
  obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
  have hpow_z : (χ u) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hn, Units.val_one, map_one]
  have hnorm_pow : ‖χ u‖ ^ n = 1 := by rw [← norm_pow, hpow_z, norm_one]
  have hnorm : ‖χ u‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn_pos.ne').mp hnorm_pow
  rw [MulChar.mul_apply, conjDirichletChar_apply, MulChar.one_apply u.isUnit]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

private theorem conjDirichletChar_eq_inv {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    conjDirichletChar χ = χ⁻¹ :=
  eq_inv_of_mul_eq_one_left (conjDirichletChar_mul_self χ)

/-- Character conjugation preserves oddness (`IsOddDirichletChar`). -/
@[scoped simp]
theorem isOddDirichletChar_conjDirichletChar_iff {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    IsOddDirichletChar (conjDirichletChar χ) ↔ IsOddDirichletChar χ :=
  ⟨fun h ↦ by simpa [isOddDirichletChar_iff] using congrArg (starRingEnd ℂ) h,
    fun h ↦ by simpa [isOddDirichletChar_iff] using congrArg (starRingEnd ℂ) h⟩

/-- Character conjugation preserves evenness (`IsEvenDirichletChar`). -/
@[scoped simp]
theorem isEvenDirichletChar_conjDirichletChar_iff {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    IsEvenDirichletChar (conjDirichletChar χ) ↔ IsEvenDirichletChar χ :=
  ⟨fun h ↦ by simpa [isEvenDirichletChar_iff] using congrArg (starRingEnd ℂ) h,
    fun h ↦ by simpa [isEvenDirichletChar_iff] using congrArg (starRingEnd ℂ) h⟩

/-- Character conjugation preserves nonprincipality (`χ ≠ 1`). -/
theorem ne_one_conjDirichletChar_iff {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    conjDirichletChar χ ≠ 1 ↔ χ ≠ 1 :=
  ⟨fun h h1 ↦ h (by rw [h1, conjDirichletChar_one]),
    fun h hc ↦ h (by rw [← conjDirichletChar_involutive χ, hc, conjDirichletChar_one])⟩

private theorem changeLevel_apply_unit {d q : ℕ} (hd : d ∣ q) (ψ : MulChar (ZMod d) ℂ)
    (u : (ZMod q)ˣ) :
    DirichletCharacter.changeLevel hd ψ (u : ZMod q) =
      ψ (ZMod.castHom hd (ZMod d) (u : ZMod q)) := by
  simp [DirichletCharacter.changeLevel, ZMod.unitsMap]

/-- Every odd Dirichlet character modulo `q` (`[NeZero q]`) has conductor at least `3`. -/
theorem three_le_conductor_of_isOddDirichletChar {q : ℕ} [NeZero q]
    {χ : MulChar (ZMod q) ℂ} (hodd : IsOddDirichletChar χ) :
    3 ≤ DirichletCharacter.conductor χ := by
  have hdvd : DirichletCharacter.conductor χ ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hc_ne : DirichletCharacter.conductor χ ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd
    exact NeZero.ne q hdvd
  let _instNeC : NeZero (DirichletCharacter.conductor χ) := ⟨hc_ne⟩
  have hprim_odd : IsOddDirichletChar (DirichletCharacter.primitiveCharacter χ) := by
    rw [isOddDirichletChar_iff]
    have heq := DFunLike.congr_fun (DirichletCharacter.changeLevel_primitiveCharacter χ) (-1)
    have hcl := changeLevel_apply_unit hdvd (DirichletCharacter.primitiveCharacter χ) (-1)
    simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hcl
    rw [← hcl, heq]
    exact hodd
  exact three_le_of_isOddDirichletChar hprim_odd

/-- Every nonprincipal Dirichlet character modulo a prime `p` is primitive. -/
theorem isPrimitive_of_prime_of_ne_one {p : ℕ} (hp : Nat.Prime p)
    {χ : MulChar (ZMod p) ℂ} (hne : χ ≠ 1) : DirichletCharacter.IsPrimitive χ := by
  let _instNeP : NeZero p := ⟨hp.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd (DirichletCharacter.conductor χ)
    (DirichletCharacter.conductor_dvd_level χ) with h1 | hp_eq
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hne
  · exact hp_eq

/-- A Dirichlet character modulo `q ≥ 3` is **primitive at modulus `q`** if `3 ≤ q` and `χ`
does not factor through `DirichletCharacter.changeLevel` from any proper divisor `d ∣ q`.
Unlike `DirichletCharacter.IsPrimitive`, this excludes the trivial modulus `q = 1`. -/
def IsPrimitiveMod {q : ℕ} (χ : MulChar (ZMod q) ℂ) : Prop :=
  3 ≤ q ∧ ∀ d : ℕ, (hd : d ∣ q) → d < q →
    ¬ ∃ ψ : MulChar (ZMod d) ℂ, DirichletCharacter.changeLevel hd ψ = χ

/-- Every `IsPrimitiveMod` character modulo `q` (`[NeZero q]`) satisfies `IsPrimitive`. -/
theorem isPrimitive_of_isPrimitiveMod {q : ℕ} [NeZero q] {χ : MulChar (ZMod q) ℂ}
    (h : IsPrimitiveMod χ) : DirichletCharacter.IsPrimitive χ := by
  rcases h with ⟨_, hno⟩
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : DirichletCharacter.conductor χ ∣ q := DirichletCharacter.conductor_dvd_level χ
  rcases lt_or_eq_of_le (Nat.le_of_dvd (NeZero.pos q) hdvd) with hlt | heq
  · exfalso
    exact hno (DirichletCharacter.conductor χ) hdvd hlt
      ⟨DirichletCharacter.primitiveCharacter χ,
        DirichletCharacter.changeLevel_primitiveCharacter χ⟩
  · exact heq

/-- Any odd character modulo `q ≥ 3` whose proper divisors are all `≤ 2` satisfies `IsPrimitiveMod`.
-/
theorem isPrimitiveMod_of_isOdd_of_proper_div_le_two {q : ℕ} [NeZero q]
    {χ : MulChar (ZMod q) ℂ} (hodd : IsOddDirichletChar χ)
    (hdiv : ∀ d : ℕ, d ∣ q → d < q → d ≤ 2) : IsPrimitiveMod χ := by
  refine ⟨three_le_of_isOddDirichletChar hodd, fun d hd hlt ⟨ψ, hψ⟩ ↦ ?_⟩
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, zero_dvd_iff] at hd
    exact NeZero.ne q hd
  let _instNeD : NeZero d := ⟨hd_ne⟩
  have hval := DFunLike.congr_fun hψ (-1 : ZMod q)
  have hcl := changeLevel_apply_unit hd ψ (-1)
  simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hcl
  rw [hcl, neg_one_eq_one_of_le_two (hdiv d hd hlt), map_one, hodd] at hval
  norm_num at hval

private theorem changeLevel_conjDirichletChar {d q : ℕ} (hd : d ∣ q) (ψ : MulChar (ZMod d) ℂ) :
    DirichletCharacter.changeLevel hd (conjDirichletChar ψ) =
      conjDirichletChar (DirichletCharacter.changeLevel hd ψ) := by
  ext u
  simp [DirichletCharacter.changeLevel]

/-- Character conjugation preserves `IsPrimitiveMod`. -/
theorem isPrimitiveMod_conjDirichletChar_iff {q : ℕ} (χ : MulChar (ZMod q) ℂ) :
    IsPrimitiveMod (conjDirichletChar χ) ↔ IsPrimitiveMod χ := by
  constructor
  · rintro ⟨hq3, hno⟩
    refine ⟨hq3, fun d hd hlt ⟨ψ, hψ⟩ ↦ hno d hd hlt ⟨conjDirichletChar ψ, ?_⟩⟩
    rw [changeLevel_conjDirichletChar, hψ]
  · rintro ⟨hq3, hno⟩
    refine ⟨hq3, fun d hd hlt ⟨ψ, hψ⟩ ↦ hno d hd hlt ⟨conjDirichletChar ψ, ?_⟩⟩
    rw [changeLevel_conjDirichletChar, hψ, conjDirichletChar_involutive]

/-! ### Section 2: Odd archimedean gamma factor, digamma special values, and shift constants -/

/-- The odd real-place archimedean gamma factor `γ_odd(s) = Γ_ℝ(s + 1)`. -/
noncomputable def oddGammaFactor (s : ℂ) : ℂ := Complex.Gammaℝ (s + 1)

/-- Logarithmic derivative `-log π / 2 - γ_Euler / 2 - log 2` of `oddGammaFactor` at `s = 0`. -/
noncomputable def oddArchimedeanLogDerivZero : ℝ :=
  -(Real.log Real.pi / 2 + Real.eulerMascheroniConstant / 2 + Real.log 2)

/-- Logarithmic derivative `-log π / 2 - γ_Euler / 2` of `oddGammaFactor` at `s = 1`. -/
noncomputable def oddArchimedeanLogDerivOne : ℝ :=
  -(Real.log Real.pi / 2 + Real.eulerMascheroniConstant / 2)

/-- Combined odd archimedean constant `log (2 * π) + γ_Euler` in `s = 0 ↔ s = 1` reflection. -/
noncomputable def oddArchimedeanConst : ℝ :=
  Real.log (2 * Real.pi) + Real.eulerMascheroniConstant

/-- Difference shift `γ_Euler - log (2 * π)` pairing Euler's constant against `log (2 * π)`. -/
noncomputable def oddArchimedeanShift : ℝ :=
  Real.eulerMascheroniConstant - Real.log (2 * Real.pi)

/-- Normalization `oddGammaFactor 0 = 1` at `s = 0`. -/
@[scoped simp] theorem oddGammaFactor_zero : oddGammaFactor 0 = 1 := by
  rw [oddGammaFactor, zero_add, Complex.Gammaℝ_def, show (1 : ℂ) / 2 = 1 / 2 from rfl,
    Complex.Gamma_one_half_eq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
  rw [show (-1 : ℂ) / 2 + 1 / 2 = 0 by ring, Complex.cpow_zero]

/-- Multiplicative evaluation `oddGammaFactor 1 * π = 1` at `s = 1`. -/
theorem oddGammaFactor_one_mul_pi : oddGammaFactor 1 * (Real.pi : ℂ) = 1 := by
  rw [oddGammaFactor, Complex.Gammaℝ_def, show ((1 : ℂ) + 1) / 2 = 1 by ring,
    show -((1 : ℂ) + 1) / 2 = -1 by ring, Complex.Gamma_one, mul_one]
  nth_rw 2 [← Complex.cpow_one (Real.pi : ℂ)]
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
  simp

/-- Nonvanishing of `oddGammaFactor` at both reflection endpoints `s = 0` and `s = 1`. -/
theorem oddGammaFactor_zero_and_one_ne_zero : oddGammaFactor 0 ≠ 0 ∧ oddGammaFactor 1 ≠ 0 := by
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [oddGammaFactor_zero]
    exact one_ne_zero
  · have hm := oddGammaFactor_one_mul_pi
    rw [h0, zero_mul] at hm
    exact zero_ne_one hm

/-- Nonvanishing of `oddGammaFactor s` throughout the open half-plane `-1 < s.re`. -/
theorem oddGammaFactor_ne_zero_of_gt_neg_one {s : ℂ} (hs : -1 < s.re) : oddGammaFactor s ≠ 0 := by
  rw [oddGammaFactor]
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  rw [Complex.add_re, Complex.one_re]
  linarith

/-- Sum of the `s = 0` and `s = 1` archimedean logarithmic derivatives equals
`-oddArchimedeanConst = -(log (2 * π) + γ_Euler)`. -/
theorem oddArchimedeanLogDerivZero_add_one :
    oddArchimedeanLogDerivZero + oddArchimedeanLogDerivOne = -oddArchimedeanConst := by
  rw [oddArchimedeanLogDerivZero, oddArchimedeanLogDerivOne, oddArchimedeanConst]
  rw [Real.log_mul two_ne_zero Real.pi_pos.ne']
  ring

/-- Duplication gap `oddArchimedeanLogDerivZero - oddArchimedeanLogDerivOne = -log 2`. -/
theorem oddArchimedeanLogDerivZero_sub_one :
    oddArchimedeanLogDerivZero - oddArchimedeanLogDerivOne = -Real.log 2 := by
  rw [oddArchimedeanLogDerivZero, oddArchimedeanLogDerivOne]
  ring

/-- Sum and difference identities connecting `oddArchimedeanConst` and `oddArchimedeanShift`. -/
theorem oddArchimedeanConst_shift_identities :
    oddArchimedeanConst + oddArchimedeanShift = 2 * Real.eulerMascheroniConstant ∧
      oddArchimedeanConst - oddArchimedeanShift = 2 * Real.log (2 * Real.pi) := by
  rw [oddArchimedeanConst, oddArchimedeanShift]
  exact ⟨by ring, by ring⟩

/-- Strict two-sided numerical bounds `2 < oddArchimedeanConst < 3`. -/
theorem oddArchimedeanConst_bounds : 2 < oddArchimedeanConst ∧ oddArchimedeanConst < 3 := by
  rw [oddArchimedeanConst]
  refine ⟨?_, ?_⟩
  · have hpi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h27 : Real.exp 1 ^ 3 < 27 := by
      have hc := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
      linarith
    have h36 : (36 : ℝ) < (2 * Real.pi) ^ 2 := by nlinarith
    have hexp3 : Real.exp 3 < (2 * Real.pi) ^ 2 := by
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hexp_half : Real.exp (3 / 2) < 2 * Real.pi := by
      have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      nlinarith [Real.exp_pos (3 / 2)]
    have hlog : (3 : ℝ) / 2 < Real.log (2 * Real.pi) := by
      rw [← Real.log_exp (3 / 2)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_half
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  · have hexp_lb : (8 : ℝ) / 3 ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum
      norm_num at hsum
      exact hsum
    have hpi_ub : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hcube : (2 * Real.pi) ^ 3 < 512 := by
      have hc := pow_lt_pow_left₀ hpi_ub hpi_pos.le (by norm_num : 3 ≠ 0)
      linarith
    have hpow : (2 * Real.pi) ^ 3 < Real.exp 7 := by
      have he7 : Real.exp 7 = Real.exp 1 ^ 7 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hmono : ((8 : ℝ) / 3) ^ 7 ≤ Real.exp 1 ^ 7 :=
        pow_le_pow_left₀ (by norm_num) hexp_lb 7
      have h83 : (512 : ℝ) < ((8 : ℝ) / 3) ^ 7 := by norm_num
      linarith
    have hexp_lt : 2 * Real.pi < Real.exp (7 / 3) := by
      by_contra hge
      push Not at hge
      have hc := pow_le_pow_left₀ (Real.exp_pos _).le hge 3
      have he7 : Real.exp (7 / 3) ^ 3 = Real.exp 7 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      linarith
    have hlog : Real.log (2 * Real.pi) < 7 / 3 := by
      rw [← Real.log_exp (7 / 3)]
      exact Real.log_lt_log hpi_pos hexp_lt
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]

/-- Positivity of `oddArchimedeanConst` and negativity of `oddArchimedeanShift`. -/
theorem oddArchimedeanConst_pos_and_shift_neg :
    0 < oddArchimedeanConst ∧ oddArchimedeanShift < 0 := by
  have hgt := oddArchimedeanConst_bounds.1
  have hid := oddArchimedeanConst_shift_identities
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  exact ⟨lt_trans zero_lt_two hgt, by linarith⟩

/-- Exact complex derivative of `oddGammaFactor` at `s = 0` from `hasDerivAt_Gamma_one_half`. -/
theorem hasDerivAt_oddGammaFactor_zero :
    HasDerivAt oddGammaFactor (oddArchimedeanLogDerivZero : ℂ) 0 := by
  unfold oddGammaFactor
  simp_rw [Complex.Gammaℝ_def]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hg1 : HasDerivAt (fun s : ℂ ↦ -(s + 1) / 2) (-1 / 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).add_const 1).neg).div_const 2
  have hf1 := hg1.const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi_ne)
  have hg2 : HasDerivAt (fun s : ℂ ↦ (s + 1) / 2) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).add_const 1).div_const 2
  have hhalf : ((0 : ℂ) + 1) / 2 = 1 / 2 := by ring
  have hgam_half := Complex.hasDerivAt_Gamma_one_half
  rw [← hhalf] at hgam_half
  have hf2 : HasDerivAt (fun s : ℂ ↦ Complex.Gamma ((s + 1) / 2))
      ((-↑(Real.sqrt Real.pi) *
        (↑Real.eulerMascheroniConstant + 2 * Complex.log 2)) * (1 / 2)) 0 := by
    simpa [Function.comp_def] using hgam_half.comp (0 : ℂ) hg2
  refine (hf1.mul hf2).congr_deriv ?_
  rw [hhalf, Complex.Gamma_one_half_eq]
  have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    simp
  have hneghalf : -((0 : ℂ) + 1) / 2 = -(1 / 2 : ℂ) := by ring
  have hcancel : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hpi_ne]
    simp
  have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  rw [hneghalf, hsqrt, (Complex.ofReal_log Real.pi_pos.le).symm, hlog2, oddArchimedeanLogDerivZero]
  push_cast
  linear_combination (-(Real.log Real.pi : ℂ) / 2 -
    (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log 2 : ℂ)) * hcancel

/-- Exact complex derivative of `oddGammaFactor` at `s = 1` from `hasDerivAt_Gamma_one`. -/
theorem hasDerivAt_oddGammaFactor_one :
    HasDerivAt oddGammaFactor (oddGammaFactor 1 * (oddArchimedeanLogDerivOne : ℂ)) 1 := by
  have hval1 : oddGammaFactor 1 = (Real.pi : ℂ) ^ (-((1 : ℂ) + 1) / 2) := by
    rw [oddGammaFactor, Complex.Gammaℝ_def, show ((1 : ℂ) + 1) / 2 = 1 by ring,
      Complex.Gamma_one, mul_one]
  rw [hval1]
  unfold oddGammaFactor
  simp_rw [Complex.Gammaℝ_def]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hg1 : HasDerivAt (fun s : ℂ ↦ -(s + 1) / 2) (-1 / 2) 1 := by
    simpa using (((hasDerivAt_id (1 : ℂ)).add_const 1).neg).div_const 2
  have hf1 := hg1.const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi_ne)
  have hg2 : HasDerivAt (fun s : ℂ ↦ (s + 1) / 2) (1 / 2) 1 := by
    simpa using ((hasDerivAt_id (1 : ℂ)).add_const 1).div_const 2
  have hone : ((1 : ℂ) + 1) / 2 = 1 := by ring
  have hgam_one := Complex.hasDerivAt_Gamma_one
  rw [← hone] at hgam_one
  have hf2 : HasDerivAt (fun s : ℂ ↦ Complex.Gamma ((s + 1) / 2))
      ((-↑Real.eulerMascheroniConstant) * (1 / 2)) 1 := by
    simpa [Function.comp_def] using hgam_one.comp (1 : ℂ) hg2
  refine (hf1.mul hf2).congr_deriv ?_
  rw [hone, Complex.Gamma_one, (Complex.ofReal_log Real.pi_pos.le).symm, oddArchimedeanLogDerivOne]
  push_cast
  ring

/-- Complex derivative of `s ↦ oddGammaFactor s ^ d` at `s = 0` for any degree `d : ℕ`. -/
theorem hasDerivAt_oddGammaFactor_pow_zero (d : ℕ) :
    HasDerivAt (fun s : ℂ ↦ oddGammaFactor s ^ d)
      ((d : ℂ) * (oddArchimedeanLogDerivZero : ℂ)) 0 := by
  refine (hasDerivAt_oddGammaFactor_zero.pow d).congr_deriv ?_
  rw [oddGammaFactor_zero, one_pow, mul_one]

/-- Complex derivative of `s ↦ oddGammaFactor s ^ d` at `s = 1` for any degree `d : ℕ`. -/
theorem hasDerivAt_oddGammaFactor_pow_one (d : ℕ) :
    HasDerivAt (fun s : ℂ ↦ oddGammaFactor s ^ d)
      (oddGammaFactor 1 ^ d * ((d : ℂ) * (oddArchimedeanLogDerivOne : ℂ))) 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hasDerivAt_const]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    refine (hasDerivAt_oddGammaFactor_one.pow (k + 1)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-! ### Section 3: Completed odd Artin pairs and functional-equation differentiation -/

/-- Completed odd Artin function `f^(s / 2) * γ_odd(s)^d * L(s)` of degree `d` and conductor `f`. -/
noncomputable def completedOddArtin (d f : ℕ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((f : ℝ) : ℂ) ^ (s / 2) * oddGammaFactor s ^ d * L s

/-- At `s = 0`, `completedOddArtin d f L 0 = L 0` because `f^0 = 1` and `γ_odd(0)^d = 1`. -/
@[scoped simp]
theorem completedOddArtin_zero (d f : ℕ) (L : ℂ → ℂ) : completedOddArtin d f L 0 = L 0 := by
  simp [completedOddArtin]

/-- Complex derivative of `completedOddArtin d f L` at `s = 0` for `1 ≤ f`. -/
theorem hasDerivAt_completedOddArtin_zero {d f : ℕ} (hf : 1 ≤ f) {L : ℂ → ℂ} {L' : ℂ}
    (hL : HasDerivAt L L' 0) :
    HasDerivAt (completedOddArtin d f L)
      ((L 0) *
        (((Real.log (f : ℝ) / 2 : ℝ) : ℂ) + (d : ℂ) * (oddArchimedeanLogDerivZero : ℂ)) + L')
      0 := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hf_ne : ((f : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
  have hc := ((hasDerivAt_id' (0 : ℂ)).div_const 2).const_cpow (c := ((f : ℝ) : ℂ)) (Or.inl hf_ne)
  refine ((hc.mul (hasDerivAt_oddGammaFactor_pow_zero d)).mul hL).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [(Complex.ofReal_log hf_pos.le).symm, oddGammaFactor_zero, one_pow]
  simp only [zero_div, Complex.cpow_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Complex derivative of `completedOddArtin d f L` at `s = 1` for `1 ≤ f`. -/
theorem hasDerivAt_completedOddArtin_one {d f : ℕ} (hf : 1 ≤ f) {L : ℂ → ℂ} {L' : ℂ}
    (hL : HasDerivAt L L' 1) :
    HasDerivAt (completedOddArtin d f L)
      (((f : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * oddGammaFactor 1 ^ d *
        (L 1 * (((Real.log (f : ℝ) / 2 : ℝ) : ℂ) + (d : ℂ) * (oddArchimedeanLogDerivOne : ℂ)) +
          L'))
      1 := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hf_ne : ((f : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
  have hc := ((hasDerivAt_id' (1 : ℂ)).div_const 2).const_cpow (c := ((f : ℝ) : ℂ)) (Or.inl hf_ne)
  refine ((hc.mul (hasDerivAt_oddGammaFactor_pow_one d)).mul hL).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [(Complex.ofReal_log hf_pos.le).symm]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Paired odd Artin analytic record carrying degree `d`, conductor `f`, root number `W`, and
uncompleted complex `L`-functions `seriesZero` (near `s = 0`) and `seriesOne` (near `s = 1`). -/
@[ext]
structure OddArtinPair where
  /-- Number `d` of odd real archimedean gamma factors (`d ≥ 1`). -/
  degree : ℕ
  /-- Arithmetic Artin conductor `f` (`f ≥ 3`). -/
  conductor : ℕ
  /-- Root number `W` in the completed functional equation. -/
  rootNumber : ℂ
  /-- Uncompleted `L`-series `L(s, ρ)` on the `s = 0` side. -/
  seriesZero : ℂ → ℂ
  /-- Contragredient uncompleted `L`-series `L(s, ρ̌)` on the `s = 1` side. -/
  seriesOne : ℂ → ℂ

/-- Extensionality criterion for `OddArtinPair`. -/
theorem ext_oddArtinPair {P Q : OddArtinPair} (hd : P.degree = Q.degree)
    (hf : P.conductor = Q.conductor) (hw : P.rootNumber = Q.rootNumber)
    (h0 : P.seriesZero = Q.seriesZero) (h1 : P.seriesOne = Q.seriesOne) : P = Q := by
  cases P
  cases Q
  subst hd hf hw h0 h1
  rfl

/-- Bundled analytic functional-equation predicate for an `OddArtinPair`: requires `1 ≤ P.degree`,
`3 ≤ P.conductor`, nonvanishing `P.seriesZero 0 ≠ 0`, differentiability of `P.seriesZero` at `0`
and `P.seriesOne` at `1`, and the completed functional equation on `-1 < s.re < 2`. -/
def HasOddFunctionalEq (P : OddArtinPair) : Prop :=
  1 ≤ P.degree ∧ 3 ≤ P.conductor ∧ P.seriesZero 0 ≠ 0 ∧
    DifferentiableAt ℂ P.seriesZero 0 ∧ DifferentiableAt ℂ P.seriesOne 1 ∧
    ∀ s : ℂ, -1 < s.re → s.re < 2 →
      completedOddArtin P.degree P.conductor P.seriesZero s =
        P.rootNumber * completedOddArtin P.degree P.conductor P.seriesOne (1 - s)

/-- Under `HasOddFunctionalEq P`, both `P.rootNumber` and `P.seriesOne 1` are nonzero. -/
theorem rootNumber_and_seriesOne_ne_zero {P : OddArtinPair}
    (hP : HasOddFunctionalEq P) : P.rootNumber ≠ 0 ∧ P.seriesOne 1 ≠ 0 := by
  rcases hP with ⟨_, _, h0, _, _, hfe⟩
  have heq0 := hfe 0 (by norm_num) (by norm_num)
  rw [completedOddArtin_zero, sub_zero, completedOddArtin] at heq0
  refine ⟨fun hw0 ↦ h0 ?_, fun h1 ↦ h0 ?_⟩
  · rw [hw0, zero_mul] at heq0
    exact heq0
  · rw [h1, mul_zero, mul_zero] at heq0
    exact heq0

/-- Division-free multiplicative reflection identity relating `deriv P.seriesZero 0` and
`deriv P.seriesOne 1` for any `OddArtinPair` satisfying `HasOddFunctionalEq`. -/
theorem oddArtinPair_deriv_reflect_mul {P : OddArtinPair} (hP : HasOddFunctionalEq P) :
    (deriv P.seriesZero 0 + (P.seriesZero 0) * ((Real.log (P.conductor : ℝ) : ℂ) / 2)) *
        P.seriesOne 1 =
      -((P.seriesZero 0) *
        (deriv P.seriesOne 1 + P.seriesOne 1 * ((Real.log (P.conductor : ℝ) : ℂ) / 2) -
          P.seriesOne 1 * (P.degree : ℂ) * (oddArchimedeanConst : ℂ))) := by
  have hw_ne : P.rootNumber ≠ 0 := (rootNumber_and_seriesOne_ne_zero hP).1
  rcases hP with ⟨_, hf3, _, hd0, hd1, hfe⟩
  have hf1 : 1 ≤ P.conductor := by omega
  have hf_pos : (0 : ℝ) < (P.conductor : ℝ) := by exact_mod_cast (by omega : 0 < P.conductor)
  have hf_ne : ((P.conductor : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
  have hcpow_ne : ((P.conductor : ℝ) : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hf_ne)
  have hgam_ne : oddGammaFactor 1 ^ P.degree ≠ 0 :=
    pow_ne_zero _ oddGammaFactor_zero_and_one_ne_zero.2
  set K := P.rootNumber * (((P.conductor : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * oddGammaFactor 1 ^ P.degree)
  have hscale_ne : K ≠ 0 := mul_ne_zero hw_ne (mul_ne_zero hcpow_ne hgam_ne)
  have hK : P.seriesZero 0 = K * P.seriesOne 1 := by
    have h := hfe 0 (by norm_num) (by norm_num)
    rw [completedOddArtin_zero, sub_zero, completedOddArtin] at h
    dsimp [K]
    linear_combination h
  have hopen : IsOpen {s : ℂ | -1 < s.re ∧ s.re < 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (fun s : ℂ ↦ P.rootNumber * completedOddArtin P.degree P.conductor P.seriesOne (1 - s))
      =ᶠ[nhds 0] completedOddArtin P.degree P.conductor P.seriesZero := by
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s.re < 2})]
      with s hs
    exact (hfe s hs.1 hs.2).symm
  have hlhs := hasDerivAt_completedOddArtin_zero (d := P.degree) hf1 hd0.hasDerivAt
  have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have hr1 := hasDerivAt_completedOddArtin_one (d := P.degree) hf1 hd1.hasDerivAt
  have h10 : (1 : ℂ) - 0 = 1 := sub_zero 1
  rw [← h10] at hr1
  have hcomp : HasDerivAt
      (fun s : ℂ ↦ P.rootNumber * completedOddArtin P.degree P.conductor P.seriesOne (1 - s))
      (P.rootNumber * ((((P.conductor : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * oddGammaFactor 1 ^ P.degree *
        (P.seriesOne 1 * (((Real.log (P.conductor : ℝ) / 2 : ℝ) : ℂ) +
          (P.degree : ℂ) * (oddArchimedeanLogDerivOne : ℂ)) + deriv P.seriesOne 1)) * (-1))) 0 := by
    have hc := (hr1.comp (0 : ℂ) hsub).const_mul P.rootNumber
    rw [h10] at hc
    simpa [Function.comp_def] using hc
  have hderiv_eq := (hlhs.congr_of_eventuallyEq hev).unique hcomp
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at hderiv_eq
  have hd_zero : deriv P.seriesZero 0 +
      (P.seriesZero 0) * ((Real.log (P.conductor : ℝ) : ℂ) / 2 +
        (P.degree : ℂ) * (oddArchimedeanLogDerivZero : ℂ)) +
      K * (deriv P.seriesOne 1 + P.seriesOne 1 *
        ((Real.log (P.conductor : ℝ) : ℂ) / 2 +
          (P.degree : ℂ) * (oddArchimedeanLogDerivOne : ℂ))) = 0 := by
    dsimp [K]
    linear_combination hderiv_eq
  have ha_zero : (oddArchimedeanLogDerivZero : ℂ) + (oddArchimedeanLogDerivOne : ℂ) +
      (oddArchimedeanConst : ℂ) = 0 := by
    have harch_sum : (oddArchimedeanLogDerivZero : ℂ) + (oddArchimedeanLogDerivOne : ℂ) =
        -(oddArchimedeanConst : ℂ) := by exact_mod_cast oddArchimedeanLogDerivZero_add_one
    linear_combination harch_sum
  set diff := (deriv P.seriesZero 0 +
      (P.seriesZero 0) * ((Real.log (P.conductor : ℝ) : ℂ) / 2)) * P.seriesOne 1 +
    (P.seriesZero 0) * (deriv P.seriesOne 1 +
      P.seriesOne 1 * ((Real.log (P.conductor : ℝ) : ℂ) / 2) -
      P.seriesOne 1 * (P.degree : ℂ) * (oddArchimedeanConst : ℂ))
  have hlin : K * diff = 0 := by
    have hid : K * diff = (P.seriesZero 0) * (deriv P.seriesZero 0 +
          (P.seriesZero 0) * ((Real.log (P.conductor : ℝ) : ℂ) / 2 +
            (P.degree : ℂ) * (oddArchimedeanLogDerivZero : ℂ)) +
          K * (deriv P.seriesOne 1 + P.seriesOne 1 *
            ((Real.log (P.conductor : ℝ) : ℂ) / 2 +
              (P.degree : ℂ) * (oddArchimedeanLogDerivOne : ℂ)))) -
        (P.seriesZero 0) * K * P.seriesOne 1 * (P.degree : ℂ) *
          ((oddArchimedeanLogDerivZero : ℂ) + (oddArchimedeanLogDerivOne : ℂ) +
            (oddArchimedeanConst : ℂ)) := by
      dsimp [diff]
      rw [hK]
      ring
    rw [hid, hd_zero, ha_zero]
    ring
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hlin).resolve_left hscale_ne)

/-- **General Odd Artin Reflection Theorem (Stark 1974 Lemma 3, Colmez 1993 Section 0)**:
for any `OddArtinPair` satisfying `HasOddFunctionalEq`, the logarithmic derivatives at `s = 0`
and `s = 1` obey `-(L₀'(0)/L₀(0)) - (1/2) log f = L₁'(1)/L₁(1) + (1/2) log f - d (log(2π) + γ)`. -/
theorem oddArtinPair_logDeriv_reflect {P : OddArtinPair} (hP : HasOddFunctionalEq P)
    (h0 : P.seriesZero 0 ≠ 0) (h1 : P.seriesOne 1 ≠ 0) :
    -(deriv P.seriesZero 0 / P.seriesZero 0) - (Real.log (P.conductor : ℝ) : ℂ) / 2 =
      deriv P.seriesOne 1 / P.seriesOne 1 + (Real.log (P.conductor : ℝ) : ℂ) / 2 -
        (P.degree : ℂ) * (oddArchimedeanConst : ℂ) := by
  have hmul := oddArtinPair_deriv_reflect_mul hP
  field_simp [h0, h1]
  linear_combination -2 * hmul

/-- Real-part odd Artin reflection identity between `s = 0` and `s = 1`. -/
theorem oddArtinPair_re_logDeriv_reflect {P : OddArtinPair} (hP : HasOddFunctionalEq P)
    (h0 : P.seriesZero 0 ≠ 0) (h1 : P.seriesOne 1 ≠ 0) :
    -(deriv P.seriesZero 0 / P.seriesZero 0).re - Real.log (P.conductor : ℝ) / 2 =
      (deriv P.seriesOne 1 / P.seriesOne 1).re + Real.log (P.conductor : ℝ) / 2 -
        (P.degree : ℝ) * oddArchimedeanConst := by
  have h := congrArg Complex.re (oddArtinPair_logDeriv_reflect hP h0 h1)
  simp only [Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_im, mul_zero] at h
  linarith

/-! ### Unconditional reflection bridge for primitive odd Dirichlet `L`-functions -/

/-- The `OddArtinPair` canonically attached to a complex Dirichlet character `χ` modulo `q`. -/
noncomputable def dirichletOddArtinPair {q : ℕ} [NeZero q]
    (χ : MulChar (ZMod q) ℂ) : OddArtinPair where
  degree := 1
  conductor := q
  rootNumber := DirichletCharacter.rootNumber χ
  seriesZero := DirichletCharacter.LFunction χ
  seriesOne := DirichletCharacter.LFunction (conjDirichletChar χ)

/-- Nonvanishing of `DirichletCharacter.rootNumber χ` for every nonprincipal primitive character
`χ`, proved by evaluating `completedLFunction_one_sub` at `s = -1` against `L(2, χ) ≠ 0`. -/
theorem rootNumber_ne_zero_of_isPrimitive {q : ℕ} [NeZero q] {χ : MulChar (ZMod q) ℂ}
    (hne : χ ≠ 1) (hprim : DirichletCharacter.IsPrimitive χ) :
    DirichletCharacter.rootNumber χ ≠ 0 := by
  have hL2 : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by norm_num)
  have hdiv2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl two_ne_zero)
  have hcomp2 : DirichletCharacter.completedLFunction χ 2 ≠ 0 := by
    intro hc0
    rw [hc0, zero_div] at hdiv2
    exact hL2 hdiv2
  have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hprim (-1)
  have h1sub : (1 : ℂ) - (-1) = 2 := by norm_num
  rw [h1sub] at hfe
  intro hr0
  rw [hr0, mul_zero, zero_mul] at hfe
  exact hcomp2 hfe

/-- Nonvanishing `L(1, χ̄) ≠ 0` at `s = 1` for every odd Dirichlet character `χ` (`[NeZero q]`). -/
theorem lFunction_conj_one_ne_zero_of_isOdd {q : ℕ} [NeZero q] {χ : MulChar (ZMod q) ℂ}
    (hodd : IsOddDirichletChar χ) :
    DirichletCharacter.LFunction (conjDirichletChar χ) 1 ≠ 0 := by
  have hne : conjDirichletChar χ ≠ 1 :=
    (ne_one_conjDirichletChar_iff χ).mpr (ne_one_of_isOddDirichletChar hodd)
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (conjDirichletChar χ)
    (Or.inl hne) (by norm_num)

private theorem completedLFunction_eq_mul_of_isOdd_strip {q : ℕ} [NeZero q]
    {χ : MulChar (ZMod q) ℂ} (hodd : IsOddDirichletChar χ) {s : ℂ} (hs : -1 < s.re) :
    DirichletCharacter.completedLFunction χ s =
      oddGammaFactor s * DirichletCharacter.LFunction χ s := by
  have hq3 : 3 ≤ q := three_le_of_isOddDirichletChar hodd
  have hdiv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr (by omega))
  have hgam : DirichletCharacter.gammaFactor χ s = oddGammaFactor s :=
    DirichletCharacter.Odd.gammaFactor_def hodd s
  have hgam_ne : oddGammaFactor s ≠ 0 := oddGammaFactor_ne_zero_of_gt_neg_one hs
  rw [hgam] at hdiv
  rw [hdiv, mul_div_cancel₀ _ hgam_ne]

/-- Nonvanishing `L(0, χ) ≠ 0` at `s = 0` for every primitive odd Dirichlet character `χ`. -/
theorem lFunction_zero_ne_zero_of_isOdd_isPrimitive {q : ℕ} [NeZero q]
    {χ : MulChar (ZMod q) ℂ} (hodd : IsOddDirichletChar χ)
    (hprim : DirichletCharacter.IsPrimitive χ) : DirichletCharacter.LFunction χ 0 ≠ 0 := by
  have hrn : DirichletCharacter.rootNumber χ ≠ 0 :=
    rootNumber_ne_zero_of_isPrimitive (ne_one_of_isOddDirichletChar hodd) hprim
  have hL1 := lFunction_conj_one_ne_zero_of_isOdd hodd
  have hodd_conj := (isOddDirichletChar_conjDirichletChar_iff χ).mpr hodd
  have hc0 := completedLFunction_eq_mul_of_isOdd_strip hodd (s := 0) (by norm_num)
  rw [oddGammaFactor_zero, one_mul] at hc0
  have hc1 := completedLFunction_eq_mul_of_isOdd_strip hodd_conj (s := 1) (by norm_num)
  have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hprim 1
  rw [sub_self, ← conjDirichletChar_eq_inv χ, hc0, hc1] at hfe
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpow_ne : (q : ℂ) ^ ((1 : ℂ) - 1 / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
  rw [hfe]
  exact mul_ne_zero (mul_ne_zero hpow_ne hrn)
    (mul_ne_zero oddGammaFactor_zero_and_one_ne_zero.2 hL1)

/-- Every primitive odd Dirichlet character `χ` modulo `q` satisfies `HasOddFunctionalEq` on
`dirichletOddArtinPair χ`. -/
theorem hasOddFunctionalEq_dirichletOddArtinPair {q : ℕ} [NeZero q]
    {χ : MulChar (ZMod q) ℂ} (hodd : IsOddDirichletChar χ)
    (hprim : DirichletCharacter.IsPrimitive χ) :
    HasOddFunctionalEq (dirichletOddArtinPair χ) := by
  have hne : χ ≠ 1 := ne_one_of_isOddDirichletChar hodd
  have hne_conj : conjDirichletChar χ ≠ 1 := (ne_one_conjDirichletChar_iff χ).mpr hne
  have hodd_conj := (isOddDirichletChar_conjDirichletChar_iff χ).mpr hodd
  dsimp [HasOddFunctionalEq, dirichletOddArtinPair]
  refine ⟨le_rfl, three_le_of_isOddDirichletChar hodd,
    lFunction_zero_ne_zero_of_isOdd_isPrimitive hodd hprim,
    (DirichletCharacter.differentiable_LFunction hne).differentiableAt,
    (DirichletCharacter.differentiable_LFunction hne_conj).differentiableAt, ?_⟩
  intro s hs_gt hs_lt
  dsimp [completedOddArtin]
  rw [pow_one, pow_one]
  have hc_s := completedLFunction_eq_mul_of_isOdd_strip hodd hs_gt
  have h1s_gt : -1 < (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hc_1s := completedLFunction_eq_mul_of_isOdd_strip hodd_conj h1s_gt
  have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hprim (1 - s)
  have hsub : 1 - (1 - s) = s := by ring
  rw [hsub, ← conjDirichletChar_eq_inv χ, hc_s, hc_1s] at hfe
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpow : (q : ℂ) ^ (s / 2) * (q : ℂ) ^ (1 - s - 1 / 2) = (q : ℂ) ^ ((1 - s) / 2) := by
    rw [← Complex.cpow_add _ _ hq_ne]
    congr 1
    ring
  rw [show (q : ℂ) ^ (s / 2) * oddGammaFactor s * DirichletCharacter.LFunction χ s =
    (q : ℂ) ^ (s / 2) * (oddGammaFactor s * DirichletCharacter.LFunction χ s) by ring, hfe]
  linear_combination DirichletCharacter.rootNumber χ * oddGammaFactor (1 - s) *
    DirichletCharacter.LFunction (conjDirichletChar χ) (1 - s) * hpow

/-- **Stark's Lemma 3 for Primitive Odd Dirichlet `L`-Functions**:
for any primitive odd Dirichlet character `χ` modulo `q`, `-(L'(0, χ)/L(0, χ)) - (1/2) log q =
L'(1, χ̄)/L(1, χ̄) + (1/2) log q - (log(2π) + γ_Euler)`. -/
theorem dirichlet_logDeriv_reflect_zero_one {q : ℕ} [NeZero q] {χ : MulChar (ZMod q) ℂ}
    (hodd : IsOddDirichletChar χ) (hprim : DirichletCharacter.IsPrimitive χ)
    (h0 : DirichletCharacter.LFunction χ 0 ≠ 0)
    (h1 : DirichletCharacter.LFunction (conjDirichletChar χ) 1 ≠ 0) :
    -(deriv (DirichletCharacter.LFunction χ) 0 / DirichletCharacter.LFunction χ 0) -
        (Real.log (q : ℝ) : ℂ) / 2 =
      deriv (DirichletCharacter.LFunction (conjDirichletChar χ)) 1 /
          DirichletCharacter.LFunction (conjDirichletChar χ) 1 +
        (Real.log (q : ℝ) : ℂ) / 2 - (oddArchimedeanConst : ℂ) := by
  simpa [dirichletOddArtinPair] using
    oddArtinPair_logDeriv_reflect (hasOddFunctionalEq_dirichletOddArtinPair hodd hprim) h0 h1

/-! ### Section 4: Colmez's Artin distribution and quantitative CM Faltings height bounds -/

/-- Colmez's finite class-function evaluation linear map `w ↦ ∑ i ∈ S, w i * val i` over `ℝ`. -/
def colmezWeightedMap {ι : Type*} (S : Finset ι) (val : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ i ∈ S, w i * val i
  map_add' u v := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

/-- Pointwise formula for `colmezWeightedMap`. -/
@[scoped simp]
theorem colmezWeightedMap_apply {ι : Type*} (S : Finset ι) (val : ι → ℝ) (w : ι → ℝ) :
    colmezWeightedMap S val w = ∑ i ∈ S, w i * val i := rfl

/-- Additivity of `colmezWeightedMap` in the constituent value family `val`. -/
theorem colmezWeightedMap_add_val {ι : Type*} (S : Finset ι) (v₁ v₂ : ι → ℝ) (w : ι → ℝ) :
    colmezWeightedMap S (fun i ↦ v₁ i + v₂ i) w =
      colmezWeightedMap S v₁ w + colmezWeightedMap S v₂ w := by
  simp only [colmezWeightedMap_apply, mul_add, Finset.sum_add_distrib]

/-- Local normalized `s = 0` Colmez logarithmic-derivative term `ratioZero + (1/2) log f`. -/
noncomputable def localColmezZeroTerm (f : ℕ) (ratioZero : ℝ) : ℝ :=
  ratioZero + Real.log (f : ℝ) / 2

/-- Local reflected `s = 1` Colmez logarithmic-derivative term
`-ratioOne - (1/2) log f + d * (log(2π) + γ_Euler)`. -/
noncomputable def localColmezOneTerm (d f : ℕ) (ratioOne : ℝ) : ℝ :=
  -ratioOne - Real.log (f : ℝ) / 2 + (d : ℝ) * oddArchimedeanConst

/-- Local `s = 0 ↔ s = 1` reflection identity equating `localColmezZeroTerm` and
`localColmezOneTerm` for any `OddArtinPair` satisfying `HasOddFunctionalEq`. -/
theorem localColmezZeroTerm_eq_oneTerm_of_hasOddFunctionalEq {P : OddArtinPair}
    (hP : HasOddFunctionalEq P) (h0 : P.seriesZero 0 ≠ 0) (h1 : P.seriesOne 1 ≠ 0) :
    localColmezZeroTerm P.conductor (deriv P.seriesZero 0 / P.seriesZero 0).re =
      localColmezOneTerm P.degree P.conductor (deriv P.seriesOne 1 / P.seriesOne 1).re := by
  have hrefl := oddArtinPair_re_logDeriv_reflect hP h0 h1
  rw [localColmezZeroTerm, localColmezOneTerm]
  linarith

/-- Colmez's normalized CM Faltings height functional `-(1/2) Z(a_Φ^0, 0) - (g / 2) log(2π)`. -/
noncomputable def cmFaltingsHeight {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (ratioZero : ι → ℝ) (g : ℝ) (w : ι → ℝ) : ℝ :=
  -(1 / 2) * colmezWeightedMap S (fun i ↦ localColmezZeroTerm (f i) (ratioZero i)) w -
    (g / 2) * Real.log (2 * Real.pi)

/-- Dominant conductor-archimedean main term of the reflected CM Faltings height:
`(1/4) ∑ w_i log f_i - (1/2) (∑ w_i d_i) (2 log(2π) + γ_Euler)`. -/
noncomputable def cmMainHeight {ι : Type*} (S : Finset ι) (d f : ι → ℕ) (w : ι → ℝ) : ℝ :=
  (1 / 4) * (∑ i ∈ S, w i * Real.log (f i : ℝ)) -
    (1 / 2) * (∑ i ∈ S, w i * (d i : ℝ)) *
      (2 * Real.log (2 * Real.pi) + Real.eulerMascheroniConstant)

/-- **Colmez's Reflected CM Faltings Height Formula (Colmez 1993 Theorems 0.2-0.3)**:
when `∑ i ∈ S, w_i d_i = g` and every constituent satisfies `localColmezZeroTerm =
localColmezOneTerm`, `cmFaltingsHeight = cmMainHeight + (1/2) ∑ i ∈ S, w_i * ratioOne_i`. -/
theorem cmFaltingsHeight_eq_reflected {ι : Type*} (S : Finset ι) (d f : ι → ℕ)
    (r₀ r₁ : ι → ℝ) (g : ℝ) (w : ι → ℝ) (hg : ∑ i ∈ S, w i * (d i : ℝ) = g)
    (hrefl : ∀ i ∈ S, localColmezZeroTerm (f i) (r₀ i) = localColmezOneTerm (d i) (f i) (r₁ i)) :
    cmFaltingsHeight S f r₀ g w = cmMainHeight S d f w + (1 / 2) * ∑ i ∈ S, w i * r₁ i := by
  rw [cmFaltingsHeight, cmMainHeight, colmezWeightedMap_apply, ← hg]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hrefl i hi]]
  have hexpand : ∑ i ∈ S, w i * localColmezOneTerm (d i) (f i) (r₁ i) =
      -(∑ i ∈ S, w i * r₁ i) - (1 / 2) * (∑ i ∈ S, w i * Real.log (f i : ℝ)) +
        (∑ i ∈ S, w i * (d i : ℝ)) * oddArchimedeanConst := by
    simp only [localColmezOneTerm]
    have hterm : ∀ i : ι, w i * (-r₁ i - Real.log (f i : ℝ) / 2 + (d i : ℝ) * oddArchimedeanConst) =
        -(w i * r₁ i) - (1 / 2) * (w i * Real.log (f i : ℝ)) +
          (w i * (d i : ℝ)) * oddArchimedeanConst := fun _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexpand, oddArchimedeanConst]
  ring

/-- **Quantitative Deviation Bound for the CM Faltings Height**:
under `w_i ≥ 0` and `|r₁ i| ≤ B i`, `|cmFaltingsHeight - cmMainHeight| ≤ (1/2) ∑ w_i B_i`. -/
theorem abs_cmFaltingsHeight_sub_main_le {ι : Type*} (S : Finset ι) (d f : ι → ℕ)
    (r₀ r₁ B : ι → ℝ) (g : ℝ) (w : ι → ℝ) (hg : ∑ i ∈ S, w i * (d i : ℝ) = g)
    (hrefl : ∀ i ∈ S, localColmezZeroTerm (f i) (r₀ i) = localColmezOneTerm (d i) (f i) (r₁ i))
    (hw : ∀ i ∈ S, 0 ≤ w i) (hB : ∀ i ∈ S, |r₁ i| ≤ B i) :
    |cmFaltingsHeight S f r₀ g w - cmMainHeight S d f w| ≤ (1 / 2) * ∑ i ∈ S, w i * B i := by
  have heq := cmFaltingsHeight_eq_reflected S d f r₀ r₁ g w hg hrefl
  have hsub : cmFaltingsHeight S f r₀ g w - cmMainHeight S d f w =
      (1 / 2) * ∑ i ∈ S, w i * r₁ i := by linarith
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hB i hi) (hw i hi)

/-- Explicit two-sided sandwich inequality for `cmFaltingsHeight` from bounds `|r₁ i| ≤ B i`. -/
theorem cmFaltingsHeight_two_sided_bounds {ι : Type*} (S : Finset ι) (d f : ι → ℕ)
    (r₀ r₁ B : ι → ℝ) (g : ℝ) (w : ι → ℝ) (hg : ∑ i ∈ S, w i * (d i : ℝ) = g)
    (hrefl : ∀ i ∈ S, localColmezZeroTerm (f i) (r₀ i) = localColmezOneTerm (d i) (f i) (r₁ i))
    (hw : ∀ i ∈ S, 0 ≤ w i) (hB : ∀ i ∈ S, |r₁ i| ≤ B i) :
    cmMainHeight S d f w - (1 / 2) * (∑ i ∈ S, w i * B i) ≤ cmFaltingsHeight S f r₀ g w ∧
      cmFaltingsHeight S f r₀ g w ≤ cmMainHeight S d f w + (1 / 2) * (∑ i ∈ S, w i * B i) := by
  have habs := abs_cmFaltingsHeight_sub_main_le S d f r₀ r₁ B g w hg hrefl hw hB
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

/-- **Large-Conductor Positivity of the CM Faltings Height**:
if `|r₁ i| ≤ ε * log f_i` with `(1/4 - ε/2) ∑ w_i log f_i` exceeding `(g/2) (2 log(2π) + γ)`,
then `0 < cmFaltingsHeight`. -/
theorem cmFaltingsHeight_pos_of_sublog_bound {ι : Type*} (S : Finset ι) (d f : ι → ℕ)
    (r₀ r₁ : ι → ℝ) (g ε : ℝ) (w : ι → ℝ) (hg : ∑ i ∈ S, w i * (d i : ℝ) = g)
    (hrefl : ∀ i ∈ S, localColmezZeroTerm (f i) (r₀ i) = localColmezOneTerm (d i) (f i) (r₁ i))
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsub : ∀ i ∈ S, |r₁ i| ≤ ε * Real.log (f i : ℝ))
    (hlarge : (g / 2) * (2 * Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) <
      (1 / 4 - ε / 2) * ∑ i ∈ S, w i * Real.log (f i : ℝ)) :
    0 < cmFaltingsHeight S f r₀ g w := by
  have hb := (cmFaltingsHeight_two_sided_bounds S d f r₀ r₁
    (fun i ↦ ε * Real.log (f i : ℝ)) g w hg hrefl hw hsub).1
  rw [cmMainHeight, hg] at hb
  have hmul : ∑ i ∈ S, w i * (ε * Real.log (f i : ℝ)) =
      ε * ∑ i ∈ S, w i * Real.log (f i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul] at hb
  linarith

/-- Finite family of odd Artin constituent pairs and reflex weights attached to an abelian CM
field. -/
@[ext]
structure AbelianCMArtinFamily (n : ℕ) where
  /-- Odd Artin constituent pairs indexed by `Fin n`. -/
  constituent : Fin n → OddArtinPair
  /-- Nonnegative CM reflex weights indexed by `Fin n`. -/
  weight : Fin n → ℝ

/-- Extensionality criterion for `AbelianCMArtinFamily`. -/
theorem ext_abelianCMArtinFamily {n : ℕ} {F₁ F₂ : AbelianCMArtinFamily n}
    (hc : F₁.constituent = F₂.constituent) (hw : F₁.weight = F₂.weight) : F₁ = F₂ := by
  cases F₁
  cases F₂
  subst hc hw
  rfl

/-- Dominant main conductor-archimedean height evaluated directly on an `AbelianCMArtinFamily n`. -/
noncomputable def cmFamilyMainHeight {n : ℕ} (F : AbelianCMArtinFamily n) : ℝ :=
  cmMainHeight Finset.univ (fun i ↦ (F.constituent i).degree)
    (fun i ↦ (F.constituent i).conductor) F.weight

/-- Exact reflected CM Faltings height theorem for an `AbelianCMArtinFamily n` whose constituents
satisfy `HasOddFunctionalEq` and whose weighted degrees sum to `g`. -/
theorem abelianCMArtinFamily_height_reflect {n : ℕ} (F : AbelianCMArtinFamily n) (g : ℝ)
    (hfe : ∀ i : Fin n, HasOddFunctionalEq (F.constituent i))
    (hg : ∑ i : Fin n, F.weight i * ((F.constituent i).degree : ℝ) = g)
    (h0 : ∀ i : Fin n, (F.constituent i).seriesZero 0 ≠ 0)
    (h1 : ∀ i : Fin n, (F.constituent i).seriesOne 1 ≠ 0) :
    cmFaltingsHeight Finset.univ (fun i ↦ (F.constituent i).conductor)
        (fun i ↦ (deriv (F.constituent i).seriesZero 0 / (F.constituent i).seriesZero 0).re)
        g F.weight =
      cmFamilyMainHeight F + (1 / 2) * ∑ i : Fin n, F.weight i *
        (deriv (F.constituent i).seriesOne 1 / (F.constituent i).seriesOne 1).re := by
  rw [cmFamilyMainHeight]
  refine cmFaltingsHeight_eq_reflected Finset.univ _ _ _ _ g F.weight hg fun i _ ↦ ?_
  exact localColmezZeroTerm_eq_oneTerm_of_hasOddFunctionalEq (hfe i) (h0 i) (h1 i)

/-- Imaginary quadratic CM elliptic curve Faltings height `-(1/2) ratioZero - (1/4) log D -
(1/2) log(2π)` (`g = 1, d = 1, w = 1`). -/
noncomputable def quadCMHeight (D : ℕ) (ratioZero : ℝ) : ℝ :=
  -(1 / 2) * ratioZero - (1 / 4) * Real.log (D : ℝ) - (1 / 2) * Real.log (2 * Real.pi)

/-- Dominant conductor-archimedean main term `(1/4) log D - log(2π) - (1/2) γ_Euler` for an
imaginary quadratic CM elliptic curve of conductor `D`. -/
noncomputable def quadCMMainHeight (D : ℕ) : ℝ :=
  (1 / 4) * Real.log (D : ℝ) - Real.log (2 * Real.pi) - (1 / 2) * Real.eulerMascheroniConstant

/-- **Reflected Chowla-Selberg Identity for Imaginary Quadratic CM Elliptic Curves**:
when `-ratioZero - (1/2) log D = ratioOne + (1/2) log D - (log(2π) + γ_Euler)`, one has
`quadCMHeight D ratioZero = quadCMMainHeight D + (1/2) ratioOne`. -/
theorem quadCMHeight_eq_reflected (D : ℕ) (ratioZero ratioOne : ℝ)
    (hrefl : -ratioZero - Real.log (D : ℝ) / 2 =
      ratioOne + Real.log (D : ℝ) / 2 - oddArchimedeanConst) :
    quadCMHeight D ratioZero = quadCMMainHeight D + (1 / 2) * ratioOne := by
  rw [quadCMHeight, quadCMMainHeight, oddArchimedeanConst] at *
  linarith

/-- Explicit two-sided Chowla-Selberg height bound `|quadCMHeight D r₀ - quadCMMainHeight D| ≤
B / 2` whenever `|r₁| ≤ B`. -/
theorem abs_quadCMHeight_sub_main_le (D : ℕ) (ratioZero ratioOne B : ℝ)
    (hrefl : -ratioZero - Real.log (D : ℝ) / 2 =
      ratioOne + Real.log (D : ℝ) / 2 - oddArchimedeanConst)
    (hB : |ratioOne| ≤ B) :
    |quadCMHeight D ratioZero - quadCMMainHeight D| ≤ B / 2 := by
  have heq := quadCMHeight_eq_reflected D ratioZero ratioOne hrefl
  have hsub : quadCMHeight D ratioZero - quadCMMainHeight D = (1 / 2) * ratioOne := by linarith
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- Explicit conductor threshold ensuring `0 < quadCMHeight D ratioZero` for an imaginary
quadratic CM elliptic curve. -/
theorem quadCMHeight_pos_of_large_conductor (D : ℕ) (ratioZero ratioOne B : ℝ)
    (hrefl : -ratioZero - Real.log (D : ℝ) / 2 =
      ratioOne + Real.log (D : ℝ) / 2 - oddArchimedeanConst)
    (hB : |ratioOne| ≤ B)
    (hlarge : 4 * Real.log (2 * Real.pi) + 2 * Real.eulerMascheroniConstant + 2 * B <
      Real.log (D : ℝ)) :
    0 < quadCMHeight D ratioZero := by
  have habs := abs_quadCMHeight_sub_main_le D ratioZero ratioOne B hrefl hB
  rw [abs_le] at habs
  rw [quadCMMainHeight] at habs
  linarith

/-! ### Section 5: Closed ground realizations modulo `3`, `4`, and `5` and CM surfaces -/

/-- Ground realization 1: the primitive odd quadratic Dirichlet character modulo `3` (`ℚ(√-3)`). -/
def oddCharModThree : MulChar (ZMod 3) ℂ :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

/-- Explicit residue-class values of `oddCharModThree` at `0`, `1`, and `2`. -/
theorem oddCharModThree_values :
    oddCharModThree 0 = 0 ∧ oddCharModThree 1 = 1 ∧ oddCharModThree 2 = -1 := by
  refine ⟨by simp [oddCharModThree], by simp [oddCharModThree], ?_⟩
  change ((quadraticChar (ZMod 3) 2 : ℤ) : ℂ) = -1
  have h2 : quadraticChar (ZMod 3) 2 = -1 := by decide
  rw [h2]
  norm_num

/-- `oddCharModThree` is an odd Dirichlet character (`χ(-1) = -1`). -/
theorem isOddDirichletChar_oddCharModThree : IsOddDirichletChar oddCharModThree := by
  rw [isOddDirichletChar_iff]
  have hneg : (-1 : ZMod 3) = 2 := by decide
  rw [hneg]
  exact oddCharModThree_values.2.2

/-- `oddCharModThree` is primitive at modulus `3` and self-conjugate. -/
theorem isPrimitiveMod_and_selfConj_oddCharModThree :
    IsPrimitiveMod oddCharModThree ∧ conjDirichletChar oddCharModThree = oddCharModThree := by
  refine ⟨isPrimitiveMod_of_isOdd_of_proper_div_le_two isOddDirichletChar_oddCharModThree
    (fun _ _ hlt ↦ by omega), ?_⟩
  ext u
  simp [oddCharModThree]

/-- Ground realization 2: the primitive odd quadratic Dirichlet character modulo `4` (`ℚ(i)`). -/
def oddCharModFour : MulChar (ZMod 4) ℂ := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Explicit residue-class values of `oddCharModFour` at `0`, `1`, `2`, and `3`. -/
theorem oddCharModFour_values :
    oddCharModFour 0 = 0 ∧ oddCharModFour 1 = 1 ∧
      oddCharModFour 2 = 0 ∧ oddCharModFour 3 = -1 := by
  refine ⟨?_, by simp [oddCharModFour], ?_, ?_⟩
  · change ((ZMod.χ₄ 0 : ℤ) : ℂ) = 0
    have h0 : ZMod.χ₄ 0 = 0 := by decide
    simp [h0]
  · change ((ZMod.χ₄ 2 : ℤ) : ℂ) = 0
    have h2 : ZMod.χ₄ 2 = 0 := by decide
    simp [h2]
  · change ((ZMod.χ₄ 3 : ℤ) : ℂ) = -1
    have h3 : ZMod.χ₄ 3 = -1 := by decide
    rw [h3]
    norm_num

/-- `oddCharModFour` is an odd Dirichlet character (`χ(-1) = -1`). -/
theorem isOddDirichletChar_oddCharModFour : IsOddDirichletChar oddCharModFour := by
  rw [isOddDirichletChar_iff]
  have hneg : (-1 : ZMod 4) = 3 := by decide
  rw [hneg]
  exact oddCharModFour_values.2.2.2

/-- `oddCharModFour` is primitive at modulus `4` and self-conjugate. -/
theorem isPrimitiveMod_and_selfConj_oddCharModFour :
    IsPrimitiveMod oddCharModFour ∧ conjDirichletChar oddCharModFour = oddCharModFour := by
  refine ⟨isPrimitiveMod_of_isOdd_of_proper_div_le_two isOddDirichletChar_oddCharModFour
    (fun d hd hlt ↦ ?_), ?_⟩
  · have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hd
      norm_num at hd
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
    · omega
    · omega
    · exfalso
      norm_num at hd
  · ext u
    simp [oddCharModFour]

/-- Ground realization 3: the primitive complex quartic odd Dirichlet character modulo `5`
sending the primitive root `2` to `Complex.I`. -/
def oddQuarticCharModFive : MulChar (ZMod 5) ℂ where
  toFun a := if a.val = 1 then 1 else if a.val = 2 then Complex.I else if a.val = 3 then -Complex.I
    else if a.val = 4 then -1 else 0
  map_one' := rfl
  map_mul' x y := by
    let p : ZMod 5 → ℤ × ℤ := fun a ↦
      if a.val = 1 then (1, 0) else if a.val = 2 then (0, 1) else if a.val = 3 then (0, -1)
        else if a.val = 4 then (-1, 0) else (0, 0)
    have hcases : ∀ a : ZMod 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
    have hval : ∀ a : ZMod 5,
        (if a.val = 1 then (1 : ℂ) else if a.val = 2 then Complex.I
          else if a.val = 3 then -Complex.I else if a.val = 4 then -1 else 0) =
            ((p a).1 : ℂ) + ((p a).2 : ℂ) * Complex.I := by
      intro a
      rcases hcases a with rfl | rfl | rfl | rfl | rfl
      · change (0 : ℂ) = ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I
        simp
      · change (1 : ℂ) = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I
        simp
      · change Complex.I = ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I
        simp
      · change -Complex.I = ((0 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I
        simp
      · change (-1 : ℂ) = ((-1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I
        simp
    have hmul : ∀ u v : ZMod 5, p (u * v) =
        ((p u).1 * (p v).1 - (p u).2 * (p v).2, (p u).1 * (p v).2 + (p u).2 * (p v).1) := by decide
    rw [hval (x * y), hval x, hval y, hmul x y]
    push_cast
    linear_combination -((p x).2 : ℂ) * ((p y).2 : ℂ) * Complex.I_sq
  map_nonunit' a ha := by
    have ha0 : a = 0 := not_ne_iff.mp (ha ∘ isUnit_iff_ne_zero.mpr)
    subst ha0
    rfl

/-- Explicit residue-class values of `oddQuarticCharModFive` at `1`, `2`, `3`, and `4`. -/
theorem oddQuarticCharModFive_values :
    oddQuarticCharModFive 1 = 1 ∧ oddQuarticCharModFive 2 = Complex.I ∧
      oddQuarticCharModFive 3 = -Complex.I ∧ oddQuarticCharModFive 4 = -1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `oddQuarticCharModFive` is odd, primitive modulo `5`, and non-self-conjugate (`χ̄ ≠ χ`). -/
theorem isOdd_isPrimitive_nonSelfConj_oddQuarticCharModFive :
    IsOddDirichletChar oddQuarticCharModFive ∧
      IsPrimitiveMod oddQuarticCharModFive ∧
      conjDirichletChar oddQuarticCharModFive ≠ oddQuarticCharModFive := by
  have hodd : IsOddDirichletChar oddQuarticCharModFive := by
    rw [isOddDirichletChar_iff]
    have hneg : (-1 : ZMod 5) = 4 := by decide
    rw [hneg]
    exact oddQuarticCharModFive_values.2.2.2
  have hprim_mod : IsPrimitiveMod oddQuarticCharModFive :=
    isPrimitiveMod_of_isOdd_of_proper_div_le_two hodd fun d hd hlt ↦ by
      rcases instFactPrimeFive.out.eq_one_or_self_of_dvd d hd with rfl | rfl
      · omega
      · omega
  refine ⟨hodd, hprim_mod, ?_⟩
  intro heq
  have h2 := DFunLike.congr_fun heq 2
  rw [conjDirichletChar_apply, oddQuarticCharModFive_values.2.1, Complex.conj_I] at h2
  have him := congrArg Complex.im h2
  simp only [Complex.neg_im, Complex.I_im] at him
  norm_num at him

/-- Closed ground `OddArtinPair` realization 1 modulo `3` (`ℚ(√-3)`). -/
noncomputable def modThreeOddPair : OddArtinPair := dirichletOddArtinPair oddCharModThree

/-- Closed ground `OddArtinPair` realization 2 modulo `4` (`ℚ(i)`). -/
noncomputable def modFourOddPair : OddArtinPair := dirichletOddArtinPair oddCharModFour

/-- Closed ground `OddArtinPair` realization 3 modulo `5` (complex quartic character `χ₅`). -/
noncomputable def modFiveQuarticOddPair : OddArtinPair :=
  dirichletOddArtinPair oddQuarticCharModFive

/-- Complete verification of all fields and functional-equation reflection for `modThreeOddPair`. -/
theorem modThreeOddPair_verified :
    modThreeOddPair.degree = 1 ∧ modThreeOddPair.conductor = 3 ∧
      modThreeOddPair.rootNumber ≠ 0 ∧ HasOddFunctionalEq modThreeOddPair := by
  have hprim := isPrimitive_of_isPrimitiveMod isPrimitiveMod_and_selfConj_oddCharModThree.1
  have hfe := hasOddFunctionalEq_dirichletOddArtinPair isOddDirichletChar_oddCharModThree hprim
  exact ⟨rfl, rfl, (rootNumber_and_seriesOne_ne_zero hfe).1, hfe⟩

/-- Complete verification of all fields and functional-equation reflection for `modFourOddPair`. -/
theorem modFourOddPair_verified :
    modFourOddPair.degree = 1 ∧ modFourOddPair.conductor = 4 ∧
      modFourOddPair.rootNumber ≠ 0 ∧ HasOddFunctionalEq modFourOddPair := by
  have hprim := isPrimitive_of_isPrimitiveMod isPrimitiveMod_and_selfConj_oddCharModFour.1
  have hfe := hasOddFunctionalEq_dirichletOddArtinPair isOddDirichletChar_oddCharModFour hprim
  exact ⟨rfl, rfl, (rootNumber_and_seriesOne_ne_zero hfe).1, hfe⟩

/-- Complete verification of all fields and functional-equation reflection for
`modFiveQuarticOddPair`. -/
theorem modFiveQuarticOddPair_verified :
    modFiveQuarticOddPair.degree = 1 ∧ modFiveQuarticOddPair.conductor = 5 ∧
      modFiveQuarticOddPair.rootNumber ≠ 0 ∧ HasOddFunctionalEq modFiveQuarticOddPair := by
  have hinfo := isOdd_isPrimitive_nonSelfConj_oddQuarticCharModFive
  have hprim := isPrimitive_of_isPrimitiveMod hinfo.2.1
  have hfe := hasOddFunctionalEq_dirichletOddArtinPair hinfo.1 hprim
  exact ⟨rfl, rfl, (rootNumber_and_seriesOne_ne_zero hfe).1, hfe⟩

/-- Ground `AbelianCMArtinFamily 2` realization 1: biquadratic CM surface `ℚ(i, √-3)` (`g = 2`)
combining `modThreeOddPair` (`f = 3`) and `modFourOddPair` (`f = 4`) with unit weights. -/
noncomputable def biquadraticCMFamily : AbelianCMArtinFamily 2 where
  constituent i := if i.val = 0 then modThreeOddPair else modFourOddPair
  weight _ := 1

/-- Ground `AbelianCMArtinFamily 2` realization 2: quintic cyclotomic CM surface `ℚ(ζ₅)` (`g = 2`)
combining `modFiveQuarticOddPair` and its conjugate pair (`f = 5`) with unit weights. -/
noncomputable def cyclotomicFiveCMFamily : AbelianCMArtinFamily 2 where
  constituent i :=
    if i.val = 0 then modFiveQuarticOddPair
    else dirichletOddArtinPair (conjDirichletChar oddQuarticCharModFive)
  weight _ := 1

/-- Ground verification of `biquadraticCMFamily`: constituent functional equations, unit weights,
and main conductor logarithm `(1/4) log 12`. -/
theorem biquadraticCMFamily_verified :
    biquadraticCMFamily.weight 0 = 1 ∧
      (∀ i : Fin 2, HasOddFunctionalEq (biquadraticCMFamily.constituent i)) ∧
      cmFamilyMainHeight biquadraticCMFamily =
        (1 / 4) * Real.log 12 - (2 * Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) := by
  refine ⟨rfl, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact modThreeOddPair_verified.2.2.2
    · exact modFourOddPair_verified.2.2.2
  · rw [cmFamilyMainHeight, cmMainHeight, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [biquadraticCMFamily, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      modThreeOddPair, modFourOddPair, dirichletOddArtinPair, Nat.cast_one, mul_one, one_mul]
    have h12 : Real.log (3 : ℝ) + Real.log (4 : ℝ) = Real.log 12 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num
    rw [h12]

/-- Ground verification of `cyclotomicFiveCMFamily`: constituent functional equations, unit
weights, and main conductor logarithm `(1/2) log 5`. -/
theorem cyclotomicFiveCMFamily_verified :
    cyclotomicFiveCMFamily.weight 0 = 1 ∧
      (∀ i : Fin 2, HasOddFunctionalEq (cyclotomicFiveCMFamily.constituent i)) ∧
      cmFamilyMainHeight cyclotomicFiveCMFamily =
        (1 / 2) * Real.log 5 - (2 * Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) := by
  refine ⟨rfl, ?_, ?_⟩
  · have hinfo := isOdd_isPrimitive_nonSelfConj_oddQuarticCharModFive
    have hodd_c := (isOddDirichletChar_conjDirichletChar_iff _).mpr hinfo.1
    have hprim_c := isPrimitive_of_isPrimitiveMod
      ((isPrimitiveMod_conjDirichletChar_iff _).mpr hinfo.2.1)
    intro i
    fin_cases i
    · exact modFiveQuarticOddPair_verified.2.2.2
    · exact hasOddFunctionalEq_dirichletOddArtinPair hodd_c hprim_c
  · rw [cmFamilyMainHeight, cmMainHeight, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [cyclotomicFiveCMFamily, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      modFiveQuarticOddPair, dirichletOddArtinPair, Nat.cast_one, mul_one, one_mul]
    norm_num
    ring

/-- Closed ground verification of the imaginary quadratic Chowla-Selberg reflection formula for
`ℚ(√-3)` (`D = 3`, `modThreeOddPair`) using `quadCMHeight` and `quadCMMainHeight`. -/
theorem modThree_quadCMHeight_verified :
    quadCMHeight 3
        (deriv (DirichletCharacter.LFunction oddCharModThree) 0 /
          DirichletCharacter.LFunction oddCharModThree 0).re =
      quadCMMainHeight 3 + (1 / 2) *
        (deriv (DirichletCharacter.LFunction oddCharModThree) 1 /
          DirichletCharacter.LFunction oddCharModThree 1).re := by
  have hfe := modThreeOddPair_verified.2.2.2
  have h0 : modThreeOddPair.seriesZero 0 ≠ 0 := hfe.2.2.1
  have h1 : modThreeOddPair.seriesOne 1 ≠ 0 :=
    (rootNumber_and_seriesOne_ne_zero hfe).2
  have hrefl := oddArtinPair_re_logDeriv_reflect hfe h0 h1
  dsimp [modThreeOddPair, dirichletOddArtinPair] at hrefl
  rw [isPrimitiveMod_and_selfConj_oddCharModThree.2] at hrefl
  simp only [Nat.cast_one, one_mul] at hrefl
  exact quadCMHeight_eq_reflected 3 _ _ hrefl

/-! ### Section 6: Sharpness counterexamples and analytic obstructions -/

/-- **Sharpness Obstruction 1 (Modulus bound `3 ≤ q` is sharp)**:
for every positive modulus `q ≤ 2`, no odd complex Dirichlet character modulo `q` exists. -/
theorem no_isOddDirichletChar_of_le_two {q : ℕ} [NeZero q] (hq : q ≤ 2) :
    ¬ ∃ χ : MulChar (ZMod q) ℂ, IsOddDirichletChar χ := by
  rintro ⟨χ, hodd⟩
  have h3 := three_le_of_isOddDirichletChar hodd
  omega

/-- Concrete `q = 2` sharpness specialization: `MulChar (ZMod 2) ℂ` admits no odd character. -/
theorem no_isOddDirichletChar_mod_two :
    ¬ ∃ χ : MulChar (ZMod 2) ℂ, IsOddDirichletChar χ :=
  no_isOddDirichletChar_of_le_two (by norm_num)

/-- Ground even character for Obstruction 2: the primitive even quadratic character modulo `5`
attached to `ℚ(√5)`. -/
def evenQuadCharModFive : MulChar (ZMod 5) ℂ :=
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)

/-- `evenQuadCharModFive` equals the square of `oddQuarticCharModFive`, demonstrating that oddness
is not closed under character multiplication. -/
theorem oddQuarticCharModFive_mul_self_eq_evenQuadCharModFive :
    oddQuarticCharModFive * oddQuarticCharModFive = evenQuadCharModFive := by
  have hcases : ∀ a : ZMod 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
  refine DFunLike.ext _ _ fun a ↦ ?_
  rcases hcases a with rfl | rfl | rfl | rfl | rfl
  · have h0 : ¬ IsUnit (0 : ZMod 5) := by simp
    rw [MulChar.mul_apply, oddQuarticCharModFive.map_nonunit h0,
      evenQuadCharModFive.map_nonunit h0, mul_zero]
  · simp [evenQuadCharModFive]
  · rw [MulChar.mul_apply, oddQuarticCharModFive_values.2.1]
    change Complex.I * Complex.I = ((quadraticChar (ZMod 5) 2 : ℤ) : ℂ)
    have h2 : quadraticChar (ZMod 5) 2 = -1 := by decide
    rw [h2, Complex.I_mul_I]
    norm_num
  · rw [MulChar.mul_apply, oddQuarticCharModFive_values.2.2.1]
    change (-Complex.I) * (-Complex.I) = ((quadraticChar (ZMod 5) 3 : ℤ) : ℂ)
    rw [show quadraticChar (ZMod 5) 3 = -1 by decide,
      show (-Complex.I) * (-Complex.I) = Complex.I * Complex.I by ring, Complex.I_mul_I]
    norm_num
  · rw [MulChar.mul_apply, oddQuarticCharModFive_values.2.2.2]
    change (-1 : ℂ) * (-1 : ℂ) = ((quadraticChar (ZMod 5) 4 : ℤ) : ℂ)
    rw [show quadraticChar (ZMod 5) 4 = 1 by decide]
    norm_num

/-- **Sharpness Obstruction 2a**: `evenQuadCharModFive` is primitive modulo `5 ≥ 3` and even,
hence not odd. -/
theorem isEven_and_isPrimitiveMod_evenQuadCharModFive :
    IsEvenDirichletChar evenQuadCharModFive ∧
      ¬ IsOddDirichletChar evenQuadCharModFive ∧
      IsPrimitiveMod evenQuadCharModFive := by
  have heven : IsEvenDirichletChar evenQuadCharModFive := by
    rw [isEvenDirichletChar_iff, ← oddQuarticCharModFive_mul_self_eq_evenQuadCharModFive,
      MulChar.mul_apply, isOdd_isPrimitive_nonSelfConj_oddQuarticCharModFive.1]
    norm_num
  have hnot_odd : ¬ IsOddDirichletChar evenQuadCharModFive := fun hodd ↦
    not_isEven_and_isOdd_dirichletChar evenQuadCharModFive ⟨heven, hodd⟩
  have hval2 : evenQuadCharModFive 2 = -1 := by
    rw [← oddQuarticCharModFive_mul_self_eq_evenQuadCharModFive, MulChar.mul_apply,
      oddQuarticCharModFive_values.2.1, Complex.I_mul_I]
  have hprim_mod : IsPrimitiveMod evenQuadCharModFive := by
    refine ⟨by norm_num, fun d hd hlt ⟨ψ, hψ⟩ ↦ ?_⟩
    rcases instFactPrimeFive.out.eq_one_or_self_of_dvd d hd with hd1 | rfl
    · have h10 : (1 : ZMod d) = 0 := by
        have hnat : ((1 : ℕ) : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff 1 d).mpr ⟨1, by omega⟩
        simpa using hnat
      let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
      have h2 := DFunLike.congr_fun hψ (u2 : ZMod 5)
      rw [changeLevel_apply_unit hd ψ u2] at h2
      set z : ZMod d := ZMod.castHom hd (ZMod d) (u2 : ZMod 5)
      have hz1 : z = 1 := by rw [← mul_one z, h10, mul_zero]
      change ψ z = evenQuadCharModFive 2 at h2
      rw [hz1, map_one, hval2] at h2
      norm_num at h2
    · omega
  exact ⟨heven, hnot_odd, hprim_mod⟩

/-- **Sharpness Obstruction 2b (Trivial Zero of Even Characters at `s = 0`)**:
`L(0, χ₅⁺) = 0`, so `dirichletOddArtinPair evenQuadCharModFive` fails `HasOddFunctionalEq`. -/
theorem lFunction_evenQuadCharModFive_zero :
    DirichletCharacter.LFunction evenQuadCharModFive 0 = 0 ∧
      ¬ HasOddFunctionalEq (dirichletOddArtinPair evenQuadCharModFive) := by
  have h0 : DirichletCharacter.LFunction evenQuadCharModFive 0 = 0 := by
    have hdiv := DirichletCharacter.LFunction_eq_completed_div_gammaFactor evenQuadCharModFive 0
      (Or.inr (by norm_num : 5 ≠ 1))
    have hgam := DirichletCharacter.Even.gammaFactor_def
      isEven_and_isPrimitiveMod_evenQuadCharModFive.1 0
    rw [hgam, Complex.Gammaℝ_def, zero_div, Complex.Gamma_zero, mul_zero, div_zero] at hdiv
    exact hdiv
  refine ⟨h0, fun hfe ↦ ?_⟩
  dsimp [HasOddFunctionalEq, dirichletOddArtinPair] at hfe
  exact hfe.2.2.1 h0

/-- **Sharpness Obstruction 3 (Landau-Siegel Exceptional-Zero Lower-Bound Failure)**:
for every fixed conductor `D ≥ 3` and real threshold `M`, there exists `β ∈ (0, 1)` (`1 - β ≠ 0`)
such that the reflected CM height with `ratioOne = -1 / (1 - β)` falls strictly below `M`. -/
theorem siegel_zero_quadCMHeight_unbounded_below (D : ℕ) (hD : 3 ≤ D) (M : ℝ) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ 1 - β ≠ 0 ∧ 0 < Real.log (D : ℝ) ∧
      quadCMMainHeight D + (1 / 2) * (-1 / (1 - β)) < M := by
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  set gap := max 2 (2 * (quadCMMainHeight D - M) + 2)
  have hgap_gt_one : 1 < gap := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hgap_pos : 0 < gap := lt_trans zero_lt_one hgap_gt_one
  have hsub_eq : 1 - (1 - 1 / gap) = 1 / gap := by ring
  refine ⟨1 - 1 / gap, by linarith [(div_lt_one hgap_pos).mpr hgap_gt_one],
    by linarith [one_div_pos.mpr hgap_pos], ?_, hlogD, ?_⟩
  · rw [hsub_eq]
    exact one_div_ne_zero hgap_pos.ne'
  · rw [hsub_eq, show -1 / (1 / gap) = -gap by field_simp [hgap_pos.ne']]
    linarith [le_max_right 2 (2 * (quadCMMainHeight D - M) + 2)]

end NumberTheory.LFunctions.ArtinReflectOne
