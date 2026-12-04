module

public import PaperLib.NumberTheory.Iwasawa.Involution.Basic

import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-!
# Pollack's Half-Cyclotomic Polynomials and Factorial Torsion Quotients

In supersingular Iwasawa theory (Pollack's plus/minus theory), the relative norm transition
polynomial `ν_{p, 0, n}(X) = ∏_{1 ≤ m ≤ n} Φ_{p ^ m}(1 + X)` splits by the parity of the layer
index `m` into the even and odd half-cyclotomic factors

```text
\tilde{ω}_{p, n}^+(X) = ∏_{1 ≤ m ≤ n, 2 ∣ m} Φ_{p ^ m}(1 + X),
\tilde{ω}_{p, n}^-(X) = ∏_{1 ≤ m ≤ n, 2 ∤ m} Φ_{p ^ m}(1 + X),
```

together with the augmented versions `ω_{p, n}^±(X) = X * \tilde{ω}_{p, n}^±(X)`. These yield the
exact factorizations `\tilde{ω}_{p, n}^+ * \tilde{ω}_{p, n}^- = ν_{p, 0, n}` and
`ω_{p, n}^+ * \tilde{ω}_{p, n}^- = \tilde{ω}_{p, n}^+ * ω_{p, n}^- = ω_{p, n}`.

This module develops these half-cyclotomic polynomials and their formal power-series images over
any commutative ring `R`, proving their boundary values, parity step recursions, divisibility,
ring-homomorphism naturality, exact factorizations, constant-term formulas, monicity, exact
degrees, distinguishedness at ideals containing `p`, and invariance up to units under the Iwasawa
involution `Iwasawa.involution R`. It also establishes the general factorial torsion-quotient
isomorphism `R ⧸ (y, π) ≃ₗ[R] (R ⧸ (x * y, π))[y]` over any unique factorization domain `R` when
`x ≠ 0` and either `π = 0 ∧ y ≠ 0` or `IsRelPrime π (x * y)`, together with the `π = 0`
specialization over any integral domain and explicit nontriviality and sharpness witnesses over
`ℤ[X]`.

## Main definitions

* `PaperLib.Iwasawa.tildeOmegaPlusPoly`, `PaperLib.Iwasawa.tildeOmegaMinusPoly`,
  `PaperLib.Iwasawa.omegaPlusPoly`, `PaperLib.Iwasawa.omegaMinusPoly`: Pollack's half-cyclotomic
  polynomials in `R[X]`.
* `PaperLib.Iwasawa.tildeOmegaPlusSeries`, `PaperLib.Iwasawa.tildeOmegaMinusSeries`,
  `PaperLib.Iwasawa.omegaPlusSeries`, `PaperLib.Iwasawa.omegaMinusSeries`: formal power-series
  images in `R⟦X⟧`.
* `PaperLib.Iwasawa.mulQuotToTorsionBy`, `PaperLib.Iwasawa.mulQuotSpanSingletonToTorsionBy`,
  `PaperLib.Iwasawa.quotSpanEquivTorsionBy`, `PaperLib.Iwasawa.quotSpanSingletonEquivTorsionBy`:
  factorial torsion-quotient map and `R`-linear equivalence
  `R ⧸ (y, π) ≃ₗ[R] (R ⧸ (x * y, π))[y]`.

## Main results

* `PaperLib.Iwasawa.tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly`,
  `PaperLib.Iwasawa.tildeOmegaPlusSeries_mul_tildeOmegaMinusSeries`,
  `PaperLib.Iwasawa.X_mul_tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly`,
  `PaperLib.Iwasawa.omegaPlusPoly_mul_tildeOmegaMinusPoly`,
  `PaperLib.Iwasawa.tildeOmegaPlusPoly_mul_omegaMinusPoly` (and power-series counterparts): exact
  half-cyclotomic factorizations of `ν_{p, 0, n}` and `ω_{p, n}`.
* `PaperLib.Iwasawa.eval_zero_tildeOmegaPlusPoly`,
  `PaperLib.Iwasawa.eval_zero_tildeOmegaMinusPoly`,
  `PaperLib.Iwasawa.constantCoeff_tildeOmegaPlusSeries`,
  `PaperLib.Iwasawa.constantCoeff_tildeOmegaMinusSeries`: constant-term evaluations `p ^ (n / 2)`
  and `p ^ ((n + 1) / 2)`.
* `PaperLib.Iwasawa.monic_tildeOmegaPlusPoly`, `PaperLib.Iwasawa.monic_tildeOmegaMinusPoly`,
  `PaperLib.Iwasawa.monic_omegaPlusPoly`, `PaperLib.Iwasawa.monic_omegaMinusPoly`,
  `PaperLib.Iwasawa.natDegree_tildeOmegaPlusPoly`,
  `PaperLib.Iwasawa.natDegree_tildeOmegaMinusPoly`, `PaperLib.Iwasawa.natDegree_omegaPlusPoly`,
  `PaperLib.Iwasawa.natDegree_omegaMinusPoly`,
  `PaperLib.Iwasawa.isDistinguishedAt_tildeOmegaPlusPoly`,
  `PaperLib.Iwasawa.isDistinguishedAt_tildeOmegaMinusPoly`,
  `PaperLib.Iwasawa.isDistinguishedAt_omegaPlusPoly`,
  `PaperLib.Iwasawa.isDistinguishedAt_omegaMinusPoly`: monicity, exact degrees, and
  distinguishedness at ideals containing `p`.
* `PaperLib.Iwasawa.associated_involution_tildeOmegaPlusSeries`,
  `PaperLib.Iwasawa.span_involution_tildeOmegaPlusSeries`,
  `PaperLib.Iwasawa.associated_involution_tildeOmegaMinusSeries`,
  `PaperLib.Iwasawa.span_involution_tildeOmegaMinusSeries`,
  `PaperLib.Iwasawa.associated_involution_omegaPlusSeries`,
  `PaperLib.Iwasawa.span_involution_omegaPlusSeries`,
  `PaperLib.Iwasawa.associated_involution_omegaMinusSeries`,
  `PaperLib.Iwasawa.span_involution_omegaMinusSeries`: stability under `Iwasawa.involution R`.
* `PaperLib.Iwasawa.bijective_mulQuotToTorsionBy`,
  `PaperLib.Iwasawa.bijective_mulQuotSpanSingletonToTorsionBy`: bijectivity of the factorial
  torsion-quotient maps over UFDs and integral domains.

## References

* R. Pollack, *On the p-adic L-function of a modular form at a supersingular prime*,
  Duke Math. J. **118** (2003), 523–558.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. **147**, Princeton Univ. Press, 2000.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren **323**,
  Springer, 2008.
-/

public section

open Polynomial Iwasawa
open scoped PowerSeries

namespace PaperLib.Iwasawa

private lemma filter_Icc_succ_of_pred {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (h : P (n + 1)) :
    (Finset.Icc 1 (n + 1)).filter P = insert (n + 1) ((Finset.Icc 1 n).filter P) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨h1, hle⟩, hm⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨h1, Nat.lt_succ_iff.mp hlt⟩, hm⟩
  · rintro (rfl | ⟨⟨h1, hle⟩, hm⟩)
    · exact ⟨⟨Nat.succ_pos n, le_rfl⟩, h⟩
    · exact ⟨⟨h1, Nat.le_succ_of_le hle⟩, hm⟩

private lemma filter_Icc_succ_of_not_pred {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (h : ¬ P (n + 1)) :
    (Finset.Icc 1 (n + 1)).filter P = (Finset.Icc 1 n).filter P := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, hle⟩, hm⟩
    refine ⟨⟨h1, ?_⟩, hm⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hm h
    · exact Nat.lt_succ_iff.mp hlt
  · rintro ⟨⟨h1, hle⟩, hm⟩
    exact ⟨⟨h1, Nat.le_succ_of_le hle⟩, hm⟩

private lemma not_mem_filter_Icc_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    n + 1 ∉ (Finset.Icc 1 n).filter P := by
  simp

private lemma span_singleton_eq_of_associated {A : Type*} [CommSemiring A] {a b : A}
    (h : Associated a b) : Ideal.span {a} = Ideal.span {b} :=
  le_antisymm (Ideal.span_singleton_le_span_singleton.mpr h.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr h.dvd)

section Definitions

variable (p : ℕ) (R : Type*) [CommRing R]

/-- Pollack's even half-cyclotomic polynomial
`\tilde{ω}_{p, n}^+(X) = ∏_{1 ≤ m ≤ n, 2 ∣ m} Φ_{p ^ m}(X + 1)` over a commutative ring `R`. -/
noncomputable def tildeOmegaPlusPoly (n : ℕ) : R[X] :=
  ∏ m ∈ (Finset.Icc 1 n).filter Even, (Polynomial.cyclotomic (p ^ m) R).comp (Polynomial.X + 1)

/-- Pollack's odd half-cyclotomic polynomial
`\tilde{ω}_{p, n}^-(X) = ∏_{1 ≤ m ≤ n, 2 ∤ m} Φ_{p ^ m}(X + 1)` over a commutative ring `R`. -/
noncomputable def tildeOmegaMinusPoly (n : ℕ) : R[X] :=
  ∏ m ∈ (Finset.Icc 1 n).filter Odd, (Polynomial.cyclotomic (p ^ m) R).comp (Polynomial.X + 1)

/-- Pollack's augmented even polynomial `ω_{p, n}^+(X) = X * \tilde{ω}_{p, n}^+(X)` over a
commutative ring `R`. -/
noncomputable def omegaPlusPoly (n : ℕ) : R[X] :=
  Polynomial.X * tildeOmegaPlusPoly p R n

/-- Pollack's augmented odd polynomial `ω_{p, n}^-(X) = X * \tilde{ω}_{p, n}^-(X)` over a
commutative ring `R`. -/
noncomputable def omegaMinusPoly (n : ℕ) : R[X] :=
  Polynomial.X * tildeOmegaMinusPoly p R n

/-- Formal power-series image of `PaperLib.Iwasawa.tildeOmegaPlusPoly p R n` in `R⟦X⟧`. -/
noncomputable def tildeOmegaPlusSeries (n : ℕ) : R⟦X⟧ :=
  ((tildeOmegaPlusPoly p R n : R[X]) : R⟦X⟧)

/-- Formal power-series image of `Iwasawa.tildeOmegaMinusPoly p R n` in `R⟦X⟧`. -/
noncomputable def tildeOmegaMinusSeries (n : ℕ) : R⟦X⟧ :=
  ((tildeOmegaMinusPoly p R n : R[X]) : R⟦X⟧)

/-- Formal power-series image of `Iwasawa.omegaPlusPoly p R n` in `R⟦X⟧`. -/
noncomputable def omegaPlusSeries (n : ℕ) : R⟦X⟧ :=
  ((omegaPlusPoly p R n : R[X]) : R⟦X⟧)

/-- Formal power-series image of `Iwasawa.omegaMinusPoly p R n` in `R⟦X⟧`. -/
noncomputable def omegaMinusSeries (n : ℕ) : R⟦X⟧ :=
  ((omegaMinusPoly p R n : R[X]) : R⟦X⟧)

theorem tildeOmegaPlusPoly_def (n : ℕ) :
    tildeOmegaPlusPoly p R n =
      ∏ m ∈ (Finset.Icc 1 n).filter Even,
        (Polynomial.cyclotomic (p ^ m) R).comp (Polynomial.X + 1) := by
  rfl

theorem tildeOmegaMinusPoly_def (n : ℕ) :
    tildeOmegaMinusPoly p R n =
      ∏ m ∈ (Finset.Icc 1 n).filter Odd,
        (Polynomial.cyclotomic (p ^ m) R).comp (Polynomial.X + 1) := by
  rfl

theorem omegaPlusPoly_def (n : ℕ) :
    omegaPlusPoly p R n = Polynomial.X * tildeOmegaPlusPoly p R n := by
  rfl

theorem omegaMinusPoly_def (n : ℕ) :
    omegaMinusPoly p R n = Polynomial.X * tildeOmegaMinusPoly p R n := by
  rfl

theorem tildeOmegaPlusSeries_def (n : ℕ) :
    tildeOmegaPlusSeries p R n = ((tildeOmegaPlusPoly p R n : R[X]) : R⟦X⟧) := by
  rfl

theorem tildeOmegaMinusSeries_def (n : ℕ) :
    tildeOmegaMinusSeries p R n = ((tildeOmegaMinusPoly p R n : R[X]) : R⟦X⟧) := by
  rfl

theorem omegaPlusSeries_def (n : ℕ) :
    omegaPlusSeries p R n = ((omegaPlusPoly p R n : R[X]) : R⟦X⟧) := by
  rfl

theorem omegaMinusSeries_def (n : ℕ) :
    omegaMinusSeries p R n = ((omegaMinusPoly p R n : R[X]) : R⟦X⟧) := by
  rfl

@[simp, norm_cast, grind =]
theorem coe_tildeOmegaPlusPoly (n : ℕ) :
    ((tildeOmegaPlusPoly p R n : R[X]) : R⟦X⟧) = tildeOmegaPlusSeries p R n := by
  rfl

@[simp, norm_cast, grind =]
theorem coe_tildeOmegaMinusPoly (n : ℕ) :
    ((tildeOmegaMinusPoly p R n : R[X]) : R⟦X⟧) = tildeOmegaMinusSeries p R n := by
  rfl

@[simp, norm_cast, grind =]
theorem coe_omegaPlusPoly (n : ℕ) :
    ((omegaPlusPoly p R n : R[X]) : R⟦X⟧) = omegaPlusSeries p R n := by
  rfl

@[simp, norm_cast, grind =]
theorem coe_omegaMinusPoly (n : ℕ) :
    ((omegaMinusPoly p R n : R[X]) : R⟦X⟧) = omegaMinusSeries p R n := by
  rfl

/-- Explicit factorization `ω_{p, n}^+(X) = X * \tilde{ω}_{p, n}^+(X)` in `R⟦X⟧`. -/
theorem omegaPlusSeries_eq_X_mul (n : ℕ) :
    omegaPlusSeries p R n = PowerSeries.X * tildeOmegaPlusSeries p R n := by
  rw [omegaPlusSeries_def, omegaPlusPoly_def, Polynomial.coe_mul, Polynomial.coe_X,
    coe_tildeOmegaPlusPoly]

/-- Explicit factorization `ω_{p, n}^-(X) = X * \tilde{ω}_{p, n}^-(X)` in `R⟦X⟧`. -/
theorem omegaMinusSeries_eq_X_mul (n : ℕ) :
    omegaMinusSeries p R n = PowerSeries.X * tildeOmegaMinusSeries p R n := by
  rw [omegaMinusSeries_def, omegaMinusPoly_def, Polynomial.coe_mul, Polynomial.coe_X,
    coe_tildeOmegaMinusPoly]

end Definitions

section BoundaryStepNaturality

variable (p : ℕ) (R : Type*) [CommRing R]

@[simp, grind =]
theorem tildeOmegaPlusPoly_zero : tildeOmegaPlusPoly p R 0 = 1 := by
  rw [tildeOmegaPlusPoly_def]
  simp

@[simp, grind =]
theorem tildeOmegaMinusPoly_zero : tildeOmegaMinusPoly p R 0 = 1 := by
  rw [tildeOmegaMinusPoly_def]
  simp

@[simp, grind =]
theorem omegaPlusPoly_zero : omegaPlusPoly p R 0 = Polynomial.X := by
  rw [omegaPlusPoly_def, tildeOmegaPlusPoly_zero, mul_one]

@[simp, grind =]
theorem omegaMinusPoly_zero : omegaMinusPoly p R 0 = Polynomial.X := by
  rw [omegaMinusPoly_def, tildeOmegaMinusPoly_zero, mul_one]

@[simp, grind =]
theorem tildeOmegaPlusSeries_zero : tildeOmegaPlusSeries p R 0 = 1 := by
  rw [tildeOmegaPlusSeries_def, tildeOmegaPlusPoly_zero, Polynomial.coe_one]

@[simp, grind =]
theorem tildeOmegaMinusSeries_zero : tildeOmegaMinusSeries p R 0 = 1 := by
  rw [tildeOmegaMinusSeries_def, tildeOmegaMinusPoly_zero, Polynomial.coe_one]

@[simp, grind =]
theorem omegaPlusSeries_zero : omegaPlusSeries p R 0 = PowerSeries.X := by
  rw [omegaPlusSeries_def, omegaPlusPoly_zero, Polynomial.coe_X]

@[simp, grind =]
theorem omegaMinusSeries_zero : omegaMinusSeries p R 0 = PowerSeries.X := by
  rw [omegaMinusSeries_def, omegaMinusPoly_zero, Polynomial.coe_X]

@[simp, grind =]
theorem tildeOmegaPlusPoly_one : tildeOmegaPlusPoly p R 1 = 1 := by
  rw [tildeOmegaPlusPoly_def, show (Finset.Icc 1 1).filter Even = ∅ by decide, Finset.prod_empty]

/-- At level `1`, `\tilde{ω}_{p, 1}^-(X) = Φ_p(X + 1)`. -/
theorem tildeOmegaMinusPoly_one :
    tildeOmegaMinusPoly p R 1 = (Polynomial.cyclotomic p R).comp (Polynomial.X + 1) := by
  rw [tildeOmegaMinusPoly_def, show (Finset.Icc 1 1).filter Odd = {1} by decide,
    Finset.prod_singleton, pow_one]

@[simp, grind =]
theorem omegaPlusPoly_one : omegaPlusPoly p R 1 = Polynomial.X := by
  rw [omegaPlusPoly_def, tildeOmegaPlusPoly_one, mul_one]

/-- At level `1`, `ω_{p, 1}^-(X) = X * Φ_p(X + 1)`. -/
theorem omegaMinusPoly_one :
    omegaMinusPoly p R 1 = Polynomial.X * (Polynomial.cyclotomic p R).comp (Polynomial.X + 1) := by
  rw [omegaMinusPoly_def, tildeOmegaMinusPoly_one]

@[simp, grind =]
theorem tildeOmegaPlusSeries_one : tildeOmegaPlusSeries p R 1 = 1 := by
  rw [tildeOmegaPlusSeries_def, tildeOmegaPlusPoly_one, Polynomial.coe_one]

/-- At level `1`, `\tilde{ω}_{p, 1}^-(X) = Φ_p(X + 1)` in `R⟦X⟧`. -/
theorem tildeOmegaMinusSeries_one :
    tildeOmegaMinusSeries p R 1 =
      (((Polynomial.cyclotomic p R).comp (Polynomial.X + 1) : R[X]) : R⟦X⟧) := by
  rw [tildeOmegaMinusSeries_def, tildeOmegaMinusPoly_one]

@[simp, grind =]
theorem omegaPlusSeries_one : omegaPlusSeries p R 1 = PowerSeries.X := by
  rw [omegaPlusSeries_def, omegaPlusPoly_one, Polynomial.coe_X]

/-- At level `1`, `ω_{p, 1}^-(X) = X * Φ_p(X + 1)` in `R⟦X⟧`. -/
theorem omegaMinusSeries_one :
    omegaMinusSeries p R 1 =
      PowerSeries.X * (((Polynomial.cyclotomic p R).comp (Polynomial.X + 1) : R[X]) : R⟦X⟧) := by
  rw [omegaMinusSeries_eq_X_mul, tildeOmegaMinusSeries_one]

/-- Even step recursion for `\tilde{ω}_{p, n + 1}^+` in `R[X]`. -/
theorem tildeOmegaPlusPoly_succ_of_even {n : ℕ} (h : Even (n + 1)) :
    tildeOmegaPlusPoly p R (n + 1) =
      tildeOmegaPlusPoly p R n *
        (Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.X + 1) := by
  rw [tildeOmegaPlusPoly_def, tildeOmegaPlusPoly_def, filter_Icc_succ_of_pred h,
    Finset.prod_insert (not_mem_filter_Icc_succ Even n), mul_comm]

/-- Even step invariance for `\tilde{ω}_{p, n + 1}^-` in `R[X]`. -/
theorem tildeOmegaMinusPoly_succ_of_even {n : ℕ} (h : Even (n + 1)) :
    tildeOmegaMinusPoly p R (n + 1) = tildeOmegaMinusPoly p R n := by
  rw [tildeOmegaMinusPoly_def, tildeOmegaMinusPoly_def,
    filter_Icc_succ_of_not_pred (Nat.not_odd_iff_even.mpr h)]

/-- Odd step invariance for `\tilde{ω}_{p, n + 1}^+` in `R[X]`. -/
theorem tildeOmegaPlusPoly_succ_of_odd {n : ℕ} (h : Odd (n + 1)) :
    tildeOmegaPlusPoly p R (n + 1) = tildeOmegaPlusPoly p R n := by
  rw [tildeOmegaPlusPoly_def, tildeOmegaPlusPoly_def,
    filter_Icc_succ_of_not_pred (Nat.not_even_iff_odd.mpr h)]

/-- Odd step recursion for `\tilde{ω}_{p, n + 1}^-` in `R[X]`. -/
theorem tildeOmegaMinusPoly_succ_of_odd {n : ℕ} (h : Odd (n + 1)) :
    tildeOmegaMinusPoly p R (n + 1) =
      tildeOmegaMinusPoly p R n *
        (Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.X + 1) := by
  rw [tildeOmegaMinusPoly_def, tildeOmegaMinusPoly_def, filter_Icc_succ_of_pred h,
    Finset.prod_insert (not_mem_filter_Icc_succ Odd n), mul_comm]

/-- Even step recursion for `ω_{p, n + 1}^+` in `R[X]`. -/
theorem omegaPlusPoly_succ_of_even {n : ℕ} (h : Even (n + 1)) :
    omegaPlusPoly p R (n + 1) =
      omegaPlusPoly p R n * (Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.X + 1) := by
  rw [omegaPlusPoly_def, omegaPlusPoly_def, tildeOmegaPlusPoly_succ_of_even p R h, mul_assoc]

/-- Even step invariance for `ω_{p, n + 1}^-` in `R[X]`. -/
theorem omegaMinusPoly_succ_of_even {n : ℕ} (h : Even (n + 1)) :
    omegaMinusPoly p R (n + 1) = omegaMinusPoly p R n := by
  rw [omegaMinusPoly_def, omegaMinusPoly_def, tildeOmegaMinusPoly_succ_of_even p R h]

/-- Odd step invariance for `ω_{p, n + 1}^+` in `R[X]`. -/
theorem omegaPlusPoly_succ_of_odd {n : ℕ} (h : Odd (n + 1)) :
    omegaPlusPoly p R (n + 1) = omegaPlusPoly p R n := by
  rw [omegaPlusPoly_def, omegaPlusPoly_def, tildeOmegaPlusPoly_succ_of_odd p R h]

/-- Odd step recursion for `ω_{p, n + 1}^-` in `R[X]`. -/
theorem omegaMinusPoly_succ_of_odd {n : ℕ} (h : Odd (n + 1)) :
    omegaMinusPoly p R (n + 1) =
      omegaMinusPoly p R n * (Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.X + 1) := by
  rw [omegaMinusPoly_def, omegaMinusPoly_def, tildeOmegaMinusPoly_succ_of_odd p R h, mul_assoc]

/-- Even step recursion for `\tilde{ω}_{p, n + 1}^+` in `R⟦X⟧`. -/
theorem tildeOmegaPlusSeries_succ_of_even {n : ℕ} (h : Even (n + 1)) :
    tildeOmegaPlusSeries p R (n + 1) =
      tildeOmegaPlusSeries p R n *
        (((Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.X + 1) : R[X]) : R⟦X⟧) := by
  rw [tildeOmegaPlusSeries_def, tildeOmegaPlusPoly_succ_of_even p R h, Polynomial.coe_mul,
    coe_tildeOmegaPlusPoly]

/-- Even step invariance for `\tilde{ω}_{p, n + 1}^-` in `R⟦X⟧`. -/
theorem tildeOmegaMinusSeries_succ_of_even {n : ℕ} (h : Even (n + 1)) :
    tildeOmegaMinusSeries p R (n + 1) = tildeOmegaMinusSeries p R n := by
  rw [tildeOmegaMinusSeries_def, tildeOmegaMinusPoly_succ_of_even p R h, coe_tildeOmegaMinusPoly]

/-- Odd step invariance for `\tilde{ω}_{p, n + 1}^+` in `R⟦X⟧`. -/
theorem tildeOmegaPlusSeries_succ_of_odd {n : ℕ} (h : Odd (n + 1)) :
    tildeOmegaPlusSeries p R (n + 1) = tildeOmegaPlusSeries p R n := by
  rw [tildeOmegaPlusSeries_def, tildeOmegaPlusPoly_succ_of_odd p R h, coe_tildeOmegaPlusPoly]

/-- Odd step recursion for `\tilde{ω}_{p, n + 1}^-` in `R⟦X⟧`. -/
theorem tildeOmegaMinusSeries_succ_of_odd {n : ℕ} (h : Odd (n + 1)) :
    tildeOmegaMinusSeries p R (n + 1) =
      tildeOmegaMinusSeries p R n *
        (((Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.X + 1) : R[X]) : R⟦X⟧) := by
  rw [tildeOmegaMinusSeries_def, tildeOmegaMinusPoly_succ_of_odd p R h, Polynomial.coe_mul,
    coe_tildeOmegaMinusPoly]

/-- Even step recursion for `ω_{p, n + 1}^+` in `R⟦X⟧`. -/
theorem omegaPlusSeries_succ_of_even {n : ℕ} (h : Even (n + 1)) :
    omegaPlusSeries p R (n + 1) =
      omegaPlusSeries p R n *
        (((Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.X + 1) : R[X]) : R⟦X⟧) := by
  rw [omegaPlusSeries_def, omegaPlusPoly_succ_of_even p R h, Polynomial.coe_mul, coe_omegaPlusPoly]

/-- Even step invariance for `ω_{p, n + 1}^-` in `R⟦X⟧`. -/
theorem omegaMinusSeries_succ_of_even {n : ℕ} (h : Even (n + 1)) :
    omegaMinusSeries p R (n + 1) = omegaMinusSeries p R n := by
  rw [omegaMinusSeries_def, omegaMinusPoly_succ_of_even p R h, coe_omegaMinusPoly]

/-- Odd step invariance for `ω_{p, n + 1}^+` in `R⟦X⟧`. -/
theorem omegaPlusSeries_succ_of_odd {n : ℕ} (h : Odd (n + 1)) :
    omegaPlusSeries p R (n + 1) = omegaPlusSeries p R n := by
  rw [omegaPlusSeries_def, omegaPlusPoly_succ_of_odd p R h, coe_omegaPlusPoly]

/-- Odd step recursion for `ω_{p, n + 1}^-` in `R⟦X⟧`. -/
theorem omegaMinusSeries_succ_of_odd {n : ℕ} (h : Odd (n + 1)) :
    omegaMinusSeries p R (n + 1) =
      omegaMinusSeries p R n *
        (((Polynomial.cyclotomic (p ^ (n + 1)) R).comp (Polynomial.X + 1) : R[X]) : R⟦X⟧) := by
  rw [omegaMinusSeries_def, omegaMinusPoly_succ_of_odd p R h, Polynomial.coe_mul,
    coe_omegaMinusPoly]

/-- For `m ≤ n`, `\tilde{ω}_{p, m}^+` divides `\tilde{ω}_{p, n}^+` in `R[X]`. -/
theorem tildeOmegaPlusPoly_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    tildeOmegaPlusPoly p R m ∣ tildeOmegaPlusPoly p R n := by
  rw [tildeOmegaPlusPoly_def, tildeOmegaPlusPoly_def]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

/-- For `m ≤ n`, `\tilde{ω}_{p, m}^-` divides `\tilde{ω}_{p, n}^-` in `R[X]`. -/
theorem tildeOmegaMinusPoly_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    tildeOmegaMinusPoly p R m ∣ tildeOmegaMinusPoly p R n := by
  rw [tildeOmegaMinusPoly_def, tildeOmegaMinusPoly_def]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

/-- For `m ≤ n`, `ω_{p, m}^+` divides `ω_{p, n}^+` in `R[X]`. -/
theorem omegaPlusPoly_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    omegaPlusPoly p R m ∣ omegaPlusPoly p R n := by
  rw [omegaPlusPoly_def, omegaPlusPoly_def]
  exact mul_dvd_mul_left Polynomial.X (tildeOmegaPlusPoly_dvd_of_le p R h)

/-- For `m ≤ n`, `ω_{p, m}^-` divides `ω_{p, n}^-` in `R[X]`. -/
theorem omegaMinusPoly_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    omegaMinusPoly p R m ∣ omegaMinusPoly p R n := by
  rw [omegaMinusPoly_def, omegaMinusPoly_def]
  exact mul_dvd_mul_left Polynomial.X (tildeOmegaMinusPoly_dvd_of_le p R h)

/-- For `m ≤ n`, `\tilde{ω}_{p, m}^+` divides `\tilde{ω}_{p, n}^+` in `R⟦X⟧`. -/
theorem tildeOmegaPlusSeries_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    tildeOmegaPlusSeries p R m ∣ tildeOmegaPlusSeries p R n := by
  obtain ⟨q, hq⟩ := tildeOmegaPlusPoly_dvd_of_le p R h
  exact ⟨(q : R⟦X⟧), by
    rw [tildeOmegaPlusSeries_def, hq, Polynomial.coe_mul, coe_tildeOmegaPlusPoly]⟩

/-- For `m ≤ n`, `\tilde{ω}_{p, m}^-` divides `\tilde{ω}_{p, n}^-` in `R⟦X⟧`. -/
theorem tildeOmegaMinusSeries_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    tildeOmegaMinusSeries p R m ∣ tildeOmegaMinusSeries p R n := by
  obtain ⟨q, hq⟩ := tildeOmegaMinusPoly_dvd_of_le p R h
  exact ⟨(q : R⟦X⟧), by
    rw [tildeOmegaMinusSeries_def, hq, Polynomial.coe_mul, coe_tildeOmegaMinusPoly]⟩

/-- For `m ≤ n`, `ω_{p, m}^+` divides `ω_{p, n}^+` in `R⟦X⟧`. -/
theorem omegaPlusSeries_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    omegaPlusSeries p R m ∣ omegaPlusSeries p R n := by
  rw [omegaPlusSeries_eq_X_mul, omegaPlusSeries_eq_X_mul]
  exact mul_dvd_mul_left PowerSeries.X (tildeOmegaPlusSeries_dvd_of_le p R h)

/-- For `m ≤ n`, `ω_{p, m}^-` divides `ω_{p, n}^-` in `R⟦X⟧`. -/
theorem omegaMinusSeries_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    omegaMinusSeries p R m ∣ omegaMinusSeries p R n := by
  rw [omegaMinusSeries_eq_X_mul, omegaMinusSeries_eq_X_mul]
  exact mul_dvd_mul_left PowerSeries.X (tildeOmegaMinusSeries_dvd_of_le p R h)

variable {R} {S : Type*} [CommRing S]

@[simp, grind =]
theorem map_tildeOmegaPlusPoly (f : R →+* S) (n : ℕ) :
    (tildeOmegaPlusPoly p R n).map f = tildeOmegaPlusPoly p S n := by
  rw [tildeOmegaPlusPoly_def, tildeOmegaPlusPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one]

@[simp, grind =]
theorem map_tildeOmegaMinusPoly (f : R →+* S) (n : ℕ) :
    (tildeOmegaMinusPoly p R n).map f = tildeOmegaMinusPoly p S n := by
  rw [tildeOmegaMinusPoly_def, tildeOmegaMinusPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one]

@[simp, grind =]
theorem map_omegaPlusPoly (f : R →+* S) (n : ℕ) :
    (omegaPlusPoly p R n).map f = omegaPlusPoly p S n := by
  rw [omegaPlusPoly_def, omegaPlusPoly_def, Polynomial.map_mul, Polynomial.map_X,
    map_tildeOmegaPlusPoly]

@[simp, grind =]
theorem map_omegaMinusPoly (f : R →+* S) (n : ℕ) :
    (omegaMinusPoly p R n).map f = omegaMinusPoly p S n := by
  rw [omegaMinusPoly_def, omegaMinusPoly_def, Polynomial.map_mul, Polynomial.map_X,
    map_tildeOmegaMinusPoly]

@[simp, grind =]
theorem map_tildeOmegaPlusSeries (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (tildeOmegaPlusSeries p R n) = tildeOmegaPlusSeries p S n := by
  rw [tildeOmegaPlusSeries_def, ← Polynomial.polynomial_map_coe, map_tildeOmegaPlusPoly,
    coe_tildeOmegaPlusPoly]

@[simp, grind =]
theorem map_tildeOmegaMinusSeries (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (tildeOmegaMinusSeries p R n) = tildeOmegaMinusSeries p S n := by
  rw [tildeOmegaMinusSeries_def, ← Polynomial.polynomial_map_coe, map_tildeOmegaMinusPoly,
    coe_tildeOmegaMinusPoly]

@[simp, grind =]
theorem map_omegaPlusSeries (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (omegaPlusSeries p R n) = omegaPlusSeries p S n := by
  rw [omegaPlusSeries_def, ← Polynomial.polynomial_map_coe, map_omegaPlusPoly, coe_omegaPlusPoly]

@[simp, grind =]
theorem map_omegaMinusSeries (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (omegaMinusSeries p R n) = omegaMinusSeries p S n := by
  rw [omegaMinusSeries_def, ← Polynomial.polynomial_map_coe, map_omegaMinusPoly,
    coe_omegaMinusPoly]

variable (R)

/-- Exact half-cyclotomic factorization `\tilde{ω}_{p, n}^+ * \tilde{ω}_{p, n}^- = ν_{p, 0, n}`
in `R[X]`. -/
theorem tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly (n : ℕ) :
    tildeOmegaPlusPoly p R n * tildeOmegaMinusPoly p R n = nuPoly p R 0 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nuPoly_succ_right p R (Nat.zero_le n)]
    rcases Nat.even_or_odd (n + 1) with he | ho
    · rw [tildeOmegaPlusPoly_succ_of_even p R he, tildeOmegaMinusPoly_succ_of_even p R he,
        mul_right_comm, ih]
    · rw [tildeOmegaPlusPoly_succ_of_odd p R ho, tildeOmegaMinusPoly_succ_of_odd p R ho,
        ← mul_assoc, ih]

/-- Exact half-cyclotomic factorization `\tilde{ω}_{p, n}^+ * \tilde{ω}_{p, n}^- = ν_{p, 0, n}`
in `R⟦X⟧`. -/
theorem tildeOmegaPlusSeries_mul_tildeOmegaMinusSeries (n : ℕ) :
    tildeOmegaPlusSeries p R n * tildeOmegaMinusSeries p R n = nuSeries p R 0 n := by
  rw [tildeOmegaPlusSeries_def, tildeOmegaMinusSeries_def, ← Polynomial.coe_mul,
    tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly, coe_nuPoly]

@[simp, grind =]
theorem eval_zero_omegaPlusPoly (n : ℕ) : (omegaPlusPoly p R n).eval 0 = 0 := by
  rw [omegaPlusPoly_def, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

@[simp, grind =]
theorem eval_zero_omegaMinusPoly (n : ℕ) : (omegaMinusPoly p R n).eval 0 = 0 := by
  rw [omegaMinusPoly_def, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

@[simp, grind =]
theorem coeff_zero_omegaPlusPoly (n : ℕ) : (omegaPlusPoly p R n).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_omegaPlusPoly]

@[simp, grind =]
theorem coeff_zero_omegaMinusPoly (n : ℕ) : (omegaMinusPoly p R n).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_omegaMinusPoly]

@[simp, grind =]
theorem constantCoeff_omegaPlusSeries (n : ℕ) :
    PowerSeries.constantCoeff (omegaPlusSeries p R n) = 0 := by
  rw [omegaPlusSeries_def, Polynomial.constantCoeff_coe, coeff_zero_omegaPlusPoly]

@[simp, grind =]
theorem constantCoeff_omegaMinusSeries (n : ℕ) :
    PowerSeries.constantCoeff (omegaMinusSeries p R n) = 0 := by
  rw [omegaMinusSeries_def, Polynomial.constantCoeff_coe, coeff_zero_omegaMinusPoly]

/-- Over any commutative ring `R`, `\tilde{ω}_{p, n}^+` is monic. -/
theorem monic_tildeOmegaPlusPoly (n : ℕ) : (tildeOmegaPlusPoly p R n).Monic := by
  rw [tildeOmegaPlusPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun m _ ↦
    Polynomial.monic_cyclotomic_comp_X_add_one (p ^ m)

/-- Over any commutative ring `R`, `\tilde{ω}_{p, n}^-` is monic. -/
theorem monic_tildeOmegaMinusPoly (n : ℕ) : (tildeOmegaMinusPoly p R n).Monic := by
  rw [tildeOmegaMinusPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun m _ ↦
    Polynomial.monic_cyclotomic_comp_X_add_one (p ^ m)

/-- Over any commutative ring `R`, `ω_{p, n}^+` is monic. -/
theorem monic_omegaPlusPoly (n : ℕ) : (omegaPlusPoly p R n).Monic := by
  rw [omegaPlusPoly_def]
  exact Polynomial.monic_X.mul (monic_tildeOmegaPlusPoly p R n)

/-- Over any commutative ring `R`, `ω_{p, n}^-` is monic. -/
theorem monic_omegaMinusPoly (n : ℕ) : (omegaMinusPoly p R n).Monic := by
  rw [omegaMinusPoly_def]
  exact Polynomial.monic_X.mul (monic_tildeOmegaMinusPoly p R n)

/-- Over a nontrivial commutative ring `R`, `\tilde{ω}_{p, n}^+` has `natDegree` equal to
`∑_{1 ≤ m ≤ n, 2 ∣ m} φ(p ^ m)`. -/
theorem natDegree_tildeOmegaPlusPoly [Nontrivial R] (n : ℕ) :
    (tildeOmegaPlusPoly p R n).natDegree =
      ∑ m ∈ (Finset.Icc 1 n).filter Even, (p ^ m).totient := by
  rw [tildeOmegaPlusPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun m _ ↦
      Polynomial.monic_cyclotomic_comp_X_add_one (p ^ m)]
  exact Finset.sum_congr rfl fun m _ ↦ Polynomial.natDegree_cyclotomic_comp_X_add_one (p ^ m)

/-- Over a nontrivial commutative ring `R`, `\tilde{ω}_{p, n}^-` has `natDegree` equal to
`∑_{1 ≤ m ≤ n, 2 ∤ m} φ(p ^ m)`. -/
theorem natDegree_tildeOmegaMinusPoly [Nontrivial R] (n : ℕ) :
    (tildeOmegaMinusPoly p R n).natDegree =
      ∑ m ∈ (Finset.Icc 1 n).filter Odd, (p ^ m).totient := by
  rw [tildeOmegaMinusPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun m _ ↦
      Polynomial.monic_cyclotomic_comp_X_add_one (p ^ m)]
  exact Finset.sum_congr rfl fun m _ ↦ Polynomial.natDegree_cyclotomic_comp_X_add_one (p ^ m)

/-- Over a nontrivial commutative ring `R`, `ω_{p, n}^+` has `natDegree` equal to
`1 + ∑_{1 ≤ m ≤ n, 2 ∣ m} φ(p ^ m)`. -/
theorem natDegree_omegaPlusPoly [Nontrivial R] (n : ℕ) :
    (omegaPlusPoly p R n).natDegree =
      1 + ∑ m ∈ (Finset.Icc 1 n).filter Even, (p ^ m).totient := by
  rw [omegaPlusPoly_def, Polynomial.monic_X.natDegree_mul (monic_tildeOmegaPlusPoly p R n),
    Polynomial.natDegree_X, natDegree_tildeOmegaPlusPoly]

/-- Over a nontrivial commutative ring `R`, `ω_{p, n}^-` has `natDegree` equal to
`1 + ∑_{1 ≤ m ≤ n, 2 ∤ m} φ(p ^ m)`. -/
theorem natDegree_omegaMinusPoly [Nontrivial R] (n : ℕ) :
    (omegaMinusPoly p R n).natDegree =
      1 + ∑ m ∈ (Finset.Icc 1 n).filter Odd, (p ^ m).totient := by
  rw [omegaMinusPoly_def, Polynomial.monic_X.natDegree_mul (monic_tildeOmegaMinusPoly p R n),
    Polynomial.natDegree_X, natDegree_tildeOmegaMinusPoly]

/-- Over a nontrivial commutative ring `R`, exact degree of `\tilde{ω}_{p, n}^+`. -/
theorem degree_tildeOmegaPlusPoly [Nontrivial R] (n : ℕ) :
    (tildeOmegaPlusPoly p R n).degree =
      ((∑ m ∈ (Finset.Icc 1 n).filter Even, (p ^ m).totient : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_tildeOmegaPlusPoly p R n).ne_zero,
    natDegree_tildeOmegaPlusPoly]

/-- Over a nontrivial commutative ring `R`, exact degree of `\tilde{ω}_{p, n}^-`. -/
theorem degree_tildeOmegaMinusPoly [Nontrivial R] (n : ℕ) :
    (tildeOmegaMinusPoly p R n).degree =
      ((∑ m ∈ (Finset.Icc 1 n).filter Odd, (p ^ m).totient : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_tildeOmegaMinusPoly p R n).ne_zero,
    natDegree_tildeOmegaMinusPoly]

/-- Over a nontrivial commutative ring `R`, exact degree of `ω_{p, n}^+`. -/
theorem degree_omegaPlusPoly [Nontrivial R] (n : ℕ) :
    (omegaPlusPoly p R n).degree =
      ((1 + ∑ m ∈ (Finset.Icc 1 n).filter Even, (p ^ m).totient : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_omegaPlusPoly p R n).ne_zero, natDegree_omegaPlusPoly]

/-- Over a nontrivial commutative ring `R`, exact degree of `ω_{p, n}^-`. -/
theorem degree_omegaMinusPoly [Nontrivial R] (n : ℕ) :
    (omegaMinusPoly p R n).degree =
      ((1 + ∑ m ∈ (Finset.Icc 1 n).filter Odd, (p ^ m).totient : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_omegaMinusPoly p R n).ne_zero, natDegree_omegaMinusPoly]

end BoundaryStepNaturality

section PrimeIdentities

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]

/-- Full factorization `X * \tilde{ω}_{p, n}^+ * \tilde{ω}_{p, n}^- = ω_{p, n}` in `R[X]`. -/
theorem X_mul_tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly (n : ℕ) :
    Polynomial.X * tildeOmegaPlusPoly p R n * tildeOmegaMinusPoly p R n = omegaPoly p R n := by
  rw [mul_assoc, tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly, mul_comm, ← omegaPoly_zero p R,
    nuPoly_mul_omegaPoly p R (Nat.zero_le n)]

/-- Full factorization `ω_{p, n}^+ * \tilde{ω}_{p, n}^- = ω_{p, n}` in `R[X]`. -/
theorem omegaPlusPoly_mul_tildeOmegaMinusPoly (n : ℕ) :
    omegaPlusPoly p R n * tildeOmegaMinusPoly p R n = omegaPoly p R n := by
  rw [omegaPlusPoly_def, X_mul_tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly]

/-- Full factorization `\tilde{ω}_{p, n}^+ * ω_{p, n}^- = ω_{p, n}` in `R[X]`. -/
theorem tildeOmegaPlusPoly_mul_omegaMinusPoly (n : ℕ) :
    tildeOmegaPlusPoly p R n * omegaMinusPoly p R n = omegaPoly p R n := by
  rw [omegaMinusPoly_def, mul_left_comm, ← mul_assoc,
    X_mul_tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly]

/-- Full factorization `X * \tilde{ω}_{p, n}^+ * \tilde{ω}_{p, n}^- = ω_{p, n}` in `R⟦X⟧`. -/
theorem X_mul_tildeOmegaPlusSeries_mul_tildeOmegaMinusSeries (n : ℕ) :
    PowerSeries.X * tildeOmegaPlusSeries p R n * tildeOmegaMinusSeries p R n =
      omegaSeries p R n := by
  rw [mul_assoc, tildeOmegaPlusSeries_mul_tildeOmegaMinusSeries, mul_comm, ← omegaSeries_zero p R,
    nuSeries_mul_omegaSeries p R (Nat.zero_le n)]

/-- Full factorization `ω_{p, n}^+ * \tilde{ω}_{p, n}^- = ω_{p, n}` in `R⟦X⟧`. -/
theorem omegaPlusSeries_mul_tildeOmegaMinusSeries (n : ℕ) :
    omegaPlusSeries p R n * tildeOmegaMinusSeries p R n = omegaSeries p R n := by
  rw [omegaPlusSeries_eq_X_mul, X_mul_tildeOmegaPlusSeries_mul_tildeOmegaMinusSeries]

/-- Full factorization `\tilde{ω}_{p, n}^+ * ω_{p, n}^- = ω_{p, n}` in `R⟦X⟧`. -/
theorem tildeOmegaPlusSeries_mul_omegaMinusSeries (n : ℕ) :
    tildeOmegaPlusSeries p R n * omegaMinusSeries p R n = omegaSeries p R n := by
  rw [omegaMinusSeries_eq_X_mul, mul_left_comm, ← mul_assoc,
    X_mul_tildeOmegaPlusSeries_mul_tildeOmegaMinusSeries]

/-- Evaluating `\tilde{ω}_{p, n}^+(X)` at `X = 0` yields `p ^ (n / 2)`. -/
@[simp, grind =]
theorem eval_zero_tildeOmegaPlusPoly (n : ℕ) :
    (tildeOmegaPlusPoly p R n).eval 0 = (p : R) ^ (n / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.even_or_odd (n + 1) with he | ho
    · have hdiv : (n + 1) / 2 = n / 2 + 1 := by
        obtain ⟨k, hk⟩ := he
        omega
      rw [tildeOmegaPlusPoly_succ_of_even p R he, Polynomial.eval_mul, ih,
        ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero_cyclotomic_prime_pow_comp_X_add_one, hdiv, pow_succ]
    · have hdiv : (n + 1) / 2 = n / 2 := by
        obtain ⟨k, hk⟩ := ho
        omega
      rw [tildeOmegaPlusPoly_succ_of_odd p R ho, ih, hdiv]

/-- Evaluating `\tilde{ω}_{p, n}^-(X)` at `X = 0` yields `p ^ ((n + 1) / 2)`. -/
@[simp, grind =]
theorem eval_zero_tildeOmegaMinusPoly (n : ℕ) :
    (tildeOmegaMinusPoly p R n).eval 0 = (p : R) ^ ((n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.even_or_odd (n + 1) with he | ho
    · have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 := by
        obtain ⟨k, hk⟩ := he
        omega
      rw [tildeOmegaMinusPoly_succ_of_even p R he, ih, hdiv]
    · have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by
        obtain ⟨k, hk⟩ := ho
        omega
      rw [tildeOmegaMinusPoly_succ_of_odd p R ho, Polynomial.eval_mul, ih,
        ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero_cyclotomic_prime_pow_comp_X_add_one, hdiv, pow_succ]

@[simp, grind =]
theorem coeff_zero_tildeOmegaPlusPoly (n : ℕ) :
    (tildeOmegaPlusPoly p R n).coeff 0 = (p : R) ^ (n / 2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_tildeOmegaPlusPoly]

@[simp, grind =]
theorem coeff_zero_tildeOmegaMinusPoly (n : ℕ) :
    (tildeOmegaMinusPoly p R n).coeff 0 = (p : R) ^ ((n + 1) / 2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_tildeOmegaMinusPoly]

@[simp, grind =]
theorem constantCoeff_tildeOmegaPlusSeries (n : ℕ) :
    PowerSeries.constantCoeff (tildeOmegaPlusSeries p R n) = (p : R) ^ (n / 2) := by
  rw [tildeOmegaPlusSeries_def, Polynomial.constantCoeff_coe, coeff_zero_tildeOmegaPlusPoly]

@[simp, grind =]
theorem constantCoeff_tildeOmegaMinusSeries (n : ℕ) :
    PowerSeries.constantCoeff (tildeOmegaMinusSeries p R n) = (p : R) ^ ((n + 1) / 2) := by
  rw [tildeOmegaMinusSeries_def, Polynomial.constantCoeff_coe, coeff_zero_tildeOmegaMinusPoly]

variable {R} in
/-- For every ideal `I` of `R` containing `p`, `\tilde{ω}_{p, n}^+` is distinguished at `I`. -/
theorem isDistinguishedAt_tildeOmegaPlusPoly {I : Ideal R} (hI : (p : R) ∈ I) (n : ℕ) :
    (tildeOmegaPlusPoly p R n).IsDistinguishedAt I := by
  rw [tildeOmegaPlusPoly_def]
  exact Polynomial.isDistinguishedAt_prod fun m _ ↦
    Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hI m

variable {R} in
/-- For every ideal `I` of `R` containing `p`, `\tilde{ω}_{p, n}^-` is distinguished at `I`. -/
theorem isDistinguishedAt_tildeOmegaMinusPoly {I : Ideal R} (hI : (p : R) ∈ I) (n : ℕ) :
    (tildeOmegaMinusPoly p R n).IsDistinguishedAt I := by
  rw [tildeOmegaMinusPoly_def]
  exact Polynomial.isDistinguishedAt_prod fun m _ ↦
    Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hI m

variable {R} in
/-- For every ideal `I` of `R` containing `p`, `ω_{p, n}^+` is distinguished at `I`. -/
theorem isDistinguishedAt_omegaPlusPoly {I : Ideal R} (hI : (p : R) ∈ I) (n : ℕ) :
    (omegaPlusPoly p R n).IsDistinguishedAt I := by
  rw [omegaPlusPoly_def, ← omegaPoly_zero p R]
  exact (isDistinguishedAt_omegaPoly p hI 0).mul (isDistinguishedAt_tildeOmegaPlusPoly p hI n)

variable {R} in
/-- For every ideal `I` of `R` containing `p`, `ω_{p, n}^-` is distinguished at `I`. -/
theorem isDistinguishedAt_omegaMinusPoly {I : Ideal R} (hI : (p : R) ∈ I) (n : ℕ) :
    (omegaMinusPoly p R n).IsDistinguishedAt I := by
  rw [omegaMinusPoly_def, ← omegaPoly_zero p R]
  exact (isDistinguishedAt_omegaPoly p hI 0).mul (isDistinguishedAt_tildeOmegaMinusPoly p hI n)

/-- Under the Iwasawa involution, `ι_R(\tilde{ω}_{p, n}^+)` is associated to
`\tilde{ω}_{p, n}^+` in `R⟦X⟧`. -/
theorem associated_involution_tildeOmegaPlusSeries (n : ℕ) :
    Associated (involution R (tildeOmegaPlusSeries p R n)) (tildeOmegaPlusSeries p R n) := by
  induction n with
  | zero => rw [tildeOmegaPlusSeries_zero, map_one]
  | succ n ih =>
    rcases Nat.even_or_odd (n + 1) with he | ho
    · rw [tildeOmegaPlusSeries_succ_of_even p R he, ← nuSeries_succ_self p R n, map_mul]
      exact ih.mul_mul (associated_involution_nuSeries p R n (n + 1))
    · rw [tildeOmegaPlusSeries_succ_of_odd p R ho]
      exact ih

@[simp, grind =]
theorem span_involution_tildeOmegaPlusSeries (n : ℕ) :
    Ideal.span {involution R (tildeOmegaPlusSeries p R n)} =
      Ideal.span {tildeOmegaPlusSeries p R n} :=
  span_singleton_eq_of_associated (associated_involution_tildeOmegaPlusSeries p R n)

/-- Under the Iwasawa involution, `ι_R(\tilde{ω}_{p, n}^-)` is associated to
`\tilde{ω}_{p, n}^-` in `R⟦X⟧`. -/
theorem associated_involution_tildeOmegaMinusSeries (n : ℕ) :
    Associated (involution R (tildeOmegaMinusSeries p R n)) (tildeOmegaMinusSeries p R n) := by
  induction n with
  | zero => rw [tildeOmegaMinusSeries_zero, map_one]
  | succ n ih =>
    rcases Nat.even_or_odd (n + 1) with he | ho
    · rw [tildeOmegaMinusSeries_succ_of_even p R he]
      exact ih
    · rw [tildeOmegaMinusSeries_succ_of_odd p R ho, ← nuSeries_succ_self p R n, map_mul]
      exact ih.mul_mul (associated_involution_nuSeries p R n (n + 1))

@[simp, grind =]
theorem span_involution_tildeOmegaMinusSeries (n : ℕ) :
    Ideal.span {involution R (tildeOmegaMinusSeries p R n)} =
      Ideal.span {tildeOmegaMinusSeries p R n} :=
  span_singleton_eq_of_associated (associated_involution_tildeOmegaMinusSeries p R n)

/-- Under the Iwasawa involution, `ι_R(ω_{p, n}^+)` is associated to `ω_{p, n}^+` in `R⟦X⟧`. -/
theorem associated_involution_omegaPlusSeries (n : ℕ) :
    Associated (involution R (omegaPlusSeries p R n)) (omegaPlusSeries p R n) := by
  rw [omegaPlusSeries_eq_X_mul, ← omegaSeries_zero p R, map_mul]
  exact (associated_involution_omegaSeries p R 0).mul_mul
    (associated_involution_tildeOmegaPlusSeries p R n)

@[simp, grind =]
theorem span_involution_omegaPlusSeries (n : ℕ) :
    Ideal.span {involution R (omegaPlusSeries p R n)} = Ideal.span {omegaPlusSeries p R n} :=
  span_singleton_eq_of_associated (associated_involution_omegaPlusSeries p R n)

/-- Under the Iwasawa involution, `ι_R(ω_{p, n}^-)` is associated to `ω_{p, n}^-` in `R⟦X⟧`. -/
theorem associated_involution_omegaMinusSeries (n : ℕ) :
    Associated (involution R (omegaMinusSeries p R n)) (omegaMinusSeries p R n) := by
  rw [omegaMinusSeries_eq_X_mul, ← omegaSeries_zero p R, map_mul]
  exact (associated_involution_omegaSeries p R 0).mul_mul
    (associated_involution_tildeOmegaMinusSeries p R n)

@[simp, grind =]
theorem span_involution_omegaMinusSeries (n : ℕ) :
    Ideal.span {involution R (omegaMinusSeries p R n)} = Ideal.span {omegaMinusSeries p R n} :=
  span_singleton_eq_of_associated (associated_involution_omegaMinusSeries p R n)

end PrimeIdentities

section FactorialTorsionQuotient

section GeneralCommRing

variable {R : Type*} [CommRing R]

private lemma mem_span_pair_iff {a b r : R} :
    r ∈ Ideal.span ({a, b} : Set R) ↔ ∃ u v : R, r = u * a + v * b := by
  rw [Ideal.mem_span_pair]
  exact ⟨fun ⟨u, v, huv⟩ ↦ ⟨u, v, huv.symm⟩, fun ⟨u, v, h⟩ ↦ ⟨u, v, h.symm⟩⟩

private noncomputable def mulToTorsionByAux {I : Ideal R} (x y : R) (hxy : x * y ∈ I) :
    R →ₗ[R] Submodule.torsionBy R (R ⧸ I) y where
  toFun r :=
    ⟨Ideal.Quotient.mk I (x * r), by
      rw [Submodule.mem_torsionBy_iff, Algebra.smul_def]
      change Ideal.Quotient.mk I y * Ideal.Quotient.mk I (x * r) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      rw [show y * (x * r) = r * (x * y) by ring]
      exact Ideal.mul_mem_left I r hxy⟩
  map_add' r s := by
    ext
    simp [mul_add]
  map_smul' a r := by
    ext
    simp only [RingHom.id_apply, SetLike.val_smul]
    change Ideal.Quotient.mk I (x * (a * r)) = a • Ideal.Quotient.mk I (x * r)
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk I (x * (a * r)) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I (x * r)
    rw [← map_mul]
    congr 1
    ring

/-- The `R`-linear map `R ⧸ (y, π) →ₗ[R] (R ⧸ (x * y, π))[y]` induced by multiplication by `x`. -/
noncomputable def mulQuotToTorsionBy (x y π : R) :
    R ⧸ Ideal.span ({y, π} : Set R) →ₗ[R]
      Submodule.torsionBy R (R ⧸ Ideal.span ({x * y, π} : Set R)) y :=
  Submodule.liftQ (Ideal.span ({y, π} : Set R))
    (mulToTorsionByAux x y (Ideal.subset_span (Set.mem_insert _ _))) <| by
      intro r hr
      rw [LinearMap.mem_ker]
      ext
      change Ideal.Quotient.mk (Ideal.span ({x * y, π} : Set R)) (x * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨u, v, rfl⟩ := mem_span_pair_iff.mp hr
      have hxy : x * y ∈ Ideal.span ({x * y, π} : Set R) := Ideal.subset_span (Set.mem_insert _ _)
      have hπ : π ∈ Ideal.span ({x * y, π} : Set R) :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [show x * (u * y + v * π) = u * (x * y) + (x * v) * π by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ u hxy) (Ideal.mul_mem_left _ (x * v) hπ)

@[simp, grind =]
theorem coe_mulQuotToTorsionBy_mk (x y π r : R) :
    ((mulQuotToTorsionBy x y π (Ideal.Quotient.mk (Ideal.span ({y, π} : Set R)) r) :
        Submodule.torsionBy R (R ⧸ Ideal.span ({x * y, π} : Set R)) y) :
      R ⧸ Ideal.span ({x * y, π} : Set R)) =
      Ideal.Quotient.mk (Ideal.span ({x * y, π} : Set R)) (x * r) := by
  rfl

/-- The `R`-linear map `R ⧸ (y) →ₗ[R] (R ⧸ (x * y))[y]` induced by multiplication by `x`. -/
noncomputable def mulQuotSpanSingletonToTorsionBy (x y : R) :
    R ⧸ Ideal.span ({y} : Set R) →ₗ[R]
      Submodule.torsionBy R (R ⧸ Ideal.span ({x * y} : Set R)) y :=
  Submodule.liftQ (Ideal.span ({y} : Set R))
    (mulToTorsionByAux x y (Ideal.subset_span (Set.mem_singleton _))) <| by
      intro r hr
      rw [LinearMap.mem_ker]
      ext
      change Ideal.Quotient.mk (Ideal.span ({x * y} : Set R)) (x * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨u, by ring⟩

@[simp, grind =]
theorem coe_mulQuotSpanSingletonToTorsionBy_mk (x y r : R) :
    ((mulQuotSpanSingletonToTorsionBy x y (Ideal.Quotient.mk (Ideal.span ({y} : Set R)) r) :
        Submodule.torsionBy R (R ⧸ Ideal.span ({x * y} : Set R)) y) :
      R ⧸ Ideal.span ({x * y} : Set R)) =
      Ideal.Quotient.mk (Ideal.span ({x * y} : Set R)) (x * r) := by
  rfl

end GeneralCommRing

section DomainSingleton

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over any integral domain `R`, multiplication by `x ≠ 0` gives a bijection
`R ⧸ (y) → (R ⧸ (x * y))[y]` whenever `y ≠ 0`. -/
theorem bijective_mulQuotSpanSingletonToTorsionBy {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    Function.Bijective (mulQuotSpanSingletonToTorsionBy x y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmem : x * r ∈ Ideal.span ({x * y} : Set R) := by
      have hval := congrArg Subtype.val hq
      rw [coe_mulQuotSpanSingletonToTorsionBy_mk, ZeroMemClass.coe_zero,
        Ideal.Quotient.eq_zero_iff_mem] at hval
      exact hval
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    have hr : r = y * u := mul_left_cancel₀ hx (by rw [hu, mul_assoc])
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨u, hr⟩
  · rintro ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Submodule.mem_torsionBy_iff, Algebra.smul_def] at hq
    change Ideal.Quotient.mk _ y * Ideal.Quotient.mk _ c = 0 at hq
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
    obtain ⟨u, hu⟩ := hq
    have hc : c = x * u := mul_left_cancel₀ hy (by rw [hu]; ring)
    refine ⟨Ideal.Quotient.mk (Ideal.span ({y} : Set R)) u, ?_⟩
    ext
    rw [coe_mulQuotSpanSingletonToTorsionBy_mk]
    exact congrArg (Ideal.Quotient.mk (Ideal.span ({x * y} : Set R))) hc.symm

/-- Over any integral domain `R`, multiplication by `x ≠ 0` induces an `R`-linear equivalence
`R ⧸ (y) ≃ₗ[R] (R ⧸ (x * y))[y]` whenever `y ≠ 0`. -/
noncomputable def quotSpanSingletonEquivTorsionBy {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    (R ⧸ Ideal.span ({y} : Set R)) ≃ₗ[R]
      Submodule.torsionBy R (R ⧸ Ideal.span ({x * y} : Set R)) y :=
  LinearEquiv.ofBijective (mulQuotSpanSingletonToTorsionBy x y)
    (bijective_mulQuotSpanSingletonToTorsionBy hx hy)

theorem quotSpanSingletonEquivTorsionBy_toLinearMap {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    (quotSpanSingletonEquivTorsionBy hx hy).toLinearMap = mulQuotSpanSingletonToTorsionBy x y := by
  rfl

@[simp, grind =]
theorem coe_quotSpanSingletonEquivTorsionBy_mk {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (r : R) :
    ((quotSpanSingletonEquivTorsionBy hx hy (Ideal.Quotient.mk (Ideal.span ({y} : Set R)) r) :
        Submodule.torsionBy R (R ⧸ Ideal.span ({x * y} : Set R)) y) :
      R ⧸ Ideal.span ({x * y} : Set R)) =
      Ideal.Quotient.mk (Ideal.span ({x * y} : Set R)) (x * r) := by
  rfl

/-- Inverse evaluation of `PaperLib.Iwasawa.quotSpanSingletonEquivTorsionBy` on an image coset
`[x * r]`. -/
theorem quotSpanSingletonEquivTorsionBy_symm_mk_mul {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (r : R)
    (hmem : Ideal.Quotient.mk (Ideal.span ({x * y} : Set R)) (x * r) ∈
      Submodule.torsionBy R (R ⧸ Ideal.span ({x * y} : Set R)) y) :
    (quotSpanSingletonEquivTorsionBy hx hy).symm ⟨_, hmem⟩ =
      Ideal.Quotient.mk (Ideal.span ({y} : Set R)) r :=
  (quotSpanSingletonEquivTorsionBy hx hy).symm_apply_eq.mpr
    (Subtype.ext (coe_quotSpanSingletonEquivTorsionBy_mk hx hy r).symm)

end DomainSingleton

section UniqueFactorization

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- **Factorial torsion-quotient isomorphism (bijectivity).** Over a unique factorization domain
`R`, if `x ≠ 0` and either `π = 0 ∧ y ≠ 0` or `IsRelPrime π (x * y)`, then multiplication by `x`
gives a bijection `R ⧸ (y, π) → (R ⧸ (x * y, π))[y]`. -/
theorem bijective_mulQuotToTorsionBy {x y π : R} (hx : x ≠ 0)
    (hcop : (π = 0 ∧ y ≠ 0) ∨ IsRelPrime π (x * y)) :
    Function.Bijective (mulQuotToTorsionBy x y π) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmem : x * r ∈ Ideal.span ({x * y, π} : Set R) := by
      have hval := congrArg Subtype.val hq
      rw [coe_mulQuotToTorsionBy_mk, ZeroMemClass.coe_zero, Ideal.Quotient.eq_zero_iff_mem] at hval
      exact hval
    obtain ⟨a, b, hab⟩ := mem_span_pair_iff.mp hmem
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_pair_iff]
    rcases hcop with ⟨rfl, _⟩ | hrel
    · have hxr : x * (r - a * y) = 0 := by
        calc x * (r - a * y) = x * r - a * (x * y) := by ring
          _ = b * 0 := by rw [hab]; ring
          _ = 0 := mul_zero b
      have hr : r = a * y := sub_eq_zero.mp ((mul_eq_zero.mp hxr).resolve_left hx)
      exact ⟨a, 0, by rw [hr, mul_zero, add_zero]⟩
    · have hrel_x : IsRelPrime x π := hrel.of_mul_right_left.symm
      have hdvd : x ∣ b * π := ⟨r - a * y, by linear_combination -hab⟩
      obtain ⟨c, hc⟩ := hrel_x.dvd_of_dvd_mul_right hdvd
      have hzero : x * (r - a * y - c * π) = 0 := by
        linear_combination hab + congrArg (· * π) hc
      have hr : r = a * y + c * π := by
        have hsub : r - a * y - c * π = 0 := (mul_eq_zero.mp hzero).resolve_left hx
        linear_combination hsub
      exact ⟨a, c, hr⟩
  · rintro ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Submodule.mem_torsionBy_iff, Algebra.smul_def] at hq
    change Ideal.Quotient.mk _ y * Ideal.Quotient.mk _ c = 0 at hq
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_pair_iff] at hq
    obtain ⟨a, b, hab⟩ := hq
    rcases hcop with ⟨rfl, hy⟩ | hrel
    · have hyc : y * (c - x * a) = 0 := by
        calc y * (c - x * a) = y * c - a * (x * y) := by ring
          _ = b * 0 := by rw [hab]; ring
          _ = 0 := mul_zero b
      have hc : c = x * a := sub_eq_zero.mp ((mul_eq_zero.mp hyc).resolve_left hy)
      refine ⟨Ideal.Quotient.mk (Ideal.span ({y, 0} : Set R)) a, ?_⟩
      ext
      rw [coe_mulQuotToTorsionBy_mk]
      exact congrArg (Ideal.Quotient.mk (Ideal.span ({x * y, 0} : Set R))) hc.symm
    · by_cases hy : y = 0
      · subst hy
        rw [mul_zero] at hrel
        have hunit : IsUnit π := hrel dvd_rfl (dvd_zero π)
        have htop : Ideal.span ({x * 0, π} : Set R) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hunit
        refine ⟨0, ?_⟩
        ext
        simp only [map_zero, ZeroMemClass.coe_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm
      · have hrel_y : IsRelPrime y π := hrel.of_mul_right_right.symm
        have hdvd : y ∣ b * π := ⟨c - a * x, by linear_combination -hab⟩
        obtain ⟨d, hd⟩ := hrel_y.dvd_of_dvd_mul_right hdvd
        have hzero : y * (c - x * a - d * π) = 0 := by
          linear_combination hab + congrArg (· * π) hd
        have hc : c - x * a = d * π := by
          have hsub : c - x * a - d * π = 0 := (mul_eq_zero.mp hzero).resolve_left hy
          linear_combination hsub
        refine ⟨Ideal.Quotient.mk (Ideal.span ({y, π} : Set R)) a, ?_⟩
        ext
        rw [coe_mulQuotToTorsionBy_mk, Ideal.Quotient.eq, mem_span_pair_iff]
        exact ⟨0, -d, by linear_combination -hc⟩

/-- **Factorial torsion-quotient isomorphism.** Over a unique factorization domain `R`, if
`x ≠ 0` and either `π = 0 ∧ y ≠ 0` or `IsRelPrime π (x * y)`, then multiplication by `x` induces
an `R`-linear equivalence `R ⧸ (y, π) ≃ₗ[R] (R ⧸ (x * y, π))[y]`. -/
noncomputable def quotSpanEquivTorsionBy {x y π : R} (hx : x ≠ 0)
    (hcop : (π = 0 ∧ y ≠ 0) ∨ IsRelPrime π (x * y)) :
    (R ⧸ Ideal.span ({y, π} : Set R)) ≃ₗ[R]
      Submodule.torsionBy R (R ⧸ Ideal.span ({x * y, π} : Set R)) y :=
  LinearEquiv.ofBijective (mulQuotToTorsionBy x y π) (bijective_mulQuotToTorsionBy hx hcop)

theorem quotSpanEquivTorsionBy_toLinearMap {x y π : R} (hx : x ≠ 0)
    (hcop : (π = 0 ∧ y ≠ 0) ∨ IsRelPrime π (x * y)) :
    (quotSpanEquivTorsionBy hx hcop).toLinearMap = mulQuotToTorsionBy x y π := by
  rfl

@[simp, grind =]
theorem coe_quotSpanEquivTorsionBy_mk {x y π : R} (hx : x ≠ 0)
    (hcop : (π = 0 ∧ y ≠ 0) ∨ IsRelPrime π (x * y)) (r : R) :
    ((quotSpanEquivTorsionBy hx hcop (Ideal.Quotient.mk (Ideal.span ({y, π} : Set R)) r) :
        Submodule.torsionBy R (R ⧸ Ideal.span ({x * y, π} : Set R)) y) :
      R ⧸ Ideal.span ({x * y, π} : Set R)) =
      Ideal.Quotient.mk (Ideal.span ({x * y, π} : Set R)) (x * r) := by
  rfl

/-- Inverse evaluation of `PaperLib.Iwasawa.quotSpanEquivTorsionBy` on an image coset `[x * r]`. -/
theorem quotSpanEquivTorsionBy_symm_mk_mul {x y π : R} (hx : x ≠ 0)
    (hcop : (π = 0 ∧ y ≠ 0) ∨ IsRelPrime π (x * y)) (r : R)
    (hmem : Ideal.Quotient.mk (Ideal.span ({x * y, π} : Set R)) (x * r) ∈
      Submodule.torsionBy R (R ⧸ Ideal.span ({x * y, π} : Set R)) y) :
    (quotSpanEquivTorsionBy hx hcop).symm ⟨_, hmem⟩ =
      Ideal.Quotient.mk (Ideal.span ({y, π} : Set R)) r :=
  (quotSpanEquivTorsionBy hx hcop).symm_apply_eq.mpr
    (Subtype.ext (coe_quotSpanEquivTorsionBy_mk hx hcop r).symm)

end UniqueFactorization

end FactorialTorsionQuotient

section Witnesses

private lemma isRelPrime_C_three_of_monic {f : ℤ[X]} (hf : f.Monic) :
    IsRelPrime (3 : ℤ[X]) f := by
  have hp3 : Prime (3 : ℤ[X]) := by
    rw [show (3 : ℤ[X]) = Polynomial.C (3 : ℤ) by simp]
    exact Polynomial.prime_C_iff.mpr (Int.prime_iff_natAbs_prime.mpr (by decide))
  intro d hd3 hdf
  rcases hp3.irreducible.dvd_iff.mp hd3 with hu | hassoc
  · exact hu
  · exfalso
    obtain ⟨q, hq⟩ := hassoc.dvd.trans hdf
    have hlead : (3 : ℤ) * q.coeff f.natDegree = 1 := by
      have hc := congrArg (fun p : ℤ[X] ↦ p.coeff f.natDegree) hq
      rw [hf.coeff_natDegree, show (3 : ℤ[X]) = Polynomial.C (3 : ℤ) by simp,
        Polynomial.coeff_C_mul] at hc
      exact hc.symm
    omega

private lemma not_mem_span_of_eval_mod_three {f : ℤ[X]} (a : ZMod 3)
    (hfa : (f.map (Int.castRingHom (ZMod 3))).eval a = 0) :
    (1 : ℤ[X]) ∉ Ideal.span ({f, (3 : ℤ[X])} : Set ℤ[X]) := by
  intro h1
  obtain ⟨u, v, huv⟩ := mem_span_pair_iff.mp h1
  let φ : ℤ[X] →+* ZMod 3 :=
    (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (Int.castRingHom _))
  have hφ := congrArg φ huv
  have hφ3 : φ (3 : ℤ[X]) = 0 := by
    change ((3 : ℤ[X]).map (Int.castRingHom (ZMod 3))).eval a = 0
    simp only [Polynomial.map_ofNat, eval_ofNat]
    decide
  have hφf : φ f = 0 := hfa
  rw [map_one, map_add, map_mul, map_mul, hφf, hφ3, mul_zero, mul_zero, add_zero] at hφ
  exact one_ne_zero hφ

/-- Over `ℤ` at `p = 3`, `\tilde{ω}_{3, 1}^-(X) = X ^ 2 + 3 * X + 3`. -/
theorem tildeOmegaMinusPoly_three_one :
    tildeOmegaMinusPoly 3 ℤ 1 = Polynomial.X ^ 2 + 3 * Polynomial.X + 3 := by
  have h := tildeOmegaPlusPoly_mul_tildeOmegaMinusPoly 3 ℤ 1
  rw [tildeOmegaPlusPoly_one, one_mul, nuPoly_three_zero_one] at h
  exact h

/-- Positive witness: `\tilde{ω}_{3, 2}^+` is distinguished at `(3)` over `ℤ`. -/
theorem isDistinguishedAt_tildeOmegaPlusPoly_three_two :
    (tildeOmegaPlusPoly 3 ℤ 2).IsDistinguishedAt (Ideal.span {(3 : ℤ)}) :=
  isDistinguishedAt_tildeOmegaPlusPoly 3 (Ideal.mem_span_singleton_self (3 : ℤ)) 2

/-- Negative witness: `\tilde{ω}_{3, 1}^-` is not distinguished at `(0)` over `ℤ`. -/
theorem not_isDistinguishedAt_bot_tildeOmegaMinusPoly_three_one :
    ¬ (tildeOmegaMinusPoly 3 ℤ 1).IsDistinguishedAt (⊥ : Ideal ℤ) := by
  intro hD
  have hdeg : 0 < (tildeOmegaMinusPoly 3 ℤ 1).natDegree := by
    rw [natDegree_tildeOmegaMinusPoly]
    decide
  have hmem : (tildeOmegaMinusPoly 3 ℤ 1).coeff 0 ∈ (⊥ : Ideal ℤ) := hD.1.mem hdeg
  rw [coeff_zero_tildeOmegaMinusPoly, Ideal.mem_bot] at hmem
  norm_num at hmem

/-- Over `ℤ[X]`, `3` and `X * (X + 1)` are relatively prime. -/
theorem isRelPrime_three_X_mul_X_add_one :
    IsRelPrime (3 : ℤ[X]) (Polynomial.X * (Polynomial.X + 1)) :=
  isRelPrime_C_three_of_monic (Polynomial.monic_X.mul (Polynomial.monic_X_add_C 1))

/-- Positive nontriviality witness: `ℤ[X] ⧸ (X + 1, 3)` is nontrivial. -/
theorem nontrivial_quotSpan_X_add_one_three :
    Nontrivial (ℤ[X] ⧸ Ideal.span ({Polynomial.X + 1, (3 : ℤ[X])} : Set ℤ[X])) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  have h1 : (1 : ℤ[X]) ∈ Ideal.span ({Polynomial.X + 1, (3 : ℤ[X])} : Set ℤ[X]) :=
    htop ▸ Submodule.mem_top
  exact not_mem_span_of_eval_mod_three (-1 : ZMod 3) (by simp) h1

/-- Positive nontriviality witness for `PaperLib.Iwasawa.quotSpanEquivTorsionBy`: the
`(X + 1)`-torsion submodule of `ℤ[X] ⧸ (X * (X + 1), 3)` is nontrivial. -/
theorem nontrivial_torsionBy_X_mul_X_add_one_three :
    Nontrivial
      (Submodule.torsionBy ℤ[X]
        (ℤ[X] ⧸ Ideal.span ({Polynomial.X * (Polynomial.X + 1), (3 : ℤ[X])} : Set ℤ[X]))
        (Polynomial.X + 1)) := by
  have : Nontrivial (ℤ[X] ⧸ Ideal.span ({Polynomial.X + 1, (3 : ℤ[X])} : Set ℤ[X])) :=
    nontrivial_quotSpan_X_add_one_three
  exact (quotSpanEquivTorsionBy (Polynomial.X_ne_zero (R := ℤ))
    (Or.inr isRelPrime_three_X_mul_X_add_one)).toEquiv.symm.nontrivial

/-- In `ℤ[X] ⧸ (X, 3)`, the image of the principal ideal `(X)` is trivial (`⊥`). -/
theorem map_span_X_quot_X_three_eq_bot :
    (Ideal.span ({Polynomial.X} : Set ℤ[X])).map
      (Ideal.Quotient.mk (Ideal.span ({Polynomial.X, (3 : ℤ[X])} : Set ℤ[X]))) = ⊥ := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

/-- In contrast to `ℤ[X] ⧸ (X, 3)`, the `X`-torsion submodule of `ℤ[X] ⧸ (X * X, 3)` is
nontrivial, realized via `PaperLib.Iwasawa.quotSpanEquivTorsionBy` from the nontrivial quotient
`ℤ[X] ⧸ (X, 3)`. -/
theorem nontrivial_torsionBy_X_mul_X_three :
    Nontrivial
      (Submodule.torsionBy ℤ[X]
        (ℤ[X] ⧸ Ideal.span ({Polynomial.X * Polynomial.X, (3 : ℤ[X])} : Set ℤ[X]))
        Polynomial.X) := by
  have : Nontrivial (ℤ[X] ⧸ Ideal.span ({Polynomial.X, (3 : ℤ[X])} : Set ℤ[X])) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    exact not_mem_span_of_eval_mod_three (0 : ZMod 3) (by simp) (htop ▸ Submodule.mem_top)
  have hrel : IsRelPrime (3 : ℤ[X]) (Polynomial.X * Polynomial.X) :=
    isRelPrime_C_three_of_monic (Polynomial.monic_X.mul Polynomial.monic_X)
  exact (quotSpanEquivTorsionBy (Polynomial.X_ne_zero (R := ℤ))
    (Or.inr hrel)).toEquiv.symm.nontrivial

/-- Sharpness counterexample: dropping the relative-primality hypothesis `IsRelPrime π (x * y)` in
`PaperLib.Iwasawa.bijective_mulQuotToTorsionBy` fails even for `x = y = π = X ≠ 0` in `ℤ[X]`, where
`mulQuotToTorsionBy X X X` sends the nonzero class `[1] ∈ ℤ[X] ⧸ (X, X)` to `0`. -/
theorem not_bijective_mulQuotToTorsionBy_X_X_X :
    ¬ Function.Bijective
        (mulQuotToTorsionBy (Polynomial.X : ℤ[X]) Polynomial.X Polynomial.X) := by
  intro hbij
  have hzero :
      mulQuotToTorsionBy (Polynomial.X : ℤ[X]) Polynomial.X Polynomial.X
        (Ideal.Quotient.mk (Ideal.span ({Polynomial.X, Polynomial.X} : Set ℤ[X])) 1) = 0 := by
    ext
    rw [coe_mulQuotToTorsionBy_mk, mul_one, ZeroMemClass.coe_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h1 :
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X, Polynomial.X} : Set ℤ[X])) 1 = 0 :=
    hbij.1 (hzero.trans (map_zero _).symm)
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_pair_iff] at h1
  obtain ⟨u, v, huv⟩ := h1
  have heval := congrArg (Polynomial.eval 0) huv
  simp at heval

end Witnesses

end PaperLib.Iwasawa
