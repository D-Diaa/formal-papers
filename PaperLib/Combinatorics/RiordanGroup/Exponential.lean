module

public import PaperLib.Combinatorics.RiordanGroup.Basic
public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Sheffer
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Riordan Arrays, Conjugate Sheffer Sequences, and Classical Examples

This module develops the theory of proper **exponential Riordan arrays** over a commutative
`ℚ`-algebra `R` under standard Lean axioms. Given a formal power series `d(X) ∈ R⟦X⟧` with
invertible constant coefficient and a formal coordinate `h(X) = h₁ X + h₂ X² + ⋯` (`h₁ ∈ Rˣ`),
the exponential Riordan array `[d, h]` represents the infinite lower-triangular matrix whose
`(n, k)`-entry extracts the exponential generating coefficient `[Xⁿ / n!](d(X) · h(X)^k / k!)`:
`entry D n k = (n ! : R) * (1 / k !) * coeff n (d * h ^ k)`.

Exponential Riordan arrays form a group isomorphic to the ordinary Riordan group `RiordanArray R`
under `(d₁, h₁) * (d₂, h₂) = (d₁ · (d₂ ∘ h₁), h₂ ∘ h₁)`, while matching infinite lower-triangular
matrix multiplication directly on the scaled entries and acting on exponential generating
functions via the Exponential Fundamental Theorem of Riordan Arrays. Forming row polynomials
`conjSheffer D n = ∑_{k=0}^n D_{n,k} X^k` produces the **conjugate Sheffer sequence** of `D`,
which is the Sheffer sequence for `(D⁻¹.d, D⁻¹.h)` and intertwines group multiplication with
umbral polynomial composition.

## Main declarations

* `Combinatorics.egfCoeff`: exponential generating function coefficient `[Xⁿ / n!] f(X)`, together
  with linearity, monomial, `PowerSeries.mk`, `PowerSeries.exp`, extensionality, and binomial
  convolution (`Combinatorics.egfCoeff_mul`) identities.
* `Combinatorics.umbralComp`: umbral composition `(P n).sum fun k a ↦ C a * Q k` of polynomial
  sequences, forming a monoid with identity `fun n ↦ X ^ n`.
* `Combinatorics.ExponentialRiordanArray`: proper exponential Riordan arrays `[d, h]` over a
  commutative `ℚ`-algebra `R`, conversions `toRiordanArray` / `ofRiordanArray`, matrix entries
  `entry`, lower triangularity, diagonal and zeroth-column formulas, and `ext_entry`.
* `Combinatorics.ExponentialRiordanArray.ftra_egf`,
  `Combinatorics.ExponentialRiordanArray.ftra_seq`: the Fundamental Theorem of Exponential Riordan
  Arrays in power-series and sequence forms.
* `Combinatorics.ExponentialRiordanArray.instGroup`,
  `Combinatorics.ExponentialRiordanArray.equivRiordanArray`,
  `Combinatorics.ExponentialRiordanArray.entry_one`,
  `Combinatorics.ExponentialRiordanArray.entry_mul`,
  `Combinatorics.ExponentialRiordanArray.entry_mul_Icc`: the exponential Riordan group structure,
  its isomorphism with `RiordanArray R`, and matrix multiplication laws.
* `Combinatorics.ExponentialRiordanArray.conjSheffer`,
  `Combinatorics.ExponentialRiordanArray.eval_conjSheffer_eq_egfCoeff`,
  `Combinatorics.ExponentialRiordanArray.conjSheffer_eq_shefferSeq`,
  `Combinatorics.ExponentialRiordanArray.isShefferSequence_conjSheffer`,
  `Combinatorics.ExponentialRiordanArray.conjSheffer_one`,
  `Combinatorics.ExponentialRiordanArray.conjSheffer_mul`: conjugate Sheffer row polynomials,
  Sheffer characterization for `(D⁻¹.d, D⁻¹.h)`, and the umbral group homomorphism law.
* `Combinatorics.ExponentialRiordanArray.pascal`,
  `Combinatorics.ExponentialRiordanArray.signedPascal`,
  `Combinatorics.ExponentialRiordanArray.laguerre`: classical Pascal `[e^X, X]`, signed Pascal
  `[e^X, -X]`, and Laguerre `[(1 - X)⁻¹, -X(1 - X)⁻¹]` exponential Riordan arrays, closed-form
  entries, Laguerre polynomial connection, and involution identities.
-/

public section

open PaperLib.Polynomial

noncomputable section

open scoped BigOperators Nat Polynomial PowerSeries

namespace Combinatorics

private lemma algebraMap_inv_factorial_mul {R : Type*} [CommSemiring R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  have hcast : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) :=
    (map_natCast (algebraMap ℚ R) n.factorial).symm
  rw [hcast, ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    map_one]

private lemma mul_algebraMap_inv_factorial {R : Type*} [CommSemiring R] [Algebra ℚ R] (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
  rw [mul_comm, algebraMap_inv_factorial_mul]

/-! ### 1. Exponential Generating Function Coefficient Extraction -/

section EgfSemiring

variable {R : Type*} [Semiring R]

/-- The `n`-th **exponential generating function (EGF) coefficient** `[Xⁿ / n!] f(X)` of a formal
power series `f ∈ R⟦X⟧`, defined as `(n.factorial : R) * PowerSeries.coeff n f`. -/
def egfCoeff (n : ℕ) (f : R⟦X⟧) : R :=
  (n.factorial : R) * PowerSeries.coeff n f

/-- Unfolding identity for `Combinatorics.egfCoeff`. -/
theorem egfCoeff_def (n : ℕ) (f : R⟦X⟧) :
    egfCoeff n f = (n.factorial : R) * PowerSeries.coeff n f := by
  rfl

@[simp, grind =]
theorem egfCoeff_zero (n : ℕ) : egfCoeff n (0 : R⟦X⟧) = 0 := by
  rw [egfCoeff_def, map_zero, mul_zero]

@[simp, grind =]
theorem egfCoeff_add (n : ℕ) (f g : R⟦X⟧) :
    egfCoeff n (f + g) = egfCoeff n f + egfCoeff n g := by
  rw [egfCoeff_def, egfCoeff_def, egfCoeff_def, map_add, mul_add]

@[simp, grind =]
theorem egfCoeff_smul (n : ℕ) (c : R) (f : R⟦X⟧) :
    egfCoeff n (c • f) = c * egfCoeff n f := by
  rw [egfCoeff_def, egfCoeff_def, PowerSeries.coeff_smul, smul_eq_mul, ← mul_assoc,
    (Nat.cast_commute n.factorial c).eq, mul_assoc]

@[simp, grind =]
theorem egfCoeff_C (n : ℕ) (c : R) :
    egfCoeff n (PowerSeries.C c : R⟦X⟧) = if n = 0 then c else 0 := by
  rw [egfCoeff_def, PowerSeries.coeff_C]
  split_ifs with h
  · subst h
    simp
  · simp

@[simp, grind =]
theorem egfCoeff_one (n : ℕ) : egfCoeff n (1 : R⟦X⟧) = if n = 0 then 1 else 0 := by
  simpa only [map_one] using egfCoeff_C n (1 : R)

@[simp, grind =]
theorem egfCoeff_X (n : ℕ) : egfCoeff n (PowerSeries.X : R⟦X⟧) = if n = 1 then 1 else 0 := by
  rw [egfCoeff_def, PowerSeries.coeff_X]
  split_ifs with h
  · subst h
    simp
  · simp

@[simp, grind =]
theorem egfCoeff_X_pow (n k : ℕ) :
    egfCoeff n (PowerSeries.X ^ k : R⟦X⟧) = if n = k then (n.factorial : R) else 0 := by
  rw [egfCoeff_def, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

/-- The zeroth EGF coefficient coincides with `PowerSeries.constantCoeff`. -/
theorem egfCoeff_zero_eq_constantCoeff (f : R⟦X⟧) :
    egfCoeff 0 f = PowerSeries.constantCoeff f := by
  rw [egfCoeff_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

end EgfSemiring

section EgfRing

variable {R : Type*} [Ring R]

@[simp, grind =]
theorem egfCoeff_neg (n : ℕ) (f : R⟦X⟧) : egfCoeff n (-f) = -egfCoeff n f := by
  rw [egfCoeff_def, egfCoeff_def, map_neg, mul_neg]

@[simp, grind =]
theorem egfCoeff_sub (n : ℕ) (f g : R⟦X⟧) :
    egfCoeff n (f - g) = egfCoeff n f - egfCoeff n g := by
  rw [egfCoeff_def, egfCoeff_def, egfCoeff_def, map_sub, mul_sub]

end EgfRing

section EgfCommSemiring

variable {R : Type*} [CommSemiring R]

@[simp, grind =]
theorem egfCoeff_rescale (a : R) (n : ℕ) (f : R⟦X⟧) :
    egfCoeff n (PowerSeries.rescale a f) = a ^ n * egfCoeff n f := by
  rw [egfCoeff_def, egfCoeff_def, PowerSeries.coeff_rescale]
  ring

/-- **Binomial Cauchy convolution for EGF coefficients**: the `n`-th EGF coefficient of `f * g`
is `∑ r ∈ Finset.range (n + 1), (n.choose r) * egfCoeff r f * egfCoeff (n - r) g`. -/
theorem egfCoeff_mul (n : ℕ) (f g : R⟦X⟧) :
    egfCoeff n (f * g) =
      ∑ r ∈ Finset.range (n + 1), (n.choose r : R) * egfCoeff r f * egfCoeff (n - r) g := by
  rw [egfCoeff_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s ↦
      PowerSeries.coeff r f * PowerSeries.coeff s g),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfac : (n.factorial : R) =
      (n.choose r : R) * (r.factorial : R) * ((n - r).factorial : R) := by
    rw [← Nat.choose_mul_factorial_mul_factorial hrle]
    push_cast
    rfl
  rw [egfCoeff_def, egfCoeff_def, hfac]
  ring

end EgfCommSemiring

section EgfAlgebra

variable {R : Type*} [CommSemiring R] [Algebra ℚ R]

/-- Extracting the `n`-th EGF coefficient of `∑_{k ≥ 0} (1 / k!) c_k X^k` recovers `c n`. -/
theorem egfCoeff_mk_div_factorial (n : ℕ) (c : ℕ → R) :
    egfCoeff n (PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * c k) = c n := by
  rw [egfCoeff_def, PowerSeries.coeff_mk, ← mul_assoc, mul_algebraMap_inv_factorial, one_mul]

@[simp]
theorem egfCoeff_mk_inv_factorial (n : ℕ) (c : ℕ → R) :
    egfCoeff n (PowerSeries.mk fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ * c k) = c n := by
  simpa only [one_div] using egfCoeff_mk_div_factorial n c

/-- Recovering the ordinary `n`-th coefficient of `f` from `egfCoeff n f` over a `ℚ`-algebra. -/
theorem coeff_eq_inv_factorial_mul_egfCoeff (n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n f = algebraMap ℚ R (1 / (n.factorial : ℚ)) * egfCoeff n f := by
  rw [egfCoeff_def, ← mul_assoc, algebraMap_inv_factorial_mul, one_mul]

/-- Two formal power series over a `ℚ`-algebra are equal if their EGF coefficients agree. -/
theorem ext_egfCoeff {f g : R⟦X⟧} (h : ∀ n, egfCoeff n f = egfCoeff n g) : f = g :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_eq_inv_factorial_mul_egfCoeff, coeff_eq_inv_factorial_mul_egfCoeff, h n]

end EgfAlgebra

section EgfExp

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp, grind =]
theorem egfCoeff_exp (n : ℕ) : egfCoeff n (PowerSeries.exp R) = 1 := by
  rw [egfCoeff_def, PowerSeries.coeff_exp, one_div, ← one_div, mul_algebraMap_inv_factorial]

/-- The `n`-th EGF coefficient of `exp(x X)` is `x ^ n`. -/
@[grind =]
theorem egfCoeff_rescale_exp (x : R) (n : ℕ) :
    egfCoeff n (PowerSeries.rescale x (PowerSeries.exp R)) = x ^ n := by
  rw [egfCoeff_rescale, egfCoeff_exp, mul_one]

end EgfExp

/-! ### 2. Umbral Composition of Polynomial Sequences -/

section UmbralComp

/-- **Umbral composition** of two polynomial sequences `P, Q : ℕ → R[X]`, substituting `Q k` for
each monomial `X ^ k` in `P n`: `(umbralComp P Q n)(X) = ∑_k [X^k](P n) · Q_k(X)`. -/
def umbralComp {R : Type*} [Semiring R] (P Q : ℕ → R[X]) (n : ℕ) : R[X] :=
  (P n).sum fun k a ↦ Polynomial.C a * Q k

/-- Unfolding identity for `Combinatorics.umbralComp`. -/
theorem umbralComp_def {R : Type*} [Semiring R] (P Q : ℕ → R[X]) (n : ℕ) :
    umbralComp P Q n = (P n).sum fun k a ↦ Polynomial.C a * Q k := by
  rfl

/-- Finite-range expansion of `umbralComp P Q n` whenever `(P n).natDegree ≤ N`. -/
theorem umbralComp_eq_sum_range {R : Type*} [Semiring R] (P Q : ℕ → R[X]) {n N : ℕ}
    (hdeg : (P n).natDegree ≤ N) :
    umbralComp P Q n = ∑ k ∈ Finset.range (N + 1), Polynomial.C ((P n).coeff k) * Q k := by
  rw [umbralComp_def,
    Polynomial.sum_over_range' _ _ (N + 1) (Nat.lt_succ_of_le hdeg)]
  intro k
  simp

@[simp, grind =]
theorem umbralComp_X_pow_left {R : Type*} [Semiring R] (Q : ℕ → R[X]) (n : ℕ) :
    umbralComp (fun k ↦ Polynomial.X ^ k) Q n = Q n := by
  rw [umbralComp_eq_sum_range (fun k ↦ Polynomial.X ^ k) Q (Polynomial.natDegree_X_pow_le n),
    Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hkn, map_zero,
      zero_mul]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

@[simp, grind =]
theorem umbralComp_X_pow_right {R : Type*} [Semiring R] (P : ℕ → R[X]) (n : ℕ) :
    umbralComp P (fun k ↦ Polynomial.X ^ k) n = P n := by
  rw [umbralComp_def]
  exact (P n).as_sum_support_C_mul_X_pow.symm

/-- Umbral composition of polynomial sequences is associative over a commutative semiring. -/
theorem umbralComp_assoc {R : Type*} [CommSemiring R] (P Q S : ℕ → R[X]) (n : ℕ) :
    umbralComp (umbralComp P Q) S n = umbralComp P (umbralComp Q S) n := by
  let N := (P n).natDegree
  let M := (umbralComp P Q n).natDegree ⊔ (Finset.range (N + 1)).sup fun k ↦ (Q k).natDegree
  have hPQ : (umbralComp P Q n).natDegree ≤ M := le_sup_left
  have hQ : ∀ k ∈ Finset.range (N + 1), (Q k).natDegree ≤ M := fun k hk ↦
    le_sup_of_le_right (Finset.le_sup (f := fun k ↦ (Q k).natDegree) hk)
  rw [umbralComp_eq_sum_range (umbralComp P Q) S hPQ,
    umbralComp_eq_sum_range P (umbralComp Q S) le_rfl]
  trans ∑ j ∈ Finset.range (M + 1),
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((P n).coeff k * (Q k).coeff j) * S j
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [umbralComp_eq_sum_range P Q le_rfl, Polynomial.finsetSum_coeff, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [umbralComp_eq_sum_range Q S (hQ k hk), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, mul_assoc]

end UmbralComp

/-! ### 3. Proper Exponential Riordan Arrays and Matrix Entries -/

/-- A proper **exponential Riordan array** `[d, h]` over a commutative `ℚ`-algebra `R`, consisting
of a formal power series `d ∈ R⟦X⟧` with invertible constant coefficient and a formal coordinate
`h = h₁ X + h₂ X² + ⋯` (`h₁ ∈ Rˣ`). -/
@[ext]
structure ExponentialRiordanArray (R : Type*) [CommRing R] [Algebra ℚ R] where
  /-- The zeroth-column exponential generating series `d(X)`. -/
  d : R⟦X⟧
  /-- The constant coefficient of `d` is a unit, making the array proper. -/
  isUnit_constantCoeff_d : IsUnit (PowerSeries.constantCoeff d)
  /-- The formal coordinate `h(X)` governing column powers. -/
  h : TauCeti.FormalCoordinate R

namespace ExponentialRiordanArray

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- View an exponential Riordan array `[d, h]` as the underlying ordinary `RiordanArray R` with
the same series pair `(d, h)`. -/
def toRiordanArray (D : ExponentialRiordanArray R) : RiordanArray R :=
  ⟨D.d, D.isUnit_constantCoeff_d, D.h⟩

/-- Unfolding identity for `ExponentialRiordanArray.toRiordanArray`. -/
theorem toRiordanArray_def (D : ExponentialRiordanArray R) :
    D.toRiordanArray = ⟨D.d, D.isUnit_constantCoeff_d, D.h⟩ := by rfl

/-- Equip an ordinary `RiordanArray R` over a `ℚ`-algebra with the exponential Riordan entry
interpretation. -/
def ofRiordanArray (D : RiordanArray R) : ExponentialRiordanArray R :=
  ⟨D.d, D.isUnit_constantCoeff_d, D.h⟩

/-- Unfolding identity for `ExponentialRiordanArray.ofRiordanArray`. -/
theorem ofRiordanArray_def (D : RiordanArray R) :
    ofRiordanArray D = ⟨D.d, D.isUnit_constantCoeff_d, D.h⟩ := by rfl

@[simp, grind =]
theorem d_toRiordanArray (D : ExponentialRiordanArray R) : D.toRiordanArray.d = D.d := by rfl

@[simp, grind =]
theorem h_toRiordanArray (D : ExponentialRiordanArray R) : D.toRiordanArray.h = D.h := by rfl

@[simp, grind =]
theorem d_ofRiordanArray (D : RiordanArray R) : (ofRiordanArray D).d = D.d := by rfl

@[simp, grind =]
theorem h_ofRiordanArray (D : RiordanArray R) : (ofRiordanArray D).h = D.h := by rfl

@[simp, grind =]
theorem ofRiordanArray_toRiordanArray (D : ExponentialRiordanArray R) :
    ofRiordanArray D.toRiordanArray = D := by rfl

@[simp, grind =]
theorem toRiordanArray_ofRiordanArray (D : RiordanArray R) :
    (ofRiordanArray D).toRiordanArray = D := by rfl

/-- `toRiordanArray` is injective. -/
theorem toRiordanArray_injective : Function.Injective (toRiordanArray (R := R)) :=
  Function.LeftInverse.injective ofRiordanArray_toRiordanArray

/-- `ofRiordanArray` is injective. -/
theorem ofRiordanArray_injective : Function.Injective (ofRiordanArray (R := R)) :=
  Function.LeftInverse.injective toRiordanArray_ofRiordanArray

/-- The series `D.d` bundled as a unit in `R⟦X⟧ˣ`. -/
def dUnit (D : ExponentialRiordanArray R) : R⟦X⟧ˣ :=
  D.toRiordanArray.dUnit

/-- Unfolding identity for `ExponentialRiordanArray.dUnit`. -/
theorem dUnit_def (D : ExponentialRiordanArray R) : D.dUnit = D.toRiordanArray.dUnit := by rfl

@[simp, grind =]
theorem val_dUnit (D : ExponentialRiordanArray R) : (D.dUnit : R⟦X⟧) = D.d := by
  rw [dUnit_def, RiordanArray.val_dUnit, d_toRiordanArray]

/-- The coordinate power series `D.h.toPowerSeries` is a delta series. -/
theorem isDeltaSeries_h (D : ExponentialRiordanArray R) :
    PaperLib.PowerSeries.IsDeltaSeries D.h.toPowerSeries :=
  (PaperLib.PowerSeries.isDeltaSeries_iff _).mpr
    ⟨D.h.constantCoeff_toPowerSeries, D.h.isUnit_coeff_one⟩

/-- The `(n, k)` matrix entry of an exponential Riordan array `D = [d, h]`, defined as
`[Xⁿ / n!](d(X) · h(X)^k / k!)`. -/
def entry (D : ExponentialRiordanArray R) (n k : ℕ) : R :=
  egfCoeff n (D.d * (algebraMap ℚ R (1 / (k.factorial : ℚ)) • D.h.toPowerSeries ^ k))

/-- Unfolding identity for `ExponentialRiordanArray.entry`. -/
theorem entry_def (D : ExponentialRiordanArray R) (n k : ℕ) :
    D.entry n k =
      egfCoeff n (D.d * (algebraMap ℚ R (1 / (k.factorial : ℚ)) • D.h.toPowerSeries ^ k)) := by
  rfl

/-- The `(n, k)`-entry of `D` equals `(n! / k!)` times the `(n, k)`-entry of the underlying
ordinary Riordan array `D.toRiordanArray`. -/
theorem entry_eq_mul_riordanArray_entry (D : ExponentialRiordanArray R) (n k : ℕ) :
    D.entry n k =
      (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        D.toRiordanArray.entry n k := by
  rw [entry_def, egfCoeff_def, mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul,
    RiordanArray.entry_def, d_toRiordanArray, h_toRiordanArray]
  ring

/-- Inverse scaling relation recovering `D.toRiordanArray.entry n k` from `D.entry n k`. -/
theorem riordanArray_entry_eq_mul_entry (D : ExponentialRiordanArray R) (n k : ℕ) :
    D.toRiordanArray.entry n k =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (k.factorial : R) * D.entry n k := by
  rw [entry_eq_mul_riordanArray_entry]
  calc
    D.toRiordanArray.entry n k =
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R)) *
          ((k.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ))) *
          D.toRiordanArray.entry n k := by
      rw [algebraMap_inv_factorial_mul, mul_algebraMap_inv_factorial, one_mul, one_mul]
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) * (k.factorial : R) *
          ((n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            D.toRiordanArray.entry n k) := by
      ring

/-- Every proper exponential Riordan array is lower triangular: `D.entry n k = 0` for `n < k`. -/
theorem entry_eq_zero_of_lt {D : ExponentialRiordanArray R} {n k : ℕ} (hnk : n < k) :
    D.entry n k = 0 := by
  rw [entry_eq_mul_riordanArray_entry, D.toRiordanArray.entry_eq_zero_of_lt hnk, mul_zero]

/-- The diagonal entry `D.entry k k` equals `d(0) * h₁^k` (the factorial factors cancel). -/
theorem entry_diag (D : ExponentialRiordanArray R) (k : ℕ) :
    D.entry k k =
      PowerSeries.constantCoeff D.d * PowerSeries.coeff 1 D.h.toPowerSeries ^ k := by
  rw [entry_eq_mul_riordanArray_entry, mul_algebraMap_inv_factorial, one_mul,
    D.toRiordanArray.entry_diag, d_toRiordanArray, h_toRiordanArray]

/-- The zeroth column of `D` consists of the EGF coefficients of `D.d`. -/
@[simp, grind =]
theorem entry_zero_col (D : ExponentialRiordanArray R) (n : ℕ) :
    D.entry n 0 = egfCoeff n D.d := by
  rw [entry_def, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, map_one, pow_zero,
    one_smul, mul_one]

/-- The `(0, 0)`-entry of `D` is the constant coefficient of `D.d`. -/
@[grind =]
theorem entry_zero_zero (D : ExponentialRiordanArray R) :
    D.entry 0 0 = PowerSeries.constantCoeff D.d := by
  rw [entry_zero_col, egfCoeff_zero_eq_constantCoeff]

/-- A proper exponential Riordan array over a `ℚ`-algebra is uniquely determined by its
entries. -/
theorem ext_entry {D₁ D₂ : ExponentialRiordanArray R}
    (h : ∀ n k, D₁.entry n k = D₂.entry n k) : D₁ = D₂ := by
  apply toRiordanArray_injective
  refine RiordanArray.ext_entry fun n k ↦ ?_
  rw [riordanArray_entry_eq_mul_entry, riordanArray_entry_eq_mul_entry, h n k]

/-! ### 4. Fundamental Theorem of Exponential Riordan Arrays -/

/-- **Fundamental Theorem of Exponential Riordan Arrays (EGF form)**: multiplying `[D.entry n k]`
against the EGF coefficient sequence of `c ∈ R⟦X⟧` extracts `[Xⁿ / n!](d(X) · c(h(X)))`. -/
theorem ftra_egf (D : ExponentialRiordanArray R) (c : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), D.entry n k * egfCoeff k c =
      egfCoeff n (D.d * c.subst D.h.toPowerSeries) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      D.entry n k * egfCoeff k c =
        (n.factorial : R) * (D.toRiordanArray.entry n k * PowerSeries.coeff k c) := by
    intro k _
    rw [entry_eq_mul_riordanArray_entry, egfCoeff_def]
    calc
      (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          D.toRiordanArray.entry n k * ((k.factorial : R) * PowerSeries.coeff k c) =
        (n.factorial : R) *
          ((algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
            (D.toRiordanArray.entry n k * PowerSeries.coeff k c)) := by ring
      _ = (n.factorial : R) * (D.toRiordanArray.entry n k * PowerSeries.coeff k c) := by
        rw [algebraMap_inv_factorial_mul, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, D.toRiordanArray.ftra_coeff c n,
    d_toRiordanArray, h_toRiordanArray, ← egfCoeff_def]

/-- **Fundamental Theorem of Exponential Riordan Arrays (sequence form)**: multiplying `[D.entry]`
against an arbitrary sequence `c : ℕ → R` extracts `[Xⁿ / n!](d(X) · C(h(X)))`, where `C` is the
exponential generating series `∑_{k ≥ 0} c_k X^k / k!`. -/
theorem ftra_seq (D : ExponentialRiordanArray R) (c : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), D.entry n k * c k =
      egfCoeff n
        (D.d * (PowerSeries.mk fun k ↦
          algebraMap ℚ R (1 / (k.factorial : ℚ)) * c k).subst D.h.toPowerSeries) := by
  simpa only [egfCoeff_mk_div_factorial] using
    D.ftra_egf (PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * c k) n

/-! ### 5. The Exponential Riordan Group -/

/-- Identity exponential Riordan array `[1, X]`. -/
instance instOne : One (ExponentialRiordanArray R) where
  one := ofRiordanArray 1

/-- Group multiplication `[d₁, h₁] * [d₂, h₂] = [d₁ · (d₂ ∘ h₁), h₂ ∘ h₁]` on exponential Riordan
arrays. -/
instance instMul : Mul (ExponentialRiordanArray R) where
  mul D₁ D₂ := ofRiordanArray (D₁.toRiordanArray * D₂.toRiordanArray)

/-- Group inverse `[d, h]⁻¹ = [(d⁻¹ ∘ h⁻¹), h⁻¹]` on exponential Riordan arrays. -/
instance instInv : Inv (ExponentialRiordanArray R) where
  inv D := ofRiordanArray D.toRiordanArray⁻¹

@[simp]
theorem toRiordanArray_one : (1 : ExponentialRiordanArray R).toRiordanArray = 1 := by rfl

@[simp]
theorem toRiordanArray_mul (D₁ D₂ : ExponentialRiordanArray R) :
    (D₁ * D₂).toRiordanArray = D₁.toRiordanArray * D₂.toRiordanArray := by rfl

@[simp]
theorem toRiordanArray_inv (D : ExponentialRiordanArray R) :
    D⁻¹.toRiordanArray = D.toRiordanArray⁻¹ := by rfl

@[simp]
theorem ofRiordanArray_one : ofRiordanArray (1 : RiordanArray R) = 1 := by rfl

@[simp]
theorem ofRiordanArray_mul (D₁ D₂ : RiordanArray R) :
    ofRiordanArray (D₁ * D₂) = ofRiordanArray D₁ * ofRiordanArray D₂ := by rfl

@[simp]
theorem ofRiordanArray_inv (D : RiordanArray R) :
    ofRiordanArray D⁻¹ = (ofRiordanArray D)⁻¹ := by rfl

/-- Proper exponential Riordan arrays over `R` form a group under
`[d₁, h₁] * [d₂, h₂] = [d₁ · (d₂ ∘ h₁), h₂ ∘ h₁]`. -/
instance instGroup : Group (ExponentialRiordanArray R) where
  mul_assoc D₁ D₂ D₃ := toRiordanArray_injective (by simp [mul_assoc])
  one_mul D := toRiordanArray_injective (by simp)
  mul_one D := toRiordanArray_injective (by simp)
  inv_mul_cancel D := toRiordanArray_injective (by simp)

/-- Canonical group isomorphism between `ExponentialRiordanArray R` and `RiordanArray R`. -/
def equivRiordanArray : ExponentialRiordanArray R ≃* RiordanArray R where
  toFun := toRiordanArray
  invFun := ofRiordanArray
  left_inv := ofRiordanArray_toRiordanArray
  right_inv := toRiordanArray_ofRiordanArray
  map_mul' := toRiordanArray_mul

@[simp]
theorem equivRiordanArray_apply (D : ExponentialRiordanArray R) :
    equivRiordanArray D = D.toRiordanArray := by rfl

@[simp]
theorem equivRiordanArray_symm_apply (D : RiordanArray R) :
    equivRiordanArray.symm D = ofRiordanArray D := by rfl

@[simp]
theorem d_one : (1 : ExponentialRiordanArray R).d = 1 := by rfl

@[simp]
theorem h_one : (1 : ExponentialRiordanArray R).h = 1 := by rfl

@[simp]
theorem d_mul (D₁ D₂ : ExponentialRiordanArray R) :
    (D₁ * D₂).d = D₁.d * D₂.d.subst D₁.h.toPowerSeries := by rfl

@[simp]
theorem h_mul (D₁ D₂ : ExponentialRiordanArray R) : (D₁ * D₂).h = D₂.h * D₁.h := by rfl

@[simp]
theorem d_inv (D : ExponentialRiordanArray R) :
    D⁻¹.d = (↑(D.dUnit⁻¹) : R⟦X⟧).subst D.h⁻¹.toPowerSeries := by rfl

@[simp]
theorem h_inv (D : ExponentialRiordanArray R) : D⁻¹.h = D.h⁻¹ := by rfl

/-- Matrix entries of the identity exponential Riordan array `[1, X]`. -/
@[simp]
theorem entry_one (n k : ℕ) :
    (1 : ExponentialRiordanArray R).entry n k = if n = k then 1 else 0 := by
  rw [entry_eq_mul_riordanArray_entry, toRiordanArray_one, RiordanArray.entry_one]
  split_ifs with h
  · subst h
    rw [mul_one, mul_algebraMap_inv_factorial]
  · rw [mul_zero]

/-- Exponential Riordan group multiplication agrees with infinite lower-triangular matrix
multiplication on scaled entries. -/
@[simp]
theorem entry_mul (D₁ D₂ : ExponentialRiordanArray R) (n k : ℕ) :
    (D₁ * D₂).entry n k = ∑ j ∈ Finset.range (n + 1), D₁.entry n j * D₂.entry j k := by
  rw [entry_eq_mul_riordanArray_entry, toRiordanArray_mul, RiordanArray.entry_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [entry_eq_mul_riordanArray_entry, entry_eq_mul_riordanArray_entry]
  calc
    (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        (D₁.toRiordanArray.entry n j * D₂.toRiordanArray.entry j k) =
      (n.factorial : R) * (algebraMap ℚ R (1 / (j.factorial : ℚ)) * (j.factorial : R)) *
        algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        (D₁.toRiordanArray.entry n j * D₂.toRiordanArray.entry j k) := by
      rw [algebraMap_inv_factorial_mul, mul_one]
    _ = (n.factorial : R) * algebraMap ℚ R (1 / (j.factorial : ℚ)) *
          D₁.toRiordanArray.entry n j *
          ((j.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            D₂.toRiordanArray.entry j k) := by
      ring

/-- Matrix multiplication of exponential Riordan arrays restricted to `j ∈ [k, n]`. -/
theorem entry_mul_Icc (D₁ D₂ : ExponentialRiordanArray R) (n k : ℕ) :
    (D₁ * D₂).entry n k = ∑ j ∈ Finset.Icc k n, D₁.entry n j * D₂.entry j k := by
  rw [entry_mul]
  by_cases hkn : k ≤ n
  · refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hjn ↦ ?_).symm
    · simp only [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
    · simp only [Finset.mem_range, Finset.mem_Icc] at hj hjn
      rw [entry_eq_zero_of_lt (by omega : j < k), mul_zero]
  · rw [Finset.Icc_eq_empty hkn, Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < k :=
      lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (not_le.mp hkn)
    rw [entry_eq_zero_of_lt hjlt, mul_zero]

/-! ### 6. Conjugate Sheffer Sequences and the Umbral Group Homomorphism -/

/-- The **conjugate Sheffer polynomial sequence** of an exponential Riordan array `D = [d, h]`,
whose `n`-th polynomial has the `n`-th row of `D` as coefficients:
`conjSheffer D n = ∑_{k=0}^n D_{n,k} X^k`. -/
def conjSheffer (D : ExponentialRiordanArray R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (D.entry n k) * Polynomial.X ^ k

/-- Unfolding identity for `ExponentialRiordanArray.conjSheffer`. -/
theorem conjSheffer_def (D : ExponentialRiordanArray R) (n : ℕ) :
    D.conjSheffer n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (D.entry n k) * Polynomial.X ^ k := by
  rfl

/-- Every coefficient `(D.conjSheffer n).coeff k` equals the matrix entry `D.entry n k`. -/
@[simp, grind =]
theorem coeff_conjSheffer (D : ExponentialRiordanArray R) (n k : ℕ) :
    (D.conjSheffer n).coeff k = D.entry n k := by
  rw [conjSheffer_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · rw [D.entry_eq_zero_of_lt (not_le.mp hkn)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hjk

/-- The natural degree of `D.conjSheffer n` is at most `n`. -/
theorem natDegree_conjSheffer_le (D : ExponentialRiordanArray R) (n : ℕ) :
    (D.conjSheffer n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_conjSheffer, D.entry_eq_zero_of_lt hk]

/-- **Evaluated exponential generating function of `conjSheffer`**: evaluating `D.conjSheffer n`
at `x ∈ R` extracts `[Xⁿ / n!](d(X) · exp(x · h(X)))`. -/
theorem eval_conjSheffer_eq_egfCoeff (D : ExponentialRiordanArray R) (n : ℕ) (x : R) :
    (D.conjSheffer n).eval x =
      egfCoeff n (D.d * (PowerSeries.rescale x (PowerSeries.exp R)).subst D.h.toPowerSeries) := by
  rw [conjSheffer_def, Polynomial.eval_finsetSum, ← D.ftra_egf]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    egfCoeff_rescale_exp]

/-- Identification of `D.conjSheffer n` with `PaperLib.Polynomial.shefferSeq` for
`(D⁻¹.d, D⁻¹.h)`. -/
theorem conjSheffer_eq_shefferSeq (D : ExponentialRiordanArray R) (n : ℕ) :
    D.conjSheffer n =
      PaperLib.Polynomial.shefferSeq D⁻¹.d D⁻¹.h.toPowerSeries (isDeltaSeries_h D⁻¹) n := by
  have hsub : (isDeltaSeries_h D⁻¹).substInv = D.h.toPowerSeries :=
    ((isDeltaSeries_h D⁻¹).eq_substInv_of_subst_eq_X_right D.h.hasSubst <| by
      rw [h_inv, ← TauCeti.FormalCoordinate.toPowerSeries_mul, inv_mul_cancel,
        TauCeti.FormalCoordinate.toPowerSeries_one]).symm
  have hd : Ring.inverse (PowerSeries.subst D.h.toPowerSeries D⁻¹.d) = D.d := by
    have hmul : (D * D⁻¹).d = 1 := by rw [mul_inv_cancel, d_one]
    rw [d_mul] at hmul
    have hcomm : PowerSeries.subst D.h.toPowerSeries D⁻¹.d * D.d = 1 := by
      rwa [mul_comm] at hmul
    have hu : IsUnit (PowerSeries.subst D.h.toPowerSeries D⁻¹.d) :=
      IsUnit.of_mul_eq_one D.d hcomm
    calc
      Ring.inverse (PowerSeries.subst D.h.toPowerSeries D⁻¹.d) =
          Ring.inverse (PowerSeries.subst D.h.toPowerSeries D⁻¹.d) *
            (PowerSeries.subst D.h.toPowerSeries D⁻¹.d * D.d) := by
        rw [hcomm, mul_one]
      _ = D.d := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [PaperLib.Polynomial.shefferSeq_eq_sum, hsub, hd, conjSheffer_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, entry_eq_mul_riordanArray_entry, RiordanArray.entry_def,
    d_toRiordanArray, h_toRiordanArray]

/-- **Sheffer Theorem for Exponential Riordan Arrays**: over any nontrivial commutative
`ℚ`-algebra `R`, the row sequence `D.conjSheffer` is the Sheffer sequence for `(D⁻¹.d, D⁻¹.h)`. -/
theorem isShefferSequence_conjSheffer [Nontrivial R] (D : ExponentialRiordanArray R) :
    PaperLib.Polynomial.IsShefferSequence D⁻¹.d D⁻¹.h.toPowerSeries D.conjSheffer := by
  have h : D.conjSheffer =
      PaperLib.Polynomial.shefferSeq D⁻¹.d D⁻¹.h.toPowerSeries (isDeltaSeries_h D⁻¹) :=
    funext D.conjSheffer_eq_shefferSeq
  rw [h]
  exact PaperLib.Polynomial.isShefferSequence_shefferSeq D⁻¹.isUnit_constantCoeff_d
    (isDeltaSeries_h D⁻¹)

/-- The conjugate Sheffer sequence of the identity array `1 = [1, X]` is the monomial basis
`n ↦ X ^ n`. -/
@[simp]
theorem conjSheffer_one (n : ℕ) :
    (1 : ExponentialRiordanArray R).conjSheffer n = Polynomial.X ^ n := by
  rw [conjSheffer_def, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    rw [entry_one, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkn, map_zero, zero_mul]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- **Umbral Group Homomorphism Law**: the conjugate Sheffer sequence of a product `D₁ * D₂` is
the umbral composition of `D₁.conjSheffer` with `D₂.conjSheffer`. -/
theorem conjSheffer_mul (D₁ D₂ : ExponentialRiordanArray R) (n : ℕ) :
    (D₁ * D₂).conjSheffer n = umbralComp D₁.conjSheffer D₂.conjSheffer n := by
  ext k
  rw [coeff_conjSheffer, entry_mul,
    umbralComp_eq_sum_range D₁.conjSheffer D₂.conjSheffer (D₁.natDegree_conjSheffer_le n),
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, coeff_conjSheffer, coeff_conjSheffer]

end General

/-! ### 7. Classical Exponential Riordan Arrays: Pascal, Signed Pascal, and Laguerre -/

/-- The **Pascal exponential Riordan array** `[exp X, X]` over `R`, whose `(n, k)`-entry is the
binomial coefficient `(n.choose k : R)`. -/
def pascal (R : Type*) [CommRing R] [Algebra ℚ R] : ExponentialRiordanArray R where
  d := PowerSeries.exp R
  isUnit_constantCoeff_d := by simp
  h := 1

/-- The **signed Pascal exponential Riordan array** `[exp X, -X]` over `R`, an involution whose
`(n, k)`-entry is `(-1)^k * (n.choose k : R)`. -/
def signedPascal (R : Type*) [CommRing R] [Algebra ℚ R] : ExponentialRiordanArray R where
  d := PowerSeries.exp R
  isUnit_constantCoeff_d := by simp
  h :=
    { toPowerSeries := -PowerSeries.X
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by simp }

/-- The **Laguerre exponential Riordan array** `[(1 - X)⁻¹, -X(1 - X)⁻¹]` over `R`, whose
`(l, j)`-entry equals `l! * [X^j] L_l(X) = l! * (-1)^j * C(l, j) / j!`. -/
def laguerre (R : Type*) [CommRing R] [Algebra ℚ R] : ExponentialRiordanArray R where
  d := (PowerSeries.invOneSubPow R 1).val
  isUnit_constantCoeff_d := by
    rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R 1 zero_lt_one]
    simp
  h :=
    { toPowerSeries := -PowerSeries.X * (PowerSeries.invOneSubPow R 1).val
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by
        rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R 1 zero_lt_one]
        simp }

section Examples

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp]
theorem d_pascal : (pascal R).d = PowerSeries.exp R := by rfl

@[simp]
theorem h_pascal : (pascal R).h = 1 := by rfl

/-- The coordinate series of `pascal R` is `X`. -/
theorem toPowerSeries_h_pascal : (pascal R).h.toPowerSeries = PowerSeries.X := by rfl

/-- The `(n, k)`-entry of `pascal R` is the binomial coefficient `(n.choose k : R)`. -/
@[simp]
theorem entry_pascal (n k : ℕ) : (pascal R).entry n k = (n.choose k : R) := by
  by_cases hkn : k ≤ n
  · rw [entry_def, d_pascal, toPowerSeries_h_pascal, egfCoeff_mul]
    rw [Finset.sum_eq_single (n - k)]
    · have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
      rw [egfCoeff_exp, mul_one, egfCoeff_smul, egfCoeff_X_pow, hsub]
      simp only [↓reduceIte]
      rw [algebraMap_inv_factorial_mul, mul_one, Nat.choose_symm hkn]
    · intro r hr hrne
      have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hne : n - r ≠ k := by omega
      rw [egfCoeff_exp, mul_one, egfCoeff_smul, egfCoeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [entry_eq_zero_of_lt (not_le.mp hkn), Nat.choose_eq_zero_of_lt (not_le.mp hkn),
      Nat.cast_zero]

/-- The conjugate Sheffer polynomials of `pascal R` are `(X + 1) ^ n`. -/
theorem conjSheffer_pascal (n : ℕ) :
    (pascal R).conjSheffer n = (Polynomial.X + 1 : R[X]) ^ n := by
  rw [conjSheffer_def, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [entry_pascal, one_pow, mul_one, Polynomial.C_eq_natCast, mul_comm]

@[simp]
theorem d_signedPascal : (signedPascal R).d = PowerSeries.exp R := by rfl

@[simp]
theorem toPowerSeries_h_signedPascal :
    (signedPascal R).h.toPowerSeries = -PowerSeries.X := by rfl

/-- The `(n, k)`-entry of `signedPascal R` is `(-1 : R) ^ k * (n.choose k : R)`. -/
@[simp]
theorem entry_signedPascal (n k : ℕ) :
    (signedPascal R).entry n k = (-1 : R) ^ k * (n.choose k : R) := by
  have hneg : (-PowerSeries.X : R⟦X⟧) ^ k = (-1 : R) ^ k • PowerSeries.X ^ k := by
    rw [← neg_one_smul R (PowerSeries.X : R⟦X⟧), smul_pow]
  rw [entry_eq_mul_riordanArray_entry, RiordanArray.entry_def, d_toRiordanArray, h_toRiordanArray,
    d_signedPascal, toPowerSeries_h_signedPascal, hneg, mul_smul_comm, PowerSeries.coeff_smul,
    smul_eq_mul, ← entry_pascal n k, entry_eq_mul_riordanArray_entry, RiordanArray.entry_def,
    d_toRiordanArray, h_toRiordanArray, d_pascal, toPowerSeries_h_pascal]
  ring

/-- `signedPascal R` is an involution in `ExponentialRiordanArray R`. -/
@[simp]
theorem signedPascal_mul_self : signedPascal R * signedPascal R = 1 := by
  have hexp_subst :
      (PowerSeries.exp R).subst (-(PowerSeries.X : R⟦X⟧)) =
        PowerSeries.rescale (-1 : R) (PowerSeries.exp R) := by
    ext m
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp R) (by simp) m,
      Finset.sum_eq_single m]
    · rw [← neg_one_smul R (PowerSeries.X : R⟦X⟧), smul_pow, PowerSeries.coeff_smul,
        PowerSeries.coeff_X_pow_self, PowerSeries.coeff_rescale]
      simp only [smul_eq_mul]
      ring
    · intro k hk hkm
      rw [← neg_one_smul R (PowerSeries.X : R⟦X⟧), smul_pow, PowerSeries.coeff_smul,
        PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkm, smul_zero,
        smul_zero]
    · intro hm
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
  ext1
  · rw [d_mul, d_signedPascal, toPowerSeries_h_signedPascal, hexp_subst, d_one]
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (1 : R) (-1 : R)
    simpa only [PowerSeries.rescale_one, RingHom.id_apply, add_neg_cancel,
      PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one]
      using h1
  · apply TauCeti.FormalCoordinate.ext
    rw [h_mul, TauCeti.FormalCoordinate.toPowerSeries_mul, h_one,
      TauCeti.FormalCoordinate.toPowerSeries_one]
    nth_rw 2 [toPowerSeries_h_signedPascal]
    rw [← zero_sub, PowerSeries.subst_sub (signedPascal R).h.hasSubst, PowerSeries.subst_zero,
      PowerSeries.subst_X (signedPascal R).h.hasSubst, zero_sub, toPowerSeries_h_signedPascal,
      neg_neg]

@[simp]
theorem inv_signedPascal : (signedPascal R)⁻¹ = signedPascal R :=
  inv_eq_of_mul_eq_one_right signedPascal_mul_self

@[simp]
theorem d_laguerre : (laguerre R).d = (PowerSeries.invOneSubPow R 1).val := by rfl

@[simp]
theorem toPowerSeries_h_laguerre :
    (laguerre R).h.toPowerSeries = -PowerSeries.X * (PowerSeries.invOneSubPow R 1).val := by rfl

/-- Explicit closed-form formula for the `(l, j)`-entry of `laguerre R`:
`l! * (-1)^j * C(l, j) * (1 / j!)`. -/
@[simp]
theorem entry_laguerre (l j : ℕ) :
    (laguerre R).entry l j =
      (l.factorial : R) * (-1 : R) ^ j * (l.choose j : R) *
        algebraMap ℚ R (1 / (j.factorial : ℚ)) := by
  have hd1 : (PowerSeries.invOneSubPow R 1).val = PowerSeries.mk 1 := by
    ext m
    simp [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R 1 zero_lt_one]
  have hord : (laguerre R).toRiordanArray.entry l j = (-1 : R) ^ j * (l.choose j : R) := by
    have hpow : (-PowerSeries.X * PowerSeries.mk (1 : ℕ → R)) ^ j =
        (-1 : R) ^ j • (PowerSeries.X ^ j * PowerSeries.mk (1 : ℕ → R) ^ j) := by
      rw [neg_mul, ← neg_one_smul R (PowerSeries.X * PowerSeries.mk (1 : ℕ → R)), smul_pow,
        mul_pow]
    rw [RiordanArray.entry_def, d_toRiordanArray, h_toRiordanArray, d_laguerre,
      toPowerSeries_h_laguerre, hd1, hpow, mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul,
      ← mul_assoc, mul_comm (PowerSeries.mk 1) (PowerSeries.X ^ j), mul_assoc, ← pow_succ',
      PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_X_pow_mul']
    congr 1
    split_ifs with h
    · rw [PowerSeries.coeff_mk, Nat.add_sub_of_le h]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero]
  rw [entry_eq_mul_riordanArray_entry, hord]
  ring

/-- The `(l, j)`-entry of `laguerre R` equals `l!` times the `j`-th coefficient of the classical
Laguerre polynomial `L_l` scalar-extended to `R[X]`. -/
theorem entry_laguerre_eq_factorial_mul_coeff (l j : ℕ) :
    (laguerre R).entry l j =
      (l.factorial : R) * ((PaperLib.Polynomial.laguerre l).map (algebraMap ℚ R)).coeff j := by
  rw [entry_laguerre, PaperLib.Polynomial.coeff_map_laguerre]
  conv_rhs =>
    rw [div_eq_mul_one_div, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

/-- The `l`-th conjugate Sheffer polynomial of `laguerre R` is `l! • L_l(X)` in `R[X]`. -/
theorem conjSheffer_laguerre (l : ℕ) :
    (laguerre R).conjSheffer l =
      (l.factorial : R) • (PaperLib.Polynomial.laguerre l).map (algebraMap ℚ R) := by
  ext j
  rw [coeff_conjSheffer, entry_laguerre_eq_factorial_mul_coeff, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]

/-- `laguerre R` is an involution in `ExponentialRiordanArray R`. -/
@[simp]
theorem laguerre_mul_self : laguerre R * laguerre R = 1 := by
  have hd_mul : (PowerSeries.invOneSubPow R 1).val * (1 - PowerSeries.X : R⟦X⟧) = 1 := by
    simpa only [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] using
      (PowerSeries.invOneSubPow R 1).val_inv
  have hh_one_sub : 1 - (laguerre R).h.toPowerSeries = (PowerSeries.invOneSubPow R 1).val := by
    calc
      1 - (laguerre R).h.toPowerSeries =
          (1 - (laguerre R).h.toPowerSeries) *
            ((1 - PowerSeries.X) * (PowerSeries.invOneSubPow R 1).val) := by
        rw [mul_comm (1 - PowerSeries.X), hd_mul, mul_one]
      _ = ((1 - PowerSeries.X) - (laguerre R).h.toPowerSeries * (1 - PowerSeries.X)) *
            (PowerSeries.invOneSubPow R 1).val := by
        ring
      _ = (PowerSeries.invOneSubPow R 1).val := by
        rw [toPowerSeries_h_laguerre, mul_assoc, hd_mul, mul_one]
        ring
  have hd_subst :
      ((PowerSeries.invOneSubPow R 1).val).subst (laguerre R).h.toPowerSeries =
        1 - PowerSeries.X := by
    have h1 :
        ((PowerSeries.invOneSubPow R 1).val * (1 - PowerSeries.X)).subst
          (laguerre R).h.toPowerSeries = 1 := by
      rw [hd_mul, PowerSeries.subst_one]
    rw [PowerSeries.subst_mul (laguerre R).h.hasSubst,
      PowerSeries.subst_sub (laguerre R).h.hasSubst, PowerSeries.subst_one,
      PowerSeries.subst_X (laguerre R).h.hasSubst, hh_one_sub] at h1
    calc
      ((PowerSeries.invOneSubPow R 1).val).subst (laguerre R).h.toPowerSeries =
          ((PowerSeries.invOneSubPow R 1).val).subst (laguerre R).h.toPowerSeries *
            ((PowerSeries.invOneSubPow R 1).val * (1 - PowerSeries.X)) := by
        rw [hd_mul, mul_one]
      _ = 1 - PowerSeries.X := by
        rw [← mul_assoc, h1, one_mul]
  ext1
  · rw [d_mul, d_laguerre, hd_subst, hd_mul, d_one]
  · apply TauCeti.FormalCoordinate.ext
    rw [h_mul, TauCeti.FormalCoordinate.toPowerSeries_mul, h_one,
      TauCeti.FormalCoordinate.toPowerSeries_one]
    nth_rw 2 [toPowerSeries_h_laguerre]
    rw [PowerSeries.subst_mul (laguerre R).h.hasSubst, ← zero_sub (PowerSeries.X : R⟦X⟧),
      PowerSeries.subst_sub (laguerre R).h.hasSubst, PowerSeries.subst_zero,
      PowerSeries.subst_X (laguerre R).h.hasSubst, zero_sub, hd_subst, toPowerSeries_h_laguerre]
    calc
      -(-PowerSeries.X * (PowerSeries.invOneSubPow R 1).val) * (1 - PowerSeries.X) =
          PowerSeries.X * ((PowerSeries.invOneSubPow R 1).val * (1 - PowerSeries.X)) := by ring
      _ = PowerSeries.X := by rw [hd_mul, mul_one]

@[simp]
theorem inv_laguerre : (laguerre R)⁻¹ = laguerre R :=
  inv_eq_of_mul_eq_one_right laguerre_mul_self

end Examples

end ExponentialRiordanArray

end Combinatorics
