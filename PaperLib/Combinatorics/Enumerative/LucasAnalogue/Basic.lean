module

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Combinatorics.BoardTiling.Basic
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Generalized Lucas Sequences, Lucastorials, and Monomino--Domino Tilings

This module develops the bivariate generalized Lucas sequence
`PaperLib.Combinatorics.lucasSeq s t n`, its universal polynomial lifts
`PaperLib.Combinatorics.lucasPoly` and `PaperLib.Combinatorics.lucasPolyInt`, the Lucastorial
`PaperLib.Combinatorics.lucastorial s t n`, and their combinatorial interpretations via
weighted monomino--domino tilings of one-dimensional boards and Young diagrams.

## Main declarations

* `PaperLib.Combinatorics.lucasSeq`, `PaperLib.Combinatorics.lucasSeq_add_one`,
  `PaperLib.Combinatorics.lucasSeq_mul_sub_add_one`,
  `PaperLib.Combinatorics.lucasSeq_succ_mul_sub`:
  generalized Lucas sequences `{n}_{s, t}` over semirings, functoriality, relation to
  `LinearRecurrence.lucasU`, and division-free addition laws.
* `PaperLib.Combinatorics.lucasPoly`, `PaperLib.Combinatorics.lucasPolyInt`,
  `PaperLib.Combinatorics.eval₂_lucasPoly`, `PaperLib.Combinatorics.aeval_lucasPolyInt`,
  `PaperLib.Combinatorics.lucasPoly_ne_zero`,
  `PaperLib.Combinatorics.lucasPoly_two_add_three_ne_five`,
  `PaperLib.Combinatorics.lucasPoly_two_mul_three_ne_six`:
  universal bivariate Lucas polynomials in `ℕ[X₀, X₁]` and `ℤ[X₀, X₁]`, specialization
  properties, nonvanishing, and non-additivity/non-multiplicativity witnesses.
* `PaperLib.Combinatorics.lucasSeq_two_neg_one`, `PaperLib.Combinatorics.lucasSeq_one_add_neg`,
  `PaperLib.Combinatorics.lucasSeq_two_mul_X_neg_one`, `PaperLib.Combinatorics.lucasSeq_one_one`:
  specializations to natural numbers, `QAnalogue.qInt`, second-kind Chebyshev polynomials
  `Polynomial.Chebyshev.U`, and `Nat.fib`.
* `PaperLib.Combinatorics.lucastorial`, `PaperLib.Combinatorics.lucastorialPoly`,
  `PaperLib.Combinatorics.lucastorialPolyInt`,
  `PaperLib.Combinatorics.lucastorial_two_neg_one`,
  `PaperLib.Combinatorics.lucastorial_one_add_neg`,
  `PaperLib.Combinatorics.lucastorial_one_one`:
  Lucastorials `{n}!`, their universal bivariate polynomials, and specializations to `n!`,
  `QAnalogue.qFactorial`, and Fibonacci factorials.
* `PaperLib.Finpartition.monominoCount`, `PaperLib.Finpartition.dominoCount`,
  `PaperLib.Finpartition.tilingWeight`, `PaperLib.Finpartition.tilingSetWeight`,
  `PaperLib.Finpartition.tilingSetWeight_boardTilings_one_two`,
  `PaperLib.Finpartition.tilingSetWeight_boardTilings_one_two_pred`:
  weighted monomino--domino board tilings and the identity `wt 𝒯(n - 1) = {n}`.
* `PaperLib.YoungDiagram.IsHorizOneTwoTile`, `PaperLib.YoungDiagram.horizOneTwoTilings`,
  `PaperLib.YoungDiagram.tilingSetWeight_horizOneTwoTilings`,
  `PaperLib.YoungDiagram.tilingSetWeight_horizOneTwoTilings_staircase`:
  horizontal monomino--domino tilings of Young diagrams, product decomposition across rows, and
  the staircase Lucastorial identity `wt 𝒯(δ_{n - 1}) = {n}!`.

## References

* B. E. Sagan and C. D. Savage, *Combinatorial interpretations of binomial coefficient analogues
  related to Lucas sequences*, Integers 10 (2010), A52, DOI 10.1515/integ.2010.052.
* A. T. Benjamin and S. S. Plott, *A combinatorial approach to Fibonomial coefficients*,
  Fibonacci Quart. 46/47 (2008/2009), 7--9, DOI 10.1080/00150517.2008.12428181.
* A. T. Benjamin and J. J. Quinn, *Proofs that Really Count*, Mathematical Association of America,
  2003, DOI 10.5948/9781614442080.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  DOI 10.1002/9781118033067.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI 10.1017/cbo9780511805967.
-/

public section

namespace PaperLib

namespace Combinatorics

/-! ### Generalized Lucas Sequences and Addition Laws -/

section LucasSeqSemiring

variable {R : Type*} [Semiring R]

/-- The generalized Lucas sequence `{n}_{s, t}` over a semiring `R`, defined by
`{0} = 0`, `{1} = 1`, and `{n + 2} = s * {n + 1} + t * {n}`. -/
def lucasSeq (s t : R) (n : ℕ) : R := LinearRecurrence.horadam 0 1 s t n

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasSeq` via `LinearRecurrence.horadam`. -/
theorem lucasSeq_def (s t : R) (n : ℕ) :
    lucasSeq s t n = LinearRecurrence.horadam 0 1 s t n := by rfl

@[simp, grind =] theorem lucasSeq_zero (s t : R) : lucasSeq s t 0 = 0 := by rfl

@[simp, grind =] theorem lucasSeq_one (s t : R) : lucasSeq s t 1 = 1 := by rfl

@[simp, grind =] theorem lucasSeq_add_two (s t : R) (n : ℕ) :
    lucasSeq s t (n + 2) = s * lucasSeq s t (n + 1) + t * lucasSeq s t n := by rfl

/-- Evaluation `{2}_{s, t} = s`. -/
theorem lucasSeq_two (s t : R) : lucasSeq s t 2 = s := by simp

/-- Evaluation `{3}_{s, t} = s ^ 2 + t`. -/
theorem lucasSeq_three (s t : R) : lucasSeq s t 3 = s ^ 2 + t := by simp [sq]

/-- Functoriality of `PaperLib.Combinatorics.lucasSeq` under semiring homomorphisms. -/
theorem map_lucasSeq {S : Type*} [Semiring S] (f : R →+* S) (s t : R) (n : ℕ) :
    f (lucasSeq s t n) = lucasSeq (f s) (f t) n := by
  simpa [lucasSeq_def] using LinearRecurrence.horadam_map f 0 1 s t n

/-- Specialization `(s, t) = (1, 1)` recovers the Fibonacci sequence `Nat.fib`. -/
theorem lucasSeq_one_one (n : ℕ) : lucasSeq (1 : R) 1 n = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => rw [lucasSeq_add_two, ih0, ih1, Nat.fib_add_two]; push_cast; simp [add_comm]

end LucasSeqSemiring

section LucasSeqCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Evaluation `{4}_{s, t} = s ^ 3 + 2 * s * t` over a commutative semiring. -/
theorem lucasSeq_four (s t : R) : lucasSeq s t 4 = s ^ 3 + 2 * s * t := by
  rw [lucasSeq_add_two, lucasSeq_three, lucasSeq_two]; ring

/-- Evaluation `{5}_{s, t} = s ^ 4 + 3 * s ^ 2 * t + t ^ 2` over a commutative semiring. -/
theorem lucasSeq_five (s t : R) : lucasSeq s t 5 = s ^ 4 + 3 * s ^ 2 * t + t ^ 2 := by
  rw [lucasSeq_add_two, lucasSeq_four, lucasSeq_three]; ring

/-- Evaluation `{6}_{s, t} = s ^ 5 + 4 * s ^ 3 * t + 3 * s * t ^ 2` over a commutative semiring. -/
theorem lucasSeq_six (s t : R) : lucasSeq s t 6 = s ^ 5 + 4 * s ^ 3 * t + 3 * s * t ^ 2 := by
  rw [lucasSeq_add_two, lucasSeq_five, lucasSeq_four]; ring

/-- **Fundamental Lucas addition law** over any commutative semiring `R`:
`{a + 1} * {b + 1} + t * {a} * {b} = {a + b + 1}`. -/
theorem lucasSeq_add_one (s t : R) (a b : ℕ) :
    lucasSeq s t (a + 1) * lucasSeq s t (b + 1) + t * lucasSeq s t a * lucasSeq s t b =
      lucasSeq s t (a + b + 1) := by
  induction b using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [lucasSeq_two, lucasSeq_one, mul_one, mul_comm (lucasSeq s t (a + 1)) s,
      ← lucasSeq_add_two s t a]
  | more b ih0 ih1 =>
    have hstep :
        lucasSeq s t (a + 1) * lucasSeq s t (b + 3) + t * lucasSeq s t a * lucasSeq s t (b + 2) =
          s * (lucasSeq s t (a + 1) * lucasSeq s t (b + 2) +
              t * lucasSeq s t a * lucasSeq s t (b + 1)) +
            t * (lucasSeq s t (a + 1) * lucasSeq s t (b + 1) +
              t * lucasSeq s t a * lucasSeq s t b) := by
      rw [lucasSeq_add_two s t (b + 1), lucasSeq_add_two s t b]; ring
    rw [hstep, ih1, ih0, show a + (b + 2) + 1 = a + b + 1 + 2 by omega,
      show a + (b + 1) + 1 = a + b + 1 + 1 by omega, ← lucasSeq_add_two]

/-- Shifted Lucas addition law for `1 ≤ k ≤ n`. -/
theorem lucasSeq_mul_sub_add_one (s t : R) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    lucasSeq s t k * lucasSeq s t (n - k + 1) + t * lucasSeq s t (k - 1) * lucasSeq s t (n - k) =
      lucasSeq s t n := by
  have h := lucasSeq_add_one s t (k - 1) (n - k)
  rwa [Nat.sub_add_cancel hk1, show k - 1 + (n - k) + 1 = n by omega] at h

/-- Shifted Lucas addition law for `k + 1 ≤ n`. -/
theorem lucasSeq_succ_mul_sub (s t : R) {n k : ℕ} (hkn : k + 1 ≤ n) :
    lucasSeq s t (k + 1) * lucasSeq s t (n - k) + t * lucasSeq s t k * lucasSeq s t (n - k - 1) =
      lucasSeq s t n := by
  have h := lucasSeq_add_one s t k (n - k - 1)
  rwa [show n - k - 1 + 1 = n - k by omega, show k + (n - k - 1) + 1 = n by omega] at h

end LucasSeqCommSemiring

section LucasSeqCommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, `PaperLib.Combinatorics.lucasSeq s t` coincides with
`LinearRecurrence.lucasU s (-t)`. -/
theorem lucasSeq_eq_lucasU (s t : R) (n : ℕ) :
    lucasSeq s t n = LinearRecurrence.lucasU s (-t) n := by
  exact LinearRecurrence.horadam_zero_one_eq_lucasU s t n

/-- Specialization `(s, t) = (2, -1)` recovers the natural numbers cast into `R`. -/
theorem lucasSeq_two_neg_one (n : ℕ) : lucasSeq (2 : R) (-1) n = (n : R) := by
  simpa [lucasSeq_def] using LinearRecurrence.horadam_parabolic_zero_one_one (R := R) n

/-- Specialization `(s, t) = (1 + q, -q)` recovers the `q`-integer `QAnalogue.qInt q n`. -/
theorem lucasSeq_one_add_neg (q : R) (n : ℕ) :
    lucasSeq (1 + q) (-q) n = QAnalogue.qInt q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasSeq_add_two, ih0, ih1, QAnalogue.qInt_succ q (n + 1), QAnalogue.qInt_succ q n,
      pow_succ']; ring

/-- Specialization `(s, t) = (2 * X, -1)` in `R[X]` recovers the Chebyshev polynomial of the
second kind `Polynomial.Chebyshev.U R ((n : ℤ) - 1)`. -/
theorem lucasSeq_two_mul_X_neg_one (n : ℕ) :
    lucasSeq (2 * Polynomial.X : Polynomial R) (-1) n =
      Polynomial.Chebyshev.U R ((n : ℤ) - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hstep := Polynomial.Chebyshev.U_add_two R ((n : ℤ) - 1)
    rw [show ((n : ℤ) - 1) + 1 = ((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
      show ((n : ℤ) - 1) + 2 = ((n + 2 : ℕ) : ℤ) - 1 by push_cast; ring] at hstep
    rw [lucasSeq_add_two, ih0, ih1, hstep]; simp only [Nat.cast_add, Nat.cast_one]; ring

/-- Positive-index form of `lucasSeq_two_mul_X_neg_one`: for `1 ≤ n`,
`lucasSeq (2 * Polynomial.X) (-1) n = Polynomial.Chebyshev.U R (n - 1 : ℕ)`. -/
theorem lucasSeq_two_mul_X_neg_one_of_pos {n : ℕ} (hn : 1 ≤ n) :
    lucasSeq (2 * Polynomial.X : Polynomial R) (-1) n =
      Polynomial.Chebyshev.U R (n - 1 : ℕ) := by
  rw [lucasSeq_two_mul_X_neg_one, Int.ofNat_sub hn, Nat.cast_one]

end LucasSeqCommRing

/-! ### Universal Bivariate Lucas Polynomials -/

section LucasPoly

/-- Universal bivariate Lucas polynomial `{n} ∈ ℕ[s, t]`. -/
noncomputable def lucasPoly (n : ℕ) : MvPolynomial (Fin 2) ℕ :=
  lucasSeq (MvPolynomial.X 0) (MvPolynomial.X 1) n

/-- Universal bivariate Lucas polynomial `{n} ∈ ℤ[s, t]`. -/
noncomputable def lucasPolyInt (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  lucasSeq (MvPolynomial.X 0) (MvPolynomial.X 1) n

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasPoly`. -/
theorem lucasPoly_def (n : ℕ) :
    lucasPoly n = lucasSeq (MvPolynomial.X 0) (MvPolynomial.X 1) n := by rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasPolyInt`. -/
theorem lucasPolyInt_def (n : ℕ) :
    lucasPolyInt n = lucasSeq (MvPolynomial.X 0) (MvPolynomial.X 1) n := by rfl

/-- Mapping coefficients of `lucasPoly n` along `Int.ofNatHom` produces `lucasPolyInt n`. -/
theorem map_lucasPoly_int (n : ℕ) :
    MvPolynomial.map Int.ofNatHom (lucasPoly n) = lucasPolyInt n := by
  rw [lucasPoly_def, lucasPolyInt_def, map_lucasSeq]; simp only [MvPolynomial.map_X]

/-- Universal evaluation of `lucasPoly n` at `(s, t)` in any commutative semiring `R`. -/
theorem eval₂_lucasPoly {R : Type*} [CommSemiring R] (s t : R) (n : ℕ) :
    MvPolynomial.eval₂ (algebraMap ℕ R) ![s, t] (lucasPoly n) = lucasSeq s t n := by
  simpa [lucasPoly_def] using map_lucasSeq
    (MvPolynomial.eval₂Hom (algebraMap ℕ R) ![s, t]) (MvPolynomial.X 0) (MvPolynomial.X 1) n

/-- Universal algebra evaluation of `lucasPolyInt n` at `(s, t)` in any commutative ring `R`. -/
theorem aeval_lucasPolyInt {R : Type*} [CommRing R] (s t : R) (n : ℕ) :
    MvPolynomial.aeval ![s, t] (lucasPolyInt n) = lucasSeq s t n := by
  simpa [lucasPolyInt_def] using map_lucasSeq
    (MvPolynomial.aeval ![s, t] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R).toRingHom
    (MvPolynomial.X 0) (MvPolynomial.X 1) n

/-- Nonvanishing of `lucasPoly n` for every `n ≥ 1`. -/
theorem lucasPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : lucasPoly n ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval₂ (algebraMap ℕ ℕ) ![1, 1]) h
  rw [eval₂_lucasPoly, MvPolynomial.eval₂_zero, lucasSeq_one_one] at he
  exact (Nat.fib_pos.mpr hn).ne' he

/-- Nonvanishing of `lucasPolyInt n` for every `n ≥ 1`. -/
theorem lucasPolyInt_ne_zero {n : ℕ} (hn : 1 ≤ n) : lucasPolyInt n ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.aeval ![(1 : ℤ), 1]) h
  rw [aeval_lucasPolyInt, map_zero, lucasSeq_one_one] at he
  exact (Int.natCast_pos.mpr (Nat.fib_pos.mpr hn)).ne' he

/-- Non-additivity witness: `lucasPoly 2 + lucasPoly 3 ≠ lucasPoly 5`. -/
theorem lucasPoly_two_add_three_ne_five : lucasPoly 2 + lucasPoly 3 ≠ lucasPoly 5 := by
  intro h
  have he := congrArg (MvPolynomial.eval₂ (algebraMap ℕ ℕ) ![1, 1]) h
  simp only [MvPolynomial.eval₂_add, eval₂_lucasPoly, lucasSeq_one_one] at he
  norm_num [Nat.fib_add_two] at he

/-- Non-additivity witness over `ℤ`: `lucasPolyInt 2 + lucasPolyInt 3 ≠ lucasPolyInt 5`. -/
theorem lucasPolyInt_two_add_three_ne_five :
    lucasPolyInt 2 + lucasPolyInt 3 ≠ lucasPolyInt 5 := by
  intro h
  have he := congrArg (MvPolynomial.aeval ![(1 : ℤ), 1]) h
  simp only [map_add, aeval_lucasPolyInt, lucasSeq_one_one] at he
  norm_num [Nat.fib_add_two] at he

/-- Non-multiplicativity witness: `lucasPoly 2 * lucasPoly 3 ≠ lucasPoly 6`. -/
theorem lucasPoly_two_mul_three_ne_six : lucasPoly 2 * lucasPoly 3 ≠ lucasPoly 6 := by
  intro h
  have he := congrArg (MvPolynomial.eval₂ (algebraMap ℕ ℕ) ![1, 1]) h
  simp only [MvPolynomial.eval₂_mul, eval₂_lucasPoly, lucasSeq_one_one] at he
  norm_num [Nat.fib_add_two] at he

/-- Non-multiplicativity witness over `ℤ`: `lucasPolyInt 2 * lucasPolyInt 3 ≠ lucasPolyInt 6`. -/
theorem lucasPolyInt_two_mul_three_ne_six :
    lucasPolyInt 2 * lucasPolyInt 3 ≠ lucasPolyInt 6 := by
  intro h
  have he := congrArg (MvPolynomial.aeval ![(1 : ℤ), 1]) h
  simp only [map_mul, aeval_lucasPolyInt, lucasSeq_one_one] at he
  norm_num [Nat.fib_add_two] at he

end LucasPoly

/-! ### Lucastorial and Universal Lucastorial Polynomials -/

section LucastorialSemiring

variable {R : Type*} [Semiring R]

/-- The Lucastorial `{n}!_{s, t} = ∏ i ∈ [1, n], {i}_{s, t}` over a semiring `R`. -/
def lucastorial (s t : R) : ℕ → R
  | 0 => 1
  | n + 1 => lucastorial s t n * lucasSeq s t (n + 1)

/-- Definitional unfolding of `PaperLib.Combinatorics.lucastorial`. -/
theorem lucastorial_def (s t : R) (n : ℕ) :
    lucastorial s t n = match n with
      | 0 => 1
      | k + 1 => lucastorial s t k * lucasSeq s t (k + 1) := by cases n <;> rfl

@[simp, grind =] theorem lucastorial_zero (s t : R) : lucastorial s t 0 = 1 := by rfl

@[grind =] theorem lucastorial_succ (s t : R) (n : ℕ) :
    lucastorial s t (n + 1) = lucastorial s t n * lucasSeq s t (n + 1) := by rfl

@[simp, grind =] theorem lucastorial_one (s t : R) : lucastorial s t 1 = 1 := by
  simp [lucastorial_succ]

/-- Functoriality of `PaperLib.Combinatorics.lucastorial` under semiring homomorphisms. -/
theorem map_lucastorial {S : Type*} [Semiring S] (f : R →+* S) (s t : R) (n : ℕ) :
    f (lucastorial s t n) = lucastorial (f s) (f t) n := by
  induction n with | zero => simp | succ n ih => simp [lucastorial_succ, ih, map_lucasSeq]

end LucastorialSemiring

section LucastorialCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Product representation `{n}!_{s, t} = ∏ i ∈ Finset.Icc 1 n, {i}_{s, t}` over any
commutative semiring `R`. -/
theorem lucastorial_eq_prod_Icc (s t : R) (n : ℕ) :
    lucastorial s t n = ∏ i ∈ Finset.Icc 1 n, lucasSeq s t i := by
  induction n with
  | zero => simp
  | succ n ih => rw [lucastorial_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Specialization `(s, t) = (1, 1)` recovers the Fibonorial `∏ i ∈ Finset.Icc 1 n, Nat.fib i`. -/
theorem lucastorial_one_one (n : ℕ) :
    lucastorial (1 : R) 1 n = ∏ i ∈ Finset.Icc 1 n, (Nat.fib i : R) := by
  rw [lucastorial_eq_prod_Icc]; exact Finset.prod_congr rfl fun i _ ↦ lucasSeq_one_one i

end LucastorialCommSemiring

section LucastorialCommRing

variable {R : Type*} [CommRing R]

/-- Specialization `(s, t) = (2, -1)` recovers the ordinary factorial `n!`. -/
theorem lucastorial_two_neg_one (n : ℕ) :
    lucastorial (2 : R) (-1) n = (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lucastorial_succ, ih, lucasSeq_two_neg_one, ← Nat.cast_mul, mul_comm,
      ← Nat.factorial_succ]

/-- Specialization `(s, t) = (1 + q, -q)` recovers the `q`-factorial `QAnalogue.qFactorial q n`. -/
theorem lucastorial_one_add_neg (q : R) (n : ℕ) :
    lucastorial (1 + q) (-q) n = QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [lucastorial_succ, ih, lucasSeq_one_add_neg, QAnalogue.qFactorial_succ]

end LucastorialCommRing

section LucastorialPoly

/-- Universal bivariate Lucastorial polynomial `{n}! ∈ ℕ[s, t]`. -/
noncomputable def lucastorialPoly (n : ℕ) : MvPolynomial (Fin 2) ℕ :=
  lucastorial (MvPolynomial.X 0) (MvPolynomial.X 1) n

/-- Universal bivariate Lucastorial polynomial `{n}! ∈ ℤ[s, t]`. -/
noncomputable def lucastorialPolyInt (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  lucastorial (MvPolynomial.X 0) (MvPolynomial.X 1) n

/-- Definitional unfolding of `PaperLib.Combinatorics.lucastorialPoly`. -/
theorem lucastorialPoly_def (n : ℕ) :
    lucastorialPoly n = lucastorial (MvPolynomial.X 0) (MvPolynomial.X 1) n := by rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.lucastorialPolyInt`. -/
theorem lucastorialPolyInt_def (n : ℕ) :
    lucastorialPolyInt n = lucastorial (MvPolynomial.X 0) (MvPolynomial.X 1) n := by rfl

/-- Mapping coefficients of `lucastorialPoly n` along `Int.ofNatHom` yields
`lucastorialPolyInt n`. -/
theorem map_lucastorialPoly_int (n : ℕ) :
    MvPolynomial.map Int.ofNatHom (lucastorialPoly n) = lucastorialPolyInt n := by
  rw [lucastorialPoly_def, lucastorialPolyInt_def, map_lucastorial]; simp only [MvPolynomial.map_X]

/-- Universal evaluation of `lucastorialPoly n` at `(s, t)` in any commutative semiring `R`. -/
theorem eval₂_lucastorialPoly {R : Type*} [CommSemiring R] (s t : R) (n : ℕ) :
    MvPolynomial.eval₂ (algebraMap ℕ R) ![s, t] (lucastorialPoly n) = lucastorial s t n := by
  simpa [lucastorialPoly_def] using map_lucastorial
    (MvPolynomial.eval₂Hom (algebraMap ℕ R) ![s, t]) (MvPolynomial.X 0) (MvPolynomial.X 1) n

/-- Universal algebra evaluation of `lucastorialPolyInt n` at `(s, t)` in any commutative ring
`R`. -/
theorem aeval_lucastorialPolyInt {R : Type*} [CommRing R] (s t : R) (n : ℕ) :
    MvPolynomial.aeval ![s, t] (lucastorialPolyInt n) = lucastorial s t n := by
  simpa [lucastorialPolyInt_def] using map_lucastorial
    (MvPolynomial.aeval ![s, t] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R).toRingHom
    (MvPolynomial.X 0) (MvPolynomial.X 1) n

/-- Nonvanishing of `lucastorialPoly n` for every `n : ℕ`. -/
theorem lucastorialPoly_ne_zero (n : ℕ) : lucastorialPoly n ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval₂ (algebraMap ℕ ℕ) ![1, 1]) h
  rw [eval₂_lucastorialPoly, MvPolynomial.eval₂_zero, lucastorial_one_one] at he
  exact (Finset.prod_pos fun i hi ↦ Nat.fib_pos.mpr (Finset.mem_Icc.mp hi).1).ne' he

/-- Nonvanishing of `lucastorialPolyInt n` for every `n : ℕ`. -/
theorem lucastorialPolyInt_ne_zero (n : ℕ) : lucastorialPolyInt n ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.aeval ![(1 : ℤ), 1]) h
  rw [aeval_lucastorialPolyInt, map_zero, lucastorial_one_one] at he
  have hpos : (0 : ℤ) < ∏ i ∈ Finset.Icc 1 n, (Nat.fib i : ℤ) :=
    Finset.prod_pos fun i hi ↦ Int.natCast_pos.mpr (Nat.fib_pos.mpr (Finset.mem_Icc.mp hi).1)
  exact hpos.ne' he

end LucastorialPoly

end Combinatorics

/-! ### Weighted Monomino--Domino Board Tilings -/

namespace Finpartition

open _root_.Finpartition

section Weights

variable {α : Type*} [DecidableEq α]

/-- Number of monominoes (size-`1` parts) in a finite partition `P : Finpartition a`. -/
def monominoCount {a : Finset α} (P : Finpartition a) : ℕ :=
  (P.parts.filter fun p ↦ p.card = 1).card

/-- Number of dominoes (size-`2` parts) in a finite partition `P : Finpartition a`. -/
def dominoCount {a : Finset α} (P : Finpartition a) : ℕ :=
  (P.parts.filter fun p ↦ p.card = 2).card

/-- Definitional unfolding of `PaperLib.Finpartition.monominoCount`. -/
theorem monominoCount_def {a : Finset α} (P : Finpartition a) :
    monominoCount P = (P.parts.filter fun p ↦ p.card = 1).card := by rfl

/-- Definitional unfolding of `PaperLib.Finpartition.dominoCount`. -/
theorem dominoCount_def {a : Finset α} (P : Finpartition a) :
    dominoCount P = (P.parts.filter fun p ↦ p.card = 2).card := by rfl

@[simp]
theorem monominoCount_eq_zero_of_empty (P : Finpartition (∅ : Finset α)) :
    monominoCount P = 0 := by simp [monominoCount_def, P.parts_eq_empty_iff.mpr rfl]

@[simp]
theorem dominoCount_eq_zero_of_empty (P : Finpartition (∅ : Finset α)) :
    dominoCount P = 0 := by simp [dominoCount_def, P.parts_eq_empty_iff.mpr rfl]

@[simp]
theorem monominoCount_bot (a : Finset α) : monominoCount (⊥ : Finpartition a) = a.card := by
  rw [monominoCount_def, parts_bot, Finset.filter_map, Finset.card_map]; simp

@[simp]
theorem dominoCount_bot (a : Finset α) : dominoCount (⊥ : Finpartition a) = 0 := by
  rw [dominoCount_def, parts_bot, Finset.filter_map, Finset.card_map]; simp

section Semiring

variable {R : Type*} [Semiring R]

/-- The monomial weight `s ^ monominoCount P * t ^ dominoCount P` of a finite partition `P`. -/
def tilingWeight {a : Finset α} (s t : R) (P : Finpartition a) : R :=
  s ^ monominoCount P * t ^ dominoCount P

/-- Definitional unfolding of `PaperLib.Finpartition.tilingWeight`. -/
theorem tilingWeight_def {a : Finset α} (s t : R) (P : Finpartition a) :
    tilingWeight s t P = s ^ monominoCount P * t ^ dominoCount P := by rfl

/-- The total weight `∑ P ∈ 𝒯, tilingWeight s t P` of a finite set `𝒯` of partitions. -/
def tilingSetWeight {a : Finset α} (s t : R) (𝒯 : Finset (Finpartition a)) : R :=
  ∑ P ∈ 𝒯, tilingWeight s t P

/-- Definitional unfolding of `PaperLib.Finpartition.tilingSetWeight`. -/
theorem tilingSetWeight_def {a : Finset α} (s t : R) (𝒯 : Finset (Finpartition a)) :
    tilingSetWeight s t 𝒯 = ∑ P ∈ 𝒯, tilingWeight s t P := by rfl

@[simp] theorem tilingWeight_eq_one_of_empty (s t : R) (P : Finpartition (∅ : Finset α)) :
    tilingWeight s t P = 1 := by simp [tilingWeight_def]

@[simp] theorem tilingWeight_bot (s t : R) (a : Finset α) :
    tilingWeight s t (⊥ : Finpartition a) = s ^ a.card := by simp [tilingWeight_def]

@[simp] theorem tilingSetWeight_empty {a : Finset α} (s t : R) :
    tilingSetWeight s t (∅ : Finset (Finpartition a)) = 0 := by simp [tilingSetWeight_def]

@[simp] theorem tilingSetWeight_singleton {a : Finset α} (s t : R) (P : Finpartition a) :
    tilingSetWeight s t {P} = tilingWeight s t P := by simp [tilingSetWeight_def]

/-- Functoriality of `tilingWeight` under semiring homomorphisms. -/
theorem map_tilingWeight {S : Type*} [Semiring S] (f : R →+* S) {a : Finset α}
    (s t : R) (P : Finpartition a) :
    f (tilingWeight s t P) = tilingWeight (f s) (f t) P := by simp [tilingWeight_def]

/-- Functoriality of `tilingSetWeight` under semiring homomorphisms. -/
theorem map_tilingSetWeight {S : Type*} [Semiring S] (f : R →+* S) {a : Finset α}
    (s t : R) (𝒯 : Finset (Finpartition a)) :
    f (tilingSetWeight s t 𝒯) = tilingSetWeight (f s) (f t) 𝒯 := by
  simp [tilingSetWeight_def, map_tilingWeight]

end Semiring

end Weights

section BoardTilingEnumeration

private lemma card_filter_eq_count_ofFn {m : ℕ} (f : Fin m → ℕ) (k : ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ f i = k).card = (List.ofFn f).count k := by
  rw [Finset.card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.count_cons, ih fun i ↦ f i.succ]
    simp only [beq_iff_eq]; split_ifs <;> omega

private lemma card_filter_card_boardTilingOfWord {m : ℕ} {w : List ℕ}
    (hw : w ∈ boardWords Set.univ m) (k : ℕ) :
    ((boardTilingOfWord m w).parts.filter fun p ↦ p.card = k).card = w.count k := by
  let c : Composition m :=
    ⟨w, fun hl ↦ Nat.pos_of_ne_zero (by have := ((mem_boardWords.mp hw).2 _ hl).1; omega),
      (mem_boardWords.mp hw).1⟩
  have hcard (i : Fin c.length) :
      (Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1))).card = c.blocksFun i := by
    rw [Nat.card_Icc, c.sizeUpTo_succ' i]; omega
  have hinj :
      ∀ i₁ i₂ : Fin c.length,
        Finset.Icc (c.sizeUpTo i₁ + 1) (c.sizeUpTo (i₁ + 1)) =
          Finset.Icc (c.sizeUpTo i₂ + 1) (c.sizeUpTo (i₂ + 1)) → i₁ = i₂ := by
    intro i₁ i₂ heq; by_contra hne
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact this i₂ i₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hmem : c.sizeUpTo i₁ + 1 ∈ Finset.Icc (c.sizeUpTo i₁ + 1) (c.sizeUpTo (i₁ + 1)) :=
      Finset.mem_Icc.mpr ⟨le_rfl, c.sizeUpTo_strict_mono i₁.2⟩
    rw [heq, Finset.mem_Icc] at hmem
    have hmono := c.monotone_sizeUpTo (show (i₁ : ℕ) + 1 ≤ i₂ by omega)
    have hlt' := c.sizeUpTo_strict_mono i₁.2; omega
  have hbij :
      ((boardTilingOfComposition c).parts.filter fun p ↦ p.card = k).card =
        (Finset.univ.filter fun i : Fin c.length ↦ c.blocksFun i = k).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1)))
      (fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨mem_parts_boardTilingOfComposition.mpr ⟨i, rfl⟩, by rw [hcard i, hi.2]⟩)
      (fun i₁ _ i₂ _ heq ↦ hinj i₁ i₂ heq) fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        rcases mem_parts_boardTilingOfComposition.mp hp.1 with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hcard i, hp.2]⟩, rfl⟩
  rw [boardTilingOfWord_blocks c, hbij, card_filter_eq_count_ofFn, c.ofFn_blocksFun]

private lemma tilingSetWeight_boardTilings_eq_sum_words {R : Type*} [Semiring R]
    (s t : R) (Λ : Set ℕ) (m : ℕ) :
    tilingSetWeight s t (boardTilings Λ m) =
      ∑ w ∈ boardWords Λ m, s ^ w.count 1 * t ^ w.count 2 := by
  rw [tilingSetWeight_def]
  refine Finset.sum_bij (fun T _ ↦ wordOfBoardTiling T)
    (fun _ hT ↦ wordOfBoardTiling_mem_boardWords (mem_boardTilings.mp hT))
    (fun _ h₁ _ h₂ heq ↦ by
      rw [← boardTilingOfWord_wordOfBoardTiling (mem_boardTilings.mp h₁),
        ← boardTilingOfWord_wordOfBoardTiling (mem_boardTilings.mp h₂), heq])
    (fun w hw ↦ ⟨boardTilingOfWord m w, boardTilingOfWord_mem_boardTilings hw,
      wordOfBoardTiling_boardTilingOfWord hw⟩)
    fun T hT ↦ by
      have hw := boardWords_mono (Set.subset_univ _) m
        (wordOfBoardTiling_mem_boardWords (mem_boardTilings.mp hT))
      conv_lhs => rw [(boardTilingOfWord_wordOfBoardTiling (mem_boardTilings.mp hT)).symm]
      rw [tilingWeight_def, monominoCount_def, dominoCount_def,
        card_filter_card_boardTilingOfWord hw 1, card_filter_card_boardTilingOfWord hw 2]

private lemma boardWords_one_two_one : boardWords ({1, 2} : Set ℕ) 1 = {[1]} := by
  ext w; rw [Finset.mem_singleton]
  refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
  · rcases w with _ | ⟨l, u⟩
    · have hsum := (mem_boardWords.mp hw).1; simp at hsum
    · rcases cons_mem_boardWords_iff.mp hw with ⟨hl1, hl_le, hlΛ, hu⟩
      have hl_eq : l = 1 := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hlΛ; omega
      subst hl_eq; rw [Nat.sub_self, boardWords_zero, Finset.mem_singleton] at hu; subst hu; rfl
  · exact h ▸ cons_mem_boardWords_iff.mpr ⟨le_rfl, le_rfl, Or.inl rfl, by simp⟩

private lemma boardWords_one_two_add_two (m : ℕ) :
    boardWords ({1, 2} : Set ℕ) (m + 2) =
      ((boardWords ({1, 2} : Set ℕ) (m + 1)).image (1 :: ·)) ∪
        ((boardWords ({1, 2} : Set ℕ) m).image (2 :: ·)) := by
  ext w; simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · rcases w with _ | ⟨l, u⟩
    · have hsum := (mem_boardWords.mp hw).1; simp at hsum
    · rcases cons_mem_boardWords_iff.mp hw with ⟨_, _, rfl | rfl, hu⟩
      · exact Or.inl ⟨u, by simpa using hu, rfl⟩
      · exact Or.inr ⟨u, by simpa using hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact cons_mem_boardWords_iff.mpr ⟨by omega, by omega, Or.inl rfl, by simpa using hu⟩
    · exact cons_mem_boardWords_iff.mpr ⟨by omega, by omega, Or.inr rfl, by simpa using hu⟩

/-- **Weighted monomino--domino board tiling theorem**: over any commutative semiring `R`, the
total weight of all `{1, 2}`-board tilings of `[m]` equals
`PaperLib.Combinatorics.lucasSeq s t (m + 1)`. -/
theorem tilingSetWeight_boardTilings_one_two {R : Type*} [CommSemiring R]
    (s t : R) (m : ℕ) :
    tilingSetWeight s t (boardTilings ({1, 2} : Set ℕ) m) = Combinatorics.lucasSeq s t (m + 1) := by
  rw [tilingSetWeight_boardTilings_eq_sum_words]
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [boardWords_one_two_one, Finset.sum_singleton]; simp
  | more m ih0 ih1 =>
    have hdisj :
        Disjoint ((boardWords ({1, 2} : Set ℕ) (m + 1)).image (1 :: ·))
          ((boardWords ({1, 2} : Set ℕ) m).image (2 :: ·)) := by
      rw [Finset.disjoint_left]; rintro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, heq⟩
      exact absurd (List.cons.inj heq).1 (by decide)
    rw [boardWords_one_two_add_two, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
      Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
    have hsum1 : (∑ u ∈ boardWords ({1, 2} : Set ℕ) (m + 1),
        s ^ (1 :: u).count 1 * t ^ (1 :: u).count 2) =
        s * ∑ u ∈ boardWords ({1, 2} : Set ℕ) (m + 1), s ^ u.count 1 * t ^ u.count 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by simp [pow_succ', mul_assoc]
    have hsum2 : (∑ u ∈ boardWords ({1, 2} : Set ℕ) m,
        s ^ (2 :: u).count 1 * t ^ (2 :: u).count 2) =
        t * ∑ u ∈ boardWords ({1, 2} : Set ℕ) m, s ^ u.count 1 * t ^ u.count 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by simp [pow_succ', mul_left_comm]
    rw [hsum1, hsum2, ih1, ih0, ← Combinatorics.lucasSeq_add_two]

/-- Shifted form of `tilingSetWeight_boardTilings_one_two`: for every `n ≥ 1`, the total weight
of all `{1, 2}`-board tilings of `[n - 1]` equals `PaperLib.Combinatorics.lucasSeq s t n`. -/
theorem tilingSetWeight_boardTilings_one_two_pred {R : Type*} [CommSemiring R]
    (s t : R) {n : ℕ} (hn : 1 ≤ n) :
    tilingSetWeight s t (boardTilings ({1, 2} : Set ℕ) (n - 1)) =
      Combinatorics.lucasSeq s t n := by
  rw [tilingSetWeight_boardTilings_one_two, Nat.sub_add_cancel hn]

end BoardTilingEnumeration

end Finpartition

/-! ### Horizontal Monomino--Domino Tilings of Young Diagrams -/

namespace YoungDiagram

open _root_.YoungDiagram

section HorizOneTwoTilings

/-- A finite set `p : Finset (ℕ × ℕ)` is a horizontal monomino or domino tile if either
`p = {(i, j)}` or `p = {(i, j), (i, j + 1)}` for some `(i, j) : ℕ × ℕ`. -/
def IsHorizOneTwoTile (p : Finset (ℕ × ℕ)) : Prop :=
  (∃ i j : ℕ, p = {(i, j)}) ∨ (∃ i j : ℕ, p = {(i, j), (i, j + 1)})

/-- Definitional unfolding of `PaperLib.YoungDiagram.IsHorizOneTwoTile`. -/
theorem isHorizOneTwoTile_def (p : Finset (ℕ × ℕ)) :
    IsHorizOneTwoTile p ↔
      (∃ i j : ℕ, p = {(i, j)}) ∨ (∃ i j : ℕ, p = {(i, j), (i, j + 1)}) := by exact Iff.rfl

@[grind =]
theorem isHorizOneTwoTile_iff {p : Finset (ℕ × ℕ)} :
    IsHorizOneTwoTile p ↔
      (∃ i j : ℕ, p = {(i, j)}) ∨ (∃ i j : ℕ, p = {(i, j), (i, j + 1)}) := by exact Iff.rfl

/-- The finite set of all horizontal monomino--domino tilings of a Young diagram `μ`. -/
noncomputable def horizOneTwoTilings (μ : YoungDiagram) : Finset (Finpartition μ.cells) :=
  @Finset.filter _ (fun P : Finpartition μ.cells ↦ ∀ p ∈ P.parts, IsHorizOneTwoTile p)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `PaperLib.YoungDiagram.horizOneTwoTilings`. -/
theorem horizOneTwoTilings_def (μ : YoungDiagram) :
    horizOneTwoTilings μ =
      @Finset.filter _ (fun P : Finpartition μ.cells ↦ ∀ p ∈ P.parts, IsHorizOneTwoTile p)
        (Classical.decPred _) Finset.univ := by rfl

@[grind =]
theorem mem_horizOneTwoTilings_iff {μ : YoungDiagram} {P : Finpartition μ.cells} :
    P ∈ horizOneTwoTilings μ ↔ ∀ p ∈ P.parts, IsHorizOneTwoTile p := by
  simp [horizOneTwoTilings_def]

@[simp]
theorem horizOneTwoTilings_bot :
    horizOneTwoTilings (⊥ : YoungDiagram) = {_root_.Finpartition.empty (Finset (ℕ × ℕ))} := by
  ext P
  rw [mem_horizOneTwoTilings_iff, Finset.mem_singleton]
  refine ⟨fun _ ↦ _root_.Finpartition.ext ?_, fun h p hp ↦ ?_⟩
  · rw [P.parts_eq_empty_iff.mpr cells_bot, _root_.Finpartition.empty_parts]
  · rw [h] at hp; simp at hp

private lemma fst_eq_of_isHorizOneTwoTile {p : Finset (ℕ × ℕ)} (hp : IsHorizOneTwoTile p)
    {a b : ℕ × ℕ} (ha : a ∈ p) (hb : b ∈ p) : a.1 = b.1 := by
  rcases hp with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · simp only [Finset.mem_singleton] at ha hb; rw [ha, hb]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

private lemma isHorizOneTwoTile_of_isContiguousInterval (i : ℕ) {I : Finset ℕ}
    (hI : _root_.Finpartition.IsContiguousInterval I) (hcard : I.card ∈ ({1, 2} : Set ℕ)) :
    IsHorizOneTwoTile (I.image fun k ↦ (i, k - 1)) := by
  rcases _root_.Finpartition.isContiguousInterval_iff.mp hI with ⟨a, b, ha1, hab, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.card_Icc] at hcard
  rcases hcard with h1 | h2
  · rw [show b = a by omega]; exact Or.inl ⟨i, a - 1, by simp⟩
  · rw [show b = a + 1 by omega]; refine Or.inr ⟨i, a - 1, ?_⟩
    ext ⟨r, c⟩
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    refine ⟨fun ⟨k, ⟨hak, hka⟩, hr, hc⟩ ↦ ?_, ?_⟩
    · rcases show k = a ∨ k = a + 1 by omega with rfl | rfl
      · exact Or.inl ⟨hr.symm, hc.symm⟩
      · exact Or.inr ⟨hr.symm, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨a, ⟨le_rfl, by omega⟩, rfl, rfl⟩
      · exact ⟨a + 1, ⟨by omega, le_rfl⟩, rfl, by omega⟩

private lemma isBoardTiling_image_of_isHorizOneTwoTile {p : Finset (ℕ × ℕ)}
    (hp : IsHorizOneTwoTile p) :
    _root_.Finpartition.IsContiguousInterval (p.image fun rc ↦ rc.2 + 1) ∧
      (p.image fun rc ↦ rc.2 + 1).card ∈ ({1, 2} : Set ℕ) := by
  rcases hp with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · exact ⟨by simpa using _root_.Finpartition.isContiguousInterval_singleton (Nat.succ_pos j),
      Or.inl (by simp)⟩
  · have himg : ({(i, j), (i, j + 1)} : Finset (ℕ × ℕ)).image (fun rc ↦ rc.2 + 1) =
        Finset.Icc (j + 1) (j + 2) := by
      ext k; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      refine ⟨fun ⟨_, hrc, hk⟩ ↦ by rcases hrc with rfl | rfl <;> omega, fun hk ↦ ?_⟩
      rcases show k = j + 1 ∨ k = j + 2 by omega with rfl | rfl
      · exact ⟨(i, j), Or.inl rfl, rfl⟩
      · exact ⟨(i, j + 1), Or.inr rfl, by omega⟩
    rw [himg]
    exact ⟨_root_.Finpartition.isContiguousInterval_Icc (Nat.succ_pos j) (by omega),
      Or.inr (by simp [Nat.card_Icc])⟩

private def tileOfBlock (i : ℕ) (I : Finset ℕ) : Finset (ℕ × ℕ) := I.image fun k ↦ (i, k - 1)

private def rowBlock (p : Finset (ℕ × ℕ)) : Finset ℕ := p.image fun rc ↦ rc.2 + 1

private lemma one_le_of_mem_part {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} {I : Finset ℕ}
    (hI : I ∈ T.parts) {k : ℕ} (hk : k ∈ I) : 1 ≤ k := (Finset.mem_Icc.mp (T.subset hI hk)).1

private lemma mem_tileOfBlock_iff {i : ℕ} {I : Finset ℕ} (hI : ∀ k ∈ I, 1 ≤ k) {r c : ℕ} :
    (r, c) ∈ tileOfBlock i I ↔ r = i ∧ c + 1 ∈ I := by
  simp only [tileOfBlock, Finset.mem_image, Prod.mk.injEq]
  refine ⟨fun ⟨k, hk, hr, hc⟩ ↦ ⟨hr.symm, ?_⟩, fun ⟨hr, hc⟩ ↦ ?_⟩
  · rw [← hc, Nat.sub_add_cancel (hI k hk)]; exact hk
  · exact ⟨c + 1, hc, hr.symm, Nat.add_sub_cancel c 1⟩

private lemma tileOfBlock_injOn (i : ℕ) {I : Finset ℕ} (hI : ∀ k ∈ I, 1 ≤ k) :
    Set.InjOn (fun k ↦ (i, k - 1)) (I : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
  have h1 := hI k₁ hk₁; have h2 := hI k₂ hk₂; have hs := (Prod.mk.inj heq).2; omega

private lemma rowBlock_tileOfBlock {i : ℕ} {I : Finset ℕ} (hI : ∀ k ∈ I, 1 ≤ k) :
    rowBlock (tileOfBlock i I) = I := by
  ext k; simp only [rowBlock, tileOfBlock, Finset.mem_image]
  refine ⟨fun ⟨_, ⟨m, hm, hmeq⟩, hmk⟩ ↦ ?_, fun hk ↦ ?_⟩
  · rw [← hmeq] at hmk; dsimp only at hmk; rwa [← hmk, Nat.sub_add_cancel (hI m hm)]
  · exact ⟨(i, k - 1), ⟨k, hk, rfl⟩, by simp [Nat.sub_add_cancel (hI k hk)]⟩

private lemma tileOfBlock_rowBlock {μ : YoungDiagram} {i : ℕ} {p : Finset (ℕ × ℕ)}
    (hp : p ⊆ μ.row i) : tileOfBlock i (rowBlock p) = p := by
  ext ⟨r, c⟩; simp only [tileOfBlock, rowBlock, Finset.mem_image]
  refine ⟨fun ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, heq⟩ ↦ ?_, fun hrc ↦ ?_⟩
  · have ha : a = i := (mem_row_iff.mp (hp hab)).2
    have h1 : i = r ∧ b = c := by simpa [Prod.mk.injEq] using heq
    rw [← h1.1, ← h1.2, ← ha]; exact hab
  · have hr : r = i := (mem_row_iff.mp (hp hrc)).2
    exact ⟨c + 1, ⟨(r, c), hrc, rfl⟩, by rw [hr]; rfl⟩

private noncomputable def combineRowTilings (μ : YoungDiagram)
    (T : ∀ i : Fin (μ.colLen 0), Finpartition (Finset.Icc 1 (μ.rowLen i))) :
    Finpartition μ.cells where
  parts :=
    (Finset.univ : Finset (Fin (μ.colLen 0))).biUnion fun i ↦
      (T i).parts.image (tileOfBlock i.1)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨i₁, I₁, hI₁, rfl⟩; rcases hp₂ with ⟨i₂, I₂, hI₂, rfl⟩
    change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨r, c⟩ h₁ h₂
    dsimp only [id_eq] at h₁ h₂
    rw [mem_tileOfBlock_iff (fun _ ↦ one_le_of_mem_part hI₁)] at h₁
    rw [mem_tileOfBlock_iff (fun _ ↦ one_le_of_mem_part hI₂)] at h₂
    have hi : i₁ = i₂ := Fin.ext (h₁.1.symm.trans h₂.1); subst hi
    exact hne (congrArg (tileOfBlock i₁.1) ((T i₁).eq_of_mem_parts hI₁ hI₂ h₁.2 h₂.2))
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, id_eq, mem_cells]
    refine ⟨fun ⟨_, ⟨i, I, hI, rfl⟩, hrc⟩ ↦ ?_, fun hrc ↦ ?_⟩
    · rw [mem_tileOfBlock_iff (fun _ ↦ one_le_of_mem_part hI)] at hrc
      rw [hrc.1]; exact mem_iff_lt_rowLen.mpr (Finset.mem_Icc.mp ((T i).subset hI hrc.2)).2
    · have hr : r < μ.colLen 0 := mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le c) hrc)
      obtain ⟨I, hI, hcI⟩ := (T ⟨r, hr⟩).exists_mem
        (Finset.mem_Icc.mpr ⟨Nat.succ_pos c, mem_iff_lt_rowLen.mp hrc⟩)
      exact ⟨_, ⟨⟨r, hr⟩, I, hI, rfl⟩,
        (mem_tileOfBlock_iff (fun _ ↦ one_le_of_mem_part hI)).mpr ⟨rfl, hcI⟩⟩
  bot_notMem := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, tileOfBlock,
      Finset.bot_eq_empty, Finset.image_eq_empty]
    rintro ⟨i, I, hI, hbot⟩; exact (T i).ne_empty hI hbot

private lemma parts_combineRowTilings (μ : YoungDiagram)
    (T : ∀ i : Fin (μ.colLen 0), Finpartition (Finset.Icc 1 (μ.rowLen i))) :
    (combineRowTilings μ T).parts =
      (Finset.univ : Finset (Fin (μ.colLen 0))).biUnion fun i ↦
        (T i).parts.image (tileOfBlock i.1) := rfl

private lemma combineRowTilings_mem {μ : YoungDiagram}
    (T : ∀ i : Fin (μ.colLen 0), Finpartition (Finset.Icc 1 (μ.rowLen i)))
    (hT : ∀ i, (T i).IsBoardTiling ({1, 2} : Set ℕ)) :
    combineRowTilings μ T ∈ horizOneTwoTilings μ := by
  rw [mem_horizOneTwoTilings_iff]; intro p hp
  rw [parts_combineRowTilings, Finset.mem_biUnion] at hp
  rcases hp with ⟨i, _, hp⟩; rcases Finset.mem_image.mp hp with ⟨I, hI, rfl⟩
  have hb := _root_.Finpartition.isBoardTiling_iff.mp (hT i) I hI
  exact isHorizOneTwoTile_of_isContiguousInterval i.1 hb.1 hb.2

private lemma rowParts_combineRowTilings {μ : YoungDiagram}
    (T : ∀ i : Fin (μ.colLen 0), Finpartition (Finset.Icc 1 (μ.rowLen i)))
    (i : Fin (μ.colLen 0)) :
    ((combineRowTilings μ T).parts.filter fun p ↦ p ⊆ μ.row i).image rowBlock = (T i).parts := by
  ext I
  simp only [parts_combineRowTilings, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨p, ⟨⟨j, J, hJ, hpeq⟩, hrow⟩, hpI⟩ ↦ ?_, fun hI ↦ ?_⟩
  · rw [← hpI, ← hpeq]
    obtain ⟨m, hm⟩ := (T j).nonempty_of_mem_parts hJ
    have hm_mem : (j.1, m - 1) ∈ p := hpeq ▸ Finset.mem_image_of_mem (fun k ↦ (j.1, k - 1)) hm
    have hij : j = i := Fin.ext (mem_row_iff.mp (hrow hm_mem)).2
    subst hij; rwa [rowBlock_tileOfBlock (fun _ ↦ one_le_of_mem_part hJ)]
  · refine ⟨tileOfBlock i.1 I, ⟨⟨i, I, hI, rfl⟩, fun ⟨r, c⟩ hrc ↦ ?_⟩,
      rowBlock_tileOfBlock (fun _ ↦ one_le_of_mem_part hI)⟩
    rw [mem_tileOfBlock_iff (fun _ ↦ one_le_of_mem_part hI)] at hrc
    exact mem_row_iff.mpr ⟨mem_iff_lt_rowLen.mpr
      (by rw [hrc.1]; exact (Finset.mem_Icc.mp ((T i).subset hI hrc.2)).2), hrc.1⟩

private lemma card_filter_combineRowTilings {μ : YoungDiagram}
    (T : ∀ i : Fin (μ.colLen 0), Finpartition (Finset.Icc 1 (μ.rowLen i))) (k : ℕ) :
    ((combineRowTilings μ T).parts.filter fun p ↦ p.card = k).card =
      ∑ i : Fin (μ.colLen 0), ((T i).parts.filter fun I ↦ I.card = k).card := by
  have hp_disj :
      ((Finset.univ : Finset (Fin (μ.colLen 0))) : Set (Fin (μ.colLen 0))).PairwiseDisjoint
        fun i ↦ (T i).parts.image (tileOfBlock i.1) := by
    intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨I₁, hI₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨I₂, _, heq⟩
    obtain ⟨m, hm⟩ := (T i₁).nonempty_of_mem_parts hI₁
    have hmem : (i₁.1, m - 1) ∈ tileOfBlock i₂.1 I₂ := heq ▸ Finset.mem_image_of_mem _ hm
    rcases Finset.mem_image.mp hmem with ⟨_, _, hm'⟩
    exact hne (Fin.ext (Prod.mk.inj hm').1.symm)
  rw [parts_combineRowTilings, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; symm
    refine Finset.card_bij (fun I _ ↦ tileOfBlock i.1 I)
      (fun I hI ↦ by
        rw [Finset.mem_filter] at hI ⊢
        have hinj := tileOfBlock_injOn i.1 fun _ ↦ one_le_of_mem_part hI.1
        exact ⟨Finset.mem_image_of_mem _ hI.1,
          by rw [tileOfBlock, Finset.card_image_of_injOn hinj, hI.2]⟩)
      (fun I₁ hI₁ I₂ hI₂ heq ↦ by
        rw [Finset.mem_filter] at hI₁ hI₂
        rw [← rowBlock_tileOfBlock (fun _ ↦ one_le_of_mem_part hI₁.1),
          ← rowBlock_tileOfBlock (fun _ ↦ one_le_of_mem_part hI₂.1), heq])
      fun p hp ↦ by
        rw [Finset.mem_filter] at hp; rcases Finset.mem_image.mp hp.1 with ⟨I, hI, rfl⟩
        exact ⟨I, Finset.mem_filter.mpr ⟨hI, by
          rw [← Finset.card_image_of_injOn (tileOfBlock_injOn i.1 fun _ ↦ one_le_of_mem_part hI)]
          exact hp.2⟩, rfl⟩
  · exact fun i₁ hi₁ i₂ hi₂ hne ↦ Finset.disjoint_filter_filter (hp_disj hi₁ hi₂ hne)

private lemma tilingWeight_combineRowTilings {R : Type*} [CommSemiring R] (s t : R)
    (μ : YoungDiagram)
    (T : ∀ i : Fin (μ.colLen 0), Finpartition (Finset.Icc 1 (μ.rowLen i))) :
    Finpartition.tilingWeight s t (combineRowTilings μ T) =
      ∏ i : Fin (μ.colLen 0), Finpartition.tilingWeight s t (T i) := by
  have hm : Finpartition.monominoCount (combineRowTilings μ T) =
      ∑ i, Finpartition.monominoCount (T i) :=
    card_filter_combineRowTilings T 1
  have hd : Finpartition.dominoCount (combineRowTilings μ T) =
      ∑ i, Finpartition.dominoCount (T i) :=
    card_filter_combineRowTilings T 2
  rw [Finpartition.tilingWeight_def, hm, hd, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]; rfl

private noncomputable def rowTiling {μ : YoungDiagram} (P : Finpartition μ.cells)
    (hP : ∀ p ∈ P.parts, IsHorizOneTwoTile p) (i : Fin (μ.colLen 0)) :
    Finpartition (Finset.Icc 1 (μ.rowLen i)) where
  parts := (P.parts.filter fun p ↦ p ⊆ μ.row i).image rowBlock
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro I₁ hI₁ I₂ hI₂ hne
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter] at hI₁ hI₂
    rcases hI₁ with ⟨p₁, ⟨hp₁, hrow₁⟩, rfl⟩; rcases hI₂ with ⟨p₂, ⟨hp₂, hrow₂⟩, rfl⟩
    change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk₁ hk₂
    dsimp only [id_eq] at hk₁ hk₂
    rcases Finset.mem_image.mp hk₁ with ⟨⟨r₁, c₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨⟨r₂, c₂⟩, h₂, hc⟩
    have hr₁ : r₁ = i.1 := (mem_row_iff.mp (hrow₁ h₁)).2
    have hr₂ : r₂ = i.1 := (mem_row_iff.mp (hrow₂ h₂)).2
    have hc' : c₁ = c₂ := by omega
    subst hr₁; subst hr₂; subst hc'
    exact hne (congrArg rowBlock (P.eq_of_mem_parts hp₁ hp₂ h₁ h₂))
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext k
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, rowBlock, id_eq,
      Finset.mem_Icc]
    refine ⟨fun ⟨_, ⟨p, ⟨_, hrow⟩, rfl⟩, hk⟩ ↦ ?_, fun ⟨hk1, _hklen⟩ ↦ ?_⟩
    · rcases Finset.mem_image.mp hk with ⟨⟨r, c⟩, hrc, rfl⟩
      rcases mem_row_iff.mp (hrow hrc) with ⟨hcell, hr⟩; dsimp only at hr; rw [hr] at hcell
      exact ⟨Nat.succ_pos c, mem_iff_lt_rowLen.mp hcell⟩
    · have hcell : (i.1, k - 1) ∈ μ.cells := mem_iff_lt_rowLen.mpr (by omega)
      obtain ⟨p, hp, hmem⟩ := P.exists_mem hcell
      have hrow : p ⊆ μ.row i := fun rc hrc ↦
        mem_row_iff.mpr ⟨P.subset hp hrc, fst_eq_of_isHorizOneTwoTile (hP p hp) hrc hmem⟩
      exact ⟨_, ⟨p, ⟨hp, hrow⟩, rfl⟩,
        Finset.mem_image.mpr ⟨(i.1, k - 1), hmem, Nat.sub_add_cancel hk1⟩⟩
  bot_notMem := by
    simp only [Finset.mem_image, Finset.mem_filter, rowBlock, Finset.bot_eq_empty,
      Finset.image_eq_empty]
    rintro ⟨p, ⟨hp, _⟩, hbot⟩; exact P.ne_empty hp hbot

private lemma rowTiling_isBoardTiling {μ : YoungDiagram} (P : Finpartition μ.cells)
    (hP : ∀ p ∈ P.parts, IsHorizOneTwoTile p) (i : Fin (μ.colLen 0)) :
    (rowTiling P hP i).IsBoardTiling ({1, 2} : Set ℕ) := by
  rw [_root_.Finpartition.isBoardTiling_iff]; intro I hI
  simp only [rowTiling, Finset.mem_image, Finset.mem_filter] at hI
  rcases hI with ⟨p, ⟨hp, _⟩, rfl⟩; exact isBoardTiling_image_of_isHorizOneTwoTile (hP p hp)

private lemma combineRowTilings_rowTiling {μ : YoungDiagram} (P : Finpartition μ.cells)
    (hP : ∀ p ∈ P.parts, IsHorizOneTwoTile p) : combineRowTilings μ (rowTiling P hP) = P := by
  ext p; rw [parts_combineRowTilings, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨i, I, hI, hpI⟩ ↦ ?_, fun hp ↦ ?_⟩
  · simp only [rowTiling, Finset.mem_image, Finset.mem_filter] at hI
    rcases hI with ⟨q, ⟨hq, hrow⟩, hqI⟩
    rwa [← hpI, ← hqI, tileOfBlock_rowBlock hrow]
  · obtain ⟨⟨r, c⟩, hrc⟩ := P.nonempty_of_mem_parts hp
    have hr : r < μ.colLen 0 :=
      mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le c) (P.subset hp hrc))
    have hrow : p ⊆ μ.row r := fun x hx ↦
      mem_row_iff.mpr ⟨P.subset hp hx, fst_eq_of_isHorizOneTwoTile (hP p hp) hx hrc⟩
    exact ⟨⟨r, hr⟩, rowBlock p, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hrow⟩),
      tileOfBlock_rowBlock hrow⟩

/-- **Weighted horizontal monomino--domino tiling theorem for Young diagrams**: over any
commutative semiring `R`, the total weight of `horizOneTwoTilings μ` equals the row-wise product
`∏ i ∈ Finset.range (μ.colLen 0), PaperLib.Combinatorics.lucasSeq s t (μ.rowLen i + 1)`. -/
theorem tilingSetWeight_horizOneTwoTilings {R : Type*} [CommSemiring R]
    (s t : R) (μ : YoungDiagram) :
    Finpartition.tilingSetWeight s t (horizOneTwoTilings μ) =
      ∏ i ∈ Finset.range (μ.colLen 0), Combinatorics.lucasSeq s t (μ.rowLen i + 1) := by
  classical
  let B : (i : Fin (μ.colLen 0)) → Finset (Finpartition (Finset.Icc 1 (μ.rowLen i))) :=
    fun i ↦ _root_.Finpartition.boardTilings ({1, 2} : Set ℕ) (μ.rowLen i)
  have hsum :
      Finpartition.tilingSetWeight s t (horizOneTwoTilings μ) =
        ∑ T ∈ Fintype.piFinset B,
          ∏ i : Fin (μ.colLen 0), Finpartition.tilingWeight s t (T i) := by
    rw [Finpartition.tilingSetWeight_def]
    refine (Finset.sum_bij (fun T _ ↦ combineRowTilings μ T) ?_ ?_ ?_ ?_).symm
    · intro T hT; rw [Fintype.mem_piFinset] at hT
      exact combineRowTilings_mem T fun i ↦ _root_.Finpartition.mem_boardTilings.mp (hT i)
    · intro T₁ _ T₂ _ heq; funext i; ext I
      have hparts := congrArg (fun P ↦ (P.parts.filter fun p ↦ p ⊆ μ.row i).image rowBlock) heq
      exact iff_of_eq (by simpa only [rowParts_combineRowTilings] using congrArg (I ∈ ·) hparts)
    · intro P hP; rw [mem_horizOneTwoTilings_iff] at hP
      refine ⟨rowTiling P hP, ?_, combineRowTilings_rowTiling P hP⟩
      rw [Fintype.mem_piFinset]
      exact fun i ↦ _root_.Finpartition.mem_boardTilings.mpr (rowTiling_isBoardTiling P hP i)
    · exact fun T _ ↦ (tilingWeight_combineRowTilings s t μ T).symm
  rw [hsum, ← Finset.prod_univ_sum]
  have hprod : (∏ i : Fin (μ.colLen 0), ∑ T ∈ B i, Finpartition.tilingWeight s t T) =
      ∏ i : Fin (μ.colLen 0), Combinatorics.lucasSeq s t (μ.rowLen i + 1) :=
    Finset.prod_congr rfl fun i _ ↦
      Finpartition.tilingSetWeight_boardTilings_one_two s t (μ.rowLen i)
  rw [hprod, Fin.prod_univ_eq_prod_range (fun i ↦ Combinatorics.lucasSeq s t (μ.rowLen i + 1))]

/-- **Staircase Lucastorial theorem**: for every `n : ℕ` and every commutative semiring `R`, the
total weight of horizontal monomino--domino tilings of the staircase Young diagram
`YoungDiagram.staircase (n - 1)` equals `PaperLib.Combinatorics.lucastorial s t n`. -/
theorem tilingSetWeight_horizOneTwoTilings_staircase {R : Type*} [CommSemiring R]
    (s t : R) (n : ℕ) :
    Finpartition.tilingSetWeight s t (horizOneTwoTilings (staircase (n - 1))) =
      Combinatorics.lucastorial s t n := by
  rw [tilingSetWeight_horizOneTwoTilings, colLen_zero_staircase]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one]
    induction m with
    | zero => simp
    | succ m ih =>
      have hcongr :
          ∏ i ∈ Finset.range (m + 1),
              Combinatorics.lucasSeq s t ((staircase (m + 1)).rowLen i + 1) =
            ∏ i ∈ Finset.range (m + 1), Combinatorics.lucasSeq s t (m + 1 - i + 1) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [staircase_def, rowLen_shiftedStaircase,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h, zero_add]
      have hshift :
          ∏ i ∈ Finset.range m, Combinatorics.lucasSeq s t (m + 1 - (i + 1) + 1) =
            ∏ i ∈ Finset.range m, Combinatorics.lucasSeq s t ((staircase m).rowLen i + 1) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [staircase_def, rowLen_shiftedStaircase,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h, zero_add,
            Nat.succ_sub_succ]
      rw [hcongr, Finset.prod_range_succ', Nat.sub_zero, mul_comm, hshift, ih, mul_comm,
        ← Combinatorics.lucastorial_succ]

end HorizOneTwoTilings

end YoungDiagram

end PaperLib
