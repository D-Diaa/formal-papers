module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.SpecialFunctions.HermiteAsymptotics.ZeroValues
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Classical Orthogonal Polynomials: Rodrigues, Sturm--Liouville, Orthogonality, Generating Functions

Unified API in `Analysis.ClassicalOrthogHypergeom` providing canonical Jacobi and Gegenbauer
definitions and bridges to `PaperLib.Polynomial.legendre`, `Polynomial.Chebyshev.T`/`U`,
`Polynomial.genLaguerre`, `PaperLib.Polynomial.physicistsHermite`, and `Polynomial.hermite`,
deriving
Rodrigues formulas, Sturm--Liouville divergence-form ODEs, weighted `L²` orthogonality and
Gamma/Beta norms, and Laguerre/Hermite generating functions under standard Lean axioms.
-/

open Polynomial Finset MeasureTheory
open scoped Polynomial
namespace Analysis.ClassicalOrthogHypergeom
public section

open PaperLib.Polynomial
/-! ### 1. Canonical Definitions, Carrier Bridges, and Base Identities -/
section FieldCarriers
variable (K : Type*) [Field K] [CharZero K]
/-- Canonical Jacobi polynomial $P_n^{(\alpha,\beta)}(X)$ over any characteristic-zero field `K`. -/
@[expose] noncomputable def jacobiOrthogPoly (α β : K) (n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
    (C (2 : K)⁻¹ * (X - 1)) ^ (n - k) * (C (2 : K)⁻¹ * (X + 1)) ^ k
/-- Unfolding identity for `jacobiOrthogPoly`. -/
theorem jacobiOrthogPoly_def (α β : K) (n : ℕ) : jacobiOrthogPoly K α β n =
    ∑ k ∈ Finset.range (n + 1), C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
      (C (2 : K)⁻¹ * (X - 1)) ^ (n - k) * (C (2 : K)⁻¹ * (X + 1)) ^ k := rfl
/-- Degree-zero Jacobi polynomial is `1`. -/
@[simp] theorem jacobiOrthogPoly_zero (α β : K) : jacobiOrthogPoly K α β 0 = 1 := by
  simp [jacobiOrthogPoly_def]
/-- Degree-one Jacobi polynomial formula. -/
@[simp] theorem jacobiOrthogPoly_one (α β : K) :
    jacobiOrthogPoly K α β 1 = C ((α + β + 2) / 2) * X + C ((α - β) / 2) := by
  rw [jacobiOrthogPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, Ring.choose_zero_right,
    Ring.choose_one_right, one_mul, mul_one, div_eq_mul_inv, map_mul, map_add, map_sub, map_one,
    map_ofNat]; ring
/-- Canonical bridge to generalized Laguerre polynomials `Polynomial.genLaguerre K α n`. -/
@[expose] noncomputable def laguerreOrthogPoly (α : K) (n : ℕ) : K[X] := genLaguerre K α n
/-- Unfolding identity for `laguerreOrthogPoly`. -/
theorem laguerreOrthogPoly_def (α : K) (n : ℕ) : laguerreOrthogPoly K α n = genLaguerre K α n := rfl
/-- Degree-zero generalized Laguerre polynomial is `1`. -/
@[simp] theorem laguerreOrthogPoly_zero (α : K) :
    laguerreOrthogPoly K α 0 = 1 := genLaguerre_zero K α
/-- Degree-one generalized Laguerre polynomial is `(α + 1) - X`. -/
@[simp] theorem laguerreOrthogPoly_one (α : K) : laguerreOrthogPoly K α 1 = C (α + 1) - X :=
  genLaguerre_one K α
end FieldCarriers
/-- Canonical Gegenbauer (ultraspherical) polynomial $C_n^{(\lambda)}(X)$ over `K`. -/
@[expose] noncomputable def gegenbauerOrthogPoly (K : Type*) [Field K] [CharZero K] (lam : K) :
    ℕ → K[X]
  | 0 => 1 | 1 => C (2 * lam) * X
  | n + 2 => C (2 * ((n : K) + 1 + lam) / ((n : K) + 2)) * X * gegenbauerOrthogPoly K lam (n + 1) -
      C (((n : K) + 2 * lam) / ((n : K) + 2)) * gegenbauerOrthogPoly K lam n
/-- Unfolding identity for `gegenbauerOrthogPoly`. -/
theorem gegenbauerOrthogPoly_def (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    gegenbauerOrthogPoly K lam n = match n with
      | 0 => 1 | 1 => C (2 * lam) * X
      | m + 2 => C (2 * ((m : K) + 1 + lam) / ((m : K) + 2)) * X *
          gegenbauerOrthogPoly K lam (m + 1) -
          C (((m : K) + 2 * lam) / ((m : K) + 2)) * gegenbauerOrthogPoly K lam m := by
  cases n with | zero => rfl | succ m => cases m <;> rfl
/-- Degree-zero Gegenbauer polynomial is `1`. -/
@[simp] theorem gegenbauerOrthogPoly_zero (K : Type*) [Field K] [CharZero K] (lam : K) :
    gegenbauerOrthogPoly K lam 0 = 1 := rfl
/-- Degree-one Gegenbauer polynomial is `2 * lam * X`. -/
@[simp] theorem gegenbauerOrthogPoly_one (K : Type*) [Field K] [CharZero K] (lam : K) :
    gegenbauerOrthogPoly K lam 1 = C (2 * lam) * X := rfl
/-- Canonical bridge to real classical Legendre polynomials `Polynomial.legendre n`. -/
@[expose] noncomputable def legendreOrthogPoly (n : ℕ) : ℝ[X] := Polynomial.legendre n
/-- Unfolding identity for `legendreOrthogPoly`. -/
theorem legendreOrthogPoly_def (n : ℕ) : legendreOrthogPoly n = Polynomial.legendre n := rfl
/-- Degree-zero Legendre polynomial is `1`. -/
@[simp] theorem legendreOrthogPoly_zero : legendreOrthogPoly 0 = 1 := Polynomial.legendre_zero
/-- Degree-one Legendre polynomial is `X`. -/
@[simp] theorem legendreOrthogPoly_one : legendreOrthogPoly 1 = X := Polynomial.legendre_one
/-- Degree-two Legendre polynomial is `(3/2) X^2 - 1/2`. -/
@[simp] theorem legendreOrthogPoly_two :
    legendreOrthogPoly 2 = C (3 / 2 : ℝ) * X ^ 2 - C (1 / 2 : ℝ) := Polynomial.legendre_two
section RingCarriers
variable (R : Type*) [CommRing R]
/-- Canonical bridge to Chebyshev polynomials of the first kind `Polynomial.Chebyshev.T R n`. -/
@[expose] noncomputable def chebyshevTOrthogPoly (n : ℕ) : R[X] := Polynomial.Chebyshev.T R (n : ℤ)
/-- Unfolding identity for `chebyshevTOrthogPoly`. -/
theorem chebyshevTOrthogPoly_def (n : ℕ) : chebyshevTOrthogPoly R n = Chebyshev.T R (n : ℤ) := rfl
/-- Degree-zero Chebyshev polynomial of the first kind is `1`. -/
@[simp] theorem chebyshevTOrthogPoly_zero : chebyshevTOrthogPoly R 0 = 1 := Chebyshev.T_zero R
/-- Degree-one Chebyshev polynomial of the first kind is `X`. -/
@[simp] theorem chebyshevTOrthogPoly_one : chebyshevTOrthogPoly R 1 = X := Chebyshev.T_one R
/-- Three-term recurrence for Chebyshev polynomials of the first kind. -/
theorem chebyshevTOrthogPoly_add_two (n : ℕ) : chebyshevTOrthogPoly R (n + 2) =
    2 * X * chebyshevTOrthogPoly R (n + 1) - chebyshevTOrthogPoly R n := by
  simp [chebyshevTOrthogPoly_def, Nat.cast_add]
/-- Canonical bridge to Chebyshev polynomials of the second kind `Polynomial.Chebyshev.U R n`. -/
@[expose] noncomputable def chebyshevUOrthogPoly (n : ℕ) : R[X] := Polynomial.Chebyshev.U R (n : ℤ)
/-- Unfolding identity for `chebyshevUOrthogPoly`. -/
theorem chebyshevUOrthogPoly_def (n : ℕ) : chebyshevUOrthogPoly R n = Chebyshev.U R (n : ℤ) := rfl
/-- Degree-zero Chebyshev polynomial of the second kind is `1`. -/
@[simp] theorem chebyshevUOrthogPoly_zero : chebyshevUOrthogPoly R 0 = 1 := Chebyshev.U_zero R
/-- Degree-one Chebyshev polynomial of the second kind is `2 * X`. -/
@[simp] theorem chebyshevUOrthogPoly_one : chebyshevUOrthogPoly R 1 = 2 * X := Chebyshev.U_one R
/-- Three-term recurrence for Chebyshev polynomials of the second kind. -/
theorem chebyshevUOrthogPoly_add_two (n : ℕ) : chebyshevUOrthogPoly R (n + 2) =
    2 * X * chebyshevUOrthogPoly R (n + 1) - chebyshevUOrthogPoly R n := by
  simp [chebyshevUOrthogPoly_def, Nat.cast_add]
end RingCarriers
/-- Canonical bridge to physicists' Hermite polynomials `PaperLib.Polynomial.physicistsHermite n`.
-/
@[expose] noncomputable def physicistHermitePoly (n : ℕ) : ℤ[X] := physicistsHermite n
/-- Unfolding identity for `physicistHermitePoly`. -/
theorem physicistHermitePoly_def (n : ℕ) : physicistHermitePoly n = physicistsHermite n := rfl
/-- Degree-zero physicists' Hermite polynomial is `1`. -/
@[simp] theorem physicistHermitePoly_zero : physicistHermitePoly 0 = 1 := physicistsHermite_zero
/-- Degree-one physicists' Hermite polynomial is `2 * X`. -/
@[simp] theorem physicistHermitePoly_one : physicistHermitePoly 1 = 2 * X := physicistsHermite_one
/-- Canonical bridge to probabilists' Hermite polynomials `Polynomial.hermite n`. -/
@[expose] noncomputable def probabilistHermitePoly (n : ℕ) : ℤ[X] := Polynomial.hermite n
/-- Unfolding identity for `probabilistHermitePoly`. -/
theorem probabilistHermitePoly_def (n : ℕ) : probabilistHermitePoly n = Polynomial.hermite n := rfl
/-- Degree-zero probabilists' Hermite polynomial is `1`. -/
@[simp] theorem probabilistHermitePoly_zero : probabilistHermitePoly 0 = 1 := hermite_zero
/-- Degree-one probabilists' Hermite polynomial is `X`. -/
@[simp] theorem probabilistHermitePoly_one : probabilistHermitePoly 1 = X := hermite_one
/-! ### 2. Jacobi Polynomials: Algebraic API, Rodrigues, Sturm--Liouville, and Orthogonality -/
private lemma eval_finset_sum_eq {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with | empty => simp | cons _ _ _ ih => simp [ih]
private lemma iterate_derivative_of_natDegree_le {R : Type*} [CommRing R] {p : R[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) : derivative^[n] p = C ((n.factorial : R) * p.coeff n) := by
  ext m; rw [coeff_iterate_derivative, coeff_C]; split_ifs with hm
  · subst hm; simp [Nat.descFactorial_self, nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
private lemma nat_add_one_ne0 {K : Type*} [Field K] [CharZero K] (a : ℕ) : (a : K) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero a
private lemma nat_add_two_ne0 {K : Type*} [Field K] [CharZero K] (a : ℕ) : (a : K) + 2 ≠ 0 := by
  exact_mod_cast (show a + 2 ≠ 0 by omega)
private lemma mul_choose_succ {K : Type*} [Field K] [CharZero K] (r : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose r (k + 1) = (r - (k : K)) * Ring.choose r k := by
  have h := Ring.choose_smul_choose r (show k ≤ k + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left, Ring.choose_one_right,
    Nat.cast_add, Nat.cast_one] at h; linear_combination h
private lemma mul_choose_add_one_succ {K : Type*} [Field K] [CharZero K] (r : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose (r + 1) (k + 1) = (r + 1) * Ring.choose r k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul] using Ring.choose_add_smul_choose r k 1
private lemma natDegree_half_sub_one_pow_le {K : Type*} [Field K] (c : K) (j : ℕ) :
    (C c * (C (2 : K)⁻¹ * (X - 1)) ^ j).natDegree ≤ j :=
  (natDegree_C_mul_le _ _).trans <| natDegree_pow_le.trans <| by
    have h1 : (C (2 : K)⁻¹ * (X - 1)).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by rw [← C_1, natDegree_X_sub_C])
    simpa only [mul_one] using Nat.mul_le_mul_left j h1
private lemma half_mul_two_eq_one {K : Type*} [Field K] [CharZero K] :
    (2 : K[X]) * C (2 : K)⁻¹ = 1 := by
  rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
private lemma deriv_half_X_sub_one_pow {K : Type*} [Field K] (j : ℕ) :
    ((C (2 : K)⁻¹ * (X - 1)) ^ j).derivative =
      C ((j : K) / 2) * (C (2 : K)⁻¹ * (X - 1)) ^ (j - 1) := by
  cases j with | zero => simp | succ j =>
    rw [derivative_pow, Nat.add_sub_cancel, derivative_C_mul, derivative_sub, derivative_X,
      derivative_one, sub_zero, mul_one]; simp only [div_eq_mul_inv, map_mul, map_natCast]; ring
section JacobiAlg
variable (K : Type*) [Field K] [CharZero K]
private lemma jacobiOrthogPoly_eq_sum_sub_one (α β : K) (n : ℕ) :
    jacobiOrthogPoly K α β n = ∑ j ∈ range (n + 1),
      C (Ring.choose (α + n) (n - j) * Ring.choose (n + α + β + j) j) *
        (C (2 : K)⁻¹ * (X - 1)) ^ j := by
  set A : K[X] := C (2 : K)⁻¹ * (X - 1)
  have hA1 : C (2 : K)⁻¹ * (X + 1) = A + 1 := by linear_combination half_mul_two_eq_one (K := K)
  rw [jacobiOrthogPoly_def, ← sum_range_reflect]; simp only [Nat.add_sub_cancel]
  trans ∑ p ∈ (range (n + 1)).sigma (fun r ↦ range (n - r + 1)), C (Ring.choose (α + n)
      (n - p.1) * Ring.choose (β + n) p.1 * ((n - p.1).choose p.2 : K)) * A ^ (p.1 + p.2)
  · rw [sum_sigma]; refine sum_congr rfl fun r hr ↦ ?_
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hr)), hA1, add_pow, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by
      simp only [one_pow, mul_one, map_mul, map_natCast, pow_add]; ring
  trans ∑ q ∈ (range (n + 1)).sigma (fun j ↦ range (j + 1)), C (Ring.choose (α + n) (n - q.2) *
      Ring.choose (β + n) q.2 * ((n - q.2).choose (q.1 - q.2) : K)) * A ^ q.1
  · exact sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 - q.2⟩)
      (fun _ h ↦ by simp only [mem_sigma, mem_range] at h ⊢; omega)
      (fun _ h ↦ by simp only [mem_sigma, mem_range] at h ⊢; omega) (fun _ _ ↦ by simp)
      (fun ⟨_, _⟩ h ↦ Sigma.ext (Nat.add_sub_cancel'
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp h).2))) (heq_of_eq rfl)) (fun _ _ ↦ by simp)
  rw [sum_sigma]; refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj); dsimp only
  rw [← sum_mul, ← map_sum]; congr 2
  trans Ring.choose (α + n) (n - j) *
      ∑ r ∈ range (j + 1), Ring.choose (β + n) r * Ring.choose (α + j) (j - r)
  · rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hsm := Ring.choose_smul_choose (α + n) (show n - j ≤ n - r by omega)
    rw [nsmul_eq_mul, ← Nat.choose_symm (by omega : n - j ≤ n - r),
      show n - r - (n - j) = j - r by omega, show α + (n : K) - ((n - j : ℕ) : K) =
        α + (j : K) by rw [Nat.cast_sub hjn]; ring] at hsm
    linear_combination Ring.choose (β + n) r * hsm
  congr 1; have hv := Ring.add_choose_eq (r := β + n) (s := α + j) j (Commute.all _ _)
  rw [show β + (n : K) + (α + (j : K)) = (n : K) + α + β + (j : K) by ring,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ Ring.choose (β + (n : K)) a *
      Ring.choose (α + (j : K)) b) j] at hv; exact hv.symm
private lemma jacobiOrthogPoly_natDegree_le (α β : K) (n : ℕ) :
    (jacobiOrthogPoly K α β n).natDegree ≤ n := by
  rw [jacobiOrthogPoly_eq_sum_sub_one]; exact natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (natDegree_half_sub_one_pow_le _ j).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))
private lemma coeff_jacobiOrthogPoly_self (α β : K) (n : ℕ) :
    (jacobiOrthogPoly K α β n).coeff n = Ring.choose (2 * n + α + β) n / (2 : K) ^ n := by
  rw [jacobiOrthogPoly_eq_sum_sub_one, finsetSum_coeff, sum_range_succ,
    sum_eq_zero fun j hj ↦ coeff_eq_zero_of_natDegree_lt
      ((natDegree_half_sub_one_pow_le _ j).trans_lt (mem_range.mp hj)),
    zero_add, Nat.sub_self, Ring.choose_zero_right, one_mul, mul_pow, ← map_pow, ← mul_assoc,
    ← map_mul, coeff_C_mul, show ((X - 1 : K[X]) ^ n).coeff n = 1 by
      rw [← C_1]; have h1 := ((monic_X_sub_C (1 : K)).pow n).coeff_natDegree
      rwa [natDegree_pow, natDegree_X_sub_C, mul_one] at h1,
    mul_one, show (n : K) + α + β + (n : K) = 2 * (n : K) + α + β by ring, div_eq_mul_inv, inv_pow]
/-- Exact degree of `jacobiOrthogPoly K α β n` under the sharp non-vanishing condition. -/
theorem natDegree_jacobiOrthogPoly (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) : (jacobiOrthogPoly K α β n).natDegree = n := by
  refine le_antisymm (jacobiOrthogPoly_natDegree_le K α β n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_jacobiOrthogPoly_self, Ring.choose_eq_smul, smul_eq_mul,
    descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval]
  refine div_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    ?_) (pow_ne_zero n two_ne_zero)
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, heq⟩
  exact hreg k hk (by linear_combination heq)
/-- Boundary evaluation of `jacobiOrthogPoly` at `1`. -/
@[simp] theorem eval_one_jacobiOrthogPoly (α β : K) (n : ℕ) :
    (jacobiOrthogPoly K α β n).eval 1 = Ring.choose (α + n) n := by
  rw [jacobiOrthogPoly_eq_sum_sub_one, eval_finset_sum_eq, sum_range_succ',
    sum_eq_zero fun k _ ↦ by simp [zero_pow (Nat.succ_ne_zero k)], zero_add]; simp
/-- Polynomial reflection identity for Jacobi polynomials. -/
theorem jacobiOrthogPoly_comp_neg_X (α β : K) (n : ℕ) :
    (jacobiOrthogPoly K α β n).comp (-X) = C ((-1 : K) ^ n) * jacobiOrthogPoly K β α n := by
  rw [jacobiOrthogPoly_def, jacobiOrthogPoly_def, Polynomial.sum_comp, mul_sum, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk); rw [Nat.sub_sub_self hkn]
  simp only [mul_comp, pow_comp, C_comp, sub_comp, add_comp, X_comp, one_comp]
  rw [show (C (2 : K)⁻¹ * (-X - 1)) ^ k = (-1 : K[X]) ^ k * (C (2 : K)⁻¹ * (X + 1)) ^ k by
      rw [← mul_pow]; congr 1; ring,
    show (C (2 : K)⁻¹ * (-X + 1)) ^ (n - k) = (-1 : K[X]) ^ (n - k) *
      (C (2 : K)⁻¹ * (X - 1)) ^ (n - k) by rw [← mul_pow]; congr 1; ring,
    ← show (-1 : K[X]) ^ k * (-1 : K[X]) ^ (n - k) = C ((-1 : K) ^ n) by
      rw [← pow_add, Nat.add_sub_cancel' hkn, map_pow, map_neg, map_one],
    mul_comm (Ring.choose (α + n) (n - k))]; ring
/-- Boundary evaluation of `jacobiOrthogPoly` at `-1`. -/
@[simp] theorem eval_neg_one_jacobiOrthogPoly (α β : K) (n : ℕ) :
    (jacobiOrthogPoly K α β n).eval (-1) = (-1 : K) ^ n * Ring.choose (β + n) n := by
  simpa [eval_comp, eval_mul, eval_C] using congrArg (eval 1) (jacobiOrthogPoly_comp_neg_X K α β n)
/-- First-derivative parameter shift for Jacobi polynomials. -/
theorem derivative_jacobiOrthogPoly_succ (α β : K) (n : ℕ) :
    (jacobiOrthogPoly K α β (n + 1)).derivative =
      C (((n : K) + α + β + 2) / 2) * jacobiOrthogPoly K (α + 1) (β + 1) n := by
  rw [jacobiOrthogPoly_eq_sum_sub_one, jacobiOrthogPoly_eq_sum_sub_one, map_sum, sum_range_succ',
    mul_sum]; simp only [pow_zero, mul_one, derivative_C,
      add_zero]; refine sum_congr rfl fun j _ ↦ ?_
  rw [derivative_C_mul, deriv_half_X_sub_one_pow, Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul]; congr 2
  have hch := mul_choose_succ ((n : K) + α + β + (j : K) + 2) j
  rw [show (n : K) + α + β + (j : K) + 2 - (j : K) = (n : K) + α + β + 2 by ring] at hch
  rw [show α + ((n + 1 : ℕ) : K) = α + 1 + (n : K) by push_cast; ring, Nat.succ_sub_succ,
    show ((n + 1 : ℕ) : K) + α + β + ((j + 1 : ℕ) : K) = (n : K) + α + β + (j : K) + 2 by
      push_cast; ring,
    show (n : K) + (α + 1) + (β + 1) + (j : K) = (n : K) + α + β + (j : K) + 2 by ring]
  push_cast; field_simp [two_ne_zero]; linear_combination Ring.choose (α + 1 +
    (n : K)) (n - j) * hch
/-- Iterated derivative shift for Jacobi polynomials. -/
theorem iterate_derivative_jacobiOrthogPoly (α β : K) {n k : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (jacobiOrthogPoly K α β n) =
      C ((ascPochhammer K k).eval ((n : K) + α + β + 1) / (2 : K) ^ k) *
        jacobiOrthogPoly K (α + k) (β + k) (n - k) := by
  induction k generalizing α β n with | zero => simp | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + (k + 1) = (m + k) + 1 by omega, Function.iterate_succ_apply,
      derivative_jacobiOrthogPoly_succ, iterate_derivative_C_mul, ih (α + 1) (β + 1) (by omega),
      ← mul_assoc, ← map_mul]; congr 1
    · congr 1; set z : K := (((m + k) + 1 : ℕ) : K) + α + β + 1
      rw [show ((m + k : ℕ) : K) + α + β + 2 = z by simp only [z]; push_cast; ring,
        show ((m + k : ℕ) : K) + (α + 1) + (β + 1) + 1 = z + 1 by simp only [z]; push_cast; ring,
        pow_succ, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
      ring
    · congr 1 <;> (push_cast; ring)
end JacobiAlg
private abbrev jL0 {K : Type*} [Ring K] (α β : K) (n : ℕ) : K :=
  2 * ((n : K) + 2) * ((n : K) + α + β + 2) * (2 * (n : K) + α + β + 2)
private abbrev jM0 {K : Type*} [Ring K] (α β : K) (n : ℕ) : K := (2 * (n : K) + α + β + 3) *
  ((2 * (n : K) + α + β + 2) * (2 * (n : K) + α + β + 4) + (α ^ 2 - β ^ 2))
private abbrev jM1 {K : Type*} [Ring K] (α β : K) (n : ℕ) : K :=
  2 * (2 * (n : K) + α + β + 3) * (2 * (n : K) + α + β + 2) * (2 * (n : K) + α + β + 4)
private abbrev jR0 {K : Type*} [Ring K] (α β : K) (n : ℕ) : K :=
  2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) * (2 * (n : K) + α + β + 4)
section JacobiRec
variable {K : Type*} [Field K] [CharZero K]
private lemma choose_succ_div (r : K) (k : ℕ) :
    Ring.choose r (k + 1) = (r - (k : K)) / ((k : K) + 1) * Ring.choose r k := by
  rw [div_mul_eq_mul_div, eq_div_iff (nat_add_one_ne0 k), mul_comm]; exact mul_choose_succ r k
private lemma choose_add_one_succ_div (r : K) (k : ℕ) :
    Ring.choose (r + 1) (k + 1) = (r + 1) / ((k : K) + 1) * Ring.choose r k := by
  rw [div_mul_eq_mul_div, eq_div_iff (nat_add_one_ne0 k),
    mul_comm]; exact mul_choose_add_one_succ r k
private lemma jacobi_c_A1_div (α : K) (n k : ℕ) : Ring.choose (α + ((n + 1 : ℕ) : K)) (k + 1) =
    (α + (n : K) + 1) / ((k : K) + 1) * Ring.choose (α + (n : K)) k := by
  rw [show α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 by push_cast; ring]
  exact choose_add_one_succ_div (α + (n : K)) k
private abbrev choose_add_nat_succ_div (z : K) (k : ℕ) := jacobi_c_A1_div z k k
private lemma jacobi_c_subB (s : K) (n k : ℕ) :
    ((n : K) + s + 2) * Ring.choose (((n + 2 : ℕ) : K) + s + (k : K)) k =
      ((n : K) + s + (k : K) + 2) * Ring.choose (((n + 1 : ℕ) : K) + s + (k : K)) k := by
  rw [show ((n + 2 : ℕ) : K) + s + k = (n : K) + s + k + 2 by push_cast; ring,
    show ((n + 1 : ℕ) : K) + s + k = (n : K) + s + k + 1 by push_cast; ring]
  have h2 := mul_choose_add_one_succ ((n : K) + s + k + 1) k
  rw [show (n : K) + s + k + 1 + 1 = (n : K) + s + k + 2 by ring] at h2
  have h := (mul_choose_succ ((n : K) + s + k + 2) k).symm.trans h2
  rwa [show (n : K) + s + k + 2 - (k : K) = (n : K) + s + 2 by ring] at h
private lemma jacobi_three_term_c_eq (α β : K) (n j : ℕ) (hj : j ≤ n + 2) :
    let c : ℕ → ℕ → K := fun m k ↦
      if k ≤ m then Ring.choose (α + m) (m - k) * Ring.choose ((m : K) + (α + β) + k) k else 0
    jL0 α β n * c (n + 2) j = jM0 α β n * c (n + 1) j +
      (if j = 0 then 0 else jM1 α β n * c (n + 1) (j - 1)) - jR0 α β n * c n j := by
  intro c
  have hne1 (k : ℕ) : (k : K) + 1 ≠ 0 := nat_add_one_ne0 k
  have hne2 (k : ℕ) : (k : K) + 1 + 1 ≠ 0 := by exact_mod_cast (show k + 1 + 1 ≠ 0 by omega)
  have hLmul (x : K) (k : ℕ) : jL0 α β n * (x * Ring.choose (((n + 2 : ℕ) : K) + (α + β) + k) k) =
      2 * ((n : K) + 2) * (2 * (n : K) + α + β + 2) * x * (((n : K) + (α + β) + k + 2) *
        Ring.choose (((n + 1 : ℕ) : K) + (α + β) + k) k) := by
    linear_combination 2 * ((n : K) + 2) * (2 * (n : K) + α + β + 2) * x * jacobi_c_subB (α + β) n k
  by_cases hj0 : j = 0
  · subst hj0; simp only [c, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, add_zero,
      Ring.choose_zero_right, mul_one, jacobi_c_A1_div α (n + 1) (n + 1), jacobi_c_A1_div α n n]
    generalize Ring.choose (α + (n : K)) n = A0; push_cast; field_simp [hne1 n, hne2 n]; ring
  · by_cases hj2 : j = n + 2
    · subst hj2; simp only [c, le_refl, show ¬ n + 2 ≤ n + 1 by omega, show ¬ n + 2 ≤ n by omega,
        show n + 2 ≠ 0 by omega, ↓reduceIte, Nat.sub_self, Ring.choose_zero_right, one_mul,
        mul_zero, zero_add, sub_zero, show n + 2 - 1 = n + 1 by omega]
      rw [← one_mul (Ring.choose _ (n + 2)), hLmul 1 (n + 2),
        choose_add_nat_succ_div (((n + 1 : ℕ) : K) + (α + β)) (n + 1)]
      generalize Ring.choose (((n + 1 : ℕ) : K) + (α + β) + ((n + 1 : ℕ) : K)) (n + 1) = B0
      push_cast; field_simp [hne2 n]; ring
    · by_cases hj1 : j = n + 1
      · subst hj1; simp only [c, show n + 1 ≤ n + 2 by omega, le_refl, show ¬ n + 1 ≤ n by omega,
          show n ≤ n + 1 by omega, show n + 1 ≠ 0 by omega, ↓reduceIte,
          show n + 2 - (n + 1) = 1 by omega, Nat.sub_self, show n + 1 - n = 1 by omega,
          Ring.choose_zero_right, Ring.choose_one_right, one_mul, mul_zero, sub_zero,
          show n + 1 - 1 = n by omega]
        rw [hLmul _ (n + 1), choose_add_nat_succ_div (((n + 1 : ℕ) : K) + (α + β)) n]
        generalize Ring.choose (((n + 1 : ℕ) : K) + (α + β) + (n : K)) n = B0
        push_cast; field_simp [hne1 n]; ring
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp only [Nat.succ_eq_add_one] at hj hj0 hj2 hj1 ⊢; set m : ℕ := n - (j' + 1)
        simp only [c, show j' + 1 ≤ n + 2 by omega, show j' + 1 ≤ n + 1 by omega,
          show j' + 1 ≤ n by omega, show j' ≤ n + 1 by omega, show j' + 1 ≠ 0 by omega, ↓reduceIte,
          show n + 2 - (j' + 1) = m + 2 by omega, show n + 1 - (j' + 1) = m + 1 by omega,
          show j' + 1 - 1 = j' by omega, show n + 1 - j' = m + 2 by omega,
          show n - (j' + 1) = m by omega]
        rw [hLmul _ (j' + 1), jacobi_c_A1_div α (n + 1) (m + 1),
          choose_succ_div (α + ((n + 1 : ℕ) : K)) (m + 1), jacobi_c_A1_div α n m,
          choose_add_nat_succ_div (((n + 1 : ℕ) : K) + (α + β)) j',
          show Ring.choose ((n : K) + (α + β) + ((j' + 1 : ℕ) : K)) (j' + 1) =
              ((n : K) + (α + β) + 1) / ((j' : K) + 1) *
                Ring.choose (((n + 1 : ℕ) : K) + (α + β) + (j' : K)) j' by
            rw [show (n : K) + (α + β) + ((j' + 1 : ℕ) : K) = ((n + 1 : ℕ) : K) + (α + β) + j' by
                push_cast; ring,
              show (n : K) + (α + β) + 1 = ((n + 1 : ℕ) : K) + (α + β) + j' - j' by push_cast; ring]
            exact choose_succ_div (((n + 1 : ℕ) : K) + (α + β) + j') j']
        generalize Ring.choose (α + (n : K)) m = A0
        generalize Ring.choose (((n + 1 : ℕ) : K) + (α + β) + (j' : K)) j' = B0
        push_cast; field_simp [hne1 m, hne2 m, hne1 j']
        rw [show (n : K) = (m : K) + (j' : K) + 1 by exact_mod_cast (show n = m + j' + 1 by omega)]
        ring
end JacobiRec
/-- Cleared-denominator three-term recurrence for Jacobi polynomials. -/
theorem jacobiOrthogPoly_three_term_cleared (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    C (2 * ((n : K) + 2) * ((n : K) + α + β + 2) * (2 * (n : K) + α + β + 2)) *
        jacobiOrthogPoly K α β (n + 2) =
      C (2 * (n : K) + α + β + 3) *
        (C ((2 * (n : K) + α + β + 2) * (2 * (n : K) + α + β + 4)) * X +
          C (α ^ 2 - β ^ 2)) * jacobiOrthogPoly K α β (n + 1) -
      C (2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) * (2 * (n : K) + α + β + 4)) *
        jacobiOrthogPoly K α β n := by
  set A : K[X] := C (2 : K)⁻¹ * (X - 1)
  have hX : X = 2 * A + 1 := by linear_combination -(X - 1) * half_mul_two_eq_one (K := K)
  set c : ℕ → ℕ → K := fun m j ↦
    if j ≤ m then Ring.choose (α + m) (m - j) * Ring.choose ((m : K) + (α + β) + j) j else 0
  have hP_ext {m N : ℕ} (hmN : m ≤ N) :
      jacobiOrthogPoly K α β m = ∑ j ∈ range (N + 1), C (c m j) * A ^ j := by
    rw [jacobiOrthogPoly_eq_sum_sub_one]; trans ∑ j ∈ range (m + 1), C (c m j) * A ^ j
    · exact sum_congr rfl fun j hj ↦ by simp [c, A, Nat.lt_succ_iff.mp (mem_range.mp hj), add_assoc]
    · exact sum_subset (range_mono (Nat.succ_le_succ hmN)) fun j _ hj ↦ by
        simp [c, show ¬ j ≤ m by simp only [mem_range] at hj; omega]
  change C (jL0 α β n) * jacobiOrthogPoly K α β (n + 2) = _ * jacobiOrthogPoly K α β (n + 1) -
    C (jR0 α β n) * jacobiOrthogPoly K α β n
  rw [show C (2 * (n : K) + α + β + 3) * (C ((2 * (n : K) + α + β + 2) * (2 * (n : K) + α + β + 4))
        * X + C (α ^ 2 - β ^ 2)) = C (jM0 α β n) + C (jM1 α β n) * A by
      rw [hX]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]; ring,
    add_mul, hP_ext (N := n + 2) (le_refl _), hP_ext (N := n + 2) (by omega),
    hP_ext (N := n + 2) (by omega),
    show C (jM1 α β n) * A * ∑ j ∈ range (n + 2 + 1), C (c (n + 1) j) * A ^ j =
      ∑ j ∈ range (n + 2 + 1), C (if j = 0 then 0 else jM1 α β n * c (n + 1) (j - 1)) * A ^ j by
      rw [sum_range_succ (n := n + 2), show c (n + 1) (n + 2) = 0 by simp [c], map_zero, zero_mul,
        add_zero, mul_sum]; conv_rhs => rw [sum_range_succ']
      simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      exact sum_congr rfl fun j _ ↦ by simp only [map_mul, pow_succ]; ring,
    mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mul_assoc (C (jL0 α β n)), ← mul_assoc (C (jM0 α β n)), ← mul_assoc (C (jR0 α β n)),
    ← add_mul, ← sub_mul]; congr 1; simp only [← map_mul, ← map_add, ← map_sub]
  exact congrArg C (jacobi_three_term_c_eq α β n j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
private lemma iteratedDeriv_rpow_const (r : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ r) x = (k.factorial : ℝ) * Ring.choose r k * x ^ (r - k) := by
  induction k generalizing x with | zero => simp | succ k ih =>
    rw [iteratedDeriv_succ, (Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds hx] with t ht; exact ih ht)),
      ((Real.hasDerivAt_rpow_const (p := r - k) (Or.inl hx.ne')).const_mul _).deriv,
      Nat.factorial_succ, Nat.cast_mul, show r - ((k + 1 : ℕ) : ℝ) = r - k - 1 by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    linear_combination (k.factorial : ℝ) * x ^ (r - (k : ℝ) - 1) * (mul_choose_succ r k).symm
/-- Rodrigues' differentiation formula for Jacobi polynomials on `(-1, 1)`. -/
theorem jacobiOrthogPoly_rodrigues (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - x) ^ α * (1 + x) ^ β * (jacobiOrthogPoly ℝ α β n).eval x =
      (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
        iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2; have h2 : 0 < 1 + x := by linarith [hx.1]
  rw [show iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ (α + n)) x *
        iteratedDeriv (n - k) (fun t : ℝ ↦ (1 + t) ^ (β + n)) x by
      simpa [Pi.mul_def, Function.comp_def] using iteratedDeriv_mul (n := n)
        ((Real.contDiffAt_rpow_const_of_ne h1.ne').comp x (contDiffAt_const.sub contDiffAt_id))
        ((Real.contDiffAt_rpow_const_of_ne h2.ne').comp x (contDiffAt_const.add contDiffAt_id)),
    jacobiOrthogPoly_def, eval_finset_sum_eq, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_; have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hcomb : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * (1 - x) ^ (n - k) = (x - 1) ^ (n - k) := by
    rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul,
      show ((-1 : ℝ) ^ 2) ^ k = 1 by norm_num, mul_one, ← mul_pow]; congr 1; ring
  have h2p : (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [show iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ (α + n)) x =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * Ring.choose (α + n) k * (1 - x) ^ (α + n - k) by
      have h := congrFun (iteratedDeriv_comp_const_sub (f := fun u : ℝ ↦ u ^ (α + n)) k (1 : ℝ)) x
      simp only [smul_eq_mul] at h; rw [h, iteratedDeriv_rpow_const (α + n) k h1]; ring,
    congrFun (iteratedDeriv_comp_const_add (f := fun u : ℝ ↦ u ^ (β + n)) (n - k) (1 : ℝ)) x,
    iteratedDeriv_rpow_const (β + n) (n - k) h2,
    show (1 - x) ^ (α + (n : ℝ) - (k : ℝ)) = (1 - x) ^ α * (1 - x) ^ (n - k) by
      rw [← Real.rpow_natCast, ← Real.rpow_add h1, Nat.cast_sub hkn]; congr 1; ring,
    show (1 + x) ^ (β + (n : ℝ) - ((n - k : ℕ) : ℝ)) = (1 + x) ^ β * (1 + x) ^ k by
      rw [← Real.rpow_natCast, ← Real.rpow_add h2, Nat.cast_sub hkn]; congr 1; ring]
  simp only [eval_mul, eval_pow, eval_C, eval_sub, eval_add, eval_X, eval_one, mul_pow, inv_pow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), pow_ne_zero n two_ne_zero]
  rw [← hcomb, ← hsign, ← h2p]; field_simp [h2p.symm ▸ pow_ne_zero n two_ne_zero]; ring
/-- Solved Rodrigues formula for `jacobiOrthogPoly ℝ α β n` on `(-1, 1)`. -/
theorem jacobiOrthogPoly_eq_rodrigues (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (jacobiOrthogPoly ℝ α β n).eval x =
      (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) * (1 - x) ^ (-α) * (1 + x) ^ (-β) *
        iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x := by
  have h := congrArg ((1 - x) ^ (-α) * (1 + x) ^ (-β) * ·) (jacobiOrthogPoly_rodrigues α β n hx)
  have h1 : (1 - x) ^ (-α) * (1 - x) ^ α = 1 := by
    rw [← Real.rpow_add (sub_pos.mpr hx.2), neg_add_cancel, Real.rpow_zero]
  have h2 : (1 + x) ^ (-β) * (1 + x) ^ β = 1 := by
    rw [← Real.rpow_add (by linarith [hx.1]), neg_add_cancel, Real.rpow_zero]
  linear_combination h - (jacobiOrthogPoly ℝ α β n).eval x *
    ((1 + x) ^ (-β) * (1 + x) ^ β * h1 + h2)
/-- Expanded algebraic Sturm--Liouville ODE for Jacobi polynomials. -/
theorem jacobiOrthogPoly_ode (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    (1 - X ^ 2) * (jacobiOrthogPoly K α β n).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (jacobiOrthogPoly K α β n).derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * jacobiOrthogPoly K α β n = 0 := by
  set A : K[X] := C (2 : K)⁻¹ * (X - 1); have hC2 := half_mul_two_eq_one (K := K)
  have hC4 : (4 : K[X]) * C (4 : K)⁻¹ = 1 := by
    rw [← map_ofNat C 4, ← map_mul, mul_inv_cancel₀ (by norm_num : (4 : K) ≠ 0), map_one]
  have hX : X = 2 * A + 1 := by linear_combination -(X - 1) * hC2
  have hL (j : ℕ) : (1 - X ^ 2) * (A ^ j).derivative.derivative + (C (β - α) - C (α + β + 2) * X) *
      (A ^ j).derivative + C ((n : K) * ((n : K) + α + β + 1)) * A ^ j =
      C (((n : K) - j) * ((n : K) + j + α + β + 1)) * A ^ j -
        (if j = 0 then 0 else C ((j : K) * ((j : K) + α)) * A ^ (j - 1)) := by
    rw [show (A ^ j).derivative.derivative = C ((j : K) * ((j : K) - 1) / 4) * A ^ (j - 2) by
        rw [deriv_half_X_sub_one_pow, derivative_C_mul, deriv_half_X_sub_one_pow, ← mul_assoc,
          ← map_mul]; cases j with | zero => simp | succ j =>
          simp only [Nat.add_sub_cancel, show j + 1 - 2 = j - 1 by omega]; congr 2; push_cast; ring,
      deriv_half_X_sub_one_pow, show 1 - X ^ 2 = -4 * (A ^ 2 + A) by rw [hX]; ring,
      show C (β - α) - C (α + β + 2) * X = -C (2 * (α + 1)) - C (2 * (α + β + 2)) * A by
        rw [hX]; simp only [map_mul, map_add, map_sub, map_one, map_ofNat]; ring]
    rcases j with _ | _ | j
    · simp
    · simp only [Nat.cast_one, sub_self, mul_zero, map_zero, zero_mul, Nat.sub_self, pow_zero,
        mul_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, div_eq_mul_inv, map_mul, map_add, map_sub,
        map_one, map_ofNat]; linear_combination (-(C α + 1) - (C α + C β + 2) * A) * hC2
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, show j + 1 + 1 - 2 = j by omega]
      set t : K := (j : K) + 2
      rw [show ((j + 1 + 1 : ℕ) : K) = t by push_cast; ring,
        show A ^ (j + 1) = A * A ^ j by rw [pow_succ'],
        show A ^ (j + 1 + 1) = A ^ 2 * A ^ j by rw [show j + 1 + 1 = 2 + j by omega, pow_add]]
      simp only [div_eq_mul_inv, map_mul, map_add, map_sub, map_one, map_ofNat]
      linear_combination (-C t * (C t - 1) * (A ^ 2 + A) * A ^ j) * hC4 +
        ((-C α - 1 - (C α + C β + 2) * A) * C t * A * A ^ j) * hC2
  set c : ℕ → K := fun j ↦ Ring.choose (α + n) (n - j) * Ring.choose ((n : K) + α + β + j) j
  rw [jacobiOrthogPoly_eq_sum_sub_one]
  simp only [map_sum, derivative_C_mul, mul_sum, ← sum_add_distrib]
  trans ∑ j ∈ range (n + 1), (C (c j * (((n : K) - j) * ((n : K) + j + α + β + 1))) * A ^ j -
      if j = 0 then 0 else C (c j * (j * (j + α))) * A ^ (j - 1))
  · refine sum_congr rfl fun j _ ↦ ?_; have hLj := congrArg (C (c j) * ·) (hL j)
    dsimp only [c] at hLj ⊢
    split_ifs at hLj ⊢ <;> simp only [map_mul] at hLj ⊢ <;> linear_combination hLj
  rw [sum_sub_distrib, sum_range_succ (n := n), sub_self, zero_mul, mul_zero, map_zero, zero_mul,
    add_zero, sum_range_succ' (n := n)]
  simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, sub_eq_zero]
  refine sum_congr rfl fun j hj ↦ ?_; have hjn : j < n := mem_range.mp hj; congr 2
  have h1 := mul_choose_succ (α + (n : K)) (n - (j + 1))
  have h2 := mul_choose_add_one_succ ((n : K) + α + β + j) j
  rw [show n - (j + 1) + 1 = n - j by omega, Nat.cast_sub (by omega)] at h1
  rw [show (n : K) + α + β + (j : K) + 1 = (n : K) + α + β + ((j + 1 : ℕ) : K) by
    push_cast; ring] at h2
  dsimp only [c]; have hmul := congrArg₂ (· * ·) h1 h2.symm; push_cast at hmul ⊢
  linear_combination hmul
/-- Self-adjoint Sturm--Liouville divergence-form ODE for Jacobi polynomials on `(-1, 1)`. -/
theorem jacobiOrthogPoly_sturmLiouville_div (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun t : ℝ ↦ (1 - t ^ 2) * ((1 - t) ^ α * (1 + t) ^ β) *
      (jacobiOrthogPoly ℝ α β n).derivative.eval t) x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * ((1 - x) ^ α * (1 + x) ^ β) *
        (jacobiOrthogPoly ℝ α β n).eval x = 0 := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2; have h2 : 0 < 1 + x := by linarith [hx.1]
  have hd := (((by convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring :
      HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x).mul
    ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := α) (Or.inl h1.ne')).mul
    (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := β) (Or.inl h2.ne')))).mul
    (Polynomial.hasDerivAt (jacobiOrthogPoly ℝ α β n).derivative x)).deriv
  simp only [Pi.mul_def, Pi.sub_apply, Pi.add_apply, id_eq] at hd; rw [hd]
  have hode := congrArg (eval x) (jacobiOrthogPoly_ode ℝ α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode
  have ha : (1 - x ^ 2) * (1 - x) ^ (α - 1) = (1 + x) * (1 - x) ^ α := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, mul_assoc, mul_comm (1 - x),
      ← Real.rpow_add_one h1.ne', sub_add_cancel]
  have hb : (1 - x ^ 2) * (1 + x) ^ (β - 1) = (1 - x) * (1 + x) ^ β := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, mul_assoc, mul_comm (1 + x),
      ← Real.rpow_add_one h2.ne', sub_add_cancel]
  linear_combination (jacobiOrthogPoly ℝ α β n).derivative.eval x *
    ((-α * (1 + x) ^ β) * ha + (β * (1 - x) ^ α) * hb) + ((1 - x) ^ α * (1 + x) ^ β) * hode
private lemma integral_jacobiWeight_eq_beta {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b =
      2 ^ (a + b + 1) * ProbabilityTheory.beta (a + 1) (b + 1) := by
  have hcomp := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1) (c := 2) (d := 1)
    (f := fun x : ℝ ↦ (1 - x) ^ a * (1 + x) ^ b) two_ne_zero
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] at hcomp
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
      (2 : ℝ) ^ (a + b) * (t ^ ((b + 1) - 1) * (1 - t) ^ ((a + 1) - 1))) fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [show 1 - (2 * t - 1) = 2 * (1 - t) by ring, show 1 + (2 * t - 1) = 2 * t by ring,
        Real.mul_rpow (by norm_num) (sub_nonneg.mpr ht.2), Real.mul_rpow (by norm_num) ht.1,
        Real.rpow_add two_pos, add_sub_cancel_right, add_sub_cancel_right]; ring,
    intervalIntegral.integral_const_mul,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith), smul_eq_mul] at hcomp
  rw [Real.rpow_add_one two_pos.ne', ProbabilityTheory.beta_comm]; linear_combination -2 * hcomp
private lemma intervalIntegrable_jacobiWeight_mul_poly {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    (P : ℝ[X]) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ a * (1 + x) ^ b * P.eval x) volume (-1 : ℝ) 1 := by
  refine ((TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := -1) (q := 1) hb
    ha).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall
      fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx; dsimp only
        rw [show x - (-1 : ℝ) = 1 + x by ring, abs_of_nonneg (by linarith [hx.1]),
          show |x - 1| = 1 - x by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)],
          mul_comm]))).mul_continuousOn P.continuous.continuousOn
private lemma integral_jacobiOrthogPoly_succ_mul_poly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (Q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * (jacobiOrthogPoly ℝ α β (n + 1)).eval x *
      Q.eval x = 1 / (2 * ((n : ℝ) + 1)) * ∫ x in (-1 : ℝ)..1, (1 - x) ^ (α + 1) *
        (1 + x) ^ (β + 1) * (jacobiOrthogPoly ℝ (α + 1) (β +
          1) n).eval x * Q.derivative.eval x := by
  let F : ℝ → ℝ := fun t ↦
    (1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) * (jacobiOrthogPoly ℝ (α + 1) (β + 1) n).eval t
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β *
      (jacobiOrthogPoly ℝ α β (n + 1)).eval t * Q.eval t) volume (-1 : ℝ) 1 := by
    simpa [eval_mul, mul_assoc] using
      intervalIntegrable_jacobiWeight_mul_poly hα hβ (jacobiOrthogPoly ℝ α β (n + 1) * Q)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ F t * Q.derivative.eval t) volume (-1 : ℝ) 1 := by
    simpa [F, eval_mul, mul_assoc] using intervalIntegrable_jacobiWeight_mul_poly
      (by linarith) (by linarith) (jacobiOrthogPoly ℝ (α + 1) (β + 1) n * Q.derivative)
  have hcont : ContinuousOn (fun t : ℝ ↦ F t * Q.eval t) (Set.Icc (-1 : ℝ) 1) :=
    (((((continuous_const.sub continuous_id).continuousOn.rpow_const (p := α + 1)
      fun _ _ ↦ Or.inr (by linarith)).mul
      ((continuous_const.add continuous_id).continuousOn.rpow_const (p := β + 1)
        fun _ _ ↦ Or.inr (by linarith))).mul
      (jacobiOrthogPoly ℝ (α + 1) (β + 1) n).continuous.continuousOn).mul Q.continuous.continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcont (fun t ht ↦ by
      have h1 : 0 < 1 - t := sub_pos.mpr ht.2; have h2 : 0 < 1 + t := by linarith [ht.1]
      have hFdiff : DifferentiableAt ℝ F t :=
        ((((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).rpow_const (Or.inl h1.ne')).mul
          (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).rpow_const (Or.inl h2.ne'))
        ).mul (jacobiOrthogPoly ℝ (α + 1) (β + 1) n).differentiableAt
      have hFeq : F =ᶠ[nhds t] fun s ↦ (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
          iteratedDeriv n (fun u ↦ (1 - u) ^ (α + (n : ℝ) + 1) * (1 + u) ^ (β + (n : ℝ) + 1))
            s := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        simpa only [F, show α + 1 + (n : ℝ) = α + (n : ℝ) + 1 by ring,
          show β + 1 + (n : ℝ) = β + (n : ℝ) + 1 by ring] using
          jacobiOrthogPoly_rodrigues (α + 1) (β + 1) n hs
      have hdF : deriv F t = (-2 * ((n : ℝ) + 1)) *
          ((1 - t) ^ α * (1 + t) ^ β * (jacobiOrthogPoly ℝ α β (n + 1)).eval t) := by
        rw [hFeq.deriv_eq, deriv_const_mul_field, ← iteratedDeriv_succ]
        have hr := jacobiOrthogPoly_rodrigues α β (n + 1) ht
        rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul,
          show α + ((n + 1 : ℕ) : ℝ) = α + (n : ℝ) + 1 by push_cast; ring,
          show β + ((n + 1 : ℕ) : ℝ) = β + (n : ℝ) + 1 by push_cast; ring] at hr
        rw [show (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) = (-2 * ((n : ℝ) + 1)) *
            ((-1 : ℝ) ^ n * (-1) / ((2 : ℝ) ^ n * 2 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)))) by
          push_cast; field_simp [pow_ne_zero n two_ne_zero,
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), show (n : ℝ) + 1 ≠ 0 by positivity],
          mul_assoc, ← hr]
      convert (hdF ▸ hFdiff.hasDerivAt).mul (Polynomial.hasDerivAt Q t) using 1; ring)
    ((hint1.const_mul (-2 * ((n : ℝ) + 1))).add hint2)
  rw [show F 1 * Q.eval 1 = 0 by simp [F, Real.zero_rpow (show α + 1 ≠ 0 by linarith)],
    show F (-1) * Q.eval (-1) = 0 by
      simp [F, show 1 + (-1 : ℝ) = 0 by ring, Real.zero_rpow (show β + 1 ≠ 0 by linarith)],
    sub_zero, intervalIntegral.integral_add (hint1.const_mul _) hint2,
    intervalIntegral.integral_const_mul] at hftc
  field_simp [show 2 * ((n : ℝ) + 1) ≠ 0 by positivity]; linarith
private lemma integral_jacobiOrthogPoly_mul_poly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (Q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * (jacobiOrthogPoly ℝ α β n).eval x * Q.eval x =
      1 / ((2 : ℝ) ^ n * (n.factorial : ℝ)) * ∫ x in (-1 : ℝ)..1, (1 - x) ^ (α + n) *
        (1 + x) ^ (β + n) * (Polynomial.derivative^[n] Q).eval x := by
  induction n generalizing α β Q with | zero => simp | succ n ih =>
    rw [integral_jacobiOrthogPoly_succ_mul_poly hα hβ n Q, ih (by linarith) (by linarith) _]
    simp only [Function.iterate_succ_apply, ← mul_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      show α + 1 + (n : ℝ) = α + ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      show β + 1 + (n : ℝ) = β + ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    field_simp [show (n.factorial : ℝ) ≠ 0 by positivity, show (2 : ℝ) ^ n ≠ 0 by positivity,
      show (n : ℝ) + 1 ≠ 0 by positivity]
/-- Weighted `L²((-1, 1), w_{α,β})` orthogonality of distinct Jacobi polynomials. -/
theorem integral_jacobiOrthogPoly_mul_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
      (jacobiOrthogPoly ℝ α β m).eval x * (jacobiOrthogPoly ℝ α β n).eval x = 0 := by
  wlog hlt : m < n generalizing m n
  · simp_rw [mul_right_comm _ ((jacobiOrthogPoly ℝ α β m).eval _)]
    exact this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  simp_rw [mul_right_comm _ ((jacobiOrthogPoly ℝ α β m).eval _)]
  rw [integral_jacobiOrthogPoly_mul_poly hα hβ n (jacobiOrthogPoly ℝ α β m),
    iterate_derivative_eq_zero (lt_of_le_of_lt (jacobiOrthogPoly_natDegree_le ℝ α β m) hlt)]; simp
/-- Weighted `L²((-1, 1), w_{α,β})` squared Beta norm of the degree-zero Jacobi polynomial. -/
theorem integral_jacobiOrthogPoly_zero_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((jacobiOrthogPoly ℝ α β 0).eval x) ^ 2 =
      2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) := by
  simpa using integral_jacobiWeight_eq_beta hα hβ
/-- Weighted `L²((-1, 1), w_{α,β})` exact Gamma squared norm of `jacobiOrthogPoly ℝ α β n`. -/
theorem integral_jacobiOrthogPoly_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((jacobiOrthogPoly ℝ α β n).eval x) ^ 2 =
      2 ^ (α + β + 1) / (2 * n + α + β + 1) * (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
        (Real.Gamma (n + α + β + 1) * (n.factorial : ℝ))) := by
  have hbeta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
    rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
      Complex.betaIntegral_eq_Gamma_mul_div a b (by simpa) (by simpa), ← Complex.ofReal_add,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [integral_jacobiOrthogPoly_zero_sq hα hβ, hbeta (α + 1) (β + 1) (by linarith) (by linarith),
      show α + 1 + (β + 1) = (α + β + 1) + 1 by ring,
      Real.Gamma_add_one (s := α + β + 1) (by simpa using hn)]
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_eq_mul_inv, mul_inv_rev]; ring
  · simp_rw [sq, ← mul_assoc]; rw [integral_jacobiOrthogPoly_mul_poly hα hβ n _,
      iterate_derivative_of_natDegree_le (jacobiOrthogPoly_natDegree_le ℝ α β n),
      coeff_jacobiOrthogPoly_self]
    simp only [eval_C, intervalIntegral.integral_mul_const,
      integral_jacobiWeight_eq_beta (by linarith : -1 < α + n) (by linarith : -1 < β + n),
      hbeta (α + n + 1) (β + n + 1) (by linarith) (by linarith)]
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hpos : 0 < (n : ℝ) + α + β + 1 := by linarith
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hG2 := Gamma_add_nat_add_one_div_factorial (α := (n : ℝ) + α + β) (by linarith) n
    have hcne : Ring.choose (2 * (n : ℝ) + α + β) n ≠ 0 := by
      have h := ring_choose_add_sub_one_pos (r := (n : ℝ) + α + β + 1) hpos n
      rw [show (n : ℝ) + ((n : ℝ) + α + β + 1) - 1 = 2 * (n : ℝ) + α + β by ring] at h; exact h.ne'
    rw [show (2 : ℝ) ^ (α + n + (β + n) + 1) = (2 : ℝ) ^ (α + β + 1) * (2 : ℝ) ^ n * (2 : ℝ) ^ n by
        rw [← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos]; congr 1; ring,
      show Real.Gamma (α + n + 1 + (β + n + 1)) =
        (2 * n + α + β + 1) * Real.Gamma (2 * n + α + β + 1)
        by rw [show α + n + 1 + (β + n + 1) = (2 * n + α + β + 1) + 1 by ring,
          Real.Gamma_add_one (by linarith)],
      show Real.Gamma (2 * n + α + β + 1) = (n.factorial : ℝ) * Real.Gamma (n + α + β + 1) *
        Ring.choose (2 * (n : ℝ) + α + β) n by
        rw [show (n : ℝ) + α + β + (n : ℝ) + 1 = 2 * n + α + β + 1 by ring,
          show (n : ℝ) + α + β + (n : ℝ) = 2 * n + α + β by ring] at hG2
        exact ((div_eq_iff hfac).mp hG2).trans (by ring),
      show α + (n : ℝ) + 1 = (n : ℝ) + α + 1 by ring,
      show β + (n : ℝ) + 1 = (n : ℝ) + β + 1 by ring]
    generalize Ring.choose (2 * (n : ℝ) + α + β) n = C0 at hcne ⊢
    field_simp [hfac, pow_ne_zero n two_ne_zero, (Real.Gamma_pos_of_pos hpos).ne', hcne,
      show 2 * (n : ℝ) + α + β + 1 ≠ 0 by linarith]
/-! ### 3. Reductions from Jacobi: Gegenbauer, Legendre, Chebyshev I, and Chebyshev II -/
/-- Gegenbauer three-term recurrence. -/
theorem gegenbauerOrthogPoly_add_two (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    gegenbauerOrthogPoly K lam (n + 2) =
      C (2 * ((n : K) + 1 + lam) / ((n : K) + 2)) * X * gegenbauerOrthogPoly K lam (n + 1) -
        C (((n : K) + 2 * lam) / ((n : K) + 2)) * gegenbauerOrthogPoly K lam n := rfl
section SymJacobi
variable {K : Type*} [Field K] [CharZero K]
private lemma symmetric_jacobiOrthogPoly_add_two (α : K) (m : ℕ)
    (h1 : (m : K) + α + 1 ≠ 0) (h2 : (m : K) + 2 * α + 2 ≠ 0) :
    jacobiOrthogPoly K α α (m + 2) = C ((2 * (m : K) + 2 * α + 3) * ((m : K) + α + 2) /
      (((m : K) + 2) * ((m : K) + 2 * α + 2))) * X * jacobiOrthogPoly K α α (m + 1) -
      C (((m : K) + α + 1) * ((m : K) + α + 2) /
        (((m : K) + 2) * ((m : K) + 2 * α + 2))) * jacobiOrthogPoly K α α m := by
  have hm2 : (m : K) + 2 ≠ 0 := nat_add_two_ne0 m
  set d := 2 * ((m : K) + 2) * ((m : K) + α + α + 2) * (2 * (m : K) + α + α + 2)
  have hd : d = 4 * ((m : K) + 2) * ((m : K) + 2 * α + 2) * ((m : K) + α + 1) := by dsimp [d]; ring
  have hmul := congrArg (C d⁻¹ * ·) (jacobiOrthogPoly_three_term_cleared K α α m)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by
      rw [hd]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm2) h2) h1),
    map_one, one_mul, mul_sub, sub_self, map_zero, add_zero] at hmul
  simp only [← mul_assoc, ← map_mul] at hmul; rw [hmul]; congr 1
  · congr 3; rw [hd]; field_simp [hm2, h1, h2]; ring
  · congr 2; rw [hd]; field_simp [hm2, h1, h2]; ring
private lemma eq_C_mul_jacobi_of_rec {α : K} (Q : ℕ → K[X]) (r ρ a b : ℕ → K) (h0 : Q 0 = 1)
    (hr0 : r 0 = 1) (h1 : Q 1 = C (r 1) * jacobiOrthogPoly K α α 1)
    (hrat : ∀ k, r (k + 1) = ρ k * r k)
    (hrec : ∀ m, Q (m + 2) = C (a m) * X * Q (m + 1) - C (b m) * Q m)
    (hα1 : ∀ m : ℕ, (m : K) + α + 1 ≠ 0) (hα2 : ∀ m : ℕ, (m : K) + 2 * α + 2 ≠ 0)
    (hc1 : ∀ m, ρ (m + 1) * ((2 * (m : K) + 2 * α + 3) * ((m : K) + α + 2) /
      (((m : K) + 2) * ((m : K) + 2 * α + 2))) = a m)
    (hc2 : ∀ m, ρ (m + 1) * ρ m * (((m : K) + α + 1) * ((m : K) + α + 2) /
      (((m : K) + 2) * ((m : K) + 2 * α + 2))) = b m) (n : ℕ) :
    Q n = C (r n) * jacobiOrthogPoly K α α n := by
  induction n using Nat.strong_induction_on with | ind n ih => match n with
    | 0 => simp [h0, hr0] | 1 => exact h1 | m + 2 =>
      rw [hrec, ih (m + 1) (by omega), ih m (by omega),
        symmetric_jacobiOrthogPoly_add_two α m (hα1 m) (hα2 m), mul_sub]
      have hc1' := congrArg (· * r (m + 1)) (hc1 m); have hc2' := congrArg (· * r m) (hc2 m)
      rw [mul_right_comm, ← hrat (m + 1)] at hc1'
      rw [mul_right_comm, show ρ (m + 1) * ρ m * r m = r (m + 2) by
        rw [mul_assoc, ← hrat m, ← hrat (m + 1)]] at hc2'
      have e1 := congrArg (C · * X * jacobiOrthogPoly K α α (m + 1)) hc1'
      have e2 := congrArg (C · * jacobiOrthogPoly K α α m) hc2'
      simp only [map_mul] at e1 e2; linear_combination e2 - e1
private lemma nat_cast_add_half_ne_zero (a : ℕ) : (a : K) + 1 / 2 ≠ 0 := fun h ↦ by
  have h2 : (2 : K) * ((a : K) + 1 / 2) = ((2 * a + 1 : ℕ) : K) := by push_cast; ring
  rw [h, mul_zero] at h2; exact Nat.cast_ne_zero.mpr (by omega) h2.symm
private lemma choose_half_ne_zero (s n : ℕ) : Ring.choose ((n : K) + (s : K) - 1 / 2) n ≠ 0 := by
  induction n with | zero => simp | succ n ih =>
    have h := choose_add_nat_succ_div ((s : K) - 1 / 2) n
    rw [show (s : K) - 1 / 2 + ((n + 1 : ℕ) : K) = ((n + 1 : ℕ) : K) + (s : K) - 1 / 2 by ring,
      show (s : K) - 1 / 2 + (n : K) = (n : K) + (s : K) - 1 / 2 by ring,
      show (n : K) + (s : K) - 1 / 2 + 1 = ((n + s : ℕ) : K) + 1 / 2 by push_cast; ring] at h
    rw [h]; exact mul_ne_zero (div_ne_zero (nat_cast_add_half_ne_zero (n +
      s)) (nat_add_one_ne0 n)) ih
private lemma gegenbauer_eq_C_mul_jacobi (lam : K)
    (h1 : ∀ m : ℕ, (m : K) + (lam - 1 / 2) + 1 ≠ 0)
    (h2 : ∀ m : ℕ, (m : K) + 2 * (lam - 1 / 2) + 2 ≠ 0)
    (h3 : ∀ m : ℕ, 2 * (m : K) + 2 * lam + 1 ≠ 0) (n : ℕ) :
    gegenbauerOrthogPoly K lam n =
      C (Ring.choose ((n : K) + 2 * lam - 1) n / Ring.choose ((n : K) + lam - 1 / 2) n) *
        jacobiOrthogPoly K (lam - 1 / 2) (lam - 1 / 2) n := by
  let c : ℕ → K := fun k ↦
    Ring.choose ((k : K) + 2 * lam - 1) k / Ring.choose ((k : K) + lam - 1 / 2) k
  have h2' (m : ℕ) : (m : K) + 2 * lam + 1 ≠ 0 := by convert h2 m using 1; ring
  have h3' (m : ℕ) : 2 * (m : K) + 2 * lam + 3 ≠ 0 := by convert h3 (m + 1) using 1; push_cast; ring
  refine eq_C_mul_jacobi_of_rec (gegenbauerOrthogPoly K lam) c
    (fun k ↦ 2 * ((k : K) + 2 * lam) / (2 * (k : K) + 2 * lam + 1))
    (fun k ↦ 2 * ((k : K) + 1 + lam) / ((k : K) + 2))
    (fun k ↦ ((k : K) + 2 * lam) / ((k : K) + 2)) rfl (by simp [c]) ?_ (fun k ↦ by
      simp only [c, show ((k + 1 : ℕ) : K) + 2 * lam - 1 = 2 * lam - 1 + ((k + 1 : ℕ) : K) by ring,
        show ((k + 1 : ℕ) : K) + lam - 1 / 2 = lam - 1 / 2 + ((k + 1 : ℕ) : K) by ring,
        choose_add_nat_succ_div (2 * lam - 1) k, choose_add_nat_succ_div (lam - 1 / 2) k,
        show 2 * lam - 1 + (k : K) = (k : K) + 2 * lam - 1 by ring,
        show lam - 1 / 2 + (k : K) = (k : K) + lam - 1 / 2 by ring]
      field_simp [nat_add_one_ne0 k, h3 k]; ring)
    (gegenbauerOrthogPoly_add_two K lam) h1 h2
    (fun m ↦ by
      push_cast; rw [show (m : K) + 2 * (lam - 1 / 2) + 2 = (m : K) + 2 * lam + 1 by ring,
        show 2 * ((m : K) + 1) + 2 * lam + 1 = 2 * (m : K) + 2 * lam + 3 by ring,
        div_mul_div_comm, div_eq_div_iff
          (mul_ne_zero (h3' m) (mul_ne_zero (nat_add_two_ne0 m) (h2' m))) (nat_add_two_ne0 m)]
      ring)
    (fun m ↦ by
      push_cast; rw [show (m : K) + 2 * (lam - 1 / 2) + 2 = (m : K) + 2 * lam + 1 by ring,
        show 2 * ((m : K) + 1) + 2 * lam + 1 = 2 * (m : K) + 2 * lam + 3 by ring,
        div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero
          (mul_ne_zero (h3' m) (h3 m)) (mul_ne_zero (nat_add_two_ne0 m) (h2' m)))
          (nat_add_two_ne0 m)]
      ring) n
  simp only [gegenbauerOrthogPoly_one, jacobiOrthogPoly_one, sub_self, zero_div, map_zero,
    add_zero, ← mul_assoc, ← map_mul, c, Nat.cast_one, Ring.choose_one_right]; congr 2
  rw [show (1 : K) + 2 * lam - 1 = 2 * lam by ring,
    show (1 : K) + lam - 1 / 2 = lam + 1 / 2 by ring,
    show (lam - 1 / 2 + (lam - 1 / 2) + 2) / 2 = lam + 1 / 2 by ring]
  exact (div_mul_cancel₀ (2 * lam) (show lam + 1 / 2 ≠ 0 by convert h1 0 using 1; simp; ring)).symm
end SymJacobi
/-- Gegenbauer reduction from symmetric Jacobi polynomials. -/
theorem gegenbauerOrthogPoly_eq_C_mul_jacobiOrthogPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    gegenbauerOrthogPoly ℝ lam n =
      C (Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n) *
        jacobiOrthogPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n :=
  gegenbauer_eq_C_mul_jacobi lam
    (fun _ ↦ by linarith) (fun _ ↦ by linarith) (fun _ ↦ by linarith) n
/-- Gegenbauer derivative shift formula for `lam > 0`. -/
theorem derivative_gegenbauerOrthogPoly_succ {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauerOrthogPoly ℝ lam (n + 1)).derivative =
      C (2 * lam) * gegenbauerOrthogPoly ℝ (lam + 1) n := by
  rw [gegenbauerOrthogPoly_eq_C_mul_jacobiOrthogPoly hlam (n + 1),
    gegenbauerOrthogPoly_eq_C_mul_jacobiOrthogPoly (by linarith : 0 < lam + 1) n, derivative_C_mul,
    derivative_jacobiOrthogPoly_succ, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    show lam - 1 / 2 + 1 = lam + 1 - 1 / 2 by ring]; congr 2
  have h1 : Ring.choose ((n : ℝ) + 2 * lam + 1) n =
      ((n : ℝ) + 2 * lam + 1) / (2 * lam + 1) * Ring.choose ((n : ℝ) + 2 * lam) n := by
    have ha := mul_choose_succ ((n : ℝ) + 2 * lam + 1) n
    have hb := mul_choose_add_one_succ ((n : ℝ) + 2 * lam) n
    rw [show (n : ℝ) + 2 * lam + 1 - (n : ℝ) = 2 * lam + 1 by ring] at ha
    rw [div_mul_eq_mul_div, eq_div_iff (by linarith : 2 * lam + 1 ≠ 0), mul_comm]
    exact ha.symm.trans hb
  have hp : Ring.choose ((n : ℝ) + lam + 1 / 2) n ≠ 0 :=
    (by convert ring_choose_add_sub_one_pos (r := lam + 3 / 2) (by linarith) n using 2; ring :
      0 < Ring.choose ((n : ℝ) + lam + 1 / 2) n).ne'
  rw [show ((n + 1 : ℕ) : ℝ) + 2 * lam - 1 = (n : ℝ) + 2 * lam by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) + lam - 1 / 2 = (n : ℝ) + lam + 1 / 2 by push_cast; ring,
    show (n : ℝ) + 2 * (lam + 1) - 1 = (n : ℝ) + 2 * lam + 1 by ring,
    show (n : ℝ) + (lam + 1) - 1 / 2 = (n : ℝ) + lam + 1 / 2 by ring,
    choose_succ_div ((n : ℝ) + 2 * lam) n, choose_succ_div ((n : ℝ) + lam + 1 / 2) n, h1,
    show (n : ℝ) + 2 * lam - (n : ℝ) = 2 * lam by ring,
    show (n : ℝ) + lam + 1 / 2 - (n : ℝ) = lam + 1 / 2 by ring]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show lam + 1 / 2 ≠ 0 by linarith,
    show 2 * lam + 1 ≠ 0 by linarith, hp]; ring
/-- Legendre reduction $P_n^{(0,0)} = P_n$. -/
theorem jacobiOrthogPoly_zero_zero_eq_legendre (n : ℕ) :
    jacobiOrthogPoly ℝ 0 0 n = legendreOrthogPoly n := by
  rw [legendreOrthogPoly_def, legendre_def, jacobiOrthogPoly_eq_sum_sub_one,
    show shiftedLegendre n = ∑ j ∈ range (n + 1), C ((shiftedLegendre n).coeff j) * X ^ j by
      simpa [natDegree_shiftedLegendre] using as_sum_range_C_mul_X_pow (shiftedLegendre n),
    Polynomial.map_sum, Polynomial.sum_comp]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj); rw [coeff_shiftedLegendre]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_natCast, map_X, mul_comp, pow_comp, neg_comp, one_comp, natCast_comp, X_comp,
    eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, zero_add,
    add_zero, show (n : ℝ) + (j : ℝ) = ((n + j : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast,
    Nat.choose_symm hjn]
  rw [show (n + j).choose n = (n + j).choose j by
      rw [← Nat.choose_symm (by omega : n ≤ n + j), Nat.add_sub_cancel_left],
    show C ((n.choose j : ℝ) * ((n + j).choose j : ℝ)) =
      (n.choose j : ℝ[X]) * ((n + j).choose j : ℝ[X]) by simp,
    show (C (2 : ℝ)⁻¹ * (X - 1)) ^ j = (-1 : ℝ[X]) ^ j * (C (1 / 2 : ℝ) * (1 - X)) ^ j by
      rw [← mul_pow]; congr 1; simp only [one_div]; ring]; ring
/-- Legendre `L²((-1, 1))` orthogonality and norm `2 / (2n + 1)` derived from Jacobi. -/
theorem integral_legendreOrthogPoly_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendreOrthogPoly m).eval x * (legendreOrthogPoly n).eval x =
      if m = n then 2 / (2 * (n : ℝ) + 1) else 0 := by
  split_ifs with hmn
  · subst hmn
    have h := integral_jacobiOrthogPoly_sq (α := 0) (β := 0) (by norm_num) (by norm_num) m
      (Or.inr (by norm_num))
    simp only [Real.rpow_zero, one_mul, jacobiOrthogPoly_zero_zero_eq_legendre, sq, add_zero,
      zero_add, Real.rpow_one, Real.Gamma_nat_eq_factorial] at h
    rw [h]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  · simpa [jacobiOrthogPoly_zero_zero_eq_legendre] using
      integral_jacobiOrthogPoly_mul_eq_zero (α := 0) (β := 0) (by norm_num) (by norm_num) hmn
/-- Chebyshev I reduction from Jacobi polynomials `α = β = -1/2`. -/
theorem chebyshevTOrthogPoly_eq_C_mul_jacobiOrthogPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    chebyshevTOrthogPoly K n =
      C (Ring.choose (-(1 / 2 : K) + n) n)⁻¹ * jacobiOrthogPoly K (-(1 / 2)) (-(1 / 2)) n := by
  have hne (k : ℕ) : Ring.choose (-(1 / 2 : K) + k) k ≠ 0 := by
    convert choose_half_ne_zero (K := K) 0 k using 2; simp [sub_eq_add_neg, add_comm]
  have h21 (k : ℕ) : 2 * (k : K) + 1 ≠ 0 := by exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  have h23 (k : ℕ) : 2 * (k : K) + 3 ≠ 0 := by exact_mod_cast (show 2 * k + 3 ≠ 0 by omega)
  let c : ℕ → K := fun k ↦ (Ring.choose (-(1 / 2 : K) + k) k)⁻¹
  refine eq_C_mul_jacobi_of_rec (chebyshevTOrthogPoly K) c
    (fun k ↦ 2 * ((k : K) + 1) / (2 * (k : K) + 1)) (fun _ ↦ 2) (fun _ ↦ 1)
    (chebyshevTOrthogPoly_zero K) (by simp [c]) ?_ (fun k ↦ by
      simp only [c, choose_add_nat_succ_div (-(1 / 2 : K)) k]
      have hk1 : -(1 / 2 : K) + (k : K) + 1 ≠ 0 := by
        convert nat_cast_add_half_ne_zero (K := K) k using 1; ring
      rw [mul_inv, inv_div]; congr 1; rw [div_eq_div_iff hk1 (h21 k)]; ring)
    (fun m ↦ by simpa only [map_ofNat, map_one, one_mul] using chebyshevTOrthogPoly_add_two K m)
    (fun m ↦ by convert nat_cast_add_half_ne_zero (K := K) m using 1; ring)
    (fun m ↦ by convert nat_add_one_ne0 (K := K) m using 1; ring)
    (fun m ↦ by
      push_cast; rw [show (m : K) + 2 * -(1 / 2 : K) + 2 = (m : K) + 1 by ring,
        show 2 * ((m : K) + 1) + 1 = 2 * (m : K) + 3 by ring, div_mul_div_comm,
        div_eq_iff (mul_ne_zero (h23 m) (mul_ne_zero (nat_add_two_ne0 m) (nat_add_one_ne0 m)))]
      ring)
    (fun m ↦ by
      push_cast; rw [show (m : K) + 2 * -(1 / 2 : K) + 2 = (m : K) + 1 by ring,
        show 2 * ((m : K) + 1) + 1 = 2 * (m : K) + 3 by ring, div_mul_div_comm, div_mul_div_comm,
        div_eq_iff (mul_ne_zero (mul_ne_zero (h23 m) (h21 m))
          (mul_ne_zero (nat_add_two_ne0 m) (nat_add_one_ne0 m)))]
      ring) n
  simp only [c, chebyshevTOrthogPoly_one, jacobiOrthogPoly_one, Nat.cast_one,
    Ring.choose_one_right, sub_self, zero_div, map_zero, add_zero, ← mul_assoc, ← map_mul]
  rw [show (-(1 / 2 : K) + 1)⁻¹ * ((-(1 / 2) + -(1 / 2) + 2) / 2) = 1 by
    apply mul_left_cancel₀ (by simpa using hne 1); ring, map_one, one_mul]
/-- Chebyshev I `L²((-1, 1), (1 - x^2)^{-1/2})` orthogonality and norm. -/
theorem integral_inv_sqrt_one_sub_sq_mul_chebyshevT_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Real.sqrt (1 - x ^ 2))⁻¹ * (chebyshevTOrthogPoly ℝ m).eval x *
      (chebyshevTOrthogPoly ℝ n).eval x =
      if m = n then (if n = 0 then Real.pi else Real.pi / 2) else 0 := by
  trans ∫ x, (Chebyshev.T ℝ (m : ℤ)).eval x * (Chebyshev.T ℝ (n : ℤ)).eval x ∂Chebyshev.measureT
  · rw [Chebyshev.integral_measureT]; exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [chebyshevTOrthogPoly_def, Real.sqrt_inv]; ring
  · split_ifs with hmn hn0
    · subst hmn hn0; simpa using Chebyshev.integral_eval_T_real_mul_self_measureT_zero
    · subst hmn; exact Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hn0
    · exact Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hmn
/-- Chebyshev II reduction from Jacobi polynomials `α = β = 1/2`. -/
theorem chebyshevUOrthogPoly_eq_C_mul_jacobiOrthogPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    chebyshevUOrthogPoly K n = C (((n : K) + 1) * (Ring.choose ((n : K) + 1 / 2) n)⁻¹) *
      jacobiOrthogPoly K (1 / 2) (1 / 2) n := by
  have hUeq : ∀ k, chebyshevUOrthogPoly K k = gegenbauerOrthogPoly K 1 k := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih => match k with
      | 0 => simp | 1 => simp [map_ofNat]
      | m + 2 =>
        rw [chebyshevUOrthogPoly_add_two, gegenbauerOrthogPoly_add_two, ih (m + 1) (by omega),
          ih m (by omega), show (m : K) + 1 + 1 = (m : K) + 2 by ring,
          show (m : K) + 2 * (1 : K) = (m : K) + 2 by ring,
          mul_div_cancel_right₀ (2 : K) (nat_add_two_ne0 m), div_self (nat_add_two_ne0 m)]
        simp [map_ofNat]
  rw [hUeq n, gegenbauer_eq_C_mul_jacobi (1 : K)
      (fun m ↦ by convert nat_cast_add_half_ne_zero (K := K) (m + 1) using 1; push_cast; ring)
      (fun m ↦ by
        convert (by exact_mod_cast (show m + 3 ≠ 0 by omega) : ((m + 3 : ℕ) : K) ≠ 0) using 1
        push_cast; ring)
      (fun m ↦ by
        convert (by exact_mod_cast (show 2 * m + 3 ≠ 0 by omega) : ((2 * m + 3 : ℕ) : K) ≠ 0)
          using 1; push_cast; ring) n,
    show (n : K) + 2 * (1 : K) - 1 = ((n + 1 : ℕ) : K) by push_cast; ring, Ring.choose_natCast,
    Nat.choose_succ_self_right, show (1 : K) - 1 / 2 = 1 / 2 by norm_num,
    show (n : K) + (1 : K) - 1 / 2 = (n : K) + 1 / 2 by ring, div_eq_mul_inv]; push_cast; rfl
/-- Chebyshev II `L²((-1, 1), √(1 - x²))` orthogonality and exact norm `π / 2`. -/
theorem integral_sqrt_one_sub_sq_mul_chebyshevU_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * (chebyshevUOrthogPoly ℝ m).eval x *
      (chebyshevUOrthogPoly ℝ n).eval x = if m = n then Real.pi / 2 else 0 := by
  trans ∫ x, ((1 - x ^ 2) * (Chebyshev.U ℝ m).eval x * (Chebyshev.U ℝ n).eval x) ∂Chebyshev.measureT
  · rw [Chebyshev.integral_measureT]; refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    simp only [chebyshevUOrthogPoly_def, Real.sqrt_inv]; by_cases h0 : 1 - x ^ 2 = 0
    · simp [h0]
    · have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      field_simp [Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hnn (Ne.symm h0))]; rw [Real.sq_sqrt hnn]
  have htrig (θ : ℝ) : (1 - Real.cos θ ^ 2) * (Chebyshev.U ℝ m).eval (Real.cos θ) *
      (Chebyshev.U ℝ n).eval (Real.cos θ) = ((Chebyshev.T ℝ ((m : ℤ) - n)).eval (Real.cos θ) -
        (Chebyshev.T ℝ ((m : ℤ) + n + 2)).eval (Real.cos θ)) / 2 := by
    have hsin2 : 1 - Real.cos θ ^ 2 = Real.sin θ * Real.sin θ := by
      rw [← Real.sin_sq_add_cos_sq θ]; ring
    have hm := Chebyshev.U_real_cos θ m; have hn := Chebyshev.U_real_cos θ n
    have hprod : 2 * Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) =
        Real.cos (((m : ℝ) - n) * θ) - Real.cos (((m : ℝ) + n + 2) * θ) := by
      rw [show ((m : ℝ) - n) * θ = ((m : ℝ) + 1) * θ - ((n : ℝ) + 1) * θ by ring,
        show ((m : ℝ) + n + 2) * θ = ((m : ℝ) + 1) * θ + ((n : ℝ) + 1) * θ by ring,
        Real.cos_sub, Real.cos_add]; ring
    rw [Chebyshev.T_real_cos, Chebyshev.T_real_cos]; push_cast at hm hn ⊢
    linear_combination ((Chebyshev.U ℝ m).eval (Real.cos θ) * (Chebyshev.U ℝ n).eval (Real.cos θ)) *
      hsin2 + Real.sin (((n : ℝ) + 1) * θ) * hm +
      ((Chebyshev.U ℝ m).eval (Real.cos θ) * Real.sin θ) * hn + (1 / 2 : ℝ) * hprod
  rw [Chebyshev.integral_measureT_eq_integral_cos]; simp_rw [htrig]
  rw [← Chebyshev.integral_measureT_eq_integral_cos (f := fun x ↦
      ((Chebyshev.T ℝ ((m : ℤ) - n)).eval x - (Chebyshev.T ℝ ((m : ℤ) + n + 2)).eval x) / 2),
    integral_div, integral_sub (Chebyshev.integrable_measureT (by fun_prop))
      (Chebyshev.integrable_measureT (by fun_prop)),
    Chebyshev.integral_eval_T_real_measureT_of_ne_zero (n := (m : ℤ) + n + 2)
      (by exact_mod_cast (show m + n + 2 ≠ 0 by omega)), sub_zero]
  split_ifs with hmn
  · subst hmn; rw [sub_self, Chebyshev.integral_eval_T_real_measureT_zero]
  · rw [Chebyshev.integral_eval_T_real_measureT_of_ne_zero (n := (m : ℤ) - n)
      (fun h ↦ hmn (by exact_mod_cast sub_eq_zero.mp h)), zero_div]
/-! ### 4. Generalized Laguerre: Rodrigues, Sturm--Liouville, Norms, and Generating Function -/
/-- Iterated derivative shift for generalized Laguerre polynomials. -/
theorem iterate_derivative_laguerreOrthogPoly (K : Type*) [Field K] [CharZero K] (α : K)
    {k n : ℕ} (hk : k ≤ n) : Polynomial.derivative^[k] (laguerreOrthogPoly K α n) =
      C ((-1 : K) ^ k) * laguerreOrthogPoly K (α + k) (n - k) := by
  induction k generalizing α n with | zero => simp | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + (k + 1) = (m + k) + 1 by omega, Function.iterate_succ_apply,
      laguerreOrthogPoly_def, Polynomial.derivative_genLaguerre_succ, ← laguerreOrthogPoly_def,
      ← neg_one_mul, ← C_1, ← C_neg, iterate_derivative_C_mul, ih (α + 1) (by omega), ← mul_assoc,
      ← map_mul, pow_succ', show α + 1 + (k : K) = α + ((k + 1 : ℕ) : K) by push_cast; ring,
      show m + k - k = m + k + 1 - (k + 1) by omega]
/-- Expanded algebraic Sturm--Liouville ODE for generalized Laguerre polynomials. -/
theorem laguerreOrthogPoly_ode (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) :
    X * (laguerreOrthogPoly K α n).derivative.derivative +
      (C (α + 1) - X) * (laguerreOrthogPoly K α n).derivative +
      C (n : K) * laguerreOrthogPoly K α n = 0 := Polynomial.genLaguerre_ode K α n
/-- Rodrigues' differentiation formula for generalized Laguerre polynomials on `(0, ∞)`. -/
theorem laguerreOrthogPoly_rodrigues (n : ℕ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ (α + n) * Real.exp (-t)) x =
      (n.factorial : ℝ) * x ^ α * Real.exp (-x) * (laguerreOrthogPoly ℝ α n).eval x := by
  rw [show iteratedDeriv n (fun t : ℝ ↦ t ^ (α + n) * Real.exp (-t)) x = ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * iteratedDeriv k (fun t : ℝ ↦ t ^ (α + n)) x *
        iteratedDeriv (n - k) (fun t : ℝ ↦ Real.exp (-t)) x by
      simpa [Pi.mul_def, Function.comp_def] using iteratedDeriv_mul (n := n)
        (Real.contDiffAt_rpow_const_of_ne hx.ne') (Real.contDiff_exp.comp contDiff_neg).contDiffAt,
    laguerreOrthogPoly_def, genLaguerre_def, eval_finset_sum_eq, mul_sum, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hcomb : (n.choose (n - k) : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) =
      n.factorial := by
    rw [Nat.choose_symm hkn,
      mul_right_comm]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [iteratedDeriv_rpow_const (α + n) (n - k) hx, Nat.sub_sub_self hkn,
    show iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t)) x = (-1 : ℝ) ^ k * Real.exp (-x) by
      simpa [neg_one_mul] using congrFun (iteratedDeriv_exp_const_mul k (-1 : ℝ)) x,
    show x ^ (α + (n : ℝ) - ((n - k : ℕ) : ℝ)) = x ^ α * x ^ k by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx, Nat.cast_sub hkn]; congr 1; ring]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; rw [← hcomb]; ring
/-- Solved Rodrigues formula for generalized Laguerre polynomials on `(0, ∞)`. -/
theorem laguerreOrthogPoly_eq_rodrigues (n : ℕ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    (laguerreOrthogPoly ℝ α n).eval x = x ^ (-α) * Real.exp x / (n.factorial : ℝ) *
      iteratedDeriv n (fun t : ℝ ↦ t ^ (α + n) * Real.exp (-t)) x := by
  rw [laguerreOrthogPoly_rodrigues n α hx]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  have hxp : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hex : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -(laguerreOrthogPoly ℝ α n).eval x * (Real.exp x * Real.exp (-x) * hxp + hex)
/-- Self-adjoint Sturm--Liouville divergence-form ODE for Laguerre polynomials on `(0, ∞)`. -/
theorem laguerreOrthogPoly_sturmLiouville_div (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ t ^ (α + 1) * Real.exp (-t) *
      (laguerreOrthogPoly ℝ α n).derivative.eval t) x +
      (n : ℝ) * x ^ α * Real.exp (-x) * (laguerreOrthogPoly ℝ α n).eval x = 0 := by
  have hd := (((by simpa [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hx.ne') :
      HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * x ^ α) x).mul
    (by simpa using (hasDerivAt_id x).neg.exp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x)).mul
    (Polynomial.hasDerivAt (laguerreOrthogPoly ℝ α n).derivative x)).deriv
  simp only [Pi.mul_def] at hd; rw [hd, Real.rpow_add_one hx.ne' α]
  have hode := congrArg (eval x) (laguerreOrthogPoly_ode ℝ α n)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hode
  linear_combination (x ^ α * Real.exp (-x)) * hode
/-- Weighted `L²((0, ∞), x^α e^{-x})` orthogonality and exact Gamma norm for Laguerre. -/
theorem integral_laguerreOrthogPoly_mul {α : ℝ} (hα : -1 < α) (k n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), (laguerreOrthogPoly ℝ α k).eval x *
      (laguerreOrthogPoly ℝ α n).eval x * (x ^ α * Real.exp (-x)) =
      if k = n then Real.Gamma (α + n + 1) / (n.factorial : ℝ) else 0 :=
  Polynomial.integral_genLaguerre_mul hα k n
private lemma norm_ring_choose_add_le (α : ℂ) (M k m : ℕ) (hM : ‖α‖ ≤ (M : ℝ)) :
    ‖Ring.choose (α + (k : ℂ) + (m : ℂ)) m‖ ≤ ((M + k + m).choose m : ℝ) := by
  induction m with | zero => simp | succ m ih =>
    have hrel := mul_choose_add_one_succ (α + (k : ℂ) + (m : ℂ)) m
    rw [show α + (k : ℂ) + (m : ℂ) + 1 = α + (k : ℂ) + ((m + 1 : ℕ) : ℂ) by push_cast; ring,
      show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring] at hrel
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
    conv_lhs => rw [← Complex.norm_natCast, ← norm_mul, hrel, norm_mul]
    rw [show ((m + 1 : ℕ) : ℝ) * ((M + k + (m + 1)).choose (m + 1) : ℝ) =
        ((M + k + (m + 1) : ℕ) : ℝ) * ((M + k + m).choose m : ℝ) by exact_mod_cast
          (by simpa [Nat.add_assoc, Nat.mul_comm] using
            (Nat.add_one_mul_choose_eq (M + k + m) m).symm : (m + 1) *
              (M + k + (m + 1)).choose (m + 1) = (M + k + (m + 1)) * (M + k + m).choose m)]
    refine mul_le_mul ?_ ih (norm_nonneg _) (by positivity)
    rw [show α + (k : ℂ) + ((m + 1 : ℕ) : ℂ) = α + (((k + (m + 1) : ℕ) : ℂ)) by push_cast; ring]
    exact (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; push_cast; linarith)
private lemma hasSum_one_sub_cpow_neg_add (β : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ ↦ Ring.choose (β + (m : ℂ)) m * t ^ m) ((1 - t) ^ (-(β + 1))) := by
  have hsum := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (β + 1)).hasSum
    (by rwa [Metric.mem_eball, ← ENNReal.ofReal_one, edist_lt_ofReal, dist_zero_right])
  rw [zero_add] at hsum; rw [Complex.cpow_neg, ← one_div]
  exact hsum.congr_fun fun m ↦ by
    simp [FormalMultilinearSeries.ofScalars, show β + 1 + (m : ℂ) - 1 = β + (m : ℂ) by ring,
      mul_comm]
/-- Complex generating function (`HasSum` form) for generalized Laguerre on `‖t‖ < 1`. -/
theorem hasSum_laguerreOrthogPoly_generating_function_complex (α x : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (laguerreOrthogPoly ℂ α n).eval x * t ^ n)
      ((1 - t) ^ (-(α + 1)) * Complex.exp (-x * t / (1 - t))) := by
  let a : ℕ × ℕ → ℂ := fun p ↦ (-x) ^ p.1 / (p.1.factorial : ℂ) *
    Ring.choose (α + (p.1 : ℂ) + (p.2 : ℂ)) p.2 * t ^ (p.1 + p.2)
  have h1t_ne : 1 - t ≠ 0 := fun h ↦ by
    rw [show t = 1 from (sub_eq_zero.mp h).symm, norm_one] at ht; exact lt_irrefl 1 ht
  let M : ℕ := Nat.ceil ‖α‖; let b : ℕ × ℕ → ℝ := fun p ↦
    ‖x‖ ^ p.1 / (p.1.factorial : ℝ) * ((M + p.1 + p.2).choose p.2 : ℝ) * ‖t‖ ^ (p.1 + p.2)
  have hb_row (k : ℕ) : HasSum (fun m : ℕ ↦ b (k, m))
      ((1 - ‖t‖)⁻¹ ^ (M + 1) * ((‖x‖ * ‖t‖ / (1 - ‖t‖)) ^ k / (k.factorial : ℝ))) := by
    convert ((hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (M + k)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg t)] using ht : ‖(‖t‖ : ℝ)‖ < 1)
      ).mul_left (‖x‖ ^ k / (k.factorial : ℝ) * ‖t‖ ^ k)).congr_fun (g := fun m ↦ b (k, m))
      fun m ↦ by simp only [b, show (m + (M + k)).choose (M + k) = (M + k + m).choose m by
        rw [show m + (M + k) = M + k + m by omega, Nat.choose_symm_add], pow_add]; ring using 1
    rw [show M + k + 1 = (M + 1) + k by omega, pow_add, inv_pow, div_pow, mul_pow]
    field_simp [(sub_pos.mpr ht).ne']; rw [pow_add, pow_succ]; ring
  have ha_summ : Summable a := Summable.of_norm_bounded
    ((summable_prod_of_nonneg fun p ↦ by positivity).mpr ⟨fun k ↦ (hb_row k).summable, by
      simpa only [fun k ↦ (hb_row k).tsum_eq] using
        (Real.summable_pow_div_factorial (‖x‖ * ‖t‖ / (1 - ‖t‖))).mul_left ((1 - ‖t‖)⁻¹ ^ (M + 1))⟩)
    fun p ↦ by
      simp only [a, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_ring_choose_add_le α M p.1 p.2 (Nat.le_ceil ‖α‖)) (by positivity)) (by positivity)
  have hrow (k : ℕ) : HasSum (fun m : ℕ ↦ a (k, m))
      ((1 - t) ^ (-(α + 1)) * ((-x * t / (1 - t)) ^ k / (k.factorial : ℂ))) := by
    convert ((hasSum_one_sub_cpow_neg_add (α + (k : ℂ)) ht).mul_left
      ((-x) ^ k / (k.factorial : ℂ) * t ^ k)).congr_fun (g := fun m ↦ a (k, m)) fun m ↦ by
        simp only [a, pow_add]; ring using 1
    rw [show (1 - t) ^ (-(α + (k : ℂ) + 1)) = (1 - t) ^ (-(α + 1)) * ((1 - t) ^ k)⁻¹ by
      rw [show -(α + (k : ℂ) + 1) = -(α + 1) + -(k : ℂ) by ring, Complex.cpow_add _ _ h1t_ne,
        Complex.cpow_neg (1 - t) (k : ℂ), Complex.cpow_natCast], div_pow, mul_pow]; ring
  have houter : HasSum (fun k : ℕ ↦ ∑' m : ℕ, a (k, m))
      ((1 - t) ^ (-(α + 1)) * Complex.exp (-x * t / (1 - t))) :=
    (((by rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _ :
      HasSum (fun k : ℕ ↦ (-x * t / (1 - t)) ^ k / (k.factorial : ℂ)) _).mul_left
      ((1 - t) ^ (-(α + 1)))).congr_fun fun k ↦ (hrow k).tsum_eq)
  let e : (n : ℕ) × Fin (n + 1) ≃ ℕ × ℕ :=
    { toFun := fun q ↦ (q.2.1, q.1 - q.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
        have h : k + (n - k) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hk)
        exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (· + 1) h)).mpr rfl)
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  refine ((e.hasSum_iff.mpr (houter.tsum_eq ▸ ha_summ.tsum_prod ▸ ha_summ.hasSum)).sigma
    fun _ ↦ hasSum_fintype _).congr_fun fun n ↦ ?_
  symm; change (∑ k : Fin (n + 1), a (k.1, n - k.1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ a (k, n - k)), laguerreOrthogPoly_def, genLaguerre_def,
    eval_finset_sum_eq, sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
  have hadd : k + (n - k) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hk))
  simp only [a, hadd, show α + (k : ℂ) + ((n - k : ℕ) : ℂ) = α + (n : ℂ) by
    rw [add_assoc, ← Nat.cast_add, hadd], eval_mul, eval_C, eval_pow, eval_X]
  rw [show (-x) ^ k = (-1 : ℂ) ^ k * x ^ k by rw [← mul_pow, neg_one_mul]]; ring
/-- Real generating function (`HasSum` form) for generalized Laguerre on `|t| < 1`. -/
theorem hasSum_laguerreOrthogPoly_generating_function (α x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (laguerreOrthogPoly ℝ α n).eval x * t ^ n)
      ((1 - t) ^ (-(α + 1)) * Real.exp (-x * t / (1 - t))) := by
  convert Complex.reCLM.hasSum (hasSum_laguerreOrthogPoly_generating_function_complex
    (α : ℂ) (x : ℂ) (by simpa [Complex.norm_real] using ht : ‖(t : ℂ)‖ < 1)) using 1
  · ext n; rw [show (laguerreOrthogPoly ℂ (α : ℂ) n).eval (x : ℂ) =
        (((laguerreOrthogPoly ℝ α n).eval x : ℝ) : ℂ) by
      rw [laguerreOrthogPoly_def, laguerreOrthogPoly_def,
        show (α : ℂ) = Complex.ofRealHom α from rfl, ← map_genLaguerre Complex.ofRealHom α n,
        eval_map, show (x : ℂ) = Complex.ofRealHom x from rfl, eval₂_at_apply]; rfl,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
  · rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      show -((α : ℂ) + 1) = ((-(α + 1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith [(abs_lt.mp ht).2]),
      show -(x : ℂ) * (t : ℂ) / ((1 - t : ℝ) : ℂ) = ((-x * t / (1 - t) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_mul]; rfl
/-! ### 5. Physicists' and Probabilists' Hermite Polynomials -/
/-- Scaling equivalence $H_n(x) = (\sqrt{2})^n He_n(\sqrt{2} x)$ over `ℝ`. -/
theorem aeval_physicistHermitePoly_eq_sqrt_two_pow_mul_probabilist (n : ℕ) (x : ℝ) :
    aeval x (physicistHermitePoly n) = (Real.sqrt 2) ^ n *
      aeval (Real.sqrt 2 * x) (probabilistHermitePoly n) :=
  PaperLib.Polynomial.aeval_physicistsHermite_eq_hermite_real n x
/-- Inverse scaling equivalence $He_n(x) = 2^{-n/2} H_n(x / \sqrt{2})$ over `ℝ`. -/
theorem aeval_probabilistHermitePoly_eq_physicist (n : ℕ) (x : ℝ) :
    aeval x (probabilistHermitePoly n) = (Real.sqrt 2)⁻¹ ^ n *
      aeval (x / Real.sqrt 2) (physicistHermitePoly n) :=
  PaperLib.Polynomial.aeval_hermite_eq_physicistsHermite_real n x
/-- Rodrigues' formula for probabilists' Hermite polynomials. -/
theorem probabilistHermitePoly_rodrigues (n : ℕ) (x : ℝ) : aeval x (probabilistHermitePoly n) =
    (-1 : ℝ) ^ n * Real.exp (x ^ 2 / 2) *
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) x := by
  rw [probabilistHermitePoly_def, iteratedDeriv_eq_iterate, hermite_eq_deriv_gaussian']; ring
/-- Rodrigues' formula for physicists' Hermite polynomials. -/
theorem physicistHermitePoly_rodrigues (n : ℕ) (x : ℝ) : aeval x (physicistHermitePoly n) =
    (-1 : ℝ) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x :=
  Real.physicistsHermite_eq_rodrigues n x
/-- Expanded algebraic ODE for physicists' Hermite polynomials. -/
theorem physicistHermitePoly_ode (n : ℕ) : derivative^[2] (physicistHermitePoly n) -
    2 * X * derivative (physicistHermitePoly n) + (2 * n : ℤ) • physicistHermitePoly n = 0 :=
  PaperLib.Polynomial.physicistsHermite_ode n
/-- Expanded algebraic ODE for probabilists' Hermite polynomials. -/
theorem probabilistHermitePoly_ode (n : ℕ) : derivative^[2] (probabilistHermitePoly n) -
    X * derivative (probabilistHermitePoly n) + n • probabilistHermitePoly n = 0 := by
  cases n with | zero => simp [probabilistHermitePoly_zero] | succ k =>
    have h1 : (probabilistHermitePoly (k + 1)).derivative = (k + 1) • probabilistHermitePoly k :=
      Polynomial.derivative_hermite_succ k
    rw [show derivative^[2] (probabilistHermitePoly (k + 1)) =
      (k + 1) • derivative (probabilistHermitePoly k) by simp [Function.iterate_succ_apply', h1],
        h1]
    simp only [probabilistHermitePoly_def, Polynomial.hermite_succ, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]; ring
private lemma hasDerivAt_aeval_int (p : ℤ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ aeval t p) (aeval x (derivative p)) x := by
  simpa [aeval_def, eval_map, derivative_map] using
    Polynomial.hasDerivAt (p.map (Int.castRingHom ℝ)) x
/-- Self-adjoint Sturm--Liouville divergence-form ODE for physicists' Hermite polynomials. -/
theorem physicistHermitePoly_sturmLiouville_div (n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (-t ^ 2) * aeval t (derivative (physicistHermitePoly n))) x +
      2 * (n : ℝ) * Real.exp (-x ^ 2) * aeval x (physicistHermitePoly n) = 0 := by
  have hd := ((by simpa [mul_comm] using (by convert (hasDerivAt_pow 2 x).neg using 1; ring :
      HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * x) x).exp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) ((-2 * x) * Real.exp (-x ^ 2)) x).mul
    (hasDerivAt_aeval_int (physicistHermitePoly n).derivative x)).deriv
  have hode := PaperLib.Polynomial.aeval_physicistsHermite_ode (R := ℝ) n x
  simp only [Pi.mul_def] at hd
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hode
  rw [hd, physicistHermitePoly_def]; linear_combination Real.exp (-x ^ 2) * hode
/-- Self-adjoint Sturm--Liouville divergence-form ODE for probabilists' Hermite polynomials. -/
theorem probabilistHermitePoly_sturmLiouville_div (n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) *
      aeval t (derivative (probabilistHermitePoly n))) x +
      (n : ℝ) * Real.exp (-(x ^ 2 / 2)) * aeval x (probabilistHermitePoly n) = 0 := by
  have hd := ((by simpa [mul_comm] using
      (by convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring :
        HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x).exp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) ((-x) * Real.exp (-(x ^ 2 / 2))) x).mul
    (hasDerivAt_aeval_int (probabilistHermitePoly n).derivative x)).deriv
  simp only [Pi.mul_def] at hd; rw [hd]
  have hode0 := congrArg (aeval x) (probabilistHermitePoly_ode n)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, map_add, map_sub, map_mul,
    aeval_X, map_zero, nsmul_eq_mul, map_natCast] at hode0
  linear_combination Real.exp (-(x ^ 2 / 2)) * hode0
/-- `L²(ℝ, e^{-x²})` orthogonality and squared norm `√π * 2^n * n!` for physicists' Hermite. -/
theorem integral_physicistHermitePoly_mul_exp_neg_sq (m n : ℕ) :
    ∫ x : ℝ, aeval x (physicistHermitePoly m) * aeval x (physicistHermitePoly n) *
      Real.exp (-x ^ 2) =
      if m = n then Real.sqrt Real.pi * (2 : ℝ) ^ n * (n.factorial : ℝ) else 0 := by
  rw [show (fun x : ℝ ↦ aeval x (physicistHermitePoly m) * aeval x (physicistHermitePoly n) *
      Real.exp (-x ^ 2)) = fun x : ℝ ↦ ((Real.sqrt 2) ^ m * (Real.sqrt 2) ^ n) *
      (aeval (Real.sqrt 2 * x) (Polynomial.hermite m) * aeval (Real.sqrt 2 * x)
        (Polynomial.hermite n) * Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2))) by
      ext x; simp only [aeval_physicistHermitePoly_eq_sqrt_two_pow_mul_probabilist,
        probabilistHermitePoly_def, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf,
    integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ ↦
      aeval y (Polynomial.hermite m) * aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)))
      (Real.sqrt 2), TauCeti.integral_hermite_mul_hermite_mul_gaussian m n]
  split_ifs with hmn
  · subst hmn; have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs2), Real.sqrt_mul two_pos.le, ← mul_pow,
      Real.mul_self_sqrt two_pos.le]; field_simp [hs2.ne']
  · simp
/-- `L²(ℝ, e^{-x²/2})` orthogonality and squared norm `√(2π) * n!` for probabilists' Hermite. -/
theorem integral_probabilistHermitePoly_mul_exp_neg_half_sq (m n : ℕ) :
    ∫ x : ℝ, aeval x (probabilistHermitePoly m) * aeval x (probabilistHermitePoly n) *
      Real.exp (-(x ^ 2 / 2)) = if m =
        n then Real.sqrt (2 * Real.pi) * (n.factorial : ℝ) else 0 := by
  rw [probabilistHermitePoly_def, probabilistHermitePoly_def,
    TauCeti.integral_hermite_mul_hermite_mul_gaussian m n]; split_ifs <;> ring
/-- Standard Gaussian `L²(ℝ, N(0, 1))` orthogonality and norm `n!` for probabilists' Hermite. -/
theorem integral_probabilistHermitePoly_mul_gaussianReal (m n : ℕ) :
    ∫ x : ℝ, aeval x (probabilistHermitePoly m) * aeval x (probabilistHermitePoly n)
      ∂(ProbabilityTheory.gaussianReal 0 1) = if m = n then (n.factorial : ℝ) else 0 :=
  TauCeti.integral_hermite_mul_hermite_gaussianReal m n
/-- Complex exponential generating function (`HasSum` form) for physicists' Hermite. -/
theorem hasSum_physicistHermitePoly_generating_function_complex (x t : ℂ) :
    HasSum (fun n : ℕ ↦ aeval x (physicistHermitePoly n) * t ^ n / (n.factorial : ℂ))
      (Complex.exp (2 * x * t - t ^ 2)) := by
  let a : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have ha2 : a ^ 2 = 2 := by
    change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hprob := Polynomial.hasSum_hermite_generating_function (a * x) (a * t)
  rw [show a * x * (a * t) - (a * t) ^ 2 / 2 = 2 * x * t - t ^ 2 by
    linear_combination (x * t - t ^ 2 / 2) * ha2] at hprob
  exact hprob.congr_fun fun n ↦ by
    rw [physicistHermitePoly_def, aeval_physicistsHermite_eq_hermite ha2 n x, mul_pow]; ring
/-- Real exponential generating function (`HasSum` form) for physicists' Hermite. -/
theorem hasSum_physicistHermitePoly_generating_function (x t : ℝ) :
    HasSum (fun n : ℕ ↦ aeval x (physicistHermitePoly n) * t ^ n / (n.factorial : ℝ))
      (Real.exp (2 * x * t - t ^ 2)) := by
  convert Complex.reCLM.hasSum
    (hasSum_physicistHermitePoly_generating_function_complex (x : ℂ) (t : ℂ)) using 1
  · ext n; rw [show aeval (x : ℂ) (physicistHermitePoly n) =
        ((aeval x (physicistHermitePoly n) : ℝ) : ℂ) by
      rw [aeval_def, aeval_def, show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl,
        show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl,
        ← RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]
      exact (hom_eval₂ (physicistHermitePoly n) _ Complex.ofRealHom x).symm,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]
  · rw [show 2 * (x : ℂ) * (t : ℂ) - (t : ℂ) ^ 2 = ((2 * x * t - t ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]
/-! ### 6. Aggregate Headline Theorems -/
/-- Unified Jacobi Rodrigues, algebraic/divergence ODEs, and derivative shift on `(-1, 1)`. -/
theorem jacobiPoly_rodrigues_and_ode (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ((1 - x) ^ α * (1 + x) ^ β * (jacobiOrthogPoly ℝ α β n).eval x =
      (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
        iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x) ∧
    ((1 - X ^ 2) * (jacobiOrthogPoly ℝ α β n).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (jacobiOrthogPoly ℝ α β n).derivative +
      C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * jacobiOrthogPoly ℝ α β n = 0) ∧
    (deriv (fun t : ℝ ↦ (1 - t ^ 2) * ((1 - t) ^ α * (1 + t) ^ β) *
      (jacobiOrthogPoly ℝ α β n).derivative.eval t) x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * ((1 - x) ^ α * (1 + x) ^ β) *
        (jacobiOrthogPoly ℝ α β n).eval x = 0) ∧
    ((jacobiOrthogPoly ℝ α β (n + 1)).derivative =
      C (((n : ℝ) + α + β + 2) / 2) * jacobiOrthogPoly ℝ (α + 1) (β + 1) n) :=
  ⟨jacobiOrthogPoly_rodrigues α β n hx, jacobiOrthogPoly_ode ℝ α β n,
   jacobiOrthogPoly_sturmLiouville_div α β n hx, derivative_jacobiOrthogPoly_succ ℝ α β n⟩
/-- Unified weighted `L²((-1, 1))` orthogonality and norms for Jacobi, Legendre, Chebyshev I/II. -/
theorem jacobiPoly_weightedL2_orthogonality_norm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    (∀ m n : ℕ, m ≠ n → ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
      (jacobiOrthogPoly ℝ α β m).eval x * (jacobiOrthogPoly ℝ α β n).eval x = 0) ∧
    (∀ n : ℕ, n ≠ 0 ∨ α + β + 1 ≠ 0 → ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
      ((jacobiOrthogPoly ℝ α β n).eval x) ^ 2 = 2 ^ (α + β + 1) / (2 * n + α + β + 1) *
        (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
          (Real.Gamma (n + α + β + 1) * (n.factorial : ℝ)))) ∧
    (∀ m n : ℕ, ∫ x in (-1 : ℝ)..1, (legendreOrthogPoly m).eval x * (legendreOrthogPoly n).eval x =
      if m = n then 2 / (2 * (n : ℝ) + 1) else 0) ∧
    (∀ m n : ℕ, ∫ x in (-1 : ℝ)..1, (Real.sqrt (1 - x ^ 2))⁻¹ *
      (chebyshevTOrthogPoly ℝ m).eval x * (chebyshevTOrthogPoly ℝ n).eval x =
      if m = n then (if n = 0 then Real.pi else Real.pi / 2) else 0) ∧
    (∀ m n : ℕ, ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) *
      (chebyshevUOrthogPoly ℝ m).eval x * (chebyshevUOrthogPoly ℝ n).eval x =
      if m = n then Real.pi / 2 else 0) :=
  ⟨fun _ _ hmn ↦ integral_jacobiOrthogPoly_mul_eq_zero hα hβ hmn,
   fun n hn ↦ integral_jacobiOrthogPoly_sq hα hβ n hn, integral_legendreOrthogPoly_mul,
   integral_inv_sqrt_one_sub_sq_mul_chebyshevT_mul, integral_sqrt_one_sub_sq_mul_chebyshevU_mul⟩
/-- Unified `L²` orthogonality, norms, and generating functions for Laguerre and Hermite. -/
theorem laguerreHermite_orthogonality_generatingFn {α : ℝ} (hα : -1 < α) :
    (∀ k n : ℕ, ∫ x in Set.Ioi (0 : ℝ), (laguerreOrthogPoly ℝ α k).eval x *
      (laguerreOrthogPoly ℝ α n).eval x * (x ^ α * Real.exp (-x)) =
      if k = n then Real.Gamma (α + n + 1) / (n.factorial : ℝ) else 0) ∧
    (∀ x t : ℝ, |t| < 1 → ∑' n : ℕ, (laguerreOrthogPoly ℝ α n).eval x * t ^ n =
      (1 - t) ^ (-(α + 1)) * Real.exp (-x * t / (1 - t))) ∧
    (∀ m n : ℕ, ∫ x : ℝ, aeval x (physicistHermitePoly m) * aeval x (physicistHermitePoly n) *
      Real.exp (-x ^ 2) =
      if m = n then Real.sqrt Real.pi * (2 : ℝ) ^ n * (n.factorial : ℝ) else 0) ∧
    (∀ x t : ℝ, ∑' n : ℕ, aeval x (physicistHermitePoly n) * t ^ n / (n.factorial : ℝ) =
      Real.exp (2 * x * t - t ^ 2)) ∧
    (∀ m n : ℕ, ∫ x : ℝ, aeval x (probabilistHermitePoly m) * aeval x (probabilistHermitePoly n) *
      Real.exp (-(x ^ 2 / 2)) =
      if m = n then Real.sqrt (2 * Real.pi) * (n.factorial : ℝ) else 0) ∧
    (∀ x t : ℝ, ∑' n : ℕ, aeval x (probabilistHermitePoly n) * t ^ n / (n.factorial : ℝ) =
      Real.exp (x * t - t ^ 2 / 2)) :=
  ⟨integral_laguerreOrthogPoly_mul hα,
   fun x _ ht ↦ (hasSum_laguerreOrthogPoly_generating_function α x ht).tsum_eq,
   integral_physicistHermitePoly_mul_exp_neg_sq,
   fun x t ↦ (hasSum_physicistHermitePoly_generating_function x t).tsum_eq,
   integral_probabilistHermitePoly_mul_exp_neg_half_sq,
   fun x t ↦ Polynomial.hermite_generating_function x t⟩
/-! ### 7. Concrete Non-Vacuity and Low-Degree Evaluation Witnesses -/
/-- Non-degenerate concrete low-degree evaluations across all classical families. -/
theorem classical_orthog_poly_low_degree_witness :
    (jacobiOrthogPoly ℝ 0 0 1).eval 1 = 1 ∧ (legendreOrthogPoly 2).eval 1 = 1 ∧
    (chebyshevTOrthogPoly ℝ 2).eval 0 = -1 ∧ (chebyshevUOrthogPoly ℝ 2).eval 1 = 3 ∧
    (laguerreOrthogPoly ℝ 1 1).eval 0 = 2 ∧ aeval (1 : ℝ) (physicistHermitePoly 2) = 2 ∧
    aeval (1 : ℝ) (probabilistHermitePoly 2) = 0 := by
  refine ⟨by simp, by simp [legendreOrthogPoly_two]; norm_num,
    by rw [chebyshevTOrthogPoly_add_two ℝ 0]; simp,
    by rw [chebyshevUOrthogPoly_add_two ℝ 0]; simp; norm_num, by simp; norm_num,
    by rw [physicistHermitePoly_def,
      PaperLib.Polynomial.physicistsHermite_add_two 0]; simp [map_ofNat]; norm_num,
    by rw [probabilistHermitePoly_def, Polynomial.hermite_add_two 0]; simp⟩
/-- Non-degenerate concrete weighted `L²` norm and orthogonality witness across all families. -/
theorem classical_orthog_poly_norms_witness :
    (∫ x in (-1 : ℝ)..1, (legendreOrthogPoly 1).eval x * (legendreOrthogPoly 1).eval x = 2 / 3) ∧
    (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * (chebyshevUOrthogPoly ℝ 1).eval x *
      (chebyshevUOrthogPoly ℝ 1).eval x = Real.pi / 2) ∧
    (∫ x in Set.Ioi (0 : ℝ), (laguerreOrthogPoly ℝ 0 1).eval x *
      (laguerreOrthogPoly ℝ 0 1).eval x * (x ^ (0 : ℝ) * Real.exp (-x)) = 1) ∧
    (∫ x : ℝ, aeval x (physicistHermitePoly 1) * aeval x (physicistHermitePoly 1) *
      Real.exp (-x ^ 2) = 2 * Real.sqrt Real.pi) ∧
    (∫ x : ℝ, aeval x (probabilistHermitePoly 1) * aeval x (probabilistHermitePoly 1)
      ∂(ProbabilityTheory.gaussianReal 0 1) = 1) ∧
    (∫ x : ℝ, aeval x (physicistHermitePoly 0) * aeval x (physicistHermitePoly 1) *
      Real.exp (-x ^ 2) = 0) := by
  refine ⟨by rw [integral_legendreOrthogPoly_mul 1 1]; norm_num,
    by rw [integral_sqrt_one_sub_sq_mul_chebyshevU_mul 1 1]; simp, ?_,
    by rw [integral_physicistHermitePoly_mul_exp_neg_sq 1 1]; simp; ring,
    by rw [integral_probabilistHermitePoly_mul_gaussianReal 1 1]; simp,
    by rw [integral_physicistHermitePoly_mul_exp_neg_sq 0 1]; simp⟩
  rw [integral_laguerreOrthogPoly_mul (by norm_num : (-1 : ℝ) < 0) 1 1]
  simp only [↓reduceIte, show (0 : ℝ) + (1 : ℕ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial 1]; norm_num
end
end Analysis.ClassicalOrthogHypergeom
