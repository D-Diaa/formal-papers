module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Kobayashi's Signed Selmer Groups and Supersingular Control

Algebraic foundations of Kobayashi's plus/minus Selmer theory and Pollack's signed $p$-adic
$L$-function decomposition at supersingular primes ($a_p = 0$). When $\varphi =
\bigl(\begin{smallmatrix} 0 & -1 \\ p & 0 \end{smallmatrix}\bigr)$ satisfies $\varphi^2 = -p I_2$,
unconditioned control fails with rank $p^n$. We factor $\omega_n(T) = T \widetilde{\omega}_n^+(T)
\widetilde{\omega}_n^-(T)$, construct the signed submodules $E^\pm_n \subseteq
\mathrm{AdjoinRoot}(\omega_n(T))$ with trace-jump equivalences and Tate Lagrangian self-duality,
factor Frobenius-slope denominators via Pollack's regulator matrix, and prove signed control.

## Main declarations

* `NumberTheory.EulerSystems.KobayashiSignSel.halfCycloEven`, `halfCycloOdd`, `omegaPlus`,
  `omegaMinus`: Pollack's half-cyclotomic and signed Iwasawa polynomials and Bézout coprimality.
* `NumberTheory.EulerSystems.KobayashiSignSel.SupersingFrob`, `frobMat`, `isSupersingFrob`:
  crystalline Frobenius $\varphi^2 = -p I_2$, guarded inverse, and witnesses at $p = 3, 5, 7$.
* `NumberTheory.EulerSystems.KobayashiSignSel.plusSubmod`, `minusSubmod`, `ParityJump`,
  `colemanKer`: $E^+_n \cap E^-_n = E_0$, sum rank $p^n$, quotient ranks, trace-jump equivalences,
  and Tate Lagrangian self-duality.
* `NumberTheory.EulerSystems.KobayashiSignSel.PollackSplit`, `pollackMat`, `isPollackSplit`:
  Pollack's $2 \times 2$ regulator splitting and slope-denominator cancellation at $T = 0$.
* `NumberTheory.EulerSystems.KobayashiSignSel.SignedControl`, `torsEquiv`, `basePlusEquiv`,
  `isSignedMain`: signed control coinvariants, base-layer branch coincidence, finiteness descent,
  ordinary-vs.-supersingular finite-level control synthesis, and sharpness counterexamples.

## Source correspondence

* S. Kobayashi (2003), *Iwasawa theory for elliptic curves at supersingular primes*,
  Inventiones Mathematicae 152, pp. 1–36, Sections 8–10 and Theorem 1.2.
* R. Pollack (2003), *On the $p$-adic $L$-function of a modular form at a supersingular prime*,
  Duke Mathematical Journal 118, pp. 523–558, Section 3 and Theorem 5.1.
-/

@[expose] public section

namespace NumberTheory.EulerSystems.KobayashiSignSel

/-! ### 1. Pollack's Half-Cyclotomic and Signed Iwasawa Polynomials -/

/-- The shifted prime-power cyclotomic polynomial $\Phi_{p^k}(1 + T) \in R[T]$. -/
noncomputable def cycloShift (p k : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  (Polynomial.cyclotomic (p ^ k) R).comp (Polynomial.X + 1)
/-- The level-$n$ cyclotomic Iwasawa polynomial $\omega_n(T) = (1 + T)^{p^n} - 1 \in R[T]$. -/
noncomputable def omegaPoly (p n : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  (Polynomial.X + 1) ^ (p ^ n) - 1
/-- Pollack's even half-cyclotomic polynomial $\widetilde{\omega}_n^+(T)$. -/
noncomputable def halfCycloEven (p n : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  ∏ k ∈ (Finset.Icc 1 n).filter Even, cycloShift p k R
/-- Pollack's odd half-cyclotomic polynomial $\widetilde{\omega}_n^-(T)$. -/
noncomputable def halfCycloOdd (p n : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  ∏ k ∈ (Finset.Icc 1 n).filter Odd, cycloShift p k R
/-- Kobayashi's plus Iwasawa polynomial $\omega_n^+(T) = T \cdot \widetilde{\omega}_n^+(T)$. -/
noncomputable def omegaPlus (p n : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  Polynomial.X * halfCycloEven p n R
/-- Kobayashi's minus Iwasawa polynomial $\omega_n^-(T) = T \cdot \widetilde{\omega}_n^-(T)$. -/
noncomputable def omegaMinus (p n : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  Polynomial.X * halfCycloOdd p n R
/-- Sum of Euler totients $\sum_{1 \le k \le n,\, 2 \mid k} \varphi(p^k)$. -/
def evenDegSum (p n : ℕ) : ℕ := ∑ k ∈ (Finset.Icc 1 n).filter Even, (p ^ k).totient
/-- Sum of Euler totients $\sum_{1 \le k \le n,\, 2 \nmid k} \varphi(p^k)$. -/
def oddDegSum (p n : ℕ) : ℕ := ∑ k ∈ (Finset.Icc 1 n).filter Odd, (p ^ k).totient
/-- Relative Galois trace polynomial $\prod_{m + 1 \le k \le n} \Phi_{p^k}(1 + T)$. -/
noncomputable def relTracePoly (p m n : ℕ) (R : Type*) [CommRing R] : Polynomial R :=
  ∏ k ∈ Finset.Icc (m + 1) n, cycloShift p k R
@[scoped simp] theorem cycloShift_zero (p : ℕ) (R : Type*) [CommRing R] :
    cycloShift p 0 R = Polynomial.X := by simp [cycloShift]
@[scoped simp] theorem omegaPoly_zero (p : ℕ) (R : Type*) [CommRing R] :
    omegaPoly p 0 R = Polynomial.X := by simp [omegaPoly]
@[scoped simp] theorem halfCycloEven_zero (p : ℕ) (R : Type*) [CommRing R] :
    halfCycloEven p 0 R = 1 := by simp [halfCycloEven]
@[scoped simp] theorem halfCycloOdd_zero (p : ℕ) (R : Type*) [CommRing R] :
    halfCycloOdd p 0 R = 1 := by simp [halfCycloOdd]
@[scoped simp] theorem omegaPlus_zero (p : ℕ) (R : Type*) [CommRing R] :
    omegaPlus p 0 R = Polynomial.X := by simp [omegaPlus]
@[scoped simp] theorem omegaMinus_zero (p : ℕ) (R : Type*) [CommRing R] :
    omegaMinus p 0 R = Polynomial.X := by simp [omegaMinus]
@[scoped simp] theorem evenDegSum_zero (p : ℕ) : evenDegSum p 0 = 0 := by simp [evenDegSum]
@[scoped simp] theorem oddDegSum_zero (p : ℕ) : oddDegSum p 0 = 0 := by simp [oddDegSum]
@[scoped simp] theorem relTracePoly_self (p n : ℕ) (R : Type*) [CommRing R] :
    relTracePoly p n n R = 1 := by simp [relTracePoly]
/-- Base-layer branch coincidence $\omega_0^+(T) = \omega_0^-(T)$ over any commutative ring. -/
theorem omegaPlus_zero_eq_omegaMinus_zero (p : ℕ) (R : Type*) [CommRing R] :
    omegaPlus p 0 R = omegaMinus p 0 R := by simp
private theorem omegaPoly_eq_prod_range {p : ℕ} (hp : p.Prime) (n : ℕ) (R : Type*) [CommRing R] :
    omegaPoly p n R = ∏ k ∈ Finset.range (n + 1), cycloShift p k R := by
  have hcomp := congrArg (fun f : Polynomial R ↦ f.comp (Polynomial.X + 1))
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (pow_pos hp.pos n) R)
  simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp] at hcomp
  rw [Nat.divisors_prime_pow hp n, Finset.prod_map, Polynomial.comp_eq_aeval] at hcomp
  simp only [map_prod, ← Polynomial.comp_eq_aeval] at hcomp
  exact hcomp.symm
private theorem omegaPoly_succ_eq_mul_cycloShift {p : ℕ} (hp : p.Prime) (n : ℕ)
    (R : Type*) [CommRing R] :
    omegaPoly p (n + 1) R = omegaPoly p n R * cycloShift p (n + 1) R := by
  rw [omegaPoly_eq_prod_range hp (n + 1) R, Finset.prod_range_succ,
    ← omegaPoly_eq_prod_range hp n R]
/-- Tower factorization $\omega_n(T) = \omega_m(T) \cdot \mathrm{relTracePoly}(p, m, n)$. -/
theorem omegaPoly_eq_mul_relTracePoly {p m n : ℕ} (hp : p.Prime) (hmn : m ≤ n)
    (R : Type*) [CommRing R] : omegaPoly p n R = omegaPoly p m R * relTracePoly p m n R := by
  rw [omegaPoly_eq_prod_range hp n R, omegaPoly_eq_prod_range hp m R, relTracePoly]
  have hunion : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Icc (m + 1) n := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) n) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
      omega
  rw [hunion, Finset.prod_union hdisj]
/-- Pollack's cyclotomic splitting $\omega_n(T) = T \widetilde{\omega}_n^+(T)
\widetilde{\omega}_n^-(T)$. -/
theorem omegaPoly_eq_mul_halfCyclo {p : ℕ} (hp : p.Prime) (n : ℕ) (R : Type*) [CommRing R] :
    omegaPoly p n R = Polynomial.X * halfCycloEven p n R * halfCycloOdd p n R := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [omegaPoly_eq_prod_range hp n R, hrange, Finset.prod_insert (by simp), cycloShift_zero]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n) Even
    (fun k ↦ cycloShift p k R)
  have hodd : (Finset.Icc 1 n).filter (fun k ↦ ¬ Even k) = (Finset.Icc 1 n).filter Odd := by
    ext k
    simp [Nat.not_even_iff_odd]
  rw [hodd] at hsplit
  rw [← hsplit, halfCycloEven, halfCycloOdd, mul_assoc]
/-- Factorization $\omega_n^+(T) \cdot \widetilde{\omega}_n^-(T) = \omega_n(T)$. -/
theorem omegaPlus_mul_halfCycloOdd {p : ℕ} (hp : p.Prime) (n : ℕ) (R : Type*) [CommRing R] :
    omegaPlus p n R * halfCycloOdd p n R = omegaPoly p n R := by
  rw [omegaPlus, omegaPoly_eq_mul_halfCyclo hp n R]
/-- Factorization $\omega_n^-(T) \cdot \widetilde{\omega}_n^+(T) = \omega_n(T)$. -/
theorem omegaMinus_mul_halfCycloEven {p : ℕ} (hp : p.Prime) (n : ℕ) (R : Type*) [CommRing R] :
    omegaMinus p n R * halfCycloEven p n R = omegaPoly p n R := by
  rw [omegaMinus, omegaPoly_eq_mul_halfCyclo hp n R]
  ring
private theorem map_cycloShift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p k : ℕ) :
    (cycloShift p k R).map f = cycloShift p k S := by
  rw [cycloShift, Polynomial.map_comp, Polynomial.map_cyclotomic, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, cycloShift]
/-- Every shifted cyclotomic polynomial $\Phi_{p^k}(1 + T)$ is monic. -/
theorem cycloShift_monic (p k : ℕ) (R : Type*) [CommRing R] : (cycloShift p k R).Monic := by
  have hZ : (cycloShift p k ℤ).Monic := by
    rw [cycloShift, show (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by
      rw [Polynomial.C_1]]
    apply (Polynomial.cyclotomic.monic (p ^ k) ℤ).comp (Polynomial.monic_X_add_C 1)
    rw [Polynomial.natDegree_X_add_C]
    exact one_ne_zero
  exact map_cycloShift (Int.castRingHom R) p k ▸ hZ.map (Int.castRingHom R)
/-- Pollack's even half-cyclotomic polynomial $\widetilde{\omega}_n^+(T)$ is monic. -/
theorem halfCycloEven_monic (p n : ℕ) (R : Type*) [CommRing R] : (halfCycloEven p n R).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ cycloShift_monic p k R
/-- Pollack's odd half-cyclotomic polynomial $\widetilde{\omega}_n^-(T)$ is monic. -/
theorem halfCycloOdd_monic (p n : ℕ) (R : Type*) [CommRing R] : (halfCycloOdd p n R).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ cycloShift_monic p k R
/-- Kobayashi's plus polynomial $\omega_n^+(T)$ is monic. -/
theorem omegaPlus_monic (p n : ℕ) (R : Type*) [CommRing R] : (omegaPlus p n R).Monic :=
  Polynomial.monic_X.mul (halfCycloEven_monic p n R)
/-- Kobayashi's minus polynomial $\omega_n^-(T)$ is monic. -/
theorem omegaMinus_monic (p n : ℕ) (R : Type*) [CommRing R] : (omegaMinus p n R).Monic :=
  Polynomial.monic_X.mul (halfCycloOdd_monic p n R)
/-- For prime $p$, the level-$n$ Stickelberger polynomial $\omega_n(T)$ is monic. -/
theorem omegaPoly_monic {p : ℕ} (hp : p.Prime) (n : ℕ) (R : Type*) [CommRing R] :
    (omegaPoly p n R).Monic := by
  rw [omegaPoly_eq_mul_halfCyclo hp n R]
  exact (omegaPlus_monic p n R).mul (halfCycloOdd_monic p n R)
@[scoped simp] theorem natDegree_cycloShift (p k : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (cycloShift p k R).natDegree = (p ^ k).totient := by
  rw [← map_cycloShift (Int.castRingHom R) p k,
    (cycloShift_monic p k ℤ).natDegree_map (Int.castRingHom R), cycloShift,
    show (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by rw [Polynomial.C_1],
    Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, Polynomial.natDegree_X_add_C,
    mul_one]
/-- Exact degree formula $\deg \widetilde{\omega}_n^+(T) = \mathrm{evenDegSum}(p, n)$. -/
theorem natDegree_halfCycloEven (p n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (halfCycloEven p n R).natDegree = evenDegSum p n := by
  rw [halfCycloEven, evenDegSum,
    Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ cycloShift_monic p k R]
  exact Finset.sum_congr rfl fun k _ ↦ natDegree_cycloShift p k R
/-- Exact degree formula $\deg \widetilde{\omega}_n^-(T) = \mathrm{oddDegSum}(p, n)$. -/
theorem natDegree_halfCycloOdd (p n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (halfCycloOdd p n R).natDegree = oddDegSum p n := by
  rw [halfCycloOdd, oddDegSum,
    Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ cycloShift_monic p k R]
  exact Finset.sum_congr rfl fun k _ ↦ natDegree_cycloShift p k R
private theorem natDegree_omegaPlus (p n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (omegaPlus p n R).natDegree = evenDegSum p n + 1 := by
  rw [omegaPlus, Polynomial.Monic.natDegree_mul Polynomial.monic_X (halfCycloEven_monic p n R),
    Polynomial.natDegree_X, natDegree_halfCycloEven, add_comm]
private theorem natDegree_omegaMinus (p n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (omegaMinus p n R).natDegree = oddDegSum p n + 1 := by
  rw [omegaMinus, Polynomial.Monic.natDegree_mul Polynomial.monic_X (halfCycloOdd_monic p n R),
    Polynomial.natDegree_X, natDegree_halfCycloOdd, add_comm]
/-- Partition of prime-power totients $\mathrm{evenDegSum}(p, n) + \mathrm{oddDegSum}(p, n) + 1 =
p^n$ for prime $p$. -/
theorem evenDegSum_add_oddDegSum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    evenDegSum p n + oddDegSum p n + 1 = p ^ n := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Even
    (fun k ↦ (p ^ k).totient)
  have hodd : (Finset.Icc 1 n).filter (fun k ↦ ¬ Even k) = (Finset.Icc 1 n).filter Odd := by
    ext k
    simp [Nat.not_even_iff_odd]
  rw [hodd] at hsplit
  rw [evenDegSum, oddDegSum, hsplit]
  have htot := Nat.sum_totient (p ^ n)
  rw [Nat.divisors_prime_pow hp n, Finset.sum_map] at htot
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at htot
  change (p ^ 0).totient + ∑ k ∈ Finset.Icc 1 n, (p ^ k).totient = p ^ n at htot
  rw [pow_zero, Nat.totient_one] at htot
  omega
/-- Exact degree $\deg \omega_n(T) = p^n$ over any nontrivial commutative ring for prime $p$. -/
theorem natDegree_omegaPoly {p : ℕ} (hp : p.Prime) (n : ℕ)
    (R : Type*) [CommRing R] [Nontrivial R] : (omegaPoly p n R).natDegree = p ^ n := by
  rw [← omegaPlus_mul_halfCycloOdd hp n R,
    (omegaPlus_monic p n R).natDegree_mul (halfCycloOdd_monic p n R),
    natDegree_omegaPlus, natDegree_halfCycloOdd]
  have hsum := evenDegSum_add_oddDegSum hp n
  omega
private theorem eval_zero_cycloShift {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (R : Type*) [CommRing R] : (cycloShift p k R).eval 0 = (p : R) := by
  rw [cycloShift, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, zero_add, (Nat.sub_add_cancel hk).symm]
  exact @Polynomial.eval_one_cyclotomic_prime_pow R _ p (k - 1) ⟨hp⟩
private theorem icc_succ_eq_insert (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega
/-- Pollack's even constant-term evaluation $\widetilde{\omega}_n^+(0) = p^{n / 2}$. -/
@[scoped simp] theorem eval_zero_halfCycloEven {p : ℕ} (hp : p.Prime) (n : ℕ)
    (R : Type*) [CommRing R] : (halfCycloEven p n R).eval 0 = (p : R) ^ (n / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [halfCycloEven, icc_succ_eq_insert, Finset.filter_insert]
    by_cases he : Even (m + 1)
    · have hnot : m + 1 ∉ (Finset.Icc 1 m).filter Even := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        rintro ⟨⟨_, hm⟩, _⟩
        omega
      simp only [he, ↓reduceIte, Finset.prod_insert hnot, Polynomial.eval_mul,
        eval_zero_cycloShift hp (Nat.le_add_left 1 m) R]
      obtain ⟨r, hr⟩ := he
      rw [← halfCycloEven, ih, show (m + 1) / 2 = m / 2 + 1 by omega, pow_succ', mul_comm]
    · simp only [he, ↓reduceIte]
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
      rw [← halfCycloEven, ih, show (m + 1) / 2 = m / 2 by omega]
/-- Pollack's odd constant-term evaluation $\widetilde{\omega}_n^-(0) = p^{(n + 1) / 2}$. -/
@[scoped simp] theorem eval_zero_halfCycloOdd {p : ℕ} (hp : p.Prime) (n : ℕ)
    (R : Type*) [CommRing R] : (halfCycloOdd p n R).eval 0 = (p : R) ^ ((n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [halfCycloOdd, icc_succ_eq_insert, Finset.filter_insert]
    by_cases ho : Odd (m + 1)
    · have hnot : m + 1 ∉ (Finset.Icc 1 m).filter Odd := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        rintro ⟨⟨_, hm⟩, _⟩
        omega
      simp only [ho, ↓reduceIte, Finset.prod_insert hnot, Polynomial.eval_mul,
        eval_zero_cycloShift hp (Nat.le_add_left 1 m) R]
      obtain ⟨r, hr⟩ := ho
      rw [← halfCycloOdd, ih, show (m + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega, pow_succ', mul_comm]
    · simp only [ho, ↓reduceIte]
      obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ho
      rw [← halfCycloOdd, ih, show (m + 1 + 1) / 2 = (m + 1) / 2 by omega]
@[scoped simp] theorem eval_zero_omegaPlus (p n : ℕ) (R : Type*) [CommRing R] :
    (omegaPlus p n R).eval 0 = 0 := by simp [omegaPlus]
@[scoped simp] theorem eval_zero_omegaMinus (p n : ℕ) (R : Type*) [CommRing R] :
    (omegaMinus p n R).eval 0 = 0 := by simp [omegaMinus]
/-- Tower divisibility $\widetilde{\omega}_m^+(T) \mid \widetilde{\omega}_n^+(T)$ for $m \le n$. -/
theorem halfCycloEven_dvd_of_le (p : ℕ) {m n : ℕ} (hmn : m ≤ n) (R : Type*) [CommRing R] :
    halfCycloEven p m R ∣ halfCycloEven p n R :=
  Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter Even (Finset.Icc_subset_Icc_right hmn))
/-- Tower divisibility $\widetilde{\omega}_m^-(T) \mid \widetilde{\omega}_n^-(T)$ for $m \le n$. -/
theorem halfCycloOdd_dvd_of_le (p : ℕ) {m n : ℕ} (hmn : m ≤ n) (R : Type*) [CommRing R] :
    halfCycloOdd p m R ∣ halfCycloOdd p n R :=
  Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter Odd (Finset.Icc_subset_Icc_right hmn))
/-- Divisibility $\omega_n^+(T) \mid \omega_n(T)$ for prime $p$. -/
theorem omegaPlus_dvd_omegaPoly {p : ℕ} (hp : p.Prime) (n : ℕ) (R : Type*) [CommRing R] :
    omegaPlus p n R ∣ omegaPoly p n R :=
  ⟨halfCycloOdd p n R, (omegaPlus_mul_halfCycloOdd hp n R).symm⟩
/-- Divisibility $\omega_n^-(T) \mid \omega_n(T)$ for prime $p$. -/
theorem omegaMinus_dvd_omegaPoly {p : ℕ} (hp : p.Prime) (n : ℕ) (R : Type*) [CommRing R] :
    omegaMinus p n R ∣ omegaPoly p n R :=
  ⟨halfCycloEven p n R, (omegaMinus_mul_halfCycloEven hp n R).symm⟩
private theorem isCoprime_cycloShift_of_ne {p j k : ℕ} (hp : p.Prime) (hjk : j ≠ k)
    (K : Type*) [Field K] [CharZero K] : IsCoprime (cycloShift p j K) (cycloShift p k K) := by
  have hpj : p ^ j ≠ p ^ k := fun heq ↦ hjk (Nat.pow_right_injective hp.two_le heq)
  have hmap := (Polynomial.cyclotomic.isCoprime_rat hpj).map (Polynomial.mapRingHom (Rat.castHom K))
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_cyclotomic] at hmap
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Polynomial.comp_eq_aeval,
    cycloShift] using hmap.map (Polynomial.aeval (Polynomial.X + 1 : Polynomial K)).toRingHom
/-- Pollack's half-cyclotomic polynomials $\widetilde{\omega}_n^\pm(T)$ are coprime over $K$. -/
theorem isCoprime_halfCyclo {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsCoprime (halfCycloEven p n K) (halfCycloOdd p n K) := by
  refine IsCoprime.prod_left fun j hj ↦ IsCoprime.prod_right fun k hk ↦ ?_
  have hje : Even j := (Finset.mem_filter.mp hj).2
  exact isCoprime_cycloShift_of_ne hp
    (fun heq ↦ Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hk).2 (by rwa [← heq])) K
/-- Ideal span identity $(\omega_n^+(T), \omega_n^-(T)) = (\omega_0(T)) = (T)$ in $K[T]$. -/
theorem span_omegaPlus_sup_omegaMinus {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] :
    Ideal.span {omegaPlus p n K, omegaMinus p n K} = Ideal.span {omegaPoly p 0 K} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro f hf
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, omegaPoly_zero]
    rcases Set.mem_insert_iff.mp hf with rfl | hf1
    · exact ⟨halfCycloEven p n K, rfl⟩
    · rw [Set.mem_singleton_iff.mp hf1]
      exact ⟨halfCycloOdd p n K, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem, omegaPoly_zero, Ideal.mem_span_pair]
    obtain ⟨u, v, huv⟩ := isCoprime_halfCyclo hp n K
    refine ⟨u, v, ?_⟩
    calc u * omegaPlus p n K + v * omegaMinus p n K
        = Polynomial.X * (u * halfCycloEven p n K + v * halfCycloOdd p n K) := by
          rw [omegaPlus, omegaMinus]
          ring
      _ = Polynomial.X := by rw [huv, mul_one]
/-- Ideal intersection identity $(\omega_n^+(T)) \cap (\omega_n^-(T)) = (\omega_n(T))$ in $K[T]$. -/
theorem span_omegaPlus_inf_omegaMinus {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] :
    Ideal.span {omegaPlus p n K} ⊓ Ideal.span {omegaMinus p n K} =
      Ideal.span {omegaPoly p n K} := by
  apply le_antisymm
  · intro f hf
    rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hf
    rcases hf with ⟨⟨a, rfl⟩, hf2⟩
    rw [omegaPlus, omegaMinus, mul_assoc] at hf2
    obtain ⟨c, hc⟩ := (isCoprime_halfCyclo hp n K).symm.dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hf2)
    rw [Ideal.mem_span_singleton, omegaPoly_eq_mul_halfCyclo hp n K, omegaPlus, hc]
    exact ⟨c, by ring⟩
  · rw [le_inf_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact ⟨omegaPlus_dvd_omegaPoly hp n K, omegaMinus_dvd_omegaPoly hp n K⟩

/-! ### 2. Supersingular Crystalline Frobenius Matrix at $a_p = 0$ -/

private theorem mat2_eq {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
/-- The $2 \times 2$ crystalline Hecke–Frobenius companion matrix. -/
def heckeFrob {R : Type*} [CommRing R] (p a : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then p else a)
/-- Supersingular crystalline Frobenius matrix $\varphi = \bigl(\begin{smallmatrix} 0 & -1 \\
p & 0 \end{smallmatrix}\bigr)$ at $a_p = 0$. -/
def frobMat {R : Type*} [CommRing R] (p : R) : Matrix (Fin 2) (Fin 2) R := heckeFrob p 0
/-- Explicit inverse matrix $\bigl(\begin{smallmatrix} 0 & p^{-1} \\ -1 & 0 \end{smallmatrix}\bigr)$
of the supersingular Frobenius over a field when $p \neq 0$. -/
def frobInv {K : Type*} [Field K] (p : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else p⁻¹) else (if j = 0 then -1 else 0)
/-- Algebraic record for a $2 \times 2$ crystalline Frobenius realization. -/
@[scoped ext]
structure SupersingFrob (R : Type*) where
  /-- The prime scalar parameter $p$. -/
  primeVal : R
  /-- The Hecke Frobenius trace parameter $a_p$. -/
  apTrace : R
  /-- The $2 \times 2$ crystalline Frobenius matrix on the Dieudonné module. -/
  phiMat : Matrix (Fin 2) (Fin 2) R
/-- Predicate characterizing a supersingular crystalline Frobenius realization at $a_p = 0$. -/
def isSupersingFrob {R : Type*} [CommRing R] (F : SupersingFrob R) : Prop :=
  F.apTrace = 0 ∧ F.phiMat = frobMat F.primeVal ∧
    F.phiMat ^ 2 = -(F.primeVal • (1 : Matrix (Fin 2) (Fin 2) R))
/-- Non-scalar closed supersingular Frobenius producer at $p = 3$. -/
def frobThree : SupersingFrob ℤ := ⟨3, 0, frobMat 3⟩
/-- Non-scalar closed supersingular Frobenius producer at $p = 5$. -/
def frobFive : SupersingFrob ℤ := ⟨5, 0, frobMat 5⟩
/-- Non-scalar closed supersingular Frobenius producer at $p = 7$. -/
def frobSeven : SupersingFrob ℤ := ⟨7, 0, frobMat 7⟩
/-- Ordinary counterfactual Frobenius record at $p = 3$ with $a_3 = 1 \neq 0$. -/
def ordFrob : SupersingFrob ℤ := ⟨3, 1, heckeFrob 3 1⟩
@[scoped simp] theorem heckeFrob_zero_one {R : Type*} [CommRing R] (p a : R) :
    heckeFrob p a 0 1 = -1 := rfl
@[scoped simp] theorem frobInv_zero_one {K : Type*} [Field K] (p : K) : frobInv p 0 1 = p⁻¹ := rfl
@[scoped simp] theorem isSupersingFrob_iff {R : Type*} [CommRing R] (F : SupersingFrob R) :
    isSupersingFrob F ↔ F.apTrace = 0 ∧ F.phiMat = frobMat F.primeVal ∧
      F.phiMat ^ 2 = -(F.primeVal • (1 : Matrix (Fin 2) (Fin 2) R)) := Iff.rfl
@[scoped simp] theorem trace_frobMat {R : Type*} [CommRing R] (p : R) : (frobMat p).trace = 0 := by
  rw [Matrix.trace_fin_two]
  simp [frobMat, heckeFrob]
@[scoped simp] theorem det_frobMat {R : Type*} [CommRing R] (p : R) : (frobMat p).det = p := by
  rw [Matrix.det_fin_two]
  simp [frobMat, heckeFrob]
/-- Cayley–Hamilton identity $(\mathrm{heckeFrob}\,p\,a)^2 = a \cdot \mathrm{heckeFrob}\,p\,a -
p I_2$. -/
theorem heckeFrob_sq {R : Type*} [CommRing R] (p a : R) :
    heckeFrob p a ^ 2 = a • heckeFrob p a - p • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [sq]
  refine mat2_eq (by simp [heckeFrob, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [heckeFrob, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [heckeFrob, Matrix.mul_apply, Fin.sum_univ_two]) ?_
  simp only [heckeFrob, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul]
  ring
@[scoped simp] theorem frobMat_sq {R : Type*} [CommRing R] (p : R) :
    frobMat p ^ 2 = -(p • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  rw [frobMat, heckeFrob_sq, zero_smul, zero_sub]
/-- Exact characterization: $(\mathrm{heckeFrob}\,p\,a)^2 = -p I_2$ holds iff $a = 0$. -/
theorem heckeFrob_sq_eq_neg_smul_iff {R : Type*} [CommRing R] (p a : R) :
    heckeFrob p a ^ 2 = -(p • (1 : Matrix (Fin 2) (Fin 2) R)) ↔ a = 0 := by
  rw [heckeFrob_sq]
  constructor
  · intro h
    have hsub : a • heckeFrob p a = 0 := by
      simpa [sub_eq_add_neg] using congrArg (fun M ↦ M + p • (1 : Matrix (Fin 2) (Fin 2) R)) h
    simpa [heckeFrob] using congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hsub
  · rintro rfl
    simp
/-- Even Frobenius powers satisfy $\varphi^{2m} = (-p)^m I_2$. -/
theorem frobMat_pow_even {R : Type*} [CommRing R] (p : R) (m : ℕ) :
    frobMat p ^ (2 * m) = (-p) ^ m • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, frobMat_sq]
    exact mat2_eq (by simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ])
/-- Right inverse identity `frobMat p * frobInv p = 1` over a field when $p \neq 0$. -/
theorem frobMat_mul_frobInv {K : Type*} [Field K] {p : K} (hp : p ≠ 0) :
    frobMat p * frobInv p = 1 :=
  mat2_eq (by simp [frobMat, heckeFrob, frobInv, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [frobMat, heckeFrob, frobInv, Matrix.mul_apply])
    (by simp [frobMat, heckeFrob, frobInv, Matrix.mul_apply])
    (by simp [frobMat, heckeFrob, frobInv, Matrix.mul_apply, mul_inv_cancel₀ hp])
/-- Guarded nonsingular matrix inverse `(frobMat p)⁻¹ = frobInv p` when `IsUnit (frobMat p).det`. -/
theorem frobMat_inv_eq_frobInv {K : Type*} [Field K] {p : K} (hu : IsUnit (frobMat p).det) :
    (frobMat p)⁻¹ = frobInv p := by
  rw [det_frobMat] at hu
  exact Matrix.inv_eq_right_inv (frobMat_mul_frobInv hu.ne_zero)
/-- Over any nontrivial commutative ring, `frobMat p` is never a scalar multiple of $I_2$. -/
theorem frobMat_ne_smul_one {R : Type*} [CommRing R] [Nontrivial R] (p c : R) :
    frobMat p ≠ c • (1 : Matrix (Fin 2) (Fin 2) R) := fun h ↦ by
  have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) h
  simp [frobMat, heckeFrob] at hent
/-- Definitional equation for `ordFrob`. -/
theorem ordFrob_def : ordFrob = ⟨3, 1, heckeFrob 3 1⟩ := rfl
/-- Closed `0`-binder witness that `frobThree` satisfies `isSupersingFrob`. -/
theorem isSupersingFrob_frobThree : isSupersingFrob frobThree := ⟨rfl, rfl, frobMat_sq 3⟩
/-- Closed `0`-binder witness that `frobFive` satisfies `isSupersingFrob`. -/
theorem isSupersingFrob_frobFive : isSupersingFrob frobFive := ⟨rfl, rfl, frobMat_sq 5⟩
/-- Closed `0`-binder witness that `frobSeven` satisfies `isSupersingFrob`. -/
theorem isSupersingFrob_frobSeven : isSupersingFrob frobSeven := ⟨rfl, rfl, frobMat_sq 7⟩

/-! ### 3. Kobayashi's Plus/Minus Trace-Jump Submodules and Pairing Self-Duality -/

/-- Left multiplication by `AdjoinRoot.mk G P` as an $R$-linear endomorphism of `AdjoinRoot G`. -/
noncomputable def adjoinMul {R : Type*} [CommRing R] (G P : Polynomial R) :
    AdjoinRoot G →ₗ[R] AdjoinRoot G where
  toFun x := AdjoinRoot.mk G P * x
  map_add' x y := mul_add _ x y
  map_smul' c x := mul_smul_comm c (AdjoinRoot.mk G P) x
@[scoped simp] theorem adjoinMul_apply {R : Type*} [CommRing R] (G P : Polynomial R)
    (x : AdjoinRoot G) : adjoinMul G P x = AdjoinRoot.mk G P * x := rfl
/-- Base-layer submodule $E_0 \subseteq \mathrm{AdjoinRoot}(\omega_n(T))$ annihilated by $T$. -/
noncomputable def baseSubmod (p n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (AdjoinRoot (omegaPoly p n R)) :=
  LinearMap.ker (adjoinMul (omegaPoly p n R) (omegaPoly p 0 R))
/-- Kobayashi's plus local submodule $E^+_n \subseteq \mathrm{AdjoinRoot}(\omega_n(T))$. -/
noncomputable def plusSubmod (p n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (AdjoinRoot (omegaPoly p n R)) :=
  LinearMap.ker (adjoinMul (omegaPoly p n R) (omegaPlus p n R))
/-- Kobayashi's minus local submodule $E^-_n \subseteq \mathrm{AdjoinRoot}(\omega_n(T))$. -/
noncomputable def minusSubmod (p n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (AdjoinRoot (omegaPoly p n R)) :=
  LinearMap.ker (adjoinMul (omegaPoly p n R) (omegaMinus p n R))
@[scoped simp] theorem mem_baseSubmod_iff {p n : ℕ} {R : Type*} [CommRing R]
    (x : AdjoinRoot (omegaPoly p n R)) :
    x ∈ baseSubmod p n R ↔ AdjoinRoot.mk (omegaPoly p n R) Polynomial.X * x = 0 := by
  simp [baseSubmod]
@[scoped simp] theorem mem_plusSubmod_iff {p n : ℕ} {R : Type*} [CommRing R]
    (x : AdjoinRoot (omegaPoly p n R)) :
    x ∈ plusSubmod p n R ↔ AdjoinRoot.mk (omegaPoly p n R) (omegaPlus p n R) * x = 0 := by
  simp [plusSubmod]
@[scoped simp] theorem mem_minusSubmod_iff {p n : ℕ} {R : Type*} [CommRing R]
    (x : AdjoinRoot (omegaPoly p n R)) :
    x ∈ minusSubmod p n R ↔ AdjoinRoot.mk (omegaPoly p n R) (omegaMinus p n R) * x = 0 := by
  simp [minusSubmod]
@[scoped simp] theorem plusSubmod_zero (p : ℕ) (R : Type*) [CommRing R] :
    plusSubmod p 0 R = baseSubmod p 0 R := by simp [plusSubmod, baseSubmod]
@[scoped simp] theorem minusSubmod_zero (p : ℕ) (R : Type*) [CommRing R] :
    minusSubmod p 0 R = baseSubmod p 0 R := by simp [minusSubmod, baseSubmod]
private theorem baseSubmod_le_plusSubmod (p n : ℕ) (R : Type*) [CommRing R] :
    baseSubmod p n R ≤ plusSubmod p n R := fun x hx ↦ by
  rw [mem_baseSubmod_iff] at hx
  rw [mem_plusSubmod_iff, omegaPlus, map_mul, mul_comm (AdjoinRoot.mk _ Polynomial.X) _,
    mul_assoc, hx, mul_zero]
private theorem baseSubmod_le_minusSubmod (p n : ℕ) (R : Type*) [CommRing R] :
    baseSubmod p n R ≤ minusSubmod p n R := fun x hx ↦ by
  rw [mem_baseSubmod_iff] at hx
  rw [mem_minusSubmod_iff, omegaMinus, map_mul, mul_comm (AdjoinRoot.mk _ Polynomial.X) _,
    mul_assoc, hx, mul_zero]
/-- Kobayashi's intersection identity $E^+_n \cap E^-_n = E_0$ in characteristic zero. -/
theorem plusSubmod_inf_minusSubmod {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] :
    plusSubmod p n K ⊓ minusSubmod p n K = baseSubmod p n K := by
  refine le_antisymm (fun x hx ↦ ?_)
    (le_inf (baseSubmod_le_plusSubmod p n K) (baseSubmod_le_minusSubmod p n K))
  rw [Submodule.mem_inf, mem_plusSubmod_iff, mem_minusSubmod_iff] at hx
  obtain ⟨u, v, huv⟩ := isCoprime_halfCyclo hp n K
  have hX : Polynomial.X = u * omegaPlus p n K + v * omegaMinus p n K := by
    calc Polynomial.X = Polynomial.X * (u * halfCycloEven p n K + v * halfCycloOdd p n K) := by
          rw [huv, mul_one]
      _ = u * omegaPlus p n K + v * omegaMinus p n K := by
          rw [omegaPlus, omegaMinus]
          ring
  rw [mem_baseSubmod_iff, hX, map_add, map_mul, map_mul, add_mul, mul_assoc, hx.1, mul_zero,
    mul_assoc, hx.2, mul_zero, add_zero]
/-- Kobayashi's sum decomposition $E^+_n + E^-_n = \top$ in $\mathrm{AdjoinRoot}(\omega_n(T))$. -/
theorem plusSubmod_sup_minusSubmod {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] : plusSubmod p n K ⊔ minusSubmod p n K = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨u, v, huv⟩ := isCoprime_halfCyclo hp n K
  have hPlus : AdjoinRoot.mk (omegaPoly p n K) (v * halfCycloOdd p n K) * x ∈ plusSubmod p n K := by
    have hmul : omegaPlus p n K * (v * halfCycloOdd p n K) = v * omegaPoly p n K := by
      rw [← omegaPlus_mul_halfCycloOdd hp n K]
      ring
    rw [mem_plusSubmod_iff, ← mul_assoc, ← map_mul, hmul, map_mul, AdjoinRoot.mk_self,
      mul_zero, zero_mul]
  have hMinus : AdjoinRoot.mk (omegaPoly p n K) (u * halfCycloEven p n K) * x ∈
      minusSubmod p n K := by
    have hmul : omegaMinus p n K * (u * halfCycloEven p n K) = u * omegaPoly p n K := by
      rw [← omegaMinus_mul_halfCycloEven hp n K]
      ring
    rw [mem_minusSubmod_iff, ← mul_assoc, ← map_mul, hmul, map_mul, AdjoinRoot.mk_self,
      mul_zero, zero_mul]
  have hsum : AdjoinRoot.mk (omegaPoly p n K) (v * halfCycloOdd p n K) * x +
      AdjoinRoot.mk (omegaPoly p n K) (u * halfCycloEven p n K) * x = x := by
    rw [← add_mul, ← map_add, add_comm, huv, map_one, one_mul]
  exact hsum ▸ Submodule.add_mem_sup hPlus hMinus
/-- Linear equivalence $\mathrm{AdjoinRoot}(A) \simeq_K \ker(\mathrm{adjoinMul}\,G\,A)$. -/
noncomputable def kerAdjoinEquiv {K : Type*} [Field K]
    (G A B : Polynomial K) (hG : G = A * B) (hA : A ≠ 0) (hB : B ≠ 0) :
    AdjoinRoot A ≃ₗ[K] LinearMap.ker (adjoinMul G A) :=
  let mkLin : Polynomial K →ₗ[K] AdjoinRoot G := {
    toFun := fun P ↦ AdjoinRoot.mk G (B * P), map_add' := fun P Q ↦ by rw [mul_add, map_add]
    map_smul' := fun c P ↦ by
      simp only [RingHom.id_apply, Algebra.smul_def, mul_comm B _, mul_assoc, map_mul]
      rfl }
  have hmem : ∀ P : Polynomial K, mkLin P ∈ LinearMap.ker (adjoinMul G A) := fun P ↦ by
    simp only [LinearMap.mem_ker, adjoinMul, LinearMap.coe_mk, AddHom.coe_mk, mkLin, ← map_mul]
    rw [← mul_assoc, ← hG, map_mul, AdjoinRoot.mk_self, zero_mul]
  let codMap : Polynomial K →ₗ[K] LinearMap.ker (adjoinMul G A) :=
    LinearMap.codRestrict _ mkLin hmem
  have hvan : (Ideal.span {A}).restrictScalars K ≤ LinearMap.ker codMap := fun P hP ↦ by
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hP
    obtain ⟨Q, rfl⟩ := hP
    rw [LinearMap.mem_ker]
    ext
    simp only [codMap, LinearMap.codRestrict_apply, ZeroMemClass.coe_zero, mkLin,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc, mul_comm B A, ← hG, map_mul, AdjoinRoot.mk_self, zero_mul]
  LinearEquiv.ofBijective (Submodule.liftQ ((Ideal.span {A}).restrictScalars K) codMap hvan)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
      have hx0 : AdjoinRoot.mk G (B * P) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      rw [AdjoinRoot.mk_eq_zero, hG, mul_comm A B] at hx0
      exact AdjoinRoot.mk_eq_zero.mpr ((mul_dvd_mul_iff_left hB).mp hx0),
     by
      rintro ⟨y, hy⟩
      obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective y
      simp only [LinearMap.mem_ker, adjoinMul, LinearMap.coe_mk, AddHom.coe_mk,
        ← map_mul, AdjoinRoot.mk_eq_zero, hG] at hy
      obtain ⟨P, hP⟩ := hy
      refine ⟨AdjoinRoot.mk A P, Subtype.ext ?_⟩
      have hQP : Q = B * P := mul_left_cancel₀ hA (hP.trans (mul_assoc A B P))
      change AdjoinRoot.mk G (B * P) = AdjoinRoot.mk G Q
      rw [hQP]⟩
@[scoped simp] theorem kerAdjoinEquiv_mk {K : Type*} [Field K]
    (G A B : Polynomial K) (hG : G = A * B) (hA : A ≠ 0) (hB : B ≠ 0) (P : Polynomial K) :
    (kerAdjoinEquiv G A B hG hA hB (AdjoinRoot.mk A P)).val = AdjoinRoot.mk G (B * P) := rfl
/-- Canonical $K$-linear equivalence $\mathrm{AdjoinRoot}(\omega_n^+(T)) \simeq_K E^+_n$. -/
noncomputable def plusEquiv {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K] :
    AdjoinRoot (omegaPlus p n K) ≃ₗ[K] plusSubmod p n K :=
  kerAdjoinEquiv (omegaPoly p n K) (omegaPlus p n K) (halfCycloOdd p n K)
    (omegaPlus_mul_halfCycloOdd hp n K).symm
    (omegaPlus_monic p n K).ne_zero (halfCycloOdd_monic p n K).ne_zero
/-- Canonical $K$-linear equivalence $\mathrm{AdjoinRoot}(\omega_n^-(T)) \simeq_K E^-_n$. -/
noncomputable def minusEquiv {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K] :
    AdjoinRoot (omegaMinus p n K) ≃ₗ[K] minusSubmod p n K :=
  kerAdjoinEquiv (omegaPoly p n K) (omegaMinus p n K) (halfCycloEven p n K)
    (omegaMinus_mul_halfCycloEven hp n K).symm
    (omegaMinus_monic p n K).ne_zero (halfCycloEven_monic p n K).ne_zero
@[scoped simp] theorem plusEquiv_mk {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K]
    (P : Polynomial K) : (plusEquiv hp n K (AdjoinRoot.mk (omegaPlus p n K) P)).val =
      AdjoinRoot.mk (omegaPoly p n K) (halfCycloOdd p n K * P) := rfl
@[scoped simp] theorem minusEquiv_mk {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K]
    (P : Polynomial K) : (minusEquiv hp n K (AdjoinRoot.mk (omegaMinus p n K) P)).val =
      AdjoinRoot.mk (omegaPoly p n K) (halfCycloEven p n K * P) := rfl
/-- Exact dimension $\dim_K \mathrm{AdjoinRoot}(\omega_n(T)) = p^n$ for prime $p$. -/
theorem finrank_adjoinRoot_omegaPoly {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K] :
    Module.finrank K (AdjoinRoot (omegaPoly p n K)) = p ^ n := by
  rw [(AdjoinRoot.powerBasis' (omegaPoly_monic hp n K)).finrank,
    AdjoinRoot.powerBasis'_dim, natDegree_omegaPoly hp n K]
/-- Exact dimension $\dim_K (E^+_n + E^-_n) = p^n$ over a field of characteristic zero. -/
theorem finrank_sup_plus_minus {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] :
    Module.finrank K ↥(plusSubmod p n K ⊔ minusSubmod p n K) = p ^ n := by
  rw [plusSubmod_sup_minusSubmod hp n K, finrank_top, finrank_adjoinRoot_omegaPoly hp n K]
/-- Exact dimension $\dim_K E^+_n = \mathrm{evenDegSum}(p, n) + 1$. -/
theorem finrank_plusSubmod {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K] :
    Module.finrank K (plusSubmod p n K) = evenDegSum p n + 1 := by
  rw [← (plusEquiv hp n K).finrank_eq, (AdjoinRoot.powerBasis' (omegaPlus_monic p n K)).finrank,
    AdjoinRoot.powerBasis'_dim, natDegree_omegaPlus]
/-- Exact dimension $\dim_K E^-_n = \mathrm{oddDegSum}(p, n) + 1$. -/
theorem finrank_minusSubmod {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K] :
    Module.finrank K (minusSubmod p n K) = oddDegSum p n + 1 := by
  rw [← (minusEquiv hp n K).finrank_eq, (AdjoinRoot.powerBasis' (omegaMinus_monic p n K)).finrank,
    AdjoinRoot.powerBasis'_dim, natDegree_omegaMinus]
/-- Exact dimension $\dim_K E_0 = 1$ over a characteristic-zero field. -/
theorem finrank_baseSubmod {p : ℕ} (hp : p.Prime) (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (baseSubmod p n K) = 1 := by
  have hfd := (AdjoinRoot.powerBasis' (omegaPoly_monic hp n K)).finite
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (plusSubmod p n K) (minusSubmod p n K)
  rw [finrank_sup_plus_minus hp n K, plusSubmod_inf_minusSubmod hp n K,
    finrank_plusSubmod hp n K, finrank_minusSubmod hp n K] at hgr
  have hsum := evenDegSum_add_oddDegSum hp n
  omega
private theorem finrank_quot_of_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B W : Submodule K V} (hle : B ≤ W) :
    Module.finrank K (W ⧸ B.comap W.subtype) + Module.finrank K B = Module.finrank K W := by
  have hle' : B ≤ W.subtype.range := by rwa [Submodule.range_subtype]
  have hinj := Submodule.equivMapOfInjective W.subtype Subtype.val_injective (B.comap W.subtype)
  have hsub := Submodule.finrank_quotient_add_finrank (B.comap W.subtype)
  rwa [hinj.finrank_eq, Submodule.map_comap_eq_of_le hle'] at hsub
/-- Kobayashi's quotient rank formula $\dim_K (E^+_n / E_0) = \deg \widetilde{\omega}_n^+(T)$. -/
theorem finrank_quot_plusSubmod {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] :
    Module.finrank K
      (plusSubmod p n K ⧸ (baseSubmod p n K).comap (plusSubmod p n K).subtype) =
      (halfCycloEven p n K).natDegree := by
  have hfd := (AdjoinRoot.powerBasis' (omegaPoly_monic hp n K)).finite
  have hsub := finrank_quot_of_le (baseSubmod_le_plusSubmod p n K)
  rw [finrank_baseSubmod hp n K, finrank_plusSubmod hp n K] at hsub
  rw [natDegree_halfCycloEven]
  omega
/-- Kobayashi's quotient rank formula $\dim_K (E^-_n / E_0) = \deg \widetilde{\omega}_n^-(T)$. -/
theorem finrank_quot_minusSubmod {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] :
    Module.finrank K
      (minusSubmod p n K ⧸ (baseSubmod p n K).comap (minusSubmod p n K).subtype) =
      (halfCycloOdd p n K).natDegree := by
  have hfd := (AdjoinRoot.powerBasis' (omegaPoly_monic hp n K)).finite
  have hsub := finrank_quot_of_le (baseSubmod_le_minusSubmod p n K)
  rw [finrank_baseSubmod hp n K, finrank_minusSubmod hp n K] at hsub
  rw [natDegree_halfCycloOdd]
  omega
private theorem omega_mul_relTrace_cyclo {p l n : ℕ} (hp : p.Prime) (hln : l < n)
    (R : Type*) [CommRing R] :
    omegaPoly p l R * cycloShift p (l + 1) R * relTracePoly p (l + 1) n R =
      omegaPoly p n R := by
  rw [← omegaPoly_succ_eq_mul_cycloShift hp l R]
  exact (omegaPoly_eq_mul_relTracePoly hp hln R).symm
private theorem prod_coprime_dvd {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    (S : Finset ℕ) (P : Polynomial K) (hdvd : ∀ k ∈ S, cycloShift p k K ∣ P) :
    (∏ k ∈ S, cycloShift p k K) ∣ P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop : IsCoprime (cycloShift p a K) (∏ k ∈ s, cycloShift p k K) :=
      IsCoprime.prod_right fun k hk ↦
        isCoprime_cycloShift_of_ne hp (fun heq ↦ has (by rwa [heq])) K
    exact hcop.mul_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hdvd k (Finset.mem_insert_of_mem hk))
private theorem dvd_of_relTrace_eq_zero {K : Type*} [Field K] {p l n : ℕ} (hp : p.Prime)
    (hl_lt : l < n) {P : Polynomial K}
    (hz : AdjoinRoot.mk (omegaPoly p n K)
      (omegaPoly p l K * relTracePoly p (l + 1) n K) *
      AdjoinRoot.mk (omegaPoly p n K) P = 0) :
    cycloShift p (l + 1) K ∣ P := by
  rw [← map_mul, AdjoinRoot.mk_eq_zero, ← omega_mul_relTrace_cyclo hp hl_lt K] at hz
  have hne : omegaPoly p l K * relTracePoly p (l + 1) n K ≠ 0 :=
    mul_ne_zero (omegaPoly_monic hp l K).ne_zero
      (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ cycloShift_monic p j K).ne_zero
  rw [mul_assoc, mul_comm (cycloShift p (l + 1) K) _, ← mul_assoc] at hz
  exact (mul_dvd_mul_iff_left hne).mp hz
/-- Kobayashi's Galois trace-jump characterization of $E^+_n$. -/
theorem mem_plusSubmod_iff_relTrace {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] (x : AdjoinRoot (omegaPoly p n K)) :
    x ∈ plusSubmod p n K ↔ ∀ l < n, Even l →
      AdjoinRoot.mk (omegaPoly p n K) (omegaPoly p l K * relTracePoly p (l + 1) n K) * x = 0 := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [mem_plusSubmod_iff, ← map_mul, AdjoinRoot.mk_eq_zero]
  constructor
  · intro hdvd0 l hln ⟨r, hr⟩
    subst hr
    rw [← omegaPlus_mul_halfCycloOdd hp n K,
      mul_dvd_mul_iff_left (omegaPlus_monic p n K).ne_zero] at hdvd0
    rw [← map_mul, AdjoinRoot.mk_eq_zero, ← omega_mul_relTrace_cyclo hp hln K]
    have hmem : r + r + 1 ∈ (Finset.Icc 1 n).filter Odd :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨r, by ring⟩⟩
    obtain ⟨Q, rfl⟩ := dvd_trans (Finset.dvd_prod_of_mem _ hmem) hdvd0
    exact ⟨Q, by ring⟩
  · intro htr
    rw [← omegaPlus_mul_halfCycloOdd hp n K,
      mul_dvd_mul_iff_left (omegaPlus_monic p n K).ne_zero, halfCycloOdd]
    refine prod_coprime_dvd hp _ P fun k hk ↦ ?_
    rcases Finset.mem_filter.mp hk with ⟨hkI, r, hr⟩
    rcases Finset.mem_Icc.mp hkI with ⟨_, hkn⟩
    subst hr
    exact dvd_of_relTrace_eq_zero hp (by omega) (htr (2 * r) (by omega) ⟨r, by omega⟩)
/-- Kobayashi's Galois trace-jump characterization of $E^-_n$. -/
theorem mem_minusSubmod_iff_relTrace {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] (x : AdjoinRoot (omegaPoly p n K)) :
    x ∈ minusSubmod p n K ↔ ∀ l < n, Odd l →
      AdjoinRoot.mk (omegaPoly p n K) (omegaPoly p l K * relTracePoly p (l + 1) n K) * x = 0 := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [mem_minusSubmod_iff, ← map_mul, AdjoinRoot.mk_eq_zero]
  constructor
  · intro hdvd0 l hln ⟨r, hr⟩
    subst hr
    rw [← omegaMinus_mul_halfCycloEven hp n K,
      mul_dvd_mul_iff_left (omegaMinus_monic p n K).ne_zero] at hdvd0
    rw [← map_mul, AdjoinRoot.mk_eq_zero, ← omega_mul_relTrace_cyclo hp hln K]
    have hmem : 2 * r + 1 + 1 ∈ (Finset.Icc 1 n).filter Even :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨r + 1, by ring⟩⟩
    obtain ⟨Q, rfl⟩ := dvd_trans (Finset.dvd_prod_of_mem _ hmem) hdvd0
    exact ⟨Q, by ring⟩
  · intro htr
    rw [← omegaMinus_mul_halfCycloEven hp n K,
      mul_dvd_mul_iff_left (omegaMinus_monic p n K).ne_zero, halfCycloEven]
    refine prod_coprime_dvd hp _ P fun k hk ↦ ?_
    rcases Finset.mem_filter.mp hk with ⟨hkI, r, hr⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkn⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
    exact dvd_of_relTrace_eq_zero hp (by omega) (htr m (by omega) ⟨r - 1, by omega⟩)
/-- Tower trace-jump sequence with Frobenius `phiMat`, sequence `seqVal`, and trace `stepTr`. -/
@[scoped ext]
structure ParityJump (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- Underlying $2 \times 2$ crystalline Frobenius matrix. -/
  phiMat : Matrix (Fin 2) (Fin 2) R
  /-- Tower sequence $(c_k)_{k \ge 0}$ in $M$. -/
  seqVal : ℕ → M
  /-- Step trace linear operator $\mathrm{Tr} : M \to_R M$. -/
  stepTr : M →ₗ[R] M
/-- Even-parity two-step jump condition $\mathrm{Tr}(c_k) = c_{k-2}$ with $\mathrm{Tr}(c_1) = 0$. -/
def isPlusJump {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (J : ParityJump R M) : Prop :=
  J.stepTr (J.seqVal 1) = 0 ∧ ∀ k : ℕ, 2 ≤ k → Even k → J.stepTr (J.seqVal k) = J.seqVal (k - 2)
/-- Odd-parity two-step jump condition $\mathrm{Tr}(c_k) = c_{k-2}$ with $\mathrm{Tr}(c_0) = 0$. -/
def isMinusJump {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (J : ParityJump R M) : Prop :=
  J.stepTr (J.seqVal 0) = 0 ∧ ∀ k : ℕ, 2 ≤ k → Odd k → J.stepTr (J.seqVal k) = J.seqVal (k - 2)
@[scoped simp] theorem isPlusJump_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (J : ParityJump R M) : isPlusJump J ↔ J.stepTr (J.seqVal 1) = 0 ∧
      ∀ k : ℕ, 2 ≤ k → Even k → J.stepTr (J.seqVal k) = J.seqVal (k - 2) := Iff.rfl
@[scoped simp] theorem isMinusJump_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (J : ParityJump R M) : isMinusJump J ↔ J.stepTr (J.seqVal 0) = 0 ∧
      ∀ k : ℕ, 2 ≤ k → Odd k → J.stepTr (J.seqVal k) = J.seqVal (k - 2) := Iff.rfl
/-- Constructor for a non-scalar rational Frobenius even-parity jump sequence at parameter $p$. -/
noncomputable def mkPlusJump (p : ℚ) : ParityJump ℚ (Fin 2 → ℚ) :=
  ⟨frobMat p, fun k ↦ if k % 2 = 0 then
      (frobInv p ^ (k / 2)).mulVec (Function.const (Fin 2) 1) else 0,
    Matrix.toLin' (frobMat p)⟩
/-- Constructor for a non-scalar rational Frobenius odd-parity jump sequence at parameter $p$. -/
noncomputable def mkMinusJump (p : ℚ) : ParityJump ℚ (Fin 2 → ℚ) :=
  ⟨frobMat p, fun k ↦ if k % 2 = 1 then
      (frobInv p ^ (k / 2)).mulVec (Function.const (Fin 2) 1) else 0,
    Matrix.toLin' (frobMat p)⟩
/-- Closed non-scalar plus-jump producer at $p = 3$. -/
noncomputable def plusJumpThree : ParityJump ℚ (Fin 2 → ℚ) := mkPlusJump 3
/-- Closed non-scalar minus-jump producer at $p = 5$. -/
noncomputable def minusJumpFive : ParityJump ℚ (Fin 2 → ℚ) := mkMinusJump 5
/-- Counterfactual parity-mismatched jump sequence at $p = 3$ where $\mathrm{Tr}(c_2) \neq c_0$. -/
noncomputable def badPlusJump : ParityJump ℚ (Fin 2 → ℚ) :=
  ⟨frobMat 3, Function.const ℕ (Function.const (Fin 2) 1), Matrix.toLin' (frobMat 3)⟩
@[scoped simp] theorem mkPlusJump_phiMat (p : ℚ) : (mkPlusJump p).phiMat = frobMat p := rfl
@[scoped simp] theorem mkMinusJump_phiMat (p : ℚ) : (mkMinusJump p).phiMat = frobMat p := rfl
/-- Definitional equation for `badPlusJump`. -/
theorem badPlusJump_def : badPlusJump =
    ⟨frobMat 3, Function.const ℕ (Function.const (Fin 2) 1), Matrix.toLin' (frobMat 3)⟩ := rfl
private theorem isPlusJump_mkPlusJump {p : ℚ} (hp : p ≠ 0) : isPlusJump (mkPlusJump p) := by
  refine ⟨by simp [mkPlusJump], fun k hk2 ⟨m, hm⟩ ↦ ?_⟩
  subst hm
  simp only [mkPlusJump, show (m + m) % 2 = 0 by omega, show (m + m - 2) % 2 = 0 by omega,
    ↓reduceIte, show (m + m) / 2 = (m - 1) + 1 by omega, show (m + m - 2) / 2 = m - 1 by omega,
    Matrix.toLin'_apply, pow_succ', Matrix.mulVec_mulVec, ← mul_assoc, frobMat_mul_frobInv hp,
    one_mul]
private theorem isMinusJump_mkMinusJump {p : ℚ} (hp : p ≠ 0) : isMinusJump (mkMinusJump p) := by
  refine ⟨by simp [mkMinusJump], fun k hk2 ⟨m, hm⟩ ↦ ?_⟩
  subst hm
  simp only [mkMinusJump, show (2 * m + 1) % 2 = 1 by omega,
    show (2 * m + 1 - 2) % 2 = 1 by omega, ↓reduceIte,
    show (2 * m + 1) / 2 = (m - 1) + 1 by omega, show (2 * m + 1 - 2) / 2 = m - 1 by omega,
    Matrix.toLin'_apply, pow_succ', Matrix.mulVec_mulVec, ← mul_assoc, frobMat_mul_frobInv hp,
    one_mul]
/-- Closed `0`-binder witness for `isPlusJump` at $p = 3$. -/
theorem isPlusJump_plusJumpThree : isPlusJump plusJumpThree := isPlusJump_mkPlusJump (by norm_num)
/-- Closed `0`-binder witness for `isMinusJump` at $p = 5$. -/
theorem isMinusJump_minusJumpFive : isMinusJump minusJumpFive :=
  isMinusJump_mkMinusJump (by norm_num)
/-- Standard symplectic Tate pairing $\langle u, v \rangle = u_0 v_1 - u_1 v_0$ on $A^2$. -/
def tatePair {A : Type*} [CommRing A] (u v : Fin 2 → A) : A := u 0 * v 1 - u 1 * v 0
/-- Orthogonal complement submodule $W^\perp \subseteq A^2$ with respect to `tatePair`. -/
def tateOrth {A : Type*} [CommRing A] (W : Submodule A (Fin 2 → A)) :
    Submodule A (Fin 2 → A) where
  carrier := {v | ∀ w ∈ W, tatePair w v = 0}
  add_mem' {x y} hx hy w hw := by
    have hadd : tatePair w (x + y) = tatePair w x + tatePair w y := by
      simp only [tatePair, Pi.add_apply]
      ring
    rw [hadd, hx w hw, hy w hw, add_zero]
  zero_mem' := by simp [tatePair]
  smul_mem' c {x} hx w hw := by
    have hsmul : tatePair w (c • x) = c * tatePair w x := by
      simp only [tatePair, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul, hx w hw, mul_zero]
/-- Signed Coleman linear functional on $K[T]^2$. -/
noncomputable def colemanForm (p n : ℕ) (K : Type*) [Field K] :
    (Fin 2 → Polynomial K) →ₗ[Polynomial K] Polynomial K where
  toFun u := halfCycloOdd p n K * u 0 - halfCycloEven p n K * u 1
  map_add' u v := by
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Kernel submodule $\ker \mathrm{Col}_n \subseteq K[T]^2$ of `colemanForm`. -/
noncomputable def colemanKer (p n : ℕ) (K : Type*) [Field K] :
    Submodule (Polynomial K) (Fin 2 → Polynomial K) := LinearMap.ker (colemanForm p n K)
/-- Alternating symmetry `tatePair u v = - tatePair v u`. -/
theorem tatePair_swap {A : Type*} [CommRing A] (u v : Fin 2 → A) :
    tatePair u v = -tatePair v u := by
  simp only [tatePair]
  ring
@[scoped simp] theorem colemanForm_apply (p n : ℕ) (K : Type*) [Field K]
    (u : Fin 2 → Polynomial K) :
    colemanForm p n K u = halfCycloOdd p n K * u 0 - halfCycloEven p n K * u 1 := rfl
@[scoped simp] theorem mem_colemanKer_iff (p n : ℕ) (K : Type*) [Field K]
    (u : Fin 2 → Polynomial K) :
    u ∈ colemanKer p n K ↔ halfCycloOdd p n K * u 0 = halfCycloEven p n K * u 1 := by
  rw [colemanKer, LinearMap.mem_ker, colemanForm_apply, sub_eq_zero]
/-- Exact Lagrangian self-duality $(\ker \mathrm{Col}_n)^\perp = \ker \mathrm{Col}_n$. -/
theorem tateOrth_colemanKer {p : ℕ} (hp : p.Prime) (n : ℕ)
    (K : Type*) [Field K] [CharZero K] :
    tateOrth (colemanKer p n K) = colemanKer p n K := by
  ext v
  change (∀ w ∈ colemanKer p n K, tatePair w v = 0) ↔ v ∈ colemanKer p n K
  rw [mem_colemanKer_iff]
  constructor
  · intro hv
    let g : Fin 2 → Polynomial K :=
      fun i ↦ if i = 0 then halfCycloEven p n K else halfCycloOdd p n K
    have hg_mem : g ∈ colemanKer p n K := by
      rw [mem_colemanKer_iff]
      simp only [g, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one]
      ring
    have hg := hv g hg_mem
    simp only [tatePair, g, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_succ_ne_one, sub_eq_zero] at hg
    exact hg.symm
  · intro hv w hw
    rw [mem_colemanKer_iff] at hw
    obtain ⟨a, b, hab⟩ := isCoprime_halfCyclo hp n K
    have hw0 : w 0 = (a * w 0 + b * w 1) * halfCycloEven p n K := by
      calc w 0 = (a * halfCycloEven p n K + b * halfCycloOdd p n K) * w 0 := by rw [hab, one_mul]
        _ = a * halfCycloEven p n K * w 0 + b * (halfCycloOdd p n K * w 0) := by ring
        _ = (a * w 0 + b * w 1) * halfCycloEven p n K := by
          rw [hw]
          ring
    have hw1 : w 1 = (a * w 0 + b * w 1) * halfCycloOdd p n K := by
      calc w 1 = (a * halfCycloEven p n K + b * halfCycloOdd p n K) * w 1 := by rw [hab, one_mul]
        _ = a * (halfCycloEven p n K * w 1) + b * halfCycloOdd p n K * w 1 := by ring
        _ = (a * w 0 + b * w 1) * halfCycloOdd p n K := by
          rw [← hw]
          ring
    calc tatePair w v = w 0 * v 1 - w 1 * v 0 := rfl
      _ = (a * w 0 + b * w 1) * halfCycloEven p n K * v 1 -
            (a * w 0 + b * w 1) * halfCycloOdd p n K * v 0 :=
        congrArg₂ (· - ·) (congrArg (· * v 1) hw0) (congrArg (· * v 0) hw1)
      _ = (a * w 0 + b * w 1) * (halfCycloEven p n K * v 1 - halfCycloOdd p n K * v 0) := by ring
      _ = 0 := by rw [hv, sub_self, mul_zero]

/-! ### 4. Pollack's Logarithmic Regulator Matrix and Signed Coleman Splitting -/

/-- Pollack's $2 \times 2$ logarithmic regulator matrix $P_n(p, T)$. -/
noncomputable def pollackMat (p n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then halfCycloEven p n R else -halfCycloOdd p n R)
    else (if j = 0 then (p : Polynomial R) * halfCycloEven p n R else halfCycloOdd p n R)
/-- Adjugate Coleman projector matrix $C_n(p, T)$. -/
noncomputable def colemanAdj (p n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  Matrix.of fun i j ↦
    if i = 0 then halfCycloOdd p n R
    else (if j = 0 then -(p : Polynomial R) * halfCycloEven p n R else halfCycloEven p n R)
/-- Algebraic record for Pollack's signed $p$-adic decomposition. -/
@[scoped ext]
structure PollackSplit (R : Type*) [CommRing R] where
  /-- Supersingular prime $p$. -/
  primeNat : ℕ
  /-- Cyclotomic tower level $n$. -/
  levelNat : ℕ
  /-- Underlying $2 \times 2$ crystalline Frobenius matrix $\varphi$. -/
  phiMat : Matrix (Fin 2) (Fin 2) R
  /-- Bounded plus Iwasawa factor $L_p^+(f, T)$ or $z_p^+(T)$. -/
  plusPart : Polynomial R
  /-- Bounded minus Iwasawa factor $L_p^-(f, T)$ or $z_p^-(T)$. -/
  minusPart : Polynomial R
/-- Column vector $(z^+, z^-) \in R[T]^2$ of a `PollackSplit`. -/
noncomputable def splitVec {R : Type*} [CommRing R] (S : PollackSplit R) :
    Fin 2 → Polynomial R := fun i ↦ if i = 0 then S.plusPart else S.minusPart
/-- Perrin-Riou / Amice–Vélu regulator image $P_n(p, T) (z^+, z^-)^T \in R[T]^2$. -/
noncomputable def regImage {R : Type*} [CommRing R] (S : PollackSplit R) :
    Fin 2 → Polynomial R := (pollackMat S.primeNat S.levelNat R).mulVec (splitVec S)
/-- Plus Coleman extractor $\mathrm{Col}^+(v) = v_0 + v_1$. -/
noncomputable def colPlus {R : Type*} [CommRing R] (v : Fin 2 → Polynomial R) : Polynomial R :=
  v 0 + v 1
/-- Minus Coleman extractor $\mathrm{Col}^-_p(v) = v_1 - p v_0$. -/
noncomputable def colMinus {R : Type*} [CommRing R] (p : R) (v : Fin 2 → Polynomial R) :
    Polynomial R := v 1 - Polynomial.C p * v 0
/-- Slope-normalized special value at $T = 0$ dividing by $p^{n/2}$ and $p^{(n+1)/2}$. -/
noncomputable def normEvalZero {K : Type*} [Field K] (S : PollackSplit K) : K :=
  ((halfCycloEven S.primeNat S.levelNat K * S.plusPart).eval 0) /
      ((S.primeNat : K) ^ (S.levelNat / 2)) -
    ((halfCycloOdd S.primeNat S.levelNat K * S.minusPart).eval 0) /
      ((S.primeNat : K) ^ ((S.levelNat + 1) / 2))
/-- Well-formedness predicate for a non-vanishing supersingular Pollack decomposition. -/
def isPollackSplit {R : Type*} [CommRing R] (S : PollackSplit R) : Prop :=
  Nat.Prime S.primeNat ∧ S.phiMat = frobMat (S.primeNat : R) ∧
    S.plusPart.eval 0 ≠ 0 ∧ S.minusPart.eval 0 ≠ 0
/-- Closed non-scalar Pollack decomposition producer at $p = 3, n = 2$. -/
noncomputable def splitThree : PollackSplit ℤ :=
  ⟨3, 2, frobMat 3, Polynomial.X + 1, Polynomial.X + 2⟩
/-- Closed non-scalar Pollack decomposition producer at $p = 7, n = 3$. -/
noncomputable def splitSeven : PollackSplit ℤ :=
  ⟨7, 3, frobMat 7, Polynomial.X ^ 2 + 1, Polynomial.X + 3⟩
/-- Exceptional rank-one counterfactual Pollack record at $p = 3$ with $L_p^+(f, 0) = 0$. -/
noncomputable def badSplit : PollackSplit ℤ := ⟨3, 2, frobMat 3, Polynomial.X, Polynomial.X + 1⟩
@[scoped simp] theorem isPollackSplit_iff {R : Type*} [CommRing R] (S : PollackSplit R) :
    isPollackSplit S ↔ Nat.Prime S.primeNat ∧ S.phiMat = frobMat (S.primeNat : R) ∧
      S.plusPart.eval 0 ≠ 0 ∧ S.minusPart.eval 0 ≠ 0 := Iff.rfl
@[scoped simp] theorem splitVec_zero {R : Type*} [CommRing R] (S : PollackSplit R) :
    splitVec S 0 = S.plusPart := rfl
@[scoped simp] theorem colemanAdj_zero_zero (p n : ℕ) (R : Type*) [CommRing R] :
    colemanAdj p n R 0 0 = halfCycloOdd p n R := rfl
/-- Determinant identity $\det P_n(p, T) = (p + 1) \widetilde{\omega}_n^+(T)
\widetilde{\omega}_n^-(T)$. -/
theorem det_pollackMat (p n : ℕ) (R : Type*) [CommRing R] :
    (pollackMat p n R).det =
      ((p : Polynomial R) + 1) * halfCycloEven p n R * halfCycloOdd p n R := by
  rw [Matrix.det_fin_two]
  simp only [pollackMat, Fin.isValue, Matrix.of_apply, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_succ_ne_one]
  ring
/-- Left adjugate identity $C_n(p, T) P_n(p, T) = \det P_n(p, T) \cdot I_2$. -/
theorem colemanAdj_mul_pollackMat (p n : ℕ) (R : Type*) [CommRing R] :
    colemanAdj p n R * pollackMat p n R =
      (pollackMat p n R).det • (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) := by
  rw [det_pollackMat]
  refine mat2_eq ?_ ?_ ?_ ?_
  · simp only [colemanAdj, pollackMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  · simp only [colemanAdj, pollackMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one,
      Matrix.smul_apply, Matrix.one_apply_ne, ne_eq, not_false_eq_true, smul_zero]
    ring
  · simp only [colemanAdj, pollackMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
      Matrix.smul_apply, Matrix.one_apply_ne, ne_eq, not_false_eq_true, smul_zero]
    ring
  · simp only [colemanAdj, pollackMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
@[scoped simp] theorem colPlus_regImage {R : Type*} [CommRing R] (S : PollackSplit R) :
    colPlus (regImage S) =
      ((S.primeNat : Polynomial R) + 1) * halfCycloEven S.primeNat S.levelNat R * S.plusPart := by
  simp only [colPlus, regImage, pollackMat, splitVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_succ_ne_one]
  ring
@[scoped simp] theorem colMinus_regImage {R : Type*} [CommRing R] (S : PollackSplit R) :
    colMinus (S.primeNat : R) (regImage S) =
      ((S.primeNat : Polynomial R) + 1) * halfCycloOdd S.primeNat S.levelNat R * S.minusPart := by
  simp only [colMinus, regImage, pollackMat, splitVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_succ_ne_one, Polynomial.C_eq_natCast]
  ring
/-- Cancellation of unbounded $p^{\lfloor n/2 \rfloor}$ and $p^{\lceil n/2 \rceil}$ slope
denominators in `normEvalZero` at $T = 0$. -/
theorem normEvalZero_eq {K : Type*} [Field K] [CharZero K] (S : PollackSplit K)
    (hp : S.primeNat.Prime) : normEvalZero S = S.plusPart.eval 0 - S.minusPart.eval 0 := by
  have hp0 : (S.primeNat : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [normEvalZero, Polynomial.eval_mul, Polynomial.eval_mul,
    eval_zero_halfCycloEven hp S.levelNat K, eval_zero_halfCycloOdd hp S.levelNat K,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hp0), mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
/-- Definitional equation for `badSplit`. -/
theorem badSplit_def : badSplit = ⟨3, 2, frobMat 3, Polynomial.X, Polynomial.X + 1⟩ := rfl
/-- Closed `0`-binder witness for `isPollackSplit` at $p = 3$. -/
theorem isPollackSplit_splitThree : isPollackSplit splitThree :=
  ⟨by norm_num [splitThree], rfl, by simp [splitThree], by simp [splitThree]⟩
/-- Closed `0`-binder witness for `isPollackSplit` at $p = 7$. -/
theorem isPollackSplit_splitSeven : isPollackSplit splitSeven :=
  ⟨by norm_num [splitSeven], rfl, by simp [splitSeven], by simp [splitSeven]⟩

/-! ### 5. Supersingular Signed Control and Selmer Finiteness Descent -/

/-- Algebraic record for supersingular signed Iwasawa control and main-conjecture descent. -/
@[scoped ext]
structure SignedControl (R : Type*) [CommRing R] where
  /-- Supersingular prime $p$. -/
  primeNat : ℕ
  /-- Underlying $2 \times 2$ crystalline Frobenius matrix $\varphi$. -/
  phiMat : Matrix (Fin 2) (Fin 2) R
  /-- Characteristic generator $F^+(T)$ of the Pontryagin dual $X^+(\mathbb{Q}_\infty)$. -/
  charPlus : Polynomial R
  /-- Characteristic generator $F^-(T)$ of the Pontryagin dual $X^-(\mathbb{Q}_\infty)$. -/
  charMinus : Polynomial R
  /-- Pollack's bounded plus $p$-adic $L$-function $L_p^+(f, T)$. -/
  padicPlus : Polynomial R
  /-- Pollack's bounded minus $p$-adic $L$-function $L_p^-(f, T)$. -/
  padicMinus : Polynomial R
/-- Level-$n$ signed plus coinvariant ideal $(F^+(T), \omega_n^+(T)) \subseteq R[T]$. -/
noncomputable def coinvPlus {R : Type*} [CommRing R] (C : SignedControl R) (n : ℕ) :
    Ideal (Polynomial R) := Ideal.span {C.charPlus, omegaPlus C.primeNat n R}
/-- Level-$n$ signed minus coinvariant ideal $(F^-(T), \omega_n^-(T)) \subseteq R[T]$. -/
noncomputable def coinvMinus {R : Type*} [CommRing R] (C : SignedControl R) (n : ℕ) :
    Ideal (Polynomial R) := Ideal.span {C.charMinus, omegaMinus C.primeNat n R}
/-- Level-$n$ full $\Gamma_n$-coinvariant ideal $(F^+(T), \omega_n(T)) \subseteq R[T]$. -/
noncomputable def fullPlus {R : Type*} [CommRing R] (C : SignedControl R) (n : ℕ) :
    Ideal (Polynomial R) := Ideal.span {C.charPlus, omegaPoly C.primeNat n R}
/-- The $\omega$-torsion submodule $\mathrm{Hom}_R(X, D)[\omega]$. -/
def omegaTors {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] (ω : X →ₗ[R] X)
    (D : Type*) [AddCommGroup D] [Module R D] : Submodule R (X →ₗ[R] D) where
  carrier := {φ | ∀ x : X, φ (ω x) = 0}
  add_mem' {φ ψ} hφ hψ x := by simp only [LinearMap.add_apply, hφ x, hψ x, add_zero]
  zero_mem' _x := rfl
  smul_mem' c {φ} hφ x := by simp only [LinearMap.smul_apply, hφ x, smul_zero]
/-- Duality isomorphism $\mathrm{Hom}_R(X/\omega X, D) \simeq_R \mathrm{Hom}_R(X,D)[\omega]$. -/
def torsEquiv {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] (ω : X →ₗ[R] X)
    (D : Type*) [AddCommGroup D] [Module R D] :
    ((X ⧸ LinearMap.range ω) →ₗ[R] D) ≃ₗ[R] omegaTors ω D where
  toFun ψ :=
    ⟨ψ.comp (Submodule.mkQ (LinearMap.range ω)), fun x ↦ by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range.mpr ⟨x, rfl⟩), map_zero]⟩
  invFun φ := (LinearMap.range ω).liftQ φ.val (by
    rintro _ ⟨x, rfl⟩
    exact φ.property x)
  left_inv ψ := by
    ext x
    rfl
  right_inv _φ := Subtype.ext (LinearMap.ext fun _x ↦ rfl)
  map_add' _φ _ψ := Subtype.ext (LinearMap.ext fun _x ↦ rfl)
  map_smul' _c _φ := Subtype.ext (LinearMap.ext fun _x ↦ rfl)
@[scoped simp] theorem torsEquiv_apply {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (ω : X →ₗ[R] X) (D : Type*) [AddCommGroup D] [Module R D]
    (ψ : (X ⧸ LinearMap.range ω) →ₗ[R] D) (x : X) :
    (torsEquiv ω D ψ).val x = ψ (Submodule.Quotient.mk x) := rfl
@[scoped simp] theorem mem_omegaTors_iff {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (ω : X →ₗ[R] X) {D : Type*} [AddCommGroup D] [Module R D] (φ : X →ₗ[R] D) :
    φ ∈ omegaTors ω D ↔ ∀ x : X, φ (ω x) = 0 := Iff.rfl
/-- Inclusion `fullPlus C n ≤ coinvPlus C n` for prime `C.primeNat`. -/
theorem fullPlus_le_coinvPlus {R : Type*} [CommRing R] (C : SignedControl R)
    (hp : C.primeNat.Prime) (n : ℕ) : fullPlus C n ≤ coinvPlus C n := by
  rw [fullPlus, Ideal.span_le]
  intro f hf
  rcases Set.mem_insert_iff.mp hf with rfl | hf1
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hf1]
    obtain ⟨q, hq⟩ := omegaPlus_dvd_omegaPoly hp n R
    rw [hq]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
/-- Level-$n$ plus control projection from `fullPlus` to `coinvPlus`. -/
noncomputable def ctrlHomPlus {R : Type*} [CommRing R] (C : SignedControl R)
    (hp : C.primeNat.Prime) (n : ℕ) :
    (Polynomial R ⧸ fullPlus C n) →+* (Polynomial R ⧸ coinvPlus C n) :=
  Ideal.quotientMap (coinvPlus C n) (RingHom.id (Polynomial R))
    (by simpa using fullPlus_le_coinvPlus C hp n)
/-- Surjectivity of `ctrlHomPlus` on level-$n$ coinvariants. -/
theorem ctrlHomPlus_surjective {R : Type*} [CommRing R] (C : SignedControl R)
    (hp : C.primeNat.Prime) (n : ℕ) : Function.Surjective (ctrlHomPlus C hp n) :=
  Ideal.quotientMap_surjective Function.surjective_id
@[scoped simp] theorem coinvPlus_zero_eq_fullPlus_zero {R : Type*} [CommRing R]
    (C : SignedControl R) : coinvPlus C 0 = fullPlus C 0 := by simp [coinvPlus, fullPlus]
/-- Base-layer ($n = 0$) branch coincidence `coinvPlus C 0 = coinvMinus C 0`. -/
theorem coinvPlus_zero_eq_coinvMinus_zero {R : Type*} [CommRing R] (C : SignedControl R)
    (h : C.charPlus = C.charMinus) : coinvPlus C 0 = coinvMinus C 0 := by
  simp [coinvPlus, coinvMinus, h]
/-- Ring isomorphism $R[T] / (F(T), T) \simeq^{+*} R / (F(0))$ induced by evaluation at $T = 0$. -/
noncomputable def quotEvalEquiv {R : Type*} [CommRing R] (F : Polynomial R) :
    (Polynomial R ⧸ Ideal.span {F, Polynomial.X}) ≃+* (R ⧸ Ideal.span {F.eval 0}) :=
  let φ : Polynomial R →+* R ⧸ Ideal.span {F.eval 0} :=
    (Ideal.Quotient.mk (Ideal.span {F.eval 0})).comp (Polynomial.evalRingHom 0)
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Polynomial.C r, by simp [φ]⟩
  have hXdvd : ∀ G : Polynomial R, Polynomial.X ∣ G - Polynomial.C (G.eval 0) := fun G ↦
    Polynomial.X_dvd_iff.mpr (by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero,
        sub_self])
  have hker : RingHom.ker φ = Ideal.span {F, Polynomial.X} := by
    ext P
    simp only [RingHom.mem_ker, φ, RingHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Ideal.mem_span_pair]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨A, B, hAB⟩ ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hXdvd P
      obtain ⟨qF, hqF⟩ := hXdvd F
      refine ⟨Polynomial.C c, q - Polynomial.C c * qF, ?_⟩
      calc Polynomial.C c * F + (q - Polynomial.C c * qF) * Polynomial.X
          = Polynomial.C c * F + Polynomial.X * q - Polynomial.C c * (Polynomial.X * qF) := by ring
        _ = Polynomial.C c * F + (P - Polynomial.C (P.eval 0)) -
              Polynomial.C c * (F - Polynomial.C (F.eval 0)) := by rw [← hq, ← hqF]
        _ = P := by
              rw [hc, map_mul]
              ring
    · have hev := congrArg (Polynomial.eval 0) hAB
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, mul_zero,
        add_zero] at hev
      exact ⟨A.eval 0, hev.symm.trans (mul_comm _ _)⟩
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
@[scoped simp] theorem quotEvalEquiv_mk {R : Type*} [CommRing R] (F P : Polynomial R) :
    quotEvalEquiv F (Ideal.Quotient.mk (Ideal.span {F, Polynomial.X}) P) =
      Ideal.Quotient.mk (Ideal.span {F.eval 0}) (P.eval 0) := rfl
/-- Base-layer ($n = 0$) plus control ring isomorphism onto $R / (F^+(0))$. -/
noncomputable def basePlusEquiv {R : Type*} [CommRing R] (C : SignedControl R) :
    (Polynomial R ⧸ coinvPlus C 0) ≃+* (R ⧸ Ideal.span {C.charPlus.eval 0}) :=
  (Ideal.quotEquivOfEq (by simp [coinvPlus])).trans (quotEvalEquiv C.charPlus)
/-- Base-layer ($n = 0$) minus control ring isomorphism onto $R / (F^-(0))$. -/
noncomputable def baseMinusEquiv {R : Type*} [CommRing R] (C : SignedControl R) :
    (Polynomial R ⧸ coinvMinus C 0) ≃+* (R ⧸ Ideal.span {C.charMinus.eval 0}) :=
  (Ideal.quotEquivOfEq (by simp [coinvMinus])).trans (quotEvalEquiv C.charMinus)
@[scoped simp] theorem basePlusEquiv_mk {R : Type*} [CommRing R] (C : SignedControl R)
    (P : Polynomial R) : basePlusEquiv C (Ideal.Quotient.mk (coinvPlus C 0) P) =
      Ideal.Quotient.mk (Ideal.span {C.charPlus.eval 0}) (P.eval 0) := rfl
@[scoped simp] theorem baseMinusEquiv_mk {R : Type*} [CommRing R] (C : SignedControl R)
    (P : Polynomial R) : baseMinusEquiv C (Ideal.Quotient.mk (coinvMinus C 0) P) =
      Ideal.Quotient.mk (Ideal.span {C.charMinus.eval 0}) (P.eval 0) := rfl
/-- Supersingular prime and Frobenius realization predicate for `SignedControl`. -/
def isSupersingCtrl {R : Type*} [CommRing R] (C : SignedControl R) : Prop :=
  Nat.Prime C.primeNat ∧ C.phiMat = frobMat (C.primeNat : R)
@[scoped simp]
theorem isSupersingCtrl_iff {R : Type*} [CommRing R] (C : SignedControl R) :
    isSupersingCtrl C ↔ Nat.Prime C.primeNat ∧ C.phiMat = frobMat (C.primeNat : R) := Iff.rfl
/-- Signed characteristic-to-$L$-function divisibility predicate $F^\pm \mid L_p^\pm$. -/
def isSignedDivisible {R : Type*} [CommRing R] (C : SignedControl R) : Prop :=
  C.charPlus ∣ C.padicPlus ∧ C.charMinus ∣ C.padicMinus
@[scoped simp]
theorem isSignedDivisible_iff {R : Type*} [CommRing R] (C : SignedControl R) :
    isSignedDivisible C ↔ C.charPlus ∣ C.padicPlus ∧ C.charMinus ∣ C.padicMinus := Iff.rfl
/-- Signed Iwasawa Main Conjecture divisibility predicate $\mathrm{char}(X^\pm) \mid L_p^\pm(f)$. -/
def isSignedMain {R : Type*} [CommRing R] (C : SignedControl R) : Prop :=
  isSupersingCtrl C ∧ isSignedDivisible C
@[scoped simp]
theorem isSignedMain_iff {R : Type*} [CommRing R] (C : SignedControl R) :
    isSignedMain C ↔ isSupersingCtrl C ∧ isSignedDivisible C := Iff.rfl
private theorem eval_zero_charPlus_dvd {R : Type*} [CommRing R] {C : SignedControl R}
    (hM : isSignedMain C) : C.charPlus.eval 0 ∣ C.padicPlus.eval 0 :=
  let ⟨q, hq⟩ := hM.2.1
  ⟨q.eval 0, by rw [hq, Polynomial.eval_mul]⟩
private theorem eval_zero_charMinus_dvd {R : Type*} [CommRing R] {C : SignedControl R}
    (hM : isSignedMain C) : C.charMinus.eval 0 ∣ C.padicMinus.eval 0 :=
  let ⟨q, hq⟩ := hM.2.2
  ⟨q.eval 0, by rw [hq, Polynomial.eval_mul]⟩
private theorem finite_int_quot_of_ne_zero {a : ℤ} (ha : a ≠ 0) : Finite (ℤ ⧸ Ideal.span {a}) :=
  have : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
  Finite.of_equiv (ZMod a.natAbs) (Int.quotientSpanEquivZMod a).symm.toEquiv
/-- Finiteness of base plus coinvariants from `isSignedMain` and $L_p^+(f, 0) \neq 0$. -/
theorem finite_base_plus_of_isSignedMain {C : SignedControl ℤ} (hM : isSignedMain C)
    (hL : C.padicPlus.eval 0 ≠ 0) : Finite (Polynomial ℤ ⧸ coinvPlus C 0) :=
  have := finite_int_quot_of_ne_zero fun hz ↦
    hL (zero_dvd_iff.mp ((dvd_of_eq hz.symm).trans (eval_zero_charPlus_dvd hM)))
  Finite.of_equiv _ (basePlusEquiv C).symm.toEquiv
/-- Finiteness of base minus coinvariants from `isSignedMain` and $L_p^-(f, 0) \neq 0$. -/
theorem finite_base_minus_of_isSignedMain {C : SignedControl ℤ} (hM : isSignedMain C)
    (hL : C.padicMinus.eval 0 ≠ 0) : Finite (Polynomial ℤ ⧸ coinvMinus C 0) :=
  have := finite_int_quot_of_ne_zero fun hz ↦
    hL (zero_dvd_iff.mp ((dvd_of_eq hz.symm).trans (eval_zero_charMinus_dvd hM)))
  Finite.of_equiv _ (baseMinusEquiv C).symm.toEquiv
/-- Guarded positivity and exact base Selmer coinvariant cardinality $|F^+(0)|$. -/
theorem natCard_coinvPlus_zero (C : SignedControl ℤ)
    [Finite (Polynomial ℤ ⧸ coinvPlus C 0)] :
    0 < Nat.card (Polynomial ℤ ⧸ coinvPlus C 0) ∧
      Nat.card (Polynomial ℤ ⧸ coinvPlus C 0) = (C.charPlus.eval 0).natAbs := by
  refine ⟨Nat.card_pos, ?_⟩
  rw [Nat.card_congr (basePlusEquiv C).toEquiv,
    Nat.card_congr (Int.quotientSpanEquivZMod (C.charPlus.eval 0)).toEquiv]
  exact Nat.card_zmod (C.charPlus.eval 0).natAbs
/-- Guarded Birch–Swinnerton-Dyer / Iwasawa order divisibility at $T = 0$. -/
theorem natCard_coinvPlus_dvd_padic {C : SignedControl ℤ} (hM : isSignedMain C)
    [Finite (Polynomial ℤ ⧸ coinvPlus C 0)] :
    0 < Nat.card (Polynomial ℤ ⧸ coinvPlus C 0) ∧
      Nat.card (Polynomial ℤ ⧸ coinvPlus C 0) ∣ (C.padicPlus.eval 0).natAbs := by
  obtain ⟨hpos, hcard⟩ := natCard_coinvPlus_zero C
  exact ⟨hpos, hcard ▸ Int.natAbs_dvd_natAbs.mpr (eval_zero_charPlus_dvd hM)⟩
/-- Closed non-scalar signed control producer at $p = 3$. -/
noncomputable def ctrlThree : SignedControl ℤ :=
  ⟨3, frobMat 3, Polynomial.X + 2, Polynomial.X + 2,
    (Polynomial.X + 2) * (Polynomial.X + 1), (Polynomial.X + 2) * (2 * Polynomial.X + 3)⟩
/-- Closed non-scalar signed control producer at $p = 5$. -/
noncomputable def ctrlFive : SignedControl ℤ :=
  ⟨5, frobMat 5, Polynomial.X + 3, Polynomial.X + 3,
    (Polynomial.X + 3) * (Polynomial.X + 2), (Polynomial.X + 3) * (Polynomial.X + 4)⟩
/-- Rank-one counterfactual signed control record at $p = 3$ where $L_p^\pm(f, 0) = 0$. -/
noncomputable def rankOneCtrl : SignedControl ℤ :=
  ⟨3, frobMat 3, Polynomial.X, Polynomial.X,
    Polynomial.X * (Polynomial.X + 1), Polynomial.X * (Polynomial.X + 2)⟩
/-- Non-divisible counterfactual control record at $p = 3$. -/
noncomputable def undivCtrl : SignedControl ℤ :=
  ⟨3, frobMat 3, Polynomial.X + 2, Polynomial.X + 2, Polynomial.X + 1, Polynomial.X + 1⟩
/-- Definitional equation for `undivCtrl`. -/
theorem undivCtrl_def :
    undivCtrl = ⟨3, frobMat 3, Polynomial.X + 2, Polynomial.X + 2,
      Polynomial.X + 1, Polynomial.X + 1⟩ := rfl
/-- Closed `0`-binder witness for `isSignedMain` at $p = 3$. -/
theorem isSignedMain_ctrlThree : isSignedMain ctrlThree :=
  ⟨⟨by norm_num [ctrlThree], rfl⟩, ⟨⟨Polynomial.X + 1, rfl⟩, ⟨2 * Polynomial.X + 3, rfl⟩⟩⟩
/-- Closed `0`-binder witness for `isSignedMain` at $p = 5$. -/
theorem isSignedMain_ctrlFive : isSignedMain ctrlFive :=
  ⟨⟨by norm_num [ctrlFive], rfl⟩, ⟨⟨Polynomial.X + 2, rfl⟩, ⟨Polynomial.X + 4, rfl⟩⟩⟩
/-- Closed `0`-binder witness for `isSupersingCtrl` at $p = 3$. -/
theorem isSupersingCtrl_ctrlThree : isSupersingCtrl ctrlThree := isSignedMain_ctrlThree.1
/-- Closed `0`-binder witness for `isSupersingCtrl` at $p = 5$. -/
theorem isSupersingCtrl_ctrlFive : isSupersingCtrl ctrlFive := isSignedMain_ctrlFive.1
/-- Closed `0`-binder witness for `isSignedDivisible` at $p = 3$. -/
theorem isSignedDivisible_ctrlThree : isSignedDivisible ctrlThree := isSignedMain_ctrlThree.2
/-- Closed `0`-binder witness for `isSignedDivisible` at $p = 5$. -/
theorem isSignedDivisible_ctrlFive : isSignedDivisible ctrlFive := isSignedMain_ctrlFive.2
/-- Closed `0`-binder witness that `rankOneCtrl` still satisfies `isSignedMain`. -/
theorem isSignedMain_rankOneCtrl : isSignedMain rankOneCtrl :=
  ⟨⟨by norm_num [rankOneCtrl], rfl⟩, ⟨⟨Polynomial.X + 1, rfl⟩, ⟨Polynomial.X + 2, rfl⟩⟩⟩
/-- Concrete base-layer finiteness for `ctrlThree`. -/
theorem finite_coinvPlus_ctrlThree : Finite (Polynomial ℤ ⧸ coinvPlus ctrlThree 0) :=
  finite_base_plus_of_isSignedMain isSignedMain_ctrlThree (by simp [ctrlThree])

/-! ### 6. Hypothesis Sharpness and Supersingular Obstruction Counterexamples -/

/-- Sharpness 1: unconditioned level-$n$ coinvariants have unbounded $K$-dimension $p^n > B$. -/
theorem unbounded_naive_corank {p : ℕ} (hp : p.Prime) (K : Type*) [Field K] (B : ℕ) :
    ∃ n : ℕ, B < Module.finrank K (AdjoinRoot (omegaPoly p n K)) := by
  refine ⟨B + 1, ?_⟩
  rw [finrank_adjoinRoot_omegaPoly hp (B + 1) K]
  exact lt_of_lt_of_le ((Nat.lt_succ_self B).trans Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left hp.two_le (B + 1))
/-- Sharpness 2: unconditioned base coinvariants $\mathbb{Z}[T] / (\omega_0(T))$ are infinite. -/
theorem not_finite_naive_base (p : ℕ) :
    ¬ Finite (Polynomial ℤ ⧸ Ideal.span {omegaPoly p 0 ℤ}) := fun _ ↦ by
  have hvan : ∀ P ∈ Ideal.span {omegaPoly p 0 ℤ}, Polynomial.evalRingHom (0 : ℤ) P = 0 := by
    intro P hP
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp (omegaPoly_zero p ℤ ▸ hP)
    simp
  let liftHom : (Polynomial ℤ ⧸ Ideal.span {omegaPoly p 0 ℤ}) →+* ℤ :=
    Ideal.Quotient.lift (Ideal.span {omegaPoly p 0 ℤ}) (Polynomial.evalRingHom 0) hvan
  have : Finite ℤ := Finite.of_surjective liftHom fun m ↦
    ⟨Ideal.Quotient.mk _ (Polynomial.C m), by simp [liftHom]⟩
  exact not_finite ℤ
/-- Sharpness 3 (Non-coprimality of $\omega_n^+(T)$ and $\omega_n^-(T)$ at $T = 0$). -/
theorem not_isCoprime_omegaPlus_omegaMinus (p n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCoprime (omegaPlus p n R) (omegaMinus p n R) := fun ⟨u, v, huv⟩ ↦ by
  have hev := congrArg (Polynomial.eval (0 : R)) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_zero_omegaPlus, eval_zero_omegaMinus,
    mul_zero, add_zero, Polynomial.eval_one] at hev
  exact zero_ne_one hev
/-- Sharpness 4: $\widetilde{\omega}_n^\pm(T)$ are not coprime in $\mathbb{Z}[T]$ for $n \ge 2$. -/
theorem not_isCoprime_halfCyclo_int {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    ¬ IsCoprime (halfCycloEven p n ℤ) (halfCycloOdd p n ℤ) := fun ⟨u, v, huv⟩ ↦ by
  have hev := congrArg (Polynomial.eval (0 : ℤ)) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_zero_halfCycloEven hp n ℤ,
    eval_zero_halfCycloOdd hp n ℤ, Polynomial.eval_one] at hev
  have hp1 : (p : ℤ) ∣ 1 := hev ▸ dvd_add
    (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _)
    (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _)
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hp1)
/-- Sharpness 5: `badPlusJump` fails $\mathrm{Tr}(c_2) = c_0$ and refutes `isPlusJump`. -/
theorem not_isPlusJump_badPlusJump : ¬ isPlusJump badPlusJump := fun h ↦ by
  have hent := congrArg (fun f : Fin 2 → ℚ ↦ f 0) (h.2 2 le_rfl ⟨1, rfl⟩)
  simp only [badPlusJump, Function.const_apply, frobMat, heckeFrob, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, ↓reduceIte] at hent
  norm_num at hent
/-- Sharpness 6 (Ordinary trace $a_p \neq 0$ breaking $\varphi^2 = -p I_2$). -/
theorem not_isSupersingFrob_ordFrob : ¬ isSupersingFrob ordFrob := fun h ↦ by
  have hsq : heckeFrob (3 : ℤ) 1 ^ 2 ≠ -((3 : ℤ) • 1) := by
    rw [ne_eq, heckeFrob_sq_eq_neg_smul_iff]
    norm_num
  exact hsq h.2.2
/-- Sharpness 7 (Central $L$-value vanishing refuting `isPollackSplit`). -/
theorem not_isPollackSplit_badSplit : ¬ isPollackSplit badSplit :=
  fun h ↦ h.2.2.1 (by simp [badSplit])
/-- Sharpness 8 (Infinite base coinvariants when $L_p^+(f, 0) = 0$). -/
theorem not_finite_coinvPlus_rankOneCtrl :
    ¬ Finite (Polynomial ℤ ⧸ coinvPlus rankOneCtrl 0) := fun _ ↦ by
  have hev : rankOneCtrl.charPlus.eval 0 = 0 := by simp [rankOneCtrl]
  have heq := (basePlusEquiv rankOneCtrl).trans (Ideal.quotEquivOfEq (by rw [hev]))
  have : Finite (ℤ ⧸ Ideal.span {(0 : ℤ)}) := Finite.of_equiv _ heq.toEquiv
  let liftId : (ℤ ⧸ Ideal.span {(0 : ℤ)}) →+* ℤ :=
    Ideal.Quotient.lift (Ideal.span {(0 : ℤ)}) (RingHom.id ℤ) fun a ha ↦ by
      rw [Ideal.mem_span_singleton, zero_dvd_iff] at ha
      simp [ha]
  have : Finite ℤ := Finite.of_surjective liftId fun m ↦ ⟨Ideal.Quotient.mk _ m, rfl⟩
  exact not_finite ℤ
/-- Sharpness 9: `undivCtrl` violates divisibility and refutes `isSignedMain`. -/
theorem not_isSignedMain_undivCtrl : ¬ isSignedMain undivCtrl := fun h ↦ by
  have hdvd := eval_zero_charPlus_dvd h
  simp only [undivCtrl, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, zero_add] at hdvd
  norm_num at hdvd


end NumberTheory.EulerSystems.KobayashiSignSel
