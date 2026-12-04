/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.ImplicitRootClosure
public import PaperLib.Computability.Circuit.SymmetricRootFormula
public import PaperLib.RingTheory.PowerSeries.MultivariateHensel
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parameterized Power-Series Root Polynomials and Preprocessing Gadgets

This module constructs the parameterized Flajolet--Soria root polynomial `paramRootPoly` over a
formal root parameter `z`, affine preprocessing and last-variable shift input gadgets for
unbounded-fan-in formulas and circuits, and the algebraic symmetric-function recovery identity
connecting `awPhiPoly` to irreducible multivariate factors inside
`namespace PaperLib.Computability.Circuit`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.Circuit.preprocInputFormula`,
  `PaperLib.Computability.Circuit.preprocInputCircuit`: depth-zero affine preprocessing input
  substitutions `X_i ↦ X_i + a_i Y + b_i`.
* `PaperLib.Computability.Circuit.shiftLastInputFormula`,
  `PaperLib.Computability.Circuit.shiftLastInputCircuit`: depth-zero last-variable translation
  substitutions `Y ↦ Y + z₀`.
* `PaperLib.Computability.Circuit.paramRootPoly`: denominator-cleared parameterized Flajolet--Soria
  root truncation polynomial in `(MvPolynomial (Fin n) F)[Z]`.

## Main results

* `PaperLib.Computability.Circuit.eval_paramRootPoly_map`: specialization of `paramRootPoly` at a
  scalar `z₀` in any `F`-algebra `L`.
* `PaperLib.Computability.Circuit.awPhiPoly_paramRootPoly_spec`: exact recovery of an irreducible
  multivariate factor `h ∣ f` over `F` from `awPhiPoly` applied to `paramRootPoly`.
* `PaperLib.Computability.Circuit.exists_irreducible_preproc_data`: existence of valid
  preprocessing parameters and denominator-cleared symmetric recovery data for an irreducible
  divisor `h ∣ f` in zero or large characteristic.

## References

* R. Andrews and A. Wigderson, *Constant-depth arithmetic circuits for linear algebra problems*,
  Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), pp. 1164--1175,
  2024. `doi:10.1145/3618260.3649657`.
* P. Flajolet and M. Soria, *General combinatorial schemas: Gaussian limit distributions and
  exponential tails*, Discrete Mathematics **114** (1993), 159--180.
  `doi:10.1016/0012-365X(93)90364-Y`.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial PaperLib.PowerSeries Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Power-series truncation and degree bounds -/

section TruncationHelpers

/-- Total-degree truncation of a finite product of multivariate power series agrees with
polynomial `truncateTotalDegree` of the product of truncated factors. -/
theorem truncTotal_prod_eq_truncateTotalDegree {ι R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (s : Finset ι) (φ : ι → MvPowerSeries (Fin n) R) :
    MvPowerSeries.truncTotal (d + 1) (∏ i ∈ s, φ i) =
      truncateTotalDegree d (∏ i ∈ s, MvPowerSeries.truncTotal (d + 1) (φ i)) := by
  have hmem : MvPowerSeries.truncTotal (d + 1) (∏ i ∈ s, φ i) -
      ∏ i ∈ s, MvPowerSeries.truncTotal (d + 1) (φ i) ∈
      MvPolynomial.idealOfVars (Fin n) R ^ (d + 1) := by
    have hq := map_prod (MvPowerSeries.truncTotalAlgHom (Fin n) R (d + 1)) φ s
    simp_rw [MvPowerSeries.truncTotalAlgHom_apply] at hq
    rw [← map_prod] at hq
    exact Ideal.Quotient.eq.mp hq
  ext u
  rw [coeff_truncateTotalDegree]
  by_cases hu : u.degree ≤ d
  · have hlt : u.degree < d + 1 := Nat.lt_succ_of_le hu
    rw [ite_eq_left hu, ← sub_eq_zero, ← coeff_sub]
    exact (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hmem u hlt
  · rw [ite_eq_right hu, MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_right (by omega)]

/-- Truncating the power-series coercion of a polynomial `P` of total degree at most `d` below
degree `d + 1` recovers `P`. -/
theorem truncTotal_coe_of_totalDegree_le {R : Type*} [CommSemiring R] {n d : ℕ}
    {P : MvPolynomial (Fin n) R} (hd : P.totalDegree ≤ d) :
    MvPowerSeries.truncTotal (d + 1) (P : MvPowerSeries (Fin n) R) = P := by
  ext u
  rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_coe]
  split_ifs with hu
  · rfl
  · symm
    by_contra hne
    exact hu (Nat.lt_succ_of_le ((le_totalDegree (mem_support_iff.mpr hne)).trans hd))

private theorem totalDegree_truncTotal_succ_le {R : Type*} [CommSemiring R] {n d : ℕ}
    (φ : MvPowerSeries (Fin n) R) :
    (MvPowerSeries.truncTotal (d + 1) φ).totalDegree ≤ d := by
  have heq : MvPowerSeries.truncTotal (d + 1) φ =
      truncateTotalDegree d (MvPowerSeries.truncTotal (d + 1) φ) := by
    ext u
    rw [coeff_truncateTotalDegree, MvPowerSeries.coeff_truncTotal_eq_ite]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  rw [heq]
  exact totalDegree_truncateTotalDegree_le _ _

/-- Constant term of a finite monic linear product `∏ i ∈ s, (X - C (φ i))`. -/
theorem coeff_zero_prod_X_sub_C {ι R : Type*} [CommRing R] (s : Finset ι) (φ : ι → R) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (φ i) : Polynomial R)).coeff 0 =
      (-1) ^ #s * ∏ i ∈ s, φ i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp [prod_neg]

/-- Univariate specialization `specZeroPoly P = P(0, Y)` has degree at most `P.totalDegree`. -/
theorem natDegree_specZeroPoly_le {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) :
    (specZeroPoly P).natDegree ≤ P.totalDegree := by
  classical
  rw [specZeroPoly_eq_aeval]
  conv_lhs => rw [← P.support_sum_monomial_coeff, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hprod : (s.prod fun k e =>
      (Fin.lastCases (motive := fun _ => Polynomial R) Polynomial.X (fun _ => 0) k) ^ e).natDegree ≤
      s.degree := by
    rw [Finsupp.prod, Finsupp.degree_apply]
    refine (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun k _ => ?_)
    refine Polynomial.natDegree_pow_le.trans ?_
    refine Fin.lastCases ?_ (fun _ => ?_) k
    · simpa using Nat.mul_le_mul_left (s (Fin.last n)) Polynomial.natDegree_X_le
    · simp
  exact hprod.trans (le_totalDegree hs)

private theorem totalDegree_map_le' {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [map_monomial]
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hs)

private theorem pderiv_last_aeval_shift {R : Type*} [CommRing R] {n : ℕ} (z₀ : R)
    (G : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.pderiv (Fin.last n)
      (aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc) G) =
    aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc)
      (MvPolynomial.pderiv (Fin.last n) G) := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [aeval_C, algebraMap_eq, pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k ih =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, ih, aeval_X]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [Fin.lastCases_last, map_add, pderiv_X_self, pderiv_C, add_zero, map_one]
    · rw [Fin.lastCases_castSucc, pderiv_X, Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
        map_zero, mul_zero]

private theorem isCoprime_C_mul_right {F : Type*} [Field F] {p q : Polynomial F} {c : F}
    (hc : c ≠ 0) (hcop : IsCoprime p q) : IsCoprime p (Polynomial.C c * q) := by
  obtain ⟨u, v, huv⟩ := hcop
  exact ⟨u, Polynomial.C c⁻¹ * v, by
    calc u * p + Polynomial.C c⁻¹ * v * (Polynomial.C c * q)
        = u * p + (Polynomial.C c⁻¹ * Polynomial.C c) * (v * q) := by ring
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul, huv]⟩

/-- Numerical domination of all interpolation and symmetric-gadget node counts by `(d + 2) ^ 5`. -/
theorem charZeroOrGt_le_pow5 (d : ℕ) :
    d ≤ (d + 2) ^ 5 ∧
      4 * d ^ 2 + 2 * d + 3 ≤ (d + 2) ^ 5 ∧
      2 * d ^ 2 + 3 * d ≤ (d + 2) ^ 5 ∧
      (2 * d + 1) * d + 1 ≤ (d + 2) ^ 5 ∧
      d ^ 2 ≤ (d + 2) ^ 5 ∧
      ∀ m ≤ d,
        m ^ 2 * ((2 * d + 1) * d + 2) + m * ((2 * d + 1) * d + 1) +
          m + ((2 * d + 1) * d + 1) + 1 ≤ (d + 2) ^ 5 := by
  have hexp : (d + 2) ^ 5 =
      d ^ 5 + 10 * d ^ 4 + 40 * d ^ 3 + 80 * d ^ 2 + 80 * d + 32 := by ring
  have h5 := Nat.zero_le (d ^ 5)
  have h4 := Nat.zero_le (d ^ 4)
  have h3 := Nat.zero_le (d ^ 3)
  have h2 := Nat.zero_le (d ^ 2)
  have h2d : (2 * d + 1) * d + 1 = 2 * d ^ 2 + d + 1 := by ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, fun m hm => ?_⟩
  have hm2 : m ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hm 2
  have h1 : m ^ 2 * ((2 * d + 1) * d + 2) ≤ d ^ 2 * ((2 * d + 1) * d + 2) :=
    Nat.mul_le_mul_right _ hm2
  have h2m : m * ((2 * d + 1) * d + 1) ≤ d * ((2 * d + 1) * d + 1) :=
    Nat.mul_le_mul_right _ hm
  have hrhs : d ^ 2 * ((2 * d + 1) * d + 2) + d * ((2 * d + 1) * d + 1) +
      d + ((2 * d + 1) * d + 1) + 1 =
      2 * d ^ 4 + 3 * d ^ 3 + 5 * d ^ 2 + 3 * d + 2 := by ring
  linarith

end TruncationHelpers

/-! ### Affine preprocessing and last-variable shift input gadgets -/

section InputGadgets

/-- Unbounded-fan-in formula computing `X_i + a_i Y + b_i` in `n + 1` variables. -/
def preprocInputFormula {K : Type*} [One K] {n : ℕ} (a b : Fin n → K) (i : Fin n) :
    SPFormula K (n + 1) :=
  SPFormula.add ![1, a i, b i] ![.input i.castSucc, .input (Fin.last n), SPFormula.const 1]

/-- Unbounded-fan-in circuit computing `X_i + a_i Y + b_i` in `n + 1` variables. -/
def preprocInputCircuit {K : Type*} [One K] {n : ℕ} (a b : Fin n → K) (i : Fin n) :
    SPCircuit K (n + 1) :=
  addCircuit ![1, a i, b i]
    ![inputCircuit i.castSucc, inputCircuit (Fin.last n), constCircuit 1]

@[simp] theorem polynomial_preprocInputFormula {K : Type*} [CommRing K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputFormula a b i).polynomial =
      X i.castSucc + C (a i) * X (Fin.last n) + C (b i) := by
  simp [preprocInputFormula, Fin.sum_univ_three, add_assoc]

@[simp] theorem polynomial_preprocInputCircuit {K : Type*} [CommRing K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputCircuit a b i).polynomial =
      X i.castSucc + C (a i) * X (Fin.last n) + C (b i) := by
  simp [preprocInputCircuit, Fin.sum_univ_three, add_assoc]

@[simp] theorem productDepth_preprocInputFormula {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputFormula a b i).productDepth = 0 := by
  rw [preprocInputFormula, SPFormula.productDepth_add]
  exact Nat.le_zero.mp (Finset.sup_le fun j _ => by fin_cases j <;> simp)

@[simp] theorem nodeCount_preprocInputFormula {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputFormula a b i).nodeCount = 4 := by
  simp [preprocInputFormula, Fin.sum_univ_three]

@[simp] theorem productDepth_preprocInputCircuit {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputCircuit a b i).productDepth = 0 :=
  Nat.eq_zero_of_le_zero <| productDepth_addCircuit_le _ _ fun j => by fin_cases j <;> simp

theorem depth_preprocInputCircuit_le {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputCircuit a b i).depth ≤ 2 :=
  depth_addCircuit_le _ _ fun j => by
    fin_cases j <;> simp [depth_inputCircuit, depth_constCircuit]

theorem wireSize_preprocInputCircuit_le {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    wireSize (preprocInputCircuit a b i) ≤ 4 * n + 9 := by
  refine (wireSize_addCircuit_le _ _).trans ?_
  simp [Fin.sum_univ_three, wireSize_inputCircuit, wireSize_constCircuit]
  omega

/-- Unbounded-fan-in formula substitution translating the last variable by `z₀`. -/
def shiftLastInputFormula {K : Type*} [One K] {n : ℕ} (z₀ : K) :
    Fin (n + 1) → SPFormula K (n + 1) :=
  Fin.lastCases (SPFormula.add ![1, z₀] ![.input (Fin.last n), SPFormula.const 1])
    fun i => .input i.castSucc

/-- Unbounded-fan-in circuit substitution translating the last variable by `z₀`. -/
def shiftLastInputCircuit {K : Type*} [One K] {n : ℕ} (z₀ : K) :
    Fin (n + 1) → SPCircuit K (n + 1) :=
  Fin.lastCases (addCircuit ![1, z₀] ![inputCircuit (Fin.last n), constCircuit 1])
    fun i => inputCircuit i.castSucc

theorem polynomial_shiftLastInputFormula {K : Type*} [CommRing K] {n : ℕ}
    (z₀ : K) (k : Fin (n + 1)) :
    (shiftLastInputFormula z₀ k).polynomial =
      Fin.lastCases (X (Fin.last n) + C z₀) (fun i => X i.castSucc) k := by
  refine Fin.lastCases ?_ (fun i => by simp [shiftLastInputFormula]) k
  simp [shiftLastInputFormula, Fin.sum_univ_two]

theorem polynomial_shiftLastInputCircuit {K : Type*} [CommRing K] {n : ℕ}
    (z₀ : K) (k : Fin (n + 1)) :
    (shiftLastInputCircuit z₀ k).polynomial =
      Fin.lastCases (X (Fin.last n) + C z₀) (fun i => X i.castSucc) k := by
  refine Fin.lastCases ?_ (fun i => by simp [shiftLastInputCircuit]) k
  simp [shiftLastInputCircuit, Fin.sum_univ_two]

theorem productDepth_shiftLastInputFormula {K : Type*} [One K] {n : ℕ}
    (z₀ : K) (k : Fin (n + 1)) :
    (shiftLastInputFormula z₀ k).productDepth = 0 := by
  refine Fin.lastCases ?_ (fun i => by simp [shiftLastInputFormula]) k
  rw [shiftLastInputFormula, Fin.lastCases_last, SPFormula.productDepth_add]
  exact Nat.le_zero.mp (Finset.sup_le fun j _ => by fin_cases j <;> simp)

theorem nodeCount_shiftLastInputFormula_le {K : Type*} [One K] {n : ℕ}
    (z₀ : K) (k : Fin (n + 1)) :
    (shiftLastInputFormula z₀ k).nodeCount ≤ 3 := by
  refine Fin.lastCases ?_ (fun i => by simp [shiftLastInputFormula]) k
  simp [shiftLastInputFormula, Fin.sum_univ_two]

theorem productDepth_shiftLastInputCircuit {K : Type*} [One K] {n : ℕ}
    (z₀ : K) (k : Fin (n + 1)) :
    (shiftLastInputCircuit z₀ k).productDepth = 0 := by
  refine Fin.lastCases ?_ (fun i => by simp [shiftLastInputCircuit]) k
  rw [shiftLastInputCircuit, Fin.lastCases_last]
  exact Nat.eq_zero_of_le_zero <| productDepth_addCircuit_le _ _ fun j => by fin_cases j <;> simp

theorem depth_shiftLastInputCircuit_le {K : Type*} [One K] {n : ℕ}
    (z₀ : K) (k : Fin (n + 1)) :
    (shiftLastInputCircuit z₀ k).depth ≤ 2 := by
  refine Fin.lastCases ?_ (fun i => by simp [shiftLastInputCircuit, depth_inputCircuit]) k
  rw [shiftLastInputCircuit, Fin.lastCases_last]
  exact depth_addCircuit_le _ _ fun j => by
    fin_cases j <;> simp [depth_inputCircuit, depth_constCircuit]

theorem wireSize_shiftLastInputCircuit_le {K : Type*} [One K] {n : ℕ}
    (z₀ : K) (k : Fin (n + 1)) :
    wireSize (shiftLastInputCircuit z₀ k) ≤ 3 * n + 7 := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [shiftLastInputCircuit, Fin.lastCases_last]
    refine (wireSize_addCircuit_le _ _).trans ?_
    simp [Fin.sum_univ_two, wireSize_inputCircuit, wireSize_constCircuit]
    omega
  · simp [shiftLastInputCircuit, wireSize_inputCircuit]; omega

end InputGadgets

/-! ### Parameterized Flajolet--Soria root polynomial and symmetric factor recovery -/

section ParameterizedRoot

private noncomputable def shiftLastAsPoly {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) R) : Polynomial (MvPolynomial (Fin (n + 1)) R) :=
  lastVariableEquiv R (n + 1)
    (aeval (R := R) (Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
      fun k => X k.castSucc.castSucc) G)

private theorem natDegree_shiftLastAsPoly_le {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) R) :
    (shiftLastAsPoly G).natDegree ≤ G.totalDegree := by
  rw [shiftLastAsPoly, natDegree_lastVariableEquiv]
  refine (degreeOf_le_totalDegree _ _).trans (totalDegree_aeval_le (fun k => ?_) G)
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Fin.lastCases_last]
    exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (totalDegree_X_le _))
  · rw [Fin.lastCases_castSucc]; exact totalDegree_X_le _

private theorem eval_map_shiftLastAsPoly {F L : Type*} [CommRing F] [CommRing L] [Algebra F L]
    {n : ℕ} (G : MvPolynomial (Fin (n + 1)) F) (z₀ : L) :
    ((shiftLastAsPoly G).map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
      aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc)
        (MvPolynomial.map (algebraMap F L) G) := by
  have hcomm : (Polynomial.mapRingHom (MvPolynomial.map (algebraMap F L))).comp
      (lastVariableEquiv F (n + 1)).toRingHom =
      (lastVariableEquiv L (n + 1)).toRingHom.comp (MvPolynomial.map (algebraMap F L)) :=
    ringHom_ext (fun c => by simp [lastVariableEquiv_C]) fun k =>
      Fin.lastCases (by simp [lastVariableEquiv_X_last])
        (fun i => by simp [lastVariableEquiv_X_castSucc]) k
  let argF : MvPolynomial (Fin (n + 2)) F :=
    aeval (R := F) (Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
      fun k => X k.castSucc.castSucc) G
  have h1 : (shiftLastAsPoly G).map (MvPolynomial.map (algebraMap F L)) =
      lastVariableEquiv L (n + 1) (MvPolynomial.map (algebraMap F L) argF) :=
    RingHom.congr_fun hcomm argF
  rw [h1, eval_lastVariableEquiv]
  let Ψ₁ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin (n + 1)) L :=
    (aeval (Fin.lastCases (MvPolynomial.C z₀) X) :
      MvPolynomial (Fin (n + 2)) L →ₐ[L] _).toRingHom.comp
      ((MvPolynomial.map (algebraMap F L)).comp
        (aeval (Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
          fun k => X k.castSucc.castSucc) : MvPolynomial (Fin (n + 1)) F →ₐ[F] _).toRingHom)
  let Ψ₂ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin (n + 1)) L :=
    (aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc) :
      MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp (MvPolynomial.map (algebraMap F L))
  change Ψ₁ G = Ψ₂ G
  have hhom : Ψ₁ = Ψ₂ :=
    ringHom_ext (fun c => by simp [Ψ₁, Ψ₂]) fun k =>
      Fin.lastCases (by simp [Ψ₁, Ψ₂]) (fun i => by simp [Ψ₁, Ψ₂]) k
  exact RingHom.congr_fun hhom G

/-- Denominator-cleared Flajolet--Soria root truncation polynomial `G(X, Z)` over a formal root
parameter `Z` for `H : MvPolynomial (Fin (n + 1)) F`. -/
noncomputable def paramRootPoly {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (H : MvPolynomial (Fin (n + 1)) F) : Polynomial (MvPolynomial (Fin n) F) :=
  let h₁ : Polynomial F := (specZeroPoly H).derivative
  let h₁X : Polynomial (MvPolynomial (Fin n) F) := h₁.map MvPolynomial.C
  let h₁XY : Polynomial (MvPolynomial (Fin (n + 1)) F) := h₁.map MvPolynomial.C
  let Hz : Polynomial (MvPolynomial (Fin (n + 1)) F) := shiftLastAsPoly H
  let dHz : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    shiftLastAsPoly (MvPolynomial.pderiv (Fin.last n) H)
  let Rem : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    h₁XY * Polynomial.C (MvPolynomial.X (Fin.last n)) - Hz
  let term (m : ℕ) : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    h₁XY ^ (2 * d - m) * dHz * Rem ^ m
  h₁X ^ (2 * d + 1) * Polynomial.X +
    ∑ m ∈ Icc 1 (2 * d), ∑ s ∈ range ((2 * d + 1) * d + 1),
      Polynomial.C
        (truncateTotalDegree d ((lastVariableEquiv F n ((term m).coeff s)).coeff (m - 1))) *
        Polynomial.X ^ s

/-- Degree bounds on `paramRootPoly d H` in both the formal parameter `Z` and the variables `X`. -/
theorem natDegree_paramRootPoly_le {F : Type*} [CommRing F] {n d : ℕ}
    {H : MvPolynomial (Fin (n + 1)) F} (hH : H.totalDegree ≤ d) :
    (paramRootPoly d H).natDegree ≤ (2 * d + 1) * d + 1 ∧
      ∀ s, ((paramRootPoly d H).coeff s).totalDegree ≤ d := by
  have hh₁ : (specZeroPoly H).derivative.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans ((natDegree_specZeroPoly_le H).trans hH))
  have h1 : (((specZeroPoly H).derivative.map MvPolynomial.C :
      Polynomial (MvPolynomial (Fin n) F)) ^ (2 * d + 1) * Polynomial.X).natDegree ≤
      (2 * d + 1) * d + 1 :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le.trans hh₁)))
      Polynomial.natDegree_X_le)
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h1 ?_), fun s => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          ((mem_range_succ_iff.mp hs).trans (Nat.le_succ _))
  · unfold paramRootPoly
    rw [Polynomial.coeff_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · cases s with
      | zero => simp
      | succ s =>
        rw [Polynomial.coeff_mul_X]
        have hmap : (((specZeroPoly H).derivative.map MvPolynomial.C :
            Polynomial (MvPolynomial (Fin n) F)) ^ (2 * d + 1)) =
            (((specZeroPoly H).derivative ^ (2 * d + 1)).map MvPolynomial.C) :=
          (Polynomial.map_pow MvPolynomial.C (2 * d + 1)).symm
        rw [hmap, Polynomial.coeff_map]
        exact (totalDegree_C _).trans_le (Nat.zero_le d)
    · rw [Polynomial.finsetSum_coeff]
      refine totalDegree_finsetSum_le fun m _ => ?_
      rw [Polynomial.finsetSum_coeff]
      refine totalDegree_finsetSum_le fun k _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs
      · exact totalDegree_truncateTotalDegree_le _ _
      · simp

/-- Evaluating `paramRootPoly d H` at a scalar `z₀ : L` in any `F`-algebra `L` yields the
denominator-cleared Flajolet--Soria sum at `z₀`. -/
theorem eval_paramRootPoly_map {F L : Type*} [CommRing F] [CommRing L] [Algebra F L]
    {n d : ℕ} {H : MvPolynomial (Fin (n + 1)) F} (hH : H.totalDegree ≤ d) (z₀ : L) :
    let h₁L := ((specZeroPoly H).derivative.map (algebraMap F L)).eval z₀
    let H_z₀ := aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc)
      (MvPolynomial.map (algebraMap F L) H)
    ((paramRootPoly d H).map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
      MvPolynomial.C (h₁L ^ (2 * d + 1) * z₀) +
        truncateTotalDegree d (∑ m ∈ Icc 1 (2 * d),
          MvPolynomial.C (h₁L ^ (2 * d - m)) *
            (lastVariableEquiv L n
              (MvPolynomial.pderiv (Fin.last n) H_z₀ *
                (MvPolynomial.C h₁L * MvPolynomial.X (Fin.last n) - H_z₀) ^ m)).coeff (m - 1)) := by
  intro h₁L H_z₀
  set h₁ : Polynomial F := (specZeroPoly H).derivative
  have hh₁ : h₁.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans ((natDegree_specZeroPoly_le H).trans hH))
  let h₁XY : Polynomial (MvPolynomial (Fin (n + 1)) F) := h₁.map MvPolynomial.C
  let Hz : Polynomial (MvPolynomial (Fin (n + 1)) F) := shiftLastAsPoly H
  let dHz : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    shiftLastAsPoly (MvPolynomial.pderiv (Fin.last n) H)
  let Rem : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    h₁XY * Polynomial.C (MvPolynomial.X (Fin.last n)) - Hz
  let term (m : ℕ) : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    h₁XY ^ (2 * d - m) * dHz * Rem ^ m
  have hHz_deg : Hz.natDegree ≤ d := (natDegree_shiftLastAsPoly_le H).trans hH
  have hdH_tot : (MvPolynomial.pderiv (Fin.last n) H).totalDegree ≤ d := by
    rw [← polyHasseDerivLast_one]
    exact (totalDegree_polyHasseDerivLast_le 1 H).trans hH
  have hdHz_deg : dHz.natDegree ≤ d := (natDegree_shiftLastAsPoly_le _).trans hdH_tot
  have hh₁XY_deg : h₁XY.natDegree ≤ d := Polynomial.natDegree_map_le.trans hh₁
  have hRem_deg : Rem.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hHz_deg)
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, add_zero]
    exact hh₁XY_deg
  have hterm_deg (m : ℕ) (hm : m ∈ Icc 1 (2 * d)) :
      (term m).natDegree ≤ (2 * d + 1) * d := by
    have hm2 : m ≤ 2 * d := (mem_Icc.mp hm).2
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hh₁XY_deg)) hdHz_deg))
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hRem_deg))) |>.trans_eq ?_
    calc (2 * d - m) * d + d + m * d
        = ((2 * d - m) + m + 1) * d := by ring
      _ = (2 * d + 1) * d := by rw [Nat.sub_add_cancel hm2]
  have hev_C {k_vars : ℕ} (p : Polynomial F) :
      ((p.map (MvPolynomial.C : F →+* MvPolynomial (Fin k_vars) F)).map
        (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
        MvPolynomial.C ((p.map (algebraMap F L)).eval z₀) := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    have hc : (MvPolynomial.map (algebraMap F L)).comp
        (MvPolynomial.C : F →+* MvPolynomial (Fin k_vars) F) =
        MvPolynomial.C.comp (algebraMap F L) := by ext x; simp
    rw [hc, ← Polynomial.hom_eval₂, ← Polynomial.eval_map]
  have hp_map (Q : MvPolynomial (Fin (n + 1)) F) :
      MvPolynomial.map (algebraMap F L) (MvPolynomial.pderiv (Fin.last n) Q) =
        MvPolynomial.pderiv (Fin.last n) (MvPolynomial.map (algebraMap F L) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k ih =>
      simp [map_mul, Derivation.leibniz, ih, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
  have hdHz_ev : (dHz.map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
      MvPolynomial.pderiv (Fin.last n) H_z₀ := by
    rw [eval_map_shiftLastAsPoly, hp_map H, ← pderiv_last_aeval_shift]
  have htr_sum (S : Finset ℕ) (f : ℕ → MvPolynomial (Fin n) L) :
      truncateTotalDegree d (∑ i ∈ S, f i) = ∑ i ∈ S, truncateTotalDegree d (f i) := by
    ext s; simp [coeff_truncateTotalDegree, sum_ite_irrel]
  have htr_lin (a : L) (q : MvPolynomial (Fin n) L) :
      truncateTotalDegree d (q * MvPolynomial.C a) =
        truncateTotalDegree d q * MvPolynomial.C a := by
    ext s
    rw [mul_comm q, mul_comm (truncateTotalDegree d q), coeff_truncateTotalDegree,
      coeff_C_mul, coeff_C_mul, coeff_truncateTotalDegree]
    split_ifs <;> ring
  have hmap_tr (q : MvPolynomial (Fin n) F) :
      MvPolynomial.map (algebraMap F L) (truncateTotalDegree d q) =
        truncateTotalDegree d (MvPolynomial.map (algebraMap F L) q) := by
    ext s
    rw [coeff_map, coeff_truncateTotalDegree, coeff_truncateTotalDegree, coeff_map]
    split_ifs <;> simp
  have hlve_map (W : MvPolynomial (Fin (n + 1)) F) (k : ℕ) :
      MvPolynomial.map (algebraMap F L) ((lastVariableEquiv F n W).coeff k) =
        (lastVariableEquiv L n (MvPolynomial.map (algebraMap F L) W)).coeff k := by
    have hcomm : (Polynomial.mapRingHom (MvPolynomial.map (algebraMap F L))).comp
        (lastVariableEquiv F n).toRingHom =
        (lastVariableEquiv L n).toRingHom.comp (MvPolynomial.map (algebraMap F L)) :=
      ringHom_ext (fun c => by simp [lastVariableEquiv_C]) fun i =>
        Fin.lastCases (by simp [lastVariableEquiv_X_last])
          (fun j => by simp [lastVariableEquiv_X_castSucc]) i
    simpa using congrArg (fun p => p.coeff k) (RingHom.congr_fun hcomm W)
  unfold paramRootPoly
  dsimp only
  rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    hev_C (specZeroPoly H).derivative, ← C_pow, ← C_mul, htr_sum, Polynomial.map_sum,
    Polynomial.eval_finsetSum]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  have hterm_ev : ((term m).map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
      MvPolynomial.C (h₁L ^ (2 * d - m)) *
        (MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C h₁L * MvPolynomial.X (Fin.last n) - H_z₀) ^ m) := by
    dsimp only [term, Rem]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
      hev_C h₁, hdHz_ev, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hev_C h₁,
      eval_map_shiftLastAsPoly, map_X, ← C_pow, mul_assoc]
  have hdeg_map : ((term m).map (MvPolynomial.map (algebraMap F L))).natDegree ≤
      (2 * d + 1) * d := Polynomial.natDegree_map_le.trans (hterm_deg m hm)
  have hlve_sum (Q : Polynomial (MvPolynomial (Fin (n + 1)) L)) (R : ℕ) (hQ : Q.natDegree ≤ R) :
      (lastVariableEquiv L n (Q.eval (MvPolynomial.C z₀))).coeff (m - 1) =
        ∑ s ∈ range (R + 1),
          (lastVariableEquiv L n (Q.coeff s)).coeff (m - 1) * MvPolynomial.C (z₀ ^ s) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), map_sum, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun s _ => ?_
    rw [← C_pow, mul_comm _ (MvPolynomial.C (z₀ ^ s)), map_mul, lastVariableEquiv_C,
      Polynomial.coeff_C_mul, mul_comm]
  have hrhs_m : MvPolynomial.C (h₁L ^ (2 * d - m)) *
      (lastVariableEquiv L n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
        (MvPolynomial.C h₁L * MvPolynomial.X (Fin.last n) - H_z₀) ^ m)).coeff (m - 1) =
      (lastVariableEquiv L n
        (((term m).map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀))).coeff
          (m - 1) := by
    rw [hterm_ev, map_mul (lastVariableEquiv L n) (MvPolynomial.C _), lastVariableEquiv_C,
      Polynomial.coeff_C_mul]
  rw [hrhs_m, hlve_sum _ _ hdeg_map, htr_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_map, ← C_pow, htr_lin, hmap_tr, hlve_map]
  rfl

/-- Algebraic factor recovery identity for an irreducible divisor `h ∣ f` via `awPhiPoly` and
`paramRootPoly`. -/
theorem awPhiPoly_paramRootPoly_spec {F : Type*} [Field F] {n d m e : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f h q : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ d)
    (hh_deg : h.totalDegree = m) (_hm1 : 1 ≤ m) (hmd : m ≤ d)
    (he1 : 1 ≤ e) (hed : e ≤ d) (hf_eq : f = h ^ e * q)
    {a b : Fin n → F} {c_m : F} (hc_m : c_m ≠ 0)
    (hPh_mon : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a b h)).Monic)
    (_hPh_deg : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a b h)).natDegree = m)
    (hspec_mon : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_deg : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).natDegree = m)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).Separable)
    (hspec_cop : IsCoprime (specZeroPoly (C c_m⁻¹ * preprocPoly a b h))
      (specZeroPoly (preprocPoly a b q))) :
    let P_f := preprocPoly a b f
    let H := polyHasseDerivLast (e - 1) P_f
    let h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
    let h₁ := (specZeroPoly H).derivative
    let D_z := (2 * d + 1) * d + 1
    let D_den := h₁ ^ (2 * d + 1)
    let G_poly := paramRootPoly d H
    let Phi := awPhiPoly F m D_z
      (fun j => MvPolynomial.C (h₀.coeff j))
      (fun s => G_poly.coeff s)
      (fun s => MvPolynomial.C (D_den.coeff s))
    let c_den : F := constantCoeff (Phi.coeff 0)
    c_den ≠ 0 ∧ (Phi.coeff m).totalDegree ≤ d ^ 2 ∧
      MvPolynomial.shift (-b)
        (MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) *
          truncateTotalDegree d (Phi.coeff m)) = h := by
  classical
  intro P_f H h₀ h₁ D_z D_den G_poly Phi c_den
  set P_h := C c_m⁻¹ * preprocPoly a b h
  set P_q' := C (c_m ^ e) * preprocPoly a b q
  have hPf_deg : P_f.totalDegree ≤ d := (totalDegree_preprocPoly_le a b f).trans hf_deg
  have hH_deg : H.totalDegree ≤ d := (totalDegree_polyHasseDerivLast_le (e - 1) P_f).trans hPf_deg
  have hPf_fac : P_f = P_h ^ e * P_q' := by
    have hPh_mul : C c_m * P_h = preprocPoly a b h := by
      simp [P_h, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc_m]
    dsimp only [P_f, P_q']
    rw [hf_eq, map_mul, map_pow, ← hPh_mul, mul_pow, ← C_pow]; ring
  have hcop' : IsCoprime h₀ (specZeroPoly P_q') := by
    rw [show P_q' = C (c_m ^ e) * preprocPoly a b q from rfl, specZeroPoly_mul, specZeroPoly_C]
    exact isCoprime_C_mul_right (pow_ne_zero e hc_m) hspec_cop
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  let φ_map : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) L :=
    MvPolynomial.mapAlgHom (Algebra.ofId F L)
  have hφ_coe (p : MvPolynomial (Fin n) F) : φ_map p = MvPolynomial.map ι p := rfl
  set h₀L := h₀.map ι
  have hh₀L_mon : h₀L.Monic := hspec_mon.map ι
  have hh₀L_sep : h₀L.Separable := hspec_sep.map
  have hh₀L_deg : h₀L.natDegree = m := (hspec_mon.natDegree_map ι).trans hspec_deg
  set Z := h₀L.roots.toFinset
  have hZ_card : #Z = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hh₀L_sep),
      ← (IsAlgClosed.splits h₀L).natDegree_eq_card_roots, hh₀L_deg]
  let eqZ : Fin m ≃ Z := Fintype.equivOfCardEq (by simp [hZ_card])
  let α : Fin m → L := fun i => (eqZ i).1
  have hα_mem (i : Fin m) : α i ∈ Z := (eqZ i).2
  have hα_root (i : Fin m) : h₀L.eval (α i) = 0 :=
    (Polynomial.mem_roots hh₀L_mon.ne_zero).mp (Multiset.mem_toFinset.mp (hα_mem i))
  have hprod_α : (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))) = h₀L := by
    have hnodup := Polynomial.nodup_roots hh₀L_sep
    have h1 : (∏ x ∈ Z, (Polynomial.X - Polynomial.C x)) =
        (h₀L.roots.map fun x => Polynomial.X - Polynomial.C x).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    have h2 : (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))) =
        ∏ x ∈ Z, (Polynomial.X - Polynomial.C x) := by
      rw [← prod_coe_sort Z]
      exact eqZ.prod_comp fun x : Z => Polynomial.X - Polynomial.C x.1
    rw [h2, h1]
    have hsp := (IsAlgClosed.splits h₀L).eq_prod_roots
    rw [hh₀L_mon.leadingCoeff, map_one, one_mul] at hsp
    exact hsp.symm
  have ha_hyp : ∀ r ≤ m, φ_map (MvPolynomial.C (h₀.coeff r)) =
      (Polynomial.C (φ_map (MvPolynomial.C (h₀.coeff m))) *
        ∏ i : Fin m, (Polynomial.X - Polynomial.C (MvPolynomial.C (α i)))).coeff r := by
    intro r _hr
    have hm1_coeff : h₀.coeff m = 1 := by rw [← hspec_deg]; exact hspec_mon
    simp only [hφ_coe, hm1_coeff, map_one, one_mul]
    have hmapC : (∏ i : Fin m, (Polynomial.X -
        Polynomial.C (MvPolynomial.C (α i) : MvPolynomial (Fin n) L))) =
        (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).map MvPolynomial.C := by
      simp [Polynomial.map_prod]
    rw [hmapC, hprod_α, Polynomial.coeff_map, Polynomial.coeff_map, map_C]
  have he_ne_L : (e : L) ≠ 0 := by
    have he_F : (e : F) ≠ 0 :=
      hchar.natCast_ne_zero he1 (hed.trans (charZeroOrGt_le_pow5 d).1)
    exact fun h0 => he_F ((RingHom.injective ι) (by simpa using h0))
  have hh₁_deg : h₁.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans ((natDegree_specZeroPoly_le H).trans hH_deg))
  have hDden_deg : D_den.natDegree ≤ D_z :=
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hh₁_deg)).trans (Nat.le_succ _)
  obtain ⟨hG_deg, _⟩ := natDegree_paramRootPoly_le hH_deg
  let γ : Fin m → L := fun i => (h₁.map ι).eval (α i)
  have hγ_spec (i : Fin m) :=
    pderiv_hasseDeriv_at_mvHenselRoot he1 hPf_fac hspec_sep hcop' (hα_root i)
  have hγ_ne (i : Fin m) : γ i ≠ 0 := by
    obtain ⟨_, _, _, hval⟩ := hγ_spec i
    rw [show γ i = ((specZeroPoly H).map ι).derivative.eval (α i) by
      dsimp only [γ, h₁]; rw [Polynomial.derivative_map], hval]
    have hder_ne : h₀L.derivative.eval (α i) ≠ 0 := by
      intro hd0
      obtain ⟨u, v, huv⟩ := hh₀L_sep
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr (hα_root i)
      obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hd0
      exact Polynomial.not_isUnit_X_sub_C (α i)
        (IsUnit.of_mul_eq_one (u * q₁ + v * q₂) (by rw [hq₂, hq₁] at huv; linear_combination huv))
    have hcopL : IsCoprime h₀L ((specZeroPoly P_q').map ι) :=
      hcop'.map (Polynomial.mapRingHom ι)
    have hq_ne : ((specZeroPoly P_q').map ι).eval (α i) ≠ 0 := by
      intro hq0
      obtain ⟨u, v, huv⟩ := hcopL
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr (hα_root i)
      obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
      exact Polynomial.not_isUnit_X_sub_C (α i)
        (IsUnit.of_mul_eq_one (u * q₁ + v * q₂) (by rw [hq₂, hq₁] at huv; linear_combination huv))
    exact mul_ne_zero (mul_ne_zero he_ne_L (pow_ne_zero e hder_ne)) hq_ne
  have hDden_sum (i : Fin m) :
      (∑ s ∈ range (D_z + 1), φ_map (MvPolynomial.C (D_den.coeff s)) *
        MvPolynomial.C (α i) ^ s) = MvPolynomial.C (γ i ^ (2 * d + 1)) := by
    have hlt : (D_den.map ι).natDegree < D_z + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hDden_deg)
    have hev : (D_den.map ι).eval (α i) = γ i ^ (2 * d + 1) := by
      simp [D_den, γ]
    rw [← hev, Polynomial.eval_eq_sum_range' hlt, map_sum]
    refine sum_congr rfl fun s _ => ?_
    simp [hφ_coe, Polynomial.coeff_map, map_mul, map_pow]
  let u_inv : Fin m → MvPolynomial (Fin n) L := fun i => MvPolynomial.C ((γ i ^ (2 * d + 1))⁻¹)
  have hu_hyp (i : Fin m) :
      (∑ s ∈ range (D_z + 1), φ_map (MvPolynomial.C (D_den.coeff s)) *
        MvPolynomial.C (α i) ^ s) * u_inv i = 1 := by
    rw [hDden_sum i]; dsimp only [u_inv]
    rw [← C_mul, mul_inv_cancel₀ (pow_ne_zero _ (hγ_ne i)), map_one]
  have hG_sum (i : Fin m) :
      (∑ s ∈ range (D_z + 1), φ_map (G_poly.coeff s) * MvPolynomial.C (α i) ^ s) * u_inv i =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (α i)) := by
    have hdeg_map : (G_poly.map (MvPolynomial.map ι)).natDegree < D_z + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hG_deg)
    have hsum_eq : (∑ s ∈ range (D_z + 1), φ_map (G_poly.coeff s) * MvPolynomial.C (α i) ^ s) =
        (G_poly.map (MvPolynomial.map ι)).eval (MvPolynomial.C (α i)) := by
      rw [Polynomial.eval_eq_sum_range' hdeg_map]
      refine sum_congr rfl fun s _ => ?_
      rw [Polynomial.coeff_map, hφ_coe, ← C_pow]
    rw [hsum_eq, eval_paramRootPoly_map hH_deg (α i)]
    obtain ⟨hψ0, hH_root, hcc_der, _⟩ := hγ_spec i
    have hcc_γ : constantCoeff (MvPolynomial.pderiv (Fin.last n)
        (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
          (MvPolynomial.map ι H))) = γ i := by
      rw [hcc_der]; dsimp only [γ, h₁]; rw [Polynomial.derivative_map]
    have htrunc_ψ := truncTotal_implicit_root_eq_sum hψ0 hH_root hcc_γ (hγ_ne i) d
    set S_m := fun m' : ℕ => (lastVariableEquiv L n
      (MvPolynomial.pderiv (Fin.last n)
        (aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
          (MvPolynomial.map ι H)) *
        (MvPolynomial.C (γ i) * MvPolynomial.X (Fin.last n) -
          aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
            (MvPolynomial.map ι H)) ^ m')).coeff (m' - 1)
    have htr_scale : (truncateTotalDegree d (∑ m' ∈ Icc 1 (2 * d),
        MvPolynomial.C (γ i ^ (2 * d - m')) * S_m m')) * u_inv i =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (α i) - MvPowerSeries.C (α i)) := by
      rw [htrunc_ψ]
      have hlin (c : L) (q : MvPolynomial (Fin n) L) :
          truncateTotalDegree d q * MvPolynomial.C c =
            truncateTotalDegree d (MvPolynomial.C c * q) := by
        ext s
        rw [mul_comm, coeff_C_mul, coeff_truncateTotalDegree, coeff_truncateTotalDegree,
          coeff_C_mul]
        split_ifs <;> ring
      dsimp only [u_inv]
      rw [hlin, mul_sum]
      congr 1
      refine sum_congr rfl fun m' hm' => ?_
      have hm2 : m' ≤ 2 * d := (mem_Icc.mp hm').2
      rw [← mul_assoc, ← C_mul, show 2 * d + 1 = (2 * d - m') + (m' + 1) by omega,
        pow_add, mul_inv, mul_comm (γ i ^ (2 * d - m'))⁻¹, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (hγ_ne i)), mul_one]
    rw [add_mul, htr_scale]
    have hc_term : MvPolynomial.C (γ i ^ (2 * d + 1) * α i) * u_inv i = MvPolynomial.C (α i) := by
      dsimp only [u_inv]
      rw [← C_mul, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (hγ_ne i)), one_mul]
    rw [hc_term]
    have hsplit : mvHenselRoot P_h (α i) =
        MvPowerSeries.C (α i) + (mvHenselRoot P_h (α i) - MvPowerSeries.C (α i)) := by ring
    conv_rhs => rw [hsplit]
    rw [map_add]
    congr 1
    have hC_deg : (MvPolynomial.C (α i) : MvPolynomial (Fin n) L).totalDegree ≤ d :=
      (totalDegree_C _).trans_le (Nat.zero_le d)
    simpa using (truncTotal_coe_of_totalDegree_le hC_deg).symm
  have hm_fac : (m.factorial : F) ≠ 0 :=
    hchar.factorial_ne_zero (hmd.trans (charZeroOrGt_le_pow5 d).1)
  obtain ⟨hPhi0, hPhim⟩ := coeff_awPhiPoly_map F φ_map hm_fac
    (fun i => MvPolynomial.C (α i)) u_inv ha_hyp hu_hyp
  have hden0_eq : φ_map (MvPolynomial.C (h₀.coeff m)) ^ (m * D_z) *
      ∏ i : Fin m, ∑ s ∈ range (D_z + 1), φ_map (MvPolynomial.C (D_den.coeff s)) *
        MvPolynomial.C (α i) ^ s =
      MvPolynomial.C (∏ i : Fin m, γ i ^ (2 * d + 1)) := by
    have hm1_coeff : h₀.coeff m = 1 := by rw [← hspec_deg]; exact hspec_mon
    rw [hm1_coeff, map_one, map_one, one_pow, one_mul,
      prod_congr rfl fun i _ => hDden_sum i, map_prod]
  have hPhi0_eq : φ_map (Phi.coeff 0) = MvPolynomial.C (∏ i : Fin m, γ i ^ (2 * d + 1)) :=
    hPhi0.trans hden0_eq
  have hc_den_L : ι c_den = ∏ i : Fin m, γ i ^ (2 * d + 1) := by
    have hc := congrArg MvPolynomial.constantCoeff hPhi0_eq
    simpa [c_den, hφ_coe] using hc
  have hc_den_ne : c_den ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hc_den_L
    exact prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hγ_ne i)) hc_den_L.symm
  have hPhim_L : MvPolynomial.map ι (Phi.coeff m) =
      MvPolynomial.C (ι c_den) *
        ∏ i : Fin m, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (α i)) := by
    have hm_esymm := hPhim m
    rw [hden0_eq, ← hc_den_L, Finset.esymm_map_val] at hm_esymm
    have hcard : powersetCard m (univ : Finset (Fin m)) = {univ} := by
      convert powersetCard_self (univ : Finset (Fin m)); simp
    rw [hcard, sum_singleton] at hm_esymm
    exact hm_esymm.trans (congrArg _ (prod_congr rfl fun i _ => hG_sum i))
  have hPhim_deg : (Phi.coeff m).totalDegree ≤ d ^ 2 := by
    have hdeg_eq : (MvPolynomial.map ι (Phi.coeff m)).totalDegree = (Phi.coeff m).totalDegree := by
      apply le_antisymm (totalDegree_map_le' _ _)
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro s hs
      refine le_totalDegree (mem_support_iff.mpr ?_)
      rw [coeff_map]
      exact fun h0 => mem_support_iff.mp hs (ι.injective (by simpa using h0))
    rw [← hdeg_eq, hPhim_L]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin m, (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (α i))).totalDegree
        ≤ ∑ _i : Fin m, d := sum_le_sum fun i _ => totalDegree_truncTotal_succ_le _
      _ = m * d := by rw [sum_const, card_fin, smul_eq_mul]
      _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right d hmd
  refine ⟨hc_den_ne, hPhim_deg, ?_⟩
  apply MvPolynomial.map_injective ι ι.injective
  have hshift_map (p : MvPolynomial (Fin n) F) :
      MvPolynomial.map ι (MvPolynomial.shift (-b) p) =
        MvPolynomial.shift (fun i => - ι (b i)) (MvPolynomial.map ι p) := by
    let Ξ₁ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) L :=
      (MvPolynomial.map ι).comp (MvPolynomial.shift (-b)).toRingHom
    let Ξ₂ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) L :=
      (MvPolynomial.shift (fun i => - ι (b i))).toRingHom.comp (MvPolynomial.map ι)
    have hΞ : Ξ₁ = Ξ₂ :=
      ringHom_ext (fun c => by simp [Ξ₁, Ξ₂, MvPolynomial.shift])
        fun i => by simp [Ξ₁, Ξ₂, MvPolynomial.shift]
    exact RingHom.congr_fun hΞ p
  have hshift_cancel (p : MvPolynomial (Fin n) L) (v : Fin n → L) :
      MvPolynomial.shift (-v) (MvPolynomial.shift v p) = p := by
    have hhom : (MvPolynomial.shift (-v)).comp (MvPolynomial.shift v) = AlgHom.id L _ :=
      algHom_ext fun i => by simp [MvPolynomial.shift]
    exact AlgHom.congr_fun hhom p
  have hmap_tr (q₀ : MvPolynomial (Fin n) F) :
      MvPolynomial.map ι (truncateTotalDegree d q₀) =
        truncateTotalDegree d (MvPolynomial.map ι q₀) := by
    ext s
    rw [coeff_map, coeff_truncateTotalDegree, coeff_truncateTotalDegree, coeff_map]
    split_ifs <;> simp
  have htr_lin (c : L) (q₀ : MvPolynomial (Fin n) L) :
      truncateTotalDegree d (MvPolynomial.C c * q₀) =
        MvPolynomial.C c * truncateTotalDegree d q₀ := by
    ext s
    rw [coeff_truncateTotalDegree, coeff_C_mul, coeff_C_mul, coeff_truncateTotalDegree]
    split_ifs <;> ring
  have hprod_hensel := prod_X_sub_C_mvHenselRoot (L := L) hPh_mon hspec_sep
  have hcoeff0 := congrArg (fun P => P.coeff 0) hprod_hensel
  have hlhs0 : (mvPolyToPowerSeriesPoly (L := L) P_h).coeff 0 =
      (((MvPolynomial.C (ι c_m⁻¹) : MvPolynomial (Fin n) L) *
        MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h)) :
          MvPowerSeries (Fin n) L) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_mvPolyToPowerSeriesPoly_eq_aeval]
    have hPh_map : MvPolynomial.map ι P_h =
        MvPolynomial.C (ι c_m⁻¹) * MvPolynomial.map ι (preprocPoly a b h) := by
      simp [P_h]
    rw [hPh_map, map_mul, aeval_C, MvPowerSeries.algebraMap_apply, MvPolynomial.coe_C]
    congr 1
    let Ω₁ : MvPolynomial (Fin n) F →+* MvPowerSeries (Fin n) L :=
      (aeval (Fin.lastCases (0 : MvPowerSeries (Fin n) L) MvPowerSeries.X) :
        MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
        ((MvPolynomial.map ι).comp (preprocPoly a b).toRingHom)
    let Ω₂ : MvPolynomial (Fin n) F →+* MvPowerSeries (Fin n) L :=
      MvPolynomial.coeToMvPowerSeries.ringHom.comp
        ((MvPolynomial.shift (fun i => ι (b i))).toRingHom.comp (MvPolynomial.map ι))
    have hΩ : Ω₁ = Ω₂ :=
      ringHom_ext (fun c => by simp [Ω₁, Ω₂, MvPolynomial.shift,
          MvPowerSeries.algebraMap_apply])
        fun i => by simp [Ω₁, Ω₂, MvPolynomial.shift, MvPowerSeries.algebraMap_apply]
    exact RingHom.congr_fun hΩ h
  have hrhs0 : (∏ x ∈ Z, (Polynomial.X -
      Polynomial.C (mvHenselRoot P_h x) : Polynomial (MvPowerSeries (Fin n) L))).coeff 0 =
      (-1) ^ m * ∏ i : Fin m, mvHenselRoot P_h (α i) := by
    rw [coeff_zero_prod_X_sub_C, hZ_card]
    congr 1
    rw [← prod_coe_sort Z]
    exact (eqZ.prod_comp fun x : Z => mvHenselRoot P_h x.1).symm
  change (mvPolyToPowerSeriesPoly (L := L) P_h).coeff 0 =
    (∏ x ∈ Z, (Polynomial.X - Polynomial.C (mvHenselRoot P_h x))).coeff 0 at hcoeff0
  rw [hlhs0, hrhs0] at hcoeff0
  have htrunc_eq := congrArg (MvPowerSeries.truncTotal (d + 1)) hcoeff0
  have hshift_h_deg : (MvPolynomial.C (ι c_m⁻¹) *
      MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h)).totalDegree ≤ d := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_aeval_le (fun i => ?_) _).trans
      ((totalDegree_map_le' _ _).trans (hh_deg.le.trans hmd))
    exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _)
      ((totalDegree_C _).trans_le (Nat.zero_le 1)))
  have htr_neg : MvPowerSeries.truncTotal (d + 1)
      ((-1 : MvPowerSeries (Fin n) L) ^ m * ∏ i : Fin m, mvHenselRoot P_h (α i)) =
      (-1) ^ m * MvPowerSeries.truncTotal (d + 1) (∏ i : Fin m, mvHenselRoot P_h (α i)) := by
    have h1 : (-1 : MvPowerSeries (Fin n) L) ^ m = MvPowerSeries.C ((-1 : L) ^ m) := by simp
    have h2 : (-1 : MvPolynomial (Fin n) L) ^ m = MvPolynomial.C ((-1 : L) ^ m) := by simp
    rw [h1, h2]; ext u
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_C_mul, coeff_C_mul,
      MvPowerSeries.coeff_truncTotal_eq_ite]
    split_ifs <;> ring
  rw [← MvPolynomial.coe_mul, truncTotal_coe_of_totalDegree_le hshift_h_deg, htr_neg,
    truncTotal_prod_eq_truncateTotalDegree] at htrunc_eq
  rw [hshift_map, map_mul, map_C, hmap_tr, hPhim_L, htr_lin, ← mul_assoc, ← C_mul]
  have hscalar : ι ((-1 : F) ^ m * c_m * c_den⁻¹) * ι c_den = (-1 : L) ^ m * ι c_m := by
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_inv₀, mul_assoc,
      inv_mul_cancel₀ (fun h0 => hc_den_ne (ι.injective (by simpa using h0))), mul_one]
  rw [hscalar, show MvPolynomial.C ((-1 : L) ^ m * ι c_m) *
      truncateTotalDegree d (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1)
        (mvHenselRoot P_h (α i))) =
      MvPolynomial.C (ι c_m) * ((-1) ^ m *
        truncateTotalDegree d (∏ i : Fin m, MvPowerSeries.truncTotal (d + 1)
          (mvHenselRoot P_h (α i))))
      by rw [C_mul, show MvPolynomial.C ((-1 : L) ^ m) = (-1) ^ m by simp]; ring,
    ← htrunc_eq, ← mul_assoc, ← C_mul, map_inv₀, mul_inv_cancel₀
      (fun h0 => hc_m (ι.injective (by simpa using h0))), map_one, one_mul]
  exact hshift_cancel (MvPolynomial.map ι h) (fun i => ι (b i))

/-- Specialization of `paramRootPoly d H` at a base-field scalar `z₀ : F` together with total-degree
bounds on the intermediate Flajolet--Soria summands. -/
theorem evalGAt_algebraic_spec {F : Type*} [Field F] {n d : ℕ}
    {H : MvPolynomial (Fin (n + 1)) F} (hH_deg : H.totalDegree ≤ d) (z₀ : F) :
    let h₁ := (specZeroPoly H).derivative
    let H_z₀ := aeval (Fin.lastCases (X (Fin.last n) + C z₀) fun i => X i.castSucc) H
    let R_w := 2 * d ^ 2 + 3 * d
    H_z₀.totalDegree ≤ d ∧
      (∀ m' ∈ Icc 1 (2 * d),
        (MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m').totalDegree ≤
          R_w) ∧
      MvPolynomial.C (h₁.eval z₀ ^ (2 * d + 1) * z₀) +
        truncateTotalDegree d (∑ m' ∈ Icc 1 (2 * d),
          MvPolynomial.C (h₁.eval z₀ ^ (2 * d - m')) *
            (lastVariableEquiv F n
              (MvPolynomial.pderiv (Fin.last n) H_z₀ *
                (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
              (m' - 1)) =
        (paramRootPoly d H).eval (MvPolynomial.C z₀) := by
  intro h₁ H_z₀ R_w
  have hHz₀_deg : H_z₀.totalDegree ≤ d := by
    refine (totalDegree_aeval_le (fun k => ?_) H).trans hH_deg
    refine Fin.lastCases ?_ (fun i => by rw [Fin.lastCases_castSucc]; exact totalDegree_X_le _) k
    rw [Fin.lastCases_last]
    exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _)
      ((totalDegree_C _).trans_le (Nat.zero_le 1)))
  have hrem_deg : (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀).totalDegree ≤
      d + 1 := by
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_neg _).trans_le (by omega)))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact (totalDegree_X_le _).trans (by omega)
  have hdH_deg : (MvPolynomial.pderiv (Fin.last n) H_z₀).totalDegree ≤ d := by
    rw [← polyHasseDerivLast_one]; exact (totalDegree_polyHasseDerivLast_le 1 H_z₀).trans hHz₀_deg
  refine ⟨hHz₀_deg, fun m' hm' => ?_, ?_⟩
  · have hm2 : m' ≤ 2 * d := (mem_Icc.mp hm').2
    refine (totalDegree_mul _ _).trans ?_
    have hpow := (totalDegree_pow _ m').trans (Nat.mul_le_mul_left m' hrem_deg)
    have hle := Nat.mul_le_mul_right (d + 1) hm2
    dsimp only [R_w]; linarith
  · have hev_id := eval_paramRootPoly_map (L := F) hH_deg z₀
    have hmap_id : (paramRootPoly d H).map (MvPolynomial.map (RingHom.id F)) =
        paramRootPoly d H := by
      ext s m
      simp [Polynomial.coeff_map, MvPolynomial.coeff_map]
    dsimp only at hev_id
    rw [Algebra.algebraMap_self, hmap_id, Polynomial.map_id, MvPolynomial.map_id] at hev_id
    exact hev_id.symm

/-- Existence of valid affine preprocessing parameters and denominator-cleared `awPhiPoly` recovery
data for a positive-degree irreducible divisor `h ∣ f` under `CharZeroOrGt F ((d + 2) ^ 5)`. -/
theorem exists_irreducible_preproc_data {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    {f h : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hh_irr : Irreducible h) (hm1 : 1 ≤ h.totalDegree) (hh_dvd_f : h ∣ f) :
    ∃ (e : ℕ) (a b : Fin n → F) (c_m c_den : F),
      let m := h.totalDegree
      let P_f := preprocPoly a b f
      let H := polyHasseDerivLast (e - 1) P_f
      let h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
      let h₁ := (specZeroPoly H).derivative
      let D_z := (2 * d + 1) * d + 1
      let D_den := h₁ ^ (2 * d + 1)
      let Phi := awPhiPoly F m D_z
        (fun r => MvPolynomial.C (h₀.coeff r))
        (fun s => (paramRootPoly d H).coeff s)
        (fun s => MvPolynomial.C (D_den.coeff s))
      m ≤ d ∧ 1 ≤ e ∧ e ≤ d ∧ c_m ≠ 0 ∧ c_den ≠ 0 ∧
      P_f.totalDegree ≤ d ∧ H.totalDegree ≤ d ∧
      h₀.natDegree = m ∧ D_den.natDegree ≤ D_z ∧
      (Phi.coeff m).totalDegree ≤ d ^ 2 ∧
      MvPolynomial.shift (-b)
        (MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) *
          truncateTotalDegree d (Phi.coeff m)) = h := by
  classical
  have hchar_bounds := charZeroOrGt_le_pow5 d
  obtain ⟨e, q, he1, hed_mul, hq0, hndvd, hf_eq⟩ :=
    exists_pow_mul_not_dvd_of_irreducible hh_irr hf0 hh_dvd_f
  set m := h.totalDegree
  have hmd : m ≤ d := by
    have := Nat.le_mul_of_pos_left m he1; linarith [hed_mul.trans hd]
  have hed : e ≤ d := by
    have := Nat.le_mul_of_pos_right e hm1; linarith [hed_mul.trans hd]
  have hq_deg : q.totalDegree ≤ d := by
    have hhpow0 : h ^ e ≠ 0 := pow_ne_zero e hh_irr.ne_zero
    have htot := hf_eq ▸ hd
    rw [MvPolynomial.totalDegree_mul_of_isDomain hhpow0 hq0] at htot; omega
  have hpderiv : ∃ i₀ : Fin n, pderiv i₀ h ≠ 0 :=
    exists_pderiv_ne_zero_of_natCast_ne_zero hm1 fun k hk1 hkm =>
      hchar.natCast_ne_zero hk1 (hkm.trans (hmd.trans hchar_bounds.1))
  let nodes_S := hchar.natNodes (r := 4 * d ^ 2 + 2 * d + 3) hchar_bounds.2.1
  let S_fin : Finset F := univ.map nodes_S
  have hS_card : 2 * d * (d + d) + d + d + 2 < #S_fin := by
    rw [card_map, card_univ, Fintype.card_fin]; nlinarith
  obtain ⟨a, b, c_m, -, -, _hc_m_eq, hc_m, hPh_mon, hPh_deg, _, hspec_mon, hspec_deg,
    hspec_sep, _, hspec_cop⟩ :=
    exists_valid_preproc_finset hh_irr hmd hq0 hq_deg hndvd hpderiv S_fin hS_card
  obtain ⟨hc_den_ne, hPhim_deg, hrec_h⟩ :=
    awPhiPoly_paramRootPoly_spec hchar hd rfl hm1 hmd he1 hed hf_eq hc_m
      hPh_mon hPh_deg hspec_mon hspec_deg hspec_sep hspec_cop
  have hPf_deg : (preprocPoly a b f).totalDegree ≤ d := (totalDegree_preprocPoly_le a b f).trans hd
  have hH_deg : (polyHasseDerivLast (e - 1) (preprocPoly a b f)).totalDegree ≤ d :=
    (totalDegree_polyHasseDerivLast_le _ _).trans hPf_deg
  have hh₁_deg : (specZeroPoly (polyHasseDerivLast (e - 1)
      (preprocPoly a b f))).derivative.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans ((natDegree_specZeroPoly_le _).trans hH_deg))
  have hDden_deg : ((specZeroPoly (polyHasseDerivLast (e - 1)
      (preprocPoly a b f))).derivative ^ (2 * d + 1)).natDegree ≤ (2 * d + 1) * d + 1 :=
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hh₁_deg)).trans (Nat.le_succ _)
  let c_den : F := constantCoeff ((awPhiPoly F m ((2 * d + 1) * d + 1)
    (fun r => MvPolynomial.C ((specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).coeff r))
    (fun s => (paramRootPoly d (polyHasseDerivLast (e - 1) (preprocPoly a b f))).coeff s)
    (fun s => MvPolynomial.C (((specZeroPoly (polyHasseDerivLast (e - 1)
      (preprocPoly a b f))).derivative ^ (2 * d + 1)).coeff s))).coeff 0)
  exact ⟨e, a, b, c_m, c_den, hmd, he1, hed, hc_m, hc_den_ne, hPf_deg, hH_deg, hspec_deg,
    hDden_deg, hPhim_deg, hrec_h⟩

end ParameterizedRoot

end PaperLib.Computability.Circuit
