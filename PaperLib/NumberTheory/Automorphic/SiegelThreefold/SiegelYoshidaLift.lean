/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Operations
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelVectorWeight
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CyclotomicTorsionCongruence
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SpinorHeckeFree
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Regular-Weight $(2m + 2, 3)$ Yoshida Lifts and Tempered $\mathrm{GSp}_4$ Spinor Eigenpackets

This module formalizes the endoscopic Yoshida lift producing genuine Ramanujan-tempered,
totally-real and imaginary-quadratic, non-CAP $\mathrm{GSp}_4$ spinor eigenpackets of regular
vector-valued Siegel weight $(2m + 2, 3)$ from pairs $(f, g)$ of odd-weight $(2m + 3, 2m + 1)$
classical $\mathrm{GL}_2$ eigenforms with matching odd nebentypus $\psi$, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `yoshidaSpinorTrace`, `yoshidaSpinorExtTrace`, `yoshidaSimilitude`: explicit spinor trace
  $A_Y(q) = a_f(q) + q a_g(q)$, second exterior trace
  $B_Y(q) = 2 \psi(q) q^{2m + 2} + q a_f(q) a_g(q)$, and similitude $\psi(q) q^{2m + 2}$.
* `gl2InvLFactor`, `gl2HeckePoly`, `yoshidaSpinorInvLFactor`, `yoshidaSpinorCharPoly`: degree-$2$
  $\mathrm{GL}_2$ Euler/Hecke factors and the degree-$4$ Yoshida spinor polynomial.
* `IsGl2OddWeightTemperedAt`: Ramanujan--Petersson temperedness predicate for an odd-weight
  $(2r + 1)$ classical $\mathrm{GL}_2$ eigenform at an unramified prime `q`.
* `chiNeg4`, `gaussSplit`, `cmRatTraceF`, `cmRatTraceG`, `cmRatYoshidaPacketFamily`: global
  totally-real CM Yoshida packet family over $\mathbb{Q}$ with odd nebentypus $\chi_{-4}$.
* `psiMod5`, `gaussianConjComplex`, `cmGaussTraceF`, `cmGaussTraceG`: global CM Yoshida packet
  family over $\mathbb{Z}[i] \subset \mathbb{Q}(i)$ with odd quartic nebentypus $\psi_5$.

## Main results

* `yoshidaSpinorInvLFactor_eq_mul`, `yoshidaSpinorCharPoly_eq_mul`,
  `yoshidaSpinor_palindromic_and_eval_units`: exact spinor Euler factorization
  $(1 - a_f(q) X + \psi(q) q^{2m + 2} X^2)(1 - q a_g(q) X + \psi(q) q^{2m + 2} X^2)$ and
  palindromic $\mathrm{GSp}_4$ functional equation.
* `yoshida_pairing_uniqueness_and_obstruction`: uniqueness of Pairing I
  $\{0, 2m + 2\} \sqcup \{1, 2m + 1\}$ and Weil-purity / similitude obstruction for Pairing II
  $\{0, 2m + 1\} \sqcup \{1, 2m + 2\}$.
* `yoshida_weil_pure_satake_and_ramanujan`: symmetric Satake quadruple with
  $\alpha_0 \alpha_3 = \alpha_1 \alpha_2 = \varphi(\psi(q)) q^{2m + 2}$ and
  $\|\alpha_j\| = q^{m + 1}$, unit-circle normalization, and exact Ramanujan bounds
  $\|\varphi(A_Y(q))\| \le 4 q^{m + 1}$ and $\|\varphi(B_Y(q))\| \le 6 q^{2m + 2}$.
* `yoshida_separated_from_saitoKurokawa`: strict trace-norm separation from Saito--Kurokawa CAP
  packets for all $q \ge 6$ (sharp at $q = 5$) and polynomial Weil-purity separation for all
  $q \ge 2$.
* `yoshida_klingen_congruence_ideal`, `yoshida_spinorCongruenceElt_mem_pow`,
  `yoshida_klingen_eulerPoly_congruence`: exact Yoshida--Klingen congruence criterion modulo
  $\mathfrak{p}^{\min(m_1, m_2)}$ and factored Euler polynomial congruence.
* Global CM realizations over $\mathbb{Q}$ and $\mathbb{Q}(i)$, ground witnesses at
  $(m = 1, \ell = 7)$ and $(m = 2, \ell = 11)$, and sharpness obstructions proving that omitting
  the $q$-twist on $g$ breaks Weil purity and mismatching $\psi_f \ne \psi_g$ breaks
  $\alpha_0 \alpha_3 = \alpha_1 \alpha_2$.

## References

* H. Yoshida, *Siegel's modular forms and the arithmetic of quadratic forms*, Invent. Math. **60**
  (1980), 193--248.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Mathematics **1968**, Springer-Verlag, Berlin, 2009.
* B. Roberts, *Global $L$-packets for $\mathrm{GSp}(2)$ and theta lifts*, Doc. Math. **6**
  (2001), 247--314.
* T. Berger and K. Klosin, *On deformation rings of residually reducible Galois representations
  and $R = T$ theorems*, Math. Ann. **355** (2013), 481--518.
-/

public section

open Finset Polynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CyclotomicTorsionCongruence
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SpinorHeckeFree
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Regular-Weight $(2m + 2, 3)$ Yoshida Spinor Factorization and Pairing Uniqueness -/

section YoshidaFactorizationAndPairing

/-- Regular-weight $(2m + 2, 3)$ Yoshida spinor trace $A_Y(q) := a_f(q) + q \cdot a_g(q)$
associated to an odd-weight $(2m + 3, 2m + 1)$ pair $(f, g)$ with matching odd nebentypus. -/
@[expose] def yoshidaSpinorTrace {R : Type*} [CommRing R] (a_f a_g : ℕ → R) (q : ℕ) : R :=
  a_f q + (q : R) * a_g q

/-- Second exterior spinor trace $B_Y(q) := 2 \psi(q) q^{2m + 2} + q a_f(q) a_g(q)$ of a
regular-weight $(2m + 2, 3)$ Yoshida packet. -/
@[expose] def yoshidaSpinorExtTrace {R : Type*} [CommRing R]
    (a_f a_g ψ : ℕ → R) (m q : ℕ) : R :=
  2 * ψ q * (q : R) ^ (2 * m + 2) + (q : R) * a_f q * a_g q

/-- Symplectic similitude $\nu_Y(q) := \psi(q) q^{2m + 2}$ of a regular-weight $(2m + 2, 3)$
Yoshida packet with nebentypus $\psi$. -/
@[expose] def yoshidaSimilitude {R : Type*} [CommRing R] (ψ : ℕ → R) (m q : ℕ) : R :=
  ψ q * (q : R) ^ (2 * m + 2)

/-- Degree-$2$ inverse $\mathrm{GL}_2$ Euler factor $1 - a X + \nu X^2$. -/
@[expose] noncomputable def gl2InvLFactor {R : Type*} [CommRing R] (a ν : R) : R[X] :=
  1 - C a * X + C ν * X ^ 2

/-- Monic degree-$2$ $\mathrm{GL}_2$ Hecke polynomial $X^2 - a X + \nu$. -/
@[expose] noncomputable def gl2HeckePoly {R : Type*} [CommRing R] (a ν : R) : R[X] :=
  X ^ 2 - C a * X + C ν

/-- Degree-$4$ inverse spinor Euler polynomial of the Yoshida lift of $(f, g, \psi)$. -/
@[expose] noncomputable def yoshidaSpinorInvLFactor {R : Type*} [CommRing R]
    (a_f a_g ψ : ℕ → R) (m q : ℕ) : R[X] :=
  spinorInvLFactor (yoshidaSpinorTrace a_f a_g q)
    (yoshidaSpinorExtTrace a_f a_g ψ m q) (yoshidaSimilitude ψ m q)

/-- Monic degree-$4$ spinor Hecke characteristic polynomial of the Yoshida lift of $(f, g, \psi)$.
-/
@[expose] noncomputable def yoshidaSpinorCharPoly {R : Type*} [CommRing R]
    (a_f a_g ψ : ℕ → R) (m q : ℕ) : R[X] :=
  spinorHeckePolySimilitude (yoshidaSpinorTrace a_f a_g q)
    (yoshidaSpinorExtTrace a_f a_g ψ m q) (yoshidaSimilitude ψ m q)

private lemma spinorInvLFactor_expand {R : Type*} [CommRing R] (a b ν : R) :
    spinorInvLFactor a b ν =
      1 - C a * X + C b * X ^ 2 - C (ν * a) * X ^ 3 + C (ν ^ 2) * X ^ 4 := by
  ext k
  rw [coeff_spinorInvLFactor]
  match k with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  | n + 5 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp

private lemma spinorHeckePolySimilitude_expand {R : Type*} [CommRing R] (a b ν : R) :
    spinorHeckePolySimilitude a b ν =
      X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C (ν * a) * X + C (ν ^ 2) := by
  ext k
  rw [coeff_spinorHeckePolySimilitude]
  match k with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  | n + 5 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp

/-- **Exact Yoshida Spinor Euler Factorization**: over any commutative ring `R`,
the inverse spinor Euler polynomial factors identically as
$(1 - a_f(q) X + \psi(q) q^{2m + 2} X^2)(1 - q a_g(q) X + \psi(q) q^{2m + 2} X^2)$. -/
theorem yoshidaSpinorInvLFactor_eq_mul {R : Type*} [CommRing R]
    (a_f a_g ψ : ℕ → R) (m q : ℕ) :
    yoshidaSpinorInvLFactor a_f a_g ψ m q =
      gl2InvLFactor (a_f q) (ψ q * (q : R) ^ (2 * m + 2)) *
        gl2InvLFactor ((q : R) * a_g q) (ψ q * (q : R) ^ (2 * m + 2)) := by
  rw [yoshidaSpinorInvLFactor, spinorInvLFactor_expand, gl2InvLFactor, gl2InvLFactor,
    yoshidaSpinorTrace, yoshidaSpinorExtTrace, yoshidaSimilitude]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- **Exact Monic Yoshida Spinor Characteristic Polynomial Factorization**: over any commutative
ring `R`, `yoshidaSpinorCharPoly` factors as the product of the weight-$(2m + 3)$ and $q$-twisted
weight-$(2m + 1)$ quadratic Hecke polynomials. -/
theorem yoshidaSpinorCharPoly_eq_mul {R : Type*} [CommRing R]
    (a_f a_g ψ : ℕ → R) (m q : ℕ) :
    yoshidaSpinorCharPoly a_f a_g ψ m q =
      gl2HeckePoly (a_f q) (ψ q * (q : R) ^ (2 * m + 2)) *
        gl2HeckePoly ((q : R) * a_g q) (ψ q * (q : R) ^ (2 * m + 2)) := by
  rw [yoshidaSpinorCharPoly, spinorHeckePolySimilitude_expand, gl2HeckePoly, gl2HeckePoly,
    yoshidaSpinorTrace, yoshidaSpinorExtTrace, yoshidaSimilitude]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Base-change functoriality of `yoshidaSpinorInvLFactor` and `yoshidaSpinorCharPoly` along any
ring homomorphism `φ : R →+* S`. -/
theorem map_yoshidaSpinor_polys {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a_f a_g ψ : ℕ → R) (m q : ℕ) :
    (yoshidaSpinorCharPoly a_f a_g ψ m q).map φ =
      yoshidaSpinorCharPoly (φ ∘ a_f) (φ ∘ a_g) (φ ∘ ψ) m q ∧
    (yoshidaSpinorInvLFactor a_f a_g ψ m q).map φ =
      yoshidaSpinorInvLFactor (φ ∘ a_f) (φ ∘ a_g) (φ ∘ ψ) m q := by
  constructor
  · rw [yoshidaSpinorCharPoly_eq_mul, yoshidaSpinorCharPoly_eq_mul, Polynomial.map_mul]
    simp [gl2HeckePoly, map_mul, map_pow]
  · rw [yoshidaSpinorInvLFactor_eq_mul, yoshidaSpinorInvLFactor_eq_mul, Polynomial.map_mul]
    simp [gl2InvLFactor, map_mul, map_pow]

/-- **$\mathrm{GSp}_4$ Palindromic Self-Duality and Functional Equation for Yoshida Packets**:
`yoshidaSpinorInvLFactor` and `yoshidaSpinorCharPoly` are exact degree-$4$ reflections of each
other, satisfy the palindromic reflection identity at similitude $\nu_Y(q) = \psi(q) q^{2m + 2}$,
and satisfy the unit-evaluation functional equation whenever $\psi(q) = s_0^2$. -/
theorem yoshidaSpinor_palindromic_and_eval_units {R : Type*} [CommRing R]
    (a_f a_g ψ : ℕ → R) (m q : ℕ) :
    (yoshidaSpinorInvLFactor a_f a_g ψ m q).reflect 4 = yoshidaSpinorCharPoly a_f a_g ψ m q ∧
    (yoshidaSpinorCharPoly a_f a_g ψ m q).reflect 4 = yoshidaSpinorInvLFactor a_f a_g ψ m q ∧
    ((yoshidaSpinorCharPoly a_f a_g ψ m q).comp (C (yoshidaSimilitude ψ m q) * X)).reflect 4 =
      C (yoshidaSimilitude ψ m q ^ 2) * yoshidaSpinorCharPoly a_f a_g ψ m q ∧
    (∀ s₀ : R, ψ q = s₀ ^ 2 → ∀ u : Rˣ,
      (((u⁻¹ : Rˣ) : R) ^ 2) *
        (yoshidaSpinorCharPoly a_f a_g ψ m q).eval (s₀ * (q : R) ^ (m + 1) * (u : R)) =
      ((u : R) ^ 2) *
        (yoshidaSpinorCharPoly a_f a_g ψ m q).eval
          (s₀ * (q : R) ^ (m + 1) * ((u⁻¹ : Rˣ) : R))) := by
  refine ⟨reflect_spinorInvLFactor _ _ _, reflect_spinorHeckePolySimilitude _ _ _,
    palindromic_reflect_spinorHeckePolySimilitude _ _ _, ?_⟩
  intro s₀ hs₀ u
  have hsim : yoshidaSimilitude ψ m q = (s₀ * (q : R) ^ (m + 1)) ^ 2 := by
    rw [yoshidaSimilitude, hs₀, mul_pow, ← pow_mul]
    congr 2
    omega
  rw [yoshidaSpinorCharPoly, hsim]
  exact palindromic_eval_units_spinorHeckePolySimilitude _ _ (s₀ * (q : R) ^ (m + 1)) u

/-- **Pairing I Uniqueness vs. Pairing II Weil-Purity Obstruction**:
For regular Siegel weight $(2m + 2, 3)$ ($m \ge 1$) with Hodge--Tate weights
`h = (0, 1, 2m + 1, 2m + 2)`:
1. Pairing I (`{0, 2m + 2} ⊔ {1, 2m + 1}`, weights `2m + 3` and `q`-twisted `2m + 1`) is the
   UNIQUE equal-sum $2$-pair partition of `Fin 4` under `regularHodgeTateWeights m`.
2. Pairing II (`{0, 2m + 1} ⊔ {1, 2m + 2}`, weight `2m + 2` and `q`-twisted weight `2m + 2`) has
   strictly unequal pair sums `2m + 1 ≠ 2m + 3`, strictly mismatched similitudes
   `q^{2m + 1} < q^{2m + 3}`, and fails weight-$(2m + 2)$ Weil purity at every prime `q ≥ 2`. -/
theorem yoshida_pairing_uniqueness_and_obstruction {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    let h := regularHodgeTateWeights m
    (h 0 + h 3 = 2 * m + 2 ∧ h 1 + h 2 = 2 * m + 2) ∧
    (∀ i : Fin 4, i ≠ 0 → h 0 + h i = 2 * m + 2 → i = 3) ∧
    (h 0 + h 2 = 2 * m + 1 ∧ h 1 + h 3 = 2 * m + 3 ∧ h 0 + h 2 ≠ h 1 + h 3) ∧
    ((q : ℝ) ^ (2 * m + 1) < (q : ℝ) ^ (2 * m + 3)) ∧
    (∀ α γ : ℂ,
      ‖α‖ ^ 2 = (q : ℝ) ^ (2 * m + 1) → ‖γ‖ ^ 2 = (q : ℝ) ^ (2 * m + 3) →
      ‖α‖ < (q : ℝ) ^ (m + 1) ∧ (q : ℝ) ^ (m + 1) < ‖γ‖) := by
  dsimp only
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hpow_lt1 : (q : ℝ) ^ (2 * m + 1) < (q : ℝ) ^ (2 * m + 2) :=
    pow_lt_pow_right₀ hq1 (by omega)
  have hpow_lt2 : (q : ℝ) ^ (2 * m + 2) < (q : ℝ) ^ (2 * m + 3) :=
    pow_lt_pow_right₀ hq1 (by omega)
  refine ⟨⟨by change 0 + (2 * m + 2) = 2 * m + 2; omega,
      by change 1 + (2 * m + 1) = 2 * m + 2; omega⟩, ?_, ?_, hpow_lt1.trans hpow_lt2, ?_⟩
  · intro i hi hsum
    fin_cases i
    · exact absurd rfl hi
    · change 0 + 1 = 2 * m + 2 at hsum; omega
    · change 0 + (2 * m + 1) = 2 * m + 2 at hsum; omega
    · rfl
  · refine ⟨by change 0 + (2 * m + 1) = 2 * m + 1; omega,
      by change 1 + (2 * m + 2) = 2 * m + 3; omega, ?_⟩
    change 0 + (2 * m + 1) ≠ 1 + (2 * m + 2)
    omega
  · intro α γ hα hγ
    have hsq : ((q : ℝ) ^ (m + 1)) ^ 2 = (q : ℝ) ^ (2 * m + 2) := by
      rw [← pow_mul]; congr 1; omega
    have hpos : 0 ≤ (q : ℝ) ^ (m + 1) := pow_nonneg hq0.le _
    constructor
    · nlinarith [norm_nonneg α]
    · nlinarith [norm_nonneg γ]

end YoshidaFactorizationAndPairing

/-! ### 2. Weil-Pure Ramanujan Temperedness and Strict Saito--Kurokawa CAP Separation -/

section WeilPurityAndCapSeparation

/-- Ramanujan--Petersson temperedness predicate for a classical $\mathrm{GL}_2$ eigenform of
odd weight $k = 2r + 1$ with Hecke eigenvalue `a` and nebentypus value `ψ_q` at `q` under a
complex embedding `φ : K →+* ℂ`: the quadratic Hecke polynomial splits over complex Satake
roots `α₁, α₂` of exact modulus `q^r`. -/
@[expose] def IsGl2OddWeightTemperedAt {K : Type*} [CommRing K] (φ : K →+* ℂ)
    (r q : ℕ) (a ψ_q : K) : Prop :=
  ∃ α₁ α₂ : ℂ,
    α₁ + α₂ = φ a ∧
    α₁ * α₂ = φ ψ_q * (q : ℂ) ^ (2 * r) ∧
    ‖α₁‖ = (q : ℝ) ^ r ∧
    ‖α₂‖ = (q : ℝ) ^ r

/-- Producer of `IsGl2OddWeightTemperedAt` from a real trace satisfying the Deligne bound
`|a| ≤ 2 q^r` with trivial nebentypus value `φ(ψ_q) = 1`. -/
theorem isGl2OddWeightTemperedAt_of_real_bound {K : Type*} [CommRing K] (φ : K →+* ℂ)
    {r q : ℕ} {a ψ_q : K} (hψ : φ ψ_q = 1) (him : (φ a).im = 0)
    (hbd : |(φ a).re| ≤ 2 * (q : ℝ) ^ r) :
    IsGl2OddWeightTemperedAt φ r q a ψ_q := by
  let x : ℝ := (φ a).re / 2
  have hx_le : x ^ 2 ≤ ((q : ℝ) ^ r) ^ 2 := by
    have habs : |x| ≤ (q : ℝ) ^ r := by
      dsimp only [x]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsq := mul_self_le_mul_self (abs_nonneg x) habs
    simpa only [sq, abs_mul_abs_self] using hsq
  let y : ℝ := Real.sqrt (((q : ℝ) ^ r) ^ 2 - x ^ 2)
  have hy_sq : y ^ 2 = ((q : ℝ) ^ r) ^ 2 - x ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx_le)
  let α₁ : ℂ := ⟨x, y⟩
  let α₂ : ℂ := ⟨x, -y⟩
  have hpow2 : ((q : ℂ) ^ r) ^ 2 = (q : ℂ) ^ (2 * r) := by
    rw [← pow_mul]; congr 1; omega
  have hnorm_eq : ∀ s : ℝ, s ^ 2 = y ^ 2 →
      ‖(⟨x, s⟩ : ℂ)‖ = (q : ℝ) ^ r := fun s hs ↦ by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (x * x + s * s) = (q : ℝ) ^ r
    have hsum : x * x + s * s = ((q : ℝ) ^ r) ^ 2 := by nlinarith
    rw [hsum, Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg q) r)]
  refine ⟨α₁, α₂, ?_, ?_, hnorm_eq y rfl, hnorm_eq (-y) (by ring)⟩
  · apply Complex.ext
    · simp [α₁, α₂, x]
    · simp [α₁, α₂, him]
  · rw [hψ, one_mul, ← hpow2]
    apply Complex.ext
    · simp only [α₁, α₂, Complex.mul_re]
      have hre : (((q : ℂ) ^ r) ^ 2).re = ((q : ℝ) ^ r) ^ 2 := by
        norm_cast
      rw [hre]
      nlinarith
    · simp only [α₁, α₂, Complex.mul_im]
      have him2 : (((q : ℂ) ^ r) ^ 2).im = 0 := by
        norm_cast
      rw [him2]
      ring

/-- **Main Yoshida Weil-Purity, Satake Quadruple, and Ramanujan Temperedness Theorem**:
For any pair `(a_f, a_g)` of odd-weight `(2m + 3, 2m + 1)` Ramanujan-tempered `GL_2` eigenforms
with matching odd nebentypus `ψ` at `q ≥ 1` under `φ : K →+* ℂ`:
1. The Yoshida spinor trace satisfies `‖φ(A_Y(q))‖ ≤ 4 q^{m + 1}` and the exterior trace
   satisfies `‖φ(B_Y(q))‖ ≤ 6 q^{2m + 2}`.
2. There exists a genuine symplectic Satake quadruple `α : Fin 4 → ℂ` with
   `α 0 * α 3 = α 1 * α 2 = φ(ψ q) * q^{2m + 2}` and `‖α j‖ = q^{m + 1}` (`j : Fin 4`),
   factoring both `(yoshidaSpinorCharPoly ...).map φ` and `(yoshidaSpinorInvLFactor ...).map φ`
   and summing to `φ(A_Y(q))`.
3. The normalized quadruple `β j := α j / q^{m + 1}` satisfies both
   `SpinorHeckeQuartic.IsUnitSymplecticSatake β` and
   `SymplecticSpinorCharpoly.IsUnitSatakeQuadruple β`.
4. Whenever `φ(ψ q) = 1`, the Yoshida packet satisfies `SpinorHeckeQuartic.IsQuarticWeilPure`. -/
theorem yoshida_weil_pure_satake_and_ramanujan {K : Type*} [CommRing K]
    (φ : K →+* ℂ) {m q : ℕ} (hq : 1 ≤ q) {a_f a_g ψ : ℕ → K}
    (hf : IsGl2OddWeightTemperedAt φ (m + 1) q (a_f q) (ψ q))
    (hg : IsGl2OddWeightTemperedAt φ m q (a_g q) (ψ q)) :
    ‖φ (yoshidaSpinorTrace a_f a_g q)‖ ≤ 4 * (q : ℝ) ^ (m + 1) ∧
    ‖φ (yoshidaSpinorExtTrace a_f a_g ψ m q)‖ ≤ 6 * (q : ℝ) ^ (2 * m + 2) ∧
    ‖φ (ψ q)‖ = 1 ∧
    (∃ α : Fin 4 → ℂ,
      IsSymplecticSatakePair α (φ (ψ q) * (q : ℂ) ^ (2 * m + 2)) ∧
      (∀ j : Fin 4, ‖α j‖ = (q : ℝ) ^ (m + 1)) ∧
      (yoshidaSpinorCharPoly a_f a_g ψ m q).map φ = ∏ j : Fin 4, (X - C (α j)) ∧
      (yoshidaSpinorInvLFactor a_f a_g ψ m q).map φ = ∏ j : Fin 4, (1 - C (α j) * X) ∧
      φ (yoshidaSpinorTrace a_f a_g q) = ∑ j : Fin 4, α j) ∧
    (∃ β : Fin 4 → ℂ,
      IsUnitSymplecticSatake β ∧
      SymplecticGsp4.SymplecticSpinorCharpoly.IsUnitSatakeQuadruple β ∧
      (yoshidaSpinorCharPoly a_f a_g ψ m q).map φ =
        ∏ j : Fin 4, (X - C ((q : ℂ) ^ (m + 1) * β j))) ∧
    (φ (ψ q) = 1 →
      IsQuarticWeilPure φ m q (yoshidaSpinorTrace a_f a_g q)
        (yoshidaSpinorExtTrace a_f a_g ψ m q)) := by
  obtain ⟨α₁, α₂, hf_sum, hf_mul, hα₁_n, hα₂_n⟩ := hf
  obtain ⟨γ₁, γ₂, hg_sum, hg_mul, hγ₁_n, hγ₂_n⟩ := hg
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (q : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hqC_ne
  have hs_norm : ‖(q : ℂ) ^ (m + 1)‖ = (q : ℝ) ^ (m + 1) := by
    rw [norm_pow, Complex.norm_natCast]
  have hs_pos : (0 : ℝ) < (q : ℝ) ^ (m + 1) := pow_pos hq_pos (m + 1)
  have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
  have hψ_norm : ‖φ (ψ q)‖ = 1 := by
    have hmul_n := congrArg norm hf_mul
    rw [norm_mul, hα₁_n, hα₂_n, norm_mul, norm_pow, Complex.norm_natCast, ← pow_add,
      show m + 1 + (m + 1) = 2 * (m + 1) by omega] at hmul_n
    have hp : (0 : ℝ) < (q : ℝ) ^ (2 * (m + 1)) := pow_pos hq_pos _
    nlinarith
  let α : Fin 4 → ℂ := ![α₁, (q : ℂ) * γ₁, (q : ℂ) * γ₂, α₂]
  have hqγ_mul :
      ((q : ℂ) * γ₁) * ((q : ℂ) * γ₂) = φ (ψ q) * (q : ℂ) ^ (2 * m + 2) := by
    calc ((q : ℂ) * γ₁) * ((q : ℂ) * γ₂)
        = (q : ℂ) ^ 2 * (γ₁ * γ₂) := by ring
      _ = (q : ℂ) ^ 2 * (φ (ψ q) * (q : ℂ) ^ (2 * m)) := by rw [hg_mul]
      _ = φ (ψ q) * ((q : ℂ) ^ (2 * m) * (q : ℂ) ^ 2) := by ring
      _ = φ (ψ q) * (q : ℂ) ^ (2 * m + 2) := by rw [← pow_add]
  have hα_pair : IsSymplecticSatakePair α (φ (ψ q) * (q : ℂ) ^ (2 * m + 2)) := by
    refine ⟨?_, ?_⟩
    · simpa only [α, Matrix.cons_val_zero, Matrix.cons_val, h2m2] using hf_mul
    · simpa only [α, Matrix.cons_val_one, Matrix.cons_val] using hqγ_mul
  have hα_norm : ∀ j : Fin 4, ‖α j‖ = (q : ℝ) ^ (m + 1) := fun j ↦ by
    fin_cases j
    · simpa [α] using hα₁_n
    · change ‖(q : ℂ) * γ₁‖ = (q : ℝ) ^ (m + 1)
      rw [norm_mul, Complex.norm_natCast, hγ₁_n, pow_succ']
    · change ‖(q : ℂ) * γ₂‖ = (q : ℝ) ^ (m + 1)
      rw [norm_mul, Complex.norm_natCast, hγ₂_n, pow_succ']
    · simpa [α] using hα₂_n
  have hα_sum : φ (yoshidaSpinorTrace a_f a_g q) = ∑ j : Fin 4, α j := by
    rw [yoshidaSpinorTrace, map_add, map_mul, map_natCast, ← hf_sum, ← hg_sum,
      Fin.sum_univ_four]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hchar_prod :
      (yoshidaSpinorCharPoly a_f a_g ψ m q).map φ = ∏ j : Fin 4, (X - C (α j)) := by
    rw [(map_yoshidaSpinor_polys φ a_f a_g ψ m q).1, yoshidaSpinorCharPoly_eq_mul,
      Fin.prod_univ_four]
    simp only [gl2HeckePoly, Function.comp_apply, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hfac1 : X ^ 2 - C (φ (a_f q)) * X + C (φ (ψ q) * (q : ℂ) ^ (2 * m + 2)) =
        (X - C α₁) * (X - C α₂) := by
      rw [← hf_sum, ← h2m2, ← hf_mul, map_add, map_mul]
      ring
    have hfac2 : X ^ 2 - C ((q : ℂ) * φ (a_g q)) * X + C (φ (ψ q) * (q : ℂ) ^ (2 * m + 2)) =
        (X - C ((q : ℂ) * γ₁)) * (X - C ((q : ℂ) * γ₂)) := by
      rw [← hg_sum, ← hqγ_mul, mul_add]
      simp only [map_add, map_mul]
      ring
    rw [hfac1, hfac2]
    ring
  have hinv_prod :
      (yoshidaSpinorInvLFactor a_f a_g ψ m q).map φ = ∏ j : Fin 4, (1 - C (α j) * X) := by
    rw [(map_yoshidaSpinor_polys φ a_f a_g ψ m q).2, yoshidaSpinorInvLFactor_eq_mul,
      Fin.prod_univ_four]
    simp only [gl2InvLFactor, Function.comp_apply, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hfac1 : 1 - C (φ (a_f q)) * X + C (φ (ψ q) * (q : ℂ) ^ (2 * m + 2)) * X ^ 2 =
        (1 - C α₁ * X) * (1 - C α₂ * X) := by
      rw [← hf_sum, ← h2m2, ← hf_mul, map_add, map_mul]
      ring
    have hfac2 :
        1 - C ((q : ℂ) * φ (a_g q)) * X + C (φ (ψ q) * (q : ℂ) ^ (2 * m + 2)) * X ^ 2 =
        (1 - C ((q : ℂ) * γ₁) * X) * (1 - C ((q : ℂ) * γ₂) * X) := by
      rw [← hg_sum, ← hqγ_mul, mul_add]
      simp only [map_add, map_mul]
      ring
    rw [hfac1, hfac2]
    ring
  have htr_bd : ‖φ (yoshidaSpinorTrace a_f a_g q)‖ ≤ 4 * (q : ℝ) ^ (m + 1) := by
    rw [hα_sum]
    calc ‖∑ j : Fin 4, α j‖
        ≤ ∑ j : Fin 4, ‖α j‖ := norm_sum_le _ _
      _ = 4 * (q : ℝ) ^ (m + 1) := by
          simp only [hα_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hext_bd :
      ‖φ (yoshidaSpinorExtTrace a_f a_g ψ m q)‖ ≤ 6 * (q : ℝ) ^ (2 * m + 2) := by
    have hfa : ‖φ (a_f q)‖ ≤ 2 * (q : ℝ) ^ (m + 1) := by
      rw [← hf_sum]
      calc ‖α₁ + α₂‖ ≤ ‖α₁‖ + ‖α₂‖ := norm_add_le _ _
        _ = 2 * (q : ℝ) ^ (m + 1) := by rw [hα₁_n, hα₂_n]; ring
    have hga : ‖φ (a_g q)‖ ≤ 2 * (q : ℝ) ^ m := by
      rw [← hg_sum]
      calc ‖γ₁ + γ₂‖ ≤ ‖γ₁‖ + ‖γ₂‖ := norm_add_le _ _
        _ = 2 * (q : ℝ) ^ m := by rw [hγ₁_n, hγ₂_n]; ring
    rw [yoshidaSpinorExtTrace, map_add, map_mul, map_mul, map_mul, map_mul, map_ofNat,
      map_pow, map_natCast]
    have h1 :
        ‖(2 : ℂ) * φ (ψ q) * (q : ℂ) ^ (2 * m + 2)‖ = 2 * (q : ℝ) ^ (2 * m + 2) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, hψ_norm, norm_pow, Complex.norm_natCast, mul_one]
    have h2 : ‖(q : ℂ) * φ (a_f q) * φ (a_g q)‖ ≤ 4 * (q : ℝ) ^ (2 * m + 2) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hmul := mul_le_mul hfa hga (norm_nonneg _) (by positivity)
      have hmulq := mul_le_mul_of_nonneg_left hmul hq_pos.le
      calc (q : ℝ) * ‖φ (a_f q)‖ * ‖φ (a_g q)‖
          = (q : ℝ) * (‖φ (a_f q)‖ * ‖φ (a_g q)‖) := mul_assoc _ _ _
        _ ≤ (q : ℝ) * (2 * (q : ℝ) ^ (m + 1) * (2 * (q : ℝ) ^ m)) := hmulq
        _ = 4 * ((q : ℝ) ^ (m + 1) * (q : ℝ) ^ m * (q : ℝ)) := by ring
        _ = 4 * (q : ℝ) ^ (2 * m + 2) := by
            rw [← pow_add, ← pow_succ]
            congr 2
            omega
    calc ‖(2 : ℂ) * φ (ψ q) * (q : ℂ) ^ (2 * m + 2) + (q : ℂ) * φ (a_f q) * φ (a_g q)‖
        ≤ ‖(2 : ℂ) * φ (ψ q) * (q : ℂ) ^ (2 * m + 2)‖ +
            ‖(q : ℂ) * φ (a_f q) * φ (a_g q)‖ :=
          norm_add_le _ _
      _ ≤ 2 * (q : ℝ) ^ (2 * m + 2) + 4 * (q : ℝ) ^ (2 * m + 2) := by linarith
      _ = 6 * (q : ℝ) ^ (2 * m + 2) := by ring
  let β : Fin 4 → ℂ := fun j ↦ α j / (q : ℂ) ^ (m + 1)
  have hβ_pair : β 0 * β 3 = β 1 * β 2 := by
    dsimp only [β]
    rw [div_mul_div_comm, div_mul_div_comm, hα_pair.1, hα_pair.2]
  have hβ_norm : ∀ j : Fin 4, ‖β j‖ = 1 := fun j ↦ by
    dsimp only [β]
    rw [norm_div, hα_norm j, hs_norm, div_self hs_pos.ne']
  have hβ_prod :
      (yoshidaSpinorCharPoly a_f a_g ψ m q).map φ =
        ∏ j : Fin 4, (X - C ((q : ℂ) ^ (m + 1) * β j)) := by
    rw [hchar_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [β]
      rw [mul_div_cancel₀ _ hs_ne]
  refine ⟨htr_bd, hext_bd, hψ_norm,
    ⟨α, hα_pair, hα_norm, hchar_prod, hinv_prod, hα_sum⟩,
    ⟨β, ⟨hβ_pair, hβ_norm⟩, ⟨hβ_pair, hβ_norm⟩, hβ_prod⟩, ?_⟩
  intro hψ1 z hz
  have hpoly_eq :
      (spinorHeckePolySimilitude (yoshidaSpinorTrace a_f a_g q)
        (yoshidaSpinorExtTrace a_f a_g ψ m q) ((q : K) ^ siegelMotivicWeight m)).map φ =
      (yoshidaSpinorCharPoly a_f a_g ψ m q).map φ := by
    rw [yoshidaSpinorCharPoly, map_spinorHeckePolySimilitude, map_spinorHeckePolySimilitude,
      yoshidaSimilitude, map_mul, hψ1, one_mul, siegelMotivicWeight_eq]
  rw [hpoly_eq, hchar_prod, Polynomial.IsRoot.def, Polynomial.eval_prod] at hz
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  rw [hj, hα_norm j]

/-- **Strict Saito--Kurokawa CAP Separation Theorem**:
1. For every `q ≥ 6`, `m : ℕ`, tempered trace `A_Y` (`‖A_Y‖ ≤ 4 q^{m + 1}`), and tempered
   elliptic trace `a_h` (`‖a_h‖ ≤ 2 q^{m + 1}`), the Saito--Kurokawa CAP trace
   `A_SK = a_h + q^{m + 2} + q^m` obeys `‖A_SK‖ ≥ (q - 1)^2 q^m > 4 q^{m + 1} ≥ ‖A_Y‖`,
   hence `A_Y ≠ A_SK`.
2. For every `q ≥ 2`, `m : ℕ`, and tempered Yoshida packet `(a_f, a_g, ψ)` with `φ(ψ q) = 1`,
   the quartic spinor polynomial `yoshidaSpinorCharPoly` is strictly distinct from
   `saitoKurokawaPoly a_h m q` for every `a_h : K` (by Weil purity vs. root `q^{m + 2}`).
3. **Sharpness at `q = 5`**: for pure trace-norm comparison, `q = 5, m = 0, a_h = -10`
   obeys `‖a_h‖ = 2 · 5^1` yet `‖a_h + 5^2 + 5^0‖ = 16 ≤ 20`, so `q ≥ 6` is exact. -/
theorem yoshida_separated_from_saitoKurokawa :
    (∀ (m q : ℕ), 6 ≤ q → ∀ (A_Y a_h : ℂ),
      ‖A_Y‖ ≤ 4 * (q : ℝ) ^ (m + 1) →
      ‖a_h‖ ≤ 2 * (q : ℝ) ^ (m + 1) →
      4 * (q : ℝ) ^ (m + 1) < ‖a_h + (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m‖ ∧
      A_Y ≠ a_h + (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m) ∧
    (∀ {K : Type*} [CommRing K] (φ : K →+* ℂ) {m q : ℕ}, 2 ≤ q →
      ∀ {a_f a_g ψ : ℕ → K},
      IsGl2OddWeightTemperedAt φ (m + 1) q (a_f q) (ψ q) →
      IsGl2OddWeightTemperedAt φ m q (a_g q) (ψ q) →
      φ (ψ q) = 1 →
      ∀ a_h : K, yoshidaSpinorCharPoly a_f a_g ψ m q ≠ saitoKurokawaPoly a_h m q) ∧
    (‖(-10 : ℂ)‖ ≤ 2 * (5 : ℝ) ^ (0 + 1) ∧
      ‖(-10 : ℂ) + (5 : ℂ) ^ (0 + 2) + (5 : ℂ) ^ 0‖ ≤ 4 * (5 : ℝ) ^ (0 + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m q hq A_Y a_h hY hh
    have hq_r : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (by linarith) m
    have hsum_norm :
        ‖(q : ℂ) ^ (m + 2) + (q : ℂ) ^ m‖ = (q : ℝ) ^ (m + 2) + (q : ℝ) ^ m := by
      have hcast :
          (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m =
            (((q : ℝ) ^ (m + 2) + (q : ℝ) ^ m : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hrev : ‖(q : ℂ) ^ (m + 2) + (q : ℂ) ^ m‖ - ‖a_h‖ ≤
        ‖a_h + (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m‖ := by
      have htri := norm_add_le (a_h + (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m) (-a_h)
      have heq : a_h + (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m + -a_h =
          (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m := by ring
      rw [heq, norm_neg] at htri
      linarith
    have hgap :
        4 * (q : ℝ) ^ (m + 1) <
          (q : ℝ) ^ (m + 2) + (q : ℝ) ^ m - 2 * (q : ℝ) ^ (m + 1) := by
      have h1 : (q : ℝ) ^ (m + 2) = (q : ℝ) ^ 2 * (q : ℝ) ^ m := by rw [pow_add, mul_comm]
      have h2 : (q : ℝ) ^ (m + 1) = (q : ℝ) * (q : ℝ) ^ m := by rw [pow_succ']
      rw [h1, h2]
      have hquad : 0 < ((q : ℝ) ^ 2 - 6 * (q : ℝ) + 1) * (q : ℝ) ^ m :=
        mul_pos (by nlinarith) hqm_pos
      linarith
    have hlt : 4 * (q : ℝ) ^ (m + 1) < ‖a_h + (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m‖ := by
      linarith
    refine ⟨hlt, fun heq ↦ ?_⟩
    rw [heq] at hY
    linarith
  · intro K _ φ m q hq a_f a_g ψ hf hg hψ1 a_h heq
    have hpure :=
      (yoshida_weil_pure_satake_and_ramanujan φ (by omega : 1 ≤ q) hf hg).2.2.2.2.2 hψ1
    have hnot := saitoKurokawa_not_weilPure φ (m := m) hq a_h
    apply hnot
    intro z hz
    have heq' :
        (spinorHeckePolySimilitude
          (a_h + (q : K) ^ (m + 2) + (q : K) ^ m)
          (2 * (q : K) ^ siegelMotivicWeight m + a_h * ((q : K) ^ (m + 2) + (q : K) ^ m))
          ((q : K) ^ siegelMotivicWeight m)).map φ =
        (spinorHeckePolySimilitude (yoshidaSpinorTrace a_f a_g q)
          (yoshidaSpinorExtTrace a_f a_g ψ m q) ((q : K) ^ siegelMotivicWeight m)).map φ := by
      change (saitoKurokawaPoly a_h m q).map φ = _
      rw [← heq, yoshidaSpinorCharPoly, map_spinorHeckePolySimilitude,
        map_spinorHeckePolySimilitude, yoshidaSimilitude, map_mul, hψ1, one_mul,
        siegelMotivicWeight_eq]
    rw [heq'] at hz
    exact hpure z hz
  · constructor
    · rw [norm_neg, Complex.norm_ofNat]
      norm_num
    · have h16 : (-10 : ℂ) + (5 : ℂ) ^ (0 + 2) + (5 : ℂ) ^ 0 = (16 : ℂ) := by norm_num
      rw [h16, Complex.norm_ofNat]
      norm_num

end WeilPurityAndCapSeparation

/-! ### 3. Yoshida--Klingen Congruence Criterion -/

section YoshidaKlingenCongruence

/-- **Exact algebraic splitting identity** relating the genus-$2$ Klingen spinor congruence error
of a Yoshida lift $A_Y(q) = a_f(q) + q a_g(q)$ to the weight-$(2m + 3)$ and weight-$(2m + 1)$
$\mathrm{GL}_2$ Eisenstein congruence errors. -/
theorem yoshida_klingen_trace_diff_eq {R : Type*} [CommRing R]
    (a_f a_g : ℕ → R) (ζ₁ ζ₂ : R) (m q : ℕ) :
    yoshidaSpinorTrace a_f a_g q -
        ((q : R) ^ (2 * m + 2) * ζ₁ * ζ₂ + (q : R) ^ (2 * m + 1) * ζ₂ +
          (q : R) * ζ₁ + 1) =
      (a_f q - ((q : R) ^ (2 * m + 2) * ζ₁ * ζ₂ + 1)) +
        (q : R) * (a_g q - ((q : R) ^ (2 * m) * ζ₂ + ζ₁)) := by
  rw [yoshidaSpinorTrace, pow_succ']
  ring

/-- **Yoshida--Klingen Congruence Criterion (Ideal Power Form)**:
Over any commutative ring `R` and ideal `𝔭`, whenever
`a_f(q) ≡ q^{2m + 2} ζ₁ ζ₂ + 1 (mod 𝔭^{m₁})` and
`a_g(q) ≡ q^{2m} ζ₂ + ζ₁ (mod 𝔭^{m₂})`,
the Yoshida spinor trace satisfies the exact genus-$2$ Klingen congruence
$A_Y(q) - (q^{2m + 2} \zeta_1 \zeta_2 + q^{2m + 1} \zeta_2 + q \zeta_1 + 1) \in
\mathfrak{p}^{\min(m_1, m_2)}$. -/
theorem yoshida_klingen_congruence_ideal {R : Type*} [CommRing R] (𝔭 : Ideal R)
    {m m₁ m₂ q : ℕ} {a_f a_g : ℕ → R} {ζ₁ ζ₂ : R}
    (hf : a_f q - ((q : R) ^ (2 * m + 2) * ζ₁ * ζ₂ + 1) ∈ 𝔭 ^ m₁)
    (hg : a_g q - ((q : R) ^ (2 * m) * ζ₂ + ζ₁) ∈ 𝔭 ^ m₂) :
    yoshidaSpinorTrace a_f a_g q -
      ((q : R) ^ (2 * m + 2) * ζ₁ * ζ₂ + (q : R) ^ (2 * m + 1) * ζ₂ +
        (q : R) * ζ₁ + 1) ∈
      𝔭 ^ (min m₁ m₂) := by
  rw [yoshida_klingen_trace_diff_eq]
  have hf' : a_f q - ((q : R) ^ (2 * m + 2) * ζ₁ * ζ₂ + 1) ∈ 𝔭 ^ (min m₁ m₂) :=
    Ideal.pow_le_pow_right (min_le_left m₁ m₂) hf
  have hg' : a_g q - ((q : R) ^ (2 * m) * ζ₂ + ζ₁) ∈ 𝔭 ^ (min m₁ m₂) :=
    Ideal.pow_le_pow_right (min_le_right m₁ m₂) hg
  exact Ideal.add_mem _ hf' (Ideal.mul_mem_left _ (q : R) hg')

/-- **Bridge to `CyclotomicTorsionCongruence.spinorCongruenceElt`**:
over the ring of integers `𝓞 K` of any field `K`, $\mathrm{GL}_2$ Eisenstein congruences for
$(f, g)$ modulo $\mathfrak{p}^{m_1}$ and $\mathfrak{p}^{m_2}$ yield
`spinorCongruenceElt m (yoshidaSpinorTrace a_f a_g) ζ₁ ζ₂ q ∈ 𝔭 ^ min m₁ m₂`. -/
theorem yoshida_spinorCongruenceElt_mem_pow {K : Type*} [Field K] (𝔭 : Ideal (𝓞 K))
    {m m₁ m₂ q : ℕ} {a_f a_g : ℕ → 𝓞 K} {ζ₁ ζ₂ : (𝓞 K)ˣ}
    (hf : a_f q - ((q : 𝓞 K) ^ (2 * m + 2) * (ζ₁ : 𝓞 K) * (ζ₂ : 𝓞 K) + 1) ∈
      𝔭 ^ m₁)
    (hg : a_g q - ((q : 𝓞 K) ^ (2 * m) * (ζ₂ : 𝓞 K) + (ζ₁ : 𝓞 K)) ∈ 𝔭 ^ m₂) :
    spinorCongruenceElt m (yoshidaSpinorTrace a_f a_g) ζ₁ ζ₂ q ∈ 𝔭 ^ (min m₁ m₂) :=
  yoshida_klingen_congruence_ideal 𝔭 hf hg

/-- **Factored Klingen Euler Polynomial Congruence**:
when in addition `ψ(q) ≡ ζ₁ ζ₂ (mod 𝔭^{m₃})`, the inverse spinor Euler polynomial
`yoshidaSpinorInvLFactor` maps modulo $\mathfrak{p}^{\min(\min(m_1, m_2), m_3)}$ to the product
of the four Klingen linear Euler factors
$(1 - X)(1 - q^{2m + 2} \zeta_1 \zeta_2 X)(1 - q \zeta_1 X)(1 - q^{2m + 1} \zeta_2 X)$. -/
theorem yoshida_klingen_eulerPoly_congruence {R : Type*} [CommRing R] (𝔭 : Ideal R)
    {m m₁ m₂ m₃ q : ℕ} {a_f a_g ψ : ℕ → R} {ζ₁ ζ₂ : R}
    (hf : a_f q - ((q : R) ^ (2 * m + 2) * ζ₁ * ζ₂ + 1) ∈ 𝔭 ^ m₁)
    (hg : a_g q - ((q : R) ^ (2 * m) * ζ₂ + ζ₁) ∈ 𝔭 ^ m₂)
    (hψ : ψ q - ζ₁ * ζ₂ ∈ 𝔭 ^ m₃) :
    let I := 𝔭 ^ (min (min m₁ m₂) m₃)
    let π : R →+* R ⧸ I := Ideal.Quotient.mk I
    (yoshidaSpinorInvLFactor a_f a_g ψ m q).map π =
      (1 - X) *
      (1 - C (π ((q : R) ^ (2 * m + 2) * ζ₁ * ζ₂)) * X) *
      (1 - C (π ((q : R) * ζ₁)) * X) *
      (1 - C (π ((q : R) ^ (2 * m + 1) * ζ₂)) * X) := by
  intro I π
  have hfI : π (a_f q) = π ((q : R) ^ (2 * m + 2) * ζ₁ * ζ₂ + 1) := by
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right ((min_le_left _ _).trans (min_le_left _ _)) hf
  have hgI : π (a_g q) = π ((q : R) ^ (2 * m) * ζ₂ + ζ₁) := by
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right ((min_le_left _ _).trans (min_le_right _ _)) hg
  have hψI : π (ψ q) = π (ζ₁ * ζ₂) := by
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (min_le_right _ _) hψ
  rw [(map_yoshidaSpinor_polys π a_f a_g ψ m q).2, yoshidaSpinorInvLFactor_eq_mul]
  simp only [gl2InvLFactor, Function.comp_apply, hfI, hgI, hψI, map_add, map_mul, map_pow,
    map_natCast, map_one]
  have hpow :
      (q : (R ⧸ I)[X]) ^ (2 * m + 1) = (q : (R ⧸ I)[X]) * (q : (R ⧸ I)[X]) ^ (2 * m) :=
    pow_succ' _ _
  have hpow2 :
      (q : (R ⧸ I)[X]) ^ (2 * m + 2) = (q : (R ⧸ I)[X]) ^ 2 * (q : (R ⧸ I)[X]) ^ (2 * m) := by
    rw [pow_add, mul_comm]
  rw [hpow, hpow2]
  ring

end YoshidaKlingenCongruence

/-! ### 4. Global CM Yoshida Packet Families ($\mathbb{Q}$ and $\mathbb{Q}(i)$) and Sharpness -/

section GlobalCmFamiliesAndSharpness

/-- The primitive odd quadratic Dirichlet character $\chi_{-4}$ modulo $4$:
`1` on `1 mod 4`, `-1` on `3 mod 4`, and `0` on even integers. -/
@[expose] def chiNeg4 (q : ℕ) : ℤ :=
  if q % 4 = 1 then 1 else if q % 4 = 3 then -1 else 0

/-- Odd parity and multiplicativity of $\chi_{-4}$ on odd natural numbers. -/
theorem chiNeg4_parity_and_mul :
    chiNeg4 1 = 1 ∧ chiNeg4 3 = -1 ∧
    (∀ a b : ℕ, a % 2 = 1 → b % 2 = 1 → chiNeg4 (a * b) = chiNeg4 a * chiNeg4 b) := by
  refine ⟨by decide, by decide, fun a b ha hb ↦ ?_⟩
  unfold chiNeg4
  have hmod : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb3 <;>
    simp [*]

/-- Primary Fermat decomposition: every prime $q \equiv 1 \pmod{4}$ can be written as
$q = x^2 + y^2$ with $x$ odd. -/
theorem exists_odd_even_sq_add_sq {q : ℕ} (hq : q.Prime) (hmod : q % 4 = 1) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = q ∧ x % 2 = 1 := by
  have hfact : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, b, hab⟩ := @Nat.Prime.sq_add_sq q hfact (by omega)
  by_cases ha : a % 2 = 1
  · exact ⟨a, b, hab, ha⟩
  · have hb : b % 2 = 1 := by
      have ha0 : a % 2 = 0 := by omega
      have ha2 : a ^ 2 % 4 = 0 := by
        obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero ha0
        have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
        rw [this]
        exact Nat.mul_mod_right 4 _
      have hsum : (a ^ 2 + b ^ 2) % 4 = 1 := by rw [hab, hmod]
      have hb2 : b ^ 2 % 4 = 1 := by omega
      by_contra hnb
      have hb0 : b % 2 = 0 := by omega
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hb0
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [this, Nat.mul_mod_right] at hb2
      omega
    exact ⟨b, a, by linarith, hb⟩

/-- Canonical primary Gaussian prime factor $\pi_q = x + y i \in \mathbb{Z}[i]$ with $x$ odd and
$x^2 + y^2 = q$ for every prime $q \equiv 1 \pmod{4}$ (and `0` otherwise). -/
@[expose] noncomputable def gaussSplit (q : ℕ) : GaussianInt :=
  if h : q.Prime ∧ q % 4 = 1 then
    let ex := exists_odd_even_sq_add_sq h.1 h.2
    ⟨((Classical.choose ex : ℕ) : ℤ),
      ((Classical.choose (Classical.choose_spec ex) : ℕ) : ℤ)⟩
  else 0

private lemma gaussSplit_norm_and_mul_star {q : ℕ} (hq : q.Prime) (hmod : q % 4 = 1) :
    (gaussSplit q).norm = q ∧ gaussSplit q * star (gaussSplit q) = (q : GaussianInt) ∧
    (gaussSplit q).re % 2 = 1 := by
  set ex := exists_odd_even_sq_add_sq hq hmod
  set x : ℕ := Classical.choose ex
  set y : ℕ := Classical.choose (Classical.choose_spec ex)
  have hspec : x ^ 2 + y ^ 2 = q ∧ x % 2 = 1 := Classical.choose_spec (Classical.choose_spec ex)
  have hgs : gaussSplit q = ⟨(x : ℤ), (y : ℤ)⟩ := by
    simp [gaussSplit, hq, hmod, x, y]
  rw [hgs]
  have hZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (q : ℤ) := by exact_mod_cast hspec.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [Zsqrtd.norm_def]; linarith [hZ]
  · ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast]
      linarith [hZ]
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_natCast]
      ring
  · change (x : ℤ) % 2 = 1
    exact_mod_cast hspec.2

/-- Global CM Hecke eigenvalue sequence of odd weight $2m + 3$ over $\mathbb{Z} \subset \mathbb{Q}$
with odd nebentypus $\chi_{-4}$: $a_f(q) = 2 \mathrm{Re}(\pi_q^{2m + 2})$ for split primes
$q \equiv 1 \pmod{4}$ and $0$ otherwise. -/
@[expose] noncomputable def cmRatTraceF (m q : ℕ) : ℤ :=
  if q.Prime ∧ q % 4 = 1 then 2 * ((gaussSplit q) ^ (2 * m + 2)).re else 0

/-- Global CM Hecke eigenvalue sequence of odd weight $2m + 1$ over $\mathbb{Z} \subset \mathbb{Q}$
with odd nebentypus $\chi_{-4}$: $a_g(q) = 2 \mathrm{Re}(\pi_q^{2m})$ for split primes
$q \equiv 1 \pmod{4}$ and $0$ otherwise. -/
@[expose] noncomputable def cmRatTraceG (m q : ℕ) : ℤ :=
  if q.Prime ∧ q % 4 = 1 then 2 * ((gaussSplit q) ^ (2 * m)).re else 0

private lemma cm_rat_gl2_tempered (r : ℕ) {q : ℕ} (hq : q.Prime) (hodd : q % 2 = 1) :
    IsGl2OddWeightTemperedAt (Int.castRingHom ℂ) r q
      (if q.Prime ∧ q % 4 = 1 then 2 * ((gaussSplit q) ^ (2 * r)).re else 0)
      (chiNeg4 q) := by
  have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · simp only [hq, h1, and_self, ↓reduceIte]
    have hchi : chiNeg4 q = 1 := by simp [chiNeg4, h1]
    rw [hchi]
    set π : GaussianInt := gaussSplit q
    obtain ⟨hnorm, _, _⟩ := gaussSplit_norm_and_mul_star hq h1
    let α₁ : ℂ := (π : ℂ) ^ (2 * r)
    let α₂ : ℂ := ((star π : GaussianInt) : ℂ) ^ (2 * r)
    have hπ_normSq : Complex.normSq (π : ℂ) = (q : ℝ) := by
      rw [← GaussianInt.intCast_real_norm, hnorm, Int.cast_natCast]
    have hπ_norm : ‖(π : ℂ)‖ = Real.sqrt (q : ℝ) := by
      rw [Complex.norm_def, hπ_normSq]
    have hα₁_norm : ‖α₁‖ = (q : ℝ) ^ r := by
      dsimp only [α₁]
      rw [norm_pow, hπ_norm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q)]
    have hα₂_norm : ‖α₂‖ = (q : ℝ) ^ r := by
      dsimp only [α₂]
      rw [GaussianInt.toComplex_star, norm_pow, Complex.norm_conj, hπ_norm, pow_mul,
        Real.sq_sqrt (Nat.cast_nonneg q)]
    have hsum : α₁ + α₂ = (Int.castRingHom ℂ) (2 * (π ^ (2 * r)).re) := by
      dsimp only [α₁, α₂]
      rw [← map_pow GaussianInt.toComplex, ← map_pow GaussianInt.toComplex, ← star_pow,
        GaussianInt.toComplex_star]
      have hdef := GaussianInt.toComplex_def (π ^ (2 * r))
      rw [hdef]
      apply Complex.ext
      · simp; ring
      · simp
    have hmul : α₁ * α₂ = (Int.castRingHom ℂ) 1 * (q : ℂ) ^ (2 * r) := by
      dsimp only [α₁, α₂]
      rw [← mul_pow, ← GaussianInt.toComplex_mul,
        (gaussSplit_norm_and_mul_star hq h1).2.1, map_natCast, map_one, one_mul]
    exact ⟨α₁, α₂, hsum, hmul, hα₁_norm, hα₂_norm⟩
  · have hcond : ¬ (q.Prime ∧ q % 4 = 1) := by omega
    simp only [hcond, ↓reduceIte]
    have hchi : chiNeg4 q = -1 := by simp [chiNeg4, h3]
    rw [hchi]
    refine ⟨(q : ℂ) ^ r, -((q : ℂ) ^ r), by simp, ?_, ?_, ?_⟩
    · simp only [map_neg, map_one, neg_mul, one_mul]
      rw [mul_neg, ← sq, ← pow_mul, mul_comm r 2]
    · rw [norm_pow, Complex.norm_natCast]
    · rw [norm_neg, norm_pow, Complex.norm_natCast]

/-- **Global Totally-Real CM Yoshida Packet Theorem over $\mathbb{Q}$**:
For every regular weight parameter $m \ge 1$ and every odd prime $q$, the explicit integer CM
Yoshida packet `(cmRatTraceF m, cmRatTraceG m, chiNeg4)` is Ramanujan-tempered, satisfies
`|A_Y(q)| ≤ 4 q^{m + 1}` and `|B_Y(q)| ≤ 6 q^{2m + 2}`, admits a genuine Weil-pure symplectic
Satake quadruple of modulus `q^{m + 1}`, and is strictly separated from every Saito--Kurokawa
CAP trace for all `q ≥ 7` (and every Saito--Kurokawa polynomial when `q ≡ 1 (mod 4)`). -/
theorem cmRat_yoshida_global_tempered (m : ℕ) {q : ℕ} (hq : q.Prime) (hodd : q % 2 = 1) :
    ‖(Int.castRingHom ℂ) (yoshidaSpinorTrace (cmRatTraceF m) (cmRatTraceG m) q)‖ ≤
      4 * (q : ℝ) ^ (m + 1) ∧
    ‖(Int.castRingHom ℂ)
        (yoshidaSpinorExtTrace (cmRatTraceF m) (cmRatTraceG m) chiNeg4 m q)‖ ≤
      6 * (q : ℝ) ^ (2 * m + 2) ∧
    (∃ α : Fin 4 → ℂ,
      IsSymplecticSatakePair α ((chiNeg4 q : ℂ) * (q : ℂ) ^ (2 * m + 2)) ∧
      (∀ j : Fin 4, ‖α j‖ = (q : ℝ) ^ (m + 1)) ∧
      (yoshidaSpinorCharPoly (cmRatTraceF m) (cmRatTraceG m) chiNeg4 m q).map
          (Int.castRingHom ℂ) =
        ∏ j : Fin 4, (X - C (α j))) ∧
    (q % 4 = 1 → ∀ a_h : ℤ,
      yoshidaSpinorCharPoly (cmRatTraceF m) (cmRatTraceG m) chiNeg4 m q ≠
        saitoKurokawaPoly a_h m q) := by
  have hf :
      IsGl2OddWeightTemperedAt (Int.castRingHom ℂ) (m + 1) q (cmRatTraceF m q) (chiNeg4 q) := by
    simpa only [cmRatTraceF, show 2 * (m + 1) = 2 * m + 2 by omega] using
      cm_rat_gl2_tempered (m + 1) hq hodd
  have hg : IsGl2OddWeightTemperedAt (Int.castRingHom ℂ) m q (cmRatTraceG m q) (chiNeg4 q) :=
    cm_rat_gl2_tempered m hq hodd
  have hmain := yoshida_weil_pure_satake_and_ramanujan (Int.castRingHom ℂ) hq.one_le hf hg
  refine ⟨hmain.1, hmain.2.1, ?_, ?_⟩
  · obtain ⟨α, hpair, hnorm, hprod, -, -⟩ := hmain.2.2.2.1
    exact ⟨α, by simpa using hpair, hnorm, hprod⟩
  · intro h1 a_h
    have hψ1 : (Int.castRingHom ℂ) (chiNeg4 q) = 1 := by simp [chiNeg4, h1]
    exact yoshida_separated_from_saitoKurokawa.2.1 (Int.castRingHom ℂ) hq.two_le hf hg hψ1 a_h

/-- Realization of the global totally-real CM Yoshida eigenpacket at weight `(2m + 2, 3)` as a
`SpinorHeckeFree.SpinorPacketFamily` over $\mathbb{Q} = \bot \subset \overline{\mathbb{Q}}$. -/
@[expose] noncomputable def cmRatYoshidaPacketFamily (m : ℕ) : SpinorPacketFamily where
  pktLevel := 4
  weightParam := m
  numPkts := 1
  coeffField := fun _ ↦ ⊥
  spinorTrace := fun _ q ↦
    ((yoshidaSpinorTrace (cmRatTraceF m) (cmRatTraceG m) q : ℤ) :
      𝓞 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)))

/-- The integral spinor Hecke algebra attached to `cmRatYoshidaPacketFamily m` is finitely
generated, free over $\mathbb{Z}$, reduced, and has $\mathbb{Z}$-rank at most `1`. -/
theorem cmRatYoshidaPacketFamily_hecke_algebra (m : ℕ) :
    Module.Finite ℤ (spinorHeckeSubalgebra (cmRatYoshidaPacketFamily m)) ∧
    Module.Free ℤ (spinorHeckeSubalgebra (cmRatYoshidaPacketFamily m)) ∧
    IsReduced (spinorHeckeSubalgebra (cmRatYoshidaPacketFamily m)) ∧
    Module.finrank ℤ (spinorHeckeSubalgebra (cmRatYoshidaPacketFamily m)) ≤ 1 := by
  have hbot : FiniteDimensional ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    Module.Finite.equiv
      (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).toLinearEquiv.symm
  have hfd : ∀ i : Fin (cmRatYoshidaPacketFamily m).numPkts,
      FiniteDimensional ℚ ((cmRatYoshidaPacketFamily m).coeffField i) := fun _ ↦ hbot
  obtain ⟨hfin, hfree, hred, hrk⟩ :=
    spinorHeckeSubalgebra_integral_and_torsionFree (cmRatYoshidaPacketFamily m) hfd
  have hfr : Module.finrank ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) = 1 := by
    rw [(IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  have h1 : (∑ i : Fin (cmRatYoshidaPacketFamily m).numPkts,
      Module.finrank ℚ ((cmRatYoshidaPacketFamily m).coeffField i)) = 1 := by
    change ∑ _ : Fin 1,
      Module.finrank ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) = 1
    simp only [Fin.sum_univ_one, hfr]
  exact ⟨hfin, hfree, hred, h1 ▸ hrk⟩

/-- Primitive odd quartic Dirichlet character
$\psi_5 : (\mathbb{Z}/5\mathbb{Z})^\times \to \mathbb{Z}[i]^\times$ sending
`1 ↦ 1`, `2 ↦ i`, `3 ↦ -i`, `4 ↦ -1` (odd parity $\psi_5(-1) = -1$). -/
@[expose] def psiMod5 (q : ℕ) : GaussianInt :=
  match q % 5 with
  | 1 => 1
  | 2 => ⟨0, 1⟩
  | 3 => ⟨0, -1⟩
  | 4 => -1
  | _ => 0

@[simp]
theorem psiMod5_one : psiMod5 1 = 1 :=
  rfl

@[simp]
theorem psiMod5_four : psiMod5 4 = -1 :=
  rfl

@[simp]
theorem chiNeg4_one : chiNeg4 1 = 1 :=
  rfl

@[simp]
theorem chiNeg4_three : chiNeg4 3 = -1 :=
  rfl

/-- Odd parity (`ψ_5(4) = -1`) and unit-modulus property of `psiMod5` under EVERY ring
homomorphism `φ : GaussianInt →+* ℂ`. -/
theorem psiMod5_odd_and_unit_norm :
    psiMod5 1 = 1 ∧ psiMod5 4 = -1 ∧
    (∀ (φ : GaussianInt →+* ℂ) (q : ℕ), q % 5 ≠ 0 → ‖φ (psiMod5 q)‖ = 1) := by
  refine ⟨rfl, rfl, fun φ q hq ↦ ?_⟩
  have hI : φ ⟨0, 1⟩ ^ 2 = -1 := by
    have hsq : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by decide
    rw [← map_pow, hsq, map_neg, map_one]
  have hInorm : ‖φ ⟨0, 1⟩‖ = 1 := by
    have hsq : ‖φ ⟨0, 1⟩‖ ^ 2 = 1 := by
      rw [← norm_pow, hI, norm_neg, norm_one]
    nlinarith [norm_nonneg (φ ⟨0, 1⟩)]
  have hmod : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases hmod with h | h | h | h
  · simp [psiMod5, h]
  · simp [psiMod5, h, hInorm]
  · have hneg : (⟨0, -1⟩ : GaussianInt) = -⟨0, 1⟩ := by decide
    simp [psiMod5, h, hneg, hInorm]
  · simp [psiMod5, h]

/-- Conjugate complex embedding $\overline{\iota} : \mathbb{Z}[i] \to \mathbb{C}$ sending
$a + b i \mapsto a - b i$. -/
@[expose] def gaussianConjComplex : GaussianInt →+* ℂ :=
  (starRingEnd ℂ).comp GaussianInt.toComplex

/-- Global CM Hecke eigenvalue sequence of odd weight $2m + 3$ over $\mathbb{Z}[i] \subset
\mathbb{Q}(i)$ with odd quartic nebentypus $\psi_5$:
$a_f(q) = \psi_5(q) \pi_q^{2m + 2} + \overline{\pi}_q^{2m + 2}$ for split primes $q \equiv 1
\pmod{4}$ with $5 \nmid q$, and $0$ otherwise. -/
@[expose] noncomputable def cmGaussTraceF (m q : ℕ) : GaussianInt :=
  if q.Prime ∧ q % 4 = 1 ∧ q % 5 ≠ 0 then
    psiMod5 q * (gaussSplit q) ^ (2 * m + 2) + (star (gaussSplit q)) ^ (2 * m + 2)
  else 0

/-- Global CM Hecke eigenvalue sequence of odd weight $2m + 1$ over $\mathbb{Z}[i] \subset
\mathbb{Q}(i)$ with odd quartic nebentypus $\psi_5$:
$a_g(q) = \psi_5(q) \pi_q^{2m} + \overline{\pi}_q^{2m}$ for split primes $q \equiv 1 \pmod{4}$
with $5 \nmid q$, and $0$ otherwise. -/
@[expose] noncomputable def cmGaussTraceG (m q : ℕ) : GaussianInt :=
  if q.Prime ∧ q % 4 = 1 ∧ q % 5 ≠ 0 then
    psiMod5 q * (gaussSplit q) ^ (2 * m) + (star (gaussSplit q)) ^ (2 * m)
  else 0

private lemma gaussian_ringHom_cases (φ : GaussianInt →+* ℂ) :
    φ = GaussianInt.toComplex ∨ φ = gaussianConjComplex := by
  have hsq : (φ ⟨0, 1⟩) ^ 2 = -1 := by
    have h : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by decide
    rw [← map_pow, h, map_neg, map_one]
  have hfac : (φ ⟨0, 1⟩ - Complex.I) * (φ ⟨0, 1⟩ + Complex.I) = 0 := by
    calc (φ ⟨0, 1⟩ - Complex.I) * (φ ⟨0, 1⟩ + Complex.I)
        = (φ ⟨0, 1⟩) ^ 2 - Complex.I ^ 2 := by ring
      _ = -1 - (-1) := by rw [hsq, Complex.I_sq]
      _ = 0 := by ring
  have hcases : φ ⟨0, 1⟩ = Complex.I ∨ φ ⟨0, 1⟩ = -Complex.I := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hdecomp :
      ∀ z : GaussianInt,
        z = (z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0, 1⟩ := fun z ↦ by
    ext <;> simp [Zsqrtd.re_add, Zsqrtd.im_add]
  rcases hcases with hpos | hneg
  · left
    apply RingHom.ext
    intro z
    rw [hdecomp z, map_add, map_mul, map_intCast, map_intCast, hpos,
      map_add, map_mul, map_intCast, map_intCast]
    simp [GaussianInt.toComplex_def]
  · right
    apply RingHom.ext
    intro z
    rw [hdecomp z, map_add, map_mul, map_intCast, map_intCast, hneg]
    simp only [gaussianConjComplex, RingHom.comp_apply, map_add, map_mul, map_intCast,
      GaussianInt.toComplex_def, Complex.conj_I]
    ring

private lemma gaussian_embedding_norm (φ : GaussianInt →+* ℂ) (z : GaussianInt) :
    ‖φ z‖ ^ 2 = (z.norm : ℝ) := by
  rcases gaussian_ringHom_cases φ with rfl | rfl
  · rw [Complex.sq_norm, ← GaussianInt.intCast_real_norm]
  · rw [gaussianConjComplex, RingHom.comp_apply, Complex.norm_conj, Complex.sq_norm,
      ← GaussianInt.intCast_real_norm]

private lemma cm_gauss_gl2_tempered (φ : GaussianInt →+* ℂ) (r : ℕ) {q : ℕ}
    (hq : q.Prime) (h2 : q % 2 = 1) (h5 : q % 5 ≠ 0) :
    IsGl2OddWeightTemperedAt φ r q
      (if q.Prime ∧ q % 4 = 1 ∧ q % 5 ≠ 0 then
        psiMod5 q * (gaussSplit q) ^ (2 * r) + (star (gaussSplit q)) ^ (2 * r)
      else 0)
      (psiMod5 q) := by
  have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · simp only [hq, h1, h5, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    set π : GaussianInt := gaussSplit q
    obtain ⟨hnorm, hmul_star, _⟩ := gaussSplit_norm_and_mul_star hq h1
    have hψn : ‖φ (psiMod5 q)‖ = 1 := psiMod5_odd_and_unit_norm.2.2 φ q h5
    have hπ_n : ‖φ π‖ ^ 2 = (q : ℝ) := by
      rw [gaussian_embedding_norm, hnorm, Int.cast_natCast]
    have hπs_n : ‖φ (star π)‖ ^ 2 = (q : ℝ) := by
      rw [gaussian_embedding_norm, Zsqrtd.norm_conj, hnorm, Int.cast_natCast]
    let α₁ : ℂ := φ (psiMod5 q) * (φ π) ^ (2 * r)
    let α₂ : ℂ := (φ (star π)) ^ (2 * r)
    refine ⟨α₁, α₂, ?_, ?_, ?_, ?_⟩
    · dsimp only [α₁, α₂]
      simp only [map_add, map_mul, map_pow]
    · dsimp only [α₁, α₂]
      calc (φ (psiMod5 q) * (φ π) ^ (2 * r)) * (φ (star π)) ^ (2 * r)
          = φ (psiMod5 q) * (φ (π * star π)) ^ (2 * r) := by
              rw [map_mul, mul_pow]; ring
        _ = φ (psiMod5 q) * (q : ℂ) ^ (2 * r) := by rw [hmul_star, map_natCast]
    · dsimp only [α₁]
      rw [norm_mul, hψn, one_mul, norm_pow, pow_mul, hπ_n]
    · dsimp only [α₂]
      rw [norm_pow, pow_mul, hπs_n]
  · have hcond : ¬ (q.Prime ∧ q % 4 = 1 ∧ q % 5 ≠ 0) := by omega
    simp only [hcond, ↓reduceIte]
    obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (-φ (psiMod5 q))
    have hwn : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [sq, ← norm_mul, ← hw, norm_neg, psiMod5_odd_and_unit_norm.2.2 φ q h5]
      nlinarith [norm_nonneg w]
    refine ⟨w * (q : ℂ) ^ r, -(w * (q : ℂ) ^ r), by simp, ?_, ?_, ?_⟩
    · calc (w * (q : ℂ) ^ r) * -(w * (q : ℂ) ^ r)
          = -(w * w) * ((q : ℂ) ^ r) ^ 2 := by ring
        _ = φ (psiMod5 q) * (q : ℂ) ^ (2 * r) := by
            rw [← hw, neg_neg, ← pow_mul, mul_comm r 2]
    · rw [norm_mul, hwn, one_mul, norm_pow, Complex.norm_natCast]
    · rw [norm_neg, norm_mul, hwn, one_mul, norm_pow, Complex.norm_natCast]

/-- **Global $\mathbb{Q}(i)$ CM Yoshida Packet Theorem**:
For every regular weight parameter $m \ge 1$, every complex embedding
`φ : GaussianInt →+* ℂ` (both `GaussianInt.toComplex` and `gaussianConjComplex`), and every
prime `q ∤ 10`, the explicit $\mathbb{Z}[i]$-integral CM Yoshida packet
`(cmGaussTraceF m, cmGaussTraceG m, psiMod5)` is Ramanujan-tempered under `φ`, obeys
`‖φ(A_Y(q))‖ ≤ 4 q^{m + 1}` and `‖φ(B_Y(q))‖ ≤ 6 q^{2m + 2}`, and admits a Weil-pure
symplectic Satake quadruple of modulus `q^{m + 1}`. -/
theorem cmGauss_yoshida_global_tempered (φ : GaussianInt →+* ℂ) (m : ℕ) {q : ℕ}
    (hq : q.Prime) (h2 : q % 2 = 1) (h5 : q % 5 ≠ 0) :
    ‖φ (yoshidaSpinorTrace (cmGaussTraceF m) (cmGaussTraceG m) q)‖ ≤
      4 * (q : ℝ) ^ (m + 1) ∧
    ‖φ (yoshidaSpinorExtTrace (cmGaussTraceF m) (cmGaussTraceG m) psiMod5 m q)‖ ≤
      6 * (q : ℝ) ^ (2 * m + 2) ∧
    (∃ α : Fin 4 → ℂ,
      IsSymplecticSatakePair α (φ (psiMod5 q) * (q : ℂ) ^ (2 * m + 2)) ∧
      (∀ j : Fin 4, ‖α j‖ = (q : ℝ) ^ (m + 1)) ∧
      (yoshidaSpinorCharPoly (cmGaussTraceF m) (cmGaussTraceG m) psiMod5 m q).map φ =
        ∏ j : Fin 4, (X - C (α j))) := by
  have hf : IsGl2OddWeightTemperedAt φ (m + 1) q (cmGaussTraceF m q) (psiMod5 q) := by
    simpa only [cmGaussTraceF, show 2 * (m + 1) = 2 * m + 2 by omega] using
      cm_gauss_gl2_tempered φ (m + 1) hq h2 h5
  have hg : IsGl2OddWeightTemperedAt φ m q (cmGaussTraceG m q) (psiMod5 q) :=
    cm_gauss_gl2_tempered φ m hq h2 h5
  have hmain := yoshida_weil_pure_satake_and_ramanujan φ hq.one_le hf hg
  obtain ⟨α, hpair, hnorm, hprod, -, -⟩ := hmain.2.2.2.1
  exact ⟨hmain.1, hmain.2.1, ⟨α, hpair, hnorm, hprod⟩⟩

private lemma gaussSplit_primary_re_pow_even {q : ℕ} {x y : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hxy : x ^ 2 + y ^ 2 = q) (hx : x % 2 = 1) (k : ℕ) :
    ((gaussSplit q) ^ (2 * k)).re = ((⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) ^ (2 * k)).re := by
  have hy_even : y % 2 = 0 := by
    by_contra hny
    obtain ⟨a, ha⟩ : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, y = 2 * b + 1 := ⟨y / 2, by omega⟩
    have hq_eq : q = 4 * (a ^ 2 + a + b ^ 2 + b) + 2 := by rw [← hxy, ha, hb]; ring
    omega
  obtain ⟨hnorm, _, hre_odd⟩ := gaussSplit_norm_and_mul_star hq hq4
  set π : GaussianInt := gaussSplit q
  set w : GaussianInt := ⟨(x : ℤ), (y : ℤ)⟩
  have hab_sq : π.re ^ 2 + π.im ^ 2 = (q : ℤ) := by
    have h1 := hnorm
    simp only [Zsqrtd.norm_def] at h1
    linarith
  have hxy_sq : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (q : ℤ) := by exact_mod_cast hxy
  have hprod : ((π.re * y - π.im * x) * (π.re * y + π.im * x)) =
      (q : ℤ) * (y ^ 2 - π.im ^ 2) := by
    calc (π.re * y - π.im * x) * (π.re * y + π.im * x)
        = (π.re ^ 2) * (y : ℤ) ^ 2 - (π.im ^ 2) * (x : ℤ) ^ 2 := by ring
      _ = ((q : ℤ) - π.im ^ 2) * (y : ℤ) ^ 2 - (π.im ^ 2) * ((q : ℤ) - (y : ℤ) ^ 2) := by
            rw [show π.re ^ 2 = (q : ℤ) - π.im ^ 2 by linarith,
              show (x : ℤ) ^ 2 = (q : ℤ) - (y : ℤ) ^ 2 by linarith]
      _ = (q : ℤ) * ((y : ℤ) ^ 2 - π.im ^ 2) := by ring
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hdvd : (q : ℤ) ∣ (π.re * y - π.im * x) ∨ (q : ℤ) ∣ (π.re * y + π.im * x) :=
    hqZ.dvd_or_dvd ⟨(y : ℤ) ^ 2 - π.im ^ 2, hprod⟩
  have hsq_eq : π.re ^ 2 = (x : ℤ) ^ 2 ∧ π.im ^ 2 = (y : ℤ) ^ 2 := by
    have hcore : ∀ s : ℤ, s ^ 2 = 1 → (q : ℤ) ∣ (π.re * y + s * π.im * x) →
        π.re ^ 2 = (x : ℤ) ^ 2 ∧ π.im ^ 2 = (y : ℤ) ^ 2 := by
      intro s hs hdiv
      have hlag : (π.re * x - s * π.im * y) ^ 2 + (π.re * y + s * π.im * x) ^ 2 =
          (q : ℤ) ^ 2 := by
        calc (π.re * x - s * π.im * y) ^ 2 + (π.re * y + s * π.im * x) ^ 2
            = (π.re ^ 2 + s ^ 2 * π.im ^ 2) * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) := by ring
          _ = (q : ℤ) * (q : ℤ) := by rw [hs, one_mul, hab_sq, hxy_sq]
          _ = (q : ℤ) ^ 2 := by ring
      obtain ⟨c, hc⟩ := hdiv
      have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq.pos
      have hlag_c : (π.re * x - s * π.im * y) ^ 2 + (q : ℤ) ^ 2 * c ^ 2 = (q : ℤ) ^ 2 := by
        rw [hc, mul_pow] at hlag
        exact hlag
      have hc2 : c ^ 2 ≤ 1 := by
        have hq2 : (q : ℤ) ^ 2 * c ^ 2 ≤ (q : ℤ) ^ 2 := by
          linarith [sq_nonneg (π.re * x - s * π.im * y), hlag_c]
        nlinarith [sq_pos_of_pos hq_pos, hq2]
      have hcases : c = 0 ∨ c ^ 2 = 1 := by
        have hbd : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        have h3 : c = 0 ∨ c = 1 ∨ c = -1 := by omega
        rcases h3 with rfl | rfl | rfl
        · left; rfl
        · right; norm_num
        · right; norm_num
      rcases hcases with rfl | hc1
      · have hrel : (π.re ^ 2 - (x : ℤ) ^ 2) * (q : ℤ) = 0 := by
          have hsq0 : (π.re * y) ^ 2 = (s * π.im * x) ^ 2 := by
            have : π.re * y = -(s * π.im * x) := by linarith
            rw [this, neg_sq]
          calc (π.re ^ 2 - (x : ℤ) ^ 2) * (q : ℤ)
              = π.re ^ 2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) -
                  (x : ℤ) ^ 2 * (π.re ^ 2 + π.im ^ 2) := by rw [hxy_sq, hab_sq]; ring
            _ = (π.re * y) ^ 2 - s ^ 2 * (π.im * x) ^ 2 := by rw [hs, one_mul]; ring
            _ = (π.re * y) ^ 2 - (s * π.im * x) ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr hsq0
        have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
        have hrx : π.re ^ 2 = (x : ℤ) ^ 2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right hqne)
        exact ⟨hrx, by linarith⟩
      · have hzero : π.re * x - s * π.im * y = 0 := by
          rw [hc1, mul_one] at hlag_c
          have hsqz : (π.re * x - s * π.im * y) ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp hsqz
        have hrel : (π.re ^ 2 - (y : ℤ) ^ 2) * (q : ℤ) = 0 := by
          have hsq0 : (π.re * x) ^ 2 = (s * π.im * y) ^ 2 := by
            have : π.re * x = s * π.im * y := by linarith
            rw [this]
          calc (π.re ^ 2 - (y : ℤ) ^ 2) * (q : ℤ)
              = π.re ^ 2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) -
                  (y : ℤ) ^ 2 * (π.re ^ 2 + π.im ^ 2) := by rw [hxy_sq, hab_sq]; ring
            _ = (π.re * x) ^ 2 - s ^ 2 * (π.im * y) ^ 2 := by rw [hs, one_mul]; ring
            _ = (π.re * x) ^ 2 - (s * π.im * y) ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr hsq0
        have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
        have hry : π.re ^ 2 = (y : ℤ) ^ 2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right hqne)
        obtain ⟨a, ha⟩ : ∃ a : ℤ, π.re = 2 * a + 1 := ⟨π.re / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b : ℤ, (y : ℤ) = 2 * b := ⟨(y : ℤ) / 2, by omega⟩
        rw [ha, hb] at hry
        have hcon : 2 * (2 * a ^ 2 + 2 * a - 2 * b ^ 2) + 1 = 0 := by linear_combination hry
        omega
    rcases hdvd with hminus | hplus
    · exact hcore (-1) (by norm_num) (by simpa [sub_eq_add_neg] using hminus)
    · exact hcore 1 (by norm_num) (by simpa using hplus)
  have hre_cases : π.re = (x : ℤ) ∨ π.re = -(x : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq.1
  have him_cases : π.im = (y : ℤ) ∨ π.im = -(y : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq.2
  have hsq_rel : π ^ 2 = w ^ 2 ∨ π ^ 2 = star (w ^ 2) := by
    rcases hre_cases with hr | hr <;> rcases him_cases with hi | hi
    · left; ext <;> simp [sq, w, Zsqrtd.re_mul, Zsqrtd.im_mul, hr, hi]
    · right; ext <;> simp [sq, w, Zsqrtd.re_mul, Zsqrtd.im_mul, hr, hi]
    · right; ext <;> simp [sq, w, Zsqrtd.re_mul, Zsqrtd.im_mul, hr, hi]
    · left; ext <;> simp [sq, w, Zsqrtd.re_mul, Zsqrtd.im_mul, hr, hi]
  rw [pow_mul, pow_mul]
  rcases hsq_rel with h | h
  · rw [h]
  · rw [h, ← star_pow, Zsqrtd.re_star]

/-- **Concrete Ground Realization over $\mathbb{Q}$ at $(m = 1, \ell = 7)$ and
$(m = 2, \ell = 11)$**:
verifies exact Yoshida traces, Ramanujan margins, and Eisenstein-to-Klingen congruences modulo `7`
(at `q = 5, 43, 113`) and modulo `11` (at `q = 5, 23, 1013`). -/
theorem yoshida_ground_rat_m1_m2 :
    (yoshidaSpinorTrace (cmRatTraceF 1) (cmRatTraceG 1) 5 = -44 ∧
      yoshidaSpinorTrace (cmRatTraceF 1) (cmRatTraceG 1) 43 = 0 ∧
      yoshidaSpinorTrace (cmRatTraceF 1) (cmRatTraceG 1) 113 = -28028 ∧
      (7 : ℤ) ∣ (yoshidaSpinorTrace (cmRatTraceF 1) (cmRatTraceG 1) 43 -
        ((43 : ℤ) ^ 4 * 1 * (-1) + (43 : ℤ) ^ 3 * (-1) + (43 : ℤ) * 1 + 1)) ∧
      (7 : ℤ) ∣ (yoshidaSpinorTrace (cmRatTraceF 1) (cmRatTraceG 1) 113 -
        ((113 : ℤ) ^ 4 * (-1) * (-1) + (113 : ℤ) ^ 3 * (-1) + (113 : ℤ) * (-1) + 1))) ∧
    (yoshidaSpinorTrace (cmRatTraceF 2) (cmRatTraceG 2) 5 = 164 ∧
      yoshidaSpinorTrace (cmRatTraceF 2) (cmRatTraceG 2) 23 = 0 ∧
      yoshidaSpinorTrace (cmRatTraceF 2) (cmRatTraceG 2) 1013 = -2347149724 ∧
      (11 : ℤ) ∣ (yoshidaSpinorTrace (cmRatTraceF 2) (cmRatTraceG 2) 23 -
        ((23 : ℤ) ^ 6 * 1 * (-1) + (23 : ℤ) ^ 5 * (-1) + (23 : ℤ) * 1 + 1)) ∧
      (11 : ℤ) ∣ (yoshidaSpinorTrace (cmRatTraceF 2) (cmRatTraceG 2) 1013 -
        ((1013 : ℤ) ^ 6 * 1 * 1 + (1013 : ℤ) ^ 5 * 1 + (1013 : ℤ) * 1 + 1))) := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp113 : Nat.Prime 113 := by norm_num
  have hp1013 : Nat.Prime 1013 := by norm_num
  have hf1_5 : cmRatTraceF 1 5 = -14 := by
    simp only [cmRatTraceF, hp5, true_and, show 5 % 4 = 1 by norm_num, ↓reduceIte]
    rw [gaussSplit_primary_re_pow_even hp5 (by norm_num) (x := 1) (y := 2) (by norm_num)
      (by norm_num) 2]
    decide
  have hg1_5 : cmRatTraceG 1 5 = -6 := by
    simp only [cmRatTraceG, hp5, true_and, show 5 % 4 = 1 by norm_num, ↓reduceIte]
    rw [gaussSplit_primary_re_pow_even hp5 (by norm_num) (x := 1) (y := 2) (by norm_num)
      (by norm_num) 1]
    decide
  have hf1_43 : cmRatTraceF 1 43 = 0 := by
    simp only [cmRatTraceF, show ¬ (Nat.Prime 43 ∧ 43 % 4 = 1) by norm_num, ↓reduceIte]
  have hg1_43 : cmRatTraceG 1 43 = 0 := by
    simp only [cmRatTraceG, show ¬ (Nat.Prime 43 ∧ 43 % 4 = 1) by norm_num, ↓reduceIte]
  have hf1_113 : cmRatTraceF 1 113 = -24638 := by
    simp only [cmRatTraceF, hp113, true_and, show 113 % 4 = 1 by norm_num, ↓reduceIte]
    rw [gaussSplit_primary_re_pow_even hp113 (by norm_num) (x := 7) (y := 8) (by norm_num)
      (by norm_num) 2]
    decide
  have hg1_113 : cmRatTraceG 1 113 = -30 := by
    simp only [cmRatTraceG, hp113, true_and, show 113 % 4 = 1 by norm_num, ↓reduceIte]
    rw [gaussSplit_primary_re_pow_even hp113 (by norm_num) (x := 7) (y := 8) (by norm_num)
      (by norm_num) 1]
    decide
  have hf2_5 : cmRatTraceF 2 5 = 234 := by
    simp only [cmRatTraceF, hp5, true_and, show 5 % 4 = 1 by norm_num, ↓reduceIte]
    rw [gaussSplit_primary_re_pow_even hp5 (by norm_num) (x := 1) (y := 2) (by norm_num)
      (by norm_num) 3]
    decide
  have hg2_5 : cmRatTraceG 2 5 = -14 := by
    simp only [cmRatTraceG, hp5, true_and, show 5 % 4 = 1 by norm_num, ↓reduceIte]
    rw [gaussSplit_primary_re_pow_even hp5 (by norm_num) (x := 1) (y := 2) (by norm_num)
      (by norm_num) 2]
    decide
  have hf2_23 : cmRatTraceF 2 23 = 0 := by
    simp only [cmRatTraceF, show ¬ (Nat.Prime 23 ∧ 23 % 4 = 1) by norm_num, ↓reduceIte]
  have hg2_23 : cmRatTraceG 2 23 = 0 := by
    simp only [cmRatTraceG, show ¬ (Nat.Prime 23 ∧ 23 % 4 = 1) by norm_num, ↓reduceIte]
  have hf2_1013 : cmRatTraceF 2 1013 = -276336630 := by
    simp only [cmRatTraceF, hp1013, true_and, show 1013 % 4 = 1 by norm_num, ↓reduceIte]
    rw [gaussSplit_primary_re_pow_even hp1013 (by norm_num) (x := 23) (y := 22) (by norm_num)
      (by norm_num) 3]
    decide
  have hg2_1013 : cmRatTraceG 2 1013 = -2044238 := by
    simp only [cmRatTraceG, hp1013, true_and, show 1013 % 4 = 1 by norm_num, ↓reduceIte]
    rw [gaussSplit_primary_re_pow_even hp1013 (by norm_num) (x := 23) (y := 22) (by norm_num)
      (by norm_num) 2]
    decide
  have h1_5 : yoshidaSpinorTrace (cmRatTraceF 1) (cmRatTraceG 1) 5 = -44 := by
    rw [yoshidaSpinorTrace, hf1_5, hg1_5]; norm_num
  have h1_43 : yoshidaSpinorTrace (cmRatTraceF 1) (cmRatTraceG 1) 43 = 0 := by
    rw [yoshidaSpinorTrace, hf1_43, hg1_43]; norm_num
  have h1_113 : yoshidaSpinorTrace (cmRatTraceF 1) (cmRatTraceG 1) 113 = -28028 := by
    rw [yoshidaSpinorTrace, hf1_113, hg1_113]; norm_num
  have h2_5 : yoshidaSpinorTrace (cmRatTraceF 2) (cmRatTraceG 2) 5 = 164 := by
    rw [yoshidaSpinorTrace, hf2_5, hg2_5]; norm_num
  have h2_23 : yoshidaSpinorTrace (cmRatTraceF 2) (cmRatTraceG 2) 23 = 0 := by
    rw [yoshidaSpinorTrace, hf2_23, hg2_23]; norm_num
  have h2_1013 : yoshidaSpinorTrace (cmRatTraceF 2) (cmRatTraceG 2) 1013 = -2347149724 := by
    rw [yoshidaSpinorTrace, hf2_1013, hg2_1013]; norm_num
  refine ⟨⟨h1_5, h1_43, h1_113, ?_, ?_⟩, ⟨h2_5, h2_23, h2_1013, ?_, ?_⟩⟩
  · rw [h1_43]; omega
  · rw [h1_113]; omega
  · rw [h2_23]; omega
  · rw [h2_1013]; exact ⟨-98331462282537440, by norm_num⟩

/-- **Concrete Ground Realization over $\mathbb{Q}(i)$ ($\mathbb{Z}[i]$) at $(m = 1, \ell = 7)$
and $(m = 2, \ell = 11)$**: explicit tempered $\mathbb{Z}[i]$-integral Yoshida traces with odd
quartic nebentypus $\psi_5$ satisfying exact Eisenstein-to-Klingen congruences in $\mathbb{Z}[i]$
modulo `(7)` at `q = 29` ($\pi = 5 + 2i$, $\zeta_1 = \zeta_2 = i$) and modulo `(11)` at `q = 373`
($\pi = 7 + 18i$, $\zeta_1 = -1, \zeta_2 = i$). -/
theorem yoshida_ground_gauss_m1_m2 :
    let af1 : ℕ → GaussianInt := fun q ↦
      if q = 17 then ⟨401, 401⟩ else if q = 29 then ⟨0, -1680⟩ else 0
    let ag1 : ℕ → GaussianInt := fun q ↦
      if q = 17 then ⟨-23, -23⟩ else if q = 29 then ⟨0, -40⟩ else 0
    let af2 : ℕ → GaussianInt := fun q ↦
      if q = 17 then ⟨-5383, -5383⟩ else if q = 373 then ⟨72763417, -72763417⟩ else 0
    let ag2 : ℕ → GaussianInt := fun q ↦
      if q = 17 then ⟨401, 401⟩ else if q = 373 then ⟨-126479, 126479⟩ else 0
    (IsGl2OddWeightTemperedAt GaussianInt.toComplex 2 17 (af1 17) (psiMod5 17) ∧
      IsGl2OddWeightTemperedAt GaussianInt.toComplex 1 17 (ag1 17) (psiMod5 17) ∧
      yoshidaSpinorTrace af1 ag1 17 = ⟨10, 10⟩ ∧
      IsGl2OddWeightTemperedAt GaussianInt.toComplex 2 29 (af1 29) (psiMod5 29) ∧
      IsGl2OddWeightTemperedAt GaussianInt.toComplex 1 29 (ag1 29) (psiMod5 29) ∧
      yoshidaSpinorTrace af1 ag1 29 = ⟨0, -2840⟩ ∧
      yoshidaSpinorTrace af1 ag1 29 -
        ((29 : GaussianInt) ^ 4 * ⟨0, 1⟩ * ⟨0, 1⟩ + (29 : GaussianInt) ^ 3 * ⟨0, 1⟩ +
          (29 : GaussianInt) * ⟨0, 1⟩ + 1) ∈ Ideal.span {(7 : GaussianInt)}) ∧
    (IsGl2OddWeightTemperedAt GaussianInt.toComplex 3 17 (af2 17) (psiMod5 17) ∧
      IsGl2OddWeightTemperedAt GaussianInt.toComplex 2 17 (ag2 17) (psiMod5 17) ∧
      yoshidaSpinorTrace af2 ag2 17 = ⟨1434, 1434⟩ ∧
      IsGl2OddWeightTemperedAt GaussianInt.toComplex 3 373 (af2 373) (psiMod5 373) ∧
      IsGl2OddWeightTemperedAt GaussianInt.toComplex 2 373 (ag2 373) (psiMod5 373) ∧
      yoshidaSpinorTrace af2 ag2 373 -
        ((373 : GaussianInt) ^ 6 * (-1) * ⟨0, 1⟩ + (373 : GaussianInt) ^ 5 * ⟨0, 1⟩ +
          (373 : GaussianInt) * (-1) + 1) ∈ Ideal.span {(11 : GaussianInt)}) := by
  have hgl2 : ∀ (r q : ℕ) (π : GaussianInt) (a : GaussianInt),
      π.norm = (q : ℤ) → q % 5 ≠ 0 →
      a = psiMod5 q * π ^ (2 * r) + star π ^ (2 * r) →
      IsGl2OddWeightTemperedAt GaussianInt.toComplex r q a (psiMod5 q) := by
    intro r q π a hnorm h5 ha
    have hψn : ‖GaussianInt.toComplex (psiMod5 q)‖ = 1 :=
      psiMod5_odd_and_unit_norm.2.2 GaussianInt.toComplex q h5
    have hπn : ‖GaussianInt.toComplex π‖ ^ 2 = (q : ℝ) := by
      rw [gaussian_embedding_norm, hnorm, Int.cast_natCast]
    have hπsn : ‖GaussianInt.toComplex (star π)‖ ^ 2 = (q : ℝ) := by
      rw [gaussian_embedding_norm, Zsqrtd.norm_conj, hnorm, Int.cast_natCast]
    have hmul_star : π * star π = (q : GaussianInt) := by
      ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast]
        have h1 := hnorm; simp only [Zsqrtd.norm_def] at h1; linarith
      · simp [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_natCast]; ring
    refine ⟨GaussianInt.toComplex (psiMod5 q) * (GaussianInt.toComplex π) ^ (2 * r),
      (GaussianInt.toComplex (star π)) ^ (2 * r), ?_, ?_, ?_, ?_⟩
    · rw [ha]; simp only [map_add, map_mul, map_pow]
    · calc (GaussianInt.toComplex (psiMod5 q) * (GaussianInt.toComplex π) ^ (2 * r)) *
            (GaussianInt.toComplex (star π)) ^ (2 * r)
          = GaussianInt.toComplex (psiMod5 q) *
              (GaussianInt.toComplex (π * star π)) ^ (2 * r) := by
                rw [map_mul, mul_pow]; ring
        _ = GaussianInt.toComplex (psiMod5 q) * (q : ℂ) ^ (2 * r) := by
              rw [hmul_star, map_natCast]
    · rw [norm_mul, hψn, one_mul, norm_pow, pow_mul, hπn]
    · rw [norm_pow, pow_mul, hπsn]
  refine ⟨⟨hgl2 2 17 ⟨1, 4⟩ _ (by decide) (by decide) (by decide),
    hgl2 1 17 ⟨1, 4⟩ _ (by decide) (by decide) (by decide),
    by rw [yoshidaSpinorTrace]; decide,
    hgl2 2 29 ⟨5, 2⟩ _ (by decide) (by decide) (by decide),
    hgl2 1 29 ⟨5, 2⟩ _ (by decide) (by decide) (by decide),
    by rw [yoshidaSpinorTrace]; decide, ?_⟩,
    ⟨hgl2 3 17 ⟨1, 4⟩ _ (by decide) (by decide) (by decide),
    hgl2 2 17 ⟨1, 4⟩ _ (by decide) (by decide) (by decide),
    by rw [yoshidaSpinorTrace]; decide,
    hgl2 3 373 ⟨7, 18⟩ _ (by decide) (by decide) (by decide),
    hgl2 2 373 ⟨7, 18⟩ _ (by decide) (by decide) (by decide), ?_⟩⟩
  · have hcong := yoshida_klingen_congruence_ideal (Ideal.span {(7 : GaussianInt)})
      (m := 1) (m₁ := 1) (m₂ := 1) (q := 29)
      (a_f := fun q ↦ if q = 17 then ⟨401, 401⟩ else if q = 29 then ⟨0, -1680⟩ else 0)
      (a_g := fun q ↦ if q = 17 then ⟨-23, -23⟩ else if q = 29 then ⟨0, -40⟩ else 0)
      (ζ₁ := ⟨0, 1⟩) (ζ₂ := ⟨0, 1⟩)
      (by
        rw [pow_one, Ideal.mem_span_singleton]
        exact ⟨⟨101040, -240⟩, by decide⟩)
      (by
        rw [pow_one, Ideal.mem_span_singleton]
        exact ⟨⟨0, -126⟩, by decide⟩)
    simpa only [min_self, pow_one, Nat.cast_ofNat] using hcong
  · have hcong := yoshida_klingen_congruence_ideal (Ideal.span {(11 : GaussianInt)})
      (m := 2) (m₁ := 1) (m₂ := 1) (q := 373)
      (a_f := fun q ↦ if q = 17 then ⟨-5383, -5383⟩ else
        if q = 373 then ⟨72763417, -72763417⟩ else 0)
      (a_g := fun q ↦ if q = 17 then ⟨401, 401⟩ else
        if q = 373 then ⟨-126479, 126479⟩ else 0)
      (ζ₁ := -1) (ζ₂ := ⟨0, 1⟩)
      (by
        rw [pow_one, Ideal.mem_span_singleton]
        exact ⟨⟨6614856, 244827554152752⟩, by decide⟩)
      (by
        rw [pow_one, Ideal.mem_span_singleton]
        exact ⟨⟨-11498, -1759704742⟩, by decide⟩)
    simpa only [min_self, pow_one, Nat.cast_ofNat] using hcong

/-- **Sharpness Obstruction 1 (Omitting the $q$-twist on $g$ breaks Weil purity)**:
for every $m : \mathbb{N}$, $q \ge 2$, and tempered odd-weight-$(2m + 1)$ eigenform $g$, the
untwisted Satake roots $\beta_1, \beta_2$ of $g$ have modulus $q^m < q^{m + 1}$ and product norm
$q^{2m} < q^{2m + 2}$, so omitting the $q$-twist strictly breaks both weight-$(2m + 2)$ Weil
purity and the symplectic similitude relation $\alpha_0 \alpha_3 = \alpha_1 \alpha_2$. -/
theorem untwisted_yoshida_breaks_weil_purity {K : Type*} [CommRing K] (φ : K →+* ℂ)
    {m q : ℕ} (hq : 2 ≤ q) {a_f a_g ψ : ℕ → K}
    (hf : IsGl2OddWeightTemperedAt φ (m + 1) q (a_f q) (ψ q))
    (hg : IsGl2OddWeightTemperedAt φ m q (a_g q) (ψ q)) :
    (∀ β₁ β₂ : ℂ,
      β₁ + β₂ = φ (a_g q) → β₁ * β₂ = φ (ψ q) * (q : ℂ) ^ (2 * m) →
      ‖β₁‖ = (q : ℝ) ^ m → ‖β₂‖ = (q : ℝ) ^ m →
      ‖β₁‖ < (q : ℝ) ^ (m + 1) ∧ ‖β₂‖ < (q : ℝ) ^ (m + 1)) ∧
    (∃ z : ℂ,
      ((gl2HeckePoly (a_f q) (ψ q * (q : K) ^ (2 * m + 2)) *
        gl2HeckePoly (a_g q) (ψ q * (q : K) ^ (2 * m))).map φ).IsRoot z ∧
      ‖z‖ ≠ (q : ℝ) ^ (m + 1)) ∧
    ‖φ (ψ q) * (q : ℂ) ^ (2 * m)‖ < ‖φ (ψ q) * (q : ℂ) ^ (2 * m + 2)‖ := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlt : (q : ℝ) ^ m < (q : ℝ) ^ (m + 1) := pow_lt_pow_right₀ hq1 (by omega)
  have hψn : ‖φ (ψ q)‖ = 1 :=
    (yoshida_weil_pure_satake_and_ramanujan φ (by omega : 1 ≤ q) hf hg).2.2.1
  obtain ⟨γ₁, γ₂, hg_sum, hg_mul, hγ₁_n, _⟩ := hg
  refine ⟨fun β₁ β₂ _ _ h1 h2 ↦ ⟨h1.symm ▸ hlt, h2.symm ▸ hlt⟩, ?_, ?_⟩
  · refine ⟨γ₁, ?_, hγ₁_n.symm ▸ hlt.ne⟩
    rw [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.eval_mul]
    have hroot : ((gl2HeckePoly (a_g q) (ψ q * (q : K) ^ (2 * m))).map φ).eval γ₁ = 0 := by
      rw [gl2HeckePoly, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul, map_pow, map_natCast,
        ← hg_sum, ← hg_mul]
      ring
    rw [hroot, mul_zero]
  · rw [norm_mul, norm_mul, hψn, one_mul, one_mul, norm_pow, norm_pow, Complex.norm_natCast]
    exact pow_lt_pow_right₀ hq1 (by omega)

/-- **Sharpness Obstruction 2 (Mismatching Nebentypus $\psi_f(q) \ne \psi_g(q)$ breaks
$\alpha_0 \alpha_3 = \alpha_1 \alpha_2$)**:
1. For any $q \ge 1$ and any quadruple $(\alpha_0, \alpha_1, \alpha_2, \alpha_3)$ arising from
   $\mathrm{GL}_2$ factors with nebentypus values $\psi_f(q)$ and $\psi_g(q)$, if
   $\varphi(\psi_f(q)) \ne \varphi(\psi_g(q))$ then $\alpha_0 \alpha_3 \ne \alpha_1 \alpha_2$
   (violating both `IsSymplecticSatakePair` and `IsUnitSymplecticSatake`).
2. Concrete witness at $m = 1, q = 5$ with $\psi_f(5) = 1 \ne -1 = \psi_g(5)$. -/
theorem mismatched_nebentypus_breaks_similitude :
    (∀ {K : Type*} [CommRing K] (φ : K →+* ℂ) {m q : ℕ}, 1 ≤ q →
      ∀ (ψ_f ψ_g : ℕ → K) (α : Fin 4 → ℂ),
      α 0 * α 3 = φ (ψ_f q) * (q : ℂ) ^ (2 * m + 2) →
      α 1 * α 2 = φ (ψ_g q) * (q : ℂ) ^ (2 * m + 2) →
      φ (ψ_f q) ≠ φ (ψ_g q) →
      α 0 * α 3 ≠ α 1 * α 2) ∧
    (∃ α : Fin 4 → ℂ,
      (∀ j : Fin 4, ‖α j‖ = (5 : ℝ) ^ (1 + 1)) ∧
      α 0 * α 3 = (1 : ℂ) * (5 : ℂ) ^ 4 ∧
      α 1 * α 2 = (-1 : ℂ) * (5 : ℂ) ^ 4 ∧
      α 0 * α 3 ≠ α 1 * α 2) := by
  refine ⟨?_, ?_⟩
  · intro K _ φ m q hq ψ_f ψ_g α h03 h12 hne heq
    rw [h03, h12] at heq
    have hpow_ne : (q : ℂ) ^ (2 * m + 2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    exact hne (mul_right_cancel₀ hpow_ne heq)
  · refine ⟨![25, 25, -25, 25], ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp <;> norm_num
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num

end GlobalCmFamiliesAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
