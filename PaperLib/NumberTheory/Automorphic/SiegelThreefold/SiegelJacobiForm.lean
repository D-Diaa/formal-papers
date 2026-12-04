/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelJacobiBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelJacobiOps

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring

/-!
# Explicit Index-1 Jacobi Eisenstein Series $E_{k, 1}$, $\phi_{10, 1}$, and Sharpness

Constructs the explicit Eichler--Zagier weight-$k$ index-$1$ Jacobi Eisenstein series $E_{k, 1}$
and normalized weight-$10$ index-$1$ Jacobi cusp form $\phi_{10, 1}$ over $\mathbb{Q}$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cohen's arithmetic function $H(k - 1, D)$ and $E_{k, 1}$**: defines the quadratic Kronecker
   character `jacFormKroneckerNegFund`, discriminant conductor `jacFormDiscConductor`, Cohen's
   function `jacFormCohenH` via Bernoulli polynomials, Möbius inversion, and divisor sums, and the
   normalized index-$1$ Jacobi Eisenstein series `jacFormEis k` ($E_{k, 1}$), proving support,
   theta-decomposition invariance, Eisenstein nonvanishing ($c(0, 0) = 1$), and even-weight
   reflection parity.
2. **Weight-$10$ index-$1$ Jacobi cusp form $\phi_{10, 1}$**: defines the elliptic Eisenstein
   series `jacFormEllipticEis k` ($E_k$) and $\phi_{10, 1} = \frac{1}{144}(E_6 E_{4, 1} -
   E_4 E_{6, 1})$ (`jacFormCusp10`), proving support, theta invariance, weight-$10$ parity, and
   cuspidality.
3. **Zero-hypothesis ground realizations (weights $4, 6, 10$, index $1$) and $4$-way sharpness
   suite**: verifies exact Fourier coefficients and elliptic specializations of $E_{4, 1}$,
   $E_{6, 1}$, $E_{10, 1}$ (carrying the irregular prime $43867$ from $B_{18}$), and $\phi_{10, 1}$,
   plus four sharp counterexamples (characteristic-$2$ odd-weight index-$1$ form, non-squarefree
   index-$4$ isotropic cusp obstruction, non-coprime $V_2 \circ V_2 \ne V_4$ needing $U_2$, and
   index-$3$ breakdown of discriminant-only collapse).

## Main definitions

* `jacFormKroneckerNegFund`, `jacFormDiscConductor`, `jacFormCohenH`: quadratic Kronecker symbol,
  conductor decomposition, and Cohen's function $H(r, D)$.
* `jacFormEisCoeff`, `jacFormEis`: weight-$k$ index-$1$ Jacobi Eisenstein series $E_{k, 1}$.
* `jacFormEllipticEis`, `jacFormCusp10`: elliptic Eisenstein series $E_k$ and cusp form
  $\phi_{10, 1}$.

## Main results

* `jacForm_eis_supported`, `jacForm_eis_isThetaInvariant`, `jacForm_eis_isEisenstein`,
  `jacForm_eis_hasWeightParity`, `jacForm_cusp10_properties`.
* `jacForm_ground_eis_k4_index1`, `jacForm_ground_eis_k6_index1`, `jacForm_ground_k10_index1`.
* `jacForm_sharpness_odd_weight_char_two`, `jacForm_sharpness_non_squarefree_index_cusp`,
  `jacForm_sharpness_vOp_noncoprime_needs_uOp`, `jacForm_sharpness_higher_index_breaks_disc_only`.

## References

* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics **55**,
  Birkhäuser, Boston, 1985, Chapter I (§§2--4) and Tables.
* H. Cohen, *Sums involving the values at negative integers of $L$-functions of quadratic
  characters*, Math. Ann. **217** (1975), 271--285.
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Cohen's Function $H(k - 1, D)$, $E_{k, 1}$, and $\phi_{10, 1}$ -/

section JacobiEisensteinSeries

/-- Quadratic Kronecker character $\chi_{-D_0}(a)$ for a positive integer $D_0$ such that $-D_0$
is a negative fundamental discriminant. -/
@[expose]
def jacFormKroneckerNegFund (D₀ : ℕ) (a : ℤ) : ℤ :=
  if D₀ % 4 = 3 then jacobiSym a D₀
  else if D₀ % 4 = 0 then
    let m₀ := D₀ / 4
    if m₀ % 4 = 1 then
      if a % 2 = 0 then 0 else (if a % 4 = 1 then 1 else -1) * jacobiSym a m₀
    else if m₀ % 8 = 2 then
      if a % 2 = 0 then 0 else (if a % 8 = 1 ∨ a % 8 = 3 then 1 else -1) * jacobiSym a (m₀ / 2)
    else if m₀ % 8 = 6 then
      if a % 2 = 0 then 0 else (if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1) * jacobiSym a (m₀ / 2)
    else 0
  else 0

/-- Largest positive conductor $f$ such that $f^2 \mid D$ and $(D / f^2) \equiv 0, 3 \pmod{4}$. -/
@[expose]
def jacFormDiscConductor (D : ℕ) : ℕ :=
  ((Finset.Icc 1 (Nat.sqrt D)).filter fun f ↦
    f ^ 2 ∣ D ∧ ((D / f ^ 2) % 4 = 0 ∨ (D / f ^ 2) % 4 = 3)).sup id

/-- Cohen's arithmetic function $H(r, D) \in \mathbb{Q}$ for $r \ge 1$ and $D \in \mathbb{N}$
(Cohen 1975; Eichler--Zagier §2). -/
@[expose]
def jacFormCohenH (r D : ℕ) : ℚ :=
  if D = 0 then -(bernoulli (2 * r) / (2 * (r : ℚ)))
  else if D % 4 = 0 ∨ D % 4 = 3 then
    let f := jacFormDiscConductor D
    let D₀ := D / f ^ 2
    let lVal : ℚ := -(1 / (r : ℚ)) * ((D₀ : ℚ) ^ (r - 1)) *
      ∑ a ∈ Finset.Icc 1 D₀,
        (jacFormKroneckerNegFund D₀ (a : ℤ) : ℚ) *
          (Polynomial.bernoulli r).eval ((a : ℚ) / (D₀ : ℚ))
    let condFac : ℚ := ∑ d ∈ f.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
        (jacFormKroneckerNegFund D₀ (d : ℤ) : ℚ) * ((d : ℚ) ^ (r - 1)) *
        ((ArithmeticFunction.sigma (2 * r - 1) (f / d) : ℕ) : ℚ)
    lVal * condFac
  else 0

/-- Normalized weight-$k$ index-$1$ Jacobi Eisenstein coefficient
$e_{k, 1}(D) = H(k - 1, D) / \zeta(3 - 2k)$ ($e_{k, 1}(0) = 1$). -/
@[expose]
def jacFormEisCoeff (k D : ℕ) : ℚ :=
  if D = 0 then 1
  else jacFormCohenH (k - 1) D / (-(bernoulli (2 * k - 2) / ((2 * k - 2 : ℕ) : ℚ)))

/-- Explicit Eichler--Zagier weight-$k$ index-$1$ Jacobi Eisenstein series $E_{k, 1}$. -/
@[expose]
def jacFormEis (k : ℕ) : JacFormExp 1 ℚ :=
  jacFormOfThetaComp 1 fun D _ ↦ jacFormEisCoeff k D

/-- Coefficient of $E_{k, 1}$ on $4 n - r^2 \ge 0$ equals `jacFormEisCoeff k (4 n - r^2).toNat`. -/
theorem jacForm_eis_coeff_of_nonneg (k n : ℕ) (r : ℤ) (hnn : 0 ≤ jacFormDisc 1 n r) :
    (jacFormEis k).coeff n r = jacFormEisCoeff k (jacFormDisc 1 n r).toNat :=
  jacForm_coeff_ofThetaComp_of_nonneg 1 _ hnn

/-- $E_{k, 1}$ is supported, theta-invariant, Eisenstein ($c(0, 0) = 1$), and non-cuspidal. -/
theorem jacForm_eis_supported (k : ℕ) : JacFormSupported 1 (jacFormEis k) :=
  jacForm_ofThetaComp_supported 1 _

theorem jacForm_eis_isThetaInvariant (k : ℕ) : JacFormIsThetaInvariant 1 (jacFormEis k) :=
  jacForm_ofThetaComp_isThetaInvariant 1 _

theorem jacForm_eis_coeff_zero_zero (k : ℕ) : (jacFormEis k).coeff 0 0 = 1 := by
  rw [jacForm_eis_coeff_of_nonneg k 0 0 (by rw [jacForm_disc_zero_zero])]
  simp [jacForm_disc_zero_zero, jacFormEisCoeff]

theorem jacForm_eis_isEisenstein (k : ℕ) : JacFormIsEisenstein 1 (jacFormEis k) :=
  ⟨jacForm_eis_supported k, by rw [jacForm_eis_coeff_zero_zero]; exact one_ne_zero⟩

theorem jacForm_eis_not_isCusp (k : ℕ) : ¬ JacFormIsCusp 1 (jacFormEis k) :=
  fun h ↦ jacForm_not_isEisenstein_of_isCusp h (jacForm_eis_isEisenstein k)

/-- For even weight $k$, $E_{k, 1}$ satisfies weight-$k$ reflection parity. -/
theorem jacForm_eis_hasWeightParity {k : ℕ} (hk : Even k) :
    JacFormHasWeightParity k 1 (jacFormEis k) := fun n r ↦ by
  rw [hk.neg_one_pow, one_mul]
  change (jacFormOfThetaComp 1 fun D _ ↦ jacFormEisCoeff k D).coeff n (-r) =
    (jacFormOfThetaComp 1 fun D _ ↦ jacFormEisCoeff k D).coeff n r
  simp only [jacForm_coeff_ofThetaComp, jacForm_disc_neg]

/-- Normalized weight-$k$ elliptic Eisenstein series $E_k(\tau) = 1 - \frac{2k}{B_k}
\sum_{n \ge 1} \sigma_{k - 1}(n) q^n$. -/
@[expose]
def jacFormEllipticEis (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1
    else (-(2 * (k : ℚ)) / bernoulli k) * ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℚ)

@[simp]
theorem jacForm_ellipticEis_coeff_zero (k : ℕ) :
    PowerSeries.coeff 0 (jacFormEllipticEis k) = 1 := by
  simp [jacFormEllipticEis]

/-- Normalized weight-$10$ index-$1$ Jacobi cusp form
$\phi_{10, 1} = \frac{1}{144}(E_6 \cdot E_{4, 1} - E_4 \cdot E_{6, 1})$. -/
@[expose]
def jacFormCusp10 : JacFormExp 1 ℚ :=
  (1 / 144 : ℚ) •
    (jacFormEllipticSMul (jacFormEllipticEis 6) (jacFormEis 4) -
      jacFormEllipticSMul (jacFormEllipticEis 4) (jacFormEis 6))

/-- $\phi_{10, 1}$ is supported, theta-invariant, of weight-$10$ parity, and a Jacobi cusp form. -/
theorem jacForm_cusp10_properties :
    JacFormSupported 1 jacFormCusp10 ∧
      JacFormIsThetaInvariant 1 jacFormCusp10 ∧
      JacFormHasWeightParity 10 1 jacFormCusp10 ∧
      JacFormIsCusp 1 jacFormCusp10 := by
  have hsup1 := jacForm_ellipticSMul_supported (jacFormEllipticEis 6) (jacForm_eis_supported 4)
  have hsup2 := jacForm_ellipticSMul_supported (jacFormEllipticEis 4) (jacForm_eis_supported 6)
  have hsup : JacFormSupported 1 jacFormCusp10 := fun n r hneg ↦ by
    simp only [jacFormCusp10, jacForm_coeff_smul, jacForm_coeff_sub, smul_eq_mul,
      hsup1 n r hneg, hsup2 n r hneg, sub_self, mul_zero]
  have hinv1 := jacForm_ellipticSMul_isThetaInvariant one_pos (jacFormEllipticEis 6)
    (jacForm_eis_supported 4) (jacForm_eis_isThetaInvariant 4)
  have hinv2 := jacForm_ellipticSMul_isThetaInvariant one_pos (jacFormEllipticEis 4)
    (jacForm_eis_supported 6) (jacForm_eis_isThetaInvariant 6)
  have hinv : JacFormIsThetaInvariant 1 jacFormCusp10 := fun n₁ n₂ r₁ r₂ hnn hd hdvd ↦ by
    simp only [jacFormCusp10, jacForm_coeff_smul, jacForm_coeff_sub, smul_eq_mul,
      hinv1 n₁ n₂ r₁ r₂ hnn hd hdvd, hinv2 n₁ n₂ r₁ r₂ hnn hd hdvd]
  have hpar : JacFormHasWeightParity 10 1 jacFormCusp10 := fun n r ↦ by
    have h4 : ∀ m, (jacFormEis 4).coeff m (-r) = (jacFormEis 4).coeff m r := fun m ↦ by
      have h := jacForm_eis_hasWeightParity (k := 4) ⟨2, rfl⟩ m r
      norm_num at h; exact h
    have h6 : ∀ m, (jacFormEis 6).coeff m (-r) = (jacFormEis 6).coeff m r := fun m ↦ by
      have h := jacForm_eis_hasWeightParity (k := 6) ⟨3, rfl⟩ m r
      norm_num at h; exact h
    rw [show (-1 : ℚ) ^ 10 = 1 by norm_num, one_mul]
    simp only [jacFormCusp10, jacForm_coeff_smul, jacForm_coeff_sub, jacForm_coeff_ellipticSMul,
      h4, h6]
  have h00 : jacFormCusp10.coeff 0 0 = 0 := by
    simp only [jacFormCusp10, jacForm_coeff_smul, jacForm_coeff_sub, jacForm_coeff_ellipticSMul,
      Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      jacForm_ellipticEis_coeff_zero, jacForm_eis_coeff_zero_zero, mul_one, sub_self, smul_zero]
  exact ⟨hsup, hinv, hpar, (jacForm_isCusp_iff_coeff_zero_of_squarefree squarefree_one hinv).mpr
    ⟨hsup, h00⟩⟩

end JacobiEisensteinSeries

/-! ### 2. Zero-Hypothesis Ground Realizations (Weights 4, 6, 10) and Sharpness Suite -/

section GroundRealizationsAndSharpness

private lemma jacForm_bernoulli_step (n : ℕ) (hn : 1 ≤ n) :
    bernoulli n = -(1 / ((n + 1 : ℕ) : ℚ)) *
      ∑ k ∈ Finset.range n,
        (((n + 1).factorial / (k.factorial * (n + 1 - k).factorial) : ℕ) : ℚ) *
          bernoulli k := by
  have hsum := sum_bernoulli (n + 1)
  rw [ite_eq_right (by omega : n + 1 ≠ 1), Finset.sum_range_succ,
    Nat.choose_succ_self_right] at hsum
  have hrew : ∑ k ∈ Finset.range n, (((n + 1).choose k : ℕ) : ℚ) * bernoulli k =
      ∑ k ∈ Finset.range n,
        (((n + 1).factorial / (k.factorial * (n + 1 - k).factorial) : ℕ) : ℚ) *
          bernoulli k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.choose_eq_factorial_div_factorial (by have := Finset.mem_range.mp hk; omega)]
  rw [hrew] at hsum
  have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp at hsum ⊢; linarith

private lemma jacForm_bernoulli_odd (k : ℕ) : bernoulli (2 * k + 3) = 0 :=
  bernoulli_eq_zero_of_odd ⟨k + 1, by ring⟩ (by omega)

private lemma jacForm_bernoulli_vals :
    bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 ∧ bernoulli 8 = -1 / 30 ∧
      bernoulli 10 = 5 / 66 ∧ bernoulli 12 = -691 / 2730 ∧ bernoulli 14 = 7 / 6 ∧
      bernoulli 16 = -3617 / 510 ∧ bernoulli 18 = 43867 / 798 := by
  have h3 : bernoulli 3 = 0 := jacForm_bernoulli_odd 0
  have h5 : bernoulli 5 = 0 := jacForm_bernoulli_odd 1
  have h7 : bernoulli 7 = 0 := jacForm_bernoulli_odd 2
  have h9 : bernoulli 9 = 0 := jacForm_bernoulli_odd 3
  have h11 : bernoulli 11 = 0 := jacForm_bernoulli_odd 4
  have h13 : bernoulli 13 = 0 := jacForm_bernoulli_odd 5
  have h15 : bernoulli 15 = 0 := jacForm_bernoulli_odd 6
  have h17 : bernoulli 17 = 0 := jacForm_bernoulli_odd 7
  have b4 : bernoulli 4 = -1 / 30 := by
    rw [jacForm_bernoulli_step 4 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, h3]; norm_num
  have b6 : bernoulli 6 = 1 / 42 := by
    rw [jacForm_bernoulli_step 6 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5]; norm_num
  have b8 : bernoulli 8 = -1 / 30 := by
    rw [jacForm_bernoulli_step 8 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5, b6, h7]; norm_num
  have b10 : bernoulli 10 = 5 / 66 := by
    rw [jacForm_bernoulli_step 10 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5, b6, h7, b8, h9]; norm_num
  have b12 : bernoulli 12 = -691 / 2730 := by
    rw [jacForm_bernoulli_step 12 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5, b6, h7, b8, h9, b10, h11]
    norm_num
  have b14 : bernoulli 14 = 7 / 6 := by
    rw [jacForm_bernoulli_step 14 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5, b6, h7, b8, h9, b10, h11, b12,
      h13]; norm_num
  have b16 : bernoulli 16 = -3617 / 510 := by
    rw [jacForm_bernoulli_step 16 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5, b6, h7, b8, h9, b10, h11, b12,
      h13, b14, h15]; norm_num
  have b18 : bernoulli 18 = 43867 / 798 := by
    rw [jacForm_bernoulli_step 18 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5, b6, h7, b8, h9, b10, h11, b12,
      h13, b14, h15, b16, h17]; norm_num
  exact ⟨b4, b6, b8, b10, b12, b14, b16, b18⟩

private lemma jacForm_polyBernoulli_eval (r : ℕ) (x : ℚ) :
    (Polynomial.bernoulli r).eval x =
      ∑ k ∈ Finset.range (r + 1),
        bernoulli (r - k) *
          (((r.factorial / (k.factorial * (r - k).factorial) : ℕ) : ℚ)) * x ^ k := by
  rw [Polynomial.bernoulli_def]
  change Polynomial.evalRingHom x _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
    Nat.choose_eq_factorial_div_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma jacForm_cohenH_fund (r D : ℕ) (hD0 : D ≠ 0) (hmod : D % 4 = 0 ∨ D % 4 = 3)
    (hf : jacFormDiscConductor D = 1) (hk1 : jacFormKroneckerNegFund D 1 = 1) :
    jacFormCohenH r D = -(1 / (r : ℚ)) * ((D : ℚ) ^ (r - 1)) *
      ∑ a ∈ Finset.Icc 1 D, (jacFormKroneckerNegFund D (a : ℤ) : ℚ) *
        (Polynomial.bernoulli r).eval ((a : ℚ) / (D : ℚ)) := by
  unfold jacFormCohenH
  have hsig1 : ArithmeticFunction.sigma (2 * r - 1) 1 = 1 := by
    simp [ArithmeticFunction.sigma_apply]
  simp only [hD0, ↓reduceIte, hmod, hf, one_pow, Nat.div_one, Nat.divisors_one,
    Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one,
    hsig1, hk1, mul_one]

private lemma jacForm_cond_eval {D s : ℕ} (hs : Nat.sqrt D = s)
    (heq : ((Finset.Icc 1 s).filter fun f ↦
      f ^ 2 ∣ D ∧ ((D / f ^ 2) % 4 = 0 ∨ (D / f ^ 2) % 4 = 3)).sup id = 1) :
    jacFormDiscConductor D = 1 := by
  unfold jacFormDiscConductor; rw [hs]; exact heq

private lemma jacForm_sqrt_eval (D s : ℕ) (h1 : s * s ≤ D) (h2 : D < (s + 1) * (s + 1)) :
    Nat.sqrt D = s :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)

private lemma jacForm_cohenH_3 (r : ℕ) :
    jacFormCohenH r 3 = -(1 / (r : ℚ)) * (3 : ℚ) ^ (r - 1) *
      ((Polynomial.bernoulli r).eval (1 / 3) - (Polynomial.bernoulli r).eval (2 / 3)) := by
  have hcond : jacFormDiscConductor 3 = 1 :=
    jacForm_cond_eval (jacForm_sqrt_eval 3 1 (by decide) (by decide)) (by decide)
  have h1 : jacFormKroneckerNegFund 3 1 = 1 := by
    unfold jacFormKroneckerNegFund; simp [jacobiSym.one_left]
  have h2 : jacFormKroneckerNegFund 3 2 = -1 := by
    unfold jacFormKroneckerNegFund
    rw [ite_eq_left (by decide : 3 % 4 = 3), jacobiSym.at_two (b := 3) ⟨1, rfl⟩]; decide
  have h3 : jacFormKroneckerNegFund 3 3 = 0 := by
    unfold jacFormKroneckerNegFund
    rw [ite_eq_left (by decide : 3 % 4 = 3), jacobiSym.eq_zero_iff]; decide
  rw [jacForm_cohenH_fund r 3 (by decide) (Or.inr rfl) hcond h1,
    show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [show (1 : ℕ) = (1 : ℤ) by rfl, show (2 : ℕ) = (2 : ℤ) by rfl,
    show (3 : ℕ) = (3 : ℤ) by rfl, h1, h2, h3]
  push_cast; ring

private lemma jacForm_cohenH_4 (r : ℕ) :
    jacFormCohenH r 4 = -(1 / (r : ℚ)) * (4 : ℚ) ^ (r - 1) *
      ((Polynomial.bernoulli r).eval (1 / 4) - (Polynomial.bernoulli r).eval (3 / 4)) := by
  have hcond : jacFormDiscConductor 4 = 1 :=
    jacForm_cond_eval (jacForm_sqrt_eval 4 2 (by decide) (by decide)) (by decide)
  have h1 : jacFormKroneckerNegFund 4 1 = 1 := by
    unfold jacFormKroneckerNegFund; simp [jacobiSym.one_right]
  have h2 : jacFormKroneckerNegFund 4 2 = 0 := by
    unfold jacFormKroneckerNegFund; simp
  have h3 : jacFormKroneckerNegFund 4 3 = -1 := by
    unfold jacFormKroneckerNegFund; simp [jacobiSym.one_right]
  have h4 : jacFormKroneckerNegFund 4 4 = 0 := by
    unfold jacFormKroneckerNegFund; simp
  rw [jacForm_cohenH_fund r 4 (by decide) (Or.inl rfl) hcond h1,
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [show ((1 : ℕ) : ℤ) = 1 by rfl, show ((2 : ℕ) : ℤ) = 2 by rfl,
    show ((3 : ℕ) : ℤ) = 3 by rfl, show ((4 : ℕ) : ℤ) = 4 by rfl, h1, h2, h3, h4]
  push_cast; ring

private lemma jacForm_eis4_vals :
    jacFormEisCoeff 4 3 = 56 ∧ jacFormEisCoeff 4 4 = 126 ∧
      jacFormEisCoeff 4 7 = 576 ∧ jacFormEisCoeff 4 8 = 756 ∧
      jacFormEisCoeff 4 12 = 2072 := by
  have hb6 := jacForm_bernoulli_vals.2.1
  have h3 : bernoulli 3 = 0 := jacForm_bernoulli_odd 0
  have he3 : jacFormEisCoeff 4 3 = 56 := by
    unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, hb6,
      jacForm_cohenH_3, jacForm_polyBernoulli_eval, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, h3]
    norm_num
  have he4 : jacFormEisCoeff 4 4 = 126 := by
    unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, hb6,
      jacForm_cohenH_4, jacForm_polyBernoulli_eval, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, h3]
    norm_num
  have he7 : jacFormEisCoeff 4 7 = 576 := by
    have hcond : jacFormDiscConductor 7 = 1 :=
      jacForm_cond_eval (jacForm_sqrt_eval 7 2 (by decide) (by decide)) (by decide)
    have k1 : jacFormKroneckerNegFund 7 1 = 1 := by
      unfold jacFormKroneckerNegFund; simp [jacobiSym.one_left]
    have k2 : jacFormKroneckerNegFund 7 2 = 1 := by
      unfold jacFormKroneckerNegFund
      rw [ite_eq_left (by decide : 7 % 4 = 3), jacobiSym.at_two (b := 7) ⟨3, rfl⟩]; decide
    have k3 : jacFormKroneckerNegFund 7 3 = -1 := by
      unfold jacFormKroneckerNegFund
      rw [ite_eq_left (by decide : 7 % 4 = 3)]
      have hqr := jacobiSym.quadratic_reciprocity (a := 3) (b := 7) ⟨1, rfl⟩ ⟨3, rfl⟩
      have h73 : jacobiSym 7 3 = 1 := by
        rw [jacobiSym.mod_left' (a₂ := 1) (by decide), jacobiSym.one_left]
      have hsign : (-1 : ℤ) ^ (3 / 2 * (7 / 2)) = -1 := by decide
      simpa [h73, hsign] using hqr
    have k4 : jacFormKroneckerNegFund 7 4 = 1 := by
      unfold jacFormKroneckerNegFund
      rw [ite_eq_left (by decide : 7 % 4 = 3), jacobiSym.at_four (b := 7) ⟨3, rfl⟩]
    have k5 : jacFormKroneckerNegFund 7 5 = -1 := by
      unfold jacFormKroneckerNegFund
      rw [ite_eq_left (by decide : 7 % 4 = 3), jacobiSym.mod_left' (a₂ := -2) (by decide),
        jacobiSym.at_neg_two (b := 7) ⟨3, rfl⟩]; decide
    have k6 : jacFormKroneckerNegFund 7 6 = -1 := by
      unfold jacFormKroneckerNegFund
      rw [ite_eq_left (by decide : 7 % 4 = 3), jacobiSym.mod_left' (a₂ := -1) (by decide),
        jacobiSym.at_neg_one (b := 7) ⟨3, rfl⟩]; decide
    have k7 : jacFormKroneckerNegFund 7 7 = 0 := by
      unfold jacFormKroneckerNegFund
      rw [ite_eq_left (by decide : 7 % 4 = 3), jacobiSym.eq_zero_iff]; decide
    have hH : jacFormCohenH 3 7 = -16 / 7 := by
      rw [jacForm_cohenH_fund 3 7 (by decide) (Or.inr rfl) hcond k1,
        show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
        Nat.cast_one, Nat.cast_ofNat, k1, k2, k3, k4, k5, k6, k7, jacForm_polyBernoulli_eval,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
        bernoulli_zero, bernoulli_one, bernoulli_two, h3]; norm_num
    unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, hH, hb6]; norm_num
  have he8 : jacFormEisCoeff 4 8 = 756 := by
    have hcond : jacFormDiscConductor 8 = 1 :=
      jacForm_cond_eval (jacForm_sqrt_eval 8 2 (by decide) (by decide)) (by decide)
    have k1 : jacFormKroneckerNegFund 8 1 = 1 := by
      unfold jacFormKroneckerNegFund; simp [jacobiSym.one_right]
    have k2 : jacFormKroneckerNegFund 8 2 = 0 := by unfold jacFormKroneckerNegFund; simp
    have k3 : jacFormKroneckerNegFund 8 3 = 1 := by
      unfold jacFormKroneckerNegFund; simp [jacobiSym.one_right]
    have k4 : jacFormKroneckerNegFund 8 4 = 0 := by unfold jacFormKroneckerNegFund; simp
    have k5 : jacFormKroneckerNegFund 8 5 = -1 := by
      unfold jacFormKroneckerNegFund; simp [jacobiSym.one_right]
    have k6 : jacFormKroneckerNegFund 8 6 = 0 := by unfold jacFormKroneckerNegFund; simp
    have k7 : jacFormKroneckerNegFund 8 7 = -1 := by
      unfold jacFormKroneckerNegFund; simp [jacobiSym.one_right]
    have k8 : jacFormKroneckerNegFund 8 8 = 0 := by unfold jacFormKroneckerNegFund; simp
    have hH : jacFormCohenH 3 8 = -3 := by
      rw [jacForm_cohenH_fund 3 8 (by decide) (Or.inl rfl) hcond k1,
        show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
        Nat.cast_one, Nat.cast_ofNat, k1, k2, k3, k4, k5, k6, k7, k8, jacForm_polyBernoulli_eval,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
        bernoulli_zero, bernoulli_one, bernoulli_two, h3]; norm_num
    unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, hH, hb6]; norm_num
  have he12 : jacFormEisCoeff 4 12 = 2072 := by
    have hcond : jacFormDiscConductor 12 = 2 := by
      unfold jacFormDiscConductor
      rw [jacForm_sqrt_eval 12 3 (by decide) (by decide)]; decide
    have hk1 : jacFormKroneckerNegFund 3 1 = 1 := by
      unfold jacFormKroneckerNegFund; simp [jacobiSym.one_left]
    have hk2 : jacFormKroneckerNegFund 3 2 = -1 := by
      unfold jacFormKroneckerNegFund
      rw [ite_eq_left (by decide : 3 % 4 = 3), jacobiSym.at_two (b := 3) ⟨1, rfl⟩]; decide
    have hk3 : jacFormKroneckerNegFund 3 3 = 0 := by
      unfold jacFormKroneckerNegFund
      rw [ite_eq_left (by decide : 3 % 4 = 3), jacobiSym.eq_zero_iff]; decide
    have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
      ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hsig2 : ArithmeticFunction.sigma 5 2 = 33 := by
      rw [ArithmeticFunction.sigma_apply, show (2 : ℕ).divisors = {1, 2} by decide]; decide
    have hsig1 : ArithmeticFunction.sigma 5 1 = 1 := by simp [ArithmeticFunction.sigma_apply]
    have hH : jacFormCohenH 3 12 = -74 / 9 := by
      unfold jacFormCohenH
      simp only [show (12 : ℕ) ≠ 0 by decide, ↓reduceIte, hcond,
        show 12 / 2 ^ 2 = 3 by decide,
        show (2 : ℕ).divisors = {1, 2} by decide, show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one,
        Nat.cast_ofNat, hk1, hk2, hk3, ArithmeticFunction.moebius_apply_one, hmu2, Nat.reduceSub,
        Nat.reduceMul, Nat.div_one, Nat.div_self Nat.zero_lt_two, hsig1, hsig2,
        jacForm_polyBernoulli_eval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, h3]
      norm_num
    unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, hH, hb6]; norm_num
  exact ⟨he3, he4, he7, he8, he12⟩

private lemma jacForm_eis6_10_vals :
    jacFormEisCoeff 6 3 = -88 ∧ jacFormEisCoeff 6 4 = -330 ∧
      jacFormEisCoeff 10 3 = -860776 / 43867 ∧ jacFormEisCoeff 10 4 = -9947070 / 43867 := by
  obtain ⟨b4, b6, b8, b10, _, _, _, b18⟩ := jacForm_bernoulli_vals
  have h3 : bernoulli 3 = 0 := jacForm_bernoulli_odd 0
  have h5 : bernoulli 5 = 0 := jacForm_bernoulli_odd 1
  have h7 : bernoulli 7 = 0 := jacForm_bernoulli_odd 2
  have h9 : bernoulli 9 = 0 := jacForm_bernoulli_odd 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, b10,
      jacForm_cohenH_3, jacForm_polyBernoulli_eval, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5]
    norm_num
  · unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, b10,
      jacForm_cohenH_4, jacForm_polyBernoulli_eval, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5]
    norm_num
  · unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, b18,
      jacForm_cohenH_3, jacForm_polyBernoulli_eval, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5, b6,
      h7, b8, h9]; norm_num
  · unfold jacFormEisCoeff
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, b18,
      jacForm_cohenH_4, jacForm_polyBernoulli_eval, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, bernoulli_zero, bernoulli_one, bernoulli_two, h3, b4, h5, b6,
      h7, b8, h9]; norm_num

private lemma jacForm_eis_eval_at (k n : ℕ) (r : ℤ) (D : ℕ)
    (hD : jacFormDisc 1 n r = (D : ℤ)) :
    (jacFormEis k).coeff n r = jacFormEisCoeff k D := by
  rw [jacForm_eis_coeff_of_nonneg k n r (by rw [hD]; exact Int.natCast_nonneg D), hD,
    Int.toNat_natCast]

/-- **Ground Realization 1 (Weight $4$, Index $1$)**: exact Eichler--Zagier coefficients of
$E_{4, 1}$, exact specialization $E_{4, 1}(\tau, 0) = 1 + 240 q + 2160 q^2 + \dots = E_4(\tau)$,
and exact $V_2$-image values at $(0, 0), (1, 1), (2, 2)$. -/
theorem jacForm_ground_eis_k4_index1 :
    (jacFormEis 4).coeff 0 0 = 1 ∧
      (jacFormEis 4).coeff 1 1 = 56 ∧
      (jacFormEis 4).coeff 1 0 = 126 ∧
      (jacFormEis 4).coeff 2 1 = 576 ∧
      (jacFormEis 4).coeff 2 0 = 756 ∧
      PowerSeries.coeff 1 (jacFormEvalZero 1 (jacFormEis 4)) = 240 ∧
      PowerSeries.coeff 2 (jacFormEvalZero 1 (jacFormEis 4)) = 2160 ∧
      (jacFormVOp 4 1 2 (jacFormEis 4)).coeff 0 0 = 9 ∧
      (jacFormVOp 4 1 2 (jacFormEis 4)).coeff 1 1 = 576 ∧
      (jacFormVOp 4 1 2 (jacFormEis 4)).coeff 2 2 = 2520 := by
  obtain ⟨e3, e4, e7, e8, e12⟩ := jacForm_eis4_vals
  have e0 : jacFormEisCoeff 4 0 = 1 := rfl
  have h11 : (jacFormEis 4).coeff 1 1 = 56 := by
    rw [jacForm_eis_eval_at 4 1 1 3 (by rw [jacForm_disc_eq]; norm_num), e3]
  have h1m1 : (jacFormEis 4).coeff 1 (-1) = 56 := by
    rw [jacForm_eis_eval_at 4 1 (-1) 3 (by rw [jacForm_disc_eq]; norm_num), e3]
  have h10 : (jacFormEis 4).coeff 1 0 = 126 := by
    rw [jacForm_eis_eval_at 4 1 0 4 (by rw [jacForm_disc_eq]; norm_num), e4]
  have h12 : (jacFormEis 4).coeff 1 2 = 1 := by
    rw [jacForm_eis_eval_at 4 1 2 0 (by rw [jacForm_disc_eq]; norm_num), e0]
  have h1m2 : (jacFormEis 4).coeff 1 (-2) = 1 := by
    rw [jacForm_eis_eval_at 4 1 (-2) 0 (by rw [jacForm_disc_eq]; norm_num), e0]
  have h21 : (jacFormEis 4).coeff 2 1 = 576 := by
    rw [jacForm_eis_eval_at 4 2 1 7 (by rw [jacForm_disc_eq]; norm_num), e7]
  have h2m1 : (jacFormEis 4).coeff 2 (-1) = 576 := by
    rw [jacForm_eis_eval_at 4 2 (-1) 7 (by rw [jacForm_disc_eq]; norm_num), e7]
  have h20 : (jacFormEis 4).coeff 2 0 = 756 := by
    rw [jacForm_eis_eval_at 4 2 0 8 (by rw [jacForm_disc_eq]; norm_num), e8]
  have h22 : (jacFormEis 4).coeff 2 2 = 126 := by
    rw [jacForm_eis_eval_at 4 2 2 4 (by rw [jacForm_disc_eq]; norm_num), e4]
  have h2m2 : (jacFormEis 4).coeff 2 (-2) = 126 := by
    rw [jacForm_eis_eval_at 4 2 (-2) 4 (by rw [jacForm_disc_eq]; norm_num), e4]
  refine ⟨jacForm_eis_coeff_zero_zero 4, h11, h10, h21, h20, ?_, ?_, ?_, ?_, ?_⟩
  · rw [jacForm_coeff_evalZero, jacForm_rInterval_one_one]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg,
      Int.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, h1m2, h1m1, h10, h11, h12]
    norm_num
  · rw [jacForm_coeff_evalZero, jacForm_rInterval_one_two]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg,
      Int.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, h2m2, h2m1, h20, h21, h22]
    norm_num
  · rw [jacForm_vOp_coeff_zero_zero (by decide), jacForm_eis_coeff_zero_zero,
      show (2 : ℕ).divisors = {1, 2} by decide]; norm_num
  · rw [jacForm_vOp_coeff_of_gcd_one (by decide) (jacFormEis 4) (by decide)]
    exact h21
  · rw [jacForm_coeff_vOp_of_pos (by decide),
      show Nat.gcd 2 (Nat.gcd (2 : ℤ).natAbs 2) = 2 by decide,
      show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_insert (by simp),
      Finset.sum_singleton]
    have h42 : (jacFormEis 4).coeff 4 2 = 2072 := by
      rw [jacForm_eis_eval_at 4 4 2 12 (by rw [jacForm_disc_eq]; norm_num), e12]
    have h1 : (2 * 2 / 1 ^ 2 : ℕ) = 4 := by decide
    have h2 : (2 * 2 / 2 ^ 2 : ℕ) = 1 := by decide
    have h3 : (2 / ((1 : ℕ) : ℤ)) = 2 := by decide
    have h4 : (2 / ((2 : ℕ) : ℤ)) = 1 := by decide
    rw [h1, h2, h3, h4, h42, h11]; norm_num

/-- **Ground Realization 2 (Weight $6$, Index $1$)**: exact Eichler--Zagier coefficients of
$E_{6, 1}$ and exact specialization $E_{6, 1}(\tau, 0) = 1 - 504 q + \dots = E_6(\tau)$. -/
theorem jacForm_ground_eis_k6_index1 :
    (jacFormEis 6).coeff 0 0 = 1 ∧
      (jacFormEis 6).coeff 1 1 = -88 ∧
      (jacFormEis 6).coeff 1 0 = -330 ∧
      PowerSeries.coeff 1 (jacFormEvalZero 1 (jacFormEis 6)) = -504 ∧
      PowerSeries.coeff 1 (jacFormEllipticEis 6) = -504 := by
  obtain ⟨e3, e4, _, _⟩ := jacForm_eis6_10_vals
  have e0 : jacFormEisCoeff 6 0 = 1 := rfl
  have h11 : (jacFormEis 6).coeff 1 1 = -88 := by
    rw [jacForm_eis_eval_at 6 1 1 3 (by rw [jacForm_disc_eq]; norm_num), e3]
  have h1m1 : (jacFormEis 6).coeff 1 (-1) = -88 := by
    rw [jacForm_eis_eval_at 6 1 (-1) 3 (by rw [jacForm_disc_eq]; norm_num), e3]
  have h10 : (jacFormEis 6).coeff 1 0 = -330 := by
    rw [jacForm_eis_eval_at 6 1 0 4 (by rw [jacForm_disc_eq]; norm_num), e4]
  have h12 : (jacFormEis 6).coeff 1 2 = 1 := by
    rw [jacForm_eis_eval_at 6 1 2 0 (by rw [jacForm_disc_eq]; norm_num), e0]
  have h1m2 : (jacFormEis 6).coeff 1 (-2) = 1 := by
    rw [jacForm_eis_eval_at 6 1 (-2) 0 (by rw [jacForm_disc_eq]; norm_num), e0]
  refine ⟨jacForm_eis_coeff_zero_zero 6, h11, h10, ?_, ?_⟩
  · rw [jacForm_coeff_evalZero, jacForm_rInterval_one_one]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg,
      Int.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, h1m2, h1m1, h10, h11, h12]
    norm_num
  · simp [jacFormEllipticEis, jacForm_bernoulli_vals.2.1]; norm_num

/-- **Ground Realization 3 (Weight $10$, Index $1$)**: exact rational coefficients of $E_{10, 1}$
(carrying the irregular prime $43867$), specialization $E_{10, 1}(\tau, 0) = 1 - 264 q + \dots$,
and leading coefficients $c(0, 0) = 0, c(1, \pm 1) = 1, c(1, 0) = -2$ of $\phi_{10, 1}$. -/
theorem jacForm_ground_k10_index1 :
    (jacFormEis 10).coeff 0 0 = 1 ∧
      (jacFormEis 10).coeff 1 1 = -860776 / 43867 ∧
      (jacFormEis 10).coeff 1 0 = -9947070 / 43867 ∧
      PowerSeries.coeff 1 (jacFormEvalZero 1 (jacFormEis 10)) = -264 ∧
      jacFormCusp10.coeff 0 0 = 0 ∧
      jacFormCusp10.coeff 1 1 = 1 ∧
      jacFormCusp10.coeff 1 (-1) = 1 ∧
      jacFormCusp10.coeff 1 0 = -2 ∧
      PowerSeries.coeff 1 (jacFormEvalZero 1 jacFormCusp10) = 0 := by
  obtain ⟨_, _, e3, e4⟩ := jacForm_eis6_10_vals
  have e0 : jacFormEisCoeff 10 0 = 1 := rfl
  have h11 : (jacFormEis 10).coeff 1 1 = -860776 / 43867 := by
    rw [jacForm_eis_eval_at 10 1 1 3 (by rw [jacForm_disc_eq]; norm_num), e3]
  have h1m1 : (jacFormEis 10).coeff 1 (-1) = -860776 / 43867 := by
    rw [jacForm_eis_eval_at 10 1 (-1) 3 (by rw [jacForm_disc_eq]; norm_num), e3]
  have h10 : (jacFormEis 10).coeff 1 0 = -9947070 / 43867 := by
    rw [jacForm_eis_eval_at 10 1 0 4 (by rw [jacForm_disc_eq]; norm_num), e4]
  have h12 : (jacFormEis 10).coeff 1 2 = 1 := by
    rw [jacForm_eis_eval_at 10 1 2 0 (by rw [jacForm_disc_eq]; norm_num), e0]
  have h1m2 : (jacFormEis 10).coeff 1 (-2) = 1 := by
    rw [jacForm_eis_eval_at 10 1 (-2) 0 (by rw [jacForm_disc_eq]; norm_num), e0]
  have hE4 : PowerSeries.coeff 1 (jacFormEllipticEis 4) = 240 := by
    simp [jacFormEllipticEis, jacForm_bernoulli_vals.1]; norm_num
  have hE6 : PowerSeries.coeff 1 (jacFormEllipticEis 6) = -504 :=
    jacForm_ground_eis_k6_index1.2.2.2.2
  have hc11 : jacFormCusp10.coeff 1 1 = 1 := by
    simp only [jacFormCusp10, jacForm_coeff_smul, jacForm_coeff_sub, smul_eq_mul,
      jacForm_coeff_ellipticSMul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.sub_zero, Nat.sub_self, jacForm_ellipticEis_coeff_zero, hE4, hE6]
    have hneg : jacFormDisc 1 0 1 < 0 := by rw [jacForm_disc_eq]; norm_num
    rw [jacForm_eis_supported 4 0 1 hneg, jacForm_eis_supported 6 0 1 hneg,
      jacForm_ground_eis_k4_index1.2.1, jacForm_ground_eis_k6_index1.2.1]
    norm_num
  have hc1m1 : jacFormCusp10.coeff 1 (-1) = 1 := by
    have h := jacForm_cusp10_properties.2.2.1 1 1
    rw [hc11] at h; norm_num at h; exact h
  have hc10 : jacFormCusp10.coeff 1 0 = -2 := by
    simp only [jacFormCusp10, jacForm_coeff_smul, jacForm_coeff_sub, smul_eq_mul,
      jacForm_coeff_ellipticSMul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.sub_zero, Nat.sub_self, jacForm_ellipticEis_coeff_zero,
      jacForm_eis_coeff_zero_zero, hE4, hE6, jacForm_ground_eis_k4_index1.2.2.1,
      jacForm_ground_eis_k6_index1.2.2.1]
    norm_num
  have hc12 : jacFormCusp10.coeff 1 2 = 0 :=
    jacForm_cusp10_properties.2.2.2.2 1 2 (by rw [jacForm_disc_eq]; norm_num)
  have hc1m2 : jacFormCusp10.coeff 1 (-2) = 0 :=
    jacForm_cusp10_properties.2.2.2.2 1 (-2) (by rw [jacForm_disc_eq]; norm_num)
  refine ⟨jacForm_eis_coeff_zero_zero 10, h11, h10, ?_,
    jacForm_cusp10_properties.2.2.2.2 0 0 (jacForm_disc_zero_zero 1), hc11, hc1m1, hc10, ?_⟩
  · rw [jacForm_coeff_evalZero, jacForm_rInterval_one_one]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg,
      Int.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, h1m2, h1m1, h10, h11, h12]
    norm_num
  · rw [jacForm_coeff_evalZero, jacForm_rInterval_one_one]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg,
      Int.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, hc1m2, hc1m1, hc10, hc11,
      hc12]
    norm_num

/-- **Sharpness 1 (Odd Weight Index $1$ vs. Characteristic $2$)**: over $\mathbb{Q}$, every
supported theta-invariant Jacobi form of odd weight $5$ and index $1$ vanishes identically,
whereas over $\mathbb{F}_2$ a nonzero supported theta-invariant odd-weight form exists. -/
theorem jacForm_sharpness_odd_weight_char_two :
    (∀ φ : JacFormExp 1 ℚ, JacFormSupported 1 φ → JacFormIsThetaInvariant 1 φ →
      JacFormHasWeightParity 5 1 φ → φ = 0) ∧
    ∃ ψ : JacFormExp 1 (ZMod 2),
      JacFormSupported 1 ψ ∧ JacFormIsThetaInvariant 1 ψ ∧
      JacFormHasWeightParity 5 1 ψ ∧ ψ ≠ 0 := by
  have h2reg : IsRegular (2 : ℚ) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).isRegular
  refine ⟨fun φ hsup hinv hpar ↦
    jacForm_eq_zero_of_indexOne_odd_weight h2reg ⟨2, rfl⟩ hsup hinv hpar, ?_⟩
  let ψ : JacFormExp 1 (ZMod 2) := jacFormOfThetaComp 1 fun _ _ ↦ 1
  refine ⟨ψ, jacForm_ofThetaComp_supported 1 _,
    jacForm_ofThetaComp_isThetaInvariant 1 _, ?_, ?_⟩
  · intro n r
    rw [show (-1 : ZMod 2) ^ 5 = 1 by decide, one_mul]
    simp only [ψ, jacForm_coeff_ofThetaComp, jacForm_disc_neg]
  · intro h0
    have hcoeff : ψ.coeff 0 0 = 0 := congrArg (fun f ↦ f.coeff 0 0) h0
    have h1 : ψ.coeff 0 0 = 1 :=
      jacForm_coeff_ofThetaComp_of_nonneg 1 _ (by rw [jacForm_disc_zero_zero])
    rw [h1] at hcoeff
    exact one_ne_zero hcoeff

/-- **Sharpness 2 (Non-Squarefree Index $m = 4$ Cusp Criterion)**: at index $m = 4$, there exists
a supported theta-invariant expansion with $c(0, 0) = 0$ that fails `JacFormIsCusp 4` because
$c(1, 4) = 1 \ne 0$ sits at the distinct isotropic class $4 \not\equiv 0 \pmod{8}$. -/
theorem jacForm_sharpness_non_squarefree_index_cusp :
    ∃ φ : JacFormExp 4 ℚ,
      JacFormSupported 4 φ ∧ JacFormIsThetaInvariant 4 φ ∧
      φ.coeff 0 0 = 0 ∧ ¬ JacFormIsCusp 4 φ := by
  let φ : JacFormExp 4 ℚ :=
    jacFormOfThetaComp 4 fun D μ ↦ if D = 0 ∧ μ = (4 : ZMod 8) then 1 else 0
  refine ⟨φ, jacForm_ofThetaComp_supported 4 _,
    jacForm_ofThetaComp_isThetaInvariant 4 _, ?_, ?_⟩
  · rw [jacForm_coeff_ofThetaComp_of_nonneg 4 _ (by rw [jacForm_disc_zero_zero]),
      jacForm_disc_zero_zero]
    simp [show (0 : ZMod 8) ≠ (4 : ZMod 8) by decide]
  · intro hcusp
    have hd : jacFormDisc 4 1 4 = 0 := by rw [jacForm_disc_eq]; norm_num
    have h0 := hcusp.2 1 4 hd
    have h1 : φ.coeff 1 4 = 1 := by
      rw [jacForm_coeff_ofThetaComp_of_nonneg 4 _ (by rw [hd]), hd]
      simp
    rw [h1] at h0
    exact one_ne_zero h0

/-- **Sharpness 3 (Non-Coprime $V_2 \circ V_2$ Requires the $U_2$ Correction Term)**:
for $\ell_1 = \ell_2 = 2$, $(V_2(V_2 E_{4, 1}))(1, 2) = 2520 \ne 2072 = (V_4 E_{4, 1})(1, 2)$,
differing by the exact $d = 2$ Eichler--Zagier term $2^3 (U_2 E_{4, 1})(1, 2) = 448$. -/
theorem jacForm_sharpness_vOp_noncoprime_needs_uOp :
    (jacFormVOp 4 2 2 (jacFormVOp 4 1 2 (jacFormEis 4))).coeff 1 2 = 2520 ∧
      (jacFormVOp 4 1 4 (jacFormEis 4)).coeff 1 2 = 2072 ∧
      (jacFormVOp 4 2 2 (jacFormVOp 4 1 2 (jacFormEis 4))).coeff 1 2 ≠
        (jacFormVOp 4 1 4 (jacFormEis 4)).coeff 1 2 := by
  have h42 : (jacFormEis 4).coeff 4 2 = 2072 := by
    rw [jacForm_eis_eval_at 4 4 2 12 (by rw [jacForm_disc_eq]; norm_num),
      jacForm_eis4_vals.2.2.2.2]
  have hv4 : (jacFormVOp 4 1 4 (jacFormEis 4)).coeff 1 2 = 2072 := by
    rw [jacForm_vOp_coeff_of_gcd_one (by decide) (jacFormEis 4) (by decide)]
    exact h42
  have hv2v2 : (jacFormVOp 4 2 2 (jacFormVOp 4 1 2 (jacFormEis 4))).coeff 1 2 = 2520 := by
    change (jacFormVOp 4 (1 * 2) 2 (jacFormVOp 4 1 2 (jacFormEis 4))).coeff 1 2 = 2520
    rw [jacForm_vOp_vOp_comp (k := 4) (m := 1) (l₁ := 2) (l₂ := 2) (by decide) (by decide),
      show (Nat.gcd 2 2).divisors = {1, 2} by decide, Finset.sum_insert (by simp),
      Finset.sum_singleton]
    have ht1 : (jacFormVOp 4 (1 * 1 ^ 2) (2 * 2 / 1 ^ 2) (jacFormUOp 1 1 (jacFormEis 4))).coeff
        1 2 = 2072 := by
      rw [jacForm_vOp_coeff_of_gcd_one (by decide) _ (by decide), jacForm_uOp_one_coeff]
      exact h42
    have ht2 : (jacFormVOp 4 (1 * 2 ^ 2) (2 * 2 / 2 ^ 2) (jacFormUOp 1 2 (jacFormEis 4))).coeff
        1 2 = 56 := by
      rw [jacForm_vOp_coeff_of_gcd_one (by decide) _ (by decide),
        jacForm_coeff_uOp_of_dvd (by decide) _ _ (dvd_refl 2)]
      exact jacForm_ground_eis_k4_index1.2.1
    rw [ht1, ht2]; norm_num
  exact ⟨hv2v2, hv4, by rw [hv2v2, hv4]; norm_num⟩

/-- **Sharpness 4 (Index $m = 3 > 1$ Breaks Discriminant-Only Collapse)**: at index $m = 3$,
$(1, 1)$ and $(3, 5)$ share discriminant $D = 11$ ($5 \not\equiv 1 \pmod{6}$), and an explicit
supported theta-invariant expansion of odd weight $3$ separates them:
$c(1, 1) = 1 \ne -1 = c(3, 5)$. -/
theorem jacForm_sharpness_higher_index_breaks_disc_only :
    ∃ φ : JacFormExp 3 ℚ,
      JacFormSupported 3 φ ∧ JacFormIsThetaInvariant 3 φ ∧
      JacFormHasWeightParity 3 3 φ ∧
      jacFormDisc 3 1 1 = jacFormDisc 3 3 5 ∧
      φ.coeff 1 1 = 1 ∧ φ.coeff 3 5 = -1 ∧ φ.coeff 1 1 ≠ φ.coeff 3 5 := by
  let φ : JacFormExp 3 ℚ :=
    jacFormOfThetaComp 3 fun _ μ ↦
      if μ = (1 : ZMod 6) then 1 else if μ = (5 : ZMod 6) then -1 else 0
  have hne : (5 : ZMod 6) ≠ (1 : ZMod 6) := by decide
  have hd1 : jacFormDisc 3 1 1 = 11 := by rw [jacForm_disc_eq]; norm_num
  have hd2 : jacFormDisc 3 3 5 = 11 := by rw [jacForm_disc_eq]; norm_num
  have hc1 : φ.coeff 1 1 = 1 := by
    rw [jacForm_coeff_ofThetaComp_of_nonneg 3 _ (by rw [hd1]; norm_num)]; simp
  have hc2 : φ.coeff 3 5 = -1 := by
    rw [jacForm_coeff_ofThetaComp_of_nonneg 3 _ (by rw [hd2]; norm_num)]; simp [hne]
  refine ⟨φ, jacForm_ofThetaComp_supported 3 _, jacForm_ofThetaComp_isThetaInvariant 3 _, ?_,
    hd1.trans hd2.symm, hc1, hc2, by rw [hc1, hc2]; norm_num⟩
  intro n r
  rw [show (-1 : ℚ) ^ 3 = -1 by norm_num, neg_one_mul]
  simp only [φ, jacForm_coeff_ofThetaComp, jacForm_disc_neg]
  by_cases hnn : 0 ≤ jacFormDisc 3 n r
  · simp only [hnn, ↓reduceIte, Int.cast_neg]
    generalize (r : ZMod 6) = u
    fin_cases u <;> decide
  · simp only [hnn, ↓reduceIte, neg_zero]

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
