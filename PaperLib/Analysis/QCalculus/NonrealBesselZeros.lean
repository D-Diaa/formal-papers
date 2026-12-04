/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QCalculus.ComplexBessel
public import PaperLib.Analysis.SpecialFunctions.BesselProduct
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

import PaperLib.Analysis.QCalculus.BesselZeros

/-!
# Nonreal and Purely Imaginary Zeros of Second Jackson $q$-Bessel and Bessel Functions

Complex zero sets, entire-function reductions, purely imaginary zero parameterizations,
multiplicity-weighted zero counts, open conjectures for negative non-integral Bessel order
$\nu \notin \{-1, -2, \dots\}$, and unconditional emptiness theorems for $\nu > -1$:

1. **Zero sets**: `qBessel2NonrealZeros`, `qBessel2PureImagZeros`, `besselNonrealZeros`, and
   `besselPureImagZeros` for $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$ and $w^{-\nu} J_\nu(w)$
   (equivalently $w^{1 - \alpha} J_{\alpha - 1}^{(2)}(w(1 - q); q)$ and $w^{1 - \alpha}
   J_{\alpha - 1}(w)$ under the shifted parameter $\alpha = \nu + 1$).
2. **Entire-function reductions away from $w = 0$**: exact identities reducing
   $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$ to `qBessel2Entire` and
   $w^{-\nu} J_\nu(w)$ to `Complex.besselJNormalized`, yielding zero equivalences for
   $0 < q < 1$ and $\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$.
3. **Purely imaginary zero correspondence**: equivalence between
   $2 z^{1 / 2} \in \mathrm{PureImagZeros}$ and $z \in (-\infty, 0)$ being a zero of the
   corresponding entire ${}_0\phi_1$ or `Complex.besselJNormalized` kernel.
4. **Multiplicity-weighted zero counts and open conjectures**: `zeroCountWithMultiplicity`,
   `qBessel2NonrealZeroCount`, `qBessel2PureImagZeroCount`, `besselNonrealZeroCount`, and
   `besselPureImagZeroCount` summing `analyticOrderAt` in `ℕ∞` (so colliding conjugate pairs
   on the imaginary axis retain total multiplicity), together with the open conjectures
   `QBessel2NonrealZeroCountConjecture`, `QBessel2PureImagZerosGtTwoConjecture`,
   `QBessel2PureImagZeroCountVariesConjecture`, `QBessel2PureImagZeroCountTendstoConjecture`, and
   their conjunction `QBesselNonrealZerosConjecture` (Watson 1922; Ismail 1982;
   Ismail–Muldoon 1995; Annaby–Mansour 2009).
5. **Unconditional results for $\nu > -1$ and negative-order witnesses**: emptiness of all four
   nonreal/purely imaginary zero sets when $\nu > -1$ under standard Lean axioms, consequent
   zero-count and `Set.encard` equalities (including along `𝓝[<] (1 : ℝ)`), and explicit
   nonemptiness witnesses at $\nu = -3 / 2$ ($\alpha = -1 / 2$).

## Main declarations

* `PaperLib.QCalculus.qBessel2NonrealZeros`, `PaperLib.QCalculus.qBessel2PureImagZeros`,
  `PaperLib.QCalculus.besselNonrealZeros`, `PaperLib.QCalculus.besselPureImagZeros`.
* `PaperLib.QCalculus.cpow_mul_complexQBessel2_eq_qBessel2Entire`,
  `PaperLib.QCalculus.cpow_mul_complexQBessel2_eq_zero_iff`,
  `PaperLib.QCalculus.cpow_mul_besselJ_eq_besselJNormalized`,
  `PaperLib.QCalculus.cpow_mul_besselJ_eq_zero_iff`.
* `PaperLib.QCalculus.two_mul_sqrt_mem_qBessel2PureImagZeros_iff`,
  `PaperLib.QCalculus.two_mul_sqrt_mem_besselPureImagZeros_iff`.
* `PaperLib.QCalculus.zeroCountWithMultiplicity`,
  `PaperLib.QCalculus.qBessel2NonrealZeroCount`,
  `PaperLib.QCalculus.qBessel2PureImagZeroCount`,
  `PaperLib.QCalculus.besselNonrealZeroCount`,
  `PaperLib.QCalculus.besselPureImagZeroCount`.
* `PaperLib.QCalculus.QBessel2NonrealZeroCountConjecture`,
  `PaperLib.QCalculus.QBessel2PureImagZerosGtTwoConjecture`,
  `PaperLib.QCalculus.QBessel2PureImagZeroCountVariesConjecture`,
  `PaperLib.QCalculus.QBessel2PureImagZeroCountTendstoConjecture`,
  `PaperLib.QCalculus.QBesselNonrealZerosConjecture`.
* `PaperLib.QCalculus.qBessel2NonrealZeros_eq_empty_of_neg_one_lt`,
  `PaperLib.QCalculus.qBessel2PureImagZeros_eq_empty_of_neg_one_lt`,
  `PaperLib.QCalculus.besselNonrealZeros_eq_empty_of_neg_one_lt`,
  `PaperLib.QCalculus.besselPureImagZeros_eq_empty_of_neg_one_lt`,
  `PaperLib.QCalculus.qBessel2NonrealZeroCount_eq_of_neg_one_lt`,
  `PaperLib.QCalculus.qBessel2PureImagZeroCount_eq_of_neg_one_lt`,
  `PaperLib.QCalculus.eventually_qBessel2PureImagZeroCount_eq_of_neg_one_lt`,
  `PaperLib.QCalculus.besselPureImagZeros_neg_three_halves_nonempty`,
  `PaperLib.QCalculus.qBessel2PureImagZeros_neg_three_halves_nonempty`.
-/

public section

open QCalculus

namespace PaperLib.QCalculus

open Complex Filter Topology

/-! ### 1. Nonreal and purely imaginary zero sets -/

section ZeroSets

/-- Set of nonreal zeros of $w \mapsto w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$
(for standard Bessel order $\nu$; under $\alpha = \nu + 1$, this is
$w^{1 - \alpha} J_{\alpha - 1}^{(2)}(w(1 - q); q)$). -/
def qBessel2NonrealZeros (ν q : ℝ) : Set ℂ :=
  {w : ℂ | w.im ≠ 0 ∧
    w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) = 0}

/-- Unfolding equality for `PaperLib.QCalculus.qBessel2NonrealZeros`. -/
theorem qBessel2NonrealZeros_def (ν q : ℝ) :
    qBessel2NonrealZeros ν q =
      {w : ℂ | w.im ≠ 0 ∧
        w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) = 0} := by
  rfl

/-- Membership characterization for `PaperLib.QCalculus.qBessel2NonrealZeros`. -/
@[simp, grind =]
theorem mem_qBessel2NonrealZeros (ν q : ℝ) (w : ℂ) :
    w ∈ qBessel2NonrealZeros ν q ↔
      w.im ≠ 0 ∧
        w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) = 0 := by
  exact Iff.rfl

/-- Set of purely imaginary zeros of $w \mapsto w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$. -/
def qBessel2PureImagZeros (ν q : ℝ) : Set ℂ :=
  {w : ℂ | w.re = 0 ∧ w.im ≠ 0 ∧
    w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) = 0}

/-- Unfolding equality for `PaperLib.QCalculus.qBessel2PureImagZeros`. -/
theorem qBessel2PureImagZeros_def (ν q : ℝ) :
    qBessel2PureImagZeros ν q =
      {w : ℂ | w.re = 0 ∧ w.im ≠ 0 ∧
        w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) = 0} := by
  rfl

/-- Membership characterization for `PaperLib.QCalculus.qBessel2PureImagZeros`. -/
@[simp, grind =]
theorem mem_qBessel2PureImagZeros (ν q : ℝ) (w : ℂ) :
    w ∈ qBessel2PureImagZeros ν q ↔
      w.re = 0 ∧ w.im ≠ 0 ∧
        w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) = 0 := by
  exact Iff.rfl

/-- Purely imaginary zeros of $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$ are nonreal. -/
theorem qBessel2PureImagZeros_subset_nonreal (ν q : ℝ) :
    qBessel2PureImagZeros ν q ⊆ qBessel2NonrealZeros ν q :=
  fun _ hw ↦ hw.2

/-- Set of nonreal zeros of $w \mapsto w^{-\nu} J_\nu(w)$. -/
def besselNonrealZeros (ν : ℝ) : Set ℂ :=
  {w : ℂ | w.im ≠ 0 ∧ w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w = 0}

/-- Unfolding equality for `PaperLib.QCalculus.besselNonrealZeros`. -/
theorem besselNonrealZeros_def (ν : ℝ) :
    besselNonrealZeros ν =
      {w : ℂ | w.im ≠ 0 ∧ w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w = 0} := by
  rfl

/-- Membership characterization for `PaperLib.QCalculus.besselNonrealZeros`. -/
@[simp, grind =]
theorem mem_besselNonrealZeros (ν : ℝ) (w : ℂ) :
    w ∈ besselNonrealZeros ν ↔
      w.im ≠ 0 ∧ w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w = 0 := by
  exact Iff.rfl

/-- Set of purely imaginary zeros of $w \mapsto w^{-\nu} J_\nu(w)$. -/
def besselPureImagZeros (ν : ℝ) : Set ℂ :=
  {w : ℂ | w.re = 0 ∧ w.im ≠ 0 ∧ w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w = 0}

/-- Unfolding equality for `PaperLib.QCalculus.besselPureImagZeros`. -/
theorem besselPureImagZeros_def (ν : ℝ) :
    besselPureImagZeros ν =
      {w : ℂ | w.re = 0 ∧ w.im ≠ 0 ∧ w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w = 0} := by
  rfl

/-- Membership characterization for `PaperLib.QCalculus.besselPureImagZeros`. -/
@[simp, grind =]
theorem mem_besselPureImagZeros (ν : ℝ) (w : ℂ) :
    w ∈ besselPureImagZeros ν ↔
      w.re = 0 ∧ w.im ≠ 0 ∧ w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w = 0 := by
  exact Iff.rfl

/-- Purely imaginary zeros of $w^{-\nu} J_\nu(w)$ are nonreal. -/
theorem besselPureImagZeros_subset_nonreal (ν : ℝ) :
    besselPureImagZeros ν ⊆ besselNonrealZeros ν :=
  fun _ hw ↦ hw.2

end ZeroSets

/-! ### 2. Entire-function reductions and zero characterizations -/

section EntireReductions

private lemma cpow_neg_mul_cpow {w : ℂ} (hw : w ≠ 0) (ν : ℂ) :
    w ^ (-ν) * w ^ ν = 1 := by
  rw [← Complex.cpow_add _ _ hw, neg_add_cancel, Complex.cpow_zero]

private lemma complex_add_one_ne_neg_nat {ν : ℝ} (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) (m : ℕ) :
    (ν : ℂ) + 1 ≠ -(m : ℂ) := by
  intro hm
  have hre := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
    Complex.natCast_re] at hre
  exact hν m (by linarith)

/-- Exact factorization of $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$ in terms of
`qBessel2Entire` for $q < 1$ and $w \neq 0$. -/
theorem cpow_mul_complexQBessel2_eq_qBessel2Entire {ν q : ℝ} (hq1 : q < 1)
    {w : ℂ} (hw : w ≠ 0) :
    w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) =
      (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ) *
        qBessel2Entire (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) := by
  have hq2 : 0 < (1 - q) / 2 := half_pos (sub_pos.mpr hq1)
  have hdiv : w * ((1 - q : ℝ) : ℂ) / 2 = (((1 - q : ℝ) / 2 : ℝ) : ℂ) * w := by
    push_cast; ring
  calc w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ))
      = w ^ (-(ν : ℂ)) *
          ((((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ) * w ^ (ν : ℂ) *
            qBessel2Entire (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ))) := by
          rw [complexQBessel2_def, hdiv, ofReal_pos_mul_cpow hq2]
    _ = (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ) * (w ^ (-(ν : ℂ)) * w ^ (ν : ℂ)) *
          qBessel2Entire (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) := by ring
    _ = (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ) *
          qBessel2Entire (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) := by
          rw [cpow_neg_mul_cpow hw, mul_one]

/-- Zero characterization for $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$ via the entire
basic hypergeometric function ${}_0\phi_1$ when $0 < q < 1$,
$\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$, and $w \neq 0$. -/
theorem cpow_mul_complexQBessel2_eq_zero_iff {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)) = 0 ↔
      phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
        (-((q : ℂ) ^ ((ν : ℂ) + 1)) * (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ 2 * w ^ 2) = 0 := by
  have hq2 : 0 < (1 - q) / 2 := half_pos (sub_pos.mpr hq1)
  have hq2_ne : (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq2.ne'))
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hpoch : TauCeti.qPochhammerInf ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ) ≠ 0 :=
    qPochhammerInf_cpow_ne_zero_of_ne hq0 hq1
      (cpow_mul_pow_ne_one_of_re_add_ne_zero hq0 hq1 (by simpa using hν))
  have hqq : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc hqc
  have harg : -((q : ℂ) ^ ((ν : ℂ) + 1) * (w * ((1 - q : ℝ) : ℂ)) ^ 2 / 4) =
      -((q : ℂ) ^ ((ν : ℂ) + 1)) * (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ 2 * w ^ 2 := by
    push_cast; ring
  rw [cpow_mul_complexQBessel2_eq_qBessel2Entire hq1 hw, qBessel2Entire_def,
    harg, mul_eq_zero, or_iff_right hq2_ne, mul_eq_zero, div_eq_zero_iff,
    or_iff_right (by simp [hpoch, hqq])]

/-- Exact factorization of $w^{-\nu} J_\nu(w)$ in terms of `Complex.besselJNormalized` for
$\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$ and $w \neq 0$. -/
theorem cpow_mul_besselJ_eq_besselJNormalized {ν : ℝ} (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0)
    {w : ℂ} (hw : w ≠ 0) :
    w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w =
      ((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) / Complex.Gamma ((ν : ℂ) + 1) *
        Complex.besselJNormalized (ν : ℂ) (w ^ 2) := by
  have hG : Complex.Gamma ((ν : ℂ) + 1) ≠ 0 :=
    Complex.Gamma_ne_zero (complex_add_one_ne_neg_nat hν)
  have hw2 : w / 2 = ((1 / 2 : ℝ) : ℂ) * w := by push_cast; ring
  have harg : -(((1 / 2 : ℝ) : ℂ) * w) ^ 2 = -(w ^ 2) / 4 := by push_cast; ring
  calc w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w
      = w ^ (-(ν : ℂ)) *
          ((((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) * w ^ (ν : ℂ)) *
            Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-(w ^ 2) / 4)) := by
          rw [Complex.besselJ_def]
          dsimp only
          rw [hw2, ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2), harg]
    _ = ((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) * (w ^ (-(ν : ℂ)) * w ^ (ν : ℂ)) *
          Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-(w ^ 2) / 4) := by ring
    _ = ((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) / Complex.Gamma ((ν : ℂ) + 1) *
          Complex.besselJNormalized (ν : ℂ) (w ^ 2) := by
          rw [cpow_neg_mul_cpow hw, mul_one, Complex.besselJNormalized_def]
          field_simp [hG]

/-- Zero characterization for $w^{-\nu} J_\nu(w)$ via `Complex.besselJNormalized` when
$\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$ and $w \neq 0$. -/
theorem cpow_mul_besselJ_eq_zero_iff {ν : ℝ} (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0)
    {w : ℂ} (hw : w ≠ 0) :
    w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w = 0 ↔
      Complex.besselJNormalized (ν : ℂ) (w ^ 2) = 0 := by
  have hG : Complex.Gamma ((ν : ℂ) + 1) ≠ 0 :=
    Complex.Gamma_ne_zero (complex_add_one_ne_neg_nat hν)
  rw [cpow_mul_besselJ_eq_besselJNormalized hν hw, mul_eq_zero, div_eq_zero_iff]
  simp [hG]

end EntireReductions

/-! ### 3. Purely imaginary zero correspondence under $w = 2 z^{1 / 2}$ -/

section PureImaginarySqrt

private lemma two_mul_cpow_half_sq (z : ℂ) : (2 * z ^ (1 / 2 : ℂ)) ^ 2 = 4 * z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [mul_pow, ← Complex.cpow_two (z ^ (1 / 2 : ℂ)), cpow_half_cpow hz 2,
      show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
    norm_num

private lemma two_mul_cpow_half_pureImag_iff (z : ℂ) :
    (2 * z ^ (1 / 2 : ℂ)).re = 0 ∧ (2 * z ^ (1 / 2 : ℂ)).im ≠ 0 ↔ z.im = 0 ∧ z.re < 0 := by
  constructor
  · rintro ⟨hre, him⟩
    have hsq : 4 * z = (2 * z ^ (1 / 2 : ℂ)) ^ 2 := (two_mul_cpow_half_sq z).symm
    have h4im : (4 * z).im = 0 := by
      rw [hsq, sq, Complex.mul_im, hre, zero_mul, mul_zero, add_zero]
    have h4re : (4 * z).re < 0 := by
      rw [hsq, sq, Complex.mul_re, hre, zero_mul, zero_sub]
      nlinarith [sq_pos_of_ne_zero him]
    rw [show (4 * z).im = 4 * z.im by simp] at h4im
    rw [show (4 * z).re = 4 * z.re by simp] at h4re
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨him, hre⟩
    have hz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have harg : Complex.arg z = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩
    have hlog : Complex.log z * (1 / 2 : ℂ) =
        ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re, div_eq_mul_inv]
      · simp [Complex.log_im, harg, div_eq_mul_inv]
    have hexp : z ^ (1 / 2 : ℂ) = ((Real.exp (Real.log ‖z‖ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.cpow_def_of_ne_zero hz, hlog, Complex.exp_add, Complex.exp_mul_I,
        ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [Complex.ofReal_exp]
    rw [hexp, show (2 : ℂ) * (((Real.exp (Real.log ‖z‖ / 2) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.exp (Real.log ‖z‖ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    refine ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, sub_zero]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero]
      exact mul_ne_zero two_ne_zero (Real.exp_pos _).ne'

/-- Correspondence for purely imaginary $q$-Bessel zeros under $w = 2 z^{1 / 2}$:
when $0 < q < 1$ and $\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$,
$2 z^{1 / 2} \in \mathrm{qBessel2PureImagZeros}(\nu, q)$ if and only if $z \in (-\infty, 0)$
and ${}_0\phi_1(-; q^{\nu + 1}; q, -q^{\nu + 1} (1 - q)^2 z) = 0$. -/
theorem two_mul_sqrt_mem_qBessel2PureImagZeros_iff {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) (z : ℂ) :
    2 * z ^ (1 / 2 : ℂ) ∈ qBessel2PureImagZeros ν q ↔
      z.im = 0 ∧ z.re < 0 ∧
        phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
          (-((q : ℂ) ^ ((ν : ℂ) + 1)) * (1 - (q : ℂ)) ^ 2 * z) = 0 := by
  rw [mem_qBessel2PureImagZeros, ← and_assoc, two_mul_cpow_half_pureImag_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun hzre ↦ ?_
  have hz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hzre; exact lt_irrefl 0 hzre
  have hw : 2 * z ^ (1 / 2 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))
  rw [cpow_mul_complexQBessel2_eq_zero_iff hq0 hq1 hν hw, two_mul_cpow_half_sq]
  have harg : -((q : ℂ) ^ ((ν : ℂ) + 1)) * (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ 2 * (4 * z) =
      -((q : ℂ) ^ ((ν : ℂ) + 1)) * (1 - (q : ℂ)) ^ 2 * z := by
    push_cast; ring
  rw [harg]

/-- Correspondence for purely imaginary classical Bessel zeros under $w = 2 z^{1 / 2}$:
when $\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$,
$2 z^{1 / 2} \in \mathrm{besselPureImagZeros}(\nu)$ if and only if $z \in (-\infty, 0)$ and
$F_\nu(4 z) = 0$. -/
theorem two_mul_sqrt_mem_besselPureImagZeros_iff {ν : ℝ} (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0)
    (z : ℂ) :
    2 * z ^ (1 / 2 : ℂ) ∈ besselPureImagZeros ν ↔
      z.im = 0 ∧ z.re < 0 ∧ Complex.besselJNormalized (ν : ℂ) (4 * z) = 0 := by
  rw [mem_besselPureImagZeros, ← and_assoc, two_mul_cpow_half_pureImag_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun hzre ↦ ?_
  have hz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hzre; exact lt_irrefl 0 hzre
  have hw : 2 * z ^ (1 / 2 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))
  rw [cpow_mul_besselJ_eq_zero_iff hν hw, two_mul_cpow_half_sq]

end PureImaginarySqrt

/-! ### 4. Multiplicity-weighted zero counts -/

section MultiplicityCounts

/-- Multiplicity-weighted zero count of `f : ℂ → ℂ` on a set `S : Set ℂ` in `ℕ∞`, defined as
the supremum over finite subsets `F ⊆ S` of `∑ w ∈ F, analyticOrderAt f w`. -/
@[expose] noncomputable def zeroCountWithMultiplicity (f : ℂ → ℂ) (S : Set ℂ) : ℕ∞ :=
  ⨆ (F : Finset ℂ) (_ : (F : Set ℂ) ⊆ S), ∑ w ∈ F, analyticOrderAt f w

/-- Unfolding equality for `PaperLib.QCalculus.zeroCountWithMultiplicity`. -/
theorem zeroCountWithMultiplicity_def (f : ℂ → ℂ) (S : Set ℂ) :
    zeroCountWithMultiplicity f S =
      ⨆ (F : Finset ℂ) (_ : (F : Set ℂ) ⊆ S), ∑ w ∈ F, analyticOrderAt f w :=
  rfl

/-- The multiplicity-weighted zero count on the empty set is `0`. -/
theorem zeroCountWithMultiplicity_empty (f : ℂ → ℂ) :
    zeroCountWithMultiplicity f ∅ = 0 := by
  rw [zeroCountWithMultiplicity_def]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) bot_le
  have hF0 : F = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hF)
  subst hF0
  simp

/-- Congruence for `zeroCountWithMultiplicity` under equal sets and pointwise equal vanishing
orders on `S`. -/
theorem zeroCountWithMultiplicity_congr {f g : ℂ → ℂ} {S T : Set ℂ} (hST : S = T)
    (hord : ∀ w ∈ S, analyticOrderAt f w = analyticOrderAt g w) :
    zeroCountWithMultiplicity f S = zeroCountWithMultiplicity g T := by
  subst hST
  refine iSup_congr fun F ↦ iSup_congr fun hF ↦ ?_
  exact Finset.sum_congr rfl fun w hw ↦ hord w (hF hw)

/-- If `w ∈ S` and `f` is analytic and vanishes at `w`, then the multiplicity-weighted zero count
on `S` is at least `1`. -/
theorem one_le_zeroCountWithMultiplicity_of_mem {f : ℂ → ℂ} {S : Set ℂ} {w : ℂ}
    (hw : w ∈ S) (hf : AnalyticAt ℂ f w) (hf0 : f w = 0) :
    1 ≤ zeroCountWithMultiplicity f S := by
  have h1 : (1 : ℕ∞) ≤ analyticOrderAt f w := by
    rw [Order.one_le_iff_ne_zero]
    exact hf.analyticOrderAt_ne_zero.mpr hf0
  refine h1.trans ?_
  have hsub : (({w} : Finset ℂ) : Set ℂ) ⊆ S := by simpa using hw
  exact (le_iSup₂_of_le {w} hsub (by simp)).trans_eq rfl

/-- When every element of `S` is a simple zero (`analyticOrderAt f w = 1`), the
multiplicity-weighted zero count agrees with `Set.encard`. -/
theorem zeroCountWithMultiplicity_eq_encard_of_simple {f : ℂ → ℂ} {S : Set ℂ}
    (hsimple : ∀ w ∈ S, analyticOrderAt f w = 1) :
    zeroCountWithMultiplicity f S = S.encard := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun F hF ↦ ?_
    have hsum : (∑ w ∈ F, analyticOrderAt f w) = (F.card : ℕ∞) := by
      calc ∑ w ∈ F, analyticOrderAt f w = ∑ _w ∈ F, (1 : ℕ∞) :=
            Finset.sum_congr rfl fun w hw ↦ hsimple w (hF hw)
        _ = (F.card : ℕ∞) := by simp
    rw [hsum, ← Set.encard_coe_eq_coe_finsetCard F]
    exact Set.encard_mono hF
  · by_cases hfin : S.Finite
    · let F : Finset ℂ := hfin.toFinset
      have hFS : (F : Set ℂ) ⊆ S := by simp [F]
      have hsum : (∑ w ∈ F, analyticOrderAt f w) = S.encard := by
        calc ∑ w ∈ F, analyticOrderAt f w = ∑ _w ∈ F, (1 : ℕ∞) :=
              Finset.sum_congr rfl fun w hw ↦ hsimple w (hFS hw)
          _ = (F.card : ℕ∞) := by simp
          _ = (F : Set ℂ).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
          _ = S.encard := by simp [F]
      exact hsum ▸ le_iSup₂_of_le F hFS le_rfl
    · have hinf : S.Infinite := hfin
      rw [hinf.encard_eq, top_le_iff]
      rw [eq_top_iff]
      refine le_of_forall_lt fun n hn ↦ ?_
      cases n with
      | top => exact False.elim (lt_irrefl _ hn)
      | coe k =>
        obtain ⟨F, hFS, hcard⟩ := hinf.exists_subset_card_eq (k + 1)
        have hsum : (∑ w ∈ F, analyticOrderAt f w) = ((k + 1 : ℕ) : ℕ∞) := by
          calc ∑ w ∈ F, analyticOrderAt f w = ∑ _w ∈ F, (1 : ℕ∞) :=
                Finset.sum_congr rfl fun w hw ↦ hsimple w (hFS hw)
            _ = ((k + 1 : ℕ) : ℕ∞) := by simp [hcard]
        have hlt : (k : ℕ∞) < ∑ w ∈ F, analyticOrderAt f w := by
          rw [hsum]
          exact_mod_cast Nat.lt_succ_self k
        exact hlt.trans_le (le_iSup₂_of_le F hFS le_rfl)

/-- Multiplicity-weighted count of nonreal zeros of $w \mapsto w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$
in `ℕ∞`. -/
noncomputable def qBessel2NonrealZeroCount (ν q : ℝ) : ℕ∞ :=
  zeroCountWithMultiplicity
    (fun w : ℂ ↦ w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)))
    (qBessel2NonrealZeros ν q)

/-- Multiplicity-weighted count of purely imaginary zeros of
$w \mapsto w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$ in `ℕ∞`. -/
noncomputable def qBessel2PureImagZeroCount (ν q : ℝ) : ℕ∞ :=
  zeroCountWithMultiplicity
    (fun w : ℂ ↦ w ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)))
    (qBessel2PureImagZeros ν q)

/-- Multiplicity-weighted count of nonreal zeros of $w \mapsto w^{-\nu} J_\nu(w)$ in `ℕ∞`. -/
noncomputable def besselNonrealZeroCount (ν : ℝ) : ℕ∞ :=
  zeroCountWithMultiplicity
    (fun w : ℂ ↦ w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w)
    (besselNonrealZeros ν)

/-- Multiplicity-weighted count of purely imaginary zeros of $w \mapsto w^{-\nu} J_\nu(w)$
in `ℕ∞`. -/
noncomputable def besselPureImagZeroCount (ν : ℝ) : ℕ∞ :=
  zeroCountWithMultiplicity
    (fun w : ℂ ↦ w ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) w)
    (besselPureImagZeros ν)

private lemma analyticOrderAt_cpow_mul_complexQBessel2 {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) {w : ℂ} (hw_im : w.im ≠ 0) :
    analyticOrderAt
        (fun z : ℂ ↦ z ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (z * ((1 - q : ℝ) : ℂ)))
        w =
      analyticOrderAt
        (fun z : ℂ ↦ qBessel2Entire (ν : ℂ) (q : ℂ) (z * ((1 - q : ℝ) : ℂ))) w := by
  have hU : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hev :
      (fun z : ℂ ↦ z ^ (-(ν : ℂ)) * complexQBessel2 (ν : ℂ) (q : ℂ) (z * ((1 - q : ℝ) : ℂ)))
        =ᶠ[𝓝 w]
      (fun z : ℂ ↦ (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ) *
        qBessel2Entire (ν : ℂ) (q : ℂ) (z * ((1 - q : ℝ) : ℂ))) := by
    filter_upwards [hU.mem_nhds hw_im] with z hz_im
    have hz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz_im; exact hz_im rfl
    exact cpow_mul_complexQBessel2_eq_qBessel2Entire hq1 hz
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hνc : ∀ k : ℕ, (q : ℂ) ^ ((ν : ℂ) + 1) * (q : ℂ) ^ k ≠ 1 :=
    cpow_mul_pow_ne_one_of_re_add_ne_zero hq0 hq1 (by simpa using hν)
  have hdiff_entire : Differentiable ℂ
      (fun z : ℂ ↦ qBessel2Entire (ν : ℂ) (q : ℂ) (z * ((1 - q : ℝ) : ℂ))) :=
    (differentiable_qBessel2Entire (ν : ℂ) hqc hνc).comp (differentiable_id.mul_const _)
  have hc_ne : (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr (half_pos (sub_pos.mpr hq1)).ne'))
  rw [analyticOrderAt_congr hev,
    show (fun z : ℂ ↦ (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ) *
      qBessel2Entire (ν : ℂ) (q : ℂ) (z * ((1 - q : ℝ) : ℂ))) =
      (fun _ : ℂ ↦ (((1 - q : ℝ) / 2 : ℝ) : ℂ) ^ (ν : ℂ)) *
        (fun z : ℂ ↦ qBessel2Entire (ν : ℂ) (q : ℂ) (z * ((1 - q : ℝ) : ℂ))) from rfl,
    analyticOrderAt_mul analyticAt_const (hdiff_entire.analyticAt w),
    analyticAt_const.analyticOrderAt_eq_zero.mpr hc_ne, zero_add]

private lemma analyticOrderAt_cpow_mul_besselJ {ν : ℝ} (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0)
    {w : ℂ} (hw_im : w.im ≠ 0) :
    analyticOrderAt (fun z : ℂ ↦ z ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) z) w =
      analyticOrderAt (fun z : ℂ ↦ Complex.besselJNormalized (ν : ℂ) (z ^ 2)) w := by
  have hU : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hev :
      (fun z : ℂ ↦ z ^ (-(ν : ℂ)) * Complex.besselJ (ν : ℂ) z) =ᶠ[𝓝 w]
      (fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) / Complex.Gamma ((ν : ℂ) + 1) *
        Complex.besselJNormalized (ν : ℂ) (z ^ 2)) := by
    filter_upwards [hU.mem_nhds hw_im] with z hz_im
    have hz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz_im; exact hz_im rfl
    exact cpow_mul_besselJ_eq_besselJNormalized hν hz
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.besselJNormalized (ν : ℂ) (z ^ 2)) :=
    (Complex.differentiable_besselJNormalized (ν : ℂ)).comp (differentiable_id.pow 2)
  have hG : Complex.Gamma ((ν : ℂ) + 1) ≠ 0 :=
    Complex.Gamma_ne_zero (complex_add_one_ne_neg_nat hν)
  have hc_ne : ((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) / Complex.Gamma ((ν : ℂ) + 1) ≠ 0 := by
    refine div_ne_zero ?_ hG
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  rw [analyticOrderAt_congr hev,
    show (fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) / Complex.Gamma ((ν : ℂ) + 1) *
      Complex.besselJNormalized (ν : ℂ) (z ^ 2)) =
      (fun _ : ℂ ↦ ((1 / 2 : ℝ) : ℂ) ^ (ν : ℂ) / Complex.Gamma ((ν : ℂ) + 1)) *
        (fun z : ℂ ↦ Complex.besselJNormalized (ν : ℂ) (z ^ 2)) from rfl,
    analyticOrderAt_mul analyticAt_const (hdiff.analyticAt w),
    analyticAt_const.analyticOrderAt_eq_zero.mpr hc_ne, zero_add]

/-- Entire-function characterization of `qBessel2NonrealZeroCount` for $0 < q < 1$ and
$\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$. -/
theorem qBessel2NonrealZeroCount_eq_entire {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) :
    qBessel2NonrealZeroCount ν q =
      zeroCountWithMultiplicity
        (fun w : ℂ ↦ qBessel2Entire (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)))
        (qBessel2NonrealZeros ν q) :=
  zeroCountWithMultiplicity_congr rfl fun _ hw ↦
    analyticOrderAt_cpow_mul_complexQBessel2 hq0 hq1 hν hw.1

/-- Entire-function characterization of `qBessel2PureImagZeroCount` for $0 < q < 1$ and
$\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$. -/
theorem qBessel2PureImagZeroCount_eq_entire {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) :
    qBessel2PureImagZeroCount ν q =
      zeroCountWithMultiplicity
        (fun w : ℂ ↦ qBessel2Entire (ν : ℂ) (q : ℂ) (w * ((1 - q : ℝ) : ℂ)))
        (qBessel2PureImagZeros ν q) :=
  zeroCountWithMultiplicity_congr rfl fun _ hw ↦
    analyticOrderAt_cpow_mul_complexQBessel2 hq0 hq1 hν hw.2.1

/-- Entire-function characterization of `besselNonrealZeroCount` for
$\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$. -/
theorem besselNonrealZeroCount_eq_normalized {ν : ℝ} (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) :
    besselNonrealZeroCount ν =
      zeroCountWithMultiplicity (fun w : ℂ ↦ Complex.besselJNormalized (ν : ℂ) (w ^ 2))
        (besselNonrealZeros ν) :=
  zeroCountWithMultiplicity_congr rfl fun _ hw ↦
    analyticOrderAt_cpow_mul_besselJ hν hw.1

/-- Entire-function characterization of `besselPureImagZeroCount` for
$\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$. -/
theorem besselPureImagZeroCount_eq_normalized {ν : ℝ} (hν : ∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) :
    besselPureImagZeroCount ν =
      zeroCountWithMultiplicity (fun w : ℂ ↦ Complex.besselJNormalized (ν : ℂ) (w ^ 2))
        (besselPureImagZeros ν) :=
  zeroCountWithMultiplicity_congr rfl fun _ hw ↦
    analyticOrderAt_cpow_mul_besselJ hν hw.2.1

end MultiplicityCounts

/-! ### 5. Open conjectures on nonreal and purely imaginary $q$-Bessel zeros -/

section OpenConjecture

/-- **Equicardinality conjecture for nonreal zeros (counted with multiplicity)**:
for every $0 < q < 1$ and $\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$, the
multiplicity-weighted count of nonreal zeros of $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$ agrees with
that of $w^{-\nu} J_\nu(w)$ (compare Watson 1922, pp. 483–484; Ismail 1982;
Annaby–Mansour 2009). -/
def QBessel2NonrealZeroCountConjecture : Prop :=
  ∀ ⦃q : ℝ⦄, 0 < q → q < 1 → ∀ ⦃ν : ℝ⦄, (∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) →
    qBessel2NonrealZeroCount ν q = besselNonrealZeroCount ν

/-- **More than two purely imaginary $q$-Bessel zeros conjecture**:
there exist $0 < q < 1$ and $\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$ for which the
multiplicity-weighted count of purely imaginary zeros of $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$
exceeds $2$. -/
def QBessel2PureImagZerosGtTwoConjecture : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ ν : ℝ, (∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) ∧
    2 < qBessel2PureImagZeroCount ν q

/-- **Dependence of purely imaginary $q$-Bessel zero count on $q$ conjecture**:
there exist $q_1, q_2 \in (0, 1)$ and $\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$ at which
the multiplicity-weighted counts of purely imaginary zeros of $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$
differ. -/
def QBessel2PureImagZeroCountVariesConjecture : Prop :=
  ∃ q₁ q₂ : ℝ, 0 < q₁ ∧ q₁ < 1 ∧ 0 < q₂ ∧ q₂ < 1 ∧
    ∃ ν : ℝ, (∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) ∧
      qBessel2PureImagZeroCount ν q₁ ≠ qBessel2PureImagZeroCount ν q₂

/-- **$q \uparrow 1$ stabilization conjecture for purely imaginary zeros**:
for every $\nu \in \mathbb{R} \setminus \{-1, -2, \dots\}$, the multiplicity-weighted count of
purely imaginary zeros of $w^{-\nu} J_\nu^{(2)}(w(1 - q); q)$ equals that of $w^{-\nu} J_\nu(w)$
eventually along `𝓝[<] (1 : ℝ)`. -/
def QBessel2PureImagZeroCountTendstoConjecture : Prop :=
  ∀ ⦃ν : ℝ⦄, (∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) →
    ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), qBessel2PureImagZeroCount ν q = besselPureImagZeroCount ν

/-- **Combined open conjecture on nonreal and purely imaginary zeros of Jackson's second
$q$-Bessel function** (counted with multiplicity in `ℕ∞` so colliding conjugate pairs on the
imaginary axis preserve total multiplicity): conjunction of `QBessel2NonrealZeroCountConjecture`,
`QBessel2PureImagZerosGtTwoConjecture`, `QBessel2PureImagZeroCountVariesConjecture`, and
`QBessel2PureImagZeroCountTendstoConjecture`. -/
def QBesselNonrealZerosConjecture : Prop :=
  QBessel2NonrealZeroCountConjecture ∧
  QBessel2PureImagZerosGtTwoConjecture ∧
  QBessel2PureImagZeroCountVariesConjecture ∧
  QBessel2PureImagZeroCountTendstoConjecture

/-- Unfolding equality for `PaperLib.QCalculus.QBesselNonrealZerosConjecture`. -/
theorem qBesselNonrealZerosConjecture_def :
    QBesselNonrealZerosConjecture =
      (QBessel2NonrealZeroCountConjecture ∧
      QBessel2PureImagZerosGtTwoConjecture ∧
      QBessel2PureImagZeroCountVariesConjecture ∧
      QBessel2PureImagZeroCountTendstoConjecture) := by
  rfl

/-- Unfolding equivalence for `PaperLib.QCalculus.QBesselNonrealZerosConjecture`. -/
theorem qBesselNonrealZerosConjecture_iff :
    QBesselNonrealZerosConjecture ↔
      (∀ ⦃q : ℝ⦄, 0 < q → q < 1 → ∀ ⦃ν : ℝ⦄, (∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) →
        qBessel2NonrealZeroCount ν q = besselNonrealZeroCount ν) ∧
      (∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ ν : ℝ, (∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) ∧
        2 < qBessel2PureImagZeroCount ν q) ∧
      (∃ q₁ q₂ : ℝ, 0 < q₁ ∧ q₁ < 1 ∧ 0 < q₂ ∧ q₂ < 1 ∧
        ∃ ν : ℝ, (∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) ∧
          qBessel2PureImagZeroCount ν q₁ ≠ qBessel2PureImagZeroCount ν q₂) ∧
      (∀ ⦃ν : ℝ⦄, (∀ m : ℕ, ν + 1 + (m : ℝ) ≠ 0) →
        ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), qBessel2PureImagZeroCount ν q = besselPureImagZeroCount ν) := by
  exact Iff.rfl

end OpenConjecture

/-! ### 6. Unconditional emptiness for $\nu > -1$ and negative-order witnesses -/

section PositiveOrderAndWitnesses

private lemma im_eq_zero_of_sq_pos {w : ℂ} (him : (w ^ 2).im = 0) (hre : 0 < (w ^ 2).re) :
    w.im = 0 := by
  by_contra hw
  have h1 : (w ^ 2).im = 2 * w.re * w.im := by rw [sq, Complex.mul_im]; ring
  have h2 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hwre : w.re = 0 := by
    rw [h1] at him
    exact (mul_eq_zero.mp him).resolve_right hw |> (mul_eq_zero.mp · |>.resolve_left two_ne_zero)
  rw [h2, hwre, zero_pow two_ne_zero, zero_sub] at hre
  nlinarith [sq_pos_of_ne_zero hw]

private lemma add_one_add_nat_ne_zero_of_neg_one_lt {ν : ℝ} (hν : -1 < ν) (m : ℕ) :
    ν + 1 + (m : ℝ) ≠ 0 :=
  (add_pos_of_pos_of_nonneg (by linarith) (Nat.cast_nonneg m)).ne'

/-- Unconditional emptiness of `qBessel2NonrealZeros ν q` for $0 < q < 1$ and $\nu > -1$,
proved under standard Lean axioms via `phi01_qBessel2_zero_pos_and_simple`. -/
theorem qBessel2NonrealZeros_eq_empty_of_neg_one_lt {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : -1 < ν) :
    qBessel2NonrealZeros ν q = ∅ := by
  ext w
  simp only [mem_qBessel2NonrealZeros, Set.mem_empty_iff_false, iff_false, not_and]
  intro him hzero
  have hw : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at him; exact him rfl
  have hphi :=
    (cpow_mul_complexQBessel2_eq_zero_iff hq0 hq1 (add_one_add_nat_ne_zero_of_neg_one_lt hν) hw).mp
      hzero
  have hphi' : phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
      (-((q : ℂ) ^ ((ν : ℂ) + 1)) * ((((1 - q) / 2 : ℝ) ^ 2 : ℝ) : ℂ) * w ^ 2) = 0 := by
    simpa [show ((ν : ℂ) + 1) = (((ν : ℂ) + 1)) from rfl] using hphi
  obtain ⟨hsq_im, hsq_re, _⟩ := phi01_qBessel2_zero_pos_and_simple hq0 hq1 hν
    (sq_pos_of_pos (half_pos (sub_pos.mpr hq1))) hphi'
  exact him (im_eq_zero_of_sq_pos hsq_im hsq_re)

/-- Unconditional emptiness of `qBessel2PureImagZeros ν q` for $0 < q < 1$ and $\nu > -1$. -/
theorem qBessel2PureImagZeros_eq_empty_of_neg_one_lt {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : -1 < ν) : qBessel2PureImagZeros ν q = ∅ :=
  Set.eq_empty_of_subset_empty
    (qBessel2NonrealZeros_eq_empty_of_neg_one_lt hq0 hq1 hν ▸
      qBessel2PureImagZeros_subset_nonreal ν q)

/-- Unconditional emptiness of `besselNonrealZeros ν` for $\nu > -1$, proved under standard
Lean axioms via `Complex.besselJNormalized_eq_zero_iff`. -/
theorem besselNonrealZeros_eq_empty_of_neg_one_lt {ν : ℝ} (hν : -1 < ν) :
    besselNonrealZeros ν = ∅ := by
  ext w
  simp only [mem_besselNonrealZeros, Set.mem_empty_iff_false, iff_false, not_and]
  intro him hzero
  have hw : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at him; exact him rfl
  have hF :=
    (cpow_mul_besselJ_eq_zero_iff (add_one_add_nat_ne_zero_of_neg_one_lt hν) hw).mp hzero
  obtain ⟨k, hsq⟩ := (Complex.besselJNormalized_eq_zero_iff hν _).mp hF
  have hr : 0 < Real.besselJOrderZero ν (k + 1) :=
    Real.besselJOrderZero_pos hν (Nat.succ_pos k)
  have hsq_im : (w ^ 2).im = 0 := by rw [hsq, ← Complex.ofReal_pow, Complex.ofReal_im]
  have hsq_re : 0 < (w ^ 2).re := by
    rw [hsq, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_pos hr
  exact him (im_eq_zero_of_sq_pos hsq_im hsq_re)

/-- Unconditional emptiness of `besselPureImagZeros ν` for $\nu > -1$. -/
theorem besselPureImagZeros_eq_empty_of_neg_one_lt {ν : ℝ} (hν : -1 < ν) :
    besselPureImagZeros ν = ∅ :=
  Set.eq_empty_of_subset_empty
    (besselNonrealZeros_eq_empty_of_neg_one_lt hν ▸ besselPureImagZeros_subset_nonreal ν)

/-- Unconditional multiplicity-weighted nonreal zero count equality for $\nu > -1$ and
$0 < q < 1$. -/
theorem qBessel2NonrealZeroCount_eq_of_neg_one_lt {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : -1 < ν) :
    qBessel2NonrealZeroCount ν q = besselNonrealZeroCount ν := by
  rw [qBessel2NonrealZeroCount, besselNonrealZeroCount,
    qBessel2NonrealZeros_eq_empty_of_neg_one_lt hq0 hq1 hν,
    besselNonrealZeros_eq_empty_of_neg_one_lt hν,
    zeroCountWithMultiplicity_empty, zeroCountWithMultiplicity_empty]

/-- Unconditional multiplicity-weighted purely imaginary zero count equality for $\nu > -1$ and
$0 < q < 1$. -/
theorem qBessel2PureImagZeroCount_eq_of_neg_one_lt {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : -1 < ν) :
    qBessel2PureImagZeroCount ν q = besselPureImagZeroCount ν := by
  rw [qBessel2PureImagZeroCount, besselPureImagZeroCount,
    qBessel2PureImagZeros_eq_empty_of_neg_one_lt hq0 hq1 hν,
    besselPureImagZeros_eq_empty_of_neg_one_lt hν,
    zeroCountWithMultiplicity_empty, zeroCountWithMultiplicity_empty]

/-- Unconditional $q \uparrow 1$ stability of the multiplicity-weighted purely imaginary zero count
for $\nu > -1$. -/
theorem eventually_qBessel2PureImagZeroCount_eq_of_neg_one_lt {ν : ℝ} (hν : -1 < ν) :
    ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), qBessel2PureImagZeroCount ν q = besselPureImagZeroCount ν := by
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact qBessel2PureImagZeroCount_eq_of_neg_one_lt hq.1 hq.2 hν

/-- Unconditional nonreal zero `Set.encard` equality for $\nu > -1$ and $0 < q < 1$. -/
theorem encard_qBessel2NonrealZeros_eq_of_neg_one_lt {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : -1 < ν) : (qBessel2NonrealZeros ν q).encard = (besselNonrealZeros ν).encard := by
  rw [qBessel2NonrealZeros_eq_empty_of_neg_one_lt hq0 hq1 hν,
    besselNonrealZeros_eq_empty_of_neg_one_lt hν]

/-- Unconditional purely imaginary zero `Set.encard` equality for $\nu > -1$ and $0 < q < 1$. -/
theorem encard_qBessel2PureImagZeros_eq_of_neg_one_lt {ν q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hν : -1 < ν) :
    (qBessel2PureImagZeros ν q).encard = (besselPureImagZeros ν).encard := by
  rw [qBessel2PureImagZeros_eq_empty_of_neg_one_lt hq0 hq1 hν,
    besselPureImagZeros_eq_empty_of_neg_one_lt hν]

/-- Unconditional $q \uparrow 1$ stability of the purely imaginary zero `Set.encard` for
$\nu > -1$. -/
theorem eventually_encard_qBessel2PureImagZeros_eq_of_neg_one_lt {ν : ℝ} (hν : -1 < ν) :
    ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ),
      (qBessel2PureImagZeros ν q).encard = (besselPureImagZeros ν).encard := by
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact encard_qBessel2PureImagZeros_eq_of_neg_one_lt hq.1 hq.2 hν

private lemma neg_three_halves_add_one_add_nat_ne_zero (m : ℕ) :
    (-3 / 2 : ℝ) + 1 + (m : ℝ) ≠ 0 := by
  intro hm
  have h2 : (-1 : ℝ) + 2 * (m : ℝ) = 0 := by linarith
  have hZ : (-1 : ℤ) + 2 * (m : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- Nonemptiness witness at negative order $\nu = -3 / 2$ ($\alpha = -1 / 2$):
`besselPureImagZeros (-3 / 2)` is nonempty, proved via intermediate-value sign change of
`Complex.besselJNormalized (-3 / 2)` on `[-4, 0]`. -/
theorem besselPureImagZeros_neg_three_halves_nonempty :
    (besselPureImagZeros (-3 / 2)).Nonempty := by
  let νc : ℂ := ((-3 / 2 : ℝ) : ℂ)
  have hν_pole : ∀ k : ℕ, νc + 1 ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [νc, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at hre
    exact neg_three_halves_add_one_add_nat_ne_zero k (by linarith)
  let f : ℝ → ℝ := fun t ↦ (Complex.besselJNormalized νc (-(t : ℂ))).re
  have hf0 : f 0 = 1 := by
    simp [f, Complex.besselJNormalized_zero hν_pole]
  have hf4 : f 4 < 0 := by
    have hG_half : Real.Gamma (1 / 2 : ℝ) = (-1 / 2 : ℝ) * Real.Gamma (-1 / 2 : ℝ) := by
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
        Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    have hG_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hG_neg : Real.Gamma (-1 / 2 : ℝ) < 0 := by linarith
    let u : ℕ → ℝ := fun k ↦
      Real.Gamma (-1 / 2) / ((k.factorial : ℝ) * Real.Gamma (-1 / 2 + k))
    have hhasC := Complex.hasSum_besselJNormalized νc (-4 : ℂ)
    have hhasC' : HasSum (fun k : ℕ ↦ (u k : ℂ)) (Complex.besselJNormalized νc (-4 : ℂ)) := by
      refine hhasC.congr_fun fun k ↦ ?_
      have hG1 : Complex.Gamma (νc + 1) = (Real.Gamma (-1 / 2) : ℂ) := by
        rw [show νc + 1 = ((-1 / 2 : ℝ) : ℂ) by dsimp [νc]; push_cast; ring, Complex.Gamma_ofReal]
      have hGk : Complex.Gamma (νc + 1 + k) = (Real.Gamma (-1 / 2 + k) : ℂ) := by
        rw [show νc + 1 + k = ((-1 / 2 + k : ℝ) : ℂ) by dsimp [νc]; push_cast; ring,
          Complex.Gamma_ofReal]
      simp only [u, hG1, hGk, show -(-4 : ℂ) / 4 = 1 by norm_num, one_pow, mul_one]
      push_cast; rfl
    have hhasR : HasSum u (f 4) := by
      simpa [f, Complex.reCLM_apply] using Complex.reCLM.hasSum hhasC'
    have hu0 : u 0 = 1 := by simp [u, div_self hG_neg.ne]
    have hu1 : u 1 = -2 := by
      simp only [u, Nat.factorial_one, Nat.cast_one, one_mul]
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hG_half,
        div_mul_cancel_right₀ hG_neg.ne]
      norm_num
    have hu_tail : ∀ k : ℕ, u (k + 2) ≤ 0 := fun k ↦ by
      have hk_pos : 0 < Real.Gamma (-1 / 2 + ((k + 2 : ℕ) : ℝ)) :=
        Real.Gamma_pos_of_pos (by push_cast; linarith)
      exact div_nonpos_of_nonpos_of_nonneg hG_neg.le (by positivity)
    rw [← hhasR.tsum_eq, ← hhasR.summable.sum_add_tsum_nat_add 2, Finset.sum_range_succ,
      Finset.sum_range_one, hu0, hu1]
    linarith [(tsum_nonpos hu_tail : ∑' k : ℕ, u (k + 2) ≤ 0)]
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp
      ((Complex.differentiable_besselJNormalized νc).continuous.comp
        (continuous_neg.comp Complex.continuous_ofReal))
  obtain ⟨t, ht_mem, ht0⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 4) hf_cont.continuousOn
      (Set.mem_Icc.mpr ⟨hf4.le, hf0 ▸ zero_le_one⟩)
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h0 ↦ by rw [← h0, hf0] at ht0; norm_num at ht0
  have hF_zero : Complex.besselJNormalized ((-3 / 2 : ℝ) : ℂ) (4 * (-((t / 4 : ℝ) : ℂ))) = 0 := by
    apply Complex.ext
    · rw [show (4 : ℂ) * (-((t / 4 : ℝ) : ℂ)) = -(t : ℂ) by push_cast; ring]
      exact ht0
    · rw [show (4 : ℂ) * (-((t / 4 : ℝ) : ℂ)) = ((-t : ℝ) : ℂ) by push_cast; ring]
      exact Complex.besselJNormalized_ofReal_im (-3 / 2) (-t)
  refine ⟨2 * (-((t / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ), ?_⟩
  rw [two_mul_sqrt_mem_besselPureImagZeros_iff neg_three_halves_add_one_add_nat_ne_zero]
  exact ⟨by simp, by simp [ht_pos], hF_zero⟩

/-- Multiplicity-weighted purely imaginary zero count witness at $\nu = -3 / 2$:
`1 ≤ besselPureImagZeroCount (-3 / 2)`. -/
theorem one_le_besselPureImagZeroCount_neg_three_halves :
    1 ≤ besselPureImagZeroCount (-3 / 2) := by
  obtain ⟨w, hw⟩ := besselPureImagZeros_neg_three_halves_nonempty
  rw [besselPureImagZeroCount_eq_normalized neg_three_halves_add_one_add_nat_ne_zero]
  have hdiff : Differentiable ℂ
      (fun z : ℂ ↦ Complex.besselJNormalized ((-3 / 2 : ℝ) : ℂ) (z ^ 2)) :=
    (Complex.differentiable_besselJNormalized _).comp (differentiable_id.pow 2)
  have hw0 : w ≠ 0 := fun h0 ↦ by have him := hw.2.1; subst h0; exact him rfl
  have hF0 : Complex.besselJNormalized ((-3 / 2 : ℝ) : ℂ) (w ^ 2) = 0 :=
    (cpow_mul_besselJ_eq_zero_iff neg_three_halves_add_one_add_nat_ne_zero hw0).mp hw.2.2
  exact one_le_zeroCountWithMultiplicity_of_mem hw (hdiff.analyticAt w) hF0

/-- Nonemptiness witness at negative order $\nu = -3 / 2$ ($\alpha = -1 / 2$) and $q = 1 / 2$:
`qBessel2PureImagZeros (-3 / 2) (1 / 2)` is nonempty, proved via intermediate-value sign change of
${}_0\phi_1(-; (1 / 2)^{-1 / 2}; 1 / 2, y)$ on $[0, 1]$. -/
theorem qBessel2PureImagZeros_neg_three_halves_nonempty :
    (qBessel2PureImagZeros (-3 / 2) (1 / 2)).Nonempty := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hhalfC : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  let b : ℝ := (1 / 2 : ℝ) ^ (-1 / 2 : ℝ)
  have hb_eq_sqrt2 : b = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [b]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hq0.le,
      ← Real.inv_rpow hq0.le]
    norm_num
  have hb1 : 1 < b := hb_eq_sqrt2 ▸ Real.one_lt_rpow (by norm_num) (by norm_num)
  have hb2 : b < 2 := by
    rw [hb_eq_sqrt2]
    simpa using (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hbC : (b : ℂ) = (1 / 2 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) := by
    dsimp only [b]
    rw [← hhalfC, Complex.ofReal_cpow hq0.le]
  have hb_poleC : ∀ k : ℕ, (b : ℂ) * (1 / 2 : ℂ) ^ k ≠ 1 := fun k ↦ by
    rw [hbC, ← hhalfC]
    exact cpow_mul_pow_ne_one_of_re_add_ne_zero hq0 hq1
      (fun m h ↦ by
        simp only [Complex.ofReal_re] at h
        have hm := neg_three_halves_add_one_add_nat_ne_zero m
        exact hm (by linarith)) k
  have hb_poleR : ∀ (j : Fin 1) (k : ℕ), (![b] : Fin 1 → ℝ) j * (1 / 2 : ℝ) ^ k ≠ 1 :=
    fun j k hk ↦ by
      fin_cases j
      exact hb_poleC k (by simpa [Complex.ofRealHom] using congrArg ((↑) : ℝ → ℂ) hk)
  let g : ℝ → ℝ := fun y ↦ (phi01 (b : ℂ) (1 / 2 : ℂ) (y : ℂ)).re
  have hg0 : g 0 = 1 := by
    have h0 : phi01 (b : ℂ) (1 / 2 : ℂ) 0 = 1 := by
      rw [phi01_eq_tsum, tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp
    dsimp only [g]; rw [Complex.ofReal_zero, h0, Complex.one_re]
  have hmap : ∀ (a : ℝ) (k : ℕ),
      TauCeti.qPochhammer (a : ℂ) ((1 / 2 : ℝ) : ℂ) k =
        ((TauCeti.qPochhammer a (1 / 2) k : ℝ) : ℂ) := fun a k ↦ by
    simpa [Complex.ofRealHom] using (TauCeti.map_qPochhammer Complex.ofRealHom a (1 / 2) k).symm
  have hg1 : g 1 < 0 := by
    let v : ℕ → ℝ := fun k ↦
      (1 / 2 : ℝ) ^ (k * (k - 1)) /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer b (1 / 2) k)
    have hsum_v : Summable v := by
      refine (summable_norm_basicHypergeomTerm_of_le (r := 0) (s := 1) (by omega) ![]
        (b := ![b]) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) hb_poleR 1).of_norm.congr fun k ↦ ?_
      rw [basicHypergeomTerm_def, Fin.prod_univ_zero, Fin.prod_univ_one]
      have hcho : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have hexp : ((1 : ℤ) + (1 : ℕ) - (0 : ℕ)) = (2 : ℤ) := rfl
      have hsq : ((-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2) ^ (2 : ℤ) =
          (1 / 2 : ℝ) ^ (k * (k - 1)) := by
        rw [zpow_two, mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_mul, ← pow_add, ← two_mul, hcho]
      simp only [v, hexp, Matrix.cons_val_zero]; rw [hsq]; ring
    have hg1_eq : g 1 = ∑' k : ℕ, v k := by
      have hphi : phi01 (b : ℂ) (1 / 2 : ℂ) (1 : ℂ) = ((∑' k : ℕ, v k : ℝ) : ℂ) := by
        rw [phi01_eq_tsum, Complex.ofReal_tsum v]
        refine tsum_congr fun k ↦ ?_
        simp only [v, one_pow, mul_one]
        rw [← hhalfC, hmap b k, hmap (1 / 2) k]
        push_cast; rfl
      dsimp only [g]; rw [Complex.ofReal_one, hphi, Complex.ofReal_re]
    have hv0 : v 0 = 1 := by simp [v]
    have hv1 : v 1 = 2 / (1 - b) := by
      simp only [v, tsub_self, mul_zero, pow_zero, TauCeti.qPochhammer_one]
      field_simp [show 1 - b ≠ 0 by linarith]
      ring
    have hpoch_neg : ∀ k : ℕ, 1 ≤ k → TauCeti.qPochhammer b (1 / 2) k < 0 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => simp only [add_zero, TauCeti.qPochhammer_one]; linarith
      | succ m ih =>
        rw [← add_assoc, TauCeti.qPochhammer_succ]
        have hlt : b * (1 / 2 : ℝ) ^ (1 + m) < 1 := by
          have hpow : (1 / 2 : ℝ) ^ (1 + m) ≤ 1 / 2 := by
            simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
              (by omega : 1 ≤ 1 + m)
          nlinarith
        exact mul_neg_of_neg_of_pos (ih (by omega)) (sub_pos.mpr hlt)
    have hv_tail : ∀ k : ℕ, v (k + 2) ≤ 0 := fun k ↦ by
      have hq_pos : (0 : ℝ) < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (k + 2) :=
        TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (k + 2)
      have hb_neg : TauCeti.qPochhammer b (1 / 2) (k + 2) < 0 := hpoch_neg (k + 2) (by omega)
      exact div_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0.le _)
        (mul_neg_of_pos_of_neg hq_pos hb_neg).le
    have h1_lt : 1 + 2 / (1 - b) < 0 := by
      have heq : 1 + 2 / (1 - b) = (3 - b) / (1 - b) := by
        field_simp [show 1 - b ≠ 0 by linarith]; ring
      rw [heq]
      exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [hg1_eq, ← hsum_v.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
      hv0, hv1]
    linarith [(tsum_nonpos hv_tail : ∑' k : ℕ, v (k + 2) ≤ 0)]
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp
      ((differentiable_phi01 (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
        (fun k ↦ by simpa using hb_poleC k)).continuous.comp Complex.continuous_ofReal)
  obtain ⟨y, hy_mem, hy0⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn
      (Set.mem_Icc.mpr ⟨hg1.le, hg0 ▸ zero_le_one⟩)
  have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 fun h0 ↦ by rw [← h0, hg0] at hy0; norm_num at hy0
  have him_y : (phi01 (b : ℂ) (1 / 2 : ℂ) (y : ℂ)).im = 0 := by
    have hsum_y : phi01 (b : ℂ) (1 / 2 : ℂ) (y : ℂ) = ((phi01 b (1 / 2) y : ℝ) : ℂ) := by
      rw [phi01_eq_tsum, phi01_eq_tsum, Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [← hhalfC, hmap b k, hmap (1 / 2) k]
      push_cast; rfl
    rw [hsum_y, Complex.ofReal_im]
  have hphi_zero : phi01 (b : ℂ) (1 / 2 : ℂ) (y : ℂ) = 0 := Complex.ext hy0 him_y
  let z : ℂ := -(((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * 4 * y : ℝ) : ℂ)
  have hz_arg :
      -(((1 / 2 : ℝ) : ℂ) ^ ((-3 / 2 : ℝ) + 1 : ℂ)) * (1 - ((1 / 2 : ℝ) : ℂ)) ^ 2 * z =
        (y : ℂ) := by
    have hpow : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hq0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
    rw [show ((-3 / 2 : ℝ) + 1 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hq0.le (-1 / 2 : ℝ)]
    dsimp only [z]
    calc -(((1 / 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ)) ^ 2 *
          -(((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * 4 * y : ℝ) : ℂ)
        = ((((1 / 2 : ℝ) ^ (-1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            (4 * (1 - ((1 / 2 : ℝ) : ℂ)) ^ 2) * (y : ℂ) := by push_cast; ring
      _ = (y : ℂ) := by rw [hpow]; norm_num
  refine ⟨2 * z ^ (1 / 2 : ℂ), ?_⟩
  rw [two_mul_sqrt_mem_qBessel2PureImagZeros_iff hq0 hq1
    neg_three_halves_add_one_add_nat_ne_zero z]
  refine ⟨by simp [z], ?_, ?_⟩
  · dsimp only [z]; rw [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]; positivity
  · rw [show (((-3 / 2 : ℝ) : ℂ) + 1) = ((-3 / 2 : ℝ) + 1 : ℂ) by push_cast; rfl,
      hz_arg, hhalfC,
      show ((-3 / 2 : ℝ) + 1 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; norm_num, ← hbC]
    exact hphi_zero

/-- Multiplicity-weighted purely imaginary zero count witness at $\nu = -3 / 2$ and $q = 1 / 2$:
`1 ≤ qBessel2PureImagZeroCount (-3 / 2) (1 / 2)`. -/
theorem one_le_qBessel2PureImagZeroCount_neg_three_halves :
    1 ≤ qBessel2PureImagZeroCount (-3 / 2) (1 / 2) := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨w, hw⟩ := qBessel2PureImagZeros_neg_three_halves_nonempty
  rw [qBessel2PureImagZeroCount_eq_entire hq0 hq1 neg_three_halves_add_one_add_nat_ne_zero]
  have hqc : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by norm_num
  have hνc : ∀ k : ℕ, ((1 / 2 : ℝ) : ℂ) ^ (((-3 / 2 : ℝ) : ℂ) + 1) *
      ((1 / 2 : ℝ) : ℂ) ^ k ≠ 1 :=
    cpow_mul_pow_ne_one_of_re_add_ne_zero hq0 hq1
      (by simpa using neg_three_halves_add_one_add_nat_ne_zero)
  have hdiff : Differentiable ℂ
      (fun z : ℂ ↦ qBessel2Entire ((-3 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
        (z * ((1 - (1 / 2 : ℝ) : ℝ) : ℂ))) :=
    (differentiable_qBessel2Entire _ hqc hνc).comp (differentiable_id.mul_const _)
  have hw0 : w ≠ 0 := fun h0 ↦ by have him := hw.2.1; subst h0; exact him rfl
  have hE0 : qBessel2Entire ((-3 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
      (w * ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)) = 0 := by
    have hfac := cpow_mul_complexQBessel2_eq_qBessel2Entire (ν := -3 / 2) hq1 hw0
    rw [hw.2.2] at hfac
    have hc_ne : (((1 - (1 / 2 : ℝ)) / 2 : ℝ) : ℂ) ^ ((-3 / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    exact (mul_eq_zero.mp hfac.symm).resolve_left hc_ne
  exact one_le_zeroCountWithMultiplicity_of_mem hw (hdiff.analyticAt w) hE0

end PositiveOrderAndWitnesses

end PaperLib.QCalculus
