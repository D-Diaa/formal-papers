/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState

/-!
# Numerical Radius and Euclidean Operator Radius on Hilbert `C*`-Modules

This module develops the numerical radius `w(T)`, the Euclidean operator norm `‖(T, S)‖_e`, the
Euclidean operator radius `w_e(T, S)`, and the Cartesian decomposition `T = Re(T) + i Im(T)` for
adjointable endomorphisms `T, S : CStarModule.AdjointableEnd A E` on a Hilbert `C*`-module `E`
over a complex `C*`-algebra `A`, relative to the state space `TauCeti.stateSpace A`.

## Main declarations

* `CStarModule.AdjointableEnd.numericalRadius`: the numerical radius
  `w(T) = sup { ‖φ ⟪x, T x⟫_A‖ | x : E, φ ∈ TauCeti.stateSpace A, φ ⟪x, x⟫_A = 1 }`.
* `CStarModule.AdjointableEnd.euclideanOperatorNorm`: the Euclidean operator norm
  `√‖star T * T + star S * S‖`, together with its state-vector supremum characterization
  `CStarModule.AdjointableEnd.euclideanOperatorNorm_eq_sSup`.
* `CStarModule.AdjointableEnd.euclideanOperatorRadius`: the Euclidean operator radius
  `w_e(T, S) = sup { √(‖φ ⟪x, T x⟫_A‖ ^ 2 + ‖φ ⟪x, S x⟫_A‖ ^ 2) | φ ⟪x, x⟫_A = 1 }`.
* `CStarModule.AdjointableEnd.realPartOp`, `CStarModule.AdjointableEnd.imagPartOp`: the self-adjoint
  Cartesian components `(T + star T) / 2` and `(T - star T) / (2 i)`.
* `CStarModule.AdjointableEnd.numericalRadius_eq_norm_of_isSelfAdjoint`: equality `w(T) = ‖T‖` for
  self-adjoint adjointable operators.
* `CStarModule.AdjointableEnd.numericalRadius_sq_le`: the power inequality `w(T ^ 2) ≤ w(T) ^ 2`.

## Source correspondence

* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, Cambridge Univ. Press
  (1995), Chapter 1 (`sec:hcm-numerical-radius`).
* M. Mehrazin, M. Amyari, and M. Erfanian Omidvar, *A new type of numerical radius of operators
  on Hilbert C*-module*, Rend. Circ. Mat. Palermo (2) (2018), 1–9 (`def:hcm-numerical-radius`).
* S. Fakri Moghaddam and A. Kamel Mirmostafaee, *Numerical radius inequalities for Hilbert
  C*-modules*, Math. Bohem. 147 (2022), no. 4, 547–566 (`thm:hcm-selfadjoint-radius`,
  `thm:hcm-power-inequality`).
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open TauCeti

namespace CStarModule.AdjointableEnd

section StateSesquilinear

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Non-unital state norm attainment for positive elements `0 ≤ a : A`. -/
private lemma exists_mem_stateSpace_apply_eq_norm_of_nonneg [Nontrivial A]
    {a : A} (ha : 0 ≤ a) :
    ∃ φ ∈ stateSpace A, φ a = (‖a‖ : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain ⟨φ, hφ⟩ := stateSpace_nonempty_of_nonUnital (A := A)
    exact ⟨φ, hφ, by simp⟩
  · let s : A := CFC.sqrt a
    have hs_mul : star s * s = a := by
      rw [(CFC.sqrt_nonneg a).star_eq, CFC.sqrt_mul_sqrt_self a ha]
    have hs0 : s ≠ 0 := fun h0 ↦ ha0 (by rw [← hs_mul, h0, mul_zero])
    obtain ⟨φ, hφ, hval⟩ := exists_mem_stateSpace_star_mul_self hs0
    have hnorm_a : ‖a‖ = ‖s‖ ^ 2 := by
      rw [← hs_mul, CStarRing.norm_star_mul_self, sq]
    rw [hs_mul] at hval
    exact ⟨φ, hφ, by rw [hval, hnorm_a, Complex.ofReal_pow]⟩

omit [PartialOrder A] [StarOrderedRing A] in
private lemma state_apply_real_smul (φ : WeakDual ℂ A) (r : ℝ) (a : A) :
    φ (r • a) = (r : ℂ) * φ a := by
  rw [← Complex.coe_smul, map_smul, smul_eq_mul]

omit [StarOrderedRing A] in
private lemma inner_complex_real_smul_both (t : ℝ) (x y : E) :
    ⟪((t : ℝ) : ℂ) • x, ((t : ℝ) : ℂ) • y⟫_A = (t ^ 2 : ℝ) • ⟪x, y⟫_A := by
  rw [inner_smul_left_complex, inner_smul_right_complex, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Complex.coe_smul]

/-- A state `φ ∈ TauCeti.stateSpace A` maps self-adjoint elements of `A` to real numbers. -/
lemma state_apply_im_eq_zero_of_isSelfAdjoint {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A)
    {a : A} (ha : IsSelfAdjoint a) : (φ a).im = 0 := by
  obtain ⟨ω, -, rfl⟩ := mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  have hstar : ω (star a) = star (ω a) := map_star ω a
  rw [ha.star_eq] at hstar
  exact Complex.conj_eq_iff_im.mp hstar.symm

/-- A state `φ ∈ TauCeti.stateSpace A` satisfies `φ (star a) = star (φ a)`. -/
lemma state_apply_star {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (a : A) :
    φ (star a) = star (φ a) := by
  obtain ⟨ω, -, rfl⟩ := mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  exact map_star ω a

omit [StarOrderedRing A] in
/-- For `x : E` and `φ ∈ TauCeti.stateSpace A`, `φ ⟪x, x⟫_A` is real and nonnegative. -/
lemma state_inner_self_re_nonneg {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x : E) :
    0 ≤ (φ ⟪x, x⟫_A).re :=
  (Complex.nonneg_iff.mp (map_nonneg_of_mem_stateSpace hφ inner_self_nonneg)).1

/-- For `x : E` and `φ ∈ TauCeti.stateSpace A`, `(φ ⟪x, x⟫_A).im = 0`. -/
lemma state_inner_self_im {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x : E) :
    (φ ⟪x, x⟫_A).im = 0 :=
  state_apply_im_eq_zero_of_isSelfAdjoint hφ isSelfAdjoint_inner_self

/-- State-inner-product identity `φ ⟪x, x⟫_A = ((φ ⟪x, x⟫_A).re : ℂ)`. -/
lemma state_inner_self_eq_ofReal {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x : E) :
    φ ⟪x, x⟫_A = ((φ ⟪x, x⟫_A).re : ℂ) :=
  Complex.ext rfl (state_inner_self_im hφ x)

omit [StarOrderedRing A] in
/-- State inner product upper bound `(φ ⟪x, x⟫_A).re ≤ ‖x‖ ^ 2`. -/
lemma state_inner_self_re_le_norm_sq {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x : E) :
    (φ ⟪x, x⟫_A).re ≤ ‖x‖ ^ 2 := by
  have h1 : (φ ⟪x, x⟫_A).re ≤ ‖φ ⟪x, x⟫_A‖ := Complex.re_le_norm _
  have h2 : ‖φ ⟪x, x⟫_A‖ ≤ ‖⟪x, x⟫_A‖ := norm_apply_le_of_mem_stateSpace hφ _
  rw [← norm_sq_eq A] at h2
  exact h1.trans h2

/-- Hermitian symmetry `φ ⟪y, x⟫_A = star (φ ⟪x, y⟫_A)` for a state `φ`. -/
lemma state_inner_symm {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x y : E) :
    φ ⟪y, x⟫_A = star (φ ⟪x, y⟫_A) := by
  rw [← star_inner (A := A) x y, state_apply_star hφ]

/-- Expansion of `φ ⟪c • x + y, c • x + y⟫_A` for `c : ℂ`. -/
lemma state_inner_smul_add_self_re {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A)
    (c : ℂ) (x y : E) :
    (φ ⟪c • x + y, c • x + y⟫_A).re =
      ‖c‖ ^ 2 * (φ ⟪x, x⟫_A).re + 2 * (c * φ ⟪y, x⟫_A).re + (φ ⟪y, y⟫_A).re := by
  have hexp : ⟪c • x + y, c • x + y⟫_A =
      (star c * c) • ⟪x, x⟫_A + star c • ⟪x, y⟫_A + c • ⟪y, x⟫_A + ⟪y, y⟫_A := by
    simp only [inner_add_left, inner_add_right, inner_smul_left_complex, inner_smul_right_complex,
      smul_add, smul_smul, mul_comm c (star c)]
    abel_nf
  have hmap : φ ⟪c • x + y, c • x + y⟫_A =
      (star c * c) * φ ⟪x, x⟫_A + star c * φ ⟪x, y⟫_A + c * φ ⟪y, x⟫_A + φ ⟪y, y⟫_A := by
    rw [hexp]
    simp [map_add, map_smul, smul_eq_mul]
  have hconj : (star c * φ ⟪x, y⟫_A).re = (c * φ ⟪y, x⟫_A).re := by
    rw [state_inner_symm hφ y x, ← star_mul, mul_comm (φ ⟪y, x⟫_A) c, Complex.star_def,
      Complex.conj_re]
  have hsc : (star c * c : ℂ) = (‖c‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hmap, Complex.add_re, Complex.add_re, Complex.add_re, hconj, hsc, Complex.re_ofReal_mul]
  ring

/-- Cauchy-Schwarz inequality `‖φ ⟪x, y⟫_A‖ ^ 2 ≤ (φ ⟪x, x⟫_A).re * (φ ⟪y, y⟫_A).re` for any state
`φ ∈ TauCeti.stateSpace A`. -/
theorem norm_state_inner_sq_le {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x y : E) :
    ‖φ ⟪x, y⟫_A‖ ^ 2 ≤ (φ ⟪x, x⟫_A).re * (φ ⟪y, y⟫_A).re := by
  set a := (φ ⟪x, x⟫_A).re
  set b := (φ ⟪y, y⟫_A).re
  set z := φ ⟪y, x⟫_A
  have hnorm : ‖φ ⟪x, y⟫_A‖ = ‖z‖ := by
    change ‖φ ⟪x, y⟫_A‖ = ‖φ ⟪y, x⟫_A‖
    rw [state_inner_symm hφ x y, norm_star]
  rw [hnorm]
  have ha : 0 ≤ a := state_inner_self_re_nonneg hφ x
  have hquad : ∀ c : ℂ, 0 ≤ ‖c‖ ^ 2 * a + 2 * (c * z).re + b := fun c ↦ by
    rw [← state_inner_smul_add_self_re hφ c x y]
    exact state_inner_self_re_nonneg hφ (c • x + y)
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · by_contra! hlt
    have hz0 : z ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hlt
      have hb : 0 ≤ b := state_inner_self_re_nonneg hφ y
      nlinarith
    let c : ℂ := ((-((b + 1) / (2 * ‖z‖ ^ 2)) : ℝ) : ℂ) * star z
    have hcz : (c * z).re = -((b + 1) / 2) := by
      have hzz : starRingEnd ℂ z * z = (‖z‖ ^ 2 : ℝ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      have hmul : c * z = ((-((b + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [c]
        rw [mul_assoc, hzz, ← Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_re]
      have hznz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0)
      field_simp [hznz]
    have h0 := hquad c
    rw [← ha0, mul_zero, zero_add, hcz] at h0
    linarith
  · let c : ℂ := ((-a⁻¹ : ℝ) : ℂ) * star z
    have hzz : starRingEnd ℂ z * z = (‖z‖ ^ 2 : ℝ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
    have hcnorm : ‖c‖ ^ 2 = a⁻¹ ^ 2 * ‖z‖ ^ 2 := by
      have h1 : ‖c‖ = |(-a⁻¹ : ℝ)| * ‖z‖ := by
        dsimp [c]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
      rw [h1, mul_pow, sq_abs, neg_sq]
    have hcz : (c * z).re = -a⁻¹ * ‖z‖ ^ 2 := by
      have hmul : c * z = ((-a⁻¹ * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        calc
          c * z = ((-a⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ z * z) := by
                dsimp [c]; rw [mul_assoc]
          _ = ((-a⁻¹ : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
          _ = ((-a⁻¹ * ‖z‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_re]
    have h0 := hquad c
    rw [hcnorm, hcz] at h0
    have hmul_a : 0 ≤ a * (a⁻¹ ^ 2 * ‖z‖ ^ 2 * a + 2 * (-a⁻¹ * ‖z‖ ^ 2) + b) :=
      mul_nonneg hapos.le h0
    have hne : a ≠ 0 := hapos.ne'
    have hsimp : a * (a⁻¹ ^ 2 * ‖z‖ ^ 2 * a + 2 * (-a⁻¹ * ‖z‖ ^ 2) + b) = a * b - ‖z‖ ^ 2 := by
      field_simp [hne]
      ring
    linarith

omit [StarOrderedRing A] in
/-- Real parallelogram law for `x ↦ (φ ⟪x, x⟫_A).re`. -/
lemma state_inner_parallelogram (φ : WeakDual ℂ A) (x y : E) :
    (φ ⟪x + y, x + y⟫_A).re + (φ ⟪x - y, x - y⟫_A).re =
      2 * ((φ ⟪x, x⟫_A).re + (φ ⟪y, y⟫_A).re) := by
  have h1 : ⟪x + y, x + y⟫_A + ⟪x - y, x - y⟫_A = (2 : ℝ) • (⟪x, x⟫_A + ⟪y, y⟫_A) := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [two_smul]
    abel
  have h2 : φ ⟪x + y, x + y⟫_A + φ ⟪x - y, x - y⟫_A =
      (2 : ℝ) • (φ ⟪x, x⟫_A + φ ⟪y, y⟫_A) := by
    rw [← map_add, h1, state_apply_real_smul, map_add, Complex.real_smul]
  have hre := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hre
  linarith

omit [StarOrderedRing A] in
/-- Four-term complex polarization identity for `(x, y) ↦ φ ⟪y, T x⟫_A`. -/
lemma state_inner_polarization (T : AdjointableEnd A E) (φ : WeakDual ℂ A) (x y : E) :
    (4 : ℂ) * φ ⟪y, T x⟫_A =
      φ ⟪x + y, T (x + y)⟫_A - φ ⟪x - y, T (x - y)⟫_A +
        Complex.I * φ ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_A -
        Complex.I * φ ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_A := by
  have h1 : ⟪x + y, T (x + y)⟫_A - ⟪x - y, T (x - y)⟫_A =
      (2 : ℂ) • ⟪x, T y⟫_A + (2 : ℂ) • ⟪y, T x⟫_A := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    module
  have h2 : ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_A -
      ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_A =
      (2 * Complex.I) • ⟪x, T y⟫_A - (2 * Complex.I) • ⟪y, T x⟫_A := by
    have hplus : ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_A =
        ⟪x, T x⟫_A + Complex.I • ⟪x, T y⟫_A - Complex.I • ⟪y, T x⟫_A + ⟪y, T y⟫_A := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left_complex,
        inner_smul_right_complex, smul_add, smul_smul, Complex.star_def, Complex.conj_I]
      have hI : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_mul_I
      rw [hI, one_smul]
      module
    have hminus : ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_A =
        ⟪x, T x⟫_A - Complex.I • ⟪x, T y⟫_A + Complex.I • ⟪y, T x⟫_A + ⟪y, T y⟫_A := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left_complex,
        inner_smul_right_complex, smul_sub, smul_smul, Complex.star_def, Complex.conj_I]
      have hI : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_mul_I
      rw [hI, one_smul]
      module
    rw [hplus, hminus]
    module
  have hm1 : φ ⟪x + y, T (x + y)⟫_A - φ ⟪x - y, T (x - y)⟫_A =
      2 * φ ⟪x, T y⟫_A + 2 * φ ⟪y, T x⟫_A := by
    rw [← map_sub, h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hm2 : φ ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_A -
      φ ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_A =
      2 * Complex.I * φ ⟪x, T y⟫_A - 2 * Complex.I * φ ⟪y, T x⟫_A := by
    rw [← map_sub, h2, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    (4 : ℂ) * φ ⟪y, T x⟫_A
      = (2 * φ ⟪x, T y⟫_A + 2 * φ ⟪y, T x⟫_A) +
          Complex.I * (2 * Complex.I * φ ⟪x, T y⟫_A - 2 * Complex.I * φ ⟪y, T x⟫_A) := by
          linear_combination -(2 * φ ⟪x, T y⟫_A - 2 * φ ⟪y, T x⟫_A) * Complex.I_sq
    _ = (φ ⟪x + y, T (x + y)⟫_A - φ ⟪x - y, T (x - y)⟫_A) +
          Complex.I * (φ ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_A -
            φ ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_A) := by
          rw [hm1, hm2]
    _ = φ ⟪x + y, T (x + y)⟫_A - φ ⟪x - y, T (x - y)⟫_A +
          Complex.I * φ ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_A -
          Complex.I * φ ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_A := by ring

/-- Operator norm bound on state inner products:
`(φ ⟪T x, T x⟫_A).re ≤ ‖T‖ ^ 2 * (φ ⟪x, x⟫_A).re`. -/
lemma state_inner_map_self_re_le [CompleteSpace E] (T : AdjointableEnd A E)
    {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x : E) :
    (φ ⟪T x, T x⟫_A).re ≤ ‖T‖ ^ 2 * (φ ⟪x, x⟫_A).re := by
  have hpos : 0 ≤ φ (‖T‖ ^ 2 • ⟪x, x⟫_A - ⟪T x, T x⟫_A) :=
    map_nonneg_of_mem_stateSpace hφ (sub_nonneg.mpr (T.inner_map_self_le x))
  have hre := (Complex.nonneg_iff.mp hpos).1
  rw [map_sub, state_apply_real_smul, Complex.sub_re, Complex.re_ofReal_mul] at hre
  linarith

end StateSesquilinear

/-! ### Numerical Radius on `AdjointableEnd A E` -/

section NumericalRadius

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The numerical radius `w(T)` of an adjointable endomorphism `T : AdjointableEnd A E`,
defined as `sup { ‖φ ⟪x, T x⟫_A‖ | x : E, φ ∈ TauCeti.stateSpace A, φ ⟪x, x⟫_A = 1 }`. -/
@[expose] noncomputable def numericalRadius (T : AdjointableEnd A E) : ℝ :=
  sSup {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
    φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧ r = ‖φ ⟪x, T x⟫_A‖}

lemma numericalRadius_def (T : AdjointableEnd A E) :
    numericalRadius T = sSup {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
      φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧ r = ‖φ ⟪x, T x⟫_A‖} := rfl

/-- The numerical radius is always nonnegative. -/
lemma numericalRadius_nonneg (T : AdjointableEnd A E) : 0 ≤ numericalRadius T := by
  rw [numericalRadius_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, φ, -, -, rfl⟩
  exact norm_nonneg _

/-- The numerical radius of the zero operator is `0`. -/
@[simp, grind =] lemma numericalRadius_zero : numericalRadius (0 : AdjointableEnd A E) = 0 := by
  apply le_antisymm _ (numericalRadius_nonneg _)
  rw [numericalRadius_def]
  refine Real.sSup_le ?_ le_rfl
  rintro r ⟨x, φ, -, -, rfl⟩
  simp

section Complete

variable [StarOrderedRing A] [CompleteSpace E]

/-- The set defining `numericalRadius T` is bounded above by `‖T‖`. -/
lemma bddAbove_numericalRadius_set (T : AdjointableEnd A E) :
    BddAbove {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
      φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧ r = ‖φ ⟪x, T x⟫_A‖} := by
  refine ⟨‖T‖, ?_⟩
  rintro r ⟨x, φ, hφ, hx, rfl⟩
  have hsq : ‖φ ⟪x, T x⟫_A‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    calc ‖φ ⟪x, T x⟫_A‖ ^ 2
        ≤ (φ ⟪x, x⟫_A).re * (φ ⟪T x, T x⟫_A).re := norm_state_inner_sq_le hφ x (T x)
      _ = (φ ⟪T x, T x⟫_A).re := by rw [hx, one_mul]
      _ ≤ ‖T‖ ^ 2 * (φ ⟪x, x⟫_A).re := state_inner_map_self_re_le T hφ x
      _ = ‖T‖ ^ 2 := by rw [hx, mul_one]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- `numericalRadius T ≤ ‖T‖` for every adjointable endomorphism `T`. -/
theorem numericalRadius_le_norm (T : AdjointableEnd A E) : numericalRadius T ≤ ‖T‖ := by
  rw [numericalRadius_def]
  refine Real.sSup_le ?_ (norm_nonneg _)
  rintro r ⟨x, φ, hφ, hx, rfl⟩
  have hsq : ‖φ ⟪x, T x⟫_A‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    calc ‖φ ⟪x, T x⟫_A‖ ^ 2
        ≤ (φ ⟪x, x⟫_A).re * (φ ⟪T x, T x⟫_A).re := norm_state_inner_sq_le hφ x (T x)
      _ = (φ ⟪T x, T x⟫_A).re := by rw [hx, one_mul]
      _ ≤ ‖T‖ ^ 2 * (φ ⟪x, x⟫_A).re := state_inner_map_self_re_le T hφ x
      _ = ‖T‖ ^ 2 := by rw [hx, mul_one]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Unit-state evaluation bound `‖φ ⟪x, T x⟫_A‖ ≤ numericalRadius T` when `(φ ⟪x, x⟫_A).re = 1`. -/
lemma norm_state_inner_le_numericalRadius_of_one (T : AdjointableEnd A E)
    {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) {x : E} (hx : (φ ⟪x, x⟫_A).re = 1) :
    ‖φ ⟪x, T x⟫_A‖ ≤ numericalRadius T :=
  le_csSup (bddAbove_numericalRadius_set T) ⟨x, φ, hφ, hx, rfl⟩

/-- Homogeneity bound `‖φ ⟪x, T x⟫_A‖ ≤ numericalRadius T * (φ ⟪x, x⟫_A).re` for all `x : E`
and `φ ∈ TauCeti.stateSpace A`. -/
theorem norm_state_inner_le_numericalRadius (T : AdjointableEnd A E)
    {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x : E) :
    ‖φ ⟪x, T x⟫_A‖ ≤ numericalRadius T * (φ ⟪x, x⟫_A).re := by
  set r := (φ ⟪x, x⟫_A).re
  have hr : 0 ≤ r := state_inner_self_re_nonneg hφ x
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · have hsq : ‖φ ⟪x, T x⟫_A‖ ^ 2 ≤ 0 := by
      calc ‖φ ⟪x, T x⟫_A‖ ^ 2
          ≤ r * (φ ⟪T x, T x⟫_A).re := norm_state_inner_sq_le hφ x (T x)
        _ = 0 := by rw [← hr0, zero_mul]
    have h0 : ‖φ ⟪x, T x⟫_A‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (φ ⟪x, T x⟫_A)]) (norm_nonneg _)
    rw [h0, ← hr0, mul_zero]
  · set s := Real.sqrt r
    have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
    set y : E := ((s⁻¹ : ℝ) : ℂ) • x
    have hy : (φ ⟪y, y⟫_A).re = 1 := by
      rw [show y = ((s⁻¹ : ℝ) : ℂ) • x from rfl, inner_complex_real_smul_both,
        state_apply_real_smul, Complex.re_ofReal_mul]
      change s⁻¹ ^ 2 * r = 1
      rw [inv_pow, Real.sq_sqrt hr, inv_mul_cancel₀ hrpos.ne']
    have hstep := norm_state_inner_le_numericalRadius_of_one T hφ hy
    have hval : ‖φ ⟪y, T y⟫_A‖ = r⁻¹ * ‖φ ⟪x, T x⟫_A‖ := by
      have h1 : ⟪y, T y⟫_A = (s⁻¹ ^ 2 : ℝ) • ⟪x, T x⟫_A := by
        rw [show y = ((s⁻¹ : ℝ) : ℂ) • x from rfl, map_smul, inner_complex_real_smul_both]
      rw [h1, state_apply_real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hr]
    rw [hval, inv_mul_le_iff₀ hrpos, mul_comm] at hstep
    exact hstep

/-- Complex scalar homogeneity `numericalRadius (c • T) = ‖c‖ * numericalRadius T`. -/
@[simp, grind =] lemma numericalRadius_smul (c : ℂ) (T : AdjointableEnd A E) :
    numericalRadius (c • T) = ‖c‖ * numericalRadius T := by
  apply le_antisymm
  · rw [numericalRadius_def]
    refine Real.sSup_le ?_ (mul_nonneg (norm_nonneg _) (numericalRadius_nonneg _))
    rintro r ⟨x, φ, hφ, hx, rfl⟩
    have h1 : ‖φ ⟪x, (c • T) x⟫_A‖ = ‖c‖ * ‖φ ⟪x, T x⟫_A‖ := by
      rw [AdjointableMap.smul_apply', inner_smul_right_complex, map_smul, norm_smul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (norm_state_inner_le_numericalRadius_of_one T hφ hx)
      (norm_nonneg _)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have h2 : numericalRadius T = numericalRadius (c⁻¹ • (c • T)) := by
        rw [inv_smul_smul₀ hc]
      have h3 : numericalRadius (c⁻¹ • (c • T)) ≤ ‖c‖⁻¹ * numericalRadius (c • T) := by
        rw [numericalRadius_def]
        refine Real.sSup_le ?_
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (numericalRadius_nonneg _))
        rintro r ⟨x, φ, hφ, hx, rfl⟩
        have h4 : ‖φ ⟪x, (c⁻¹ • (c • T)) x⟫_A‖ = ‖c‖⁻¹ * ‖φ ⟪x, (c • T) x⟫_A‖ := by
          rw [AdjointableMap.smul_apply', inner_smul_right_complex, map_smul, norm_smul, norm_inv]
        rw [h4]
        exact mul_le_mul_of_nonneg_left (norm_state_inner_le_numericalRadius_of_one (c • T) hφ hx)
          (inv_nonneg.mpr (norm_nonneg _))
      rw [← h2, le_inv_mul_iff₀ (norm_pos_iff.mpr hc)] at h3
      exact h3

/-- Adjoint invariance `numericalRadius (star T) = numericalRadius T`. -/
@[simp, grind =] lemma numericalRadius_star (T : AdjointableEnd A E) :
    numericalRadius (star T) = numericalRadius T := by
  have hle : ∀ S : AdjointableEnd A E, numericalRadius (star S) ≤ numericalRadius S := by
    intro S
    rw [numericalRadius_def]
    refine Real.sSup_le ?_ (numericalRadius_nonneg _)
    rintro r ⟨x, φ, hφ, hx, rfl⟩
    have h1 : ‖φ ⟪x, (star S) x⟫_A‖ = ‖φ ⟪x, S x⟫_A‖ := by
      rw [AdjointableMap.star_apply, ← S.inner_map_left, state_inner_symm hφ (S x) x, norm_star]
    rw [h1]
    exact norm_state_inner_le_numericalRadius_of_one S hφ hx
  exact le_antisymm (hle T) (by simpa using hle (star T))

/-- Triangle inequality `numericalRadius (T + S) ≤ numericalRadius T + numericalRadius S`. -/
lemma numericalRadius_add_le (T S : AdjointableEnd A E) :
    numericalRadius (T + S) ≤ numericalRadius T + numericalRadius S := by
  rw [numericalRadius_def]
  refine Real.sSup_le ?_ (add_nonneg (numericalRadius_nonneg _) (numericalRadius_nonneg _))
  rintro r ⟨x, φ, hφ, hx, rfl⟩
  have h1 : ‖φ ⟪x, (T + S) x⟫_A‖ ≤ ‖φ ⟪x, T x⟫_A‖ + ‖φ ⟪x, S x⟫_A‖ := by
    rw [AdjointableMap.add_apply, inner_add_right, map_add]
    exact norm_add_le _ _
  exact h1.trans (add_le_add (norm_state_inner_le_numericalRadius_of_one T hφ hx)
    (norm_state_inner_le_numericalRadius_of_one S hφ hx))

/-- Real polarization bound for a self-adjoint operator `T`:
`2 * ‖φ ⟪y, T x⟫_A‖ ≤ numericalRadius T * ((φ ⟪x, x⟫_A).re + (φ ⟪y, y⟫_A).re)`. -/
private lemma two_mul_norm_state_inner_le_of_isSelfAdjoint {T : AdjointableEnd A E}
    (hT : IsSelfAdjoint T) {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) (x y : E) :
    2 * ‖φ ⟪y, T x⟫_A‖ ≤ numericalRadius T * ((φ ⟪x, x⟫_A).re + (φ ⟪y, y⟫_A).re) := by
  have hre_bound : ∀ u v : E,
      4 * |(φ ⟪v, T u⟫_A).re| ≤ 2 * numericalRadius T * ((φ ⟪u, u⟫_A).re + (φ ⟪v, v⟫_A).re) := by
    intro u v
    have hsym : φ ⟪u, T v⟫_A = star (φ ⟪v, T u⟫_A) := by
      have hadj : ⟪u, T v⟫_A = ⟪T u, v⟫_A := by
        rw [T.inner_map_right, ← AdjointableMap.star_apply, hT.star_eq]
      rw [hadj, state_inner_symm hφ v (T u)]
    have hpol : φ ⟪u + v, T (u + v)⟫_A - φ ⟪u - v, T (u - v)⟫_A =
        ((4 * (φ ⟪v, T u⟫_A).re : ℝ) : ℂ) := by
      have h1 : ⟪u + v, T (u + v)⟫_A - ⟪u - v, T (u - v)⟫_A =
          (2 : ℂ) • ⟪u, T v⟫_A + (2 : ℂ) • ⟪v, T u⟫_A := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        module
      rw [← map_sub, h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hsym,
        ← mul_add, Complex.star_def, add_comm (starRingEnd ℂ _), Complex.add_conj]
      push_cast
      ring
    have h4 : 4 * |(φ ⟪v, T u⟫_A).re| =
        ‖φ ⟪u + v, T (u + v)⟫_A - φ ⟪u - v, T (u - v)⟫_A‖ := by
      rw [hpol, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [h4]
    calc
      ‖φ ⟪u + v, T (u + v)⟫_A - φ ⟪u - v, T (u - v)⟫_A‖
        ≤ ‖φ ⟪u + v, T (u + v)⟫_A‖ + ‖φ ⟪u - v, T (u - v)⟫_A‖ := norm_sub_le _ _
      _ ≤ numericalRadius T * (φ ⟪u + v, u + v⟫_A).re +
            numericalRadius T * (φ ⟪u - v, u - v⟫_A).re :=
          add_le_add (norm_state_inner_le_numericalRadius T hφ _)
            (norm_state_inner_le_numericalRadius T hφ _)
      _ = numericalRadius T * ((φ ⟪u + v, u + v⟫_A).re + (φ ⟪u - v, u - v⟫_A).re) := by ring
      _ = 2 * numericalRadius T * ((φ ⟪u, u⟫_A).re + (φ ⟪v, v⟫_A).re) := by
          rw [state_inner_parallelogram φ u v]; ring
  rcases eq_or_ne (φ ⟪y, T x⟫_A) 0 with hz | hnz
  · rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (numericalRadius_nonneg T)
      (add_nonneg (state_inner_self_re_nonneg hφ x) (state_inner_self_re_nonneg hφ y))
  · set z := φ ⟪y, T x⟫_A
    set θ : ℂ := z / (‖z‖ : ℂ)
    have hθnorm : ‖θ‖ = 1 := by
      dsimp [θ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hnz)]
    have hval : (φ ⟪θ • y, T x⟫_A).re = ‖z‖ := by
      rw [inner_smul_left_complex, map_smul, smul_eq_mul]
      have hmul : star θ * z = (‖z‖ : ℂ) := by
        rw [show θ = z / (‖z‖ : ℂ) from rfl, star_div₀, Complex.star_def, Complex.conj_ofReal,
          div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz))]
      rw [hmul, Complex.ofReal_re]
    have hyθ : (φ ⟪θ • y, θ • y⟫_A).re = (φ ⟪y, y⟫_A).re := by
      rw [inner_smul_left_complex, inner_smul_right_complex, smul_smul, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, hθnorm, one_pow, Complex.ofReal_one, one_smul]
    have h4 := hre_bound x (θ • y)
    rw [hval, abs_of_nonneg (norm_nonneg _), hyθ] at h4
    linarith

/-- For a self-adjoint operator `T : AdjointableEnd A E`, `numericalRadius T = ‖T‖`. -/
theorem numericalRadius_eq_norm_of_isSelfAdjoint {T : AdjointableEnd A E} (hT : IsSelfAdjoint T) :
    numericalRadius T = ‖T‖ := by
  apply le_antisymm (numericalRadius_le_norm T)
  refine AdjointableMap.opNorm_le_bound T (numericalRadius_nonneg T) fun x ↦ ?_
  have hsq : ‖T x‖ ^ 2 ≤ (numericalRadius T * ‖x‖) ^ 2 := by
    rw [norm_sq_eq A]
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · have h0 : ⟪T x, T x⟫_A = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      positivity
    · obtain ⟨φ, hφ, hφ_eq⟩ := exists_mem_stateSpace_apply_eq_norm_of_nonneg
        (inner_self_nonneg (A := A) (E := E) (x := T x))
      have hre_eq : (φ ⟪T x, T x⟫_A).re = ‖⟪T x, T x⟫_A‖ := by
        rw [hφ_eq, Complex.ofReal_re]
      rw [← hre_eq]
      set r := (φ ⟪T x, T x⟫_A).re
      have hr : 0 ≤ r := state_inner_self_re_nonneg hφ (T x)
      rcases eq_or_lt_of_le hr with hr0 | hrpos
      · rw [← hr0]; positivity
      · set s := Real.sqrt r
        have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
        set y : E := ((s⁻¹ : ℝ) : ℂ) • (T x)
        have hy1 : (φ ⟪y, y⟫_A).re = 1 := by
          rw [show y = ((s⁻¹ : ℝ) : ℂ) • (T x) from rfl, inner_complex_real_smul_both,
            state_apply_real_smul, Complex.re_ofReal_mul]
          change s⁻¹ ^ 2 * r = 1
          rw [inv_pow, Real.sq_sqrt hr, inv_mul_cancel₀ hrpos.ne']
        have hyTx : ‖φ ⟪y, T x⟫_A‖ = s := by
          have h1 : ⟪y, T x⟫_A = (s⁻¹ : ℝ) • ⟪T x, T x⟫_A := by
            rw [show y = ((s⁻¹ : ℝ) : ℂ) • (T x) from rfl, inner_smul_left_complex,
              Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]
          rw [h1, state_apply_real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hspos), state_inner_self_eq_ofReal hφ (T x),
            Complex.norm_real, Real.norm_of_nonneg hr]
          change s⁻¹ * r = s
          rw [← Real.sq_sqrt hr, sq, ← mul_assoc, inv_mul_cancel₀ hspos.ne', one_mul]
        have hxle : (φ ⟪x, x⟫_A).re ≤ ‖x‖ ^ 2 := state_inner_self_re_le_norm_sq hφ x
        rcases eq_or_ne x 0 with rfl | hx0
        · exfalso
          have hrzero : r = 0 := by
            change (φ ⟪T 0, T 0⟫_A).re = 0
            rw [map_zero, inner_zero_left, map_zero, Complex.zero_re]
          linarith
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hpol_scaled :=
            two_mul_norm_state_inner_le_of_isSelfAdjoint hT hφ (((‖x‖⁻¹ : ℝ) : ℂ) • x) y
          have hscaled_x : (φ ⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, ((‖x‖⁻¹ : ℝ) : ℂ) • x⟫_A).re ≤ 1 := by
            rw [inner_complex_real_smul_both, state_apply_real_smul, Complex.re_ofReal_mul]
            calc ‖x‖⁻¹ ^ 2 * (φ ⟪x, x⟫_A).re
                ≤ ‖x‖⁻¹ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hxle (by positivity)
              _ = 1 := by field_simp [hxpos.ne']
          have hscaled_lhs :
              ‖φ ⟪y, T (((‖x‖⁻¹ : ℝ) : ℂ) • x)⟫_A‖ = ‖x‖⁻¹ * s := by
            rw [map_smul, inner_smul_right_complex, map_smul, norm_smul, hyTx,
              Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          rw [hscaled_lhs, hy1] at hpol_scaled
          have h2s : 2 * (‖x‖⁻¹ * s) ≤ 2 * numericalRadius T := by
            nlinarith [numericalRadius_nonneg T]
          have hs_le : s ≤ numericalRadius T * ‖x‖ := by
            have hinv : ‖x‖⁻¹ * s ≤ numericalRadius T := by linarith
            rw [inv_mul_le_iff₀ hxpos, mul_comm] at hinv
            exact hinv
          calc r = s ^ 2 := (Real.sq_sqrt hr).symm
            _ ≤ (numericalRadius T * ‖x‖) ^ 2 :=
                pow_le_pow_left₀ hspos.le hs_le 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (numericalRadius_nonneg T) (norm_nonneg x)) two_ne_zero).mp hsq

/-- Power inequality `numericalRadius (T ^ 2) ≤ numericalRadius T ^ 2` for every
`T : AdjointableEnd A E`. -/
theorem numericalRadius_sq_le (T : AdjointableEnd A E) :
    numericalRadius (T ^ 2) ≤ numericalRadius T ^ 2 := by
  have hunit : ∀ S : AdjointableEnd A E, numericalRadius S ≤ 1 → numericalRadius (S ^ 2) ≤ 1 := by
    intro S hS1
    rw [numericalRadius_def]
    refine Real.sSup_le ?_ zero_le_one
    rintro r ⟨x, φ, hφ, hx, rfl⟩
    set z := φ ⟪x, (S ^ 2) x⟫_A
    rcases eq_or_ne z 0 with hz0 | hznz
    · rw [hz0, norm_zero]; exact zero_le_one
    · set ζ : ℂ := z / (‖z‖ : ℂ)
      have hζnorm : ‖ζ‖ = 1 := by
        dsimp [ζ]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hznz)]
      set ω : ℂ := Complex.exp ((Complex.arg ζ / 2 : ℝ) * Complex.I)
      have hωsq : ω ^ 2 = ζ := by
        dsimp [ω]
        rw [← Complex.exp_nat_mul]
        have harg : (2 : ℕ) * (((Complex.arg ζ / 2 : ℝ) : ℂ) * Complex.I) =
            (Complex.arg ζ : ℂ) * Complex.I := by push_cast; ring
        rw [harg]
        simpa [hζnorm] using Complex.norm_mul_exp_arg_mul_I ζ
      have hωnorm : ‖ω‖ = 1 := by
        have h2 : ‖ω‖ ^ 2 = 1 := by
          rw [← norm_pow, hωsq, hζnorm]
        nlinarith [norm_nonneg ω]
      set c : ℂ := star ω
      have hcnorm : ‖c‖ = 1 := by
        change ‖star ω‖ = 1
        rw [norm_star, hωnorm]
      have hcsq_z : c ^ 2 * z = (‖z‖ : ℂ) := by
        have hc2 : c ^ 2 = star ζ := by
          calc c ^ 2 = (star ω) ^ 2 := rfl
            _ = star (ω ^ 2) := (star_pow ω 2).symm
            _ = star ζ := by rw [hωsq]
        rw [hc2, show ζ = z / (‖z‖ : ℂ) from rfl, star_div₀, Complex.star_def, Complex.conj_ofReal,
          div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hznz))]
      set u := x + c • S x
      set v := x - c • S x
      have hid : ⟪u, S u⟫_A - ⟪v, S v⟫_A =
          (2 : ℂ) • (c • ⟪x, (S ^ 2) x⟫_A + star c • ⟪S x, S x⟫_A) := by
        have hS2 : ∀ w : E, S (S w) = (S ^ 2) w := fun w ↦ by
          rw [sq, AdjointableMap.mul_apply]
        have hu_exp : ⟪u, S u⟫_A = ⟪x, S x⟫_A + c • ⟪x, (S ^ 2) x⟫_A +
            star c • ⟪S x, S x⟫_A + (star c * c) • ⟪S x, (S ^ 2) x⟫_A := by
          dsimp [u]
          simp only [map_add, map_smul, inner_add_left, inner_add_right,
            inner_smul_left_complex, inner_smul_right_complex, ← Complex.star_def, smul_add,
            smul_smul, hS2]
          module
        have hv_exp : ⟪v, S v⟫_A = ⟪x, S x⟫_A - c • ⟪x, (S ^ 2) x⟫_A -
            star c • ⟪S x, S x⟫_A + (star c * c) • ⟪S x, (S ^ 2) x⟫_A := by
          dsimp [v]
          simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
            inner_smul_left_complex, inner_smul_right_complex, ← Complex.star_def, smul_sub,
            smul_smul, hS2]
          module
        rw [hu_exp, hv_exp]
        module
      have hmid : c * (φ ⟪u, S u⟫_A - φ ⟪v, S v⟫_A) =
          (2 : ℂ) * ((‖z‖ : ℂ) + φ ⟪S x, S x⟫_A) := by
        rw [← map_sub, hid, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        have hcc : c * star c = 1 := by
          calc c * star c = star ω * star (star ω) := rfl
            _ = star ω * ω := by rw [star_star]
            _ = (‖ω‖ ^ 2 : ℝ) := by
                rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
            _ = 1 := by rw [hωnorm, one_pow, Complex.ofReal_one]
        calc
          c * (2 * (c * z + star c * φ ⟪S x, S x⟫_A))
            = 2 * (c ^ 2 * z + (c * star c) * φ ⟪S x, S x⟫_A) := by ring
          _ = (2 : ℂ) * ((‖z‖ : ℂ) + φ ⟪S x, S x⟫_A) := by rw [hcsq_z, hcc, one_mul]
      have hre_id : 2 * (‖z‖ + (φ ⟪S x, S x⟫_A).re) ≤
          ‖φ ⟪u, S u⟫_A‖ + ‖φ ⟪v, S v⟫_A‖ := by
        have hreal : c * (φ ⟪u, S u⟫_A - φ ⟪v, S v⟫_A) =
            ((2 * (‖z‖ + (φ ⟪S x, S x⟫_A).re) : ℝ) : ℂ) := by
          rw [hmid]
          conv_lhs => rw [state_inner_self_eq_ofReal hφ (S x)]
          push_cast
          ring
        have hnorm_eq : ‖c * (φ ⟪u, S u⟫_A - φ ⟪v, S v⟫_A)‖ =
            2 * (‖z‖ + (φ ⟪S x, S x⟫_A).re) := by
          rw [hreal, Complex.norm_real, Real.norm_of_nonneg
            (by linarith [norm_nonneg z, state_inner_self_re_nonneg hφ (S x)])]
        calc
          2 * (‖z‖ + (φ ⟪S x, S x⟫_A).re)
            = ‖c‖ * ‖φ ⟪u, S u⟫_A - φ ⟪v, S v⟫_A‖ := by rw [← norm_mul, hnorm_eq]
          _ = ‖φ ⟪u, S u⟫_A - φ ⟪v, S v⟫_A‖ := by rw [hcnorm, one_mul]
          _ ≤ ‖φ ⟪u, S u⟫_A‖ + ‖φ ⟪v, S v⟫_A‖ := norm_sub_le _ _
      have hrhs : ‖φ ⟪u, S u⟫_A‖ + ‖φ ⟪v, S v⟫_A‖ ≤
          2 * (1 + (φ ⟪S x, S x⟫_A).re) := by
        have hu := (norm_state_inner_le_numericalRadius S hφ u).trans
          (mul_le_mul_of_nonneg_right hS1 (state_inner_self_re_nonneg hφ u))
        have hv := (norm_state_inner_le_numericalRadius S hφ v).trans
          (mul_le_mul_of_nonneg_right hS1 (state_inner_self_re_nonneg hφ v))
        have hpar := state_inner_parallelogram φ x (c • S x)
        have hcSx : (φ ⟪c • S x, c • S x⟫_A).re = (φ ⟪S x, S x⟫_A).re := by
          rw [inner_smul_left_complex, inner_smul_right_complex, smul_smul, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, hcnorm, one_pow, Complex.ofReal_one, one_smul]
        change ‖φ ⟪u, S u⟫_A‖ + ‖φ ⟪v, S v⟫_A‖ ≤ 2 * (1 + (φ ⟪S x, S x⟫_A).re)
        dsimp [u, v] at hu hv
        linarith
      linarith
  set w := numericalRadius T
  have hw : 0 ≤ w := numericalRadius_nonneg T
  rcases eq_or_lt_of_le hw with hw0 | hwpos
  · have hT_eq : T = 0 := by
      ext x
      have hx_all : ∀ (y : E) (φ : WeakDual ℂ A), φ ∈ stateSpace A → φ ⟪y, T y⟫_A = 0 := by
        intro y φ hφ
        have hle := norm_state_inner_le_numericalRadius T hφ y
        rw [show numericalRadius T = 0 from hw0.symm, zero_mul] at hle
        exact norm_le_zero_iff.mp hle
      have hpol_all : ∀ (u v : E) (φ : WeakDual ℂ A), φ ∈ stateSpace A → φ ⟪v, T u⟫_A = 0 := by
        intro u v φ hφ
        have hp := state_inner_polarization T φ u v
        rw [hx_all (u + v) φ hφ, hx_all (u - v) φ hφ, hx_all (u + Complex.I • v) φ hφ,
          hx_all (u - Complex.I • v) φ hφ] at hp
        simp only [sub_zero, mul_zero, add_zero] at hp
        exact (mul_eq_zero.mp hp).resolve_left (by norm_num)
      rcases subsingleton_or_nontrivial A with hsub | hnt
      · have h0 : ⟪T x, T x⟫_A = 0 := Subsingleton.elim _ _
        exact inner_self.mp h0
      · obtain ⟨φ, hφ, hφ_eq⟩ := exists_mem_stateSpace_apply_eq_norm_of_nonneg
          (inner_self_nonneg (A := A) (E := E) (x := T x))
        have h0 := hpol_all x (T x) φ hφ
        rw [hφ_eq] at h0
        have hn0 : ‖⟪T x, T x⟫_A‖ = 0 := Complex.ofReal_eq_zero.mp h0
        rw [← norm_sq_eq A] at hn0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
    rw [hT_eq, zero_pow two_ne_zero, numericalRadius_zero, ← hw0, zero_pow two_ne_zero]
  · set S : AdjointableEnd A E := ((w⁻¹ : ℝ) : ℂ) • T
    have hS1 : numericalRadius S ≤ 1 := by
      rw [show S = ((w⁻¹ : ℝ) : ℂ) • T from rfl, numericalRadius_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hwpos.ne']
    have hS2 := hunit S hS1
    have hS2_eq : S ^ 2 = ((w⁻¹ ^ 2 : ℝ) : ℂ) • T ^ 2 := by
      calc S ^ 2 = (((w⁻¹ : ℝ) : ℂ) • T) * (((w⁻¹ : ℝ) : ℂ) • T) := by
            rw [show S = ((w⁻¹ : ℝ) : ℂ) • T from rfl, sq]
        _ = (((w⁻¹ : ℝ) : ℂ) * ((w⁻¹ : ℝ) : ℂ)) • (T * T) := smul_mul_smul_comm _ _ _ _
        _ = ((w⁻¹ ^ 2 : ℝ) : ℂ) • T ^ 2 := by
            rw [← Complex.ofReal_mul, ← sq, ← sq]
    rw [hS2_eq, numericalRadius_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hS2
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos hwpos 2), mul_one] at hS2
    exact hS2

end Complete

end NumericalRadius

/-! ### Cartesian Decomposition and Euclidean Operator Radius -/

section EuclideanRadius

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Real part `(T + star T) / 2` of an adjointable endomorphism `T`. -/
@[expose] noncomputable def realPartOp (T : AdjointableEnd A E) : AdjointableEnd A E :=
  ((2⁻¹ : ℝ) : ℂ) • (T + star T)

/-- Imaginary part `(T - star T) / (2 i)` of an adjointable endomorphism `T`. -/
@[expose] noncomputable def imagPartOp (T : AdjointableEnd A E) : AdjointableEnd A E :=
  (-(Complex.I / 2)) • (T - star T)

lemma realPartOp_def (T : AdjointableEnd A E) :
    realPartOp T = ((2⁻¹ : ℝ) : ℂ) • (T + star T) := rfl

lemma imagPartOp_def (T : AdjointableEnd A E) :
    imagPartOp T = (-(Complex.I / 2)) • (T - star T) := rfl

/-- `realPartOp T` is self-adjoint. -/
lemma isSelfAdjoint_realPartOp (T : AdjointableEnd A E) : IsSelfAdjoint (realPartOp T) := by
  dsimp [IsSelfAdjoint, realPartOp]
  rw [star_smul, star_add, star_star, add_comm]
  simp

/-- `imagPartOp T` is self-adjoint. -/
lemma isSelfAdjoint_imagPartOp (T : AdjointableEnd A E) : IsSelfAdjoint (imagPartOp T) := by
  dsimp [IsSelfAdjoint, imagPartOp]
  rw [star_smul, star_sub, star_star, ← neg_sub, smul_neg, ← neg_smul]
  congr 1
  simp [neg_div]

/-- Cartesian decomposition `realPartOp T + Complex.I • imagPartOp T = T`. -/
lemma realPartOp_add_I_smul_imagPartOp (T : AdjointableEnd A E) :
    realPartOp T + Complex.I • imagPartOp T = T := by
  dsimp [realPartOp, imagPartOp]
  rw [smul_smul]
  have hc : Complex.I * -(Complex.I / 2) = ((2⁻¹ : ℝ) : ℂ) := by
    push_cast
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(1 / 2 : ℂ) * this
  rw [hc]
  calc
    ((2⁻¹ : ℝ) : ℂ) • (T + star T) + ((2⁻¹ : ℝ) : ℂ) • (T - star T)
      = ((2⁻¹ : ℝ) : ℂ) • ((T + star T) + (T - star T)) := (smul_add _ _ _).symm
    _ = ((2⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • T) := by
        have hsum : (T + star T) + (T - star T) = (2 : ℂ) • T := by
          rw [two_smul]
          abel
        rw [hsum]
    _ = T := by
        rw [smul_smul]
        norm_num

/-- Euclidean operator norm `√‖star T * T + star S * S‖` for a pair `(T, S)` of adjointable
endomorphisms. -/
@[expose] noncomputable def euclideanOperatorNorm (T S : AdjointableEnd A E) : ℝ :=
  Real.sqrt ‖star T * T + star S * S‖

lemma euclideanOperatorNorm_def (T S : AdjointableEnd A E) :
    euclideanOperatorNorm T S = Real.sqrt ‖star T * T + star S * S‖ := rfl

/-- The Euclidean operator norm is nonnegative. -/
lemma euclideanOperatorNorm_nonneg (T S : AdjointableEnd A E) :
    0 ≤ euclideanOperatorNorm T S :=
  Real.sqrt_nonneg _

/-- Euclidean operator radius `w_e(T, S)` of two adjointable endomorphisms `T, S`. -/
@[expose] noncomputable def euclideanOperatorRadius (T S : AdjointableEnd A E) : ℝ :=
  sSup {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
    φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧
      r = Real.sqrt (‖φ ⟪x, T x⟫_A‖ ^ 2 + ‖φ ⟪x, S x⟫_A‖ ^ 2)}

lemma euclideanOperatorRadius_def (T S : AdjointableEnd A E) :
    euclideanOperatorRadius T S = sSup {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
      φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧
        r = Real.sqrt (‖φ ⟪x, T x⟫_A‖ ^ 2 + ‖φ ⟪x, S x⟫_A‖ ^ 2)} := rfl

/-- The Euclidean operator radius is nonnegative. -/
lemma euclideanOperatorRadius_nonneg (T S : AdjointableEnd A E) :
    0 ≤ euclideanOperatorRadius T S := by
  rw [euclideanOperatorRadius_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, φ, -, -, rfl⟩
  exact Real.sqrt_nonneg _

section Complete

variable [StarOrderedRing A] [CompleteSpace E]

/-- `euclideanOperatorRadius T S ≤ euclideanOperatorNorm T S`. -/
theorem euclideanOperatorRadius_le_euclideanOperatorNorm (T S : AdjointableEnd A E) :
    euclideanOperatorRadius T S ≤ euclideanOperatorNorm T S := by
  rw [euclideanOperatorRadius_def, euclideanOperatorNorm_def]
  refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
  rintro r ⟨x, φ, hφ, hx, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖φ ⟪x, T x⟫_A‖ ^ 2 ≤ (φ ⟪T x, T x⟫_A).re := by
    simpa [hx] using norm_state_inner_sq_le hφ x (T x)
  have h2 : ‖φ ⟪x, S x⟫_A‖ ^ 2 ≤ (φ ⟪S x, S x⟫_A).re := by
    simpa [hx] using norm_state_inner_sq_le hφ x (S x)
  have hsum : (φ ⟪T x, T x⟫_A).re + (φ ⟪S x, S x⟫_A).re =
      (φ ⟪x, (star T * T + star S * S) x⟫_A).re := by
    rw [AdjointableMap.add_apply, AdjointableMap.mul_apply, AdjointableMap.mul_apply,
      AdjointableMap.star_apply, AdjointableMap.star_apply, inner_add_right,
      ← T.inner_map_left, ← S.inner_map_left, map_add, Complex.add_re]
  have hle : (φ ⟪x, (star T * T + star S * S) x⟫_A).re ≤ ‖star T * T + star S * S‖ := by
    calc
      (φ ⟪x, (star T * T + star S * S) x⟫_A).re
        ≤ ‖φ ⟪x, (star T * T + star S * S) x⟫_A‖ := Complex.re_le_norm _
      _ ≤ numericalRadius (star T * T + star S * S) * (φ ⟪x, x⟫_A).re :=
          norm_state_inner_le_numericalRadius _ hφ x
      _ ≤ ‖star T * T + star S * S‖ * 1 := by
          rw [hx]
          exact mul_le_mul_of_nonneg_right (numericalRadius_le_norm _) zero_le_one
      _ = ‖star T * T + star S * S‖ := mul_one _
  linarith

/-- State-vector supremum characterization of `euclideanOperatorNorm T S`:
`euclideanOperatorNorm T S = sup { √((φ ⟪T x, T x⟫_A).re + (φ ⟪S x, S x⟫_A).re) | φ ⟪x, x⟫_A = 1 }`.
-/
theorem euclideanOperatorNorm_eq_sSup (T S : AdjointableEnd A E) :
    euclideanOperatorNorm T S = sSup {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
      φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧
        r = Real.sqrt ((φ ⟪T x, T x⟫_A).re + (φ ⟪S x, S x⟫_A).re)} := by
  set P := star T * T + star S * S
  have hPsa : IsSelfAdjoint P := by
    dsimp [IsSelfAdjoint, P]
    rw [star_add, star_mul, star_mul, star_star, star_star]
  have hPnonneg : ∀ (x : E) (φ : WeakDual ℂ A), φ ∈ stateSpace A →
      (φ ⟪T x, T x⟫_A).re + (φ ⟪S x, S x⟫_A).re = (φ ⟪x, P x⟫_A).re := fun x φ _ ↦ by
    dsimp [P]
    rw [inner_add_right, ← T.inner_map_left, ← S.inner_map_left, map_add, Complex.add_re]
  apply le_antisymm
  · rw [euclideanOperatorNorm_def]
    change Real.sqrt ‖P‖ ≤ _
    rw [← numericalRadius_eq_norm_of_isSelfAdjoint hPsa, numericalRadius_def]
    by_cases hne : {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
        φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧ r = ‖φ ⟪x, P x⟫_A‖}.Nonempty
    · have hbdd : BddAbove {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
          φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧
            r = Real.sqrt ((φ ⟪T x, T x⟫_A).re + (φ ⟪S x, S x⟫_A).re)} := by
        refine ⟨Real.sqrt ‖P‖, ?_⟩
        rintro r ⟨x, φ, hφ, hx, rfl⟩
        refine Real.sqrt_le_sqrt ?_
        rw [hPnonneg x φ hφ]
        exact (Complex.re_le_norm _).trans
          ((norm_state_inner_le_numericalRadius_of_one P hφ hx).trans
            (numericalRadius_le_norm P))
      have hsq : sSup {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
            φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧ r = ‖φ ⟪x, P x⟫_A‖} ≤
          (sSup {r : ℝ | ∃ (x : E) (φ : WeakDual ℂ A),
            φ ∈ stateSpace A ∧ (φ ⟪x, x⟫_A).re = 1 ∧
              r = Real.sqrt ((φ ⟪T x, T x⟫_A).re + (φ ⟪S x, S x⟫_A).re)}) ^ 2 := by
        refine Real.sSup_le ?_ (sq_nonneg _)
        rintro r ⟨x, φ, hφ, hx, rfl⟩
        have hpos : 0 ≤ (φ ⟪x, P x⟫_A).re := by
          rw [← hPnonneg x φ hφ]
          exact add_nonneg (state_inner_self_re_nonneg hφ (T x))
            (state_inner_self_re_nonneg hφ (S x))
        have him : (φ ⟪x, P x⟫_A).im = 0 := by
          have hadj : IsSelfAdjoint ⟪x, P x⟫_A := by
            rw [IsSelfAdjoint, star_inner (A := A), P.inner_map_left,
              ← AdjointableMap.star_apply, hPsa.star_eq]
          exact state_apply_im_eq_zero_of_isSelfAdjoint hφ hadj
        have hnorm_eq : ‖φ ⟪x, P x⟫_A‖ = (φ ⟪x, P x⟫_A).re := by
          have hre_eq : φ ⟪x, P x⟫_A = ((φ ⟪x, P x⟫_A).re : ℂ) := Complex.ext rfl him
          calc ‖φ ⟪x, P x⟫_A‖ = ‖((φ ⟪x, P x⟫_A).re : ℂ)‖ := congrArg (‖·‖) hre_eq
            _ = (φ ⟪x, P x⟫_A).re := by rw [Complex.norm_real, Real.norm_of_nonneg hpos]
        rw [hnorm_eq, ← hPnonneg x φ hφ,
          ← Real.sq_sqrt (add_nonneg (state_inner_self_re_nonneg hφ (T x))
            (state_inner_self_re_nonneg hφ (S x)))]
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
        exact le_csSup hbdd ⟨x, φ, hφ, hx, rfl⟩
      exact Real.sqrt_le_iff.mpr ⟨Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; positivity), hsq⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, Real.sqrt_zero]
      exact Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; positivity)
  · refine Real.sSup_le ?_ (euclideanOperatorNorm_nonneg T S)
    rintro r ⟨x, φ, hφ, hx, rfl⟩
    rw [euclideanOperatorNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [hPnonneg x φ hφ]
    exact (Complex.re_le_norm _).trans ((norm_state_inner_le_numericalRadius_of_one P hφ hx).trans
      (numericalRadius_le_norm P))

end Complete

end EuclideanRadius

end CStarModule.AdjointableEnd
