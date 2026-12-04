/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Interpolation.Prony.Basic

import Mathlib.Algebra.Polynomial.Roots

/-!
# Reciprocal Prony Annihilating Filters and Shifted Vandermonde Uniqueness

This module develops the reciprocal ($z^{-1}$-convention) Prony polynomial
$P^{\mathrm{rec}}_z(X) = \prod_{j=0}^{M-1} (1 - z_j X)$ and its finite-impulse-response filter
coefficients over arbitrary commutative rings and fields, building on
`PaperLib.NumericalAnalysis.Interpolation.Prony.Basic`.

In spectral estimation and annihilating-filter formulations (Stoica and Moses, *Spectral Analysis
of Signals*, Prentice Hall 2005, Chapter 4; Plonka, Potts, Steidl, and Tasche, *Numerical Fourier
Analysis*, Birkhäuser 2018, Chapter 10), causal convolution $(h * F)[l] = \sum_{p=0}^M h_p F[l - p]$
annihilates exponential-sum moment sequences $F[m] = \sum_{j=0}^{M-1} c_j z_j^m$ via the reciprocal
polynomial $P^{\mathrm{rec}}_z(X)$, whose roots over a field are the reciprocal nodes $z_j^{-1}$.

## Main declarations

* `PaperLib.NumericalAnalysis.reciprocalPronyPoly`,
  `PaperLib.NumericalAnalysis.reciprocalPronyFilter`,
  `PaperLib.NumericalAnalysis.natDegree_reciprocalPronyPoly_le`,
  `PaperLib.NumericalAnalysis.coeff_zero_reciprocalPronyPoly`,
  `PaperLib.NumericalAnalysis.reciprocalPronyFilter_zero`,
  `PaperLib.NumericalAnalysis.eval_reciprocalPronyPoly`,
  `PaperLib.NumericalAnalysis.eval_reciprocalPronyPoly_inv`: reciprocal Prony polynomial and filter
  API.
* `PaperLib.NumericalAnalysis.sum_reciprocalPronyFilter_mul_pronyMoment`: backward causal
  convolution annihilation $\sum_{p=0}^M h_p\, \mathrm{pronyMoment}(z, c, l - p) = 0$ for
  $M_1 + M \le l$ over any commutative ring.
* `PaperLib.NumericalAnalysis.reciprocalPronyPoly_eq_pronyPoly_inv_mul`,
  `PaperLib.NumericalAnalysis.isRoot_reciprocalPronyPoly_iff`,
  `PaperLib.NumericalAnalysis.reciprocalPronyPoly_unique`: factorization through
  `pronyPoly (fun j ↦ (z j)⁻¹)` and uniqueness of the constant-term-normalized degree-$\le M$
  annihilating polynomial over any field.
* `PaperLib.NumericalAnalysis.vandermonde_weights_unique_of_pronyMoment`,
  `PaperLib.NumericalAnalysis.vandermonde_weights_unique_zero_of_pronyMoment`: uniqueness of
  weights from $M$ consecutive shifted Prony moments over any integral domain.
* `PaperLib.NumericalAnalysis.sum_reciprocalPronyFilter_two_three_rat`,
  `PaperLib.NumericalAnalysis.not_weights_unique_coalescing_rat`: rational non-vacuity and
  coalescing-node sharpness witnesses.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.NumericalAnalysis

/-! ### 1. Reciprocal Prony polynomial and causal annihilating recurrence -/

section CommRing

variable {R : Type*} [CommRing R] {M : ℕ}

/-- The **reciprocal Prony polynomial** $P^{\mathrm{rec}}_z(X) = \prod_{j=0}^{M-1} (1 - z_j X)$
associated with nodes `z : Fin M → R` over a commutative ring `R`. -/
noncomputable def reciprocalPronyPoly (z : Fin M → R) : R[X] :=
  ∏ j : Fin M, (1 - Polynomial.C (z j) * Polynomial.X)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.reciprocalPronyPoly`. -/
theorem reciprocalPronyPoly_def (z : Fin M → R) :
    reciprocalPronyPoly z = ∏ j : Fin M, (1 - Polynomial.C (z j) * Polynomial.X) := by rfl

@[simp, grind =]
theorem reciprocalPronyPoly_zero_modes (z : Fin 0 → R) :
    reciprocalPronyPoly z = 1 := by
  simp [reciprocalPronyPoly_def]

/-- The **reciprocal Prony filter** `p ↦ (reciprocalPronyPoly z).coeff p` giving the causal FIR tap
coefficients of `reciprocalPronyPoly z`. -/
noncomputable def reciprocalPronyFilter (z : Fin M → R) (p : ℕ) : R :=
  (reciprocalPronyPoly z).coeff p

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.reciprocalPronyFilter`. -/
theorem reciprocalPronyFilter_def (z : Fin M → R) (p : ℕ) :
    reciprocalPronyFilter z p = (reciprocalPronyPoly z).coeff p := by rfl

@[simp, grind =]
theorem reciprocalPronyFilter_apply (z : Fin M → R) (p : ℕ) :
    reciprocalPronyFilter z p = (reciprocalPronyPoly z).coeff p := by rfl

private lemma natDegree_one_sub_C_mul_X_le (a : R) :
    (1 - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
  exact (Polynomial.natDegree_mul_le (p := Polynomial.C a) (q := Polynomial.X)).trans
    (by simp [Polynomial.natDegree_X_le])

/-- Degree bound `(reciprocalPronyPoly z).natDegree ≤ M` over any commutative ring `R`. -/
theorem natDegree_reciprocalPronyPoly_le (z : Fin M → R) :
    (reciprocalPronyPoly z).natDegree ≤ M := by
  rw [reciprocalPronyPoly_def]
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ natDegree_one_sub_C_mul_X_le (z j)

/-- The constant coefficient of `reciprocalPronyPoly z` equals `1`. -/
@[simp, grind =]
theorem coeff_zero_reciprocalPronyPoly (z : Fin M → R) :
    (reciprocalPronyPoly z).coeff 0 = 1 := by
  rw [reciprocalPronyPoly_def, Polynomial.coeff_zero_prod]
  simp

/-- The zeroth tap of `reciprocalPronyFilter z` equals `1`. -/
theorem reciprocalPronyFilter_zero (z : Fin M → R) :
    reciprocalPronyFilter z 0 = 1 := by
  rw [reciprocalPronyFilter_apply, coeff_zero_reciprocalPronyPoly]

/-- Evaluating `reciprocalPronyPoly z` at `w : R` yields $\prod_j (1 - z_j w)$. -/
theorem eval_reciprocalPronyPoly (z : Fin M → R) (w : R) :
    (reciprocalPronyPoly z).eval w = ∏ j : Fin M, (1 - z j * w) := by
  simp [reciprocalPronyPoly_def, Polynomial.eval_prod]

/-- **Causal Prony filter annihilation**: for any nodes `z : Fin M → R`, weights `c : Fin M → R`,
and indices `M₁, l : ℕ` with `M₁ + M ≤ l`, the causal convolution of `reciprocalPronyFilter z`
with `pronyMoment z c` vanishes at `l`. -/
theorem sum_reciprocalPronyFilter_mul_pronyMoment (z c : Fin M → R) {M₁ l : ℕ}
    (hl : M₁ + M ≤ l) :
    ∑ p ∈ Finset.range (M + 1), reciprocalPronyFilter z p * pronyMoment z c (l - p) = 0 := by
  classical
  simp_rw [pronyMoment_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hMl : M ≤ l := le_trans (Nat.le_add_left M M₁) hl
  let Q : R[X] := ∏ i ∈ Finset.univ.erase j, (1 - Polynomial.C (z i) * Polynomial.X)
  have hP : reciprocalPronyPoly z = (1 - Polynomial.C (z j) * Polynomial.X) * Q := by
    rw [reciprocalPronyPoly_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hQ_deg : Q.natDegree ≤ M - 1 := (Polynomial.natDegree_prod_le _ _).trans
    (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase j) ↦
      natDegree_one_sub_C_mul_X_le (z i))
  have hM_pos : 0 < M := Fin.pos j
  have hQM : Q.coeff M = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff0 : reciprocalPronyFilter z 0 = Q.coeff 0 := by
    rw [reciprocalPronyFilter_apply, hP, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]
  have hcoeff_succ : ∀ m : ℕ, reciprocalPronyFilter z (m + 1) = Q.coeff (m + 1) - z j * Q.coeff m :=
    fun m ↦ by
      rw [reciprocalPronyFilter_apply, hP, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rw [Finset.sum_congr rfl (fun p _ ↦ show reciprocalPronyFilter z p * (c j * z j ^ (l - p)) =
      c j * (reciprocalPronyFilter z p * z j ^ (l - p)) by ring), ← Finset.mul_sum]
  suffices hsum : ∑ p ∈ Finset.range (M + 1), reciprocalPronyFilter z p * z j ^ (l - p) = 0 by
    rw [hsum, mul_zero]
  rw [Finset.sum_range_succ']
  simp_rw [hcoeff_succ, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hshift : ∀ m ∈ Finset.range M,
      z j * Q.coeff m * z j ^ (l - (m + 1)) = Q.coeff m * z j ^ (l - m) := fun m hm ↦ by
    rw [Finset.mem_range] at hm
    rw [show l - m = (l - (m + 1)) + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl hshift, hcoeff0, Nat.sub_zero]
  have hM1 : M = (M - 1) + 1 := by omega
  have hsplit1 : ∑ m ∈ Finset.range M, Q.coeff (m + 1) * z j ^ (l - (m + 1)) =
      (∑ m ∈ Finset.range (M - 1), Q.coeff (m + 1) * z j ^ (l - (m + 1))) +
        Q.coeff M * z j ^ (l - M) := by
    conv_lhs => rw [hM1, Finset.sum_range_succ]
    rw [show M - 1 + 1 = M by omega]
  have hsplit2 : ∑ m ∈ Finset.range M, Q.coeff m * z j ^ (l - m) =
      Q.coeff 0 * z j ^ l + ∑ m ∈ Finset.range (M - 1), Q.coeff (m + 1) * z j ^ (l - (m + 1)) := by
    conv_lhs => rw [hM1, Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit1, hQM, zero_mul, add_zero, hsplit2]
  ring

end CommRing

/-! ### 2. Reciprocal root characterization and polynomial uniqueness over fields -/

section Field

variable {F : Type*} [Field F] {M : ℕ}

/-- Every reciprocal node `(z j)⁻¹` of a nonzero node tuple `z : Fin M → F` is a root of
`reciprocalPronyPoly z`. -/
theorem eval_reciprocalPronyPoly_inv {z : Fin M → F} (j : Fin M) (hzj : z j ≠ 0) :
    (reciprocalPronyPoly z).eval (z j)⁻¹ = 0 := by
  rw [eval_reciprocalPronyPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [mul_inv_cancel₀ hzj, sub_self])

/-- Factorization of `reciprocalPronyPoly z` through the monic `pronyPoly` at the reciprocal nodes
`fun j ↦ (z j)⁻¹` when all `z j ≠ 0`. -/
theorem reciprocalPronyPoly_eq_pronyPoly_inv_mul {z : Fin M → F} (hz0 : ∀ j : Fin M, z j ≠ 0) :
    reciprocalPronyPoly z = pronyPoly (fun j ↦ (z j)⁻¹) * Polynomial.C (∏ j : Fin M, -z j) := by
  rw [reciprocalPronyPoly_def, pronyPoly_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sub_mul, ← Polynomial.C_mul, mul_neg, inv_mul_cancel₀ (hz0 j)]
  simp only [map_neg, map_one]
  ring

/-- Over a field `F`, for nonzero nodes `z : Fin M → F`, the roots of `reciprocalPronyPoly z` are
precisely the reciprocal nodes `(z j)⁻¹`. -/
theorem isRoot_reciprocalPronyPoly_iff {z : Fin M → F} (hz0 : ∀ j : Fin M, z j ≠ 0) (w : F) :
    (reciprocalPronyPoly z).IsRoot w ↔ ∃ j : Fin M, w = (z j)⁻¹ := by
  have hprod_ne : (∏ j : Fin M, -z j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ neg_ne_zero.mpr (hz0 j)
  rw [Polynomial.IsRoot.def, reciprocalPronyPoly_eq_pronyPoly_inv_mul hz0, Polynomial.eval_mul,
    Polynomial.eval_C, mul_eq_zero, or_iff_left hprod_ne, ← Polynomial.IsRoot.def,
    isRoot_pronyPoly_iff]

/-- **Uniqueness of the reciprocal Prony polynomial**: over any field `F`, any polynomial
`h : F[X]` of degree `≤ M` with constant term `h.coeff 0 = 1` that vanishes at `(z j)⁻¹` for `M`
pairwise distinct nonzero nodes `z : Fin M → F` equals `reciprocalPronyPoly z`. -/
theorem reciprocalPronyPoly_unique {z : Fin M → F} (hz_inj : Function.Injective z)
    (hz0 : ∀ j : Fin M, z j ≠ 0) {h : F[X]} (hdeg : h.natDegree ≤ M)
    (h0 : h.coeff 0 = 1) (heval : ∀ j : Fin M, h.eval (z j)⁻¹ = 0) :
    h = reciprocalPronyPoly z := by
  classical
  have hh_ne : h ≠ 0 := fun hzero ↦ by simp [hzero] at h0
  have hinv_inj : Function.Injective (fun j : Fin M ↦ (z j)⁻¹) := inv_injective.comp hz_inj
  let S : Finset F := Finset.univ.image (fun j : Fin M ↦ (z j)⁻¹)
  have hS_card : S.card = M := by
    rw [Finset.card_image_of_injective Finset.univ hinv_inj, Finset.card_univ, Fintype.card_fin]
  have hroots_eq : h.roots = S.val := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    (fun w hw ↦ by rw [Finset.mem_image] at hw; rcases hw with ⟨j, _, rfl⟩; exact heval j)
    (hS_card ▸ hdeg) hh_ne
  have hcard_roots : Multiset.card h.roots = h.natDegree :=
    le_antisymm (Polynomial.card_roots' h) (by rw [hroots_eq, Finset.card_val, hS_card]; exact hdeg)
  let Q : F[X] := pronyPoly (fun j : Fin M ↦ (z j)⁻¹)
  have hh_eq : h = Q * Polynomial.C h.leadingCoeff := by
    have hprod_Q : (h.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = Q := by
      dsimp only [Q]
      rw [hroots_eq, pronyPoly_def]
      exact Finset.prod_image fun _ _ _ _ h12 ↦ hinv_inj h12
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_roots, hprod_Q,
      mul_comm]
  have hP_eq : reciprocalPronyPoly z = Q * Polynomial.C (∏ j : Fin M, -z j) :=
    reciprocalPronyPoly_eq_pronyPoly_inv_mul hz0
  have h0_h : Q.coeff 0 * h.leadingCoeff = 1 := by
    have hmul0 := Polynomial.mul_coeff_zero Q (Polynomial.C h.leadingCoeff)
    rw [← hh_eq, h0, Polynomial.coeff_C_zero] at hmul0
    exact hmul0.symm
  have h0_P : Q.coeff 0 * (∏ j : Fin M, -z j) = 1 := by
    have hmul0 := Polynomial.mul_coeff_zero Q (Polynomial.C (∏ j : Fin M, -z j))
    rw [← hP_eq, coeff_zero_reciprocalPronyPoly, Polynomial.coeff_C_zero] at hmul0
    exact hmul0.symm
  rw [hh_eq, mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0_h) (h0_h.trans h0_P.symm), hP_eq]

end Field

/-! ### 3. Shifted Vandermonde weight uniqueness over integral domains -/

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R] {M : ℕ}

/-- **Vandermonde weight uniqueness at index zero**: over an integral domain `R`, `M` pairwise
distinct nodes `z : Fin M → R` uniquely determine the weight vector `c : Fin M → R` from the first
`M` Prony moments `pronyMoment z c 0, ..., pronyMoment z c (M - 1)`. -/
theorem vandermonde_weights_unique_zero_of_pronyMoment {z c₁ c₂ : Fin M → R}
    (hz_inj : Function.Injective z)
    (heq : ∀ j : Fin M, pronyMoment z c₁ j.val = pronyMoment z c₂ j.val) :
    c₁ = c₂ := by
  have hv0 : c₁ - c₂ = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz_inj fun j ↦ ?_
    have hj := heq j
    simp only [pronyMoment_def] at hj
    simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hj, sub_self]
  exact sub_eq_zero.mp hv0

/-- **Shifted Vandermonde weight uniqueness**: over an integral domain `R`, for `M` pairwise
distinct nonzero nodes `z : Fin M → R` and any starting offset `M₁ : ℕ`, matching `pronyMoment`
over the `M` consecutive indices `M₁, ..., M₁ + M - 1` uniquely determines `c : Fin M → R`. -/
theorem vandermonde_weights_unique_of_pronyMoment {z c₁ c₂ : Fin M → R}
    (hz_inj : Function.Injective z) (hz0 : ∀ j : Fin M, z j ≠ 0) (M₁ : ℕ)
    (heq : ∀ j : Fin M, pronyMoment z c₁ (M₁ + j.val) = pronyMoment z c₂ (M₁ + j.val)) :
    c₁ = c₂ := by
  let d₁ : Fin M → R := fun k ↦ c₁ k * z k ^ M₁
  let d₂ : Fin M → R := fun k ↦ c₂ k * z k ^ M₁
  have hd : d₁ = d₂ := vandermonde_weights_unique_zero_of_pronyMoment hz_inj fun j ↦ by
    have hj := heq j
    simp only [pronyMoment_def] at hj ⊢
    simpa only [d₁, d₂, mul_assoc, ← pow_add] using hj
  ext k
  exact mul_right_cancel₀ (pow_ne_zero M₁ (hz0 k)) (congrFun hd k)

end IsDomain

/-! ### 4. Rational benchmarks and sharpness witnesses -/

section Benchmarks

/-- Concrete rational verification on distinct nonzero nodes `z = ![2, 3]` and weights
`c = ![5, -1]`: the reciprocal filter taps `(1, -5, 6)` annihilate `pronyMoment z c` at `l = 4`. -/
theorem sum_reciprocalPronyFilter_two_three_rat :
    let z : Fin 2 → ℚ := ![2, 3]
    let c : Fin 2 → ℚ := ![5, -1]
    reciprocalPronyFilter z 0 = 1 ∧
      reciprocalPronyFilter z 1 = -5 ∧
      reciprocalPronyFilter z 2 = 6 ∧
      ∑ p ∈ Finset.range 3, reciprocalPronyFilter z p * pronyMoment z c (4 - p) = 0 := by
  intro z c
  have hpoly : reciprocalPronyPoly z =
      Polynomial.C 1 + Polynomial.C (-5) * Polynomial.X +
        Polynomial.C 6 * Polynomial.X ^ 2 := by
    rw [reciprocalPronyPoly_def, Fin.prod_univ_two]
    dsimp [z]
    simp only [map_one, map_neg, map_ofNat]
    ring
  refine ⟨reciprocalPronyFilter_zero z, ?_, ?_,
    sum_reciprocalPronyFilter_mul_pronyMoment z c (M₁ := 2) (l := 4) le_rfl⟩
  · rw [reciprocalPronyFilter_apply, hpoly]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  · rw [reciprocalPronyFilter_apply, hpoly]
    simp [Polynomial.coeff_one]

/-- Sharpness of distinct nodes (`Function.Injective z`) in
`vandermonde_weights_unique_of_pronyMoment`: for coalescing nonzero rational nodes `z = ![2, 2]`,
distinct weight vectors `c₁ = ![1, 0]` and `c₂ = ![0, 1]` produce identical Prony moments at all
orders `m : ℕ`. -/
theorem not_weights_unique_coalescing_rat :
    ∃ (z c₁ c₂ : Fin 2 → ℚ), (∀ j, z j ≠ 0) ∧ c₁ ≠ c₂ ∧
      ∀ m : ℕ, pronyMoment z c₁ m = pronyMoment z c₂ m := by
  refine ⟨![2, 2], ![1, 0], ![0, 1], ?_, ?_, fun m ↦ ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · simp [pronyMoment_def, Fin.sum_univ_two]

end Benchmarks

end PaperLib.NumericalAnalysis

end
