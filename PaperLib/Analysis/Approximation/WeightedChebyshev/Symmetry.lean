module

public import PaperLib.Analysis.Approximation.WeightedChebyshev.Basic
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Conjugation and Rotational Symmetry of Weighted Chebyshev and Faber Polynomials

This module establishes conjugation symmetry and cyclic rotational symmetry for unweighted complex
Chebyshev polynomials on compact subsets of `ℂ`, as well as lacunary rotational symmetry for
universal formal Faber polynomials `Polynomial.faberPoly` over commutative rings.

## Main declarations

* `Polynomial.complexWeightedChebyshev_real_coeffs_of_conj_inv`,
  `Polynomial.coeff_complexWeightedChebyshev_im_eq_zero_of_conj_inv`: conjugation invariance of a
  compact set `E ⊆ ℂ` forces the unique unweighted complex Chebyshev polynomial to have real
  coefficients.
* `Polynomial.complexWeightedChebyshev_rot_eq`,
  `Polynomial.coeff_complexWeightedChebyshev_eq_zero_of_rot_inv`,
  `Polynomial.exists_monic_comp_pow_of_rot_inv`,
  `Polynomial.exists_monic_comp_pow_of_rot_inv_infinite`,
  `Polynomial.exists_real_monic_comp_pow_of_rot_conj_inv`,
  `Polynomial.complexWeightedChebyshev_eq_X_pow_of_rot_inv`: `m`-fold rotational invariance of
  `E ⊆ ℂ` forces the unweighted complex Chebyshev polynomial of degree `n * m + l` (`l < m`) to
  factor as `X ^ l * Q.comp (X ^ m)` (and as a real polynomial composition when `E` is also
  conjugate-invariant, collapsing to `X ^ l` when `n = 0`).
* `Polynomial.coeff_faberPoly_eq_zero_of_lacunary`,
  `Polynomial.exists_monic_comp_pow_faberPoly_of_lacunary`,
  `Polynomial.faberPoly_eq_X_pow_of_lacunary`: lacunarity of the Laurent series coefficients
  (`c k = 0` whenever `¬ (m ∣ (k + 1))`) forces the same `X ^ l * Q.comp (X ^ m)` structure on
  `Polynomial.faberPoly c (n * m + l)`.
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### 1. Conjugation Symmetry of Unweighted Complex Chebyshev Polynomials -/

section ConjugationSymmetry

/-- If `E : Set ℂ` is compact, invariant under complex conjugation, and contains at least `n`
distinct points, then the unweighted complex Chebyshev polynomial of degree `n` on `E` is the
embedding of a monic real polynomial of degree `n`. -/
theorem complexWeightedChebyshev_real_coeffs_of_conj_inv {E : Set ℂ} (hE : IsCompact E)
    (hconj : ∀ z ∈ E, star z ∈ E) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧
      q.map (algebraMap ℝ ℂ) = complexWeightedChebyshev (fun _ ↦ 1) E n := by
  let w : ℂ → ℝ := fun _ ↦ 1
  have hw : ContinuousOn w E := continuousOn_const
  let P : ℂ[X] := complexWeightedChebyshev w E n
  have hP := isComplexWeightedChebyshev_complexWeightedChebyshev hE hw n
  obtain ⟨q, hq_mon, hq_deg, hmap⟩ := exists_real_poly_symmetrizeConjPoly hP.1 hP.2.1
  have hsym_mon : (symmetrizeConjPoly P).Monic := symmetrizeConjPoly_monic hP.1
  have hsym_deg : (symmetrizeConjPoly P).natDegree = n :=
    (symmetrizeConjPoly_natDegree hP.1).trans hP.2.1
  have hsym_le : complexWeightedSupNorm w E (symmetrizeConjPoly P) ≤
      complexWeightedChebyshevNorm w E n :=
    (complexWeightedSupNorm_symmetrizeConjPoly_le hconj (fun _ _ ↦ rfl) hE hw P).trans_eq hP.2.2
  have hsym_cheb : IsComplexWeightedChebyshev w E n (symmetrizeConjPoly P) :=
    ⟨hsym_mon, hsym_deg, le_antisymm hsym_le (complexWeightedChebyshevNorm_le hsym_mon hsym_deg)⟩
  obtain ⟨z, hz_inj, hz_mem⟩ := hsupp
  have heq : symmetrizeConjPoly P = P :=
    eq_of_isComplexWeightedChebyshev hE hw ⟨z, hz_inj, fun j ↦ ⟨hz_mem j, one_ne_zero⟩⟩
      hsym_cheb hP
  exact ⟨q, hq_mon, hq_deg, hmap.trans heq⟩

/-- Under the hypotheses of `Polynomial.complexWeightedChebyshev_real_coeffs_of_conj_inv`, every
coefficient of the unweighted complex Chebyshev polynomial of degree `n` on `E` is real. -/
theorem coeff_complexWeightedChebyshev_im_eq_zero_of_conj_inv {E : Set ℂ} (hE : IsCompact E)
    (hconj : ∀ z ∈ E, star z ∈ E) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) (j : ℕ) :
    (complexWeightedChebyshev (fun _ ↦ 1) E n).coeff j =
      ((complexWeightedChebyshev (fun _ ↦ 1) E n).coeff j).re := by
  obtain ⟨q, _, _, hq⟩ := complexWeightedChebyshev_real_coeffs_of_conj_inv hE hconj hsupp
  rw [← hq, coeff_map, Complex.coe_algebraMap, Complex.ofReal_re]

end ConjugationSymmetry

/-! ### 2. Rotational Invariance of Unweighted Complex Chebyshev Polynomials -/

section RotationalSymmetry

private lemma exists_nat_mul_add_of_dvd {m l j : ℕ} (hl : l < m)
    (hdiv : (m : ℤ) ∣ ((j : ℤ) - (l : ℤ))) :
    ∃ k : ℕ, j = k * m + l := by
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : 0 ≤ q := by
    by_contra hq_neg
    have hmul : (m : ℤ) * q ≤ (m : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
  refine ⟨k, ?_⟩
  have hzeq : (j : ℤ) = (k : ℤ) * (m : ℤ) + (l : ℤ) := by linarith
  exact_mod_cast hzeq

private lemma coeff_X_pow_mul_comp_X_pow_general {R : Type*} [CommRing R]
    (Q : R[X]) {m : ℕ} (hm : 1 ≤ m) {l : ℕ} (hl : l < m) (j : ℕ) :
    (X ^ l * Q.comp (X ^ m)).coeff j =
      if (m : ℤ) ∣ ((j : ℤ) - (l : ℤ)) then Q.coeff ((j - l) / m) else 0 := by
  induction Q using Polynomial.induction_on' with
  | add f g ihf ihg =>
      simp only [add_comp, mul_add, coeff_add, ihf, ihg]
      split_ifs <;> simp
  | monomial r a =>
      simp only [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial, mul_comm (X ^ l),
        monomial_mul_X_pow, coeff_monomial, Finsupp.single_apply]
      by_cases hdiv : (m : ℤ) ∣ ((j : ℤ) - (l : ℤ))
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdiv))]
        obtain ⟨k, hjk⟩ := exists_nat_mul_add_of_dvd hl hdiv
        have hk : (j - l) / m = k := by
          rw [hjk, Nat.add_sub_cancel]; exact Nat.mul_div_cancel k hm
        rw [hk]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2
          have heq : r * m + l = k * m + l := by rw [mul_comm r m, h1, hjk]
          exact Nat.mul_right_cancel hm (Nat.add_right_cancel heq)
        · exfalso; apply h1
          rw [hjk, h2, mul_comm k m]
        · rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hdiv h))]
        split_ifs with h1
        · exfalso; apply hdiv
          refine ⟨(r : ℤ), ?_⟩
          have hzeq : (m : ℤ) * (r : ℤ) + (l : ℤ) = (j : ℤ) := by exact_mod_cast h1
          linarith
        · rfl

private lemma exists_monic_comp_pow_of_coeff_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {P : R[X]} (hP : P.Monic) {n m l : ℕ} (hm : 1 ≤ m) (hl : l < m)
    (hdeg : P.natDegree = n * m + l)
    (hcoeff : ∀ j : ℕ, ¬ (m : ℤ) ∣ ((j : ℤ) - ((n * m + l : ℕ) : ℤ)) → P.coeff j = 0) :
    ∃ Q : R[X], Q.Monic ∧ Q.natDegree = n ∧ P = X ^ l * Q.comp (X ^ m) := by
  let Q : R[X] := Polynomial.polyOfCoeffs n (fun k : Fin n ↦ P.coeff (k * m + l))
  refine ⟨Q, Polynomial.monic_polyOfCoeffs n _, Polynomial.natDegree_polyOfCoeffs n _, ?_⟩
  ext j
  rw [coeff_X_pow_mul_comp_X_pow_general Q hm hl j]
  split_ifs with hdiv
  · obtain ⟨k, hjk⟩ := exists_nat_mul_add_of_dvd hl hdiv
    have hk_div : (j - l) / m = k := by
      rw [hjk, Nat.add_sub_cancel]; exact Nat.mul_div_cancel k hm
    rw [hk_div, Polynomial.coeff_polyOfCoeffs]
    split_ifs with hlt heq
    · rw [hjk]
    · subst heq; rw [hjk, ← hdeg, hP.coeff_natDegree]
    · have hlt_deg : P.natDegree < j := by
        rw [hdeg, hjk]
        have hkn : n + 1 ≤ k := by omega
        have hmul : (n + 1) * m ≤ k * m := Nat.mul_le_mul_right m hkn
        rw [Nat.add_mul, one_mul] at hmul
        omega
      exact coeff_eq_zero_of_natDegree_lt hlt_deg
  · refine hcoeff j fun hdiv' ↦ hdiv ?_
    obtain ⟨q, hq⟩ := hdiv'
    refine ⟨q + (n : ℤ), ?_⟩
    have hcast : ((n * m + l : ℕ) : ℤ) = (n : ℤ) * (m : ℤ) + (l : ℤ) := by push_cast; ring
    linarith

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (P : R[X]) (ω : R) (j : ℕ) :
    (P.comp (C ω * X)).coeff j = P.coeff j * ω ^ j := by
  induction P using Polynomial.induction_on' with
  | add f g ihf ihg =>
      simp only [add_comp, coeff_add, ihf, ihg, add_mul]
  | monomial k a =>
      rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · rw [zero_mul]

/-- If `E : Set ℂ` is compact, invariant under multiplication by `ω = exp (2 * π * I / m)`, and
contains at least `n * m + l` distinct points, then the unweighted complex Chebyshev polynomial `P`
of degree `n * m + l` satisfies `ω ^ (-l) * P (ω * X) = P`. -/
theorem complexWeightedChebyshev_rot_eq {E : Set ℂ} (hE : IsCompact E) {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E) (n l : ℕ)
    (hsupp : ∃ z : Fin (n * m + l) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) :
    C (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ (-(l : ℤ))) *
      (complexWeightedChebyshev (fun _ ↦ 1) E (n * m + l)).comp
        (C (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) * X) =
      complexWeightedChebyshev (fun _ ↦ 1) E (n * m + l) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  let w : ℂ → ℝ := fun _ ↦ 1
  have hw : ContinuousOn w E := continuousOn_const
  let P : ℂ[X] := complexWeightedChebyshev w E (n * m + l)
  have hP := isComplexWeightedChebyshev_complexWeightedChebyshev hE hw (n * m + l)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_norm : ‖ω‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / (m : ℂ)) =
        ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ω = Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) from
      congrArg Complex.exp harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_pow_m : ω ^ m = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ m = 1
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_ne, Complex.exp_two_pi_mul_I]
  have hω_pow_deg : ω ^ (n * m + l) = ω ^ l := by
    rw [pow_add, mul_comm n m, pow_mul, hω_pow_m, one_pow, one_mul]
  let Q : ℂ[X] := C (ω ^ (-(l : ℤ))) * P.comp (C ω * X)
  have hlin_eq : C ω * X = monomial 1 ω := by simp [C_mul_X_eq_monomial]
  have hlin_deg : (C ω * X).natDegree = 1 := by
    rw [hlin_eq, natDegree_monomial_eq 1 hω_ne]
  have hlin_lc : (C ω * X).leadingCoeff = ω := by
    rw [hlin_eq, leadingCoeff_monomial]
  have hcomp_deg : (P.comp (C ω * X)).natDegree = n * m + l := by
    rw [natDegree_comp, hlin_deg, mul_one, hP.2.1]
  have hcomp_lc : (P.comp (C ω * X)).leadingCoeff = ω ^ l := by
    rw [leadingCoeff_comp (by omega), hP.1.leadingCoeff, one_mul, hlin_lc, hP.2.1, hω_pow_deg]
  have hzl_ne : ω ^ (-(l : ℤ)) ≠ 0 := zpow_ne_zero _ hω_ne
  have hQ_mon : Q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero l hω_ne)]
  have hQ_deg : Q.natDegree = n * m + l := by
    rw [natDegree_C_mul hzl_ne, hcomp_deg]
  have hQ_sup : complexWeightedSupNorm w E Q ≤ complexWeightedChebyshevNorm w E (n * m + l) := by
    refine (complexWeightedSupNorm_le (complexWeightedSupNorm_nonneg w E P) fun z hz ↦ ?_).trans_eq
      hP.2.2
    rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, norm_mul, norm_zpow, hω_norm,
      one_zpow, one_mul]
    exact le_complexWeightedSupNorm_of_continuousOn hE hw P (hrot z hz)
  have hQ_cheb : IsComplexWeightedChebyshev w E (n * m + l) Q :=
    ⟨hQ_mon, hQ_deg, le_antisymm hQ_sup (complexWeightedChebyshevNorm_le hQ_mon hQ_deg)⟩
  obtain ⟨z, hz_inj, hz_mem⟩ := hsupp
  exact eq_of_isComplexWeightedChebyshev hE hw ⟨z, hz_inj, fun j ↦ ⟨hz_mem j, one_ne_zero⟩⟩
    hQ_cheb hP

/-- Under the hypotheses of `Polynomial.complexWeightedChebyshev_rot_eq`, the `j`-th coefficient
of the unweighted complex Chebyshev polynomial of degree `n * m + l` vanishes whenever
`¬ ((m : ℤ) ∣ ((j : ℤ) - (l : ℤ)))`. -/
theorem coeff_complexWeightedChebyshev_eq_zero_of_rot_inv {E : Set ℂ} (hE : IsCompact E)
    {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E) (n l : ℕ)
    (hsupp : ∃ z : Fin (n * m + l) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) (j : ℕ)
    (hj : ¬ ((m : ℤ) ∣ ((j : ℤ) - (l : ℤ)))) :
    (complexWeightedChebyshev (fun _ ↦ 1) E (n * m + l)).coeff j = 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  let P : ℂ[X] := complexWeightedChebyshev (fun _ ↦ 1) E (n * m + l)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrot_eq := congrArg (fun R : ℂ[X] ↦ R.coeff j)
    (complexWeightedChebyshev_rot_eq hE hm hrot n l hsupp)
  change (C (ω ^ (-(l : ℤ))) * P.comp (C ω * X)).coeff j = P.coeff j at hrot_eq
  rw [coeff_C_mul, coeff_comp_C_mul_X, ← mul_assoc, mul_comm (ω ^ (-(l : ℤ))), mul_assoc,
    ← zpow_natCast ω j, ← zpow_add₀ hω_ne, add_comm (-(l : ℤ)), ← sub_eq_add_neg] at hrot_eq
  have hpow_ne : ω ^ ((j : ℤ) - (l : ℤ)) ≠ 1 := by
    intro h1
    have hexp : Complex.exp ((((j : ℤ) - (l : ℤ) : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I / (m : ℂ))) = 1 := by
      rw [Complex.exp_int_mul]
      exact h1
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hexp
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul_eq : ((j : ℤ) - (l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        ((m : ℤ) * q : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((j : ℤ) - (l : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
          = ((((j : ℤ) - (l : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I / (m : ℂ))) * (m : ℂ) := by
              push_cast; field_simp [hm_ne]
        _ = ((q : ℂ) * (2 * Real.pi * Complex.I)) * (m : ℂ) := by rw [hq]
        _ = ((m : ℤ) * q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    have hcast : (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) = (((m : ℤ) * q : ℤ) : ℂ) := by
      simpa using mul_right_cancel₀ h2pi hmul_eq
    exact hj ⟨q, Int.cast_injective hcast⟩
  have hmul0 : (ω ^ ((j : ℤ) - (l : ℤ)) - 1) * P.coeff j = 0 := by
    rw [sub_mul, one_mul, mul_comm (ω ^ ((j : ℤ) - (l : ℤ))), hrot_eq, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hpow_ne)

/-- If `E : Set ℂ` is compact, invariant under multiplication by `exp (2 * π * I / m)`, and
contains at least `n * m + l` distinct points (`l < m`), then the unweighted complex Chebyshev
polynomial of degree `n * m + l` on `E` factors as `X ^ l * Q.comp (X ^ m)` for a monic
polynomial `Q : ℂ[X]` of degree `n`. -/
theorem exists_monic_comp_pow_of_rot_inv {E : Set ℂ} (hE : IsCompact E) {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E)
    (n : ℕ) {l : ℕ} (hl : l < m)
    (hsupp : ∃ z : Fin (n * m + l) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) :
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧
      complexWeightedChebyshev (fun _ ↦ 1) E (n * m + l) = X ^ l * Q.comp (X ^ m) :=
  exists_monic_comp_pow_of_coeff_eq_zero (complexWeightedChebyshev_monic _ E _) hm hl
    (complexWeightedChebyshev_natDegree _ E _) fun j hdiv ↦
      coeff_complexWeightedChebyshev_eq_zero_of_rot_inv hE hm hrot n l hsupp j fun hdiv' ↦
        hdiv (by
          obtain ⟨q, hq⟩ := hdiv'
          refine ⟨q - (n : ℤ), ?_⟩
          have hcast : ((n * m + l : ℕ) : ℤ) = (n : ℤ) * (m : ℤ) + (l : ℤ) := by push_cast; ring
          linarith)

/-- Infinite-set variant of `Polynomial.exists_monic_comp_pow_of_rot_inv`: any infinite compact
rotation-invariant subset `E : Set ℂ` admits an injective sequence `Fin (n * m + l) → E` via
`Set.Infinite.natEmbedding`. -/
theorem exists_monic_comp_pow_of_rot_inv_infinite {E : Set ℂ} (hE : IsCompact E)
    (hinf : E.Infinite) {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E)
    (n : ℕ) {l : ℕ} (hl : l < m) :
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧
      complexWeightedChebyshev (fun _ ↦ 1) E (n * m + l) = X ^ l * Q.comp (X ^ m) := by
  let f := hinf.natEmbedding
  refine exists_monic_comp_pow_of_rot_inv hE hm hrot n hl
    ⟨fun j ↦ (f j.1 : ℂ), fun _ _ h ↦ Fin.ext (f.injective (Subtype.ext h)),
      fun j ↦ (f j.1).2⟩

/-- When `E : Set ℂ` is compact, both conjugation-invariant and `m`-fold rotation-invariant, and
contains at least `n * m + l` distinct points (`l < m`), the unweighted complex Chebyshev polynomial
of degree `n * m + l` on `E` factors as `X ^ l * (q.map (algebraMap ℝ ℂ)).comp (X ^ m)` for a
monic real polynomial `q : ℝ[X]` of degree `n`. -/
theorem exists_real_monic_comp_pow_of_rot_conj_inv {E : Set ℂ} (hE : IsCompact E)
    (hconj : ∀ z ∈ E, star z ∈ E) {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E)
    (n : ℕ) {l : ℕ} (hl : l < m)
    (hsupp : ∃ z : Fin (n * m + l) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧
      complexWeightedChebyshev (fun _ ↦ 1) E (n * m + l) =
        X ^ l * (q.map (algebraMap ℝ ℂ)).comp (X ^ m) := by
  obtain ⟨Q, hQ_mon, hQ_deg, hPQ⟩ := exists_monic_comp_pow_of_rot_inv hE hm hrot n hl hsupp
  let q : ℝ[X] := Polynomial.polyOfCoeffs n (fun k : Fin n ↦ (Q.coeff k).re)
  refine ⟨q, Polynomial.monic_polyOfCoeffs n _, Polynomial.natDegree_polyOfCoeffs n _, ?_⟩
  have hq_map : q.map (algebraMap ℝ ℂ) = Q := by
    ext j
    rw [coeff_map, Complex.coe_algebraMap, Polynomial.coeff_polyOfCoeffs]
    split_ifs with hlt heq
    · have hcoeff : Q.coeff j =
          (complexWeightedChebyshev (fun _ ↦ 1) E (n * m + l)).coeff (j * m + l) := by
        rw [hPQ, coeff_X_pow_mul_comp_X_pow_general Q hm hl (j * m + l),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨(j : ℤ), by push_cast; ring⟩)),
          Nat.add_sub_cancel, Nat.mul_div_cancel j hm]
      rw [hcoeff]
      exact (coeff_complexWeightedChebyshev_im_eq_zero_of_conj_inv hE hconj hsupp (j * m + l)).symm
    · subst heq
      rw [← hQ_deg, hQ_mon.coeff_natDegree, Complex.ofReal_one]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), Complex.ofReal_zero]
  rw [hq_map, hPQ]

/-- Specialization of `Polynomial.exists_monic_comp_pow_of_rot_inv` to `n = 0`: when `l < m` and
`E` contains at least `l` distinct points, the unweighted complex Chebyshev polynomial of degree
`l` on `E` equals `X ^ l`. -/
theorem complexWeightedChebyshev_eq_X_pow_of_rot_inv {E : Set ℂ} (hE : IsCompact E)
    {m : ℕ} (hm : 1 ≤ m)
    (hrot : ∀ z ∈ E, Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ E)
    {l : ℕ} (hl : l < m)
    (hsupp : ∃ z : Fin l → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) :
    complexWeightedChebyshev (fun _ ↦ 1) E l = X ^ l := by
  obtain ⟨z, hz_inj, hz_mem⟩ := hsupp
  have hsupp' : ∃ z' : Fin (0 * m + l) → ℂ, Function.Injective z' ∧ ∀ j, z' j ∈ E :=
    ⟨fun j ↦ z ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj (hz_inj h)),
      fun j ↦ hz_mem ⟨j.1, by omega⟩⟩
  obtain ⟨Q, hQ_mon, hQ_deg, hPQ⟩ := exists_monic_comp_pow_of_rot_inv hE hm hrot 0 hl hsupp'
  rw [zero_mul, zero_add, eq_one_of_monic_natDegree_zero hQ_mon hQ_deg, one_comp, mul_one] at hPQ
  exact hPQ

end RotationalSymmetry

/-! ### 3. Rotational Symmetry of Universal Formal Faber Polynomials -/

section FaberRotationalSymmetry

/-- If the Laurent series coefficients `c : ℕ → R` over a commutative ring `R` satisfy `c k = 0`
whenever `¬ (m ∣ (k + 1))` (for `1 ≤ m`), then the `j`-th coefficient of the `d`-th formal Faber
polynomial `Polynomial.faberPoly c d` vanishes whenever `¬ ((m : ℤ) ∣ ((j : ℤ) - (d : ℤ)))`. -/
theorem coeff_faberPoly_eq_zero_of_lacunary {R : Type*} [CommRing R] {c : ℕ → R} {m : ℕ}
    (hm : 1 ≤ m) (hc : ∀ k : ℕ, ¬ (m ∣ (k + 1)) → c k = 0) (d j : ℕ)
    (hj : ¬ ((m : ℤ) ∣ ((j : ℤ) - (d : ℤ)))) : (faberPoly c d).coeff j = 0 := by
  induction d using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    match d with
    | 0 =>
        rw [faberPoly_zero, coeff_one]
        split_ifs with hj0
        · subst hj0; exfalso; exact hj ⟨0, by simp⟩
        · rfl
    | 1 =>
        rw [faberPoly_one, coeff_sub, coeff_X, coeff_C]
        have hc0 : c 0 = 0 := by
          by_contra hc0_ne
          have hm1 : m ∣ (0 + 1) := by by_contra hnd; exact hc0_ne (hc 0 hnd)
          obtain rfl : m = 1 := Nat.eq_one_of_dvd_one hm1
          exact hj ⟨(j : ℤ) - 1, by simp⟩
        split_ifs with h1 h0 h0
        · omega
        · subst h1; exfalso; exact hj ⟨0, by simp⟩
        · rw [hc0, sub_zero]
        · rw [sub_zero]
    | d + 2 =>
        rw [faberPoly_succ_succ, sub_mul, coeff_sub, coeff_sub, coeff_sub, mul_comm X,
          coeff_C_mul, finsetSum_coeff, coeff_C]
        have h1 : (faberPoly c (d + 1) * X).coeff j = 0 := by
          cases j with
          | zero => simp
          | succ n =>
              rw [coeff_mul_X]
              refine ih (d + 1) (by omega) n fun hdiv ↦ hj ?_
              obtain ⟨q, hq⟩ := hdiv
              exact ⟨q, by omega⟩
        have h2 : c 0 * (faberPoly c (d + 1)).coeff j = 0 := by
          by_cases hm1 : m ∣ (0 + 1)
          · obtain rfl : m = 1 := Nat.eq_one_of_dvd_one hm1
            exfalso; exact hj ⟨(j : ℤ) - ((d + 2 : ℕ) : ℤ), by simp⟩
          · rw [hc 0 hm1, zero_mul]
        have h3 : (∑ k ∈ Finset.Icc 1 d, (C (c k) * faberPoly c (d + 1 - k)).coeff j) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rw [coeff_C_mul]
          by_cases hmk : m ∣ (k + 1)
          · obtain ⟨r, hr⟩ := hmk
            have hrec : (faberPoly c (d + 1 - k)).coeff j = 0 := by
              refine ih (d + 1 - k) (by omega) j fun hdiv ↦ hj ?_
              obtain ⟨q, hq⟩ := hdiv
              refine ⟨q - (r : ℤ), ?_⟩
              have hsub1 : ((d + 1 - k : ℕ) : ℤ) = (d : ℤ) + 1 - (k : ℤ) := by omega
              have hsub2 : ((d + 2 : ℕ) : ℤ) = (d : ℤ) + 2 := by omega
              have hmul : (m : ℤ) * (r : ℤ) = (k : ℤ) + 1 := by exact_mod_cast hr.symm
              calc (j : ℤ) - ((d + 2 : ℕ) : ℤ)
                  = ((j : ℤ) - ((d + 1 - k : ℕ) : ℤ)) - ((k : ℤ) + 1) := by omega
                _ = (m : ℤ) * q - (m : ℤ) * (r : ℤ) := by rw [hq, hmul]
                _ = (m : ℤ) * (q - (r : ℤ)) := by ring
            rw [hrec, mul_zero]
          · rw [hc k hmk, zero_mul]
        have h4 : (if j = 0 then ((d + 2 : ℕ) : R) * c (d + 1) else 0) = 0 := by
          split_ifs with hj0
          · subst hj0
            by_cases hmd : m ∣ (d + 1 + 1)
            · obtain ⟨q, hq⟩ := hmd
              exfalso; refine hj ⟨-(q : ℤ), ?_⟩
              have hmul : (m : ℤ) * (q : ℤ) = ((d + 2 : ℕ) : ℤ) := by
                exact_mod_cast hq.symm
              rw [mul_neg, hmul]
              simp
            · rw [hc (d + 1) hmd, mul_zero]
          · rfl
        rw [h1, h2, h3, h4, sub_zero, sub_zero, sub_zero]

/-- If the Laurent series coefficients `c : ℕ → R` over a nontrivial commutative ring `R` satisfy
`c k = 0` whenever `¬ (m ∣ (k + 1))` (for `1 ≤ m`), then for any `n : ℕ` and `l < m`, the formal
Faber polynomial `Polynomial.faberPoly c (n * m + l)` factors as `X ^ l * Q.comp (X ^ m)` for a
monic polynomial `Q : R[X]` of degree `n`. -/
theorem exists_monic_comp_pow_faberPoly_of_lacunary {R : Type*} [CommRing R] [Nontrivial R]
    {c : ℕ → R} {m : ℕ} (hm : 1 ≤ m) (hc : ∀ k : ℕ, ¬ (m ∣ (k + 1)) → c k = 0)
    (n : ℕ) {l : ℕ} (hl : l < m) :
    ∃ Q : R[X], Q.Monic ∧ Q.natDegree = n ∧ faberPoly c (n * m + l) = X ^ l * Q.comp (X ^ m) :=
  exists_monic_comp_pow_of_coeff_eq_zero (monic_faberPoly c _) hm hl
    (natDegree_faberPoly c _) (coeff_faberPoly_eq_zero_of_lacunary hm hc (n * m + l))

/-- Specialization of `Polynomial.exists_monic_comp_pow_faberPoly_of_lacunary` to `n = 0`: under
the same lacunarity condition, `Polynomial.faberPoly c l = X ^ l` for every `l < m`. -/
theorem faberPoly_eq_X_pow_of_lacunary {R : Type*} [CommRing R] [Nontrivial R]
    {c : ℕ → R} {m : ℕ} (hm : 1 ≤ m) (hc : ∀ k : ℕ, ¬ (m ∣ (k + 1)) → c k = 0)
    {l : ℕ} (hl : l < m) :
    faberPoly c l = X ^ l := by
  obtain ⟨Q, hQ_mon, hQ_deg, hPQ⟩ := exists_monic_comp_pow_faberPoly_of_lacunary hm hc 0 hl
  rw [zero_mul, zero_add, eq_one_of_monic_natDegree_zero hQ_mon hQ_deg, one_comp, mul_one] at hPQ
  exact hPQ

end FaberRotationalSymmetry

end Polynomial
