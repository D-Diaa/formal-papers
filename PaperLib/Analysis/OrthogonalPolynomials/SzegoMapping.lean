module

public import PaperLib.Analysis.OrthogonalPolynomials.NevaiWeakConvergence
public import PaperLib.Analysis.OrthogonalPolynomials.SzegoMeasureBounds
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Polynomial

/-!
# Szegő Projection and Nevai Class $M(1, 0)$ for Continuous Positive Weights

Constructs Szegő's explicit correspondence between monic orthogonal polynomials on `Circle`
associated with `MeasureTheory.szegoCircleMeasure w` and monic orthogonal polynomials on `[-1, 1]`
with respect to a continuous strictly positive weight `w : ℝ → ℝ`:
1. Realness of `opucPhi (szegoCircleMeasure w) n`, `opucPhiStar (szegoCircleMeasure w) n`, and
   Verblunsky parameters `verblunskyAlpha (szegoCircleMeasure w) n` via conjugation symmetry.
2. Construction of the projected monic orthogonal polynomial `Polynomial.szegoProjPoly` and norm
   `Polynomial.szegoNormSq` via the Chebyshev-Laurent reduction `2 T_n(Re z) = z^n + z^{-n}`,
   identifying them with `gramSchmidtMonicPoly` and `gramSchmidtNormSq`.
3. Exact OPUC expressions for the real three-term recurrence coefficients `monicRecBeta` and
   `monicRecAlpha`, proving `monicRecBeta → 1 / 4` and `monicRecAlpha → 0` from
   `Polynomial.tendsto_norm_verblunskyAlpha_szegoCircleMeasure`.
4. Weak arcsine convergence for every continuous strictly positive weight `w` on `[-1, 1]` via
   `Polynomial.tendsto_integral_orthonormal_sq_mul_weight_arcsine`, together with concrete positive
   and sharpness witnesses.

## Main declarations

* `Polynomial.opucPhi_szegoCircleMeasure_conj`, `Polynomial.opucPhiStar_szegoCircleMeasure_conj`,
  `Polynomial.verblunskyAlpha_szegoCircleMeasure_im_eq_zero`: realness of OPUC data.
* `Polynomial.szegoProjPoly`, `Polynomial.szegoProjPoly_def`, `Polynomial.szegoNormSq`,
  `Polynomial.szegoNormSq_def`, `Polynomial.eval_szegoProjPoly_circle`,
  `Polynomial.isMonicOrthogonalOn_szegoProjPoly`,
  `Polynomial.gramSchmidtMonicPoly_szegoCircleMeasure`,
  `Polynomial.gramSchmidtNormSq_szegoCircleMeasure`: Szegő projection equivalence.
* `Polynomial.tendsto_monicRecBeta_szegoWeight`, `Polynomial.tendsto_monicRecAlpha_szegoWeight`:
  Nevai class `M(1, 0)` convergence `monicRecBeta → 1 / 4` and `monicRecAlpha → 0`.
* `Polynomial.tendsto_integral_orthonormal_sq_mul_continuous_arcsine`,
  `Polynomial.tendsto_integral_orthonormal_sq_mul_continuous_arcsine_Ioc`: weak arcsine limit for
  all continuous strictly positive weights on `[-1, 1]`.
* `Polynomial.tendsto_integral_orthonormal_sq_mul_const_one_arcsine`,
  `Polynomial.not_tendsto_integral_orthonormal_sq_mul_zero_weight`: Legendre witness and zero-weight
  sharpness witness.
-/

public section
noncomputable section

open Complex Filter Finset MeasureTheory Polynomial Real Set Topology

namespace Polynomial

/-! ### Realness of OPUC Data for `szegoCircleMeasure` -/

/-- Under a continuous strictly positive weight `w` on `Set.Icc (-1) 1`, the monic OPUC
`opucPhi (szegoCircleMeasure w) n` is fixed by coefficient-wise complex conjugation. -/
theorem opucPhi_szegoCircleMeasure_conj {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (n : ℕ) :
    (opucPhi (szegoCircleMeasure w) n).map (starRingEnd ℂ) =
      opucPhi (szegoCircleMeasure w) n := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  have hw_nn : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t := fun t ht ↦ (hw_pos t ht).le
  let q : ℂ[X] := (opucPhi μ n).map (starRingEnd ℂ)
  have hq_monic : q.Monic := (opucPhi_monic μ n).map _
  have hq_deg : q.degree = (n : WithBot ℕ) := by
    rw [degree_map_eq_of_injective (RingHom.injective _), degree_opucPhi]
  refine opucPhi_unique hsupp hq_monic hq_deg fun k hk ↦ ?_
  let g : ℂ → ℂ := fun ζ ↦ (opucPhi μ n).eval ζ * starRingEnd ℂ (ζ ^ k)
  have hpt : (fun z : Circle ↦
      q.eval (z : ℂ) * starRingEnd ℂ ((X ^ k : ℂ[X]).eval (z : ℂ))) =
      fun z : Circle ↦ starRingEnd ℂ (g (starRingEnd ℂ (z : ℂ))) := by
    ext z
    have hq_eval :
        q.eval (z : ℂ) = starRingEnd ℂ ((opucPhi μ n).eval (starRingEnd ℂ (z : ℂ))) := by
      dsimp [q]
      rw [eval_map]
      change (opucPhi μ n).eval₂ (starRingEnd ℂ) (z : ℂ) =
        starRingEnd ℂ ((opucPhi μ n).eval₂ (RingHom.id ℂ) (starRingEnd ℂ (z : ℂ)))
      rw [hom_eval₂]
      simp
    simp only [g, hq_eval, eval_pow, eval_X, map_mul, map_pow, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  rw [circlePolyInner_def, hpt, integral_conj, integral_szegoCircleMeasure_star hwc hw_nn g]
  have hinner : circlePolyInner μ (opucPhi μ n) (X ^ k) = 0 := opucPhi_orthog_X_pow hsupp n hk
  have hg : ∫ z : Circle, g (z : ℂ) ∂μ = circlePolyInner μ (opucPhi μ n) (X ^ k) := by
    simp [g, circlePolyInner_def]
  rw [hg, hinner, map_zero]

private lemma coeff_opucPhi_im_eq_zero {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t)
    (n k : ℕ) :
    ((opucPhi (szegoCircleMeasure w) n).coeff k).im = 0 := by
  have h := congrArg (fun p : ℂ[X] ↦ p.coeff k) (opucPhi_szegoCircleMeasure_conj hwc hw_pos n)
  rw [coeff_map] at h
  exact Complex.conj_eq_iff_im.mp h

/-- Under a continuous strictly positive weight `w` on `Set.Icc (-1) 1`, the reversed OPUC
`opucPhiStar (szegoCircleMeasure w) n` has real coefficients. -/
theorem opucPhiStar_szegoCircleMeasure_conj {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (n : ℕ) :
    (opucPhiStar (szegoCircleMeasure w) n).map (starRingEnd ℂ) =
      opucPhiStar (szegoCircleMeasure w) n := by
  ext k
  rw [coeff_map, opucPhiStar_def, coeff_circleStar]
  split_ifs with hk
  · have him : ((opucPhi (szegoCircleMeasure w) n).coeff (n - k)).im = 0 :=
      coeff_opucPhi_im_eq_zero hwc hw_pos n (n - k)
    rw [Complex.conj_eq_iff_im.mpr him, Complex.conj_eq_iff_im.mpr him]
  · simp

/-- Under a continuous strictly positive weight `w` on `Set.Icc (-1) 1`, every Verblunsky
parameter `verblunskyAlpha (szegoCircleMeasure w) n` is real. -/
theorem verblunskyAlpha_szegoCircleMeasure_im_eq_zero {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (n : ℕ) :
    (verblunskyAlpha (szegoCircleMeasure w) n).im = 0 := by
  rw [verblunskyAlpha_def, ← coeff_zero_eq_eval_zero]
  exact coeff_opucPhi_im_eq_zero hwc hw_pos n 0

private lemma verblunskyAlpha_eq_re {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (n : ℕ) :
    verblunskyAlpha (szegoCircleMeasure w) n =
      ((verblunskyAlpha (szegoCircleMeasure w) n).re : ℂ) := by
  apply Complex.ext <;> simp [verblunskyAlpha_szegoCircleMeasure_im_eq_zero hwc hw_pos n]

private lemma one_add_verblunskyAlpha_re_pos {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (m : ℕ) :
    0 < 1 + (verblunskyAlpha (szegoCircleMeasure w) m).re := by
  cases m with
  | zero => simp
  | succ k =>
    let μ := szegoCircleMeasure w
    have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
    have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
    have hnorm := norm_verblunskyAlpha_lt_one hsupp k
    have hre : |((verblunskyAlpha μ (k + 1)).re)| ≤ ‖verblunskyAlpha μ (k + 1)‖ :=
      Complex.abs_re_le_norm _
    linarith [neg_abs_le (verblunskyAlpha μ (k + 1)).re]

/-! ### Circle–Chebyshev Identity and Laurent-to-Real Polynomial Projection -/

private lemma two_mul_T_eval_circle (n : ℕ) (z : Circle) :
    2 * (((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (z : ℂ).re : ℝ) : ℂ) =
      (z : ℂ) ^ n + ((z : ℂ)⁻¹) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one =>
    have hinv : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    rw [Nat.cast_one, Polynomial.Chebyshev.T_one, eval_X, pow_one, pow_one, hinv, Complex.add_conj]
    push_cast; ring
  | more k ih0 ih1 =>
    have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
    have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hcast, Polynomial.Chebyshev.T_add_two, ← hk1]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    have hre : 2 * (((z : ℂ).re : ℝ) : ℂ) = (z : ℂ) + (z : ℂ)⁻¹ := by
      have hinv : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      rw [hinv, Complex.add_conj]
      push_cast; ring
    have hz : (z : ℂ) * (z : ℂ)⁻¹ = 1 := mul_inv_cancel₀ z.coe_ne_zero
    calc
      2 * ((2 : ℂ) * ((z : ℂ).re : ℂ) *
            (((Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval (z : ℂ).re : ℝ) : ℂ) -
          (((Polynomial.Chebyshev.T ℝ (k : ℕ)).eval (z : ℂ).re : ℝ) : ℂ))
          = (2 * ((z : ℂ).re : ℂ)) *
              (2 * (((Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval (z : ℂ).re : ℝ) : ℂ)) -
            2 * (((Polynomial.Chebyshev.T ℝ (k : ℕ)).eval (z : ℂ).re : ℝ) : ℂ) := by ring
      _ = ((z : ℂ) + (z : ℂ)⁻¹) * ((z : ℂ) ^ (k + 1) + ((z : ℂ)⁻¹) ^ (k + 1)) -
            ((z : ℂ) ^ k + ((z : ℂ)⁻¹) ^ k) := by rw [hre, ih1, ih0]
      _ = (z : ℂ) ^ (k + 2) + ((z : ℂ)⁻¹) ^ (k + 2) +
            ((z : ℂ) * (z : ℂ)⁻¹ - 1) * ((z : ℂ) ^ k + ((z : ℂ)⁻¹) ^ k) := by
          rw [pow_succ (z : ℂ) (k + 1), pow_succ ((z : ℂ)⁻¹) (k + 1),
            pow_succ (z : ℂ) k, pow_succ ((z : ℂ)⁻¹) k]
          ring
      _ = (z : ℂ) ^ (k + 2) + ((z : ℂ)⁻¹) ^ (k + 2) := by rw [hz, sub_self, zero_mul, add_zero]

private noncomputable def laurentToRealPoly (n : ℕ) (F : ℂ[X]) : ℝ[X] :=
  C (F.coeff n).re +
    ∑ j ∈ Finset.range n,
      C (2 * (F.coeff j).re) * Polynomial.Chebyshev.T ℝ ((n - j : ℕ) : ℤ)

private lemma degree_laurentToRealPoly_le (n : ℕ) (F : ℂ[X]) :
    (laurentToRealPoly n F).degree ≤ (n : WithBot ℕ) := by
  refine (degree_add_le _ _).trans
    (max_le (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))) ?_)
  refine (degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (degree_mul_le _ _).trans ?_
  rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
  exact (add_le_add degree_C_le le_rfl).trans
    (by simp [Nat.sub_le n j])

private lemma coeff_laurentToRealPoly_self (n : ℕ) (F : ℂ[X]) :
    (laurentToRealPoly n F).coeff n = 2 ^ n * (F.coeff 0).re := by
  dsimp only [laurentToRealPoly]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_add, coeff_C_of_ne_zero (Nat.succ_ne_zero m), zero_add, finsetSum_coeff,
      Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range m,
        (C (2 * (F.coeff (j + 1)).re) *
          Polynomial.Chebyshev.T ℝ ((m + 1 - (j + 1) : ℕ) : ℤ)).coeff (m + 1) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [coeff_C_mul]
      have hlt : m + 1 - (j + 1) < m + 1 := by omega
      have hdeg : (Polynomial.Chebyshev.T ℝ ((m + 1 - (j + 1) : ℕ) : ℤ)).degree <
          ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
        exact WithBot.coe_lt_coe.mpr hlt
      rw [coeff_eq_zero_of_degree_lt hdeg, mul_zero]
    rw [htail, zero_add, Nat.sub_zero, coeff_C_mul]
    have hlead : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).coeff (m + 1) = 2 ^ m := by
      have hlc : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).leadingCoeff = 2 ^ m := by
        rw [Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, Nat.add_sub_cancel]
      simpa [Polynomial.leadingCoeff, Polynomial.Chebyshev.natDegree_T,
        show ((m : ℤ) + 1).natAbs = m + 1 by omega] using hlc
    rw [hlead]
    ring

private lemma eval_laurentToRealPoly_circle {n : ℕ} {F : ℂ[X]}
    (hdeg : F.degree ≤ ((2 * n : ℕ) : WithBot ℕ))
    (hconj : F.map (starRingEnd ℂ) = F) (hpal : circleStar (2 * n) F = F) (z : Circle) :
    (((laurentToRealPoly n F).eval (z : ℂ).re : ℝ) : ℂ) =
      ((z : ℂ)⁻¹) ^ n * F.eval (z : ℂ) := by
  have hreal : ∀ k : ℕ, ((F.coeff k).re : ℂ) = F.coeff k := fun k ↦ by
    have hck := congrArg (fun p : ℂ[X] ↦ p.coeff k) hconj
    rw [coeff_map] at hck
    exact Complex.conj_eq_iff_re.mp hck
  have hsymm : ∀ j < n, F.coeff (2 * n - j) = F.coeff j := fun j hj ↦ by
    have hcp := congrArg (fun p : ℂ[X] ↦ p.coeff j) hpal
    rw [coeff_circleStar, ite_eq_left (by omega)] at hcp
    have hck := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * n - j)) hconj
    rw [coeff_map] at hck
    exact hck.symm.trans hcp
  have hF_sum : F = ∑ k ∈ Finset.range (2 * n + 1), C (F.coeff k) * X ^ k := by
    ext m
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (Nat.lt_of_not_le hm)))
  have hsplit : ∀ g : ℕ → ℂ,
      ∑ k ∈ Finset.range (2 * n + 1), g k =
        g n + ∑ j ∈ Finset.range n, (g j + g (2 * n - j)) := fun g ↦ by
    rw [show 2 * n + 1 = n + (1 + n) by omega, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_range_one, add_zero]
    have href : ∑ j ∈ Finset.range n, g (n + (1 + j)) =
        ∑ j ∈ Finset.range n, g (2 * n - j) := by
      rw [← Finset.sum_range_reflect (fun j ↦ g (n + (1 + j))) n]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < n := Finset.mem_range.mp hj
      congr 1
      omega
    rw [href, Finset.sum_add_distrib]
    ring
  have hL : (((laurentToRealPoly n F).eval (z : ℂ).re : ℝ) : ℂ) =
      F.coeff n + ∑ j ∈ Finset.range n,
        F.coeff j * ((z : ℂ) ^ (n - j) + ((z : ℂ)⁻¹) ^ (n - j)) := by
    dsimp [laurentToRealPoly]
    simp only [eval_add, eval_C, eval_finsetSum, eval_mul, Complex.ofReal_add,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, hreal]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      2 * F.coeff j * (((Polynomial.Chebyshev.T ℝ ((n - j : ℕ) : ℤ)).eval (z : ℂ).re : ℝ) : ℂ)
          = F.coeff j *
              (2 * (((Polynomial.Chebyshev.T ℝ ((n - j : ℕ) : ℤ)).eval (z : ℂ).re : ℝ) : ℂ)) := by
            ring
      _ = F.coeff j * ((z : ℂ) ^ (n - j) + ((z : ℂ)⁻¹) ^ (n - j)) := by
            rw [two_mul_T_eval_circle (n - j) z]
  have hR : ((z : ℂ)⁻¹) ^ n * F.eval (z : ℂ) =
      F.coeff n + ∑ j ∈ Finset.range n,
        F.coeff j * ((z : ℂ) ^ (n - j) + ((z : ℂ)⁻¹) ^ (n - j)) := by
    conv_lhs => rhs; rw [hF_sum, eval_finsetSum]
    simp_rw [eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.mul_sum, hsplit]
    have hmid : ((z : ℂ)⁻¹) ^ n * (F.coeff n * (z : ℂ) ^ n) = F.coeff n := by
      have hz : (z : ℂ)⁻¹ * (z : ℂ) = 1 := inv_mul_cancel₀ z.coe_ne_zero
      calc
        ((z : ℂ)⁻¹) ^ n * (F.coeff n * (z : ℂ) ^ n)
            = F.coeff n * ((z : ℂ)⁻¹ * (z : ℂ)) ^ n := by rw [mul_pow]; ring
        _ = F.coeff n := by rw [hz, one_pow, mul_one]
    rw [hmid]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < n := Finset.mem_range.mp hj
    have hz1 : ((z : ℂ)⁻¹) ^ n * (z : ℂ) ^ j = ((z : ℂ)⁻¹) ^ (n - j) := by
      have hz : (z : ℂ)⁻¹ * (z : ℂ) = 1 := inv_mul_cancel₀ z.coe_ne_zero
      nth_rw 1 [show n = (n - j) + j by omega]
      rw [pow_add, mul_assoc, ← mul_pow, hz, one_pow, mul_one]
    have hz2 : ((z : ℂ)⁻¹) ^ n * (z : ℂ) ^ (2 * n - j) = (z : ℂ) ^ (n - j) := by
      have hz : (z : ℂ)⁻¹ * (z : ℂ) = 1 := inv_mul_cancel₀ z.coe_ne_zero
      rw [show 2 * n - j = n + (n - j) by omega, pow_add, ← mul_assoc, ← mul_pow, hz, one_pow,
        one_mul]
    rw [hsymm j hj']
    calc
      ((z : ℂ)⁻¹) ^ n * (F.coeff j * (z : ℂ) ^ j) +
          ((z : ℂ)⁻¹) ^ n * (F.coeff j * (z : ℂ) ^ (2 * n - j))
          = F.coeff j * (((z : ℂ)⁻¹) ^ n * (z : ℂ) ^ (2 * n - j) +
              ((z : ℂ)⁻¹) ^ n * (z : ℂ) ^ j) := by ring
      _ = F.coeff j * ((z : ℂ) ^ (n - j) + ((z : ℂ)⁻¹) ^ (n - j)) := by rw [hz1, hz2]
  rw [hL, hR]

/-! ### Szegő Projection Monic Orthogonal Polynomials -/

/-- The `n`-th monic orthogonal polynomial on `[-1, 1]` obtained by Szegő projection from
`opucPhi μ (2 * n) + opucPhiStar μ (2 * n)`. -/
@[expose] def szegoProjPoly (μ : Measure Circle) (n : ℕ) : ℝ[X] :=
  let F : ℂ[X] := opucPhi μ (2 * n) + opucPhiStar μ (2 * n)
  C ((2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re))⁻¹) *
    (C (F.coeff n).re +
      ∑ j ∈ Finset.range n, C (2 * (F.coeff j).re) * Polynomial.Chebyshev.T ℝ ((n - j : ℕ) : ℤ))

/-- Definitional unfolding of `Polynomial.szegoProjPoly`. -/
theorem szegoProjPoly_def (μ : Measure Circle) (n : ℕ) :
    szegoProjPoly μ n =
      let F : ℂ[X] := opucPhi μ (2 * n) + opucPhiStar μ (2 * n)
      C ((2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re))⁻¹) *
        (C (F.coeff n).re +
          ∑ j ∈ Finset.range n,
            C (2 * (F.coeff j).re) * Polynomial.Chebyshev.T ℝ ((n - j : ℕ) : ℤ)) :=
  rfl

/-- The squared `L²([-1, 1], w)` norm associated with `Polynomial.szegoProjPoly`. -/
@[expose] def szegoNormSq (μ : Measure Circle) (n : ℕ) : ℝ :=
  2 * opucNormSq μ (2 * n) / (2 ^ (2 * n) * (1 + (verblunskyAlpha μ (2 * n)).re))

/-- Definitional unfolding of `Polynomial.szegoNormSq`. -/
theorem szegoNormSq_def (μ : Measure Circle) (n : ℕ) :
    szegoNormSq μ n =
      2 * opucNormSq μ (2 * n) / (2 ^ (2 * n) * (1 + (verblunskyAlpha μ (2 * n)).re)) :=
  rfl

private lemma szegoProjPoly_eq_C_mul_laurentToRealPoly (μ : Measure Circle) (n : ℕ) :
    szegoProjPoly μ n =
      C ((2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re))⁻¹) *
        laurentToRealPoly n (opucPhi μ (2 * n) + opucPhiStar μ (2 * n)) :=
  rfl

/-- Evaluation of `Polynomial.szegoProjPoly (szegoCircleMeasure w) n` at `Re z` on `Circle` in terms
of `Φ_{2n} + Φ_{2n}^*`. -/
theorem eval_szegoProjPoly_circle {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t)
    (n : ℕ) (z : Circle) :
    (((szegoProjPoly (szegoCircleMeasure w) n).eval (z : ℂ).re : ℝ) : ℂ) =
      (((2 ^ n * (1 + (verblunskyAlpha (szegoCircleMeasure w) (2 * n)).re))⁻¹ : ℝ) : ℂ) *
        (((z : ℂ)⁻¹) ^ n *
          (opucPhi (szegoCircleMeasure w) (2 * n) +
            opucPhiStar (szegoCircleMeasure w) (2 * n)).eval (z : ℂ)) := by
  let μ := szegoCircleMeasure w
  let F : ℂ[X] := opucPhi μ (2 * n) + opucPhiStar μ (2 * n)
  have hdeg : F.degree ≤ ((2 * n : ℕ) : WithBot ℕ) :=
    (degree_add_le _ _).trans
      (max_le (degree_opucPhi μ (2 * n)).le (degree_opucPhiStar_le μ (2 * n)))
  have hconj : F.map (starRingEnd ℂ) = F := by
    dsimp [F]
    rw [Polynomial.map_add, opucPhi_szegoCircleMeasure_conj hwc hw_pos (2 * n),
      opucPhiStar_szegoCircleMeasure_conj hwc hw_pos (2 * n)]
  have hpal : circleStar (2 * n) F = F := by
    dsimp [F]
    rw [circleStar_add, ← opucPhiStar_def, opucPhiStar_def μ (2 * n),
      circleStar_circleStar (degree_opucPhi μ (2 * n)).le, add_comm]
  rw [szegoProjPoly_eq_C_mul_laurentToRealPoly, eval_mul, eval_C, Complex.ofReal_mul,
    eval_laurentToRealPoly_circle hdeg hconj hpal z]

private lemma circlePolyInner_opucPhi_X_pow_self {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (m : ℕ) :
    circlePolyInner μ (opucPhi μ m) (X ^ m) = (opucNormSq μ m : ℂ) := by
  rw [← circlePolyInner_conj_symm, ← opucPhi_inner_self_eq_X_pow hsupp m, ← coe_opucNormSq]
  simp

private lemma circlePolyInner_opucPhi_opucPhiStar {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (m : ℕ) :
    circlePolyInner μ (opucPhi μ m) (opucPhiStar μ m) =
      verblunskyAlpha μ m * (opucNormSq μ m : ℂ) := by
  let R : ℂ[X] := opucPhiStar μ m - C (starRingEnd ℂ (verblunskyAlpha μ m)) * X ^ m
  have hR_deg : R.degree < (m : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    dsimp only [R]
    rw [coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases eq_or_ne k m with rfl | hkm
    · rw [coeff_opucPhiStar_self, ite_eq_left rfl, mul_one, sub_self]
    · have hm_lt : m < k := Nat.lt_of_le_of_ne hk (Ne.symm hkm)
      have hdeg1 : (opucPhiStar μ m).degree < (k : WithBot ℕ) :=
        lt_of_le_of_lt (degree_opucPhiStar_le μ m) (WithBot.coe_lt_coe.mpr hm_lt)
      rw [coeff_eq_zero_of_degree_lt hdeg1, ite_eq_right hkm, mul_zero, sub_zero]
  have hstar_eq : opucPhiStar μ m = C (starRingEnd ℂ (verblunskyAlpha μ m)) * X ^ m + R := by
    simp [R]
  rw [hstar_eq, circlePolyInner_add_right, circlePolyInner_C_mul_right,
    opucPhi_orthog_of_degree_lt hsupp m hR_deg, add_zero,
    RingHomCompTriple.comp_apply, RingHom.id_apply, circlePolyInner_opucPhi_X_pow_self hsupp m]

private lemma circlePolyInner_opucPhi_add_star_self {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (m : ℕ) :
    circlePolyInner (szegoCircleMeasure w)
        (opucPhi (szegoCircleMeasure w) m + opucPhiStar (szegoCircleMeasure w) m)
        (opucPhi (szegoCircleMeasure w) m + opucPhiStar (szegoCircleMeasure w) m) =
      ((2 * (1 + (verblunskyAlpha (szegoCircleMeasure w) m).re) *
          opucNormSq (szegoCircleMeasure w) m : ℝ) : ℂ) := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  have hα := verblunskyAlpha_eq_re hwc hw_pos m
  have hcross1 : circlePolyInner μ (opucPhi μ m) (opucPhiStar μ m) =
      ((verblunskyAlpha μ m).re : ℂ) * (opucNormSq μ m : ℂ) := by
    rw [circlePolyInner_opucPhi_opucPhiStar hsupp m]
    dsimp only [μ]
    nth_rw 1 [hα]
  have hcross2 : circlePolyInner μ (opucPhiStar μ m) (opucPhi μ m) =
      ((verblunskyAlpha μ m).re : ℂ) * (opucNormSq μ m : ℂ) := by
    rw [← circlePolyInner_conj_symm, hcross1]
    simp only [map_mul, Complex.conj_ofReal]
  rw [circlePolyInner_add_left, circlePolyInner_add_right, circlePolyInner_add_right,
    circlePolyInner_opucPhiStar_self, ← coe_opucNormSq, hcross1, hcross2]
  push_cast
  ring

private lemma integral_T_mul_szegoProjPoly_eq_zero {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t)
    {k n : ℕ} (hk : k < n) :
    ∫ t in Set.Icc (-1) 1,
      (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t *
        (szegoProjPoly (szegoCircleMeasure w) n).eval t * w t = 0 := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  have hw_nn : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t := fun t ht ↦ (hw_pos t ht).le
  have hcont : ContinuousOn
      (fun t ↦ (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t * (szegoProjPoly μ n).eval t)
      (Set.Icc (-1) 1) :=
    ((Polynomial.Chebyshev.T ℝ (k : ℤ)).continuous.mul (szegoProjPoly μ n).continuous).continuousOn
  rw [← integral_szegoCircleMeasure_Icc hwc hw_nn hcont]
  let c : ℂ := (((2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re))⁻¹ : ℝ) : ℂ)
  let F : ℂ[X] := opucPhi μ (2 * n) + opucPhiStar μ (2 * n)
  have hinner0 : circlePolyInner μ F (X ^ (n - k) + X ^ (n + k)) = 0 := by
    have hk1 : 1 ≤ n - k := by omega
    have hk2 : n - k < 2 * n := by omega
    have hk3 : 1 ≤ n + k := by omega
    have hk4 : n + k < 2 * n := by omega
    simp only [F, circlePolyInner_add_left, circlePolyInner_add_right,
      opucPhi_orthog_X_pow hsupp (2 * n) hk2, opucPhi_orthog_X_pow hsupp (2 * n) hk4,
      opucPhiStar_orthog_X_pow hsupp (2 * n) hk1 hk2.le,
      opucPhiStar_orthog_X_pow hsupp (2 * n) hk3 hk4.le, add_zero]
  have hpt : (fun z : Circle ↦
      (((2 : ℝ) * ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (z : ℂ).re *
          (szegoProjPoly μ n).eval (z : ℂ).re) : ℝ) : ℂ)) =
      fun z : Circle ↦
        c * (F.eval (z : ℂ) * starRingEnd ℂ ((X ^ (n - k) + X ^ (n + k)).eval (z : ℂ))) := by
    ext z
    have hinv : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    have hpow1 : starRingEnd ℂ ((z : ℂ) ^ (n - k)) = ((z : ℂ)⁻¹) ^ n * (z : ℂ) ^ k := by
      rw [map_pow, ← hinv]
      have hz : (z : ℂ)⁻¹ * (z : ℂ) = 1 := inv_mul_cancel₀ z.coe_ne_zero
      have hn : n = (n - k) + k := by omega
      calc
        ((z : ℂ)⁻¹) ^ (n - k) = ((z : ℂ)⁻¹) ^ (n - k) * ((z : ℂ)⁻¹ * (z : ℂ)) ^ k := by
          rw [hz, one_pow, mul_one]
        _ = ((z : ℂ)⁻¹) ^ n * (z : ℂ) ^ k := by
          rw [mul_pow, ← mul_assoc, ← pow_add, ← hn]
    have hpow2 : starRingEnd ℂ ((z : ℂ) ^ (n + k)) = ((z : ℂ)⁻¹) ^ n * ((z : ℂ)⁻¹) ^ k := by
      rw [map_pow, ← hinv, pow_add]
    have hev_p := eval_szegoProjPoly_circle hwc hw_pos n z
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, eval_add, eval_pow, eval_X, map_add,
      hpow1, hpow2]
    rw [hev_p]
    have hT := two_mul_T_eval_circle k z
    calc
      2 * ((((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (z : ℂ).re : ℝ) : ℂ) *
          (c * (((z : ℂ)⁻¹) ^ n * F.eval (z : ℂ))))
          = c * (F.eval (z : ℂ) *
              (((z : ℂ)⁻¹) ^ n *
                (2 * (((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (z : ℂ).re : ℝ) : ℂ)))) := by
            ring
      _ = c * (F.eval (z : ℂ) *
              (((z : ℂ)⁻¹) ^ n * ((z : ℂ) ^ k + ((z : ℂ)⁻¹) ^ k))) := by rw [hT]
      _ = c * (F.eval (z : ℂ) * (((z : ℂ)⁻¹) ^ n * (z : ℂ) ^ k +
              ((z : ℂ)⁻¹) ^ n * ((z : ℂ)⁻¹) ^ k)) := by ring
  have hint_c : (∫ z : Circle,
      (((2 : ℝ) * ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (z : ℂ).re *
        (szegoProjPoly μ n).eval (z : ℂ).re) : ℝ) : ℂ) ∂μ) = 0 := by
    rw [hpt, integral_const_mul]
    have heq : ∫ z : Circle,
        F.eval (z : ℂ) * starRingEnd ℂ ((X ^ (n - k) + X ^ (n + k)).eval (z : ℂ)) ∂μ =
        circlePolyInner μ F (X ^ (n - k) + X ^ (n + k)) := rfl
    rw [heq, hinner0, mul_zero]
  have hint_real :
      (∫ z : Circle,
          (((2 : ℝ) * ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (z : ℂ).re *
            (szegoProjPoly μ n).eval (z : ℂ).re) : ℝ) : ℂ) ∂μ) =
        (((∫ z : Circle,
            (2 : ℝ) * ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (z : ℂ).re *
              (szegoProjPoly μ n).eval (z : ℂ).re) ∂μ : ℝ)) : ℂ) :=
    integral_ofReal
  rw [hint_real] at hint_c
  have hzero : ∫ z : Circle,
      (2 : ℝ) * ((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (z : ℂ).re *
        (szegoProjPoly μ n).eval (z : ℂ).re) ∂μ = 0 := by
    exact_mod_cast hint_c
  rw [MeasureTheory.integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

private lemma integral_poly_mul_szegoProjPoly_eq_zero {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t)
    {n : ℕ} :
    ∀ d : ℕ, d < n → ∀ Q : ℝ[X], Q.natDegree ≤ d →
      ∫ t in Set.Icc (-1) 1,
        Q.eval t * (szegoProjPoly (szegoCircleMeasure w) n).eval t * w t = 0 := by
  let μ := szegoCircleMeasure w
  intro d hd Q hQd
  induction d generalizing Q with
  | zero =>
    have hQ0 : Q.natDegree = 0 := Nat.le_zero.mp hQd
    have hQeq : Q = C (Q.coeff 0) * Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ) := by
      rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one]
      exact eq_C_of_natDegree_eq_zero hQ0
    rw [hQeq]
    have hfun : (fun t : ℝ ↦
        (C (Q.coeff 0) * Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t *
          (szegoProjPoly μ n).eval t * w t) =
        fun t ↦ Q.coeff 0 *
          ((Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval t *
            (szegoProjPoly μ n).eval t * w t) := by
      ext t; simp; ring
    rw [hfun, MeasureTheory.integral_const_mul]
    have hT0 := integral_T_mul_szegoProjPoly_eq_zero hwc hw_pos hd
    dsimp only [μ]
    rw [hT0, mul_zero]
  | succ m ih =>
    by_cases hlt : Q.natDegree ≤ m
    · exact ih (Nat.lt_of_succ_lt hd) Q hlt
    · have hQ_deg : Q.natDegree = m + 1 := by omega
      have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_deg
      let T_d := Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)
      have hnat_abs : ((m + 1 : ℕ) : ℤ).natAbs = m + 1 := Int.natAbs_natCast _
      have hT_deg : T_d.natDegree = m + 1 := by
        dsimp [T_d]
        rw [Polynomial.Chebyshev.natDegree_T, show ((m : ℤ) + 1).natAbs = m + 1 by omega]
      have hT_lead : T_d.leadingCoeff = 2 ^ m := by
        dsimp [T_d]
        rw [Polynomial.Chebyshev.leadingCoeff_T, show ((m : ℤ) + 1).natAbs = m + 1 by omega,
          Nat.add_sub_cancel]
      have hT_ne : T_d.leadingCoeff ≠ 0 := by rw [hT_lead]; positivity
      let c : ℝ := Q.leadingCoeff / T_d.leadingCoeff
      let Q' : ℝ[X] := Q - C c * T_d
      have hQ'_deg : Q'.natDegree ≤ m := by
        by_cases h0 : Q' = 0
        · simp [h0]
        · have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hQ_ne) hT_ne
          have hdeg_CT : (C c * T_d).natDegree = m + 1 := by
            rw [natDegree_C_mul hc0, hT_deg]
          have hCT_ne : C c * T_d ≠ 0 := fun hct0 ↦ by simp [hct0] at hdeg_CT
          have hdeg_eq : Q.degree = (C c * T_d).degree := by
            rw [degree_eq_natDegree hQ_ne, degree_eq_natDegree hCT_ne, hQ_deg, hdeg_CT]
          have hlead_eq : Q.leadingCoeff = (C c * T_d).leadingCoeff := by
            rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hT_ne]
          have hdeg_lt : Q'.degree < Q.degree := degree_sub_lt_left hdeg_eq hQ_ne hlead_eq
          have hnd_lt : Q'.natDegree < Q.natDegree := by
            rw [degree_eq_natDegree h0, degree_eq_natDegree hQ_ne] at hdeg_lt
            exact_mod_cast hdeg_lt
          omega
      have hQ_eq : Q = Q' + C c * T_d := by simp [Q']
      have hint1 : MeasureTheory.IntegrableOn
          (fun t ↦ Q'.eval t * (szegoProjPoly μ n).eval t * w t) (Set.Icc (-1) 1) :=
        (((Q'.continuous.mul (szegoProjPoly μ n).continuous).continuousOn).mul hwc).integrableOn_Icc
      have hint2 : MeasureTheory.IntegrableOn
          (fun t ↦ (C c * T_d).eval t * (szegoProjPoly μ n).eval t * w t) (Set.Icc (-1) 1) :=
        ((((C c * T_d).continuous.mul
          (szegoProjPoly μ n).continuous).continuousOn).mul hwc).integrableOn_Icc
      have hadd : (fun t ↦ Q.eval t * (szegoProjPoly μ n).eval t * w t) =
          fun t ↦ Q'.eval t * (szegoProjPoly μ n).eval t * w t +
            (C c * T_d).eval t * (szegoProjPoly μ n).eval t * w t := by
        ext t; rw [hQ_eq]; simp [add_mul]
      rw [hadd, MeasureTheory.integral_add hint1 hint2, ih (Nat.lt_of_succ_lt hd) Q' hQ'_deg,
        zero_add]
      have hfun2 : (fun t ↦ (C c * T_d).eval t * (szegoProjPoly μ n).eval t * w t) =
          fun t ↦ c * (T_d.eval t * (szegoProjPoly μ n).eval t * w t) := by
        ext t; simp [mul_assoc]
      rw [hfun2, MeasureTheory.integral_const_mul]
      have hTd := integral_T_mul_szegoProjPoly_eq_zero hwc hw_pos hd
      dsimp only [μ, T_d]
      rw [hTd, mul_zero]

private lemma integral_szegoProjPoly_sq {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (n : ℕ) :
    ∫ t in Set.Icc (-1) 1,
      ((szegoProjPoly (szegoCircleMeasure w) n).eval t) ^ 2 * w t =
      szegoNormSq (szegoCircleMeasure w) n := by
  let μ := szegoCircleMeasure w
  have hw_nn : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t := fun t ht ↦ (hw_pos t ht).le
  have hcont : ContinuousOn (fun t ↦ ((szegoProjPoly μ n).eval t) ^ 2) (Set.Icc (-1) 1) :=
    ((szegoProjPoly μ n).continuous.pow 2).continuousOn
  rw [← integral_szegoCircleMeasure_Icc hwc hw_nn hcont]
  let a : ℝ := 2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re)
  have ha_pos : 0 < a := mul_pos (by positivity) (one_add_verblunskyAlpha_re_pos hwc hw_pos (2 * n))
  let F : ℂ[X] := opucPhi μ (2 * n) + opucPhiStar μ (2 * n)
  have hcoe_int :
      (∫ z : Circle, (((szegoProjPoly μ n).eval (z : ℂ).re ^ 2 : ℝ) : ℂ) ∂μ) =
        (((∫ z : Circle, ((szegoProjPoly μ n).eval (z : ℂ).re) ^ 2 ∂μ : ℝ)) : ℂ) :=
    integral_ofReal
  have hcoe_eq :
      ((∫ z : Circle, ((szegoProjPoly μ n).eval (z : ℂ).re) ^ 2 ∂μ : ℝ) : ℂ) =
        (((a⁻¹ ^ 2 : ℝ) : ℂ) * circlePolyInner μ F F) := by
    rw [← hcoe_int]
    conv_rhs => rw [circlePolyInner_def, ← integral_const_mul]
    congr 1
    ext z
    have hev := eval_szegoProjPoly_circle hwc hw_pos n z
    have hsq : (((szegoProjPoly μ n).eval (z : ℂ).re ^ 2 : ℝ) : ℂ) =
        (((szegoProjPoly μ n).eval (z : ℂ).re : ℝ) : ℂ) *
          starRingEnd ℂ (((szegoProjPoly μ n).eval (z : ℂ).re : ℝ) : ℂ) := by
      simp [sq]
    have hz1 : ((z : ℂ)⁻¹) ^ n * starRingEnd ℂ (((z : ℂ)⁻¹) ^ n) = 1 := by
      have hinv : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      have hinv_c : starRingEnd ℂ ((z : ℂ)⁻¹) = (z : ℂ) := by rw [hinv]; simp
      rw [map_pow, hinv_c, ← mul_pow, inv_mul_cancel₀ z.coe_ne_zero, one_pow]
    rw [hsq, hev, map_mul, map_mul, Complex.conj_ofReal]
    calc
      ((a⁻¹ : ℝ) : ℂ) * (((z : ℂ)⁻¹) ^ n * F.eval (z : ℂ)) *
          (((a⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (((z : ℂ)⁻¹) ^ n) * starRingEnd ℂ (F.eval (z : ℂ))))
          = (((a⁻¹ ^ 2 : ℝ) : ℂ) *
              (((z : ℂ)⁻¹) ^ n * starRingEnd ℂ (((z : ℂ)⁻¹) ^ n))) *
              (F.eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))) := by push_cast; ring
      _ = ((a⁻¹ ^ 2 : ℝ) : ℂ) * (F.eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))) := by
          rw [hz1, mul_one]
  rw [circlePolyInner_opucPhi_add_star_self hwc hw_pos (2 * n)] at hcoe_eq
  have hreal : ∫ z : Circle, ((szegoProjPoly μ n).eval (z : ℂ).re) ^ 2 ∂μ =
      a⁻¹ ^ 2 * (2 * (1 + (verblunskyAlpha μ (2 * n)).re) * opucNormSq μ (2 * n)) := by
    exact_mod_cast hcoe_eq
  rw [hreal, szegoNormSq_def]
  have hpos1 : 0 < 1 + (verblunskyAlpha μ (2 * n)).re :=
    one_add_verblunskyAlpha_re_pos hwc hw_pos (2 * n)
  dsimp only [μ, a] at hpos1 ⊢
  have hpow : (2 ^ n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * n) := by ring
  field_simp [hpos1.ne']
  rw [hpow]; ring

private lemma natDegree_szegoProjPoly {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (n : ℕ) :
    (szegoProjPoly (szegoCircleMeasure w) n).natDegree = n := by
  let μ := szegoCircleMeasure w
  let F : ℂ[X] := opucPhi μ (2 * n) + opucPhiStar μ (2 * n)
  have hF0 : (F.coeff 0).re = 1 + (verblunskyAlpha μ (2 * n)).re := by
    dsimp only [F]
    rw [coeff_add, Complex.add_re, coeff_zero_eq_eval_zero, eval_zero_opucPhi,
      coeff_zero_eq_eval_zero, eval_zero_opucPhiStar, Complex.one_re, add_comm]
  have hL_deg : (laurentToRealPoly n F).degree ≤ (n : WithBot ℕ) :=
    degree_laurentToRealPoly_le n F
  have hL_coeff : (laurentToRealPoly n F).coeff n =
      2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re) := by
    rw [coeff_laurentToRealPoly_self, hF0]
  have hc_pos : 0 < 2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re) :=
    mul_pos (by positivity) (one_add_verblunskyAlpha_re_pos hwc hw_pos (2 * n))
  have hL_nd : (laurentToRealPoly n F).natDegree = n :=
    le_antisymm (natDegree_le_of_degree_le hL_deg)
      (le_natDegree_of_ne_zero (by rw [hL_coeff]; exact hc_pos.ne'))
  rw [szegoProjPoly_eq_C_mul_laurentToRealPoly, natDegree_C_mul (inv_ne_zero hc_pos.ne'), hL_nd]

/-- For every continuous strictly positive weight `w` on `Set.Icc (-1) 1`,
`Polynomial.szegoProjPoly (szegoCircleMeasure w)` and
`Polynomial.szegoNormSq (szegoCircleMeasure w)` form a monic orthogonal polynomial system for `w` on
`Set.Icc (-1) 1`. -/
theorem isMonicOrthogonalOn_szegoProjPoly {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    IsMonicOrthogonalOn (Set.Icc (-1) 1) w
      (szegoProjPoly (szegoCircleMeasure w)) (szegoNormSq (szegoCircleMeasure w)) where
  monic n := by
    let μ := szegoCircleMeasure w
    let F : ℂ[X] := opucPhi μ (2 * n) + opucPhiStar μ (2 * n)
    have hF0 : (F.coeff 0).re = 1 + (verblunskyAlpha μ (2 * n)).re := by
      dsimp only [F]
      rw [coeff_add, Complex.add_re, coeff_zero_eq_eval_zero, eval_zero_opucPhi,
        coeff_zero_eq_eval_zero, eval_zero_opucPhiStar, Complex.one_re, add_comm]
    have hL_coeff : (laurentToRealPoly n F).coeff n =
        2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re) := by
      rw [coeff_laurentToRealPoly_self, hF0]
    have hc_pos : 0 < 2 ^ n * (1 + (verblunskyAlpha μ (2 * n)).re) :=
      mul_pos (by positivity) (one_add_verblunskyAlpha_re_pos hwc hw_pos (2 * n))
    rw [Monic, leadingCoeff, natDegree_szegoProjPoly hwc hw_pos n,
      szegoProjPoly_eq_C_mul_laurentToRealPoly, coeff_C_mul, hL_coeff, inv_mul_cancel₀ hc_pos.ne']
  natDegree := natDegree_szegoProjPoly hwc hw_pos
  integrable m n :=
    ((((szegoProjPoly (szegoCircleMeasure w) m).continuous.mul
      (szegoProjPoly (szegoCircleMeasure w) n).continuous).continuousOn).mul hwc).integrableOn_Icc
  integrable_mul_x m n :=
    (((((continuous_id.mul (szegoProjPoly (szegoCircleMeasure w) m).continuous).mul
      (szegoProjPoly (szegoCircleMeasure w) n).continuous).continuousOn).mul hwc)).integrableOn_Icc
  normSq_pos n := by
    let μ := szegoCircleMeasure w
    have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
    have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
    rw [szegoNormSq_def]
    exact div_pos (mul_pos two_pos (opucNormSq_pos hsupp (2 * n)))
      (mul_pos (by positivity) (one_add_verblunskyAlpha_re_pos hwc hw_pos (2 * n)))
  ortho m n := by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne]
      exact integral_poly_mul_szegoProjPoly_eq_zero hwc hw_pos m hlt
        (szegoProjPoly _ m) (natDegree_szegoProjPoly hwc hw_pos m).le
    · rw [ite_eq_left rfl]
      simpa only [sq] using integral_szegoProjPoly_sq hwc hw_pos m
    · rw [ite_eq_right hgt.ne']
      have hcomm : (fun t ↦ (szegoProjPoly (szegoCircleMeasure w) m).eval t *
          (szegoProjPoly (szegoCircleMeasure w) n).eval t * w t) =
          fun t ↦ (szegoProjPoly (szegoCircleMeasure w) n).eval t *
            (szegoProjPoly (szegoCircleMeasure w) m).eval t * w t := by
        ext t; ring
      rw [hcomm]
      exact integral_poly_mul_szegoProjPoly_eq_zero hwc hw_pos n hgt
        (szegoProjPoly _ n) (natDegree_szegoProjPoly hwc hw_pos n).le

private lemma integrableOn_pow_mul_szegoWeight {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (k : ℕ) :
    MeasureTheory.IntegrableOn (fun t ↦ t ^ k * w t) (Set.Icc (-1) 1) :=
  (((continuous_pow k).continuousOn).mul hwc).integrableOn_Icc

private lemma integral_poly_sq_mul_szegoWeight_pos {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t)
    {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < ∫ t in Set.Icc (-1) 1, (Q.eval t) ^ 2 * w t := by
  have hint : MeasureTheory.IntegrableOn (fun t ↦ (Q.eval t) ^ 2 * w t) (Set.Icc (-1) 1) :=
    (((Q.continuous.pow 2).continuousOn).mul hwc).integrableOn_Icc
  have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (-1) 1), 0 ≤ (Q.eval t) ^ 2 * w t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht ↦ mul_nonneg (sq_nonneg _) (hw_pos t ht).le
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨t₀, ht₀_mem, ht₀_not_root⟩ := (hinf.sdiff Q.roots.toFinset.finite_toSet).nonempty
  have ht₀_ne : Q.eval t₀ ≠ 0 := fun h0 ↦
    ht₀_not_root (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)))
  have hval_pos : 0 < (Q.eval t₀) ^ 2 * w t₀ :=
    mul_pos (sq_pos_of_ne_zero ht₀_ne) (hw_pos t₀ ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩)
  have hcont_at : ContinuousAt (fun t ↦ (Q.eval t) ^ 2 * w t) t₀ :=
    (((Q.continuous.pow 2).continuousOn).mul hwc).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht₀_mem.1 ht₀_mem.2) Set.Ioo_subset_Icc_self)
  have hopen : {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < (Q.eval t) ^ 2 * w t} ∈ 𝓝 t₀ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀_mem)
      (hcont_at.preimage_mem_nhds (Ioi_mem_nhds hval_pos))
  rw [Measure.restrict_apply' measurableSet_Icc]
  have hsub : {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < (Q.eval t) ^ 2 * w t} ⊆
      Function.support (fun t ↦ (Q.eval t) ^ 2 * w t) ∩ Set.Icc (-1) 1 := fun t ht ↦
    ⟨ne_of_gt ht.2, Set.Ioo_subset_Icc_self ht.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  exact lt_of_lt_of_le
    (isOpen_interior.measure_pos volume ⟨t₀, mem_interior_iff_mem_nhds.mpr hopen⟩)
    (measure_mono interior_subset)

/-- Identification of the Gram–Schmidt monic orthogonal polynomials of `w` on `Set.Icc (-1) 1` with
`Polynomial.szegoProjPoly (szegoCircleMeasure w)`. -/
theorem gramSchmidtMonicPoly_szegoCircleMeasure {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    gramSchmidtMonicPoly (Set.Icc (-1) 1) w = szegoProjPoly (szegoCircleMeasure w) := by
  have hGS := isMonicOrthogonalOn_gramSchmidt (Set.Icc (-1) 1) w
    (integrableOn_pow_mul_szegoWeight hwc)
    (fun Q hQ ↦ integral_poly_sq_mul_szegoWeight_pos hwc hw_pos hQ)
  exact (hGS.eq_of_isMonicOrthogonalOn (isMonicOrthogonalOn_szegoProjPoly hwc hw_pos)).1

/-- Identification of the Gram–Schmidt squared `L²` norms of `w` on `Set.Icc (-1) 1` with
`Polynomial.szegoNormSq (szegoCircleMeasure w)`. -/
theorem gramSchmidtNormSq_szegoCircleMeasure {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    gramSchmidtNormSq (Set.Icc (-1) 1) w = szegoNormSq (szegoCircleMeasure w) := by
  have hGS := isMonicOrthogonalOn_gramSchmidt (Set.Icc (-1) 1) w
    (integrableOn_pow_mul_szegoWeight hwc)
    (fun Q hQ ↦ integral_poly_sq_mul_szegoWeight_pos hwc hw_pos hQ)
  exact (hGS.eq_of_isMonicOrthogonalOn (isMonicOrthogonalOn_szegoProjPoly hwc hw_pos)).2

/-! ### Three-Term Recurrence Limits (`M(1, 0)`) -/

private lemma tendsto_verblunskyAlpha_re_zero {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    Filter.Tendsto (fun m ↦ (verblunskyAlpha (szegoCircleMeasure w) m).re)
      Filter.atTop (nhds 0) := by
  have hnorm := tendsto_norm_verblunskyAlpha_szegoCircleMeasure hwc hw_pos
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm (verblunskyAlpha (szegoCircleMeasure w) m))
      hnorm

private lemma tendsto_opucRho_one {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    Filter.Tendsto (fun m ↦ opucRho (szegoCircleMeasure w) m) Filter.atTop (nhds 1) := by
  have hnorm := tendsto_norm_verblunskyAlpha_szegoCircleMeasure hwc hw_pos
  have hsq : Filter.Tendsto (fun m ↦ ‖verblunskyAlpha (szegoCircleMeasure w) m‖ ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using hnorm.pow 2
  have hlim : Filter.Tendsto (fun m ↦ 1 - ‖verblunskyAlpha (szegoCircleMeasure w) m‖ ^ 2)
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hsq
  simpa only [sub_zero, ← opucRho_def] using hlim

/-- Asymptotic limit `monicRecBeta (gramSchmidtNormSq (Set.Icc (-1) 1) w) n → 1 / 4` for every
continuous strictly positive weight `w` on `Set.Icc (-1) 1`. -/
theorem tendsto_monicRecBeta_szegoWeight {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    Filter.Tendsto (monicRecBeta (gramSchmidtNormSq (Set.Icc (-1) 1) w))
      Filter.atTop (nhds (1 / 4)) := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  rw [gramSchmidtNormSq_szegoCircleMeasure hwc hw_pos, ← tendsto_add_atTop_iff_nat 1]
  have hformula : (fun n ↦ monicRecBeta (szegoNormSq μ) (n + 1)) =
      fun n ↦ (1 / 4 : ℝ) * opucRho μ (2 * n + 2) * opucRho μ (2 * n + 1) *
        (1 + (verblunskyAlpha μ (2 * n)).re) / (1 + (verblunskyAlpha μ (2 * n + 2)).re) := by
    ext n
    rw [monicRecBeta_succ, szegoNormSq_def, szegoNormSq_def]
    have hnorm2 : opucNormSq μ (2 * (n + 1)) =
        opucRho μ (2 * n + 2) * opucRho μ (2 * n + 1) * opucNormSq μ (2 * n) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, opucNormSq_succ_eq_opucRho_mul hsupp,
        opucNormSq_succ_eq_opucRho_mul hsupp]
      ring
    have ha0 : 1 + (verblunskyAlpha μ (2 * n)).re ≠ 0 :=
      (one_add_verblunskyAlpha_re_pos hwc hw_pos (2 * n)).ne'
    have ha2 : 1 + (verblunskyAlpha μ (2 * n + 2)).re ≠ 0 :=
      (one_add_verblunskyAlpha_re_pos hwc hw_pos (2 * n + 2)).ne'
    have hpow : (2 : ℝ) ^ (2 * (n + 1)) = 4 * (2 : ℝ) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
    have hn_pos : opucNormSq μ (2 * n) ≠ 0 := (opucNormSq_pos hsupp (2 * n)).ne'
    dsimp only [μ] at ha0 ha2 hnorm2 hn_pos ⊢
    rw [hnorm2, hpow, show 2 * (n + 1) = 2 * n + 2 by omega]
    field_simp [ha0, ha2, hn_pos]
  rw [hformula]
  have hα := tendsto_verblunskyAlpha_re_zero hwc hw_pos
  have hρ := tendsto_opucRho_one hwc hw_pos
  have hα0 : Filter.Tendsto (fun n ↦ 1 + (verblunskyAlpha μ (2 * n)).re)
      Filter.atTop (nhds 1) := by
    have ht : Filter.Tendsto (fun n ↦ (verblunskyAlpha μ (2 * n)).re) Filter.atTop (nhds 0) :=
      hα.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    dsimp only [μ] at ht ⊢
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht
  have hα2 : Filter.Tendsto (fun n ↦ 1 + (verblunskyAlpha μ (2 * n + 2)).re)
      Filter.atTop (nhds 1) := by
    have ht : Filter.Tendsto (fun n ↦ (verblunskyAlpha μ (2 * n + 2)).re) Filter.atTop (nhds 0) :=
      hα.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    dsimp only [μ] at ht ⊢
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht
  have hρ1 : Filter.Tendsto (fun n ↦ opucRho μ (2 * n + 1)) Filter.atTop (nhds 1) :=
    hρ.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hρ2 : Filter.Tendsto (fun n ↦ opucRho μ (2 * n + 2)) Filter.atTop (nhds 1) :=
    hρ.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hnum : Filter.Tendsto
      (fun n ↦
        (1 / 4 * opucRho μ (2 * n + 2) * opucRho μ (2 * n + 1) *
            (1 + (verblunskyAlpha μ (2 * n)).re)) /
          (1 + (verblunskyAlpha μ (2 * n + 2)).re))
      Filter.atTop (nhds ((1 / 4 * 1 * 1 * 1) / 1)) :=
    (((tendsto_const_nhds (x := (1 / 4 : ℝ)).mul hρ2).mul hρ1).mul hα0).div hα2
      one_ne_zero
  simpa only [one_div, mul_one, div_one] using hnum

private lemma circlePolyInner_X_mul_opucPhi_self {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (m : ℕ) :
    circlePolyInner (szegoCircleMeasure w) (X * opucPhi (szegoCircleMeasure w) m)
        (opucPhi (szegoCircleMeasure w) m) =
      -((verblunskyAlpha (szegoCircleMeasure w) (m + 1)).re : ℂ) *
        ((verblunskyAlpha (szegoCircleMeasure w) m).re : ℂ) *
        (opucNormSq (szegoCircleMeasure w) m : ℂ) := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  have hX : X * opucPhi μ m =
      opucPhi μ (m + 1) - C (verblunskyAlpha μ (m + 1)) * opucPhiStar μ m :=
    eq_sub_of_add_eq (opucPhi_succ_eq hsupp m).symm
  have horth : circlePolyInner μ (opucPhi μ (m + 1)) (opucPhi μ m) = 0 :=
    opucPhi_orthog_of_degree_lt hsupp (m + 1)
      (by rw [degree_opucPhi]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  have hcross : circlePolyInner μ (opucPhiStar μ m) (opucPhi μ m) =
      ((verblunskyAlpha μ m).re : ℂ) * (opucNormSq μ m : ℂ) := by
    rw [← circlePolyInner_conj_symm, circlePolyInner_opucPhi_opucPhiStar hsupp m]
    dsimp only [μ]
    nth_rw 1 [verblunskyAlpha_eq_re hwc hw_pos m]
    simp only [map_mul, Complex.conj_ofReal]
  dsimp only [μ] at hX horth hcross ⊢
  rw [hX, circlePolyInner_sub_left, horth, zero_sub, circlePolyInner_C_mul_left, hcross]
  nth_rw 1 [verblunskyAlpha_eq_re hwc hw_pos (m + 1)]
  ring

private lemma circlePolyInner_X_mul_opucPhi_opucPhiStar {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (m : ℕ) :
    circlePolyInner (szegoCircleMeasure w) (X * opucPhi (szegoCircleMeasure w) m)
        (opucPhiStar (szegoCircleMeasure w) m) =
      -((verblunskyAlpha (szegoCircleMeasure w) (m + 1)).re : ℂ) *
        (opucNormSq (szegoCircleMeasure w) m : ℂ) := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  have hX : X * opucPhi μ m =
      opucPhi μ (m + 1) - C (verblunskyAlpha μ (m + 1)) * opucPhiStar μ m :=
    eq_sub_of_add_eq (opucPhi_succ_eq hsupp m).symm
  have horth : circlePolyInner μ (opucPhi μ (m + 1)) (opucPhiStar μ m) = 0 :=
    opucPhi_orthog_of_degree_lt hsupp (m + 1)
      (lt_of_le_of_lt (degree_opucPhiStar_le μ m) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))
  dsimp only [μ] at hX horth ⊢
  rw [hX, circlePolyInner_sub_left, horth, zero_sub, circlePolyInner_C_mul_left,
    circlePolyInner_opucPhiStar_self, ← coe_opucNormSq]
  nth_rw 1 [verblunskyAlpha_eq_re hwc hw_pos (m + 1)]
  ring

private lemma circlePolyInner_X_mul_opucPhiStar_self (μ : Measure Circle) (m : ℕ) :
    circlePolyInner μ (X * opucPhiStar μ m) (opucPhiStar μ m) =
      circlePolyInner μ (X * opucPhi μ m) (opucPhi μ m) := by
  simp only [circlePolyInner_def, eval_mul, eval_X, opucPhiStar_def]
  congr 1; ext z
  rw [eval_circleStar_circle m (degree_opucPhi μ m).le z, map_mul, map_pow,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hz : (z : ℂ) ^ m * starRingEnd ℂ (z : ℂ) ^ m = 1 := by
    rw [← mul_pow, Complex.mul_conj]; simp
  calc
    (z : ℂ) * ((z : ℂ) ^ m * starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ))) *
        (starRingEnd ℂ (z : ℂ) ^ m * (opucPhi μ m).eval (z : ℂ))
        = ((z : ℂ) ^ m * starRingEnd ℂ (z : ℂ) ^ m) *
            ((z : ℂ) * (opucPhi μ m).eval (z : ℂ) *
              starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ))) := by ring
    _ = (z : ℂ) * (opucPhi μ m).eval (z : ℂ) *
          starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ)) := by rw [hz, one_mul]

private lemma circlePolyInner_X_mul_opucPhiStar_opucPhi_succ {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (k : ℕ) :
    circlePolyInner (szegoCircleMeasure w) (X * opucPhiStar (szegoCircleMeasure w) (k + 1))
        (opucPhi (szegoCircleMeasure w) (k + 1)) =
      (((verblunskyAlpha (szegoCircleMeasure w) k).re -
          (verblunskyAlpha (szegoCircleMeasure w) (k + 1)).re ^ 2 *
            (verblunskyAlpha (szegoCircleMeasure w) k).re -
          (verblunskyAlpha (szegoCircleMeasure w) (k + 1)).re ^ 2 *
            (verblunskyAlpha (szegoCircleMeasure w) (k + 2)).re : ℝ) : ℂ) *
        (opucNormSq (szegoCircleMeasure w) (k + 1) : ℂ) := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  let a0 : ℂ := ((verblunskyAlpha μ k).re : ℂ)
  let a1 : ℂ := ((verblunskyAlpha μ (k + 1)).re : ℂ)
  let a2 : ℂ := ((verblunskyAlpha μ (k + 2)).re : ℂ)
  have ha0 : verblunskyAlpha μ k = a0 := verblunskyAlpha_eq_re hwc hw_pos k
  have ha1 : verblunskyAlpha μ (k + 1) = a1 := verblunskyAlpha_eq_re hwc hw_pos (k + 1)
  have ha2 : verblunskyAlpha μ (k + 2) = a2 := verblunskyAlpha_eq_re hwc hw_pos (k + 2)
  have hterm1 : circlePolyInner μ (X * opucPhiStar μ (k + 1)) (X * opucPhi μ k) =
      a0 * (opucNormSq μ (k + 1) : ℂ) := by
    rw [circlePolyInner_X_mul, opucPhiStar_succ_eq_inverse hsupp k, circlePolyInner_add_left,
      circlePolyInner_C_mul_left, circlePolyInner_C_mul_left]
    have horth : circlePolyInner μ (opucPhi μ (k + 1)) (opucPhi μ k) = 0 :=
      opucPhi_orthog_of_degree_lt hsupp (k + 1)
        (by rw [degree_opucPhi]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
    have hcross : circlePolyInner μ (opucPhiStar μ k) (opucPhi μ k) =
        a0 * (opucNormSq μ k : ℂ) := by
      rw [← circlePolyInner_conj_symm, circlePolyInner_opucPhi_opucPhiStar hsupp k]
      nth_rw 1 [ha0]
      simp only [a0, map_mul, Complex.conj_ofReal]
    rw [horth, mul_zero, zero_add, hcross]
    have hnorm : ((opucRho μ (k + 1) : ℝ) : ℂ) * (opucNormSq μ k : ℂ) =
        (opucNormSq μ (k + 1) : ℂ) := by
      rw [← Complex.ofReal_mul, ← opucNormSq_succ_eq_opucRho_mul hsupp k]
    calc
      (opucRho μ (k + 1) : ℂ) * (a0 * (opucNormSq μ k : ℂ))
          = a0 * ((opucRho μ (k + 1) : ℂ) * (opucNormSq μ k : ℂ)) := by ring
      _ = a0 * (opucNormSq μ (k + 1) : ℂ) := by rw [hnorm]
  have hterm2 : circlePolyInner μ (X * opucPhiStar μ (k + 1)) (opucPhiStar μ k) =
      (-(a2 * a1) - a1 * a0) * (opucNormSq μ (k + 1) : ℂ) := by
    have hp_deg : (opucPhi μ (k + 1)).degree ≤ ((k + 2 : ℕ) : WithBot ℕ) :=
      (degree_opucPhi μ (k + 1)).le.trans (WithBot.coe_le_coe.mpr (Nat.le_succ (k + 1)))
    have hq_deg : (X ^ 2 * opucPhi μ k).degree ≤ ((k + 2 : ℕ) : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ?_
      rw [degree_X_pow, degree_opucPhi]
      norm_cast
      omega
    have hstar_p : circleStar (k + 2) (opucPhi μ (k + 1)) = X * opucPhiStar μ (k + 1) := by
      rw [circleStar_succ_of_degree_le (degree_opucPhi μ (k + 1)).le, ← opucPhiStar_def]
    have hstar_q : circleStar (k + 2) (X ^ 2 * opucPhi μ k) = opucPhiStar μ k := by
      rw [pow_two, mul_assoc, circleStar_succ_X_mul, circleStar_succ_X_mul, ← opucPhiStar_def]
    have hflip : circlePolyInner μ (X * opucPhiStar μ (k + 1)) (opucPhiStar μ k) =
        circlePolyInner μ (X ^ 2 * opucPhi μ k) (opucPhi μ (k + 1)) := by
      rw [← hstar_p, ← hstar_q]
      exact circlePolyInner_circleStar_circleStar μ hp_deg hq_deg
    have hX2 : X ^ 2 * opucPhi μ k =
        X * opucPhi μ (k + 1) - C (verblunskyAlpha μ (k + 1)) * (X * opucPhiStar μ k) := by
      have h1 := eq_sub_of_add_eq (opucPhi_succ_eq hsupp k).symm
      calc
        X ^ 2 * opucPhi μ k = X * (X * opucPhi μ k) := by ring
        _ = X * (opucPhi μ (k + 1) - C (verblunskyAlpha μ (k + 1)) * opucPhiStar μ k) := by
            rw [h1]
        _ = X * opucPhi μ (k + 1) - C (verblunskyAlpha μ (k + 1)) * (X * opucPhiStar μ k) := by
            ring
    have hA : circlePolyInner μ (X * opucPhi μ (k + 1)) (opucPhi μ (k + 1)) =
        -(a2 * a1) * (opucNormSq μ (k + 1) : ℂ) := by
      simpa [a2, a1] using circlePolyInner_X_mul_opucPhi_self hwc hw_pos (k + 1)
    have hB : circlePolyInner μ (X * opucPhiStar μ k) (opucPhi μ (k + 1)) =
        a0 * (opucNormSq μ (k + 1) : ℂ) := by
      let R : ℂ[X] := opucPhiStar μ k - C (starRingEnd ℂ (verblunskyAlpha μ k)) * X ^ k
      have hR_deg : R.degree < (k : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]
        intro j hj
        dsimp only [R]
        rw [coeff_sub, coeff_C_mul, coeff_X_pow]
        rcases eq_or_ne j k with rfl | hjk
        · rw [coeff_opucPhiStar_self, ite_eq_left rfl, mul_one, sub_self]
        · have hk_lt : k < j := Nat.lt_of_le_of_ne hj (Ne.symm hjk)
          have hdeg1 : (opucPhiStar μ k).degree < (j : WithBot ℕ) :=
            lt_of_le_of_lt (degree_opucPhiStar_le μ k) (WithBot.coe_lt_coe.mpr hk_lt)
          rw [coeff_eq_zero_of_degree_lt hdeg1, ite_eq_right hjk, mul_zero, sub_zero]
      have hXR_deg : (X * R).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]
        intro j hj
        cases j with
        | zero => simp
        | succ j' =>
          rw [coeff_X_mul]
          have hkj : k ≤ j' := by omega
          exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR_deg (by exact_mod_cast hkj))
      have hXstar : X * opucPhiStar μ k =
          C (starRingEnd ℂ (verblunskyAlpha μ k)) * X ^ (k + 1) + X * R := by
        dsimp [R]
        rw [pow_succ']
        ring
      have hXR_orth : circlePolyInner μ (X * R) (opucPhi μ (k + 1)) = 0 := by
        rw [← circlePolyInner_conj_symm, opucPhi_orthog_of_degree_lt hsupp (k + 1) hXR_deg,
          map_zero]
      rw [hXstar, circlePolyInner_add_left, hXR_orth, add_zero, circlePolyInner_C_mul_left,
        ← circlePolyInner_conj_symm, circlePolyInner_opucPhi_X_pow_self hsupp (k + 1),
        Complex.conj_ofReal]
      nth_rw 1 [ha0]
      simp only [a0, Complex.conj_ofReal]
    rw [hflip, hX2, circlePolyInner_sub_left, circlePolyInner_C_mul_left, hA, hB]
    nth_rw 1 [ha1]
    ring
  rw [opucPhi_succ_eq hsupp k, circlePolyInner_add_right, circlePolyInner_C_mul_right, hterm1,
    hterm2]
  nth_rw 1 [ha1]
  simp only [a0, a1, a2, Complex.conj_ofReal]
  dsimp only [μ]
  push_cast
  ring

private lemma monicRecAlpha_szegoProjPoly_succ {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) (k : ℕ) :
    monicRecAlpha (Set.Icc (-1) 1) w (szegoProjPoly (szegoCircleMeasure w))
        (szegoNormSq (szegoCircleMeasure w)) (k + 1) =
      ((verblunskyAlpha (szegoCircleMeasure w) (2 * k + 1)).re *
          (1 - (verblunskyAlpha (szegoCircleMeasure w) (2 * k + 2)).re) -
        (verblunskyAlpha (szegoCircleMeasure w) (2 * k + 3)).re *
          (1 + (verblunskyAlpha (szegoCircleMeasure w) (2 * k + 2)).re)) / 2 := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  have hw_nn : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t := fun t ht ↦ (hw_pos t ht).le
  rw [monicRecAlpha_def]
  have hcont : ContinuousOn (fun t ↦ t * ((szegoProjPoly μ (k + 1)).eval t) ^ 2)
      (Set.Icc (-1) 1) :=
    (continuous_id.mul ((szegoProjPoly μ (k + 1)).continuous.pow 2)).continuousOn
  rw [← integral_szegoCircleMeasure_Icc hwc hw_nn hcont]
  let c : ℝ := (2 ^ (k + 1) * (1 + (verblunskyAlpha μ (2 * (k + 1))).re))⁻¹
  let m : ℕ := 2 * k + 1
  have hm1 : m + 1 = 2 * (k + 1) := by omega
  let F : ℂ[X] := opucPhi μ (m + 1) + opucPhiStar μ (m + 1)
  have hnum_re :
      ((∫ z : Circle, (z : ℂ).re * ((szegoProjPoly μ (k + 1)).eval (z : ℂ).re) ^ 2 ∂μ : ℝ) : ℂ) =
        ((c ^ 2 : ℝ) : ℂ) *
          (((circlePolyInner μ (X * F) F).re : ℝ) : ℂ) := by
    have hre_pt : ∀ z : Circle,
        (((z : ℂ).re * ((szegoProjPoly μ (k + 1)).eval (z : ℂ).re) ^ 2 : ℝ) : ℂ) =
          ((c ^ 2 : ℝ) : ℂ) *
            (((X * F).eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))).re : ℝ) := by
      intro z
      have hev := eval_szegoProjPoly_circle hwc hw_pos (k + 1) z
      rw [← hm1] at hev
      have hsq : (((szegoProjPoly μ (k + 1)).eval (z : ℂ).re ^ 2 : ℝ) : ℂ) =
          (((szegoProjPoly μ (k + 1)).eval (z : ℂ).re : ℝ) : ℂ) *
            starRingEnd ℂ (((szegoProjPoly μ (k + 1)).eval (z : ℂ).re : ℝ) : ℂ) := by
        simp [sq]
      have hz1 : ((z : ℂ)⁻¹) ^ (k + 1) * starRingEnd ℂ (((z : ℂ)⁻¹) ^ (k + 1)) = 1 := by
        have hinv : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) := by
          rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
        have hinv_c : starRingEnd ℂ ((z : ℂ)⁻¹) = (z : ℂ) := by rw [hinv]; simp
        rw [map_pow, hinv_c, ← mul_pow, inv_mul_cancel₀ z.coe_ne_zero, one_pow]
      have hprod :
          (((szegoProjPoly μ (k + 1)).eval (z : ℂ).re ^ 2 : ℝ) : ℂ) =
            ((c ^ 2 : ℝ) : ℂ) * (F.eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))) := by
        rw [hsq, hev, map_mul, map_mul, Complex.conj_ofReal]
        calc
          (c : ℂ) * (((z : ℂ)⁻¹) ^ (k + 1) * F.eval (z : ℂ)) *
              ((c : ℂ) *
                (starRingEnd ℂ (((z : ℂ)⁻¹) ^ (k + 1)) * starRingEnd ℂ (F.eval (z : ℂ))))
              = ((c ^ 2 : ℝ) : ℂ) *
                  (((z : ℂ)⁻¹) ^ (k + 1) * starRingEnd ℂ (((z : ℂ)⁻¹) ^ (k + 1))) *
                  (F.eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))) := by
                push_cast; ring
          _ = ((c ^ 2 : ℝ) : ℂ) * (F.eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))) := by
              rw [mul_assoc, hz1, one_mul]
      have hprod_real :
          ((szegoProjPoly μ (k + 1)).eval (z : ℂ).re) ^ 2 =
            c ^ 2 * Complex.normSq (F.eval (z : ℂ)) := by
        have hre_c := congrArg Complex.re hprod
        rw [Complex.ofReal_re, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re] at hre_c
        exact hre_c
      have hre_z : (z : ℂ).re * Complex.normSq (F.eval (z : ℂ)) =
          ((X * F).eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))).re := by
        rw [eval_mul, eval_X, mul_assoc, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      rw [hprod_real, mul_left_comm, hre_z]
      push_cast; rfl
    have hre_real : ∫ z : Circle, (z : ℂ).re * ((szegoProjPoly μ (k + 1)).eval (z : ℂ).re) ^ 2 ∂μ =
        c ^ 2 * (circlePolyInner μ (X * F) F).re := by
      have hint_xf :
          Integrable (fun z : Circle ↦ (X * F).eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))) μ :=
        integrable_mul_star_eval_circle μ (X * F) F
      have hcomm : (circlePolyInner μ (X * F) F).re =
          ∫ z : Circle, ((X * F).eval (z : ℂ) * starRingEnd ℂ (F.eval (z : ℂ))).re ∂μ :=
        (Complex.reCLM.integral_comp_comm hint_xf).symm
      rw [hcomm, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      exact_mod_cast hre_pt z
    rw [hre_real]
    push_cast; rfl
  have hinner_val : circlePolyInner μ (X * F) F =
      (((1 + (verblunskyAlpha μ (m + 1)).re) *
          ((verblunskyAlpha μ m).re * (1 - (verblunskyAlpha μ (m + 1)).re) -
            (verblunskyAlpha μ (m + 2)).re * (1 + (verblunskyAlpha μ (m + 1)).re)) *
          opucNormSq μ (m + 1) : ℝ) : ℂ) := by
    dsimp [F]
    rw [mul_add, circlePolyInner_add_left, circlePolyInner_add_right, circlePolyInner_add_right,
      circlePolyInner_X_mul_opucPhiStar_self,
      circlePolyInner_X_mul_opucPhi_self hwc hw_pos (m + 1),
      circlePolyInner_X_mul_opucPhi_opucPhiStar hwc hw_pos (m + 1),
      circlePolyInner_X_mul_opucPhiStar_opucPhi_succ hwc hw_pos m]
    push_cast; ring
  have hinner_re : (circlePolyInner μ (X * F) F).re =
      (1 + (verblunskyAlpha μ (m + 1)).re) *
        ((verblunskyAlpha μ m).re * (1 - (verblunskyAlpha μ (m + 1)).re) -
          (verblunskyAlpha μ (m + 2)).re * (1 + (verblunskyAlpha μ (m + 1)).re)) *
        opucNormSq μ (m + 1) := by
    rw [hinner_val, Complex.ofReal_re]
  have hnum : ∫ z : Circle, (z : ℂ).re * ((szegoProjPoly μ (k + 1)).eval (z : ℂ).re) ^ 2 ∂μ =
      c ^ 2 * (1 + (verblunskyAlpha μ (m + 1)).re) *
        ((verblunskyAlpha μ m).re * (1 - (verblunskyAlpha μ (m + 1)).re) -
          (verblunskyAlpha μ (m + 2)).re * (1 + (verblunskyAlpha μ (m + 1)).re)) *
        opucNormSq μ (m + 1) := by
    have hr := congrArg Complex.re hnum_re
    rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.ofReal_re, hinner_re] at hr
    rw [hr]; ring
  rw [hnum, szegoNormSq_def]
  have ha1_pos : 0 < 1 + (verblunskyAlpha μ (2 * (k + 1))).re :=
    one_add_verblunskyAlpha_re_pos hwc hw_pos (2 * (k + 1))
  have hn_pos : 0 < opucNormSq μ (2 * (k + 1)) := opucNormSq_pos hsupp (2 * (k + 1))
  dsimp only [μ, c, m] at ha1_pos hn_pos ⊢
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, show 2 * k + 1 + 2 = 2 * k + 3 by omega]
  have hpow : ((2 : ℝ) ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (2 * (k + 1)) := by ring
  field_simp [ha1_pos.ne', hn_pos.ne']
  rw [hpow]; ring

/-- Asymptotic limit `monicRecAlpha (Set.Icc (-1) 1) w P h n → 0` for every continuous strictly
positive weight `w` on `Set.Icc (-1) 1`. -/
theorem tendsto_monicRecAlpha_szegoWeight {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    Filter.Tendsto
      (monicRecAlpha (Set.Icc (-1) 1) w
        (gramSchmidtMonicPoly (Set.Icc (-1) 1) w)
        (gramSchmidtNormSq (Set.Icc (-1) 1) w))
      Filter.atTop (nhds 0) := by
  let μ := szegoCircleMeasure w
  rw [gramSchmidtMonicPoly_szegoCircleMeasure hwc hw_pos,
    gramSchmidtNormSq_szegoCircleMeasure hwc hw_pos,
    ← tendsto_add_atTop_iff_nat 1]
  simp_rw [monicRecAlpha_szegoProjPoly_succ hwc hw_pos]
  have hα := tendsto_verblunskyAlpha_re_zero hwc hw_pos
  have h1 : Filter.Tendsto (fun k ↦ (verblunskyAlpha μ (2 * k + 1)).re) Filter.atTop (nhds 0) :=
    hα.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have h2 : Filter.Tendsto (fun k ↦ (verblunskyAlpha μ (2 * k + 2)).re) Filter.atTop (nhds 0) :=
    hα.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have h3 : Filter.Tendsto (fun k ↦ (verblunskyAlpha μ (2 * k + 3)).re) Filter.atTop (nhds 0) :=
    hα.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hlim :=
    ((h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)).sub
      (h3.mul ((tendsto_const_nhds (x := (1 : ℝ))).add h2))).div_const 2
  simpa using hlim

/-! ### Weak Arcsine Limit for Continuous Positive Weights and Witnesses -/

private lemma gramSchmidt_smul_weight {s : Set ℝ} {w : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * w t) s)
    (hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in s, (Q.eval t) ^ 2 * w t) :
    gramSchmidtMonicPoly s (fun t ↦ c * w t) = gramSchmidtMonicPoly s w ∧
      gramSchmidtNormSq s (fun t ↦ c * w t) = fun n ↦ c * gramSchmidtNormSq s w n := by
  have hInt_cw : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * (c * w t)) s := fun k ↦ by
    have hfun : (fun t ↦ t ^ k * (c * w t)) = fun t ↦ c * (t ^ k * w t) := by ext t; ring
    rw [hfun]
    exact (hInt k).const_mul c
  have hPos_cw : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in s, (Q.eval t) ^ 2 * (c * w t) := fun Q hQ ↦ by
    have hfun : (fun t ↦ (Q.eval t) ^ 2 * (c * w t)) =
        fun t ↦ c * ((Q.eval t) ^ 2 * w t) := by ext t; ring
    rw [hfun, MeasureTheory.integral_const_mul]
    exact mul_pos hc (hPos Q hQ)
  have hGS_w := isMonicOrthogonalOn_gramSchmidt s w hInt hPos
  have hGS_cw := isMonicOrthogonalOn_gramSchmidt s (fun t ↦ c * w t) hInt_cw hPos_cw
  have hScaled : IsMonicOrthogonalOn s (fun t ↦ c * w t)
      (gramSchmidtMonicPoly s w) (fun n ↦ c * gramSchmidtNormSq s w n) :=
    { monic := hGS_w.monic
      natDegree := hGS_w.natDegree
      integrable := fun m n ↦ by
        have hfun : (fun x ↦ (gramSchmidtMonicPoly s w m).eval x *
            (gramSchmidtMonicPoly s w n).eval x * (c * w x)) =
            fun x ↦ c * ((gramSchmidtMonicPoly s w m).eval x *
              (gramSchmidtMonicPoly s w n).eval x * w x) := by ext x; ring
        rw [hfun]
        exact (hGS_w.integrable m n).const_mul c
      integrable_mul_x := fun m n ↦ by
        have hfun : (fun x ↦ x * (gramSchmidtMonicPoly s w m).eval x *
            (gramSchmidtMonicPoly s w n).eval x * (c * w x)) =
            fun x ↦ c * (x * (gramSchmidtMonicPoly s w m).eval x *
              (gramSchmidtMonicPoly s w n).eval x * w x) := by ext x; ring
        rw [hfun]
        exact (hGS_w.integrable_mul_x m n).const_mul c
      normSq_pos := fun n ↦ mul_pos hc (hGS_w.normSq_pos n)
      ortho := fun m n ↦ by
        have hfun : (fun x ↦ (gramSchmidtMonicPoly s w m).eval x *
            (gramSchmidtMonicPoly s w n).eval x * (c * w x)) =
            fun x ↦ c * ((gramSchmidtMonicPoly s w m).eval x *
              (gramSchmidtMonicPoly s w n).eval x * w x) := by ext x; ring
        rw [hfun, MeasureTheory.integral_const_mul, hGS_w.ortho m n]
        split_ifs <;> ring }
  exact hGS_cw.eq_of_isMonicOrthogonalOn hScaled

/-- Weak convergence to the normalized Chebyshev (arcsine) measure for every continuous strictly
positive weight `w` on `Set.Icc (-1) 1`: `p_n(t)^2 w(t) dt → π⁻¹ dμ_T(t)` against every
continuous test function `f : ℝ → ℝ`. -/
theorem tendsto_integral_orthonormal_sq_mul_continuous_arcsine
    {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ t in Set.Icc (-1) 1,
          f t *
            ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
              gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
      Filter.atTop
      (nhds ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT)) := by
  let s : Set ℝ := Set.Icc (-1) 1
  let m : ℝ := ∫ t in s, w t
  have hm_pos : 0 < m := by
    simpa [m, s] using integral_poly_sq_mul_szegoWeight_pos hwc hw_pos (Q := 1) one_ne_zero
  let c : ℝ := m⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hm_pos
  let wNorm : ℝ → ℝ := fun t ↦ c * w t
  have hwNorm_cont : ContinuousOn wNorm s := continuousOn_const.mul hwc
  have hwNorm_pos : ∀ t ∈ s, 0 < wNorm t := fun t ht ↦ mul_pos hc_pos (hw_pos t ht)
  have hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * w t) s :=
    integrableOn_pow_mul_szegoWeight hwc
  have hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in s, (Q.eval t) ^ 2 * w t :=
    fun _ hQ ↦ integral_poly_sq_mul_szegoWeight_pos hwc hw_pos hQ
  have hInt_norm : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * wNorm t) s :=
    integrableOn_pow_mul_szegoWeight hwNorm_cont
  have hPos_norm : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in s, (Q.eval t) ^ 2 * wNorm t :=
    fun _ hQ ↦ integral_poly_sq_mul_szegoWeight_pos hwNorm_cont hwNorm_pos hQ
  have hMass : ∫ t in s, wNorm t = 1 := by
    simp only [wNorm, MeasureTheory.integral_const_mul]
    exact inv_mul_cancel₀ hm_pos.ne'
  obtain ⟨hP_eq, hh_eq⟩ := gramSchmidt_smul_weight hc_pos hInt hPos
  have hbeta_eq :
      monicRecBeta (gramSchmidtNormSq s wNorm) = monicRecBeta (gramSchmidtNormSq s w) := by
    ext n
    cases n with
    | zero => simp [monicRecBeta_zero]
    | succ k =>
      dsimp only [wNorm]
      rw [monicRecBeta_succ, monicRecBeta_succ, hh_eq]
      exact mul_div_mul_left _ _ hc_pos.ne'
  have halpha_eq :
      monicRecAlpha s wNorm (gramSchmidtMonicPoly s wNorm) (gramSchmidtNormSq s wNorm) =
        monicRecAlpha s w (gramSchmidtMonicPoly s w) (gramSchmidtNormSq s w) := by
    ext n
    dsimp only [wNorm]
    rw [monicRecAlpha_def, monicRecAlpha_def, hP_eq, hh_eq]
    have hfun : (fun x ↦ x * ((gramSchmidtMonicPoly s w n).eval x) ^ 2 * (c * w x)) =
        fun x ↦ c * (x * ((gramSchmidtMonicPoly s w n).eval x) ^ 2 * w x) := by
      ext x; ring
    rw [hfun, MeasureTheory.integral_const_mul]
    exact mul_div_mul_left _ _ hc_pos.ne'
  have ha : Filter.Tendsto (fun n ↦ Real.sqrt (monicRecBeta (gramSchmidtNormSq s wNorm) n))
      Filter.atTop (nhds (1 / 2)) := by
    rw [hbeta_eq]
    have hlim := (Real.continuous_sqrt.tendsto (1 / 4 : ℝ)).comp
      (tendsto_monicRecBeta_szegoWeight hwc hw_pos)
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hlim
    exact hlim
  have hb : Filter.Tendsto
      (monicRecAlpha s wNorm (gramSchmidtMonicPoly s wNorm) (gramSchmidtNormSq s wNorm))
      Filter.atTop (nhds 0) := by
    rw [halpha_eq]
    exact tendsto_monicRecAlpha_szegoWeight hwc hw_pos
  have hmain :=
    tendsto_integral_orthonormal_sq_mul_weight_arcsine hInt_norm hPos_norm hMass ha hb hf
  have hintegrand_eq : ∀ n : ℕ,
      (∫ t in s,
          f t *
            ((C ((Real.sqrt (gramSchmidtNormSq s wNorm n))⁻¹) *
              gramSchmidtMonicPoly s wNorm n).eval t) ^ 2 * wNorm t) =
        ∫ t in s,
          f t *
            ((C ((Real.sqrt (gramSchmidtNormSq s w n))⁻¹) *
              gramSchmidtMonicPoly s w n).eval t) ^ 2 * w t := fun n ↦ by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    dsimp only [wNorm]
    rw [hP_eq, hh_eq]
    simp only [eval_mul, eval_C, mul_pow, inv_pow]
    have hh_pos : 0 < gramSchmidtNormSq s w n :=
      (isMonicOrthogonalOn_gramSchmidt s w hInt hPos).normSq_pos n
    have hsq1 : Real.sqrt (c * gramSchmidtNormSq s w n) ^ 2 = c * gramSchmidtNormSq s w n :=
      Real.sq_sqrt (mul_pos hc_pos hh_pos).le
    have hsq2 : Real.sqrt (gramSchmidtNormSq s w n) ^ 2 = gramSchmidtNormSq s w n :=
      Real.sq_sqrt hh_pos.le
    rw [hsq1, hsq2]
    field_simp [hc_pos.ne', hh_pos.ne']
  dsimp only [s] at hintegrand_eq
  simpa only [hintegrand_eq] using hmain

/-- Lebesgue set-integral form on `Set.Ioc (-1) 1` of
`Polynomial.tendsto_integral_orthonormal_sq_mul_continuous_arcsine`. -/
theorem tendsto_integral_orthonormal_sq_mul_continuous_arcsine_Ioc
    {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ t in Set.Icc (-1) 1,
          f t *
            ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
              gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
      Filter.atTop
      (nhds (∫ t in Set.Ioc (-1 : ℝ) 1, f t * (Real.pi * Real.sqrt (1 - t ^ 2))⁻¹)) := by
  have hmain := tendsto_integral_orthonormal_sq_mul_continuous_arcsine hwc hw_pos hf
  have hlim :
      (Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT =
        ∫ t in Set.Ioc (-1 : ℝ) 1, f t * (Real.pi * Real.sqrt (1 - t ^ 2))⁻¹ := by
    rw [Polynomial.Chebyshev.integral_measureT f,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [mul_inv, Real.sqrt_inv]; ring
  rwa [hlim] at hmain

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Positive witness (Legendre weight `w = 1` of total mass `2`): every continuous test function
`f : ℝ → ℝ` satisfies weak arcsine convergence for the orthonormal Legendre polynomials on
`Set.Icc (-1) 1`. -/
theorem tendsto_integral_orthonormal_sq_mul_const_one_arcsine
    {f : ℝ → ℝ} (hf : Continuous f) :
    let w : ℝ → ℝ := fun _ ↦ 1
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ t in Set.Icc (-1) 1,
          f t *
            ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
              gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
      Filter.atTop
      (nhds ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT)) :=
  tendsto_integral_orthonormal_sq_mul_continuous_arcsine continuousOn_const
    (fun _ _ ↦ zero_lt_one) hf

/-- Sharpness witness for the strict positivity hypothesis in
`Polynomial.tendsto_integral_orthonormal_sq_mul_continuous_arcsine`: for the identically zero weight
`w = 0`, all integrals vanish for `f = 1` while the arcsine limit is `1`. -/
theorem not_tendsto_integral_orthonormal_sq_mul_zero_weight :
    let w : ℝ → ℝ := fun _ ↦ 0
    ¬ Filter.Tendsto
        (fun n : ℕ ↦
          ∫ t in Set.Icc (-1) 1,
            (1 : ℝ) *
              ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
                gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
        Filter.atTop
        (nhds ((Real.pi)⁻¹ * ∫ _t, (1 : ℝ) ∂Polynomial.Chebyshev.measureT)) := by
  intro w hlim
  have hzero : (fun n : ℕ ↦
      ∫ t in Set.Icc (-1) 1,
        (1 : ℝ) *
          ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
            gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t) =
      fun _ ↦ 0 := by
    ext n; simp [w]
  have hlim_val : (Real.pi)⁻¹ * ∫ _t, (1 : ℝ) ∂Polynomial.Chebyshev.measureT = 1 := by
    rw [MeasureTheory.integral_const, Measure.real, TauCeti.chebyshevMeasureT_univ,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul, mul_one, inv_mul_cancel₀ Real.pi_ne_zero]
  rw [hzero, hlim_val] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end Polynomial
