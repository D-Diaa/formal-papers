/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.LocalLawBootstrap
public import PaperLib.Probability.RandomMatrixUniversality.LocalLawEvents
public import PaperLib.Probability.RandomMatrixUniversality.UnitaryInvariance

/-!
# Diagonal Stieltjes Bounds and Schur Large-Deviation Event for Deformed GUE

This module establishes deterministic diagonal Stieltjes estimates and an unconditional
single-point Schur large-deviation event for deformed Hermitian matrices
`M = √(1 - u) D + √u G` (`u ∈ [0, 1]`):

## Main definitions

* `PaperLib.Probability.diagStieltjes`: empirical Stieltjes transform of a real vector `x`.
* `PaperLib.Probability.deformedMat`: deformed Hermitian matrix `diagReal (√(1 - u) d) + √u G`.
* `PaperLib.Probability.deformedLDEvent`: single-point Schur large-deviation event for
  `deformedMat`.

## Main results

* `PaperLib.Probability.resolventTransform_spectralMeasure_diagReal`: spectral-measure resolvent
  identification for `diagReal x`.
* `PaperLib.Probability.norm_diagStieltjes_sub_le`: upper half-plane Lipschitz continuity.
* `PaperLib.Probability.norm_classical_stieltjes_sub_semicircle_le`: classical semicircle
  quantile discretization bound `‖m_γ(z) - m_sc(z)‖ ≤ 4 / (N * Im z)`.
* `PaperLib.Probability.norm_diagStieltjes_deformed_le`: uniform deterministic diagonal
  Stieltjes bound for monotone, bounded, bulk-rigid spectra under rescaling by `√(1 - u)`.
* `PaperLib.Probability.isClosed_deformedLDEvent`,
  `PaperLib.Probability.measurableSet_deformedLDEvent`,
  `PaperLib.Probability.measureReal_deformedLDEvent_compl_le`: closedness, measurability, and
  unconditional `L^{2q}` Markov probability bound under standard Lean axioms.

## References

* L. A. Pastur, "On the spectrum of random matrices", *Theoret. and Math. Phys.* **10** (1972),
  67–74, doi:10.1007/bf01035768.
* P. Biane, "On the free convolution with a semi-circular distribution", *Indiana Univ. Math. J.*
  **46** (1997), 705–718, doi:10.1512/iumj.1997.46.1467.
* A. Knowles and J. Yin, "The isotropic semicircle law and deformation of Wigner matrices",
  *Comm. Pure Appl. Math.* **66** (2013), 1663–1750, doi:10.1002/cpa.21450.
* J. O. Lee and K. Schnelli, "Edge universality for deformed Wigner matrices", *Rev. Math. Phys.*
  **27** (2015), 1550018, doi:10.1142/s0129055x1550018x.
-/

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Topology

noncomputable section

namespace PaperLib.Probability

/-! ### Section 1: Deterministic Stieltjes transform bounds for diagonal spectra -/

section DiagStieltjesBounds

/-- Empirical Stieltjes transform `(N : ℂ)⁻¹ * ∑ i, (x i - z)⁻¹` of `x : Fin N → ℝ`. -/
@[expose] public def diagStieltjes {N : ℕ} (x : Fin N → ℝ) (z : ℂ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ i : Fin N, ((x i : ℂ) - z)⁻¹

/-- Definitional expansion of `diagStieltjes`. -/
public theorem diagStieltjes_def {N : ℕ} (x : Fin N → ℝ) (z : ℂ) :
    diagStieltjes x z = ((N : ℂ)⁻¹) * ∑ i : Fin N, ((x i : ℂ) - z)⁻¹ := rfl

/-- The spectral-measure resolvent transform of `diagReal x` equals `diagStieltjes x`. -/
public theorem resolventTransform_spectralMeasure_diagReal {N : ℕ} [Nonempty (Fin N)]
    (x : Fin N → ℝ) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform ((diagReal x).spectralMeasure (isHermitian_diagReal x) : Measure ℝ) z =
      diagStieltjes x z := by
  have hspec : z ∉ spectrum ℂ (diagReal x) :=
    (isHermitian_diagReal x).notMem_spectrum_of_im_ne_zero (by simpa using hz.ne')
  rw [Matrix.resolventTransform_spectralMeasure (diagReal x) (isHermitian_diagReal x) hspec,
    Fintype.card_fin, Matrix.trace, diagStieltjes_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : diagReal x - z • (1 : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal (fun j : Fin N ↦ (x j : ℂ) - z) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      diagReal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hne : ∀ j : Fin N, (x j : ℂ) - z ≠ 0 := fun j h0 ↦ by
    have him := congrArg Complex.im h0
    simp at him; linarith
  have hmul : Matrix.diagonal (fun j : Fin N ↦ (x j : ℂ) - z) *
      Matrix.diagonal (fun j : Fin N ↦ ((x j : ℂ) - z)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hne a)
    · rfl
  have hinv : (Matrix.diagonal (fun j : Fin N ↦ (x j : ℂ) - z))⁻¹ =
      Matrix.diagonal (fun j : Fin N ↦ ((x j : ℂ) - z)⁻¹) :=
    Matrix.inv_eq_right_inv hmul
  rw [hdiag, hinv, Matrix.diag_apply, Matrix.diagonal_apply_eq]

/-- Imaginary part of `((a : ℂ) - z)⁻¹` for real `a` and complex `z`. -/
public theorem im_inv_real_sub (a : ℝ) (z : ℂ) :
    (((a : ℂ) - z)⁻¹).im = z.im / ((a - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    mul_neg, neg_mul, neg_neg, sq]

/-- Norm squared of `((a : ℂ) - z)` for real `a`. -/
public theorem norm_real_sub_sq (a : ℝ) (z : ℂ) :
    ‖(a : ℂ) - z‖ ^ 2 = (a - z.re) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    mul_neg, neg_mul, neg_neg, sq]

/-- `‖diagStieltjes x z - diagStieltjes x w‖ ≤ ‖z - w‖ / (z.im * w.im)` for `z.im, w.im > 0`. -/
public theorem norm_diagStieltjes_sub_le {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖diagStieltjes x z - diagStieltjes x w‖ ≤ ‖z - w‖ / (z.im * w.im) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [diagStieltjes_def, diagStieltjes_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
    norm_inv, Complex.norm_natCast]
  have hterm (i : Fin N) : ‖((x i : ℂ) - z)⁻¹ - ((x i : ℂ) - w)⁻¹‖ ≤ ‖z - w‖ / (z.im * w.im) := by
    have hnz : (x i : ℂ) - z ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hnw : (x i : ℂ) - w ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hsub : ((x i : ℂ) - z)⁻¹ - ((x i : ℂ) - w)⁻¹ =
        (z - w) / (((x i : ℂ) - z) * ((x i : ℂ) - w)) := by
      field_simp [hnz, hnw]; ring
    rw [hsub, norm_div, norm_mul]
    have h1 : z.im ≤ ‖(x i : ℂ) - z‖ := by
      have h := Complex.abs_im_le_norm ((x i : ℂ) - z)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at h
      exact h
    have h2 : w.im ≤ ‖(x i : ℂ) - w‖ := by
      have h := Complex.abs_im_le_norm ((x i : ℂ) - w)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hw] at h
      exact h
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul h1 h2 hw.le (norm_nonneg _))
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (((x i : ℂ) - z)⁻¹ - ((x i : ℂ) - w)⁻¹)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖((x i : ℂ) - z)⁻¹ - ((x i : ℂ) - w)⁻¹‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (‖z - w‖ / (z.im * w.im)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = ‖z - w‖ / (z.im * w.im) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- **Classical semicircle quantile discretization error**:
`‖diagStieltjes γ z - resolventTransform (semicircleReal 0 1) z‖ ≤ 4 / (N * z.im)`. -/
public theorem norm_classical_stieltjes_sub_semicircle_le {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : 0 < z.im) :
    ‖diagStieltjes (fun i : Fin N ↦ semicircleClassicalLocation N i.rev) z -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
      4 / ((N : ℝ) * z.im) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let γ : Fin N → ℝ := fun i ↦ semicircleClassicalLocation N i.rev
  let q : ℕ → ℝ := fun k ↦
    if k = 0 then -2
    else if k < N then semicircleQuantile ((k : ℝ) / (N : ℝ))
    else 2
  have hq0 : q 0 = -2 := by simp [q]
  have hqN : q N = 2 := by simp [q, Nat.ne_of_gt hN]
  have hcdf_q : ∀ k : ℕ, k ≤ N →
      cdf (TauCeti.Probability.semicircleReal 0 1) (q k) = (k : ℝ) / (N : ℝ) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [q, ↓reduceIte, Nat.cast_zero, zero_div]
      exact cdf_semicircleReal_zero_one_of_le_neg_two le_rfl
    · by_cases hkN : k < N
      · simp only [q, hk0, ↓reduceIte, hkN]
        exact cdf_semicircleQuantile ⟨by positivity, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hkN)⟩
      · have hkeq : k = N := le_antisymm hk (not_lt.mp hkN)
        subst hkeq
        simp only [q, hk0, ↓reduceIte, lt_irrefl, div_self hN_pos.ne']
        exact cdf_semicircleReal_zero_one_of_two_le le_rfl
  have hq_mono : ∀ k : ℕ, k < N → q k ≤ q (k + 1) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      by_cases h1N : 1 < N
      · simp only [q, ↓reduceIte, h1N]
        exact (semicircleQuantile_mem_Ioo ⟨by positivity,
          (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr h1N)⟩).1.le
      · simp only [q, ↓reduceIte, h1N]; norm_num
    · by_cases hk1 : k + 1 < N
      · simp only [q, hk0, ↓reduceIte, hk, Nat.succ_ne_zero, hk1]
        have hu1 : (k : ℝ) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by positivity, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hk)⟩
        have hu2 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by positivity, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hk1)⟩
        exact (strictMonoOn_semicircleQuantile hu1 hu2
          (div_lt_div_of_pos_right (by push_cast; linarith) hN_pos)).le
      · simp only [q, hk0, ↓reduceIte, hk, Nat.succ_ne_zero, hk1]
        exact (semicircleQuantile_mem_Ioo ⟨by positivity,
          (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hk)⟩).2.le
  have hγ_mem : ∀ a : Fin N, q a.val ≤ γ a ∧ γ a ≤ q (a.val + 1) := by
    intro a
    have hrev_val : (a.rev.val : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
      rw [Fin.val_rev, Nat.cast_sub a.isLt, Nat.cast_succ]; ring
    have hγ_eq : γ a = semicircleQuantile (((a.val : ℝ) + 1 / 2) / (N : ℝ)) := by
      dsimp only [γ]; rw [semicircleClassicalLocation_def, hrev_val]
      congr 1; field_simp [hN_pos.ne']; ring
    have hu_mid : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_lt_one hN_pos]
        have : (a.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a.isLt
        linarith
    constructor
    · by_cases ha0 : a.val = 0
      · simp only [q, ha0, ↓reduceIte]; rw [hγ_eq]
        exact (semicircleQuantile_mem_Ioo hu_mid).1.le
      · simp only [q, ha0, ↓reduceIte, a.isLt]; rw [hγ_eq]
        have hu1 : (a.val : ℝ) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)) hN_pos,
            (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr a.isLt)⟩
        exact (strictMonoOn_semicircleQuantile hu1 hu_mid
          (div_lt_div_of_pos_right (by linarith) hN_pos)).le
    · by_cases ha1 : a.val + 1 < N
      · simp only [q, Nat.succ_ne_zero, ↓reduceIte, ha1]; rw [hγ_eq]
        have hu2 : ((a.val + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by positivity, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr ha1)⟩
        exact (strictMonoOn_semicircleQuantile hu_mid hu2
          (div_lt_div_of_pos_right (by push_cast; linarith) hN_pos)).le
      · simp only [q, Nat.succ_ne_zero, ↓reduceIte, ha1]; rw [hγ_eq]
        exact (semicircleQuantile_mem_Ioo hu_mid).2.le
  have hmass (a : Fin N) : ∫ t in q a.val..q (a.val + 1), stdSemicircleDensity t = (N : ℝ)⁻¹ := by
    have hd : ∀ t ∈ uIcc (q a.val) (q (a.val + 1)),
        HasDerivAt (cdf (TauCeti.Probability.semicircleReal 0 1)) (stdSemicircleDensity t) t :=
      fun t _ ↦ hasDerivAt_cdf_semicircleReal_zero_one t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_stdSemicircleDensity.intervalIntegrable _ _),
      hcdf_q (a.val + 1) a.isLt, hcdf_q a.val a.isLt.le]
    push_cast; field_simp [hN_pos.ne']; ring
  -- Express `resolventTransform (semicircleReal 0 1) z` as `∫ t in (-2)..2, ρ(t) * (t - z)⁻¹`.
  have hcont_inv : Continuous (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) fun t h0 ↦ ?_
    have him := congrArg Complex.im h0; simp at him; linarith
  have hcont_f : Continuous (fun t : ℝ ↦ (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.comp continuous_stdSemicircleDensity).mul hcont_inv
  have hmsc_eq : resolventTransform (TauCeti.Probability.semicircleReal 0 1) z =
      ∫ t in (-2 : ℝ)..2, (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹ := by
    rw [resolventTransform_apply, semicircleReal_zero_one_eq_withDensity]
    have hmeas_d : Measurable (fun x : ℝ ↦ ENNReal.ofReal (stdSemicircleDensity x)) :=
      ENNReal.measurable_ofReal.comp continuous_stdSemicircleDensity.measurable
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun t : ℝ ↦ (ENNReal.ofReal (stdSemicircleDensity t)).toReal • resolvent z t) =
        fun t ↦ (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹ := by
      ext t
      rw [ENNReal.toReal_ofReal (stdSemicircleDensity_nonneg t), Complex.real_smul]
      simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
    rw [hpt, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hnot : t ∉ Ioo (-2 : ℝ) 2 := fun h ↦ ht ⟨h.1, h.2.le⟩
    have hzero : stdSemicircleDensity t = 0 := by
      by_contra hne
      have hpos : 0 < stdSemicircleDensity t :=
        lt_of_le_of_ne (stdSemicircleDensity_nonneg t) (Ne.symm hne)
      exact hnot (stdSemicircleDensity_pos_iff.mp hpos)
    simp [hzero]
  -- Split `∫ (-2)..2` along `q 0, ..., q N`.
  have hsplit_msc : resolventTransform (TauCeti.Probability.semicircleReal 0 1) z =
      ∑ a : Fin N, ∫ t in q a.val..q (a.val + 1),
        (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹ := by
    rw [hmsc_eq, ← hq0, ← hqN,
      Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in q k..q (k + 1),
        (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹)]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hcont_f.intervalIntegrable (q k) (q (k + 1))).symm
  have hsplit_γ : diagStieltjes γ z =
      ∑ a : Fin N, ∫ t in q a.val..q (a.val + 1),
        (stdSemicircleDensity t : ℂ) * ((γ a : ℂ) - z)⁻¹ := by
    rw [diagStieltjes_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, hmass a]
    simp
  -- Pointwise FTC bound on `‖(γ a - z)⁻¹ - (t - z)⁻¹‖` for `t ∈ [q a, q (a+1)]`.
  let ker : ℝ → ℝ := fun s ↦ ((s - z.re) ^ 2 + z.im ^ 2)⁻¹
  have hcont_ker : Continuous ker := by
    refine Continuous.inv₀ (by fun_prop) fun s ↦ by positivity
  have hker_nn : ∀ s : ℝ, 0 ≤ ker s := fun s ↦ inv_nonneg.mpr (by positivity)
  have hftc_diff (a : Fin N) {t : ℝ} (ht1 : q a.val ≤ t) (ht2 : t ≤ q (a.val + 1)) :
      ‖((γ a : ℂ) - z)⁻¹ - ((t : ℂ) - z)⁻¹‖ ≤ ∫ s in q a.val..q (a.val + 1), ker s := by
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ ↦ ((r : ℂ) - z)⁻¹) (-(((s : ℂ) - z) ^ 2)⁻¹) s := fun s ↦ by
      have hne : (s : ℂ) - z ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
      have hc : HasDerivAt (fun w : ℂ ↦ (w - z)⁻¹) (-(((s : ℂ) - z) ^ 2)⁻¹) (s : ℂ) := by
        simpa [neg_div, one_div] using ((hasDerivAt_id (s : ℂ)).sub_const z).fun_inv hne
      exact hc.comp_ofReal
    have hcont_d : Continuous (fun s : ℝ ↦ -(((s : ℂ) - z) ^ 2)⁻¹) := by
      refine Continuous.neg (Continuous.inv₀
        ((Complex.continuous_ofReal.sub continuous_const).pow 2) fun s h0 ↦ ?_)
      have hne : (s : ℂ) - z ≠ 0 := fun h1 ↦ by
        have := congrArg Complex.im h1; simp at this; linarith
      exact pow_ne_zero 2 hne h0
    have hnorm_d (s : ℝ) : ‖-(((s : ℂ) - z) ^ 2)⁻¹‖ = ker s := by
      rw [norm_neg, norm_inv, norm_pow, norm_real_sub_sq]
    have hsub_eq : ((γ a : ℂ) - z)⁻¹ - ((t : ℂ) - z)⁻¹ =
        ∫ s in t..γ a, -(((s : ℂ) - z) ^ 2)⁻¹ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hcont_d.intervalIntegrable _ _)).symm
    rw [hsub_eq]
    rcases le_total t (γ a) with hle | hle
    · have hmono : ∫ s in t..γ a, ker s ≤ ∫ s in q a.val..q (a.val + 1), ker s := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_ker.intervalIntegrable (μ := volume) (q a.val) t)
          (hcont_ker.intervalIntegrable (μ := volume) t (γ a))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_ker.intervalIntegrable (μ := volume) (q a.val) (γ a))
          (hcont_ker.intervalIntegrable (μ := volume) (γ a) (q (a.val + 1)))
        have hnn1 : 0 ≤ ∫ s in q a.val..t, ker s :=
          intervalIntegral.integral_nonneg ht1 fun s _ ↦ hker_nn s
        have hnn2 : 0 ≤ ∫ s in γ a..q (a.val + 1), ker s :=
          intervalIntegral.integral_nonneg (hγ_mem a).2 fun s _ ↦ hker_nn s
        linarith
      calc ‖∫ s in t..γ a, -(((s : ℂ) - z) ^ 2)⁻¹‖
          ≤ ∫ s in t..γ a, ‖-(((s : ℂ) - z) ^ 2)⁻¹‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle
        _ = ∫ s in t..γ a, ker s := intervalIntegral.integral_congr fun s _ ↦ hnorm_d s
        _ ≤ ∫ s in q a.val..q (a.val + 1), ker s := hmono
    · rw [intervalIntegral.integral_symm, norm_neg]
      have hmono : ∫ s in γ a..t, ker s ≤ ∫ s in q a.val..q (a.val + 1), ker s := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_ker.intervalIntegrable (μ := volume) (q a.val) (γ a))
          (hcont_ker.intervalIntegrable (μ := volume) (γ a) t)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_ker.intervalIntegrable (μ := volume) (q a.val) t)
          (hcont_ker.intervalIntegrable (μ := volume) t (q (a.val + 1)))
        have hnn1 : 0 ≤ ∫ s in q a.val..γ a, ker s :=
          intervalIntegral.integral_nonneg (hγ_mem a).1 fun s _ ↦ hker_nn s
        have hnn2 : 0 ≤ ∫ s in t..q (a.val + 1), ker s :=
          intervalIntegral.integral_nonneg ht2 fun s _ ↦ hker_nn s
        linarith
      calc ‖∫ s in γ a..t, -(((s : ℂ) - z) ^ 2)⁻¹‖
          ≤ ∫ s in γ a..t, ‖-(((s : ℂ) - z) ^ 2)⁻¹‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle
        _ = ∫ s in γ a..t, ker s := intervalIntegral.integral_congr fun s _ ↦ hnorm_d s
        _ ≤ ∫ s in q a.val..q (a.val + 1), ker s := hmono
  have hpiece (a : Fin N) :
      ‖(∫ t in q a.val..q (a.val + 1), (stdSemicircleDensity t : ℂ) * ((γ a : ℂ) - z)⁻¹) -
        (∫ t in q a.val..q (a.val + 1), (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹)‖ ≤
      (N : ℝ)⁻¹ * ∫ s in q a.val..q (a.val + 1), ker s := by
    have hc1 : Continuous (fun t : ℝ ↦ (stdSemicircleDensity t : ℂ) * ((γ a : ℂ) - z)⁻¹) :=
      (Complex.continuous_ofReal.comp continuous_stdSemicircleDensity).mul continuous_const
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hcont_f.intervalIntegrable _ _)]
    calc ‖∫ t in q a.val..q (a.val + 1),
            ((stdSemicircleDensity t : ℂ) * ((γ a : ℂ) - z)⁻¹ -
              (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹)‖
        ≤ ∫ t in q a.val..q (a.val + 1),
            ‖(stdSemicircleDensity t : ℂ) * ((γ a : ℂ) - z)⁻¹ -
              (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹‖ :=
          intervalIntegral.norm_integral_le_integral_norm (hq_mono a.val a.isLt)
      _ ≤ ∫ t in q a.val..q (a.val + 1),
            stdSemicircleDensity t * (∫ s in q a.val..q (a.val + 1), ker s) := by
          refine intervalIntegral.integral_mono_on (hq_mono a.val a.isLt)
            ((hc1.sub hcont_f).norm.intervalIntegrable _ _)
            ((continuous_stdSemicircleDensity.mul continuous_const).intervalIntegrable _ _)
            fun t ht ↦ ?_
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (stdSemicircleDensity_nonneg t)]
          exact mul_le_mul_of_nonneg_left (hftc_diff a ht.1 ht.2) (stdSemicircleDensity_nonneg t)
      _ = (N : ℝ)⁻¹ * ∫ s in q a.val..q (a.val + 1), ker s := by
          rw [intervalIntegral.integral_mul_const, hmass a]
  have hker_int : ∫ s in (-2 : ℝ)..2, ker s ≤ 4 / z.im := by
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ z.im⁻¹ * Real.arctan ((r - z.re) / z.im))
        (ker s) s := fun s ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ (r - z.re) / z.im) z.im⁻¹ s := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id s).sub_const z.re).mul_const z.im⁻¹
      have h2 := (Real.hasDerivAt_arctan ((s - z.re) / z.im)).comp s h1
      have h3 := h2.const_mul z.im⁻¹
      refine h3.congr_deriv ?_
      dsimp only [ker]
      have heq : z.im * (1 + ((s - z.re) / z.im) ^ 2) * z.im = (s - z.re) ^ 2 + z.im ^ 2 := by
        field_simp [hz.ne']; ring
      rw [← heq, mul_inv, mul_inv]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (hcont_ker.intervalIntegrable _ _)]
    have h1 := Real.arctan_lt_pi_div_two ((2 - z.re) / z.im)
    have h2 := Real.neg_pi_div_two_lt_arctan ((-2 - z.re) / z.im)
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    rw [← mul_sub, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hz.le
  rw [hsplit_γ, hsplit_msc, ← Finset.sum_sub_distrib]
  calc ‖∑ a : Fin N,
          ((∫ t in q a.val..q (a.val + 1), (stdSemicircleDensity t : ℂ) * ((γ a : ℂ) - z)⁻¹) -
            (∫ t in q a.val..q (a.val + 1), (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹))‖
      ≤ ∑ a : Fin N,
          ‖(∫ t in q a.val..q (a.val + 1), (stdSemicircleDensity t : ℂ) * ((γ a : ℂ) - z)⁻¹) -
            (∫ t in q a.val..q (a.val + 1), (stdSemicircleDensity t : ℂ) * ((t : ℂ) - z)⁻¹)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : Fin N, (N : ℝ)⁻¹ * ∫ s in q a.val..q (a.val + 1), ker s :=
        Finset.sum_le_sum fun a _ ↦ hpiece a
    _ = (N : ℝ)⁻¹ * ∑ a : Fin N, ∫ s in q a.val..q (a.val + 1), ker s :=
        (Finset.mul_sum _ _ _).symm
    _ = (N : ℝ)⁻¹ * ∫ s in (-2 : ℝ)..2, ker s := by
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s in q k..q (k + 1), ker s), ← hq0, ← hqN]
        exact intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
          hcont_ker.intervalIntegrable (q k) (q (k + 1))
    _ ≤ (N : ℝ)⁻¹ * (4 / z.im) := mul_le_mul_of_nonneg_left hker_int (by positivity)
    _ = 4 / ((N : ℝ) * z.im) := by field_simp [hN_pos.ne', hz.ne']

/-- **Uniform bound on `diagStieltjes d_u z`** on the exterior, large-imaginary-part, and bulk
regions for a monotone, bounded, bulk-rigid real spectrum `d` and deformation parameter
`u ∈ [0, 1]`. -/
public theorem norm_diagStieltjes_deformed_le {N : ℕ} (hN : 1 ≤ N)
    {d : Fin N → ℝ} (hd_mono : Monotone d)
    {B : ℝ} (hB : 0 ≤ B) (hd_bd : ∀ i : Fin N, |d i| ≤ B)
    {α_rig α_in α_mid : ℝ}
    (hα_rig : 0 < α_rig) (hα_lt₁ : α_rig < α_in) (hα_lt₂ : α_in < α_mid) (hα_mid : α_mid < 1 / 2)
    {δ_rig : ℝ} (hδ_rig : 0 ≤ δ_rig)
    (hd_rig : ∀ i : Fin N, α_rig * (N : ℝ) ≤ (i.val : ℝ) + 1 →
      (i.val : ℝ) + 1 ≤ (1 - α_rig) * (N : ℝ) →
      |d i - semicircleClassicalLocation N i.rev| ≤ δ_rig)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {r₀ m_re m_im δ_q : ℝ}
    (hr₀_pos : 0 < r₀) (hmre_pos : 0 < m_re) (hmim_pos : 0 < m_im)
    (hδq_pos : 0 < δ_q)
    (hδq_le : δ_q ≤ semicircleQuantile α_mid - semicircleQuantile α_in)
    (hN_α : 1 ≤ α_rig * (N : ℝ))
    (hN_bulk : 1 ≤ (1 - 2 * α_rig) * (N : ℝ))
    (hN_in : 3 / (2 * (N : ℝ)) ≤ α_in - α_rig)
    (hNr₀ : 1 ≤ (N : ℝ) * r₀)
    (hδu_r₀ : 8 * (B * u + δ_rig) ≤ r₀)
    (hδu_δq : B * u + δ_rig ≤ δ_q / 2)
    {z : ℂ} (hz_lo : r₀ ≤ z.im)
    (hreg : (B + m_re ≤ |z.re|) ∨ (m_im ≤ z.im) ∨ (|z.re| ≤ -semicircleQuantile α_mid)) :
    ‖diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z‖ ≤
      max m_re⁻¹ (max m_im⁻¹ (6 + 3 / δ_q)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz_pos : 0 < z.im := lt_of_lt_of_le hr₀_pos hz_lo
  set d_u : Fin N → ℝ := fun i ↦ Real.sqrt (1 - u) * d i
  have hsqrt_le1 : Real.sqrt (1 - u) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hdu_bd : ∀ i : Fin N, |d_u i| ≤ B := fun i ↦ by
    dsimp only [d_u]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsqrt_le1).trans (hd_bd i)
  rcases hreg with hre_ext | him_hi | hx_bulk
  · -- Region (a): `B + m_re ≤ |z.re|`.
    rw [diagStieltjes_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm (i : Fin N) : ‖((d_u i : ℂ) - z)⁻¹‖ ≤ m_re⁻¹ := by
      rw [norm_inv]
      have hre : m_re ≤ ‖(d_u i : ℂ) - z‖ := by
        have h1 : m_re ≤ |d_u i - z.re| := by
          have htri : |z.re| ≤ |d_u i - z.re| + |d_u i| := by
            have heq : z.re = -(d_u i - z.re) + d_u i := by ring
            calc |z.re| = |-(d_u i - z.re) + d_u i| := congrArg abs heq
              _ ≤ |-(d_u i - z.re)| + |d_u i| := abs_add_le _ _
              _ = |d_u i - z.re| + |d_u i| := by rw [abs_neg]
          linarith [hdu_bd i]
        have h2 : |((d_u i : ℂ) - z).re| ≤ ‖(d_u i : ℂ) - z‖ := Complex.abs_re_le_norm _
        simp only [Complex.sub_re, Complex.ofReal_re] at h2
        exact h1.trans h2
      exact inv_anti₀ hmre_pos hre
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((d_u i : ℂ) - z)⁻¹‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖((d_u i : ℂ) - z)⁻¹‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, m_re⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = m_re⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
      _ ≤ max m_re⁻¹ (max m_im⁻¹ (6 + 3 / δ_q)) := le_max_left _ _
  · -- Region (b): `m_im ≤ z.im`.
    rw [diagStieltjes_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm (i : Fin N) : ‖((d_u i : ℂ) - z)⁻¹‖ ≤ m_im⁻¹ := by
      rw [norm_inv]
      have him : m_im ≤ ‖(d_u i : ℂ) - z‖ := by
        have h := Complex.abs_im_le_norm ((d_u i : ℂ) - z)
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz_pos] at h
        linarith
      exact inv_anti₀ hmim_pos him
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((d_u i : ℂ) - z)⁻¹‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖((d_u i : ℂ) - z)⁻¹‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, m_im⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = m_im⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
      _ ≤ max m_re⁻¹ (max m_im⁻¹ (6 + 3 / δ_q)) :=
          (le_max_left _ _).trans (le_max_right _ _)
  · -- Region (c): `|z.re| ≤ -semicircleQuantile α_mid` and `r₀ ≤ z.im`.
    set q_in' : ℝ := semicircleQuantile α_in
    set q_mid : ℝ := semicircleQuantile α_mid
    have hu_in' : α_in ∈ Ioo (0 : ℝ) 1 :=
      ⟨hα_rig.trans hα_lt₁, hα_lt₂.trans (hα_mid.trans (by norm_num))⟩
    have hu_mid : α_mid ∈ Ioo (0 : ℝ) 1 :=
      ⟨hα_rig.trans (hα_lt₁.trans hα_lt₂), hα_mid.trans (by norm_num)⟩
    let γ : Fin N → ℝ := fun i ↦ semicircleClassicalLocation N i.rev
    set δ_u : ℝ := B * u + δ_rig
    have hδu_nn : 0 ≤ δ_u := by positivity
    have h1sub : 1 - Real.sqrt (1 - u) ≤ u := by
      have hsq : (1 - Real.sqrt (1 - u)) * (1 + Real.sqrt (1 - u)) = u := by
        have := Real.mul_self_sqrt (sub_nonneg.mpr hu1)
        nlinarith
      nlinarith [Real.sqrt_nonneg (1 - u)]
    have hdu_diff_bulk : ∀ i : Fin N, α_rig * (N : ℝ) ≤ (i.val : ℝ) + 1 →
        (i.val : ℝ) + 1 ≤ (1 - α_rig) * (N : ℝ) → |d_u i - γ i| ≤ δ_u := by
      intro i hi1 hi2
      have h1 : |d i - γ i| ≤ δ_rig := hd_rig i hi1 hi2
      have h3 : |d_u i - d i| ≤ B * u := by
        have heq : d_u i - d i = -(1 - Real.sqrt (1 - u)) * d i := by dsimp only [d_u]; ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hsqrt_le1)]
        calc (1 - Real.sqrt (1 - u)) * |d i| ≤ u * B :=
              mul_le_mul h1sub (hd_bd i) (abs_nonneg _) hu0
          _ = B * u := mul_comm _ _
      calc |d_u i - γ i| ≤ |d_u i - d i| + |d i - γ i| := abs_sub_le _ (d i) _
        _ ≤ B * u + δ_rig := add_le_add h3 h1
    have hγ_st_le : ‖diagStieltjes γ z‖ ≤ 5 := by
      have h1 := norm_classical_stieltjes_sub_semicircle_le hN hz_pos
      have h2 : ‖resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ 1 :=
        norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
      have h3 : 4 / ((N : ℝ) * z.im) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (N : ℝ) * z.im :=
          hNr₀.trans (mul_le_mul_of_nonneg_left hz_lo hN_pos.le)
        linarith
      have htri : ‖diagStieltjes γ z‖ ≤
          ‖diagStieltjes γ z -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ +
            ‖resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ := by
        simpa using norm_add_le
          (diagStieltjes γ z - resolventTransform (TauCeti.Probability.semicircleReal 0 1) z)
          (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z)
      linarith
    have hγ_im_le : (diagStieltjes γ z).im ≤ 5 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hγ_st_le
    -- Split `Fin N` into bulk indices and edge indices.
    let I_bulk : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦
      α_rig * (N : ℝ) ≤ (i.val : ℝ) + 1 ∧ (i.val : ℝ) + 1 ≤ (1 - α_rig) * (N : ℝ)
    have hαN_bulk : α_rig * (N : ℝ) + 1 ≤ (1 - α_rig) * (N : ℝ) := by linarith only [hN_bulk]
    have h1_αN : (1 - α_rig) * (N : ℝ) ≤ (N : ℝ) := by nlinarith only [hα_rig, hN_pos]
    have hlo_lt : Nat.ceil (α_rig * (N : ℝ)) - 1 < N := by
      have h1 : (Nat.ceil (α_rig * (N : ℝ)) : ℝ) < α_rig * (N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : Nat.ceil (α_rig * (N : ℝ)) ≤ N := by
        exact_mod_cast (show (Nat.ceil (α_rig * (N : ℝ)) : ℝ) ≤ N by
          linarith only [h1, hαN_bulk, h1_αN])
      have hpos : 1 ≤ Nat.ceil (α_rig * (N : ℝ)) := Nat.ceil_pos.mpr (by positivity)
      omega
    let i_lo : Fin N := ⟨Nat.ceil (α_rig * (N : ℝ)) - 1, hlo_lt⟩
    have hi_lo_val : (i_lo.val : ℝ) + 1 = (Nat.ceil (α_rig * (N : ℝ)) : ℝ) := by
      have hpos : 1 ≤ Nat.ceil (α_rig * (N : ℝ)) := Nat.ceil_pos.mpr (by positivity)
      dsimp only [i_lo]; rw [Nat.cast_sub hpos]; simp
    have hi_lo_mem : i_lo ∈ I_bulk := by
      simp only [I_bulk, Finset.mem_filter, Finset.mem_univ, true_and, hi_lo_val]
      refine ⟨Nat.le_ceil _, ?_⟩
      have hlt : (Nat.ceil (α_rig * (N : ℝ)) : ℝ) < α_rig * (N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith only [hlt, hαN_bulk]
    have hγ_lo_le : γ i_lo ≤ q_in' := by
      have hrev_val : (i_lo.rev.val : ℝ) = (N : ℝ) - 1 - (i_lo.val : ℝ) := by
        rw [Fin.val_rev, Nat.cast_sub i_lo.isLt, Nat.cast_succ]; ring
      have hγ_eq : γ i_lo = semicircleQuantile (((i_lo.val : ℝ) + 1 / 2) / (N : ℝ)) := by
        dsimp only [γ]; rw [semicircleClassicalLocation_def, hrev_val]
        congr 1; field_simp [hN_pos.ne']; ring
      rw [hγ_eq]
      have hlt : (Nat.ceil (α_rig * (N : ℝ)) : ℝ) < α_rig * (N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h3N : 3 / (2 * (N : ℝ)) ≤ α_in - α_rig := hN_in
      have hu_le : ((i_lo.val : ℝ) + 1 / 2) / (N : ℝ) ≤ α_in := by
        rw [div_le_iff₀ hN_pos]
        have hmul : (3 / (2 * (N : ℝ))) * (N : ℝ) ≤ (α_in - α_rig) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right h3N hN_pos.le
        have h32 : (3 / (2 * (N : ℝ))) * (N : ℝ) = 3 / 2 := by field_simp [hN_pos.ne']
        linarith only [hi_lo_val, hlt, hmul, h32]
      have hu_mem : ((i_lo.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by positivity, lt_of_le_of_lt hu_le hu_in'.2⟩
      exact strictMonoOn_semicircleQuantile.monotoneOn hu_mem hu_in' hu_le
    have hhi_lt : Nat.floor ((1 - α_rig) * (N : ℝ)) - 1 < N := by
      have h1 : Nat.floor ((1 - α_rig) * (N : ℝ)) ≤ N := Nat.floor_le_of_le h1_αN
      have hpos : 1 ≤ Nat.floor ((1 - α_rig) * (N : ℝ)) :=
        Nat.le_floor (by push_cast; linarith only [hαN_bulk, hN_α])
      omega
    let i_hi : Fin N := ⟨Nat.floor ((1 - α_rig) * (N : ℝ)) - 1, hhi_lt⟩
    have hi_hi_val : (i_hi.val : ℝ) + 1 = (Nat.floor ((1 - α_rig) * (N : ℝ)) : ℝ) := by
      have hpos : 1 ≤ Nat.floor ((1 - α_rig) * (N : ℝ)) :=
        Nat.le_floor (by push_cast; linarith only [hαN_bulk, hN_α])
      dsimp only [i_hi]; rw [Nat.cast_sub hpos]; simp
    have hi_hi_mem : i_hi ∈ I_bulk := by
      simp only [I_bulk, Finset.mem_filter, Finset.mem_univ, true_and, hi_hi_val]
      have hfl1 : (1 - α_rig) * (N : ℝ) - 1 < (Nat.floor ((1 - α_rig) * (N : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((1 - α_rig) * (N : ℝ))]
      exact ⟨by linarith only [hfl1, hαN_bulk],
        Nat.floor_le (by linarith only [hαN_bulk, hN_α])⟩
    have hγ_hi_ge : -q_in' ≤ γ i_hi := by
      have hrev_val : (i_hi.rev.val : ℝ) = (N : ℝ) - 1 - (i_hi.val : ℝ) := by
        rw [Fin.val_rev, Nat.cast_sub i_hi.isLt, Nat.cast_succ]; ring
      have hγ_eq : γ i_hi = semicircleQuantile (((i_hi.val : ℝ) + 1 / 2) / (N : ℝ)) := by
        dsimp only [γ]; rw [semicircleClassicalLocation_def, hrev_val]
        congr 1; field_simp [hN_pos.ne']; ring
      rw [hγ_eq, ← semicircleQuantile_one_sub hu_in']
      have hfl1 : (1 - α_rig) * (N : ℝ) - 1 < (Nat.floor ((1 - α_rig) * (N : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((1 - α_rig) * (N : ℝ))]
      have h3N : 3 / (2 * (N : ℝ)) ≤ α_in - α_rig := hN_in
      have hu_ge : 1 - α_in ≤ ((i_hi.val : ℝ) + 1 / 2) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]
        have hmul : (3 / (2 * (N : ℝ))) * (N : ℝ) ≤ (α_in - α_rig) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right h3N hN_pos.le
        have h32 : (3 / (2 * (N : ℝ))) * (N : ℝ) = 3 / 2 := by field_simp [hN_pos.ne']
        linarith only [hi_hi_val, hfl1, hmul, h32]
      have hu_mem : ((i_hi.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by linarith only [hu_in'.2]) hu_ge,
          (div_lt_one hN_pos).mpr (by
            have hlt_i : (i_hi.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i_hi.isLt
            linarith only [hlt_i])⟩
      exact strictMonoOn_semicircleQuantile.monotoneOn
        ⟨by linarith only [hu_in'.2], by linarith only [hu_in'.1]⟩ hu_mem hu_ge
    -- Bound bulk difference sum and edge sum separately.
    have hbulk_term : ∀ i ∈ I_bulk,
        ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ ≤
          ((3 / 2 : ℝ) * δ_u / z.im) * (((γ i : ℂ) - z)⁻¹).im := by
      intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      have hdiff := hdu_diff_bulk i hmem.1 hmem.2
      have hnz1 : (d_u i : ℂ) - z ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have hnz2 : (γ i : ℂ) - z ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have heq : ((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹ =
          ((γ i - d_u i : ℝ) : ℂ) / (((d_u i : ℂ) - z) * ((γ i : ℂ) - z)) := by
        field_simp [hnz1, hnz2]; push_cast; ring
      have hnorm_ge : (2 / 3 : ℝ) * ‖(γ i : ℂ) - z‖ ≤ ‖(d_u i : ℂ) - z‖ := by
        have htri : ‖(γ i : ℂ) - z‖ ≤ ‖(d_u i : ℂ) - z‖ + |d_u i - γ i| := by
          have h1 : (γ i : ℂ) - z = ((d_u i : ℂ) - z) + ((γ i - d_u i : ℝ) : ℂ) := by
            push_cast; ring
          rw [h1]
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        have him_le : z.im ≤ ‖(d_u i : ℂ) - z‖ := by
          have h := Complex.abs_im_le_norm ((d_u i : ℂ) - z)
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz_pos] at h
          exact h
        linarith only [htri, him_le, hdiff, hδu_r₀, hz_lo, hδu_nn]
      rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have hden_pos : 0 < (2 / 3 : ℝ) * ‖(γ i : ℂ) - z‖ * ‖(γ i : ℂ) - z‖ := by
        have : 0 < ‖(γ i : ℂ) - z‖ := norm_pos_iff.mpr hnz2
        positivity
      calc |d_u i - γ i| / (‖(d_u i : ℂ) - z‖ * ‖(γ i : ℂ) - z‖)
          ≤ δ_u / ((2 / 3 : ℝ) * ‖(γ i : ℂ) - z‖ * ‖(γ i : ℂ) - z‖) :=
            div_le_div₀ hδu_nn hdiff hden_pos
              (mul_le_mul_of_nonneg_right hnorm_ge (norm_nonneg _))
        _ = ((3 / 2 : ℝ) * δ_u / z.im) * (z.im / ((γ i - z.re) ^ 2 + z.im ^ 2)) := by
            rw [← norm_real_sub_sq]
            have hnz_norm : ‖(γ i : ℂ) - z‖ ≠ 0 := norm_ne_zero_iff.mpr hnz2
            field_simp [hz_pos.ne', hnz_norm]
        _ = ((3 / 2 : ℝ) * δ_u / z.im) * (((γ i : ℂ) - z)⁻¹).im := by
            rw [im_inv_real_sub (γ i) z]
    have hedge_term : ∀ i ∉ I_bulk,
        ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ ≤ 3 / δ_q := by
      intro i hi
      have hnot : (i.val : ℝ) + 1 < α_rig * (N : ℝ) ∨
          (1 - α_rig) * (N : ℝ) < (i.val : ℝ) + 1 := by
        simp only [I_bulk, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi
        exact hi
      have hre_z := abs_le.mp hx_bulk
      have hδq_gap : δ_q ≤ q_mid - q_in' := hδq_le
      rcases hnot with hlt | hgt
      · have hi_le : i ≤ i_lo := by
          have h1 : (i.val : ℝ) + 1 < (i_lo.val : ℝ) + 1 :=
            lt_of_lt_of_le hlt (Finset.mem_filter.mp hi_lo_mem).2.1
          have h2 : (i.val : ℝ) ≤ (i_lo.val : ℝ) := by linarith only [h1]
          exact Fin.le_def.mpr ((Nat.cast_le (α := ℝ)).mp h2)
        have hγ_le : γ i ≤ q_in' :=
          ((strictAnti_semicircleClassicalLocation N).antitone (Fin.rev_le_rev.mpr hi_le)).trans
            hγ_lo_le
        have hdu_le : d_u i ≤ q_in' + δ_q / 2 := by
          have h1 : d_u i ≤ d_u i_lo :=
            mul_le_mul_of_nonneg_left (hd_mono hi_le) (Real.sqrt_nonneg _)
          have h2 : d_u i_lo - γ i_lo ≤ δ_u :=
            (abs_le.mp (hdu_diff_bulk i_lo (Finset.mem_filter.mp hi_lo_mem).2.1
              (Finset.mem_filter.mp hi_lo_mem).2.2)).2
          linarith only [h1, h2, hγ_lo_le, hδu_δq]
        have h1 : ‖((d_u i : ℂ) - z)⁻¹‖ ≤ 2 / δ_q := by
          rw [norm_inv]
          have hre : δ_q / 2 ≤ ‖(d_u i : ℂ) - z‖ := by
            have ha := Complex.abs_re_le_norm ((d_u i : ℂ) - z)
            simp only [Complex.sub_re, Complex.ofReal_re] at ha
            have hneg : δ_q / 2 ≤ -(d_u i - z.re) := by linarith only [hdu_le, hre_z.1, hδq_gap]
            exact hneg.trans ((neg_le_abs _).trans ha)
          calc ‖(d_u i : ℂ) - z‖⁻¹ ≤ (δ_q / 2)⁻¹ := inv_anti₀ (by positivity) hre
            _ = 2 / δ_q := by rw [inv_div]
        have h2 : ‖((γ i : ℂ) - z)⁻¹‖ ≤ 1 / δ_q := by
          rw [norm_inv]
          have hre : δ_q ≤ ‖(γ i : ℂ) - z‖ := by
            have ha := Complex.abs_re_le_norm ((γ i : ℂ) - z)
            simp only [Complex.sub_re, Complex.ofReal_re] at ha
            have hneg : δ_q ≤ -(γ i - z.re) := by linarith only [hγ_le, hre_z.1, hδq_gap]
            exact hneg.trans ((neg_le_abs _).trans ha)
          calc ‖(γ i : ℂ) - z‖⁻¹ ≤ δ_q⁻¹ := inv_anti₀ hδq_pos hre
            _ = 1 / δ_q := (one_div _).symm
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      · have hi_ge : i_hi ≤ i := by
          have h1 : (i_hi.val : ℝ) + 1 < (i.val : ℝ) + 1 :=
            lt_of_le_of_lt (Finset.mem_filter.mp hi_hi_mem).2.2 hgt
          have h2 : (i_hi.val : ℝ) ≤ (i.val : ℝ) := by linarith only [h1]
          exact Fin.le_def.mpr ((Nat.cast_le (α := ℝ)).mp h2)
        have hγ_ge : -q_in' ≤ γ i :=
          hγ_hi_ge.trans
            ((strictAnti_semicircleClassicalLocation N).antitone (Fin.rev_le_rev.mpr hi_ge))
        have hdu_ge : -q_in' - δ_q / 2 ≤ d_u i := by
          have h1 : d_u i_hi ≤ d_u i :=
            mul_le_mul_of_nonneg_left (hd_mono hi_ge) (Real.sqrt_nonneg _)
          have h2 : -δ_u ≤ d_u i_hi - γ i_hi :=
            (abs_le.mp (hdu_diff_bulk i_hi (Finset.mem_filter.mp hi_hi_mem).2.1
              (Finset.mem_filter.mp hi_hi_mem).2.2)).1
          linarith only [h1, h2, hγ_hi_ge, hδu_δq]
        have h1 : ‖((d_u i : ℂ) - z)⁻¹‖ ≤ 2 / δ_q := by
          rw [norm_inv]
          have hre : δ_q / 2 ≤ ‖(d_u i : ℂ) - z‖ := by
            have ha := Complex.abs_re_le_norm ((d_u i : ℂ) - z)
            simp only [Complex.sub_re, Complex.ofReal_re] at ha
            have hpos : δ_q / 2 ≤ d_u i - z.re := by linarith only [hdu_ge, hre_z.2, hδq_gap]
            exact hpos.trans ((le_abs_self _).trans ha)
          calc ‖(d_u i : ℂ) - z‖⁻¹ ≤ (δ_q / 2)⁻¹ := inv_anti₀ (by positivity) hre
            _ = 2 / δ_q := by rw [inv_div]
        have h2 : ‖((γ i : ℂ) - z)⁻¹‖ ≤ 1 / δ_q := by
          rw [norm_inv]
          have hre : δ_q ≤ ‖(γ i : ℂ) - z‖ := by
            have ha := Complex.abs_re_le_norm ((γ i : ℂ) - z)
            simp only [Complex.sub_re, Complex.ofReal_re] at ha
            have hpos : δ_q ≤ γ i - z.re := by linarith only [hγ_ge, hre_z.2, hδq_gap]
            exact hpos.trans ((le_abs_self _).trans ha)
          calc ‖(γ i : ℂ) - z‖⁻¹ ≤ δ_q⁻¹ := inv_anti₀ hδq_pos hre
            _ = 1 / δ_q := (one_div _).symm
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hcoeff_le : (3 / 2 : ℝ) * δ_u / z.im ≤ 1 / 5 := by
      rw [div_le_iff₀ hz_pos]
      linarith only [hδu_r₀, hz_lo, hz_pos]
    have hdiff_le : ‖diagStieltjes d_u z - diagStieltjes γ z‖ ≤ 1 + 3 / δ_q := by
      rw [diagStieltjes_def, diagStieltjes_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
        norm_inv, Complex.norm_natCast]
      have hsum_split : ∑ i : Fin N, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ =
          (∑ i ∈ I_bulk, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖) +
          (∑ i ∈ I_bulkᶜ, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖) := by
        rw [Finset.sum_add_sum_compl]
      have hbulk_sum : (N : ℝ)⁻¹ * ∑ i ∈ I_bulk, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ ≤
          1 := by
        have h1 : ∑ i ∈ I_bulk, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ ≤
            ((3 / 2 : ℝ) * δ_u / z.im) * ∑ i : Fin N, (((γ i : ℂ) - z)⁻¹).im := by
          calc ∑ i ∈ I_bulk, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖
              ≤ ∑ i ∈ I_bulk, ((3 / 2 : ℝ) * δ_u / z.im) *
                  (((γ i : ℂ) - z)⁻¹).im := Finset.sum_le_sum hbulk_term
            _ = ((3 / 2 : ℝ) * δ_u / z.im) *
                  ∑ i ∈ I_bulk, (((γ i : ℂ) - z)⁻¹).im := (Finset.mul_sum _ _ _).symm
            _ ≤ ((3 / 2 : ℝ) * δ_u / z.im) *
                  ∑ i : Fin N, (((γ i : ℂ) - z)⁻¹).im := by
                refine mul_le_mul_of_nonneg_left
                  (Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_) (by positivity)
                rw [im_inv_real_sub (γ i) z]; positivity
        have him_eq : (N : ℝ)⁻¹ * ∑ i : Fin N, (((γ i : ℂ) - z)⁻¹).im =
            (diagStieltjes γ z).im := by
          rw [diagStieltjes_def, Complex.mul_im, Complex.im_sum]
          have hre : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
          have him0 : ((N : ℂ)⁻¹).im = 0 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
          rw [hre, him0, zero_mul, add_zero]
        calc (N : ℝ)⁻¹ * ∑ i ∈ I_bulk, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖
            ≤ (N : ℝ)⁻¹ * (((3 / 2 : ℝ) * δ_u / z.im) *
                ∑ i : Fin N, (((γ i : ℂ) - z)⁻¹).im) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((3 / 2 : ℝ) * δ_u / z.im) * (diagStieltjes γ z).im := by
              rw [← him_eq]; ring
          _ ≤ (1 / 5) * 5 := mul_le_mul hcoeff_le hγ_im_le
              (by
                rw [← him_eq]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
                rw [im_inv_real_sub (γ i) z]; positivity)
              (by norm_num)
          _ = 1 := by norm_num
      have hedge_sum : (N : ℝ)⁻¹ * ∑ i ∈ I_bulkᶜ, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ ≤
          3 / δ_q := by
        have h1 : ∑ i ∈ I_bulkᶜ, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ ≤
            (N : ℝ) * (3 / δ_q) := by
          calc ∑ i ∈ I_bulkᶜ, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖
              ≤ ∑ _i ∈ I_bulkᶜ, (3 / δ_q) :=
                Finset.sum_le_sum fun i hi ↦ hedge_term i (Finset.mem_compl.mp hi)
            _ = (I_bulkᶜ.card : ℝ) * (3 / δ_q) := by simp
            _ ≤ (N : ℝ) * (3 / δ_q) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (Finset.card_le_univ I_bulkᶜ).trans_eq (Fintype.card_fin N)
        calc (N : ℝ)⁻¹ * ∑ i ∈ I_bulkᶜ, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖
            ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (3 / δ_q)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 3 / δ_q := by field_simp [hN_pos.ne']
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (N : ℝ)⁻¹ * ∑ i ∈ I_bulk, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ +
            (N : ℝ)⁻¹ * ∑ i ∈ I_bulkᶜ, ‖((d_u i : ℂ) - z)⁻¹ - ((γ i : ℂ) - z)⁻¹‖ := by
            rw [hsum_split, mul_add]
        _ ≤ 1 + 3 / δ_q := add_le_add hbulk_sum hedge_sum
    have htri : ‖diagStieltjes d_u z‖ ≤
        ‖diagStieltjes d_u z - diagStieltjes γ z‖ + ‖diagStieltjes γ z‖ := by
      simpa using norm_add_le (diagStieltjes d_u z - diagStieltjes γ z) (diagStieltjes γ z)
    have hbd_c : ‖diagStieltjes d_u z‖ ≤ 6 + 3 / δ_q := by linarith
    exact hbd_c.trans ((le_max_right _ _).trans (le_max_right _ _))

end DiagStieltjesBounds

/-! ### Section 2: Unconditional single-point Schur large-deviation event -/

section DeformedSchurLD

/-- Deformed Hermitian matrix `diagReal (√(1 - u) d) + √u · hermMatrixOfUpper x`. -/
@[expose] public def deformedMat {N : ℕ} (d : Fin N → ℝ) (u : ℝ) (x : BUpIdx N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  diagReal (fun i ↦ Real.sqrt (1 - u) * d i) + ((Real.sqrt u : ℝ) : ℂ) • hermMatrixOfUpper x

/-- Definitional expansion of `deformedMat`. -/
public theorem deformedMat_def {N : ℕ} (d : Fin N → ℝ) (u : ℝ) (x : BUpIdx N → ℂ) :
    deformedMat d u x =
      diagReal (fun i ↦ Real.sqrt (1 - u) * d i) +
        ((Real.sqrt u : ℝ) : ℂ) • hermMatrixOfUpper x := rfl

/-- `deformedMat d u x` is always Hermitian. -/
public theorem isHermitian_deformedMat {N : ℕ} (d : Fin N → ℝ) (u : ℝ) (x : BUpIdx N → ℂ) :
    (deformedMat d u x).IsHermitian := by
  rw [deformedMat_def]
  refine (isHermitian_diagReal _).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isHermitian_hermMatrixOfUpper x).eq]

/-- Pulling back `deformedMat` by `upperMap (gaussianEnsemble 2 N)` gives `matrixOUMix`. -/
public theorem deformedMat_upperMap_eq {N : ℕ} (d : Fin N → ℝ) (u : ℝ) (g : Fin N × Fin N → ℝ) :
    deformedMat d u (upperMap (TauCeti.Probability.gaussianEnsemble 2 N) g) =
      matrixOUMix u (diagReal d) g := by
  rw [deformedMat_def, matrixOUMix_def,
    hermMatrixOfUpper_upperMap
      (fun g' ↦ TauCeti.Probability.isHermitian_gaussianEnsemble 2 N g') g]
  congr 1; ext i j
  simp only [diagReal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `bMinRes` of `deformedMat d u` is continuous in `x`. -/
public theorem continuous_minorRes_deformedMat {N : ℕ} (d : Fin N → ℝ) (u : ℝ)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) (a b : Fin N) :
    Continuous (fun x : BUpIdx N → ℂ ↦ bMinRes (deformedMat d u x) T z a b) := by
  let φ : (BUpIdx N → ℂ) → (BUpIdx N → ℂ) := fun x e ↦
    if e.1.1 = e.1.2 then
      ((Real.sqrt (1 - u) * d e.1.1 : ℝ) : ℂ) + ((Real.sqrt u : ℝ) : ℂ) * x e
    else ((Real.sqrt u : ℝ) : ℂ) * x e
  have hφ : Continuous φ := continuous_pi fun e ↦ by dsimp only [φ]; split_ifs <;> fun_prop
  have heq : ∀ x, deformedMat d u x = hermMatrixOfUpper (φ x) := fun x ↦ by
    ext i j
    simp only [deformedMat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagReal_apply,
      hermMatrixOfUpper_def]
    by_cases hij : i ≤ j
    · by_cases he : i = j
      · subst he; simp [φ, Complex.add_re, Complex.mul_re]
      · simp [hij, he, φ]
    · have hne : i ≠ j := fun h ↦ hij h.le
      have hne' : j ≠ i := hne.symm
      simp [hij, hne, hne', φ, star_mul', mul_comm]
  exact ((continuous_minorRes_hermMatrixOfUpper_apply T hz a b).comp hφ).congr fun x ↦ by
    rw [Function.comp_apply, heq x]

/-- `mergeRow i` preserves `bMinRes (deformedMat d u ·) T z` whenever `i ∈ T`. -/
public theorem minorRes_deformedMat_mergeRow_of_mem {N : ℕ} (d : Fin N → ℝ) (u : ℝ)
    (T : Finset (Fin N)) (z : ℂ) {i : Fin N} (hi : i ∈ T) (x y : BUpIdx N → ℂ) :
    bMinRes (deformedMat d u (mergeRow i x y)) T z =
      bMinRes (deformedMat d u x) T z := by
  refine minorRes_congr_outside T z fun a b ha hb ↦ ?_
  have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
  have hbi : b ≠ i := fun h ↦ hb (h ▸ hi)
  simp only [deformedMat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 2
  rw [hermMatrixOfUpper_def, hermMatrixOfUpper_def]
  by_cases h1 : a ≤ b
  · by_cases h2 : a = b
    · subst h2; simp [mergeRow_def, rowSet_def, hbi]
    · simp [h1, h2, mergeRow_def, rowSet_def, hai, hbi]
  · simp [h1, mergeRow_def, rowSet_def, hai, hbi]

/-- Single-point large-deviation event for the Schur complement of `deformedMat d u x`. -/
@[expose] public def deformedLDEvent {N : ℕ} (d : Fin N → ℝ) (u : ℝ) (z : ℂ) (ε₁ : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) : Set (BUpIdx N → ℂ) :=
  {x | ∀ i : Fin N,
    ‖hermMatrixOfUpper x i i‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N ∧
    ‖∑ a ∈ Finset.univ.erase i,
        ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
          bMinRes (deformedMat d u x) {i} z a a‖ ≤
      (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Finset.univ.erase i,
          ‖bMinRes (deformedMat d u x) {i} z a a‖ ^ 2) ∧
    ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        hermMatrixOfUpper x i a * bMinRes (deformedMat d u x) {i} z a b *
          hermMatrixOfUpper x b i‖ ≤
      (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          ‖bMinRes (deformedMat d u x) {i} z a b‖ ^ 2)}

private lemma measureReal_ratio_gt_deformed {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {N q : ℕ} (hN : 1 ≤ N) {ε₁ K0 : ℝ} (hK0 : 0 ≤ K0)
    {merge : α → α → α} (hmp : MeasurePreserving (fun p : α × α ↦ merge p.1 p.2) (ν.prod ν) ν)
    {F : α → ℂ} {D : α → ℝ} (hF : Measurable F) (hD : Measurable D)
    (hD_nn : ∀ x, 0 ≤ D x) (hzero : ∀ x, D x = 0 → F x = 0)
    (hinner : ∀ x, ∫⁻ y, ENNReal.ofReal ((‖F (merge x y)‖ / D (merge x y)) ^ (2 * q)) ∂ν ≤
      ENNReal.ofReal (K0 / (N : ℝ) ^ (2 * q))) :
    ν.real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * D x < ‖F x‖} ≤
      K0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hratio_meas : Measurable (fun x ↦ (‖F x‖ / D x) ^ (2 * q)) :=
    (hF.norm.div hD).pow_const (2 * q)
  have hK_nn : 0 ≤ K0 / (N : ℝ) ^ (2 * q) := by positivity
  have hlint : ∫⁻ x, ENNReal.ofReal ((‖F x‖ / D x) ^ (2 * q)) ∂ν ≤
      ENNReal.ofReal (K0 / (N : ℝ) ^ (2 * q)) := by
    calc ∫⁻ x, ENNReal.ofReal ((‖F x‖ / D x) ^ (2 * q)) ∂ν
        = ∫⁻ p, ENNReal.ofReal ((‖F (merge p.1 p.2)‖ / D (merge p.1 p.2)) ^ (2 * q))
            ∂(ν.prod ν) := (hmp.lintegral_comp (ENNReal.measurable_ofReal.comp hratio_meas)).symm
      _ = ∫⁻ x, ∫⁻ y,
            ENNReal.ofReal ((‖F (merge x y)‖ / D (merge x y)) ^ (2 * q)) ∂ν ∂ν :=
          lintegral_prod _
            ((ENNReal.measurable_ofReal.comp hratio_meas).comp hmp.measurable).aemeasurable
      _ ≤ ∫⁻ _x, ENNReal.ofReal (K0 / (N : ℝ) ^ (2 * q)) ∂ν := lintegral_mono hinner
      _ = ENNReal.ofReal (K0 / (N : ℝ) ^ (2 * q)) := by simp
  have hsub : {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * D x < ‖F x‖} ⊆
      {x | ((N : ℝ) ^ ε₁ * (N : ℝ)⁻¹) ^ (2 * q) ≤ (‖F x‖ / D x) ^ (2 * q)} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    have hD_pos : 0 < D x := by
      by_contra hle
      have hD0 : D x = 0 := le_antisymm (not_lt.mp hle) (hD_nn x)
      have hF0 : F x = 0 := hzero x hD0
      rw [hF0, norm_zero, hD0, mul_zero] at hx
      exact lt_irrefl 0 hx
    have hlt : (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ < ‖F x‖ / D x := (lt_div_iff₀ hD_pos).mpr hx
    exact pow_le_pow_left₀ (by positivity) (le_of_lt hlt) (2 * q)
  have hmk := markov_of_lintegral_ofReal_le hratio_meas hK_nn
    (by positivity : 0 < ((N : ℝ) ^ ε₁ * (N : ℝ)⁻¹) ^ (2 * q)) hlint
  calc ν.real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * D x < ‖F x‖}
      ≤ ν.real {x | ((N : ℝ) ^ ε₁ * (N : ℝ)⁻¹) ^ (2 * q) ≤ (‖F x‖ / D x) ^ (2 * q)} :=
        measureReal_mono hsub
    _ ≤ (K0 / (N : ℝ) ^ (2 * q)) / ((N : ℝ) ^ ε₁ * (N : ℝ)⁻¹) ^ (2 * q) := hmk
    _ = K0 * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε₁), ← Real.rpow_mul hN_pos.le,
          Real.rpow_neg hN_pos.le]
        have hpow_ne : (N : ℝ) ^ (2 * q) ≠ 0 := pow_ne_zero _ hN_pos.ne'
        have hexp : ε₁ * (2 * q : ℕ) = 2 * (q : ℝ) * ε₁ := by push_cast; ring
        rw [hexp]; field_simp [hpow_ne]

private lemma integral_norm_hermMatrixOfUpper_pow_le_dg {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) (p : ℝ≥0∞) (μ e))
    {M : ℝ} (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p ∂(μ e) ≤ M)
    (i j : Fin N) :
    ∫ x, ‖hermMatrixOfUpper x i j‖ ^ p ∂(Measure.pi μ) ≤ M / (Real.sqrt N) ^ p := by
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have heval := MeasureTheory.measurePreserving_eval μ (upperIdxOfPair i j)
  have hcomp := integral_map (μ := Measure.pi μ) heval.measurable.aemeasurable
    ((measurable_entryOfUpper i j).norm.pow_const p).aestronglyMeasurable
  rw [heval.map_eq] at hcomp
  rw [show (fun x : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper x i j‖ ^ p) =
      fun x ↦ ‖entryOfUpper i j (x (upperIdxOfPair i j))‖ ^ p from
      funext fun x ↦ by rw [hermMatrixOfUpper_eq_entryOfUpper], ← hcomp]
  have hint : Integrable (fun w : ℂ ↦ ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p)
      (μ (upperIdxOfPair i j)) :=
    ((hLp _).const_mul ((Real.sqrt N : ℝ) : ℂ)).integrable_norm_pow (by omega)
  have hscale : ∀ w : ℂ, ‖entryOfUpper i j w‖ ^ p ≤
      ((Real.sqrt N) ^ p)⁻¹ * ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p := fun w ↦ by
    have hnorm_e : ‖entryOfUpper i j w‖ ≤ ‖w‖ := by
      rw [← hermMatrixOfUpper_eq_entryOfUpper (fun _ ↦ w) i j, hermMatrixOfUpper_def]
      split_ifs
      · simpa [Complex.norm_real] using Complex.abs_re_le_norm w
      · exact le_rfl
      · simp
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_e p
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, mul_pow,
      inv_mul_cancel_left₀ (pow_ne_zero p hsq_pos.ne')]
    exact h1
  have hint_lhs : Integrable (fun w : ℂ ↦ ‖entryOfUpper i j w‖ ^ p) (μ (upperIdxOfPair i j)) :=
    Integrable.mono' (hint.const_mul _)
      ((measurable_entryOfUpper i j).norm.pow_const p).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hscale w)
  calc ∫ w, ‖entryOfUpper i j w‖ ^ p ∂(μ (upperIdxOfPair i j))
      ≤ ∫ w, ((Real.sqrt N) ^ p)⁻¹ * ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p
          ∂(μ (upperIdxOfPair i j)) := integral_mono hint_lhs (hint.const_mul _) hscale
    _ = ((Real.sqrt N) ^ p)⁻¹ *
          ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p ∂(μ (upperIdxOfPair i j)) :=
        integral_const_mul _ _
    _ ≤ ((Real.sqrt N) ^ p)⁻¹ * M := by gcongr; exact hM _
    _ = M / (Real.sqrt N) ^ p := by ring

/-- Unconditional probability bound on the complement of `deformedLDEvent` under `Measure.pi μ`. -/
public theorem measureReal_deformedLDEvent_compl_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (d : Fin N → ℝ) (u : ℝ) {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e))
    {M : ℝ} (hM_ge : 1 ≤ M)
    (hM : ∀ e : BUpIdx N, ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M)
    (hS_hi : ∀ a b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b ≤ 1 / (N : ℝ))
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) :
    (Measure.pi μ).real (deformedLDEvent d u z ε₁ (wignerVarianceMatrix (Measure.pi μ)))ᶜ ≤
      (N : ℝ) * (3 * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + 1)) * ((4 * q : ℝ) ^ (4 * q))) *
        (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set K_tot : ℝ := (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + 1)) * ((4 * q : ℝ) ^ (4 * q))
  have hK_pos : 0 < K_tot := by positivity
  have hA (a b : Fin N) : Continuous (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b) :=
    continuous_hermMatrixOfUpper_apply a b
  have hG (i a b : Fin N) :
      Continuous (fun x : BUpIdx N → ℂ ↦ bMinRes (deformedMat d u x) {i} z a b) :=
    continuous_minorRes_deformedMat d u {i} hz a b
  -- Bound each of the three bad events for a fixed row `i`.
  have hrow_diag (i : Fin N) :
      ν.real {x | (N : ℝ) ^ ε₁ / Real.sqrt N < ‖hermMatrixOfUpper x i i‖} ≤
        K_tot * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
    have h1 := measureReal_entry_gt_le hN hq μ hLp hM ε₁ i i
    have hpow_le : (N : ℝ) ^ (-(4 * (q : ℝ) * ε₁)) ≤ (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) :=
      Real.rpow_le_rpow_of_exponent_le hN1_real (by nlinarith)
    have hM_le : M ≤ K_tot := by
      dsimp only [K_tot]
      have h4q : (1 : ℝ) ≤ (4 * q : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * q)
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q) := one_le_pow₀ (by norm_num)
      have h4pow : (1 : ℝ) ≤ (4 * q : ℝ) ^ (4 * q) := one_le_pow₀ h4q
      have hstep : M ≤ (2 : ℝ) ^ (2 * q) * (M + 1) := by nlinarith
      calc M ≤ (2 : ℝ) ^ (2 * q) * (M + 1) := hstep
        _ ≤ (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + 1)) :=
            le_mul_of_one_le_left (by positivity) h4q
        _ ≤ (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + 1)) * ((4 * q : ℝ) ^ (4 * q)) :=
            le_mul_of_one_le_right (by positivity) h4pow
    exact h1.trans (mul_le_mul hM_le hpow_le (by positivity) hK_pos.le)
  have hrow_dq (i : Fin N) :
      ν.real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Finset.univ.erase i,
            ‖bMinRes (deformedMat d u x) {i} z a a‖ ^ 2) <
          ‖∑ a ∈ Finset.univ.erase i,
            ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
              bMinRes (deformedMat d u x) {i} z a a‖} ≤
        K_tot * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
    let F : (BUpIdx N → ℂ) → ℂ := fun x ↦
      ∑ a ∈ Finset.univ.erase i,
        ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
          bMinRes (deformedMat d u x) {i} z a a
    let D : (BUpIdx N → ℂ) → ℝ := fun x ↦
      Real.sqrt (∑ a ∈ Finset.univ.erase i, ‖bMinRes (deformedMat d u x) {i} z a a‖ ^ 2)
    have hF_cont : Continuous F := by dsimp only [F]; fun_prop
    have hD_cont : Continuous D := by dsimp only [D]; fun_prop
    let K0 : ℝ := (2 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + 1)) * ((2 * q : ℝ) ^ (2 * q))
    have hK0_le : K0 ≤ K_tot := by
      dsimp only [K0, K_tot]
      have h1 : (2 * q : ℝ) ≤ (4 * q : ℝ) := by linarith
      have h2 : (2 * q : ℝ) ^ (2 * q) ≤ (4 * q : ℝ) ^ (4 * q) := by
        have h4q : (1 : ℝ) ≤ (4 * q : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * q)
        calc (2 * q : ℝ) ^ (2 * q) ≤ (4 * q : ℝ) ^ (2 * q) :=
              pow_le_pow_left₀ (by positivity) h1 (2 * q)
          _ ≤ (4 * q : ℝ) ^ (4 * q) := pow_le_pow_right₀ h4q (by omega)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity)
        (by positivity)
    let ξ : {a : Fin N // a ≠ i} → (BUpIdx N → ℂ) → ℂ := fun a y ↦
      ((‖hermMatrixOfUpper y i a.1‖ ^ 2 - S i a.1 : ℝ) : ℂ)
    have hindep : iIndepFun ξ ν := by
      have h1 := (iIndepFun_eval_pi μ).precomp (g := fun a : {a : Fin N // a ≠ i} ↦
          upperIdxOfPair i a.1)
        (fun a b hab ↦ Subtype.ext (upperIdxOfPair_injective_row i hab))
      have h2 := h1.comp
        (fun a w ↦ ((‖entryOfUpper i a.1 w‖ ^ 2 - S i a.1 : ℝ) : ℂ))
        (fun a ↦ Complex.measurable_ofReal.comp
          (((measurable_entryOfUpper i a.1).norm.pow_const 2).sub measurable_const))
      refine h2.congr fun a ↦ ae_of_all ν fun y ↦ ?_
      simp only [Function.comp_apply, ξ, hermMatrixOfUpper_eq_entryOfUpper]
    have hmean_ξ : ∀ a, ∫ y, ξ a y ∂ν = 0 := fun a ↦ by
      have hsq_int : Integrable (fun y ↦ ‖hermMatrixOfUpper y i a.1‖ ^ 2) ν := by
        have h2 : MemLp (fun y ↦ hermMatrixOfUpper y i a.1) (2 : ℝ≥0∞) ν :=
          (memLp_hermMatrixOfUpper μ hLp i a.1).mono_exponent
            (by exact_mod_cast (by omega : 2 ≤ 4 * q))
        exact h2.integrable_norm_pow two_ne_zero
      dsimp only [ξ]
      refine (integral_ofReal (𝕜 := ℂ) (f := fun y ↦ ‖hermMatrixOfUpper y i a.1‖ ^ 2 -
        S i a.1)).trans ?_
      rw [integral_sub hsq_int (integrable_const _), integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
        show S i a.1 = ∫ y, ‖hermMatrixOfUpper y i a.1‖ ^ 2 ∂ν from
          wignerVarianceMatrix_def ν i a.1,
        sub_self]; simp
    have hLp_ξ : ∀ a, MemLp (ξ a) (2 * q) ν := fun a ↦ by
      have hmat : MemLp (fun y : BUpIdx N → ℂ ↦ hermMatrixOfUpper y i a.1)
          ((4 * q : ℕ) : ℝ≥0∞) ν := memLp_hermMatrixOfUpper μ hLp i a.1
      have hsq : MemLp (fun y : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper y i a.1‖ ^ 2)
          ((2 * q : ℕ) : ℝ≥0∞) ν := by
        have hm : AEStronglyMeasurable
            (fun y : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper y i a.1‖ ^ 2) ν :=
          hmat.norm.aestronglyMeasurable.pow 2
        rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
          (by exact_mod_cast (by omega : 2 * q ≠ 0)) (ENNReal.natCast_ne_top _) hm]
        have h4 := hmat.eLpNorm_lt_top
        rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
          (by exact_mod_cast (by omega : 4 * q ≠ 0)) (ENNReal.natCast_ne_top _)
          hmat.aestronglyMeasurable] at h4
        convert h4 using 1
        refine lintegral_congr fun y ↦ ?_
        have hnn : 0 ≤ ‖hermMatrixOfUpper y i a.1‖ := norm_nonneg _
        rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast, Real.eNorm_eq_ofReal (sq_nonneg _),
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
        congr 1
        rw [show ‖hermMatrixOfUpper y i a.1‖ ^ 2 = ‖hermMatrixOfUpper y i a.1‖ ^ (2 : ℝ) by
          norm_cast, ← Real.rpow_mul hnn]
        push_cast; ring_nf
      have hsub := hsq.sub (memLp_const (S i a.1))
      have hcomp : MemLp (ξ a) ((2 * q : ℕ) : ℝ≥0∞) ν := Complex.ofRealCLM.comp_memLp' hsub
      rwa [Nat.cast_mul, Nat.cast_ofNat] at hcomp
    have hM_ξ : ∀ a, ∫ y, ‖ξ a y‖ ^ (2 * q) ∂ν ≤
        (2 : ℝ) ^ (2 * q) * (M + 1) / (N : ℝ) ^ (2 * q) := fun a ↦ by
      have h4q : ∫ y, ‖hermMatrixOfUpper y i a.1‖ ^ (4 * q) ∂ν ≤ M / (N : ℝ) ^ (2 * q) := by
        have h := integral_norm_hermMatrixOfUpper_pow_le_dg hN (by omega : 1 ≤ 4 * q) μ hLp hM i a.1
        have hpow : (Real.sqrt N) ^ (4 * q) = (N : ℝ) ^ (2 * q) := by
          rw [show 4 * q = 2 * (2 * q) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
        rwa [hpow] at h
      have hpt : ∀ y, ‖ξ a y‖ ^ (2 * q) ≤
          (2 : ℝ) ^ (2 * q) * (‖hermMatrixOfUpper y i a.1‖ ^ (4 * q) + (S i a.1) ^ (2 * q)) :=
        fun y ↦ by
          dsimp only [ξ]
          rw [Complex.norm_real, Real.norm_eq_abs]
          have hSnn : 0 ≤ S i a.1 := wignerVarianceMatrix_nonneg ν i a.1
          have h1 : |‖hermMatrixOfUpper y i a.1‖ ^ 2 - S i a.1| ≤
              2 * max (‖hermMatrixOfUpper y i a.1‖ ^ 2) (S i a.1) := by
            have htri := (abs_sub (‖hermMatrixOfUpper y i a.1‖ ^ 2) (S i a.1)).trans
              (by rw [abs_of_nonneg (sq_nonneg ‖hermMatrixOfUpper y i a.1‖), abs_of_nonneg hSnn])
            linarith [le_max_left (‖hermMatrixOfUpper y i a.1‖ ^ 2) (S i a.1),
              le_max_right (‖hermMatrixOfUpper y i a.1‖ ^ 2) (S i a.1)]
          calc |‖hermMatrixOfUpper y i a.1‖ ^ 2 - S i a.1| ^ (2 * q)
              ≤ (2 * max (‖hermMatrixOfUpper y i a.1‖ ^ 2) (S i a.1)) ^ (2 * q) :=
                pow_le_pow_left₀ (abs_nonneg _) h1 _
            _ = (2 : ℝ) ^ (2 * q) * (max (‖hermMatrixOfUpper y i a.1‖ ^ 2) (S i a.1)) ^ (2 * q) :=
                mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ (2 * q) *
                  ((‖hermMatrixOfUpper y i a.1‖ ^ 2) ^ (2 * q) + (S i a.1) ^ (2 * q)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total (‖hermMatrixOfUpper y i a.1‖ ^ 2) (S i a.1) with hle | hle
                · rw [max_eq_right hle]
                  linarith [pow_nonneg (sq_nonneg ‖hermMatrixOfUpper y i a.1‖) (2 * q)]
                · rw [max_eq_left hle]; linarith [pow_nonneg hSnn (2 * q)]
            _ = (2 : ℝ) ^ (2 * q) *
                  (‖hermMatrixOfUpper y i a.1‖ ^ (4 * q) + (S i a.1) ^ (2 * q)) := by
                rw [← pow_mul, show 2 * (2 * q) = 4 * q by ring]
      have hint_ξ : Integrable (fun y ↦ ‖ξ a y‖ ^ (2 * q)) ν :=
        (by simpa [Nat.cast_mul] using hLp_ξ a :
          MemLp (ξ a) ((2 * q : ℕ) : ℝ≥0∞) ν).integrable_norm_pow'
      have hint_4q : Integrable (fun y ↦ ‖hermMatrixOfUpper y i a.1‖ ^ (4 * q)) ν :=
        (memLp_hermMatrixOfUpper μ hLp i a.1).integrable_norm_pow (by omega)
      have hSpow : (S i a.1) ^ (2 * q) ≤ 1 / (N : ℝ) ^ (2 * q) := by
        calc (S i a.1) ^ (2 * q) ≤ (1 / (N : ℝ)) ^ (2 * q) :=
              pow_le_pow_left₀ (wignerVarianceMatrix_nonneg ν i a.1) (hS_hi i a.1) _
          _ = 1 / (N : ℝ) ^ (2 * q) := by rw [div_pow, one_pow]
      calc ∫ y, ‖ξ a y‖ ^ (2 * q) ∂ν
          ≤ ∫ y, (2 : ℝ) ^ (2 * q) *
              (‖hermMatrixOfUpper y i a.1‖ ^ (4 * q) + (S i a.1) ^ (2 * q)) ∂ν :=
            integral_mono hint_ξ ((hint_4q.add (integrable_const _)).const_mul _) hpt
        _ = (2 : ℝ) ^ (2 * q) *
              ((∫ y, ‖hermMatrixOfUpper y i a.1‖ ^ (4 * q) ∂ν) + (S i a.1) ^ (2 * q)) := by
            rw [integral_const_mul, integral_add hint_4q (integrable_const _), integral_const]
            simp
        _ ≤ (2 : ℝ) ^ (2 * q) * (M / (N : ℝ) ^ (2 * q) + 1 / (N : ℝ) ^ (2 * q)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add h4q hSpow) (by positivity)
        _ = (2 : ℝ) ^ (2 * q) * (M + 1) / (N : ℝ) ^ (2 * q) := by ring
    refine (measureReal_ratio_gt_deformed hN (by positivity : 0 ≤ K0)
      (measurePreserving_mergeRow μ i) hF_cont.measurable hD_cont.measurable
      (fun _ ↦ Real.sqrt_nonneg _) (fun x hD0 ↦ ?_) (fun x ↦ ?_)).trans
      (mul_le_mul_of_nonneg_right hK0_le (by positivity))
    · have hsum0 : ∑ a ∈ Finset.univ.erase i, ‖bMinRes (deformedMat d u x) {i} z a a‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hD0
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have h0 : ‖bMinRes (deformedMat d u x) {i} z a a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a ha
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h0), mul_zero]
    · by_cases hDx : D x = 0
      · have hmerge_D : ∀ y, D (mergeRow i x y) = 0 := fun y ↦ by
          dsimp only [D]
          simp_rw [minorRes_deformedMat_mergeRow_of_mem d u {i} z (Finset.mem_singleton_self i) x y]
          exact hDx
        simp_rw [hmerge_D, div_zero, zero_pow (by omega : 2 * q ≠ 0), ENNReal.ofReal_zero]
        simp
      · have hDx_pos : 0 < D x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hDx)
        let coeff : {a : Fin N // a ≠ i} → ℂ := fun a ↦
          ((D x : ℝ) : ℂ)⁻¹ * bMinRes (deformedMat d u x) {i} z a.1 a.1
        have hsum_coeff : ∑ a : {a : Fin N // a ≠ i}, ‖coeff a‖ ^ 2 = 1 := by
          have hsq : D x ^ 2 = ∑ a : {a : Fin N // a ≠ i},
              ‖bMinRes (deformedMat d u x) {i} z a.1 a.1‖ ^ 2 := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Finset.sum_subtype (Finset.univ.erase i) (p := fun a : Fin N ↦ a ≠ i)
                (fun a ↦ by simp)]
          simp_rw [coeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hDx_pos, mul_pow, inv_pow, ← Finset.mul_sum, ← hsq]
          exact inv_mul_cancel₀ (pow_ne_zero 2 hDx_pos.ne')
        have hlin := integral_norm_linearForm_pow_le hq coeff hindep hmean_ξ hLp_ξ
          (by positivity) hM_ξ
        rw [hsum_coeff, one_pow, mul_one] at hlin
        have hnorm_eq : ∀ y, (‖F (mergeRow i x y)‖ / D (mergeRow i x y)) ^ (2 * q) =
            ‖∑ a : {a : Fin N // a ≠ i}, coeff a * ξ a y‖ ^ (2 * q) := fun y ↦ by
          have hD_eq : D (mergeRow i x y) = D x := by
            dsimp only [D]
            simp_rw [minorRes_deformedMat_mergeRow_of_mem d u {i} z
              (Finset.mem_singleton_self i) x y]
          have hF_eq : F (mergeRow i x y) = ((D x : ℝ) : ℂ) *
              ∑ a : {a : Fin N // a ≠ i}, coeff a * ξ a y := by
            dsimp only [F, coeff, ξ]
            rw [Finset.mul_sum, Finset.sum_subtype (Finset.univ.erase i)
              (p := fun a : Fin N ↦ a ≠ i) (fun a ↦ by simp)]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [minorRes_deformedMat_mergeRow_of_mem d u {i} z (Finset.mem_singleton_self i) x y,
              (hermMatrixOfUpper_mergeRow_row i x y a.1).1]
            have hDne : ((D x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDx_pos.ne'
            field_simp [hDne]
          rw [hD_eq, hF_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDx_pos,
            mul_div_cancel_left₀ _ hDx_pos.ne']
        have hint_y : Integrable (fun y ↦ ‖∑ a : {a : Fin N // a ≠ i}, coeff a * ξ a y‖ ^ (2 * q))
            ν :=
          (memLp_finsetSum Finset.univ fun a _ ↦
            (by simpa [Nat.cast_mul] using hLp_ξ a :
              MemLp (ξ a) ((2 * q : ℕ) : ℝ≥0∞) ν).const_mul (coeff a)).integrable_norm_pow'
        rw [lintegral_congr fun y ↦ congrArg ENNReal.ofReal (hnorm_eq y),
          ← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all ν fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal (hlin.trans_eq (by dsimp only [K0]; ring))
  have hrow_oq (i : Fin N) :
      ν.real {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            ‖bMinRes (deformedMat d u x) {i} z a b‖ ^ 2) <
          ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            hermMatrixOfUpper x i a * bMinRes (deformedMat d u x) {i} z a b *
              hermMatrixOfUpper x b i‖} ≤
        K_tot * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
    let F : (BUpIdx N → ℂ) → ℂ := fun x ↦
      ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        hermMatrixOfUpper x i a * bMinRes (deformedMat d u x) {i} z a b *
          hermMatrixOfUpper x b i
    let D : (BUpIdx N → ℂ) → ℝ := fun x ↦
      Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        ‖bMinRes (deformedMat d u x) {i} z a b‖ ^ 2)
    have hF_cont : Continuous F := by dsimp only [F]; fun_prop
    have hD_cont : Continuous D := by dsimp only [D]; fun_prop
    let K0 : ℝ := (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q))
    have hK0_le : K0 ≤ K_tot := by
      dsimp only [K0, K_tot]
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q) := one_le_pow₀ (by norm_num)
      have hMle : M ≤ (2 : ℝ) ^ (2 * q) * (M + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity))
        (by positivity)
    let ξ : {a : Fin N // a ≠ i} → (BUpIdx N → ℂ) → ℂ := fun a y ↦ hermMatrixOfUpper y a.1 i
    have hindep : iIndepFun ξ ν := by
      have h1 := (iIndepFun_eval_pi μ).precomp (g := fun a : {a : Fin N // a ≠ i} ↦
          upperIdxOfPair a.1 i)
        (fun a b hab ↦ by
          dsimp only at hab
          rw [upperIdxOfPair_comm a.1 i, upperIdxOfPair_comm b.1 i] at hab
          exact Subtype.ext (upperIdxOfPair_injective_row i hab))
      have h2 := h1.comp (fun a w ↦ entryOfUpper a.1 i w) (fun a ↦ measurable_entryOfUpper a.1 i)
      refine h2.congr fun a ↦ ae_of_all ν fun y ↦ ?_
      simp only [Function.comp_apply, ξ, hermMatrixOfUpper_eq_entryOfUpper]
    have hint1 : ∀ e : BUpIdx N, Integrable (fun w : ℂ ↦ w) (μ e) := fun e ↦
      ((hLp e).mono_exponent (by exact_mod_cast (by omega : (1 : ℕ) ≤ 4 * q))).integrable le_rfl
    have hmean_ξ : ∀ a, ∫ y, ξ a y ∂ν = 0 := fun a ↦
      integral_hermMatrixOfUpper_eq_zero μ hmean hint1 a.1 i
    have hLp_ξ_nat : ∀ a, MemLp (ξ a) ((4 * q : ℕ) : ℝ≥0∞) ν := fun a ↦
      memLp_hermMatrixOfUpper μ hLp a.1 i
    have hLp_ξ : ∀ a, MemLp (ξ a) (4 * q) ν := fun a ↦ by simpa using hLp_ξ_nat a
    have hM_ξ : ∀ a, ∫ y, ‖ξ a y‖ ^ (4 * q) ∂ν ≤ M / (N : ℝ) ^ (2 * q) := fun a ↦ by
      have h := integral_norm_hermMatrixOfUpper_pow_le_dg hN (by omega : 1 ≤ 4 * q) μ hLp hM a.1 i
      have hpow : (Real.sqrt N) ^ (4 * q) = (N : ℝ) ^ (2 * q) := by
        rw [show 4 * q = 2 * (2 * q) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]
      rwa [hpow] at h
    have hpq : ((4 * q : ℕ) : ℝ≥0∞)⁻¹ + ((4 * q : ℕ) : ℝ≥0∞)⁻¹ = ((2 * q : ℕ) : ℝ≥0∞)⁻¹ := by
      have h4 : ((4 * q : ℕ) : ℝ≥0∞) = 2 * ((2 * q : ℕ) : ℝ≥0∞) := by
        rw [show 4 * q = 2 * (2 * q) by omega, Nat.cast_mul]; norm_num
      rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    refine (measureReal_ratio_gt_deformed hN (by positivity : 0 ≤ K0)
      (measurePreserving_mergeRow μ i) hF_cont.measurable hD_cont.measurable
      (fun _ ↦ Real.sqrt_nonneg _) (fun x hD0 ↦ ?_) (fun x ↦ ?_)).trans
      (mul_le_mul_of_nonneg_right hK0_le (by positivity))
    · have hsum0 : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          ‖bMinRes (deformedMat d u x) {i} z a b‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _)).mp hD0
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a ha
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 b hb
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h2), mul_zero, zero_mul]
    · by_cases hDx : D x = 0
      · have hmerge_D : ∀ y, D (mergeRow i x y) = 0 := fun y ↦ by
          dsimp only [D]
          simp_rw [minorRes_deformedMat_mergeRow_of_mem d u {i} z (Finset.mem_singleton_self i) x y]
          exact hDx
        simp_rw [hmerge_D, div_zero, zero_pow (by omega : 2 * q ≠ 0), ENNReal.ofReal_zero]
        simp
      · have hDx_pos : 0 < D x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hDx)
        let B : Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ :=
          Matrix.of fun a b ↦ ((D x : ℝ) : ℂ)⁻¹ * bMinRes (deformedMat d u x) {i} z a.1 b.1
        have hsum_B : ∑ a : {a : Fin N // a ≠ i}, ∑ b ∈ Finset.univ.erase a, ‖B a b‖ ^ 2 = 1 := by
          have hsq : D x ^ 2 = ∑ a : {a : Fin N // a ≠ i}, ∑ b ∈ Finset.univ.erase a,
              ‖bMinRes (deformedMat d u x) {i} z a.1 b.1‖ ^ 2 := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Finset.sum_subtype (Finset.univ.erase i) (p := fun a : Fin N ↦ a ≠ i)
                (fun a ↦ by simp)]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            refine (Finset.sum_bij (fun b _ ↦ b.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
            · intro b hb
              exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hb) (Subtype.ext h),
                Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩
            · intro b₁ _ b₂ _ h; exact Subtype.ext h
            · intro b hb
              have hb1 := Finset.mem_erase.mp hb
              have hb2 := Finset.mem_erase.mp hb1.2
              exact ⟨⟨b, hb2.1⟩, Finset.mem_erase.mpr ⟨fun h ↦ hb1.1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩, rfl⟩
          simp_rw [B, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hDx_pos, mul_pow, inv_pow, ← Finset.mul_sum, ← hsq]
          exact inv_mul_cancel₀ (pow_ne_zero 2 hDx_pos.ne')
        have hoq := bulk_int_norm_offDiagQuad_pow_le hq B hindep hmean_ξ hLp_ξ
          (by positivity) hM_ξ
        rw [hsum_B, one_pow, mul_one] at hoq
        have hnorm_eq : ∀ y, (‖F (mergeRow i x y)‖ / D (mergeRow i x y)) ^ (2 * q) =
            ‖offDiagQuadForm B ξ y‖ ^ (2 * q) := fun y ↦ by
          have hD_eq : D (mergeRow i x y) = D x := by
            dsimp only [D]
            simp_rw [minorRes_deformedMat_mergeRow_of_mem d u {i} z
              (Finset.mem_singleton_self i) x y]
          have hF_eq : F (mergeRow i x y) = ((D x : ℝ) : ℂ) * offDiagQuadForm B ξ y := by
            rw [offDiagQuadForm_def]
            dsimp only [F, B, ξ]
            rw [Finset.mul_sum, Finset.sum_subtype (Finset.univ.erase i)
              (p := fun a : Fin N ↦ a ≠ i) (fun a ↦ by simp)]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine (Finset.sum_bij (fun b _ ↦ b.1) ?_ ?_ ?_ ?_).symm
            · intro b hb
              exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hb) (Subtype.ext h),
                Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩
            · intro b₁ _ b₂ _ h; exact Subtype.ext h
            · intro b hb
              have hb1 := Finset.mem_erase.mp hb
              have hb2 := Finset.mem_erase.mp hb1.2
              exact ⟨⟨b, hb2.1⟩, Finset.mem_erase.mpr ⟨fun h ↦ hb1.1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩, rfl⟩
            · intro b _
              rw [minorRes_deformedMat_mergeRow_of_mem d u {i} z (Finset.mem_singleton_self i) x y,
                (hermMatrixOfUpper_mergeRow_row i x y a.1).1,
                (hermMatrixOfUpper_mergeRow_row i x y b.1).2]
              have hstar : star (hermMatrixOfUpper y a.1 i) = hermMatrixOfUpper y i a.1 := by
                simpa using (isHermitian_hermMatrixOfUpper y).apply i a.1
              rw [hstar, Matrix.of_apply]
              have hDne : ((D x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDx_pos.ne'
              field_simp [hDne]
          rw [hD_eq, hF_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDx_pos,
            mul_div_cancel_left₀ _ hDx_pos.ne']
        have hint_y : Integrable (fun y ↦ ‖offDiagQuadForm B ξ y‖ ^ (2 * q)) ν := by
          have hmem : MemLp (fun y ↦ offDiagQuadForm B ξ y) ((2 * q : ℕ) : ℝ≥0∞) ν := by
            have heq : (fun y ↦ offDiagQuadForm B ξ y) =
                fun y ↦ ∑ a : {a : Fin N // a ≠ i}, ∑ b ∈ Finset.univ.erase a,
                  B a b * (star (ξ a y) * ξ b y) := funext fun y ↦ by
              rw [offDiagQuadForm_def]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
            rw [heq]
            refine memLp_finsetSum Finset.univ fun a _ ↦
              memLp_finsetSum (Finset.univ.erase a) fun b _ ↦ ?_
            have hprod : MemLp (fun y ↦ star (ξ a y) * ξ b y) ((2 * q : ℕ) : ℝ≥0∞) ν :=
              MemLp.fun_mul (hpqr := ⟨hpq⟩) (hLp_ξ_nat a).star (hLp_ξ_nat b)
            exact hprod.const_mul (B a b)
          exact hmem.integrable_norm_pow'
        rw [lintegral_congr fun y ↦ congrArg ENNReal.ofReal (hnorm_eq y),
          ← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all ν fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal (hoq.trans_eq (by dsimp only [K0]; ring))
  -- Union over all `i : Fin N` and the three bad events.
  let E1 : Fin N → Set (BUpIdx N → ℂ) := fun i ↦
    {x | (N : ℝ) ^ ε₁ / Real.sqrt N < ‖hermMatrixOfUpper x i i‖}
  let E2 : Fin N → Set (BUpIdx N → ℂ) := fun i ↦
    {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
      Real.sqrt (∑ a ∈ Finset.univ.erase i, ‖bMinRes (deformedMat d u x) {i} z a a‖ ^ 2) <
      ‖∑ a ∈ Finset.univ.erase i, ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
        bMinRes (deformedMat d u x) {i} z a a‖}
  let E3 : Fin N → Set (BUpIdx N → ℂ) := fun i ↦
    {x | (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
      Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        ‖bMinRes (deformedMat d u x) {i} z a b‖ ^ 2) <
      ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        hermMatrixOfUpper x i a * bMinRes (deformedMat d u x) {i} z a b *
          hermMatrixOfUpper x b i‖}
  have hsub : (deformedLDEvent d u z ε₁ S)ᶜ ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin N)), (E1 i ∪ E2 i ∪ E3 i) := by
    intro x hx
    simp only [deformedLDEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or,
      not_le] at hx
    rcases hx with ⟨i, h1 | h2 | h3⟩
    · exact Set.mem_biUnion (Finset.mem_univ i) (Or.inl (Or.inl h1))
    · exact Set.mem_biUnion (Finset.mem_univ i) (Or.inl (Or.inr h2))
    · exact Set.mem_biUnion (Finset.mem_univ i) (Or.inr h3)
  calc ν.real (deformedLDEvent d u z ε₁ S)ᶜ
      ≤ ν.real (⋃ i ∈ (Finset.univ : Finset (Fin N)), (E1 i ∪ E2 i ∪ E3 i)) :=
        measureReal_mono hsub (measure_ne_top ν _)
    _ ≤ ∑ i : Fin N, ν.real (E1 i ∪ E2 i ∪ E3 i) := measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _i : Fin N, (3 * K_tot * (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hu1 := measureReal_union_le (μ := ν) (E1 i ∪ E2 i) (E3 i)
        have hu2 := measureReal_union_le (μ := ν) (E1 i) (E2 i)
        linarith [hrow_diag i, hrow_dq i, hrow_oq i]
    _ = (N : ℝ) * (3 * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M + 1)) * ((4 * q : ℝ) ^ (4 * q))) *
          (N : ℝ) ^ (-(2 * (q : ℝ) * ε₁)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K_tot]
        ring

/-- `deformedLDEvent d u z ε₁ S` is a closed subset of `BUpIdx N → ℂ`. -/
public theorem isClosed_deformedLDEvent {N : ℕ} (d : Fin N → ℝ) (u : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ε₁ : ℝ) (S : Matrix (Fin N) (Fin N) ℝ) :
    IsClosed (deformedLDEvent d u z ε₁ S) := by
  have hA (a b : Fin N) : Continuous (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b) :=
    continuous_hermMatrixOfUpper_apply a b
  have hG (i a b : Fin N) :
      Continuous (fun x : BUpIdx N → ℂ ↦ bMinRes (deformedMat d u x) {i} z a b) :=
    continuous_minorRes_deformedMat d u {i} hz a b
  have heq : deformedLDEvent d u z ε₁ S =
      ⋂ i : Fin N,
        ({x | ‖hermMatrixOfUpper x i i‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N} ∩
          {x | ‖∑ a ∈ Finset.univ.erase i,
              ((‖hermMatrixOfUpper x i a‖ ^ 2 - S i a : ℝ) : ℂ) *
                bMinRes (deformedMat d u x) {i} z a a‖ ≤
            (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
              Real.sqrt (∑ a ∈ Finset.univ.erase i,
                ‖bMinRes (deformedMat d u x) {i} z a a‖ ^ 2)} ∩
          {x | ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
              hermMatrixOfUpper x i a * bMinRes (deformedMat d u x) {i} z a b *
                hermMatrixOfUpper x b i‖ ≤
            (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
              Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
                ‖bMinRes (deformedMat d u x) {i} z a b‖ ^ 2)}) := by
    ext x; simp only [deformedLDEvent, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq,
      and_assoc]
  rw [heq]
  refine isClosed_iInter fun i ↦ (IsClosed.inter ?_ ?_).inter ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

/-- `deformedLDEvent d u z ε₁ S` is measurable. -/
public theorem measurableSet_deformedLDEvent {N : ℕ} (d : Fin N → ℝ) (u : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ε₁ : ℝ) (S : Matrix (Fin N) (Fin N) ℝ) :
    MeasurableSet (deformedLDEvent d u z ε₁ S) :=
  (isClosed_deformedLDEvent d u hz ε₁ S).measurableSet

end DeformedSchurLD

end PaperLib.Probability

end
