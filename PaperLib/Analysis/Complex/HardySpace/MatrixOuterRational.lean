/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.MatrixHardy

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Rational Pole Matching for Matrix Hardy Spectral Factors

This module establishes rational denominator transfer and partial-fraction pole matching between
forward (`h * hᴴ = w`) and backward (`h_sharpᴴ * h_sharp = w`) matrix-valued Hardy spectral factors
admitting matrix Hardy boundary inverses on `UnitAddCircle`.

## Main declarations

- `Matrix.exists_poly_mul_diskHardy_eq_of_spectral_eq`: if `h, h_inv, h_sharp, h_sharp_inv`
  satisfy `h * hᴴ = h_sharpᴴ * h_sharp`, `h * h_inv = 1`, and `h_sharp * h_sharp_inv = 1` a.e.
  on `UnitAddCircle`, and `D(z) • h_inv(z) = P(z)` on the open unit disk for a scalar polynomial
  `D` and matrix polynomial `P` of entrywise degree `≤ N`, then `D(z) • h_sharp_inv(z) = Q(z)`
  for a matrix polynomial `Q` of entrywise degree `≤ N`.
- `Matrix.exists_partialFraction_diskHardy_eq_of_spectral_eq`: if `-h_inv(z)` admits a rational
  partial-fraction expansion with distinct nonzero poles `(star (p μ))⁻¹` (`‖p μ‖ < 1`),
  multiplicities `m μ ≥ 1`, polynomial degree `m₀`, and nonvanishing top coefficients, then
  `-h_sharp_inv(z)` admits a partial-fraction expansion with the same poles, multiplicities,
  polynomial degree, and nonvanishing top coefficients.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Matrix

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

/-! ### Rational outer pole-matching theorem -/

section RationalPoleMatching

private lemma fourierCoeff_fourier_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (k m : ℤ) (v : E) :
    fourierCoeff (fun t : UnitAddCircle ↦ fourier k t • v) m =
      (if m = k then (1 : ℂ) else 0) • v := by
  simp only [fourierCoeff, smul_smul, ← fourier_add]
  rw [integral_smul_const]
  have h0 := congrFun (fourierCoeff_fourier (T := 1) k) m
  rw [fourierCoeff] at h0
  rw [show ∫ t : UnitAddCircle, fourier (-m + k) t ∂μT = if m = k then 1 else 0 by
    simpa [smul_eq_mul, ← fourier_add, Pi.single_apply, eq_comm] using h0.symm]

private def polyHardy (p : Polynomial ℂ) : TauCeti.HardySpace :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • TauCeti.hardyBasis k

private lemma fourierCoeff_polyHardy (p : Polynomial ℂ) (n : ℕ) :
    fourierCoeff ((polyHardy p : TauCeti.HardySpace) : L2T) (n : ℤ) = p.coeff n := by
  rw [← TauCeti.hardyBasis_repr, polyHardy, map_sum]
  simp_rw [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    TauCeti.hardyBasis.repr_self, lp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single n (fun k _ hk ↦ by simp [hk]) (fun hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul])]
  simp

private lemma memLp_eval_poly_toCircle (p : Polynomial ℂ) :
    MemLp (fun t : UnitAddCircle ↦ p.eval (AddCircle.toCircle t : ℂ)) 2 μT := by
  have hf : Continuous fun t : UnitAddCircle ↦ p.eval (AddCircle.toCircle t : ℂ) :=
    p.continuous.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set UnitAddCircle)).exists_bound_of_continuousOn
      hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun t ↦ hC t (Set.mem_univ t))

private lemma toCircle_pow_eq_fourier (k : ℕ) (t : UnitAddCircle) :
    (AddCircle.toCircle t : ℂ) ^ k = fourier (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← fourier_one, ← fourier_add]; rfl

private lemma fourierCoeff_eval_poly_toCircle (p : Polynomial ℂ) (m : ℤ) :
    fourierCoeff (fun t : UnitAddCircle ↦ p.eval (AddCircle.toCircle t : ℂ)) m =
      if 0 ≤ m then p.coeff m.toNat else 0 := by
  have hsum : (fun t : UnitAddCircle ↦ p.eval (AddCircle.toCircle t : ℂ)) =
      fun t ↦ ∑ k ∈ Finset.range (p.natDegree + 1), fourier (k : ℤ) t • p.coeff k :=
    funext fun t ↦ by
      rw [Polynomial.eval_eq_sum_range]
      simp_rw [toCircle_pow_eq_fourier, smul_eq_mul, mul_comm]
  rw [hsum, fourierCoeff]; simp only [Finset.smul_sum]
  have hint (k : ℕ) :
      Integrable (fun t ↦ fourier (-m) t • (fourier (k : ℤ) t • p.coeff k)) μT :=
    (((fourier (T := 1) (-m)).continuous.smul
      ((fourier (T := 1) (k : ℤ)).continuous.smul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [← fourierCoeff.eq_1, fourierCoeff_fourier_smul, smul_eq_mul]
  split_ifs with hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [Int.toNat_natCast, Nat.cast_inj]
    rw [Finset.sum_eq_single n (fun k _ hk ↦ by simp [Ne.symm hk]) (fun hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, mul_zero])]
    simp
  · exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right_iff.mpr (by omega), zero_mul]

private lemma coe_polyHardy_ae (p : Polynomial ℂ) :
    ⇑((polyHardy p : TauCeti.HardySpace) : L2T) =ᵐ[μT]
      fun t ↦ p.eval (AddCircle.toCircle t : ℂ) := by
  refine ((Lp.memLp _).integrable one_le_two).ae_eq_of_forall_fourierCoeff_eq
    ((memLp_eval_poly_toCircle p).integrable one_le_two) fun m ↦ ?_
  rw [fourierCoeff_eval_poly_toCircle]; split_ifs with hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm; rw [fourierCoeff_polyHardy, Int.toNat_natCast]
  · exact (polyHardy p).fourierCoeff_eq_zero (not_le.mp hm)

private lemma diskFunction_polyHardy (p : Polynomial ℂ) (z : ℂ) :
    (polyHardy p).diskFunction z = p.eval z := by
  rw [TauCeti.HardySpace.diskFunction_def]; simp_rw [fourierCoeff_polyHardy]
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun n hn ↦ by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range, not_lt] using hn),
      zero_mul], Polynomial.eval_eq_sum_range]

private lemma eq_of_diskFunction_eq_on_ball {x y : TauCeti.HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  have hser :=
    x.hasFPowerSeriesOnBall_diskFunction.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      y.hasFPowerSeriesOnBall_diskFunction.hasFPowerSeriesAt
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) h)
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr]
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
    congrArg (fun f : FormalMultilinearSeries ℂ ℂ ℂ ↦ f n (fun _ ↦ (1 : ℂ))) hser

private def polyMatrixHardy {d : Type*} (P : Matrix d d (Polynomial ℂ)) :
    Matrix d d TauCeti.HardySpace := Matrix.of fun i j ↦ polyHardy (P i j)

private lemma diskHardy_polyMatrixHardy {d : Type*} (P : Matrix d d (Polynomial ℂ)) (z : ℂ) :
    (polyMatrixHardy P).diskHardy z = P.map (Polynomial.evalRingHom z) := by
  ext i j; simp [polyMatrixHardy, diskHardy_apply, diskFunction_polyHardy]

private lemma boundaryHardy_polyMatrixHardy_ae {d : Type*} [Countable d]
    (P : Matrix d d (Polynomial ℂ)) :
    (polyMatrixHardy P).boundaryHardy =ᵐ[μT]
      fun t ↦ P.map (Polynomial.evalRingHom (AddCircle.toCircle t : ℂ)) :=
  (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    (coe_polyHardy_ae (P i j)).mono fun t ht ↦ by
      simpa [polyMatrixHardy, boundaryHardy_apply] using ht).mono fun _ ht ↦ Matrix.ext fun i j ↦
        ht i j

private def diagonalPolyHardy (d : Type*) [DecidableEq d] (D : Polynomial ℂ) :
    Matrix d d TauCeti.HardySpace := Matrix.diagonal fun _ : d ↦ polyHardy D

private lemma boundaryHardy_diagonalPolyHardy_ae (d : Type*) [Countable d] [DecidableEq d]
    (D : Polynomial ℂ) :
    (diagonalPolyHardy d D).boundaryHardy =ᵐ[μT]
      fun t ↦ D.eval (AddCircle.toCircle t : ℂ) • (1 : Matrix d d ℂ) :=
  (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
    by_cases hij : i = j
    · subst hij; exact (coe_polyHardy_ae D).mono fun t ht ↦ by
        simpa [diagonalPolyHardy, boundaryHardy_apply] using ht
    · exact (Lp.coeFn_zero ℂ 2 μT).mono fun t _ ↦ by
        simp [diagonalPolyHardy, boundaryHardy_apply, hij]).mono fun _ ht ↦ Matrix.ext fun i j ↦
          ht i j

private lemma diskHardy_diagonalPolyHardy (d : Type*) [DecidableEq d]
    (D : Polynomial ℂ) (z : ℂ) :
    (diagonalPolyHardy d D).diskHardy z = D.eval z • (1 : Matrix d d ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [diagonalPolyHardy, diskHardy_apply,
    diskFunction_polyHardy, hij]

private lemma memLp_eval_poly_smul_boundaryHardy {d : Type*}
    (D : Polynomial ℂ) (B : Matrix d d TauCeti.HardySpace) (i j : d) :
    MemLp (fun t ↦ (D.eval (AddCircle.toCircle t : ℂ) • B.boundaryHardy t) i j) 2 μT := by
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set UnitAddCircle)).exists_bound_of_continuousOn
      (D.continuous.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)).continuousOn
  exact (B.memLp_boundaryHardy_apply i j).norm.const_mul C |>.mono'
    ((memLp_eval_poly_toCircle D).aestronglyMeasurable.mul
      (B.memLp_boundaryHardy_apply i j).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC t (Set.mem_univ t)) (norm_nonneg _))

private lemma boundaryHardy_eval_poly_eq_of_diskHardy_eq {d : Type*} [Finite d]
    {D : Polynomial ℂ} {B : Matrix d d TauCeti.HardySpace} {P : Matrix d d (Polynomial ℂ)}
    (hP_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      D.eval z • B.diskHardy z = P.map (Polynomial.evalRingHom z)) :
    ∀ᵐ t ∂μT, D.eval (AddCircle.toCircle t : ℂ) • B.boundaryHardy t =
      P.map (Polynomial.evalRingHom (AddCircle.toCircle t : ℂ)) := by
  have := Fintype.ofFinite d; classical
  let U : UnitAddCircle → Matrix d d ℂ :=
    fun t ↦ D.eval (AddCircle.toCircle t : ℂ) • B.boundaryHardy t
  have hU_ae : U =ᵐ[μT] fun t ↦ (diagonalPolyHardy d D).boundaryHardy t * B.boundaryHardy t :=
    (boundaryHardy_diagonalPolyHardy_ae d D).mono fun t ht ↦ by
      dsimp only; rw [ht, smul_mul_assoc, one_mul]
  let H := liftMulBoundaryHardy (diagonalPolyHardy d D) B U hU_ae
    (memLp_eval_poly_smul_boundaryHardy D B)
  have hH_eq : H = polyMatrixHardy P := by
    ext1 i j; refine eq_of_diskFunction_eq_on_ball fun z hz ↦ ?_
    have hdisk : H.diskHardy z = (polyMatrixHardy P).diskHardy z := by
      rw [diskHardy_liftMulBoundaryHardy (diagonalPolyHardy d D) B U hU_ae _ hz,
        diskHardy_diagonalPolyHardy, smul_mul_assoc, one_mul, hP_eq z hz, diskHardy_polyMatrixHardy]
    simpa [diskHardy_apply] using congrFun (congrFun hdisk i) j
  have hHbdy : H.boundaryHardy =ᵐ[μT] U :=
    boundaryHardy_liftMulBoundaryHardy_ae (diagonalPolyHardy d D) B U hU_ae
      (memLp_eval_poly_smul_boundaryHardy D B)
  filter_upwards [hHbdy, boundaryHardy_polyMatrixHardy_ae P] with t ht1 ht2
  exact ht1.symm.trans (by rw [hH_eq]; exact ht2)

private lemma fourierCoeff_sum_mul_eq_zero {ι : Type*} (s : Finset ι) (f g : ι → UnitAddCircle → ℂ)
    (hf : ∀ q, MemLp (f q) 2 μT) (hg : ∀ q, MemLp (g q) 2 μT) {a b m : ℤ}
    (hfa : ∀ q, ∀ r, a < r → fourierCoeff (f q) r = 0)
    (hgb : ∀ q, ∀ r, b < r → fourierCoeff (g q) r = 0) (hm : a + b < m) :
    fourierCoeff (fun t ↦ ∑ q ∈ s, f q t * g q t) m = 0 := by
  have hsplit : fourierCoeff (fun t ↦ ∑ q ∈ s, f q t * g q t) m =
      ∑ q ∈ s, fourierCoeff (fun t ↦ f q t * g q t) m := by
    simp only [fourierCoeff, smul_eq_mul, Finset.mul_sum]
    exact integral_finsetSum s fun q _ ↦ ((hf q).integrable_mul (hg q)).fourier_smul (-m)
  rw [hsplit]
  exact Finset.sum_eq_zero fun q _ ↦
    (hf q).fourierCoeff_mul_eq_zero_of_add_lt (hg q) (hfa q) (hgb q) hm

private lemma exists_poly_mul_diskHardy_eq_of_inv_sq_eq {d : Type*} [Fintype d]
    {A B C E : Matrix d d TauCeti.HardySpace}
    (hABC : ∀ᵐ t ∂μT,
      A.boundaryHardy t = (E.boundaryHardy t)ᴴ * B.boundaryHardy t * (C.boundaryHardy t)ᴴ)
    {D : Polynomial ℂ} {P : Matrix d d (Polynomial ℂ)} {N : ℕ}
    (hP_deg : ∀ i j, (P i j).natDegree ≤ N)
    (hP_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      D.eval z • B.diskHardy z = P.map (Polynomial.evalRingHom z)) :
    ∃ Q : Matrix d d (Polynomial ℂ), (∀ i j, (Q i j).natDegree ≤ N) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        D.eval z • A.diskHardy z = Q.map (Polynomial.evalRingHom z)) := by
  classical
  let W : UnitAddCircle → Matrix d d ℂ :=
    fun t ↦ D.eval (AddCircle.toCircle t : ℂ) • A.boundaryHardy t
  have hW_mem := memLp_eval_poly_smul_boundaryHardy D A
  have hW_ae_prod : W =ᵐ[μT]
      fun t ↦ (diagonalPolyHardy d D).boundaryHardy t * A.boundaryHardy t :=
    (boundaryHardy_diagonalPolyHardy_ae d D).mono fun t ht ↦ by
      dsimp only; rw [ht, smul_mul_assoc, one_mul]
  let H_A := liftMulBoundaryHardy (diagonalPolyHardy d D) A W hW_ae_prod hW_mem
  have hHbdy := boundaryHardy_liftMulBoundaryHardy_ae (diagonalPolyHardy d D) A W hW_ae_prod hW_mem
  have hW_neg (i j : d) {m : ℤ} (hm : m < 0) : fourierCoeff (fun t ↦ W t i j) m = 0 := by
    rw [congrFun (fourierCoeff_congr_ae
      (hHbdy.mono fun _ ht ↦ (congrFun (congrFun ht i) j).symm)) m]
    simp_rw [boundaryHardy_apply]; exact (H_A i j).fourierCoeff_eq_zero hm
  have hW_factor : W =ᵐ[μT] fun t ↦ (E.boundaryHardy t)ᴴ *
      P.map (Polynomial.evalRingHom (AddCircle.toCircle t : ℂ)) * (C.boundaryHardy t)ᴴ := by
    filter_upwards [hABC, boundaryHardy_eval_poly_eq_of_diskHardy_eq hP_eq] with t ht1 ht2
    dsimp only [W]; rw [ht1, ← smul_mul_assoc, ← mul_smul_comm, ht2]
  have hstar_mem (F : Matrix d d TauCeti.HardySpace) (i j : d) :
      MemLp (fun t ↦ star (F.boundaryHardy t i j)) 2 μT := (F.memLp_boundaryHardy_apply i j).star
  have hstar_pos (F : Matrix d d TauCeti.HardySpace) (i j : d) {m : ℤ} (hm : 0 < m) :
      fourierCoeff (fun t ↦ star (F.boundaryHardy t i j)) m = 0 := by
    have heq : fourierCoeff (fun t ↦ star (F.boundaryHardy t i j)) m =
        fourierCoeff ⇑(star (F i j : L2T)) m := by
      simp_rw [boundaryHardy_apply]
      exact congrFun (fourierCoeff_congr_ae
        ((Lp.coeFn_star (F i j : L2T)).mono fun _ ht ↦ ht.symm)) m
    rw [heq, Lp.fourierCoeff_star, (F i j).fourierCoeff_eq_zero (by omega), star_zero]
  let EP : UnitAddCircle → Matrix d d ℂ := fun t ↦
    (E.boundaryHardy t)ᴴ * P.map (Polynomial.evalRingHom (AddCircle.toCircle t : ℂ))
  have hEP_mem (i p : d) : MemLp (fun t ↦ EP t i p) 2 μT := by
    rw [show (fun t ↦ EP t i p) = fun t ↦ ∑ q : d,
        star (E.boundaryHardy t q i) * (P q p).eval (AddCircle.toCircle t : ℂ) from
      funext fun t ↦ by simp [EP, Matrix.mul_apply, Matrix.conjTranspose_apply]]
    refine memLp_finsetSum Finset.univ fun q _ ↦ ?_
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set UnitAddCircle)).exists_bound_of_continuousOn
        ((P q p).continuous.comp
          (continuous_subtype_val.comp AddCircle.continuous_toCircle)).continuousOn
    exact ((hstar_mem E q i).norm.const_mul M₀).mono'
      ((hstar_mem E q i).aestronglyMeasurable.mul
        (memLp_eval_poly_toCircle (P q p)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM₀ t (Set.mem_univ t)) (norm_nonneg _))
  have hEP_gt (i p : d) {m : ℤ} (hm : (N : ℤ) < m) : fourierCoeff (fun t ↦ EP t i p) m = 0 := by
    simpa [EP, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      fourierCoeff_sum_mul_eq_zero Finset.univ (fun q t ↦ star (E.boundaryHardy t q i))
        (fun q t ↦ (P q p).eval (AddCircle.toCircle t : ℂ)) (fun q ↦ hstar_mem E q i)
        (fun q ↦ memLp_eval_poly_toCircle (P q p)) (a := 0) (b := (N : ℤ)) (m := m)
        (fun q _ hr ↦ hstar_pos E q i hr) (fun q _ hr ↦ by
          rw [fourierCoeff_eval_poly_toCircle]; split_ifs
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hP_deg q p).trans_lt (by omega))
          · rfl) (by omega)
  have hW_gt (i j : d) {m : ℤ} (hm : (N : ℤ) < m) : fourierCoeff (fun t ↦ W t i j) m = 0 := by
    rw [congrFun (fourierCoeff_congr_ae (hW_factor.mono fun _ ht ↦ congrFun (congrFun ht i) j)) m]
    simpa [EP, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      fourierCoeff_sum_mul_eq_zero Finset.univ (fun p t ↦ EP t i p)
        (fun p t ↦ star (C.boundaryHardy t j p)) (fun p ↦ hEP_mem i p) (fun p ↦ hstar_mem C j p)
        (a := (N : ℤ)) (b := 0) (m := m) (fun p _ hr ↦ hEP_gt i p hr)
        (fun p _ hr ↦ hstar_pos C j p hr) (by omega)
  let Q : Matrix d d (Polynomial ℂ) := Matrix.of fun i j ↦
    ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (fourierCoeff (fun t ↦ W t i j) (k : ℤ)) * Polynomial.X ^ k
  refine ⟨Q, fun i j ↦ Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    fun z hz ↦ ?_⟩
  have hQ_bdy (i j : d) :
      (fun t ↦ W t i j) =ᵐ[μT] fun t ↦ (Q i j).eval (AddCircle.toCircle t : ℂ) := by
    refine ((hW_mem i j).integrable one_le_two).ae_eq_of_forall_fourierCoeff_eq
      ((memLp_eval_poly_toCircle (Q i j)).integrable one_le_two) fun m ↦ ?_
    rw [fourierCoeff_eval_poly_toCircle]
    by_cases hm0 : m < 0
    · rw [hW_neg i j hm0, ite_eq_right_iff.mpr (by omega)]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm0)
      rw [ite_eq_left_iff.mpr (by omega), Int.toNat_natCast]
      dsimp only [Q, Matrix.of_apply]; rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < N + 1
      · rw [Finset.sum_eq_single k (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr)
          (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
        simp [W]
      · rw [hW_gt i j (by omega)]
        exact (Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (by have := Finset.mem_range.mp hr; omega)).symm
  have hHQ : H_A = polyMatrixHardy Q := by
    ext1 i j; apply Subtype.ext; refine Lp.ext ?_
    have h1 : (fun t ↦ ((H_A i j : TauCeti.HardySpace) : L2T) t) =ᵐ[μT] fun t ↦ W t i j :=
      hHbdy.mono fun _ ht ↦ by simpa [boundaryHardy_apply] using congrFun (congrFun ht i) j
    exact h1.trans ((hQ_bdy i j).trans (coe_polyHardy_ae (Q i j)).symm)
  have hdisk : H_A.diskHardy z = (polyMatrixHardy Q).diskHardy z := by rw [hHQ]
  rwa [diskHardy_liftMulBoundaryHardy (diagonalPolyHardy d D) A W hW_ae_prod hW_mem hz,
    diskHardy_diagonalPolyHardy, smul_mul_assoc, one_mul, diskHardy_polyMatrixHardy] at hdisk

private lemma boundaryHardy_inv_sq_eq_of_spectral_eq {d : Type*} [Fintype d] [DecidableEq d]
    {h h_inv h_sharp h_sharp_inv : Matrix d d TauCeti.HardySpace}
    (h_eq : ∀ᵐ t ∂μT, h.boundaryHardy t * (h.boundaryHardy t)ᴴ =
      (h_sharp.boundaryHardy t)ᴴ * h_sharp.boundaryHardy t)
    (hh_mul : ∀ᵐ t ∂μT, h.boundaryHardy t * h_inv.boundaryHardy t = 1)
    (hs_mul : ∀ᵐ t ∂μT, h_sharp.boundaryHardy t * h_sharp_inv.boundaryHardy t = 1) :
    ∀ᵐ t ∂μT, (h_inv.boundaryHardy t)ᴴ * h_inv.boundaryHardy t =
      h_sharp_inv.boundaryHardy t * (h_sharp_inv.boundaryHardy t)ᴴ := by
  filter_upwards [h_eq, hh_mul, hs_mul] with t hwt hhm hsm
  have hhm' := mul_eq_one_comm.mp hhm; have hsm' := mul_eq_one_comm.mp hsm
  have hsm_adj : (h_sharp_inv.boundaryHardy t)ᴴ * (h_sharp.boundaryHardy t)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hsm, Matrix.conjTranspose_one]
  have hhhinv : (h.boundaryHardy t * (h.boundaryHardy t)ᴴ) *
      ((h_inv.boundaryHardy t)ᴴ * h_inv.boundaryHardy t) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h.boundaryHardy t)ᴴ, ← Matrix.conjTranspose_mul, hhm',
      Matrix.conjTranspose_one, Matrix.one_mul, hhm]
  calc (h_inv.boundaryHardy t)ᴴ * h_inv.boundaryHardy t
      = (h_sharp_inv.boundaryHardy t * h_sharp.boundaryHardy t) *
          ((h_inv.boundaryHardy t)ᴴ * h_inv.boundaryHardy t) := by rw [hsm', Matrix.one_mul]
    _ = h_sharp_inv.boundaryHardy t *
          (((h_sharp_inv.boundaryHardy t)ᴴ * (h_sharp.boundaryHardy t)ᴴ) *
            h_sharp.boundaryHardy t) * ((h_inv.boundaryHardy t)ᴴ * h_inv.boundaryHardy t) := by
        rw [hsm_adj, Matrix.one_mul]
    _ = h_sharp_inv.boundaryHardy t * (h_sharp_inv.boundaryHardy t)ᴴ *
          (((h_sharp.boundaryHardy t)ᴴ * h_sharp.boundaryHardy t) *
            ((h_inv.boundaryHardy t)ᴴ * h_inv.boundaryHardy t)) := by simp only [Matrix.mul_assoc]
    _ = h_sharp_inv.boundaryHardy t * (h_sharp_inv.boundaryHardy t)ᴴ := by
        rw [← hwt, hhhinv, Matrix.mul_one]

/-- **Rational denominator transfer for outer spectral factors.**
If `h, h_inv, h_sharp, h_sharp_inv` satisfy `h * hᴴ = h_sharpᴴ * h_sharp`, `h * h_inv = 1`, and
`h_sharp * h_sharp_inv = 1` a.e. on `UnitAddCircle`, and `D.eval z • h_inv.diskHardy z = P(z)`
with entrywise degree `≤ N`, then `D.eval z • h_sharp_inv.diskHardy z = Q(z)` for a matrix
polynomial `Q` of entrywise degree `≤ N`. -/
theorem exists_poly_mul_diskHardy_eq_of_spectral_eq {d : Type*} [Fintype d] [DecidableEq d]
    {h h_inv h_sharp h_sharp_inv : Matrix d d TauCeti.HardySpace}
    (h_eq : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h.boundaryHardy t * (h.boundaryHardy t)ᴴ =
        (h_sharp.boundaryHardy t)ᴴ * h_sharp.boundaryHardy t)
    (hh_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h.boundaryHardy t * h_inv.boundaryHardy t = 1)
    (hs_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h_sharp.boundaryHardy t * h_sharp_inv.boundaryHardy t = 1)
    {D : Polynomial ℂ} {P : Matrix d d (Polynomial ℂ)} {N : ℕ}
    (hP_deg : ∀ i j, (P i j).natDegree ≤ N)
    (hP_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      D.eval z • h_inv.diskHardy z = P.map (Polynomial.evalRingHom z)) :
    ∃ Q : Matrix d d (Polynomial ℂ), (∀ i j, (Q i j).natDegree ≤ N) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        D.eval z • h_sharp_inv.diskHardy z = Q.map (Polynomial.evalRingHom z)) := by
  have hABC : ∀ᵐ t ∂μT, h_sharp_inv.boundaryHardy t =
      (h_inv.boundaryHardy t)ᴴ * h_inv.boundaryHardy t * (h_sharp.boundaryHardy t)ᴴ := by
    filter_upwards [boundaryHardy_inv_sq_eq_of_spectral_eq h_eq hh_mul hs_mul, hs_mul] with t
      hinv_sq hsm
    rw [hinv_sq, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hsm, Matrix.conjTranspose_one,
      Matrix.mul_one]
  exact exists_poly_mul_diskHardy_eq_of_inv_sq_eq hABC hP_deg hP_eq

private lemma natDegree_add_div_eq {p q : Polynomial ℂ} (hq0 : q ≠ 0) (hqd0 : p / q ≠ 0) :
    q.natDegree + (p / q).natDegree = p.natDegree := by
  have hp0 : p ≠ 0 := fun h ↦ hqd0 (by simp [h])
  have hadd := Polynomial.degree_add_div hq0
    (not_lt.mp ((Polynomial.div_eq_zero_iff hq0).not.mp hqd0))
  rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hqd0,
    Polynomial.degree_eq_natDegree hp0] at hadd
  exact_mod_cast hadd

private lemma exists_poly_adic_expansion {L : Polynomial ℂ} (hL : L.natDegree = 1) :
    ∀ (n : ℕ) (f : Polynomial ℂ), f = 0 ∨ f.natDegree < n →
      ∃ b : ℕ → ℂ, f = ∑ k ∈ Finset.range n, Polynomial.C (b k) * L ^ k := by
  intro n; induction n with
  | zero =>
    rintro f (rfl | hf)
    · exact ⟨0, by simp⟩
    · exact absurd hf (Nat.not_lt_zero _)
  | succ n ih =>
    intro f hf
    have hL0 : L ≠ 0 := fun h ↦ by simp [h] at hL
    have hr_deg : (f % L).natDegree = 0 :=
      Nat.lt_one_iff.mp (hL ▸ Polynomial.natDegree_mod_lt f (by rw [hL]; exact one_ne_zero))
    have hq_deg : f / L = 0 ∨ (f / L).natDegree < n := by
      by_cases hq0 : f / L = 0; · exact Or.inl hq0
      have hnat := natDegree_add_div_eq hL0 hq0
      rcases hf with rfl | hf
      · exact absurd (by simp : (0 : Polynomial ℂ) / L = 0) hq0
      · omega
    obtain ⟨b, hb⟩ := ih (f / L) hq_deg
    refine ⟨fun k ↦ if k = 0 then (f % L).coeff 0 else b (k - 1), ?_⟩
    conv_lhs => rw [← EuclideanDomain.div_add_mod f L]
    rw [hb, Finset.mul_sum, Finset.sum_range_succ']
    nth_rw 1 [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
    simp only [↓reduceIte, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, add_comm]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring

private lemma exists_poly_rem_partialFraction {ι : Type*} [DecidableEq ι]
    {L : ι → Polynomial ℂ} {m : ι → ℕ} (hL_deg : ∀ μ, (L μ).natDegree = 1)
    (hL_cop : ∀ μ ν, μ ≠ ν → IsCoprime (L μ) (L ν)) (s : Finset ι) :
    ∀ r : Polynomial ℂ, r = 0 ∨ r.natDegree < ∑ μ ∈ s, m μ →
      ∃ c : ι → ℕ → ℂ, r = ∑ μ ∈ s, ∑ j ∈ Finset.Icc 1 (m μ),
        Polynomial.C (c μ j) * (L μ ^ (m μ - j) * ∏ ν ∈ s.erase μ, L ν ^ m ν) := by
  have hL0 (μ : ι) : L μ ≠ 0 := fun h ↦ by have := hL_deg μ; simp [h] at this
  induction s using Finset.induction_on with
  | empty =>
    rintro r (rfl | hr)
    · exact ⟨0, by simp⟩
    · simp at hr
  | @insert a s ha ih =>
    intro r hr
    let Da := L a ^ m a; let Ds := ∏ μ ∈ s, L μ ^ m μ
    have hDa0 : Da ≠ 0 := pow_ne_zero _ (hL0 a)
    have hDs0 : Ds ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ _ ↦ pow_ne_zero _ (hL0 μ)
    have hDa_deg : Da.natDegree = m a := by simp [Da, Polynomial.natDegree_pow, hL_deg a]
    have hDs_deg : Ds.natDegree = ∑ μ ∈ s, m μ := by
      rw [Polynomial.natDegree_prod _ _ fun μ _ ↦ pow_ne_zero _ (hL0 μ)]
      exact Finset.sum_congr rfl fun μ _ ↦ by simp [Polynomial.natDegree_pow, hL_deg μ]
    obtain ⟨u, v, huv⟩ := IsCoprime.prod_right fun μ hμ ↦
      ((hL_cop a μ (ne_of_mem_of_not_mem hμ ha).symm).pow_left).pow_right
    let ra := (r * v) % Da
    have hra_deg : ra = 0 ∨ ra.natDegree < m a := by
      by_cases hm0 : m a = 0
      · left; simp [ra, Da, hm0]
      · right; rw [← hDa_deg]; exact Polynomial.natDegree_mod_lt _ (by omega)
    let rs := (r - ra * Ds) / Da
    have hrs_eq : r = ra * Ds + rs * Da := by
      have hdvd : Da ∣ r - ra * Ds := by
        have h1 : r - ra * Ds = r * u * Da + (r * v - ra) * Ds := by
          calc r - ra * Ds = r * (u * Da + v * Ds) - ra * Ds := by rw [huv, mul_one]
            _ = r * u * Da + (r * v - ra) * Ds := by ring
        have h2 : Da ∣ r * v - ra := ⟨(r * v) / Da, by
          rw [sub_eq_iff_eq_add]; exact (EuclideanDomain.div_add_mod (r * v) Da).symm⟩
        exact h1 ▸ dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left h2 _)
      rw [mul_comm rs Da, EuclideanDomain.mul_div_cancel' hDa0 hdvd]; ring
    have hrs_deg : rs = 0 ∨ rs.natDegree < ∑ μ ∈ s, m μ := by
      by_cases hr0 : r = 0; · left; simp [rs, ra, hr0]
      by_cases hrs0 : rs = 0; · exact Or.inl hrs0
      right
      have hr_lt : r.natDegree < m a + ∑ μ ∈ s, m μ := by
        rcases hr with rfl | hr
        · exact absurd rfl hr0
        · rwa [Finset.sum_insert ha] at hr
      have hraDs_lt : (ra * Ds).natDegree < m a + ∑ μ ∈ s, m μ := by
        by_cases hra0 : ra = 0
        · simp only [hra0, zero_mul, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.natDegree_mul hra0 hDs0, hDs_deg]
          exact Nat.add_lt_add_right (hra_deg.resolve_left hra0) _
      have hsub_lt : (r - ra * Ds).natDegree < m a + ∑ μ ∈ s, m μ :=
        (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hr_lt hraDs_lt)
      have hmul : (Da * rs).natDegree = m a + rs.natDegree := by
        rw [Polynomial.natDegree_mul hDa0 hrs0, hDa_deg]
      rw [show Da * rs = r - ra * Ds by rw [hrs_eq]; ring] at hmul; omega
    obtain ⟨b, hb⟩ := exists_poly_adic_expansion (hL_deg a) (m a) ra hra_deg
    have hra_sum :
        ra = ∑ j ∈ Finset.Icc 1 (m a), Polynomial.C (b (m a - j)) * L a ^ (m a - j) := by
      rw [hb]
      refine Finset.sum_bij (fun k _ ↦ m a - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ _ ↦ ?_)
        (fun j hj ↦ ⟨m a - j, ?_, ?_⟩) (fun k hk ↦ ?_)
      · rw [Finset.mem_Icc]; have := Finset.mem_range.mp hk; omega
      · have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂; omega
      · rw [Finset.mem_range]; have := Finset.mem_Icc.mp hj; omega
      · have := Finset.mem_Icc.mp hj; omega
      · have := Finset.mem_range.mp hk; rw [show m a - (m a - k) = k by omega]
    obtain ⟨cs, hcs⟩ := ih rs hrs_deg
    refine ⟨fun μ j ↦ if μ = a then b (m a - j) else cs μ j, ?_⟩
    rw [Finset.sum_insert ha, hrs_eq, hra_sum, hcs, Finset.sum_mul, Finset.sum_mul]; congr 1
    · rw [Finset.erase_insert ha]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Ds, mul_assoc]
    · refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hμa : μ ≠ a := ne_of_mem_of_not_mem hμ ha
      rw [Finset.erase_insert_of_ne hμa.symm, Finset.prod_insert (by simp [ha]), Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hμa, Da]; ring

private lemma exists_poly_partialFraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ι → Polynomial ℂ} {m : ι → ℕ} (hL_deg : ∀ μ, (L μ).natDegree = 1)
    (hL_cop : ∀ μ ν, μ ≠ ν → IsCoprime (L μ) (L ν)) (m₀ : ℕ) (q : Polynomial ℂ)
    (hq : q.natDegree ≤ (∑ μ : ι, m μ) + m₀) :
    ∃ (c : ι → ℕ → ℂ) (c₀ : ℕ → ℂ), q =
      (∏ μ : ι, L μ ^ m μ) * (Polynomial.C (c₀ 0) +
        ∑ j ∈ Finset.Icc 1 m₀, Polynomial.C (c₀ j) * Polynomial.X ^ j) +
      ∑ μ : ι, ∑ j ∈ Finset.Icc 1 (m μ), Polynomial.C (c μ j) *
        (L μ ^ (m μ - j) * ∏ ν ∈ Finset.univ.erase μ, L ν ^ m ν) := by
  let D := ∏ μ : ι, L μ ^ m μ
  have hL0 (μ : ι) : L μ ≠ 0 := fun h ↦ by have := hL_deg μ; simp [h] at this
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ _ ↦ pow_ne_zero _ (hL0 μ)
  have hD_deg : D.natDegree = ∑ μ : ι, m μ := by
    rw [Polynomial.natDegree_prod _ _ fun μ _ ↦ pow_ne_zero _ (hL0 μ)]
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [Polynomial.natDegree_pow, hL_deg μ]
  have hqd_deg : (q / D).natDegree ≤ m₀ := by
    by_cases hqd0 : q / D = 0; · simp [hqd0]
    · have := natDegree_add_div_eq hD0 hqd0; omega
  have hrem_deg : q % D = 0 ∨ (q % D).natDegree < ∑ μ : ι, m μ := by
    by_cases hM : (∑ μ : ι, m μ) = 0
    · left; by_contra h
      have hDdeg0 : D.degree = 0 := by rw [Polynomial.degree_eq_natDegree hD0, hD_deg, hM]; rfl
      exact absurd (Polynomial.zero_le_degree_iff.mpr h)
        (not_le_of_gt (hDdeg0 ▸ EuclideanDomain.mod_lt q hD0))
    · right; rw [← hD_deg]; exact Polynomial.natDegree_mod_lt q (by omega)
  obtain ⟨c, hc⟩ := exists_poly_rem_partialFraction hL_deg hL_cop Finset.univ (q % D) hrem_deg
  refine ⟨c, (q / D).coeff, ?_⟩
  have hq_split : q / D = Polynomial.C ((q / D).coeff 0) +
      ∑ j ∈ Finset.Icc 1 m₀, Polynomial.C ((q / D).coeff j) * Polynomial.X ^ j := by
    ext k; rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hk0 : k = 0; · subst hk0; simp
    simp only [hk0, ↓reduceIte, zero_add]
    by_cases hk : k ≤ m₀
    · rw [Finset.sum_eq_single k (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr)
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hk⟩) h)]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hqd_deg.trans_lt (by omega))]
      exact (Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := Finset.mem_Icc.mp hr; omega).symm
  conv_lhs => rw [← EuclideanDomain.div_add_mod q D, hq_split, hc]

private def partialFractionPoly {d ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ι → Polynomial ℂ) (m : ι → ℕ) (m₀ : ℕ) (ρ : ι → ℕ → Matrix d d ℂ)
    (ρ₀ : ℕ → Matrix d d ℂ) : Matrix d d (Polynomial ℂ) := Matrix.of fun a b ↦
  (∏ μ : ι, L μ ^ m μ) * (Polynomial.C (ρ₀ 0 a b) +
    ∑ j ∈ Finset.Icc 1 m₀, Polynomial.C (ρ₀ j a b) * Polynomial.X ^ j) +
  ∑ μ : ι, ∑ j ∈ Finset.Icc 1 (m μ), Polynomial.C (ρ μ j a b) *
    (L μ ^ (m μ - j) * ∏ ν ∈ Finset.univ.erase μ, L ν ^ m ν)

private lemma partialFractionPoly_natDegree_le {d ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ι → Polynomial ℂ} (hL_deg : ∀ μ, (L μ).natDegree = 1) (m : ι → ℕ)
    {m₀ k₀ : ℕ} (ρ : ι → ℕ → Matrix d d ℂ) (ρ₀ : ℕ → Matrix d d ℂ)
    (hk₀ : ∀ j ∈ Finset.Icc 1 m₀, k₀ < j → ρ₀ j = 0) (a b : d) :
    (partialFractionPoly L m m₀ ρ ρ₀ a b).natDegree ≤ (∑ μ : ι, m μ) + k₀ := by
  have hL0 (μ : ι) : L μ ≠ 0 := fun h ↦ by have := hL_deg μ; simp [h] at this
  have hD_deg : (∏ μ : ι, L μ ^ m μ).natDegree = ∑ μ : ι, m μ := by
    rw [Polynomial.natDegree_prod _ _ fun μ _ ↦ pow_ne_zero _ (hL0 μ)]
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [Polynomial.natDegree_pow, hL_deg μ]
  have hterm_deg (μ : ι) (j : ℕ) :
      (L μ ^ (m μ - j) * ∏ ν ∈ Finset.univ.erase μ, L ν ^ m ν).natDegree ≤ ∑ ν : ι, m ν := by
    refine Polynomial.natDegree_mul_le.trans ?_
    calc (L μ ^ (m μ - j)).natDegree + (∏ ν ∈ Finset.univ.erase μ, L ν ^ m ν).natDegree
        ≤ (m μ - j) * (L μ).natDegree + ∑ ν ∈ Finset.univ.erase μ, (L ν ^ m ν).natDegree :=
          Nat.add_le_add Polynomial.natDegree_pow_le (Polynomial.natDegree_prod_le _ _)
      _ ≤ m μ + ∑ ν ∈ Finset.univ.erase μ, m ν :=
          Nat.add_le_add (by rw [hL_deg μ, mul_one]; omega)
            (Finset.sum_le_sum fun ν _ ↦
              Polynomial.natDegree_pow_le.trans (by rw [hL_deg ν, mul_one]))
      _ = ∑ ν : ι, m ν := Finset.add_sum_erase Finset.univ m (Finset.mem_univ μ)
  refine Polynomial.natDegree_add_le _ _ |>.trans (max_le (Polynomial.natDegree_mul_le.trans ?_)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ _ ↦ Polynomial.natDegree_sum_le_of_forall_le
      _ _ fun j _ ↦ Polynomial.natDegree_mul_le.trans (by
        simp only [Polynomial.natDegree_C, zero_add]; exact (hterm_deg μ j).trans (by omega))))
  refine Nat.add_le_add (le_of_eq hD_deg) (Polynomial.natDegree_add_le _ _ |>.trans
    (max_le (by simp) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)))
  by_cases hjk : k₀ < j
  · simp [hk₀ j hj hjk]
  · exact Polynomial.natDegree_mul_le.trans (by
      simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]; omega)

private lemma eval_partialFractionPoly_eq {d ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℂ} (hp_ball : ∀ μ, p μ ∈ Metric.ball (0 : ℂ) 1) (m : ι → ℕ) (m₀ : ℕ)
    (ρ : ι → ℕ → Matrix d d ℂ) (ρ₀ : ℕ → Matrix d d ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let L : ι → Polynomial ℂ := fun μ ↦ 1 - Polynomial.C (star (p μ)) * Polynomial.X
    (∏ μ : ι, L μ ^ m μ).eval z •
      (ρ₀ 0 + ∑ μ : ι, ∑ j ∈ Finset.Icc 1 (m μ), (1 - star (p μ) * z)⁻¹ ^ j • ρ μ j +
        ∑ j ∈ Finset.Icc 1 m₀, z ^ j • ρ₀ j) =
      (partialFractionPoly L m m₀ ρ ρ₀).map (Polynomial.evalRingHom z) := by
  intro L
  have hL_eval (μ : ι) : (L μ).eval z = 1 - star (p μ) * z := by simp [L]
  have hL_ne (μ : ι) : (L μ).eval z ≠ 0 := by
    have hlt : ‖star (p μ) * z‖ < 1 := by
      rw [norm_mul, norm_star]
      nlinarith [mem_ball_zero_iff.mp (hp_ball μ), mem_ball_zero_iff.mp hz, norm_nonneg (p μ),
        norm_nonneg z]
    rw [hL_eval μ, sub_ne_zero]; exact fun h1 ↦ hlt.ne (by rw [← h1, norm_one])
  have hterm (μ : ι) {j : ℕ} (hj : j ∈ Finset.Icc 1 (m μ)) :
      (∏ ν : ι, L ν ^ m ν).eval z * (1 - star (p μ) * z)⁻¹ ^ j =
        (L μ).eval z ^ (m μ - j) * ∏ ν ∈ Finset.univ.erase μ, (L ν).eval z ^ m ν := by
    have hsplit : (∏ ν : ι, L ν ^ m ν).eval z =
        (L μ).eval z ^ m μ * ∏ ν ∈ Finset.univ.erase μ, (L ν).eval z ^ m ν := by
      simp only [Polynomial.eval_prod, Polynomial.eval_pow]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)).symm
    rw [hsplit, mul_assoc, mul_comm (∏ ν ∈ Finset.univ.erase μ, (L ν).eval z ^ m ν),
      ← mul_assoc, ← hL_eval μ, inv_pow, ← pow_sub₀ _ (hL_ne μ) (Finset.mem_Icc.mp hj).2]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
    partialFractionPoly, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_add, mul_add, add_right_comm, ← mul_add]
  congr 1
  · congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 := hterm μ hj
    simp only [Polynomial.eval_prod, Polynomial.eval_pow] at h1 ⊢
    rw [← mul_assoc, h1, mul_comm]

/-- **Rational outer pole-matching theorem.**
If `h, h_inv, h_sharp, h_sharp_inv` satisfy `h * hᴴ = h_sharpᴴ * h_sharp`, `h * h_inv = 1`, and
`h_sharp * h_sharp_inv = 1` a.e., and `-h_inv.diskHardy z` has a rational partial-fraction
expansion with distinct nonzero poles `(star (p μ))⁻¹` (`‖p μ‖ < 1`), multiplicities `m μ ≥ 1`,
polynomial degree `m₀`, and nonvanishing top coefficients `ρ μ (m μ)` and `ρ₀ m₀` (`0 < m₀`),
then `-h_sharp_inv.diskHardy z` has a partial-fraction expansion with the same poles,
multiplicities, polynomial degree, and nonvanishing top coefficients. -/
theorem exists_partialFraction_diskHardy_eq_of_spectral_eq
    {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {h h_inv h_sharp h_sharp_inv : Matrix d d TauCeti.HardySpace}
    (h_eq : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h.boundaryHardy t * (h.boundaryHardy t)ᴴ =
        (h_sharp.boundaryHardy t)ᴴ * h_sharp.boundaryHardy t)
    (hh_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h.boundaryHardy t * h_inv.boundaryHardy t = 1)
    (hs_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h_sharp.boundaryHardy t * h_sharp_inv.boundaryHardy t = 1)
    {p : ι → ℂ} (hp_ball : ∀ μ, p μ ∈ Metric.ball (0 : ℂ) 1) (hp_ne : ∀ μ, p μ ≠ 0)
    (hp_inj : Function.Injective p) {m : ι → ℕ} (hm_pos : ∀ μ, 1 ≤ m μ) (m₀ : ℕ)
    {ρ : ι → ℕ → Matrix d d ℂ} {ρ₀ : ℕ → Matrix d d ℂ}
    (hρ_top : ∀ μ, ρ μ (m μ) ≠ 0) (hρ₀_top : 0 < m₀ → ρ₀ m₀ ≠ 0)
    (hh_pf : ∀ z ∈ Metric.ball (0 : ℂ) 1, -h_inv.diskHardy z =
      ρ₀ 0 + ∑ μ : ι, ∑ j ∈ Finset.Icc 1 (m μ), (1 - star (p μ) * z)⁻¹ ^ j • ρ μ j +
        ∑ j ∈ Finset.Icc 1 m₀, z ^ j • ρ₀ j) :
    ∃ (ρ' : ι → ℕ → Matrix d d ℂ) (ρ'₀ : ℕ → Matrix d d ℂ),
      (∀ μ, ρ' μ (m μ) ≠ 0) ∧ (0 < m₀ → ρ'₀ m₀ ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, -h_sharp_inv.diskHardy z =
        ρ'₀ 0 + ∑ μ : ι, ∑ j ∈ Finset.Icc 1 (m μ), (1 - star (p μ) * z)⁻¹ ^ j • ρ' μ j +
          ∑ j ∈ Finset.Icc 1 m₀, z ^ j • ρ'₀ j) := by
  classical
  let L : ι → Polynomial ℂ := fun μ ↦ 1 - Polynomial.C (star (p μ)) * Polynomial.X
  have hL_deg (μ : ι) : (L μ).natDegree = 1 := by
    have hstar : -star (p μ) ≠ 0 := neg_ne_zero.mpr (star_ne_zero.mpr (hp_ne μ))
    have hlt : (Polynomial.C (1 : ℂ)).natDegree <
        (Polynomial.C (-star (p μ)) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C_mul_X _ hstar, Polynomial.natDegree_C]; exact zero_lt_one
    rw [show L μ = Polynomial.C (-star (p μ)) * Polynomial.X + Polynomial.C 1 by simp [L]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_C_mul_X _ hstar]
  have hL0 (μ : ι) : L μ ≠ 0 := fun h0 ↦ by have := hL_deg μ; simp [h0] at this
  have hL_cop (μ ν : ι) (hμν : μ ≠ ν) : IsCoprime (L μ) (L ν) := by
    have hδ : star (p μ) - star (p ν) ≠ 0 :=
      sub_ne_zero.mpr fun h1 ↦ hμν (hp_inj (star_injective h1))
    refine ⟨Polynomial.C (-(star (p μ) - star (p ν))⁻¹ * star (p ν)),
      Polynomial.C ((star (p μ) - star (p ν))⁻¹ * star (p μ)), ?_⟩
    calc _ = Polynomial.C ((star (p μ) - star (p ν))⁻¹ * (star (p μ) - star (p ν))) := by
          simp only [L, map_mul, map_sub, map_neg]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hδ, Polynomial.C_1]
  have hL_eval_ne {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (μ : ι) : (L μ).eval z ≠ 0 := by
    have hlt : ‖star (p μ) * z‖ < 1 := by
      rw [norm_mul, norm_star]
      nlinarith [mem_ball_zero_iff.mp (hp_ball μ), mem_ball_zero_iff.mp hz, norm_nonneg (p μ),
        norm_nonneg z]
    simp only [L, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_ne_zero]; exact fun h1 ↦ hlt.ne (by rw [← h1, norm_one])
  let D : Polynomial ℂ := ∏ μ : ι, L μ ^ m μ
  let M : ℕ := ∑ μ : ι, m μ
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ _ ↦ pow_ne_zero _ (hL0 μ)
  have hD_deg : D.natDegree = M := by
    rw [Polynomial.natDegree_prod _ _ fun μ _ ↦ pow_ne_zero _ (hL0 μ)]
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [Polynomial.natDegree_pow, hL_deg μ]
  have hD_eval_ne {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : D.eval z ≠ 0 := by
    simp only [D, Polynomial.eval_prod, Polynomial.eval_pow]
    exact Finset.prod_ne_zero_iff.mpr fun μ _ ↦ pow_ne_zero _ (hL_eval_ne hz μ)
  let term (μ : ι) (j : ℕ) : Polynomial ℂ :=
    L μ ^ (m μ - j) * ∏ ν ∈ Finset.univ.erase μ, L ν ^ m ν
  have hterm_deg (μ : ι) (j : ℕ) : (term μ j).natDegree ≤ M := by
    refine Polynomial.natDegree_mul_le.trans ?_
    calc (L μ ^ (m μ - j)).natDegree + (∏ ν ∈ Finset.univ.erase μ, L ν ^ m ν).natDegree
        ≤ (m μ - j) * (L μ).natDegree + ∑ ν ∈ Finset.univ.erase μ, (L ν ^ m ν).natDegree :=
          Nat.add_le_add Polynomial.natDegree_pow_le (Polynomial.natDegree_prod_le _ _)
      _ ≤ m μ + ∑ ν ∈ Finset.univ.erase μ, m ν :=
          Nat.add_le_add (by rw [hL_deg μ, mul_one]; omega)
            (Finset.sum_le_sum fun ν _ ↦
              Polynomial.natDegree_pow_le.trans (by rw [hL_deg ν, mul_one]))
      _ = M := Finset.add_sum_erase Finset.univ m (Finset.mem_univ μ)
  let P := partialFractionPoly L m m₀ ρ ρ₀
  have hP_deg (a b : d) : (P a b).natDegree ≤ M + m₀ :=
    partialFractionPoly_natDegree_le hL_deg m ρ ρ₀
      (fun _ hj h ↦ absurd h (not_lt.mpr (Finset.mem_Icc.mp hj).2)) a b
  have hP_eq (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      D.eval z • (-h_inv.diskHardy z) = P.map (Polynomial.evalRingHom z) := by
    rw [hh_pf z hz]; exact eval_partialFractionPoly_eq hp_ball m m₀ ρ ρ₀ hz
  obtain ⟨Qneg, hQneg_deg, hQneg_eq⟩ := exists_poly_mul_diskHardy_eq_of_spectral_eq h_eq hh_mul
    hs_mul (P := -P) (N := M + m₀) (fun a b ↦ by simpa using hP_deg a b)
    (fun z hz ↦ by simpa [Matrix.map_neg, smul_neg] using congrArg Neg.neg (hP_eq z hz))
  let Q := -Qneg
  have hQ_deg (a b : d) : (Q a b).natDegree ≤ M + m₀ := by simpa [Q] using hQneg_deg a b
  have hQ_eq (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      D.eval z • (-h_sharp_inv.diskHardy z) = Q.map (Polynomial.evalRingHom z) := by
    simpa [Q, Matrix.map_neg, smul_neg] using congrArg Neg.neg (hQneg_eq z hz)
  choose c c₀ hc using fun a b ↦ exists_poly_partialFraction hL_deg hL_cop m₀ (Q a b) (hQ_deg a b)
  let ρ' : ι → ℕ → Matrix d d ℂ := fun μ j ↦ Matrix.of fun a b ↦ c a b μ j
  let ρ'₀ : ℕ → Matrix d d ℂ := fun j ↦ Matrix.of fun a b ↦ c₀ a b j
  have hQ_pf : Q = partialFractionPoly L m m₀ ρ' ρ'₀ := Matrix.ext fun a b ↦ hc a b
  have hs_pf (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : -h_sharp_inv.diskHardy z =
      ρ'₀ 0 + ∑ μ : ι, ∑ j ∈ Finset.Icc 1 (m μ), (1 - star (p μ) * z)⁻¹ ^ j • ρ' μ j +
        ∑ j ∈ Finset.Icc 1 m₀, z ^ j • ρ'₀ j := by
    apply smul_right_injective (Matrix d d ℂ) (hD_eval_ne hz); dsimp only
    rw [hQ_eq z hz, hQ_pf]; exact (eval_partialFractionPoly_eq hp_ball m m₀ ρ' ρ'₀ hz).symm
  have hrev_eq : ∀ᵐ t ∂μT, h_inv.boundaryHardy t =
      (h.boundaryHardy t)ᴴ * h_sharp_inv.boundaryHardy t * (h_sharp_inv.boundaryHardy t)ᴴ := by
    filter_upwards [boundaryHardy_inv_sq_eq_of_spectral_eq h_eq hh_mul hs_mul, hh_mul] with t
      hsq hhm
    rw [Matrix.mul_assoc, ← hsq, ← Matrix.mul_assoc (h.boundaryHardy t)ᴴ,
      ← Matrix.conjTranspose_mul, mul_eq_one_comm.mp hhm, Matrix.conjTranspose_one, Matrix.one_mul]
  have hinf_ball : Set.Infinite {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1} :=
    ((Set.Ioo_infinite zero_lt_one).image Complex.ofReal_injective.injOn).mono <| by
      rintro _ ⟨x, hx, rfl⟩; simp [abs_of_pos hx.1, hx.2]
  refine ⟨ρ', ρ'₀, fun μ hμ0 ↦ ?_, fun hm₀ h0_zero ↦ ?_, hs_pf⟩
  · let D₁ := L μ ^ (m μ - 1) * ∏ ν ∈ Finset.univ.erase μ, L ν ^ m ν
    have hD_fact : D = L μ * D₁ := by
      dsimp only [D, D₁]
      rw [← Finset.mul_prod_erase Finset.univ (fun ν ↦ L ν ^ m ν) (Finset.mem_univ μ)]
      nth_rw 1 [← Nat.sub_add_cancel (hm_pos μ)]; rw [pow_succ', mul_assoc]
    let Q₁ : Matrix d d (Polynomial ℂ) := Matrix.of fun a b ↦
      D₁ * (Polynomial.C (ρ'₀ 0 a b) +
        ∑ j ∈ Finset.Icc 1 m₀, Polynomial.C (ρ'₀ j a b) * Polynomial.X ^ j) +
      ∑ j ∈ Finset.Icc 1 (m μ - 1), Polynomial.C (ρ' μ j a b) *
        (L μ ^ (m μ - 1 - j) * ∏ ν ∈ Finset.univ.erase μ, L ν ^ m ν) +
      ∑ ν ∈ Finset.univ.erase μ, ∑ j ∈ Finset.Icc 1 (m ν), Polynomial.C (ρ' ν j a b) *
        (L ν ^ (m ν - j) * (L μ ^ (m μ - 1) * ∏ κ ∈ (Finset.univ.erase ν).erase μ, L κ ^ m κ))
    have hQ_fact (a b : d) : Q a b = L μ * Q₁ a b := by
      dsimp only [Q₁, Matrix.of_apply]
      rw [hc a b, show (∏ μ : ι, L μ ^ m μ) = D from rfl, hD_fact]
      conv_rhs => rw [mul_add, mul_add, add_assoc]
      rw [mul_assoc]
      simp only [ρ'₀, Matrix.of_apply]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
      congr 1
      · conv_lhs => rw [← Nat.sub_add_cancel (hm_pos μ)]
        rw [Finset.sum_Icc_succ_top (by omega)]
        have htop : c a b μ (m μ - 1 + 1) = 0 := by
          have := congrFun (congrFun hμ0 a) b; rwa [Nat.sub_add_cancel (hm_pos μ)]
        rw [htop, Polynomial.C_0, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_Icc.mp hj
        have hexp : m μ - 1 + 1 - j = (m μ - 1 - j) + 1 := by omega
        simp only [ρ', Matrix.of_apply]
        rw [hexp, pow_succ']
        ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hμ_mem : μ ∈ Finset.univ.erase ν :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hν).1.symm, Finset.mem_univ μ⟩
        have hprod :=
          (Finset.mul_prod_erase (Finset.univ.erase ν) (fun κ ↦ L κ ^ m κ) hμ_mem).symm
        simp only [ρ', Matrix.of_apply]
        rw [hprod]
        nth_rw 1 [← Nat.sub_add_cancel (hm_pos μ)]
        rw [pow_succ']
        ring
    have hQ₁_eq (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
        D₁.eval z • (-h_sharp_inv.diskHardy z) = Q₁.map (Polynomial.evalRingHom z) := by
      apply smul_right_injective (Matrix d d ℂ) (hL_eval_ne hz μ); dsimp only
      rw [← mul_smul, ← Polynomial.eval_mul, ← hD_fact, hQ_eq z hz]
      ext a b; simp [hQ_fact a b]
    let N₁ := Finset.univ.sup fun a : d ↦ Finset.univ.sup fun b : d ↦ (Q₁ a b).natDegree
    obtain ⟨P₁neg, _, hP₁neg_eq⟩ := exists_poly_mul_diskHardy_eq_of_inv_sq_eq hrev_eq
      (P := -Q₁) (N := N₁) (fun a b ↦ by
        simpa using (Finset.le_sup (Finset.mem_univ b)).trans
          (Finset.le_sup (f := fun x ↦ Finset.univ.sup fun b ↦ (Q₁ x b).natDegree)
            (Finset.mem_univ a)))
      (fun z hz ↦ by simpa [Matrix.map_neg, smul_neg] using congrArg Neg.neg (hQ₁_eq z hz))
    have hP_fact (a b : d) : P a b = L μ * (-P₁neg a b) :=
      Polynomial.eq_of_infinite_eval_eq _ _ (hinf_ball.mono fun z hz ↦ by
        change (P a b).eval z = (L μ * (-P₁neg a b)).eval z
        have hPa := congrFun (congrFun (hP_eq z hz) a) b
        have hP1a := congrFun (congrFun (hP₁neg_eq z hz) a) b
        simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.map_apply,
          Polynomial.coe_evalRingHom, smul_eq_mul] at hPa hP1a
        rw [Polynomial.eval_mul, Polynomial.eval_neg, ← hP1a, ← hPa, hD_fact, Polynomial.eval_mul]
        ring)
    let z₀ : ℂ := (star (p μ))⁻¹
    have hLμ_z0 : (L μ).eval z₀ = 0 := by
      simp only [L, z₀, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_inv_cancel₀ (star_ne_zero.mpr (hp_ne μ)), sub_self]
    have hLκ_ne {κ : ι} (hκ : κ ≠ μ) : (L κ).eval z₀ ≠ 0 := by
      simp only [L, z₀, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, sub_ne_zero]
      intro h1
      have h2 : star (p κ) = star (p μ) := by
        calc star (p κ) = star (p κ) * (star (p μ))⁻¹ * star (p μ) := by
              rw [mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr (hp_ne μ)), mul_one]
          _ = star (p μ) := by rw [← h1, one_mul]
      exact hκ (hp_inj (star_injective h2))
    have hDz0 : D.eval z₀ = 0 := by rw [hD_fact, Polynomial.eval_mul, hLμ_z0, zero_mul]
    have hρ_top0 : ρ μ (m μ) = 0 := by
      ext a b
      have hPa0 : (P a b).eval z₀ = 0 := by rw [hP_fact a b, Polynomial.eval_mul, hLμ_z0, zero_mul]
      have hsum_ν : ∑ ν : ι, ∑ j ∈ Finset.Icc 1 (m ν), ρ ν j a b * (term ν j).eval z₀ =
          ρ μ (m μ) a b * ∏ κ ∈ Finset.univ.erase μ, (L κ).eval z₀ ^ m κ := by
        rw [Finset.sum_eq_single μ (fun ν _ hν ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ μ) h)]
        · rw [Finset.sum_eq_single (m μ) (fun j hj hjm ↦ ?_)
            (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hm_pos μ, le_rfl⟩) h)]
          · simp [term, Polynomial.eval_prod, Polynomial.eval_pow]
          · have hj' := Finset.mem_Icc.mp hj
            simp [term, hLμ_z0, zero_pow (show m μ - j ≠ 0 by omega)]
        · have hprod0 : (∏ κ ∈ Finset.univ.erase ν, (L κ).eval z₀ ^ m κ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hν.symm, Finset.mem_univ μ⟩)
              (by simp [hLμ_z0, Nat.ne_of_gt (hm_pos μ)])
          simp [term, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, hprod0]
      simp only [P, partialFractionPoly, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_finsetSum, Polynomial.eval_C] at hPa0
      simp only [term, Polynomial.eval_mul] at hsum_ν
      rw [show (∏ μ : ι, L μ ^ m μ).eval z₀ = D.eval z₀ from rfl, hDz0, zero_mul, zero_add,
        hsum_ν] at hPa0
      exact (mul_eq_zero.mp hPa0).resolve_right (Finset.prod_ne_zero_iff.mpr fun κ hκ ↦
        pow_ne_zero _ (hLκ_ne (Finset.mem_erase.mp hκ).1))
    exact hρ_top μ hρ_top0
  · have hQ_deg_lt (a b : d) : (Q a b).natDegree ≤ M + (m₀ - 1) := by
      rw [hQ_pf]; exact partialFractionPoly_natDegree_le hL_deg m ρ' ρ'₀ (fun j hj hjm ↦ by
        have := Finset.mem_Icc.mp hj; rw [show j = m₀ by omega]; exact h0_zero) a b
    obtain ⟨P₁neg, hP₁neg_deg, hP₁neg_eq⟩ := exists_poly_mul_diskHardy_eq_of_inv_sq_eq hrev_eq
      (P := -Q) (N := M + (m₀ - 1)) (fun a b ↦ by simpa using hQ_deg_lt a b)
      (fun z hz ↦ by simpa [Matrix.map_neg, smul_neg] using congrArg Neg.neg (hQ_eq z hz))
    have hP_eq_P₁ (a b : d) : P a b = -P₁neg a b :=
      Polynomial.eq_of_infinite_eval_eq _ _ (hinf_ball.mono fun z hz ↦ by
        change (P a b).eval z = (-P₁neg a b).eval z
        have hPa := congrFun (congrFun (hP_eq z hz) a) b
        have hP1a := congrFun (congrFun (hP₁neg_eq z hz) a) b
        simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.map_apply,
          Polynomial.coe_evalRingHom, smul_eq_mul] at hPa hP1a
        rw [Polynomial.eval_neg, ← hP1a, ← hPa, mul_neg])
    have hP_deg_lt (a b : d) : (P a b).natDegree ≤ M + (m₀ - 1) := by
      simpa [hP_eq_P₁ a b] using hP₁neg_deg a b
    have hD_lead : D.coeff M ≠ 0 := by
      rw [← hD_deg, ← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hD0
    have hρ₀_top0 : ρ₀ m₀ = 0 := by
      ext a b
      have hcoeff0 : (P a b).coeff (M + m₀) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hP_deg_lt a b).trans_lt (by omega))
      have hcoeff_calc : (P a b).coeff (M + m₀) = ρ₀ m₀ a b * D.coeff M := by
        simp only [P, partialFractionPoly, Matrix.of_apply, Polynomial.coeff_add,
          Polynomial.finsetSum_coeff]
        have hsum_deg : ((∏ μ, L μ ^ m μ) * (Polynomial.C (ρ₀ 0 a b) +
            ∑ j ∈ Finset.Icc 1 m₀, Polynomial.C (ρ₀ j a b) * Polynomial.X ^ j)).coeff (M + m₀) =
            ρ₀ m₀ a b * D.coeff M := by
          rw [mul_add, mul_comm (∏ μ, L μ ^ m μ), Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hD_deg]; omega),
            mul_zero, zero_add, Finset.mul_sum, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single m₀ (fun j hj hjm ↦ ?_)
            (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hm₀, le_rfl⟩) h)]
          · rw [mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow, mul_comm]
          · have hj' := Finset.mem_Icc.mp hj
            exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (Polynomial.natDegree_mul_le.trans_lt (by
                have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (ρ₀ j a b))
                  (q := Polynomial.X ^ j)
                simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow] at h1
                rw [hD_deg]; omega))
        rw [hsum_deg, Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
            ((hterm_deg μ j).trans_lt (by omega)), mul_zero], add_zero]
      rw [hcoeff_calc] at hcoeff0; exact (mul_eq_zero.mp hcoeff0).resolve_right hD_lead
    exact hρ₀_top hm₀ hρ₀_top0

end RationalPoleMatching

end Matrix
