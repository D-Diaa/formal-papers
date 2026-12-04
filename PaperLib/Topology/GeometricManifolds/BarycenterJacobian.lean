/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.GeometricManifolds.HyperbolicBarycenter
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Trace

/-!
# Besson–Courtois–Gallot Jacobian Bound and Equality Characterization

This module establishes the finite-dimensional linear-algebraic heart of the
Besson–Courtois–Gallot (BCG) proof of Mostow rigidity in dimension `m + 1 ≥ 3` (`2 ≤ m`):

* `TauCeti.Mostow.hadamard_det_le`: Hadamard's determinant inequality `|det T| ≤ ∏ i, ‖T (b i)‖`
  for any linear endomorphism `T` and orthonormal basis `b`.
* `TauCeti.Mostow.bcg_simplex_inequality` and `TauCeti.Mostow.bcg_simplex_eq_iff`: for `3 ≤ n` and
  `x : Fin n → ℝ` in the open-topped simplex (`0 ≤ x i < 1`, `∑ x i = 1`),
  `(∏ x i) / (∏ (1 - x i)^2) ≤ n^n / (n - 1)^(2n)` with equality iff `∀ i, x i = n⁻¹`.
* `TauCeti.Mostow.bcg_abs_det_le_one`: if `D` satisfies the BCG differential equation
  `D v - baryCovOp ψ (D v) = m • baryCrossOp ψ v` (`2 ≤ m`), then `|D.det| ≤ 1`.
* `TauCeti.Mostow.bcg_isometry_of_abs_det_eq_one`: if moreover `|D.det| = 1`, then `D` is a
  linear isometry (`∀ v, ‖D v‖ = ‖v‖`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti.Mostow

open LorentzGroup

/-! ### Part 1: Adjoint Determinant, Trace, AM-GM, and Hadamard's Inequality -/

private theorem det_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) :
    (LinearMap.adjoint T).det = T.det := by
  let b := stdOrthonormalBasis ℝ E
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T) =
      (LinearMap.toMatrix b.toBasis b.toBasis T).transpose := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_transpose, LinearMap.det_toMatrix]

private theorem trace_eq_sum_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = ∑ i : Fin n, ⟪b i, T (b i)⟫ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

private theorem trace_eq_sum_eigenvalues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) :
    LinearMap.trace ℝ E T = ∑ i : Fin n, hT.eigenvalues hn i := by
  rw [trace_eq_sum_orthonormal (hT.eigenvectorBasis hn) T]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_right,
    real_inner_self_eq_norm_sq, (hT.eigenvectorBasis hn).orthonormal.1 i, one_pow, mul_one]

private theorem sum_sq_inner_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (v : E) :
    ∑ i : Fin n, ⟪b i, v⟫ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by rw [b.repr.norm_map]
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa only [Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply] using h1

private theorem prod_le_pow_div_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ s.card := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hw_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard.le
  have hw_sum : ∑ _i ∈ s, ((s.card : ℝ)⁻¹ : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹) a
    hw_nonneg hw_sum ha
  have hsum_eq : ∑ i ∈ s, (s.card : ℝ)⁻¹ * a i = (∑ i ∈ s, a i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hsum_eq] at ham
  have hprod_nn : 0 ≤ ∏ i ∈ s, a i ^ ((s.card : ℝ)⁻¹) :=
    Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _
  have hpow := pow_le_pow_left₀ hprod_nn ham s.card
  have hlhs : (∏ i ∈ s, a i ^ ((s.card : ℝ)⁻¹)) ^ s.card = ∏ i ∈ s, a i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i hi), inv_mul_cancel₀ hcard.ne', Real.rpow_one]
  rwa [hlhs] at hpow

/-- **Hadamard's determinant inequality**: for any linear endomorphism `T` of a finite-dimensional
real inner product space `E` and any orthonormal basis `b`, `|T.det| ≤ ∏ i, ‖T (b i)‖`. -/
theorem hadamard_det_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : OrthonormalBasis (Fin n) ℝ E) (T : E →ₗ[ℝ] E) :
    |T.det| ≤ ∏ i : Fin n, ‖T (b i)‖ := by
  by_cases hn0 : n = 0
  · subst hn0
    have hdet : T.det = 1 := by
      rw [← LinearMap.det_toMatrix b.toBasis]
      simp [Matrix.det_isEmpty]
    simp [hdet]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hzero : ∃ i : Fin n, T (b i) = 0
    · obtain ⟨i, hi⟩ := hzero
      have hdet0 : T.det = 0 := by
        rw [← LinearMap.det_toMatrix b.toBasis]
        refine Matrix.det_eq_zero_of_column_eq_zero i fun j ↦ ?_
        simp [LinearMap.toMatrix_apply, hi]
      rw [hdet0, abs_zero]
      exact Finset.prod_nonneg fun j _ ↦ norm_nonneg _
    · push Not at hzero
      let c : Fin n → ℝ := fun i ↦ ‖T (b i)‖
      have hc_pos : ∀ i, 0 < c i := fun i ↦ norm_pos_iff.mpr (hzero i)
      let Dinv : E →ₗ[ℝ] E := b.toBasis.constr ℝ (fun i ↦ (c i)⁻¹ • b i)
      have hDinv_apply : ∀ i, Dinv (b i) = (c i)⁻¹ • b i := fun i ↦ by
        simp [Dinv]
      have hDinv_mat : LinearMap.toMatrix b.toBasis b.toBasis Dinv =
          Matrix.diagonal (fun i ↦ (c i)⁻¹) := by
        ext i j
        simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hDinv_apply,
          map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
        split_ifs with hij
        · subst hij
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
        · rw [b.orthonormal.2 hij, mul_zero]
      have hDinv_det : Dinv.det = (∏ i, c i)⁻¹ := by
        rw [← LinearMap.det_toMatrix b.toBasis, hDinv_mat, Matrix.det_diagonal,
          Finset.prod_inv_distrib]
      let S : E →ₗ[ℝ] E := T.comp Dinv
      have hS_norm : ∀ i, ‖S (b i)‖ = 1 := fun i ↦ by
        simp only [S, LinearMap.comp_apply, hDinv_apply, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hc_pos i))]
        exact inv_mul_cancel₀ (hc_pos i).ne'
      let P : E →ₗ[ℝ] E := (LinearMap.adjoint S).comp S
      have hP_symm : P.IsSymmetric := fun u v ↦ by
        simp only [P, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
          LinearMap.adjoint_inner_right]
      have hP_nn : ∀ v, 0 ≤ ⟪v, P v⟫ := fun v ↦ by
        simp only [P, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
          real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      have hμ_nn : ∀ i, 0 ≤ hP_symm.eigenvalues hn i := fun i ↦ by
        have h1 : ⟪hP_symm.eigenvectorBasis hn i, P (hP_symm.eigenvectorBasis hn i)⟫ =
            hP_symm.eigenvalues hn i := by
          rw [hP_symm.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq,
            inner_smul_right, real_inner_self_eq_norm_sq,
            (hP_symm.eigenvectorBasis hn).orthonormal.1 i, one_pow, mul_one]
        rw [← h1]
        exact hP_nn _
      have hsum_μ : ∑ i : Fin n, hP_symm.eigenvalues hn i = (n : ℝ) := by
        rw [← trace_eq_sum_eigenvalues hP_symm hn, trace_eq_sum_orthonormal b P]
        have hterm : ∀ i : Fin n, ⟪b i, P (b i)⟫ = 1 := fun i ↦ by
          simp only [P, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
            real_inner_self_eq_norm_sq, hS_norm i, one_pow]
        simp [hterm]
      have hprod_μ : ∏ i : Fin n, hP_symm.eigenvalues hn i = S.det ^ 2 := by
        have hdetP := hP_symm.det_eq_prod_eigenvalues hn
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hdetP
        rw [← hdetP]
        simp only [P, LinearMap.det_comp, det_adjoint, sq]
      have hS_sq : S.det ^ 2 ≤ 1 := by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩
        have ham := prod_le_pow_div_card Finset.univ hne fun i _ ↦ hμ_nn i
        rw [hprod_μ, hsum_μ, Finset.card_univ, Fintype.card_fin,
          div_self (Nat.cast_ne_zero.mpr hn0), one_pow] at ham
        exact ham
      have hS_abs : |S.det| ≤ 1 := by
        have h1 : |S.det| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hS_sq
        nlinarith [abs_nonneg S.det]
      have hS_det : S.det = T.det * (∏ i, c i)⁻¹ := by
        simp only [S, LinearMap.det_comp, hDinv_det]
      have hprod_pos : 0 < ∏ i, c i := Finset.prod_pos fun i _ ↦ hc_pos i
      rw [hS_det, abs_mul, abs_inv, abs_of_pos hprod_pos,
        mul_inv_le_iff₀ hprod_pos, one_mul] at hS_abs
      exact hS_abs

/-! ### Part 2: Cauchy–Schwarz for Continuous Integrals on `HypSphere m` -/

private theorem sq_integral_mul_le_sphere {m : ℕ} {f g : HypSphere m → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ θ, f θ * g θ ∂(sphereMeasure m)) ^ 2 ≤
      (∫ θ, f θ ^ 2 ∂(sphereMeasure m)) * (∫ θ, g θ ^ 2 ∂(sphereMeasure m)) := by
  let a : ℝ := ∫ θ, f θ ^ 2 ∂(sphereMeasure m)
  let b : ℝ := ∫ θ, f θ * g θ ∂(sphereMeasure m)
  let c : ℝ := ∫ θ, g θ ^ 2 ∂(sphereMeasure m)
  have hfa : Integrable (fun θ ↦ f θ ^ 2) (sphereMeasure m) :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfg : Integrable (fun θ ↦ f θ * g θ) (sphereMeasure m) :=
    (hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hga : Integrable (fun θ ↦ g θ ^ 2) (sphereMeasure m) :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2 := fun t ↦ by
    have hnn : 0 ≤ ∫ θ, (f θ + t * g θ) ^ 2 ∂(sphereMeasure m) :=
      integral_nonneg fun θ ↦ sq_nonneg _
    have hexp : (fun θ : HypSphere m ↦ (f θ + t * g θ) ^ 2) =
        (fun θ ↦ (f θ ^ 2 + (2 * t) * (f θ * g θ)) + t ^ 2 * g θ ^ 2) :=
      funext fun θ ↦ by ring
    have h12 : Integrable (fun θ : HypSphere m ↦ f θ ^ 2 + (2 * t) * (f θ * g θ))
        (sphereMeasure m) := hfa.add (hfg.const_mul (2 * t))
    rw [hexp, integral_add h12 (hga.const_mul (t ^ 2)),
      integral_add hfa (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
    dsimp only [a, b, c]; linarith
  have hc_nn : 0 ≤ c := integral_nonneg fun θ ↦ sq_nonneg _
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have hb0 : b = 0 := by
      by_contra hb
      have h1 := hquad (-(a + 1) / (2 * b))
      rw [← hc0, zero_mul, add_zero] at h1
      have h2 : 2 * b * (-(a + 1) / (2 * b)) = -(a + 1) := by field_simp [hb]
      linarith
    rw [show (∫ θ, f θ * g θ ∂(sphereMeasure m)) = b from rfl, hb0, sq, zero_mul]
    exact mul_nonneg (integral_nonneg fun θ ↦ sq_nonneg _) hc_nn
  · have h1 := hquad (-b / c)
    have h2 : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = a - b ^ 2 / c := by
      field_simp [hc_pos.ne']; ring
    rw [h2, sub_nonneg, div_le_iff₀ hc_pos] at h1
    exact h1

/-! ### Part 3: The BCG Simplex Optimization Inequality -/

private def bcgSimplexFun {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i, x i) / (∏ i, (1 - x i) ^ 2)

private def bcgSimplexCompact (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1 - 1 / (10 * (n : ℝ))) ∧ ∑ i, x i = 1}

private theorem one_sub_mul_le_pow_nat {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * t ≤ (1 - t) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow_nat ht0 ht1 k
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t), sub_nonneg.mpr ht1]

private theorem bcgSimplex_const_inv {n : ℕ} (hn : 2 ≤ n) :
    bcgSimplexFun (fun _ : Fin n ↦ (n : ℝ)⁻¹) =
      (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (2 * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 : (1 : ℝ) - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
  simp only [bcgSimplexFun, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1, div_pow,
    inv_pow]
  rw [← pow_mul, mul_comm 2 n, mul_comm n 2]
  have h2 : ((n : ℝ) ^ 2) ^ n = (n : ℝ) ^ n * (n : ℝ) ^ n := by
    rw [← pow_mul, two_mul, pow_add]
  rw [h2]
  field_simp [hn_pos.ne', hm_pos.ne']

private theorem bcgSimplex_corner_lt {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1)
    (hhi : ∃ i₀ : Fin n, 1 - 1 / (10 * (n : ℝ)) ≤ x i₀) :
    bcgSimplexFun x < (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (2 * n) := by
  obtain ⟨i₀, hi₀⟩ := hhi
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let t : ℝ := 1 - x i₀
  have ht_pos : 0 < t := sub_pos.mpr (hx1 i₀)
  have ht_le : t ≤ 1 / (10 * (n : ℝ)) := by dsimp only [t]; linarith
  have ht_lt1 : t < 1 := by
    have : 1 / (10 * (n : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  let s : Finset (Fin n) := Finset.univ.erase i₀
  have hs_card : s.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hs_sum : ∑ j ∈ s, x j = t := by
    have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)
    dsimp only [t, s]; linarith
  have hnum_le : ∏ j ∈ s, x j ≤ (t / ((n : ℝ) - 1)) ^ (n - 1) := by
    have ham := prod_le_pow_div_card s hs_ne fun j _ ↦ hx0 j
    have hcard_cast : (s.card : ℝ) = (n : ℝ) - 1 := by
      rw [hs_card, Nat.cast_sub (by omega), Nat.cast_one]
    rwa [hs_sum, hcard_cast, hs_card] at ham
  have hden_ge : (1 - t) ^ (2 * (n - 1)) ≤ ∏ j ∈ s, (1 - x j) ^ 2 := by
    have h1 : ∀ j ∈ s, (1 - t) ^ 2 ≤ (1 - x j) ^ 2 := fun j hj ↦ by
      have hxj : x j ≤ t := by
        rw [← hs_sum]
        exact Finset.single_le_sum (fun k _ ↦ hx0 k) hj
      have hsub : 1 - t ≤ 1 - x j := by linarith
      exact pow_le_pow_left₀ h1mt_pos.le hsub 2
    have h2 := Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg (1 - t)) h1
    rw [Finset.prod_const, ← pow_mul, hs_card] at h2
    exact h2
  have hF_le : bcgSimplexFun x ≤
      t ^ (n - 3) / (((n : ℝ) - 1) ^ (n - 1) * (1 - t) ^ (2 * n - 3)) := by
    have hnum_eq : ∏ i : Fin n, x i = (1 - t) * ∏ j ∈ s, x j := by
      rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i₀)]
      congr 1; dsimp only [t]; ring
    have hden_eq : ∏ i : Fin n, (1 - x i) ^ 2 = t ^ 2 * ∏ j ∈ s, (1 - x j) ^ 2 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (1 - x i) ^ 2) (Finset.mem_univ i₀)]
    have hden_pos : 0 < t ^ 2 * (1 - t) ^ (2 * (n - 1)) := by positivity
    have h1 : bcgSimplexFun x ≤
        ((1 - t) * (t / ((n : ℝ) - 1)) ^ (n - 1)) / (t ^ 2 * (1 - t) ^ (2 * (n - 1))) := by
      rw [bcgSimplexFun, hnum_eq, hden_eq]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hnum_le h1mt_pos.le)
        hden_pos (mul_le_mul_of_nonneg_left hden_ge (sq_nonneg t))
    refine h1.trans_eq ?_
    have htn : t ^ (n - 1) = t ^ 2 * t ^ (n - 3) := by
      rw [← pow_add]; congr 1; omega
    have h1mtn : (1 - t) ^ (2 * (n - 1)) = (1 - t) * (1 - t) ^ (2 * n - 3) := by
      rw [← pow_succ']; congr 1; omega
    rw [div_pow, htn, h1mtn]
    field_simp [ht_pos.ne', h1mt_pos.ne', hm_pos.ne']
  have hbern : (4 / 5 : ℝ) ≤ (1 - t) ^ (2 * n - 3) := by
    have h1 := one_sub_mul_le_pow_nat ht_pos.le ht_lt1.le (2 * n - 3)
    have h2 : ((2 * n - 3 : ℕ) : ℝ) * t ≤ 1 / 5 := by
      have hcast : ((2 * n - 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      have h3 : ((2 * n - 3 : ℕ) : ℝ) * t ≤ (2 * (n : ℝ)) * (1 / (10 * (n : ℝ))) :=
        mul_le_mul hcast ht_le ht_pos.le (by positivity)
      have h4 : (2 * (n : ℝ)) * (1 / (10 * (n : ℝ))) = 1 / 5 := by field_simp [hn_pos.ne']; ring
      linarith
    linarith
  refine hF_le.trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpow_split : ((n : ℝ) - 1) ^ (2 * n) =
      ((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) - 1) ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow_split]
  have hgoal : t ^ (n - 3) * ((n : ℝ) - 1) ^ (n + 1) < (n : ℝ) ^ n * (1 - t) ^ (2 * n - 3) := by
    by_cases hn3 : n = 3
    · subst hn3
      norm_num
      nlinarith
    · have hn4 : 4 ≤ n := by omega
      have hratio : ((n : ℝ) - 1) ^ (n + 1) ≤ (n : ℝ) ^ n * (n : ℝ) := by
        have hle : ((n : ℝ) - 1) ^ n ≤ (n : ℝ) ^ n :=
          pow_le_pow_left₀ hm_pos.le (by linarith) n
        rw [pow_succ]
        exact mul_le_mul hle (by linarith) hm_pos.le (pow_nonneg hn_pos.le n)
      have ht_pow : t ^ (n - 3) ≤ 1 / (10 * (n : ℝ)) := by
        have h1 : t ^ (n - 3) ≤ t ^ 1 :=
          pow_le_pow_of_le_one ht_pos.le ht_lt1.le (by omega)
        rw [pow_one] at h1
        exact h1.trans ht_le
      have hprod_le : t ^ (n - 3) * ((n : ℝ) - 1) ^ (n + 1) ≤
          (1 / (10 * (n : ℝ))) * ((n : ℝ) ^ n * (n : ℝ)) :=
        mul_le_mul ht_pow hratio (by positivity) (by positivity)
      have hsimp : (1 / (10 * (n : ℝ))) * ((n : ℝ) ^ n * (n : ℝ)) =
          (1 / 10 : ℝ) * (n : ℝ) ^ n := by
        field_simp [hn_pos.ne']
      have hrhs : (4 / 5 : ℝ) * (n : ℝ) ^ n ≤ (n : ℝ) ^ n * (1 - t) ^ (2 * n - 3) := by
        nlinarith [pow_pos hn_pos n]
      nlinarith [pow_pos hn_pos n]
  have hm_pow_pos : 0 < ((n : ℝ) - 1) ^ (n - 1) := pow_pos hm_pos (n - 1)
  nlinarith

private theorem isCompact_bcgSimplexCompact (n : ℕ) : IsCompact (bcgSimplexCompact n) := by
  have hsub : bcgSimplexCompact n ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, (hx.2.1 i).trans ?_⟩
    have : 0 ≤ 1 / (10 * (n : ℝ)) := by positivity
    linarith
  have hclosed : IsClosed (bcgSimplexCompact n) := by
    have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x : Fin n → ℝ | 0 ≤ x i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin n → ℝ | ∀ i, x i ≤ 1 - 1 / (10 * (n : ℝ))} := by
      rw [show {x : Fin n → ℝ | ∀ i, x i ≤ 1 - 1 / (10 * (n : ℝ))} =
        ⋂ i, {x : Fin n → ℝ | x i ≤ 1 - 1 / (10 * (n : ℝ))} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
    have h3 : IsClosed {x : Fin n → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have heq : bcgSimplexCompact n =
        ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩
          {x : Fin n → ℝ | ∀ i, x i ≤ 1 - 1 / (10 * (n : ℝ))}) ∩
          {x : Fin n → ℝ | ∑ i, x i = 1} := by
      ext x; simp [bcgSimplexCompact, and_assoc]
    rw [heq]
    exact (h1.inter h2).inter h3
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private theorem bcgSimplex_const_inv_mem {n : ℕ} (hn : 3 ≤ n) :
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) ∈ bcgSimplexCompact n := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  refine ⟨fun _ ↦ inv_nonneg.mpr hn_pos.le, fun _ ↦ ?_, ?_⟩
  · have h1 : (n : ℝ)⁻¹ + 1 / (10 * (n : ℝ)) = 11 / (10 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    have h2 : 11 / (10 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']

private theorem bcgSimplex_critical_eq_const {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1)
    (hcrit : ∀ i j : Fin n, 1 / x i + 2 / (1 - x i) = 1 / x j + 2 / (1 - x j)) :
    ∀ i : Fin n, x i = (n : ℝ)⁻¹ := by
  have hall_eq : ∀ i j : Fin n, x i = x j := by
    by_contra hne
    push Not at hne
    obtain ⟨i₀, j₀, hij⟩ := hne
    let a : ℝ := x i₀
    let b : ℝ := x j₀
    let μ : ℝ := 1 / a + 2 / (1 - a)
    have hμ_pos : 0 < μ := by
      have ha0 := hx0 i₀; have ha1 := sub_pos.mpr (hx1 i₀); positivity
    have hquad : ∀ k : Fin n, μ * x k ^ 2 - (μ - 1) * x k + 1 = 0 := fun k ↦ by
      have hck : 1 / x k + 2 / (1 - x k) = μ := hcrit k i₀
      have hxk0 : x k ≠ 0 := (hx0 k).ne'
      have hxk1 : 1 - x k ≠ 0 := (sub_pos.mpr (hx1 k)).ne'
      have hmul : (1 / x k + 2 / (1 - x k)) * (x k * (1 - x k)) = μ * (x k * (1 - x k)) :=
        congrArg (· * (x k * (1 - x k))) hck
      have hsimp : (1 / x k + 2 / (1 - x k)) * (x k * (1 - x k)) = 1 + x k := by
        field_simp [hxk0, hxk1]; ring
      linarith
    have hvieta : ∀ {u v : ℝ}, u ≠ v → μ * u ^ 2 - (μ - 1) * u + 1 = 0 →
        μ * v ^ 2 - (μ - 1) * v + 1 = 0 → μ * (u + v) = μ - 1 := by
      intro u v huv hu hv
      have hdiff : (u - v) * (μ * (u + v) - (μ - 1)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr huv))
    have hab_sum : μ * (a + b) = μ - 1 := hvieta hij (hquad i₀) (hquad j₀)
    have hab_prod : μ * (a * b) = 1 := by
      have haq : μ * a ^ 2 - (μ - 1) * a + 1 = 0 := hquad i₀
      rw [← hab_sum] at haq
      linarith
    have hab_eq : a + b + a * b = 1 := by
      have h1 : μ * (a + b + a * b) = μ := by linarith
      exact mul_left_cancel₀ hμ_pos.ne' (by linarith)
    have htwo_vals : ∀ k : Fin n, x k = a ∨ x k = b := fun k ↦ by
      by_cases hka : x k = a
      · exact Or.inl hka
      · right
        have hsum_ka : μ * (x k + a) = μ - 1 := hvieta hka (hquad k) (hquad i₀)
        have : μ * (x k - b) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hμ_pos.ne')
    let Sa : Finset (Fin n) := Finset.univ.filter fun k ↦ x k = a
    let Sb : Finset (Fin n) := Finset.univ.filter fun k ↦ x k = b
    have hdisj : Disjoint Sa Sb :=
      Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ hij (h1.symm.trans h2)
    have hunion : Sa ∪ Sb = Finset.univ := by
      ext k; simp only [Sa, Sb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact htwo_vals k
    have hcard_sum : Sa.card + Sb.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hSa_pos : 1 ≤ Sa.card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hSb_pos : 1 ≤ Sb.card :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hsum_ab : (Sa.card : ℝ) * a + (Sb.card : ℝ) * b = 1 := by
      rw [← hsum, ← hunion, Finset.sum_union hdisj]
      have h1 : ∑ k ∈ Sa, x k = (Sa.card : ℝ) * a := by
        rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
          nsmul_eq_mul]
      have h2 : ∑ k ∈ Sb, x k = (Sb.card : ℝ) * b := by
        rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
          nsmul_eq_mul]
      rw [h1, h2]
    have hdiff_ab : ((Sa.card : ℝ) - 1) * a + ((Sb.card : ℝ) - 1) * b = a * b := by linarith
    have ha0 : 0 < a := hx0 i₀
    have ha1 : a < 1 := hx1 i₀
    have hb0 : 0 < b := hx0 j₀
    have hb1 : b < 1 := hx1 j₀
    have hSa1 : (1 : ℝ) ≤ (Sa.card : ℝ) := by exact_mod_cast hSa_pos
    have hSb1 : (1 : ℝ) ≤ (Sb.card : ℝ) := by exact_mod_cast hSb_pos
    rcases (by omega : 2 ≤ Sa.card ∨ 2 ≤ Sb.card) with hSa2 | hSb2
    · have hSa2' : (2 : ℝ) ≤ (Sa.card : ℝ) := by exact_mod_cast hSa2
      nlinarith
    · have hSb2' : (2 : ℝ) ≤ (Sb.card : ℝ) := by exact_mod_cast hSb2
      nlinarith
  intro i
  have h1 : ∑ k : Fin n, x k = (n : ℝ) * x i := by
    rw [Finset.sum_congr rfl fun k _ ↦ hall_eq k i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [hsum] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

private theorem bcgSimplex_isMaxOn_eq_const {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hxK : x ∈ bcgSimplexCompact n) (hmax : IsMaxOn bcgSimplexFun (bcgSimplexCompact n) x) :
    ∀ i : Fin n, x i = (n : ℝ)⁻¹ := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hF_ge : (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (2 * n) ≤ bcgSimplexFun x := by
    rw [← bcgSimplex_const_inv (by omega : 2 ≤ n)]
    exact hmax (bcgSimplex_const_inv_mem hn)
  have hF_pos : 0 < bcgSimplexFun x := lt_of_lt_of_le (by positivity) hF_ge
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by
    rcases (hxK.1 i).eq_or_lt with h0 | hpos
    · exfalso
      have hprod0 : ∏ k : Fin n, x k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
      rw [bcgSimplexFun, hprod0, zero_div] at hF_pos
      exact lt_irrefl 0 hF_pos
    · exact hpos
  have hx_lt1 : ∀ i, x i < 1 := fun i ↦ by
    have h1 : 0 < 1 / (10 * (n : ℝ)) := by positivity
    linarith [hxK.2.1 i]
  have hx_lt_top : ∀ i, x i < 1 - 1 / (10 * (n : ℝ)) := fun i ↦ by
    by_contra hge
    have hlt := bcgSimplex_corner_lt hn hxK.1 hx_lt1 hxK.2.2 ⟨i, not_lt.mp hge⟩
    linarith
  refine bcgSimplex_critical_eq_const hn hx_pos hx_lt1 hxK.2.2 fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · let cap : ℝ := 1 - 1 / (10 * (n : ℝ))
    let δ : ℝ := min (min (x i) (x j)) (min (cap - x i) (cap - x j))
    have hδ_pos : 0 < δ := by
      have h1 : 0 < cap - x i := sub_pos.mpr (hx_lt_top i)
      have h2 : 0 < cap - x j := sub_pos.mpr (hx_lt_top j)
      exact lt_min (lt_min (hx_pos i) (hx_pos j)) (lt_min h1 h2)
    let γ : ℝ → Fin n → ℝ := fun t ↦ Function.update (Function.update x i (x i + t)) j (x j - t)
    have hγ_mem : ∀ t ∈ Ioo (-δ) δ, γ t ∈ bcgSimplexCompact n := by
      intro t ht
      have hδ1 : δ ≤ x i := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ x j := (min_le_left _ _).trans (min_le_right _ _)
      have hδ3 : δ ≤ cap - x i := (min_le_right _ _).trans (min_le_left _ _)
      have hδ4 : δ ≤ cap - x j := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
      · by_cases hkj : k = j
        · subst hkj; simp only [γ, Function.update_self]; linarith [ht.2]
        · by_cases hki : k = i
          · subst hki; simp only [γ, Function.update_of_ne hkj, Function.update_self]
            linarith [ht.1]
          · simp only [γ, Function.update_of_ne hkj, Function.update_of_ne hki]; exact hxK.1 k
      · by_cases hkj : k = j
        · subst hkj; simp only [γ, Function.update_self]; dsimp only [cap] at hδ4; linarith [ht.1]
        · by_cases hki : k = i
          · subst hki; simp only [γ, Function.update_of_ne hkj, Function.update_self]
            dsimp only [cap] at hδ3; linarith [ht.2]
          · simp only [γ, Function.update_of_ne hkj, Function.update_of_ne hki]; exact hxK.2.1 k
      · rw [← Finset.add_sum_erase Finset.univ (γ t) (Finset.mem_univ j)]
        have hγj : γ t j = x j - t := by simp [γ]
        have hγ_erase : ∑ k ∈ Finset.univ.erase j, γ t k =
            ∑ k ∈ Finset.univ.erase j, Function.update x i (x i + t) k :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp only [γ, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        have h1 : ∑ k ∈ Finset.univ.erase j, Function.update x i (x i + t) k =
            (∑ k ∈ Finset.univ.erase j, x k) + t := by
          have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
          rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ x hi_mem,
            Function.update_self]
          have hcongr : ∑ k ∈ (Finset.univ.erase j).erase i, Function.update x i (x i + t) k =
              ∑ k ∈ (Finset.univ.erase j).erase i, x k :=
            Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
          rw [hcongr]; ring
        have h2 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
        rw [hγj, hγ_erase, h1]; linarith [hxK.2.2]
    let g : ℝ → ℝ := fun t ↦
      Real.log (x i + t) - 2 * Real.log (1 - (x i + t)) +
        (Real.log (x j - t) - 2 * Real.log (1 - (x j - t)))
    have hg_max : IsLocalMax g 0 := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with t ht
      have hle : bcgSimplexFun (γ t) ≤ bcgSimplexFun x := hmax (hγ_mem t ht)
      let rest : Finset (Fin n) := (Finset.univ.erase j).erase i
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hfactor : ∀ y : Fin n → ℝ,
          bcgSimplexFun y =
            (y i / (1 - y i) ^ 2) * (y j / (1 - y j) ^ 2) *
              ((∏ k ∈ rest, y k) / (∏ k ∈ rest, (1 - y k) ^ 2)) := fun y ↦ by
        rw [bcgSimplexFun, ← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ y hi_mem,
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ (1 - y k) ^ 2) (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ (fun k ↦ (1 - y k) ^ 2) hi_mem,
          div_mul_div_comm, div_mul_div_comm]
        dsimp only [rest]
        congr 1 <;> ring
      have hrest_eq : (∏ k ∈ rest, γ t k) / (∏ k ∈ rest, (1 - γ t k) ^ 2) =
          (∏ k ∈ rest, x k) / (∏ k ∈ rest, (1 - x k) ^ 2) := by
        have hγrest : ∀ k ∈ rest, γ t k = x k := fun k hk ↦ by
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          have hkj : k ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [γ, Function.update_of_ne hkj, Function.update_of_ne hki]
        congr 1
        · exact Finset.prod_congr rfl hγrest
        · exact Finset.prod_congr rfl fun k hkm ↦ by rw [hγrest k hkm]
      have hrest_pos : 0 < (∏ k ∈ rest, x k) / (∏ k ∈ rest, (1 - x k) ^ 2) :=
        div_pos (Finset.prod_pos fun k _ ↦ hx_pos k)
          (Finset.prod_pos fun k _ ↦ sq_pos_of_pos (sub_pos.mpr (hx_lt1 k)))
      rw [hfactor (γ t), hfactor x, hrest_eq, mul_le_mul_iff_left₀ hrest_pos] at hle
      have hγi : γ t i = x i + t := by simp [γ, Function.update_of_ne hij]
      have hγj : γ t j = x j - t := by simp [γ]
      rw [hγi, hγj] at hle
      have hδ1 : δ ≤ x i := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ x j := (min_le_left _ _).trans (min_le_right _ _)
      have hδ3 : δ ≤ cap - x i := (min_le_right _ _).trans (min_le_left _ _)
      have hδ4 : δ ≤ cap - x j := (min_le_right _ _).trans (min_le_right _ _)
      have hcap_lt1 : cap < 1 := by
        have : 0 < 1 / (10 * (n : ℝ)) := by positivity
        dsimp only [cap]; linarith
      have hexp_eq : ∀ {u v : ℝ}, 0 < u → u < 1 → 0 < v → v < 1 →
          Real.exp (Real.log u - 2 * Real.log (1 - u) + (Real.log v - 2 * Real.log (1 - v))) =
            (u / (1 - u) ^ 2) * (v / (1 - v) ^ 2) := by
        intro u v hu0 hu1 hv0 hv1
        rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hu0, Real.exp_log hv0,
          show 2 * Real.log (1 - u) = Real.log ((1 - u) ^ 2) by
            rw [Real.log_pow]; norm_num,
          show 2 * Real.log (1 - v) = Real.log ((1 - v) ^ 2) by
            rw [Real.log_pow]; norm_num,
          Real.exp_log (sq_pos_of_pos (sub_pos.mpr hu1)),
          Real.exp_log (sq_pos_of_pos (sub_pos.mpr hv1))]
      have hgt_exp : Real.exp (g t) ≤ Real.exp (g 0) := by
        rw [hexp_eq (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.2])
            (by linarith [ht.1]),
          show g 0 = Real.log (x i) - 2 * Real.log (1 - x i) +
            (Real.log (x j) - 2 * Real.log (1 - x j)) by simp [g],
          hexp_eq (hx_pos i) (hx_lt1 i) (hx_pos j) (hx_lt1 j)]
        exact hle
      exact Real.exp_le_exp.mp hgt_exp
    have hg_deriv : HasDerivAt g
        ((1 / x i + 2 / (1 - x i)) - (1 / x j + 2 / (1 - x j))) 0 := by
      have h1 : HasDerivAt (fun t ↦ x i + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (x i)
      have h2 : HasDerivAt (fun t ↦ 1 - (x i + t)) (-1) 0 :=
        h1.const_sub 1
      have h3 : HasDerivAt (fun t ↦ x j - t) (-1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_sub (x j)
      have h4 : HasDerivAt (fun t ↦ 1 - (x j - t)) 1 0 := by
        simpa using h3.const_sub 1
      have hl1 := h1.log (by simpa using (hx_pos i).ne')
      have hl2 := (h2.log (by simpa using (sub_pos.mpr (hx_lt1 i)).ne')).const_mul 2
      have hl3 := h3.log (by simpa using (hx_pos j).ne')
      have hl4 := (h4.log (by simpa using (sub_pos.mpr (hx_lt1 j)).ne')).const_mul 2
      have htot := (hl1.sub hl2).add (hl3.sub hl4)
      refine htot.congr_deriv ?_
      simp only [add_zero, sub_zero]
      ring
    have h0 := hg_max.deriv_eq_zero
    rw [hg_deriv.deriv] at h0
    linarith

/-- **BCG simplex inequality** (`n ≥ 3`): on the open-topped simplex (`0 ≤ x i < 1`, `∑ x i = 1`),
`(∏ x i) / (∏ (1 - x i)^2) ≤ n^n / (n - 1)^(2n)`. -/
theorem bcg_simplex_inequality {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1) :
    (∏ i, x i) / (∏ i, (1 - x i) ^ 2) ≤ (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (2 * n) := by
  by_cases hhi : ∃ i₀ : Fin n, 1 - 1 / (10 * (n : ℝ)) ≤ x i₀
  · exact (bcgSimplex_corner_lt hn hx0 hx1 hsum hhi).le
  · push Not at hhi
    have hxK : x ∈ bcgSimplexCompact n := ⟨hx0, fun i ↦ (hhi i).le, hsum⟩
    have hcont : ContinuousOn bcgSimplexFun (bcgSimplexCompact n) := by
      refine ContinuousOn.div
        (by fun_prop : Continuous fun y : Fin n → ℝ ↦ ∏ i, y i).continuousOn
        (by fun_prop : Continuous fun y : Fin n → ℝ ↦ ∏ i, (1 - y i) ^ 2).continuousOn
        fun y hy ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 ?_
      have h1 : 0 < 1 / (10 * (n : ℝ)) := by positivity
      linarith [hy.2.1 i]
    obtain ⟨y, hyK, hymax⟩ := (isCompact_bcgSimplexCompact n).exists_isMaxOn
      ⟨fun _ ↦ (n : ℝ)⁻¹, bcgSimplex_const_inv_mem hn⟩ hcont
    have hy_eq : y = fun _ ↦ (n : ℝ)⁻¹ := funext (bcgSimplex_isMaxOn_eq_const hn hyK hymax)
    have hle : bcgSimplexFun x ≤ bcgSimplexFun y := hymax hxK
    rw [hy_eq, bcgSimplex_const_inv (by omega : 2 ≤ n)] at hle
    exact hle

/-- **BCG simplex equality characterization** (`n ≥ 3`): equality in `bcg_simplex_inequality` holds
only at the uniform point `∀ i, x i = n⁻¹`. -/
theorem bcg_simplex_eq_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1)
    (heq : (∏ i, x i) / (∏ i, (1 - x i) ^ 2) = (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (2 * n)) :
    ∀ i : Fin n, x i = (n : ℝ)⁻¹ := by
  have hx_lt : ∀ i, x i < 1 - 1 / (10 * (n : ℝ)) := fun i ↦ by
    by_contra hge
    have hlt := bcgSimplex_corner_lt hn hx0 hx1 hsum ⟨i, not_lt.mp hge⟩
    rw [bcgSimplexFun] at hlt
    linarith
  have hxK : x ∈ bcgSimplexCompact n := ⟨hx0, fun i ↦ (hx_lt i).le, hsum⟩
  have hmax : IsMaxOn bcgSimplexFun (bcgSimplexCompact n) x := fun y hyK ↦ by
    have hy_lt1 : ∀ i, y i < 1 := fun i ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : 0 < 1 / (10 * (n : ℝ)) := by positivity
      linarith [hyK.2.1 i]
    calc bcgSimplexFun y ≤ (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (2 * n) :=
          bcg_simplex_inequality hn hyK.1 hy_lt1 hyK.2.2
      _ = bcgSimplexFun x := heq.symm
  exact bcgSimplex_isMaxOn_eq_const hn hxK hmax

/-! ### Part 4: BCG Jacobian Determinant Bound and Equality Isometry -/

private theorem baryCovOp_isSymmetric {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m) :
    (baryCovOp ψ).toLinearMap.IsSymmetric := fun u v ↦ by
  change ⟪baryCovOp ψ u, v⟫ = ⟪u, baryCovOp ψ v⟫
  rw [real_inner_comm, inner_baryCovOp, inner_baryCovOp]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [real_inner_comm v, real_inner_comm _ u, mul_comm]

private theorem inner_baryCovOp_nonneg {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    0 ≤ ⟪v, baryCovOp ψ v⟫ := by
  rw [inner_baryCovOp]
  refine integral_nonneg fun θ ↦ ?_
  rw [real_inner_comm v, ← sq]
  exact sq_nonneg _

private theorem trace_baryCovOp {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1))) (baryCovOp ψ).toLinearMap = 1 := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  rw [trace_eq_sum_orthonormal b (baryCovOp ψ).toLinearMap]
  have hint : ∀ i : Fin (m + 1),
      Integrable (fun θ : HypSphere m ↦
        ⟪b i, (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))⟫ ^ 2) (sphereMeasure m) := fun i ↦
    ((continuous_const.inner (continuous_subtype_val.comp ψ.continuous)).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ i : Fin (m + 1),
      ⟪b i, (baryCovOp ψ).toLinearMap (b i)⟫ =
        ∫ θ, ⟪b i, (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))⟫ ^ 2 ∂(sphereMeasure m) := fun i ↦ by
    change ⟪b i, baryCovOp ψ (b i)⟫ = _
    rw [inner_baryCovOp]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [real_inner_comm (ψ θ : EuclideanSpace ℝ (Fin (m + 1))), sq]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hsum1 : (fun θ : HypSphere m ↦
      ∑ i : Fin (m + 1), ⟪b i, (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))⟫ ^ 2) = fun _ ↦ 1 :=
    funext fun θ ↦ by
      rw [sum_sq_inner_orthonormal b, hypSphere_norm, one_pow]
  rw [hsum1, integral_const, probReal_univ, one_smul]

private theorem norm_sq_adjoint_baryCrossOp_le {m : ℕ} (ψ : HypSphere m ≃ₜ HypSphere m)
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖LinearMap.adjoint (baryCrossOp ψ).toLinearMap u‖ ^ 2 ≤
      ⟪u, baryCovOp ψ u⟫ / (m + 1 : ℝ) := by
  let L := (baryCrossOp ψ).toLinearMap
  let w := LinearMap.adjoint L u
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hcov_nn : 0 ≤ ⟪u, baryCovOp ψ u⟫ := inner_baryCovOp_nonneg ψ u
  by_cases hw : w = 0
  · rw [show LinearMap.adjoint L u = w from rfl, hw, norm_zero, zero_pow two_ne_zero]
    exact div_nonneg hcov_nn hm1_pos.le
  · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hw_sq : ‖w‖ ^ 2 =
        ∫ θ, ⟪u, (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))⟫ *
          ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w⟫ ∂(sphereMeasure m) := by
      calc ‖w‖ ^ 2 = ⟪w, LinearMap.adjoint L u⟫ := by rw [real_inner_self_eq_norm_sq]
        _ = ⟪L w, u⟫ := LinearMap.adjoint_inner_right L w u
        _ = ⟪u, baryCrossOp ψ w⟫ := real_inner_comm _ _
        _ = _ := inner_baryCrossOp ψ u w
    have hcs := sq_integral_mul_le_sphere
      (f := fun θ : HypSphere m ↦ ⟪u, (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))⟫)
      (g := fun θ : HypSphere m ↦ ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w⟫)
      (continuous_const.inner (continuous_subtype_val.comp ψ.continuous))
      (continuous_subtype_val.inner continuous_const)
    rw [← hw_sq] at hcs
    have h1 : ∫ θ, ⟪u, (ψ θ : EuclideanSpace ℝ (Fin (m + 1)))⟫ ^ 2 ∂(sphereMeasure m) =
        ⟪u, baryCovOp ψ u⟫ := by
      rw [inner_baryCovOp]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [real_inner_comm (ψ θ : EuclideanSpace ℝ (Fin (m + 1))), sq]
    have h2 : ∫ θ, ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w⟫ ^ 2 ∂(sphereMeasure m) =
        ((m + 1 : ℝ))⁻¹ * ‖w‖ ^ 2 := by
      simp_rw [sq]
      rw [integral_inner_mul_inner_sphereMeasure w w, real_inner_self_eq_norm_sq, sq]
    rw [h1, h2] at hcs
    have hmul : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ (⟪u, baryCovOp ψ u⟫ / (m + 1 : ℝ)) * ‖w‖ ^ 2 := by
      rw [div_eq_mul_inv, mul_assoc]; simpa [sq] using hcs
    exact le_of_mul_le_mul_right hmul hw_pos

private theorem det_sq_le_bcgSimplex {m : ℕ} (hm : 1 ≤ m) (ψ : HypSphere m ≃ₜ HypSphere m)
    (D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hD : ∀ v, D v - baryCovOp ψ (D v) = (m : ℝ) • baryCrossOp ψ v) :
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    let lam : Fin (m + 1) → ℝ := (baryCovOp_isSymmetric ψ).eigenvalues hn
    (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i < 1) ∧ (∑ i, lam i = 1) ∧
      D.det ^ 2 ≤ ((m : ℝ) ^ (2 * (m + 1)) / (m + 1 : ℝ) ^ (m + 1)) * bcgSimplexFun lam := by
  intro hn lam
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let K : E →ₗ[ℝ] E := (baryCovOp ψ).toLinearMap
  let L : E →ₗ[ℝ] E := (baryCrossOp ψ).toLinearMap
  let hK : K.IsSymmetric := baryCovOp_isSymmetric ψ
  let b := hK.eigenvectorBasis hn
  have hlam0 : ∀ i, 0 ≤ lam i := fun i ↦ by
    have h1 : ⟪b i, baryCovOp ψ (b i)⟫ = lam i := by
      change ⟪b i, K (b i)⟫ = lam i
      rw [hK.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    rw [← h1]
    exact inner_baryCovOp_nonneg ψ (b i)
  have hlam1 : ∀ i, lam i < 1 := fun i ↦ by
    have hbi_ne : b i ≠ 0 := by
      intro h0
      have h1 := b.orthonormal.1 i
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hpos := inner_sub_baryCovOp_pos hm ψ hbi_ne
    have hval : ⟪b i, b i - baryCovOp ψ (b i)⟫ = 1 - lam i := by
      rw [inner_sub_right, show baryCovOp ψ (b i) = K (b i) from rfl,
        hK.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    linarith
  have hsum : ∑ i, lam i = 1 := by
    rw [← trace_eq_sum_eigenvalues hK hn, trace_baryCovOp ψ]
  refine ⟨hlam0, hlam1, hsum, ?_⟩
  have hImK_det : (LinearMap.id - K).det = ∏ i, (1 - lam i) := by
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.id - K) =
        Matrix.diagonal (fun i ↦ 1 - lam i) := by
      ext i j
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, LinearMap.sub_apply,
        LinearMap.id_apply, Matrix.diagonal_apply]
      have hKb : K (b j) = lam j • b j := by
        dsimp only [b, lam]
        rw [hK.apply_eigenvectorBasis hn j, RCLike.ofReal_real_eq_id, id_eq]
      rw [hKb, show b j - lam j • b j = (1 - lam j) • b j by rw [sub_smul, one_smul],
        map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      split_ifs with hij
      · subst hij
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      · rw [b.orthonormal.2 hij, mul_zero]
    rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal]
  have hcomp_eq : (LinearMap.id - K).comp D.toLinearMap = (m : ℝ) • L :=
    LinearMap.ext fun v ↦ hD v
  have hdet_eq : (∏ i, (1 - lam i)) * D.det = (m : ℝ) ^ (m + 1) * L.det := by
    have h1 := congrArg LinearMap.det hcomp_eq
    rw [LinearMap.det_comp, hImK_det, LinearMap.det_smul, hn] at h1
    exact h1
  have hL_det_sq : L.det ^ 2 ≤ (∏ i, lam i) / (m + 1 : ℝ) ^ (m + 1) := by
    have hhad := hadamard_det_le hn b (LinearMap.adjoint L)
    rw [det_adjoint] at hhad
    have hsq : L.det ^ 2 ≤ ∏ i, ‖LinearMap.adjoint L (b i)‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg L.det) hhad 2
      rwa [sq_abs, ← Finset.prod_pow] at h1
    refine hsq.trans ?_
    have hprod_le : ∏ i, ‖LinearMap.adjoint L (b i)‖ ^ 2 ≤ ∏ i, (lam i / (m + 1 : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) fun i _ ↦ ?_
      have hbi := norm_sq_adjoint_baryCrossOp_le ψ (b i)
      have hev : ⟪b i, baryCovOp ψ (b i)⟫ = lam i := by
        change ⟪b i, K (b i)⟫ = lam i
        rw [hK.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_right,
          real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      rwa [hev] at hbi
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hden_pos : 0 < ∏ i, (1 - lam i) ^ 2 :=
    Finset.prod_pos fun i _ ↦ sq_pos_of_pos (sub_pos.mpr (hlam1 i))
  have hsq_eq : (∏ i, (1 - lam i) ^ 2) * D.det ^ 2 = (m : ℝ) ^ (2 * (m + 1)) * L.det ^ 2 := by
    have h1 := congrArg (· ^ 2) hdet_eq
    rw [mul_pow, mul_pow, ← Finset.prod_pow, ← pow_mul, mul_comm (m + 1) 2] at h1
    exact h1
  rw [bcgSimplexFun, ← mul_div_assoc, le_div_iff₀ hden_pos, mul_comm (D.det ^ 2), hsq_eq]
  have h1 : (m : ℝ) ^ (2 * (m + 1)) * L.det ^ 2 ≤
      (m : ℝ) ^ (2 * (m + 1)) * ((∏ i, lam i) / (m + 1 : ℝ) ^ (m + 1)) :=
    mul_le_mul_of_nonneg_left hL_det_sq (by positivity)
  linarith [show (m : ℝ) ^ (2 * (m + 1)) * ((∏ i, lam i) / (m + 1 : ℝ) ^ (m + 1)) =
      (m : ℝ) ^ (2 * (m + 1)) / (m + 1 : ℝ) ^ (m + 1) * ∏ i, lam i by ring]

/-- **BCG Jacobian determinant bound** (`2 ≤ m`, i.e. dimension `≥ 3`): any linear map `D`
satisfying the BCG differential equation `D v - baryCovOp ψ (D v) = m • baryCrossOp ψ v` has
`|D.det| ≤ 1`. -/
theorem bcg_abs_det_le_one {m : ℕ} (hm : 2 ≤ m) (ψ : HypSphere m ≃ₜ HypSphere m)
    (D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hD : ∀ v, D v - baryCovOp ψ (D v) = (m : ℝ) • baryCrossOp ψ v) :
    |D.det| ≤ 1 := by
  obtain ⟨hlam0, hlam1, hsum, hdet_le⟩ := det_sq_le_bcgSimplex (by omega : 1 ≤ m) ψ D hD
  have hsimp := bcg_simplex_inequality (by omega : 3 ≤ m + 1) hlam0 hlam1 hsum
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hcast, Nat.cast_add, Nat.cast_one] at hsimp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hprod : ((m : ℝ) ^ (2 * (m + 1)) / (m + 1 : ℝ) ^ (m + 1)) *
      ((m + 1 : ℝ) ^ (m + 1) / (m : ℝ) ^ (2 * (m + 1))) = 1 := by
    field_simp [hm_pos.ne', hm1_pos.ne']
  have hsq : D.det ^ 2 ≤ 1 := by
    calc D.det ^ 2 ≤ ((m : ℝ) ^ (2 * (m + 1)) / (m + 1 : ℝ) ^ (m + 1)) *
            bcgSimplexFun ((baryCovOp_isSymmetric ψ).eigenvalues
              finrank_euclideanSpace_fin) := hdet_le
      _ ≤ ((m : ℝ) ^ (2 * (m + 1)) / (m + 1 : ℝ) ^ (m + 1)) *
            ((m + 1 : ℝ) ^ (m + 1) / (m : ℝ) ^ (2 * (m + 1))) :=
          mul_le_mul_of_nonneg_left hsimp (by positivity)
      _ = 1 := hprod
  have h1 : |D.det| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg D.det]

/-- **BCG Jacobian equality characterization** (`2 ≤ m`, i.e. dimension `≥ 3`): if `D` satisfies
the BCG differential equation and `|D.det| = 1`, then `D` preserves norms (`∀ v, ‖D v‖ = ‖v‖`). -/
theorem bcg_isometry_of_abs_det_eq_one {m : ℕ} (hm : 2 ≤ m) (ψ : HypSphere m ≃ₜ HypSphere m)
    (D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hD : ∀ v, D v - baryCovOp ψ (D v) = (m : ℝ) • baryCrossOp ψ v)
    (hdet : |D.det| = 1) :
    ∀ v : EuclideanSpace ℝ (Fin (m + 1)), ‖D v‖ = ‖v‖ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let hn : Module.finrank ℝ E = m + 1 := finrank_euclideanSpace_fin
  let hK := baryCovOp_isSymmetric ψ
  let lam := hK.eigenvalues hn
  obtain ⟨hlam0, hlam1, hsum, hdet_le⟩ := det_sq_le_bcgSimplex (by omega : 1 ≤ m) ψ D hD
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hD_sq : D.det ^ 2 = 1 := by rw [← sq_abs, hdet, one_pow]
  have hsimp_le := bcg_simplex_inequality (by omega : 3 ≤ m + 1) hlam0 hlam1 hsum
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hsimp_eq : bcgSimplexFun lam =
      ((m + 1 : ℕ) : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) - 1) ^ (2 * (m + 1)) := by
    refine le_antisymm hsimp_le ?_
    rw [hcast, Nat.cast_add, Nat.cast_one]
    have hcoeff_pos : 0 < (m : ℝ) ^ (2 * (m + 1)) / (m + 1 : ℝ) ^ (m + 1) := by positivity
    rw [hD_sq] at hdet_le
    have hinv : ((m + 1 : ℝ) ^ (m + 1) / (m : ℝ) ^ (2 * (m + 1))) =
        ((m : ℝ) ^ (2 * (m + 1)) / (m + 1 : ℝ) ^ (m + 1))⁻¹ := by
      field_simp [hm_pos.ne', hm1_pos.ne']
    rw [hinv, inv_le_iff_one_le_mul₀' hcoeff_pos]
    exact hdet_le
  have hlam_eq : ∀ i, lam i = ((m + 1 : ℝ))⁻¹ := by
    have h := bcg_simplex_eq_iff (by omega : 3 ≤ m + 1) hlam0 hlam1 hsum hsimp_eq
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hK_eq : ∀ u : E, baryCovOp ψ u = ((m + 1 : ℝ))⁻¹ • u := by
    intro u
    let b := hK.eigenvectorBasis hn
    have hu : u = ∑ i, ⟪b i, u⟫ • b i := (b.sum_repr' u).symm
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, show baryCovOp ψ (b i) = (baryCovOp ψ).toLinearMap (b i) from rfl]
    have hKb : (baryCovOp ψ).toLinearMap (b i) = ((m + 1 : ℝ))⁻¹ • b i := by
      dsimp only [b]
      rw [hK.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq]
      exact congrArg (· • b i) (hlam_eq i)
    rw [hKb, smul_comm]
  have hD_eq : D.toLinearMap = (m + 1 : ℝ) • (baryCrossOp ψ).toLinearMap :=
    LinearMap.ext fun v ↦ by
      have hv := hD v
      rw [hK_eq (D v)] at hv
      have hcoeff : D v - ((m + 1 : ℝ))⁻¹ • D v = ((m : ℝ) / (m + 1 : ℝ)) • D v := by
        rw [show (m : ℝ) / (m + 1 : ℝ) = (1 : ℝ) - ((m + 1 : ℝ))⁻¹ by
          field_simp [hm1_pos.ne']; ring, sub_smul, one_smul]
      rw [hcoeff] at hv
      have hscale := congrArg (((m + 1 : ℝ) / (m : ℝ)) • ·) hv
      simp only [smul_smul] at hscale
      have h1 : (m + 1 : ℝ) / (m : ℝ) * ((m : ℝ) / (m + 1 : ℝ)) = 1 := by
        field_simp [hm_pos.ne', hm1_pos.ne']
      have h2 : (m + 1 : ℝ) / (m : ℝ) * (m : ℝ) = (m + 1 : ℝ) := by field_simp [hm_pos.ne']
      rw [h1, one_smul, h2] at hscale
      exact hscale
  have hadj_le : ∀ u : E, ‖LinearMap.adjoint D.toLinearMap u‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦ by
    rw [hD_eq, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hm1_pos, mul_pow]
    have h1 := norm_sq_adjoint_baryCrossOp_le ψ u
    rw [hK_eq u, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 : (m + 1 : ℝ) ^ 2 * (((m + 1 : ℝ))⁻¹ * ‖u‖ ^ 2 / (m + 1 : ℝ)) = ‖u‖ ^ 2 := by
      field_simp [hm1_pos.ne']
    nlinarith [sq_nonneg (m + 1 : ℝ)]
  let Q : E →ₗ[ℝ] E := D.toLinearMap.comp (LinearMap.adjoint D.toLinearMap)
  have hQ_symm : Q.IsSymmetric := fun u v ↦ by
    simp only [Q, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right D.toLinearMap, LinearMap.adjoint_inner_left D.toLinearMap]
  let bQ := hQ_symm.eigenvectorBasis hn
  let μ := hQ_symm.eigenvalues hn
  have hμ_ge : ∀ i, 0 ≤ μ i := fun i ↦ by
    have h1 : ⟪bQ i, Q (bQ i)⟫ = μ i := by
      rw [hQ_symm.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_right,
        real_inner_self_eq_norm_sq, bQ.orthonormal.1 i, one_pow, mul_one]
    rw [← h1]
    simp only [Q, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_left D.toLinearMap, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hμ_le : ∀ i, μ i ≤ 1 := fun i ↦ by
    have hev : μ i = ‖LinearMap.adjoint D.toLinearMap (bQ i)‖ ^ 2 := by
      have h1 : ⟪bQ i, Q (bQ i)⟫ = μ i := by
        rw [hQ_symm.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_right,
          real_inner_self_eq_norm_sq, bQ.orthonormal.1 i, one_pow, mul_one]
      rw [← h1]
      simp only [Q, LinearMap.comp_apply]
      rw [← LinearMap.adjoint_inner_left D.toLinearMap, real_inner_self_eq_norm_sq]
    rw [hev]
    simpa [bQ.orthonormal.1 i] using hadj_le (bQ i)
  have hμ_prod : ∏ i, μ i = 1 := by
    have hdetQ := hQ_symm.det_eq_prod_eigenvalues hn
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdetQ
    rw [← hdetQ]
    simp only [Q, LinearMap.det_comp, det_adjoint, ← sq]
    exact hD_sq
  have hμ_eq1 : ∀ i, μ i = 1 := fun i ↦ by
    refine le_antisymm (hμ_le i) ?_
    by_contra hlt
    have hlt' : μ i < 1 := not_le.mp hlt
    have hrest : ∏ j ∈ Finset.univ.erase i, μ j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ hμ_ge j) fun j _ ↦ hμ_le j
    have hprod_lt : ∏ j, μ j < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i)]
      calc μ i * ∏ j ∈ Finset.univ.erase i, μ j ≤ μ i * 1 :=
            mul_le_mul_of_nonneg_left hrest (hμ_ge i)
        _ = μ i := mul_one _
        _ < 1 := hlt'
    linarith
  have hQ_id : Q = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      have hv : v = ∑ i, ⟪bQ i, v⟫ • bQ i := (bQ.sum_repr' v).symm
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      rw [map_sum, LinearMap.id_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hQ_symm.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq,
        show hQ_symm.eigenvalues hn i = 1 from hμ_eq1 i, one_smul]
  have hcomm : (LinearMap.adjoint D.toLinearMap).comp D.toLinearMap = LinearMap.id := by
    have hD_surj : Function.Surjective D.toLinearMap := fun w ↦
      ⟨LinearMap.adjoint D.toLinearMap w, LinearMap.congr_fun hQ_id w⟩
    have hD_inj : Function.Injective D.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hD_surj
    refine LinearMap.ext fun v ↦ hD_inj ?_
    exact LinearMap.congr_fun hQ_id (D.toLinearMap v)
  intro v
  have hsq : ‖D v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪D.toLinearMap v, D.toLinearMap v⟫ = ⟪v, v⟫
    rw [← LinearMap.adjoint_inner_right]
    have h1 := LinearMap.congr_fun hcomm v
    simpa [LinearMap.comp_apply] using congrArg (⟪v, ·⟫) h1
  have h2 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2

end TauCeti.Mostow

end
