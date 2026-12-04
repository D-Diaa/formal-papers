/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedSecularCore
public import PaperLib.Probability.RandomMatrixUniversality.SilversteinResolvent
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.PhaseTransition

import TauCeti.Topology.Instances.Matrix

/-!
# Spiked Covariance Eigenvector Alignment, Rayleigh Bounds & Edge Delocalization

This file builds on `SpikedSecularCore` to provide:

* Exact `anisotropicSampleCov` identities (`anisotropicSampleCov_eq_sqrt_mul_mul_sqrt` and
  `eigenvalues₀_anisotropicSampleCov_eq_sqrt_mul_mul_sqrt`).
* Finite-sample Rayleigh lower bound (`eigenvalues₀_zero_ge_mul_one_add_sum_spike`),
  nonpositive-spike dropping upper bound (`eigenvalues₀_le_of_drop_nonpos_spikes`), and
  real-to-imaginary resolvent comparison (`norm_resolvent_real_sub_complex_le_im_add`).
* Supercritical outlier eigenvector alignment limit (`tendsto_norm_inner_sq_supercritical`).
* Algebraic Marchenko–Pastur Woodbury edge limit (`tendsto_mul_im_woodbury_marchenkoPastur`)
  and subcritical/critical eigenvector delocalization (`tendsto_norm_inner_sq_subcritical_zero`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

variable {p r n : ℕ}

/-- Exact matrix identity `S.anisotropicSampleCov X = CFC.sqrt S * (X * Xᴴ) * CFC.sqrt S`. -/
theorem anisotropicSampleCov_eq_sqrt_mul_mul_sqrt (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) :
    S.anisotropicSampleCov X = CFC.sqrt S * (X * Xᴴ) * CFC.sqrt S := by
  rw [anisotropicSampleCov_def]
  simp only [Matrix.mul_assoc]

/-- Isospectrality of `S.anisotropicSampleCov X` and `CFC.sqrt (X * Xᴴ) * S * CFC.sqrt (X * Xᴴ)`. -/
theorem eigenvalues₀_anisotropicSampleCov_eq_sqrt_mul_mul_sqrt
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) (X : Matrix (Fin p) (Fin n) ℂ) :
    (isHermitian_anisotropicSampleCov S X).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt (X * Xᴴ) hS.isHermitian).eigenvalues₀ := by
  have hW_psd : (X * Xᴴ).PosSemidef := by
    simpa [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Xᴴ
  have h1 : (isHermitian_anisotropicSampleCov S X).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt S hW_psd.isHermitian).eigenvalues₀ :=
    IsHermitian.bbp_eigs0_eq_of_charpoly_eq _ _
      (congrArg charpoly (anisotropicSampleCov_eq_sqrt_mul_mul_sqrt S X))
  exact h1.trans (eigenvalues₀_sqrt_mul_mul_sqrt_eq hS hW_psd)

end Matrix

namespace ProbabilityTheory

variable {p r n : ℕ}

/-! ### Part 1: Rayleigh lower bound, drop-nonpositive-spikes bound & resolvent comparison -/

private lemma rayleigh_le_eigenvalues₀_zero {M : Matrix (Fin p) (Fin p) ℂ} (hM : M.IsHermitian)
    (hp : 0 < p) {u : EuclideanSpace ℂ (Fin p)} (hu : ‖u‖ = 1) :
    (star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)).re ≤ hM.eigenvalues₀ ⟨0, by simpa using hp⟩ := by
  set U : Matrix (Fin p) (Fin p) ℂ := hM.eigenvectorUnitary.val
  set w : Fin p → ℂ := Uᴴ *ᵥ u.ofLp
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hM.spectral_theorem
  have hsw : star w = star u.ofLp ᵥ* U := by
    ext k; simp [w, U, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have hquad : (star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)).re = ∑ k : Fin p, hM.eigenvalues k * ‖w k‖ ^ 2 := by
    have h1 : star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) =
        star w ⬝ᵥ (Matrix.diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) *ᵥ w) := by
      calc star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)
          = star u.ofLp ⬝ᵥ
              (U *ᵥ (Matrix.diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) *ᵥ (Uᴴ *ᵥ u.ofLp))) := by
              conv_lhs => rw [hspec]
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ (Matrix.diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) *ᵥ w) := by
              rw [Matrix.dotProduct_mulVec, hsw]
    rw [h1]
    have hterm (k : Fin p) : (star (w k) * ((hM.eigenvalues k : ℂ) * w k)).re =
        hM.eigenvalues k * ‖w k‖ ^ 2 := by
      rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum, hterm]
  have hw_sum : ∑ k : Fin p, ‖w k‖ ^ 2 = 1 := by
    have h1 : star w ⬝ᵥ w = star u.ofLp ⬝ᵥ u.ofLp := by
      rw [hsw, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hterm (k : Fin p) : (star (w k) * w k).re = ‖w k‖ ^ 2 := by
      rw [Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hu_sq : (star u.ofLp ⬝ᵥ u.ofLp).re = 1 := by
      have h := EuclideanSpace.inner_eq_star_dotProduct u u; rw [dotProduct_comm] at h
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u; rw [h, hu] at h2
      simpa using congrArg Complex.re h2
    simpa only [dotProduct, Pi.star_apply, Complex.re_sum, hterm] using
      (congrArg Complex.re h1).trans hu_sq
  have hle_max (k : Fin p) : hM.eigenvalues k ≤ hM.eigenvalues₀ ⟨0, by simpa using hp⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    have hk : hM.eigenvalues k = hM.eigenvalues₀ (e.symm k) := by
      rw [← hM.eigenvalues_apply_equivOfCardEq (e.symm k), e.apply_symm_apply]
    rw [hk]; exact hM.eigenvalues₀_antitone (Nat.zero_le _)
  rw [hquad]
  calc ∑ k : Fin p, hM.eigenvalues k * ‖w k‖ ^ 2
      ≤ ∑ k : Fin p, hM.eigenvalues₀ ⟨0, by simpa using hp⟩ * ‖w k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle_max k) (sq_nonneg _)
    _ = hM.eigenvalues₀ ⟨0, by simpa using hp⟩ := by rw [← Finset.mul_sum, hw_sum, mul_one]

/-- **Rayleigh top-eigenvalue lower bound**: if `u₁` is a unit eigenvector of PSD `W` with top
eigenvalue `lam₁ = λ_0(W)`, then
`lam₁ * (1 + ∑ j, θ j * ‖⟪u₁, v_j⟫‖²) ≤ λ_0(S^{1/2} W S^{1/2})`. -/
theorem eigenvalues₀_zero_ge_mul_one_add_sum_spike
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hp : 0 < p) (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) (hW : W.PosSemidef)
    {u₁ : EuclideanSpace ℂ (Fin p)} (hu₁_norm : ‖u₁‖ = 1)
    (hu₁_eig : W *ᵥ u₁.ofLp =
      (hW.isHermitian.eigenvalues₀ ⟨0, by simpa using hp⟩ : ℂ) • u₁.ofLp) :
    hW.isHermitian.eigenvalues₀ ⟨0, by simpa using hp⟩ *
        (1 + ∑ j : Fin r, θ j * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2) ≤
      (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V)
        hW.isHermitian).eigenvalues₀ ⟨0, by simpa using hp⟩ := by
  set lam₁ := hW.isHermitian.eigenvalues₀ ⟨0, by simpa using hp⟩
  have hlam₁_nn : 0 ≤ lam₁ := hW.eigenvalues₀_nonneg _
  have hS_psd := (Matrix.posDef_multiSpikedCovariance hV hθ).posSemidef
  rw [Matrix.eigenvalues₀_sqrt_mul_mul_sqrt_eq hS_psd hW]
  set M := CFC.sqrt W * Matrix.multiSpikedCovariance 1 θ V * CFC.sqrt W
  have hM := Matrix.isHermitian_sqrt_mul_mul_sqrt W hS_psd.isHermitian
  set U : Matrix (Fin p) (Fin p) ℂ := hW.isHermitian.eigenvectorUnitary.val
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hW.isHermitian.eigenvectorUnitary
  have hUHU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hW.isHermitian.eigenvectorUnitary
  have hspecW : W = U * Matrix.diagonal (fun k ↦ (hW.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hW.isHermitian.spectral_theorem
  have hsqrtW : CFC.sqrt W =
      U * Matrix.diagonal (fun k ↦ (Real.sqrt (hW.isHermitian.eigenvalues k) : ℂ)) * Uᴴ := by
    refine CFC.sqrt_unique ?_ ?_
    · calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hW.isHermitian.eigenvalues k) : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hW.isHermitian.eigenvalues k) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hW.isHermitian.eigenvalues k) : ℂ)) *
              ((Uᴴ * U) * Matrix.diagonal
                (fun k ↦ (Real.sqrt (hW.isHermitian.eigenvalues k) : ℂ)))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ (hW.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
              rw [hUHU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              congr 3; funext k; exact_mod_cast Real.mul_self_sqrt (hW.eigenvalues_nonneg k)
        _ = W := hspecW.symm
    · rw [Matrix.nonneg_iff_posSemidef]
      exact (Matrix.posSemidef_diagonal_iff.mpr fun k ↦
        RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)).mul_mul_conjTranspose_same U
  have hsqrt_eig : CFC.sqrt W *ᵥ u₁.ofLp = (Real.sqrt lam₁ : ℂ) • u₁.ofLp := by
    have hW_diag : Matrix.diagonal (fun k ↦ (hW.isHermitian.eigenvalues k : ℂ)) *ᵥ
        (Uᴴ *ᵥ u₁.ofLp) = (lam₁ : ℂ) • (Uᴴ *ᵥ u₁.ofLp) := by
      have h := congrArg (Uᴴ *ᵥ ·) hu₁_eig
      rw [hspecW, Matrix.mulVec_mulVec, Matrix.mulVec_smul, ← Matrix.mul_assoc Uᴴ,
        ← Matrix.mul_assoc Uᴴ, hUHU, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h
      exact h
    have hcoord (k : Fin p) :
        (Real.sqrt (hW.isHermitian.eigenvalues k) : ℂ) * (Uᴴ *ᵥ u₁.ofLp) k =
          (Real.sqrt lam₁ : ℂ) * (Uᴴ *ᵥ u₁.ofLp) k := by
      have hk := congrFun hW_diag k
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk
      by_cases hkeq : hW.isHermitian.eigenvalues k = lam₁
      · rw [hkeq]
      · have h0 : ((hW.isHermitian.eigenvalues k - lam₁ : ℝ) : ℂ) * (Uᴴ *ᵥ u₁.ofLp) k = 0 := by
          push_cast; linear_combination hk
        have hz : (Uᴴ *ᵥ u₁.ofLp) k = 0 :=
          (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hkeq))
        simp [hz]
    have hdiag_vec : Matrix.diagonal (fun k ↦ (Real.sqrt (hW.isHermitian.eigenvalues k) : ℂ)) *ᵥ
        (Uᴴ *ᵥ u₁.ofLp) = (Real.sqrt lam₁ : ℂ) • (Uᴴ *ᵥ u₁.ofLp) := by
      ext k; simp [Matrix.mulVec_diagonal, hcoord k]
    calc CFC.sqrt W *ᵥ u₁.ofLp
        = U *ᵥ (Matrix.diagonal (fun k ↦ (Real.sqrt (hW.isHermitian.eigenvalues k) : ℂ)) *ᵥ
            (Uᴴ *ᵥ u₁.ofLp)) := by
            rw [hsqrtW, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = U *ᵥ ((Real.sqrt lam₁ : ℂ) • (Uᴴ *ᵥ u₁.ofLp)) := by rw [hdiag_vec]
      _ = (Real.sqrt lam₁ : ℂ) • u₁.ofLp := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hray := rayleigh_le_eigenvalues₀_zero hM hp hu₁_norm
  have hval : (star u₁.ofLp ⬝ᵥ (M *ᵥ u₁.ofLp)).re =
      lam₁ * (1 + ∑ j : Fin r, θ j * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2) := by
    have hB_H : (CFC.sqrt W).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
    have hstep1 : star u₁.ofLp ⬝ᵥ (M *ᵥ u₁.ofLp) =
        (lam₁ : ℂ) * (star u₁.ofLp ⬝ᵥ (Matrix.multiSpikedCovariance 1 θ V *ᵥ u₁.ofLp)) := by
      calc star u₁.ofLp ⬝ᵥ (M *ᵥ u₁.ofLp)
          = star u₁.ofLp ⬝ᵥ (CFC.sqrt W *ᵥ (Matrix.multiSpikedCovariance 1 θ V *ᵥ
              (CFC.sqrt W *ᵥ u₁.ofLp))) := by
              dsimp only [M]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = star (CFC.sqrt W *ᵥ u₁.ofLp) ⬝ᵥ
              (Matrix.multiSpikedCovariance 1 θ V *ᵥ (CFC.sqrt W *ᵥ u₁.ofLp)) := by
              rw [Matrix.star_mulVec, hB_H.eq, ← Matrix.dotProduct_mulVec]
        _ = (lam₁ : ℂ) * (star u₁.ofLp ⬝ᵥ (Matrix.multiSpikedCovariance 1 θ V *ᵥ u₁.ofLp)) := by
              rw [hsqrt_eig, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
                smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
              congr 1; exact_mod_cast Real.mul_self_sqrt hlam₁_nn
    rw [hstep1, Complex.re_ofReal_mul]
    congr 1
    rw [Matrix.multiSpikedCovariance_def, RCLike.ofReal_one, one_smul]
    simp only [RCLike.ofReal_eq_complex_ofReal, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_add, Complex.add_re]
    have hu_sq : (star u₁.ofLp ⬝ᵥ u₁.ofLp).re = 1 := by
      have h := EuclideanSpace.inner_eq_star_dotProduct u₁ u₁; rw [dotProduct_comm] at h
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u₁; rw [h, hu₁_norm] at h2
      simpa using congrArg Complex.re h2
    rw [hu_sq]; congr 1
    have hsy : star (Vᴴ *ᵥ u₁.ofLp) = star u₁.ofLp ᵥ* V := by
      ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    have h2 : star u₁.ofLp ⬝ᵥ ((V * Matrix.diagonal (fun j ↦ (θ j : ℂ)) * Vᴴ) *ᵥ u₁.ofLp) =
        star (Vᴴ *ᵥ u₁.ofLp) ⬝ᵥ (Matrix.diagonal (fun j ↦ (θ j : ℂ)) *ᵥ (Vᴴ *ᵥ u₁.ofLp)) := by
      rw [hsy, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h2]
    have hterm (j : Fin r) : (star ((Vᴴ *ᵥ u₁.ofLp) j) * ((θ j : ℂ) * (Vᴴ *ᵥ u₁.ofLp) j)).re =
        θ j * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2 := by
      rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      congr 2; rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum, hterm]
  linarith

/-- **Loewner upper bound by dropping nonpositive spikes**: if `ι : Fin r' → Fin r` is injective
and covers all strictly positive spikes (`∀ j, 0 < θ j → j ∈ Set.range ι`), then every sorted
eigenvalue of the full spiked matrix is bounded above by that of the reduced positive-spike
matrix. -/
theorem eigenvalues₀_le_of_drop_nonpos_spikes {r' : ℕ}
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) (hW : W.PosSemidef)
    (ι : Fin r' → Fin r) (hι : Function.Injective ι)
    (hcover : ∀ j : Fin r, 0 < θ j → j ∈ Set.range ι)
    (k : Fin (Fintype.card (Fin p))) :
    let θ' : Fin r' → ℝ := fun l ↦ θ (ι l)
    let V' : Matrix (Fin p) (Fin r') ℂ := Matrix.of fun i l ↦ V i (ι l)
    (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V)
      hW.isHermitian).eigenvalues₀ k ≤
      (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ' V')
        hW.isHermitian).eigenvalues₀ k := by
  intro θ' V'
  have hV' : V'ᴴ * V' = 1 := by
    ext l m
    have h := congrFun (congrFun hV (ι l)) (ι m)
    by_cases hlm : l = m
    · subst hlm
      simpa [V', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using h
    · have hne : ι l ≠ ι m := fun heq ↦ hlm (hι heq)
      simpa [V', Matrix.mul_apply, Matrix.conjTranspose_apply, hlm, hne] using h
  have hS₁ := (Matrix.posDef_multiSpikedCovariance hV hθ).posSemidef
  have hS₂ := (Matrix.posDef_multiSpikedCovariance hV' (fun l ↦ hθ (ι l))).posSemidef
  refine Matrix.eigenvalues₀_sqrt_mul_mul_sqrt_mono hS₁ hS₂ hW ?_ k
  have hdiff : Matrix.multiSpikedCovariance 1 θ' V' - Matrix.multiSpikedCovariance 1 θ V =
      V * Matrix.diagonal (fun j : Fin r ↦
        ((if j ∈ Set.range ι then (0 : ℝ) else -θ j) : ℂ)) * Vᴴ := by
    rw [Matrix.multiSpikedCovariance_def, Matrix.multiSpikedCovariance_def, add_sub_add_left_eq_sub]
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      RCLike.ofReal_eq_complex_ofReal, V', θ', Matrix.of_apply]
    have hsum' : ∑ l : Fin r', V a (ι l) * (θ (ι l) : ℂ) * star (V b (ι l)) =
        ∑ j ∈ Finset.univ.image ι, V a j * (θ j : ℂ) * star (V b j) :=
      (Finset.sum_image (f := fun j ↦ V a j * (θ j : ℂ) * star (V b j))
        fun x _ y _ h ↦ hι h).symm
    rw [hsum', ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image ι)),
      sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, ← Finset.sum_neg_distrib]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ Finset.univ.image ι))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hnot : x ∉ Set.range ι := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hx
        rintro ⟨l, rfl⟩; exact hx l rfl
      simp [hnot]
    · intro x _ hx
      have hmem : x ∈ Set.range ι := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_not] at hx
        obtain ⟨l, _, rfl⟩ := hx; exact ⟨l, rfl⟩
      simp [hmem]
  rw [hdiff]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ V
  rw [Matrix.posSemidef_diagonal_iff]
  intro j; by_cases hj : j ∈ Set.range ι
  · simp [hj]
  · simp only [hj, ite_false]
    have hle0 : θ j ≤ 0 := not_lt.mp fun hpos ↦ hj (hcover j hpos)
    exact_mod_cast neg_nonneg.mpr hle0

/-- **Real-to-imaginary resolvent comparison**: if `E - λ_k(W) ≥ η > 0` for all `k`, then for all
vectors `v₁, v₂`,
`‖star v₁ ⬝ᵥ ((W - E I)⁻¹ - (W - (E + i η) I)⁻¹) *ᵥ v₂‖` is bounded by
`Im ⟨v₁, G(E + i η) v₁⟩ + Im ⟨v₂, G(E + i η) v₂⟩`. -/
theorem norm_resolvent_real_sub_complex_le_im_add {W : Matrix (Fin p) (Fin p) ℂ}
    (hW : W.IsHermitian) {E η : ℝ} (hη : 0 < η) (hgap : ∀ k : Fin p, η ≤ E - hW.eigenvalues k)
    (v₁ v₂ : Fin p → ℂ) :
    ‖star v₁ ⬝ᵥ (((W - (E : ℂ) • 1)⁻¹ -
        (W - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹) *ᵥ v₂)‖ ≤
      (star v₁ ⬝ᵥ ((W - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ *ᵥ v₁)).im +
      (star v₂ ⬝ᵥ ((W - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ *ᵥ v₂)).im := by
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  have hE_not : (E : ℂ) ∉ spectrum ℂ W :=
    notMem_spectrum_of_forall_eigenvalues_lt hW fun k ↦ by linarith [hgap k]
  have hz_not : z ∉ spectrum ℂ W := by
    rw [hW.spectrum_eq_image_range]; rintro ⟨_, ⟨k, rfl⟩, hk⟩
    have := congrArg Complex.im hk; simp [z] at this; exact hη.ne' this.symm
  set U : Matrix (Fin p) (Fin p) ℂ := hW.eigenvectorUnitary.val
  set w₁ : Fin p → ℂ := Uᴴ *ᵥ v₁
  set w₂ : Fin p → ℂ := Uᴴ *ᵥ v₂
  rw [Matrix.sub_mulVec, dotProduct_sub, quadratic_form_inv_sub_eq_sum hW hE_not v₁ v₂,
    quadratic_form_inv_sub_eq_sum hW hz_not v₁ v₂, ← Finset.sum_sub_distrib,
    im_quadratic_form_inv_sub_eq_sum hW hη v₁, im_quadratic_form_inv_sub_eq_sum hW hη v₂,
    ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  set d : ℝ := E - hW.eigenvalues k
  have hd : η ≤ d := hgap k
  have hd_pos : 0 < d := hη.trans_le hd
  have hterm_eq : star (w₁ k) * (((hW.eigenvalues k : ℂ) - (E : ℂ))⁻¹ * w₂ k) -
      star (w₁ k) * (((hW.eigenvalues k : ℂ) - z)⁻¹ * w₂ k) =
      star (w₁ k) *
        ((((hW.eigenvalues k : ℂ) - (E : ℂ))⁻¹ - ((hW.eigenvalues k : ℂ) - z)⁻¹) * w₂ k) := by
    ring
  rw [hterm_eq, norm_mul, norm_star, norm_mul]
  have hdiff_norm : ‖((hW.eigenvalues k : ℂ) - (E : ℂ))⁻¹ - ((hW.eigenvalues k : ℂ) - z)⁻¹‖ ≤
      2 * (η / ((hW.eigenvalues k - E) ^ 2 + η ^ 2)) := by
    have h1 : (hW.eigenvalues k : ℂ) - (E : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : hW.eigenvalues k - E ≠ 0)
    have h2 : (hW.eigenvalues k : ℂ) - z ≠ 0 := fun h0 ↦ by
      have him : -η = 0 := by
        simpa [z] using congrArg Complex.im h0
      exact hη.ne' (neg_eq_zero.mp him)
    have hdiff : ((hW.eigenvalues k : ℂ) - (E : ℂ))⁻¹ - ((hW.eigenvalues k : ℂ) - z)⁻¹ =
        (-(η : ℂ) * Complex.I) /
          (((hW.eigenvalues k : ℂ) - (E : ℂ)) * ((hW.eigenvalues k : ℂ) - z)) := by
      field_simp [h1, h2]; dsimp only [z]; ring
    rw [hdiff, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη, Complex.norm_I, mul_one]
    have hn1 : ‖(hW.eigenvalues k : ℂ) - (E : ℂ)‖ = d := by
      have : (hW.eigenvalues k : ℂ) - (E : ℂ) = ((-d : ℝ) : ℂ) := by
        dsimp only [d]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd_pos]
    have hn2 : ‖(hW.eigenvalues k : ℂ) - z‖ = Real.sqrt (d ^ 2 + η ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1
      simp only [z, d, Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, zero_sub]; ring
    have hsq_eq : (hW.eigenvalues k - E) ^ 2 + η ^ 2 = d ^ 2 + η ^ 2 := by dsimp only [d]; ring
    rw [hn1, hn2, hsq_eq]
    have hsr_le : Real.sqrt (d ^ 2 + η ^ 2) ≤ 2 * d := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hsr_pos : 0 < Real.sqrt (d ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden_pos : 0 < d ^ 2 + η ^ 2 := by positivity
    rw [show 2 * (η / (d ^ 2 + η ^ 2)) = (2 * η) / (d ^ 2 + η ^ 2) by ring,
      div_le_div_iff₀ (mul_pos hd_pos hsr_pos) hden_pos]
    have hsq : Real.sqrt (d ^ 2 + η ^ 2) ^ 2 = d ^ 2 + η ^ 2 := Real.sq_sqrt hden_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hsr_le (mul_pos hη hsr_pos).le]
  calc ‖w₁ k‖ *
        (‖((hW.eigenvalues k : ℂ) - (E : ℂ))⁻¹ - ((hW.eigenvalues k : ℂ) - z)⁻¹‖ * ‖w₂ k‖)
      ≤ ‖w₁ k‖ * (2 * (η / ((hW.eigenvalues k - E) ^ 2 + η ^ 2)) * ‖w₂ k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _))
          (norm_nonneg _)
    _ = (η / ((hW.eigenvalues k - E) ^ 2 + η ^ 2)) * (2 * ‖w₁ k‖ * ‖w₂ k‖) := by ring
    _ ≤ (η / ((hW.eigenvalues k - E) ^ 2 + η ^ 2)) * (‖w₁ k‖ ^ 2 + ‖w₂ k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖w₁ k‖ - ‖w₂ k‖)])
          (div_nonneg hη.le (by positivity))
    _ = η / ((hW.eigenvalues k - E) ^ 2 + η ^ 2) * ‖w₁ k‖ ^ 2 +
          η / ((hW.eigenvalues k - E) ^ 2 + η ^ 2) * ‖w₂ k‖ ^ 2 := by ring

/-! ### Part 2: Supercritical eigenvector alignment limit -/

/-- **Supercritical eigenvector alignment limit**: if `λ_n → bbpOutlier γ (θ j)` (`√γ < θ j`,
`StrictAnti θ`), `V_nᴴ (W_n - λ_n I)⁻¹ V_n → m_γ(λ_*) • 1`, and
`V_nᴴ (W_n - λ_n I)⁻² V_n → m_γ'(λ_*) • 1`, then for unit eigenvectors `u_n` of `Q_n` with
eigenvalue `λ_n`, `‖⟪u_n, v_j(n)⟫‖² → bbpAlignmentSq γ (θ j)` and `‖⟪u_n, v_k(n)⟫‖² → 0` for
`k ≠ j`. -/
theorem tendsto_norm_inner_sq_supercritical
    {γ : ℝ} (hγ : 0 < γ) {θ : Fin r → ℝ} (hanti : StrictAnti θ)
    (hθ_gt : ∀ k, -1 < θ k) (hθ_ne : ∀ k, θ k ≠ 0)
    (pDim : ℕ → ℕ) (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (W : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) (hW : ∀ n, (W n).IsHermitian)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    {j : Fin r} (hj : Real.sqrt γ < θ j)
    (lam : ℕ → ℝ) (hlam : Tendsto lam atTop (nhds (bbpOutlier γ (θ j))))
    (hlam_gt : ∀ᶠ n in atTop, ∀ i, (hW n).eigenvalues i < lam n)
    (hR1 : Tendsto (fun n ↦ (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * V n) atTop
      (nhds ((marchenkoPasturStieltjes γ (bbpOutlier γ (θ j)) : ℂ) •
        (1 : Matrix (Fin r) (Fin r) ℂ))))
    (hR2 : Tendsto
      (fun n ↦ (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * (W n - (lam n : ℂ) • 1)⁻¹ * V n)
      atTop (nhds (((deriv (marchenkoPasturStieltjes γ) (bbpOutlier γ (θ j)) : ℝ) : ℂ) •
        (1 : Matrix (Fin r) (Fin r) ℂ))))
    (u : ∀ n, EuclideanSpace ℂ (Fin (pDim n)))
    (hu_norm : ∀ᶠ n in atTop, ‖u n‖ = 1)
    (hu_eig : ∀ᶠ n in atTop, (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
      CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n))) *ᵥ (u n).ofLp =
        (lam n : ℂ) • (u n).ofLp) :
    Tendsto (fun n ↦ ‖⟪u n, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2) atTop
      (nhds (bbpAlignmentSq γ (θ j))) ∧
    ∀ k : Fin r, k ≠ j →
      Tendsto (fun n ↦ ‖⟪u n, WithLp.toLp 2 (fun i ↦ V n i k)⟫_ℂ‖ ^ 2) atTop (nhds 0) := by
  set lamStar := bbpOutlier γ (θ j)
  have hθj_pos : 0 < θ j := (Real.sqrt_nonneg γ).trans_lt hj
  have hlamStar_pos : 0 < lamStar :=
    (marchenkoPasturUpperEdge_pos γ).trans (marchenkoPasturUpperEdge_lt_bbpOutlier hγ.le hj)
  have hlam_pos : ∀ᶠ n in atTop, 0 < lam n := hlam.eventually (Ioi_mem_nhds hlamStar_pos)
  set a : ∀ n, Fin r → ℂ := fun n ↦ Matrix.diagonal (fun k ↦ (θ k : ℂ)) *ᵥ
    ((V n)ᴴ *ᵥ (W n *ᵥ (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) *ᵥ (u n).ofLp)))
  set na : ℕ → ℝ := fun n ↦ Real.sqrt (∑ k : Fin r, ‖a n k‖ ^ 2)
  set b : ℕ → Fin r → ℂ := fun n k ↦ (((na n)⁻¹ : ℝ) : ℂ) * a n k
  have hmaster : marchenkoPasturMasterFun γ lamStar = 1 + (θ j)⁻¹ :=
    marchenkoPasturMasterFun_bbpOutlier hγ.le hj
  have hsec_lim : Tendsto (fun n ↦ bbpSecularMatrix θ (V n) (W n) (lam n : ℂ)) atTop
      (nhds (Matrix.diagonal (fun k : Fin r ↦ (((θ k)⁻¹ - (θ j)⁻¹ : ℝ) : ℂ)))) := by
    have hdiag : Matrix.diagonal (fun k : Fin r ↦ (((θ k)⁻¹ + 1 : ℝ) : ℂ)) +
        (lamStar : ℂ) • ((marchenkoPasturStieltjes γ lamStar : ℂ) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) =
        Matrix.diagonal (fun k : Fin r ↦ (((θ k)⁻¹ - (θ j)⁻¹ : ℝ) : ℂ)) := by
      ext k l; by_cases hkl : k = l
      · subst hkl
        have hst : -(lamStar * marchenkoPasturStieltjes γ lamStar) = 1 + (θ j)⁻¹ := by
          rw [← neg_mul, ← marchenkoPasturMasterFun_def, hmaster]
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact_mod_cast (by linarith :
          (θ k)⁻¹ + 1 + lamStar * marchenkoPasturStieltjes γ lamStar = (θ k)⁻¹ - (θ j)⁻¹)
      · simp [hkl]
    simp_rw [bbpSecularMatrix_def]
    rw [← hdiag]
    exact tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto lamStar |>.comp hlam).smul hR1)
  have hna_pos : ∀ᶠ n in atTop, 0 < na n := by
    filter_upwards [hV, hlam_pos, hlam_gt, hu_norm, hu_eig] with n hVn hlp hlg hun hue
    have hu_ne : u n ≠ 0 := by intro h0; rw [h0, norm_zero] at hun; norm_num at hun
    obtain ⟨ha_ne, _, _, _⟩ :=
      eigenvector_alignment_identities hVn hθ_gt hθ_ne (hW n) hlp hlg hu_ne hue
    refine Real.sqrt_pos.mpr ?_
    have hne0 : ∃ k : Fin r, a n k ≠ 0 := by
      by_contra hall; push Not at hall; exact ha_ne (funext hall)
    obtain ⟨k₀, hk₀⟩ := hne0
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
      (Finset.single_le_sum (f := fun k ↦ ‖a n k‖ ^ 2)
        (fun k _ ↦ sq_nonneg (‖a n k‖)) (Finset.mem_univ k₀))
  have hb_sum : ∀ᶠ n in atTop, ∑ k : Fin r, ‖b n k‖ ^ 2 = 1 := by
    filter_upwards [hna_pos] with n hnp
    have hsq : na n ^ 2 = ∑ k : Fin r, ‖a n k‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnp), mul_pow, ← Finset.mul_sum, ← hsq]
    rw [inv_pow]; exact inv_mul_cancel₀ (sq_pos_of_pos hnp).ne'
  have hb_le : ∀ᶠ n in atTop, ∀ k : Fin r, ‖b n k‖ ≤ 1 := by
    filter_upwards [hb_sum] with n hsum k
    have hsq : ‖b n k‖ ^ 2 ≤ 1 :=
      hsum ▸ Finset.single_le_sum (f := fun m ↦ ‖b n m‖ ^ 2)
        (fun m _ ↦ sq_nonneg _) (Finset.mem_univ k)
    nlinarith [norm_nonneg (b n k)]
  have hb_off : ∀ k : Fin r, k ≠ j → Tendsto (fun n ↦ ‖b n k‖) atTop (nhds 0) := by
    intro k hkj
    set dk : ℝ := (θ k)⁻¹ - (θ j)⁻¹
    have hdk : dk ≠ 0 := sub_ne_zero.mpr fun heq ↦ hkj (hanti.injective (inv_injective heq))
    set D : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.diagonal (fun m : Fin r ↦ (((θ m)⁻¹ - (θ j)⁻¹ : ℝ) : ℂ))
    have herr : Tendsto (fun n ↦
        ∑ m : Fin r, ‖(D - bbpSecularMatrix θ (V n) (W n) (lam n : ℂ)) k m‖) atTop (nhds 0) := by
      have h0 : (∑ _m : Fin r, (0 : ℝ)) = 0 := by simp
      rw [← h0]; refine tendsto_finsetSum Finset.univ fun m _ ↦ ?_
      have hkm : Tendsto (fun n ↦ bbpSecularMatrix θ (V n) (W n) (lam n : ℂ) k m) atTop
          (nhds (D k m)) := (continuous_apply_apply k m).tendsto D |>.comp hsec_lim
      simpa [sub_self] using ((tendsto_const_nhds (x := D k m)).sub hkm).norm
    refine squeeze_zero_norm' (a := fun n ↦ |dk|⁻¹ *
        ∑ m : Fin r, ‖(D - bbpSecularMatrix θ (V n) (W n) (lam n : ℂ)) k m‖) ?_ ?_
    · filter_upwards [hV, hlam_pos, hlam_gt, hu_norm, hu_eig, hna_pos, hb_le] with
        n hVn hlp hlg hun hue hnp hble
      have hu_ne : u n ≠ 0 := by intro h0; rw [h0, norm_zero] at hun; norm_num at hun
      obtain ⟨_, _, hSec_a, _⟩ :=
        eigenvector_alignment_identities hVn hθ_gt hθ_ne (hW n) hlp hlg hu_ne hue
      have hSec_b : bbpSecularMatrix θ (V n) (W n) (lam n : ℂ) *ᵥ b n = 0 := by
        have hbeq : b n = (((na n)⁻¹ : ℝ) : ℂ) • a n := rfl
        rw [hbeq, Matrix.mulVec_smul, hSec_a, smul_zero]
      have hDb : (D *ᵥ b n) k = ((D - bbpSecularMatrix θ (V n) (W n) (lam n : ℂ)) *ᵥ b n) k := by
        rw [Matrix.sub_mulVec, Pi.sub_apply, hSec_b, Pi.zero_apply, sub_zero]
      have hdk_eq : (dk : ℂ) * b n k = (D *ᵥ b n) k := by simp [D, dk, Matrix.mulVec_diagonal]
      have hbound : |dk| * ‖b n k‖ ≤
          ∑ m : Fin r, ‖(D - bbpSecularMatrix θ (V n) (W n) (lam n : ℂ)) k m‖ := by
        calc |dk| * ‖b n k‖ = ‖(dk : ℂ) * b n k‖ := by
                rw [norm_mul (dk : ℂ) (b n k), Complex.norm_real, Real.norm_eq_abs]
          _ = ‖∑ m : Fin r, (D - bbpSecularMatrix θ (V n) (W n) (lam n : ℂ)) k m * b n m‖ := by
                rw [hdk_eq, hDb]; rfl
          _ ≤ ∑ m : Fin r, ‖(D - bbpSecularMatrix θ (V n) (W n) (lam n : ℂ)) k m * b n m‖ :=
                norm_sum_le _ _
          _ ≤ ∑ m : Fin r, ‖(D - bbpSecularMatrix θ (V n) (W n) (lam n : ℂ)) k m‖ := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hble m)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (le_inv_mul_iff₀ (abs_pos.mpr hdk)).mpr hbound
    · simpa using herr.const_mul |dk|⁻¹
  have hb_j : Tendsto (fun n ↦ ‖b n j‖ ^ 2) atTop (nhds 1) := by
    have hsum_other : Tendsto (fun n ↦ ∑ k ∈ Finset.univ.erase j, ‖b n k‖ ^ 2) atTop (nhds 0) := by
      have h0 : (∑ _k ∈ Finset.univ.erase j, (0 : ℝ)) = 0 := by simp
      rw [← h0]; refine tendsto_finsetSum _ fun k hk ↦ ?_
      simpa using (hb_off k (Finset.ne_of_mem_erase hk)).pow 2
    have hsub : Tendsto (fun n ↦ 1 - ∑ k ∈ Finset.univ.erase j, ‖b n k‖ ^ 2) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hsum_other
    refine hsub.congr' ?_
    filter_upwards [hb_sum] with n hsum
    have := Finset.add_sum_erase Finset.univ (fun k ↦ ‖b n k‖ ^ 2) (Finset.mem_univ j)
    linarith
  set L : ℝ := deriv (marchenkoPasturStieltjes γ) lamStar - lamStar⁻¹ ^ 2 * ((1 + θ j) / θ j)
  have hL_eq : L = (θ j * lamStar ^ 2 * deriv (marchenkoPasturStieltjes γ) lamStar - (1 + θ j)) /
      (θ j * lamStar ^ 2) := by
    dsimp only [L]; field_simp [hθj_pos.ne', hlamStar_pos.ne']
  have halign_pos : 0 < bbpAlignmentSq γ (θ j) := (bbpAlignmentSq_pos_iff hγ.le).mpr hj
  have halign_eq := bbpAlignmentSq_eq_of_deriv_marchenkoPasturStieltjes hγ.le hj
  have hdenom_pos :
      0 < θ j * lamStar ^ 2 * deriv (marchenkoPasturStieltjes γ) lamStar - (1 + θ j) := by
    by_contra hle; push Not at hle
    have hq_nonpos : (1 + θ j) / (θ j *
        (θ j * lamStar ^ 2 * deriv (marchenkoPasturStieltjes γ) lamStar - (1 + θ j))) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hθj_pos.le hle)
    rw [halign_eq] at hq_nonpos; linarith
  have hL_pos : 0 < L := by
    rw [hL_eq]; exact div_pos hdenom_pos (mul_pos hθj_pos (sq_pos_of_pos hlamStar_pos))
  have hinv_na : Tendsto (fun n ↦ (na n)⁻¹ ^ 2) atTop (nhds L) := by
    set R2 : ℕ → Matrix (Fin r) (Fin r) ℂ := fun n ↦
      (V n)ᴴ * (W n - (lam n : ℂ) • 1)⁻¹ * (W n - (lam n : ℂ) • 1)⁻¹ * V n
    set c2 : ℝ := deriv (marchenkoPasturStieltjes γ) lamStar
    have hq1 : Tendsto (fun n ↦ (star (b n) ⬝ᵥ (R2 n *ᵥ b n)).re) atTop (nhds c2) := by
      have hdiff : Tendsto (fun n ↦ (star (b n) ⬝ᵥ (R2 n *ᵥ b n)).re - c2) atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun n ↦ ∑ k : Fin r, ∑ m : Fin r,
            ‖(R2 n - (c2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) k m‖) ?_ ?_
        · filter_upwards [hb_sum, hb_le] with n hsum hble
          have hdiag :
              (star (b n) ⬝ᵥ (((c2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) *ᵥ b n)).re = c2 := by
            have hterm (k : Fin r) : (star (b n k) * ((c2 : ℂ) * b n k)).re = c2 * ‖b n k‖ ^ 2 := by
              rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
                ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
            simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.star_apply,
              Pi.smul_apply, smul_eq_mul, Complex.re_sum, hterm, ← Finset.mul_sum, hsum, mul_one]
          have hlhs : (star (b n) ⬝ᵥ (R2 n *ᵥ b n)).re - c2 =
              (star (b n) ⬝ᵥ ((R2 n - (c2 : ℂ) • 1) *ᵥ b n)).re := by
            rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hdiag]
          rw [hlhs, Real.norm_eq_abs]
          calc |(star (b n) ⬝ᵥ ((R2 n - (c2 : ℂ) • 1) *ᵥ b n)).re|
              ≤ ‖star (b n) ⬝ᵥ ((R2 n - (c2 : ℂ) • 1) *ᵥ b n)‖ := Complex.abs_re_le_norm _
            _ ≤ ∑ k : Fin r, ‖star (b n k) * ∑ m : Fin r, (R2 n - (c2 : ℂ) • 1) k m * b n m‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ k : Fin r, ∑ m : Fin r, ‖(R2 n - (c2 : ℂ) • 1) k m‖ := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [norm_mul, norm_star]
                  calc ‖b n k‖ * ‖∑ m : Fin r, (R2 n - (c2 : ℂ) • 1) k m * b n m‖
                      ≤ 1 * ∑ m : Fin r, ‖(R2 n - (c2 : ℂ) • 1) k m * b n m‖ :=
                        mul_le_mul (hble k) (norm_sum_le _ _) (norm_nonneg _) zero_le_one
                    _ ≤ ∑ m : Fin r, ‖(R2 n - (c2 : ℂ) • 1) k m‖ := by
                        rw [one_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
                        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hble m)
        · have h0 : (∑ _k : Fin r, ∑ _m : Fin r, (0 : ℝ)) = 0 := by simp
          rw [← h0]; refine tendsto_finsetSum _ fun k _ ↦ tendsto_finsetSum _ fun m _ ↦ ?_
          set c2I : Matrix (Fin r) (Fin r) ℂ := (c2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)
          have hkm : Tendsto (fun n ↦ R2 n k m) atTop (nhds (c2I k m)) :=
            (continuous_apply_apply k m).tendsto c2I |>.comp hR2
          simpa [c2I, sub_self] using (hkm.sub (tendsto_const_nhds (x := c2I k m))).norm
      simpa using hdiff.add_const c2
    have hq2 : Tendsto (fun n ↦ (lam n)⁻¹ ^ 2 * ∑ k : Fin r, (1 + θ k) / θ k * ‖b n k‖ ^ 2)
        atTop (nhds (lamStar⁻¹ ^ 2 * ((1 + θ j) / θ j))) := by
      have hsum_lim : Tendsto (fun n ↦ ∑ k : Fin r, (1 + θ k) / θ k * ‖b n k‖ ^ 2)
          atTop (nhds ((1 + θ j) / θ j)) := by
        have heq : (1 + θ j) / θ j =
            ∑ k : Fin r, if k = j then (1 + θ k) / θ k * 1 else (1 + θ k) / θ k * 0 := by simp
        rw [heq]; refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj; simpa using hb_j.const_mul ((1 + θ k) / θ k)
        · simp only [hkj, ite_false]
          simpa using (hb_off k hkj).pow 2 |>.const_mul ((1 + θ k) / θ k)
      exact ((hlam.inv₀ hlamStar_pos.ne').pow 2).mul hsum_lim
    refine (hq1.sub hq2).congr' ?_
    filter_upwards [hV, hlam_pos, hlam_gt, hu_norm, hu_eig, hna_pos] with
      n hVn hlp hlg hun hue hnp
    have hu_ne : u n ≠ 0 := by intro h0; rw [h0, norm_zero] at hun; norm_num at hun
    obtain ⟨_, _, _, hnorm⟩ :=
      eigenvector_alignment_identities hVn hθ_gt hθ_ne (hW n) hlp hlg hu_ne hue
    rw [hun, one_pow] at hnorm
    have hscale : (star (b n) ⬝ᵥ (R2 n *ᵥ b n)).re =
        (na n)⁻¹ ^ 2 * (star (a n) ⬝ᵥ (R2 n *ᵥ a n)).re := by
      have hbeq : b n = (((na n)⁻¹ : ℝ) : ℂ) • a n := rfl
      rw [hbeq, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
    have hsum_scale : ∑ k : Fin r, (1 + θ k) / θ k * ‖b n k‖ ^ 2 =
        (na n)⁻¹ ^ 2 * ∑ k : Fin r, (1 + θ k) / θ k * ‖a n k‖ ^ 2 := by
      simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnp), mul_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hscale, hsum_scale]; linear_combination -((na n)⁻¹ ^ 2) * hnorm
  have hformula : ∀ k : Fin r, ∀ᶠ n in atTop,
      ‖⟪u n, WithLp.toLp 2 (fun i ↦ V n i k)⟫_ℂ‖ ^ 2 =
        (((1 + θ k) / (lam n ^ 2 * θ k ^ 2)) * ‖b n k‖ ^ 2) / ((na n)⁻¹ ^ 2) := by
    intro k
    filter_upwards [hV, hlam_pos, hlam_gt, hu_norm, hu_eig, hna_pos] with
      n hVn hlp hlg hun hue hnp
    have hu_ne : u n ≠ 0 := by intro h0; rw [h0, norm_zero] at hun; norm_num at hun
    rw [norm_inner_sq_spike_eq_of_eigenvector hVn hθ_gt hθ_ne (hW n) hlp hlg hu_ne hue k]
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnp), mul_pow]
    have hne : (na n)⁻¹ ^ 2 ≠ 0 := (sq_pos_of_pos (inv_pos.mpr hnp)).ne'
    field_simp [hne]; rfl
  constructor
  · have hnum : Tendsto (fun n ↦ ((1 + θ j) / (lam n ^ 2 * θ j ^ 2)) * ‖b n j‖ ^ 2) atTop
        (nhds (((1 + θ j) / (lamStar ^ 2 * θ j ^ 2)) * 1)) :=
      (tendsto_const_nhds.div ((hlam.pow 2).mul tendsto_const_nhds)
        (mul_ne_zero (pow_ne_zero 2 hlamStar_pos.ne') (pow_ne_zero 2 hθj_pos.ne'))).mul hb_j
    have hq := hnum.div hinv_na hL_pos.ne'
    have hval : ((1 + θ j) / (lamStar ^ 2 * θ j ^ 2) * 1) / L = bbpAlignmentSq γ (θ j) := by
      rw [← halign_eq, hL_eq]; dsimp only [lamStar] at hlamStar_pos hdenom_pos ⊢
      field_simp [hθj_pos.ne', hlamStar_pos.ne', hdenom_pos.ne']
    rw [hval] at hq
    exact hq.congr' ((hformula j).mono fun _ h ↦ h.symm)
  · intro k hkj
    have hnum : Tendsto (fun n ↦ ((1 + θ k) / (lam n ^ 2 * θ k ^ 2)) * ‖b n k‖ ^ 2) atTop
        (nhds (((1 + θ k) / (lamStar ^ 2 * θ k ^ 2)) * 0)) :=
      (tendsto_const_nhds.div ((hlam.pow 2).mul tendsto_const_nhds)
        (mul_ne_zero (pow_ne_zero 2 hlamStar_pos.ne') (pow_ne_zero 2 (hθ_ne k)))).mul
          (by simpa using (hb_off k hkj).pow 2)
    have hq := hnum.div hinv_na hL_pos.ne'
    simp only [mul_zero, zero_div] at hq
    exact hq.congr' ((hformula k).mono fun _ h ↦ h.symm)

/-! ### Part 3: Algebraic MP Woodbury edge limit & subcritical/critical delocalization -/

/-- **Algebraic Marchenko–Pastur Woodbury edge limit**: for every `γ > 0` and `θ ≤ √γ`
(including the critical point `θ = √γ`), as `η → 0⁺`,
`η * Im (m_γ(a_+(γ) + i η) / (1 + θ (1 + (a_+(γ) + i η) m_γ(a_+(γ) + i η)))) → 0`. -/
theorem tendsto_mul_im_woodbury_marchenkoPastur {γ θ : ℝ} (hγ : 0 < γ) (hθ_le : θ ≤ Real.sqrt γ) :
    Tendsto (fun η : ℝ ↦
      let z : ℂ := (marchenkoPasturUpperEdge γ : ℂ) + (η : ℂ) * Complex.I
      let m : ℂ := MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z
      η * (m / (1 + (θ : ℂ) * (1 + z * m))).im)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set y : NNReal := ⟨γ, hγ.le⟩
  set ap : ℝ := marchenkoPasturUpperEdge γ
  have hap : ap = (1 + Real.sqrt γ) ^ 2 := marchenkoPasturUpperEdge_def γ
  have hap_pos : 0 < ap := marchenkoPasturUpperEdge_pos γ
  set z : ℝ → ℂ := fun η ↦ (ap : ℂ) + (η : ℂ) * Complex.I
  set m : ℝ → ℂ := fun η ↦ MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) (z η)
  set s : ℝ → ℂ := fun η ↦ 1 + z η * m η
  have hkey : ∀ η : ℝ, 0 < η →
      ((Real.sqrt γ : ℂ) * s η + 1) ^ 2 = -((η : ℂ) * Complex.I * s η) := by
    intro η hη
    have hz_not : z η ∉ ((↑) : ℝ → ℂ) '' (TauCeti.Probability.marchenkoPastur y).support := by
      rintro ⟨x, _, hx⟩
      have := congrArg Complex.im hx; simp [z] at this; exact hη.ne' this.symm
    have hq := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero (y := y)
      hz_not
    rw [← marchenkoPasturMeasure_eq_marchenkoPastur hγ.le] at hq
    have hsq_γ : ((Real.sqrt γ : ℂ)) ^ 2 = (γ : ℂ) := by exact_mod_cast Real.sq_sqrt hγ.le
    have hap_c : (ap : ℂ) = 1 + (γ : ℂ) + 2 * (Real.sqrt γ : ℂ) := by
      rw [hap]; push_cast; linear_combination hsq_γ
    have hqs : (γ : ℂ) * s η ^ 2 + (z η - 1 - (γ : ℂ)) * s η + 1 = 0 := by
      have hy_coe : ((y : ℝ) : ℂ) = (γ : ℂ) := rfl
      rw [hy_coe] at hq; dsimp only [s, m]; linear_combination z η * hq
    have hdiff : z η - 1 - (γ : ℂ) = 2 * (Real.sqrt γ : ℂ) + (η : ℂ) * Complex.I := by
      dsimp only [z]; rw [hap_c]; ring
    rw [hdiff] at hqs
    calc ((Real.sqrt γ : ℂ) * s η + 1) ^ 2
        = (Real.sqrt γ : ℂ) ^ 2 * s η ^ 2 + 2 * (Real.sqrt γ : ℂ) * s η + 1 := by ring
      _ = (γ : ℂ) * s η ^ 2 + 2 * (Real.sqrt γ : ℂ) * s η + 1 := by rw [hsq_γ]
      _ = -((η : ℂ) * Complex.I * s η) := by linear_combination hqs
  have hs_bnd : ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0), ‖s η‖ ≤ 2 / Real.sqrt γ + 1 / γ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      η hη0 hη1
    have hsq := congrArg norm (hkey η hη0)
    simp only [norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη0, Complex.norm_I, mul_one] at hsq
    have hsr_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hgam : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
    by_cases hsmall : Real.sqrt γ * ‖s η‖ ≤ 1
    · have h1 : ‖s η‖ ≤ 1 / Real.sqrt γ := (le_div_iff₀ hsr_pos).mpr (by linarith)
      have h2 : 1 / Real.sqrt γ ≤ 2 / Real.sqrt γ :=
        div_le_div_of_nonneg_right (by norm_num) hsr_pos.le
      have h3 : 0 ≤ 1 / γ := by positivity
      linarith
    · push Not at hsmall
      have htri : Real.sqrt γ * ‖s η‖ - 1 ≤ ‖(Real.sqrt γ : ℂ) * s η + 1‖ := by
        have h := norm_sub_norm_le ((Real.sqrt γ : ℂ) * s η) (-1)
        simpa [norm_mul, Complex.norm_real, abs_of_pos hsr_pos] using h
      have hle : (Real.sqrt γ * ‖s η‖ - 1) ^ 2 ≤ 1 * ‖s η‖ := by
        calc (Real.sqrt γ * ‖s η‖ - 1) ^ 2 ≤ ‖(Real.sqrt γ : ℂ) * s η + 1‖ ^ 2 :=
              pow_le_pow_left₀ (by linarith) htri 2
          _ = η * ‖s η‖ := hsq
          _ ≤ 1 * ‖s η‖ := mul_le_mul_of_nonneg_right hη1.le (norm_nonneg _)
      have hquad : Real.sqrt γ * (Real.sqrt γ * ‖s η‖ - (2 + 1 / Real.sqrt γ)) * ‖s η‖ ≤ 0 := by
        have hfac : Real.sqrt γ * (Real.sqrt γ * ‖s η‖ - (2 + 1 / Real.sqrt γ)) * ‖s η‖ =
            γ * ‖s η‖ ^ 2 - (2 * Real.sqrt γ + 1) * ‖s η‖ := by
          field_simp [hsr_pos.ne']; nlinarith [hgam]
        rw [hfac]; nlinarith [hgam]
      have hs_pos : 0 < ‖s η‖ := by nlinarith
      have hlin : Real.sqrt γ * ‖s η‖ ≤ 2 + 1 / Real.sqrt γ := by
        nlinarith [mul_pos hsr_pos hs_pos]
      calc ‖s η‖ ≤ (2 + 1 / Real.sqrt γ) / Real.sqrt γ := (le_div_iff₀ hsr_pos).mpr (by linarith)
        _ = 2 / Real.sqrt γ + 1 / γ := by field_simp [hsr_pos.ne', hγ.ne']; nlinarith [hgam]
  have hs_lim : Tendsto s (nhdsWithin 0 (Set.Ioi 0)) (nhds (-((Real.sqrt γ)⁻¹ : ℂ))) := by
    have hdiff : Tendsto (fun η ↦ ‖(Real.sqrt γ : ℂ) * s η + 1‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' (a := fun η ↦ η * (2 / Real.sqrt γ + 1 / γ)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hs_bnd] with η hη hb
        have hsq := congrArg norm (hkey η hη)
        simp only [norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hη, Complex.norm_I, mul_one] at hsq
        rw [Real.norm_of_nonneg (sq_nonneg _), hsq]
        exact mul_le_mul_of_nonneg_left hb hη.le
      · have hid : Tendsto (fun η : ℝ ↦ η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hid.mul_const (2 / Real.sqrt γ + 1 / γ)
    have hnorm0 : Tendsto (fun η ↦ ‖(Real.sqrt γ : ℂ) * s η + 1‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hdiff).congr fun η ↦
        Real.sqrt_sq (norm_nonneg _)
    have h0 : Tendsto (fun η ↦ (Real.sqrt γ : ℂ) * s η + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hsr_ne : (Real.sqrt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hγ).ne'
    have h1 := ((h0.sub_const 1).const_mul (Real.sqrt γ : ℂ)⁻¹)
    simp only [zero_sub, mul_neg, mul_one] at h1
    refine h1.congr fun η ↦ ?_; field_simp [hsr_ne]; ring
  have hz_lim : Tendsto z (nhdsWithin 0 (Set.Ioi 0)) (nhds (ap : ℂ)) := by
    have : Tendsto (fun η : ℝ ↦ (ap : ℂ) + (η : ℂ) * Complex.I)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ap : ℂ) + (0 : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.mono_left
        nhdsWithin_le_nhds).mul tendsto_const_nhds)
    simpa using this
  have hm_lim : Tendsto m (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-((Real.sqrt γ)⁻¹ : ℂ) - 1) / (ap : ℂ))) := by
    have hq := (hs_lim.sub_const 1).div hz_lim (Complex.ofReal_ne_zero.mpr hap_pos.ne')
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hz_ne : z η ≠ 0 := by
      intro h0
      have him : η = 0 := by simpa [z] using congrArg Complex.im h0
      exact hη.ne' him
    change (s η - 1) / z η = m η
    dsimp only [s]; field_simp [hz_ne]; ring
  rcases hθ_le.lt_or_eq with hlt | rfl
  · have hden_lim : Tendsto (fun η ↦ 1 + (θ : ℂ) * s η) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((1 - θ / Real.sqrt γ : ℝ) : ℂ))) := by
      have h := (tendsto_const_nhds (x := (1 : ℂ))).add (hs_lim.const_mul (θ : ℂ))
      convert h using 2; push_cast; ring
    have hden_ne : (((1 - θ / Real.sqrt γ : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr ((div_lt_one (Real.sqrt_pos.mpr hγ)).mpr hlt)).ne'
    have hquot := (Complex.continuous_im.tendsto _).comp (hm_lim.div hden_lim hden_ne)
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hquot
  · have hs_pos_ev : ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0), (2 * Real.sqrt γ)⁻¹ ≤ ‖s η‖ := by
      have hnorm_lim : Tendsto (fun η ↦ ‖s η‖) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.sqrt γ)⁻¹) := by
        simpa [norm_neg, norm_inv, Complex.norm_real, abs_of_pos (Real.sqrt_pos.mpr hγ)] using
          hs_lim.norm
      have hlt_inv : (2 * Real.sqrt γ)⁻¹ < (Real.sqrt γ)⁻¹ :=
        inv_strictAnti₀ (Real.sqrt_pos.mpr hγ) (by linarith [Real.sqrt_pos.mpr hγ])
      exact hnorm_lim.eventually (le_mem_nhds hlt_inv)
    set C : ℝ := ‖(-((Real.sqrt γ)⁻¹ : ℂ) - 1) / (ap : ℂ)‖ + 1
    have hC : ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0), ‖m η‖ ≤ C :=
      hm_lim.norm.eventually (ge_mem_nhds (by dsimp only [C]; linarith))
    refine squeeze_zero_norm' (a := fun η ↦ Real.sqrt (2 * Real.sqrt γ) * max C 0 * Real.sqrt η)
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hs_pos_ev, hC] with η hη hsp hmC
      have hsq := congrArg norm (hkey η hη)
      simp only [norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hη, Complex.norm_I, mul_one] at hsq
      have hden_eq : ‖1 + (Real.sqrt γ : ℂ) * s η‖ = Real.sqrt (η * ‖s η‖) := by
        rw [add_comm, ← Real.sqrt_sq (norm_nonneg _), hsq]
      have hden_ge : Real.sqrt (η * (2 * Real.sqrt γ)⁻¹) ≤ ‖1 + (Real.sqrt γ : ℂ) * s η‖ := by
        rw [hden_eq]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsp hη.le)
      have hden_pos : 0 < Real.sqrt (η * (2 * Real.sqrt γ)⁻¹) :=
        Real.sqrt_pos.mpr (mul_pos hη (inv_pos.mpr (by positivity)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη]
      calc η * |(m η / (1 + (Real.sqrt γ : ℂ) * s η)).im|
          ≤ η * ‖m η / (1 + (Real.sqrt γ : ℂ) * s η)‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hη.le
        _ = η * (‖m η‖ / ‖1 + (Real.sqrt γ : ℂ) * s η‖) := by rw [norm_div]
        _ ≤ η * (max C 0 / Real.sqrt (η * (2 * Real.sqrt γ)⁻¹)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (le_max_right C 0) (hmC.trans (le_max_left C 0)) hden_pos hden_ge) hη.le
        _ = Real.sqrt (2 * Real.sqrt γ) * max C 0 * Real.sqrt η := by
            rw [Real.sqrt_mul hη.le, Real.sqrt_inv]
            have hsr_η : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
            have hsr_g : Real.sqrt (2 * Real.sqrt γ) ≠ 0 :=
              (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hsr_η, hsr_g]
            rw [Real.sq_sqrt hη.le]; ring
    · simpa using (Real.continuous_sqrt.tendsto 0 |>.mono_left nhdsWithin_le_nhds).const_mul
        (Real.sqrt (2 * Real.sqrt γ) * max C 0)

/-- **Subcritical and critical eigenvector delocalization**: if `λ_n → a_+(γ)`,
`V_nᴴ (W_n - (a_+(γ) + i / (m + 1)) I)⁻¹ V_n → m_γ(a_+(γ) + i / (m + 1)) • 1` for all `m : ℕ`,
and `-1 < θ k ≤ √γ`, then `‖⟪u_n, v_k(n)⟫‖² → 0` for any unit eigenvector sequence `u_n` of
`Q_n` with eigenvalue `λ_n`. -/
theorem tendsto_norm_inner_sq_subcritical_zero
    {γ : ℝ} (hγ : 0 < γ) {θ : Fin r → ℝ} (hθ_gt : ∀ j, -1 < θ j)
    (pDim : ℕ → ℕ) (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (W : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) (hW : ∀ n, (W n).IsHermitian)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    {k : Fin r} (hk : θ k ≤ Real.sqrt γ)
    (lam : ℕ → ℝ) (hlam : Tendsto lam atTop (nhds (marchenkoPasturUpperEdge γ)))
    (hR_edge : ∀ m : ℕ,
      let z : ℂ := (marchenkoPasturUpperEdge γ : ℂ) + ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
      Tendsto (fun n ↦ (V n)ᴴ * (W n - z • 1)⁻¹ * V n) atTop
        (nhds ((MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z) •
          (1 : Matrix (Fin r) (Fin r) ℂ))))
    (u : ∀ n, EuclideanSpace ℂ (Fin (pDim n)))
    (hu_norm : ∀ᶠ n in atTop, ‖u n‖ = 1)
    (hu_eig : ∀ᶠ n in atTop, (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
      CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n))) *ᵥ (u n).ofLp =
        (lam n : ℂ) • (u n).ofLp) :
    Tendsto (fun n ↦ ‖⟪u n, WithLp.toLp 2 (fun i ↦ V n i k)⟫_ℂ‖ ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set ap := marchenkoPasturUpperEdge γ
  have hinv_nat : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun m ↦ inv_pos.mpr (by positivity))
  obtain ⟨m, hm⟩ := ((tendsto_mul_im_woodbury_marchenkoPastur hγ hk).comp hinv_nat |>.eventually
    (gt_mem_nhds (half_pos hε))).exists
  set η : ℝ := ((m : ℝ) + 1)⁻¹
  have hη : 0 < η := inv_pos.mpr (by positivity)
  set z : ℂ := (ap : ℂ) + (η : ℂ) * Complex.I
  have hz_im : z.im = η := by simp [z]
  set mz : ℂ := MeasureTheory.resolventTransform (marchenkoPasturMeasure γ) z
  set Ainv : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.diagonal (fun j ↦ ((Real.sqrt (1 + θ j))⁻¹ : ℂ))
  set Dr : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ))
  set Dlim : Matrix (Fin r) (Fin r) ℂ := 1 + z • (Dr * (mz • (1 : Matrix (Fin r) (Fin r) ℂ)))
  have hzm_im : 0 < (z * mz).im := by
    have h := TauCeti.Probability.im_mul_resolventTransform_marchenkoPastur_pos
      (y := ⟨γ, hγ.le⟩) (z := z) (by rw [hz_im]; exact hη)
    rwa [← marchenkoPasturMeasure_eq_marchenkoPastur hγ.le] at h
  have hDlim_diag : Dlim = Matrix.diagonal (fun j : Fin r ↦
      (1 + (θ j : ℂ) * (1 + z * mz)) / ((1 + θ j : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij
      have h1 : (1 : ℂ) + (θ i : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith [hθ_gt i] : (0 : ℝ) < 1 + θ i).ne'
      simp only [Dlim, Dr, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, smul_eq_mul, mul_one]
      push_cast; field_simp [h1]; ring
    · simp [Dlim, Dr, hij]
  have hden_ne (j : Fin r) : 1 + (θ j : ℂ) * (1 + z * mz) ≠ 0 := by
    by_cases hθ0 : θ j = 0
    · simp [hθ0]
    · intro h0; have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul,
        Complex.zero_im] at him
      exact (mul_ne_zero hθ0 hzm_im.ne') him
  have hDlim_det : Dlim.det ≠ 0 := by
    rw [hDlim_diag, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero (hden_ne j)
      (Complex.ofReal_ne_zero.mpr (by linarith [hθ_gt j] : (0 : ℝ) < 1 + θ j).ne')
  have hQ_lim : Tendsto (fun n ↦ (V n)ᴴ *
      ((CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
        CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) - z • 1)⁻¹) * V n)
      atTop (nhds (Ainv * (mz • 1) * Dlim⁻¹ * Ainv)) := by
    have hD_lim : Tendsto (fun n ↦ 1 + z • (Dr * ((V n)ᴴ * (W n - z • 1)⁻¹ * V n)))
        atTop (nhds Dlim) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul (hR_edge m)).const_smul z)
    have hD_inv : Tendsto (fun n ↦ (1 + z • (Dr * ((V n)ᴴ * (W n - z • 1)⁻¹ * V n)))⁻¹)
        atTop (nhds Dlim⁻¹) := ((continuousAt_id.matrix_inv hDlim_det).tendsto).comp hD_lim
    refine (((tendsto_const_nhds.mul (hR_edge m)).mul hD_inv).mul tendsto_const_nhds).congr' ?_
    filter_upwards [hV] with n hVn
    exact (woodbury_spiked_resolvent hVn hθ_gt (hW n) (by rw [hz_im]; exact hη.ne')).symm
  have hkk_val : (Ainv * (mz • 1) * Dlim⁻¹ * Ainv) k k = mz / (1 + (θ k : ℂ) * (1 + z * mz)) := by
    have hDinv : Dlim⁻¹ = Matrix.diagonal (fun j : Fin r ↦
        ((1 + θ j : ℝ) : ℂ) / (1 + (θ j : ℂ) * (1 + z * mz))) := by
      refine Matrix.inv_eq_right_inv ?_; rw [hDlim_diag, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have h1 : ((1 + θ i : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith [hθ_gt i] : (0 : ℝ) < 1 + θ i).ne'
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; field_simp [h1, hden_ne i]
      · simp [hij]
    rw [hDinv]
    have h1 : ((1 + θ k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [hθ_gt k] : (0 : ℝ) < 1 + θ k).ne'
    have hsq : ((Real.sqrt (1 + θ k) : ℂ)) ^ 2 = ((1 + θ k : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by linarith [hθ_gt k] : 0 ≤ 1 + θ k)
    have hsr : (Real.sqrt (1 + θ k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [hθ_gt k])).ne'
    simp only [Ainv, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    field_simp [hsr, h1]; rw [hsq]; ring
  have hkk_im : Tendsto (fun n ↦
      (((V n)ᴴ * ((CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
        CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) - z • 1)⁻¹) * V n) k k).im)
      atTop (nhds (mz / (1 + (θ k : ℂ) * (1 + z * mz))).im) := by
    rw [← hkk_val]
    exact (Complex.continuous_im.tendsto _).comp
      (((continuous_apply_apply k k).tendsto _).comp hQ_lim)
  have hfac : Tendsto (fun n ↦ ((lam n - ap) ^ 2 + η ^ 2) / η) atTop (nhds η) := by
    have h := (((hlam.sub_const ap).pow 2).add_const (η ^ 2)).div_const η
    have hval : ((ap - ap) ^ 2 + η ^ 2) / η = η := by
      rw [sub_self, zero_pow two_ne_zero, zero_add, sq, mul_div_cancel_right₀ _ hη.ne']
    rwa [hval] at h
  filter_upwards [(hfac.mul hkk_im).eventually (gt_mem_nhds (hm.trans (half_lt_self hε))),
    hu_norm, hu_eig] with n hprod hun hue
  set vk : EuclideanSpace ℂ (Fin (pDim n)) := WithLp.toLp 2 (fun i ↦ V n i k)
  have hspec := norm_inner_sq_mul_le_im_resolvent
    (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) (hW n))
    (E := ap) hη hun hue vk
  have hentry : star vk.ofLp ⬝ᵥ
      ((CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
        CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) - z • 1)⁻¹ *ᵥ vk.ofLp) =
      ((V n)ᴴ * ((CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
        CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) - z • 1)⁻¹) * V n) k k := by
    simp only [vk, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hentry] at hspec
  have hbound : ‖⟪u n, vk⟫_ℂ‖ ^ 2 ≤ (((lam n - ap) ^ 2 + η ^ 2) / η) *
      (((V n)ᴴ * ((CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) * W n *
        CFC.sqrt (Matrix.multiSpikedCovariance 1 θ (V n)) - z • 1)⁻¹) * V n) k k).im := by
    have hpos_f : 0 < η / ((lam n - ap) ^ 2 + η ^ 2) := div_pos hη (by positivity)
    have := mul_le_mul_of_nonneg_left hspec (inv_nonneg.mpr hpos_f.le)
    rw [inv_div] at this
    calc ‖⟪u n, vk⟫_ℂ‖ ^ 2
        = ((lam n - ap) ^ 2 + η ^ 2) / η *
            (‖⟪u n, vk⟫_ℂ‖ ^ 2 * (η / ((lam n - ap) ^ 2 + η ^ 2))) := by
            field_simp [hη.ne', (by positivity : (lam n - ap) ^ 2 + η ^ 2 ≠ 0)]
      _ ≤ _ := this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  exact hbound.trans_lt hprod

end ProbabilityTheory
