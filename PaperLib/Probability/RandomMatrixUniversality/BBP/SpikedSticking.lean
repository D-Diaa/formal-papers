module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceResolvent
public import PaperLib.Probability.RandomMatrixUniversality.BBP.MarchenkoPasturStieltjes
public import PaperLib.Probability.RandomMatrixUniversality.PainleveTracyWidom
public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedSecularCore
public import PaperLib.Probability.SpikedSampleCovariance.PhaseTransition

/-!
# Subcritical Tracy--Widom Sticking for Spiked Sample Covariance Matrices

This module proves deterministic spectral sticking bounds and upgrades unspiked soft-edge
Tracy--Widom convergence of `X Xᴴ` to subcritical finite-rank spiked sample covariance matrices
`Q = Σ^{1/2} X Xᴴ Σ^{1/2}` (`Σ = I_p + V diag(θ) Vᴴ`, `Vᴴ V = I_r`, `StrictAnti θ`,
`-1 < θ j`, `θ 0 < √γ`, including negative spikes `-1 < θ j < 0`).

## Main results

1. **Deterministic Lower Bound** (`eigenvalues₀_zero_div_le_anisotropicSampleCov`,
   `one_sub_two_mul_le_eigenvalues₀_zero_anisotropicSampleCov`): Rayleigh-quotient lower bound
   using `w = Σ^{-1/2} u₁`, handling negative spikes `-1 < θ j < 0`.
2. **Deterministic Upper Bound** (`eigenvalues₀_anisotropicSampleCov_le_posSpikes`,
   `eigenvalues₀_lt_anisotropicSampleCov_of_posDef_posSecular`,
   `posDef_of_diag_add_small_entries`): Loewner monotonicity dropping non-positive spikes plus
   the positive-spike BBP secular criterion from `SpikedSecularCore`.
3. **Deterministic Real-to-UHP Resolvent Bridge** (`norm_bilinear_resolvent_sub_uhp_le`):
   spectral bound for `⟪v, ((W - E I)⁻¹ - (W - (E + i η₀) I)⁻¹) u⟫`.
4. **Subcritical Sticking Upgrade** (`tendsto_spiked_bbpRescaled_of_unspiked`):
   upgrades unspiked soft-edge CDF convergence to spiked soft-edge CDF convergence under
   abstract high-probability edge rigidity, count, delocalization, and isotropic local law.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Deterministic lower bound via `Σ^{-1/2} u₁` Rayleigh quotient -/

section DeterministicLowerBound

private lemma inner_toEuclideanLin_eq_dotProduct {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ)
    (u v : EuclideanSpace ℂ (Fin p)) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℂ = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

private lemma norm_sq_eq_re_star_dotProduct {p : ℕ} (u : EuclideanSpace ℂ (Fin p)) :
    ‖u‖ ^ 2 = (star u.ofLp ⬝ᵥ u.ofLp).re := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  have hre := congrArg Complex.re h
  simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using hre.symm

private lemma re_inner_toEuclideanLin_le_eigenvalues₀_zero {p : ℕ} (hp : 0 < p)
    {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) (w : EuclideanSpace ℂ (Fin p)) :
    (⟪w, Matrix.toEuclideanLin A w⟫_ℂ).re ≤
      hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ * ‖w‖ ^ 2 := by
  set b := hA.eigenvectorBasis
  set lam0 := hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩
  have hle (k : Fin p) : hA.eigenvalues k ≤ lam0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    have hk : hA.eigenvalues k = hA.eigenvalues₀ (e.symm k) := by
      rw [← hA.eigenvalues_apply_equivOfCardEq (e.symm k), e.apply_symm_apply]
    rw [hk]
    exact hA.eigenvalues₀_antitone
      (show (⟨0, by rw [Fintype.card_fin]; exact hp⟩ : Fin (Fintype.card (Fin p))) ≤
        e.symm k from Nat.zero_le _)
  have hexp : Matrix.toEuclideanLin A w =
      ∑ k : Fin p, ((hA.eigenvalues k : ℂ) * ⟪b k, w⟫_ℂ) • b k := by
    conv_lhs => rw [← b.sum_repr' w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hA.toEuclideanLin_eigenvectorBasis k, smul_smul, mul_comm]; rfl
  have hinner : (⟪w, Matrix.toEuclideanLin A w⟫_ℂ).re =
      ∑ k : Fin p, hA.eigenvalues k * ‖⟪b k, w⟫_ℂ‖ ^ 2 := by
    rw [hexp, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, mul_assoc]
    have hconj : ⟪b k, w⟫_ℂ * ⟪w, b k⟫_ℂ = ((‖⟪b k, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (b k) w, RCLike.conj_mul, RCLike.norm_conj]; simp
    rw [hconj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hinner, ← b.sum_sq_norm_inner_right w, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle k) (sq_nonneg _)

/-- **Deterministic Rayleigh-quotient lower bound** for spiked sample covariance matrices
`Q = Σ^{1/2} X Xᴴ Σ^{1/2}` (valid for all `θ j > -1`, including negative spikes):
evaluating the Rayleigh quotient of `Q` at `w = Σ^{-1/2} u₁` (where `u₁` is the canonical unit
top eigenvector of `X Xᴴ`) yields
`λ₁(X Xᴴ) / (1 + ∑ j, ((1 + θ j)⁻¹ - 1) * ‖⟪u₁, v_j⟫‖²) ≤ λ₁(Q)`. -/
theorem eigenvalues₀_zero_div_le_anisotropicSampleCov {p n r : ℕ} (hp : 0 < p)
    {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) {θ : Fin r → ℝ}
    (hθ : ∀ j, -1 < θ j) (X : Matrix (Fin p) (Fin n) ℂ) :
    let hW := Matrix.isHermitian_mul_conjTranspose_self X
    let hQ := Matrix.isHermitian_anisotropicSampleCov (Matrix.multiSpikedCovariance 1 θ V) X
    let u₁ : EuclideanSpace ℂ (Fin p) :=
      hW.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩)
    hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ /
        (1 + ∑ j : Fin r,
          ((1 + θ j)⁻¹ - 1) * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2) ≤
      hQ.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
  intro hW hQ u₁
  set S := Matrix.multiSpikedCovariance 1 θ V
  set R := Matrix.multiSpikedSqrt θ V
  set Rinv := Matrix.multiSpikedInvSqrt θ V
  set w : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (Rinv *ᵥ u₁.ofLp)
  have hu₁_norm : ‖u₁‖ = 1 := hW.eigenvectorBasis.orthonormal.1 _
  have hS_sqrt : CFC.sqrt S = R := Matrix.cfc_sqrt_multiSpikedCovariance hV hθ
  have hR_mul_Rinv : R * Rinv = 1 := Matrix.multiSpikedSqrt_mul_invSqrt hV hθ
  have hR_H : Rᴴ = R := Matrix.multiSpikedSqrt_conjTranspose θ V
  have hRinv_H : Rinvᴴ = Rinv := Matrix.multiSpikedInvSqrt_conjTranspose θ V
  have hRinv_sq : Rinv * Rinv = S⁻¹ := by
    dsimp only [Rinv, S]
    rw [← Matrix.inv_multiSpikedSqrt hV hθ, ← Matrix.mul_inv_rev,
      Matrix.multiSpikedSqrt_mul_self hV fun j ↦ (hθ j).le]
  have hRw : R *ᵥ w.ofLp = u₁.ofLp := by
    change R *ᵥ (Rinv *ᵥ u₁.ofLp) = u₁.ofLp
    rw [Matrix.mulVec_mulVec, hR_mul_Rinv, Matrix.one_mulVec]
  have hQ_quad : (⟪w, Matrix.toEuclideanLin (S.anisotropicSampleCov X) w⟫_ℂ).re =
      hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
    rw [inner_toEuclideanLin_eq_dotProduct, Matrix.anisotropicSampleCov_def, hS_sqrt]
    have hmul : R * X * Xᴴ * R = R * (X * Xᴴ) * R := by simp only [Matrix.mul_assoc]
    rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRw,
      Matrix.dotProduct_mulVec]
    have hstar : star w.ofLp ᵥ* R = star (R *ᵥ w.ofLp) := by
      rw [Matrix.star_mulVec R w.ofLp, hR_H]
    rw [hstar, hRw]
    set k₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
      ⟨0, by rw [Fintype.card_fin]; exact hp⟩
    have heig_vec : (X * Xᴴ) *ᵥ u₁.ofLp =
        ((hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ : ℝ) : ℂ) •
          u₁.ofLp := by
      have hmv := hW.mulVec_eigenvectorBasis k₀
      have hev : hW.eigenvalues k₀ =
          hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ :=
        hW.eigenvalues_apply_equivOfCardEq _
      simpa [u₁, hev, Complex.real_smul] using hmv
    rw [heig_vec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← norm_sq_eq_re_star_dotProduct, hu₁_norm,
      one_pow, mul_one]
  have hw_norm_sq : ‖w‖ ^ 2 = 1 + ∑ j : Fin r,
      ((1 + θ j)⁻¹ - 1) * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2 := by
    rw [norm_sq_eq_re_star_dotProduct]
    have h1 : star w.ofLp ⬝ᵥ w.ofLp = star u₁.ofLp ⬝ᵥ (S⁻¹ *ᵥ u₁.ofLp) := by
      change star (Rinv *ᵥ u₁.ofLp) ⬝ᵥ (Rinv *ᵥ u₁.ofLp) = _
      rw [Matrix.star_mulVec, hRinv_H, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, hRinv_sq]
    rw [h1, Matrix.inv_multiSpikedCovariance hV hθ, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, Complex.sub_re, ← norm_sq_eq_re_star_dotProduct, hu₁_norm, one_pow]
    set Dθ := Matrix.diagonal (fun j : Fin r ↦ ((θ j / (1 + θ j) : ℝ) : ℂ))
    have h2 : (star u₁.ofLp ⬝ᵥ ((V * Dθ * Vᴴ) *ᵥ u₁.ofLp)).re =
        ∑ j : Fin r, (θ j / (1 + θ j)) *
          ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2 := by
      have hsy : star (Vᴴ *ᵥ u₁.ofLp) = star u₁.ofLp ᵥ* V := by
        ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      have hdot : star u₁.ofLp ⬝ᵥ ((V * Dθ * Vᴴ) *ᵥ u₁.ofLp) =
          star (Vᴴ *ᵥ u₁.ofLp) ⬝ᵥ (Dθ *ᵥ (Vᴴ *ᵥ u₁.ofLp)) := by
        rw [hsy, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hdot, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Dθ, Matrix.mulVec_diagonal, Pi.star_apply]
      rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      congr 2
      rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [h2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : (1 + θ j : ℝ) ≠ 0 := (by linarith [hθ j] : (0 : ℝ) < 1 + θ j).ne'
    have hcoeff : -(θ j / (1 + θ j)) = (1 + θ j)⁻¹ - 1 := by field_simp [hpos]; ring
    rw [← neg_mul, hcoeff]
  have hw_pos : 0 < ‖w‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun hw0 ↦ ?_)
    have hu0 : u₁.ofLp = 0 := by rw [← hRw, hw0]; simp
    have : ‖u₁‖ = 0 := by rw [show u₁ = 0 from WithLp.ofLp_injective 2 hu0, norm_zero]
    linarith
  have hray := re_inner_toEuclideanLin_le_eigenvalues₀_zero hp hQ w
  rw [hQ_quad] at hray; rw [← hw_norm_sq, div_le_iff₀ hw_pos]; exact hray

/-- **Linearized deterministic lower bound**: if
`∑ j, |(1 + θ j)⁻¹ - 1| * ‖⟪u₁, v_j⟫‖² ≤ δ < 1 / 2`, then
`(1 - 2 * δ) * λ₁(X Xᴴ) ≤ λ₁(Σ^{1/2} X Xᴴ Σ^{1/2})`. -/
theorem one_sub_two_mul_le_eigenvalues₀_zero_anisotropicSampleCov {p n r : ℕ} (hp : 0 < p)
    {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) {θ : Fin r → ℝ}
    (hθ : ∀ j, -1 < θ j) (X : Matrix (Fin p) (Fin n) ℂ) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hdeloc :
      let hW := Matrix.isHermitian_mul_conjTranspose_self X
      let u₁ : EuclideanSpace ℂ (Fin p) :=
        hW.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩)
      ∑ j : Fin r,
        |(1 + θ j)⁻¹ - 1| * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2 ≤ δ) :
    (1 - 2 * δ) *
        (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤
      (Matrix.isHermitian_anisotropicSampleCov
        (Matrix.multiSpikedCovariance 1 θ V) X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
  set hW := Matrix.isHermitian_mul_conjTranspose_self X
  set u₁ : EuclideanSpace ℂ (Fin p) :=
    hW.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
      ⟨0, by rw [Fintype.card_fin]; exact hp⟩)
  set sumT : ℝ := ∑ j : Fin r,
    ((1 + θ j)⁻¹ - 1) * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2
  have hsum_abs : |sumT| ≤ δ := by
    calc |sumT|
        ≤ ∑ j : Fin r,
            |((1 + θ j)⁻¹ - 1) * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin r,
            |(1 + θ j)⁻¹ - 1| * ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖⟪u₁, WithLp.toLp 2 (fun i ↦ V i j)⟫_ℂ‖)]
      _ ≤ δ := hdeloc
  have hδ_nn : 0 ≤ δ := (abs_nonneg sumT).trans hsum_abs
  have hdenom_pos : 0 < 1 + sumT := by linarith [(abs_le.mp hsum_abs).1]
  have hdenom_le : 1 + sumT ≤ 1 + δ := by linarith [(abs_le.mp hsum_abs).2]
  have hW_psd : (X * Xᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  have hlam_nn : 0 ≤ hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ :=
    hW_psd.eigenvalues₀_nonneg _
  refine le_trans ?_ (eigenvalues₀_zero_div_le_anisotropicSampleCov hp hV hθ X)
  rw [le_div_iff₀ hdenom_pos]
  have hfac : (1 - 2 * δ) * (1 + sumT) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hdenom_le (by linarith : 0 ≤ 1 - 2 * δ)]
  nlinarith

end DeterministicLowerBound

/-! ### Part 2: Deterministic upper bound (dropping negative spikes + secular criterion) -/

section DeterministicUpperBound

/-- **Dropping non-positive spikes** (`θ⁺ j = max (θ j) 0`) cannot decrease any eigenvalue
of `(multiSpikedCovariance 1 θ V).anisotropicSampleCov X`. -/
theorem eigenvalues₀_anisotropicSampleCov_le_posSpikes {p n r : ℕ}
    {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) {θ : Fin r → ℝ}
    (hθ : ∀ j, -1 < θ j) (X : Matrix (Fin p) (Fin n) ℂ) (k : Fin (Fintype.card (Fin p))) :
    (Matrix.isHermitian_anisotropicSampleCov
        (Matrix.multiSpikedCovariance 1 θ V) X).eigenvalues₀ k ≤
      (Matrix.isHermitian_anisotropicSampleCov
        (Matrix.multiSpikedCovariance 1 (fun j ↦ max (θ j) 0) V) X).eigenvalues₀ k := by
  set S₁ := Matrix.multiSpikedCovariance 1 θ V
  set S₂ := Matrix.multiSpikedCovariance 1 (fun j ↦ max (θ j) 0) V
  have hS₁ : S₁.PosSemidef := (Matrix.posDef_multiSpikedCovariance hV hθ).posSemidef
  have hS₂ : S₂.PosSemidef :=
    (Matrix.posDef_multiSpikedCovariance hV
      fun j ↦ by linarith [le_max_right (θ j) 0]).posSemidef
  have hW : (X * Xᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  have hsub : (S₂ - S₁).PosSemidef := by
    have heq : S₂ - S₁ =
        V * Matrix.diagonal (fun j ↦ ((max (θ j) 0 - θ j : ℝ) : ℂ)) * Vᴴ := by
      dsimp only [S₂, S₁]
      rw [Matrix.multiSpikedCovariance_def, Matrix.multiSpikedCovariance_def,
        add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases h : i = j
      · subst h; simp [Complex.ofReal_sub]
      · simp [h]
    rw [heq]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ V
    rw [Matrix.posSemidef_diagonal_iff]
    intro j
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (le_max_left (θ j) 0))
  have hmono := Matrix.eigenvalues₀_sqrt_mul_mul_sqrt_mono hS₁ hS₂ hW hsub k
  have hEq (S : Matrix (Fin p) (Fin p) ℂ) :
      (Matrix.isHermitian_anisotropicSampleCov S X).eigenvalues₀ k =
        (Matrix.isHermitian_sqrt_mul_mul_sqrt S hW.isHermitian).eigenvalues₀ k :=
    congrFun (Matrix.IsHermitian.bbp_eigs0_eq_of_charpoly_eq _ _
      (by rw [Matrix.anisotropicSampleCov_def]; simp only [Matrix.mul_assoc])) k
  rw [hEq S₁, hEq S₂]
  exact hmono

/-- **Positive-spike Sylvester / Schur-complement upper bound**: given `Vᴴ * V = 1`,
`∀ j, -1 < θ j`, `0 < E` strictly exceeding all eigenvalues of `X * Xᴴ`, if the compressed
positive-spike BBP secular matrix `bbpSecularMatrix θ_pos V_pos (X * Xᴴ) E` is positive definite,
then every eigenvalue of `(multiSpikedCovariance 1 θ V).anisotropicSampleCov X` is strictly less
than `E`. Works uniformly even when no spike is positive (`#{j | 0 < θ j} = 0`). -/
theorem eigenvalues₀_lt_anisotropicSampleCov_of_posDef_posSecular {p n r : ℕ}
    {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) {θ : Fin r → ℝ}
    (hθ : ∀ j, -1 < θ j) (X : Matrix (Fin p) (Fin n) ℂ) {E : ℝ} (hE_pos : 0 < E)
    (hE_gt : ∀ i : Fin p, (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues i < E)
    (hSec_pd :
      let P_pos : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ 0 < θ j)
      let e : Fin P_pos.card ≃ P_pos := (Fintype.equivFinOfCardEq (Fintype.card_coe P_pos)).symm
      let θ_pos : Fin P_pos.card → ℝ := fun a ↦ θ (e a).val
      let V_pos : Matrix (Fin p) (Fin P_pos.card) ℂ := Matrix.of fun i a ↦ V i (e a).val
      (bbpSecularMatrix θ_pos V_pos (X * Xᴴ) (E : ℂ)).PosDef)
    (k : Fin (Fintype.card (Fin p))) :
    (Matrix.isHermitian_anisotropicSampleCov
      (Matrix.multiSpikedCovariance 1 θ V) X).eigenvalues₀ k < E := by
  set P_pos : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ 0 < θ j)
  set e : Fin P_pos.card ≃ P_pos := (Fintype.equivFinOfCardEq (Fintype.card_coe P_pos)).symm
  set θ_pos : Fin P_pos.card → ℝ := fun a ↦ θ (e a).val
  set V_pos : Matrix (Fin p) (Fin P_pos.card) ℂ := Matrix.of fun i a ↦ V i (e a).val
  have hV_pos : V_posᴴ * V_pos = 1 := by
    ext a b
    have hmul : (V_posᴴ * V_pos) a b = (Vᴴ * V) (e a).val (e b).val := by
      simp [V_pos, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hmul, hV]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (e a).val ≠ (e b).val := fun h ↦ hab (e.injective (Subtype.ext h))
      simp [hab, hne]
  have hθ_pos : ∀ a : Fin P_pos.card, 0 < θ_pos a := fun a ↦
    (Finset.mem_filter.mp (e a).property).2
  have hS_eq : Matrix.multiSpikedCovariance 1 (fun j ↦ max (θ j) 0) V =
      Matrix.multiSpikedCovariance 1 θ_pos V_pos := by
    rw [Matrix.multiSpikedCovariance_def, Matrix.multiSpikedCovariance_def]
    congr 1; ext i₁ i₂
    have hlhs : (V * Matrix.diagonal (fun k ↦ ((max (θ k) 0 : ℝ) : ℂ)) * Vᴴ) i₁ i₂ =
        ∑ j : Fin r, V i₁ j * ((max (θ j) 0 : ℝ) : ℂ) * star (V i₂ j) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hrhs : (V_pos * Matrix.diagonal (fun k ↦ ((θ_pos k : ℝ) : ℂ)) * V_posᴴ) i₁ i₂ =
        ∑ a : Fin P_pos.card, V_pos i₁ a * ((θ_pos a : ℝ) : ℂ) * star (V_pos i₂ a) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [hlhs, hrhs]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ 0 < θ j)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ 0 < θ j),
        V i₁ j * ((max (θ j) 0 : ℝ) : ℂ) * star (V i₂ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hle : θ j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
        simp [max_eq_right hle]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun a _ ↦ (e a).val)
      (fun a _ ↦ (e a).property)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun j hj ↦ ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
      (fun a _ ↦ ?_)).symm
    have hpos : 0 < θ (e a).val := hθ_pos a
    simp [V_pos, θ_pos, max_eq_left hpos.le]
  have h1 := eigenvalues₀_anisotropicSampleCov_le_posSpikes hV hθ X k
  have hW := Matrix.isHermitian_mul_conjTranspose_self X
  have h2 := eigenvalues₀_lt_of_posDef_bbpSecularMatrix hV_pos hθ_pos hW hE_pos hE_gt hSec_pd k
  have hEq : (Matrix.isHermitian_anisotropicSampleCov
      (Matrix.multiSpikedCovariance 1 (fun j ↦ max (θ j) 0) V) X).eigenvalues₀ k =
      (Matrix.isHermitian_sqrt_mul_mul_sqrt
        (Matrix.multiSpikedCovariance 1 θ_pos V_pos) hW).eigenvalues₀ k :=
    congrFun (Matrix.IsHermitian.bbp_eigs0_eq_of_charpoly_eq _ _
      (by rw [Matrix.anisotropicSampleCov_def, hS_eq]; simp only [Matrix.mul_assoc])) k
  exact lt_of_le_of_lt (h1.trans_eq hEq) h2

/-- **Diagonal-dominance / Frobenius positive-definiteness criterion**: a Hermitian `m × m`
matrix `M` with diagonal lower bound `d a ≥ c > 0` and entrywise perturbation
`‖M a b - (diag d) a b‖ ≤ c / (2 * m)` is positive definite (vacuously so for `m = 0`). -/
theorem posDef_of_diag_add_small_entries {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) {d : Fin m → ℝ} {c : ℝ} (hc : 0 < c) (hd : ∀ a, c ≤ d a)
    (hpert : ∀ a b : Fin m,
      ‖M a b - Matrix.diagonal (fun k ↦ (d k : ℂ)) a b‖ ≤ c / (2 * (m : ℝ))) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx ↦ ?_
  have hsum_pos : 0 < ∑ a : Fin m, ‖x a‖ ^ 2 := by
    have hnn : ∀ a ∈ (Finset.univ : Finset (Fin m)), 0 ≤ ‖x a‖ ^ 2 :=
      fun _ _ ↦ sq_nonneg _
    refine (Finset.sum_nonneg hnn).lt_of_ne' fun h0 ↦ hx ?_
    ext a
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 a (Finset.mem_univ a)))
  have hm_pos : (0 : ℝ) < m := by
    by_contra hm0
    have hm : m = 0 := by exact_mod_cast le_antisymm (not_lt.mp hm0) (Nat.cast_nonneg m)
    subst hm; exact hx (Subsingleton.elim x 0)
  set D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun k ↦ (d k : ℂ))
  set Δ : Matrix (Fin m) (Fin m) ℂ := M - D
  have hsplit : M = D + Δ := by simp [Δ]
  have hreal : (star x ⬝ᵥ M *ᵥ x).im = 0 := by
    set vx : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 x
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) vx vx
    have hconj : starRingEnd ℂ ⟪vx, Matrix.toEuclideanLin M vx⟫_ℂ =
        ⟪vx, Matrix.toEuclideanLin M vx⟫_ℂ := by
      rw [inner_conj_symm, hsym]
    rw [inner_toEuclideanLin_eq_dotProduct] at hconj
    exact Complex.conj_eq_iff_im.mp hconj
  rw [RCLike.pos_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex]
  refine ⟨?_, hreal⟩
  rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hdiag_ge : c * ∑ a : Fin m, ‖x a‖ ^ 2 ≤ (star x ⬝ᵥ D *ᵥ x).re := by
    have hD_re : (star x ⬝ᵥ D *ᵥ x).re = ∑ a : Fin m, d a * ‖x a‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [D, Matrix.mulVec_diagonal, Pi.star_apply]
      rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hD_re, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hd a) (sq_nonneg _)
  have hpert_le : |(star x ⬝ᵥ Δ *ᵥ x).re| ≤ (c / 2) * ∑ a : Fin m, ‖x a‖ ^ 2 := by
    have h1 : |(star x ⬝ᵥ Δ *ᵥ x).re| ≤ ‖star x ⬝ᵥ Δ *ᵥ x‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖star x ⬝ᵥ Δ *ᵥ x‖ ≤
        ∑ a : Fin m, ∑ b : Fin m, ‖x a‖ * ‖Δ a b‖ * ‖x b‖ := by
      calc ‖star x ⬝ᵥ Δ *ᵥ x‖
          = ‖∑ a : Fin m, star (x a) * ∑ b : Fin m, Δ a b * x b‖ := by
            simp [dotProduct, Matrix.mulVec]
        _ ≤ ∑ a : Fin m, ‖star (x a) * ∑ b : Fin m, Δ a b * x b‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin m, ∑ b : Fin m, ‖x a‖ * ‖Δ a b‖ * ‖x b‖ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [norm_mul, norm_star]
            calc ‖x a‖ * ‖∑ b : Fin m, Δ a b * x b‖
                ≤ ‖x a‖ * ∑ b : Fin m, ‖Δ a b * x b‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
              _ = ∑ b : Fin m, ‖x a‖ * ‖Δ a b‖ * ‖x b‖ := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun b _ ↦ by rw [norm_mul, mul_assoc]
    have h3 : ∑ a : Fin m, ∑ b : Fin m, ‖x a‖ * ‖Δ a b‖ * ‖x b‖ ≤
        (c / (2 * (m : ℝ))) * (∑ a : Fin m, ‖x a‖) ^ 2 := by
      have hsq : (∑ a : Fin m, ‖x a‖) ^ 2 =
          ∑ a : Fin m, ∑ b : Fin m, ‖x a‖ * ‖x b‖ := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      calc ‖x a‖ * ‖Δ a b‖ * ‖x b‖
          = ‖Δ a b‖ * (‖x a‖ * ‖x b‖) := by ring
        _ ≤ (c / (2 * (m : ℝ))) * (‖x a‖ * ‖x b‖) :=
            mul_le_mul_of_nonneg_right (hpert a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs : (∑ a : Fin m, ‖x a‖) ^ 2 ≤ (m : ℝ) * ∑ a : Fin m, ‖x a‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖x a‖)
      simpa using h
    calc |(star x ⬝ᵥ Δ *ᵥ x).re|
        ≤ (c / (2 * (m : ℝ))) * (∑ a : Fin m, ‖x a‖) ^ 2 := (h1.trans h2).trans h3
      _ ≤ (c / (2 * (m : ℝ))) * ((m : ℝ) * ∑ a : Fin m, ‖x a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (c / 2) * ∑ a : Fin m, ‖x a‖ ^ 2 := by field_simp [hm_pos.ne']
  have hneg : -((c / 2) * ∑ a : Fin m, ‖x a‖ ^ 2) ≤ (star x ⬝ᵥ Δ *ᵥ x).re :=
    (abs_le.mp hpert_le).1
  have hpos_half : 0 < (c / 2) * ∑ a : Fin m, ‖x a‖ ^ 2 := mul_pos (half_pos hc) hsum_pos
  linarith

end DeterministicUpperBound

/-! ### Part 3: Deterministic real-to-UHP resolvent bridge -/

section RealToUHPBridge

private lemma norm_inv_sub_inv_uhp_near {lam E ℓ η₀ : ℝ}
    (hℓ : 0 < ℓ) (hη₀ : 0 < η₀) (hle : lam ≤ E - ℓ) :
    ‖((lam : ℂ) - (E : ℂ))⁻¹ -
      ((lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I))⁻¹‖ ≤ ℓ⁻¹ := by
  have hd1 : 0 < E - lam := by linarith
  have hc1 : (lam : ℂ) - (E : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (by linarith : lam ≠ E))
  have hc2 : (lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hdiff : ((lam : ℂ) - (E : ℂ))⁻¹ -
      ((lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I))⁻¹ =
      -(((η₀ : ℂ) * Complex.I) /
        (((lam : ℂ) - (E : ℂ)) * ((lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I)))) := by
    field_simp [hc1, hc2]; ring
  rw [hdiff, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hη₀.le]
  have h1 : ℓ ≤ ‖(lam : ℂ) - (E : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos hd1]
    linarith
  have h2 : η₀ ≤ ‖(lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I)‖ := by
    have him := Complex.abs_im_le_norm ((lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I))
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
      zero_sub, abs_neg, abs_of_pos hη₀] at him
    exact him
  rw [div_le_iff₀ (mul_pos (norm_pos_iff.mpr hc1) (norm_pos_iff.mpr hc2))]
  calc η₀ = ℓ⁻¹ * (ℓ * η₀) := by field_simp [hℓ.ne']
    _ ≤ ℓ⁻¹ * (‖(lam : ℂ) - (E : ℂ)‖ *
          ‖(lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hη₀.le (norm_nonneg _)) (by positivity)

private lemma norm_inv_sub_inv_uhp_far {lam E η₀ : ℝ} (hη₀ : 0 < η₀)
    (hfar : lam < E - η₀) :
    ‖((lam : ℂ) - (E : ℂ))⁻¹ -
      ((lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I))⁻¹‖ ≤
      Real.sqrt 2 * (η₀ / ((lam - E) ^ 2 + η₀ ^ 2)) := by
  have hd : η₀ < E - lam := by linarith
  have hd_pos : 0 < E - lam := hη₀.trans hd
  have hc1 : (lam : ℂ) - (E : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (by linarith : lam ≠ E))
  have hc2 : (lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hdiff : ((lam : ℂ) - (E : ℂ))⁻¹ -
      ((lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I))⁻¹ =
      -(((η₀ : ℂ) * Complex.I) /
        (((lam : ℂ) - (E : ℂ)) * ((lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I)))) := by
    field_simp [hc1, hc2]; ring
  rw [hdiff, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hη₀.le]
  have hn1 : ‖(lam : ℂ) - (E : ℂ)‖ = E - lam := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos hd_pos]
  have hn2 : ‖(lam : ℂ) - ((E : ℂ) + (η₀ : ℂ) * Complex.I)‖ =
      Real.sqrt ((lam - E) ^ 2 + η₀ ^ 2) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr ?_ |>.symm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hn1, hn2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : Real.sqrt ((lam - E) ^ 2 + η₀ ^ 2) ≤ Real.sqrt 2 * (E - lam) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have hmul : (lam - E) ^ 2 + η₀ ^ 2 ≤
      Real.sqrt 2 * (E - lam) * Real.sqrt ((lam - E) ^ 2 + η₀ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg ((lam - E) ^ 2 + η₀ ^ 2))
    rwa [Real.mul_self_sqrt (by positivity)] at h1
  nlinarith

/-- **Deterministic real-to-UHP resolvent bridge**: for a Hermitian matrix `W` with all
eigenvalues `≤ E - ℓ` (`0 < ℓ`, `0 < η₀`), if at most `N₀` eigenvalues lie in `[E - η₀, E]`
and every eigenvector in `[E - η₀, E]` has squared overlap `≤ α` (`0 ≤ α`) with `u` and `v`,
then `‖⟪v, ((W - E I)⁻¹ - (W - (E + i η₀) I)⁻¹) u⟫‖` is bounded by
`N₀ * α / ℓ + √2 * (Im ⟪v, R(E + i η₀) v⟫ + Im ⟪u, R(E + i η₀) u⟫)`. -/
theorem norm_bilinear_resolvent_sub_uhp_le {p : ℕ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hW : W.IsHermitian) {E ℓ η₀ α N₀ : ℝ}
    (hℓ : 0 < ℓ) (hη₀ : 0 < η₀) (hα : 0 ≤ α)
    (hmax : ∀ k : Fin p, hW.eigenvalues k ≤ E - ℓ)
    (hcnt : (#{k : Fin p | E - η₀ ≤ hW.eigenvalues k} : ℝ) ≤ N₀)
    {u v : EuclideanSpace ℂ (Fin p)}
    (hdeloc : ∀ k : Fin p, E - η₀ ≤ hW.eigenvalues k →
      ‖⟪hW.eigenvectorBasis k, u⟫_ℂ‖ ^ 2 ≤ α ∧
        ‖⟪hW.eigenvectorBasis k, v⟫_ℂ‖ ^ 2 ≤ α) :
    let z : ℂ := (E : ℂ) + (η₀ : ℂ) * Complex.I
    ‖⟪v, Matrix.toEuclideanLin ((W - (E : ℂ) • 1)⁻¹ - (W - z • 1)⁻¹) u⟫_ℂ‖ ≤
      N₀ * α / ℓ +
        Real.sqrt 2 *
          ((⟪v, Matrix.toEuclideanLin (W - z • 1)⁻¹ v⟫_ℂ).im +
            (⟪u, Matrix.toEuclideanLin (W - z • 1)⁻¹ u⟫_ℂ).im) := by
  intro z
  have hE_not : (E : ℂ) ∉ spectrum ℂ W :=
    notMem_spectrum_of_forall_eigenvalues_lt hW fun k ↦ by linarith [hmax k]
  have hz_not : z ∉ spectrum ℂ W := by
    rw [hW.spectrum_eq_image_range]; rintro ⟨_, ⟨k, rfl⟩, hk⟩
    have him := congrArg Complex.im hk; simp [z] at him; linarith
  have hU_inner (x : EuclideanSpace ℂ (Fin p)) (k : Fin p) :
      ((hW.eigenvectorUnitary.val)ᴴ *ᵥ x.ofLp) k = ⟪hW.eigenvectorBasis k, x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have hexp :
      ⟪v, Matrix.toEuclideanLin ((W - (E : ℂ) • 1)⁻¹ - (W - z • 1)⁻¹) u⟫_ℂ =
      ∑ k : Fin p,
        (((hW.eigenvalues k : ℂ) - (E : ℂ))⁻¹ - ((hW.eigenvalues k : ℂ) - z)⁻¹) *
          (star ⟪hW.eigenvectorBasis k, v⟫_ℂ * ⟪hW.eigenvectorBasis k, u⟫_ℂ) := by
    rw [inner_toEuclideanLin_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub,
      quadratic_form_inv_sub_eq_sum hW hE_not v.ofLp u.ofLp,
      quadratic_form_inv_sub_eq_sum hW hz_not v.ofLp u.ofLp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hU_inner v k, hU_inner u k]; ring
  set coeff : Fin p → ℝ := fun k ↦
    ‖((hW.eigenvalues k : ℂ) - (E : ℂ))⁻¹ - ((hW.eigenvalues k : ℂ) - z)⁻¹‖ *
      (‖⟪hW.eigenvectorBasis k, v⟫_ℂ‖ * ‖⟪hW.eigenvectorBasis k, u⟫_ℂ‖)
  have htri :
      ‖⟪v, Matrix.toEuclideanLin
        ((W - (E : ℂ) • 1)⁻¹ - (W - z • 1)⁻¹) u⟫_ℂ‖ ≤ ∑ k : Fin p, coeff k := by
    rw [hexp]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [coeff]; rw [norm_mul, norm_mul, norm_star]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin p ↦ E - η₀ ≤ hW.eigenvalues k)] at htri
  have hnear :
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ E - η₀ ≤ hW.eigenvalues k), coeff k ≤
      N₀ * α / ℓ := by
    have hterm (k : Fin p)
        (hk : k ∈ Finset.univ.filter (fun k : Fin p ↦ E - η₀ ≤ hW.eigenvalues k)) :
        coeff k ≤ α / ℓ := by
      have hge := (Finset.mem_filter.mp hk).2
      obtain ⟨hu, hv⟩ := hdeloc k hge
      set av := ‖⟪hW.eigenvectorBasis k, v⟫_ℂ‖
      set au := ‖⟪hW.eigenvectorBasis k, u⟫_ℂ‖
      have hprod : av * au ≤ α := by nlinarith [sq_nonneg (av - au)]
      dsimp only [coeff]
      calc _ ≤ ℓ⁻¹ * α :=
            mul_le_mul (norm_inv_sub_inv_uhp_near hℓ hη₀ (hmax k)) hprod
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = α / ℓ := by rw [div_eq_inv_mul]
    calc _ ≤ ∑ _k ∈ Finset.univ.filter
          (fun k : Fin p ↦ E - η₀ ≤ hW.eigenvalues k), α / ℓ :=
          Finset.sum_le_sum hterm
      _ = (#{k : Fin p | E - η₀ ≤ hW.eigenvalues k} : ℝ) * (α / ℓ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N₀ * (α / ℓ) := mul_le_mul_of_nonneg_right hcnt (div_nonneg hα hℓ.le)
      _ = N₀ * α / ℓ := by ring
  have hfar :
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ ¬ E - η₀ ≤ hW.eigenvalues k), coeff k ≤
      Real.sqrt 2 *
        ((⟪v, Matrix.toEuclideanLin (W - z • 1)⁻¹ v⟫_ℂ).im +
          (⟪u, Matrix.toEuclideanLin (W - z • 1)⁻¹ u⟫_ℂ).im) := by
    have him_eq (x : EuclideanSpace ℂ (Fin p)) :
        (⟪x, Matrix.toEuclideanLin (W - z • 1)⁻¹ x⟫_ℂ).im =
          ∑ k : Fin p, (η₀ / ((hW.eigenvalues k - E) ^ 2 + η₀ ^ 2)) *
            ‖⟪hW.eigenvectorBasis k, x⟫_ℂ‖ ^ 2 := by
      rw [inner_toEuclideanLin_eq_dotProduct, im_quadratic_form_inv_sub_eq_sum hW hη₀ x.ofLp]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hU_inner]
    rw [him_eq v, him_eq u, ← Finset.sum_add_distrib, Finset.mul_sum]
    have hsub_le :
        ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ ¬ E - η₀ ≤ hW.eigenvalues k), coeff k ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ ¬ E - η₀ ≤ hW.eigenvalues k),
          Real.sqrt 2 *
            ((η₀ / ((hW.eigenvalues k - E) ^ 2 + η₀ ^ 2)) *
                ‖⟪hW.eigenvectorBasis k, v⟫_ℂ‖ ^ 2 +
              (η₀ / ((hW.eigenvalues k - E) ^ 2 + η₀ ^ 2)) *
                ‖⟪hW.eigenvectorBasis k, u⟫_ℂ‖ ^ 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hlt : hW.eigenvalues k < E - η₀ := not_le.mp (Finset.mem_filter.mp hk).2
      have hcoef := norm_inv_sub_inv_uhp_far hη₀ hlt
      set av := ‖⟪hW.eigenvectorBasis k, v⟫_ℂ‖
      set au := ‖⟪hW.eigenvectorBasis k, u⟫_ℂ‖
      have ham : av * au ≤ av ^ 2 + au ^ 2 := by
        nlinarith [sq_nonneg (av - au), norm_nonneg ⟪hW.eigenvectorBasis k, v⟫_ℂ,
          norm_nonneg ⟪hW.eigenvectorBasis k, u⟫_ℂ]
      dsimp only [coeff]
      calc _ ≤ (Real.sqrt 2 * (η₀ / ((hW.eigenvalues k - E) ^ 2 + η₀ ^ 2))) *
            (av ^ 2 + au ^ 2) :=
            mul_le_mul hcoef ham (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = _ := by ring
    exact hsub_le.trans (Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity)
  linarith

end RealToUHPBridge

/-! ### Part 4: MP edge asymptotics and subcritical Tracy--Widom sticking theorem -/

section SubcriticalSticking

private lemma continuous_marchenkoPasturUpperEdge :
    Continuous (fun x : ℝ ↦ marchenkoPasturUpperEdge x) := by
  have heq : (fun x : ℝ ↦ marchenkoPasturUpperEdge x) = fun x ↦ (1 + Real.sqrt x) ^ 2 := by
    funext x; exact marchenkoPasturUpperEdge_def x
  rw [heq]; fun_prop

private lemma continuous_marchenkoPasturLowerEdge :
    Continuous (fun x : ℝ ↦ marchenkoPasturLowerEdge x) := by
  have heq : (fun x : ℝ ↦ marchenkoPasturLowerEdge x) = fun x ↦ (1 - Real.sqrt x) ^ 2 := by
    funext x; exact marchenkoPasturLowerEdge_def x
  rw [heq]; fun_prop

/-- Asymptotic edge value of the Marchenko--Pastur Stieltjes transform: if `γSeq n → γ > 0` and
`wSeq n → a_+(γ)` in the upper half-plane (`0 < (wSeq n).im`), then
`wSeq n * mpStieltjesScaled 1 (γSeq n) (wSeq n) → -(1 + (√γ)⁻¹)` and
`(mpStieltjesScaled 1 (γSeq n) (wSeq n)).im → 0`. -/
theorem tendsto_mul_mpStieltjesScaled_edge {γ : ℝ} (hγ : 0 < γ)
    {γSeq : ℕ → ℝ} {wSeq : ℕ → ℂ}
    (hγSeq : Tendsto γSeq atTop (nhds γ))
    (hw_im : ∀ᶠ n in atTop, 0 < (wSeq n).im)
    (hw_lim : Tendsto wSeq atTop (nhds ((marchenkoPasturUpperEdge γ : ℝ) : ℂ))) :
    Tendsto (fun n ↦ wSeq n * mpStieltjesScaled 1 (γSeq n) (wSeq n))
        atTop (nhds (((-(1 + (Real.sqrt γ)⁻¹) : ℝ) : ℂ))) ∧
      Tendsto (fun n ↦ (mpStieltjesScaled 1 (γSeq n) (wSeq n)).im) atTop (nhds 0) := by
  have haU_lim : Tendsto (fun n ↦ ((marchenkoPasturUpperEdge (γSeq n) : ℝ) : ℂ))
      atTop (nhds ((marchenkoPasturUpperEdge γ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (continuous_marchenkoPasturUpperEdge.continuousAt.tendsto.comp hγSeq)
  have haL_lim : Tendsto (fun n ↦ ((marchenkoPasturLowerEdge (γSeq n) : ℝ) : ℂ))
      atTop (nhds ((marchenkoPasturLowerEdge γ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (continuous_marchenkoPasturLowerEdge.continuousAt.tendsto.comp hγSeq)
  have hD_norm :
      Tendsto (fun n ↦ ‖mpStabilityDenom 1 (γSeq n) (wSeq n)‖) atTop (nhds 0) := by
    have hprod : Tendsto (fun n ↦
        Real.sqrt (‖wSeq n - ((marchenkoPasturLowerEdge (γSeq n) : ℝ) : ℂ)‖ *
          ‖wSeq n - ((marchenkoPasturUpperEdge (γSeq n) : ℝ) : ℂ)‖)) atTop (nhds 0) := by
      have h1 := ((hw_lim.sub haL_lim).norm).mul ((hw_lim.sub haU_lim).norm)
      simp only [sub_self, norm_zero, mul_zero] at h1
      have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rw [Real.sqrt_zero] at h2; exact h2
    refine hprod.congr' ?_
    filter_upwards [hw_im, hγSeq.eventually (Ioi_mem_nhds hγ)] with n hw hγn
    rw [norm_mpStabilityDenom zero_lt_one (le_of_lt hγn) hw]
    simp only [one_pow, one_mul]
  have hD_lim : Tendsto (fun n ↦ mpStabilityDenom 1 (γSeq n) (wSeq n)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hD_norm
  have hγC : Tendsto (fun n ↦ (γSeq n : ℂ)) atTop (nhds (γ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hγSeq
  have hwm_lim : Tendsto (fun n ↦ wSeq n * mpStieltjesScaled 1 (γSeq n) (wSeq n))
      atTop (nhds (((-(1 + (Real.sqrt γ)⁻¹) : ℝ) : ℂ))) := by
    have hnum : Tendsto (fun n ↦
        mpStabilityDenom 1 (γSeq n) (wSeq n) - (wSeq n - (((1 + γSeq n : ℝ) : ℂ))))
        atTop (nhds (0 - (((marchenkoPasturUpperEdge γ : ℝ) : ℂ) -
          (((1 + γ : ℝ) : ℂ))))) := by
      have h1γ :
          Tendsto (fun n ↦ ((1 + γSeq n : ℝ) : ℂ)) atTop (nhds ((1 + γ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add hγSeq)
      exact hD_lim.sub (hw_lim.sub h1γ)
    have h2γ_ne : (2 : ℂ) * (γ : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne')
    have hdiv :=
      (hnum.div (tendsto_const_nhds.mul hγC) h2γ_ne).sub (tendsto_const_nhds (x := (1 : ℂ)))
    have htarget :
        (0 - (((marchenkoPasturUpperEdge γ : ℝ) : ℂ) - ((1 + γ : ℝ) : ℂ))) /
            ((2 : ℂ) * (γ : ℂ)) - 1 =
          ((-(1 + (Real.sqrt γ)⁻¹) : ℝ) : ℂ) := by
      have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
      have hsq_pos : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
      have hreal : (0 - (marchenkoPasturUpperEdge γ - (1 + γ))) / (2 * γ) - 1 =
          -(1 + (Real.sqrt γ)⁻¹) := by
        rw [marchenkoPasturUpperEdge_def]
        have h1 : (1 + Real.sqrt γ) ^ 2 - (1 + γ) = 2 * Real.sqrt γ := by nlinarith
        rw [h1]; field_simp [hγ.ne', hsq_pos]; nlinarith
      exact_mod_cast hreal
    rw [htarget] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hγSeq.eventually (Ioi_mem_nhds hγ)] with n hγn
    have h2γn : (2 : ℂ) * (γSeq n : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (show 0 < γSeq n from hγn).ne')
    dsimp only [Pi.div_apply]
    rw [mpStabilityDenom_def]
    simp only [one_pow, one_mul, Complex.ofReal_add, Complex.ofReal_one]
    field_simp [h2γn]; ring
  have him_lim :
      Tendsto (fun n ↦ (mpStieltjesScaled 1 (γSeq n) (wSeq n)).im) atTop (nhds 0) := by
    have hC : Tendsto (fun n ↦
        ((1 + (Real.sqrt (γSeq n))⁻¹) / ‖wSeq n‖) ^ 2 *
          ‖mpStabilityDenom 1 (γSeq n) (wSeq n)‖) atTop (nhds 0) := by
      have hsq_lim : Tendsto (fun n ↦ Real.sqrt (γSeq n)) atTop (nhds (Real.sqrt γ)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hγSeq
      have hfac_lim : Tendsto (fun n ↦ ((1 + (Real.sqrt (γSeq n))⁻¹) / ‖wSeq n‖) ^ 2)
          atTop (nhds (((1 + (Real.sqrt γ)⁻¹) /
            ‖((marchenkoPasturUpperEdge γ : ℝ) : ℂ)‖) ^ 2)) :=
        ((tendsto_const_nhds.add (hsq_lim.inv₀ (Real.sqrt_pos.mpr hγ).ne')).div
          hw_lim.norm (norm_pos_iff.mpr
            (Complex.ofReal_ne_zero.mpr (marchenkoPasturUpperEdge_pos γ).ne')).ne').pow 2
      simpa using hfac_lim.mul hD_norm
    refine squeeze_zero' ?_ ?_ hC
    · filter_upwards [hw_im] with n hw
      exact (im_mpStieltjesScaled_pos zero_lt_one hw).le
    · filter_upwards [hw_im, hγSeq.eventually (Ioi_mem_nhds hγ)] with n hw hγn
      have hm := norm_mpStieltjesScaled_le zero_lt_one hγn hw
      exact (im_mpStieltjesScaled_le_mul_norm_denom zero_lt_one (le_of_lt hγn) hw).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm 2) (norm_nonneg _))
  exact ⟨hwm_lim, him_lim⟩

private lemma measureReal_le_add_of_subset_union {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B C : Set Ω} (h : A ⊆ B ∪ C) :
    P.real A ≤ P.real B + P.real C := by
  rw [Measure.real_def, Measure.real_def, Measure.real_def,
    ← ENNReal.toReal_add (measure_ne_top P B) (measure_ne_top P C)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P B, measure_ne_top P C⟩)
    ((measure_mono h).trans (measure_union_le B C))

private lemma measureReal_iUnion_le_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] (E : ι → Set Ω) :
    P.real (⋃ j, E j) ≤ ∑ j, P.real (E j) := by
  rw [Measure.real_def]
  simp_rw [Measure.real_def]
  rw [← ENNReal.toReal_sum fun j _ ↦ measure_ne_top P (E j)]
  exact ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P (E j))
    (measure_iUnion_fintype_le P E)

private lemma tendsto_measureReal_iUnion_zero {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsFiniteMeasure P] {E : ι → ℕ → Set Ω}
    (hE : ∀ j, Tendsto (fun n ↦ P.real (E j n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ P.real (⋃ j, E j n)) atTop (nhds 0) := by
  classical
  cases nonempty_fintype ι
  have hsum : ∀ s : Finset ι,
      Tendsto (fun n ↦ ∑ j ∈ s, P.real (E j n)) atTop (nhds 0) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hE a).add ih
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_iUnion_le_sum (fun j ↦ E j n)) (hsum Finset.univ)

private lemma tendsto_measureReal_union_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B : ℕ → Set Ω}
    (hA : Tendsto (fun n ↦ P.real (A n)) atTop (nhds 0))
    (hB : Tendsto (fun n ↦ P.real (B n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ P.real (A n ∪ B n)) atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_le_add_of_subset_union subset_rfl) (by simpa using hA.add hB)

private lemma tendsto_natCast_rpow_of_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop (nhds 0) := by
  have h : (fun n : ℕ ↦ (n : ℝ) ^ α) = (fun x : ℝ ↦ x ^ (-(-α))) ∘ (Nat.cast : ℕ → ℝ) := by
    ext n; simp
  rw [h]; exact (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp tendsto_natCast_atTop_atTop

private lemma eventually_pos_of_div_tendsto {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ)) :
    ∀ᶠ n : ℕ in atTop, 0 < pDim n := by
  filter_upwards [hratio.eventually (Ioi_mem_nhds hγ), eventually_ge_atTop 1] with n hγp _
  by_contra hp0; have h0 : pDim n = 0 := Nat.eq_zero_of_not_pos hp0; simp [h0] at hγp

private lemma eventually_spiked_cdf_le_unspiked_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ))
    {r : ℕ} (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n : ℕ in atTop, (V n)ᴴ * V n = 1)
    {θ : Fin r → ℝ} (hθ_gt : ∀ j, -1 < θ j) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let γn : ℕ → ℝ := fun n ↦ (pDim n : ℝ) / (n : ℝ)
    let aU : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge (γn n)
    let σn : ℕ → ℝ := fun n ↦ marchenkoPasturEdgeScale (γn n)
    let BadLo : ℕ → Set Ω := fun n ↦
      {ω | ∃ hp : 0 < pDim n, aU n + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) <
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩} ∪
      (⋃ j : Fin r, {ω |
        ∃ k : Fin (pDim n),
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
            Set.Icc (aU n - 2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60))
              (aU n + 2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)) ∧
          (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) <
            ‖⟪(Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvectorBasis k,
              WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2})
    ∀ᶠ n : ℕ in atTop,
      P.real {ω |
        ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
          ((if hp : 0 < pDim n then
            (Matrix.isHermitian_anisotropicSampleCov
              (Matrix.multiSpikedCovariance 1 θ (V n)) (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩
            else 0) - aU n) ≤ s} ≤
      P.real {ω |
        ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
          ((if hp : 0 < pDim n then
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩
            else 0) - aU n) ≤ s + ε} + P.real (BadLo n) := by
  intro γn aU σn BadLo
  have hγn_pos : ∀ᶠ n : ℕ in atTop, 0 < γn n := hratio.eventually (Ioi_mem_nhds hγ)
  have hp_pos := eventually_pos_of_div_tendsto hγ hratio
  have haU_lim : Tendsto aU atTop (nhds (marchenkoPasturUpperEdge γ)) :=
    continuous_marchenkoPasturUpperEdge.continuousAt.tendsto.comp hratio
  have hσ_lim : Tendsto σn atTop (nhds (marchenkoPasturEdgeScale γ)) :=
    (continuousOn_marchenkoPasturEdgeScale.continuousAt (Ioi_mem_nhds hγ)).tendsto.comp hratio
  have hσ_pos : 0 < marchenkoPasturEdgeScale γ := marchenkoPasturEdgeScale_pos hγ
  have hη_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)) atTop (nhds 0) :=
    tendsto_natCast_rpow_of_neg (by norm_num)
  set Cθ : ℝ := ∑ j : Fin r, |(1 + θ j)⁻¹ - 1|
  have hCθ_nn : 0 ≤ Cθ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hδn_lim : Tendsto (fun n : ℕ ↦ Cθ * (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30))
      atTop (nhds 0) := by
    have h := tendsto_natCast_rpow_of_neg (by norm_num : -(2 : ℝ) / 3 - (1 : ℝ) / 30 < 0)
    simpa using h.const_mul Cθ
  have hshift_lim : Tendsto (fun n : ℕ ↦
      (2 * Cθ * (aU n + 1) / σn n) * (n : ℝ) ^ (-(1 : ℝ) / 30)) atTop (nhds 0) := by
    have h1 := ((haU_lim.add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (2 * Cθ)).div
      hσ_lim hσ_pos.ne'
    simpa using h1.mul (tendsto_natCast_rpow_of_neg (by norm_num : -(1 : ℝ) / 30 < 0))
  have hse_lim : Tendsto (fun n : ℕ ↦ |(s + ε) * σn n| * (n : ℝ) ^ (-(1 : ℝ) / 60))
      atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds.mul hσ_lim).abs).mul
      (tendsto_natCast_rpow_of_neg (by norm_num : -(1 : ℝ) / 60 < 0))
  filter_upwards [eventually_ge_atTop 1, hp_pos, hV, hγn_pos,
    hη_lim.eventually (Iio_mem_nhds zero_lt_one), hse_lim.eventually (Iio_mem_nhds zero_lt_one),
    hδn_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hshift_lim.eventually (Iio_mem_nhds hε)]
    with n hn1 hp hVn hγnp hη1 hse1 hδhalf hshift_lt
  refine measureReal_le_add_of_subset_union fun ω hωQ ↦ ?_
  by_cases hbad : ω ∈ BadLo n
  · exact Or.inr hbad
  · left; by_contra hnotW
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hσn_pos : 0 < σn n := marchenkoPasturEdgeScale_pos hγnp
    have hfac_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) / σn n :=
      div_pos (Real.rpow_pos_of_pos hn0 _) hσn_pos
    set hW := Matrix.isHermitian_mul_conjTranspose_self (X n ω)
    set hQ := Matrix.isHermitian_anisotropicSampleCov
      (Matrix.multiSpikedCovariance 1 θ (V n)) (X n ω)
    set lamW := hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩
    set lamQ := hQ.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩
    have hW_gt : s + ε < ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (lamW - aU n) :=
      lt_of_not_ge (by simpa only [Set.mem_ofPred_eq, hp, ↓reduceDIte] using hnotW)
    have hQ_le : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (lamQ - aU n) ≤ s := by
      simpa only [Set.mem_ofPred_eq, hp, ↓reduceDIte] using hωQ
    have hlamW_gt : aU n + (s + ε) * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) < lamW := by
      have h1 := mul_lt_mul_of_pos_left hW_gt (inv_pos.mpr hfac_pos)
      have hinv : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n)⁻¹ = σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hn0.le]; congr 2; ring
      rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul, hinv] at h1; linarith
    have hlamW_le : lamW ≤ aU n + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) := by
      by_contra hgt; push Not at hgt; exact hbad (Or.inl ⟨hp, hgt⟩)
    have hη_pos : 0 < (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) := Real.rpow_pos_of_pos hn0 _
    have hse_lt_η : |(s + ε) * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3)| <
        (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
      have hrp : (n : ℝ) ^ (-(1 : ℝ) / 60) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) =
          (n : ℝ) ^ (-(2 : ℝ) / 3) := by rw [← Real.rpow_add hn0]; congr 1; ring
      simpa only [one_mul, mul_assoc, hrp] using mul_lt_mul_of_pos_right hse1 hη_pos
    have hlamW_mem : lamW ∈ Set.Icc (aU n - 2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60))
        (aU n + 2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)) :=
      ⟨by linarith [(abs_lt.mp hse_lt_η).1], by linarith⟩
    set k₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (pDim n))))
      ⟨0, by rw [Fintype.card_fin]; exact hp⟩
    have hk₀_eq : hW.eigenvalues k₀ = lamW := hW.eigenvalues_apply_equivOfCardEq _
    have hsum_deloc : ∑ j : Fin r, |(1 + θ j)⁻¹ - 1| *
        ‖⟪hW.eigenvectorBasis k₀, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2 ≤
        Cθ * (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_contra hgt; push Not at hgt
      exact hbad (Or.inr (Set.mem_iUnion.mpr ⟨j, k₀, hk₀_eq ▸ hlamW_mem, hgt⟩))
    have hQ_lb := one_sub_two_mul_le_eigenvalues₀_zero_anisotropicSampleCov hp hVn hθ_gt
      (X n ω) hδhalf hsum_deloc
    have hdiff_le : lamW - lamQ ≤
        2 * Cθ * (aU n + 1) * (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) := by
      have hfac_nn : 0 ≤ 2 * Cθ * (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) := by positivity
      nlinarith
    have hresc_diff : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (lamW - aU n) -
          ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (lamQ - aU n) ≤
        (2 * Cθ * (aU n + 1) / σn n) * (n : ℝ) ^ (-(1 : ℝ) / 30) := by
      rw [← mul_sub, show lamW - aU n - (lamQ - aU n) = lamW - lamQ by ring]
      have hrp : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) =
          (n : ℝ) ^ (-(1 : ℝ) / 30) := by rw [← Real.rpow_add hn0]; congr 1; ring
      calc ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (lamW - lamQ)
          ≤ ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
              (2 * Cθ * (aU n + 1) * (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30)) :=
            mul_le_mul_of_nonneg_left hdiff_le hfac_pos.le
        _ = (2 * Cθ * (aU n + 1) / σn n) * (n : ℝ) ^ (-(1 : ℝ) / 30) := by rw [← hrp]; ring
    linarith

private lemma eventually_unspiked_cdf_le_spiked_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ))
    {r : ℕ} (hr : 0 < r) (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n : ℕ in atTop, (V n)ᴴ * V n = 1)
    {θ : Fin r → ℝ} (hanti : StrictAnti θ) (hθ_gt : ∀ j, -1 < θ j)
    (hsub : θ ⟨0, hr⟩ < bbpThreshold γ) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let γn : ℕ → ℝ := fun n ↦ (pDim n : ℝ) / (n : ℝ)
    let aU : ℕ → ℝ := fun n ↦ marchenkoPasturUpperEdge (γn n)
    let σn : ℕ → ℝ := fun n ↦ marchenkoPasturEdgeScale (γn n)
    let η₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
    let En : ℕ → ℝ := fun n ↦ aU n + s * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3)
    let wn : ℕ → ℂ := fun n ↦ (En n : ℂ) + (η₀ n : ℂ) * Complex.I
    let BadHi : ℕ → Set Ω := fun n ↦
      {ω | (n : ℝ) ^ ((1 : ℝ) / 36) <
        (#{k : Fin (pDim n) |
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
            Set.Icc (En n - η₀ n) (En n + η₀ n)} : ℝ)} ∪
      ((⋃ j : Fin r, {ω |
        ∃ k : Fin (pDim n),
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
            Set.Icc (aU n - 2 * η₀ n) (aU n + 2 * η₀ n) ∧
          (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) <
            ‖⟪(Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvectorBasis k,
              WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2}) ∪
      (⋃ p : Fin r × Fin r, {ω |
        (n : ℝ) ^ (-(1 : ℝ) / 12) <
          ‖⟪WithLp.toLp 2 (fun i ↦ V n i p.1),
            Matrix.toEuclideanLin
              (Matrix.sampleCovResolvent (X n ω) (wn n) -
                mpStieltjesScaled 1 (γn n) (wn n) • 1)
              (WithLp.toLp 2 (fun i ↦ V n i p.2))⟫_ℂ‖}))
    ∀ᶠ n : ℕ in atTop,
      P.real {ω |
        ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
          ((if hp : 0 < pDim n then
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩
            else 0) - aU n) ≤ s - ε} ≤
      P.real {ω |
        ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
          ((if hp : 0 < pDim n then
            (Matrix.isHermitian_anisotropicSampleCov
              (Matrix.multiSpikedCovariance 1 θ (V n)) (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩
            else 0) - aU n) ≤ s} + P.real (BadHi n) := by
  intro γn aU σn η₀ En wn BadHi
  have hγn_pos : ∀ᶠ n : ℕ in atTop, 0 < γn n := hratio.eventually (Ioi_mem_nhds hγ)
  have hp_pos := eventually_pos_of_div_tendsto hγ hratio
  have haU_lim : Tendsto aU atTop (nhds (marchenkoPasturUpperEdge γ)) :=
    continuous_marchenkoPasturUpperEdge.continuousAt.tendsto.comp hratio
  have hσ_lim : Tendsto σn atTop (nhds (marchenkoPasturEdgeScale γ)) :=
    (continuousOn_marchenkoPasturEdgeScale.continuousAt (Ioi_mem_nhds hγ)).tendsto.comp hratio
  have hσ_pos : 0 < marchenkoPasturEdgeScale γ := marchenkoPasturEdgeScale_pos hγ
  have hη_lim : Tendsto η₀ atTop (nhds 0) := tendsto_natCast_rpow_of_neg (by norm_num)
  have hn23_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 3)) atTop (nhds 0) :=
    tendsto_natCast_rpow_of_neg (by norm_num)
  have hEn_lim : Tendsto En atTop (nhds (marchenkoPasturUpperEdge γ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ s * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hσ_lim).mul hn23_lim
    simpa [En] using haU_lim.add h0
  have hwn_lim : Tendsto wn atTop (nhds ((marchenkoPasturUpperEdge γ : ℝ) : ℂ)) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hEn_lim
    have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hη_lim).mul_const Complex.I
    simpa [wn] using h1.add h2
  have hwn_im : ∀ᶠ n : ℕ in atTop, 0 < (wn n).im := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have : (wn n).im = η₀ n := by simp [wn]
    rw [this]; exact Real.rpow_pos_of_pos hn0 _
  obtain ⟨hwm_lim, him_m_lim⟩ := tendsto_mul_mpStieltjesScaled_edge hγ hratio hwn_im hwn_lim
  set P_pos : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ 0 < θ j)
  set e : Fin P_pos.card ≃ P_pos := (Fintype.equivFinOfCardEq (Fintype.card_coe P_pos)).symm
  set θ_pos : Fin P_pos.card → ℝ := fun a ↦ θ (e a).val
  have hresc_lt (n : ℕ) (hn1 : 1 ≤ n) (hp : 0 < pDim n) (hγnp : 0 < γn n) (ω : Ω)
      (hQ_lt : (Matrix.isHermitian_anisotropicSampleCov
        (Matrix.multiSpikedCovariance 1 θ (V n)) (X n ω)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ < En n) :
      ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
        ((if hp' : 0 < pDim n then
          (Matrix.isHermitian_anisotropicSampleCov
            (Matrix.multiSpikedCovariance 1 θ (V n)) (X n ω)).eigenvalues₀
            ⟨0, by simpa using hp'⟩
          else 0) - aU n) ≤ s := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hσn_pos : 0 < σn n := marchenkoPasturEdgeScale_pos hγnp
    have hfac_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) / σn n :=
      div_pos (Real.rpow_pos_of_pos hn0 _) hσn_pos
    simp only [hp, ↓reduceDIte]
    have hprod : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (En n - aU n) = s := by
      dsimp only [En]; rw [add_sub_cancel_left]
      have hrp : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hn0]; norm_num
      calc ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) * (s * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3))
          = s * (σn n / σn n) *
              ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
        _ = s := by rw [div_self hσn_pos.ne', hrp, mul_one, mul_one]
    have hlt : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
        ((Matrix.isHermitian_anisotropicSampleCov
          (Matrix.multiSpikedCovariance 1 θ (V n)) (X n ω)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact hp⟩ - aU n) < s := by
      rw [← hprod]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hQ_lt (aU n)) hfac_pos
    exact hlt.le
  by_cases hcard0 : P_pos.card = 0
  · filter_upwards [eventually_ge_atTop 1, hp_pos, hV, hγn_pos,
      hEn_lim.eventually (Ioi_mem_nhds (marchenkoPasturUpperEdge_pos γ))]
      with n hn1 hp hVn hγnp hEn_pos
    refine measureReal_le_add_of_subset_union fun ω hωW ↦ ?_
    left
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hσn_pos : 0 < σn n := marchenkoPasturEdgeScale_pos hγnp
    have hfac_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) / σn n :=
      div_pos (Real.rpow_pos_of_pos hn0 _) hσn_pos
    set hW := Matrix.isHermitian_mul_conjTranspose_self (X n ω)
    have hW_le : hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ < En n := by
      have h1 : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
          (hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ - aU n) ≤ s - ε := by
        simpa only [Set.mem_ofPred_eq, hp, ↓reduceDIte] using hωW
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hfac_pos).le
      have hinv_eq : (((n : ℝ) ^ ((2 : ℝ) / 3) / σn n)⁻¹) =
          σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hn0.le]; congr 2; ring
      rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul, hinv_eq] at h2
      have hε_pos : 0 < ε * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
      dsimp only [En]; linarith
    have hE_gt : ∀ i : Fin (pDim n), hW.eigenvalues i < En n := fun i ↦ by
      let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (pDim n))))
      have hi : hW.eigenvalues i = hW.eigenvalues₀ (eqv.symm i) := by
        rw [← hW.eigenvalues_apply_equivOfCardEq (eqv.symm i), eqv.apply_symm_apply]
      rw [hi]
      exact (hW.eigenvalues₀_antitone
        (show (⟨0, by rw [Fintype.card_fin]; exact hp⟩ : Fin (Fintype.card (Fin (pDim n)))) ≤
          eqv.symm i from Nat.zero_le _)).trans_lt hW_le
    have hSec_pd :
        (bbpSecularMatrix θ_pos (Matrix.of fun i a ↦ V n i (e a).val)
          (X n ω * (X n ω)ᴴ) (En n : ℂ)).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (isHermitian_bbpSecularMatrix θ_pos _ hW (En n)) fun x hx ↦ ?_
      exfalso; apply hx; ext a; have hlt := a.isLt; omega
    exact hresc_lt n hn1 hp hγnp ω
      (eigenvalues₀_lt_anisotropicSampleCov_of_posDef_posSecular hVn hθ_gt
        (X n ω) hEn_pos hE_gt hSec_pd ⟨0, by rw [Fintype.card_fin]; exact hp⟩)
  · have hcard_pos : 0 < P_pos.card := Nat.pos_of_ne_zero hcard0
    have hθ0_pos : 0 < θ ⟨0, hr⟩ := by
      obtain ⟨a⟩ := Fin.pos_iff_nonempty.mp hcard_pos
      have ha : 0 < θ (e a).val := (Finset.mem_filter.mp (e a).property).2
      exact ha.trans_le (hanti.antitone (show (⟨0, hr⟩ : Fin r) ≤ (e a).val from Nat.zero_le _))
    have hθ0_lt : θ ⟨0, hr⟩ < Real.sqrt γ := by simpa [bbpThreshold_def] using hsub
    set cgap : ℝ := ((θ ⟨0, hr⟩)⁻¹ - (Real.sqrt γ)⁻¹) / 2
    have hcgap : 0 < cgap := by
      have hlt : (Real.sqrt γ)⁻¹ < (θ ⟨0, hr⟩)⁻¹ := inv_strictAnti₀ hθ0_pos hθ0_lt
      dsimp only [cgap]; linarith
    set errBound : ℕ → ℝ := fun n ↦
      En n * ((ε * σn n)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 180) +
        2 * Real.sqrt 2 *
          ((mpStieltjesScaled 1 (γn n) (wn n)).im + (n : ℝ) ^ (-(1 : ℝ) / 12)) +
        (n : ℝ) ^ (-(1 : ℝ) / 12)) +
      (η₀ n * ((1 + (Real.sqrt (γn n))⁻¹) / ‖wn n‖) +
        |(wn n * mpStieltjesScaled 1 (γn n) (wn n)).im|)
    have herr_lim : Tendsto errBound atTop (nhds 0) := by
      have ht1 : Tendsto (fun n : ℕ ↦ (ε * σn n)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 180))
          atTop (nhds 0) := by
        have h1 := ((hσ_lim.const_mul ε).inv₀ (mul_pos hε hσ_pos).ne')
        simpa using h1.mul (tendsto_natCast_rpow_of_neg (by norm_num : -(1 : ℝ) / 180 < 0))
      have hn12 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 12)) atTop (nhds 0) :=
        tendsto_natCast_rpow_of_neg (by norm_num)
      have ht2 : Tendsto (fun n : ℕ ↦
          2 * Real.sqrt 2 *
            ((mpStieltjesScaled 1 (γn n) (wn n)).im + (n : ℝ) ^ (-(1 : ℝ) / 12)))
          atTop (nhds 0) := by
        simpa using (him_m_lim.add hn12).const_mul (2 * Real.sqrt 2)
      have hpart1 : Tendsto (fun n : ℕ ↦
          En n * ((ε * σn n)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 180) +
            2 * Real.sqrt 2 *
              ((mpStieltjesScaled 1 (γn n) (wn n)).im + (n : ℝ) ^ (-(1 : ℝ) / 12)) +
            (n : ℝ) ^ (-(1 : ℝ) / 12))) atTop (nhds 0) := by
        simpa using hEn_lim.mul ((ht1.add ht2).add hn12)
      have hm_bnd : Tendsto (fun n : ℕ ↦ (1 + (Real.sqrt (γn n))⁻¹) / ‖wn n‖) atTop
          (nhds ((1 + (Real.sqrt γ)⁻¹) /
            ‖((marchenkoPasturUpperEdge γ : ℝ) : ℂ)‖)) :=
        (tendsto_const_nhds.add
          ((Real.continuous_sqrt.continuousAt.tendsto.comp hratio).inv₀
            (Real.sqrt_pos.mpr hγ).ne')).div
          hwn_lim.norm
          (norm_pos_iff.mpr
            (Complex.ofReal_ne_zero.mpr (marchenkoPasturUpperEdge_pos γ).ne')).ne'
      have ht3 : Tendsto (fun n : ℕ ↦ η₀ n * ((1 + (Real.sqrt (γn n))⁻¹) / ‖wn n‖))
          atTop (nhds 0) := by
        simpa using hη_lim.mul hm_bnd
      have ht4 : Tendsto (fun n : ℕ ↦ |(wn n * mpStieltjesScaled 1 (γn n) (wn n)).im|)
          atTop (nhds 0) := by
        simpa using (Complex.continuous_im.continuousAt.tendsto.comp hwm_lim).abs
      simpa [errBound] using hpart1.add (ht3.add ht4)
    have hre_lim : Tendsto (fun n : ℕ ↦ 1 + (wn n * mpStieltjesScaled 1 (γn n) (wn n)).re)
        atTop (nhds (-(Real.sqrt γ)⁻¹)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        (Complex.continuous_re.continuousAt.tendsto.comp hwm_lim)
      have hlim : (1 : ℝ) + (((-(1 + (Real.sqrt γ)⁻¹) : ℝ) : ℂ)).re = -(Real.sqrt γ)⁻¹ := by
        simp
      rwa [hlim] at h1
    have hs_off_lim :
        Tendsto (fun n : ℕ ↦ |s * σn n| * (n : ℝ) ^ (-(1 : ℝ) / 60)) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul hσ_lim).abs).mul
        (tendsto_natCast_rpow_of_neg (by norm_num : -(1 : ℝ) / 60 < 0))
    filter_upwards [eventually_ge_atTop 1, hp_pos, hV, hγn_pos, hwn_im,
      hEn_lim.eventually (Ioi_mem_nhds (marchenkoPasturUpperEdge_pos γ)),
      hs_off_lim.eventually (Iio_mem_nhds zero_lt_one),
      hre_lim.eventually
        (Ioi_mem_nhds (by linarith : -(Real.sqrt γ)⁻¹ - cgap < -(Real.sqrt γ)⁻¹)),
      herr_lim.eventually (Iio_mem_nhds
        (div_pos hcgap (mul_pos two_pos (by exact_mod_cast hcard_pos : (0 : ℝ) < P_pos.card))))]
      with n hn1 hp hVn hγnp hwn_imp hEn_pos hsoff_one hre_gt herr_lt
    refine measureReal_le_add_of_subset_union fun ω hωW ↦ ?_
    by_cases hbad : ω ∈ BadHi n
    · exact Or.inr hbad
    · left
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hσn_pos : 0 < σn n := marchenkoPasturEdgeScale_pos hγnp
      have hfac_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) / σn n :=
        div_pos (Real.rpow_pos_of_pos hn0 _) hσn_pos
      set hW := Matrix.isHermitian_mul_conjTranspose_self (X n ω)
      set ℓ : ℝ := ε * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3)
      have hℓ_pos : 0 < ℓ := by positivity
      have hηn_pos : 0 < η₀ n := Real.rpow_pos_of_pos hn0 _
      have hW_le :
          hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤ En n - ℓ := by
        have h1 : ((n : ℝ) ^ ((2 : ℝ) / 3) / σn n) *
            (hW.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ - aU n) ≤ s - ε := by
          simpa only [Set.mem_ofPred_eq, hp, ↓reduceDIte] using hωW
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hfac_pos).le
        have hinv_eq : (((n : ℝ) ^ ((2 : ℝ) / 3) / σn n)⁻¹) =
            σn n * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hn0.le]; congr 2; ring
        rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul, hinv_eq] at h2
        dsimp only [En, ℓ]; linarith
      have hmax_k (k : Fin (pDim n)) : hW.eigenvalues k ≤ En n - ℓ := by
        let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (pDim n))))
        have hk : hW.eigenvalues k = hW.eigenvalues₀ (eqv.symm k) := by
          rw [← hW.eigenvalues_apply_equivOfCardEq (eqv.symm k), eqv.apply_symm_apply]
        rw [hk]
        exact (hW.eigenvalues₀_antitone
          (show (⟨0, by rw [Fintype.card_fin]; exact hp⟩ : Fin (Fintype.card (Fin (pDim n)))) ≤
            eqv.symm k from Nat.zero_le _)).trans hW_le
      have hE_gt : ∀ k : Fin (pDim n), hW.eigenvalues k < En n := fun k ↦ by
        linarith [hmax_k k]
      have hcnt_le : (#{k : Fin (pDim n) | En n - η₀ n ≤ hW.eigenvalues k} : ℝ) ≤
          (n : ℝ) ^ ((1 : ℝ) / 36) := by
        have hsub_fin :
            Finset.univ.filter (fun k : Fin (pDim n) ↦ En n - η₀ n ≤ hW.eigenvalues k) ⊆
            Finset.univ.filter (fun k : Fin (pDim n) ↦
              hW.eigenvalues k ∈ Set.Icc (En n - η₀ n) (En n + η₀ n)) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hk ⊢
          exact ⟨hk, by linarith [hmax_k k]⟩
        have hle_c : (#{k : Fin (pDim n) | En n - η₀ n ≤ hW.eigenvalues k} : ℝ) ≤
            (#{k : Fin (pDim n) |
              hW.eigenvalues k ∈ Set.Icc (En n - η₀ n) (En n + η₀ n)} : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_fin
        have hnot_cnt : ¬ (n : ℝ) ^ ((1 : ℝ) / 36) <
            (#{k : Fin (pDim n) |
              hW.eigenvalues k ∈ Set.Icc (En n - η₀ n) (En n + η₀ n)} : ℝ) :=
          fun h ↦ hbad (Or.inl h)
        exact hle_c.trans (not_lt.mp hnot_cnt)
      have hs_lt_η : |s * σn n * (n : ℝ) ^ (-(2 : ℝ) / 3)| < η₀ n := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
        have hrp : (n : ℝ) ^ (-(1 : ℝ) / 60) * η₀ n = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
          dsimp only [η₀]; rw [← Real.rpow_add hn0]; congr 1; ring
        have hmul := mul_lt_mul_of_pos_right hsoff_one hηn_pos
        rwa [one_mul, mul_assoc, hrp] at hmul
      have hdeloc_near (j : Fin r) (k : Fin (pDim n)) (hk : En n - η₀ n ≤ hW.eigenvalues k) :
          ‖⟪hW.eigenvectorBasis k, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2 ≤
            (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) := by
        have hmem : hW.eigenvalues k ∈ Set.Icc (aU n - 2 * η₀ n) (aU n + 2 * η₀ n) := by
          have hab := abs_lt.mp hs_lt_η
          have hle := hmax_k k
          dsimp only [En] at hk hle
          exact ⟨by linarith, by linarith⟩
        by_contra hgt; push Not at hgt
        exact hbad (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j, k, hmem, hgt⟩)))
      have hiso_le (j₁ j₂ : Fin r) :
          ‖⟪WithLp.toLp 2 (fun i ↦ V n i j₁),
            Matrix.toEuclideanLin
              (Matrix.sampleCovResolvent (X n ω) (wn n) -
                mpStieltjesScaled 1 (γn n) (wn n) • 1)
              (WithLp.toLp 2 (fun i ↦ V n i j₂))⟫_ℂ‖ ≤
            (n : ℝ) ^ (-(1 : ℝ) / 12) := by
        by_contra hgt; push Not at hgt
        exact hbad (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(j₁, j₂), hgt⟩)))
      set V_pos : Matrix (Fin (pDim n)) (Fin P_pos.card) ℂ :=
        Matrix.of fun i a ↦ V n i (e a).val
      set Sec := bbpSecularMatrix θ_pos V_pos (X n ω * (X n ω)ᴴ) (En n : ℂ)
      set d : Fin P_pos.card → ℝ := fun a ↦
        (θ_pos a)⁻¹ + 1 + (wn n * mpStieltjesScaled 1 (γn n) (wn n)).re
      have hd_ge : ∀ a : Fin P_pos.card, cgap ≤ d a := fun a ↦ by
        have ha_pos : 0 < θ_pos a := (Finset.mem_filter.mp (e a).property).2
        have ha_le : θ_pos a ≤ θ ⟨0, hr⟩ :=
          hanti.antitone (show (⟨0, hr⟩ : Fin r) ≤ (e a).val from Nat.zero_le _)
        have hinv_ge : (θ ⟨0, hr⟩)⁻¹ ≤ (θ_pos a)⁻¹ := inv_anti₀ ha_pos ha_le
        dsimp only [d, cgap] at hre_gt ⊢; linarith
      have hSec_pert : ∀ a b : Fin P_pos.card,
          ‖Sec a b - Matrix.diagonal (fun k ↦ (d k : ℂ)) a b‖ ≤
            cgap / (2 * (P_pos.card : ℝ)) := fun a b ↦ by
        refine le_trans ?_ herr_lt.le
        set j₁ : Fin r := (e a).val
        set j₂ : Fin r := (e b).val
        set v₁ : EuclideanSpace ℂ (Fin (pDim n)) := WithLp.toLp 2 (fun i ↦ V n i j₁)
        set v₂ : EuclideanSpace ℂ (Fin (pDim n)) := WithLp.toLp 2 (fun i ↦ V n i j₂)
        have hV_inner :
            ⟪v₁, v₂⟫_ℂ = (1 : Matrix (Fin P_pos.card) (Fin P_pos.card) ℂ) a b := by
          have h1 : ⟪v₁, v₂⟫_ℂ = ((V n)ᴴ * V n) j₁ j₂ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            simp [v₁, v₂, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]
          rw [h1, hVn]
          by_cases hab : a = b
          · subst hab; simp [j₁, j₂]
          · have hne : j₁ ≠ j₂ := fun h ↦ hab (e.injective (Subtype.ext h))
            simp [hab, hne]
        set W₀ := X n ω * (X n ω)ᴴ
        have hSec_sub : Sec a b - Matrix.diagonal (fun k ↦ (d k : ℂ)) a b =
            (En n : ℂ) *
              ⟪v₁, Matrix.toEuclideanLin
                ((W₀ - (En n : ℂ) • 1)⁻¹ - (W₀ - wn n • 1)⁻¹) v₂⟫_ℂ +
            (En n : ℂ) *
              ⟪v₁, Matrix.toEuclideanLin
                (Matrix.sampleCovResolvent (X n ω) (wn n) -
                  mpStieltjesScaled 1 (γn n) (wn n) • 1) v₂⟫_ℂ +
            ((En n : ℂ) * mpStieltjesScaled 1 (γn n) (wn n) -
              ((wn n * mpStieltjesScaled 1 (γn n) (wn n)).re : ℂ)) * ⟪v₁, v₂⟫_ℂ := by
          have hR_entry (M : Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) :
              (V_posᴴ * M * V_pos) a b = ⟪v₁, Matrix.toEuclideanLin M v₂⟫_ℂ := by
            rw [inner_toEuclideanLin_eq_dotProduct, Matrix.mul_assoc]
            simp [V_pos, v₁, v₂, j₁, j₂, Matrix.mul_apply, Matrix.mulVec, dotProduct,
              Matrix.conjTranspose_apply]
          have hdiag_diff :
              Matrix.diagonal
                  (fun k : Fin P_pos.card ↦ (((θ_pos k)⁻¹ + 1 : ℝ) : ℂ)) a b -
                Matrix.diagonal (fun k : Fin P_pos.card ↦ (d k : ℂ)) a b =
              -((wn n * mpStieltjesScaled 1 (γn n) (wn n)).re : ℂ) * ⟪v₁, v₂⟫_ℂ := by
            rw [hV_inner]
            by_cases hab : a = b
            · subst hab
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one, d]
              push_cast; ring
            · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
          have hSec_ab : Sec a b =
              Matrix.diagonal
                  (fun k : Fin P_pos.card ↦ (((θ_pos k)⁻¹ + 1 : ℝ) : ℂ)) a b +
                (En n : ℂ) * ⟪v₁, Matrix.toEuclideanLin
                  ((W₀ - (En n : ℂ) • 1)⁻¹) v₂⟫_ℂ := by
            dsimp only [Sec]
            rw [bbpSecularMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              hR_entry]
          have hlin1 :
              ⟪v₁, Matrix.toEuclideanLin
                ((W₀ - (En n : ℂ) • 1)⁻¹ - (W₀ - wn n • 1)⁻¹) v₂⟫_ℂ =
              ⟪v₁, Matrix.toEuclideanLin ((W₀ - (En n : ℂ) • 1)⁻¹) v₂⟫_ℂ -
              ⟪v₁, Matrix.toEuclideanLin ((W₀ - wn n • 1)⁻¹) v₂⟫_ℂ := by
            rw [map_sub, LinearMap.sub_apply, inner_sub_right]
          have hlin2 :
              ⟪v₁, Matrix.toEuclideanLin
                (Matrix.sampleCovResolvent (X n ω) (wn n) -
                  mpStieltjesScaled 1 (γn n) (wn n) • 1) v₂⟫_ℂ =
              ⟪v₁, Matrix.toEuclideanLin ((W₀ - wn n • 1)⁻¹) v₂⟫_ℂ -
              mpStieltjesScaled 1 (γn n) (wn n) * ⟪v₁, v₂⟫_ℂ := by
            have h1id :
                Matrix.toEuclideanLin (1 : Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) v₂ =
                  v₂ := by ext i; simp
            rw [Matrix.sampleCovResolvent_def, map_sub, LinearMap.sub_apply, inner_sub_right,
              map_smul, LinearMap.smul_apply, inner_smul_right, h1id]
          rw [hSec_ab, hlin1, hlin2]
          linear_combination hdiag_diff
        have hbridge := norm_bilinear_resolvent_sub_uhp_le hW hℓ_pos hηn_pos (by positivity)
          hmax_k hcnt_le (fun k hk ↦ ⟨hdeloc_near j₂ k hk, hdeloc_near j₁ k hk⟩)
        have him_v (j : Fin r) :
            (⟪WithLp.toLp 2 (fun i ↦ V n i j),
              Matrix.toEuclideanLin (W₀ - wn n • 1)⁻¹
                (WithLp.toLp 2 (fun i ↦ V n i j))⟫_ℂ).im ≤
              (mpStieltjesScaled 1 (γn n) (wn n)).im + (n : ℝ) ^ (-(1 : ℝ) / 12) := by
          set vj : EuclideanSpace ℂ (Fin (pDim n)) := WithLp.toLp 2 (fun i ↦ V n i j)
          have hvj_norm : ⟪vj, vj⟫_ℂ = 1 := by
            have h1 : ⟪vj, vj⟫_ℂ = ((V n)ᴴ * V n) j j := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
              simp [vj, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]
            rw [h1, hVn, Matrix.one_apply_eq]
          have h1id :
              Matrix.toEuclideanLin (1 : Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) vj =
                vj := by ext i; simp
          have hdiff_v :
              ⟪vj, Matrix.toEuclideanLin (W₀ - wn n • 1)⁻¹ vj⟫_ℂ -
                mpStieltjesScaled 1 (γn n) (wn n) =
              ⟪vj, Matrix.toEuclideanLin
                (Matrix.sampleCovResolvent (X n ω) (wn n) -
                  mpStieltjesScaled 1 (γn n) (wn n) • 1) vj⟫_ℂ := by
            rw [Matrix.sampleCovResolvent_def, map_sub, LinearMap.sub_apply, inner_sub_right,
              map_smul, LinearMap.smul_apply, inner_smul_right, h1id, hvj_norm, mul_one]
          have h1 := (Complex.abs_im_le_norm _).trans (hiso_le j j)
          rw [← hdiff_v, Complex.sub_im] at h1
          linarith [(abs_le.mp h1).2]
        have hterm1 :
            ‖⟪v₁, Matrix.toEuclideanLin
              ((W₀ - (En n : ℂ) • 1)⁻¹ - (W₀ - wn n • 1)⁻¹) v₂⟫_ℂ‖ ≤
              (ε * σn n)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 180) +
              2 * Real.sqrt 2 *
                ((mpStieltjesScaled 1 (γn n) (wn n)).im + (n : ℝ) ^ (-(1 : ℝ) / 12)) := by
          have hrat :
              (n : ℝ) ^ ((1 : ℝ) / 36) * (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) / ℓ =
              (ε * σn n)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 180) := by
            dsimp only [ℓ]
            rw [← Real.rpow_add hn0, div_eq_mul_inv, mul_inv, mul_comm ((ε * σn n)⁻¹),
              ← mul_assoc, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0, mul_comm]
            congr 2; ring
          have him1 := him_v j₁
          have him2 := him_v j₂
          have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          calc _ ≤ (n : ℝ) ^ ((1 : ℝ) / 36) *
                (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) / ℓ +
                Real.sqrt 2 *
                  ((⟪v₁, Matrix.toEuclideanLin (W₀ - wn n • 1)⁻¹ v₁⟫_ℂ).im +
                    (⟪v₂, Matrix.toEuclideanLin (W₀ - wn n • 1)⁻¹ v₂⟫_ℂ).im) := hbridge
            _ ≤ (ε * σn n)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 180) +
                2 * Real.sqrt 2 *
                  ((mpStieltjesScaled 1 (γn n) (wn n)).im + (n : ℝ) ^ (-(1 : ℝ) / 12)) := by
                rw [hrat]; nlinarith
        have hterm3 :
            ‖((En n : ℂ) * mpStieltjesScaled 1 (γn n) (wn n) -
              ((wn n * mpStieltjesScaled 1 (γn n) (wn n)).re : ℂ)) * ⟪v₁, v₂⟫_ℂ‖ ≤
            η₀ n * ((1 + (Real.sqrt (γn n))⁻¹) / ‖wn n‖) +
              |(wn n * mpStieltjesScaled 1 (γn n) (wn n)).im| := by
          have hv_le : ‖⟪v₁, v₂⟫_ℂ‖ ≤ 1 := by
            rw [hV_inner]
            by_cases hab : a = b
            · subst hab; simp
            · simp [hab]
          have hsplit3 : (En n : ℂ) * mpStieltjesScaled 1 (γn n) (wn n) -
              ((wn n * mpStieltjesScaled 1 (γn n) (wn n)).re : ℂ) =
              ((En n : ℂ) - wn n) * mpStieltjesScaled 1 (γn n) (wn n) +
              ((wn n * mpStieltjesScaled 1 (γn n) (wn n)).im : ℂ) * Complex.I := by
            have hreim := Complex.re_add_im (wn n * mpStieltjesScaled 1 (γn n) (wn n))
            linear_combination -hreim
          rw [norm_mul]
          refine (mul_le_of_le_one_right (norm_nonneg _) hv_le).trans ?_
          rw [hsplit3]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, show (En n : ℂ) - wn n = -((η₀ n : ℂ) * Complex.I) by simp [wn],
              norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg hηn_pos.le]
            exact mul_le_mul_of_nonneg_left
              (norm_mpStieltjesScaled_le zero_lt_one hγnp hwn_imp) hηn_pos.le
          · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [hSec_sub]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hterm3)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hEn_pos.le]
        have h2 := hiso_le j₁ j₂
        nlinarith
      have hSec_pd : Sec.PosDef :=
        posDef_of_diag_add_small_entries (isHermitian_bbpSecularMatrix θ_pos _ hW (En n))
          hcgap hd_ge hSec_pert
      exact hresc_lt n hn1 hp hγnp ω
        (eigenvalues₀_lt_anisotropicSampleCov_of_posDef_posSecular hVn hθ_gt
          (X n ω) hEn_pos hE_gt hSec_pd ⟨0, by rw [Fintype.card_fin]; exact hp⟩)

/-- **Main subcritical Tracy--Widom sticking upgrade theorem**:
given an unspiked sequence `X n` with aspect ratio `pDim n / n → γ > 0` whose Airy-rescaled
largest eigenvalue converges in distribution to a continuous CDF `F`, together with finite-rank
orthonormal spike directions `V n` (`(V n)ᴴ * V n = 1` eventually) and strictly decreasing
subcritical spike strengths `-1 < θ j` with `θ 0 < bbpThreshold γ = √γ` (allowing negative
spikes `-1 < θ j < 0`), under abstract high-probability edge upper rigidity, edge eigenvalue
count, edge eigenvector delocalization, and isotropic local law at `w_n(s) = E_n(s) + i η₀ n`,
the Airy-rescaled largest eigenvalue of `(multiSpikedCovariance 1 θ (V n)).anisotropicSampleCov
(X n)` converges to the same limit `F s`. -/
theorem tendsto_spiked_bbpRescaled_of_unspiked {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ))
    {r : ℕ} (hr : 0 < r) (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n : ℕ in atTop, (V n)ᴴ * V n = 1)
    {θ : Fin r → ℝ} (hanti : StrictAnti θ) (hθ_gt : ∀ j, -1 < θ j)
    (hsub : θ ⟨0, hr⟩ < bbpThreshold γ)
    {F : ℝ → ℝ} (hF : Continuous F)
    (hunspiked : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ P.real {ω |
        ((n : ℝ) ^ ((2 : ℝ) / 3) / marchenkoPasturEdgeScale ((pDim n : ℝ) / n)) *
          ((if hp : 0 < pDim n then
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩
            else 0) - marchenkoPasturUpperEdge ((pDim n : ℝ) / n)) ≤ t})
      atTop (nhds (F t)))
    (hrigid : Tendsto (fun n : ℕ ↦ P.real {ω |
        ∃ hp : 0 < pDim n,
          marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
            (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) <
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩})
      atTop (nhds 0))
    (hcount : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ P.real {ω |
        let E := marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
          s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
        let η₀ := (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
        (n : ℝ) ^ ((1 : ℝ) / 36) <
          (#{k : Fin (pDim n) |
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
              Set.Icc (E - η₀) (E + η₀)} : ℝ)})
      atTop (nhds 0))
    (hdeloc : ∀ j : Fin r, Tendsto (fun n : ℕ ↦ P.real {ω |
        ∃ k : Fin (pDim n),
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
            Set.Icc (marchenkoPasturUpperEdge ((pDim n : ℝ) / n) -
                2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60))
              (marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
                2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)) ∧
          (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) <
            ‖⟪(Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvectorBasis k,
              WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2})
      atTop (nhds 0))
    (hiso : ∀ s : ℝ, ∀ j₁ j₂ : Fin r, Tendsto (fun n : ℕ ↦ P.real {ω |
        let E := marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
          s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
        let η₀ := (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
        let w : ℂ := (E : ℂ) + (η₀ : ℂ) * Complex.I
        (n : ℝ) ^ (-(1 : ℝ) / 12) <
          ‖⟪WithLp.toLp 2 (fun i ↦ V n i j₁),
            Matrix.toEuclideanLin
              (Matrix.sampleCovResolvent (X n ω) w -
                mpStieltjesScaled 1 ((pDim n : ℝ) / n) w • 1)
              (WithLp.toLp 2 (fun i ↦ V n i j₂))⟫_ℂ‖})
      atTop (nhds 0))
    (s : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
        ((n : ℝ) ^ ((2 : ℝ) / 3) / marchenkoPasturEdgeScale ((pDim n : ℝ) / n)) *
          ((if hp : 0 < pDim n then
            (Matrix.isHermitian_anisotropicSampleCov
              (Matrix.multiSpikedCovariance 1 θ (V n)) (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩
            else 0) - marchenkoPasturUpperEdge ((pDim n : ℝ) / n)) ≤ s})
      atTop (nhds (F s)) := by
  have hBad_deloc_lim := tendsto_measureReal_iUnion_zero hdeloc
  have hBad_iso_lim := tendsto_measureReal_iUnion_zero (ι := Fin r × Fin r) fun p ↦ hiso s p.1 p.2
  have hBadLo_lim := tendsto_measureReal_union_zero hrigid hBad_deloc_lim
  have hBadHi_lim := tendsto_measureReal_union_zero (hcount s)
    (tendsto_measureReal_union_zero hBad_deloc_lim hBad_iso_lim)
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨ε₀, hε₀, hFε⟩ :=
    Metric.continuousAt_iff.mp (hF.continuousAt (x := s)) (δ / 2) (half_pos hδ)
  set ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hε_lt : ε < ε₀ := half_lt_self hε₀
  have hF_plus : |F (s + ε) - F s| < δ / 2 := by
    simpa [Real.dist_eq] using hFε (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]; exact hε_lt)
  have hF_minus : |F (s - ε) - F s| < δ / 2 := by
    simpa [Real.dist_eq] using hFε (by
      rw [Real.dist_eq, show s - ε - s = -ε by ring, abs_neg, abs_of_pos hε]; exact hε_lt)
  have hupper_ev := eventually_spiked_cdf_le_unspiked_add
    (P := P) (X := X) hγ hratio V hV hθ_gt s hε
  have hlower_ev := eventually_unspiked_cdf_le_spiked_add
    (P := P) (X := X) hγ hratio hr V hV hanti hθ_gt hsub s hε
  have hδ4 : 0 < δ / 4 := by linarith
  have hev := hupper_ev.and (hlower_ev.and
    (((hunspiked (s + ε)).eventually (Metric.ball_mem_nhds (F (s + ε)) hδ4)).and
    (((hunspiked (s - ε)).eventually (Metric.ball_mem_nhds (F (s - ε)) hδ4)).and
    ((hBadLo_lim.eventually (Iio_mem_nhds hδ4)).and
      (hBadHi_lim.eventually (Iio_mem_nhds hδ4))))))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, fun n hn ↦ ?_⟩
  obtain ⟨hup, hlo, hb_plus, hb_minus, hblo, hbhi⟩ := hK n hn
  dsimp only at hup hlo hblo hbhi; rw [Real.dist_eq] at hb_plus hb_minus ⊢
  rw [abs_lt] at hb_plus hb_minus hF_plus hF_minus ⊢; constructor <;> linarith
end SubcriticalSticking
end ProbabilityTheory
