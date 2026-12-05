module

public import PaperLib.Probability.HypoellipticDiffusion.StationaryExistence

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gaussian Pushforward Density and Lyapunov Matrices at Zero Bulk Noise

When the bulk noise vanishes ($\gamma = 0$), a hypoelliptic linear-bulk boundary-driven Langevin
diffusion reduces to an affine Ornstein–Uhlenbeck system with linear drift matrix $A$ and boundary
diffusion covariance matrix $D$. This module proves existence of the stationary mean, the
positive-definite covariance solving the Lyapunov equation $A \Sigma + \Sigma A^\top = -D$, the
Hurwitz Lyapunov matrix solving $A Q_0 + Q_0 A^\top = -I$, and the spectral square-root
factorization $\Sigma = L L^\top$. It also defines the affine pushforward Gaussian density,
expresses the pushforward measure as a density with respect to `gaussianRefMeasure`, establishes
integrability for functions of polynomial growth, and computes coordinate partial derivatives of
the relative density.

## Main declarations

- `ProbabilityTheory.exists_stationary_mean_and_cov`: stationary mean, positive-definite
  covariance, and Hurwitz Lyapunov matrix for the zero-bulk-noise Ornstein–Uhlenbeck system.
- `ProbabilityTheory.exists_cov_factor`: spectral square-root factorization $\Sigma = L L^\top$
  with explicit inverse and precision matrix.
- `ProbabilityTheory.gaussianPushDensity`: explicit Lebesgue density of the affine pushforward of
  the unit-temperature Gaussian measure.
- `ProbabilityTheory.nessPartial_div_gaussianRefDensityX`: coordinate partial derivatives of the
  relative density `gaussianPushDensity / gaussianRefDensity`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Matrix
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

section MatrixLyapunovZeroGamma

/-- Matrix representation of a linear map on `ι → ℝ` in the standard coordinate basis. -/
noncomputable def linMat {ι : Type*} [DecidableEq ι]
    {M : (ι → ℝ) → (ι → ℝ)} (_hM : IsLinearMap ℝ M) : Matrix ι ι ℝ :=
  fun i j ↦ M (Pi.single j 1) i

lemma linMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM : IsLinearMap ℝ M) (x : ι → ℝ) :
    (linMat hM).mulVec x = M x := by
  have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hMx : M x = ∑ j : ι, x j • M (Pi.single j 1) := by
    conv_lhs => rw [hx]
    let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := hM.mk' M
    change f (∑ j : ι, x j • Pi.single j (1 : ℝ)) = ∑ j : ι, x j • f (Pi.single j 1)
    simp [map_sum, map_smul]
  ext i
  rw [hMx, Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [linMat, mul_comm]

lemma linMat_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM : IsLinearMap ℝ M)
    (hskew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0) :
    (linMat hM)ᵀ = -(linMat hM) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, linMat]
  have hdiag : ∀ k : ι, M (Pi.single k 1) k = 0 := fun k ↦ by
    simpa [Pi.single_apply] using hskew (Pi.single k 1)
  have h := hskew (Pi.single i 1 + Pi.single j 1)
  rw [hM.map_add] at h
  simp only [Pi.add_apply] at h
  have hsum : ∀ u v : ι → ℝ,
      ∑ k : ι, ((Pi.single i (1 : ℝ) : ι → ℝ) k + (Pi.single j (1 : ℝ) : ι → ℝ) k) *
        (u k + v k) = u i + v i + (u j + v j) := fun u v ↦ by
    simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, hdiag i, hdiag j] at h
  linarith

/-- Rank-one orthogonal coordinate projection matrix onto coordinate `i`. -/
noncomputable def nessProjMatX {ι : Type*} [DecidableEq ι] (i : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun j ↦ if j = i then (1 : ℝ) else 0

/-- Entry evaluation of `ProbabilityTheory.nessProjMatX`. -/
@[simp] lemma nessProjMatX_apply {ι : Type*} [DecidableEq ι] (i j k : ι) :
    nessProjMatX i j k = if j = k then (if j = i then (1 : ℝ) else 0) else 0 := by
  simp [nessProjMatX, Matrix.diagonal_apply]

lemma nessProjMatX_transpose {ι : Type*} [DecidableEq ι] (i : ι) :
    (nessProjMatX i)ᵀ = nessProjMatX i := by
  simp [nessProjMatX]

lemma nessProjMatX_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    (nessProjMatX i).mulVec x = x i • Pi.single i 1 := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [nessProjMatX, Matrix.mulVec_diagonal]
  · simp [nessProjMatX, Matrix.mulVec_diagonal, hji]

private lemma dotProduct_nessProjMatX_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (v : ι → ℝ) : v ⬝ᵥ (nessProjMatX i).mulVec v = (v i) ^ 2 := by
  rw [nessProjMatX_mulVec, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one, sq]

private lemma trace_nessProjMatX {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (nessProjMatX i).trace = 1 := by
  simp [nessProjMatX, Matrix.trace_diagonal]

lemma trace_nessProjMatX_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (M : Matrix ι ι ℝ) : (nessProjMatX i * M).trace = M i i := by
  simp [nessProjMatX, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

/-- Linear Ornstein–Uhlenbeck drift matrix `A₀ - (γ̃ / 2) (e_{i-} e_{i-}ᵀ + e_{i+} e_{i+}ᵀ)`. -/
noncomputable def ouDriftMat {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) : Matrix ι ι ℝ :=
  linMat hA₀ - (B.γTilde / 2) • (nessProjMatX B.iMinus + nessProjMatX B.iPlus)

/-- Definitional formula for `ProbabilityTheory.ouDriftMat`. -/
lemma ouDriftMat_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) :
    ouDriftMat B hA₀ =
      linMat hA₀ - (B.γTilde / 2) • (nessProjMatX B.iMinus + nessProjMatX B.iPlus) := rfl

/-- Boundary diffusion covariance matrix `γ̃ (T_- e_{i-} e_{i-}ᵀ + T_+ e_{i+} e_{i+}ᵀ)`. -/
noncomputable def ouDiffMat {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) : Matrix ι ι ℝ :=
  B.γTilde • ((B.TMinus : ℝ) • nessProjMatX B.iMinus + (B.TPlus : ℝ) • nessProjMatX B.iPlus)

/-- Definitional formula for `ProbabilityTheory.ouDiffMat`. -/
lemma ouDiffMat_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) :
    ouDiffMat B =
      B.γTilde • ((B.TMinus : ℝ) • nessProjMatX B.iMinus + (B.TPlus : ℝ) • nessProjMatX B.iPlus) :=
  rfl

lemma ouDriftMat_add_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) :
    ouDriftMat B hA₀ + (ouDriftMat B hA₀)ᵀ =
      (-B.γTilde) • (nessProjMatX B.iMinus + nessProjMatX B.iPlus) := by
  have hM : (linMat hA₀)ᵀ = -(linMat hA₀) :=
    linMat_transpose_eq_neg hA₀ B.sum_mul_A₀_eq_zero
  simp only [ouDriftMat, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
    nessProjMatX_transpose, hM]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma ouDriftMat_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) :
    (ouDriftMat B hA₀).trace = -B.γTilde := by
  have hM : (linMat hA₀)ᵀ = -(linMat hA₀) :=
    linMat_transpose_eq_neg hA₀ B.sum_mul_A₀_eq_zero
  have htrM : (linMat hA₀).trace = 0 := by
    have h1 : (linMat hA₀)ᵀ.trace = (linMat hA₀).trace := Matrix.trace_transpose _
    rw [hM, Matrix.trace_neg] at h1
    linarith
  simp only [ouDriftMat, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    trace_nessProjMatX, htrM, smul_eq_mul]
  ring

lemma ouDiffMat_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) : (ouDiffMat B)ᵀ = ouDiffMat B := by
  simp [ouDiffMat, nessProjMatX_transpose]

lemma dotProduct_ouDiffMat_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (v : ι → ℝ) :
    v ⬝ᵥ (ouDiffMat B).mulVec v =
      B.γTilde * ((B.TMinus : ℝ) * (v B.iMinus) ^ 2 + (B.TPlus : ℝ) * (v B.iPlus) ^ 2) := by
  simp only [ouDiffMat, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_nessProjMatX_mulVec, smul_eq_mul]

private lemma sym_psd_mulVec_eq_zero_of_quad_eq_zero {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hST : Sᵀ = S) (hpsd : ∀ w : ι → ℝ, 0 ≤ w ⬝ᵥ S.mulVec w)
    {v : ι → ℝ} (hv : v ⬝ᵥ S.mulVec v = 0) : S.mulVec v = 0 := by
  have hsym : ∀ u : ι → ℝ, v ⬝ᵥ S.mulVec u = u ⬝ᵥ S.mulVec v := fun u ↦ by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hST, dotProduct_comm]
  have horth : ∀ u : ι → ℝ, u ⬝ᵥ S.mulVec v = 0 := fun u ↦ by
    by_contra hne
    set b : ℝ := u ⬝ᵥ S.mulVec v
    set c : ℝ := u ⬝ᵥ S.mulVec u
    have hc : 0 ≤ c := hpsd u
    set t : ℝ := -b / (1 + c)
    have hden : 0 < 1 + c := by linarith
    have hq := hpsd (v + t • u)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, hv, hsym u] at hq
    simp only [smul_eq_mul] at hq
    have hval : 0 + t * b + (t * b + t * (t * c)) = -b ^ 2 * (2 + c) / (1 + c) ^ 2 := by
      dsimp only [t]; field_simp; ring
    rw [hval] at hq
    have hneg : -b ^ 2 * (2 + c) / (1 + c) ^ 2 < 0 := by
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      have h2c : 0 < 2 + c := by linarith
      have hden2 : 0 < (1 + c) ^ 2 := sq_pos_of_pos hden
      exact div_neg_of_neg_of_pos (by nlinarith) hden2
    linarith
  have hzero : (S.mulVec v) ⬝ᵥ (S.mulVec v) = 0 := horth (S.mulVec v)
  ext i
  have hsq : ∑ j : ι, (S.mulVec v j) ^ 2 = 0 := by simpa [dotProduct, sq] using hzero
  have hle : (S.mulVec v i) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (S.mulVec v j)) (Finset.mem_univ i)).trans_eq hsq
  simpa using (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (S.mulVec v i))))

/-- Unified Lyapunov positivity lemma for zero bulk noise: if $R = R^\top$ satisfies
$v^\top (A R + R A^\top) v \le 0$ for all $v$, then $R$ is positive semidefinite. -/
private lemma posSemidef_of_lyapunov_nonpos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (hγ : B.γ = 0)
    {R : Matrix ι ι ℝ} (hRT : Rᵀ = R)
    (hR : ∀ v : ι → ℝ, v ⬝ᵥ (ouDriftMat B hA₀ * R + R * (ouDriftMat B hA₀)ᵀ).mulVec v ≤ 0) :
    ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ R.mulVec v := by
  let A := ouDriftMat B hA₀
  let M₀ := linMat hA₀
  have hRherm : R.IsHermitian := by simpa [Matrix.IsHermitian] using hRT
  have heig_nn : ∀ i : ι, 0 ≤ hRherm.eigenvalues i := by
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨B.iMinus, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ hRherm.eigenvalues hne
    set lam : ℝ := hRherm.eigenvalues i₀
    suffices hlam : 0 ≤ lam from fun i ↦ hlam.trans (hi₀_min i (Finset.mem_univ i))
    by_contra hlt
    have hlt : lam < 0 := lt_of_not_ge hlt
    let W : Submodule ℝ (ι → ℝ) := LinearMap.ker (R.mulVecLin - lam • LinearMap.id)
    have hmemW : ∀ v : ι → ℝ, v ∈ W ↔ R.mulVec v = lam • v := fun v ↦ by
      simp [W, LinearMap.mem_ker, sub_eq_zero]
    let v₀ : ι → ℝ := ⇑(hRherm.eigenvectorBasis i₀)
    have hv₀W : v₀ ∈ W := (hmemW v₀).mpr (hRherm.mulVec_eigenvectorBasis i₀)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 : ‖hRherm.eigenvectorBasis i₀‖ = 1 :=
        hRherm.eigenvectorBasis.orthonormal.1 i₀
      have h2 : hRherm.eigenvectorBasis i₀ = 0 := by
        ext i; exact congr_fun h0 i
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    have hS_T : (-(A * R + R * Aᵀ))ᵀ = -(A * R + R * Aᵀ) := by
      simp [Matrix.transpose_add, Matrix.transpose_mul, hRT, add_comm]
    have hS_psd : ∀ w : ι → ℝ, 0 ≤ w ⬝ᵥ (-(A * R + R * Aᵀ)).mulVec w := fun w ↦ by
      rw [Matrix.neg_mulVec, dotProduct_neg]; linarith [hR w]
    have hW_bdry : ∀ v ∈ W, v B.iMinus = 0 ∧ v B.iPlus = 0 := fun v hv ↦ by
      have hRv : R.mulVec v = lam • v := (hmemW v).mp hv
      have hquad : v ⬝ᵥ (A * R + R * Aᵀ).mulVec v =
          (-lam) * B.γTilde * ((v B.iMinus) ^ 2 + (v B.iPlus) ^ 2) := by
        have h1 : v ⬝ᵥ (A * R).mulVec v = lam * (v ⬝ᵥ A.mulVec v) := by
          rw [← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have h2 : v ⬝ᵥ (R * Aᵀ).mulVec v = lam * (v ⬝ᵥ Aᵀ.mulVec v) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hRT,
            hRv, smul_dotProduct, smul_eq_mul]
        have h3 : v ⬝ᵥ A.mulVec v + v ⬝ᵥ Aᵀ.mulVec v =
            -B.γTilde * ((v B.iMinus) ^ 2 + (v B.iPlus) ^ 2) := by
          rw [← dotProduct_add, ← Matrix.add_mulVec, ouDriftMat_add_transpose,
            Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
            dotProduct_nessProjMatX_mulVec, dotProduct_nessProjMatX_mulVec, smul_eq_mul]
        rw [Matrix.add_mulVec, dotProduct_add, h1, h2, ← mul_add, h3]
        ring
      have hle := hR v
      rw [hquad] at hle
      have hc : 0 < (-lam) * B.γTilde := mul_pos (by linarith) B.γTilde_pos
      have hsum0 : (v B.iMinus) ^ 2 + (v B.iPlus) ^ 2 ≤ 0 := by nlinarith
      exact ⟨by nlinarith [sq_nonneg (v B.iMinus), sq_nonneg (v B.iPlus)],
        by nlinarith [sq_nonneg (v B.iMinus), sq_nonneg (v B.iPlus)]⟩
    have hW_M₀ : ∀ v ∈ W, M₀.mulVec v ∈ W := fun v hv ↦ by
      obtain ⟨hvm, hvp⟩ := hW_bdry v hv
      have hRv : R.mulVec v = lam • v := (hmemW v).mp hv
      have hAv : A.mulVec v = M₀.mulVec v := by
        simp [A, ouDriftMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
          nessProjMatX_mulVec, hvm, hvp, M₀]
      have hATv : Aᵀ.mulVec v = -(M₀.mulVec v) := by
        have hMT : M₀ᵀ = -M₀ := linMat_transpose_eq_neg hA₀ B.sum_mul_A₀_eq_zero
        simp [A, ouDriftMat, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
          nessProjMatX_transpose, hMT, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
          nessProjMatX_mulVec, hvm, hvp, M₀, Matrix.neg_mulVec]
      have hq0 : v ⬝ᵥ (-(A * R + R * Aᵀ)).mulVec v = 0 := by
        rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
          ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_smul, hAv,
          ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hRT, hRv, hATv]
        simp only [dotProduct_smul, smul_dotProduct, dotProduct_neg, smul_eq_mul]
        ring
      have hSv0 := sym_psd_mulVec_eq_zero_of_quad_eq_zero hS_T hS_psd hq0
      have hARv0 : (A * R + R * Aᵀ).mulVec v = 0 := by
        rw [Matrix.neg_mulVec, neg_eq_zero] at hSv0; exact hSv0
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_smul, hAv,
        ← Matrix.mulVec_mulVec, hATv, Matrix.mulVec_neg] at hARv0
      rw [hmemW]
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hARv0)).symm
    let U : Submodule ℝ (ι → ℝ) :=
      { carrier := {u | ∀ v ∈ W, u ⬝ᵥ v = 0}
        add_mem' := fun hu₁ hu₂ v hv ↦ by rw [add_dotProduct, hu₁ v hv, hu₂ v hv, add_zero]
        zero_mem' := fun v _ ↦ zero_dotProduct v
        smul_mem' := fun c _ hu v hv ↦ by rw [smul_dotProduct, hu v hv, smul_zero] }
    have hU_top : U = ⊤ := B.controllable_subspace_eq_top hA₀ hX U
      (fun v hv ↦ by simpa [single_dotProduct] using (hW_bdry v hv).1)
      (fun v hv ↦ by simpa [single_dotProduct] using (hW_bdry v hv).2)
      (fun u hu v hv ↦ by
        rw [← linMat_mulVec hA₀ u, dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose,
          linMat_transpose_eq_neg hA₀ B.sum_mul_A₀_eq_zero, Matrix.neg_mulVec, neg_dotProduct,
          dotProduct_comm]
        exact neg_eq_zero.mpr (hu (M₀.mulVec v) (hW_M₀ v hv)))
      (fun k u _ ↦ by
        have hsq0 : Real.sqrt B.γ = 0 := by rw [hγ, Real.sqrt_zero]
        rw [hsq0, zero_smul]; exact U.zero_mem)
    have hv₀_U : v₀ ∈ U := hU_top ▸ Submodule.mem_top
    have hv₀_dot : v₀ ⬝ᵥ v₀ = 0 := hv₀_U v₀ hv₀W
    have hv₀_zero : v₀ = 0 := by
      ext i
      have hsq : ∑ j : ι, (v₀ j) ^ 2 = 0 := by simpa [dotProduct, sq] using hv₀_dot
      have hle : (v₀ i) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v₀ j)) (Finset.mem_univ i)).trans_eq hsq
      simpa using (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (v₀ i))))
    exact hv₀_ne hv₀_zero
  have hRpsd : R.PosSemidef := hRherm.posSemidef_iff_eigenvalues_nonneg.mpr heig_nn
  intro v
  simpa using hRpsd.dotProduct_mulVec_nonneg v

/-- Existence of the stationary mean $m$, positive-definite covariance $\Sigma$ solving
$A \Sigma + \Sigma A^\top = -D$, and positive-definite Hurwitz Lyapunov matrix $Q_0$ solving
$A Q_0 + Q_0 A^\top = -I$ when $\gamma = 0$. -/
lemma exists_stationary_mean_and_cov {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (hγ : B.γ = 0) :
    ∃ (m : ι → ℝ) (Sig Q₀ : Matrix ι ι ℝ),
      (ouDriftMat B hA₀).mulVec m + B.τExt 0 • Pi.single B.iPlus 1 = 0 ∧
      Sigᵀ = Sig ∧ ouDriftMat B hA₀ * Sig + Sig * (ouDriftMat B hA₀)ᵀ = -ouDiffMat B ∧
      Sig.PosDef ∧
      Q₀ᵀ = Q₀ ∧ ouDriftMat B hA₀ * Q₀ + Q₀ * (ouDriftMat B hA₀)ᵀ = -(1 : Matrix ι ι ℝ) ∧
      Q₀.PosDef := by
  let A := ouDriftMat B hA₀
  let M₀ := linMat hA₀
  -- Step 1: A is injective, hence surjective, yielding stationary mean m.
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : A.mulVec v = 0 := hv
    have hq : v ⬝ᵥ (A + Aᵀ).mulVec v = 0 := by
      have h1 : v ⬝ᵥ A.mulVec v = 0 := by rw [hv', dotProduct_zero]
      have h2 : v ⬝ᵥ Aᵀ.mulVec v = 0 := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm, hv', dotProduct_zero]
      rw [Matrix.add_mulVec, dotProduct_add, h1, h2, add_zero]
    rw [ouDriftMat_add_transpose, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      dotProduct_add, dotProduct_nessProjMatX_mulVec, dotProduct_nessProjMatX_mulVec,
      smul_eq_mul] at hq
    have hsum0 : (v B.iMinus) ^ 2 + (v B.iPlus) ^ 2 = 0 := by
      have := B.γTilde_pos; nlinarith
    have hvm : v B.iMinus = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v B.iMinus), sq_nonneg (v B.iPlus)])
    have hvp : v B.iPlus = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v B.iMinus), sq_nonneg (v B.iPlus)])
    have hM₀v : M₀.mulVec v = 0 := by
      simpa [A, ouDriftMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        nessProjMatX_mulVec, hvm, hvp, M₀] using hv'
    let U : Submodule ℝ (ι → ℝ) :=
      { carrier := {u | u ⬝ᵥ v = 0}
        add_mem' := fun {a b} hu₁ hu₂ ↦ by
          change (a + b) ⬝ᵥ v = 0; rw [add_dotProduct, hu₁, hu₂, add_zero]
        zero_mem' := zero_dotProduct v
        smul_mem' := fun c {x} hu ↦ by
          change (c • x) ⬝ᵥ v = 0; rw [smul_dotProduct, hu, smul_zero] }
    have hU_top : U = ⊤ := B.controllable_subspace_eq_top hA₀ hX U
      (by simpa [U, single_dotProduct] using hvm)
      (by simpa [U, single_dotProduct] using hvp)
      (fun u _ ↦ by
        change B.A₀ u ⬝ᵥ v = 0
        rw [← linMat_mulVec hA₀ u, dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose,
          linMat_transpose_eq_neg hA₀ B.sum_mul_A₀_eq_zero, Matrix.neg_mulVec, neg_dotProduct,
          hM₀v, zero_dotProduct, neg_zero])
      (fun k u _ ↦ by
        have hsq0 : Real.sqrt B.γ = 0 := by rw [hγ, Real.sqrt_zero]
        rw [hsq0, zero_smul]; exact U.zero_mem)
    have hv_U : v ∈ U := hU_top ▸ Submodule.mem_top
    have hv_dot : v ⬝ᵥ v = 0 := hv_U
    ext i
    have hsq : ∑ j : ι, (v j) ^ 2 = 0 := by simpa [dotProduct, sq] using hv_dot
    have hle : (v i) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans_eq hsq
    simpa using (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (v i))))
  have hA_surj : Function.Surjective A.mulVecLin := LinearMap.surjective_of_injective hA_inj
  obtain ⟨m, hm⟩ := hA_surj (-(B.τExt 0 • Pi.single B.iPlus 1))
  have hm' : A.mulVec m + B.τExt 0 • Pi.single B.iPlus 1 = 0 := by
    change A.mulVec m = -(B.τExt 0 • Pi.single B.iPlus 1) at hm
    rw [hm, neg_add_cancel]
  -- Step 2: R ↦ A R + R Aᵀ is bijective on symmetric matrices.
  let Sym : Submodule ℝ (Matrix ι ι ℝ) :=
    { carrier := {R | Rᵀ = R}
      add_mem' := fun {R₁ R₂} h₁ h₂ ↦ by
        change (R₁ + R₂)ᵀ = R₁ + R₂
        have h₁' : R₁ᵀ = R₁ := h₁; have h₂' : R₂ᵀ = R₂ := h₂
        rw [Matrix.transpose_add, h₁', h₂']
      zero_mem' := Matrix.transpose_zero
      smul_mem' := fun c {R₁} h ↦ by
        change (c • R₁)ᵀ = c • R₁
        have h' : R₁ᵀ = R₁ := h
        rw [Matrix.transpose_smul, h'] }
  let Φ : Sym →ₗ[ℝ] Sym :=
    { toFun := fun R ↦ ⟨A * R.1 + R.1 * Aᵀ, by
        change (A * R.1 + R.1 * Aᵀ)ᵀ = A * R.1 + R.1 * Aᵀ
        have hRT : R.1ᵀ = R.1 := R.2
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hRT, add_comm]⟩
      map_add' := fun R₁ R₂ ↦ Subtype.ext <| by
        change A * (R₁.1 + R₂.1) + (R₁.1 + R₂.1) * Aᵀ =
          (A * R₁.1 + R₁.1 * Aᵀ) + (A * R₂.1 + R₂.1 * Aᵀ)
        simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c R ↦ Subtype.ext <| by
        change A * (c • R.1) + (c • R.1) * Aᵀ = c • (A * R.1 + R.1 * Aᵀ)
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro R hR
    have hRT : R.1ᵀ = R.1 := R.2
    have hR0 : A * R.1 + R.1 * Aᵀ = 0 := congrArg Subtype.val hR
    have hpos := posSemidef_of_lyapunov_nonpos B hA₀ hX hγ hRT
      (fun v ↦ by change v ⬝ᵥ (A * R.1 + R.1 * Aᵀ).mulVec v ≤ 0; rw [hR0]; simp)
    have hneg := posSemidef_of_lyapunov_nonpos B hA₀ hX hγ (by rw [Matrix.transpose_neg, hRT])
      (fun v ↦ by
        change v ⬝ᵥ (A * (-R.1) + (-R.1) * Aᵀ).mulVec v ≤ 0
        have h : A * (-R.1) + (-R.1) * Aᵀ = 0 := by
          rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, hR0, neg_zero]
        rw [h]; simp)
    have hquad0 : ∀ v : ι → ℝ, v ⬝ᵥ R.1.mulVec v = 0 := fun v ↦ by
      have h1 := hpos v
      have h2 : 0 ≤ -(v ⬝ᵥ R.1.mulVec v) := by
        simpa [Matrix.neg_mulVec, dotProduct_neg] using hneg v
      linarith
    apply Subtype.ext
    ext i j
    have hdiag : ∀ k : ι, R.1 k k = 0 := fun k ↦ by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hquad0 (Pi.single k 1)
    have hpol := hquad0 (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at hpol
    have hsym : R.1 j i = R.1 i j := by
      have := congr_fun (congr_fun hRT i) j; simpa using this
    simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
      hdiag i, hdiag j, hsym] at hpol
    change R.1 i j = 0; linarith
  have hΦ_surj : Function.Surjective Φ := LinearMap.surjective_of_injective hΦ_inj
  -- Step 3: Solve A Σ + Σ Aᵀ = -D and show Σ ≥ T_min I > 0.
  obtain ⟨⟨Sig, hSigMem⟩, hSigEq⟩ := hΦ_surj
    ⟨-ouDiffMat B, by
      change (-ouDiffMat B)ᵀ = -ouDiffMat B
      rw [Matrix.transpose_neg, ouDiffMat_transpose]⟩
  have hSigT : Sigᵀ = Sig := hSigMem
  have hSigLyap : A * Sig + Sig * Aᵀ = -ouDiffMat B := congrArg Subtype.val hSigEq
  set Tmin : ℝ := min (B.TMinus : ℝ) (B.TPlus : ℝ)
  have hTmin_pos : 0 < Tmin := lt_min (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero))
  have hSig_ge : ∀ v : ι → ℝ, Tmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ Sig.mulVec v := by
    let R : Matrix ι ι ℝ := Sig - Tmin • (1 : Matrix ι ι ℝ)
    have hRT : Rᵀ = R := by
      dsimp only [R]; rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hSigT]
    have hRlyap : ∀ v : ι → ℝ, v ⬝ᵥ (A * R + R * Aᵀ).mulVec v ≤ 0 := fun v ↦ by
      have heq : A * R + R * Aᵀ =
          (-B.γTilde) • (((B.TMinus : ℝ) - Tmin) • nessProjMatX B.iMinus +
            ((B.TPlus : ℝ) - Tmin) • nessProjMatX B.iPlus) := by
        have h1 : A * R + R * Aᵀ = (A * Sig + Sig * Aᵀ) - Tmin • (A + Aᵀ) := by
          dsimp only [R]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.one_mul, smul_add]
          abel
        rw [h1, hSigLyap, ouDriftMat_add_transpose]
        ext i j
        simp only [ouDiffMat, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul]
        ring
      rw [heq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_nessProjMatX_mulVec, dotProduct_nessProjMatX_mulVec, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      have h1 : 0 ≤ ((B.TMinus : ℝ) - Tmin) * (v B.iMinus) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sq_nonneg _)
      have h2 : 0 ≤ ((B.TPlus : ℝ) - Tmin) * (v B.iPlus) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (sq_nonneg _)
      have h3 : 0 < B.γTilde := B.γTilde_pos
      nlinarith
    intro v
    have h0 := posSemidef_of_lyapunov_nonpos B hA₀ hX hγ hRT hRlyap v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h0
    linarith
  have hSig_posDef : Sig.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian] using hSigT, fun v hv ↦ ?_⟩
    have hvv : 0 < v ⬝ᵥ v := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hle : (v i) ^ 2 ≤ ∑ j : ι, (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
      simpa [dotProduct, sq] using (sq_pos_of_ne_zero hi).trans_le hle
    simpa using (mul_pos hTmin_pos hvv).trans_le (hSig_ge v)
  -- Step 4: Solve A Q₀ + Q₀ Aᵀ = -1 and show Q₀ > 0.
  obtain ⟨⟨Q₀, hQ₀Mem⟩, hQ₀eq⟩ := hΦ_surj
    ⟨-(1 : Matrix ι ι ℝ), by change (-(1 : Matrix ι ι ℝ))ᵀ = -(1 : Matrix ι ι ℝ); simp⟩
  have hQ₀T : Q₀ᵀ = Q₀ := hQ₀Mem
  have hQ₀lyap : A * Q₀ + Q₀ * Aᵀ = -(1 : Matrix ι ι ℝ) := congrArg Subtype.val hQ₀eq
  have hQ₀_psd := posSemidef_of_lyapunov_nonpos B hA₀ hX hγ hQ₀T (fun v ↦ by
    rw [hQ₀lyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    have hnn : 0 ≤ ∑ i : ι, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
    simpa [dotProduct, sq] using neg_nonpos.mpr hnn)
  have hQ₀_posDef : Q₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian] using hQ₀T, fun v hv ↦ ?_⟩
    have hnn := hQ₀_psd v
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hQ0v : Q₀.mulVec v = 0 :=
      sym_psd_mulVec_eq_zero_of_quad_eq_zero hQ₀T hQ₀_psd h0.symm
    have hquad : v ⬝ᵥ (A * Q₀ + Q₀ * Aᵀ).mulVec v = 0 := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, hQ0v, Matrix.mulVec_zero,
        dotProduct_zero, zero_add, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hQ₀T, hQ0v, zero_dotProduct]
    rw [hQ₀lyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, neg_eq_zero] at hquad
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hsq : ∑ j : ι, (v j) ^ 2 = 0 := by simpa [dotProduct, sq] using hquad
    have hle : (v i) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans_eq hsq
    nlinarith [sq_pos_of_ne_zero hi]
  exact ⟨m, Sig, Q₀, hm', hSigT, hSigLyap, hSig_posDef, hQ₀T, hQ₀lyap, hQ₀_posDef⟩

/-- Spectral square-root factorization $\Sigma = L L^\top$ with explicit inverse $L_{\mathrm{inv}}$
and precision matrix $\Sigma_{\mathrm{inv}} = L_{\mathrm{inv}}^\top L_{\mathrm{inv}}$. -/
lemma exists_cov_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) :
    ∃ (L L_inv SigInv : Matrix ι ι ℝ),
      L * Lᵀ = Sig ∧ L.det ≠ 0 ∧ L_inv * L = 1 ∧ L * L_inv = 1 ∧
      SigInv = L_invᵀ * L_inv ∧ SigInvᵀ = SigInv ∧ SigInv * Sig = 1 ∧ Sig * SigInv = 1 := by
  have hH : Sig.IsHermitian := hSig.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  let d : ι → ℝ := hH.eigenvalues
  have hd_pos : ∀ i : ι, 0 < d i := fun i ↦ hSig.eigenvalues_pos i
  have hUUT : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUTU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : Sig = U * Matrix.diagonal d * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let Dsq : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  let Dinv : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  let L : Matrix ι ι ℝ := U * Dsq
  let L_inv : Matrix ι ι ℝ := Dinv * Uᵀ
  let SigInv : Matrix ι ι ℝ := L_invᵀ * L_inv
  have hDsq_mul : Dsq * Dsq = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hd_pos i).le
  have hDinv_Dsq : Dinv * Dsq = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
  have hDsq_Dinv : Dsq * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
  have hLLT : L * Lᵀ = Sig := by
    calc L * Lᵀ = (U * Dsq) * (Dsq * Uᵀ) := by
          simp [L, Dsq, Matrix.transpose_mul]
      _ = U * (Dsq * Dsq) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᵀ := by rw [hDsq_mul]
      _ = Sig := hspec.symm
  have hLinv_L : L_inv * L = 1 := by
    calc L_inv * L = Dinv * (Uᵀ * U) * Dsq := by simp only [L_inv, L, Matrix.mul_assoc]
      _ = Dinv * Dsq := by rw [hUTU, Matrix.mul_one]
      _ = 1 := hDinv_Dsq
  have hL_Linv : L * L_inv = 1 := by
    calc L * L_inv = U * (Dsq * Dinv) * Uᵀ := by simp only [L, L_inv, Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hDsq_Dinv, Matrix.mul_one]
      _ = 1 := hUUT
  have hdet : L.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hL_Linv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hSigInv_T : SigInvᵀ = SigInv := by simp [SigInv, Matrix.transpose_mul]
  have hSigInv_Sig : SigInv * Sig = 1 := by
    calc SigInv * Sig = (L_invᵀ * L_inv) * (L * Lᵀ) := by rw [hLLT]
      _ = L_invᵀ * (L_inv * L) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = L_invᵀ * Lᵀ := by rw [hLinv_L, Matrix.mul_one]
      _ = (L * L_inv)ᵀ := (Matrix.transpose_mul L L_inv).symm
      _ = 1 := by rw [hL_Linv, Matrix.transpose_one]
  have hSig_SigInv : Sig * SigInv = 1 := by
    calc Sig * SigInv = (L * Lᵀ) * (L_invᵀ * L_inv) := by rw [hLLT]
      _ = L * (Lᵀ * L_invᵀ) * L_inv := by simp only [Matrix.mul_assoc]
      _ = L * (L_inv * L)ᵀ * L_inv := by rw [← Matrix.transpose_mul]
      _ = L * L_inv := by rw [hLinv_L, Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := hL_Linv
  exact ⟨L, L_inv, SigInv, hLLT, hdet, hLinv_L, hL_Linv, rfl, hSigInv_T, hSigInv_Sig, hSig_SigInv⟩

end MatrixLyapunovZeroGamma

section AffineGaussianMeasure

/-- Affine pushforward map `z ↦ L z + m` on `ι → ℝ`. -/
noncomputable def affineFwd {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) (m : ι → ℝ) :
    (ι → ℝ) → (ι → ℝ) :=
  fun z ↦ L.mulVec z + m

/-- Pointwise evaluation of `ProbabilityTheory.affineFwd`. -/
@[simp] lemma affineFwd_apply {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) (m z : ι → ℝ) :
    affineFwd L m z = L.mulVec z + m := rfl

/-- Inverse affine map `x ↦ L_inv (x - m)` on `ι → ℝ`. -/
noncomputable def affineBwd {ι : Type*} [Fintype ι] (L_inv : Matrix ι ι ℝ) (m : ι → ℝ) :
    (ι → ℝ) → (ι → ℝ) :=
  fun x ↦ L_inv.mulVec (x - m)

/-- Pointwise evaluation of `ProbabilityTheory.affineBwd`. -/
@[simp] lemma affineBwd_apply {ι : Type*} [Fintype ι] (L_inv : Matrix ι ι ℝ) (m x : ι → ℝ) :
    affineBwd L_inv m x = L_inv.mulVec (x - m) := rfl

lemma continuous_affineFwd {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) (m : ι → ℝ) :
    Continuous (affineFwd L m) :=
  (L.mulVecLin.continuous_of_finiteDimensional).add continuous_const

private lemma continuous_affineBwd {ι : Type*} [Fintype ι] (L_inv : Matrix ι ι ℝ) (m : ι → ℝ) :
    Continuous (affineBwd L_inv m) :=
  L_inv.mulVecLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)

private lemma contDiff_affineBwd {ι : Type*} [Fintype ι] (L_inv : Matrix ι ι ℝ) (m : ι → ℝ) :
    ContDiff ℝ ∞ (affineBwd L_inv m) :=
  L_inv.mulVecLin.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma affineBwd_affineFwd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L L_inv : Matrix ι ι ℝ} (hinv : L_inv * L = 1) (m z : ι → ℝ) :
    affineBwd L_inv m (affineFwd L m z) = z := by
  simp [affineBwd, affineFwd, Matrix.mulVec_mulVec, hinv]

private lemma map_affineFwd_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hdet : L.det ≠ 0) (m : ι → ℝ) :
    Measure.map (affineFwd L m) (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal |L.det⁻¹| • (volume : Measure (ι → ℝ)) := by
  have hcomp : affineFwd L m = (fun y ↦ y + m) ∘ (Matrix.toLin' L) := rfl
  have hadd_m : Measurable (fun y : ι → ℝ ↦ y + m) :=
    (continuous_id.add continuous_const).measurable
  rw [hcomp, ← Measure.map_map hadd_m
    ((Matrix.toLin' L).continuous_of_finiteDimensional).measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, Measure.map_smul,
    (MeasureTheory.measurePreserving_add_right (volume : Measure (ι → ℝ)) m).map_eq]
  exact hadd_m.aemeasurable

/-- Lebesgue density of the affine pushforward of the unit-temperature Gaussian measure. -/
noncomputable def gaussianPushDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L L_inv : Matrix ι ι ℝ) (m : ι → ℝ) (x : ι → ℝ) : ℝ :=
  |L.det|⁻¹ * gaussianRefDensity ι 1 (affineBwd L_inv m x)

lemma gaussianPushDensity_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L L_inv : Matrix ι ι ℝ} (hdet : L.det ≠ 0) (m x : ι → ℝ) :
    0 < gaussianPushDensity L L_inv m x :=
  mul_pos (inv_pos.mpr (abs_pos.mpr hdet)) (gaussianRefDensity_pos one_ne_zero _)

lemma contDiff_gaussianPushDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L L_inv : Matrix ι ι ℝ) (m : ι → ℝ) :
    ContDiff ℝ ∞ (gaussianPushDensity L L_inv m) :=
  contDiff_const.mul ((contDiff_gaussianRefDensity 1).comp (contDiff_affineBwd L_inv m))

private lemma map_affineFwd_gaussianRefMeasure_eq_withDensity_volume
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L L_inv : Matrix ι ι ℝ} (hdet : L.det ≠ 0) (hinv : L_inv * L = 1) (m : ι → ℝ) :
    Measure.map (affineFwd L m) (gaussianRefMeasure ι 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianPushDensity L L_inv m x)) := by
  have hfwd_meas : Measurable (affineFwd L m) := (continuous_affineFwd L m).measurable
  have hbwd_meas : Measurable (affineBwd L_inv m) := (continuous_affineBwd L_inv m).measurable
  have hg1_meas : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (gaussianRefDensity ι 1 x)) :=
    ENNReal.measurable_ofReal.comp (contDiff_gaussianRefDensity 1).continuous.measurable
  have hρ_meas : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (gaussianPushDensity L L_inv m x)) :=
    ENNReal.measurable_ofReal.comp (contDiff_gaussianPushDensity L L_inv m).continuous.measurable
  ext s hs
  rw [Measure.map_apply hfwd_meas hs, gaussianRefMeasure_eq_withDensity one_ne_zero,
    withDensity_apply _ (hfwd_meas hs), withDensity_apply _ hs]
  have hcomp_meas : Measurable (fun x : ι → ℝ ↦
      ENNReal.ofReal (gaussianRefDensity ι 1 (affineBwd L_inv m x))) :=
    hg1_meas.comp hbwd_meas
  have hmul : ∫⁻ x in s, ENNReal.ofReal (gaussianPushDensity L L_inv m x) ∂volume =
      ENNReal.ofReal |L.det⁻¹| *
        ∫⁻ x in s, ENNReal.ofReal (gaussianRefDensity ι 1 (affineBwd L_inv m x)) ∂volume := by
    rw [← lintegral_const_mul _ hcomp_meas]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [gaussianPushDensity, ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)), abs_inv]
  rw [hmul, ← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul,
    ← map_affineFwd_volume hdet m,
    setLIntegral_map hs hcomp_meas hfwd_meas]
  refine setLIntegral_congr_fun (hfwd_meas hs) fun z _ ↦ ?_
  rw [affineBwd_affineFwd hinv]

lemma map_affineFwd_gaussianRefMeasure_eq_withDensity_ref
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L L_inv : Matrix ι ι ℝ} (hdet : L.det ≠ 0) (hinv : L_inv * L = 1) (m : ι → ℝ)
    {T : ℝ≥0} (hT : T ≠ 0) :
    Measure.map (affineFwd L m) (gaussianRefMeasure ι 1) =
      (gaussianRefMeasure ι T).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianPushDensity L L_inv m x / gaussianRefDensity ι T x)) := by
  rw [map_affineFwd_gaussianRefMeasure_eq_withDensity_volume hdet hinv m,
    gaussianRefMeasure_eq_withDensity hT]
  have hgT_meas : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (gaussianRefDensity ι T x)) :=
    ENNReal.measurable_ofReal.comp (contDiff_gaussianRefDensity T).continuous.measurable
  have hf_meas : Measurable (fun x : ι → ℝ ↦
      ENNReal.ofReal (gaussianPushDensity L L_inv m x / gaussianRefDensity ι T x)) :=
    ENNReal.measurable_ofReal.comp ((contDiff_gaussianPushDensity L L_inv m).continuous.div
      (contDiff_gaussianRefDensity T).continuous
      fun x ↦ (gaussianRefDensity_pos hT x).ne').measurable
  rw [← withDensity_mul volume hgT_meas hf_meas]
  congr 1
  ext x
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianRefDensity_nonneg T x),
    mul_div_cancel₀ _ (gaussianRefDensity_pos hT x).ne']

lemma hasPolynomialGrowth_comp_affineFwd {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (m : ι → ℝ) {F : (ι → ℝ) → ℝ} (hF : HasPolynomialGrowth F) :
    HasPolynomialGrowth (fun z ↦ F (affineFwd L m z)) := by
  rw [hasPolynomialGrowth_iff] at hF ⊢
  obtain ⟨C, k, hC, hb⟩ := hF
  set a : ℝ := ‖L.mulVecLin.toContinuousLinearMap‖ + ‖m‖ + 1
  have ha : 1 ≤ a := by
    have h1 := norm_nonneg L.mulVecLin.toContinuousLinearMap
    have h2 := norm_nonneg m
    dsimp only [a]; linarith
  refine ⟨C * (1 + (2 * a) ^ k), k, by positivity, fun z ↦ ?_⟩
  have hnorm : ‖affineFwd L m z‖ ≤ a * (1 + ‖z‖) := by
    calc ‖L.mulVec z + m‖ ≤ ‖L.mulVec z‖ + ‖m‖ := norm_add_le _ _
      _ ≤ ‖L.mulVecLin.toContinuousLinearMap‖ * ‖z‖ + ‖m‖ := by
          gcongr; exact L.mulVecLin.toContinuousLinearMap.le_opNorm z
      _ ≤ a * (1 + ‖z‖) := by
          dsimp only [a]
          nlinarith [norm_nonneg z, norm_nonneg L.mulVecLin.toContinuousLinearMap, norm_nonneg m]
  have hpow : ‖affineFwd L m z‖ ^ k ≤ (2 * a) ^ k * (1 + ‖z‖ ^ k) := by
    have h1 : ‖affineFwd L m z‖ ^ k ≤ (a * (1 + ‖z‖)) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm k
    have h2 : (1 + ‖z‖) ^ k ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · calc (1 + ‖z‖) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
          _ ≤ 2 ^ k * (1 + ‖z‖ ^ k) := le_mul_of_one_le_right (by positivity)
              (by linarith [pow_nonneg (norm_nonneg z) k])
      · calc (1 + ‖z‖) ^ k ≤ (2 * ‖z‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
          _ = 2 ^ k * ‖z‖ ^ k := mul_pow 2 ‖z‖ k
          _ ≤ 2 ^ k * (1 + ‖z‖ ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ‖affineFwd L m z‖ ^ k ≤ a ^ k * (1 + ‖z‖) ^ k := by rw [← mul_pow]; exact h1
      _ ≤ a ^ k * (2 ^ k * (1 + ‖z‖ ^ k)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * a) ^ k * (1 + ‖z‖ ^ k) := by rw [mul_pow]; ring
  calc ‖F (affineFwd L m z)‖ ≤ C * (1 + ‖affineFwd L m z‖ ^ k) := hb (affineFwd L m z)
    _ ≤ C * (1 + (2 * a) ^ k * (1 + ‖z‖ ^ k)) := by gcongr
    _ ≤ C * (1 + (2 * a) ^ k) * (1 + ‖z‖ ^ k) := by
        have hnn : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
        have hpa : 0 ≤ (2 * a) ^ k := by positivity
        nlinarith

lemma integrable_and_integral_withDensity_ref {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L L_inv : Matrix ι ι ℝ} (hdet : L.det ≠ 0) (hinv : L_inv * L = 1) (m : ι → ℝ)
    {T : ℝ≥0} (hT : T ≠ 0) {F : (ι → ℝ) → ℝ}
    (hF_cont : Continuous F) (hF_poly : HasPolynomialGrowth F) :
    let μ := Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)
    let f := fun x ↦ gaussianPushDensity L L_inv m x / gaussianRefDensity ι T x
    Integrable F μ ∧ Integrable (fun x ↦ F x * f x) (gaussianRefMeasure ι T) ∧
      ∫ x, F x ∂μ = ∫ x, F x * f x ∂(gaussianRefMeasure ι T) := by
  intro μ f
  have hfwd_cont : Continuous (affineFwd L m) := continuous_affineFwd L m
  have hF_comp_int : Integrable (fun z ↦ F (affineFwd L m z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (hF_cont.comp hfwd_cont)
      (hasPolynomialGrowth_comp_affineFwd L m hF_poly)
  have hF_int : Integrable F μ :=
    (integrable_map_measure hF_cont.aestronglyMeasurable hfwd_cont.aemeasurable).mpr hF_comp_int
  have hμ_eq : μ = (gaussianRefMeasure ι T).withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
    map_affineFwd_gaussianRefMeasure_eq_withDensity_ref hdet hinv m hT
  have hf_pos : ∀ x, 0 < f x := fun x ↦
    div_pos (gaussianPushDensity_pos hdet m x) (gaussianRefDensity_pos hT x)
  have hf_cont : Continuous f :=
    (contDiff_gaussianPushDensity L L_inv m).continuous.div
      (contDiff_gaussianRefDensity T).continuous fun x ↦ (gaussianRefDensity_pos hT x).ne'
  have hof_meas : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf_cont.measurable
  have hlt_top : ∀ᵐ x ∂(gaussianRefMeasure ι T), ENNReal.ofReal (f x) < ⊤ :=
    ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top
  have hFf_int : Integrable (fun x ↦ F x * f x) (gaussianRefMeasure ι T) := by
    have h := (integrable_withDensity_iff_integrable_smul' hof_meas hlt_top).mp (hμ_eq ▸ hF_int)
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf_pos x).le, mul_comm]
  have hint_eq : ∫ x, F x ∂μ = ∫ x, F x * f x ∂(gaussianRefMeasure ι T) := by
    rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul hof_meas hlt_top]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf_pos x).le, mul_comm]
  exact ⟨hF_int, hFf_int, hint_eq⟩

private lemma coordPartial_gaussianPushDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L L_inv SigInv : Matrix ι ι ℝ} (hSigInv : SigInv = L_invᵀ * L_inv) (m : ι → ℝ)
    (i : ι) (x : ι → ℝ) :
    coordPartial i (gaussianPushDensity L L_inv m) x =
      -(SigInv.mulVec (x - m) i) * gaussianPushDensity L L_inv m x := by
  have hrep : ∀ y : ι → ℝ, gaussianPushDensity L L_inv m y =
      |L.det|⁻¹ * (2 * Real.pi * (1 : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-halfSumSq (L_inv.mulVec (y - m))) := fun y ↦ by
    rw [gaussianPushDensity, affineBwd, gaussianRefDensity_eq_exp_halfSumSq one_ne_zero]
    simp only [NNReal.coe_one, div_one]; ring
  set C : ℝ := |L.det|⁻¹ * (2 * Real.pi * (1 : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2)
  have harg : ∀ t : ℝ, -halfSumSq (L_inv.mulVec (Function.update x i t - m)) =
      -(1 / 2 : ℝ) * ∑ a : ι,
        (L_inv.mulVec (x - m) a + L_inv a i * (t - x i)) ^ 2 := fun t ↦ by
    rw [halfSumSq_apply, neg_mul]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (fun r : ℝ ↦ r ^ 2) ?_
    have hupd : Function.update x i t - m = (x - m) + (t - x i) • Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hupd, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_single_one, Matrix.col_apply]
    ring
  have hd_term : ∀ a : ι, HasDerivAt
      (fun t : ℝ ↦ (L_inv.mulVec (x - m) a + L_inv a i * (t - x i)) ^ 2)
      (2 * L_inv.mulVec (x - m) a * L_inv a i) (x i) := fun a ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ L_inv.mulVec (x - m) a + L_inv a i * (t - x i))
        (L_inv a i) (x i) := by
      simpa using (((hasDerivAt_id (x i)).sub_const (x i)).const_mul (L_inv a i)).const_add
        (L_inv.mulVec (x - m) a)
    have hsq := (hasDerivAt_pow 2 (L_inv.mulVec (x - m) a + L_inv a i * (x i - x i))).comp
      (x i) hlin
    refine hsq.congr_deriv ?_
    simp [sub_self]
  have hd_arg : HasDerivAt (fun t : ℝ ↦ -halfSumSq (L_inv.mulVec (Function.update x i t - m)))
      (-(SigInv.mulVec (x - m) i)) (x i) := by
    rw [show (fun t : ℝ ↦ -halfSumSq (L_inv.mulVec (Function.update x i t - m))) =
        fun t ↦ -(1 / 2 : ℝ) * ∑ a : ι,
          (L_inv.mulVec (x - m) a + L_inv a i * (t - x i)) ^ 2 from funext harg]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hd_term a
    refine (hsum.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    rw [hSigInv, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [coordPartial_eq_deriv_update,
    show (fun t : ℝ ↦ gaussianPushDensity L L_inv m (Function.update x i t)) =
      fun t ↦ C * Real.exp (-halfSumSq (L_inv.mulVec (Function.update x i t - m))) from
      funext fun t ↦ hrep (Function.update x i t)]
  exact ((hd_arg.exp.const_mul C).congr_deriv (by
    rw [Function.update_eq_self, hrep x]; ring)).deriv

private lemma coordPartial_gaussianRefDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ≥0} (hT : T ≠ 0) (i : ι) (x : ι → ℝ) :
    coordPartial i (gaussianRefDensity ι T) x = -(x i / (T : ℝ)) * gaussianRefDensity ι T x := by
  set C : ℝ := (2 * Real.pi * (T : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2)
  have hrep : ∀ y : ι → ℝ, gaussianRefDensity ι T y = C * Real.exp (-halfSumSq y / (T : ℝ)) :=
    fun y ↦ gaussianRefDensity_eq_exp_halfSumSq hT y
  have hupd : ∀ t : ℝ, -halfSumSq (Function.update x i t) / (T : ℝ) =
      (-halfSumSq x + (1 / 2 : ℝ) * (x i) ^ 2) / (T : ℝ) - (1 / (2 * (T : ℝ))) * t ^ 2 := fun t ↦ by
    have hsum : ∑ j : ι, (Function.update x i t j) ^ 2 =
        (∑ j : ι, (x j) ^ 2) - (x i) ^ 2 + t ^ 2 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (Function.update x i t j) ^ 2)
        (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (x j) ^ 2) (Finset.mem_univ i)
      have her : ∑ j ∈ Finset.univ.erase i, (Function.update x i t j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, her] at h1; linarith
    simp only [halfSumSq_apply, hsum]
    have hT0 : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hT
    field_simp; ring
  have hd_arg : HasDerivAt (fun t : ℝ ↦ -halfSumSq (Function.update x i t) / (T : ℝ))
      (-(x i / (T : ℝ))) (x i) := by
    rw [show (fun t : ℝ ↦ -halfSumSq (Function.update x i t) / (T : ℝ)) =
        fun t ↦ (-halfSumSq x + (1 / 2 : ℝ) * (x i) ^ 2) / (T : ℝ) -
          (1 / (2 * (T : ℝ))) * t ^ 2 from funext hupd]
    have hsq := ((hasDerivAt_pow 2 (x i)).const_mul (1 / (2 * (T : ℝ)))).const_sub
      ((-halfSumSq x + (1 / 2 : ℝ) * (x i) ^ 2) / (T : ℝ))
    refine hsq.congr_deriv ?_
    have hT0 : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hT
    field_simp; ring
  rw [coordPartial_eq_deriv_update,
    show (fun t : ℝ ↦ gaussianRefDensity ι T (Function.update x i t)) =
      fun t ↦ C * Real.exp (-halfSumSq (Function.update x i t) / (T : ℝ)) from
      funext fun t ↦ hrep (Function.update x i t)]
  exact ((hd_arg.exp.const_mul C).congr_deriv (by
    rw [Function.update_eq_self, hrep x]; ring)).deriv

lemma nessPartial_div_gaussianRefDensityX {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L L_inv SigInv : Matrix ι ι ℝ} (hSigInv : SigInv = L_invᵀ * L_inv) (m : ι → ℝ)
    {T : ℝ≥0} (hT : T ≠ 0) (i : ι) (x : ι → ℝ) :
    coordPartial i (fun y ↦ gaussianPushDensity L L_inv m y / gaussianRefDensity ι T y) x =
      (x i / (T : ℝ) - SigInv.mulVec (x - m) i) *
        (gaussianPushDensity L L_inv m x / gaussianRefDensity ι T x) := by
  have hupd_diff : Differentiable ℝ (Function.update x i) := by
    have hfun : Function.update x i = fun t : ℝ ↦ x + (t - x i) • Pi.single i (1 : ℝ) :=
      funext fun t ↦ by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
    rw [hfun]
    exact (differentiable_const x).add
      ((differentiable_id.sub (differentiable_const _)).smul_const _)
  have hd1 : HasDerivAt (fun t : ℝ ↦ gaussianPushDensity L L_inv m (Function.update x i t))
      (coordPartial i (gaussianPushDensity L L_inv m) x) (x i) := by
    rw [coordPartial_eq_deriv_update]
    exact (((contDiff_gaussianPushDensity L L_inv m).differentiable (by simp)).comp
      hupd_diff (x i)).hasDerivAt
  have hd2 : HasDerivAt (fun t : ℝ ↦ gaussianRefDensity ι T (Function.update x i t))
      (coordPartial i (gaussianRefDensity ι T) x) (x i) := by
    rw [coordPartial_eq_deriv_update]
    exact (((contDiff_gaussianRefDensity T).differentiable (by simp)).comp
      hupd_diff (x i)).hasDerivAt
  have hgpos : gaussianRefDensity ι T (Function.update x i (x i)) ≠ 0 := by
    rw [Function.update_eq_self]; exact (gaussianRefDensity_pos hT x).ne'
  rw [coordPartial_eq_deriv_update, (hd1.fun_div hd2 hgpos).deriv, Function.update_eq_self,
    coordPartial_gaussianPushDensity hSigInv, coordPartial_gaussianRefDensity hT]
  have hgn : gaussianRefDensity ι T x ≠ 0 := (gaussianRefDensity_pos hT x).ne'
  field_simp; ring

end AffineGaussianMeasure

end ProbabilityTheory
