module

public import PaperLib.Probability.SpikedSampleCovariance.MasterEquation
public import PaperLib.Probability.SpikedSampleCovariance.PhaseTransition
public import Mathlib.Probability.Moments.SubGaussian

import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Moments.MatrixConcentration
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# Non-Asymptotic Concentration, Spectral Stability, and Principal Subspace Recovery

This module connects the deterministic rank-one perturbation, Marchenko–Pastur, and
Baik–Ben Arous–Péché (BBP) theory of spiked covariance operators to finite-sample concentration of
random sample covariance and empirical second-moment matrices:

1. **Deterministic perturbation, Davis–Kahan recovery, and BBP resolvent localization**:
   two-sided coloring stability `‖L S L - Σ‖ ≤ (σSq + θ) ‖S - 1‖` and Weyl eigenvalue bounds,
   sharp rank-one Davis–Kahan top-eigenvector cosine and `L²` alignment bounds over `ℝ` or `ℂ`,
   and quantitative BBP outlier localization from resolvent quadratic form concentration above the
   Marchenko–Pastur bulk edge.
2. **Volumetric unit-sphere nets and sign-free bilinear discretization**:
   existence of finite `ε`-nets on the Euclidean unit spheres in `ℝ^p` and `ℝ^n` of cardinality at
   most `(1 + 2 / ε)^|p|` and `(1 + 2 / ε)^|n|` discretizing the `L2Operator` norm via the
   sign-free bilinear maximum `(1 - 2 ε)⁻¹ max_{(u₀, w₀)} ⟪u₀, Z w₀⟫_ℝ`.
3. **Sub-Gaussian tail bounds and finite-sample high-probability spiked recovery**:
   non-asymptotic `2 exp(-t²)` operator-norm tail bounds for linearly colored sub-Gaussian sample
   covariance matrices (under both `HasSubgaussianMGF` and explicit MGF integral hypotheses), and
   simultaneous Chebyshev–Weyl–Davis–Kahan outlier eigenvalue, bulk eigenvalue, and principal
   eigenvector recovery for `TauCeti.sampleSecondMoment` under fourth-moment hypotheses.

## Main declarations

* `Matrix.l2_opNorm_spikedSampleMatrix_sub_spikedCovariance_le`,
  `Matrix.abs_eigenvalues₀_spikedSampleMatrix_sub_le`: operator-norm and Weyl sorted-eigenvalue
  stability of `Matrix.spikedSampleMatrix` around `Matrix.spikedCovariance`.
* `Matrix.one_sub_mul_norm_sub_sq_div_sq_le_norm_star_dotProduct`,
  `Matrix.exists_norm_eq_one_and_norm_smul_sub_le_of_top_eigenvector`,
  `Matrix.min_norm_sub_le_of_top_eigenvector`: rank-one Davis–Kahan cosine lower bound and
  unit-phase / sign-resolved `L²` recovery for top eigenvectors.
* `ProbabilityTheory.abs_sub_bbpOutlier_le_sq_mul_mul_norm`,
  `ProbabilityTheory.abs_sub_bbpOutlier_le_pow_three_mul_norm`: deterministic BBP outlier
  localization from resolvent concentration on `(a_+(γ), Λ]`.
* `Matrix.exists_finset_sphere_nets_l2_opNorm_le_sup`: volumetric sphere nets and sign-free
  bilinear discretization of the rectangular Euclidean operator norm.
* `Matrix.l2_opNorm_sampleCovariance_spikedColoring_le`,
  `ProbabilityTheory.measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le`,
  `ProbabilityTheory.measure_l2_opNorm_sampleCovariance_spikedColoring_gt_le`,
  `ProbabilityTheory.measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le_of_mgf`,
  `ProbabilityTheory.measure_l2_opNorm_sampleCovariance_spikedColoring_gt_le_of_mgf`:
  sub-Gaussian operator-norm tail bounds for `Matrix.sampleCovariance` after spiked coloring.
* `ProbabilityTheory.one_sub_le_measure_spiked_sampleSecondMoment_recovery`,
  `ProbabilityTheory.one_sub_le_measureReal_spiked_sampleSecondMoment_recovery`: simultaneous
  high-probability outlier eigenvalue, bulk eigenvalue, and top-eigenvector recovery for
  `TauCeti.sampleSecondMoment`.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### Deterministic operator-norm stability, Weyl bounds, and rank-one Davis–Kahan recovery -/

namespace Matrix

section DeterministicPerturbation

open scoped Matrix.Norms.L2Operator

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

/-- For `0 ≤ σSq`, `0 ≤ θ`, unit `v`, and any matrix `S : Matrix p p 𝕜`, two-sided coloring
perturbation around `Matrix.spikedCovariance σSq θ v` satisfies
`‖spikedSampleMatrix σSq θ v S - spikedCovariance σSq θ v‖ ≤ (σSq + θ) * ‖S - 1‖`. -/
theorem l2_opNorm_spikedSampleMatrix_sub_spikedCovariance_le {σSq θ : ℝ} {v : p → 𝕜}
    (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (S : Matrix p p 𝕜) :
    ‖spikedSampleMatrix σSq θ v S - spikedCovariance σSq θ v‖ ≤ (σSq + θ) * ‖S - 1‖ := by
  rcases isEmpty_or_nonempty p with _ | _
  · simp [Finset.univ_eq_empty] at hv
  have hσθ : 0 ≤ σSq + θ := add_nonneg hσ hθ
  set L : Matrix p p 𝕜 := spikedColoring σSq θ v
  have hdiff : spikedSampleMatrix σSq θ v S - spikedCovariance σSq θ v = L * (S - 1) * L := by
    rw [← spikedSampleMatrix_one hσ hσθ hv, spikedSampleMatrix_def, spikedSampleMatrix_def,
      ← sub_mul, ← mul_sub]
  calc
    ‖spikedSampleMatrix σSq θ v S - spikedCovariance σSq θ v‖
      = ‖L * (S - 1) * L‖ := by rw [hdiff]
    _ ≤ ‖L * (S - 1)‖ * ‖L‖ := norm_mul_le _ _
    _ ≤ ‖L‖ * ‖S - 1‖ * ‖L‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg L)
    _ = ‖L‖ ^ 2 * ‖S - 1‖ := by ring
    _ = (σSq + θ) * ‖S - 1‖ := by
        rw [l2_opNorm_spikedColoring_of_nonneg hσ hθ hv, Real.sq_sqrt hσθ]

/-- Weyl eigenvalue stability for `Matrix.spikedSampleMatrix`: for `0 ≤ σSq`, `0 ≤ θ`, unit `v`,
and Hermitian `S : Matrix p p 𝕜`, every sorted eigenvalue differs from the corresponding population
eigenvalue of `Matrix.spikedCovariance σSq θ v` by at most `(σSq + θ) * ‖S - 1‖`. -/
theorem abs_eigenvalues₀_spikedSampleMatrix_sub_le {σSq θ : ℝ} {v : p → 𝕜} {S : Matrix p p 𝕜}
    (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hS : S.IsHermitian)
    (k : Fin (Fintype.card p)) :
    |(isHermitian_spikedSampleMatrix σSq θ v hS).eigenvalues₀ k -
        (isHermitian_spikedCovariance σSq θ v).eigenvalues₀ k| ≤
      (σSq + θ) * ‖S - 1‖ :=
  ((isHermitian_spikedSampleMatrix σSq θ v hS).abs_eigenvalues₀_sub_le_norm
    (isHermitian_spikedCovariance σSq θ v) k).trans
    (l2_opNorm_spikedSampleMatrix_sub_spikedCovariance_le hσ hθ hv S)

end DeterministicPerturbation

section DavisKahan

open scoped Matrix.Norms.L2Operator

private lemma sum_norm_sq_orthog_add {𝕜 p : Type*} [RCLike 𝕜] [Fintype p]
    {w v : p → 𝕜} (hvw : star v ⬝ᵥ w = 0) (c₁ c₂ : 𝕜) :
    ∑ i, ‖(c₁ • w + c₂ • v) i‖ ^ 2 =
      ‖c₁‖ ^ 2 * (∑ i, ‖w i‖ ^ 2) + ‖c₂‖ ^ 2 * (∑ i, ‖v i‖ ^ 2) := by
  have hwv : star w ⬝ᵥ v = 0 := by
    have hswap : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by rw [star_dotProduct, dotProduct_comm]
    rw [hswap, hvw, star_zero]
  have hc (z : 𝕜) : star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  apply RCLike.ofReal_injective (K := 𝕜)
  calc
    ((∑ i, ‖(c₁ • w + c₂ • v) i‖ ^ 2 : ℝ) : 𝕜)
      = star (c₁ • w + c₂ • v) ⬝ᵥ (c₁ • w + c₂ • v) :=
          (star_dotProduct_self_eq_sum_norm_sq _).symm
    _ = (star c₁ * c₁) * (star w ⬝ᵥ w) + (star c₂ * c₂) * (star v ⬝ᵥ v) := by
          simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, hvw, hwv, smul_eq_mul, mul_zero, add_zero, zero_add]
          ring
    _ = ((‖c₁‖ ^ 2 * (∑ i, ‖w i‖ ^ 2) + ‖c₂‖ ^ 2 * (∑ i, ‖v i‖ ^ 2) : ℝ) : 𝕜) := by
          rw [hc c₁, hc c₂, star_dotProduct_self_eq_sum_norm_sq,
            star_dotProduct_self_eq_sum_norm_sq]
          push_cast; rfl

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p] [Nonempty p]

private lemma norm_orthog_proj_top_eigenvector_le (σSq : ℝ) {θ : ℝ} (hθ : 0 < θ) {v : p → 𝕜}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) {MHat : Matrix p p 𝕜} (hM : MHat.IsHermitian) {uHat : p → 𝕜}
    (hu_norm : ∑ i, ‖uHat i‖ ^ 2 = 1)
    (hu_eig : MHat *ᵥ uHat = ((hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) : 𝕜) • uHat) :
    ‖star v ⬝ᵥ uHat‖ ^ 2 + ‖WithLp.toLp 2 (uHat - (star v ⬝ᵥ uHat) • v)‖ ^ 2 = 1 ∧
      ‖WithLp.toLp 2 (uHat - (star v ⬝ᵥ uHat) • v)‖ ≤
        2 * ‖MHat - spikedCovariance σSq θ v‖ / θ := by
  set M₀ : Matrix p p 𝕜 := spikedCovariance σSq θ v
  set ε : ℝ := ‖MHat - M₀‖
  set α : 𝕜 := star v ⬝ᵥ uHat
  set w : p → 𝕜 := uHat - α • v
  set lam₀ : ℝ := hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hvv : star v ⬝ᵥ v = 1 := by
    rw [star_dotProduct_self_eq_sum_norm_sq, hv, RCLike.ofReal_one]
  have hvw : star v ⬝ᵥ w = 0 := by
    dsimp only [w, α]; rw [dotProduct_sub, dotProduct_smul, hvv, smul_eq_mul, mul_one, sub_self]
  have hw_sq : ‖WithLp.toLp 2 w‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  have hpyth : ‖α‖ ^ 2 + ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by
    have hsum := sum_norm_sq_orthog_add hvw 1 α
    have h1w : (1 : 𝕜) • w + α • v = uHat := by dsimp only [w]; rw [one_smul]; abel
    rw [h1w, hu_norm, hv, norm_one, one_pow, one_mul, mul_one] at hsum
    linarith [hw_sq]
  refine ⟨hpyth, ?_⟩
  have hw_le_one : ‖WithLp.toLp 2 w‖ ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith [sq_nonneg ‖α‖])
  by_cases hε_lt : ε < θ / 2
  · set c₁ : 𝕜 := ((lam₀ - σSq : ℝ) : 𝕜)
    set c₂ : 𝕜 := ((lam₀ - σSq - θ : ℝ) : 𝕜) * α
    have hres : (MHat - M₀) *ᵥ uHat = c₁ • w + c₂ • v := by
      rw [sub_mulVec, hu_eig, spikedCovariance_mulVec]
      dsimp only [c₁, c₂, w, α]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have horth_res :
        (lam₀ - σSq) ^ 2 * ∑ i, ‖w i‖ ^ 2 ≤ ∑ i, ‖((MHat - M₀) *ᵥ uHat) i‖ ^ 2 := by
      have hc₁_sq : ‖c₁‖ ^ 2 = (lam₀ - σSq) ^ 2 := by
        dsimp only [c₁]; rw [RCLike.norm_ofReal, sq_abs]
      rw [hres, sum_norm_sq_orthog_add hvw c₁ c₂, hc₁_sq]
      nlinarith [sq_nonneg ‖c₂‖, hv]
    have hact_le : ∑ i, ‖((MHat - M₀) *ᵥ uHat) i‖ ^ 2 ≤ ε ^ 2 := by
      let uE : EuclideanSpace 𝕜 p := WithLp.toLp 2 uHat
      have huE_norm : ‖uE‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
          (by rw [EuclideanSpace.norm_sq_eq, hu_norm, one_pow])
      have hmul_le := l2_opNorm_mulVec (MHat - M₀) uE
      rw [huE_norm, mul_one] at hmul_le
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul_le 2
      rw [EuclideanSpace.norm_sq_eq] at hsq
      exact hsq
    have hweyl := hM.abs_eigenvalues₀_sub_le_norm (isHermitian_spikedCovariance σSq θ v)
      ⟨0, Fintype.card_pos⟩
    rw [eigenvalues₀_spikedCovariance_zero σSq hv hθ.le] at hweyl
    have hgap_pos : θ / 2 < lam₀ - σSq := by linarith [(abs_le.mp hweyl).1]
    have hprod_sq : ((lam₀ - σSq) * ‖WithLp.toLp 2 w‖) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow, hw_sq]; exact horth_res.trans hact_le
    have hprod_le : (lam₀ - σSq) * ‖WithLp.toLp 2 w‖ ≤ ε :=
      (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mp hprod_sq
    have hhalf_le : θ / 2 * ‖WithLp.toLp 2 w‖ ≤ ε :=
      (mul_le_mul_of_nonneg_right hgap_pos.le (norm_nonneg _)).trans hprod_le
    rw [le_div_iff₀ hθ]
    linarith
  · push Not at hε_lt
    exact hw_le_one.trans ((le_div_iff₀ hθ).mpr (by linarith))

/-- Rank-one Davis–Kahan cosine bound: for `σSq : ℝ`, `0 < θ`, unit `v`, Hermitian `MHat`, and any
unit top eigenvector `uHat` of `MHat`,
`1 - 4 * ‖MHat - spikedCovariance σSq θ v‖ ^ 2 / θ ^ 2 ≤ ‖star v ⬝ᵥ uHat‖`. -/
theorem one_sub_mul_norm_sub_sq_div_sq_le_norm_star_dotProduct (σSq : ℝ) {θ : ℝ} (hθ : 0 < θ)
    {v : p → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) {MHat : Matrix p p 𝕜} (hM : MHat.IsHermitian)
    {uHat : p → 𝕜} (hu_norm : ∑ i, ‖uHat i‖ ^ 2 = 1)
    (hu_eig : MHat *ᵥ uHat = ((hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) : 𝕜) • uHat) :
    1 - 4 * ‖MHat - spikedCovariance σSq θ v‖ ^ 2 / θ ^ 2 ≤ ‖star v ⬝ᵥ uHat‖ := by
  obtain ⟨hpyth, hw_le⟩ :=
    norm_orthog_proj_top_eigenvector_le σSq hθ hv hM hu_norm hu_eig
  set α : 𝕜 := star v ⬝ᵥ uHat
  set w : p → 𝕜 := uHat - α • v
  have hα_le_one : ‖α‖ ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith [sq_nonneg ‖WithLp.toLp 2 w‖])
  have h1_sub : 1 - ‖α‖ ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by nlinarith [norm_nonneg α]
  have hw_sq_le : ‖WithLp.toLp 2 w‖ ^ 2 ≤
      4 * ‖MHat - spikedCovariance σSq θ v‖ ^ 2 / θ ^ 2 := by
    calc
      ‖WithLp.toLp 2 w‖ ^ 2 ≤ (2 * ‖MHat - spikedCovariance σSq θ v‖ / θ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      _ = 4 * ‖MHat - spikedCovariance σSq θ v‖ ^ 2 / θ ^ 2 := by ring
  exact sub_le_comm.mp (h1_sub.trans hw_sq_le)

/-- Rank-one Davis–Kahan phase-aligned `L²` recovery: for `σSq : ℝ`, `0 < θ`, unit `v`, Hermitian
`MHat`, and any unit top eigenvector `uHat` of `MHat`, there exists `c : 𝕜` with `‖c‖ = 1` such
that `‖WithLp.toLp 2 (c • uHat - v)‖ ≤ 2 * √2 * ‖MHat - spikedCovariance σSq θ v‖ / θ`. -/
theorem exists_norm_eq_one_and_norm_smul_sub_le_of_top_eigenvector (σSq : ℝ) {θ : ℝ} (hθ : 0 < θ)
    {v : p → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) {MHat : Matrix p p 𝕜} (hM : MHat.IsHermitian)
    {uHat : p → 𝕜} (hu_norm : ∑ i, ‖uHat i‖ ^ 2 = 1)
    (hu_eig : MHat *ᵥ uHat = ((hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) : 𝕜) • uHat) :
    ∃ c : 𝕜, ‖c‖ = 1 ∧
      ‖WithLp.toLp 2 (c • uHat - v)‖ ≤
        2 * Real.sqrt 2 * ‖MHat - spikedCovariance σSq θ v‖ / θ := by
  have hcos := one_sub_mul_norm_sub_sq_div_sq_le_norm_star_dotProduct σSq hθ hv hM hu_norm hu_eig
  set α : 𝕜 := star v ⬝ᵥ uHat
  let c : 𝕜 := if α = 0 then 1 else star α / (‖α‖ : 𝕜)
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]; split_ifs with hα
    · exact norm_one
    · rw [norm_div, norm_star, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg α),
        div_self (norm_ne_zero_iff.mpr hα)]
  have hcα : c * α = (‖α‖ : 𝕜) := by
    dsimp only [c]; split_ifs with hα
    · simp [hα]
    · have hnorm_ne : (‖α‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
      rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, sq,
        mul_div_cancel_right₀ _ hnorm_ne]
  refine ⟨c, hc_norm, ?_⟩
  have hdist_sq : ‖WithLp.toLp 2 (c • uHat - v)‖ ^ 2 = 2 * (1 - ‖α‖) := by
    rw [EuclideanSpace.norm_sq_eq]
    apply RCLike.ofReal_injective (K := 𝕜)
    have hcu_norm : star (c • uHat) ⬝ᵥ (c • uHat) = 1 := by
      rw [star_dotProduct_self_eq_sum_norm_sq]
      have hsum : ∑ i, ‖(c • uHat) i‖ ^ 2 = 1 := by
        simp_rw [Pi.smul_apply, norm_smul, hc_norm, one_mul]; exact hu_norm
      rw [hsum, RCLike.ofReal_one]
    have hvv : star v ⬝ᵥ v = 1 := by
      rw [star_dotProduct_self_eq_sum_norm_sq, hv, RCLike.ofReal_one]
    have hvcu : star v ⬝ᵥ (c • uHat) = (‖α‖ : 𝕜) := by rw [dotProduct_smul, smul_eq_mul, hcα]
    have hcuv : star (c • uHat) ⬝ᵥ v = (‖α‖ : 𝕜) := by
      have hswap : star (c • uHat) ⬝ᵥ v = star (star v ⬝ᵥ (c • uHat)) := by
        rw [star_dotProduct, dotProduct_comm]
      rw [hswap, hvcu, RCLike.star_def, RCLike.conj_ofReal]
    calc
      ((∑ i, ‖(c • uHat - v) i‖ ^ 2 : ℝ) : 𝕜)
        = star (c • uHat - v) ⬝ᵥ (c • uHat - v) :=
            (star_dotProduct_self_eq_sum_norm_sq _).symm
      _ = star (c • uHat) ⬝ᵥ (c • uHat) - star (c • uHat) ⬝ᵥ v -
            star v ⬝ᵥ (c • uHat) + star v ⬝ᵥ v := by
            rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
      _ = ((2 * (1 - ‖α‖) : ℝ) : 𝕜) := by rw [hcu_norm, hcuv, hvcu, hvv]; push_cast; ring
  set B : ℝ := 2 * Real.sqrt 2 * ‖MHat - spikedCovariance σSq θ v‖ / θ
  have hB_nonneg : 0 ≤ B := div_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hθ.le
  have hsub_le : 1 - ‖α‖ ≤ 4 * ‖MHat - spikedCovariance σSq θ v‖ ^ 2 / θ ^ 2 :=
    sub_le_comm.mp hcos
  have hsq_le : ‖WithLp.toLp 2 (c • uHat - v)‖ ^ 2 ≤ B ^ 2 := by
    have htwo : 2 * (1 - ‖α‖) ≤ 2 * (4 * ‖MHat - spikedCovariance σSq θ v‖ ^ 2 / θ ^ 2) :=
      mul_le_mul_of_nonneg_left hsub_le zero_le_two
    have hB_sq : B ^ 2 = 2 * (4 * ‖MHat - spikedCovariance σSq θ v‖ ^ 2 / θ ^ 2) := by
      dsimp only [B]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
    rw [hdist_sq, hB_sq]; exact htwo
  exact (sq_le_sq₀ (norm_nonneg _) hB_nonneg).mp hsq_le

/-- Real rank-one Davis–Kahan top-eigenvector recovery: over `ℝ`, for `σSq : ℝ`, `0 < θ`, unit `v`,
symmetric `MHat`, and any unit top eigenvector `uHat` of `MHat`,
`min ‖uHat - v‖₂ ‖-uHat - v‖₂ ≤ 2 * √2 * ‖MHat - spikedCovariance σSq θ v‖ / θ`. -/
theorem min_norm_sub_le_of_top_eigenvector (σSq : ℝ) {θ : ℝ} (hθ : 0 < θ) {v : p → ℝ}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) {MHat : Matrix p p ℝ} (hM : MHat.IsHermitian) {uHat : p → ℝ}
    (hu_norm : ∑ i, ‖uHat i‖ ^ 2 = 1)
    (hu_eig : MHat *ᵥ uHat = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • uHat) :
    min ‖WithLp.toLp 2 (uHat - v)‖ ‖WithLp.toLp 2 (-uHat - v)‖ ≤
      2 * Real.sqrt 2 * ‖MHat - spikedCovariance σSq θ v‖ / θ := by
  obtain ⟨c, hc, hbound⟩ :=
    exists_norm_eq_one_and_norm_smul_sub_le_of_top_eigenvector σSq hθ hv hM hu_norm hu_eig
  rcases abs_eq (zero_le_one' ℝ) |>.mp (Real.norm_eq_abs c ▸ hc) with rfl | rfl
  · rw [one_smul] at hbound; exact (min_le_left _ _).trans hbound
  · rw [neg_one_smul] at hbound; exact (min_le_right _ _).trans hbound

end DavisKahan

/-! ### Volumetric unit-sphere covering and sign-free bilinear operator-norm discretization -/

section BilinearSphereNet

open scoped Matrix.Norms.L2Operator

private lemma exists_mem_of_isCover_sphere {q : Type*} [Fintype q] [Nonempty q] {η : ℝ≥0}
    {N : Finset (EuclideanSpace ℝ q)}
    (hcov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ q) 1) N) : N.Nonempty := by
  classical
  let eq : EuclideanSpace ℝ q := EuclideanSpace.single (Classical.arbitrary q) 1
  have heq_norm : ‖eq‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [EuclideanSpace.norm_sq_eq]; simp [eq, EuclideanSpace.single])
  obtain ⟨u₀, hu₀, -⟩ := hcov.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr heq_norm)
  exact ⟨u₀, hu₀⟩

/-- Volumetric unit-sphere covering and sign-free bilinear discretization of the rectangular
Euclidean operator norm: for nonempty finite `p` and `n` and `0 < ε < 1 / 2`, there exist finite
subsets `Np ⊆ S^{|p|-1}` and `Nn ⊆ S^{|n|-1}` of cardinalities at most `(1 + 2 / ε) ^ |p|` and
`(1 + 2 / ε) ^ |n|` with `(Np ×ˢ Nn).Nonempty` such that every `Z : Matrix p n ℝ` satisfies
`‖Z‖ ≤ (1 - 2 * ε)⁻¹ * max_{(u₀, w₀) ∈ Np ×ˢ Nn} ⟪u₀, Z w₀⟫_ℝ`. -/
theorem exists_finset_sphere_nets_l2_opNorm_le_sup {p n : Type*}
    [Fintype p] [Nonempty p] [Fintype n] [Nonempty n] [DecidableEq n]
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ (Np : Finset (EuclideanSpace ℝ p)) (Nn : Finset (EuclideanSpace ℝ n)),
      (Np : Set (EuclideanSpace ℝ p)) ⊆ Metric.sphere 0 1 ∧
      (Nn : Set (EuclideanSpace ℝ n)) ⊆ Metric.sphere 0 1 ∧
      (Np.card : ℝ) ≤ (1 + 2 / ε) ^ Fintype.card p ∧
      (Nn.card : ℝ) ≤ (1 + 2 / ε) ^ Fintype.card n ∧
      ∃ hne : (Np ×ˢ Nn).Nonempty,
        ∀ Z : Matrix p n ℝ,
          ‖Z‖ ≤ (1 - 2 * ε)⁻¹ *
            (Np ×ˢ Nn).sup' hne (fun uw ↦ ⟪uw.1, Z.toEuclideanLin uw.2⟫_ℝ) := by
  let η : ℝ≥0 := ⟨ε, hε0.le⟩
  have hη_ne : η ≠ 0 := ne_of_gt (by exact_mod_cast hε0)
  obtain ⟨Np, hNp_sub, hNp_cov, hNp_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ p) (η := η) hη_ne
  obtain ⟨Nn, hNn_sub, hNn_cov, hNn_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ n) (η := η) hη_ne
  rw [finrank_euclideanSpace] at hNp_card hNn_card
  have hne : (Np ×ˢ Nn).Nonempty :=
    (exists_mem_of_isCover_sphere hNp_cov).product (exists_mem_of_isCover_sphere hNn_cov)
  refine ⟨Np, Nn, hNp_sub, hNn_sub, hNp_card, hNn_card, hne, fun Z ↦ ?_⟩
  let φ : EuclideanSpace ℝ p × EuclideanSpace ℝ n → ℝ := fun uw ↦ ⟪uw.1, Z.toEuclideanLin uw.2⟫_ℝ
  have hden_pos : 0 < 1 - 2 * ε := by linarith
  by_cases hZ0 : Z = 0
  · have ⟨uw₀, huw₀⟩ := hne
    have hle0 : (0 : ℝ) ≤ (Np ×ˢ Nn).sup' hne φ := by
      have h0 : φ uw₀ = 0 := by simp [φ, hZ0]
      exact h0 ▸ Finset.le_sup' φ huw₀
    have hZ_norm : ‖Z‖ = 0 := by rw [hZ0, norm_zero]
    rw [hZ_norm]
    exact mul_nonneg (inv_nonneg.mpr hden_pos.le) hle0
  · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
    obtain ⟨w_star, hw_star_norm, -, hZw_norm⟩ := exists_unit_eigenvector_conjTranspose_mul_self Z
    let u_star : EuclideanSpace ℝ p := ‖Z‖⁻¹ • Z.toEuclideanLin w_star
    have hu_star_norm : ‖u_star‖ = 1 := by
      dsimp only [u_star]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ_pos.le), hZw_norm,
        inv_mul_cancel₀ hZ_pos.ne']
    have hinner_star : ⟪u_star, Z.toEuclideanLin w_star⟫_ℝ = ‖Z‖ := by
      dsimp only [u_star]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hZw_norm, sq,
        inv_mul_cancel_left₀ hZ_pos.ne']
    obtain ⟨u₀, hu₀, hu_dist⟩ :=
      hNp_cov.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hu_star_norm)
    obtain ⟨w₀, hw₀, hw_dist⟩ :=
      hNn_cov.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hw_star_norm)
    have hu₀_norm : ‖u₀‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp (hNp_sub hu₀)).le
    let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ p :=
      LinearMap.toContinuousLinearMap Z.toEuclideanLin
    have hT_norm : ‖T‖ = ‖Z‖ := by rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    have herr := T.abs_real_inner_sub_le hw_star_norm.le hu₀_norm hw_dist hu_dist
    change |⟪u_star, Z.toEuclideanLin w_star⟫_ℝ - φ (u₀, w₀)| ≤ 2 * ε * ‖T‖ at herr
    rw [hinner_star, hT_norm] at herr
    have hlow : (1 - 2 * ε) * ‖Z‖ ≤ (Np ×ˢ Nn).sup' hne φ :=
      (by linarith [(abs_le.mp herr).2] : (1 - 2 * ε) * ‖Z‖ ≤ φ (u₀, w₀)).trans
        (Finset.le_sup' φ (Finset.mem_product.mpr ⟨hu₀, hw₀⟩))
    calc
      ‖Z‖ = (1 - 2 * ε)⁻¹ * ((1 - 2 * ε) * ‖Z‖) := by field_simp [hden_pos.ne']
      _ ≤ (1 - 2 * ε)⁻¹ * (Np ×ˢ Nn).sup' hne φ :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hden_pos.le)

/-- Deterministic operator-norm bound for linearly colored sample covariances: for `0 ≤ σSq`,
`0 ≤ θ`, unit `v : p → 𝕜`, and any rectangular data matrix `Z : Matrix p n 𝕜`,
`‖sampleCovariance (spikedColoring σSq θ v * Z)‖ ≤ (σSq + θ) / Fintype.card n * ‖Z‖ ^ 2`. -/
theorem l2_opNorm_sampleCovariance_spikedColoring_le {𝕜 p n : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    {σSq θ : ℝ} {v : p → 𝕜} (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (Z : Matrix p n 𝕜) :
    ‖sampleCovariance (spikedColoring σSq θ v * Z)‖ ≤
      (σSq + θ) / Fintype.card n * ‖Z‖ ^ 2 := by
  rcases isEmpty_or_nonempty p with _ | _
  · simp [Finset.univ_eq_empty] at hv
  have hσθ : 0 ≤ σSq + θ := add_nonneg hσ hθ
  set L : Matrix p p 𝕜 := spikedColoring σSq θ v
  have hL_herm : Lᴴ = L := isHermitian_spikedColoring σSq θ v
  have hL_norm : ‖L‖ = Real.sqrt (σSq + θ) := l2_opNorm_spikedColoring_of_nonneg hσ hθ hv
  have hZZ : ‖Z * Zᴴ‖ = ‖Z‖ ^ 2 := by
    simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq] using
      l2_opNorm_conjTranspose_mul_self Zᴴ
  have hSC : ‖sampleCovariance Z‖ = ‖Z‖ ^ 2 / Fintype.card n := by
    rw [sampleCovariance_def, RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg (by positivity), hZZ, one_div, inv_mul_eq_div]
  calc
    ‖sampleCovariance (L * Z)‖
      = ‖L * sampleCovariance Z * L‖ := by rw [sampleCovariance_mul_left, hL_herm]
    _ ≤ ‖L * sampleCovariance Z‖ * ‖L‖ := norm_mul_le _ _
    _ ≤ ‖L‖ * ‖sampleCovariance Z‖ * ‖L‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg L)
    _ = ‖L‖ ^ 2 * ‖sampleCovariance Z‖ := by ring
    _ = (σSq + θ) / Fintype.card n * ‖Z‖ ^ 2 := by
        rw [hL_norm, Real.sq_sqrt hσθ, hSC]; ring

end BilinearSphereNet

end Matrix

/-! ### BBP resolvent outlier localization, sub-Gaussian tails, and finite-sample recovery -/

namespace ProbabilityTheory

section BBPOutlierLocalization

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

/-- Deterministic BBP outlier localization (`Λ ^ 2 * lam` form): in the supercritical regime
`0 ≤ γ` and `√γ < θ`, for unit `v : p → 𝕜`, `bbpOutlier γ θ ≤ Λ`, and any spectral value
`lam ∈ (a_+(γ), Λ]` of `Matrix.spikedSampleMatrix 1 θ v S` outside the spectrum of `S`,
`|lam - bbpOutlier γ θ| ≤ Λ ^ 2 * lam * ‖star v ⬝ᵥ ((S - lam • 1)⁻¹ *ᵥ v) - m_γ(lam)‖`. -/
theorem abs_sub_bbpOutlier_le_sq_mul_mul_norm {γ θ Λ lam : ℝ} {S : Matrix p p 𝕜} {v : p → 𝕜}
    (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hΛ : bbpOutlier γ θ ≤ Λ) (hlam : lam ∈ Set.Ioc (marchenkoPasturUpperEdge γ) Λ)
    (hUnit : IsUnit (S - (lam : 𝕜) • 1))
    (hspec : (lam : 𝕜) ∈ spectrum 𝕜 (Matrix.spikedSampleMatrix 1 θ v S)) :
    |lam - bbpOutlier γ θ| ≤
      Λ ^ 2 * lam *
        ‖star v ⬝ᵥ ((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) - (marchenkoPasturStieltjes γ lam : 𝕜)‖ := by
  have hθ_pos : 0 < θ := (Real.sqrt_nonneg γ).trans_lt hθ
  have h1θ : 0 < 1 + θ := by linarith
  have hlam_pos : 0 < lam := (marchenkoPasturUpperEdge_pos γ).trans hlam.1
  have hout_mem : bbpOutlier γ θ ∈ Set.Ioc (marchenkoPasturUpperEdge γ) Λ :=
    ⟨marchenkoPasturUpperEdge_lt_bbpOutlier hγ hθ, hΛ⟩
  have hsec0 : Matrix.spikedSecularFun S θ v (lam : 𝕜) = 0 :=
    (Matrix.mem_spectrum_spikedSampleMatrix_one_iff h1θ hv hUnit).mp hspec
  have hmaster_S : -(lam : 𝕜) * (star v ⬝ᵥ ((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v)) = 1 + (θ : 𝕜)⁻¹ :=
    (Matrix.spikedSecularFun_eq_zero_iff S hθ_pos.ne' v (lam : 𝕜)).mp hsec0
  have hmaster_bbp : ((marchenkoPasturMasterFun γ (bbpOutlier γ θ) : ℝ) : 𝕜) = 1 + (θ : 𝕜)⁻¹ := by
    rw [marchenkoPasturMasterFun_bbpOutlier hγ hθ]; push_cast; rfl
  have hdiff_K :
      ((marchenkoPasturMasterFun γ lam - marchenkoPasturMasterFun γ (bbpOutlier γ θ) : ℝ) : 𝕜) =
        (lam : 𝕜) *
          (star v ⬝ᵥ ((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) - (marchenkoPasturStieltjes γ lam : 𝕜)) := by
    rw [RCLike.ofReal_sub, hmaster_bbp, ← hmaster_S, marchenkoPasturMasterFun_def]; push_cast; ring
  have habs_psi :
      |marchenkoPasturMasterFun γ lam - marchenkoPasturMasterFun γ (bbpOutlier γ θ)| =
        lam *
          ‖star v ⬝ᵥ ((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) - (marchenkoPasturStieltjes γ lam : 𝕜)‖ := by
    have hnorm := congrArg norm hdiff_K
    rwa [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal, abs_of_pos hlam_pos] at hnorm
  calc
    |lam - bbpOutlier γ θ|
      ≤ Λ ^ 2 *
          |marchenkoPasturMasterFun γ lam - marchenkoPasturMasterFun γ (bbpOutlier γ θ)| :=
        sub_le_mul_abs_marchenkoPasturMasterFun_sub hγ hlam hout_mem
    _ = Λ ^ 2 * lam *
          ‖star v ⬝ᵥ ((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) - (marchenkoPasturStieltjes γ lam : 𝕜)‖ := by
        rw [habs_psi, mul_assoc]

/-- Deterministic BBP outlier localization (`Λ ^ 3` form): under the hypotheses of
`ProbabilityTheory.abs_sub_bbpOutlier_le_sq_mul_mul_norm`,
`|lam - bbpOutlier γ θ| ≤ Λ ^ 3 * ‖star v ⬝ᵥ ((S - lam • 1)⁻¹ *ᵥ v) - m_γ(lam)‖`. -/
theorem abs_sub_bbpOutlier_le_pow_three_mul_norm {γ θ Λ lam : ℝ} {S : Matrix p p 𝕜} {v : p → 𝕜}
    (hγ : 0 ≤ γ) (hθ : Real.sqrt γ < θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hΛ : bbpOutlier γ θ ≤ Λ) (hlam : lam ∈ Set.Ioc (marchenkoPasturUpperEdge γ) Λ)
    (hUnit : IsUnit (S - (lam : 𝕜) • 1))
    (hspec : (lam : 𝕜) ∈ spectrum 𝕜 (Matrix.spikedSampleMatrix 1 θ v S)) :
    |lam - bbpOutlier γ θ| ≤
      Λ ^ 3 *
        ‖star v ⬝ᵥ ((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) - (marchenkoPasturStieltjes γ lam : 𝕜)‖ := by
  refine (abs_sub_bbpOutlier_le_sq_mul_mul_norm hγ hθ hv hΛ hlam hUnit hspec).trans ?_
  have hcoef : Λ ^ 2 * lam ≤ Λ ^ 3 := by
    calc
      Λ ^ 2 * lam ≤ Λ ^ 2 * Λ := mul_le_mul_of_nonneg_left hlam.2 (sq_nonneg Λ)
      _ = Λ ^ 3 := by ring
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

end BBPOutlierLocalization

section SubGaussianSampleCovariance

open scoped Matrix.Norms.L2Operator

variable {Ω p n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype p] [DecidableEq p] [Fintype n] [Nonempty n]

/-- Real-measure operator-norm tail bound for a spiked colored sub-Gaussian sample covariance
(`HasSubgaussianMGF` form): if `Z : Ω → Matrix p n ℝ` has mutually independent entries with
variance proxy `K ^ 2`, `0 ≤ σSq`, `0 ≤ θ`, `∑ i, ‖v i‖ ^ 2 = 1`, and `0 ≤ t`, then
`μ.real {ω | (σSq + θ) / |n| * (8 K (√|p| + √|n| + t))² < ‖sampleCovariance (L * Z ω)‖} ≤
2 * exp(-t²)`. -/
theorem measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le
    {Z : Ω → Matrix p n ℝ} {K : ℝ≥0}
    (hindep : iIndepFun (fun idx : p × n ↦ fun ω ↦ Z ω idx.1 idx.2) μ)
    (hZ : ∀ i k, HasSubgaussianMGF (fun ω ↦ Z ω i k) (K ^ 2) μ)
    {σSq θ : ℝ} {v : p → ℝ} (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω |
      (σSq + θ) / Fintype.card n *
          (8 * (K : ℝ) * (Real.sqrt (Fintype.card p) + Real.sqrt (Fintype.card n) + t)) ^ 2 <
        ‖Matrix.sampleCovariance (Matrix.spikedColoring σSq θ v * Z ω)‖} ≤
      2 * Real.exp (-(t ^ 2)) := by
  classical
  set R : ℝ := 8 * (K : ℝ) * (Real.sqrt (Fintype.card p) + Real.sqrt (Fintype.card n) + t)
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hσθ_nonneg : 0 ≤ σSq + θ := add_nonneg hσ hθ
  have hsub :
      {ω | (σSq + θ) / Fintype.card n * R ^ 2 <
          ‖Matrix.sampleCovariance (Matrix.spikedColoring σSq θ v * Z ω)‖} ⊆
        {ω | R < ‖Z ω‖} := fun ω hω ↦ by
    have hlt_mul :=
      lt_of_lt_of_le hω (Matrix.l2_opNorm_sampleCovariance_spikedColoring_le hσ hθ hv _)
    have hlt_prod : (σSq + θ) * R ^ 2 < (σSq + θ) * ‖Z ω‖ ^ 2 :=
      (div_lt_div_iff_of_pos_right hn_pos).mp (by simpa only [div_mul_eq_mul_div] using hlt_mul)
    have hsq_lt : R ^ 2 < ‖Z ω‖ ^ 2 := by
      by_contra hge; push Not at hge
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hge hσθ_nonneg)) hlt_prod
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (Z ω)) hsq_lt
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (hindep.measureReal_matrix_l2_opNorm_gt_le hZ ht)

/-- `ℝ≥0∞`-measure operator-norm tail bound for a spiked colored sub-Gaussian sample covariance
(`HasSubgaussianMGF` form). -/
theorem measure_l2_opNorm_sampleCovariance_spikedColoring_gt_le
    {Z : Ω → Matrix p n ℝ} {K : ℝ≥0}
    (hindep : iIndepFun (fun idx : p × n ↦ fun ω ↦ Z ω idx.1 idx.2) μ)
    (hZ : ∀ i k, HasSubgaussianMGF (fun ω ↦ Z ω i k) (K ^ 2) μ)
    {σSq θ : ℝ} {v : p → ℝ} (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω |
      (σSq + θ) / Fintype.card n *
          (8 * (K : ℝ) * (Real.sqrt (Fintype.card p) + Real.sqrt (Fintype.card n) + t)) ^ 2 <
        ‖Matrix.sampleCovariance (Matrix.spikedColoring σSq θ v * Z ω)‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2))) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)]
  exact measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le hindep hZ hσ hθ hv ht

/-- Real-measure operator-norm tail bound for a spiked colored sub-Gaussian sample covariance under
explicit moment-generating function hypotheses `∫ ω, exp(s * Z_{ik}(ω)) dμ ≤ exp(K² s² / 2)`. -/
theorem measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le_of_mgf
    {Z : Ω → Matrix p n ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hindep : iIndepFun (fun idx : p × n ↦ fun ω ↦ Z ω idx.1 idx.2) μ)
    (hInt : ∀ s i k, Integrable (fun ω ↦ Real.exp (s * Z ω i k)) μ)
    (hMGF : ∀ s i k, ∫ ω, Real.exp (s * Z ω i k) ∂μ ≤ Real.exp (K ^ 2 * s ^ 2 / 2))
    {σSq θ : ℝ} {v : p → ℝ} (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω |
      (σSq + θ) / Fintype.card n *
          (8 * K * (Real.sqrt (Fintype.card p) + Real.sqrt (Fintype.card n) + t)) ^ 2 <
        ‖Matrix.sampleCovariance (Matrix.spikedColoring σSq θ v * Z ω)‖} ≤
      2 * Real.exp (-(t ^ 2)) := by
  let Knn : ℝ≥0 := ⟨K, hK⟩
  have hsubG : ∀ i k, HasSubgaussianMGF (fun ω ↦ Z ω i k) (Knn ^ 2) μ := fun i k ↦
    ⟨fun s ↦ hInt s i k, fun s ↦ by
      change ∫ ω, Real.exp (s * Z ω i k) ∂μ ≤ Real.exp (((Knn ^ 2 : ℝ≥0) : ℝ) * s ^ 2 / 2)
      rw [NNReal.coe_pow]
      exact hMGF s i k⟩
  exact measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le hindep hsubG hσ hθ hv ht

/-- `ℝ≥0∞`-measure operator-norm tail bound for a spiked colored sub-Gaussian sample covariance
under explicit moment-generating function hypotheses
`∫ ω, exp(s * Z_{ik}(ω)) dμ ≤ exp(K² s² / 2)`. -/
theorem measure_l2_opNorm_sampleCovariance_spikedColoring_gt_le_of_mgf
    {Z : Ω → Matrix p n ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hindep : iIndepFun (fun idx : p × n ↦ fun ω ↦ Z ω idx.1 idx.2) μ)
    (hInt : ∀ s i k, Integrable (fun ω ↦ Real.exp (s * Z ω i k)) μ)
    (hMGF : ∀ s i k, ∫ ω, Real.exp (s * Z ω i k) ∂μ ≤ Real.exp (K ^ 2 * s ^ 2 / 2))
    {σSq θ : ℝ} {v : p → ℝ} (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω |
      (σSq + θ) / Fintype.card n *
          (8 * K * (Real.sqrt (Fintype.card p) + Real.sqrt (Fintype.card n) + t)) ^ 2 <
        ‖Matrix.sampleCovariance (Matrix.spikedColoring σSq θ v * Z ω)‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2))) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)]
  exact measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le_of_mgf
    hK hindep hInt hMGF hσ hθ hv ht

end SubGaussianSampleCovariance

section FiniteSampleSecondMomentRecovery

open scoped Matrix.Norms.L2Operator

variable {Ω p r : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype p] [DecidableEq p] [Nonempty p] [Fintype r] [Nonempty r]

/-- Finite-sample Chebyshev–Weyl–Davis–Kahan spiked recovery (`ℝ≥0∞` form): if `Y : r → Ω → p → ℝ`
has square-integrable, sample-wise pairwise independent coordinate products with mean
`Matrix.spikedCovariance σSq θ v` (`0 < θ`, unit `v`) and entrywise variance at most `ν`, then for
every `0 < η`, with `μ`-probability at least `1 - |p|² ν / (|r| η²)`, simultaneously:
1. the top eigenvalue of `TauCeti.sampleSecondMoment (Y · ω)` lies within `|p| η` of `σSq + θ`,
2. all bulk eigenvalues (`0 < k`) lie within `|p| η` of `σSq`, and
3. every unit top eigenvector `uHat` satisfies
   `min ‖uHat - v‖₂ ‖-uHat - v‖₂ ≤ 2 √2 |p| η / θ`. -/
theorem one_sub_le_measure_spiked_sampleSecondMoment_recovery
    {σSq θ : ℝ} (hθ : 0 < θ) {v : p → ℝ} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {Y : r → Ω → p → ℝ} {ν η : ℝ} (hη : 0 < η)
    (hMem : ∀ i j s, MemLp (fun ω ↦ Y s ω i * Y s ω j) 2 μ)
    (hIndep : ∀ i j,
      Pairwise fun s t ↦ (fun ω ↦ Y s ω i * Y s ω j) ⟂ᵢ[μ] fun ω ↦ Y t ω i * Y t ω j)
    (hMean : ∀ i j s, ∫ ω, Y s ω i * Y s ω j ∂μ = Matrix.spikedCovariance σSq θ v i j)
    (hVar : ∀ i j s,
      ∫ ω, (Y s ω i * Y s ω j - Matrix.spikedCovariance σSq θ v i j) ^ 2 ∂μ ≤ ν) :
    1 - ENNReal.ofReal ((Fintype.card p : ℝ) ^ 2 * ν / (Fintype.card r * η ^ 2)) ≤
      μ {ω |
        |(TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
            (σSq + θ)| ≤ Fintype.card p * η ∧
        (∀ k : Fin (Fintype.card p), 0 < (k : ℕ) →
          |(TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀ k - σSq| ≤
            Fintype.card p * η) ∧
        ∀ uHat : p → ℝ, ∑ i, ‖uHat i‖ ^ 2 = 1 →
          TauCeti.sampleSecondMoment (Y · ω) *ᵥ uHat =
            (TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩ • uHat →
          min ‖WithLp.toLp 2 (uHat - v)‖ ‖WithLp.toLp 2 (-uHat - v)‖ ≤
            2 * Real.sqrt 2 * Fintype.card p * η / θ} := by
  set M₀ : Matrix p p ℝ := Matrix.spikedCovariance σSq θ v
  have hr_ne : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmemLp (i j : p) :
      MemLp (fun ω ↦ TauCeti.sampleSecondMoment (Y · ω) i j - M₀ i j) 2 μ := by
    simp only [TauCeti.sampleSecondMoment_apply, star_trivial,
      TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    exact ((memLp_finsetSum _ fun s _ ↦ hMem i j s).const_mul _).sub (memLp_const _)
  have hint (i j : p) :
      Integrable (fun ω ↦ ‖TauCeti.sampleSecondMoment (Y · ω) i j - M₀ i j‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (hmemLp i j).integrable_sq
  have hmoment (i j : p) :
      ∫ ω, ‖TauCeti.sampleSecondMoment (Y · ω) i j - M₀ i j‖ ^ 2 ∂μ ≤ ν / Fintype.card r := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      TauCeti.integral_sampleSecondMoment_apply_sub_sq_le
        (hMem i j) (hMean i j) (hIndep i j) (hVar i j)
  have hprob_eq :
      (Fintype.card p : ℝ) ^ 2 * ν / (Fintype.card r * η ^ 2) =
        Fintype.card p * Fintype.card p * (ν / Fintype.card r) / η ^ 2 := by
    field_simp [hr_ne]
  rw [hprob_eq]
  refine TauCeti.one_sub_le_measure_of_entry_le hint hmoment hη fun ω hentry ↦ ?_
  set MHat : Matrix p p ℝ := TauCeti.sampleSecondMoment (Y · ω)
  let hMHat : MHat.IsHermitian := TauCeti.isHermitian_sampleSecondMoment (Y · ω)
  have hnorm_le : ‖MHat - M₀‖ ≤ Fintype.card p * η := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    exact Matrix.norm_toEuclideanLin_le_of_entry_le_square
      (A := MHat - M₀) (fun i j ↦ by simpa only [Matrix.sub_apply] using hentry i j) x
  refine ⟨?_, ?_, ?_⟩
  · have hweyl := hMHat.abs_eigenvalues₀_sub_le_norm
      (Matrix.isHermitian_spikedCovariance σSq θ v) ⟨0, Fintype.card_pos⟩
    rw [Matrix.eigenvalues₀_spikedCovariance_zero σSq hv hθ.le] at hweyl
    exact hweyl.trans hnorm_le
  · intro k hk
    have hweyl := hMHat.abs_eigenvalues₀_sub_le_norm
      (Matrix.isHermitian_spikedCovariance σSq θ v) k
    rw [Matrix.eigenvalues₀_spikedCovariance_of_pos σSq hθ.le k hk] at hweyl
    exact hweyl.trans hnorm_le
  · intro uHat hu_norm hu_eig
    refine (Matrix.min_norm_sub_le_of_top_eigenvector σSq hθ hv hMHat hu_norm hu_eig).trans ?_
    calc
      2 * Real.sqrt 2 * ‖MHat - M₀‖ / θ
        ≤ 2 * Real.sqrt 2 * (Fintype.card p * η) / θ := by gcongr
      _ = 2 * Real.sqrt 2 * Fintype.card p * η / θ := by ring

/-- Real-measure form (`μ.real`) of finite-sample Chebyshev–Weyl–Davis–Kahan spiked recovery for
`TauCeti.sampleSecondMoment`. -/
theorem one_sub_le_measureReal_spiked_sampleSecondMoment_recovery
    {σSq θ : ℝ} (hθ : 0 < θ) {v : p → ℝ} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {Y : r → Ω → p → ℝ} {ν η : ℝ} (hη : 0 < η)
    (hMem : ∀ i j s, MemLp (fun ω ↦ Y s ω i * Y s ω j) 2 μ)
    (hIndep : ∀ i j,
      Pairwise fun s t ↦ (fun ω ↦ Y s ω i * Y s ω j) ⟂ᵢ[μ] fun ω ↦ Y t ω i * Y t ω j)
    (hMean : ∀ i j s, ∫ ω, Y s ω i * Y s ω j ∂μ = Matrix.spikedCovariance σSq θ v i j)
    (hVar : ∀ i j s,
      ∫ ω, (Y s ω i * Y s ω j - Matrix.spikedCovariance σSq θ v i j) ^ 2 ∂μ ≤ ν) :
    1 - (Fintype.card p : ℝ) ^ 2 * ν / (Fintype.card r * η ^ 2) ≤
      μ.real {ω |
        |(TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
            (σSq + θ)| ≤ Fintype.card p * η ∧
        (∀ k : Fin (Fintype.card p), 0 < (k : ℕ) →
          |(TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀ k - σSq| ≤
            Fintype.card p * η) ∧
        ∀ uHat : p → ℝ, ∑ i, ‖uHat i‖ ^ 2 = 1 →
          TauCeti.sampleSecondMoment (Y · ω) *ᵥ uHat =
            (TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩ • uHat →
          min ‖WithLp.toLp 2 (uHat - v)‖ ‖WithLp.toLp 2 (-uHat - v)‖ ≤
            2 * Real.sqrt 2 * Fintype.card p * η / θ} := by
  set q : ℝ := (Fintype.card p : ℝ) ^ 2 * ν / (Fintype.card r * η ^ 2)
  set E : Set Ω := {ω |
    |(TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        (σSq + θ)| ≤ Fintype.card p * η ∧
    (∀ k : Fin (Fintype.card p), 0 < (k : ℕ) →
      |(TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀ k - σSq| ≤
        Fintype.card p * η) ∧
    ∀ uHat : p → ℝ, ∑ i, ‖uHat i‖ ^ 2 = 1 →
      TauCeti.sampleSecondMoment (Y · ω) *ᵥ uHat =
        (TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ • uHat →
      min ‖WithLp.toLp 2 (uHat - v)‖ ‖WithLp.toLp 2 (-uHat - v)‖ ≤
        2 * Real.sqrt 2 * Fintype.card p * η / θ}
  rcases lt_or_ge 1 q with hq_gt | hq_le
  · linarith [measureReal_nonneg (μ := μ) (s := E)]
  · obtain ⟨i₀⟩ := ‹Nonempty p›
    obtain ⟨s₀⟩ := ‹Nonempty r›
    have hν_nonneg : 0 ≤ ν := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hVar i₀ i₀ s₀)
    have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
    have hμ : 1 - ENNReal.ofReal q ≤ μ E :=
      one_sub_le_measure_spiked_sampleSecondMoment_recovery hθ hv hη hMem hIndep hMean hVar
    have hofReal : ENNReal.ofReal (1 - q) ≤ μ E := by
      rwa [ENNReal.ofReal_sub 1 hq_nonneg, ENNReal.ofReal_one]
    have htoReal := ENNReal.toReal_mono (measure_ne_top μ E) hofReal
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hq_le), ← measureReal_def] at htoReal

end FiniteSampleSecondMomentRecovery

end ProbabilityTheory

/-! ### Concrete `Fin 2` non-vacuity witnesses -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- Concrete `Fin 2` non-vacuity witness for `l2_opNorm_spikedSampleMatrix_sub_spikedCovariance_le`
and `abs_eigenvalues₀_spikedSampleMatrix_sub_le` at `S = (3 / 2 : ℝ) • 1 ≠ 1`. -/
theorem exists_spikedSampleMatrix_perturbation_fin_two :
    ∃ (v : Fin 2 → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.IsHermitian),
      ∑ i, ‖v i‖ ^ 2 = 1 ∧ S ≠ 1 ∧
      ‖spikedSampleMatrix 1 2 v S - spikedCovariance 1 2 v‖ ≤ (1 + 2) * ‖S - 1‖ ∧
      ∀ k : Fin (Fintype.card (Fin 2)),
        |(isHermitian_spikedSampleMatrix 1 2 v hS).eigenvalues₀ k -
            (isHermitian_spikedCovariance 1 2 v).eigenvalues₀ k| ≤ (1 + 2) * ‖S - 1‖ := by
  let v : Fin 2 → ℝ := Pi.single 0 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := (3 / 2 : ℝ) • 1
  have hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by simp [v, Fin.sum_univ_two]
  have hS : S.IsHermitian := isHermitian_one.smul (RCLike.conj_ofReal (K := ℝ) (3 / 2))
  have hSne : S ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [S] at h00; norm_num at h00
  exact ⟨v, S, hS, hv, hSne,
    l2_opNorm_spikedSampleMatrix_sub_spikedCovariance_le zero_le_one zero_le_two hv S,
    abs_eigenvalues₀_spikedSampleMatrix_sub_le zero_le_one zero_le_two hv hS⟩

/-- Concrete `Fin 2` non-vacuity witness for `min_norm_sub_le_of_top_eigenvector`. -/
theorem exists_top_eigenvector_recovery_fin_two :
    ∃ (v uHat : Fin 2 → ℝ) (MHat : Matrix (Fin 2) (Fin 2) ℝ) (hM : MHat.IsHermitian),
      ∑ i, ‖v i‖ ^ 2 = 1 ∧ ∑ i, ‖uHat i‖ ^ 2 = 1 ∧
      MHat *ᵥ uHat = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • uHat ∧
      min ‖WithLp.toLp 2 (uHat - v)‖ ‖WithLp.toLp 2 (-uHat - v)‖ ≤
        2 * Real.sqrt 2 * ‖MHat - spikedCovariance 1 2 v‖ / 2 := by
  let v : Fin 2 → ℝ := Pi.single 0 1
  have hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by simp [v, Fin.sum_univ_two]
  let MHat : Matrix (Fin 2) (Fin 2) ℝ := spikedCovariance 1 2 v
  let hM : MHat.IsHermitian := isHermitian_spikedCovariance 1 2 v
  have heig : MHat *ᵥ v = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • v := by
    dsimp only [MHat, hM]
    rw [spikedCovariance_mulVec_self, hv, mul_one,
      eigenvalues₀_spikedCovariance_zero 1 hv zero_le_two]
    rfl
  exact ⟨v, v, MHat, hM, hv, hv, heig,
    min_norm_sub_le_of_top_eigenvector 1 zero_lt_two hv hM hv heig⟩

end Matrix

namespace ProbabilityTheory

open scoped Matrix.Norms.L2Operator

/-- Concrete `Fin 2` non-vacuity witness for `abs_sub_bbpOutlier_le_sq_mul_mul_norm` with a
strictly shifted outlier `lam = 5 / 2 ≠ bbpOutlier 0 1 = 2` generated by `S = (5 / 4 : ℝ) • 1`. -/
theorem exists_mem_spectrum_and_abs_sub_bbpOutlier_le_fin_two :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (lam : ℝ),
      ∑ i, ‖v i‖ ^ 2 = 1 ∧
      lam ∈ Set.Ioc (marchenkoPasturUpperEdge 0) 3 ∧
      lam ≠ bbpOutlier 0 1 ∧
      IsUnit (S - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      lam ∈ spectrum ℝ (Matrix.spikedSampleMatrix 1 1 v S) ∧
      |lam - bbpOutlier 0 1| ≤
        3 ^ 2 * lam *
          ‖star v ⬝ᵥ ((S - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ v) -
            marchenkoPasturStieltjes 0 lam‖ := by
  let v : Fin 2 → ℝ := Pi.single 0 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := (5 / 4 : ℝ) • 1
  have hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by simp [v, Fin.sum_univ_two]
  have hmem : (5 / 2 : ℝ) ∈ Set.Ioc (marchenkoPasturUpperEdge 0) 3 := by
    rw [marchenkoPasturUpperEdge_zero, Set.mem_Ioc]; norm_num
  have hne : (5 / 2 : ℝ) ≠ bbpOutlier 0 1 := by rw [bbpOutlier_zero_left]; norm_num
  have hsub_eq : S - (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (-5 / 4 : ℝ) • 1 := by
    dsimp only [S]; rw [← sub_smul]; norm_num
  have hinv_r : ((-5 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((-4 / 5 : ℝ) • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hinv_l : ((-4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((-5 / 4 : ℝ) • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hUnit : IsUnit (S - (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    hsub_eq ▸ ⟨⟨(-5 / 4 : ℝ) • 1, (-4 / 5 : ℝ) • 1, hinv_r, hinv_l⟩, rfl⟩
  have hinv_eq : (S - (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (-4 / 5 : ℝ) • 1 := by
    rw [hsub_eq]; exact Matrix.inv_eq_right_inv hinv_r
  have hsec : Matrix.spikedSecularFun S 1 v (5 / 2 : ℝ) = 0 := by
    rw [Matrix.spikedSecularFun_def, hinv_eq, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, Matrix.star_dotProduct_self_eq_sum_norm_sq, hv]
    norm_num
  have hspec : (5 / 2 : ℝ) ∈ spectrum ℝ (Matrix.spikedSampleMatrix 1 1 v S) :=
    (Matrix.mem_spectrum_spikedSampleMatrix_one_iff (by norm_num) hv hUnit).mpr hsec
  exact ⟨S, v, 5 / 2, hv, hmem, hne, hUnit, hspec,
    abs_sub_bbpOutlier_le_sq_mul_mul_norm le_rfl (by simp) hv
      (by rw [bbpOutlier_zero_left]; norm_num) hmem hUnit hspec⟩

/-- Concrete `Fin 2` non-vacuity witness for
`measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le` on `Ω = Fin 2`, `p = Fin 2`, and
`n = Fin 2` with a non-constant ensemble `Z 0 ≠ Z 1`. -/
theorem exists_subgaussian_sampleCovariance_tail_fin_two :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (Z : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      Z 0 ≠ Z 1 ∧
      iIndepFun (fun idx : Fin 2 × Fin 2 ↦ fun ω ↦ Z ω idx.1 idx.2) μ ∧
      (∀ i k, HasSubgaussianMGF (fun ω ↦ Z ω i k) ((1 : ℝ≥0) ^ 2) μ) ∧
      ∑ i, ‖v i‖ ^ 2 = 1 ∧
      μ.real {ω |
        (1 + 2 : ℝ) / Fintype.card (Fin 2) *
            (8 * ((1 : ℝ≥0) : ℝ) *
              (Real.sqrt (Fintype.card (Fin 2)) + Real.sqrt (Fintype.card (Fin 2)) + 1)) ^ 2 <
          ‖Matrix.sampleCovariance (Matrix.spikedColoring 1 2 v * Z ω)‖} ≤
        2 * Real.exp (-(1 ^ 2)) := by
  let μ : Measure (Fin 2) := Measure.dirac 0
  let Z : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ if ω = 0 then 0 else 1
  let v : Fin 2 → ℝ := Pi.single 0 1
  have hZ_ne : Z 0 ≠ Z 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [Z, show (1 : Fin 2) ≠ 0 by decide] at h00
  have hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by simp [v, Fin.sum_univ_two]
  have hindep : iIndepFun (fun idx : Fin 2 × Fin 2 ↦ fun ω ↦ Z ω idx.1 idx.2) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h : ∀ idx ∈ S, Z 0 idx.1 idx.2 ∈ sets idx
    · have hmem : (0 : Fin 2) ∈ ⋂ idx ∈ S, (fun ω ↦ Z ω idx.1 idx.2) ⁻¹' sets idx :=
        Set.mem_iInter₂.mpr fun idx hidx ↦ h idx hidx
      dsimp only [μ]
      rw [Measure.dirac_apply_of_mem hmem]
      refine (Finset.prod_eq_one fun idx hidx ↦ ?_).symm
      exact Measure.dirac_apply_of_mem (Set.mem_preimage.mpr (h idx hidx))
    · have hnotmem : (0 : Fin 2) ∉ ⋂ idx ∈ S, (fun ω ↦ Z ω idx.1 idx.2) ⁻¹' sets idx :=
        fun hm ↦ h fun idx hidx ↦ Set.mem_iInter₂.mp hm idx hidx
      dsimp only [μ]
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hnotmem]
      push Not at h; obtain ⟨idx₀, hidx₀, hnot⟩ := h
      refine (Finset.prod_eq_zero hidx₀ ?_).symm
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      exact Set.indicator_of_notMem (s := (fun ω ↦ Z ω idx₀.1 idx₀.2) ⁻¹' sets idx₀) hnot 1
  have hsubG : ∀ i k : Fin 2, HasSubgaussianMGF (fun ω ↦ Z ω i k) ((1 : ℝ≥0) ^ 2) μ := fun i k ↦
    ⟨fun _ ↦ Integrable.of_finite, fun s ↦ by
      have hnonneg : 0 ≤ ((1 : ℝ≥0) : ℝ) ^ 2 * s ^ 2 / 2 := by positivity
      simpa [ProbabilityTheory.mgf, Z, μ] using hnonneg⟩
  exact ⟨μ, inferInstance, Z, v, hZ_ne, hindep, hsubG, hv,
    measureReal_l2_opNorm_sampleCovariance_spikedColoring_gt_le hindep hsubG
      zero_le_one zero_le_two hv zero_le_one⟩

/-- Concrete `Fin 2` non-vacuity witness for
`one_sub_le_measureReal_spiked_sampleSecondMoment_recovery` on `Ω = Fin 2`, `p = Fin 2`, and
`r = Fin 2` with a rank-one Rademacher spike `Y s ω = ![if ω = 0 then √2 else -√2, 0]`. -/
theorem exists_spiked_sampleSecondMoment_recovery_fin_two :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ)
      (v : Fin 2 → ℝ) (Y : Fin 2 → Fin 2 → Fin 2 → ℝ),
      Y 0 0 ≠ Y 0 1 ∧
      ∑ i, ‖v i‖ ^ 2 = 1 ∧
      (∀ i j s, MemLp (fun ω ↦ Y s ω i * Y s ω j) 2 μ) ∧
      (∀ i j, Pairwise fun s t ↦ (fun ω ↦ Y s ω i * Y s ω j) ⟂ᵢ[μ] fun ω ↦ Y t ω i * Y t ω j) ∧
      (∀ i j s, ∫ ω, Y s ω i * Y s ω j ∂μ = Matrix.spikedCovariance 0 2 v i j) ∧
      (∀ i j s, ∫ ω, (Y s ω i * Y s ω j - Matrix.spikedCovariance 0 2 v i j) ^ 2 ∂μ ≤ 1) ∧
      1 - (Fintype.card (Fin 2) : ℝ) ^ 2 * 1 / (Fintype.card (Fin 2) * (1 : ℝ) ^ 2) ≤
        μ.real {ω |
          |(TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩ - (0 + 2)| ≤ Fintype.card (Fin 2) * 1 ∧
          (∀ k : Fin (Fintype.card (Fin 2)), 0 < (k : ℕ) →
            |(TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀ k - 0| ≤
              Fintype.card (Fin 2) * 1) ∧
          ∀ uHat : Fin 2 → ℝ, ∑ i, ‖uHat i‖ ^ 2 = 1 →
            TauCeti.sampleSecondMoment (Y · ω) *ᵥ uHat =
              (TauCeti.isHermitian_sampleSecondMoment (Y · ω)).eigenvalues₀
                ⟨0, Fintype.card_pos⟩ • uHat →
            min ‖WithLp.toLp 2 (uHat - v)‖ ‖WithLp.toLp 2 (-uHat - v)‖ ≤
              2 * Real.sqrt 2 * Fintype.card (Fin 2) * 1 / 2} := by
  let μ : Measure (Fin 2) := Measure.dirac 0
  let v : Fin 2 → ℝ := Pi.single 0 1
  let Y : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun _ ω i ↦ if i = 0 then (if ω = 0 then Real.sqrt 2 else -Real.sqrt 2) else 0
  have hY_ne : Y 0 0 ≠ Y 0 1 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [Y, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h0
    linarith [Real.sqrt_pos.mpr (zero_lt_two' ℝ)]
  have hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by simp [v, Fin.sum_univ_two]
  have hprod_const (i j s : Fin 2) :
      (fun ω ↦ Y s ω i * Y s ω j) = fun _ ↦ Matrix.spikedCovariance 0 2 v i j := by
    funext ω
    fin_cases i <;> fin_cases j <;> fin_cases ω <;>
      simp [Y, v, Matrix.spikedCovariance_apply, Real.mul_self_sqrt zero_le_two]
  have hMem : ∀ i j s, MemLp (fun ω ↦ Y s ω i * Y s ω j) 2 μ := fun i j s ↦ by
    rw [hprod_const i j s]; exact memLp_const _
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hIndep : ∀ i j,
      Pairwise fun s t ↦ (fun ω ↦ Y s ω i * Y s ω j) ⟂ᵢ[μ] fun ω ↦ Y t ω i * Y t ω j :=
    fun i j s t _ ↦ by
      dsimp only
      rw [hprod_const i j s]
      exact indepFun_const_left _ _
  have hMean : ∀ i j s, ∫ ω, Y s ω i * Y s ω j ∂μ = Matrix.spikedCovariance 0 2 v i j :=
    fun i j s ↦ by simp [hprod_const i j s, μ]
  have hVar : ∀ i j s,
      ∫ ω, (Y s ω i * Y s ω j - Matrix.spikedCovariance 0 2 v i j) ^ 2 ∂μ ≤ 1 := fun i j s ↦ by
    have hzero : (fun ω ↦ (Y s ω i * Y s ω j - Matrix.spikedCovariance 0 2 v i j) ^ 2) = 0 := by
      funext ω
      rw [congrFun (hprod_const i j s) ω, sub_self, zero_pow two_ne_zero]
      rfl
    rw [hzero, Pi.zero_def, integral_zero]
    exact zero_le_one
  exact ⟨μ, inferInstance, v, Y, hY_ne, hv, hMem, hIndep, hMean, hVar,
    one_sub_le_measureReal_spiked_sampleSecondMoment_recovery
      zero_lt_two hv zero_lt_one hMem hIndep hMean hVar⟩

end ProbabilityTheory
