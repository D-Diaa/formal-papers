/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Kakeya.BasicExt

import PaperLib.Analysis.HarmonicAnalysis.DiscreteEnergy.VoronoiPacking
import PaperLib.Geometry.Convex.NonSymmetricJohn
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Convex.Measure

/-!
# Convex-Body Box Nets, Poisson–Chernoff Subsampling, and Bounded-Density Kakeya Reduction

Reusable probabilistic-subsampling and spatial-partitioning infrastructure in
`EuclideanSpace ℝ (Fin n)` built on `PaperLib.Analysis.Kakeya.BasicExt`,
`PaperLib.Geometry.Convex.NonSymmetricJohn`, `Mathlib.Analysis.Convex.Measure`,
`PaperLib.Probability.Concentration.MultiplicativeChernoff`, and
`PaperLib.Analysis.HarmonicAnalysis.DiscreteEnergy.VoronoiPacking` (proved unconditionally under
standard Lean axioms):

1. **Finite Euclidean-box net for bounded convex bodies**: via non-symmetric John ellipsoid
   normalization (`Convex.exists_affineEquiv_john_ellipsoid`), null-frontier closure invariance
   (`Convex.addHaar_frontier`), an explicit rational matrix-and-shift grid with volume-based
   determinant perturbation, and spectral diagonalization
   (`LinearMap.IsSymmetric.eigenvectorBasis`), constructs for `1 ≤ n` and `0 < δ ≤ 1 / 2` a
   finite family `PaperLib.Analysis.Kakeya.convexNetBoxes n δ` of cardinality at most
   `(27 * n ^ 3 / δ) ^ (4 * n ^ 2)` approximating every convex body containing a `(δ, 1)`-tube in
   `Metric.closedBall 0 2` up to `PaperLib.Analysis.Kakeya.netVolumeConst n`.
2. **Poisson–Chernoff random subsampling**: independently keeping each tube in `𝕋` inside
   `Metric.closedBall 0 2` with probability `1 / (2 * M)` (`1 ≤ M` bounding `maxConvexDensity 𝕋`),
   combines the lower-tail binomial Chernoff bound with the upper-tail Poisson–Chernoff bound over
   `PaperLib.Analysis.Kakeya.convexNetBoxes n δ` to obtain `𝕋' ⊆ 𝕋` with
   `maxConvexDensity 𝕋' ≤ PaperLib.Analysis.Kakeya.subsamplingDensityConst n * Real.log (2 / δ)`
   and `typicalMultiplicity 𝕋 ≤ 4 * M * typicalMultiplicity 𝕋'`.
3. **Reduction of `MeasureTheory.HasConvexWolffKakeyaAt` to bounded density**: partitions arbitrary
   tube families by `(6 * n) ^ n`-colored lattice cells of side `1 / n` via
   `MeasureTheory.typicalMultiplicity_le_max_of_pairwiseDisjoint`, translates each cell into
   `Metric.closedBall 0 2`, and reduces `MeasureTheory.HasConvexWolffKakeyaAt n` to the
   logarithmically (or polynomially) bounded convex-density regime.

## Main declarations

- **Finite convex net**: `PaperLib.Analysis.Kakeya.convexNetBoxes`,
  `PaperLib.Analysis.Kakeya.netVolumeConst`, `PaperLib.Analysis.Kakeya.convexNetBoxes_card_le`,
  `PaperLib.Analysis.Kakeya.exists_convexNetBox_superset`.
- **Poisson–Chernoff subsampling**: `PaperLib.Analysis.Kakeya.subsamplingCardConst`,
  `PaperLib.Analysis.Kakeya.subsamplingDensityConst`,
  `PaperLib.Analysis.Kakeya.exists_subsample_maxConvexDensity_le_log`.
- **Spatial partitioning & reduction**:
  `PaperLib.Analysis.Kakeya.typicalMultiplicity_le_tile_closedBall`,
  `PaperLib.Analysis.Kakeya.hasConvexWolffKakeyaAt_of_bounded_closedBall`,
  `PaperLib.Analysis.Kakeya.hasConvexWolffKakeyaAt_of_bounded`,
  `PaperLib.Analysis.Kakeya.hasConvexWolffKakeyaAt_of_rpow_bounded`.

## References

- J. Bourgain (1991), "Besicovitch type maximal operators and applications to Fourier analysis",
  *Geometric and Functional Analysis*, `doi:10.1007/bf01896376`.
- T. H. Wolff (1995), "An improved bound for Kakeya type maximal functions",
  *Revista Matemática Iberoamericana*, `doi:10.4171/rmi/188`.
- R. Vershynin (2018), *High-Dimensional Probability*, Cambridge University Press,
  `doi:10.1017/9781108231596`.
-/

public section

open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Pointwise ProbabilityTheory unitInterval

namespace PaperLib.Analysis.Kakeya

/-! ### 1. Finite Euclidean-box net approximation for convex bodies -/

section BoxNetHelpers

private noncomputable def gridMatrix (n : ℕ) (Q : Fin n → Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (Q i j : ℝ) * (1 / (4 * (n : ℝ) ^ 2))

private noncomputable def gridLinear (n : ℕ) (Q : Fin n → Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (gridMatrix n Q)

private noncomputable def gridShift (n : ℕ) (q : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (q i : ℝ) * (1 / (4 * (n : ℝ)))

private noncomputable def coordGridBox (n : ℕ) (δ : ℝ) :
    Finset ((Fin n → Fin n → ℤ) × (Fin n → ℤ)) :=
  let K₁ : ℤ := ⌈4 * (n : ℝ) ^ 3 / δ + 1⌉; let K₂ : ℤ := ⌈12 * (n : ℝ) ^ 2 / δ + 1⌉
  (Fintype.piFinset fun _ : Fin n ↦ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-K₁) K₁) ×ˢ
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-K₂) K₂)

private noncomputable def activeCoordGrid (n : ℕ) (δ : ℝ) :
    Finset ((Fin n → Fin n → ℤ) × (Fin n → ℤ)) :=
  @Finset.filter _ (fun p ↦ LinearMap.det (gridLinear n p.1) ≠ 0) (Classical.decPred _)
    (coordGridBox n δ)

private lemma isSymmetric_adjoint_comp_self {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (M.adjoint.comp M).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]

private lemma linearMap_adjoint_det {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det M.adjoint = LinearMap.det M := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, LinearMap.toMatrix_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose, LinearMap.det_toMatrix]

private lemma norm_sq_eq_sum_eigenvalues_sq {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖M v‖ ^ 2 = ∑ i : Fin n,
      (isSymmetric_adjoint_comp_self M).eigenvalues finrank_euclideanSpace_fin i *
        ⟪v, (isSymmetric_adjoint_comp_self M).eigenvectorBasis
          finrank_euclideanSpace_fin i⟫_ℝ ^ 2 := by
  let hP := isSymmetric_adjoint_comp_self M
  let b := hP.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  rw [show ‖M v‖ ^ 2 = ⟪v, (M.adjoint.comp M) v⟫_ℝ by
    rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearMap.adjoint_inner_right],
    ← b.repr.inner_map_map v ((M.adjoint.comp M) v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, hP.eigenvectorBasis_apply_self_apply,
    OrthonormalBasis.repr_apply_apply, real_inner_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq]; ring

private lemma eigenvalues_pos_of_det_ne_zero {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdet : LinearMap.det M ≠ 0) (i : Fin n) :
    0 < (isSymmetric_adjoint_comp_self M).eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i := by
  refine eigenvalue_pos_of_pos ((isSymmetric_adjoint_comp_self M).hasEigenvalue_eigenvalues _ i)
    fun x hx ↦ ?_
  have hMx : M x ≠ 0 := by
    change (LinearMap.equivOfDetNeZero M hdet) x ≠ 0
    exact ((LinearMap.equivOfDetNeZero M hdet).map_ne_zero_iff).mpr hx
  simpa only [RCLike.re_to_real, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hMx)

private noncomputable def boxOfGrid (n : ℕ) (Q : Fin n → Fin n → ℤ) (q : Fin n → ℤ)
    (hdet : LinearMap.det (gridLinear n Q) ≠ 0) : EuclideanBox n :=
  let M := gridLinear n Q; let hP := isSymmetric_adjoint_comp_self M
  ⟨-((LinearMap.equivOfDetNeZero M hdet).symm (gridShift n q)),
    hP.eigenvectorBasis finrank_euclideanSpace_fin,
    fun i ↦ ((n : ℝ) + 1) / √(hP.eigenvalues finrank_euclideanSpace_fin i),
    fun i ↦ div_pos (by positivity) (Real.sqrt_pos.mpr (eigenvalues_pos_of_det_ne_zero hdet i))⟩

private lemma mem_boxOfGrid_of_norm_le {n : ℕ} {Q : Fin n → Fin n → ℤ} {q : Fin n → ℤ}
    (hdet : LinearMap.det (gridLinear n Q) ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖gridLinear n Q x + gridShift n q‖ ≤ (n : ℝ) + 1) :
    x ∈ (boxOfGrid n Q q hdet).toSet := by
  let M := gridLinear n Q; let eM := LinearMap.equivOfDetNeZero M hdet
  let c := -(eM.symm (gridShift n q)); let hP := isSymmetric_adjoint_comp_self M
  let frame := hP.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let μ := hP.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hMc : M (x - c) = M x + gridShift n q := by
    rw [map_sub, sub_eq_add_neg, show -(M c) = gridShift n q by
      dsimp [c]; rw [map_neg, neg_neg]; exact eM.apply_symm_apply (gridShift n q)]
  have hsum := norm_sq_eq_sum_eigenvalues_sq M (x - c); rw [hMc] at hsum
  have hsq_le : ‖M x + gridShift n q‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (M x + gridShift n q)]) hx
  rw [EuclideanBox.mem_toSet_iff]; intro i
  have hμi : 0 < μ i := eigenvalues_pos_of_det_ne_zero hdet i
  have hterm : μ i * ⟪x - c, frame i⟫_ℝ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ μ j * ⟪x - c, frame j⟫_ℝ ^ 2)
      (fun j _ ↦ mul_nonneg (eigenvalues_pos_of_det_ne_zero hdet j).le (sq_nonneg _))
      (Finset.mem_univ i)).trans (hsum.symm.le.trans hsq_le)
  have hsq_in : ⟪x - c, frame i⟫_ℝ ^ 2 ≤ (((n : ℝ) + 1) / √(μ i)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hμi.le, le_div_iff₀ hμi, mul_comm]; exact hterm
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_in (div_nonneg (by positivity) (Real.sqrt_nonneg _)))

private lemma volume_real_boxOfGrid {n : ℕ} {Q : Fin n → Fin n → ℤ} {q : Fin n → ℤ}
    (hdet : LinearMap.det (gridLinear n Q) ≠ 0) :
    volume.real (boxOfGrid n Q q hdet).toSet =
      (2 * ((n : ℝ) + 1)) ^ n / |LinearMap.det (gridLinear n Q)| := by
  let M := gridLinear n Q; let μ := (isSymmetric_adjoint_comp_self M).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hprod_det : ∏ i : Fin n, μ i = (LinearMap.det M) ^ 2 := by
    have hdet' := (isSymmetric_adjoint_comp_self M).det_eq_prod_eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet'
    rw [← hdet', LinearMap.det_comp, linearMap_adjoint_det, sq]
  have hprod_sqrt : ∏ i : Fin n, √(μ i) = |LinearMap.det M| := by
    have hsq : (∏ i : Fin n, √(μ i)) ^ 2 = (LinearMap.det M) ^ 2 := by
      rw [← Finset.prod_pow]; exact (Finset.prod_congr rfl fun i _ ↦
        Real.sq_sqrt (eigenvalues_pos_of_det_ne_zero hdet i).le).trans hprod_det
    rw [← Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _), hsq,
      Real.sqrt_sq_eq_abs]
  rw [EuclideanBox.volume_real_toSet]; change (∏ i : Fin n, (2 * (((n : ℝ) + 1) / √(μ i)))) = _
  simp_rw [mul_div_assoc']; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
    hprod_sqrt]

private lemma opNorm_toEuclideanLin_le_of_entry_bound {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ∀ i j, |D i j| ≤ ε) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin D x‖ ≤ (n : ℝ) * ε * ‖x‖ := by
  have hcoord (i : Fin n) : ‖(Matrix.toEuclideanLin D x) i‖ ^ 2 ≤ ((n : ℝ) * ε ^ 2) * ‖x‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply]; change (Matrix.mulVec D x.ofLp i) ^ 2 ≤ _
    simp only [Matrix.mulVec, dotProduct]
    have h1 : ∑ j : Fin n, D i j ^ 2 ≤ (n : ℝ) * ε ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ sq_le_sq' (abs_le.mp (hD i j)).1 (abs_le.mp (hD i j)).2).trans
        (by simp)
    have h2 : ∑ j : Fin n, x.ofLp j ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ D i j)
      (fun j ↦ x.ofLp j)).trans (h2 ▸ mul_le_mul_of_nonneg_right h1 (by positivity))
  have hsq : ‖Matrix.toEuclideanLin D x‖ ^ 2 ≤ ((n : ℝ) * ε * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by
      simp; ring)
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) (norm_nonneg x))

private lemma det_perturbation_lower_bound {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hpert : ∀ x : EuclideanSpace ℝ (Fin n), ‖A.symm (M x - A x)‖ ≤ (1 / 2) * ‖x‖) :
    (1 / 2 : ℝ) ^ n * |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)| ≤
      |LinearMap.det M| := by
  let E := EuclideanSpace ℝ (Fin n); let L : E →ₗ[ℝ] E := (A.symm : E →ₗ[ℝ] E).comp M
  have hL_low (x : E) : (1 / 2 : ℝ) * ‖x‖ ≤ ‖L x‖ := by
    have hL_eq : L x = x + A.symm (M x - A x) := by
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub,
        LinearEquiv.symm_apply_apply]; abel
    have htri : ‖x‖ ≤ ‖L x‖ + ‖A.symm (M x - A x)‖ := by
      have hx : x = L x - A.symm (M x - A x) := by rw [hL_eq]; abel
      calc ‖x‖ = ‖L x - A.symm (M x - A x)‖ := congrArg norm hx
        _ ≤ ‖L x‖ + ‖A.symm (M x - A x)‖ := norm_sub_le _ _
    linarith [hpert x]
  have hL_inj : Function.Injective L := fun x y hxy ↦ by
    have h0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm := hL_low (x - y); rw [h0, norm_zero] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  have hball_sub : Metric.closedBall (0 : E) 1 ⊆ L '' Metric.closedBall (0 : E) 2 := by
    intro y hy; obtain ⟨x, rfl⟩ := LinearMap.injective_iff_surjective.mp hL_inj y
    exact ⟨x, by rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢; linarith [hL_low x], rfl⟩
  have hvol_unit_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hvol_le : 1 * volume.real (Metric.closedBall (0 : E) 1) ≤
      (|LinearMap.det L| * 2 ^ n) * volume.real (Metric.closedBall (0 : E) 1) := by
    have hmono := measureReal_mono (μ := (volume : Measure E)) hball_sub
      ((isCompact_closedBall (0 : E) 2).image
        (LinearMap.continuous_of_finiteDimensional L)).measure_lt_top.ne
    have hball2 : volume (Metric.closedBall (0 : E) 2) =
        ENNReal.ofReal ((2 : ℝ) ^ n) * volume (Metric.closedBall (0 : E) 1) := by
      simpa only [E, finrank_euclideanSpace_fin] using
        Measure.addHaar_closedBall' volume (0 : E) (by norm_num : (0 : ℝ) ≤ 2)
    simp only [Measure.real, Measure.addHaar_image_linearMap, hball2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ n)] at hmono
    rw [Measure.real]; linarith
  have hdetL : (1 / 2 : ℝ) ^ n ≤ |LinearMap.det L| := by
    have h1 := le_of_mul_le_mul_right hvol_le hvol_unit_pos
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  rw [show M = (A : E →ₗ[ℝ] E).comp L by ext x; simp [L], LinearMap.det_comp, abs_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hdetL (abs_nonneg _))

private lemma norm_linearMap_le_of_unit {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) {C : ℝ}
    (hC : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ‖L u‖ ≤ C)
    (v : EuclideanSpace ℝ (Fin n)) : ‖L v‖ ≤ C * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0; let u := (‖v‖⁻¹) • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    conv_lhs => rw [hv_eq, map_smul, norm_smul, Real.norm_of_nonneg hvn.le]
    nlinarith [hC u hu]

private lemma round_mem_Icc_of_abs_le {x M η : ℝ} (hη : 0 < η) (hx : |x| ≤ M) :
    round (x / η) ∈ Finset.Icc (-⌈M / η + 1⌉) ⌈M / η + 1⌉ := by
  have hr := abs_sub_round (x / η); rw [abs_sub_comm] at hr
  have htri : |(round (x / η) : ℝ)| - |x / η| ≤ |(round (x / η) : ℝ) - x / η| :=
    abs_sub_abs_le_abs_sub _ _
  have hdiv : |x / η| ≤ M / η := by rw [abs_div, abs_of_pos hη]; gcongr
  have hbd : |(round (x / η) : ℝ)| ≤ M / η + 1 / 2 := by linarith
  have hc := Int.le_ceil (M / η + 1); rcases abs_le.mp hbd with ⟨h1, h2⟩
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (by linarith : -(⌈M / η + 1⌉ : ℝ) ≤ round (x / η)),
    by exact_mod_cast (by linarith : (round (x / η) : ℝ) ≤ ⌈M / η + 1⌉)⟩

private lemma abs_round_mul_sub_le {x η : ℝ} (hη : 0 < η) :
    |(round (x / η) : ℝ) * η - x| ≤ η / 2 := by
  have hr := abs_sub_round (x / η); rw [abs_sub_comm] at hr
  rw [show (round (x / η) : ℝ) * η - x = ((round (x / η) : ℝ) - x / η) * η by
    field_simp [hη.ne'], abs_mul, abs_of_pos hη]
  linarith [mul_le_mul_of_nonneg_right hr hη.le]

private lemma john_affine_norm_bounds {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {K' : Set (EuclideanSpace ℝ (Fin n))} {c₀ : EuclideanSpace ℝ (Fin n)}
    (hK'_sub : K' ⊆ Metric.closedBall 0 2) (hball : Metric.closedBall c₀ δ ⊆ K')
    {e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (he_ball : Metric.closedBall 0 1 ⊆ e '' K') (he_outer : e '' K' ⊆ Metric.closedBall 0 n) :
    (∀ y : EuclideanSpace ℝ (Fin n), ‖e.linear.symm y‖ ≤ 4 * ‖y‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin n), ‖e.linear v‖ ≤ ((n : ℝ) / δ) * ‖v‖) ∧
      ‖e 0‖ ≤ 3 * (n : ℝ) / δ := by
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := e.linear.toLinearMap
  have he_apply (x : EuclideanSpace ℝ (Fin n)) : e x = A x + e 0 := by
    simpa [A, vadd_eq_add, add_comm] using e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) x
  have he_symm_diff (y : EuclideanSpace ℝ (Fin n)) : e.symm y - e.symm 0 = e.linear.symm y := by
    have heq : e (e.linear.symm y + e.symm 0) = y := by
      rw [he_apply, map_add, add_assoc, ← he_apply (e.symm 0), e.apply_symm_apply,
        show A (e.linear.symm y) = y from e.linear.apply_symm_apply y, add_zero]
    conv_lhs => rw [← heq, e.symm_apply_apply]
    abel
  have hAinv : ∀ y : EuclideanSpace ℝ (Fin n), ‖e.linear.symm y‖ ≤ 4 * ‖y‖ :=
    norm_linearMap_le_of_unit e.linear.symm.toLinearMap fun u hu ↦ by
      obtain ⟨_, hx₁, hx₁u⟩ := he_ball (mem_closedBall_zero_iff.mpr hu.le)
      obtain ⟨_, hx₀, hx₀0⟩ := he_ball (Metric.mem_closedBall_self zero_le_one)
      have hx₁_norm := mem_closedBall_zero_iff.mp (hK'_sub hx₁)
      have hx₀_norm := mem_closedBall_zero_iff.mp (hK'_sub hx₀)
      change ‖e.linear.symm u‖ ≤ 4
      rw [← he_symm_diff u, ← hx₁u, ← hx₀0, e.symm_apply_apply, e.symm_apply_apply]
      exact (norm_sub_le _ _).trans (by linarith)
  have hA : ∀ v : EuclideanSpace ℝ (Fin n), ‖A v‖ ≤ ((n : ℝ) / δ) * ‖v‖ :=
    norm_linearMap_le_of_unit A fun u hu ↦ (le_div_iff₀ hδ0).mpr (by
      have hx₁ := hball (show c₀ + δ • u ∈ Metric.closedBall c₀ δ by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ0.le, hu, mul_one])
      have hx₂ := hball (show c₀ - δ • u ∈ Metric.closedBall c₀ δ by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hδ0.le, hu, mul_one])
      have he₁ := mem_closedBall_zero_iff.mp (he_outer ⟨_, hx₁, rfl⟩)
      have he₂ := mem_closedBall_zero_iff.mp (he_outer ⟨_, hx₂, rfl⟩)
      have hdiff : e (c₀ + δ • u) - e (c₀ - δ • u) = (2 * δ) • A u := by
        rw [he_apply (c₀ + δ • u), he_apply (c₀ - δ • u), map_add, map_sub, map_smul]; module
      have hnorm : (2 * δ) * ‖A u‖ = ‖e (c₀ + δ • u) - e (c₀ - δ • u)‖ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [norm_sub_le (e (c₀ + δ • u)) (e (c₀ - δ • u))])
  have hb : ‖e 0‖ ≤ 3 * (n : ℝ) / δ := by
    have hc₀_mem : c₀ ∈ K' := hball (Metric.mem_closedBall_self hδ0.le)
    have hc₀_norm := mem_closedBall_zero_iff.mp (hK'_sub hc₀_mem)
    have hec₀ := mem_closedBall_zero_iff.mp (he_outer ⟨_, hc₀_mem, rfl⟩)
    have h1 : (n : ℝ) ≤ (n : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by nlinarith)
    rw [show e 0 = e c₀ - A c₀ by rw [he_apply c₀]; abel, mul_div_assoc]
    calc ‖e c₀ - A c₀‖ ≤ ‖e c₀‖ + ‖A c₀‖ := norm_sub_le _ _
      _ ≤ (n : ℝ) + ((n : ℝ) / δ) * 2 := add_le_add hec₀ ((hA c₀).trans (by gcongr))
      _ ≤ 3 * ((n : ℝ) / δ) := by linarith
  exact ⟨hAinv, hA, hb⟩

end BoxNetHelpers

/-- Explicit finite family of `EuclideanBox n`s approximating convex subsets containing a
`(δ, 1)`-tube inside `Metric.closedBall 0 2`. Empty unless `1 ≤ n` and `0 < δ ≤ 1 / 2`. -/
noncomputable def convexNetBoxes (n : ℕ) (δ : ℝ) : Finset (EuclideanBox n) :=
  if 1 ≤ n ∧ 0 < δ ∧ δ ≤ 1 / 2 then
    @Finset.image _ (EuclideanBox n) (Classical.decEq _)
      (fun p : {p // p ∈ activeCoordGrid n δ} ↦
        boxOfGrid n p.1.1 p.1.2
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp p.2).2)
      (activeCoordGrid n δ).attach
  else ∅

/-- Dimension-dependent volume inflation constant `(4 * (n + 1)) ^ n / vol(B(0, 1))` for
`PaperLib.Analysis.Kakeya.convexNetBoxes`. -/
@[expose]
noncomputable def netVolumeConst (n : ℕ) : ℝ :=
  (4 * ((n : ℝ) + 1)) ^ n / volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- `PaperLib.Analysis.Kakeya.netVolumeConst n` is strictly positive for every `n : ℕ`. -/
lemma netVolumeConst_pos (n : ℕ) : 0 < netVolumeConst n := by
  dsimp only [netVolumeConst]
  exact div_pos (by positivity) (ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top.ne)

private lemma john_box_volume_le {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {K K' : Set (EuclideanSpace ℝ (Fin n))} {c₀ : EuclideanSpace ℝ (Fin n)}
    (hK_vol : 0 < volume.real K) (hK'_comp : IsCompact K')
    (hK'_eq : volume K' = volume (K ∩ Metric.closedBall 0 2))
    (hball : Metric.closedBall c₀ δ ⊆ K')
    {e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (he_ball : Metric.closedBall 0 1 ⊆ e '' K') {Q : Fin n → Fin n → ℤ} {q : Fin n → ℤ}
    (hdet : LinearMap.det (gridLinear n Q) ≠ 0)
    (hdet_lb : (1 / 2 : ℝ) ^ n * |LinearMap.det (e.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)| ≤
      |LinearMap.det (gridLinear n Q)|) :
    volume.real (boxOfGrid n Q q hdet).toSet ≤ netVolumeConst n * volume.real K := by
  let E := EuclideanSpace ℝ (Fin n); let A : E →ₗ[ℝ] E := e.linear.toLinearMap; let b : E := e 0
  have he_apply (x : E) : e x = A x + b := by
    simpa [A, b, vadd_eq_add, add_comm] using e.map_vadd (0 : E) x
  have hvol_unit_le : volume.real (Metric.closedBall (0 : E) 1) ≤
      |LinearMap.det A| * volume.real K' := by
    have he_img : e '' K' = (fun y ↦ y + b) '' (A '' K') := by
      ext y; simp only [Set.mem_image, he_apply]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨A x, ⟨x, hx, rfl⟩, hxy⟩, fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
    have hvol_eK' : volume.real (e '' K') = |LinearMap.det A| * volume.real K' := by
      rw [he_img, Measure.real, image_add_right, measure_preimage_add_right,
        Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl
    rw [← hvol_eK']
    exact measureReal_mono he_ball ((hK'_comp.image (AffineMap.continuous_linear_iff.1
      e.toAffineMap.linear.continuous_of_finiteDimensional)).measure_lt_top.ne)
  have hvol_K' : volume.real K' ≤ volume.real K := by
    rw [Measure.real, hK'_eq, ← Measure.real]
    exact measureReal_mono Set.inter_subset_left (ENNReal.toReal_pos_iff.mp hK_vol).2.ne
  have hunit_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hK'_pos : 0 < volume.real K' :=
    (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume c₀ hδ0).ne'
      (isCompact_closedBall c₀ δ).measure_lt_top.ne).trans_le
      (measureReal_mono hball hK'_comp.measure_lt_top.ne)
  have hA_det_pos : 0 < |LinearMap.det A| := abs_pos.mpr (LinearEquiv.isUnit_det' e.linear).ne_zero
  rw [volume_real_boxOfGrid hdet]; dsimp only [netVolumeConst]
  calc (2 * ((n : ℝ) + 1)) ^ n / |LinearMap.det (gridLinear n Q)|
      ≤ (2 * ((n : ℝ) + 1)) ^ n / ((1 / 2 : ℝ) ^ n * |LinearMap.det A|) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) hA_det_pos) hdet_lb
    _ = (4 * ((n : ℝ) + 1)) ^ n / |LinearMap.det A| := by
        rw [div_eq_div_iff (by positivity) hA_det_pos.ne']
        calc (2 * ((n : ℝ) + 1)) ^ n * |LinearMap.det A|
            = ((4 * ((n : ℝ) + 1)) * (1 / 2 : ℝ)) ^ n * |LinearMap.det A| := by congr 2; ring
          _ = (4 * ((n : ℝ) + 1)) ^ n * ((1 / 2 : ℝ) ^ n * |LinearMap.det A|) := by
                rw [mul_pow, mul_assoc]
    _ ≤ (4 * ((n : ℝ) + 1)) ^ n / (volume.real (Metric.closedBall (0 : E) 1) / volume.real K') :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hunit_pos hK'_pos)
          ((div_le_iff₀ hK'_pos).mpr hvol_unit_le)
    _ = ((4 * ((n : ℝ) + 1)) ^ n / volume.real (Metric.closedBall (0 : E) 1)) *
          volume.real K' := by field_simp [hunit_pos.ne', hK'_pos.ne']
    _ ≤ ((4 * ((n : ℝ) + 1)) ^ n / volume.real (Metric.closedBall (0 : E) 1)) * volume.real K :=
        mul_le_mul_of_nonneg_left hvol_K' (by positivity)

/-- In dimension `0`, `PaperLib.Analysis.Kakeya.convexNetBoxes 0 δ` is empty. -/
@[simp]
lemma convexNetBoxes_zero (δ : ℝ) : convexNetBoxes 0 δ = ∅ := by simp [convexNetBoxes]

/-- For nonpositive `δ`, `PaperLib.Analysis.Kakeya.convexNetBoxes n δ` is empty. -/
@[simp]
lemma convexNetBoxes_of_nonpos {n : ℕ} {δ : ℝ} (hδ : δ ≤ 0) : convexNetBoxes n δ = ∅ := by
  simp [convexNetBoxes, hδ.not_gt]

private lemma card_Icc_neg_self_le {K : ℤ} {C B R : ℝ} (hK : 0 ≤ K)
    (hlt : (K : ℝ) < C * B + 2) (hR : 2 * C * B + 5 ≤ R) :
    ((Finset.Icc (-K) K).card : ℝ) ≤ R := by
  have hto : ((Finset.Icc (-K) K).card : ℝ) = 2 * (K : ℝ) + 1 := by
    rw [Int.card_Icc, show K + 1 - -K = 2 * K + 1 by ring]
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ 2 * K + 1)
  rw [hto]; linarith

/-- Cardinality upper bound `(27 * n ^ 3 / δ) ^ (4 * n ^ 2)` for
`PaperLib.Analysis.Kakeya.convexNetBoxes`. -/
theorem convexNetBoxes_card_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ((convexNetBoxes n δ).card : ℝ) ≤ (27 * (n : ℝ) ^ 3 / δ) ^ (4 * n ^ 2) := by
  classical
  have hcond : 1 ≤ n ∧ 0 < δ ∧ δ ≤ 1 / 2 := ⟨hn, hδ0, hδ1⟩
  have hcard1 : ((convexNetBoxes n δ).card : ℝ) ≤ ((coordGridBox n δ).card : ℝ) := by
    rw [convexNetBoxes, ite_eq_left hcond]; exact_mod_cast (Finset.card_image_le.trans (by
      rw [Finset.card_attach]
      exact Finset.card_le_card (@Finset.filter_subset _ _ (Classical.decPred _) _)))
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hB2 : (2 : ℝ) ≤ (n : ℝ) ^ 3 / δ :=
    (le_div_iff₀ hδ0).mpr (by linarith [one_le_pow₀ hn1 (n := 3)])
  have hIcc₁ : ((Finset.Icc (-⌈4 * (n : ℝ) ^ 3 / δ + 1⌉)
      ⌈4 * (n : ℝ) ^ 3 / δ + 1⌉).card : ℝ) ≤ 27 * ((n : ℝ) ^ 3 / δ) :=
    card_Icc_neg_self_le (C := 4) (B := (n : ℝ) ^ 3 / δ) (Int.ceil_nonneg (by positivity))
      (by rw [← mul_div_assoc]; linarith [Int.ceil_lt_add_one (4 * (n : ℝ) ^ 3 / δ + 1)])
      (by linarith)
  have hIcc₂ : ((Finset.Icc (-⌈12 * (n : ℝ) ^ 2 / δ + 1⌉)
      ⌈12 * (n : ℝ) ^ 2 / δ + 1⌉).card : ℝ) ≤ 27 * ((n : ℝ) ^ 3 / δ) := by
    have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have hdiv : 12 * (n : ℝ) ^ 2 / δ ≤ 12 * ((n : ℝ) ^ 3 / δ) := by rw [mul_div_assoc]; gcongr
    exact card_Icc_neg_self_le (C := 12) (B := (n : ℝ) ^ 3 / δ) (Int.ceil_nonneg (by positivity))
      (by linarith [Int.ceil_lt_add_one (12 * (n : ℝ) ^ 2 / δ + 1)]) (by linarith)
  have hgrid : ((coordGridBox n δ).card : ℝ) ≤ (27 * (n : ℝ) ^ 3 / δ) ^ (n ^ 2 + n) := by
    simp only [coordGridBox, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_fin, Nat.cast_mul, Nat.cast_pow]
    have hp11 := pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc₁ n) n
    have hp2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc₂ n
    rw [mul_div_assoc (27 : ℝ)]
    exact (mul_le_mul hp11 hp2 (by positivity) (by positivity)).trans_eq
      (by rw [← pow_mul, ← pow_add, show n * n = n ^ 2 by rw [sq]])
  exact hcard1.trans (hgrid.trans (pow_le_pow_right₀ (by rw [mul_div_assoc]; linarith)
    (by nlinarith)))

/-- **Finite-box net approximation of convex bodies in `Metric.closedBall 0 2`**: for `1 ≤ n`,
`0 < δ ≤ 1 / 2`, and any convex set `K` of positive finite real volume containing at least one
`(δ, 1)`-tube inside `Metric.closedBall 0 2`, there exists `B ∈ convexNetBoxes n δ` containing
`K ∩ Metric.closedBall 0 2` with `volume.real B.toSet ≤ netVolumeConst n * volume.real K`. -/
theorem exists_convexNetBox_superset {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K) (hK_vol : 0 < volume.real K)
    (hK_tube : ∃ T₀ : EuclideanTube n,
      T₀.radius = δ ∧ T₀.length = 1 ∧ T₀.toSet ⊆ K ∩ Metric.closedBall 0 2) :
    ∃ B ∈ convexNetBoxes n δ, K ∩ Metric.closedBall 0 2 ⊆ B.toSet ∧
      volume.real B.toSet ≤ netVolumeConst n * volume.real K := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hNontriv : Nontrivial E := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩; norm_num at this⟩⟩
  obtain ⟨T₀, hT₀_rad, hT₀_len, hT₀_sub⟩ := hK_tube
  let K₀ : Set E := K ∩ Metric.closedBall 0 2; let K' : Set E := closure K₀
  have hK₀_conv : Convex ℝ K₀ := hK_conv.inter (convex_closedBall 0 2)
  have hK'_sub : K' ⊆ Metric.closedBall (0 : E) 2 :=
    closure_minimal Set.inter_subset_right isClosed_closedBall
  have hK'_comp : IsCompact K' :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset isClosed_closure hK'_sub
  have hball_T₀ : Metric.closedBall T₀.center δ ⊆ K' := fun x hx ↦ by
    refine subset_closure (hT₀_sub ?_); rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [EuclideanTube.mem_toSet_iff, hT₀_rad, hT₀_len]
    refine ⟨(Metric.norm_orthReject_le T₀.norm_dir _).trans hx, ?_⟩
    calc |⟪x - T₀.center, T₀.dir⟫_ℝ| ≤ ‖x - T₀.center‖ * ‖T₀.dir‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 / 2 := by rw [T₀.norm_dir, mul_one]; linarith
  have hK'_int : (interior K').Nonempty := ⟨T₀.center, interior_mono hball_T₀
    (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hδ0))⟩
  obtain ⟨e, he_ball, he_outer, -⟩ :=
    Convex.exists_affineEquiv_john_ellipsoid hK₀_conv.closure hK'_comp hK'_int
  rw [finrank_euclideanSpace_fin] at he_outer
  obtain ⟨hAinv_bound, hA_bound, hb_bound⟩ :=
    john_affine_norm_bounds hδ0 (hδ1.trans (by norm_num)) hK'_sub hball_T₀ he_ball he_outer
  let A : E →ₗ[ℝ] E := e.linear.toLinearMap; let b : E := e 0
  have he_apply (x : E) : e x = A x + b := by
    simpa [A, b, vadd_eq_add, add_comm] using e.map_vadd (0 : E) x
  let A_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanLin.symm A
  have hA_eq : Matrix.toEuclideanLin A_mat = A := Matrix.toEuclideanLin.apply_symm_apply A
  have hAmat_bound (i j : Fin n) : |A_mat i j| ≤ (n : ℝ) / δ := by
    have h1 := congrArg (fun f : E ↦ f i) (show Matrix.toEuclideanLin A_mat
      (EuclideanSpace.single j 1) = A (EuclideanSpace.single j 1) by rw [hA_eq])
    rw [Matrix.toLpLin_apply] at h1
    have hcol : A_mat i j = (A (EuclideanSpace.single j 1)) i := by
      simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply] using h1
    have hi : |(A (EuclideanSpace.single j 1)) i| ≤ ‖A (EuclideanSpace.single j 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A (EuclideanSpace.single j 1)) i
    rw [hcol]
    exact hi.trans ((hA_bound _).trans_eq (by simp [PiLp.norm_single]))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  let η₁ : ℝ := 1 / (4 * (n : ℝ) ^ 2); let η₂ : ℝ := 1 / (4 * (n : ℝ))
  let Q : Fin n → Fin n → ℤ := fun i j ↦ round (A_mat i j / η₁)
  let q : Fin n → ℤ := fun i ↦ round (b i / η₂)
  have hQ_mem : Q ∈ Fintype.piFinset fun _ : Fin n ↦ Fintype.piFinset fun _ : Fin n ↦
      Finset.Icc (-⌈4 * (n : ℝ) ^ 3 / δ + 1⌉) ⌈4 * (n : ℝ) ^ 3 / δ + 1⌉ := by
    rw [Fintype.mem_piFinset]; intro i; rw [Fintype.mem_piFinset]; intro j
    have hr := round_mem_Icc_of_abs_le (by positivity : 0 < η₁) (hAmat_bound i j)
    rwa [show ((n : ℝ) / δ) / η₁ = 4 * (n : ℝ) ^ 3 / δ by dsimp [η₁]; field_simp [hn_pos.ne']] at hr
  have hq_mem : q ∈ Fintype.piFinset fun _ : Fin n ↦
      Finset.Icc (-⌈12 * (n : ℝ) ^ 2 / δ + 1⌉) ⌈12 * (n : ℝ) ^ 2 / δ + 1⌉ := by
    rw [Fintype.mem_piFinset]; intro i
    have hbi : |b i| ≤ 3 * (n : ℝ) / δ := by
      have hi : |b i| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b i
      exact hi.trans hb_bound
    have hr := round_mem_Icc_of_abs_le (by positivity : 0 < η₂) hbi
    rwa [show (3 * (n : ℝ) / δ) / η₂ = 12 * (n : ℝ) ^ 2 / δ by
      dsimp [η₂]; field_simp [hn_pos.ne']; ring] at hr
  have hMdiff_norm (x : E) : ‖gridLinear n Q x - A x‖ ≤ (1 / (8 * (n : ℝ))) * ‖x‖ := by
    have hD (i j : Fin n) : |(gridMatrix n Q - A_mat) i j| ≤ 1 / (8 * (n : ℝ) ^ 2) :=
      (abs_round_mul_sub_le (by positivity : 0 < η₁)).trans_eq (by dsimp [η₁]; ring)
    rw [show gridLinear n Q x - A x = Matrix.toEuclideanLin (gridMatrix n Q - A_mat) x by
      rw [map_sub, hA_eq]; rfl]
    exact (opNorm_toEuclideanLin_le_of_entry_bound (gridMatrix n Q - A_mat)
      (by positivity : 0 ≤ 1 / (8 * (n : ℝ) ^ 2)) hD x).trans_eq
      (by congr 1; field_simp [hn_pos.ne'])
  have hbdiff_norm : ‖gridShift n q - b‖ ≤ 1 / 4 := by
    have hsq : ‖gridShift n q - b‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖(gridShift n q - b) i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 / (8 * (n : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hc : |(gridShift n q - b) i| ≤ 1 / (8 * (n : ℝ)) :=
              (abs_round_mul_sub_le (by positivity : 0 < η₂)).trans_eq (by dsimp [η₂]; ring)
            rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
        _ = 1 / (64 * (n : ℝ)) := by simp; field_simp [hn_pos.ne']; ring
        _ ≤ (1 / 4 : ℝ) ^ 2 := by rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num, one_div, one_div,
            inv_le_inv₀ (by positivity) (by norm_num)]; linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hpert (x : E) : ‖e.linear.symm (gridLinear n Q x - A x)‖ ≤ (1 / 2) * ‖x‖ := by
    have hn_le : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]; linarith
    exact (hAinv_bound _).trans ((mul_le_mul_of_nonneg_left (hMdiff_norm x)
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_right hn_le (norm_nonneg x)))
  have hdet_lb := det_perturbation_lower_bound e.linear (gridLinear n Q) hpert
  have hA_det_pos : 0 < |LinearMap.det A| := abs_pos.mpr (LinearEquiv.isUnit_det' e.linear).ne_zero
  have hdet : LinearMap.det (gridLinear n Q) ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) hA_det_pos) hdet_lb)
  let B : EuclideanBox n := boxOfGrid n Q q hdet
  have hB_mem : B ∈ convexNetBoxes n δ := by
    rw [convexNetBoxes, ite_eq_left ⟨hn, hδ0, hδ1⟩]
    exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr
      ⟨⟨(Q, q), (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_product.mpr ⟨hQ_mem, hq_mem⟩, hdet⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hK₀_sub_B : K₀ ⊆ B.toSet := fun x hx ↦ by
    have hx' : x ∈ K' := subset_closure hx
    have hx_norm := mem_closedBall_zero_iff.mp (hK'_sub hx')
    have hex_norm : ‖A x + b‖ ≤ n := by
      simpa [he_apply] using mem_closedBall_zero_iff.mp (he_outer ⟨x, hx', rfl⟩)
    refine mem_boxOfGrid_of_norm_le hdet ?_
    have htri : ‖gridLinear n Q x + gridShift n q‖ ≤
        ‖A x + b‖ + ‖gridLinear n Q x - A x‖ + ‖gridShift n q - b‖ := by
      calc ‖gridLinear n Q x + gridShift n q‖
          = ‖(A x + b + (gridLinear n Q x - A x)) + (gridShift n q - b)‖ := by congr 1; abel
        _ ≤ ‖A x + b + (gridLinear n Q x - A x)‖ + ‖gridShift n q - b‖ := norm_add_le _ _
        _ ≤ (‖A x + b‖ + ‖gridLinear n Q x - A x‖) + ‖gridShift n q - b‖ :=
            add_le_add (norm_add_le _ _) le_rfl
    have h8n : (1 / (8 * (n : ℝ))) * 2 ≤ 1 / 4 := by
      rw [show (1 / (8 * (n : ℝ))) * 2 = 1 / (4 * (n : ℝ)) by ring, one_div, one_div,
        inv_le_inv₀ (by positivity) (by norm_num)]; linarith
    linarith [hMdiff_norm x,
      mul_le_mul_of_nonneg_left hx_norm (by positivity : 0 ≤ 1 / (8 * (n : ℝ)))]
  have hvol_B : volume.real B.toSet ≤ netVolumeConst n * volume.real K :=
    john_box_volume_le hδ0 hK_vol hK'_comp
      (measure_congr (closure_ae_eq_of_null_frontier (hK₀_conv.addHaar_frontier volume)))
      hball_T₀ he_ball hdet hdet_lb
  exact ⟨B, hB_mem, hK₀_sub_B, hvol_B⟩

example :
    ∃ B ∈ convexNetBoxes 1 (1 / 2),
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ Metric.closedBall 0 2 ⊆ B.toSet ∧
      volume.real B.toSet ≤
        netVolumeConst 1 * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  let T₀ : EuclideanTube 1 :=
    { center := 0, dir := EuclideanSpace.single 0 1, radius := 1 / 2, length := 1
      norm_dir := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
      radius_pos := by norm_num, length_pos := one_pos }
  have hT₀_ball : T₀.toSet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    T₀.toSet_subset_closedBall.trans (Metric.closedBall_subset_closedBall (Real.sqrt_le_iff.mpr
      ⟨zero_le_one, (by norm_num : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ 1 ^ 2)⟩))
  exact exists_convexNetBox_superset (n := 1) le_rfl (by norm_num) le_rfl
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top.ne)
    ⟨T₀, rfl, rfl, Set.subset_inter hT₀_ball
      (hT₀_ball.trans (Metric.closedBall_subset_closedBall (by norm_num)))⟩

/-! ### 2. Poisson–Chernoff random subsampling -/

section Subsampling

/-- Minimum cardinality constant in
`PaperLib.Analysis.Kakeya.exists_subsample_maxConvexDensity_le_log`. -/
@[expose]
def subsamplingCardConst : ℝ := 32

/-- Definitional unfolding of `PaperLib.Analysis.Kakeya.subsamplingCardConst`. -/
lemma subsamplingCardConst_def : subsamplingCardConst = 32 := rfl

/-- `PaperLib.Analysis.Kakeya.subsamplingCardConst` is strictly positive. -/
lemma subsamplingCardConst_pos : 0 < subsamplingCardConst := by
  rw [subsamplingCardConst_def]; norm_num

/-- Target logarithmic density coefficient produced by
`PaperLib.Analysis.Kakeya.exists_subsample_maxConvexDensity_le_log`. -/
@[expose]
noncomputable def subsamplingDensityConst (n : ℕ) : ℝ :=
  netVolumeConst n * (2 * (n : ℝ) ^ 2 * (3 * (n : ℝ) + 6) + 2)

/-- Definitional unfolding of `PaperLib.Analysis.Kakeya.subsamplingDensityConst`. -/
lemma subsamplingDensityConst_def (n : ℕ) :
    subsamplingDensityConst n =
      netVolumeConst n * (2 * (n : ℝ) ^ 2 * (3 * (n : ℝ) + 6) + 2) := rfl

/-- `PaperLib.Analysis.Kakeya.subsamplingDensityConst n` is strictly positive for every `n : ℕ`. -/
lemma subsamplingDensityConst_pos (n : ℕ) : 0 < subsamplingDensityConst n := by
  rw [subsamplingDensityConst_def]; exact mul_pos (netVolumeConst_pos n) (by positivity)

private lemma net_card_mul_rpow_le_quarter {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (27 * (n : ℝ) ^ 3 / δ) ^ (4 * n ^ 2) *
      (δ / 2) ^ (2 * n ^ 2 * (3 * n + 6) + 2) ≤ 1 / 4 := by
  let K : ℕ := 2 * n ^ 2 * (3 * n + 6) + 2
  have h2d : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have hbase : 27 * (n : ℝ) ^ 3 / 2 ≤ (2 : ℝ) ^ (3 * n + 4) := by
    have hcube := pow_le_pow_left₀ (Nat.cast_nonneg n) hn2 3
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    have h16 : (16 : ℝ) * ((2 : ℝ) ^ n) ^ 3 = (2 : ℝ) ^ (3 * n + 4) := by
      rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; ring_nf
    linarith
  have hK_ge : 4 * n ^ 2 ≤ K := by dsimp [K]; nlinarith
  have hpow : 4 * (27 * (n : ℝ) ^ 3 / 2) ^ (4 * n ^ 2) ≤ (2 / δ) ^ (K - 4 * n ^ 2) := by
    have hK_exp : (3 * n + 4) * (4 * n ^ 2) + 2 ≤ 2 * (K - 4 * n ^ 2) := by
      zify [hK_ge]; dsimp [K]; ring_nf; nlinarith
    calc 4 * (27 * (n : ℝ) ^ 3 / 2) ^ (4 * n ^ 2)
        ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (3 * n + 4)) ^ (4 * n ^ 2) := by norm_num; gcongr
      _ = (2 : ℝ) ^ ((3 * n + 4) * (4 * n ^ 2) + 2) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ (2 * (K - 4 * n ^ 2)) := pow_le_pow_right₀ (by norm_num) hK_exp
      _ = (4 : ℝ) ^ (K - 4 * n ^ 2) := by rw [pow_mul]; norm_num
      _ ≤ (2 / δ) ^ (K - 4 * n ^ 2) := pow_le_pow_left₀ (by norm_num) h2d _
  have hprod_eq : (2 / δ) ^ (K - 4 * n ^ 2) * (2 / δ) ^ (4 * n ^ 2) = (2 / δ) ^ K := by
    rw [← pow_add, Nat.sub_add_cancel hK_ge]
  rw [show 27 * (n : ℝ) ^ 3 / δ = (27 * (n : ℝ) ^ 3 / 2) * (2 / δ) by ring, mul_pow,
    show (δ / 2) ^ K = ((2 / δ) ^ K)⁻¹ by rw [← inv_pow, inv_div]]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (2 / δ) ^ K)
  calc ((27 * (n : ℝ) ^ 3 / 2) ^ (4 * n ^ 2) * (2 / δ) ^ (4 * n ^ 2) * ((2 / δ) ^ K)⁻¹) *
        (2 / δ) ^ K
      = (27 * (n : ℝ) ^ 3 / 2) ^ (4 * n ^ 2) * (2 / δ) ^ (4 * n ^ 2) := by field_simp
    _ ≤ ((2 / δ) ^ (K - 4 * n ^ 2) / 4) * (2 / δ) ^ (4 * n ^ 2) := by gcongr; linarith
    _ = 1 / 4 * (2 / δ) ^ K := by rw [← hprod_eq]; ring

private lemma bernoulliProd_ae_zero_one (N : ℕ) (p : unitInterval) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)), ∀ i : Fin N, ω i = 0 ∨ ω i = 1 := by
  refine Filter.eventually_all.mpr fun i ↦ ?_
  rw [(hasLaw_eval_pi_bernoulliMeasure (ι := Fin N) p i).ae_iff
    (p := fun k : ℕ ↦ k = 0 ∨ k = 1) Measurable.of_discrete, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete (by simp) (by simp)

private lemma bernoulliProd_badCard_le (N : ℕ) {δ M : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hM1 : 1 ≤ M) (hcard : subsamplingCardConst * M * Real.log (2 / δ) ≤ (N : ℝ)) :
    let p : unitInterval := ⟨1 / (2 * M), by positivity, by
      rw [div_le_one (by positivity)]; linarith⟩
    (Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)).real
      {ω | ((Finset.univ.filter fun i : Fin N ↦ ω i = 1).card : ℝ) < (N : ℝ) / (4 * M)} ≤
      1 / 3 := by
  intro p; let μ := Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)
  have hsub_ae : {ω : Fin N → ℕ |
      ((Finset.univ.filter fun i : Fin N ↦ ω i = 1).card : ℝ) < (N : ℝ) / (4 * M)} ≤ᵐ[μ]
      {ω : Fin N → ℕ | ((∑ i : Fin N, ω i : ℕ) : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * N)} := by
    filter_upwards [bernoulliProd_ae_zero_one N p] with ω hω hlt
    have hcard_eq : (Finset.univ.filter fun i : Fin N ↦ ω i = 1).card = ∑ i : Fin N, ω i := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by rcases hω i with hi | hi <;> simp [hi]
    have hpN : (1 - 1 / 2) * ((p : ℝ) * N) = (N : ℝ) / (4 * M) := by
      change (1 - 1 / 2) * ((1 / (2 * M)) * N) = _; ring
    have hcard_lt : ((∑ i : Fin N, ω i : ℕ) : ℝ) < (N : ℝ) / (4 * M) := by
      change ((Finset.univ.filter fun i : Fin N ↦ ω i = 1).card : ℝ) < _ at hlt
      rwa [← hcard_eq]
    linarith
  have hcher := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_sum_pi_bernoulliMeasure (Fin N) p) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hmono : μ.real {ω : Fin N → ℕ |
      ((Finset.univ.filter fun i : Fin N ↦ ω i = 1).card : ℝ) < (N : ℝ) / (4 * M)} ≤
      Real.exp (-((p : ℝ) * N) * (1 / 2) ^ 2 / 2) := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)).trans ?_
    change (Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)).real _ ≤ _
    simpa [Fintype.card_fin] using hcher
  have hlog : 1 < Real.log (2 / δ) := (Real.lt_log_iff_exp_lt (by positivity)).mpr (by
    have h4 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith [Real.exp_one_lt_d9])
  have hexp_bound : -((p : ℝ) * N) * (1 / 2) ^ 2 / 2 ≤ -2 := by
    change -(1 / (2 * M) * N) * (1 / 2) ^ 2 / 2 ≤ -2; rw [subsamplingCardConst_def] at hcard
    have h2le : 2 * Real.log (2 / δ) ≤ (N : ℝ) / (16 * M) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [show -(1 / (2 * M) * (N : ℝ)) * (1 / 2) ^ 2 / 2 = -((N : ℝ) / (16 * M)) by ring]; linarith
  have hexp2 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos 2)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  exact hmono.trans ((Real.exp_le_exp.mpr hexp_bound).trans hexp2)

private lemma bernoulliProd_badBox_le {n N : ℕ} (hn : 1 ≤ n) {δ M v₀ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hM1 : 1 ≤ M) (hv₀_pos : 0 < v₀) {𝕋 : Finset (EuclideanTube n)}
    (hM_dens : maxConvexDensity 𝕋 EuclideanTube.toSet ≤ M)
    {τ : Fin N → EuclideanTube n} (hτ_mem : ∀ i, τ i ∈ 𝕋) (hτ_inj : Function.Injective τ)
    (hτ_bij : ∀ T ∈ 𝕋, ∃ i, τ i = T) (hT_vol : ∀ {T}, T ∈ 𝕋 → volume.real T.toSet = v₀)
    (B : EuclideanBox n) (idx : Finset (Fin N))
    (hidx : ∀ i, i ∈ idx ↔ (τ i).toSet ⊆ B.toSet) :
    let p : unitInterval := ⟨1 / (2 * M), by positivity, by
      rw [div_le_one (by positivity)]; linarith⟩
    let K : ℕ := 2 * n ^ 2 * (3 * n + 6) + 2
    (Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)).real
      {ω | (K : ℝ) * Real.log (2 / δ) * (volume.real B.toSet / v₀) ≤
        ∑ i ∈ idx, if ω i = 1 then (1 : ℝ) else 0} ≤ (δ / 2) ^ K := by
  classical
  intro p K
  let μ := Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)
  let X (i : Fin N) (ω : Fin N → ℕ) : ℝ := if ω i = 1 then 1 else 0
  have hlog : 1 < Real.log (2 / δ) := (Real.lt_log_iff_exp_lt (by positivity)).mpr (by
    have h4 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith [Real.exp_one_lt_d9])
  rcases idx.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · have hzero : {ω : Fin N → ℕ | (K : ℝ) * Real.log (2 / δ) * (volume.real B.toSet / v₀) ≤
        ∑ i ∈ idx, X i ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, hemp, Finset.sum_empty, Set.mem_empty_iff_false,
        iff_false, not_le]
      exact mul_pos (mul_pos (by positivity) (zero_lt_one.trans hlog))
        (div_pos B.volume_real_toSet_pos hv₀_pos)
    change μ.real _ ≤ _; rw [hzero, measureReal_empty]; positivity
  · have hv₀_le_B : v₀ ≤ volume.real B.toSet := by
      rw [← hT_vol (hτ_mem i₀)]
      exact measureReal_mono ((hidx i₀).mp hi₀) B.volume_toSet_lt_top.ne
    let R_B : ℝ := volume.real B.toSet / v₀
    have hRB_ge : 1 ≤ R_B := (one_le_div hv₀_pos).mpr hv₀_le_B
    let m_ub : ℝ := R_B / 2
    have hX_meas (i : Fin N) : Measurable (X i) :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)
    have hX_indep : iIndepFun X μ := (iIndepFun_eval_pi_bernoulliMeasure (Fin N) p).comp
      (fun _ k ↦ if k = 1 then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
    have hX_int (i : Fin N) : ∫ ω, X i ω ∂μ = (p : ℝ) := by
      let S : Set (Fin N → ℕ) := {ω | ω i = 1}
      have hS : MeasurableSet S := (measurableSet_singleton 1).preimage (measurable_pi_apply i)
      have h1 : X i = S.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : ω i = 1 <;> simp [X, S, h]
      rw [h1, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
      exact measureReal_eq_one_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure p i)
    have hdens_B := (convexPackDensity_le_maxConvexDensity B.convex_toSet
      B.volume_real_toSet_pos).trans hM_dens
    have hsum_vol_B : (idx.card : ℝ) * v₀ ≤ M * volume.real B.toSet := by
      rw [convexPackDensity_def, div_le_iff₀ B.volume_real_toSet_pos] at hdens_B
      have hbij := (Finset.sum_bij (s := Finset.univ) (t := 𝕋) (fun i _ ↦ τ i)
        (fun i _ ↦ hτ_mem i) (fun i _ j _ h ↦ hτ_inj h)
        (fun T hT ↦ ⟨(hτ_bij T hT).choose, Finset.mem_univ _, (hτ_bij T hT).choose_spec⟩)
        (fun _ _ ↦ rfl) (g := fun T ↦ Set.indicator {T | T.toSet ⊆ B.toSet}
          (fun T ↦ volume.real T.toSet) T)).symm
      have hsum_eq : (idx.card : ℝ) * v₀ =
          ∑ T ∈ 𝕋, Set.indicator {T | T.toSet ⊆ B.toSet} (fun T ↦ volume.real T.toSet) T := by
        rw [hbij]
        have hidxf : idx = Finset.univ.filter fun i : Fin N ↦ (τ i).toSet ⊆ B.toSet := by
          ext i; simp [hidx i]
        calc (idx.card : ℝ) * v₀ = ∑ _i ∈ idx, v₀ := by simp [nsmul_eq_mul]
          _ = ∑ i : Fin N, if (τ i).toSet ⊆ B.toSet then v₀ else 0 := by
              rw [hidxf]; exact Finset.sum_filter _ _
          _ = _ := Finset.sum_congr rfl fun i _ ↦ by
              by_cases hsub : (τ i).toSet ⊆ B.toSet
              · simp [Set.indicator_of_mem, hsub, hT_vol (hτ_mem i)]
              · simp [Set.indicator_of_notMem, hsub]
      linarith
    have hm_ub_le : ∑ i ∈ idx, ∫ ω, X i ω ∂μ ≤ m_ub := by
      simp_rw [hX_int]; rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (idx.card : ℝ) ≤ M * R_B := by
        rw [← mul_le_mul_iff_left₀ hv₀_pos]
        exact hsum_vol_B.trans_eq (by dsimp [R_B]; field_simp [hv₀_pos.ne'])
      calc (idx.card : ℝ) * (p : ℝ) ≤ (M * R_B) * (1 / (2 * M)) :=
            mul_le_mul_of_nonneg_right hcard_le (unitInterval.nonneg p)
        _ = m_ub := by dsimp [m_ub]; field_simp [(lt_of_lt_of_le one_pos hM1).ne']
    let t_B : ℝ := (K : ℝ) * Real.log (2 / δ) * R_B
    have hK20 : 20 ≤ K := by dsimp [K]; nlinarith
    have hmt : m_ub ≤ t_B := by
      have h20 : (20 : ℝ) ≤ K := by exact_mod_cast hK20
      have h12 : (1 / 2 : ℝ) ≤ (K : ℝ) * Real.log (2 / δ) := by nlinarith
      dsimp [m_ub, t_B]; exact (show R_B / 2 = (1 / 2) * R_B by ring).trans_le
        (mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ R_B))
    have hpc := PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_mul_div_rpow
      hX_indep (fun i _ ↦ (hX_meas i).aemeasurable)
      (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : ω i = 1 <;> simp [X, h]) (by positivity) hm_ub_le hmt
    have hbase_le : Real.exp 1 * m_ub / t_B ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
      have hexp_sq : Real.exp 1 * Real.exp 1 ≤ 2 * (K : ℝ) * Real.log (2 / δ) := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : (20 : ℝ) ≤ K := by exact_mod_cast hK20
        nlinarith [Real.exp_pos 1]
      have hden_pos : 0 < t_B := by positivity
      calc (Real.exp 1 * m_ub / t_B) * Real.exp 1 = (Real.exp 1 * Real.exp 1 * m_ub) / t_B := by
            ring
        _ ≤ (2 * (K : ℝ) * Real.log (2 / δ) * m_ub) / t_B :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_sq (by positivity))
              hden_pos.le
        _ = 1 := by dsimp [m_ub, t_B]; field_simp [hden_pos.ne']
    have ht_ge : (K : ℝ) * Real.log (2 / δ) ≤ t_B :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg K) (by linarith)) hRB_ge
    calc μ.real _ ≤ (Real.exp 1 * m_ub / t_B) ^ t_B := hpc
      _ ≤ (Real.exp (-1)) ^ t_B := Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
      _ = Real.exp (-t_B) := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ Real.exp (-(K : ℝ) * Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (δ / 2) ^ K := by
          rw [show -(K : ℝ) * Real.log (2 / δ) = (K : ℝ) * Real.log (δ / 2) by
            rw [Real.log_div hδ0.ne' two_ne_zero, Real.log_div two_ne_zero hδ0.ne']; ring,
            ← Real.log_rpow (by positivity), Real.exp_log (by positivity), Real.rpow_natCast]

/-- **Poisson–Chernoff random subsampling theorem**: given `1 ≤ n`, `0 < δ ≤ 1 / 2`, a finite
collection `𝕋` of `(δ, 1)`-tubes inside `Metric.closedBall 0 2` with
`maxConvexDensity 𝕋 EuclideanTube.toSet ≤ M` (`1 ≤ M`) and
`subsamplingCardConst * M * Real.log (2 / δ) ≤ 𝕋.card`, there exists a subcollection `𝕋' ⊆ 𝕋`
preserving at least `(1 / (4 * M))` of the cardinality and typical multiplicity while achieving
`maxConvexDensity 𝕋' EuclideanTube.toSet ≤ subsamplingDensityConst n * Real.log (2 / δ)`. -/
theorem exists_subsample_maxConvexDensity_le_log {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (𝕋 : Finset (EuclideanTube n))
    (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1 ∧ T.toSet ⊆ Metric.closedBall 0 2)
    {M : ℝ} (hM1 : 1 ≤ M) (hM_dens : maxConvexDensity 𝕋 EuclideanTube.toSet ≤ M)
    (hcard : subsamplingCardConst * M * Real.log (2 / δ) ≤ (𝕋.card : ℝ)) :
    ∃ 𝕋' ⊆ 𝕋,
      (𝕋.card : ℝ) / (4 * M) ≤ (𝕋'.card : ℝ) ∧
      maxConvexDensity 𝕋' EuclideanTube.toSet ≤ subsamplingDensityConst n * Real.log (2 / δ) ∧
      (1 / (4 * M)) * typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
        typicalMultiplicity 𝕋' EuclideanTube.toSet ∧
      typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
        (4 * M) * typicalMultiplicity 𝕋' EuclideanTube.toSet := by
  classical
  let N : ℕ := 𝕋.card; have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
  let p : unitInterval := ⟨1 / (2 * M), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  let μ : Measure (Fin N → ℕ) := Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)
  let e : Fin N ≃ {T // T ∈ 𝕋} := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝕋)).symm
  let τ : Fin N → EuclideanTube n := fun i ↦ (e i).1
  have hτ_mem (i : Fin N) : τ i ∈ 𝕋 := (e i).2
  have hτ_inj : Function.Injective τ := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hτ_bij (T : EuclideanTube n) (hT : T ∈ 𝕋) : ∃ i, τ i = T :=
    ⟨e.symm ⟨T, hT⟩, by simp [τ]⟩
  let K : ℕ := 2 * n ^ 2 * (3 * n + 6) + 2
  let v₀ : ℝ := 1 * δ ^ (n - 1) *
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have hv₀_pos : 0 < v₀ := mul_pos (mul_pos one_pos (pow_pos hδ0 _)) (ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1).measure_lt_top.ne)
  have hT_vol {T : EuclideanTube n} (hT : T ∈ 𝕋) : volume.real T.toSet = v₀ := by
    rw [T.volume_real_toSet, (h𝕋 T hT).1, (h𝕋 T hT).2.1]
  let subFam (ω : Fin N → ℕ) : Finset (EuclideanTube n) :=
    (Finset.univ.filter fun i : Fin N ↦ ω i = 1).image τ
  let X (i : Fin N) (ω : Fin N → ℕ) : ℝ := if ω i = 1 then 1 else 0
  let idx (B : EuclideanBox n) : Finset (Fin N) := Finset.univ.filter fun i ↦ (τ i).toSet ⊆ B.toSet
  let BadCard : Set (Fin N → ℕ) := {ω | ((subFam ω).card : ℝ) < (N : ℝ) / (4 * M)}
  let BadBox (B : EuclideanBox n) : Set (Fin N → ℕ) :=
    {ω | (K : ℝ) * Real.log (2 / δ) * (volume.real B.toSet / v₀) ≤ ∑ i ∈ idx B, X i ω}
  have hBadCard_le : μ.real BadCard ≤ 1 / 3 := by
    have hset : BadCard = {ω | ((Finset.univ.filter fun i : Fin N ↦ ω i = 1).card : ℝ) <
        (N : ℝ) / (4 * M)} := by
      ext ω; simp only [BadCard, Set.mem_ofPred_eq, subFam,
        Finset.card_image_of_injective _ hτ_inj]
    rw [hset]; exact bernoulliProd_badCard_le N hδ0 hδ1 hM1 hcard
  have hBadBox_le (B : EuclideanBox n) : μ.real (BadBox B) ≤ (δ / 2) ^ K :=
    bernoulliProd_badBox_le hn hδ0 hδ1 hM1 hv₀_pos hM_dens hτ_mem hτ_inj hτ_bij hT_vol B
      (idx B) (fun i ↦ by simp [idx])
  have hunion_lt : μ.real (BadCard ∪ ⋃ B ∈ convexNetBoxes n δ, BadBox B) < 1 := by
    have hboxes : ∑ B ∈ convexNetBoxes n δ, μ.real (BadBox B) ≤ 1 / 4 :=
      (Finset.sum_le_sum fun B _ ↦ hBadBox_le B).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (convexNetBoxes_card_le hn hδ0 hδ1)
          (by positivity)).trans (net_card_mul_rpow_le_quarter hn hδ0 hδ1))
    exact ((measureReal_union_le _ _).trans (add_le_add hBadCard_le
      ((measureReal_biUnion_finset_le _ _).trans hboxes))).trans_lt (by norm_num)
  have hne_comp : (BadCard ∪ ⋃ B ∈ convexNetBoxes n δ, BadBox B)ᶜ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have h1 : μ.real (BadCard ∪ ⋃ B ∈ convexNetBoxes n δ, BadBox B) = 1 := by
      rw [hemp]; simp [Measure.real]
    linarith
  obtain ⟨ω, hω⟩ := hne_comp
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, exists_prop, not_or, not_exists,
    not_and] at hω
  obtain ⟨hω_card, hω_box⟩ := hω; let 𝕋' := subFam ω
  have h𝕋'_sub : 𝕋' ⊆ 𝕋 := fun T hT ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT; exact hτ_mem i
  have h𝕋'_card : (𝕋.card : ℝ) / (4 * M) ≤ (𝕋'.card : ℝ) := by
    change ¬ ((subFam ω).card : ℝ) < (N : ℝ) / (4 * M) at hω_card; exact not_lt.mp hω_card
  have h𝕋'_dens : maxConvexDensity 𝕋' EuclideanTube.toSet ≤
      subsamplingDensityConst n * Real.log (2 / δ) := by
    have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    refine csSup_le (nonempty_convexPackDensity 𝕋' EuclideanTube.toSet) ?_
    rintro _ ⟨C, hC_conv, hC_vol, rfl⟩
    by_cases hex : ∃ T₀ ∈ 𝕋', T₀.toSet ⊆ C
    · obtain ⟨T₀, hT₀, hT₀C⟩ := hex
      obtain ⟨B, hB_mem, hCB, hB_vol⟩ := exists_convexNetBox_superset hn hδ0 hδ1
        hC_conv hC_vol ⟨T₀, (h𝕋 T₀ (h𝕋'_sub hT₀)).1, (h𝕋 T₀ (h𝕋'_sub hT₀)).2.1,
          Set.subset_inter hT₀C (h𝕋 T₀ (h𝕋'_sub hT₀)).2.2⟩
      have hbox_not : ω ∉ BadBox B := hω_box B hB_mem
      simp only [BadBox, Set.mem_ofPred_eq, not_le] at hbox_not
      have hcount_le : (∑ T ∈ 𝕋', Set.indicator {T | T.toSet ⊆ C}
          (fun T ↦ volume.real T.toSet) T) ≤ (∑ i ∈ idx B, X i ω) * v₀ := by
        have hsub1 : ∑ T ∈ 𝕋', Set.indicator {T | T.toSet ⊆ C}
            (fun T ↦ volume.real T.toSet) T =
            ∑ i ∈ Finset.univ.filter (fun i ↦ ω i = 1),
              Set.indicator {T | T.toSet ⊆ C} (fun T ↦ volume.real T.toSet) (τ i) :=
          Finset.sum_image fun _ _ _ _ h ↦ hτ_inj h
        rw [hsub1, Finset.sum_filter, Finset.sum_mul]; dsimp only [idx]; rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hwi : ω i = 1
        · by_cases hCi : (τ i).toSet ⊆ C
          · have hBi := (Set.subset_inter hCi (h𝕋 _ (hτ_mem i)).2.2).trans hCB
            simp [X, hwi, hCi, hBi, hT_vol (hτ_mem i)]
          · by_cases hBi : (τ i).toSet ⊆ B.toSet <;> simp [X, hwi, hCi, hBi, hv₀_pos.le]
        · by_cases hBi : (τ i).toSet ⊆ B.toSet <;> simp [X, hwi, hBi]
      rw [convexPackDensity_def, div_le_iff₀ hC_vol]
      calc ∑ T ∈ 𝕋', Set.indicator {T | T.toSet ⊆ C} (fun T ↦ volume.real T.toSet) T
          ≤ (∑ i ∈ idx B, X i ω) * v₀ := hcount_le
        _ ≤ ((K : ℝ) * Real.log (2 / δ) * (volume.real B.toSet / v₀)) * v₀ :=
            mul_le_mul_of_nonneg_right hbox_not.le hv₀_pos.le
        _ = (K : ℝ) * Real.log (2 / δ) * volume.real B.toSet := by field_simp [hv₀_pos.ne']
        _ ≤ (K : ℝ) * Real.log (2 / δ) * (netVolumeConst n * volume.real C) :=
            mul_le_mul_of_nonneg_left hB_vol (by positivity)
        _ = (subsamplingDensityConst n * Real.log (2 / δ)) * volume.real C := by
            rw [subsamplingDensityConst_def]; dsimp only [K]; push_cast; ring
    · push Not at hex
      rw [convexPackDensity_def, Finset.sum_eq_zero fun T hT ↦ Set.indicator_of_notMem
        (hex T hT) _, zero_div]
      exact mul_nonneg (subsamplingDensityConst_pos n).le hlog_nn
  have h𝕋_ne : 𝕋.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by
    rw [subsamplingCardConst_def]; have h4 : 0 < Real.log (2 / δ) := Real.log_pos (by
      rw [lt_div_iff₀ hδ0]; linarith); positivity) hcard))
  have h𝕋'_ne : 𝕋'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le
    (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h𝕋_ne)) (by positivity)) h𝕋'_card))
  have hunion_fin : volume (unionTubeSet 𝕋 EuclideanTube.toSet) ≠ ⊤ := by
    rw [unionTubeSet_def]; exact ((measure_biUnion_finset_le 𝕋 EuclideanTube.toSet).trans_lt
      (ENNReal.sum_lt_top.mpr fun T _ ↦ T.volume_toSet_lt_top)).ne
  have hunion'_pos : 0 < volume.real (unionTubeSet 𝕋' EuclideanTube.toSet) := by
    obtain ⟨T₀, hT₀⟩ := h𝕋'_ne
    exact T₀.volume_real_toSet_pos.trans_le (measureReal_mono (subset_unionTubeSet hT₀)
      (ne_top_of_le_ne_top hunion_fin (measure_mono (unionTubeSet_mono h𝕋'_sub _))))
  have hmult_lb : (1 / (4 * M)) * typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
      typicalMultiplicity 𝕋' EuclideanTube.toSet := by
    rw [typicalMultiplicity_def, typicalMultiplicity_def]
    have hnum_eq : ∑ T ∈ 𝕋, volume.real T.toSet = (𝕋.card : ℝ) * v₀ :=
      (Finset.sum_congr rfl fun T hT ↦ hT_vol hT).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    have hnum'_eq : ∑ T ∈ 𝕋', volume.real T.toSet = (𝕋'.card : ℝ) * v₀ :=
      (Finset.sum_congr rfl fun T hT ↦ hT_vol (h𝕋'_sub hT)).trans
        (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [hnum_eq, hnum'_eq]
    calc (1 / (4 * M)) * ((𝕋.card : ℝ) * v₀ / volume.real (unionTubeSet 𝕋 EuclideanTube.toSet))
        = ((𝕋.card : ℝ) / (4 * M) * v₀) / volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) := by
          ring
      _ ≤ ((𝕋'.card : ℝ) * v₀) / volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) := by gcongr
      _ ≤ ((𝕋'.card : ℝ) * v₀) / volume.real (unionTubeSet 𝕋' EuclideanTube.toSet) :=
          div_le_div_of_nonneg_left (by positivity) hunion'_pos
            (measureReal_mono (unionTubeSet_mono h𝕋'_sub _) hunion_fin)
  have hmult_ub : typicalMultiplicity 𝕋 EuclideanTube.toSet ≤
      (4 * M) * typicalMultiplicity 𝕋' EuclideanTube.toSet := by
    have := mul_le_mul_of_nonneg_left hmult_lb (by positivity : (0 : ℝ) ≤ 4 * M)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  exact ⟨𝕋', h𝕋'_sub, h𝕋'_card, h𝕋'_dens, hmult_lb, hmult_ub⟩

end Subsampling

/-! ### 3. Lattice-cube spatial partitioning and reduction to bounded density -/

section LatticeReduction

private lemma vadd_dir {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (T : EuclideanTube n) :
    (T.vadd v).dir = T.dir := rfl

private lemma vadd_radius {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (T : EuclideanTube n) :
    (T.vadd v).radius = T.radius := rfl

private lemma vadd_length {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (T : EuclideanTube n) :
    (T.vadd v).length = T.length := rfl

private lemma vadd_injective {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (EuclideanTube.vadd v) := by
  intro T₁ T₂ h
  exact EuclideanTube.ext (add_left_cancel (congrArg EuclideanTube.center h))
    (by rw [← vadd_dir v T₁, ← vadd_dir v T₂, h])
    (by rw [← vadd_radius v T₁, ← vadd_radius v T₂, h])
    (by rw [← vadd_length v T₁, ← vadd_length v T₂, h])

private noncomputable def tubeCell (n : ℕ) (T : EuclideanTube n) : Fin n → ℤ :=
  fun i ↦ ⌊(n : ℝ) * T.center i⌋

private noncomputable def tileCenter (n : ℕ) (m : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 1 / 2) / (n : ℝ)

private def tileColor {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℤ) : Fin n → Fin (6 * n) :=
  fun i ↦ ⟨(m i % (6 * (n : ℤ))).toNat, by
    have hpos : (0 : ℤ) < 6 * (n : ℤ) := by omega
    have hlt := Int.emod_lt_of_pos (m i) hpos; have hnn := Int.emod_nonneg (m i) hpos.ne'; omega⟩

private lemma tube_subset_closedBall_tileCenter {n : ℕ} (hn : 1 ≤ n)
    {T : EuclideanTube n} {δ : ℝ} (hδ1 : δ ≤ 1) (hrad : T.radius = δ) (hlen : T.length = 1) :
    T.toSet ⊆ Metric.closedBall (tileCenter n (tubeCell n T)) 2 := by
  intro x hx; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : dist x T.center ≤ 3 / 2 := by
    have hsub := Metric.mem_closedBall.mp (T.toSet_subset_closedBall hx); rw [hrad, hlen] at hsub
    exact hsub.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [T.radius_pos, hrad]⟩)
  have h2 : dist T.center (tileCenter n (tubeCell n T)) ≤ 1 / 2 := by
    rw [dist_eq_norm]
    have hsq : ‖T.center - tileCenter n (tubeCell n T)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord (i : Fin n) :
          ‖(T.center - tileCenter n (tubeCell n T)) i‖ ^ 2 ≤ (1 / (2 * (n : ℝ))) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        have hfl := Int.floor_le ((n : ℝ) * T.center i)
        have hlt := Int.lt_floor_add_one ((n : ℝ) * T.center i)
        have hdiff : |(T.center - tileCenter n (tubeCell n T)) i| ≤ 1 / (2 * (n : ℝ)) := by
          have hsub : (T.center - tileCenter n (tubeCell n T)) i =
              ((n : ℝ) * T.center i - tubeCell n T i - 1 / 2) / n := by
            change T.center i - ((tubeCell n T i : ℝ) + 1 / 2) / n = _
            field_simp [hn_pos.ne']; ring
          rw [hsub, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos,
            show 1 / (2 * (n : ℝ)) * n = 1 / 2 by field_simp [hn_pos.ne'], abs_le]
          dsimp only [tubeCell]; exact ⟨by linarith, by linarith⟩
        exact sq_le_sq' (abs_le.mp hdiff).1 (abs_le.mp hdiff).2
      calc ∑ i : Fin n, ‖(T.center - tileCenter n (tubeCell n T)) i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 / (2 * (n : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = 1 / (4 * (n : ℝ)) := by simp; field_simp [hn_pos.ne']; ring
        _ ≤ (1 / 2 : ℝ) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
            rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div, one_div,
              inv_le_inv₀ (by positivity) (by norm_num)]; linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  rw [Metric.mem_closedBall]
  exact (dist_triangle x T.center (tileCenter n (tubeCell n T))).trans (by linarith)

private lemma disjoint_closedBall_tileCenter {n : ℕ} (hn : 1 ≤ n) {m₁ m₂ : Fin n → ℤ}
    (hne : m₁ ≠ m₂) (hcol : tileColor hn m₁ = tileColor hn m₂) :
    Disjoint (Metric.closedBall (tileCenter n m₁) 2) (Metric.closedBall (tileCenter n m₂) 2) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨i, hi⟩ : ∃ i : Fin n, m₁ i ≠ m₂ i := by
    by_contra h; push Not at h; exact hne (funext h)
  have hmod_eq : m₁ i % (6 * (n : ℤ)) = m₂ i % (6 * (n : ℤ)) := by
    have hval := congrArg Fin.val (congrFun hcol i); dsimp [tileColor] at hval
    have hpos : (0 : ℤ) < 6 * (n : ℤ) := by omega
    have hnn₁ := Int.emod_nonneg (m₁ i) hpos.ne'; have hnn₂ := Int.emod_nonneg (m₂ i) hpos.ne'
    omega
  have habs_int : 6 * (n : ℤ) ≤ |m₁ i - m₂ i| := by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
    have hk0 : k ≠ 0 := fun h0 ↦ hi (sub_eq_zero.mp (by rw [hk, h0, mul_zero]))
    rw [hk, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 6 * (n : ℤ))]
    exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hk0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdist_ge : (6 : ℝ) ≤ dist (tileCenter n m₁) (tileCenter n m₂) := by
    have hreal : (6 * (n : ℝ)) ≤ |(m₁ i - m₂ i : ℝ)| := by exact_mod_cast habs_int
    calc (6 : ℝ) = (6 * (n : ℝ)) / n := by field_simp [hn_pos.ne']
      _ ≤ |(m₁ i - m₂ i : ℝ)| / n := div_le_div_of_nonneg_right hreal hn_pos.le
      _ = |tileCenter n m₁ i - tileCenter n m₂ i| := by
          rw [← abs_of_pos hn_pos, ← abs_div]; congr 1; simp [tileCenter]; ring
      _ ≤ ‖tileCenter n m₁ - tileCenter n m₂‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (tileCenter n m₁ - tileCenter n m₂) i
      _ = dist (tileCenter n m₁) (tileCenter n m₂) := (dist_eq_norm _ _).symm
  rw [Metric.mem_closedBall, dist_comm] at hx₁; rw [Metric.mem_closedBall] at hx₂
  linarith [dist_triangle (tileCenter n m₁) x (tileCenter n m₂)]

/-- **Lattice-cube spatial partitioning**: for `1 ≤ n`, `0 < δ ≤ 1`, and any finite `(δ, 1)`-tube
family `𝕋`, `typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ (6 * n) ^ n * M_tile` whenever every
nonempty sub-family `𝕋₀` supported inside `Metric.closedBall 0 2` with
`maxConvexDensity 𝕋₀ ≤ maxConvexDensity 𝕋` satisfies `typicalMultiplicity 𝕋₀ ≤ M_tile`. -/
theorem typicalMultiplicity_le_tile_closedBall {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ1 : δ ≤ 1)
    (𝕋 : Finset (EuclideanTube n)) (h𝕋 : ∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1)
    {M_tile : ℝ} (hM_nonneg : 0 ≤ M_tile)
    (hM : ∀ 𝕋₀ : Finset (EuclideanTube n), 𝕋₀.Nonempty →
      (∀ T ∈ 𝕋₀, T.radius = δ ∧ T.length = 1 ∧ T.toSet ⊆ Metric.closedBall 0 2) →
      maxConvexDensity 𝕋₀ EuclideanTube.toSet ≤ maxConvexDensity 𝕋 EuclideanTube.toSet →
      typicalMultiplicity 𝕋₀ EuclideanTube.toSet ≤ M_tile) :
    typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ ((6 * n : ℕ) : ℝ) ^ n * M_tile := by
  classical
  let cells : Finset (Fin n → ℤ) := 𝕋.image (tubeCell n)
  let tile (m : Fin n → ℤ) : Finset (EuclideanTube n) := 𝕋.filter fun T ↦ tubeCell n T = m
  let cellsColor (c : Fin n → Fin (6 * n)) : Finset (Fin n → ℤ) :=
    cells.filter fun m ↦ tileColor hn m = c
  let classFam (c : Fin n → Fin (6 * n)) : Finset (EuclideanTube n) :=
    (cellsColor c).biUnion tile
  have h𝕋_eq : 𝕋 = (Finset.univ : Finset (Fin n → Fin (6 * n))).biUnion classFam := by
    ext T; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, classFam, cellsColor, tile,
      cells, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun hT ↦ ⟨tileColor hn (tubeCell n T), tubeCell n T, ⟨⟨T, hT, rfl⟩, rfl⟩, hT, rfl⟩,
      fun ⟨_, _, _, hT, _⟩ ↦ hT⟩
  have hclass_le (c : Fin n → Fin (6 * n)) :
      typicalMultiplicity (classFam c) EuclideanTube.toSet ≤ M_tile := by
    refine typicalMultiplicity_le_max_of_pairwiseDisjoint (cellsColor c) tile EuclideanTube.toSet
      ?_ ?_ ?_ hM_nonneg ?_
    · intro m₁ hm₁ m₂ hm₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
      refine (disjoint_closedBall_tileCenter hn hne (hm₁.2.trans hm₂.2.symm)).mono ?_ ?_ <;>
        · dsimp only; rw [unionTubeSet_def]; refine Set.iUnion₂_subset fun T hT ↦ ?_
          have hT𝕋 := (Finset.mem_filter.mp hT).1
          exact (Finset.mem_filter.mp hT).2 ▸ tube_subset_closedBall_tileCenter hn hδ1
            (h𝕋 T hT𝕋).1 (h𝕋 T hT𝕋).2
    · intro m _; rw [unionTubeSet_def]
      exact Finset.measurableSet_biUnion _ fun T _ ↦ T.measurableSet_toSet
    · intro m _; rw [unionTubeSet_def]
      exact (measure_biUnion_finset_le _ _).trans_lt
        (ENNReal.sum_lt_top.mpr fun T _ ↦ T.volume_toSet_lt_top)
    · intro m hm
      obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
      let v : EuclideanSpace ℝ (Fin n) := -tileCenter n (tubeCell n T₀)
      let e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
        AffineEquiv.constVAdd ℝ _ v
      let 𝕋_m : Finset (EuclideanTube n) := (tile (tubeCell n T₀)).image (EuclideanTube.vadd v)
      have h𝕋m_ne : 𝕋_m.Nonempty :=
        ⟨T₀.vadd v, Finset.mem_image.mpr ⟨T₀, Finset.mem_filter.mpr ⟨hT₀, rfl⟩, rfl⟩⟩
      have himg_eq (S : EuclideanTube n) : (S.vadd v).toSet = e '' S.toSet := by
        rw [EuclideanTube.toSet_vadd]; ext x
        simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, e]
      have h𝕋m_sub : ∀ T ∈ 𝕋_m, T.radius = δ ∧ T.length = 1 ∧ T.toSet ⊆ Metric.closedBall 0 2 := by
        intro T hT; dsimp only [𝕋_m] at hT; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
        have hS𝕋 := (Finset.mem_filter.mp hS).1
        refine ⟨by rw [vadd_radius, (h𝕋 S hS𝕋).1], by rw [vadd_length, (h𝕋 S hS𝕋).2], ?_⟩
        rw [EuclideanTube.toSet_vadd]; intro x hx
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hx
        have hx_ball := tube_subset_closedBall_tileCenter hn hδ1 (h𝕋 S hS𝕋).1 (h𝕋 S hS𝕋).2 hx
        rw [(Finset.mem_filter.mp hS).2, Metric.mem_closedBall, dist_eq_norm] at hx_ball
        rw [Metric.mem_closedBall, dist_zero_right]
        simpa [v, add_comm, sub_eq_add_neg, neg_neg, add_assoc] using hx_ball
      have h_union_eq : unionTubeSet 𝕋_m EuclideanTube.toSet =
          unionTubeSet (tile (tubeCell n T₀)) (fun T ↦ e '' T.toSet) := by
        ext x; simp only [mem_unionTubeSet_iff]; constructor
        · rintro ⟨T, hT, hx⟩; dsimp only [𝕋_m] at hT
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT; exact ⟨S, hS, himg_eq S ▸ hx⟩
        · rintro ⟨S, hS, hx⟩
          exact ⟨S.vadd v, Finset.mem_image.mpr ⟨S, hS, rfl⟩, (himg_eq S).symm ▸ hx⟩
      have h_num_eq : ∑ T ∈ 𝕋_m, volume.real T.toSet =
          ∑ T ∈ tile (tubeCell n T₀), volume.real (e '' T.toSet) := by
        dsimp only [𝕋_m]; rw [Finset.sum_image fun _ _ _ _ h ↦ vadd_injective v h]
        exact Finset.sum_congr rfl fun S _ ↦ by rw [himg_eq S]
      have hmult_eq : typicalMultiplicity 𝕋_m EuclideanTube.toSet =
          typicalMultiplicity (tile (tubeCell n T₀)) EuclideanTube.toSet := by
        rw [← typicalMultiplicity_image_affineEquiv (tile (tubeCell n T₀)) EuclideanTube.toSet e,
          typicalMultiplicity_def, typicalMultiplicity_def, h_num_eq, h_union_eq]
      have hdens_eq : maxConvexDensity 𝕋_m EuclideanTube.toSet =
          maxConvexDensity (tile (tubeCell n T₀)) EuclideanTube.toSet := by
        rw [← maxConvexDensity_image_affineEquiv (tile (tubeCell n T₀)) EuclideanTube.toSet e,
          maxConvexDensity_def, maxConvexDensity_def]
        congr 1; ext d; refine exists_congr fun K ↦ ?_
        have hK : convexPackDensity 𝕋_m EuclideanTube.toSet K =
            convexPackDensity (tile (tubeCell n T₀)) (fun T ↦ e '' T.toSet) K := by
          rw [convexPackDensity_def, convexPackDensity_def]; dsimp only [𝕋_m]
          rw [Finset.sum_image fun _ _ _ _ h ↦ vadd_injective v h]
          have hsum_eq :
              ∑ x ∈ tile (tubeCell n T₀), Set.indicator {T | T.toSet ⊆ K}
                (fun T ↦ volume.real T.toSet) (x.vadd v) =
              ∑ T ∈ tile (tubeCell n T₀), Set.indicator {T | e '' T.toSet ⊆ K}
                (fun T ↦ volume.real (e '' T.toSet)) T :=
            Finset.sum_congr rfl fun S _ ↦ by
              by_cases hS : (S.vadd v).toSet ⊆ K
              · have hS' : e '' S.toSet ⊆ K := by rwa [← himg_eq S]
                rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS', himg_eq S]
              · have hS' : ¬ e '' S.toSet ⊆ K := by rwa [← himg_eq S]
                rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS']
          rw [hsum_eq]
        rw [hK]
      rw [← hmult_eq]
      exact hM 𝕋_m h𝕋m_ne h𝕋m_sub
        (hdens_eq ▸ maxConvexDensity_mono_subset (Finset.filter_subset _ _) _)
  rw [h𝕋_eq]
  calc typicalMultiplicity ((Finset.univ : Finset (Fin n → Fin (6 * n))).biUnion classFam)
          EuclideanTube.toSet
      ≤ ∑ c ∈ (Finset.univ : Finset (Fin n → Fin (6 * n))),
          typicalMultiplicity (classFam c) EuclideanTube.toSet :=
        typicalMultiplicity_le_sum_biUnion _ _ _
    _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin n → Fin (6 * n))), M_tile :=
        Finset.sum_le_sum fun c _ ↦ hclass_le c
    _ = ((6 * n : ℕ) : ℝ) ^ n * M_tile := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

private lemma log_two_div_le_rpow {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    Real.log (2 / δ) ≤ ((2 : ℝ) ^ η / η) * δ ^ (-η) := by
  have h1 : η * Real.log (2 / δ) = Real.log ((2 / δ) ^ η) :=
    (Real.log_rpow (div_pos two_pos hδ) η).symm
  have h2 : Real.log ((2 / δ) ^ η) ≤ (2 / δ) ^ η := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos two_pos hδ) η)]
  have h3 : (2 / δ) ^ η = (2 : ℝ) ^ η * δ ^ (-η) := by
    rw [Real.div_rpow zero_le_two hδ.le, Real.rpow_neg hδ.le, div_eq_mul_inv]
  have h4 : Real.log (2 / δ) ≤ (2 / δ) ^ η / η := (le_div_iff₀' hη).mpr (h1.symm ▸ h2)
  linarith [show (2 / δ) ^ η / η = ((2 : ℝ) ^ η / η) * δ ^ (-η) by rw [h3]; ring]

private lemma card_le_div_mul_maxConvexDensity {n : ℕ} {v_min : ℝ} (hv_pos : 0 < v_min)
    {𝕋 : Finset (EuclideanTube n)} (h𝕋_sub : ∀ T ∈ 𝕋, T.toSet ⊆ Metric.closedBall 0 2)
    (hv_le : ∀ T ∈ 𝕋, v_min ≤ volume.real T.toSet) :
    (𝕋.card : ℝ) ≤ (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) / v_min) *
      maxConvexDensity 𝕋 EuclideanTube.toSet := by
  have hball2_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 (by norm_num)).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).measure_lt_top.ne
  have hsum_ge : (𝕋.card : ℝ) * v_min ≤
      ∑ T ∈ 𝕋, Set.indicator {T | T.toSet ⊆ Metric.closedBall 0 2}
        (fun T ↦ volume.real T.toSet) T :=
    (by simp [nsmul_eq_mul] : (𝕋.card : ℝ) * v_min = ∑ _T ∈ 𝕋, v_min).trans_le
      (Finset.sum_le_sum fun T hT ↦ by rw [Set.indicator_of_mem (h𝕋_sub T hT)]; exact hv_le T hT)
  have hdens := convexPackDensity_le_maxConvexDensity (𝕋 := 𝕋) (toSet := EuclideanTube.toSet)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) hball2_pos
  rw [convexPackDensity_def, div_le_iff₀ hball2_pos] at hdens
  refine le_of_mul_le_mul_right ?_ hv_pos
  calc (𝕋.card : ℝ) * v_min
      ≤ maxConvexDensity 𝕋 EuclideanTube.toSet * volume.real (Metric.closedBall 0 2) :=
        hsum_ge.trans hdens
    _ = (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) / v_min *
          maxConvexDensity 𝕋 EuclideanTube.toSet) * v_min := by field_simp [hv_pos.ne']

/-- **Reduction of `MeasureTheory.HasConvexWolffKakeyaAt` to bounded-density tubes in
`Metric.closedBall 0 2`**: if for every `ε > 0` there exists `C > 0` such that all `(δ, 1)`-tube
families inside `Metric.closedBall 0 2` (`0 < δ ≤ 1 / 2`) with
`maxConvexDensity 𝕋 ≤ subsamplingDensityConst n * Real.log (2 / δ)` satisfy
`typicalMultiplicity 𝕋 ≤ C * δ ^ (-ε)`, then `MeasureTheory.HasConvexWolffKakeyaAt n` holds. -/
theorem hasConvexWolffKakeyaAt_of_bounded_closedBall (n : ℕ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        ∀ 𝕋 : Finset (EuclideanTube n),
          (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1 ∧ T.toSet ⊆ Metric.closedBall 0 2) →
          maxConvexDensity 𝕋 EuclideanTube.toSet ≤
            subsamplingDensityConst n * Real.log (2 / δ) →
          typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε)) :
    HasConvexWolffKakeyaAt n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact hasConvexWolffKakeyaAt_zero
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [hasConvexWolffKakeyaAt_iff]; intro ε hε
    obtain ⟨C_bd, hC_bd_pos, hbd⟩ := hbound ε hε
    let v_min : ℝ := (1 / 2 : ℝ) ^ (n - 1) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
    have hv_min_pos : 0 < v_min := mul_pos (by positivity) (ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1).measure_lt_top.ne)
    let C_half : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) / v_min
    let C_tile : ℝ := max C_half (max (subsamplingCardConst * (2 : ℝ) ^ ε / ε) (4 * C_bd))
    have hC_tile_pos : 0 < C_tile := lt_of_lt_of_le (lt_max_of_lt_left
      (div_pos (mul_pos subsamplingCardConst_pos (Real.rpow_pos_of_pos two_pos _)) hε))
      (le_max_right _ _)
    refine ⟨((6 * n : ℕ) : ℝ) ^ n * C_tile, mul_pos (by positivity) hC_tile_pos,
      fun δ hδ hδ1 𝕋 h𝕋 ↦ ?_⟩
    have hrpow_pos : 0 < δ ^ (-ε) := Real.rpow_pos_of_pos hδ _
    have hrpow_ge_one : 1 ≤ δ ^ (-ε) := by
      rw [Real.rpow_neg hδ.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ _)]
      exact Real.rpow_le_one hδ.le hδ1 hε.le
    refine (typicalMultiplicity_le_tile_closedBall hn hδ1 𝕋 h𝕋
      (mul_nonneg (mul_nonneg hC_tile_pos.le hrpow_pos.le) (maxConvexDensity_nonneg _ _))
      fun 𝕋₀ ⟨T₀, hT₀⟩ h𝕋₀ hdens₀ ↦ ?_).trans_eq (by ring)
    let M₀ : ℝ := maxConvexDensity 𝕋₀ EuclideanTube.toSet
    have hM₀_ge1 : 1 ≤ M₀ := one_le_maxConvexDensity hT₀ T₀.convex_toSet T₀.volume_real_toSet_pos
    have htile_bound : typicalMultiplicity 𝕋₀ EuclideanTube.toSet ≤ C_tile * δ ^ (-ε) * M₀ := by
      rcases le_or_gt δ (1 / 2) with hδ_half | hδ_gt
      · rcases lt_or_ge (𝕋₀.card : ℝ) (subsamplingCardConst * M₀ * Real.log (2 / δ)) with hlt | hge
        · calc typicalMultiplicity 𝕋₀ EuclideanTube.toSet ≤ (𝕋₀.card : ℝ) :=
                typicalMultiplicity_le_card 𝕋₀ _
            _ ≤ subsamplingCardConst * M₀ * Real.log (2 / δ) := hlt.le
            _ ≤ subsamplingCardConst * M₀ * (((2 : ℝ) ^ ε / ε) * δ ^ (-ε)) :=
                mul_le_mul_of_nonneg_left (log_two_div_le_rpow hδ hε)
                  (mul_nonneg subsamplingCardConst_pos.le (by linarith))
            _ = (subsamplingCardConst * (2 : ℝ) ^ ε / ε) * δ ^ (-ε) * M₀ := by ring
            _ ≤ C_tile * δ ^ (-ε) * M₀ := by
                gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
        · obtain ⟨𝕋', h𝕋'_sub, _, h𝕋'_dens, _, hmult_ub⟩ :=
            exists_subsample_maxConvexDensity_le_log hn hδ hδ_half 𝕋₀ h𝕋₀ hM₀_ge1 le_rfl hge
          have hbd' := hbd δ hδ hδ_half 𝕋' (fun T hT ↦ h𝕋₀ T (h𝕋'_sub hT)) h𝕋'_dens
          calc typicalMultiplicity 𝕋₀ EuclideanTube.toSet
              ≤ (4 * M₀) * typicalMultiplicity 𝕋' EuclideanTube.toSet := hmult_ub
            _ ≤ (4 * M₀) * (C_bd * δ ^ (-ε)) := mul_le_mul_of_nonneg_left hbd' (by linarith)
            _ = (4 * C_bd) * δ ^ (-ε) * M₀ := by ring
            _ ≤ C_tile * δ ^ (-ε) * M₀ := by
                gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
      · have hv_ge (T : EuclideanTube n) (hT : T ∈ 𝕋₀) : v_min ≤ volume.real T.toSet := by
          rw [T.volume_real_toSet, (h𝕋₀ T hT).1, (h𝕋₀ T hT).2.1, one_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hδ_gt.le _)
            measureReal_nonneg
        have hcard_le := card_le_div_mul_maxConvexDensity hv_min_pos
          (fun T hT ↦ (h𝕋₀ T hT).2.2) hv_ge
        calc typicalMultiplicity 𝕋₀ EuclideanTube.toSet ≤ (𝕋₀.card : ℝ) :=
              typicalMultiplicity_le_card 𝕋₀ _
          _ ≤ C_half * M₀ := hcard_le
          _ = C_half * 1 * M₀ := by ring
          _ ≤ C_half * δ ^ (-ε) * M₀ := by gcongr
          _ ≤ C_tile * δ ^ (-ε) * M₀ := by gcongr; exact le_max_left _ _
    exact htile_bound.trans
      (mul_le_mul_of_nonneg_left hdens₀ (mul_nonneg hC_tile_pos.le hrpow_pos.le))

/-- **Global reduction of `MeasureTheory.HasConvexWolffKakeyaAt` to logarithmically bounded
convex density**: if for every `ε > 0` there exists `C > 0` such that all `(δ, 1)`-tube families
(`0 < δ ≤ 1`) with `maxConvexDensity 𝕋 ≤ subsamplingDensityConst n * Real.log (2 / δ)` satisfy
`typicalMultiplicity 𝕋 ≤ C * δ ^ (-ε)`, then `MeasureTheory.HasConvexWolffKakeyaAt n` holds. -/
theorem hasConvexWolffKakeyaAt_of_bounded (n : ℕ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∀ 𝕋 : Finset (EuclideanTube n),
          (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
          maxConvexDensity 𝕋 EuclideanTube.toSet ≤
            subsamplingDensityConst n * Real.log (2 / δ) →
          typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε)) :
    HasConvexWolffKakeyaAt n :=
  hasConvexWolffKakeyaAt_of_bounded_closedBall n fun ε hε ↦ by
    obtain ⟨C, hC, h⟩ := hbound ε hε
    exact ⟨C, hC, fun δ hδ hδ1 𝕋 h𝕋 hdens ↦
      h δ hδ (hδ1.trans (by norm_num)) 𝕋 (fun T hT ↦ ⟨(h𝕋 T hT).1, (h𝕋 T hT).2.1⟩) hdens⟩

/-- **Reduction of `MeasureTheory.HasConvexWolffKakeyaAt` to small-power density bounds**: if for
some `η > 0` and every `ε > 0`, every `(δ, 1)`-tube family inside `Metric.closedBall 0 2`
(`0 < δ ≤ 1 / 2`) with `maxConvexDensity 𝕋 ≤ δ ^ (-η)` satisfies
`typicalMultiplicity 𝕋 ≤ C * δ ^ (-ε)`, then `MeasureTheory.HasConvexWolffKakeyaAt n` holds. -/
theorem hasConvexWolffKakeyaAt_of_rpow_bounded (n : ℕ) {η : ℝ} (hη : 0 < η)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        ∀ 𝕋 : Finset (EuclideanTube n),
          (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1 ∧ T.toSet ⊆ Metric.closedBall 0 2) →
          maxConvexDensity 𝕋 EuclideanTube.toSet ≤ δ ^ (-η) →
          typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ C * δ ^ (-ε)) :
    HasConvexWolffKakeyaAt n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact hasConvexWolffKakeyaAt_zero
  · refine hasConvexWolffKakeyaAt_of_bounded_closedBall n fun ε hε ↦ ?_
    obtain ⟨C₀, hC₀_pos, hbd⟩ := hbound ε hε
    let A : ℝ := subsamplingDensityConst n * ((2 : ℝ) ^ (η / 2) / (η / 2))
    have hA_pos : 0 < A := mul_pos (subsamplingDensityConst_pos n)
      (div_pos (Real.rpow_pos_of_pos two_pos _) (half_pos hη))
    let δ₀ : ℝ := min (1 / 2) (A ^ (-(2 / η)))
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos hA_pos _)
    let v_min : ℝ := δ₀ ^ (n - 1) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
    have hv_min_pos : 0 < v_min := mul_pos (pow_pos hδ₀_pos _) (ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1).measure_lt_top.ne)
    let C₁ : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) / v_min
    have hC₁_pos : 0 < C₁ := div_pos
      (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 (by norm_num)).ne'
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).measure_lt_top.ne) hv_min_pos
    refine ⟨max C₀ (C₁ * subsamplingDensityConst n * Real.log (2 / δ₀)),
      lt_max_of_lt_left hC₀_pos, fun δ hδ0 hδ1 𝕋 h𝕋 hdens ↦ ?_⟩
    have hrpow_pos : 0 < δ ^ (-ε) := Real.rpow_pos_of_pos hδ0 _
    have hrpow_ge_one : 1 ≤ δ ^ (-ε) := by
      rw [Real.rpow_neg hδ0.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ0 _)]
      exact Real.rpow_le_one hδ0.le (hδ1.trans (by norm_num)) hε.le
    rcases le_or_gt δ δ₀ with hsmall | hlarge
    · have hlog_le : subsamplingDensityConst n * Real.log (2 / δ) ≤ δ ^ (-η) := by
        have h5 : A * δ ^ (η / 2) ≤ 1 := by
          have hδ_pow : δ ^ (η / 2) ≤ A⁻¹ := by
            calc δ ^ (η / 2) ≤ (A ^ (-(2 / η))) ^ (η / 2) :=
                  Real.rpow_le_rpow hδ0.le (hsmall.trans (min_le_right _ _)) (half_pos hη).le
              _ = A ^ (-(2 / η) * (η / 2)) := (Real.rpow_mul hA_pos.le _ _).symm
              _ = A⁻¹ := by rw [show -(2 / η) * (η / 2) = -1 by field_simp [hη.ne'],
                  Real.rpow_neg_one]
          exact (mul_le_mul_of_nonneg_left hδ_pow hA_pos.le).trans_eq (mul_inv_cancel₀ hA_pos.ne')
        have hpow_eq : A * δ ^ (-(η / 2)) = (A * δ ^ (η / 2)) * δ ^ (-η) := by
          symm; rw [mul_assoc, ← Real.rpow_add hδ0]; congr 2; ring
        have hA_eq : subsamplingDensityConst n *
            (((2 : ℝ) ^ (η / 2) / (η / 2)) * δ ^ (-(η / 2))) = A * δ ^ (-(η / 2)) := by
          dsimp [A]; ring
        calc subsamplingDensityConst n * Real.log (2 / δ)
            ≤ subsamplingDensityConst n * (((2 : ℝ) ^ (η / 2) / (η / 2)) * δ ^ (-(η / 2))) :=
              mul_le_mul_of_nonneg_left (log_two_div_le_rpow hδ0 (half_pos hη))
                (subsamplingDensityConst_pos n).le
          _ = (A * δ ^ (η / 2)) * δ ^ (-η) := hA_eq.trans hpow_eq
          _ ≤ 1 * δ ^ (-η) := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hδ0.le _)
          _ = δ ^ (-η) := one_mul _
      exact (hbd δ hδ0 hδ1 𝕋 h𝕋 (hdens.trans hlog_le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le)
    · have hv_ge (T : EuclideanTube n) (hT : T ∈ 𝕋) : v_min ≤ volume.real T.toSet := by
        rw [T.volume_real_toSet, (h𝕋 T hT).1, (h𝕋 T hT).2.1, one_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ₀_pos.le hlarge.le _)
          measureReal_nonneg
      have hcard_le := card_le_div_mul_maxConvexDensity hv_min_pos (fun T hT ↦ (h𝕋 T hT).2.2) hv_ge
      have hlog_mono : Real.log (2 / δ) ≤ Real.log (2 / δ₀) :=
        Real.log_le_log (div_pos two_pos hδ0) (div_le_div_of_nonneg_left zero_le_two hδ₀_pos
          hlarge.le)
      have hM_le : maxConvexDensity 𝕋 EuclideanTube.toSet ≤
          subsamplingDensityConst n * Real.log (2 / δ₀) :=
        hdens.trans (mul_le_mul_of_nonneg_left hlog_mono (subsamplingDensityConst_pos n).le)
      have hlog_nn : 0 ≤ Real.log (2 / δ₀) := Real.log_nonneg (by
        rw [le_div_iff₀ hδ₀_pos, one_mul]; linarith [min_le_left (1 / 2 : ℝ) (A ^ (-(2 / η)))])
      calc typicalMultiplicity 𝕋 EuclideanTube.toSet ≤ (𝕋.card : ℝ) :=
            typicalMultiplicity_le_card 𝕋 _
        _ ≤ C₁ * maxConvexDensity 𝕋 EuclideanTube.toSet := hcard_le
        _ ≤ C₁ * (subsamplingDensityConst n * Real.log (2 / δ₀)) :=
            mul_le_mul_of_nonneg_left hM_le hC₁_pos.le
        _ = (C₁ * subsamplingDensityConst n * Real.log (2 / δ₀)) * 1 := by ring
        _ ≤ (C₁ * subsamplingDensityConst n * Real.log (2 / δ₀)) * δ ^ (-ε) := by
            gcongr; exact mul_nonneg (mul_nonneg hC₁_pos.le (subsamplingDensityConst_pos n).le)
              hlog_nn
        _ ≤ max C₀ (C₁ * subsamplingDensityConst n * Real.log (2 / δ₀)) * δ ^ (-ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le

end LatticeReduction

end PaperLib.Analysis.Kakeya
