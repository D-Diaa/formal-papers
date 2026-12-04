module

public import PaperLib.Geometry.IsotropicConvex.MeanNorm

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Minimal Mean-Width and Minimal Mean-Norm Positions, $1$-Symmetry, and the $MM^*$ Conjecture

This module develops minimal mean-width and minimal mean-norm positions of convex bodies under
volume-preserving linear maps (`ConvexBody.IsMinMeanWidthPosition`,
`ConvexBody.IsMinMeanNormPosition`), their polarity duality, the Giannopoulos–Milman variational
characterization (`ConvexBody.isMinMeanWidthPosition_iff_integral_innerSupportFun_inner_sq`),
$1$-symmetric convex bodies (`ConvexBody.IsOneSymmetric`) and their unconditional minimal
mean-width and minimal mean-norm optimality, the canonical (under standard Lean axioms) symmetric
$MM^*$ conjecture
(`ConvexBody.SymmetricMMStarConjecture`), and positive and negative witnesses.

## Main declarations

- **Minimal mean-width and minimal mean-norm positions**:
  `ConvexBody.IsMinMeanWidthPosition`, `ConvexBody.isMinMeanWidthPosition_def`,
  `ConvexBody.isMinMeanWidthPosition_iff`, `ConvexBody.IsMinMeanNormPosition`,
  `ConvexBody.isMinMeanNormPosition_def`, `ConvexBody.isMinMeanNormPosition_iff`,
  `ConvexBody.isMinMeanWidthPosition_polarBody_iff_isMinMeanNormPosition`,
  `ConvexBody.isMinMeanWidthPosition_iff_integral_innerSupportFun_inner_sq`,
  `ConvexBody.isMinMeanWidthPosition_closedBall`, `ConvexBody.isMinMeanNormPosition_closedBall`.
- **$1$-symmetric convex bodies on `EuclideanSpace ℝ (Fin n)`**:
  `ConvexBody.IsOneSymmetric`, `ConvexBody.isOneSymmetric_def`, `ConvexBody.isOneSymmetric_iff`,
  `ConvexBody.IsOneSymmetric.isOriginSymmetric`, `ConvexBody.IsOneSymmetric.polarBody`,
  `ConvexBody.isOneSymmetric_closedBall`, `ConvexBody.IsOneSymmetric.isMinMeanWidthPosition`,
  `ConvexBody.IsOneSymmetric.isMinMeanNormPosition`.
- **Canonical open conjecture and negative witnesses**:
  `ConvexBody.SymmetricMMStarConjecture`, `ConvexBody.symmetricMMStarConjecture_def`,
  `ConvexBody.not_isOneSymmetric_singleton_finTwo`,
  `ConvexBody.exists_not_isMinMeanWidthPosition_finTwo`,
  `ConvexBody.exists_not_isMinMeanNormPosition_finTwo`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Minimal mean-width and minimal mean-norm positions -/

section MinPosition

private lemma abs_det_symm_eq_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : E ≃ₗ[ℝ] E} (hdet : |LinearMap.det T.toLinearMap| = 1) :
    |LinearMap.det T.symm.toLinearMap| = 1 := by
  have h1 := LinearMap.det_comp T.toLinearMap T.symm.toLinearMap
  rw [show T.toLinearMap ∘ₗ T.symm.toLinearMap = LinearMap.id by ext; simp, LinearMap.det_id] at h1
  have habs : |LinearMap.det T.toLinearMap| * |LinearMap.det T.symm.toLinearMap| = 1 := by
    rw [← abs_mul, h1.symm, abs_one]
  rwa [hdet, one_mul] at habs

private lemma sum_inner_sq_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (y : E) :
    ∑ i : ι, ⟪b i, y⟫ ^ 2 = ‖y‖ ^ 2 := by
  have h := b.sum_sq_inner_left y
  simpa [real_inner_comm] using h

private lemma inner_sq_le_norm_sq_mul {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs ⟪x, y⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A convex body $K \subseteq E$ is in **minimal mean-width position** if $M^*(K) \le M^*(T K)$
for every volume-preserving linear equivalence $T \colon E \simeq_{\mathbb{R}} E$
($|\det T| = 1$). -/
def IsMinMeanWidthPosition (K : ConvexBody E) : Prop :=
  ∀ T : E ≃ₗ[ℝ] E, |LinearMap.det T.toLinearMap| = 1 →
    K.meanRadius ≤ (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanRadius

/-- Definitional unfolding of `ConvexBody.IsMinMeanWidthPosition`. -/
theorem isMinMeanWidthPosition_def (K : ConvexBody E) :
    K.IsMinMeanWidthPosition =
      (∀ T : E ≃ₗ[ℝ] E, |LinearMap.det T.toLinearMap| = 1 →
        K.meanRadius ≤ (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanRadius) := rfl

@[simp, grind =]
theorem isMinMeanWidthPosition_iff {K : ConvexBody E} :
    K.IsMinMeanWidthPosition ↔
      ∀ T : E ≃ₗ[ℝ] E, |LinearMap.det T.toLinearMap| = 1 →
        K.meanRadius ≤ (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanRadius :=
  Iff.rfl

/-- A convex body $K \subseteq E$ is in **minimal mean-norm position** if $M(K) \le M(T K)$ for
every volume-preserving linear equivalence $T \colon E \simeq_{\mathbb{R}} E$ ($|\det T| = 1$). -/
def IsMinMeanNormPosition (K : ConvexBody E) : Prop :=
  ∀ T : E ≃ₗ[ℝ] E, |LinearMap.det T.toLinearMap| = 1 →
    K.meanNorm ≤ (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanNorm

/-- Definitional unfolding of `ConvexBody.IsMinMeanNormPosition`. -/
theorem isMinMeanNormPosition_def (K : ConvexBody E) :
    K.IsMinMeanNormPosition =
      (∀ T : E ≃ₗ[ℝ] E, |LinearMap.det T.toLinearMap| = 1 →
        K.meanNorm ≤ (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanNorm) := rfl

@[simp, grind =]
theorem isMinMeanNormPosition_iff {K : ConvexBody E} :
    K.IsMinMeanNormPosition ↔
      ∀ T : E ≃ₗ[ℝ] E, |LinearMap.det T.toLinearMap| = 1 →
        K.meanNorm ≤ (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanNorm :=
  Iff.rfl

/-- **Polarity duality between minimal mean-width and minimal mean-norm positions**: for any
convex body $K$ with $0 \in \mathrm{int}(K)$, $K^\circ$ is in minimal mean-width position if and
only if $K$ is in minimal mean-norm position. -/
theorem isMinMeanWidthPosition_polarBody_iff_isMinMeanNormPosition (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.polarBody hK).IsMinMeanWidthPosition ↔ K.IsMinMeanNormPosition := by
  constructor
  · intro hpol T hdet
    rw [← meanRadius_polarBody_eq_meanNorm K hK, meanNorm_map_linearEquiv T K hK]
    refine hpol (adjointLinearEquiv T.symm) ?_
    rw [det_adjointLinearEquiv]
    exact abs_det_symm_eq_one hdet
  · intro hmin T hdet
    let S : E ≃ₗ[ℝ] E := (adjointLinearEquiv T).symm
    have hdetS : |LinearMap.det S.toLinearMap| = 1 :=
      abs_det_symm_eq_one (by rw [det_adjointLinearEquiv]; exact hdet)
    have hS_adj : adjointLinearEquiv S.symm = T := by
      ext x
      change LinearMap.adjoint (adjointLinearEquiv T).symm.symm.toLinearMap x = T x
      apply ext_inner_left ℝ
      intro y
      rw [LinearMap.adjoint_inner_right, LinearEquiv.symm_symm, LinearEquiv.coe_toLinearMap,
        adjointLinearEquiv_apply, LinearMap.adjoint_inner_left, LinearEquiv.coe_toLinearMap]
    have hle := hmin S hdetS
    rwa [← meanRadius_polarBody_eq_meanNorm K hK, meanNorm_map_linearEquiv S K hK, hS_adj] at hle

/-! ### Private analytic helper for Giannopoulos–Milman -/

private lemma hasDerivAt_integral_innerSupportFun_add_smul (K : ConvexBody E)
    {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, K.innerSupportFun (x + t • B x) ∂stdGaussian E)
      (-(LinearMap.trace ℝ E B) * (∫ x, K.innerSupportFun x ∂stdGaussian E) +
        ∫ x, K.innerSupportFun x * ⟪x, B x⟫ ∂stdGaussian E) 0 := by
  let b := hB.eigenvectorBasis rfl
  let lam : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ hB.eigenvalues rfl i
  have htr : LinearMap.trace ℝ E B = ∑ i, lam i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, hB.toMatrix_eigenvectorBasis rfl,
      Matrix.trace_diagonal]
    rfl
  have hB_apply (x : E) : B x = ∑ i, (lam i * ⟪b i, x⟫) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hB.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]
    rfl
  have hB_inner (x : E) : ⟪x, B x⟫ = ∑ i, lam i * ⟪b i, x⟫ ^ 2 := by
    rw [hB_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm x (b i)]
    ring
  let M : ℝ := ∑ i, |lam i|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set δ : ℝ := (2 * (M + 1))⁻¹
  have hδ : 0 < δ := by positivity
  have hlam_bound (i : Fin (Module.finrank ℝ E)) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) δ) :
      1 / 2 ≤ 1 + t * lam i ∧ 1 + t * lam i ≤ 3 / 2 := by
    have hta : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hli : |lam i| ≤ M :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j)) (Finset.mem_univ i)
    have hmul : |t * lam i| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |t| * |lam i| ≤ δ * M := mul_le_mul hta.le hli (abs_nonneg _) hδ.le
        _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = 1 / 2 := by dsimp [δ]; field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
    rw [abs_le] at hmul
    exact ⟨by linarith, by linarith⟩
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc₀ : 0 < c₀ := by positivity
  have hd_meas : Measurable (fun x : E ↦
      ENNReal.ofReal (c₀ * Real.exp (-‖x‖ ^ 2 / 2))) := by fun_prop
  let F : ℝ → E → ℝ := fun t y ↦
    c₀ * K.innerSupportFun y * (∏ i, (1 + t * lam i)⁻¹) *
      Real.exp (-(1 / 2 : ℝ) * ∑ i, (1 + t * lam i)⁻¹ ^ 2 * ⟪b i, y⟫ ^ 2)
  have hF_eq : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      (∫ x, K.innerSupportFun (x + t • B x) ∂stdGaussian E) = ∫ y, F t y ∂(volume : Measure E) := by
    intro t ht
    have hpos_i (i : Fin (Module.finrank ℝ E)) : 0 < 1 + t * lam i :=
      by linarith [(hlam_bound i t ht).1]
    let At : E ≃ₗ[ℝ] E := b.toBasis.equiv
      (b.toBasis.unitsSMul fun i ↦ Units.mk0 (1 + t * lam i) (hpos_i i).ne') (Equiv.refl _)
    have hAt_b (i : Fin (Module.finrank ℝ E)) : At (b i) = (1 + t * lam i) • b i := by
      change (b.toBasis.equiv (b.toBasis.unitsSMul fun j ↦ Units.mk0 (1 + t * lam j) (hpos_i j).ne')
        (Equiv.refl _)) (b.toBasis i) = _
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
      simp [Units.smul_def]
    have hAt_apply (x : E) : At x = x + t • B x := by
      calc At x = ∑ i, ⟪b i, x⟫ • At (b i) := by
            conv_lhs => rw [← b.sum_repr' x]
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        _ = ∑ i, ⟪b i, x⟫ • b i + t • ∑ i, (lam i * ⟪b i, x⟫) • b i := by
            rw [Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hAt_b i, smul_smul, smul_smul, ← add_smul]
            congr 1; ring
        _ = x + t • B x := by rw [b.sum_repr' x, hB_apply x]
    have hAt_symm_b (i : Fin (Module.finrank ℝ E)) : At.symm (b i) = (1 + t * lam i)⁻¹ • b i := by
      apply At.injective
      rw [At.apply_symm_apply, map_smul, hAt_b i, smul_smul, inv_mul_cancel₀ (hpos_i i).ne',
        one_smul]
    have hAt_symm_norm (y : E) :
        ‖At.symm y‖ ^ 2 = ∑ i, (1 + t * lam i)⁻¹ ^ 2 * ⟪b i, y⟫ ^ 2 := by
      have hy : At.symm y = ∑ i, ((1 + t * lam i)⁻¹ * ⟪b i, y⟫) • b i := by
        conv_lhs => rw [← b.sum_repr' y]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hAt_symm_b i, smul_smul, mul_comm]
      rw [hy, ← sum_inner_sq_orthonormalBasis b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero])
        (by simp), inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
        mul_one, mul_pow]
    have hdetAt : LinearMap.det At.toLinearMap = ∏ i, (1 + t * lam i) := by
      have hmat : LinearMap.toMatrix b.toBasis b.toBasis At.toLinearMap =
          Matrix.diagonal (fun i ↦ 1 + t * lam i) := by
        ext i j
        rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, OrthonormalBasis.coe_toBasis,
          hAt_b j, map_smul, Matrix.diagonal_apply, Finsupp.smul_apply, smul_eq_mul,
          show b j = b.toBasis j from rfl, b.toBasis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j <;> simp [hij, Ne.symm]
      rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal]
    have hdet_pos : 0 < LinearMap.det At.toLinearMap :=
      hdetAt ▸ Finset.prod_pos fun i _ ↦ hpos_i i
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      integral_withDensity_eq_integral_toReal_smul hd_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr_g : (∫ x, (ENNReal.ofReal (c₀ * Real.exp (-‖x‖ ^ 2 / 2))).toReal •
          K.innerSupportFun (x + t • B x) ∂volume) =
        ∫ x, c₀ * Real.exp (-‖x‖ ^ 2 / 2) * K.innerSupportFun (At x) ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ c₀ * Real.exp (-‖x‖ ^ 2 / 2)),
        smul_eq_mul, hAt_apply]
    rw [hcongr_g]
    let e : E ≃ᵐ E := At.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have hmap := e.measurableEmbedding.integral_map (μ := (volume : Measure E))
      (g := fun y : E ↦ c₀ * Real.exp (-‖At.symm y‖ ^ 2 / 2) * K.innerSupportFun y)
    have hvol_map : Measure.map e (volume : Measure E) =
        ENNReal.ofReal |(LinearMap.det At.toLinearMap)⁻¹| • (volume : Measure E) :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E)) hdet_pos.ne'
    rw [hvol_map, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr hdet_pos), smul_eq_mul] at hmap
    have hlhs : ∫ x, c₀ * Real.exp (-‖x‖ ^ 2 / 2) * K.innerSupportFun (At x) ∂volume =
        ∫ x, c₀ * Real.exp (-‖At.symm (e x)‖ ^ 2 / 2) * K.innerSupportFun (e x) ∂volume := by
      congr 1; ext x; simp [e]
    rw [hlhs, ← hmap, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [F]
    rw [hdetAt, Finset.prod_inv_distrib, hAt_symm_norm]
    ring_nf
  let F' : ℝ → E → ℝ := fun t y ↦
    c₀ * K.innerSupportFun y * (∏ i, (1 + t * lam i)⁻¹) *
      Real.exp (-(1 / 2 : ℝ) * ∑ i, (1 + t * lam i)⁻¹ ^ 2 * ⟪b i, y⟫ ^ 2) *
      ((-∑ i, lam i * (1 + t * lam i)⁻¹) +
        ∑ i, lam i * (1 + t * lam i)⁻¹ ^ 3 * ⟪b i, y⟫ ^ 2)
  have hhasDeriv : ∀ y : E, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    intro y t ht
    have hpos_i (i : Fin (Module.finrank ℝ E)) : 0 < 1 + t * lam i :=
      by linarith [(hlam_bound i t ht).1]
    have hinv_d (i : Fin (Module.finrank ℝ E)) :
        HasDerivAt (fun s : ℝ ↦ (1 + s * lam i)⁻¹) (-(lam i * (1 + t * lam i)⁻¹ ^ 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * lam i) (lam i) t := by
        simpa using ((hasDerivAt_id t).mul_const (lam i)).const_add 1
      convert hlin.inv (hpos_i i).ne' using 1
      field_simp [(hpos_i i).ne']
    have hprod_d : HasDerivAt (fun s : ℝ ↦ ∏ i, (1 + s * lam i)⁻¹)
        ((∏ i, (1 + t * lam i)⁻¹) * (-∑ i, lam i * (1 + t * lam i)⁻¹)) t := by
      have hp := HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun (i : Fin (Module.finrank ℝ E)) (s : ℝ) ↦ (1 + s * lam i)⁻¹)
        (f' := fun i ↦ -(lam i * (1 + t * lam i)⁻¹ ^ 2)) fun i _ ↦ hinv_d i
      convert hp using 1
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, mul_neg, mul_neg, neg_inj,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      ring
    have hexp_arg_d : HasDerivAt
        (fun s : ℝ ↦ -(1 / 2 : ℝ) * ∑ i, (1 + s * lam i)⁻¹ ^ 2 * ⟪b i, y⟫ ^ 2)
        (∑ i, lam i * (1 + t * lam i)⁻¹ ^ 3 * ⟪b i, y⟫ ^ 2) t := by
      have hterm (i : Fin (Module.finrank ℝ E)) :
          HasDerivAt (fun s : ℝ ↦ (1 + s * lam i)⁻¹ ^ 2 * ⟪b i, y⟫ ^ 2)
            (-2 * lam i * (1 + t * lam i)⁻¹ ^ 3 * ⟪b i, y⟫ ^ 2) t := by
        convert ((hinv_d i).pow 2).mul_const (⟪b i, y⟫ ^ 2) using 1
        ring
      convert (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul
        (-(1 / 2 : ℝ)) using 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    convert (hprod_d.mul hexp_arg_d.exp).const_mul (c₀ * K.innerSupportFun y) using 1
    · funext s; dsimp [F]; ring
    · dsimp [F']; ring
  let C : ℝ := c₀ * K.circumradius * (2 : ℝ) ^ Module.finrank ℝ E * (2 * M + 8 * M)
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have hR := K.circumradius_nonneg
    positivity
  let bound : E → ℝ := fun y ↦ C * (‖y‖ + ‖y‖ ^ 3) * Real.exp (-(2 / 9 : ℝ) * ‖y‖ ^ 2)
  have hbound_le : ∀ y : E, ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖F' t y‖ ≤ bound y := by
    intro y t ht
    have hpos_i (i : Fin (Module.finrank ℝ E)) : 0 < 1 + t * lam i :=
      by linarith [(hlam_bound i t ht).1]
    have hinv_le (i : Fin (Module.finrank ℝ E)) : (1 + t * lam i)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (hpos_i i) two_pos]; linarith [(hlam_bound i t ht).1]
    have hinv_ge (i : Fin (Module.finrank ℝ E)) : (2 / 3 : ℝ) ≤ (1 + t * lam i)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (hpos_i i)]; linarith [(hlam_bound i t ht).2]
    have hprod_le : |∏ i, (1 + t * lam i)⁻¹| ≤ (2 : ℝ) ^ Module.finrank ℝ E := by
      rw [abs_of_pos (Finset.prod_pos fun i _ ↦ inv_pos.mpr (hpos_i i))]
      calc ∏ i, (1 + t * lam i)⁻¹ ≤ ∏ _i : Fin (Module.finrank ℝ E), (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (hpos_i i).le) fun i _ ↦ hinv_le i
        _ = (2 : ℝ) ^ Module.finrank ℝ E := by simp
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * ∑ i, (1 + t * lam i)⁻¹ ^ 2 * ⟪b i, y⟫ ^ 2) ≤
        Real.exp (-(2 / 9 : ℝ) * ‖y‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsum_ge : (4 / 9 : ℝ) * ‖y‖ ^ 2 ≤ ∑ i, (1 + t * lam i)⁻¹ ^ 2 * ⟪b i, y⟫ ^ 2 := by
        rw [← sum_inner_sq_orthonormalBasis b y, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := hinv_ge i
        nlinarith
      linarith
    have hfac_le : |(-∑ i, lam i * (1 + t * lam i)⁻¹) +
        ∑ i, lam i * (1 + t * lam i)⁻¹ ^ 3 * ⟪b i, y⟫ ^ 2| ≤
        (2 * M + 8 * M) * (1 + ‖y‖ ^ 2) := by
      have h1 : |∑ i, lam i * (1 + t * lam i)⁻¹| ≤ 2 * M := by
        calc |∑ i, lam i * (1 + t * lam i)⁻¹|
            ≤ ∑ i, |lam i * (1 + t * lam i)⁻¹| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |lam i| * 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos_i i))]
              exact mul_le_mul_of_nonneg_left (hinv_le i) (abs_nonneg _)
          _ = 2 * M := by rw [← Finset.sum_mul]; ring
      have h2 : |∑ i, lam i * (1 + t * lam i)⁻¹ ^ 3 * ⟪b i, y⟫ ^ 2| ≤ 8 * M * ‖y‖ ^ 2 := by
        calc |∑ i, lam i * (1 + t * lam i)⁻¹ ^ 3 * ⟪b i, y⟫ ^ 2|
            ≤ ∑ i, |lam i * (1 + t * lam i)⁻¹ ^ 3 * ⟪b i, y⟫ ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |lam i| * 8 * ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr (hpos_i i)) 3),
                abs_of_nonneg (sq_nonneg ⟪b i, y⟫)]
              have hc3 : (1 + t * lam i)⁻¹ ^ 3 ≤ 8 := by
                have := hinv_le i
                have := inv_nonneg.mpr (hpos_i i).le
                nlinarith [sq_nonneg (1 + t * lam i)⁻¹]
              have hcs : ⟪b i, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
                simpa [b.orthonormal.1 i] using inner_sq_le_norm_sq_mul (b i) y
              exact mul_le_mul (mul_le_mul_of_nonneg_left hc3 (abs_nonneg _)) hcs
                (sq_nonneg _) (by positivity)
          _ = 8 * M * ‖y‖ ^ 2 := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      have htri := abs_add_le (-∑ i, lam i * (1 + t * lam i)⁻¹)
        (∑ i, lam i * (1 + t * lam i)⁻¹ ^ 3 * ⟪b i, y⟫ ^ 2)
      rw [abs_neg] at htri
      nlinarith [sq_nonneg ‖y‖]
    have hhK : |K.innerSupportFun y| ≤ K.circumradius * ‖y‖ := by
      simpa [K.innerSupportFun_zero] using
        K.abs_innerSupportFun_sub_le_circumradius_mul_norm y 0
    have hR := K.circumradius_nonneg
    rw [Real.norm_eq_abs]; dsimp only [F', bound, C]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hc₀, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hhK hc₀.le) hprod_le
      (abs_nonneg _) (by positivity)) hexp_le (Real.exp_pos _).le (by positivity)
    have h2 := mul_le_mul h1 hfac_le (abs_nonneg _) (by positivity)
    calc _ ≤ c₀ * (K.circumradius * ‖y‖) * 2 ^ Module.finrank ℝ E *
            Real.exp (-(2 / 9 : ℝ) * ‖y‖ ^ 2) * ((2 * M + 8 * M) * (1 + ‖y‖ ^ 2)) := h2
      _ = c₀ * K.circumradius * 2 ^ Module.finrank ℝ E * (2 * M + 8 * M) * (‖y‖ + ‖y‖ ^ 3) *
            Real.exp (-(2 / 9 : ℝ) * ‖y‖ ^ 2) := by ring
  have hbound_int : Integrable bound (volume : Measure E) := by
    have hpoly : ∀ y : E, ‖bound y‖ ≤
        C * (1000 : ℝ) * Real.exp (-(1 / 9 : ℝ) * ‖y‖ ^ 2) := fun y ↦ by
      rw [Real.norm_of_nonneg (by dsimp [bound]; positivity)]
      dsimp only [bound]
      have hre : Real.exp (-(2 / 9 : ℝ) * ‖y‖ ^ 2) =
          Real.exp (-(1 / 9 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 9 : ℝ) * ‖y‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hre]
      have hexp_dom : (‖y‖ + ‖y‖ ^ 3) * Real.exp (-(1 / 9 : ℝ) * ‖y‖ ^ 2) ≤ 1000 := by
        have ht : 1 + (1 / 9 : ℝ) * ‖y‖ ^ 2 + ((1 / 9 : ℝ) * ‖y‖ ^ 2) ^ 2 / 2 ≤
            Real.exp ((1 / 9 : ℝ) * ‖y‖ ^ 2) := by
          have := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 9 : ℝ) * ‖y‖ ^ 2) 3
          simpa [Finset.sum_range_succ, Nat.factorial] using this
        have hpos : 0 < Real.exp ((1 / 9 : ℝ) * ‖y‖ ^ 2) := Real.exp_pos _
        rw [show -(1 / 9 : ℝ) * ‖y‖ ^ 2 = -((1 / 9 : ℝ) * ‖y‖ ^ 2) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ hpos]
        nlinarith [sq_nonneg (‖y‖ - 1), sq_nonneg (‖y‖ ^ 2 - 1), norm_nonneg y, sq_nonneg ‖y‖]
      have h2 := mul_le_mul_of_nonneg_right hexp_dom (Real.exp_pos (-(1 / 9 : ℝ) * ‖y‖ ^ 2)).le
      have h3 := mul_le_mul_of_nonneg_left h2 hC_nn
      linarith
    have hcont_b : Continuous bound := by
      dsimp only [bound]
      fun_prop
    exact ((integrable_exp_neg_mul_norm_sq (E := E) (by norm_num : (0 : ℝ) < 1 / 9)).const_mul
      (C * 1000)).mono' hcont_b.aestronglyMeasurable (ae_of_all _ hpoly)
  have hF_cont (t : ℝ) : Continuous (F t) := by
    refine ((continuous_const.mul K.continuous_innerSupportFun).mul continuous_const).mul ?_
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((continuous_const.inner continuous_id).pow 2)))
  have hF'_cont (t : ℝ) : Continuous (F' t) := by
    refine (hF_cont t).mul (continuous_const.add ?_)
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_const.inner continuous_id).pow 2)
  have hF0_int : Integrable (F 0) (volume : Measure E) := by
    have hF0_eq : F 0 = fun y : E ↦ c₀ * Real.exp (-‖y‖ ^ 2 / 2) * K.innerSupportFun y := by
      ext y
      dsimp only [F]
      simp only [zero_mul, add_zero, inv_one, one_pow, one_mul, Finset.prod_const_one, mul_one]
      rw [sum_inner_sq_orthonormalBasis b y]
      ring_nf
    rw [hF0_eq]
    have hhK_int : Integrable K.innerSupportFun (stdGaussian E) :=
      ((integrable_stdGaussian_norm_pow (E := E) one_ne_zero).const_mul K.circumradius).mono'
        K.continuous_innerSupportFun.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          simpa [Real.norm_eq_abs, K.innerSupportFun_zero] using
            K.abs_innerSupportFun_sub_le_circumradius_mul_norm y 0)
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      integrable_withDensity_iff hd_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hhK_int
    refine hhK_int.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ c₀ * Real.exp (-‖y‖ ^ 2 / 2))]
    ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) (Metric.ball_mem_nhds 0 hδ)
    (Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    hF0_int (hF'_cont 0).aestronglyMeasurable
    (ae_of_all _ fun y t ht ↦ hbound_le y t ht) hbound_int
    (ae_of_all _ fun y t ht ↦ hhasDeriv y t ht)).2
  have hcongr : (fun t : ℝ ↦ ∫ x, K.innerSupportFun (x + t • B x) ∂stdGaussian E) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ∫ y, F t y ∂(volume : Measure E) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, hF_eq⟩
  refine (hderiv.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hF'0 : ∫ y, F' 0 y ∂(volume : Measure E) =
      ∫ y, c₀ * Real.exp (-‖y‖ ^ 2 / 2) *
        (K.innerSupportFun y * (-LinearMap.trace ℝ E B + ⟪y, B y⟫)) ∂(volume : Measure E) := by
    congr 1; ext y; dsimp only [F']
    simp only [zero_mul, add_zero, inv_one, one_pow, one_mul, mul_one, Finset.prod_const_one]
    rw [sum_inner_sq_orthonormalBasis b y, ← htr, ← hB_inner]
    ring_nf
  rw [hF'0]
  have hback : ∫ y, c₀ * Real.exp (-‖y‖ ^ 2 / 2) *
        (K.innerSupportFun y * (-LinearMap.trace ℝ E B + ⟪y, B y⟫)) ∂(volume : Measure E) =
      ∫ y, K.innerSupportFun y * (-LinearMap.trace ℝ E B + ⟪y, B y⟫) ∂stdGaussian E := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      integral_withDensity_eq_integral_toReal_smul hd_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext y
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ c₀ * Real.exp (-‖y‖ ^ 2 / 2)), smul_eq_mul]
  rw [hback]
  have hint1 : Integrable (fun y : E ↦ -(LinearMap.trace ℝ E B) * K.innerSupportFun y)
      (stdGaussian E) :=
    (((integrable_stdGaussian_norm_pow (E := E) one_ne_zero).const_mul K.circumradius).mono'
      K.continuous_innerSupportFun.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        simpa [Real.norm_eq_abs, K.innerSupportFun_zero] using
          K.abs_innerSupportFun_sub_le_circumradius_mul_norm y 0)).const_mul _
  have hint2 : Integrable (fun y : E ↦ K.innerSupportFun y * ⟪y, B y⟫) (stdGaussian E) := by
    have hcont2 : Continuous (fun y : E ↦ K.innerSupportFun y * ⟪y, B y⟫) :=
      K.continuous_innerSupportFun.mul (continuous_id.inner B.toContinuousLinearMap.continuous)
    refine ((integrable_stdGaussian_norm_pow (E := E) (by decide : 3 ≠ 0)).const_mul
      (K.circumradius * M)).mono' hcont2.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hh : |K.innerSupportFun y| ≤ K.circumradius * ‖y‖ := by
      simpa [K.innerSupportFun_zero] using
        K.abs_innerSupportFun_sub_le_circumradius_mul_norm y 0
    have hBi : |⟪y, B y⟫| ≤ M * ‖y‖ ^ 2 := by
      rw [hB_inner]
      calc |∑ i, lam i * ⟪b i, y⟫ ^ 2|
          ≤ ∑ i, |lam i * ⟪b i, y⟫ ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |lam i| * ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ⟪b i, y⟫)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [b.orthonormal.1 i] using inner_sq_le_norm_sq_mul (b i) y) (abs_nonneg _)
        _ = M * ‖y‖ ^ 2 := by rw [← Finset.sum_mul]
    have hR := K.circumradius_nonneg
    calc |K.innerSupportFun y| * |⟪y, B y⟫|
        ≤ (K.circumradius * ‖y‖) * (M * ‖y‖ ^ 2) := mul_le_mul hh hBi (abs_nonneg _) (by positivity)
      _ = K.circumradius * M * ‖y‖ ^ 3 := by ring
  rw [show (fun y : E ↦ K.innerSupportFun y * (-LinearMap.trace ℝ E B + ⟪y, B y⟫)) =
      fun y ↦ -(LinearMap.trace ℝ E B) * K.innerSupportFun y + K.innerSupportFun y * ⟪y, B y⟫ by
      ext y; ring,
    integral_add hint1 hint2, integral_const_mul]

/-- **Giannopoulos–Milman characterization of minimal mean-width position**: in a nontrivial
finite-dimensional real inner product space $E$, a convex body $K$ is in minimal mean-width
position if and only if for every $u \in E$, the spherical integral of
$h_K(\theta) \langle \theta, u \rangle^2$ equals $(M^*(K) / \dim_{\mathbb{R}} E) \|u\|^2$. -/
theorem isMinMeanWidthPosition_iff_integral_innerSupportFun_inner_sq [Nontrivial E]
    (K : ConvexBody E) :
    K.IsMinMeanWidthPosition ↔
      ∀ u : E,
        ∫ θ : sphere (0 : E) 1, K.innerSupportFun θ.1 * ⟪θ.1, u⟫ ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure E =
        (K.meanRadius / (Module.finrank ℝ E : ℝ)) * ‖u‖ ^ 2 := by
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hn
  set σ := TauCeti.Probability.uniformSphereMeasure E
  set c₁ := ∫ x : E, ‖x‖ ∂stdGaussian E
  set c₃ := ∫ x : E, ‖x‖ ^ 3 ∂stdGaussian E
  have hc₁ : 0 < c₁ := by
    have := sqrt_finrank_div_two_le_integral_norm_stdGaussian (E := E)
    have hpos : 0 < Real.sqrt ((Module.finrank ℝ E : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hc₃ : c₃ = ((Module.finrank ℝ E : ℝ) + 1) * c₁ := integral_norm_cube_stdGaussian_eq
  have hc₃_pos : 0 < c₃ := by rw [hc₃]; positivity
  have hgauss_c1 (L : ConvexBody E) :
      ∫ x, L.innerSupportFun x ∂stdGaussian E = c₁ * L.meanRadius :=
    integral_innerSupportFun_stdGaussian_eq L
  have hgauss_eq (T : E ≃ₗ[ℝ] E) :
      ∫ x, K.innerSupportFun (LinearMap.adjoint T.toLinearMap x) ∂stdGaussian E =
        c₁ * (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanRadius := by
    rw [← hgauss_c1]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (innerSupportFun_map_linearEquiv T K x).symm)
  have hcube_u (u : E) :
      ∫ x, K.innerSupportFun x * ⟪x, u⟫ ^ 2 ∂stdGaussian E =
        c₃ * ∫ θ : sphere (0 : E) 1, K.innerSupportFun θ.1 * ⟪θ.1, u⟫ ^ 2 ∂σ :=
    integral_stdGaussian_posHomog3
      (K.continuous_innerSupportFun_on_sphere.mul
        ((continuous_subtype_val.inner continuous_const).pow 2)).aestronglyMeasurable
      fun hr x ↦ by
        rw [K.innerSupportFun_smul_of_nonneg x hr.le, real_inner_smul_left]; ring
  have hcube_norm :
      ∫ x, K.innerSupportFun x * ‖x‖ ^ 2 ∂stdGaussian E = c₃ * K.meanRadius := by
    have hcont : Continuous (fun θ : sphere (0 : E) 1 ↦ K.innerSupportFun θ.1 * ‖θ.1‖ ^ 2) :=
      K.continuous_innerSupportFun_on_sphere.mul (continuous_subtype_val.norm.pow 2)
    have h := integral_stdGaussian_posHomog3 (E := E)
      (f := fun x ↦ K.innerSupportFun x * ‖x‖ ^ 2) hcont.aestronglyMeasurable
      fun hr x ↦ by
        rw [K.innerSupportFun_smul_of_nonneg x hr.le, norm_smul, Real.norm_of_nonneg hr.le]; ring
    rw [h, meanRadius_def]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [norm_eq_of_mem_sphere θ, one_pow, mul_one]
  constructor
  · intro hmin u
    let B : E →ₗ[ℝ] E :=
      { toFun := fun x ↦ ⟪x, u⟫ • u - (‖u‖ ^ 2 / (Module.finrank ℝ E : ℝ)) • x
        map_add' := fun x y ↦ by rw [inner_add_left, add_smul, smul_add]; abel
        map_smul' := fun r x ↦ by
          rw [real_inner_smul_left, smul_sub, smul_smul, smul_smul, smul_smul, RingHom.id_apply]
          congr 2; ring }
    have hB_sym : B.IsSymmetric := fun x y ↦ by
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm y u, real_inner_comm y x]
      ring
    let b := hB_sym.eigenvectorBasis rfl
    let lam : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ hB_sym.eigenvalues rfl i
    have hB_tr : LinearMap.trace ℝ E B = 0 := by
      have htr1 : LinearMap.trace ℝ E B = ∑ i, ⟪b i, B (b i)⟫ := by
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, hB_sym.toMatrix_eigenvectorBasis rfl,
          Matrix.trace_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hB_sym.apply_eigenvectorBasis rfl i, real_inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i, one_pow, mul_one]
        rfl
      rw [htr1]
      have hterm (i : Fin (Module.finrank ℝ E)) :
          ⟪b i, B (b i)⟫ = ⟪b i, u⟫ ^ 2 - ‖u‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by
        simp only [B, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
        ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, sum_inner_sq_orthonormalBasis b u, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne', sub_self]
    have hlam_sum : ∑ i, lam i = 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, hB_sym.toMatrix_eigenvectorBasis rfl,
        Matrix.trace_diagonal] at hB_tr
      exact hB_tr
    let φ : ℝ → ℝ := fun t ↦ ∫ x, K.innerSupportFun (x + t • B x) ∂stdGaussian E
    let p : ℝ → ℝ := fun t ↦ ∏ i, (1 + t * lam i)
    let f : ℝ → ℝ := fun t ↦ (p t) ^ (-(Module.finrank ℝ E : ℝ)⁻¹)
    have hp_d : HasDerivAt p 0 0 := by
      convert HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun (i : Fin (Module.finrank ℝ E)) (s : ℝ) ↦ 1 + s * lam i) (f' := fun i ↦ lam i)
        (fun i _ ↦ by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lam i)).const_add 1) using 1
      simp [hlam_sum]
    have hp0 : p 0 = 1 := by simp [p]
    have hf_d : HasDerivAt f 0 0 := by
      convert hp_d.rpow_const (p := -(Module.finrank ℝ E : ℝ)⁻¹) (Or.inl (by simp [hp0])) using 1
      ring
    have hφ_d := hasDerivAt_integral_innerSupportFun_add_smul K hB_sym
    rw [hB_tr, neg_zero, zero_mul, zero_add] at hφ_d
    have hψ_d : HasDerivAt (fun t ↦ f t * φ t)
        (∫ x, K.innerSupportFun x * ⟪x, B x⟫ ∂stdGaussian E) 0 := by
      convert hf_d.mul hφ_d using 1
      simp [f, hp0]
    let M : ℝ := ∑ i, |lam i|
    set δ : ℝ := (2 * (M + 1))⁻¹
    have hloc : IsLocalMin (fun t ↦ f t * φ t) 0 := by
      refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 (by
          have : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          positivity),
        fun t ht ↦ ?_⟩
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hpos_i (i : Fin (Module.finrank ℝ E)) : 0 < 1 + t * lam i := by
        have hta : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have hli : |lam i| ≤ M :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j)) (Finset.mem_univ i)
        have hmul : |t * lam i| ≤ 1 / 2 := by
          rw [abs_mul]
          calc |t| * |lam i| ≤ δ * M := mul_le_mul hta.le hli (abs_nonneg _) (by positivity)
            _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 1 / 2 := by dsimp [δ]; field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
        linarith [(abs_le.mp hmul).1]
      have hft_pos : 0 < f t := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hpos_i i) _
      let sc (i : Fin (Module.finrank ℝ E)) : ℝ := f t * (1 + t * lam i)
      have hsc_pos (i : Fin (Module.finrank ℝ E)) : 0 < sc i := mul_pos hft_pos (hpos_i i)
      let T : E ≃ₗ[ℝ] E := b.toBasis.equiv
        (b.toBasis.unitsSMul fun i ↦ Units.mk0 (sc i) (hsc_pos i).ne') (Equiv.refl _)
      have hTb (i : Fin (Module.finrank ℝ E)) : T (b i) = sc i • b i := by
        change (b.toBasis.equiv (b.toBasis.unitsSMul fun j ↦ Units.mk0 (sc j) (hsc_pos j).ne')
          (Equiv.refl _)) (b.toBasis i) = _
        rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
        simp [Units.smul_def]
      have hT_adj : LinearMap.adjoint T.toLinearMap = T.toLinearMap := by
        apply b.toBasis.ext; intro i; apply ext_inner_left ℝ; intro v
        rw [LinearMap.adjoint_inner_right, ← b.sum_repr' v, map_sum, sum_inner, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_smul, LinearEquiv.coe_toLinearMap, OrthonormalBasis.coe_toBasis, hTb,
          inner_smul_left, inner_smul_right, conj_trivial]
        by_cases hij : j = i
        · subst hij; ring
        · rw [b.orthonormal.2 hij]
          ring
      have hT_apply (x : E) : T x = f t • (x + t • B x) := by
        have hBx : B x = ∑ i, (lam i * ⟪b i, x⟫) • b i := by
          conv_lhs => rw [← b.sum_repr' x]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, hB_sym.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]
          rfl
        calc T x = ∑ i, ⟪b i, x⟫ • T (b i) := by
              conv_lhs => rw [← b.sum_repr' x]
              rw [map_sum]
              exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
          _ = f t • (∑ i, ⟪b i, x⟫ • b i + t • ∑ i, (lam i * ⟪b i, x⟫) • b i) := by
              rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hTb i, smul_smul, smul_add, smul_smul, smul_smul, smul_smul, ← add_smul]
              congr 1; dsimp [sc]; ring
          _ = f t • (x + t • B x) := by rw [b.sum_repr' x, hBx]
      have hdetT : |LinearMap.det T.toLinearMap| = 1 := by
        have hmat : LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap = Matrix.diagonal sc := by
          ext i j
          rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, OrthonormalBasis.coe_toBasis,
            hTb j, map_smul, Matrix.diagonal_apply, Finsupp.smul_apply, smul_eq_mul,
            show b j = b.toBasis j from rfl, b.toBasis.repr_self, Finsupp.single_apply]
          by_cases hij : i = j <;> simp [hij, Ne.symm]
        rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal]
        have hprod : ∏ i, sc i = 1 := by
          dsimp only [sc, f, p]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_pos fun i _ ↦ hpos_i i).le,
            show -(Module.finrank ℝ E : ℝ)⁻¹ * (Module.finrank ℝ E : ℝ) = -1 by
              field_simp [hn_pos.ne'],
            Real.rpow_neg_one, inv_mul_cancel₀ (Finset.prod_pos fun i _ ↦ hpos_i i).ne']
        rw [hprod, abs_one]
      have hge := hmin T hdetT
      have h0 : f 0 * φ 0 = c₁ * K.meanRadius := by
        simp [f, hp0, φ, hgauss_c1]
      have ht_eq : f t * φ t =
          c₁ * (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanRadius := by
        rw [← hgauss_eq T, hT_adj]
        dsimp only [φ]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [LinearEquiv.coe_toLinearMap, hT_apply, K.innerSupportFun_smul_of_nonneg _ hft_pos.le]
      change f 0 * φ 0 ≤ f t * φ t
      rw [h0, ht_eq]
      exact mul_le_mul_of_nonneg_left hge hc₁.le
    have hzero : ∫ x, K.innerSupportFun x * ⟪x, B x⟫ ∂stdGaussian E = 0 :=
      hloc.hasDerivAt_eq_zero hψ_d
    have hBi (x : E) : K.innerSupportFun x * ⟪x, B x⟫ =
        K.innerSupportFun x * ⟪x, u⟫ ^ 2 -
          (‖u‖ ^ 2 / (Module.finrank ℝ E : ℝ)) * (K.innerSupportFun x * ‖x‖ ^ 2) := by
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hint_u : Integrable (fun x : E ↦ K.innerSupportFun x * ⟪x, u⟫ ^ 2) (stdGaussian E) := by
      have hc_u : Continuous (fun x : E ↦ K.innerSupportFun x * ⟪x, u⟫ ^ 2) :=
        K.continuous_innerSupportFun.mul ((continuous_id.inner continuous_const).pow 2)
      refine ((integrable_stdGaussian_norm_pow (E := E) (by decide : 3 ≠ 0)).const_mul
        (K.circumradius * ‖u‖ ^ 2)).mono' hc_u.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ⟪x, u⟫)]
      have hh : |K.innerSupportFun x| ≤ K.circumradius * ‖x‖ := by
        simpa [K.innerSupportFun_zero] using
          K.abs_innerSupportFun_sub_le_circumradius_mul_norm x 0
      have hR := K.circumradius_nonneg
      calc |K.innerSupportFun x| * ⟪x, u⟫ ^ 2
          ≤ (K.circumradius * ‖x‖) * (‖x‖ ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul hh (inner_sq_le_norm_sq_mul x u) (sq_nonneg _) (by positivity)
        _ = K.circumradius * ‖u‖ ^ 2 * ‖x‖ ^ 3 := by ring
    have hint_n : Integrable (fun x : E ↦ K.innerSupportFun x * ‖x‖ ^ 2) (stdGaussian E) := by
      have hc_n : Continuous (fun x : E ↦ K.innerSupportFun x * ‖x‖ ^ 2) :=
        K.continuous_innerSupportFun.mul (continuous_norm.pow 2)
      refine ((integrable_stdGaussian_norm_pow (E := E) (by decide : 3 ≠ 0)).const_mul
        K.circumradius).mono' hc_n.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
      have hh : |K.innerSupportFun x| ≤ K.circumradius * ‖x‖ := by
        simpa [K.innerSupportFun_zero] using
          K.abs_innerSupportFun_sub_le_circumradius_mul_norm x 0
      calc |K.innerSupportFun x| * ‖x‖ ^ 2
          ≤ (K.circumradius * ‖x‖) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
        _ = K.circumradius * ‖x‖ ^ 3 := by ring
    simp_rw [hBi] at hzero
    rw [integral_sub hint_u (hint_n.const_mul _), integral_const_mul, hcube_u u,
      hcube_norm] at hzero
    apply mul_left_cancel₀ hc₃_pos.ne'
    calc c₃ * ∫ θ : sphere (0 : E) 1, K.innerSupportFun θ.1 * ⟪θ.1, u⟫ ^ 2 ∂σ
        = ‖u‖ ^ 2 / (Module.finrank ℝ E : ℝ) * (c₃ * K.meanRadius) := sub_eq_zero.mp hzero
      _ = c₃ * (K.meanRadius / (Module.finrank ℝ E : ℝ) * ‖u‖ ^ 2) := by ring
  · intro hcond T hdet
    let A : E ≃ₗ[ℝ] E := adjointLinearEquiv T
    let S : E →ₗ[ℝ] E := A.toLinearMap ∘ₗ T.toLinearMap
    have hS_sym : S.IsSymmetric := fun x y ↦ by
      dsimp only [S, A]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        adjointLinearEquiv_apply, adjointLinearEquiv_apply, LinearMap.adjoint_inner_left,
        LinearMap.adjoint_inner_right]
    let b := hS_sym.eigenvectorBasis rfl
    let lam : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ hS_sym.eigenvalues rfl i
    have hlam_pos (i : Fin (Module.finrank ℝ E)) : 0 < lam i := by
      have h1 : lam i = ⟪S (b i), b i⟫ := by
        rw [hS_sym.apply_eigenvectorBasis rfl i, real_inner_smul_left, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i, one_pow, mul_one]
        rfl
      rw [h1]
      dsimp only [S, A]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, adjointLinearEquiv_apply,
        LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
      have hb0 : b i = 0 := T.injective (by simpa using h0)
      have hb1 := b.orthonormal.1 i
      simp [hb0] at hb1
    have hprod_lam : ∏ i, lam i = 1 := by
      have h1 : LinearMap.det S = ∏ i, lam i := by
        rw [← LinearMap.det_toMatrix b.toBasis, hS_sym.toMatrix_eigenvectorBasis rfl,
          Matrix.det_diagonal]
        rfl
      have hdetS : LinearMap.det S =
          LinearMap.det A.toLinearMap * LinearMap.det T.toLinearMap :=
        LinearMap.det_comp A.toLinearMap T.toLinearMap
      rw [← h1, hdetS, det_adjointLinearEquiv, ← sq, ← sq_abs, hdet, one_pow]
    let μ (i : Fin (Module.finrank ℝ E)) : ℝ := Real.sqrt (lam i)
    have hμ_pos (i : Fin (Module.finrank ℝ E)) : 0 < μ i := Real.sqrt_pos.mpr (hlam_pos i)
    have hprod_μ : ∏ i, μ i = 1 := by
      dsimp only [μ]
      rw [← Real.sqrt_prod _ fun i _ ↦ (hlam_pos i).le, hprod_lam, Real.sqrt_one]
    let P : E ≃ₗ[ℝ] E := b.toBasis.equiv
      (b.toBasis.unitsSMul fun i ↦ Units.mk0 (μ i) (hμ_pos i).ne') (Equiv.refl _)
    have hPb (i : Fin (Module.finrank ℝ E)) : P (b i) = μ i • b i := by
      change (b.toBasis.equiv (b.toBasis.unitsSMul fun j ↦ Units.mk0 (μ j) (hμ_pos j).ne')
        (Equiv.refl _)) (b.toBasis i) = _
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
      simp [Units.smul_def]
    have hP_sq : P.toLinearMap ∘ₗ P.toLinearMap = S := by
      apply b.toBasis.ext; intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, OrthonormalBasis.coe_toBasis,
        hPb, map_smul, smul_smul]
      rw [hS_sym.apply_eigenvectorBasis rfl i]
      congr 1
      exact Real.mul_self_sqrt (hlam_pos i).le
    have hP_sym : P.toLinearMap.IsSymmetric := fun x y ↦ by
      rw [← b.sum_repr' x, ← b.sum_repr' y, map_sum, map_sum, sum_inner, inner_sum]
      simp_rw [inner_sum, sum_inner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, LinearEquiv.coe_toLinearMap, hPb, inner_smul_left, inner_smul_right,
        conj_trivial]
      by_cases hij : i = j
      · subst hij; ring
      · rw [b.orthonormal.2 (Ne.symm hij)]
        ring
    let Ulin : E ≃ₗ[ℝ] E := A.trans P.symm
    have hU_norm (x : E) : ‖Ulin x‖ = ‖x‖ := by
      have hsq : ‖Ulin x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        change ⟪P.symm (A x), P.symm (A x)⟫ = ⟪x, x⟫
        have hsymm_sym (u v : E) : ⟪P.symm u, v⟫ = ⟪u, P.symm v⟫ := by
          have h := hP_sym (P.symm u) (P.symm v)
          simp only [LinearEquiv.coe_toLinearMap, P.apply_symm_apply] at h
          exact h.symm
        rw [hsymm_sym]
        have hA_T : T (P.symm (P.symm (A x))) = x := by
          apply A.injective
          change S (P.symm (P.symm (A x))) = A x
          have hPS := LinearMap.congr_fun hP_sq (P.symm (P.symm (A x)))
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, P.apply_symm_apply] at hPS
          exact hPS.symm
        have hleft : ⟪A x, P.symm (P.symm (A x))⟫ =
            ⟪x, T.toLinearMap (P.symm (P.symm (A x)))⟫ := by
          change ⟪LinearMap.adjoint T.toLinearMap x, P.symm (P.symm (A x))⟫ = _
          rw [LinearMap.adjoint_inner_left, real_inner_comm]
        rw [hleft, LinearEquiv.coe_toLinearMap, hA_T]
      nlinarith [norm_nonneg (Ulin x), norm_nonneg x]
    let U : E ≃ₗᵢ[ℝ] E := { toLinearEquiv := Ulin, norm_map' := hU_norm }
    have hAU (x : E) : LinearMap.adjoint T.toLinearMap x = P (U x) := by
      rw [← adjointLinearEquiv_apply]
      exact (P.apply_symm_apply (A x)).symm
    let B : E →ₗ[ℝ] E := P.toLinearMap - LinearMap.id
    have hB_sym : B.IsSymmetric := fun x y ↦ by
      simp only [B, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right]
      linarith [hP_sym x y]
    let φ : ℝ → ℝ := fun t ↦ ∫ x, K.innerSupportFun (x + t • B x) ∂stdGaussian E
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only [φ]
      have hint_t (t : ℝ) :
          Integrable (fun x : E ↦ K.innerSupportFun (x + t • B x)) (stdGaussian E) := by
        let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + t • B.toContinuousLinearMap
        refine ((integrable_stdGaussian_norm_pow (E := E) one_ne_zero).const_mul
          (K.circumradius * ‖L‖)).mono'
          (K.continuous_innerSupportFun.comp L.continuous).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        have hh : |K.innerSupportFun (L x)| ≤ K.circumradius * ‖L x‖ := by
          simpa [K.innerSupportFun_zero] using
            K.abs_innerSupportFun_sub_le_circumradius_mul_norm (L x) 0
        calc |K.innerSupportFun (L x)| ≤ K.circumradius * ‖L x‖ := hh
          _ ≤ K.circumradius * (‖L‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (L.le_opNorm x) K.circumradius_nonneg
          _ = K.circumradius * ‖L‖ * ‖x‖ ^ 1 := by ring
      simp only [smul_eq_mul]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint_t t₁).const_mul a) ((hint_t t₂).const_mul b)]
      refine integral_mono (hint_t (a * t₁ + b * t₂))
        (((hint_t t₁).const_mul a).add ((hint_t t₂).const_mul b)) fun x ↦ ?_
      have hcomb : x + (a * t₁ + b * t₂) • B x =
          a • (x + t₁ • B x) + b • (x + t₂ • B x) := by
        calc x + (a * t₁ + b * t₂) • B x
            = (a + b) • x + (a * t₁ + b * t₂) • B x := by rw [hab, one_smul]
          _ = a • (x + t₁ • B x) + b • (x + t₂ • B x) := by module
      rw [hcomb, K.innerSupportFun_eq_supportFun_toDual, K.innerSupportFun_eq_supportFun_toDual,
        K.innerSupportFun_eq_supportFun_toDual, map_add, map_smul, map_smul]
      exact (K.supportFun_add_le _ _).trans (by
        rw [K.supportFun_smul_of_nonneg _ ha, K.supportFun_smul_of_nonneg _ hb])
    have hφ_d := hasDerivAt_integral_innerSupportFun_add_smul K hB_sym
    have hslope := hφ_conv.deriv_le_slope (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one
      hφ_d.differentiableAt
    rw [hφ_d.deriv, slope_def_field, sub_zero, div_one] at hslope
    have hB_tr : LinearMap.trace ℝ E B = (∑ i, μ i) - (Module.finrank ℝ E : ℝ) := by
      have hPb_sub (i : Fin (Module.finrank ℝ E)) : B (b i) = (μ i - 1) • b i := by
        simp [B, hPb i, sub_smul]
      have hmat : LinearMap.toMatrix b.toBasis b.toBasis B =
          Matrix.diagonal (fun i ↦ μ i - 1) := by
        ext i j
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hPb_sub j, map_smul,
          Matrix.diagonal_apply, Finsupp.smul_apply, smul_eq_mul,
          show b j = b.toBasis j from rfl, b.toBasis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j <;> simp [hij, Ne.symm]
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, hmat, Matrix.trace_diagonal,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    have hB_int : ∫ x, K.innerSupportFun x * ⟪x, B x⟫ ∂stdGaussian E =
        ((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ) * LinearMap.trace ℝ E B *
          (∫ x, K.innerSupportFun x ∂stdGaussian E) := by
      have hBi (x : E) : K.innerSupportFun x * ⟪x, B x⟫ =
          ∑ i, (μ i - 1) * (K.innerSupportFun x * ⟪x, b i⟫ ^ 2) := by
        have hBx : B x = ∑ i, ((μ i - 1) * ⟪b i, x⟫) • b i := by
          conv_lhs => rw [← b.sum_repr' x]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, show B (b i) = (μ i - 1) • b i by simp [B, hPb i, sub_smul],
            smul_smul, mul_comm]
        rw [hBx, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, real_inner_comm x (b i)]
        ring
      have hint_i (i : Fin (Module.finrank ℝ E)) :
          Integrable (fun x : E ↦ (μ i - 1) * (K.innerSupportFun x * ⟪x, b i⟫ ^ 2))
            (stdGaussian E) := by
        have hci : Continuous (fun x : E ↦ K.innerSupportFun x * ⟪x, b i⟫ ^ 2) :=
          K.continuous_innerSupportFun.mul ((continuous_id.inner continuous_const).pow 2)
        refine (((integrable_stdGaussian_norm_pow (E := E) (by decide : 3 ≠ 0)).const_mul
          K.circumradius).mono' hci.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)).const_mul _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ⟪x, b i⟫)]
        have hh : |K.innerSupportFun x| ≤ K.circumradius * ‖x‖ := by
          simpa [K.innerSupportFun_zero] using
            K.abs_innerSupportFun_sub_le_circumradius_mul_norm x 0
        have hsq : ⟪x, b i⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
          simpa [b.orthonormal.1 i] using inner_sq_le_norm_sq_mul x (b i)
        have hR := K.circumradius_nonneg
        calc |K.innerSupportFun x| * ⟪x, b i⟫ ^ 2
            ≤ (K.circumradius * ‖x‖) * ‖x‖ ^ 2 := mul_le_mul hh hsq (sq_nonneg _) (by positivity)
          _ = K.circumradius * ‖x‖ ^ 3 := by ring
      simp_rw [hBi]
      rw [integral_finsetSum _ fun i _ ↦ hint_i i]
      simp_rw [integral_const_mul, hcube_u, hcond, b.orthonormal.1, one_pow, mul_one,
        ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← hB_tr, hc₃, hgauss_c1]
      ring
    have htr_nonneg : 0 ≤ LinearMap.trace ℝ E B := by
      rw [hB_tr, sub_nonneg]
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin (Module.finrank ℝ E) ↦ (Module.finrank ℝ E : ℝ)⁻¹) μ
        (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
        (by simp [hn_pos.ne']) (fun i _ ↦ (hμ_pos i).le)
      have hgeom : ∏ i, μ i ^ (Module.finrank ℝ E : ℝ)⁻¹ = 1 := by
        have h1 : ∀ (s : Finset (Fin (Module.finrank ℝ E))),
            ∏ i ∈ s, μ i ^ (Module.finrank ℝ E : ℝ)⁻¹ =
              (∏ i ∈ s, μ i) ^ (Module.finrank ℝ E : ℝ)⁻¹ := fun s ↦ by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons, ih,
              Real.mul_rpow (hμ_pos a).le (Finset.prod_nonneg fun i _ ↦ (hμ_pos i).le)]
        rw [h1, hprod_μ, Real.one_rpow]
      rw [hgeom, ← Finset.mul_sum] at hamgm
      have hmul := mul_le_mul_of_nonneg_left hamgm hn_pos.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    have hderiv_nonneg : 0 ≤ -(LinearMap.trace ℝ E B) * (∫ x, K.innerSupportFun x ∂stdGaussian E) +
        ∫ x, K.innerSupportFun x * ⟪x, B x⟫ ∂stdGaussian E := by
      rw [hB_int, hgauss_c1]
      have hsimp : -(LinearMap.trace ℝ E B) * (c₁ * K.meanRadius) +
          ((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ) * LinearMap.trace ℝ E B *
            (c₁ * K.meanRadius) =
          (LinearMap.trace ℝ E B / (Module.finrank ℝ E : ℝ)) * (c₁ * K.meanRadius) := by
        field_simp [hn_pos.ne']
        ring
      rw [hsimp]
      exact mul_nonneg (div_nonneg htr_nonneg hn_pos.le) (mul_nonneg hc₁.le K.meanRadius_nonneg)
    have hφ0 : φ 0 = c₁ * K.meanRadius := by
      simp [φ, hgauss_c1]
    have hφ1 : φ 1 = c₁ * (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanRadius := by
      rw [← hgauss_eq T]
      dsimp only [φ]
      have hPB (x : E) : x + (1 : ℝ) • B x = P x := by simp [B]
      simp_rw [hPB, hAU]
      have hU_map := integral_map (μ := stdGaussian E) U.continuous.measurable.aemeasurable
        (f := fun y : E ↦ K.innerSupportFun (P y))
        (by rw [stdGaussian_map U]
            exact (K.continuous_innerSupportFun.comp
              P.toContinuousLinearEquiv.continuous).aestronglyMeasurable)
      rw [stdGaussian_map U] at hU_map
      exact hU_map
    exact le_of_mul_le_mul_left (by linarith) hc₁

/-- Every centered closed ball `closedBall 0 hr` in a nontrivial finite-dimensional real inner
product space is in minimal mean-width position. -/
theorem isMinMeanWidthPosition_closedBall [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    (closedBall (0 : E) _ hr).IsMinMeanWidthPosition := by
  rw [isMinMeanWidthPosition_iff_integral_innerSupportFun_inner_sq]
  intro u
  simp only [innerSupportFun_closedBall hr, meanRadius_closedBall hr]
  have hfn : (fun θ : sphere (0 : E) 1 ↦ r * ‖θ.1‖ * ⟪θ.1, u⟫ ^ 2) =
      fun θ ↦ r * (⟪u, θ.1⟫ * ⟪u, θ.1⟫) := funext fun θ ↦ by
    rw [norm_eq_of_mem_sphere θ, mul_one, real_inner_comm θ.1 u, sq]
  rw [hfn, integral_const_mul, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    real_inner_self_eq_norm_sq]
  ring

/-- Every positive-radius centered closed ball `closedBall 0 hr.le` (`r > 0`) in a nontrivial
finite-dimensional real inner product space is in minimal mean-norm position. -/
theorem isMinMeanNormPosition_closedBall [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    (closedBall (0 : E) _ hr.le).IsMinMeanNormPosition := by
  rw [← isMinMeanWidthPosition_polarBody_iff_isMinMeanNormPosition _
    (zero_mem_interior_closedBall hr), polarBody_closedBall hr]
  exact isMinMeanWidthPosition_closedBall (inv_nonneg.mpr hr.le)

end MinPosition

/-! ### $1$-symmetric convex bodies on `EuclideanSpace ℝ (Fin n)` -/

section OneSymmetric

/-- A convex body $K \subseteq \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ is
**$1$-symmetric** if it is invariant under all coordinate sign flips and all coordinate
permutations. -/
def IsOneSymmetric {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ (x : EuclideanSpace ℝ (Fin n)) (ε : Fin n → Bool),
    x ∈ K → WithLp.toLp 2 (fun i ↦ if ε i then x i else -x i) ∈ K) ∧
  (∀ (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)),
    x ∈ K → WithLp.toLp 2 (fun i ↦ x (π i)) ∈ K)

/-- Definitional unfolding of `ConvexBody.IsOneSymmetric`. -/
theorem isOneSymmetric_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    K.IsOneSymmetric =
      ((∀ (x : EuclideanSpace ℝ (Fin n)) (ε : Fin n → Bool),
        x ∈ K → WithLp.toLp 2 (fun i ↦ if ε i then x i else -x i) ∈ K) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)),
        x ∈ K → WithLp.toLp 2 (fun i ↦ x (π i)) ∈ K)) := rfl

@[simp, grind =]
theorem isOneSymmetric_iff {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))} :
    K.IsOneSymmetric ↔
      (∀ (x : EuclideanSpace ℝ (Fin n)) (ε : Fin n → Bool),
        x ∈ K → WithLp.toLp 2 (fun i ↦ if ε i then x i else -x i) ∈ K) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)),
        x ∈ K → WithLp.toLp 2 (fun i ↦ x (π i)) ∈ K) := Iff.rfl

private def signFlipEquiv {n : ℕ} (ε : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ if ε i then x i else -x i)
  invFun x := WithLp.toLp 2 (fun i ↦ if ε i then x i else -x i)
  left_inv x := by ext i; dsimp; split_ifs <;> simp
  right_inv x := by ext i; dsimp; split_ifs <;> simp
  map_add' x y := by ext i; dsimp; split_ifs <;> ring
  map_smul' r x := by ext i; dsimp; split_ifs <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp; split_ifs <;> simp

private def coordPermEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ x (π i))
  invFun x := WithLp.toLp 2 (fun i ↦ x (π.symm i))
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp π fun i ↦ ‖x i‖ ^ 2

/-- Every $1$-symmetric convex body is origin-symmetric. -/
theorem IsOneSymmetric.isOriginSymmetric {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : K.IsOneSymmetric) : K.IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]
  intro x hx
  have h := hK.1 x (fun _ ↦ false) hx
  convert h using 1
  ext i
  simp

/-- The polar body of a $1$-symmetric origin-interior convex body is $1$-symmetric. -/
theorem IsOneSymmetric.polarBody {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : K.IsOneSymmetric)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (K.polarBody h0).IsOneSymmetric := by
  refine ⟨fun y ε hy ↦ mem_polarBody.mpr fun x hx ↦ ?_,
    fun y π hy ↦ mem_polarBody.mpr fun x hx ↦ ?_⟩
  · have h := mem_polarBody.mp hy (signFlipEquiv ε x) (hK.1 x ε hx)
    have heq : ⟪x, signFlipEquiv ε y⟫ = ⟪signFlipEquiv ε x, y⟫ := by
      simp only [signFlipEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    exact heq.le.trans h
  · have h := mem_polarBody.mp hy (coordPermEquiv π.symm x) (hK.2 x π.symm hx)
    have heq : ⟪x, coordPermEquiv π y⟫ = ⟪coordPermEquiv π.symm x, y⟫ := by
      have h1 := (coordPermEquiv π).inner_map_map (coordPermEquiv π.symm x) y
      have h2 : coordPermEquiv π (coordPermEquiv π.symm x) = x := by
        ext i; simp [coordPermEquiv]
      rwa [h2] at h1
    exact heq.le.trans h

/-- Every centered closed ball `closedBall 0 hr` in `EuclideanSpace ℝ (Fin n)` is $1$-symmetric. -/
theorem isOneSymmetric_closedBall {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr).IsOneSymmetric :=
  ⟨fun x ε hx ↦ by
      rw [← SetLike.mem_coe, coe_closedBall, mem_closedBall_zero_iff] at hx ⊢
      change ‖signFlipEquiv ε x‖ ≤ r
      rwa [(signFlipEquiv ε).norm_map],
    fun x π hx ↦ by
      rw [← SetLike.mem_coe, coe_closedBall, mem_closedBall_zero_iff] at hx ⊢
      change ‖coordPermEquiv π x‖ ≤ r
      rwa [(coordPermEquiv π).norm_map]⟩

/-- **Unconditional minimal mean-width optimality of $1$-symmetric convex bodies**: every
$1$-symmetric convex body $K$ in `EuclideanSpace ℝ (Fin n)` lies in minimal mean-width position. -/
theorem IsOneSymmetric.isMinMeanWidthPosition {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsOneSymmetric) :
    K.IsMinMeanWidthPosition := by
  by_cases hn0 : n = 0
  · subst hn0
    intro T _
    have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun u ↦ zero_ne_one' ℝ
        (by simpa [Subsingleton.elim u.1 0] using norm_eq_of_mem_sphere u)⟩
    have hμ : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 0)) = 0 :=
      Subsingleton.elim _ _
    simp [meanRadius_def, hμ]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  rw [isMinMeanWidthPosition_iff_integral_innerSupportFun_inner_sq]
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hflip_hK (ε : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
      K.innerSupportFun (signFlipEquiv ε x) = K.innerSupportFun x := by
    have hK_eq : K.map (signFlipEquiv ε).toLinearIsometry.toContinuousLinearMap = K := by
      apply SetLike.ext
      intro y
      rw [mem_map]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hK.1 z ε hz,
        fun hy ↦ ⟨signFlipEquiv ε y, hK.1 y ε hy, (signFlipEquiv ε).symm_apply_apply y⟩⟩
    have := innerSupportFun_map_isometryEquiv (signFlipEquiv ε) K x
    rw [hK_eq] at this
    exact this.symm
  have hperm_hK (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
      K.innerSupportFun (coordPermEquiv π x) = K.innerSupportFun x := by
    have hK_eq : K.map (coordPermEquiv π.symm).toLinearIsometry.toContinuousLinearMap = K := by
      apply SetLike.ext
      intro y
      rw [mem_map]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hK.2 z π.symm hz,
        fun hy ↦ ⟨coordPermEquiv π y, hK.2 y π hy, (coordPermEquiv π).left_inv y⟩⟩
    have := innerSupportFun_map_isometryEquiv (coordPermEquiv π.symm) K x
    rw [hK_eq] at this
    exact this.symm
  have hinv_int (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Continuous g) :
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g (U θ.1) ∂σ =
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g θ.1 ∂σ := by
    set uMap : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := Subtype.map U fun x hx ↦ by simpa using hx
    have hu_meas : Measurable uMap := U.continuous.measurable.subtype_map _
    have hpres : σ.map uMap = σ := U.map_uniformSphereMeasure
    have hmap := integral_map (μ := σ) hu_meas.aemeasurable
      (f := fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g θ.1)
      (by rw [hpres]; exact (hg.comp continuous_subtype_val).aestronglyMeasurable)
    rw [hpres] at hmap
    exact hmap.symm
  have hoff (i j : Fin n) (hij : i ≠ j) :
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun θ.1 * (θ.1 i * θ.1 j) ∂σ =
        0 := by
    let ε : Fin n → Bool := fun k ↦ decide (k ≠ i)
    have h1 := hinv_int (signFlipEquiv ε) (fun x ↦ K.innerSupportFun x * (x i * x j))
      (K.continuous_innerSupportFun.mul
        ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)))
    have hneg : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun (signFlipEquiv ε θ.1) *
            ((signFlipEquiv ε θ.1) i * (signFlipEquiv ε θ.1) j) =
          -(K.innerSupportFun θ.1 * (θ.1 i * θ.1 j)) := fun θ ↦ by
      rw [hflip_hK]
      have hi : (signFlipEquiv ε θ.1) i = -θ.1 i := by simp [signFlipEquiv, ε]
      have hj : (signFlipEquiv ε θ.1) j = θ.1 j := by simp [signFlipEquiv, ε, hij.symm]
      rw [hi, hj]
      ring
    simp_rw [hneg] at h1
    rw [integral_neg] at h1
    linarith
  have hdiag (i j : Fin n) :
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun θ.1 * θ.1 i ^ 2 ∂σ =
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun θ.1 * θ.1 j ^ 2 ∂σ := by
    have h1 := hinv_int (coordPermEquiv (Equiv.swap i j))
      (fun x ↦ K.innerSupportFun x * x i ^ 2)
      (K.continuous_innerSupportFun.mul ((PiLp.continuous_apply 2 _ i).pow 2))
    have heq : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun (coordPermEquiv (Equiv.swap i j) θ.1) *
            (coordPermEquiv (Equiv.swap i j) θ.1 i) ^ 2 =
          K.innerSupportFun θ.1 * θ.1 j ^ 2 := fun θ ↦ by
      rw [hperm_hK]
      simp [coordPermEquiv]
    simp_rw [heq] at h1
    exact h1.symm
  have hdiag_val (i : Fin n) :
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun θ.1 * θ.1 i ^ 2 ∂σ =
        K.meanRadius / (n : ℝ) := by
    have hint_k (k : Fin n) :
        Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          K.innerSupportFun θ.1 * θ.1 k ^ 2) σ :=
      (K.continuous_innerSupportFun_on_sphere.mul
        (((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).pow 2))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum : ∑ k : Fin n,
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun θ.1 * θ.1 k ^ 2 ∂σ =
        K.meanRadius := by
      rw [← integral_finsetSum _ fun k _ ↦ hint_k k, meanRadius_def]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum]
      have h1 : ∑ k : Fin n, θ.1 k ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ.1
        rw [norm_eq_of_mem_sphere θ, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      rw [h1, mul_one]
    have hconst : ∑ k : Fin n,
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun θ.1 * θ.1 k ^ 2 ∂σ =
        (n : ℝ) * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K.innerSupportFun θ.1 * θ.1 i ^ 2 ∂σ := by
      simp_rw [hdiag _ i]
      simp
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [hconst] at hsum
    exact eq_div_of_mul_eq hn_ne (by linarith)
  intro u
  have hexp (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      K.innerSupportFun θ.1 * ⟪θ.1, u⟫ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (K.innerSupportFun θ.1 * (θ.1 i * θ.1 j)) := by
    have hin : ⟪θ.1, u⟫ = ∑ i : Fin n, u i * θ.1 i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hin, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_ij (i j : Fin n) :
      Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (u i * u j) * (K.innerSupportFun θ.1 * (θ.1 i * θ.1 j))) σ :=
    ((K.continuous_innerSupportFun_on_sphere.mul
      (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint_ij _ j, integral_const_mul]
  have hinner_sum : ∀ i : Fin n,
      ∑ j : Fin n, (u i * u j) *
          (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            K.innerSupportFun θ.1 * (θ.1 i * θ.1 j) ∂σ) =
        u i ^ 2 * (K.meanRadius / (n : ℝ)) := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hoff i j hji.symm, mul_zero]) (by simp)]
    simp_rw [← sq]
    rw [hdiag_val i]
  simp_rw [hinner_sum, ← Finset.sum_mul]
  have hun : ∑ i : Fin n, u i ^ 2 = ‖u‖ ^ 2 := by
    have := EuclideanSpace.norm_sq_eq u
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  rw [hun, finrank_euclideanSpace_fin, mul_comm]

/-- **Unconditional minimal mean-norm optimality of $1$-symmetric convex bodies**: every
$1$-symmetric origin-interior convex body $K$ in `EuclideanSpace ℝ (Fin n)` lies in minimal
mean-norm position ($M(K) \le M(T K)$ for all $|\det T| = 1$). -/
theorem IsOneSymmetric.isMinMeanNormPosition {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsOneSymmetric)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    K.IsMinMeanNormPosition :=
  (isMinMeanWidthPosition_polarBody_iff_isMinMeanNormPosition K h0).mp
    (hK.polarBody h0).isMinMeanWidthPosition

end OneSymmetric

/-! ### Canonical symmetric $MM^*$ conjecture and non-vacuity witnesses -/

section ConjectureAndWitnesses

/-- **Symmetric $MM^*$ Conjecture** (canonical open conjecture, (under standard Lean axioms)
  `Prop`):
there exists a
universal constant $C > 0$ such that for every dimension $n \ge 2$ and every origin-symmetric
convex body $K \subseteq \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ containing $0$ in
its interior, there exists an invertible linear map $T \in \mathrm{GL}_n(\mathbb{R})$ satisfying
$\ell(T K) \le C \sqrt{\log n}$. -/
def SymmetricMMStarConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
    ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
        (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).mmStarProduct ≤
          C * Real.sqrt (Real.log n)

/-- Definitional unfolding of `ConvexBody.SymmetricMMStarConjecture`. -/
theorem symmetricMMStarConjecture_def :
    SymmetricMMStarConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
        ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
          K.IsOriginSymmetric →
          (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) →
          ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
            (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).mmStarProduct ≤
              C * Real.sqrt (Real.log n)) := rfl

/-- Negative witness: the singleton `{e₀}` in `EuclideanSpace ℝ (Fin 2)` is not $1$-symmetric. -/
theorem not_isOneSymmetric_singleton_finTwo :
    ¬ (singleton (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).IsOneSymmetric :=
  fun h ↦ by
    have hmem := h.1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (fun _ ↦ false)
      (by simp [mem_singleton])
    rw [mem_singleton] at hmem
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem
    simp [EuclideanSpace.single] at h0
    linarith

private def stretchEquivFinTwo :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0 / 2, 2 * x 1]
  invFun x := WithLp.toLp 2 ![2 * x 0, x 1 / 2]
  left_inv x := by ext i; fin_cases i <;> simp [mul_div_cancel₀]
  right_inv x := by ext i; fin_cases i <;> simp [mul_div_cancel₀]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Negative witness: an axis-stretched ellipsoid in `EuclideanSpace ℝ (Fin 2)` is an
origin-interior convex body that is neither $1$-symmetric nor in minimal mean-width position. -/
theorem exists_not_isMinMeanWidthPosition_finTwo :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ K.IsOneSymmetric ∧ ¬ K.IsMinMeanWidthPosition := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  let B : ConvexBody (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 zero_le_one
  let E_ell : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    B.map stretchEquivFinTwo.toContinuousLinearEquiv.toContinuousLinearMap
  have h0E : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (E_ell : Set (EuclideanSpace ℝ (Fin 2))) :=
    zero_mem_interior_map_linearEquiv stretchEquivFinTwo (zero_mem_interior_closedBall one_pos)
  have hnot_min : ¬ E_ell.IsMinMeanWidthPosition := by
    rw [isMinMeanWidthPosition_iff_integral_innerSupportFun_inner_sq]
    intro hcond
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    have h0 := hcond e₀
    have h1 := hcond e₁
    rw [he₀, one_pow, mul_one] at h0
    rw [he₁, one_pow, mul_one] at h1
    have heq_int := h0.trans h1.symm
    have hsup (x : EuclideanSpace ℝ (Fin 2)) :
        E_ell.innerSupportFun x = Real.sqrt ((x 0 / 2) ^ 2 + (2 * x 1) ^ 2) := by
      rw [innerSupportFun_map_linearEquiv, innerSupportFun_closedBall zero_le_one, one_mul]
      have hadj : LinearMap.adjoint stretchEquivFinTwo.toLinearMap x =
          stretchEquivFinTwo x := by
        apply ext_inner_left ℝ
        intro y
        rw [LinearMap.adjoint_inner_right]
        simp only [stretchEquivFinTwo, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hadj, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [stretchEquivFinTwo, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    let swap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      coordPermEquiv (Equiv.swap 0 1)
    set swapSph : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Subtype.map swap fun x hx ↦ by simpa using hx
    have hswap_meas : Measurable swapSph := swap.continuous.measurable.subtype_map _
    have hswap_pres : σ.map swapSph = σ := swap.map_uniformSphereMeasure
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ E_ell.innerSupportFun x * (x 1 ^ 2 - x 0 ^ 2)
    have hf_cont : Continuous f :=
      E_ell.continuous_innerSupportFun.mul
        (((PiLp.continuous_apply 2 _ 1).pow 2).sub ((PiLp.continuous_apply 2 _ 0).pow 2))
    have hf_int : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ f θ.1) σ :=
      (hf_cont.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hf_zero : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f θ.1 ∂σ = 0 := by
      have hi0 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          E_ell.innerSupportFun θ.1 * ⟪θ.1, e₀⟫ ^ 2) σ :=
        (E_ell.continuous_innerSupportFun_on_sphere.mul
          ((continuous_subtype_val.inner continuous_const).pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hi1 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          E_ell.innerSupportFun θ.1 * ⟪θ.1, e₁⟫ ^ 2) σ :=
        (E_ell.continuous_innerSupportFun_on_sphere.mul
          ((continuous_subtype_val.inner continuous_const).pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hfeq : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ f θ.1) =
          fun θ ↦ E_ell.innerSupportFun θ.1 * ⟪θ.1, e₁⟫ ^ 2 -
            E_ell.innerSupportFun θ.1 * ⟪θ.1, e₀⟫ ^ 2 := funext fun θ ↦ by
        have hin0 : ⟪θ.1, e₀⟫ = θ.1 0 := by simp [e₀, EuclideanSpace.inner_single_right]
        have hin1 : ⟪θ.1, e₁⟫ = θ.1 1 := by simp [e₁, EuclideanSpace.inner_single_right]
        dsimp only [f]
        rw [hin0, hin1]
        ring
      rw [hfeq, integral_sub hi1 hi0, heq_int, sub_self]
    have hf_swap_zero : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f (swap θ.1) ∂σ = 0 := by
      have hm := integral_map (μ := σ) hswap_meas.aemeasurable
        (f := fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ f θ.1)
        (by rw [hswap_pres]; exact hf_int.aestronglyMeasurable)
      rw [hswap_pres] at hm
      exact hm.symm.trans hf_zero
    let diff : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun θ ↦ f θ.1 + f (swap θ.1)
    have hdiff_cont : Continuous diff :=
      (hf_cont.comp continuous_subtype_val).add
        (hf_cont.comp (swap.continuous.comp continuous_subtype_val))
    have hdiff_eq (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        diff θ = (Real.sqrt ((θ.1 0 / 2) ^ 2 + (2 * θ.1 1) ^ 2) -
          Real.sqrt ((θ.1 1 / 2) ^ 2 + (2 * θ.1 0) ^ 2)) * (θ.1 1 ^ 2 - θ.1 0 ^ 2) := by
      dsimp only [diff, f]
      rw [hsup, hsup]
      have hs0 : (swap θ.1) 0 = θ.1 1 := by simp [swap, coordPermEquiv]
      have hs1 : (swap θ.1) 1 = θ.1 0 := by simp [swap, coordPermEquiv]
      rw [hs0, hs1]
      ring
    have hdiff_nonneg (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : 0 ≤ diff θ := by
      rw [hdiff_eq]
      rcases le_total (θ.1 0 ^ 2) (θ.1 1 ^ 2) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.sqrt_le_sqrt (by linarith))) (sub_nonpos.mpr hle)
    have hdiff_int_zero : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, diff θ ∂σ = 0 := by
      have hf_swap_int :
          Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ f (swap θ.1)) σ :=
        (hf_cont.comp (swap.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (f θ.1 + f (swap θ.1)) ∂σ = 0
      rw [integral_add hf_int hf_swap_int, hf_zero, hf_swap_zero, add_zero]
    have hdiff_pos : 0 < ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, diff θ ∂σ := by
      let u₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨e₁, mem_sphere_zero_iff_norm.mpr he₁⟩
      have hu₁ : 0 < diff u₁ := by
        rw [hdiff_eq]
        have he10 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
        have he11 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
        change 0 < (Real.sqrt ((e₁ 0 / 2) ^ 2 + (2 * e₁ 1) ^ 2) -
          Real.sqrt ((e₁ 1 / 2) ^ 2 + (2 * e₁ 0) ^ 2)) * (e₁ 1 ^ 2 - e₁ 0 ^ 2)
        rw [he10, he11]
        refine mul_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))) (by norm_num)
      refine (integral_pos_iff_support_of_nonneg hdiff_nonneg
        (hdiff_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
      have hopen : IsOpen {θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < diff θ} :=
        isOpen_lt continuous_const hdiff_cont
      have hmem_supp : u₁ ∈ σ.support := by
        rw [TauCeti.Probability.support_uniformSphereMeasure]
        trivial
      have hpos_m : 0 < σ {θ | 0 < diff θ} :=
        (Measure.mem_support_iff_forall u₁).mp hmem_supp _ (hopen.mem_nhds hu₁)
      exact lt_of_lt_of_le hpos_m (measure_mono fun _ h ↦ h.ne')
    linarith
  exact ⟨E_ell, h0E, fun hsym ↦ hnot_min hsym.isMinMeanWidthPosition, hnot_min⟩

/-- Negative witness for `ConvexBody.IsMinMeanNormPosition`: an axis-stretched ellipsoid in
`EuclideanSpace ℝ (Fin 2)` fails `IsMinMeanNormPosition`. -/
theorem exists_not_isMinMeanNormPosition_finTwo :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ K.IsMinMeanNormPosition := by
  obtain ⟨L, h0L, _, hnot⟩ := exists_not_isMinMeanWidthPosition_finTwo
  refine ⟨L.polarBody h0L, L.zero_mem_interior_polarBody h0L, fun hmin ↦ hnot ?_⟩
  have h := (isMinMeanWidthPosition_polarBody_iff_isMinMeanNormPosition
    (L.polarBody h0L) (L.zero_mem_interior_polarBody h0L)).mpr hmin
  rwa [L.polarBody_polarBody h0L] at h

end ConjectureAndWitnesses

end ConvexBody
