module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.MollifiedShift
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global $C^{1,1}$ Orthogonal Boundary-Flattening Diffeomorphism

Given a globally $C^{1,1}$ graph profile $\varphi : \mathbb{R}^2 \to \mathbb{R}$ with uniform
$C^{1,1}$ bound $M > 0$, this module constructs a global $C^{1,1}$ diffeomorphism
$\Psi : \mathbb{R}^3 \to \mathbb{R}^3$ mapping the upper half-space $\mathbb{R}^3_+$ onto the
epigraph $\Omega_\varphi = \{x \in \mathbb{R}^3 : \varphi(x') < x_2\}$ such that at $\{y_2 = 0\}$
the columns $D\Psi(y', 0) e_0, D\Psi(y', 0) e_1$ are orthogonal to $D\Psi(y', 0) e_2$.

## Main declarations

* `MeasureTheory.reflectVertical`, `MeasureTheory.reflectMatrix`: reflection across $\{y_2 = 0\}$.
* `MeasureTheory.orthoFlattenDelta`, `MeasureTheory.orthoFlattenMap`: explicit scale parameter
  $\delta(M) > 0$ and global $C^{1,1}$ orthogonal flattening map $\Psi$.
* `MeasureTheory.orthoFlattenJacMatrix`, `MeasureTheory.orthoFlattenMetric`,
  `MeasureTheory.orthoFlattenReflectedMetric`, `MeasureTheory.orthoFlattenReflectedInvMetric`:
  Jacobian, induced metric $A = (\det J)^{-1} J^\top J$, reflected metric $\bar A$,
  and $B = \bar A^{-1}$.
* `MeasureTheory.inner_fderiv_orthoFlattenMap_cols_at_zero`: boundary orthogonality at $y_2 = 0$.
* `MeasureTheory.det_orthoFlattenJacMatrix_ge`: uniform Jacobian lower bound $\det J \ge 1/4$.
* `MeasureTheory.exists_orthoFlattenInv`: global $C^{1,1}$ inverse $\Theta = \Psi^{-1}$, derivative
  and Lipschitz estimates, and epigraph bijection $\Psi(\mathbb{R}^3_+) = \Omega_\varphi$.
-/

noncomputable section

namespace MeasureTheory

open Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal

/-- Vertical reflection $\sigma(y_0, y_1, y_2) = (y_0, y_1, -y_2)$ across $\{y_2 = 0\}$. -/
@[expose] public def reflectVertical (y : Euclid3) : Euclid3 :=
  euclideanSplitJoin (tangentialCoord y) (-verticalCoord y)

/-- Reflection matrix $R = \mathrm{diag}(1, 1, -1)$ on $\mathbb{R}^3$. -/
@[expose] public def reflectMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, -1]

public section

@[simp] lemma reflectVertical_involutive (y : Euclid3) :
    reflectVertical (reflectVertical y) = y := by
  ext i; fin_cases i <;> simp [reflectVertical]

@[simp] lemma tangentialCoord_reflectVertical (y : Euclid3) :
    tangentialCoord (reflectVertical y) = tangentialCoord y := by
  simp [reflectVertical]

lemma verticalCoord_reflectVertical (y : Euclid3) :
    verticalCoord (reflectVertical y) = -verticalCoord y := by
  simp [reflectVertical]

@[simp] lemma reflectMatrix_transpose : reflectMatrixᵀ = reflectMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectMatrix]

@[simp] lemma reflectMatrix_mul_self : reflectMatrix * reflectMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectMatrix]

lemma reflectMatrix_apply_eq (i j : Fin 3) :
    reflectMatrix i j = if i = j then (if i = 2 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [reflectMatrix]

@[simp] lemma reflectMatrix_det : reflectMatrix.det = -1 := by
  simp [reflectMatrix, Matrix.det_diagonal, Fin.prod_univ_three]

lemma reflectMatrix_mulVec_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    (reflectMatrix *ᵥ v) i = if i = 2 then -v i else v i := by
  fin_cases i <;> simp [reflectMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma norm_reflectMatrix_mulVec (v : Euclid3) :
    ‖WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp v)‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [reflectMatrix_mulVec_apply]

lemma reflectMatrix_conj_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (reflectMatrix * A * reflectMatrix) i j =
      (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) * A i j := by
  fin_cases i <;> fin_cases j <;>
    simp [reflectMatrix, Matrix.mul_apply, Fin.sum_univ_three]

lemma reflectVertical_eq_mulVec (y : Euclid3) :
    WithLp.ofLp (reflectVertical y) = reflectMatrix *ᵥ WithLp.ofLp y := by
  ext i; fin_cases i <;> simp [reflectVertical, reflectMatrix_mulVec_apply]

lemma norm_reflectVertical_sub (a b : Euclid3) :
    ‖reflectVertical a - reflectVertical b‖ = ‖a - b‖ := by
  have h1 : reflectVertical a - reflectVertical b =
      euclideanSplitJoin (tangentialCoord (a - b)) (-(verticalCoord (a - b))) := by
    ext i; fin_cases i <;> simp [reflectVertical, sub_eq_add_neg, add_comm]
  rw [h1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_euclideanSplitJoin (by omega : 0 < 3), neg_sq]
  have h2 := norm_sq_euclideanSplitJoin (by omega : 0 < 3)
    (tangentialCoord (a - b)) (verticalCoord (a - b))
  rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at h2
  exact h2.symm

end

section OrthogonalFlatteningDefs

/-- Continuous linear tangential projection $\mathbb{R}^3 \to \mathbb{R}^2$. -/
private def projTan3 : Euclid3 →L[ℝ] Eucl2D :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialCoord
      map_add' := tangentialCoord_add
      map_smul' := fun c x ↦ by ext i; simp }

/-- Continuous linear vertical projection $\mathbb{R}^3 \to \mathbb{R}$. -/
private def projVert3 : Euclid3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := verticalCoord
      map_add' := verticalCoord_add
      map_smul' := fun c x ↦ by simp }

/-- Continuous linear recombination $\mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^3$. -/
private def splitJoin3 : (Eucl2D × ℝ) →L[ℝ] Euclid3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ euclideanSplitJoin q.1 q.2
      map_add' := fun a b ↦ by
        ext i; simp only [euclideanSplitJoin_apply, PiLp.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> rfl
      map_smul' := fun c a ↦ by
        ext i
        simp only [euclideanSplitJoin_apply, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, RingHom.id_apply]
        split_ifs <;> rfl }

private lemma norm_projVert3_le : ‖projVert3‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    change |verticalCoord x| ≤ ‖x‖
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3) (tangentialCoord x) (verticalCoord x)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    linarith [sq_nonneg ‖tangentialCoord x‖]

/-- Negative gradient vector field $f(y') = -\nabla \varphi(y') \in \mathbb{R}^2$. -/
private def negGrad2 (φ : Eucl2D → ℝ) (y' : Eucl2D) : Eucl2D :=
  WithLp.toLp 2 fun i : Fin 2 ↦ -fderiv ℝ φ y' (EuclideanSpace.single i 1)

private lemma inner_negGrad2 (φ : Eucl2D → ℝ) (y' v : Eucl2D) :
    ⟪negGrad2 φ y', v⟫_ℝ = -fderiv ℝ φ y' v := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_rhs => arg 1; arg 2; rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, negGrad2, WithLp.ofLp_toLp, Fin.sum_univ_two]
  ring

private lemma norm_negGrad2_le (φ : Eucl2D → ℝ) (y' : Eucl2D) :
    ‖negGrad2 φ y'‖ ≤ ‖fderiv ℝ φ y'‖ := by
  have hsq : ‖negGrad2 φ y'‖ ^ 2 = -fderiv ℝ φ y' (negGrad2 φ y') := by
    rw [← real_inner_self_eq_norm_sq, inner_negGrad2]
  have h1 : ‖negGrad2 φ y'‖ ^ 2 ≤ ‖fderiv ℝ φ y'‖ * ‖negGrad2 φ y'‖ := by
    rw [hsq]
    calc -fderiv ℝ φ y' (negGrad2 φ y') ≤ |fderiv ℝ φ y' (negGrad2 φ y')| := neg_le_abs _
      _ ≤ ‖fderiv ℝ φ y'‖ * ‖negGrad2 φ y'‖ := (fderiv ℝ φ y').le_opNorm _
  by_cases h0 : ‖negGrad2 φ y'‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using h1)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma norm_negGrad2_sub_le (φ : Eucl2D → ℝ) (a b : Eucl2D) :
    ‖negGrad2 φ a - negGrad2 φ b‖ ≤ ‖fderiv ℝ φ a - fderiv ℝ φ b‖ := by
  let d : Eucl2D := negGrad2 φ a - negGrad2 φ b
  have hsq : ‖d‖ ^ 2 = -(fderiv ℝ φ a - fderiv ℝ φ b) d := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_negGrad2, inner_negGrad2, sub_apply]
    ring
  have h1 : ‖d‖ ^ 2 ≤ ‖fderiv ℝ φ a - fderiv ℝ φ b‖ * ‖d‖ := by
    rw [hsq]
    calc -(fderiv ℝ φ a - fderiv ℝ φ b) d ≤ |(fderiv ℝ φ a - fderiv ℝ φ b) d| := neg_le_abs _
      _ ≤ ‖fderiv ℝ φ a - fderiv ℝ φ b‖ * ‖d‖ := (fderiv ℝ φ a - fderiv ℝ φ b).le_opNorm _
  by_cases h0 : ‖d‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using h1)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

public section

/-- Explicit positive scale parameter $\delta(M) > 0$ ensuring global strong monotonicity and
epigraph preservation of `orthoFlattenMap`. -/
def orthoFlattenDelta (M : ℝ) : ℝ :=
  (4 * (M ^ 2 + M ^ 3 + cRho1 * M + cRho2 * M ^ 2) + 2)⁻¹

lemma orthoFlattenDelta_pos {M : ℝ} (hM : 0 < M) : 0 < orthoFlattenDelta M := by
  unfold orthoFlattenDelta
  have h1 := cRho1_nonneg
  have h2 := cRho2_pos
  have hden : 0 < 4 * (M ^ 2 + M ^ 3 + cRho1 * M + cRho2 * M ^ 2) + 2 := by positivity
  exact inv_pos.mpr hden

/-- Global $C^{1,1}$ orthogonal boundary-flattening map
$\Psi(y', t) = (y' + F_{-\nabla\varphi}(y', s_\delta(t)),\; \varphi(y') + t)$. -/
def orthoFlattenMap (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) : Euclid3 :=
  euclideanSplitJoin
    (tangentialCoord y +
      mollifiedShift (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y)))
    (φ (tangentialCoord y) + verticalCoord y)

/-- Global $3 \times 3$ Jacobian matrix of `orthoFlattenMap φ δ` at `y : Euclid3`. -/
def orthoFlattenJacMatrix (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (orthoFlattenMap φ δ) y (EuclideanSpace.single j 1) i

/-- Metric matrix $A(y) = (\det J(y))^{-1} J(y)^\top J(y)$ induced by `orthoFlattenMap φ δ`. -/
def orthoFlattenMetric (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let J := orthoFlattenJacMatrix φ δ y
  (J.det)⁻¹ • (Jᵀ * J)

/-- Even/odd reflected metric matrix $\bar A$ on all of $\mathbb{R}^3$. -/
def orthoFlattenReflectedMetric (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if 0 ≤ verticalCoord y then orthoFlattenMetric φ δ y
  else reflectMatrix * orthoFlattenMetric φ δ (reflectVertical y) * reflectMatrix

/-- Inverse reflected metric matrix $B = \bar A^{-1}$ on all of $\mathbb{R}^3$. -/
def orthoFlattenReflectedInvMetric (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (orthoFlattenReflectedMetric φ δ y)⁻¹

lemma orthoFlattenJacMatrix_apply (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) (i j : Fin 3) :
    orthoFlattenJacMatrix φ δ y i j =
      fderiv ℝ (orthoFlattenMap φ δ) y (EuclideanSpace.single j 1) i := by
  rw [orthoFlattenJacMatrix]; rfl

lemma orthoFlattenMetric_eq (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    orthoFlattenMetric φ δ y =
      ((orthoFlattenJacMatrix φ δ y).det)⁻¹ •
        ((orthoFlattenJacMatrix φ δ y)ᵀ * orthoFlattenJacMatrix φ δ y) := by
  rw [orthoFlattenMetric]

lemma orthoFlattenReflectedMetric_of_nonneg (φ : Eucl2D → ℝ) (δ : ℝ) {y : Euclid3}
    (hy : 0 ≤ verticalCoord y) :
    orthoFlattenReflectedMetric φ δ y = orthoFlattenMetric φ δ y := by
  unfold orthoFlattenReflectedMetric
  simp only [hy, ↓reduceIte]

lemma orthoFlattenReflectedMetric_of_neg (φ : Eucl2D → ℝ) (δ : ℝ) {y : Euclid3}
    (hy : verticalCoord y < 0) :
    orthoFlattenReflectedMetric φ δ y =
      reflectMatrix * orthoFlattenMetric φ δ (reflectVertical y) * reflectMatrix := by
  unfold orthoFlattenReflectedMetric
  simp only [not_le.mpr hy, ↓reduceIte]

lemma orthoFlattenReflectedInvMetric_eq (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    orthoFlattenReflectedInvMetric φ δ y = (orthoFlattenReflectedMetric φ δ y)⁻¹ := by
  rw [orthoFlattenReflectedInvMetric]

lemma verticalCoord_orthoFlattenMap (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    verticalCoord (orthoFlattenMap φ δ y) = φ (tangentialCoord y) + verticalCoord y := by
  rw [orthoFlattenMap, verticalCoord_euclideanSplitJoin (by omega : 0 < 3)]

lemma orthoFlattenMap_at_zero (φ : Eucl2D → ℝ) (δ : ℝ) {y : Euclid3}
    (hy : verticalCoord y = 0) :
    orthoFlattenMap φ δ y = euclideanSplitJoin (tangentialCoord y) (φ (tangentialCoord y)) := by
  rw [orthoFlattenMap, hy, squash_zero, mollifiedShift_zero, add_zero, add_zero]

end

private lemma tangentialCoord_orthoFlattenMap (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    tangentialCoord (orthoFlattenMap φ δ y) =
      tangentialCoord y +
        mollifiedShift (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y)) := by
  rw [orthoFlattenMap, tangentialCoord_euclideanSplitJoin]

/-- Explicit Fréchet derivative of `orthoFlattenMap φ δ` at `y : Euclid3`. -/
private def orthoFlattenFDeriv (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
  let y' : Eucl2D := tangentialCoord y
  let t : ℝ := verticalCoord y
  let s : ℝ := squash δ t
  let f : Eucl2D → Eucl2D := negGrad2 φ
  let pT : Euclid3 →L[ℝ] Eucl2D :=
    (ContinuousLinearMap.id ℝ Eucl2D + mollifiedShiftDerivY f y' s).comp projTan3 +
    (deriv (squash δ) t • projVert3).smulRight (mollifiedShiftDerivS f y' s)
  let pV : Euclid3 →L[ℝ] ℝ := (fderiv ℝ φ y').comp projTan3 + projVert3
  splitJoin3.comp (pT.prod pV)

private lemma orthoFlattenFDeriv_apply (φ : Eucl2D → ℝ) (δ : ℝ) (y v : Euclid3) :
    orthoFlattenFDeriv φ δ y v =
      euclideanSplitJoin
        (tangentialCoord v +
          mollifiedShiftDerivY (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))
            (tangentialCoord v) +
          (deriv (squash δ) (verticalCoord y) * verticalCoord v) •
            mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y)))
        (fderiv ℝ φ (tangentialCoord y) (tangentialCoord v) + verticalCoord v) := by
  simp [orthoFlattenFDeriv, splitJoin3, projTan3, projVert3]

private lemma orthoFlattenFDeriv_at_zero (φ : Eucl2D → ℝ) {δ : ℝ} (hδ : 0 < δ) {y : Euclid3}
    (hy : verticalCoord y = 0) (v : Euclid3) :
    orthoFlattenFDeriv φ δ y v =
      euclideanSplitJoin
        (tangentialCoord v + verticalCoord v • negGrad2 φ (tangentialCoord y))
        (fderiv ℝ φ (tangentialCoord y) (tangentialCoord v) + verticalCoord v) := by
  rw [orthoFlattenFDeriv_apply, hy, squash_zero, mollifiedShiftDerivY_zero,
    deriv_squash_zero hδ, one_mul, mollifiedShiftDerivS_zero]
  simp

private lemma negGrad2_c11_bounds {φ : Eucl2D → ℝ} {M : ℝ}
    (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    (∀ y', ‖negGrad2 φ y'‖ ≤ M) ∧
    (∀ a b, ‖negGrad2 φ a - negGrad2 φ b‖ ≤ M * ‖a - b‖) ∧
    Continuous (negGrad2 φ) := by
  have hbd : ∀ y', ‖negGrad2 φ y'‖ ≤ M := fun y' ↦ (norm_negGrad2_le φ y').trans (hφ_bd y')
  have hlip : ∀ a b, ‖negGrad2 φ a - negGrad2 φ b‖ ≤ M * ‖a - b‖ :=
    fun a b ↦ (norm_negGrad2_sub_le φ a b).trans (hφ_lip a b)
  have hcont : Continuous (negGrad2 φ) := by
    let KM : ℝ≥0 := NNReal.mk M ((norm_nonneg _).trans (hbd 0))
    exact (LipschitzWith.of_dist_le_mul (K := KM) fun a b ↦ by
      simpa [dist_eq_norm, KM, NNReal.coe_mk] using hlip a b).continuous
  exact ⟨hbd, hlip, hcont⟩

private theorem hasFDerivAt_orthoFlattenMap {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {δ : ℝ} (hδ : 0 < δ) (y : Euclid3) :
    HasFDerivAt (orthoFlattenMap φ δ) (orthoFlattenFDeriv φ δ y) y := by
  obtain ⟨_, hf_lip, hf_cont⟩ := negGrad2_c11_bounds hφ_bd hφ_lip
  have hT_proj : HasFDerivAt (fun x : Euclid3 ↦ tangentialCoord x) projTan3 y :=
    projTan3.hasFDerivAt
  have hV_proj : HasFDerivAt (fun x : Euclid3 ↦ verticalCoord x) projVert3 y :=
    projVert3.hasFDerivAt
  have hsq : HasFDerivAt (fun x : Euclid3 ↦ squash δ (verticalCoord x))
      (deriv (squash δ) (verticalCoord y) • projVert3) y := by
    rw [deriv_squash_eq hδ]
    exact (hasDerivAt_squash hδ (verticalCoord y)).comp_hasFDerivAt y hV_proj
  have hpair : HasFDerivAt (fun x : Euclid3 ↦ (tangentialCoord x, squash δ (verticalCoord x)))
      (projTan3.prod (deriv (squash δ) (verticalCoord y) • projVert3)) y := hT_proj.prodMk hsq
  have hshift := (hasFDerivAt_mollifiedShift hM.le hf_cont hf_lip
    (tangentialCoord y, squash δ (verticalCoord y))).comp y hpair
  have hfirst : HasFDerivAt (fun x : Euclid3 ↦ tangentialCoord x +
      mollifiedShift (negGrad2 φ) (tangentialCoord x) (squash δ (verticalCoord x)))
      ((ContinuousLinearMap.id ℝ Eucl2D +
        mollifiedShiftDerivY (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))).comp
          projTan3 +
        (deriv (squash δ) (verticalCoord y) • projVert3).smulRight
          (mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))))
      y := by
    refine (hT_proj.add hshift).congr_fderiv ?_
    ext v
    simp [add_assoc]
  have hphi : HasFDerivAt (fun x : Euclid3 ↦ φ (tangentialCoord x))
      ((fderiv ℝ φ (tangentialCoord y)).comp projTan3) y :=
    ((hφ_cd.differentiable one_ne_zero _).hasFDerivAt).comp y hT_proj
  have hsecond := hphi.add hV_proj
  exact splitJoin3.hasFDerivAt.comp y (hfirst.prodMk hsecond)

public lemma inner_fderiv_orthoFlattenMap_cols_at_zero {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {δ : ℝ} (hδ : 0 < δ) {y : Euclid3} (hy : verticalCoord y = 0) (i : Fin 2) :
    ⟪fderiv ℝ (orthoFlattenMap φ δ) y (EuclideanSpace.single ⟨i.1, by omega⟩ 1),
      fderiv ℝ (orthoFlattenMap φ δ) y (EuclideanSpace.single 2 1)⟫_ℝ = 0 := by
  rw [(hasFDerivAt_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ y).fderiv,
    orthoFlattenFDeriv_at_zero φ hδ hy, orthoFlattenFDeriv_at_zero φ hδ hy]
  have he_t : tangentialCoord (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single i 1 := by
    ext j; fin_cases i <;> fin_cases j <;> simp
  have he_v : verticalCoord (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin 3) (1 : ℝ)) = 0 := by
    fin_cases i <;> simp
  have he2_t : tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    ext j; fin_cases j <;> simp
  have he2_v : verticalCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 1 := by
    simp
  rw [he_t, he_v, he2_t, he2_v, zero_smul, add_zero, zero_add, one_smul, map_zero, zero_add]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, euclideanSplitJoin_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (0 : ℕ) < 3 - 1 by omega, show (1 : ℕ) < 3 - 1 by omega,
    show ¬((2 : ℕ) < 3 - 1) by omega, ↓reduceDIte, Fin.zero_eta, Fin.mk_one]
  have hdot :
      (negGrad2 φ (tangentialCoord y) 0) * (EuclideanSpace.single i (1 : ℝ) 0) +
      (negGrad2 φ (tangentialCoord y) 1) * (EuclideanSpace.single i (1 : ℝ) 1) =
        ⟪negGrad2 φ (tangentialCoord y), EuclideanSpace.single i 1⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]
    ring
  have hmul :
      (negGrad2 φ (tangentialCoord y)).ofLp 0 * (EuclideanSpace.single i (1 : ℝ)).ofLp 0 +
      (negGrad2 φ (tangentialCoord y)).ofLp 1 * (EuclideanSpace.single i (1 : ℝ)).ofLp 1 =
        -fderiv ℝ φ (tangentialCoord y) (EuclideanSpace.single i 1) := by
    rw [← inner_negGrad2, ← hdot]
  linarith

public lemma norm_fderiv_orthoFlattenMap_le {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Euclid3, ‖fderiv ℝ (orthoFlattenMap φ δ) y‖ ≤ C := by
  obtain ⟨hf_bd, hf_lip, hf_cont⟩ := negGrad2_c11_bounds hφ_bd hφ_lip
  have hc1 := cRho1_nonneg
  have hc2 := cRho2_pos
  refine ⟨2 * ((1 + cRho1 * M * δ + (M + cRho2 * M * δ)) + (M + 1)) + 1, by positivity, fun y ↦ ?_⟩
  rw [(hasFDerivAt_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [orthoFlattenFDeriv_apply]
  have hs : |squash δ (verticalCoord y)| ≤ δ := (abs_squash_lt hδ _).le
  have hY : ‖mollifiedShiftDerivY (negGrad2 φ) (tangentialCoord y)
      (squash δ (verticalCoord y))‖ ≤ cRho1 * M * δ := by
    calc ‖mollifiedShiftDerivY (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))‖
        ≤ cRho1 * M * |squash δ (verticalCoord y)| :=
          norm_mollifiedShiftDerivY_le hM.le hf_cont hf_lip _ _
      _ ≤ cRho1 * M * δ := by gcongr
  have hS : ‖mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y)
      (squash δ (verticalCoord y))‖ ≤ M + cRho2 * M * δ := by
    have hsub := norm_mollifiedShiftDerivS_sub_le hM.le hf_cont hf_lip
      (tangentialCoord y) (squash δ (verticalCoord y))
    have hbd := hf_bd (tangentialCoord y)
    calc ‖mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))‖
        = ‖negGrad2 φ (tangentialCoord y) +
            (mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y)
              (squash δ (verticalCoord y)) - negGrad2 φ (tangentialCoord y))‖ := by abel_nf
      _ ≤ ‖negGrad2 φ (tangentialCoord y)‖ +
            ‖mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y)
              (squash δ (verticalCoord y)) - negGrad2 φ (tangentialCoord y)‖ := norm_add_le _ _
      _ ≤ M + cRho2 * M * |squash δ (verticalCoord y)| := add_le_add hbd hsub
      _ ≤ M + cRho2 * M * δ := by gcongr
  have htv : ‖tangentialCoord v‖ ≤ ‖v‖ := norm_tangentialCoord_le v
  have hvv : |verticalCoord v| ≤ ‖v‖ := by
    simpa [projVert3] using (projVert3.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right norm_projVert3_le (norm_nonneg v))
  have hd_le : |deriv (squash δ) (verticalCoord y)| ≤ 1 := by
    rw [abs_of_pos (deriv_squash_pos hδ _)]; exact deriv_squash_le_one hδ _
  have h1 : ‖tangentialCoord v +
      mollifiedShiftDerivY (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))
        (tangentialCoord v) +
      (deriv (squash δ) (verticalCoord y) * verticalCoord v) •
        mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))‖ ≤
      (1 + cRho1 * M * δ + (M + cRho2 * M * δ)) * ‖v‖ := by
    have ha : ‖mollifiedShiftDerivY (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))
        (tangentialCoord v)‖ ≤ cRho1 * M * δ * ‖v‖ := by
      calc _ ≤ ‖mollifiedShiftDerivY (negGrad2 φ) (tangentialCoord y)
            (squash δ (verticalCoord y))‖ * ‖tangentialCoord v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (cRho1 * M * δ) * ‖v‖ := mul_le_mul hY htv (norm_nonneg _) (by positivity)
    have hb : ‖(deriv (squash δ) (verticalCoord y) * verticalCoord v) •
        mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))‖ ≤
        (M + cRho2 * M * δ) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hdv : |deriv (squash δ) (verticalCoord y)| * |verticalCoord v| ≤ ‖v‖ := by
        calc _ ≤ 1 * ‖v‖ := mul_le_mul hd_le hvv (abs_nonneg _) zero_le_one
          _ = ‖v‖ := one_mul _
      calc (|deriv (squash δ) (verticalCoord y)| * |verticalCoord v|) *
            ‖mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y)
              (squash δ (verticalCoord y))‖
          ≤ ‖v‖ * (M + cRho2 * M * δ) := mul_le_mul hdv hS (norm_nonneg _) (norm_nonneg _)
        _ = (M + cRho2 * M * δ) * ‖v‖ := mul_comm _ _
    calc _ ≤ ‖tangentialCoord v‖ +
          ‖mollifiedShiftDerivY (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))
            (tangentialCoord v)‖ +
          ‖(deriv (squash δ) (verticalCoord y) * verticalCoord v) •
            mollifiedShiftDerivS (negGrad2 φ) (tangentialCoord y) (squash δ (verticalCoord y))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖v‖ + cRho1 * M * δ * ‖v‖ + (M + cRho2 * M * δ) * ‖v‖ := by linarith
      _ = (1 + cRho1 * M * δ + (M + cRho2 * M * δ)) * ‖v‖ := by ring
  have h2 : |fderiv ℝ φ (tangentialCoord y) (tangentialCoord v) + verticalCoord v| ≤
      (M + 1) * ‖v‖ := by
    have hphi : |fderiv ℝ φ (tangentialCoord y) (tangentialCoord v)| ≤ M * ‖v‖ := by
      calc _ ≤ ‖fderiv ℝ φ (tangentialCoord y)‖ * ‖tangentialCoord v‖ :=
            (fderiv ℝ φ _).le_opNorm _
        _ ≤ M * ‖v‖ := mul_le_mul (hφ_bd _) htv (norm_nonneg _) hM.le
    calc |fderiv ℝ φ (tangentialCoord y) (tangentialCoord v) + verticalCoord v|
        ≤ |fderiv ℝ φ (tangentialCoord y) (tangentialCoord v)| + |verticalCoord v| := abs_add_le _ _
      _ ≤ M * ‖v‖ + ‖v‖ := add_le_add hphi hvv
      _ = (M + 1) * ‖v‖ := by ring
  have hjoin : ∀ (a : Eucl2D) (b : ℝ), ‖euclideanSplitJoin (n := 3) a b‖ ≤ ‖a‖ + |b| :=
    fun a b ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
        norm_sq_euclideanSplitJoin (n := 3) (by omega), add_sq, sq_abs]
      nlinarith [norm_nonneg a, abs_nonneg b]
  calc ‖euclideanSplitJoin _ _‖
      ≤ _ := hjoin _ _
    _ ≤ (1 + cRho1 * M * δ + (M + cRho2 * M * δ)) * ‖v‖ + (M + 1) * ‖v‖ := add_le_add h1 h2
    _ ≤ (2 * ((1 + cRho1 * M * δ + (M + cRho2 * M * δ)) + (M + 1)) + 1) * ‖v‖ := by
        have hpos : 0 ≤ 1 + cRho1 * M * δ + (M + cRho2 * M * δ) + (M + 1) := by positivity
        nlinarith [norm_nonneg v]

public lemma lipschitz_fderiv_orthoFlattenMap {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ y₁ y₂ : Euclid3,
      ‖fderiv ℝ (orthoFlattenMap φ δ) y₁ - fderiv ℝ (orthoFlattenMap φ δ) y₂‖ ≤ L * ‖y₁ - y₂‖ := by
  obtain ⟨hf_bd, hf_lip, hf_cont⟩ := negGrad2_c11_bounds hφ_bd hφ_lip
  have hc1 := cRho1_nonneg
  have hc2 := cRho2_pos
  let C_S : ℝ := M + cRho2 * M * δ
  let L : ℝ := 2 * cRho1 * M + 2 * cRho2 * M + (3 / δ) * C_S + M + 1
  refine ⟨L, by positivity, fun y₁ y₂ ↦ ?_⟩
  rw [(hasFDerivAt_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ y₁).fderiv,
    (hasFDerivAt_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ y₂).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, orthoFlattenFDeriv_apply, orthoFlattenFDeriv_apply]
  have hsub_join : ∀ (a₁ a₂ : Eucl2D) (b₁ b₂ : ℝ),
      ‖euclideanSplitJoin (n := 3) a₁ b₁ - euclideanSplitJoin (n := 3) a₂ b₂‖ ≤
        ‖a₁ - a₂‖ + |b₁ - b₂| := by
    intro a₁ a₂ b₁ b₂
    have heq : euclideanSplitJoin (n := 3) a₁ b₁ - euclideanSplitJoin (n := 3) a₂ b₂ =
        euclideanSplitJoin (n := 3) (a₁ - a₂) (b₁ - b₂) := by
      ext i; fin_cases i <;> simp [euclideanSplitJoin_apply]
    rw [heq, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      norm_sq_euclideanSplitJoin (n := 3) (by omega), add_sq, sq_abs]
    nlinarith [norm_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
  have htan_y : ‖tangentialCoord y₁ - tangentialCoord y₂‖ ≤ ‖y₁ - y₂‖ := by
    have hs : tangentialCoord y₁ - tangentialCoord y₂ = projTan3 (y₁ - y₂) := by
      simp [projTan3, map_sub]
    rw [hs]
    simpa [projTan3] using norm_tangentialCoord_le (y₁ - y₂)
  have hvert_y_abs : |verticalCoord y₁ - verticalCoord y₂| ≤ ‖y₁ - y₂‖ := by
    have hs : verticalCoord y₁ - verticalCoord y₂ = projVert3 (y₁ - y₂) := by
      simp [projVert3, map_sub]
    rw [hs]
    simpa [Real.norm_eq_abs, one_mul] using (projVert3.le_opNorm (y₁ - y₂)).trans
      (mul_le_mul_of_nonneg_right norm_projVert3_le (norm_nonneg _))
  let p₁ : Eucl2D × ℝ := (tangentialCoord y₁, squash δ (verticalCoord y₁))
  let p₂ : Eucl2D × ℝ := (tangentialCoord y₂, squash δ (verticalCoord y₂))
  have hp_dist : ‖p₁ - p₂‖ ≤ ‖y₁ - y₂‖ := by
    have h2 : |p₁.2 - p₂.2| ≤ ‖y₁ - y₂‖ := by
      have hslip := (lipschitz_squash hδ).dist_le_mul (verticalCoord y₁) (verticalCoord y₂)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hslip
      exact hslip.trans hvert_y_abs
    change max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ ≤ ‖y₁ - y₂‖
    rw [Real.norm_eq_abs]
    exact max_le htan_y h2
  have hY_diff : ‖mollifiedShiftDerivY (negGrad2 φ) p₁.1 p₁.2 -
      mollifiedShiftDerivY (negGrad2 φ) p₂.1 p₂.2‖ ≤ 2 * cRho1 * M * ‖y₁ - y₂‖ := by
    calc _ ≤ 2 * cRho1 * M * ‖p₁ - p₂‖ := lipschitz_mollifiedShiftDerivY hM.le hf_cont hf_lip p₁ p₂
      _ ≤ 2 * cRho1 * M * ‖y₁ - y₂‖ := by gcongr
  have hS_diff : ‖mollifiedShiftDerivS (negGrad2 φ) p₁.1 p₁.2 -
      mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2‖ ≤ 2 * cRho2 * M * ‖y₁ - y₂‖ := by
    calc _ ≤ 2 * cRho2 * M * ‖p₁ - p₂‖ := lipschitz_mollifiedShiftDerivS hM.le hf_cont hf_lip p₁ p₂
      _ ≤ 2 * cRho2 * M * ‖y₁ - y₂‖ := by gcongr
  have hS₂_bd : ‖mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2‖ ≤ C_S := by
    have hsub := norm_mollifiedShiftDerivS_sub_le hM.le hf_cont hf_lip p₂.1 p₂.2
    have hbd := hf_bd p₂.1
    have hs : |p₂.2| ≤ δ := (abs_squash_lt hδ _).le
    calc ‖mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2‖
        = ‖negGrad2 φ p₂.1 + (mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2 - negGrad2 φ p₂.1)‖ := by
          abel_nf
      _ ≤ ‖negGrad2 φ p₂.1‖ + ‖mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2 - negGrad2 φ p₂.1‖ :=
          norm_add_le _ _
      _ ≤ M + cRho2 * M * |p₂.2| := add_le_add hbd hsub
      _ ≤ C_S := by dsimp only [C_S]; gcongr
  have hdv_diff : |deriv (squash δ) (verticalCoord y₁) - deriv (squash δ) (verticalCoord y₂)| ≤
      (3 / δ) * ‖y₁ - y₂‖ := by
    have hdlip := (lipschitz_deriv_squash hδ).dist_le_mul (verticalCoord y₁) (verticalCoord y₂)
    simp only [Real.dist_eq, NNReal.coe_mk] at hdlip
    exact hdlip.trans (mul_le_mul_of_nonneg_left hvert_y_abs (by positivity))
  have htv : ‖tangentialCoord v‖ ≤ ‖v‖ := norm_tangentialCoord_le v
  have hvv : |verticalCoord v| ≤ ‖v‖ := by
    simpa [projVert3] using (projVert3.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right norm_projVert3_le (norm_nonneg v))
  have htan_sub : ‖(tangentialCoord v +
      mollifiedShiftDerivY (negGrad2 φ) p₁.1 p₁.2 (tangentialCoord v) +
      (deriv (squash δ) (verticalCoord y₁) * verticalCoord v) •
        mollifiedShiftDerivS (negGrad2 φ) p₁.1 p₁.2) -
      (tangentialCoord v +
      mollifiedShiftDerivY (negGrad2 φ) p₂.1 p₂.2 (tangentialCoord v) +
      (deriv (squash δ) (verticalCoord y₂) * verticalCoord v) •
        mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2)‖ ≤
      (2 * cRho1 * M + 2 * cRho2 * M + (3 / δ) * C_S) * ‖y₁ - y₂‖ * ‖v‖ := by
    have hrew : (tangentialCoord v +
        mollifiedShiftDerivY (negGrad2 φ) p₁.1 p₁.2 (tangentialCoord v) +
        (deriv (squash δ) (verticalCoord y₁) * verticalCoord v) •
          mollifiedShiftDerivS (negGrad2 φ) p₁.1 p₁.2) -
        (tangentialCoord v +
        mollifiedShiftDerivY (negGrad2 φ) p₂.1 p₂.2 (tangentialCoord v) +
        (deriv (squash δ) (verticalCoord y₂) * verticalCoord v) •
          mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2) =
        (mollifiedShiftDerivY (negGrad2 φ) p₁.1 p₁.2 -
          mollifiedShiftDerivY (negGrad2 φ) p₂.1 p₂.2) (tangentialCoord v) +
        (deriv (squash δ) (verticalCoord y₁) * verticalCoord v) •
          (mollifiedShiftDerivS (negGrad2 φ) p₁.1 p₁.2 -
            mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2) +
        ((deriv (squash δ) (verticalCoord y₁) - deriv (squash δ) (verticalCoord y₂)) *
          verticalCoord v) • mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2 := by
      simp only [sub_apply, smul_sub, sub_smul, sub_mul]
      abel
    rw [hrew]
    have ha : ‖(mollifiedShiftDerivY (negGrad2 φ) p₁.1 p₁.2 -
        mollifiedShiftDerivY (negGrad2 φ) p₂.1 p₂.2) (tangentialCoord v)‖ ≤
        2 * cRho1 * M * ‖y₁ - y₂‖ * ‖v‖ := by
      calc _ ≤ ‖mollifiedShiftDerivY (negGrad2 φ) p₁.1 p₁.2 -
            mollifiedShiftDerivY (negGrad2 φ) p₂.1 p₂.2‖ * ‖tangentialCoord v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * cRho1 * M * ‖y₁ - y₂‖) * ‖v‖ :=
            mul_le_mul hY_diff htv (norm_nonneg _) (by positivity)
    have hb : ‖(deriv (squash δ) (verticalCoord y₁) * verticalCoord v) •
        (mollifiedShiftDerivS (negGrad2 φ) p₁.1 p₁.2 -
          mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2)‖ ≤ 2 * cRho2 * M * ‖y₁ - y₂‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (deriv_squash_pos hδ _)]
      have hdv : deriv (squash δ) (verticalCoord y₁) * |verticalCoord v| ≤ ‖v‖ := by
        calc _ ≤ 1 * ‖v‖ := mul_le_mul (deriv_squash_le_one hδ _) hvv (abs_nonneg _) zero_le_one
          _ = ‖v‖ := one_mul _
      calc _ ≤ ‖v‖ * (2 * cRho2 * M * ‖y₁ - y₂‖) :=
            mul_le_mul hdv hS_diff (norm_nonneg _) (norm_nonneg _)
        _ = 2 * cRho2 * M * ‖y₁ - y₂‖ * ‖v‖ := by ring
    have hc : ‖((deriv (squash δ) (verticalCoord y₁) - deriv (squash δ) (verticalCoord y₂)) *
        verticalCoord v) • mollifiedShiftDerivS (negGrad2 φ) p₂.1 p₂.2‖ ≤
        (3 / δ) * C_S * ‖y₁ - y₂‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 := mul_le_mul hdv_diff hvv (abs_nonneg _) (by positivity)
      calc _ ≤ ((3 / δ) * ‖y₁ - y₂‖ * ‖v‖) * C_S :=
            mul_le_mul h1 hS₂_bd (norm_nonneg _) (by positivity)
        _ = (3 / δ) * C_S * ‖y₁ - y₂‖ * ‖v‖ := by ring
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * cRho1 * M * ‖y₁ - y₂‖ * ‖v‖ + 2 * cRho2 * M * ‖y₁ - y₂‖ * ‖v‖ +
          (3 / δ) * C_S * ‖y₁ - y₂‖ * ‖v‖ := by linarith
      _ = (2 * cRho1 * M + 2 * cRho2 * M + (3 / δ) * C_S) * ‖y₁ - y₂‖ * ‖v‖ := by ring
  have hvert_sub : |(fderiv ℝ φ (tangentialCoord y₁) (tangentialCoord v) + verticalCoord v) -
      (fderiv ℝ φ (tangentialCoord y₂) (tangentialCoord v) + verticalCoord v)| ≤
      M * ‖y₁ - y₂‖ * ‖v‖ := by
    rw [show (fderiv ℝ φ (tangentialCoord y₁) (tangentialCoord v) + verticalCoord v) -
        (fderiv ℝ φ (tangentialCoord y₂) (tangentialCoord v) + verticalCoord v) =
        (fderiv ℝ φ (tangentialCoord y₁) - fderiv ℝ φ (tangentialCoord y₂))
          (tangentialCoord v) by simp]
    calc |(fderiv ℝ φ (tangentialCoord y₁) - fderiv ℝ φ (tangentialCoord y₂)) (tangentialCoord v)|
        ≤ ‖fderiv ℝ φ (tangentialCoord y₁) - fderiv ℝ φ (tangentialCoord y₂)‖ *
          ‖tangentialCoord v‖ := by
          simpa [Real.norm_eq_abs] using
            (fderiv ℝ φ (tangentialCoord y₁) - fderiv ℝ φ (tangentialCoord y₂)).le_opNorm
              (tangentialCoord v)
      _ ≤ (M * ‖tangentialCoord y₁ - tangentialCoord y₂‖) * ‖v‖ :=
          mul_le_mul (hφ_lip _ _) htv (norm_nonneg _) (by positivity)
      _ ≤ (M * ‖y₁ - y₂‖) * ‖v‖ := by gcongr
  calc _ ≤ _ := hsub_join _ _ _ _
    _ ≤ (2 * cRho1 * M + 2 * cRho2 * M + (3 / δ) * C_S) * ‖y₁ - y₂‖ * ‖v‖ +
        M * ‖y₁ - y₂‖ * ‖v‖ := add_le_add htan_sub hvert_sub
    _ ≤ L * ‖y₁ - y₂‖ * ‖v‖ := by
        dsimp only [L]
        nlinarith [norm_nonneg (y₁ - y₂), norm_nonneg v]

public lemma contDiff_orthoFlattenMap {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (orthoFlattenMap φ δ) := by
  obtain ⟨L, hL, hlip⟩ := lipschitz_fderiv_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ y).differentiableAt, ?_⟩
  let KL : ℝ≥0 := NNReal.mk L hL.le
  exact (LipschitzWith.of_dist_le_mul (K := KL) fun a b ↦ by
    simpa [dist_eq_norm, KL, NNReal.coe_mk] using hlip a b).continuous

end OrthogonalFlatteningDefs

section GlobalInverseAndEpigraph

/-- The $2 \times 2$ Schur complement $S(y', t) = I_2 + D_{y'} F + s_\delta'(t) \partial_s F
\otimes (-\nabla\varphi(y'))$. -/
private def orthoFlattenSchur (φ : Eucl2D → ℝ) (δ : ℝ) (y' : Eucl2D) (t : ℝ) :
    Eucl2D →L[ℝ] Eucl2D :=
  ContinuousLinearMap.id ℝ Eucl2D +
    mollifiedShiftDerivY (negGrad2 φ) y' (squash δ t) +
    ((-deriv (squash δ) t) • fderiv ℝ φ y').smulRight
      (mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t))

private lemma orthoFlattenSchur_apply (φ : Eucl2D → ℝ) (δ : ℝ) (y' : Eucl2D) (t : ℝ)
    (v : Eucl2D) :
    orthoFlattenSchur φ δ y' t v =
      v + mollifiedShiftDerivY (negGrad2 φ) y' (squash δ t) v +
        (deriv (squash δ) t * ⟪negGrad2 φ y', v⟫_ℝ) •
          mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) := by
  simp only [orthoFlattenSchur, add_apply, ContinuousLinearMap.coe_id',
    ContinuousLinearMap.smulRight_apply, smul_apply,
    id_eq, smul_eq_mul, inner_negGrad2]
  congr 1
  ring_nf

private lemma inner_orthoFlattenSchur_ge {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    (y' : Eucl2D) (t : ℝ) (v : Eucl2D) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪orthoFlattenSchur φ (orthoFlattenDelta M) y' t v, v⟫_ℝ := by
  obtain ⟨hf_bd, hf_lip, hf_cont⟩ := negGrad2_c11_bounds hφ_bd hφ_lip
  have hc1 := cRho1_nonneg
  have hc2 := cRho2_pos
  let δ := orthoFlattenDelta M
  have hδ : 0 < δ := orthoFlattenDelta_pos hM
  have hs : |squash δ t| ≤ δ := (abs_squash_lt hδ t).le
  have hY : ‖mollifiedShiftDerivY (negGrad2 φ) y' (squash δ t)‖ ≤ cRho1 * M * δ :=
    (norm_mollifiedShiftDerivY_le hM.le hf_cont hf_lip y' (squash δ t)).trans
      (mul_le_mul_of_nonneg_left hs (mul_nonneg hc1 hM.le))
  have hS : ‖mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) - negGrad2 φ y'‖ ≤
      cRho2 * M * δ :=
    (norm_mollifiedShiftDerivS_sub_le hM.le hf_cont hf_lip y' (squash δ t)).trans
      (mul_le_mul_of_nonneg_left hs (mul_nonneg hc2.le hM.le))
  have hsplit : mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) =
      negGrad2 φ y' + (mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) - negGrad2 φ y') := by
    abel
  rw [orthoFlattenSchur_apply, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
    inner_smul_left]
  simp only [conj_trivial]
  rw [hsplit, inner_add_left]
  have hpos_term : 0 ≤ deriv (squash δ) t * ⟪negGrad2 φ y', v⟫_ℝ * ⟪negGrad2 φ y', v⟫_ℝ := by
    have hd := (deriv_squash_pos hδ t).le
    have hsq : 0 ≤ ⟪negGrad2 φ y', v⟫_ℝ * ⟪negGrad2 φ y', v⟫_ℝ := mul_self_nonneg _
    nlinarith
  have hterm1 : |⟪mollifiedShiftDerivY (negGrad2 φ) y' (squash δ t) v, v⟫_ℝ| ≤
      cRho1 * M * δ * ‖v‖ ^ 2 := by
    calc _ ≤ ‖mollifiedShiftDerivY (negGrad2 φ) y' (squash δ t) v‖ * ‖v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖mollifiedShiftDerivY (negGrad2 φ) y' (squash δ t)‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (cRho1 * M * δ * ‖v‖) * ‖v‖ := by gcongr
      _ = cRho1 * M * δ * ‖v‖ ^ 2 := by ring
  have hterm2 : |deriv (squash δ) t * ⟪negGrad2 φ y', v⟫_ℝ *
      ⟪mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) - negGrad2 φ y', v⟫_ℝ| ≤
      cRho2 * M ^ 2 * δ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (deriv_squash_pos hδ t)]
    have h1 : |⟪negGrad2 φ y', v⟫_ℝ| ≤ M * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hf_bd y') (norm_nonneg _))
    have h2 : |⟪mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) - negGrad2 φ y', v⟫_ℝ| ≤
        cRho2 * M * δ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    have hd : deriv (squash δ) t ≤ 1 := deriv_squash_le_one hδ t
    have hprod : |⟪negGrad2 φ y', v⟫_ℝ| *
        |⟪mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) - negGrad2 φ y', v⟫_ℝ| ≤
        (M * ‖v‖) * (cRho2 * M * δ * ‖v‖) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    calc deriv (squash δ) t * |⟪negGrad2 φ y', v⟫_ℝ| *
          |⟪mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) - negGrad2 φ y', v⟫_ℝ|
        = deriv (squash δ) t * (|⟪negGrad2 φ y', v⟫_ℝ| *
          |⟪mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) - negGrad2 φ y', v⟫_ℝ|) := by ring
      _ ≤ 1 * ((M * ‖v‖) * (cRho2 * M * δ * ‖v‖)) :=
          mul_le_mul hd hprod (by positivity) zero_le_one
      _ = cRho2 * M ^ 2 * δ * ‖v‖ ^ 2 := by ring
  have hδ_bound : (cRho1 * M + cRho2 * M ^ 2) * δ ≤ 1 / 2 := by
    have hden_pos : 0 < 4 * (M ^ 2 + M ^ 3 + cRho1 * M + cRho2 * M ^ 2) + 2 := by positivity
    dsimp only [δ, orthoFlattenDelta]
    rw [mul_inv_le_iff₀ hden_pos]
    nlinarith
  have hneg1 := neg_le_of_abs_le hterm1
  have hneg2 := neg_le_of_abs_le hterm2
  nlinarith [sq_nonneg ‖v‖]

/-- Elementary $2 \times 2$ determinant lower bound from strong coercivity
$\langle S v, v \rangle \ge \mu \|v\|^2$. -/
private lemma det_two_by_two_of_coercive {a b c d μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ x y : ℝ, μ * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + (b + c) * x * y + d * y ^ 2) :
    μ ^ 2 ≤ a * d - b * c := by
  let p : ℝ := a - μ
  let r : ℝ := d - μ
  let q : ℝ := (b + c) / 2
  let k : ℝ := (b - c) / 2
  have hquad : ∀ x y : ℝ, 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := fun x y ↦ by
    have h := hcoerc x y; dsimp only [p, q, r]; linarith
  have hp : 0 ≤ p := by simpa using hquad 1 0
  have hr : 0 ≤ r := by simpa using hquad 0 1
  have hdisc : 0 ≤ p * r - q ^ 2 := by
    rcases eq_or_lt_of_le hp with hp0 | hp_pos
    · have hq0 : q = 0 := by
        by_contra hq_ne
        have h := hquad (-(r + 1) / (2 * q)) 1
        rw [← hp0, zero_mul, zero_add] at h
        have hcalc : 2 * q * (-(r + 1) / (2 * q)) * 1 + r * 1 ^ 2 = -1 := by field_simp; ring
        linarith
      rw [← hp0, hq0]; norm_num
    · have h := hquad (-q) p
      have hcalc : p * (-q) ^ 2 + 2 * q * (-q) * p + r * p ^ 2 = p * (p * r - q ^ 2) := by ring
      rw [hcalc] at h
      exact nonneg_of_mul_nonneg_right h hp_pos
  have hid : a * d - b * c = (p * r - q ^ 2) + k ^ 2 + μ * (p + r) + μ ^ 2 := by
    dsimp only [p, r, q, k]; ring
  nlinarith [sq_nonneg k]

public theorem det_orthoFlattenJacMatrix_ge {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) (y : Euclid3) :
    (1 / 4 : ℝ) ≤ (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y).det := by
  let δ := orthoFlattenDelta M
  have hδ := orthoFlattenDelta_pos hM
  let J := orthoFlattenJacMatrix φ δ y
  have hJ : ∀ i j : Fin 3, J i j = orthoFlattenFDeriv φ δ y (EuclideanSpace.single j 1) i := by
    intro i j
    dsimp only [J]
    rw [orthoFlattenJacMatrix_apply,
      (hasFDerivAt_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ y).fderiv]
  let S := orthoFlattenSchur φ δ (tangentialCoord y) (verticalCoord y)
  let a : ℝ := S (EuclideanSpace.single 0 1) 0
  let b : ℝ := S (EuclideanSpace.single 1 1) 0
  let c : ℝ := S (EuclideanSpace.single 0 1) 1
  let d : ℝ := S (EuclideanSpace.single 1 1) 1
  have hJ22 : J 2 2 = 1 := by
    rw [hJ, orthoFlattenFDeriv_apply]
    have h0 : tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      ext k; fin_cases k <;> simp
    simp [h0]
  have hJ_col : ∀ (i j : Fin 2),
      J ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - J ⟨i.1, by omega⟩ 2 * J 2 ⟨j.1, by omega⟩ =
        S (EuclideanSpace.single j 1) i := by
    intro i j
    rw [hJ, hJ, hJ]
    simp only [orthoFlattenFDeriv_apply]
    have hj_t : tangentialCoord (EuclideanSpace.single (⟨j.1, by omega⟩ : Fin 3) (1 : ℝ)) =
        EuclideanSpace.single j 1 := by
      ext k; fin_cases j <;> fin_cases k <;> simp
    have hj_v : verticalCoord (EuclideanSpace.single (⟨j.1, by omega⟩ : Fin 3) (1 : ℝ)) = 0 := by
      fin_cases j <;> simp
    have h2_t : tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      ext k; fin_cases k <;> simp
    have h2_v : verticalCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 1 := by
      simp
    rw [hj_t, hj_v, h2_t, h2_v, orthoFlattenSchur_apply, inner_negGrad2]
    simp only [mul_zero, zero_smul, add_zero, zero_add, map_zero, mul_one,
      euclideanSplitJoin_apply, Fin.val_two, show i.1 < 3 - 1 by omega,
      show ¬((2 : ℕ) < 3 - 1) by omega, ↓reduceDIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_eq : J.det = a * d - b * c := by
    rw [Matrix.det_fin_three]
    have h00 : a = J 0 0 - J 0 2 * J 2 0 := (hJ_col 0 0).symm
    have h01 : b = J 0 1 - J 0 2 * J 2 1 := (hJ_col 0 1).symm
    have h10 : c = J 1 0 - J 1 2 * J 2 0 := (hJ_col 1 0).symm
    have h11 : d = J 1 1 - J 1 2 * J 2 1 := (hJ_col 1 1).symm
    rw [h00, h01, h10, h11, hJ22]
    ring
  rw [hdet_eq]
  have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [h14]
  refine det_two_by_two_of_coercive (by norm_num : (0 : ℝ) < 1 / 2) fun x₁ x₂ ↦ ?_
  let v : Eucl2D := x₁ • EuclideanSpace.single 0 1 + x₂ • EuclideanSpace.single 1 1
  have hv_sq : ‖v‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [v]
  have hv_in : ⟪S v, v⟫_ℝ = a * x₁ ^ 2 + (b + c) * x₁ * x₂ + d * x₂ ^ 2 := by
    have hSv : S v = x₁ • S (EuclideanSpace.single 0 1) + x₂ • S (EuclideanSpace.single 1 1) := by
      simp [v, map_add, map_smul]
    rw [hSv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    dsimp only [a, b, c, d]
    ring
  rw [← hv_sq, ← hv_in]
  exact inner_orthoFlattenSchur_ge hM hφ_bd hφ_lip (tangentialCoord y) (verticalCoord y) v

/-- Slice map $G_{x_2}(y') = y' + F_{-\nabla\varphi}(y', s_\delta(x_2 - \varphi(y')))$. -/
private def sliceMap (φ : Eucl2D → ℝ) (δ x₂ : ℝ) (y' : Eucl2D) : Eucl2D :=
  y' + mollifiedShift (negGrad2 φ) y' (squash δ (x₂ - φ y'))

private lemma hasFDerivAt_sliceMap {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {δ : ℝ} (hδ : 0 < δ) (x₂ : ℝ) (y' : Eucl2D) :
    HasFDerivAt (sliceMap φ δ x₂) (orthoFlattenSchur φ δ y' (x₂ - φ y')) y' := by
  obtain ⟨_, hf_lip, hf_cont⟩ := negGrad2_c11_bounds hφ_bd hφ_lip
  have hphi : HasFDerivAt (fun z : Eucl2D ↦ x₂ - φ z) (-fderiv ℝ φ y') y' :=
    ((hasFDerivAt_const x₂ y').sub ((hφ_cd.differentiable one_ne_zero y').hasFDerivAt)).congr_fderiv
      (by simp)
  have hsq : HasFDerivAt (fun z : Eucl2D ↦ squash δ (x₂ - φ z))
      (deriv (squash δ) (x₂ - φ y') • (-fderiv ℝ φ y')) y' := by
    rw [deriv_squash_eq hδ]
    exact (hasDerivAt_squash hδ (x₂ - φ y')).comp_hasFDerivAt y' hphi
  have hpair := (hasFDerivAt_id y').prodMk hsq
  have hshift := (hasFDerivAt_mollifiedShift hM.le hf_cont hf_lip
    (y', squash δ (x₂ - φ y'))).comp y' hpair
  refine ((hasFDerivAt_id y').add hshift).congr_fderiv ?_
  ext v
  simp [orthoFlattenSchur, add_assoc]

private lemma sliceMap_strongly_monotone {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    (x₂ : ℝ) (a b : Eucl2D) :
    (1 / 2 : ℝ) * ‖a - b‖ ^ 2 ≤
      ⟪sliceMap φ (orthoFlattenDelta M) x₂ a - sliceMap φ (orthoFlattenDelta M) x₂ b, a - b⟫_ℝ := by
  let δ := orthoFlattenDelta M
  have hδ := orthoFlattenDelta_pos hM
  let d : Eucl2D := a - b
  let h : ℝ → ℝ := fun τ ↦ ⟪d, sliceMap φ δ x₂ (b + τ • d)⟫_ℝ
  have hdiff : ∀ τ : ℝ, HasDerivAt h
      ⟪d, orthoFlattenSchur φ δ (b + τ • d) (x₂ - φ (b + τ • d)) d⟫_ℝ τ := by
    intro τ
    have hline : HasDerivAt (fun s : ℝ ↦ b + s • d) d τ := by
      simpa using ((hasDerivAt_id τ).smul_const d).const_add b
    have hcomp :=
      (hasFDerivAt_sliceMap hM hφ_cd hφ_bd hφ_lip hδ x₂ (b + τ • d)).comp_hasDerivAt τ hline
    exact (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt τ hcomp
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope h zero_lt_one
    (fun τ _ ↦ (hdiff τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hdiff τ).differentiableAt.differentiableWithinAt)
  rw [(hdiff c).deriv, sub_zero, div_one] at hc
  have h1 : h 1 - h 0 = ⟪sliceMap φ δ x₂ a - sliceMap φ δ x₂ b, a - b⟫_ℝ := by
    dsimp only [h, d]
    rw [one_smul, add_sub_cancel, zero_smul, add_zero, ← inner_sub_right, real_inner_comm]
  rw [← h1, ← hc, real_inner_comm]
  exact inner_orthoFlattenSchur_ge hM hφ_bd hφ_lip (b + c • d) (x₂ - φ (b + c • d)) d

private lemma norm_sliceMap_sub_le {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ L_G : ℝ, 1 ≤ L_G ∧ ∀ x₂ a b,
      ‖sliceMap φ (orthoFlattenDelta M) x₂ a - sliceMap φ (orthoFlattenDelta M) x₂ b‖ ≤
        L_G * ‖a - b‖ := by
  obtain ⟨hf_bd, hf_lip, hf_cont⟩ := negGrad2_c11_bounds hφ_bd hφ_lip
  have hc1 := cRho1_nonneg
  have hc2 := cRho2_pos
  let δ := orthoFlattenDelta M
  have hδ := orthoFlattenDelta_pos hM
  let L_G : ℝ := 1 + cRho1 * M * δ + M * (M + cRho2 * M * δ)
  have hLG_nn : 0 ≤ cRho1 * M * δ + M * (M + cRho2 * M * δ) := by positivity
  refine ⟨L_G, by dsimp only [L_G]; linarith, fun x₂ a b ↦ ?_⟩
  have hbd : ∀ y' : Eucl2D, ‖fderiv ℝ (sliceMap φ δ x₂) y'‖ ≤ L_G := fun y' ↦ by
    rw [(hasFDerivAt_sliceMap hM hφ_cd hφ_bd hφ_lip hδ x₂ y').fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [orthoFlattenSchur_apply]
    have hs : |squash δ (x₂ - φ y')| ≤ δ := (abs_squash_lt hδ _).le
    have hY : ‖mollifiedShiftDerivY (negGrad2 φ) y' (squash δ (x₂ - φ y')) v‖ ≤
        cRho1 * M * δ * ‖v‖ := by
      have h1 := norm_mollifiedShiftDerivY_le hM.le hf_cont hf_lip y' (squash δ (x₂ - φ y'))
      calc _ ≤ ‖mollifiedShiftDerivY (negGrad2 φ) y' (squash δ (x₂ - φ y'))‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (cRho1 * M * |squash δ (x₂ - φ y')|) * ‖v‖ := by gcongr
        _ ≤ (cRho1 * M * δ) * ‖v‖ := by gcongr
    have hS : ‖mollifiedShiftDerivS (negGrad2 φ) y' (squash δ (x₂ - φ y'))‖ ≤
        M + cRho2 * M * δ := by
      have hsub := norm_mollifiedShiftDerivS_sub_le hM.le hf_cont hf_lip y' (squash δ (x₂ - φ y'))
      calc ‖mollifiedShiftDerivS (negGrad2 φ) y' (squash δ (x₂ - φ y'))‖
          = ‖negGrad2 φ y' + (mollifiedShiftDerivS (negGrad2 φ) y' (squash δ (x₂ - φ y')) -
              negGrad2 φ y')‖ := by abel_nf
        _ ≤ ‖negGrad2 φ y'‖ +
            ‖mollifiedShiftDerivS (negGrad2 φ) y' (squash δ (x₂ - φ y')) - negGrad2 φ y'‖ :=
            norm_add_le _ _
        _ ≤ M + cRho2 * M * |squash δ (x₂ - φ y')| := add_le_add (hf_bd y') hsub
        _ ≤ M + cRho2 * M * δ := by gcongr
    have h3 : ‖(deriv (squash δ) (x₂ - φ y') * ⟪negGrad2 φ y', v⟫_ℝ) •
        mollifiedShiftDerivS (negGrad2 φ) y' (squash δ (x₂ - φ y'))‖ ≤
        M * (M + cRho2 * M * δ) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (deriv_squash_pos hδ _)]
      have h1 : deriv (squash δ) (x₂ - φ y') * |⟪negGrad2 φ y', v⟫_ℝ| ≤ M * ‖v‖ := by
        calc _ ≤ 1 * (‖negGrad2 φ y'‖ * ‖v‖) :=
              mul_le_mul (deriv_squash_le_one hδ _) (abs_real_inner_le_norm _ _)
                (abs_nonneg _) zero_le_one
          _ ≤ M * ‖v‖ := by rw [one_mul]; gcongr; exact hf_bd y'
      calc _ ≤ (M * ‖v‖) * (M + cRho2 * M * δ) := mul_le_mul h1 hS (norm_nonneg _) (by positivity)
        _ = M * (M + cRho2 * M * δ) * ‖v‖ := by ring
    calc _ ≤ ‖v‖ + ‖mollifiedShiftDerivY (negGrad2 φ) y' (squash δ (x₂ - φ y')) v‖ +
          ‖(deriv (squash δ) (x₂ - φ y') * ⟪negGrad2 φ y', v⟫_ℝ) •
            mollifiedShiftDerivS (negGrad2 φ) y' (squash δ (x₂ - φ y'))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖v‖ + cRho1 * M * δ * ‖v‖ + M * (M + cRho2 * M * δ) * ‖v‖ := by linarith
      _ = L_G * ‖v‖ := by dsimp only [L_G]; ring
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_sliceMap hM hφ_cd hφ_bd hφ_lip hδ x₂ z).differentiableAt)
    (fun z _ ↦ hbd z) convex_univ (mem_univ b) (mem_univ a)

private lemma sliceMap_bijective {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) (x₂ : ℝ) :
    Function.Bijective (sliceMap φ (orthoFlattenDelta M) x₂) := by
  obtain ⟨L_G, hLG1, hLG⟩ := norm_sliceMap_sub_le hM hφ_cd hφ_bd hφ_lip
  let δ := orthoFlattenDelta M
  refine ⟨fun a b hab ↦ ?_, fun x' ↦ ?_⟩
  · have hmono := sliceMap_strongly_monotone hM hφ_cd hφ_bd hφ_lip x₂ a b
    rw [hab, sub_self, inner_zero_left] at hmono
    have h0 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · let α : ℝ := (2 * L_G ^ 2)⁻¹
    have hα_pos : 0 < α := by positivity
    let T : Eucl2D → Eucl2D := fun y' ↦ y' - α • (sliceMap φ δ x₂ y' - x')
    have hrad_nn : 0 ≤ 1 - (4 * L_G ^ 2)⁻¹ := by
      have h4 : 4 ≤ 4 * L_G ^ 2 := by nlinarith
      have hinv : (4 * L_G ^ 2)⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      linarith
    let K_val : ℝ := Real.sqrt (1 - (4 * L_G ^ 2)⁻¹)
    let K_nn : ℝ≥0 := ⟨K_val, Real.sqrt_nonneg _⟩
    have hK_lt : K_nn < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_one]
      change K_val < 1
      have hsub_lt : 1 - (4 * L_G ^ 2)⁻¹ < 1 := by
        linarith [show (0 : ℝ) < (4 * L_G ^ 2)⁻¹ by positivity]
      calc K_val < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_nn hsub_lt
        _ = 1 := Real.sqrt_one
    have hcontract : ContractingWith K_nn T := by
      refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
      simp only [dist_eq_norm]
      change ‖T a - T b‖ ≤ K_val * ‖a - b‖
      have hrew : T a - T b = (a - b) - α • (sliceMap φ δ x₂ a - sliceMap φ δ x₂ b) := by
        dsimp only [T]
        rw [smul_sub, smul_sub, smul_sub]
        abel
      have hK_nn0 : 0 ≤ K_val := Real.sqrt_nonneg _
      rw [hrew, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK_nn0 (norm_nonneg _)),
        mul_pow, Real.sq_sqrt hrad_nn, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        abs_of_pos hα_pos, mul_pow, inner_smul_right, real_inner_comm]
      have hmono := sliceMap_strongly_monotone hM hφ_cd hφ_bd hφ_lip x₂ a b
      have hlip := hLG x₂ a b
      have hlip_sq : ‖sliceMap φ δ x₂ a - sliceMap φ δ x₂ b‖ ^ 2 ≤ L_G ^ 2 * ‖a - b‖ ^ 2 := by
        have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hlip
        rwa [mul_pow] at this
      have hα_calc : 1 - α + α ^ 2 * L_G ^ 2 = 1 - (4 * L_G ^ 2)⁻¹ := by
        dsimp only [α]; field_simp; ring
      nlinarith
    obtain ⟨y', hy', _, _⟩ := hcontract.exists_fixedPoint (0 : Eucl2D) (by simp)
    refine ⟨y', ?_⟩
    have hfix : y' - α • (sliceMap φ δ x₂ y' - x') = y' := hy'
    have hsm : α • (sliceMap φ δ x₂ y' - x') = 0 := by
      have := sub_eq_zero.mpr hfix
      rwa [sub_sub_cancel_left, neg_eq_zero] at this
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_left hα_pos.ne')

private lemma orthoFlattenMap_epigraph_iff {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) (y : Euclid3) :
    0 < verticalCoord y ↔
      φ (tangentialCoord (orthoFlattenMap φ (orthoFlattenDelta M) y)) <
        verticalCoord (orthoFlattenMap φ (orthoFlattenDelta M) y) := by
  obtain ⟨hf_bd, hf_lip, hf_cont⟩ := negGrad2_c11_bounds hφ_bd hφ_lip
  have hc1 := cRho1_nonneg
  have hc2 := cRho2_pos
  let δ := orthoFlattenDelta M
  have hδ := orthoFlattenDelta_pos hM
  let y' : Eucl2D := tangentialCoord y
  let t : ℝ := verticalCoord y
  let s : ℝ := squash δ t
  let h : Eucl2D := mollifiedShift (negGrad2 φ) y' s
  have htan : tangentialCoord (orthoFlattenMap φ δ y) = y' + h := by
    rw [orthoFlattenMap, tangentialCoord_euclideanSplitJoin]
  have hvert : verticalCoord (orthoFlattenMap φ δ y) = φ y' + t :=
    verticalCoord_orthoFlattenMap φ δ y
  rw [htan, hvert]
  have hh_bd : ‖h‖ ≤ M * |s| := norm_mollifiedShift_le hf_bd y' s
  have herr1 : ‖h - s • negGrad2 φ y'‖ ≤ M * s ^ 2 :=
    norm_mollifiedShift_sub_smul_le hM.le hf_cont hf_lip y' s
  have htaylor : |φ (y' + h) - φ y' - fderiv ℝ φ y' h| ≤ M * ‖h‖ ^ 2 := by
    let g : ℝ → ℝ := fun τ ↦ φ (y' + τ • h) - τ * fderiv ℝ φ y' h
    have hg_diff : ∀ τ : ℝ, HasDerivAt g ((fderiv ℝ φ (y' + τ • h) - fderiv ℝ φ y') h) τ := by
      intro τ
      have hline : HasDerivAt (fun r : ℝ ↦ y' + r • h) h τ := by
        simpa using ((hasDerivAt_id τ).smul_const h).const_add y'
      have h1 := ((hφ_cd.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt τ hline
      have h2 := (hasDerivAt_id τ).mul_const (fderiv ℝ φ y' h)
      refine (h1.sub h2).congr_deriv ?_
      simp
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g zero_lt_one
      (fun τ _ ↦ (hg_diff τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hg_diff τ).differentiableAt.differentiableWithinAt)
    rw [(hg_diff c).deriv, sub_zero, div_one] at hslope
    have hg10 : g 1 - g 0 = φ (y' + h) - φ y' - fderiv ℝ φ y' h := by simp [g]; ring
    rw [← hg10, ← hslope]
    have hc1' : |c| ≤ 1 := by rw [abs_of_pos hc.1]; exact hc.2.le
    calc |(fderiv ℝ φ (y' + c • h) - fderiv ℝ φ y') h|
        ≤ ‖fderiv ℝ φ (y' + c • h) - fderiv ℝ φ y'‖ * ‖h‖ := by
          simpa [Real.norm_eq_abs] using (fderiv ℝ φ (y' + c • h) - fderiv ℝ φ y').le_opNorm h
      _ ≤ (M * ‖(y' + c • h) - y'‖) * ‖h‖ := mul_le_mul_of_nonneg_right (hφ_lip _ _) (norm_nonneg _)
      _ = M * (|c| * ‖h‖) * ‖h‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ M * (1 * ‖h‖) * ‖h‖ := by gcongr
      _ = M * ‖h‖ ^ 2 := by ring
  have hinner_err : |⟪negGrad2 φ y', h - s • negGrad2 φ y'⟫_ℝ| ≤ M ^ 2 * s ^ 2 := by
    calc _ ≤ ‖negGrad2 φ y'‖ * ‖h - s • negGrad2 φ y'‖ := abs_real_inner_le_norm _ _
      _ ≤ M * (M * s ^ 2) := mul_le_mul (hf_bd y') herr1 (norm_nonneg _) hM.le
      _ = M ^ 2 * s ^ 2 := by ring
  have hsq_le : s ^ 2 ≤ δ * |t| := by
    have h1 : |s| ≤ δ := (abs_squash_lt hδ t).le
    have h2 : |s| ≤ |t| := abs_squash_le_abs δ t
    rw [← sq_abs]
    calc |s| ^ 2 = |s| * |s| := sq _
      _ ≤ δ * |t| := mul_le_mul h1 h2 (abs_nonneg _) hδ.le
  have hh_sq_le : ‖h‖ ^ 2 ≤ M ^ 2 * δ * |t| := by
    have h1 : ‖h‖ ^ 2 ≤ (M * |s|) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hh_bd
    rw [mul_pow, sq_abs] at h1
    calc ‖h‖ ^ 2 ≤ M ^ 2 * s ^ 2 := h1
      _ ≤ M ^ 2 * (δ * |t|) := by gcongr
      _ = M ^ 2 * δ * |t| := by ring
  have hcoef : (M ^ 2 + M ^ 3) * δ ≤ 1 / 2 := by
    have hden_pos : 0 < 4 * (M ^ 2 + M ^ 3 + cRho1 * M + cRho2 * M ^ 2) + 2 := by positivity
    dsimp only [δ, orthoFlattenDelta]
    rw [mul_inv_le_iff₀ hden_pos]
    nlinarith
  have hkey : (φ y' + t) - φ (y' + h) =
      t + s * ‖negGrad2 φ y'‖ ^ 2 + ⟪negGrad2 φ y', h - s • negGrad2 φ y'⟫_ℝ -
        (φ (y' + h) - φ y' - fderiv ℝ φ y' h) := by
    have hD : -fderiv ℝ φ y' h = s * ‖negGrad2 φ y'‖ ^ 2 +
        ⟪negGrad2 φ y', h - s • negGrad2 φ y'⟫_ℝ := by
      rw [← inner_negGrad2, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    linarith
  have herr_tot : |⟪negGrad2 φ y', h - s • negGrad2 φ y'⟫_ℝ -
      (φ (y' + h) - φ y' - fderiv ℝ φ y' h)| ≤ (1 / 2) * |t| := by
    calc _ ≤ |⟪negGrad2 φ y', h - s • negGrad2 φ y'⟫_ℝ| + |φ (y' + h) - φ y' - fderiv ℝ φ y' h| :=
          abs_sub _ _
      _ ≤ M ^ 2 * s ^ 2 + M * ‖h‖ ^ 2 := add_le_add hinner_err htaylor
      _ ≤ M ^ 2 * (δ * |t|) + M * (M ^ 2 * δ * |t|) := by gcongr
      _ = ((M ^ 2 + M ^ 3) * δ) * |t| := by ring
      _ ≤ (1 / 2) * |t| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg t)
  have ⟨hlb, hub⟩ := abs_le.mp herr_tot
  constructor
  · intro ht
    have hs_pos : 0 < s := squash_pos_of_pos ht
    rw [abs_of_pos ht] at hlb
    have hnn : 0 ≤ s * ‖negGrad2 φ y'‖ ^ 2 := mul_nonneg hs_pos.le (sq_nonneg _)
    linarith
  · intro hlt
    by_contra hnot
    push Not at hnot
    have hs_nonpos : s ≤ 0 := by
      rcases eq_or_lt_of_le hnot with ht0 | ht_neg
      · dsimp only [s, t]; rw [ht0, squash_zero]
      · exact (squash_neg_of_neg ht_neg).le
    rw [abs_of_nonpos hnot] at hub
    have hnp : s * ‖negGrad2 φ y'‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs_nonpos (sq_nonneg _)
    linarith

public theorem exists_orthoFlattenInv {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ Θ : Euclid3 → Euclid3,
      (∀ y, Θ (orthoFlattenMap φ (orthoFlattenDelta M) y) = y) ∧
      (∀ x, orthoFlattenMap φ (orthoFlattenDelta M) (Θ x) = x) ∧
      ContDiff ℝ 1 Θ ∧
      (∃ C_inv : ℝ, 0 < C_inv ∧ ∀ x, ‖fderiv ℝ Θ x‖ ≤ C_inv) ∧
      (∃ L_inv : ℝ, 0 < L_inv ∧ ∀ x₁ x₂, ‖fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂‖ ≤ L_inv * ‖x₁ - x₂‖) ∧
      (∀ x, (fderiv ℝ (orthoFlattenMap φ (orthoFlattenDelta M)) (Θ x)).comp (fderiv ℝ Θ x) =
        ContinuousLinearMap.id ℝ Euclid3) ∧
      (∀ y, (fderiv ℝ Θ (orthoFlattenMap φ (orthoFlattenDelta M) y)).comp
        (fderiv ℝ (orthoFlattenMap φ (orthoFlattenDelta M)) y) =
        ContinuousLinearMap.id ℝ Euclid3) ∧
      orthoFlattenMap φ (orthoFlattenDelta M) '' euclideanUpperHalfSpace 3 =
        {x : Euclid3 | φ (tangentialCoord x) < verticalCoord x} := by
  obtain ⟨hf_bd, hf_lip, hf_cont⟩ := negGrad2_c11_bounds hφ_bd hφ_lip
  have hc2 := cRho2_pos
  let δ := orthoFlattenDelta M
  have hδ := orthoFlattenDelta_pos hM
  let Ψ := orthoFlattenMap φ δ
  have hbij : Function.Bijective Ψ := by
    refine ⟨fun y₁ y₂ hy ↦ ?_, fun x ↦ ?_⟩
    · have h2 : φ (tangentialCoord y₁) + verticalCoord y₁ =
          φ (tangentialCoord y₂) + verticalCoord y₂ := by
        have := congrArg verticalCoord hy
        dsimp only [Ψ] at this
        rwa [verticalCoord_orthoFlattenMap, verticalCoord_orthoFlattenMap] at this
      let x₂ := φ (tangentialCoord y₁) + verticalCoord y₁
      have ht1 : verticalCoord y₁ = x₂ - φ (tangentialCoord y₁) := by dsimp only [x₂]; ring
      have ht2 : verticalCoord y₂ = x₂ - φ (tangentialCoord y₂) := by dsimp only [x₂]; linarith
      have h1 : sliceMap φ δ x₂ (tangentialCoord y₁) = sliceMap φ δ x₂ (tangentialCoord y₂) := by
        have := congrArg tangentialCoord hy
        dsimp only [Ψ] at this
        rw [tangentialCoord_orthoFlattenMap, tangentialCoord_orthoFlattenMap, ht1, ht2] at this
        exact this
      have htan := (sliceMap_bijective hM hφ_cd hφ_bd hφ_lip x₂).1 h1
      have hvert : verticalCoord y₁ = verticalCoord y₂ := by rw [ht1, ht2, htan]
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord y₁,
        ← euclideanSplitJoin_tangentialCoord_verticalCoord y₂, htan, hvert]
    · obtain ⟨y', hy'⟩ := (sliceMap_bijective hM hφ_cd hφ_bd hφ_lip (verticalCoord x)).2
        (tangentialCoord x)
      refine ⟨euclideanSplitJoin y' (verticalCoord x - φ y'), ?_⟩
      ext i
      simp only [Ψ, orthoFlattenMap, tangentialCoord_euclideanSplitJoin,
        verticalCoord_euclideanSplitJoin (by omega : 0 < 3), euclideanSplitJoin_apply]
      split_ifs with hi
      · have := congrArg (fun u : Eucl2D ↦ u ⟨i.1, hi⟩) hy'
        simpa [sliceMap, tangentialCoord_apply] using this
      · have hi2 : i = 2 := by fin_cases i <;> simp_all
        rw [hi2]; simp
  let eΨ := Equiv.ofBijective Ψ hbij
  let Θ : Euclid3 → Euclid3 := eΨ.symm
  have hleft : ∀ y, Θ (Ψ y) = y := eΨ.symm_apply_apply
  have hright : ∀ x, Ψ (Θ x) = x := eΨ.apply_symm_apply
  let C_S : ℝ := M + cRho2 * M * δ
  have hCS_pos : 0 < C_S := by positivity
  have hshift_s_lip : ∀ y' t₁ t₂,
      ‖mollifiedShift (negGrad2 φ) y' (squash δ t₁) -
        mollifiedShift (negGrad2 φ) y' (squash δ t₂)‖ ≤ C_S * |t₁ - t₂| := by
    intro y' t₁ t₂
    let g : ℝ → Eucl2D := fun t ↦ mollifiedShift (negGrad2 φ) y' (squash δ t)
    have hdiff : ∀ t : ℝ, HasDerivAt g
        (deriv (squash δ) t • mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t)) t := by
      intro t
      have hp : HasDerivAt (fun r : ℝ ↦ (y', squash δ r)) (0, deriv (squash δ) t) t := by
        have hsq := hasDerivAt_squash hδ t
        rw [← deriv_squash_eq hδ] at hsq
        exact (hasDerivAt_const t y').prodMk hsq
      refine ((hasFDerivAt_mollifiedShift hM.le hf_cont hf_lip
        (y', squash δ t)).comp_hasDerivAt t hp).congr_deriv ?_
      simp [ContinuousLinearMap.smulRight_apply]
    have hbd : ∀ t : ℝ, ‖deriv g t‖ ≤ C_S := fun t ↦ by
      rw [(hdiff t).deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (deriv_squash_pos hδ t)]
      have hS : ‖mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t)‖ ≤ C_S := by
        have hsub := norm_mollifiedShiftDerivS_sub_le hM.le hf_cont hf_lip y' (squash δ t)
        have hs := (abs_squash_lt hδ t).le
        calc ‖mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t)‖
            = ‖negGrad2 φ y' + (mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) -
                negGrad2 φ y')‖ := by abel_nf
          _ ≤ ‖negGrad2 φ y'‖ +
              ‖mollifiedShiftDerivS (negGrad2 φ) y' (squash δ t) - negGrad2 φ y'‖ :=
              norm_add_le _ _
          _ ≤ M + cRho2 * M * |squash δ t| := add_le_add (hf_bd y') hsub
          _ ≤ C_S := by dsimp only [C_S]; gcongr
      exact (mul_le_mul (deriv_squash_le_one hδ t) hS (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hdiff t).differentiableAt)
      (fun t _ ↦ hbd t) convex_univ (mem_univ t₂) (mem_univ t₁)
    simpa [g, Real.norm_eq_abs] using this
  have hφ_lip0 : ∀ a b : Eucl2D, |φ a - φ b| ≤ M * ‖a - b‖ := fun a b ↦ by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hφ_cd.differentiable one_ne_zero z)
      (fun z _ ↦ hφ_bd z) convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  let L_Θ : ℝ := (2 * (1 + C_S)) * (1 + M) + 1
  have hLΘ_pos : 0 < L_Θ := by positivity
  have hΘ_lip : ∀ x₁ x₂ : Euclid3, ‖Θ x₁ - Θ x₂‖ ≤ L_Θ * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    let y₁ := Θ x₁
    let y₂ := Θ x₂
    have hy₁ : Ψ y₁ = x₁ := hright x₁
    have hy₂ : Ψ y₂ = x₂ := hright x₂
    have hv₁ : verticalCoord y₁ = verticalCoord x₁ - φ (tangentialCoord y₁) := by
      have := congrArg verticalCoord hy₁
      dsimp only [Ψ] at this
      rw [verticalCoord_orthoFlattenMap] at this; linarith
    have hv₂ : verticalCoord y₂ = verticalCoord x₂ - φ (tangentialCoord y₂) := by
      have := congrArg verticalCoord hy₂
      dsimp only [Ψ] at this
      rw [verticalCoord_orthoFlattenMap] at this; linarith
    have hs₁ : sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₁) = tangentialCoord x₁ := by
      have := congrArg tangentialCoord hy₁
      dsimp only [Ψ] at this
      rw [tangentialCoord_orthoFlattenMap, hv₁] at this
      exact this
    have hs₂ : sliceMap φ δ (verticalCoord x₂) (tangentialCoord y₂) = tangentialCoord x₂ := by
      have := congrArg tangentialCoord hy₂
      dsimp only [Ψ] at this
      rw [tangentialCoord_orthoFlattenMap, hv₂] at this
      exact this
    have hdiff_s : ‖sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₁) -
        sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₂)‖ ≤ (1 + C_S) * ‖x₁ - x₂‖ := by
      have hrew : sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₁) -
          sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₂) =
          (tangentialCoord x₁ - tangentialCoord x₂) +
            (mollifiedShift (negGrad2 φ) (tangentialCoord y₂)
              (squash δ (verticalCoord x₂ - φ (tangentialCoord y₂))) -
             mollifiedShift (negGrad2 φ) (tangentialCoord y₂)
              (squash δ (verticalCoord x₁ - φ (tangentialCoord y₂)))) := by
        rw [hs₁, ← hs₂]; simp only [sliceMap]; abel
      rw [hrew]
      have h1 : ‖tangentialCoord x₁ - tangentialCoord x₂‖ ≤ ‖x₁ - x₂‖ := by
        have hs : tangentialCoord x₁ - tangentialCoord x₂ = projTan3 (x₁ - x₂) := by
          simp [projTan3, map_sub]
        rw [hs]
        simpa [projTan3] using norm_tangentialCoord_le (x₁ - x₂)
      have h2 : |verticalCoord x₂ - verticalCoord x₁| ≤ ‖x₁ - x₂‖ := by
        have hsub : verticalCoord x₂ - verticalCoord x₁ = projVert3 (x₂ - x₁) := by
          simp [projVert3, map_sub]
        rw [hsub]
        have h' : ‖projVert3 (x₂ - x₁)‖ ≤ ‖x₂ - x₁‖ := by
          simpa [one_mul] using (projVert3.le_opNorm (x₂ - x₁)).trans
            (mul_le_mul_of_nonneg_right norm_projVert3_le (norm_nonneg _))
        rw [Real.norm_eq_abs, norm_sub_rev] at h'
        exact h'
      have h3 : ‖mollifiedShift (negGrad2 φ) (tangentialCoord y₂)
          (squash δ (verticalCoord x₂ - φ (tangentialCoord y₂))) -
          mollifiedShift (negGrad2 φ) (tangentialCoord y₂)
          (squash δ (verticalCoord x₁ - φ (tangentialCoord y₂)))‖ ≤ C_S * ‖x₁ - x₂‖ := by
        have := hshift_s_lip (tangentialCoord y₂)
          (verticalCoord x₂ - φ (tangentialCoord y₂))
          (verticalCoord x₁ - φ (tangentialCoord y₂))
        rw [show (verticalCoord x₂ - φ (tangentialCoord y₂)) -
          (verticalCoord x₁ - φ (tangentialCoord y₂)) =
          verticalCoord x₂ - verticalCoord x₁ by ring] at this
        exact this.trans (mul_le_mul_of_nonneg_left h2 hCS_pos.le)
      calc _ ≤ ‖tangentialCoord x₁ - tangentialCoord x₂‖ + _ := norm_add_le _ _
        _ ≤ ‖x₁ - x₂‖ + C_S * ‖x₁ - x₂‖ := add_le_add h1 h3
        _ = (1 + C_S) * ‖x₁ - x₂‖ := by ring
    have htan_y : ‖tangentialCoord y₁ - tangentialCoord y₂‖ ≤ 2 * (1 + C_S) * ‖x₁ - x₂‖ := by
      have hmono := sliceMap_strongly_monotone hM hφ_cd hφ_bd hφ_lip (verticalCoord x₁)
        (tangentialCoord y₁) (tangentialCoord y₂)
      have hcs : ⟪sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₁) -
          sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₂),
          tangentialCoord y₁ - tangentialCoord y₂⟫_ℝ ≤
          ‖sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₁) -
            sliceMap φ δ (verticalCoord x₁) (tangentialCoord y₂)‖ *
          ‖tangentialCoord y₁ - tangentialCoord y₂‖ := real_inner_le_norm _ _
      have hsq : (1 / 2 : ℝ) * ‖tangentialCoord y₁ - tangentialCoord y₂‖ ^ 2 ≤
          ((1 + C_S) * ‖x₁ - x₂‖) * ‖tangentialCoord y₁ - tangentialCoord y₂‖ :=
        hmono.trans (hcs.trans (mul_le_mul_of_nonneg_right hdiff_s (norm_nonneg _)))
      by_cases h0 : ‖tangentialCoord y₁ - tangentialCoord y₂‖ = 0
      · rw [h0]; positivity
      · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hvert_y : |verticalCoord y₁ - verticalCoord y₂| ≤
        (1 + M * (2 * (1 + C_S))) * ‖x₁ - x₂‖ := by
      have hsub : verticalCoord y₁ - verticalCoord y₂ =
          (verticalCoord x₁ - verticalCoord x₂) -
            (φ (tangentialCoord y₁) - φ (tangentialCoord y₂)) := by linarith
      rw [hsub]
      have h1 : |verticalCoord x₁ - verticalCoord x₂| ≤ ‖x₁ - x₂‖ := by
        have hs : verticalCoord x₁ - verticalCoord x₂ = projVert3 (x₁ - x₂) := by
          simp [projVert3, map_sub]
        rw [hs]
        simpa [Real.norm_eq_abs, one_mul] using (projVert3.le_opNorm (x₁ - x₂)).trans
          (mul_le_mul_of_nonneg_right norm_projVert3_le (norm_nonneg _))
      have h2 : |φ (tangentialCoord y₁) - φ (tangentialCoord y₂)| ≤
          M * (2 * (1 + C_S) * ‖x₁ - x₂‖) :=
        (hφ_lip0 _ _).trans (mul_le_mul_of_nonneg_left htan_y hM.le)
      calc _ ≤ |verticalCoord x₁ - verticalCoord x₂| +
            |φ (tangentialCoord y₁) - φ (tangentialCoord y₂)| := abs_sub _ _
        _ ≤ ‖x₁ - x₂‖ + M * (2 * (1 + C_S) * ‖x₁ - x₂‖) := add_le_add h1 h2
        _ = (1 + M * (2 * (1 + C_S))) * ‖x₁ - x₂‖ := by ring
    have hnorm : ‖y₁ - y₂‖ ≤ ‖tangentialCoord y₁ - tangentialCoord y₂‖ +
        |verticalCoord y₁ - verticalCoord y₂| := by
      have heq : y₁ - y₂ = euclideanSplitJoin (tangentialCoord y₁ - tangentialCoord y₂)
          (verticalCoord y₁ - verticalCoord y₂) := by
        ext i; fin_cases i <;> simp [euclideanSplitJoin_apply]
      rw [heq, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        norm_sq_euclideanSplitJoin (n := 3) (by omega), add_sq, sq_abs]
      nlinarith [norm_nonneg (tangentialCoord y₁ - tangentialCoord y₂),
        abs_nonneg (verticalCoord y₁ - verticalCoord y₂)]
    calc ‖y₁ - y₂‖ ≤ 2 * (1 + C_S) * ‖x₁ - x₂‖ + (1 + M * (2 * (1 + C_S))) * ‖x₁ - x₂‖ :=
          hnorm.trans (add_le_add htan_y hvert_y)
      _ = L_Θ * ‖x₁ - x₂‖ := by dsimp only [L_Θ]; ring
  let KL_Θ : ℝ≥0 := NNReal.mk L_Θ hLΘ_pos.le
  have hΘ_lipWith : LipschitzWith KL_Θ Θ :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [dist_eq_norm, KL_Θ, NNReal.coe_mk] using hΘ_lip a b
  have hΘ_cont : Continuous Θ := hΘ_lipWith.continuous
  have hcle : ∀ y : Euclid3, ∃ e : Euclid3 ≃L[ℝ] Euclid3,
      (e : Euclid3 →L[ℝ] Euclid3) = fderiv ℝ Ψ y := by
    intro y
    have hdet_pos : 0 < (orthoFlattenJacMatrix φ δ y).det :=
      lt_of_lt_of_le (by norm_num) (det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip y)
    have hlin_inj : Function.Injective (fderiv ℝ Ψ y) := by
      change Function.Injective (fderiv ℝ Ψ y).toLinearMap
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hMv : (orthoFlattenJacMatrix φ δ y).mulVec (WithLp.ofLp v) = 0 := by
        ext i
        have hv_eq : v = ∑ j : Fin 3, v j • EuclideanSpace.single j 1 := by
          ext k; fin_cases k <;> simp [Fin.sum_univ_three]
        have h0 : fderiv ℝ Ψ y v i = 0 := by
          have hv' : fderiv ℝ Ψ y v = 0 := LinearMap.mem_ker.mp hv
          rw [hv']; rfl
        rw [hv_eq, map_sum] at h0
        simpa [Matrix.mulVec, dotProduct, orthoFlattenJacMatrix_apply, map_smul,
          Fin.sum_univ_three, mul_comm] using h0
      have hinv : IsUnit (orthoFlattenJacMatrix φ δ y).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
      have hzero : WithLp.ofLp v = 0 := by
        have := congrArg ((orthoFlattenJacMatrix φ δ y)⁻¹.mulVec) hMv
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact this
      ext i; exact congrFun hzero i
    let e_lin : Euclid3 ≃ₗ[ℝ] Euclid3 :=
      LinearEquiv.ofBijective (fderiv ℝ Ψ y).toLinearMap
        ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
    exact ⟨e_lin.toContinuousLinearEquiv, by ext v; rfl⟩
  have hΘ_fderiv : ∀ x : Euclid3, ∃ e : Euclid3 ≃L[ℝ] Euclid3,
      (e : Euclid3 →L[ℝ] Euclid3) = fderiv ℝ Ψ (Θ x) ∧
      HasFDerivAt Θ (e.symm : Euclid3 →L[ℝ] Euclid3) x := by
    intro x
    obtain ⟨e, he⟩ := hcle (Θ x)
    have hΨ : HasFDerivAt Ψ (e : Euclid3 →L[ℝ] Euclid3) (Θ x) := by
      rw [he]
      have h : HasFDerivAt Ψ _ (Θ x) :=
        hasFDerivAt_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ (Θ x)
      rwa [← h.fderiv] at h
    exact ⟨e, he, hΨ.of_local_left_inverse hΘ_cont.continuousAt (Eventually.of_forall hright)⟩
  have hcomp_right : ∀ x, (fderiv ℝ Ψ (Θ x)).comp (fderiv ℝ Θ x) =
      ContinuousLinearMap.id ℝ Euclid3 := fun x ↦ by
    obtain ⟨e, he, hfd⟩ := hΘ_fderiv x
    rw [← he, hfd.fderiv]
    ext v; simp
  have hcomp_left : ∀ y, (fderiv ℝ Θ (Ψ y)).comp (fderiv ℝ Ψ y) =
      ContinuousLinearMap.id ℝ Euclid3 := fun y ↦ by
    obtain ⟨e, he, hfd⟩ := hΘ_fderiv (Ψ y)
    rw [hleft y] at he
    rw [← he, hfd.fderiv]
    ext v; simp
  have hΘ_fd_bd : ∀ x, ‖fderiv ℝ Θ x‖ ≤ L_Θ := fun x ↦ by
    simpa [KL_Θ, NNReal.coe_mk] using norm_fderiv_le_of_lipschitz ℝ hΘ_lipWith (x₀ := x)
  obtain ⟨L_Ψ, hL_Ψ, hΨ_lip⟩ := lipschitz_fderiv_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ
  have hΘ_fd_lip : ∀ x₁ x₂, ‖fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂‖ ≤
      (L_Θ ^ 2 * L_Ψ * L_Θ) * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    have hid : fderiv ℝ Θ x₁ - fderiv ℝ Θ x₂ =
        (fderiv ℝ Θ x₁).comp ((fderiv ℝ Ψ (Θ x₂) - fderiv ℝ Ψ (Θ x₁)).comp (fderiv ℝ Θ x₂)) := by
      ext v
      have h1 := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T v) (hcomp_right x₂)
      have h2 := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T (fderiv ℝ Θ x₂ v)) (hcomp_left (Θ x₁))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hright] at h1 h2
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        map_sub, h1, h2]
    rw [hid]
    calc ‖(fderiv ℝ Θ x₁).comp ((fderiv ℝ Ψ (Θ x₂) - fderiv ℝ Ψ (Θ x₁)).comp (fderiv ℝ Θ x₂))‖
        ≤ ‖fderiv ℝ Θ x₁‖ * ‖(fderiv ℝ Ψ (Θ x₂) - fderiv ℝ Ψ (Θ x₁)).comp (fderiv ℝ Θ x₂)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Θ x₁‖ * (‖fderiv ℝ Ψ (Θ x₂) - fderiv ℝ Ψ (Θ x₁)‖ * ‖fderiv ℝ Θ x₂‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L_Θ * ((L_Ψ * ‖Θ x₂ - Θ x₁‖) * L_Θ) := by
          have h1 := hΘ_fd_bd x₁
          have h2 := hΘ_fd_bd x₂
          have h3 := hΨ_lip (Θ x₂) (Θ x₁)
          gcongr
      _ ≤ L_Θ * ((L_Ψ * (L_Θ * ‖x₁ - x₂‖)) * L_Θ) := by
          have h := hΘ_lip x₂ x₁; rw [norm_sub_rev x₂ x₁] at h
          gcongr
      _ = (L_Θ ^ 2 * L_Ψ * L_Θ) * ‖x₁ - x₂‖ := by ring
  let KL_fd : ℝ≥0 := NNReal.mk (L_Θ ^ 2 * L_Ψ * L_Θ) (by positivity)
  have hΘ_cd : ContDiff ℝ 1 Θ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ let ⟨_, _, hfd⟩ := hΘ_fderiv x; hfd.differentiableAt, ?_⟩
    exact (LipschitzWith.of_dist_le_mul (K := KL_fd)
      fun a b ↦ by simpa [dist_eq_norm, KL_fd, NNReal.coe_mk] using hΘ_fd_lip a b).continuous
  have himage : Ψ '' euclideanUpperHalfSpace 3 =
      {x : Euclid3 | φ (tangentialCoord x) < verticalCoord x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_euclideanUpperHalfSpace] at hy
      exact (orthoFlattenMap_epigraph_iff hM hφ_cd hφ_bd hφ_lip y).mp hy
    · intro hx
      refine ⟨Θ x, ?_, hright x⟩
      rw [mem_euclideanUpperHalfSpace]
      dsimp only [Ψ, δ] at hright
      exact (orthoFlattenMap_epigraph_iff hM hφ_cd hφ_bd hφ_lip (Θ x)).mpr (by rwa [hright x])
  exact ⟨Θ, hleft, hright, hΘ_cd,
    ⟨L_Θ, hLΘ_pos, hΘ_fd_bd⟩,
    ⟨L_Θ ^ 2 * L_Ψ * L_Θ, by positivity, hΘ_fd_lip⟩,
    hcomp_right, hcomp_left, himage⟩

end GlobalInverseAndEpigraph

end MeasureTheory
