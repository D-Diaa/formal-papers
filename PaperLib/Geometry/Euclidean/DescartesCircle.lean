module

public import PaperLib.Geometry.Euclidean.GeneralizedCircle

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Descartes' Circle Theorem, Soddy Roots, Dual Configurations, and Pappus Chains

This module develops the algebraic and Lorentzian theory of mutually tangent quadruples of oriented
generalized circles, Soddy partner circles, dual Descartes configurations, and bi-infinite Pappus
chains under standard Lean axioms:

* `EuclideanGeometry.descartesDoubleMatrix`, `EuclideanGeometry.descartesDualityMatrix`, and
  `EuclideanGeometry.IsDescartesQuadruple`: the involutive $4 \times 4$ Descartes duality matrix
  $\mathcal{D} = \frac{1}{2}(J_4 - 2 I_4)$ and the quadratic curvature relation
  $2 \sum_{i=0}^3 \kappa_i^2 = (\sum_{i=0}^3 \kappa_i)^2$, together with permutation, scaling,
  ring-homomorphism, and duality invariance;
* `EuclideanGeometry.OrientedGeneralizedCircle.IsDescartesConfig` and
  `EuclideanGeometry.descartes_curvature_eq`: Descartes' circle theorem for any four pairwise
  compatibly tangent oriented generalized circles, proved via right-left inverse duality of the
  Minkowski Gram identity $W J W^{\mathsf{T}} = -2 \mathcal{D}$;
* `EuclideanGeometry.soddyCurvaturePlus` and `EuclideanGeometry.soddyCurvatureMinus`: Soddy's
  radical formula, linear Vieta partner relation, and geometric construction of both Soddy circles
  for any three pairwise compatibly tangent oriented generalized circles;
* `EuclideanGeometry.OrientedGeneralizedCircle.dualConfig`: the dual Descartes configuration
  $\mathcal{D} W$, involutive duality, orthogonality to complementary circles, incidence with the
  three complementary tangency points, and kaleidoscopic Soddy reflection across each dual mirror;
* `EuclideanGeometry.OrientedGeneralizedCircle.pappusMirror` and
  `EuclideanGeometry.OrientedGeneralizedCircle.pappusChain`: the Pappus mirror swapping two tangent
  circles while fixing every circle tangent to both, and the bi-infinite Pappus chain whose
  consecutive tangency points all lie on the Pappus mirror.

## Main declarations

* `EuclideanGeometry.descartesDoubleMatrix`, `EuclideanGeometry.descartesDualityMatrix`,
  `EuclideanGeometry.IsDescartesQuadruple`: Descartes quadratic form and involutive duality matrix.
* `EuclideanGeometry.OrientedGeneralizedCircle.IsDescartesConfig`,
  `EuclideanGeometry.descartes_curvature_eq`: Descartes' circle theorem on oriented generalized
  circles.
* `EuclideanGeometry.soddyCurvaturePlus`, `EuclideanGeometry.soddyCurvatureMinus`,
  `EuclideanGeometry.isDescartesQuadruple_cons_iff_soddy`,
  `EuclideanGeometry.radicand_nonneg_of_pairwise_isOrientedTangent`: Soddy radical characterization
  and automatic nonnegativity of the radicand for tangent triples.
* `EuclideanGeometry.OrientedGeneralizedCircle.dualConfig`,
  `EuclideanGeometry.OrientedGeneralizedCircle.isDescartesConfig_dualConfig`,
  `EuclideanGeometry.OrientedGeneralizedCircle.tangencyPoint_mem_dualConfig_locus`,
  `EuclideanGeometry.OrientedGeneralizedCircle.reflectCircle_dualConfig_three`: dual Descartes
  configuration and kaleidoscopic Soddy partner reflection.
* `EuclideanGeometry.OrientedGeneralizedCircle.pappusMirror`,
  `EuclideanGeometry.OrientedGeneralizedCircle.isOrientedTangent_reflect_pappusMirror_right_iff`,
  `EuclideanGeometry.OrientedGeneralizedCircle.pappusChain`,
  `EuclideanGeometry.OrientedGeneralizedCircle.tangencyPoint_pappusChain_mem_pappusMirror_locus`,
  `EuclideanGeometry.OrientedGeneralizedCircle.exists_pappusChain`:
  Pappus mirror symmetry, tangent-family reflection, existence, and bi-infinite Pappus chain.
-/

public section

open scoped Matrix OnePoint

namespace EuclideanGeometry

/-! ### Descartes Duality Matrix and Descartes Quadruples -/

/-- Integer-coefficient $4 \times 4$ matrix $J_4 - 2 I_4$ (`-1` on the diagonal, `1` off-diagonal)
underlying Descartes' quadratic form over any commutative ring `R`. -/
def descartesDoubleMatrix (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ if i = j then -1 else 1

theorem descartesDoubleMatrix_def (R : Type*) [CommRing R] :
    descartesDoubleMatrix R = Matrix.of fun i j ↦ if i = j then -1 else 1 := by
  rfl

@[simp, grind =]
theorem descartesDoubleMatrix_apply (R : Type*) [CommRing R] (i j : Fin 4) :
    descartesDoubleMatrix R i j = if i = j then -1 else 1 := by
  rfl

@[simp]
theorem descartesDoubleMatrix_transpose (R : Type*) [CommRing R] :
    (descartesDoubleMatrix R)ᵀ = descartesDoubleMatrix R := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.transpose_apply, eq_comm]

@[simp]
theorem descartesDoubleMatrix_mul_self (R : Type*) [CommRing R] :
    descartesDoubleMatrix R * descartesDoubleMatrix R = (4 : R) • 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The involutive $4 \times 4$ Descartes duality matrix $\mathcal{D} = \frac{1}{2}(J_4 - 2 I_4)$
over `ℝ`. -/
noncomputable def descartesDualityMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (2⁻¹ : ℝ) • descartesDoubleMatrix ℝ

theorem descartesDualityMatrix_def :
    descartesDualityMatrix = (2⁻¹ : ℝ) • descartesDoubleMatrix ℝ := by
  rfl

@[simp, grind =]
theorem descartesDualityMatrix_apply (i j : Fin 4) :
    descartesDualityMatrix i j = if i = j then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by
  rw [descartesDualityMatrix, Matrix.smul_apply, descartesDoubleMatrix_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Transpose symmetry $\mathcal{D}^{\mathsf{T}} = \mathcal{D}$. -/
@[simp]
theorem descartesDualityMatrix_transpose :
    descartesDualityMatrixᵀ = descartesDualityMatrix := by
  simp [descartesDualityMatrix]

/-- Involutivity $\mathcal{D}^2 = I_4$ of the Descartes duality matrix. -/
@[simp]
theorem descartesDualityMatrix_mul_self :
    descartesDualityMatrix * descartesDualityMatrix = 1 := by
  rw [descartesDualityMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    descartesDoubleMatrix_mul_self, smul_smul]
  norm_num

/-- Four elements `κ : Fin 4 → R` satisfy Descartes' quadratic relation
`2 * ∑ i, κ i ^ 2 = (∑ i, κ i) ^ 2`. -/
def IsDescartesQuadruple {R : Type*} [CommRing R] (κ : Fin 4 → R) : Prop :=
  2 * ∑ i, κ i ^ 2 = (∑ i, κ i) ^ 2

theorem isDescartesQuadruple_def {R : Type*} [CommRing R] (κ : Fin 4 → R) :
    IsDescartesQuadruple κ ↔ 2 * ∑ i, κ i ^ 2 = (∑ i, κ i) ^ 2 := by
  rfl

/-- Expanded four-term characterization of `IsDescartesQuadruple`. -/
@[simp, grind =]
theorem isDescartesQuadruple_iff {R : Type*} [CommRing R] (κ : Fin 4 → R) :
    IsDescartesQuadruple κ ↔
      2 * (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 + κ 3 ^ 2) = (κ 0 + κ 1 + κ 2 + κ 3) ^ 2 := by
  rw [isDescartesQuadruple_def, Fin.sum_univ_four, Fin.sum_univ_four]

theorem IsDescartesQuadruple.comp_equiv {R : Type*} [CommRing R] {κ : Fin 4 → R}
    (h : IsDescartesQuadruple κ) (σ : Equiv.Perm (Fin 4)) :
    IsDescartesQuadruple (κ ∘ σ) := by
  rw [isDescartesQuadruple_def] at h ⊢
  have h1 : ∑ i, (κ ∘ σ) i ^ 2 = ∑ i, κ i ^ 2 := Equiv.sum_comp σ (fun i ↦ κ i ^ 2)
  have h2 : ∑ i, (κ ∘ σ) i = ∑ i, κ i := Equiv.sum_comp σ κ
  rw [h1, h2]
  exact h

theorem isDescartesQuadruple_comp_equiv_iff {R : Type*} [CommRing R] (κ : Fin 4 → R)
    (σ : Equiv.Perm (Fin 4)) :
    IsDescartesQuadruple (κ ∘ σ) ↔ IsDescartesQuadruple κ :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_equiv σ.symm, fun h ↦ h.comp_equiv σ⟩

theorem IsDescartesQuadruple.smul {R : Type*} [CommRing R] {κ : Fin 4 → R}
    (h : IsDescartesQuadruple κ) (c : R) : IsDescartesQuadruple (c • κ) := by
  rw [isDescartesQuadruple_iff] at h ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c ^ 2 * h

theorem isDescartesQuadruple_neg_iff {R : Type*} [CommRing R] (κ : Fin 4 → R) :
    IsDescartesQuadruple (-κ) ↔ IsDescartesQuadruple κ := by
  simp only [isDescartesQuadruple_iff, Pi.neg_apply]
  constructor <;> intro h <;> linear_combination h

theorem IsDescartesQuadruple.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {κ : Fin 4 → R} (h : IsDescartesQuadruple κ) : IsDescartesQuadruple (f ∘ κ) := by
  rw [isDescartesQuadruple_iff] at h ⊢
  have hf := congrArg f h
  simpa only [Function.comp_apply, map_mul, map_add, map_pow, map_ofNat] using hf

/-- Over any commutative ring `R`, `IsDescartesQuadruple κ` is equivalent to
`dotProduct κ (descartesDoubleMatrix R *ᵥ κ) = 0`. -/
theorem isDescartesQuadruple_iff_dotProduct_doubleMatrix {R : Type*} [CommRing R]
    (κ : Fin 4 → R) :
    IsDescartesQuadruple κ ↔ dotProduct κ (descartesDoubleMatrix R *ᵥ κ) = 0 := by
  rw [isDescartesQuadruple_iff]
  have hid : dotProduct κ (descartesDoubleMatrix R *ᵥ κ) =
      (κ 0 + κ 1 + κ 2 + κ 3) ^ 2 - 2 * (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 + κ 3 ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, descartesDoubleMatrix_apply, Fin.sum_univ_four,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  rw [hid, sub_eq_zero, eq_comm]

/-- Over `ℝ`, `IsDescartesQuadruple κ` is equivalent to
`dotProduct κ (descartesDualityMatrix *ᵥ κ) = 0`. -/
theorem isDescartesQuadruple_iff_dotProduct_dualityMatrix (κ : Fin 4 → ℝ) :
    IsDescartesQuadruple κ ↔ dotProduct κ (descartesDualityMatrix *ᵥ κ) = 0 := by
  rw [isDescartesQuadruple_iff_dotProduct_doubleMatrix, descartesDualityMatrix,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero,
    or_iff_right (inv_ne_zero two_ne_zero)]

/-- Duality preservation: if `κ` is a Descartes quadruple over `ℝ`, so is
`descartesDualityMatrix *ᵥ κ`. -/
theorem IsDescartesQuadruple.dualityMatrix_mulVec {κ : Fin 4 → ℝ}
    (h : IsDescartesQuadruple κ) : IsDescartesQuadruple (descartesDualityMatrix *ᵥ κ) := by
  rw [isDescartesQuadruple_iff_dotProduct_dualityMatrix] at h ⊢
  rw [Matrix.mulVec_mulVec, descartesDualityMatrix_mul_self, Matrix.one_mulVec, dotProduct_comm]
  exact h

theorem isDescartesQuadruple_dualityMatrix_mulVec_iff (κ : Fin 4 → ℝ) :
    IsDescartesQuadruple (descartesDualityMatrix *ᵥ κ) ↔ IsDescartesQuadruple κ :=
  ⟨fun h ↦ by
    simpa [Matrix.mulVec_mulVec, descartesDualityMatrix_mul_self] using h.dualityMatrix_mulVec,
   IsDescartesQuadruple.dualityMatrix_mulVec⟩

/-! ### Descartes' Circle Theorem on `OrientedGeneralizedCircle` -/

private def minkowskiMetricMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1]

private lemma minkowskiMetricMatrix_mul_self :
    minkowskiMetricMatrix * minkowskiMetricMatrix = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minkowskiMetricMatrix]

private lemma mul_minkowskiMetricMatrix_mul_transpose_apply
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * minkowskiMetricMatrix * Bᵀ) i j = lorentzInner (A i) (B j) := by
  simp only [minkowskiMetricMatrix, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, lorentzInner_apply]
  ring

namespace OrientedGeneralizedCircle

private lemma lorentzInner_of_tangent {C₁ C₂ : OrientedGeneralizedCircle}
    (h : C₁.IsOrientedTangent C₂) :
    lorentzInner C₁.toLorentzVec C₂.toLorentzVec = -1 := by
  rw [← inversiveInner_eq_lorentzInner, ← isOrientedTangent_iff]
  exact h

/-- Four oriented generalized circles form a *Descartes configuration* if they are pairwise
compatibly tangent (`(C i).IsOrientedTangent (C j)` for `i ≠ j`). -/
def IsDescartesConfig (C : Fin 4 → OrientedGeneralizedCircle) : Prop :=
  Pairwise fun i j ↦ (C i).IsOrientedTangent (C j)

theorem isDescartesConfig_def (C : Fin 4 → OrientedGeneralizedCircle) :
    IsDescartesConfig C ↔ Pairwise fun i j ↦ (C i).IsOrientedTangent (C j) := by
  rfl

theorem IsDescartesConfig.isOrientedTangent {C : Fin 4 → OrientedGeneralizedCircle}
    (hC : IsDescartesConfig C) {i j : Fin 4} (hij : i ≠ j) :
    (C i).IsOrientedTangent (C j) :=
  hC hij

/-- Any two generalized circles both compatibly tangent to a third circle `C₃` cannot be
opposite orientations of the same underlying circle. -/
theorem ne_neg_of_triple_isOrientedTangent {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₃ : C₁.IsOrientedTangent C₃) (h₂₃ : C₂.IsOrientedTangent C₃) : C₁ ≠ C₂.neg := by
  intro hneg
  have h1 : C₁.inversiveInner C₃ = -1 := isOrientedTangent_iff.mp h₁₃
  have h2 : C₂.inversiveInner C₃ = -1 := isOrientedTangent_iff.mp h₂₃
  rw [hneg, inversiveInner_neg_left, h2] at h1
  norm_num at h1

theorem IsDescartesConfig.ne_neg {C : Fin 4 → OrientedGeneralizedCircle}
    (hC : IsDescartesConfig C) {i j : Fin 4} (hij : i ≠ j) :
    C i ≠ (C j).neg := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  exact ne_neg_of_triple_isOrientedTangent (hC hki.symm) (hC hkj.symm)

private noncomputable def configMatrix (C : Fin 4 → OrientedGeneralizedCircle) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (C i).toLorentzVec j

private lemma configMatrix_gram {C : Fin 4 → OrientedGeneralizedCircle}
    (hC : IsDescartesConfig C) :
    configMatrix C * minkowskiMetricMatrix * (configMatrix C)ᵀ =
      (-2 : ℝ) • descartesDualityMatrix := by
  refine Matrix.ext fun i j ↦ ?_
  rw [mul_minkowskiMetricMatrix_mul_transpose_apply]
  change lorentzInner (C i).toLorentzVec (C j).toLorentzVec = _
  rw [← inversiveInner_eq_lorentzInner, Matrix.smul_apply, descartesDualityMatrix_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), isOrientedTangent_iff.mp (hC hij)]
    ring

private lemma transpose_mul_duality_mul_configMatrix {C : Fin 4 → OrientedGeneralizedCircle}
    (hC : IsDescartesConfig C) :
    (configMatrix C)ᵀ * ((-2⁻¹ : ℝ) • descartesDualityMatrix) * configMatrix C =
      minkowskiMetricMatrix := by
  set W := configMatrix C
  set J := minkowskiMetricMatrix
  have hgram := configMatrix_gram hC
  have hright : (((-2⁻¹ : ℝ) • descartesDualityMatrix) * W) * (J * Wᵀ) = 1 := by
    calc (((-2⁻¹ : ℝ) • descartesDualityMatrix) * W) * (J * Wᵀ)
        = ((-2⁻¹ : ℝ) • descartesDualityMatrix) * (W * J * Wᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = ((-2⁻¹ : ℝ) • descartesDualityMatrix) * ((-2 : ℝ) • descartesDualityMatrix) := by
          rw [hgram]
      _ = ((-2⁻¹ * -2 : ℝ)) • (descartesDualityMatrix * descartesDualityMatrix) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by
          rw [descartesDualityMatrix_mul_self]
          norm_num
  have hleft : (J * Wᵀ) * (((-2⁻¹ : ℝ) • descartesDualityMatrix) * W) = 1 :=
    mul_eq_one_comm.mp hright
  calc Wᵀ * ((-2⁻¹ : ℝ) • descartesDualityMatrix) * W
      = (J * J) * (Wᵀ * (((-2⁻¹ : ℝ) • descartesDualityMatrix) * W)) := by
        rw [minkowskiMetricMatrix_mul_self, Matrix.one_mul, Matrix.mul_assoc]
    _ = J * ((J * Wᵀ) * (((-2⁻¹ : ℝ) • descartesDualityMatrix) * W)) := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [hleft, Matrix.mul_one]

end OrientedGeneralizedCircle

/-- **Descartes' Circle Theorem**: if four oriented generalized circles form a Descartes
configuration, their signed curvatures satisfy `2 * ∑ i, κ_i ^ 2 = (∑ i, κ_i) ^ 2`. -/
theorem descartes_curvature_eq {C : Fin 4 → OrientedGeneralizedCircle}
    (hC : OrientedGeneralizedCircle.IsDescartesConfig C) :
    IsDescartesQuadruple (fun i ↦ (C i).curvature) := by
  rw [isDescartesQuadruple_iff_dotProduct_dualityMatrix]
  have hdual := OrientedGeneralizedCircle.transpose_mul_duality_mul_configMatrix hC
  let u : Fin 4 → ℝ := ![0, 0, 1, 1]
  have hWu : OrientedGeneralizedCircle.configMatrix C *ᵥ u = fun i ↦ (C i).curvature := by
    funext i
    simp only [OrientedGeneralizedCircle.configMatrix, Matrix.mulVec, dotProduct, u,
      Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      OrientedGeneralizedCircle.toLorentzVec_two, OrientedGeneralizedCircle.toLorentzVec_three]
    ring
  have hJu : dotProduct u (minkowskiMetricMatrix *ᵥ u) = 0 := by
    simp [minkowskiMetricMatrix, dotProduct, Matrix.mulVec, u, Fin.sum_univ_four]
  have lhs_eq : dotProduct u
      (((OrientedGeneralizedCircle.configMatrix C)ᵀ *
        ((-2⁻¹ : ℝ) • descartesDualityMatrix) *
        OrientedGeneralizedCircle.configMatrix C) *ᵥ u) =
      (-2⁻¹ : ℝ) * dotProduct (fun i ↦ (C i).curvature)
        (descartesDualityMatrix *ᵥ fun i ↦ (C i).curvature) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hWu, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [hdual, hJu] at lhs_eq
  linarith

theorem OrientedGeneralizedCircle.IsDescartesConfig.isDescartesQuadruple
    {C : Fin 4 → OrientedGeneralizedCircle}
    (hC : OrientedGeneralizedCircle.IsDescartesConfig C) :
    IsDescartesQuadruple (fun i ↦ (C i).curvature) :=
  descartes_curvature_eq hC

/-! ### Soddy Root Formulas, Linear Vieta Relation, and Geometric Soddy Circles -/

/-- Upper Soddy curvature root `(κ₁ + κ₂ + κ₃) + 2 * √(κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁)`. -/
noncomputable def soddyCurvaturePlus (κ₁ κ₂ κ₃ : ℝ) : ℝ :=
  (κ₁ + κ₂ + κ₃) + 2 * √(κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁)

theorem soddyCurvaturePlus_def (κ₁ κ₂ κ₃ : ℝ) :
    soddyCurvaturePlus κ₁ κ₂ κ₃ = (κ₁ + κ₂ + κ₃) + 2 * √(κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁) := by
  rfl

/-- Lower Soddy curvature root `(κ₁ + κ₂ + κ₃) - 2 * √(κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁)`. -/
noncomputable def soddyCurvatureMinus (κ₁ κ₂ κ₃ : ℝ) : ℝ :=
  (κ₁ + κ₂ + κ₃) - 2 * √(κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁)

theorem soddyCurvatureMinus_def (κ₁ κ₂ κ₃ : ℝ) :
    soddyCurvatureMinus κ₁ κ₂ κ₃ = (κ₁ + κ₂ + κ₃) - 2 * √(κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁) := by
  rfl

/-- Linear Vieta sum connecting the two Soddy curvatures:
`soddyCurvaturePlus κ₁ κ₂ κ₃ + soddyCurvatureMinus κ₁ κ₂ κ₃ = 2 * (κ₁ + κ₂ + κ₃)`. -/
@[simp]
theorem soddyCurvaturePlus_add_soddyCurvatureMinus (κ₁ κ₂ κ₃ : ℝ) :
    soddyCurvaturePlus κ₁ κ₂ κ₃ + soddyCurvatureMinus κ₁ κ₂ κ₃ = 2 * (κ₁ + κ₂ + κ₃) := by
  simp only [soddyCurvaturePlus, soddyCurvatureMinus]
  ring

/-- Over any commutative ring `R`, replacing `κ₄` by its linear Vieta partner
`2 * (κ₁ + κ₂ + κ₃) - κ₄` preserves `IsDescartesQuadruple`. -/
theorem IsDescartesQuadruple.vieta_partner {R : Type*} [CommRing R] {κ₁ κ₂ κ₃ κ₄ : R}
    (h : IsDescartesQuadruple ![κ₁, κ₂, κ₃, κ₄]) :
    IsDescartesQuadruple ![κ₁, κ₂, κ₃, 2 * (κ₁ + κ₂ + κ₃) - κ₄] := by
  rw [isDescartesQuadruple_iff] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h ⊢
  linear_combination h

private lemma descartes_complete_square (κ₁ κ₂ κ₃ κ₄ : ℝ) :
    2 * (κ₁ ^ 2 + κ₂ ^ 2 + κ₃ ^ 2 + κ₄ ^ 2) - (κ₁ + κ₂ + κ₃ + κ₄) ^ 2 =
      (κ₄ - (κ₁ + κ₂ + κ₃)) ^ 2 - 4 * (κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁) := by
  ring

theorem IsDescartesQuadruple.radicand_nonneg {κ₁ κ₂ κ₃ κ₄ : ℝ}
    (h : IsDescartesQuadruple ![κ₁, κ₂, κ₃, κ₄]) :
    0 ≤ κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁ := by
  rw [isDescartesQuadruple_iff] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  have hsq := descartes_complete_square κ₁ κ₂ κ₃ κ₄
  nlinarith [sq_nonneg (κ₄ - (κ₁ + κ₂ + κ₃))]

/-- Characterization of the fourth curvature by `soddyCurvaturePlus` and `soddyCurvatureMinus`
whenever `0 ≤ κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁`. -/
theorem isDescartesQuadruple_cons_iff_soddy {κ₁ κ₂ κ₃ κ₄ : ℝ}
    (hrad : 0 ≤ κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁) :
    IsDescartesQuadruple ![κ₁, κ₂, κ₃, κ₄] ↔
      κ₄ = soddyCurvaturePlus κ₁ κ₂ κ₃ ∨ κ₄ = soddyCurvatureMinus κ₁ κ₂ κ₃ := by
  rw [isDescartesQuadruple_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  set r := √(κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁)
  have hr_sq : r ^ 2 = κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁ := Real.sq_sqrt hrad
  have hcomp : 2 * (κ₁ ^ 2 + κ₂ ^ 2 + κ₃ ^ 2 + κ₄ ^ 2) - (κ₁ + κ₂ + κ₃ + κ₄) ^ 2 =
      (κ₄ - (κ₁ + κ₂ + κ₃)) ^ 2 - (2 * r) ^ 2 := by
    rw [descartes_complete_square, ← hr_sq]
    ring
  constructor
  · intro h
    have h0 : (κ₄ - (κ₁ + κ₂ + κ₃)) ^ 2 = (2 * r) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with hp | hm
    · exact Or.inl (by simp only [soddyCurvaturePlus]; linarith)
    · exact Or.inr (by simp only [soddyCurvatureMinus]; linarith)
  · rintro (rfl | rfl)
    · have : (soddyCurvaturePlus κ₁ κ₂ κ₃ - (κ₁ + κ₂ + κ₃)) ^ 2 - (2 * r) ^ 2 = 0 := by
        simp only [soddyCurvaturePlus]; ring
      linarith
    · have : (soddyCurvatureMinus κ₁ κ₂ κ₃ - (κ₁ + κ₂ + κ₃)) ^ 2 - (2 * r) ^ 2 = 0 := by
        simp only [soddyCurvatureMinus]; ring
      linarith

private def lorentzCofactorNormal (w₁ w₂ w₃ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![w₁ 1 * (w₂ 2 * w₃ 3 - w₂ 3 * w₃ 2) - w₁ 2 * (w₂ 1 * w₃ 3 - w₂ 3 * w₃ 1) +
      w₁ 3 * (w₂ 1 * w₃ 2 - w₂ 2 * w₃ 1),
    -(w₁ 0 * (w₂ 2 * w₃ 3 - w₂ 3 * w₃ 2) - w₁ 2 * (w₂ 0 * w₃ 3 - w₂ 3 * w₃ 0) +
      w₁ 3 * (w₂ 0 * w₃ 2 - w₂ 2 * w₃ 0)),
    w₁ 0 * (w₂ 1 * w₃ 3 - w₂ 3 * w₃ 1) - w₁ 1 * (w₂ 0 * w₃ 3 - w₂ 3 * w₃ 0) +
      w₁ 3 * (w₂ 0 * w₃ 1 - w₂ 1 * w₃ 0),
    w₁ 0 * (w₂ 1 * w₃ 2 - w₂ 2 * w₃ 1) - w₁ 1 * (w₂ 0 * w₃ 2 - w₂ 2 * w₃ 0) +
      w₁ 2 * (w₂ 0 * w₃ 1 - w₂ 1 * w₃ 0)]

private lemma lorentzInner_lorentzCofactorNormal_eq_zero_1 (w₁ w₂ w₃ : Fin 4 → ℝ) :
    lorentzInner w₁ (lorentzCofactorNormal w₁ w₂ w₃) = 0 := by
  simp only [lorentzCofactorNormal, lorentzInner_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue]
  ring

private lemma lorentzInner_lorentzCofactorNormal_eq_zero_2 (w₁ w₂ w₃ : Fin 4 → ℝ) :
    lorentzInner w₂ (lorentzCofactorNormal w₁ w₂ w₃) = 0 := by
  simp only [lorentzCofactorNormal, lorentzInner_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue]
  ring

private lemma lorentzInner_lorentzCofactorNormal_eq_zero_3 (w₁ w₂ w₃ : Fin 4 → ℝ) :
    lorentzInner w₃ (lorentzCofactorNormal w₁ w₂ w₃) = 0 := by
  simp only [lorentzCofactorNormal, lorentzInner_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue]
  ring

private lemma lorentzInner_lorentzCofactorNormal_self (w₁ w₂ w₃ : Fin 4 → ℝ) :
    lorentzInner (lorentzCofactorNormal w₁ w₂ w₃) (lorentzCofactorNormal w₁ w₂ w₃) =
      -(lorentzInner w₁ w₁ *
          (lorentzInner w₂ w₂ * lorentzInner w₃ w₃ - lorentzInner w₂ w₃ ^ 2) -
        lorentzInner w₁ w₂ *
          (lorentzInner w₁ w₂ * lorentzInner w₃ w₃ - lorentzInner w₂ w₃ * lorentzInner w₁ w₃) +
        lorentzInner w₁ w₃ *
          (lorentzInner w₁ w₂ * lorentzInner w₂ w₃ - lorentzInner w₂ w₂ * lorentzInner w₁ w₃)) := by
  simp only [lorentzCofactorNormal, lorentzInner_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue]
  ring

namespace OrientedGeneralizedCircle

private lemma soddyVec_norm_eq_one {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (h₂₃ : C₂.IsOrientedTangent C₃)
    (h₃₁ : C₃.IsOrientedTangent C₁) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    lorentzInner
      (C₁.toLorentzVec + C₂.toLorentzVec + C₃.toLorentzVec +
        sgn • lorentzCofactorNormal C₁.toLorentzVec C₂.toLorentzVec C₃.toLorentzVec)
      (C₁.toLorentzVec + C₂.toLorentzVec + C₃.toLorentzVec +
        sgn • lorentzCofactorNormal C₁.toLorentzVec C₂.toLorentzVec C₃.toLorentzVec) = 1 := by
  set n₀ := lorentzCofactorNormal C₁.toLorentzVec C₂.toLorentzVec C₃.toLorentzVec
  have hnn : lorentzInner n₀ n₀ = 4 := by
    rw [lorentzInner_lorentzCofactorNormal_self, lorentzInner_toLorentzVec_self,
      lorentzInner_toLorentzVec_self, lorentzInner_toLorentzVec_self,
      lorentzInner_of_tangent h₁₂, lorentzInner_of_tangent h₂₃, lorentzInner_of_tangent h₃₁.symm]
    norm_num
  have hexp : lorentzInner
      (C₁.toLorentzVec + C₂.toLorentzVec + C₃.toLorentzVec + sgn • n₀)
      (C₁.toLorentzVec + C₂.toLorentzVec + C₃.toLorentzVec + sgn • n₀) =
      lorentzInner C₁.toLorentzVec C₁.toLorentzVec +
      lorentzInner C₂.toLorentzVec C₂.toLorentzVec +
      lorentzInner C₃.toLorentzVec C₃.toLorentzVec +
      2 * lorentzInner C₁.toLorentzVec C₂.toLorentzVec +
      2 * lorentzInner C₂.toLorentzVec C₃.toLorentzVec +
      2 * lorentzInner C₁.toLorentzVec C₃.toLorentzVec +
      2 * sgn * (lorentzInner C₁.toLorentzVec n₀ +
        lorentzInner C₂.toLorentzVec n₀ + lorentzInner C₃.toLorentzVec n₀) +
      sgn ^ 2 * lorentzInner n₀ n₀ := by
    simp only [lorentzInner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexp, lorentzInner_toLorentzVec_self, lorentzInner_toLorentzVec_self,
    lorentzInner_toLorentzVec_self, lorentzInner_of_tangent h₁₂, lorentzInner_of_tangent h₂₃,
    lorentzInner_of_tangent h₃₁.symm,
    lorentzInner_lorentzCofactorNormal_eq_zero_1,
    lorentzInner_lorentzCofactorNormal_eq_zero_2,
    lorentzInner_lorentzCofactorNormal_eq_zero_3, hnn, hsgn]
  norm_num

private noncomputable def soddyCircleWithSign {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (h₂₃ : C₂.IsOrientedTangent C₃)
    (h₃₁ : C₃.IsOrientedTangent C₁) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    OrientedGeneralizedCircle :=
  ofLorentzVec
    (C₁.toLorentzVec + C₂.toLorentzVec + C₃.toLorentzVec +
      sgn • lorentzCofactorNormal C₁.toLorentzVec C₂.toLorentzVec C₃.toLorentzVec)
    (soddyVec_norm_eq_one h₁₂ h₂₃ h₃₁ sgn hsgn)

private lemma isDescartesConfig_soddyCircleWithSign {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (h₂₃ : C₂.IsOrientedTangent C₃)
    (h₃₁ : C₃.IsOrientedTangent C₁) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    IsDescartesConfig ![C₁, C₂, C₃, soddyCircleWithSign h₁₂ h₂₃ h₃₁ sgn hsgn] := by
  set n₀ := lorentzCofactorNormal C₁.toLorentzVec C₂.toLorentzVec C₃.toLorentzVec
  have hlin (u : Fin 4 → ℝ) :
      lorentzInner u (C₁.toLorentzVec + C₂.toLorentzVec + C₃.toLorentzVec + sgn • n₀) =
        lorentzInner u C₁.toLorentzVec + lorentzInner u C₂.toLorentzVec +
          lorentzInner u C₃.toLorentzVec + sgn * lorentzInner u n₀ := by
    simp only [lorentzInner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ht1 : C₁.IsOrientedTangent (soddyCircleWithSign h₁₂ h₂₃ h₃₁ sgn hsgn) := by
    rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, soddyCircleWithSign,
      toLorentzVec_ofLorentzVec, hlin, lorentzInner_toLorentzVec_self,
      lorentzInner_of_tangent h₁₂, lorentzInner_of_tangent h₃₁.symm,
      lorentzInner_lorentzCofactorNormal_eq_zero_1]
    norm_num
  have ht2 : C₂.IsOrientedTangent (soddyCircleWithSign h₁₂ h₂₃ h₃₁ sgn hsgn) := by
    rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, soddyCircleWithSign,
      toLorentzVec_ofLorentzVec, hlin, lorentzInner_of_tangent h₁₂.symm,
      lorentzInner_toLorentzVec_self, lorentzInner_of_tangent h₂₃,
      lorentzInner_lorentzCofactorNormal_eq_zero_2]
    norm_num
  have ht3 : C₃.IsOrientedTangent (soddyCircleWithSign h₁₂ h₂₃ h₃₁ sgn hsgn) := by
    rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, soddyCircleWithSign,
      toLorentzVec_ofLorentzVec, hlin, lorentzInner_of_tangent h₃₁,
      lorentzInner_of_tangent h₂₃.symm, lorentzInner_toLorentzVec_self,
      lorentzInner_lorentzCofactorNormal_eq_zero_3]
    norm_num
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h₁₂
  · exact h₃₁.symm
  · exact ht1
  · exact h₁₂.symm
  · exact absurd rfl hij
  · exact h₂₃
  · exact ht2
  · exact h₃₁
  · exact h₂₃.symm
  · exact absurd rfl hij
  · exact ht3
  · exact ht1.symm
  · exact ht2.symm
  · exact ht3.symm
  · exact absurd rfl hij

/-- First geometric Soddy partner circle `(w₁ + w₂ + w₃) + n₀` tangent to any three pairwise
compatibly tangent oriented generalized circles `C₁, C₂, C₃`. -/
noncomputable def soddyCirclePlus {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (h₂₃ : C₂.IsOrientedTangent C₃)
    (h₃₁ : C₃.IsOrientedTangent C₁) : OrientedGeneralizedCircle :=
  soddyCircleWithSign h₁₂ h₂₃ h₃₁ 1 (by norm_num)

/-- Second geometric Soddy partner circle `(w₁ + w₂ + w₃) - n₀` tangent to any three pairwise
compatibly tangent oriented generalized circles `C₁, C₂, C₃`. -/
noncomputable def soddyCircleMinus {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (h₂₃ : C₂.IsOrientedTangent C₃)
    (h₃₁ : C₃.IsOrientedTangent C₁) : OrientedGeneralizedCircle :=
  soddyCircleWithSign h₁₂ h₂₃ h₃₁ (-1) (by norm_num)

/-- `soddyCirclePlus` completes `(C₁, C₂, C₃)` to a Descartes configuration. -/
theorem isDescartesConfig_soddyCirclePlus {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (h₂₃ : C₂.IsOrientedTangent C₃)
    (h₃₁ : C₃.IsOrientedTangent C₁) :
    IsDescartesConfig ![C₁, C₂, C₃, soddyCirclePlus h₁₂ h₂₃ h₃₁] :=
  isDescartesConfig_soddyCircleWithSign h₁₂ h₂₃ h₃₁ 1 (by norm_num)

/-- `soddyCircleMinus` completes `(C₁, C₂, C₃)` to a Descartes configuration. -/
theorem isDescartesConfig_soddyCircleMinus {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (h₂₃ : C₂.IsOrientedTangent C₃)
    (h₃₁ : C₃.IsOrientedTangent C₁) :
    IsDescartesConfig ![C₁, C₂, C₃, soddyCircleMinus h₁₂ h₂₃ h₃₁] :=
  isDescartesConfig_soddyCircleWithSign h₁₂ h₂₃ h₃₁ (-1) (by norm_num)

end OrientedGeneralizedCircle

/-- Automatic nonnegativity of the Soddy radicand `κ₁ κ₂ + κ₂ κ₃ + κ₃ κ₁` for any three pairwise
compatibly tangent oriented generalized circles. -/
theorem radicand_nonneg_of_pairwise_isOrientedTangent {C₁ C₂ C₃ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (h₂₃ : C₂.IsOrientedTangent C₃)
    (h₃₁ : C₃.IsOrientedTangent C₁) :
    0 ≤ C₁.curvature * C₂.curvature + C₂.curvature * C₃.curvature +
      C₃.curvature * C₁.curvature := by
  let C₄ := OrientedGeneralizedCircle.soddyCirclePlus h₁₂ h₂₃ h₃₁
  have hdesc := descartes_curvature_eq
    (OrientedGeneralizedCircle.isDescartesConfig_soddyCirclePlus h₁₂ h₂₃ h₃₁)
  have heq : (fun i ↦ (![C₁, C₂, C₃, C₄] i).curvature) =
      ![C₁.curvature, C₂.curvature, C₃.curvature, C₄.curvature] := by
    funext i; fin_cases i <;> rfl
  rw [heq] at hdesc
  exact hdesc.radicand_nonneg

/-! ### Dual Descartes Configurations and Kaleidoscopic Soddy Reflection -/

namespace OrientedGeneralizedCircle

private lemma dualConfig_gram {C : Fin 4 → OrientedGeneralizedCircle}
    (hC : IsDescartesConfig C) :
    (descartesDualityMatrix * configMatrix C) * minkowskiMetricMatrix *
      (descartesDualityMatrix * configMatrix C)ᵀ = (-2 : ℝ) • descartesDualityMatrix := by
  rw [Matrix.transpose_mul, descartesDualityMatrix_transpose]
  calc (descartesDualityMatrix * configMatrix C) * minkowskiMetricMatrix *
          ((configMatrix C)ᵀ * descartesDualityMatrix)
      = descartesDualityMatrix *
          (configMatrix C * minkowskiMetricMatrix * (configMatrix C)ᵀ) *
          descartesDualityMatrix := by simp only [Matrix.mul_assoc]
    _ = descartesDualityMatrix * ((-2 : ℝ) • descartesDualityMatrix) *
          descartesDualityMatrix := by rw [configMatrix_gram hC]
    _ = (-2 : ℝ) • ((descartesDualityMatrix * descartesDualityMatrix) *
          descartesDualityMatrix) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (-2 : ℝ) • descartesDualityMatrix := by
        rw [descartesDualityMatrix_mul_self, Matrix.one_mul]

/-- The dual Descartes configuration $\mathcal{D} W$, whose $i$-th circle is orthogonal to the
three circles $C_j$ ($j \ne i$) and passes through their three pairwise tangency points. -/
noncomputable def dualConfig (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) (i : Fin 4) : OrientedGeneralizedCircle :=
  ofLorentzVec ((descartesDualityMatrix * configMatrix C) i) (by
    have h := congrFun (congrFun (dualConfig_gram hC) i) i
    rw [mul_minkowskiMetricMatrix_mul_transpose_apply] at h
    simpa [descartesDualityMatrix_apply] using h)

private lemma toLorentzVec_dualConfig_eq_mul (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) (i : Fin 4) :
    (dualConfig C hC i).toLorentzVec = (descartesDualityMatrix * configMatrix C) i := by
  simp [dualConfig]

@[simp]
theorem toLorentzVec_dualConfig (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) (i : Fin 4) :
    (dualConfig C hC i).toLorentzVec =
      ∑ j : Fin 4, descartesDualityMatrix i j • (C j).toLorentzVec := by
  rw [toLorentzVec_dualConfig_eq_mul]
  funext m
  simp only [configMatrix, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

private lemma configMatrix_dualConfig (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) :
    configMatrix (dualConfig C hC) = descartesDualityMatrix * configMatrix C := by
  refine Matrix.ext fun i j ↦ ?_
  change (dualConfig C hC i).toLorentzVec j = (descartesDualityMatrix * configMatrix C) i j
  rw [toLorentzVec_dualConfig_eq_mul]

/-- The dual of a Descartes configuration is again a Descartes configuration. -/
theorem isDescartesConfig_dualConfig (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) : IsDescartesConfig (dualConfig C hC) := by
  intro i j hij
  rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, toLorentzVec_dualConfig_eq_mul,
    toLorentzVec_dualConfig_eq_mul, ← mul_minkowskiMetricMatrix_mul_transpose_apply,
    dualConfig_gram hC, Matrix.smul_apply, descartesDualityMatrix_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij), smul_eq_mul]
  ring

/-- Curvature transformation law $\kappa(\mathcal{D} C) = \mathcal{D} \kappa(C)$. -/
@[simp]
theorem curvature_dualConfig (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) (i : Fin 4) :
    (dualConfig C hC i).curvature = (descartesDualityMatrix *ᵥ fun j ↦ (C j).curvature) i := by
  simp only [dualConfig, curvature_ofLorentzVec, configMatrix, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, toLorentzVec_two, toLorentzVec_three, Fin.sum_univ_four]
  ring

/-- Duality is involutive: applying `dualConfig` twice recovers `C`. -/
@[simp]
theorem dualConfig_dualConfig (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) :
    dualConfig (dualConfig C hC) (isDescartesConfig_dualConfig C hC) = C := by
  funext i
  apply toLorentzVec_injective
  change configMatrix (dualConfig (dualConfig C hC) (isDescartesConfig_dualConfig C hC)) i =
    configMatrix C i
  rw [configMatrix_dualConfig, configMatrix_dualConfig, ← Matrix.mul_assoc,
    descartesDualityMatrix_mul_self, Matrix.one_mul]

private lemma inversiveInner_dualConfig (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) (i j : Fin 4) :
    (dualConfig C hC i).inversiveInner (C j) = if i = j then -2 else 0 := by
  rw [inversiveInner_eq_lorentzInner, toLorentzVec_dualConfig_eq_mul]
  change lorentzInner ((descartesDualityMatrix * configMatrix C) i) ((configMatrix C) j) = _
  rw [← mul_minkowskiMetricMatrix_mul_transpose_apply]
  have hprod : (descartesDualityMatrix * configMatrix C) * minkowskiMetricMatrix *
      (configMatrix C)ᵀ = (-2 : ℝ) • 1 := by
    calc (descartesDualityMatrix * configMatrix C) * minkowskiMetricMatrix * (configMatrix C)ᵀ
        = descartesDualityMatrix *
            (configMatrix C * minkowskiMetricMatrix * (configMatrix C)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = descartesDualityMatrix * ((-2 : ℝ) • descartesDualityMatrix) := by
          rw [configMatrix_gram hC]
      _ = (-2 : ℝ) • 1 := by
          rw [Matrix.mul_smul, descartesDualityMatrix_mul_self]
  rw [hprod, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Each dual circle `dualConfig C hC i` is orthogonal to `C j` for `j ≠ i`. -/
theorem dualConfig_isOrthogonal (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) {i j : Fin 4} (hij : j ≠ i) :
    (dualConfig C hC i).IsOrthogonal (C j) := by
  rw [isOrthogonal_iff, inversiveInner_dualConfig, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij)]

/-- Each dual circle `dualConfig C hC i` passes through the tangency point of `C j` and `C k` for
all distinct `j, k ≠ i`. -/
theorem tangencyPoint_mem_dualConfig_locus (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) {i j k : Fin 4} (hij : j ≠ i) (hik : k ≠ i) (hjk : j ≠ k) :
    tangencyPoint (C j) (C k) ∈ (dualConfig C hC i).locus := by
  refine tangencyPoint_mem_locus_of_add_inversiveInner_eq_zero (hC hjk) (hC.ne_neg hjk) ?_
  rw [isOrthogonal_iff.mp (dualConfig_isOrthogonal C hC hij),
    isOrthogonal_iff.mp (dualConfig_isOrthogonal C hC hik), add_zero]

/-- Reflecting across the dual mirror `dualConfig C hC i` fixes the three complementary circles
`C j` (`j ≠ i`). -/
@[simp]
theorem reflectCircle_dualConfig_of_ne (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) {i j : Fin 4} (hij : j ≠ i) :
    reflectCircle (dualConfig C hC i) (C j) = C j :=
  (reflectCircle_eq_self_iff _ _).mpr (dualConfig_isOrthogonal C hC hij)

/-- Reflecting `C 3` across the dual mirror `dualConfig C hC 3` yields the Soddy partner circle
with Lorentz vector `2 • (C 0 + C 1 + C 2) - C 3`. -/
theorem toLorentzVec_reflectCircle_dualConfig_three (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) :
    (reflectCircle (dualConfig C hC 3) (C 3)).toLorentzVec =
      (2 : ℝ) • ((C 0).toLorentzVec + (C 1).toLorentzVec + (C 2).toLorentzVec) -
        (C 3).toLorentzVec := by
  rw [toLorentzVec_reflectCircle, inversiveInner_dualConfig,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), toLorentzVec_dualConfig]
  funext m
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    descartesDualityMatrix_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Curvature of the kaleidoscopic Soddy partner `reflectCircle (dualConfig C hC 3) (C 3)`:
`2 * (κ₀ + κ₁ + κ₂) - κ₃`. -/
@[simp]
theorem reflectCircle_dualConfig_three (C : Fin 4 → OrientedGeneralizedCircle)
    (hC : IsDescartesConfig C) :
    (reflectCircle (dualConfig C hC 3) (C 3)).curvature =
      2 * ((C 0).curvature + (C 1).curvature + (C 2).curvature) - (C 3).curvature := by
  have hv := toLorentzVec_reflectCircle_dualConfig_three C hC
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  simp only [toLorentzVec_two, toLorentzVec_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h2 h3
  linarith

/-! ### Pappus Mirror and Bi-Infinite Pappus Chain -/

/-- The *Pappus mirror* `(w₂ - w₁) / 2` associated with two compatibly tangent generalized circles
`C₁` and `C₂`. -/
noncomputable def pappusMirror {C₁ C₂ : OrientedGeneralizedCircle}
    (h : C₁.IsOrientedTangent C₂) : OrientedGeneralizedCircle :=
  ofLorentzVec ((2⁻¹ : ℝ) • (C₂.toLorentzVec - C₁.toLorentzVec)) (by
    have hexp : lorentzInner ((2⁻¹ : ℝ) • (C₂.toLorentzVec - C₁.toLorentzVec))
        ((2⁻¹ : ℝ) • (C₂.toLorentzVec - C₁.toLorentzVec)) =
        (4⁻¹ : ℝ) * (lorentzInner C₂.toLorentzVec C₂.toLorentzVec -
          2 * lorentzInner C₁.toLorentzVec C₂.toLorentzVec +
          lorentzInner C₁.toLorentzVec C₁.toLorentzVec) := by
      simp only [lorentzInner_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hexp, lorentzInner_toLorentzVec_self, lorentzInner_toLorentzVec_self,
      lorentzInner_of_tangent h]
    norm_num)

@[simp]
theorem toLorentzVec_pappusMirror {C₁ C₂ : OrientedGeneralizedCircle}
    (h : C₁.IsOrientedTangent C₂) :
    (pappusMirror h).toLorentzVec = (2⁻¹ : ℝ) • (C₂.toLorentzVec - C₁.toLorentzVec) := by
  simp [pappusMirror]

/-- Reflecting `C₁` across `pappusMirror h` produces `C₂`. -/
@[simp]
theorem reflectCircle_pappusMirror_left {C₁ C₂ : OrientedGeneralizedCircle}
    (h : C₁.IsOrientedTangent C₂) :
    reflectCircle (pappusMirror h) C₁ = C₂ := by
  apply toLorentzVec_injective
  have hinner : (pappusMirror h).inversiveInner C₁ = -1 := by
    rw [inversiveInner_eq_lorentzInner, toLorentzVec_pappusMirror]
    have hexp : lorentzInner ((2⁻¹ : ℝ) • (C₂.toLorentzVec - C₁.toLorentzVec)) C₁.toLorentzVec =
        (2⁻¹ : ℝ) * (lorentzInner C₁.toLorentzVec C₂.toLorentzVec -
          lorentzInner C₁.toLorentzVec C₁.toLorentzVec) := by
      simp only [lorentzInner_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hexp, lorentzInner_of_tangent h, lorentzInner_toLorentzVec_self]
    norm_num
  rw [toLorentzVec_reflectCircle, hinner, toLorentzVec_pappusMirror]
  funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Reflecting `C₂` across `pappusMirror h` produces `C₁`. -/
@[simp]
theorem reflectCircle_pappusMirror_right {C₁ C₂ : OrientedGeneralizedCircle}
    (h : C₁.IsOrientedTangent C₂) :
    reflectCircle (pappusMirror h) C₂ = C₁ := by
  have key := congrArg (reflectCircle (pappusMirror h)) (reflectCircle_pappusMirror_left h)
  rwa [reflectCircle_reflectCircle, eq_comm] at key

/-- Every generalized circle `B` compatibly tangent to both `C₁` and `C₂` is orthogonal to
`pappusMirror h` (and therefore fixed by `reflectCircle (pappusMirror h)`). -/
theorem pappusMirror_isOrthogonal_of_tangent {C₁ C₂ B : OrientedGeneralizedCircle}
    (h : C₁.IsOrientedTangent C₂)
    (h₁ : C₁.IsOrientedTangent B) (h₂ : C₂.IsOrientedTangent B) :
    (pappusMirror h).IsOrthogonal B := by
  rw [isOrthogonal_iff, inversiveInner_eq_lorentzInner, toLorentzVec_pappusMirror]
  have hexp : lorentzInner ((2⁻¹ : ℝ) • (C₂.toLorentzVec - C₁.toLorentzVec)) B.toLorentzVec =
      (2⁻¹ : ℝ) * (lorentzInner C₂.toLorentzVec B.toLorentzVec -
        lorentzInner C₁.toLorentzVec B.toLorentzVec) := by
    simp only [lorentzInner_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [hexp, lorentzInner_of_tangent h₂, lorentzInner_of_tangent h₁]
  norm_num

/-- Reflecting across `pappusMirror h` maps circles compatibly tangent to `C₁` to circles
compatibly tangent to `C₂`. -/
@[simp]
theorem isOrientedTangent_reflect_pappusMirror_right_iff
    {C₁ C₂ : OrientedGeneralizedCircle} (h : C₁.IsOrientedTangent C₂)
    (C : OrientedGeneralizedCircle) :
    (reflectCircle (pappusMirror h) C).IsOrientedTangent C₂ ↔ C.IsOrientedTangent C₁ := by
  calc (reflectCircle (pappusMirror h) C).IsOrientedTangent C₂
      ↔ (reflectCircle (pappusMirror h) C).IsOrientedTangent
          (reflectCircle (pappusMirror h) C₁) := by rw [reflectCircle_pappusMirror_left]
    _ ↔ C.IsOrientedTangent C₁ := isOrientedTangent_reflectCircle_iff _ _ _

/-- Reflecting across `pappusMirror h` maps circles compatibly tangent to `C₂` to circles
compatibly tangent to `C₁`. -/
@[simp]
theorem isOrientedTangent_reflect_pappusMirror_left_iff
    {C₁ C₂ : OrientedGeneralizedCircle} (h : C₁.IsOrientedTangent C₂)
    (C : OrientedGeneralizedCircle) :
    (reflectCircle (pappusMirror h) C).IsOrientedTangent C₁ ↔ C.IsOrientedTangent C₂ := by
  calc (reflectCircle (pappusMirror h) C).IsOrientedTangent C₁
      ↔ (reflectCircle (pappusMirror h) C).IsOrientedTangent
          (reflectCircle (pappusMirror h) C₂) := by rw [reflectCircle_pappusMirror_right]
    _ ↔ C.IsOrientedTangent C₂ := isOrientedTangent_reflectCircle_iff _ _ _

/-- Mirror-symmetry characterization of `pappusMirror h` on tangent hierarchies:
`C₂.IsOrientedTangent (reflectCircle (pappusMirror h) C) ↔ C₁.IsOrientedTangent C`. -/
@[simp]
theorem pappusMirror_isOrientedTangent_left_iff
    {C₁ C₂ : OrientedGeneralizedCircle} (h : C₁.IsOrientedTangent C₂)
    (C : OrientedGeneralizedCircle) :
    C₂.IsOrientedTangent (reflectCircle (pappusMirror h) C) ↔ C₁.IsOrientedTangent C := by
  rw [isOrientedTangent_comm, isOrientedTangent_reflect_pappusMirror_right_iff h C,
    isOrientedTangent_comm]

private noncomputable def pappusChainVec (C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle) (n : ℤ) :
    Fin 4 → ℝ :=
  B₀.toLorentzVec + (n : ℝ) • (B₁.toLorentzVec - B₀.toLorentzVec -
      (C₁.toLorentzVec + C₂.toLorentzVec)) +
    ((n : ℝ) ^ 2) • (C₁.toLorentzVec + C₂.toLorentzVec)

private lemma pappusChainVec_norm_eq_one {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) (n : ℤ) :
    lorentzInner (pappusChainVec C₁ C₂ B₀ B₁ n) (pappusChainVec C₁ C₂ B₀ B₁ n) = 1 := by
  have hexp : lorentzInner (pappusChainVec C₁ C₂ B₀ B₁ n) (pappusChainVec C₁ C₂ B₀ B₁ n) =
      lorentzInner B₀.toLorentzVec B₀.toLorentzVec +
      (n : ℝ) * (2 * lorentzInner B₀.toLorentzVec B₁.toLorentzVec -
        2 * lorentzInner B₀.toLorentzVec B₀.toLorentzVec -
        2 * lorentzInner C₁.toLorentzVec B₀.toLorentzVec -
        2 * lorentzInner C₂.toLorentzVec B₀.toLorentzVec) +
      (n : ℝ) ^ 2 * (lorentzInner B₁.toLorentzVec B₁.toLorentzVec +
        lorentzInner B₀.toLorentzVec B₀.toLorentzVec -
        2 * lorentzInner B₀.toLorentzVec B₁.toLorentzVec -
        2 * lorentzInner C₁.toLorentzVec B₁.toLorentzVec -
        2 * lorentzInner C₂.toLorentzVec B₁.toLorentzVec +
        4 * lorentzInner C₁.toLorentzVec B₀.toLorentzVec +
        4 * lorentzInner C₂.toLorentzVec B₀.toLorentzVec +
        lorentzInner C₁.toLorentzVec C₁.toLorentzVec +
        2 * lorentzInner C₁.toLorentzVec C₂.toLorentzVec +
        lorentzInner C₂.toLorentzVec C₂.toLorentzVec) +
      2 * (n : ℝ) ^ 3 *
        (lorentzInner C₁.toLorentzVec B₁.toLorentzVec +
          lorentzInner C₂.toLorentzVec B₁.toLorentzVec -
          lorentzInner C₁.toLorentzVec B₀.toLorentzVec -
          lorentzInner C₂.toLorentzVec B₀.toLorentzVec -
          lorentzInner C₁.toLorentzVec C₁.toLorentzVec -
          2 * lorentzInner C₁.toLorentzVec C₂.toLorentzVec -
          lorentzInner C₂.toLorentzVec C₂.toLorentzVec) +
      (n : ℝ) ^ 4 *
        (lorentzInner C₁.toLorentzVec C₁.toLorentzVec +
          2 * lorentzInner C₁.toLorentzVec C₂.toLorentzVec +
          lorentzInner C₂.toLorentzVec C₂.toLorentzVec) := by
    simp only [pappusChainVec, lorentzInner_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hexp, lorentzInner_toLorentzVec_self, lorentzInner_toLorentzVec_self,
    lorentzInner_toLorentzVec_self, lorentzInner_toLorentzVec_self,
    lorentzInner_of_tangent h₁₂, lorentzInner_of_tangent hB₀₁, lorentzInner_of_tangent hB₀₂,
    lorentzInner_of_tangent hB₁₁, lorentzInner_of_tangent hB₁₂, lorentzInner_of_tangent hB₀₁']
  ring

/-- Bi-infinite *Pappus chain* `n ↦ B_n` (`n : ℤ`) generated from two compatibly tangent boundary
circles `C₁, C₂` and consecutive initial chain circles `B₀, B₁` tangent to both `C₁` and `C₂`. -/
noncomputable def pappusChain {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) (n : ℤ) : OrientedGeneralizedCircle :=
  ofLorentzVec (pappusChainVec C₁ C₂ B₀ B₁ n)
    (pappusChainVec_norm_eq_one h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n)

@[simp]
theorem toLorentzVec_pappusChain {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) (n : ℤ) :
    (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n).toLorentzVec =
      B₀.toLorentzVec + (n : ℝ) • (B₁.toLorentzVec - B₀.toLorentzVec -
          (C₁.toLorentzVec + C₂.toLorentzVec)) +
        ((n : ℝ) ^ 2) • (C₁.toLorentzVec + C₂.toLorentzVec) := by
  simp [pappusChain, pappusChainVec]

@[simp]
theorem pappusChain_zero {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) :
    pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' 0 = B₀ := by
  apply toLorentzVec_injective
  simp

@[simp]
theorem pappusChain_one {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) :
    pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' 1 = B₁ := by
  apply toLorentzVec_injective
  funext i; simp only [toLorentzVec_pappusChain, Int.cast_one, one_pow, one_smul, Pi.add_apply,
    Pi.sub_apply]; ring

/-- Second-order linear recurrence `b_{n+1} = 2(w₁ + w₂ + b_n) - b_{n-1}` of the Pappus chain. -/
theorem toLorentzVec_pappusChain_add_one {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) (n : ℤ) :
    (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' (n + 1)).toLorentzVec =
      (2 : ℝ) • (C₁.toLorentzVec + C₂.toLorentzVec +
          (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n).toLorentzVec) -
        (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' (n - 1)).toLorentzVec := by
  funext i
  simp only [toLorentzVec_pappusChain, Int.cast_add, Int.cast_sub, Int.cast_one, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every circle in `pappusChain` is compatibly tangent to `C₁`. -/
theorem isOrientedTangent_left_pappusChain {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) (n : ℤ) :
    C₁.IsOrientedTangent (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n) := by
  rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, toLorentzVec_pappusChain]
  have hexp : lorentzInner C₁.toLorentzVec
      (B₀.toLorentzVec + (n : ℝ) • (B₁.toLorentzVec - B₀.toLorentzVec -
          (C₁.toLorentzVec + C₂.toLorentzVec)) +
        ((n : ℝ) ^ 2) • (C₁.toLorentzVec + C₂.toLorentzVec)) =
      lorentzInner C₁.toLorentzVec B₀.toLorentzVec +
      (n : ℝ) * (lorentzInner C₁.toLorentzVec B₁.toLorentzVec -
        lorentzInner C₁.toLorentzVec B₀.toLorentzVec -
        lorentzInner C₁.toLorentzVec C₁.toLorentzVec -
        lorentzInner C₁.toLorentzVec C₂.toLorentzVec) +
      (n : ℝ) ^ 2 * (lorentzInner C₁.toLorentzVec C₁.toLorentzVec +
        lorentzInner C₁.toLorentzVec C₂.toLorentzVec) := by
    simp only [lorentzInner_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp, lorentzInner_toLorentzVec_self, lorentzInner_of_tangent h₁₂,
    lorentzInner_of_tangent hB₀₁, lorentzInner_of_tangent hB₁₁]
  ring

/-- Every circle in `pappusChain` is compatibly tangent to `C₂`. -/
theorem isOrientedTangent_right_pappusChain {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) (n : ℤ) :
    C₂.IsOrientedTangent (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n) := by
  rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, toLorentzVec_pappusChain]
  have hexp : lorentzInner C₂.toLorentzVec
      (B₀.toLorentzVec + (n : ℝ) • (B₁.toLorentzVec - B₀.toLorentzVec -
          (C₁.toLorentzVec + C₂.toLorentzVec)) +
        ((n : ℝ) ^ 2) • (C₁.toLorentzVec + C₂.toLorentzVec)) =
      lorentzInner C₂.toLorentzVec B₀.toLorentzVec +
      (n : ℝ) * (lorentzInner C₂.toLorentzVec B₁.toLorentzVec -
        lorentzInner C₂.toLorentzVec B₀.toLorentzVec -
        lorentzInner C₁.toLorentzVec C₂.toLorentzVec -
        lorentzInner C₂.toLorentzVec C₂.toLorentzVec) +
      (n : ℝ) ^ 2 * (lorentzInner C₁.toLorentzVec C₂.toLorentzVec +
        lorentzInner C₂.toLorentzVec C₂.toLorentzVec) := by
    simp only [lorentzInner_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp, lorentzInner_toLorentzVec_self, lorentzInner_of_tangent h₁₂,
    lorentzInner_of_tangent hB₀₂, lorentzInner_of_tangent hB₁₂]
  ring

/-- Consecutive circles `B_n` and `B_{n+1}` in `pappusChain` are compatibly tangent. -/
theorem pappusChain_isOrientedTangent_succ {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) (n : ℤ) :
    (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n).IsOrientedTangent
      (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' (n + 1)) := by
  set B := pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁'
  have hn := lorentzInner_toLorentzVec_self (B n)
  have hn1 := lorentzInner_toLorentzVec_self (B (n + 1))
  have hdiff_eq : (B (n + 1)).toLorentzVec - (B n).toLorentzVec =
      (B₁.toLorentzVec - B₀.toLorentzVec - (C₁.toLorentzVec + C₂.toLorentzVec)) +
        (2 * (n : ℝ) + 1) • (C₁.toLorentzVec + C₂.toLorentzVec) := by
    funext i
    simp only [B, toLorentzVec_pappusChain, Int.cast_add, Int.cast_one, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiff_norm : lorentzInner ((B (n + 1)).toLorentzVec - (B n).toLorentzVec)
      ((B (n + 1)).toLorentzVec - (B n).toLorentzVec) = 4 := by
    rw [hdiff_eq]
    set s := 2 * (n : ℝ)
    have hexp : lorentzInner
        ((B₁.toLorentzVec - B₀.toLorentzVec - (C₁.toLorentzVec + C₂.toLorentzVec)) +
          (s + 1) • (C₁.toLorentzVec + C₂.toLorentzVec))
        ((B₁.toLorentzVec - B₀.toLorentzVec - (C₁.toLorentzVec + C₂.toLorentzVec)) +
          (s + 1) • (C₁.toLorentzVec + C₂.toLorentzVec)) =
        lorentzInner B₁.toLorentzVec B₁.toLorentzVec +
        lorentzInner B₀.toLorentzVec B₀.toLorentzVec -
        2 * lorentzInner B₀.toLorentzVec B₁.toLorentzVec +
        2 * s * (lorentzInner C₁.toLorentzVec B₁.toLorentzVec +
          lorentzInner C₂.toLorentzVec B₁.toLorentzVec -
          lorentzInner C₁.toLorentzVec B₀.toLorentzVec -
          lorentzInner C₂.toLorentzVec B₀.toLorentzVec) +
        s ^ 2 * (lorentzInner C₁.toLorentzVec C₁.toLorentzVec +
          2 * lorentzInner C₁.toLorentzVec C₂.toLorentzVec +
          lorentzInner C₂.toLorentzVec C₂.toLorentzVec) := by
      simp only [lorentzInner_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, lorentzInner_toLorentzVec_self, lorentzInner_toLorentzVec_self,
      lorentzInner_toLorentzVec_self, lorentzInner_toLorentzVec_self,
      lorentzInner_of_tangent h₁₂, lorentzInner_of_tangent hB₀₁, lorentzInner_of_tangent hB₀₂,
      lorentzInner_of_tangent hB₁₁, lorentzInner_of_tangent hB₁₂, lorentzInner_of_tangent hB₀₁']
    ring
  have hrel : lorentzInner ((B (n + 1)).toLorentzVec - (B n).toLorentzVec)
      ((B (n + 1)).toLorentzVec - (B n).toLorentzVec) =
      lorentzInner (B (n + 1)).toLorentzVec (B (n + 1)).toLorentzVec +
      lorentzInner (B n).toLorentzVec (B n).toLorentzVec -
      2 * lorentzInner (B n).toLorentzVec (B (n + 1)).toLorentzVec := by
    simp only [lorentzInner_apply, Pi.sub_apply]; ring
  rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner]
  linarith

/-- Every consecutive tangency point `tangencyPoint (B n) (B (n + 1))` of a Pappus chain lies on
the locus of `pappusMirror h₁₂`. -/
theorem tangencyPoint_pappusChain_mem_pappusMirror_locus {C₁ C₂ B₀ B₁ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂)
    (hB₀₁ : C₁.IsOrientedTangent B₀) (hB₀₂ : C₂.IsOrientedTangent B₀)
    (hB₁₁ : C₁.IsOrientedTangent B₁) (hB₁₂ : C₂.IsOrientedTangent B₁)
    (hB₀₁' : B₀.IsOrientedTangent B₁) (n : ℤ) :
    tangencyPoint (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n)
      (pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' (n + 1)) ∈ (pappusMirror h₁₂).locus := by
  have htan := pappusChain_isOrientedTangent_succ h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n
  have hne := ne_neg_of_triple_isOrientedTangent
    (isOrientedTangent_left_pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n).symm
    (isOrientedTangent_left_pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' (n + 1)).symm
  have horth1 := pappusMirror_isOrthogonal_of_tangent h₁₂
    (isOrientedTangent_left_pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n)
    (isOrientedTangent_right_pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' n)
  have horth2 := pappusMirror_isOrthogonal_of_tangent h₁₂
    (isOrientedTangent_left_pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' (n + 1))
    (isOrientedTangent_right_pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁' (n + 1))
  refine tangencyPoint_mem_locus_of_add_inversiveInner_eq_zero htan hne ?_
  rw [isOrthogonal_iff.mp horth1, isOrthogonal_iff.mp horth2, add_zero]

/-- Existence of initial consecutive Pappus-chain circles `(B₀, B₁)` for any two distinct
compatibly tangent oriented generalized circles `C₁, C₂` (`C₁ ≠ C₂.neg`), showing the preconditions
of `pappusChain` are always jointly inhabited. -/
theorem exists_pappusChain_seed {C₁ C₂ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (hne : C₁ ≠ C₂.neg) :
    ∃ B₀ B₁ : OrientedGeneralizedCircle,
      C₁.IsOrientedTangent B₀ ∧ C₂.IsOrientedTangent B₀ ∧
      C₁.IsOrientedTangent B₁ ∧ C₂.IsOrientedTangent B₁ ∧
      B₀.IsOrientedTangent B₁ := by
  set w₁ := C₁.toLorentzVec
  set w₂ := C₂.toLorentzVec
  set s := w₁ + w₂
  set d := w₂ - w₁
  have hw₁ := lorentzInner_toLorentzVec_self C₁
  have hw₂ := lorentzInner_toLorentzVec_self C₂
  have hw₁₂ : lorentzInner w₁ w₂ = -1 := lorentzInner_of_tangent h₁₂
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hne
    apply toLorentzVec_injective
    funext i
    have hi := congrFun hs0 i
    simp only [s, w₁, w₂, Pi.add_apply, Pi.zero_apply] at hi
    rw [toLorentzVec_neg, Pi.neg_apply]
    linarith
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hs_ne
  let e : Fin 4 → ℝ := fun i ↦ if i = k then (if k = 3 then -1 else 1) else 0
  have hes : lorentzInner e s = s k := by
    fin_cases k <;> simp [e, lorentzInner_apply]
  set u : Fin 4 → ℝ := (-2 / s k) • e
  have hsu : lorentzInner s u = -2 := by
    have h1 : lorentzInner s u = (-2 / s k) * lorentzInner s e := by
      simp only [u, lorentzInner_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, lorentzInner_comm s e, hes, div_mul_cancel₀ _ hk]
  have hss : lorentzInner s s = 0 := by
    have hexp : lorentzInner s s =
        lorentzInner w₁ w₁ + 2 * lorentzInner w₁ w₂ + lorentzInner w₂ w₂ := by
      simp only [s, lorentzInner_apply, Pi.add_apply]; ring
    rw [hexp, hw₁, hw₂, hw₁₂]; norm_num
  have hdd : lorentzInner d d = 4 := by
    have hexp : lorentzInner d d =
        lorentzInner w₂ w₂ - 2 * lorentzInner w₁ w₂ + lorentzInner w₁ w₁ := by
      simp only [d, lorentzInner_apply, Pi.sub_apply]; ring
    rw [hexp, hw₁, hw₂, hw₁₂]; norm_num
  have hsd : lorentzInner s d = 0 := by
    have hexp : lorentzInner s d = lorentzInner w₂ w₂ - lorentzInner w₁ w₁ := by
      simp only [s, d, lorentzInner_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [hexp, hw₁, hw₂, sub_self]
  set u' : Fin 4 → ℝ := u - (lorentzInner d u / 4) • d
  have hsu' : lorentzInner s u' = -2 := by
    have hexp : lorentzInner s u' =
        lorentzInner s u - (lorentzInner d u / 4) * lorentzInner s d := by
      simp only [u', lorentzInner_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, hsd, mul_zero, sub_zero, hsu]
  have hdu' : lorentzInner d u' = 0 := by
    have hexp : lorentzInner d u' =
        lorentzInner d u - (lorentzInner d u / 4) * lorentzInner d d := by
      simp only [u', lorentzInner_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, hdd]; ring
  set b₀ : Fin 4 → ℝ := u' + ((lorentzInner u' u' - 1) / 4) • s
  have hsb₀ : lorentzInner s b₀ = -2 := by
    have hexp : lorentzInner s b₀ =
        lorentzInner s u' + ((lorentzInner u' u' - 1) / 4) * lorentzInner s s := by
      simp only [b₀, lorentzInner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, hss, mul_zero, add_zero, hsu']
  have hdb₀ : lorentzInner d b₀ = 0 := by
    have hexp : lorentzInner d b₀ =
        lorentzInner d u' + ((lorentzInner u' u' - 1) / 4) * lorentzInner d s := by
      simp only [b₀, lorentzInner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, lorentzInner_comm d s, hsd, mul_zero, add_zero, hdu']
  have hb₀_norm : lorentzInner b₀ b₀ = 1 := by
    have hexp : lorentzInner b₀ b₀ =
        lorentzInner u' u' + 2 * ((lorentzInner u' u' - 1) / 4) * lorentzInner s u' +
          ((lorentzInner u' u' - 1) / 4) ^ 2 * lorentzInner s s := by
      simp only [b₀, lorentzInner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, hss, hsu']; ring
  set t : Fin 4 → ℝ := (2⁻¹ : ℝ) • lorentzCofactorNormal s d b₀
  have hst : lorentzInner s t = 0 := by
    have hexp : lorentzInner s t = (2⁻¹ : ℝ) * lorentzInner s (lorentzCofactorNormal s d b₀) := by
      simp only [t, lorentzInner_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, lorentzInner_lorentzCofactorNormal_eq_zero_1, mul_zero]
  have hdt : lorentzInner d t = 0 := by
    have hexp : lorentzInner d t = (2⁻¹ : ℝ) * lorentzInner d (lorentzCofactorNormal s d b₀) := by
      simp only [t, lorentzInner_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, lorentzInner_lorentzCofactorNormal_eq_zero_2, mul_zero]
  have hb₀t : lorentzInner b₀ t = 0 := by
    have hexp : lorentzInner b₀ t =
        (2⁻¹ : ℝ) * lorentzInner b₀ (lorentzCofactorNormal s d b₀) := by
      simp only [t, lorentzInner_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, lorentzInner_lorentzCofactorNormal_eq_zero_3, mul_zero]
  have htt : lorentzInner t t = 4 := by
    have hexp : lorentzInner t t =
        (4⁻¹ : ℝ) *
          lorentzInner (lorentzCofactorNormal s d b₀) (lorentzCofactorNormal s d b₀) := by
      simp only [t, lorentzInner_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, lorentzInner_lorentzCofactorNormal_self, hss, hsd, hsb₀, hdd, hdb₀, hb₀_norm]
    norm_num
  set b₁ : Fin 4 → ℝ := b₀ + t + s
  have hb₁_norm : lorentzInner b₁ b₁ = 1 := by
    have hexp : lorentzInner b₁ b₁ =
        lorentzInner b₀ b₀ + lorentzInner t t + lorentzInner s s +
          2 * lorentzInner b₀ t + 2 * lorentzInner s b₀ + 2 * lorentzInner s t := by
      simp only [b₁, lorentzInner_apply, Pi.add_apply]; ring
    rw [hexp, hb₀_norm, htt, hss, hb₀t, hsb₀, hst]; norm_num
  have hsb₁ : lorentzInner s b₁ = -2 := by
    have hexp : lorentzInner s b₁ = lorentzInner s b₀ + lorentzInner s t + lorentzInner s s := by
      simp only [b₁, lorentzInner_apply, Pi.add_apply]; ring
    rw [hexp, hsb₀, hst, hss]; norm_num
  have hdb₁ : lorentzInner d b₁ = 0 := by
    have hexp : lorentzInner d b₁ = lorentzInner d b₀ + lorentzInner d t + lorentzInner s d := by
      simp only [b₁, lorentzInner_apply, Pi.add_apply]; ring
    rw [hexp, hdb₀, hdt, hsd]; norm_num
  have hb₀b₁ : lorentzInner b₀ b₁ = -1 := by
    have hexp : lorentzInner b₀ b₁ =
        lorentzInner b₀ b₀ + lorentzInner b₀ t + lorentzInner s b₀ := by
      simp only [b₁, lorentzInner_apply, Pi.add_apply]; ring
    rw [hexp, hb₀_norm, hb₀t, hsb₀]; norm_num
  refine ⟨ofLorentzVec b₀ hb₀_norm, ofLorentzVec b₁ hb₁_norm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, toLorentzVec_ofLorentzVec]
    have hw : lorentzInner w₁ b₀ = (lorentzInner s b₀ - lorentzInner d b₀) / 2 := by
      simp only [s, d, lorentzInner_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [hw, hsb₀, hdb₀]; norm_num
  · rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, toLorentzVec_ofLorentzVec]
    have hw : lorentzInner w₂ b₀ = (lorentzInner s b₀ + lorentzInner d b₀) / 2 := by
      simp only [s, d, lorentzInner_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [hw, hsb₀, hdb₀]; norm_num
  · rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, toLorentzVec_ofLorentzVec]
    have hw : lorentzInner w₁ b₁ = (lorentzInner s b₁ - lorentzInner d b₁) / 2 := by
      simp only [s, d, lorentzInner_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [hw, hsb₁, hdb₁]; norm_num
  · rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, toLorentzVec_ofLorentzVec]
    have hw : lorentzInner w₂ b₁ = (lorentzInner s b₁ + lorentzInner d b₁) / 2 := by
      simp only [s, d, lorentzInner_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [hw, hsb₁, hdb₁]; norm_num
  · rw [isOrientedTangent_iff, inversiveInner_eq_lorentzInner, toLorentzVec_ofLorentzVec,
      toLorentzVec_ofLorentzVec]
    exact hb₀b₁

/-- Every pair of distinct compatibly tangent oriented generalized circles `C₁, C₂` (`C₁ ≠ C₂.neg`)
admits a bi-infinite Pappus chain `B : ℤ → OrientedGeneralizedCircle` whose circles are all
compatibly tangent to `C₁` and `C₂`, with consecutive circles tangent and consecutive tangency
points lying on `pappusMirror h₁₂`. -/
theorem exists_pappusChain {C₁ C₂ : OrientedGeneralizedCircle}
    (h₁₂ : C₁.IsOrientedTangent C₂) (hne : C₁ ≠ C₂.neg) :
    ∃ B : ℤ → OrientedGeneralizedCircle,
      (∀ n : ℤ, C₁.IsOrientedTangent (B n)) ∧
      (∀ n : ℤ, C₂.IsOrientedTangent (B n)) ∧
      (∀ n : ℤ, (B n).IsOrientedTangent (B (n + 1))) ∧
      (∀ n : ℤ, tangencyPoint (B n) (B (n + 1)) ∈ (pappusMirror h₁₂).locus) := by
  obtain ⟨B₀, B₁, hB₀₁, hB₀₂, hB₁₁, hB₁₂, hB₀₁'⟩ := exists_pappusChain_seed h₁₂ hne
  exact ⟨pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁',
    isOrientedTangent_left_pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁',
    isOrientedTangent_right_pappusChain h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁',
    pappusChain_isOrientedTangent_succ h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁',
    tangencyPoint_pappusChain_mem_pappusMirror_locus h₁₂ hB₀₁ hB₀₂ hB₁₁ hB₁₂ hB₀₁'⟩

end OrientedGeneralizedCircle

end EuclideanGeometry
