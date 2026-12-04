module

public import PaperLib.LinearAlgebra.Tensor.BipartiteEinstein
public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Unitarily Invariant Tensor Seminorms and Normalized Tensor Norms

This module develops unitarily invariant seminorms and normalized tensor norms on bipartite
order-`(M + N)` real and complex Euclidean tensors `BipartiteTensor 𝕜 I J`, building on
`PaperLib.LinearAlgebra.Tensor.BipartiteEinstein` and `TauCeti.UnitarilyInvariantSeminorm`.

1. **Unitarily invariant tensor seminorms** (`TensorSeminorm`, `tensorNorm`): pullback of
   `TauCeti.UnitarilyInvariantSeminorm` along the Euclidean operator unfolding `toEuclideanLin`,
   with seminorm axioms, conjugate-transpose invariance (`tensorNorm_conjTranspose`), two-sided
   unitary invariance (`tensorNorm_unitary_mul`, `tensorNorm_mul_unitary`), orthogonal-projection
   contraction (`tensorNorm_isProj_mul_le`, `tensorNorm_mul_isProj_le`,
   `tensorNorm_isProj_mul_isProj_le`), Lipschitz continuity (`continuous_tensorNorm`), and Borel
   measurability (`measurable_tensorNorm`).
2. **Normalized unitarily invariant tensor norms** (`IsNormalizedTensorNorm`): `Prop`-valued class
   requiring unit value on unit rank-one tensors `rankOne u v`, implying operator-norm domination
   (`opNorm_le_tensorNorm`), definiteness (`tensorNorm_eq_zero_iff`, `tensorNorm_pos_of_ne_zero`),
   and submultiplicativity (`tensorNorm_mul_le`, `tensorNorm_mul_le_left`,
   `tensorNorm_mul_le_right`).
3. **Canonical tensor norm families**: `opTensorSeminorm`, `frobeniusTensorSeminorm`,
   `nuclearTensorSeminorm`, `kyFanTensorSeminorm`, and `schattenTensorSeminorm`, together with
   `IsNormalizedTensorNorm` instances and exact evaluations on `orderFourHermitianWitness`.

## Main declarations

* `BipartiteTensor.TensorSeminorm`, `BipartiteTensor.tensorNorm`: unitarily invariant seminorms on
  `BipartiteTensor 𝕜 I J`.
* `BipartiteTensor.tensorNorm_conjTranspose`, `BipartiteTensor.tensorNorm_unitary_mul`,
  `BipartiteTensor.tensorNorm_mul_unitary`: conjugate-transpose and two-sided unitary invariance.
* `BipartiteTensor.tensorNorm_isProj_mul_le`, `BipartiteTensor.tensorNorm_mul_isProj_le`,
  `BipartiteTensor.tensorNorm_isProj_mul_isProj_le`: contraction under orthogonal projections.
* `BipartiteTensor.continuous_tensorNorm`, `BipartiteTensor.measurable_tensorNorm`: continuity and
  Borel measurability of `tensorNorm ρ`.
* `BipartiteTensor.IsNormalizedTensorNorm`, `BipartiteTensor.opNorm_le_tensorNorm`,
  `BipartiteTensor.tensorNorm_eq_zero_iff`, `BipartiteTensor.tensorNorm_pos_of_ne_zero`,
  `BipartiteTensor.tensorNorm_mul_le`: normalized unitarily invariant tensor norms and ideal /
  submultiplicativity inequalities.
* `BipartiteTensor.opTensorSeminorm`, `BipartiteTensor.frobeniusTensorSeminorm`,
  `BipartiteTensor.nuclearTensorSeminorm`, `BipartiteTensor.kyFanTensorSeminorm`,
  `BipartiteTensor.schattenTensorSeminorm`: canonical unitarily invariant tensor norms and their
  `IsNormalizedTensorNorm` instances.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Chapter IV.
* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. Oxford
  Ser. (2) **11** (1960), 50–59.
-/

@[expose] public section

open Module
open scoped ENNReal InnerProductSpace NNReal

namespace BipartiteTensor

/-! ### 1. Unitarily Invariant Tensor Seminorms -/

/-- A unitarily invariant seminorm on bipartite tensors `BipartiteTensor 𝕜 I J`, defined as a
`TauCeti.UnitarilyInvariantSeminorm` on the associated Euclidean linear maps
`EuclideanSpace 𝕜 (MultiIdx N J) →ₗ[𝕜] EuclideanSpace 𝕜 (MultiIdx M I)`. -/
abbrev TensorSeminorm (𝕜 : Type*) [RCLike 𝕜] {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ) :=
  TauCeti.UnitarilyInvariantSeminorm 𝕜
    (EuclideanSpace 𝕜 (MultiIdx N J)) (EuclideanSpace 𝕜 (MultiIdx M I))

section Seminorms

variable {𝕜 : Type*} [RCLike 𝕜] {M N L : ℕ}
  {I : Fin M → ℕ} {J : Fin N → ℕ} {K : Fin L → ℕ}

/-- Evaluation of a unitarily invariant tensor seminorm `ρ : TensorSeminorm 𝕜 I J` on
`X : BipartiteTensor 𝕜 I J`. -/
noncomputable def tensorNorm (ρ : TensorSeminorm 𝕜 I J) (X : BipartiteTensor 𝕜 I J) : ℝ :=
  ρ X.toEuclideanLin

/-- Definitional formula for `tensorNorm`. -/
theorem tensorNorm_def (ρ : TensorSeminorm 𝕜 I J) (X : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ X = ρ X.toEuclideanLin :=
  rfl

/-- `tensorNorm ρ X` is nonnegative. -/
theorem tensorNorm_nonneg (ρ : TensorSeminorm 𝕜 I J) (X : BipartiteTensor 𝕜 I J) :
    0 ≤ tensorNorm ρ X :=
  apply_nonneg ρ X.toEuclideanLin

/-- `tensorNorm ρ 0 = 0`. -/
@[simp]
theorem tensorNorm_zero (ρ : TensorSeminorm 𝕜 I J) : tensorNorm ρ 0 = 0 := by
  simp [tensorNorm_def]

/-- Subadditivity of `tensorNorm ρ`. -/
theorem tensorNorm_add_le (ρ : TensorSeminorm 𝕜 I J) (X Y : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ (X + Y) ≤ tensorNorm ρ X + tensorNorm ρ Y := by
  simpa [tensorNorm_def] using map_add_le_add ρ X.toEuclideanLin Y.toEuclideanLin

/-- Triangle inequality for subtraction under `tensorNorm ρ`. -/
theorem tensorNorm_sub_le (ρ : TensorSeminorm 𝕜 I J) (X Y : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ (X - Y) ≤ tensorNorm ρ X + tensorNorm ρ Y := by
  simpa [tensorNorm_def] using map_sub_le_add ρ X.toEuclideanLin Y.toEuclideanLin

/-- Negation invariance of `tensorNorm ρ`. -/
@[simp]
theorem tensorNorm_neg (ρ : TensorSeminorm 𝕜 I J) (X : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ (-X) = tensorNorm ρ X := by
  simp [tensorNorm_def]

/-- Reverse triangle inequality for `tensorNorm ρ`. -/
theorem abs_tensorNorm_sub_le (ρ : TensorSeminorm 𝕜 I J) (X Y : BipartiteTensor 𝕜 I J) :
    |tensorNorm ρ X - tensorNorm ρ Y| ≤ tensorNorm ρ (X - Y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := tensorNorm_add_le ρ (X - Y) Y
    rw [sub_add_cancel] at h
    linarith
  · have h := tensorNorm_add_le ρ (Y - X) X
    rw [sub_add_cancel, ← neg_sub X Y, tensorNorm_neg] at h
    linarith

/-- Absolute homogeneity of `tensorNorm ρ` under `𝕜`-scalar multiplication. -/
@[simp]
theorem tensorNorm_smul (ρ : TensorSeminorm 𝕜 I J) (c : 𝕜) (X : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ (c • X) = ‖c‖ * tensorNorm ρ X := by
  simp [tensorNorm_def, map_smul_eq_mul]

/-- Absolute homogeneity of `tensorNorm ρ` under real scalar multiplication. -/
theorem tensorNorm_real_smul (ρ : TensorSeminorm 𝕜 I J) (r : ℝ) (X : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ (r • X) = |r| * tensorNorm ρ X := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), tensorNorm_smul, RCLike.norm_ofReal]

/-- Finite-sum subadditivity of `tensorNorm ρ`. -/
theorem tensorNorm_sum_le (ρ : TensorSeminorm 𝕜 I J) {ι : Type*} (s : Finset ι)
    (X : ι → BipartiteTensor 𝕜 I J) :
    tensorNorm ρ (∑ i ∈ s, X i) ≤ ∑ i ∈ s, tensorNorm ρ (X i) :=
  Finset.le_sum_of_subadditive (fun Y : BipartiteTensor 𝕜 I J ↦ tensorNorm ρ Y)
    (tensorNorm_zero ρ).le (tensorNorm_add_le ρ) s X

/-- Every unitarily invariant tensor seminorm on square bipartite tensors is invariant under
conjugate transpose. -/
theorem tensorNorm_conjTranspose (ρ : TensorSeminorm 𝕜 I I) (X : BipartiteTensor 𝕜 I I) :
    tensorNorm ρ X.conjTranspose = tensorNorm ρ X :=
  ρ.map_eq_of_singularValues_eq
    (by rw [toEuclideanLin_conjTranspose, LinearMap.singularValues_adjoint])

/-- Left unitary invariance: `tensorNorm ρ (U.mul X) = tensorNorm ρ X` for unitary `U`. -/
theorem tensorNorm_unitary_mul (ρ : TensorSeminorm 𝕜 I J) {U : BipartiteTensor 𝕜 I I}
    (hU : U.IsUnitary) (X : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ (U.mul X) = tensorNorm ρ X := by
  rw [tensorNorm_def, toEuclideanLin_mul]
  exact ρ.map_linearIsometryEquiv_comp hU.toLinearIsometryEquiv X.toEuclideanLin

/-- Right unitary invariance: `tensorNorm ρ (X.mul V) = tensorNorm ρ X` for unitary `V`. -/
theorem tensorNorm_mul_unitary (ρ : TensorSeminorm 𝕜 I J) (X : BipartiteTensor 𝕜 I J)
    {V : BipartiteTensor 𝕜 J J} (hV : V.IsUnitary) :
    tensorNorm ρ (X.mul V) = tensorNorm ρ X := by
  rw [tensorNorm_def, toEuclideanLin_mul]
  exact ρ.map_comp_linearIsometryEquiv hV.toLinearIsometryEquiv X.toEuclideanLin

private theorem norm_isProj_apply_le {P : BipartiteTensor 𝕜 I I} (hP : P.IsProj)
    (y : EuclideanSpace 𝕜 (MultiIdx M I)) :
    ‖P.toEuclideanLin y‖ ≤ ‖y‖ := by
  have horth : ⟪P.toEuclideanLin y, y - P.toEuclideanLin y⟫_𝕜 = 0 := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose,
      hP.isHermitian.conjTranspose_eq, map_sub, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
      hP.mul_self, sub_self, inner_zero_right]
  have hsq : ‖P.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hdecomp : P.toEuclideanLin y + (y - P.toEuclideanLin y) = y := add_sub_cancel _ _
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
      (P.toEuclideanLin y) (y - P.toEuclideanLin y) horth
    rw [hdecomp] at hpyth
    linarith [sq_nonneg ‖y - P.toEuclideanLin y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Left orthogonal-projection contraction: `tensorNorm ρ (P.mul X) ≤ tensorNorm ρ X` for every
orthogonal projection `P`. -/
theorem tensorNorm_isProj_mul_le (ρ : TensorSeminorm 𝕜 I J) {P : BipartiteTensor 𝕜 I I}
    (hP : P.IsProj) (X : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ (P.mul X) ≤ tensorNorm ρ X := by
  rw [tensorNorm_def, toEuclideanLin_mul]
  simpa [tensorNorm_def] using ρ.map_comp_le_left P.toEuclideanLin X.toEuclideanLin (c := 1)
    fun y ↦ by simpa using norm_isProj_apply_le hP y

/-- Right orthogonal-projection contraction: `tensorNorm ρ (X.mul Q) ≤ tensorNorm ρ X` for every
orthogonal projection `Q`. -/
theorem tensorNorm_mul_isProj_le (ρ : TensorSeminorm 𝕜 I J) (X : BipartiteTensor 𝕜 I J)
    {Q : BipartiteTensor 𝕜 J J} (hQ : Q.IsProj) :
    tensorNorm ρ (X.mul Q) ≤ tensorNorm ρ X := by
  rw [tensorNorm_def, toEuclideanLin_mul]
  simpa [tensorNorm_def] using ρ.map_comp_le_right X.toEuclideanLin Q.toEuclideanLin (c := 1)
    fun y ↦ by simpa using norm_isProj_apply_le hQ y

/-- Two-sided orthogonal-projection contraction:
`tensorNorm ρ ((P.mul X).mul Q) ≤ tensorNorm ρ X`. -/
theorem tensorNorm_isProj_mul_isProj_le (ρ : TensorSeminorm 𝕜 I J) {P : BipartiteTensor 𝕜 I I}
    (hP : P.IsProj) (X : BipartiteTensor 𝕜 I J) {Q : BipartiteTensor 𝕜 J J} (hQ : Q.IsProj) :
    tensorNorm ρ ((P.mul X).mul Q) ≤ tensorNorm ρ X :=
  (tensorNorm_mul_isProj_le ρ (P.mul X) hQ).trans (tensorNorm_isProj_mul_le ρ hP X)

/-- Every unitarily invariant tensor seminorm `tensorNorm ρ` is Lipschitz continuous. -/
theorem lipschitzWith_tensorNorm (ρ : TensorSeminorm 𝕜 I J) :
    ∃ C : ℝ≥0, LipschitzWith C (tensorNorm ρ) := by
  let e : MultiIdx M I × MultiIdx N J → BipartiteTensor 𝕜 I J :=
    fun p ↦ ofMatrix (Matrix.single p.1 p.2 (1 : 𝕜))
  let C : ℝ≥0 := ⟨∑ p : MultiIdx M I × MultiIdx N J, tensorNorm ρ (e p),
    Finset.sum_nonneg fun _ _ ↦ tensorNorm_nonneg ρ _⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  refine (abs_tensorNorm_sub_le ρ X Y).trans ?_
  have hexp : X - Y = ∑ p : MultiIdx M I × MultiIdx N J, (X - Y) p • e p := by
    ext ⟨i, j⟩
    simp only [e, ← map_smul, ← map_sum, ofMatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Fintype.sum_prod_type]
    simp [ite_and, mul_ite]
  calc
    tensorNorm ρ (X - Y)
        = tensorNorm ρ (∑ p : MultiIdx M I × MultiIdx N J, (X - Y) p • e p) := by rw [← hexp]
    _ ≤ ∑ p : MultiIdx M I × MultiIdx N J, tensorNorm ρ ((X - Y) p • e p) :=
        tensorNorm_sum_le ρ Finset.univ _
    _ = ∑ p : MultiIdx M I × MultiIdx N J, ‖(X - Y) p‖ * tensorNorm ρ (e p) := by
        refine Finset.sum_congr rfl fun p _ ↦ tensorNorm_smul ρ _ _
    _ ≤ ∑ p : MultiIdx M I × MultiIdx N J, ‖X - Y‖ * tensorNorm ρ (e p) := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ (tensorNorm_nonneg ρ _)
        exact PiLp.norm_apply_le (X - Y) p
    _ = (C : ℝ) * ‖X - Y‖ := by
        rw [← Finset.mul_sum, _root_.mul_comm]
        rfl

/-- Every unitarily invariant tensor seminorm `tensorNorm ρ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_tensorNorm (ρ : TensorSeminorm 𝕜 I J) : Continuous (tensorNorm ρ) := by
  obtain ⟨C, hC⟩ := lipschitzWith_tensorNorm ρ
  exact hC.continuous

/-- Every unitarily invariant tensor seminorm `tensorNorm ρ` is Borel measurable. -/
@[fun_prop]
theorem measurable_tensorNorm (ρ : TensorSeminorm 𝕜 I J) : Measurable (tensorNorm ρ) :=
  (continuous_tensorNorm ρ).measurable

end Seminorms

/-! ### 2. Normalized Unitarily Invariant Tensor Norms -/

/-- A unitarily invariant tensor seminorm `ρ : TensorSeminorm 𝕜 I J` is **normalized** if it
assigns value `1` to every rank-one outer product `rankOne u v` of unit vectors `‖u‖ = 1` and
`‖v‖ = 1`. -/
class IsNormalizedTensorNorm {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {I : Fin M → ℕ} {J : Fin N → ℕ} (ρ : TensorSeminorm 𝕜 I J) : Prop where
  /-- Every rank-one outer product of unit vectors has norm `1`. -/
  rankOne_eq_one :
    ∀ (u : EuclideanSpace 𝕜 (MultiIdx M I)) (v : EuclideanSpace 𝕜 (MultiIdx N J)),
      ‖u‖ = 1 → ‖v‖ = 1 → tensorNorm ρ (rankOne u v) = 1

section Normalized

variable {𝕜 : Type*} [RCLike 𝕜] {M N L : ℕ}
  {I : Fin M → ℕ} {J : Fin N → ℕ} {K : Fin L → ℕ}

/-- Value of a normalized unitarily invariant tensor norm on any rank-one tensor `rankOne u v`. -/
@[simp]
theorem tensorNorm_rankOne (ρ : TensorSeminorm 𝕜 I J) [IsNormalizedTensorNorm ρ]
    (u : EuclideanSpace 𝕜 (MultiIdx M I)) (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    tensorNorm ρ (rankOne u v) = ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  have hu1 : ‖(‖u‖⁻¹ : 𝕜) • u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hv1 : ‖(‖v‖⁻¹ : 𝕜) • v‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hdecomp : rankOne u v =
      ((‖u‖ * ‖v‖ : ℝ) : 𝕜) • rankOne ((‖u‖⁻¹ : 𝕜) • u) ((‖v‖⁻¹ : 𝕜) • v) := by
    rw [rankOne_smul_left, rankOne_smul_right, smul_smul]
    have hconj : star ((‖v‖ : 𝕜)⁻¹) = (‖v‖ : 𝕜)⁻¹ := by simp
    rw [hconj]
    have hcoeff : ((‖u‖ * ‖v‖ : ℝ) : 𝕜) * ((‖u‖ : 𝕜)⁻¹ * (‖v‖ : 𝕜)⁻¹) = 1 := by
      rw [RCLike.ofReal_mul, mul_mul_mul_comm, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), RCLike.ofReal_one, _root_.mul_one]
    rw [smul_smul, _root_.mul_assoc, hcoeff, one_smul]
  rw [hdecomp, tensorNorm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
    IsNormalizedTensorNorm.rankOne_eq_one _ _ hu1 hv1, _root_.mul_one]

/-- Every normalized unitarily invariant tensor norm dominates the Euclidean operator norm:
`‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ tensorNorm ρ X`. -/
theorem opNorm_le_tensorNorm (ρ : TensorSeminorm 𝕜 I J) [IsNormalizedTensorNorm ρ]
    (X : BipartiteTensor 𝕜 I J) :
    ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ tensorNorm ρ X := by
  refine ContinuousLinearMap.opNorm_le_bound _ (tensorNorm_nonneg ρ X) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  by_cases hXv : X.toEuclideanLin v = 0
  · simp only [LinearMap.coe_toContinuousLinearMap', hXv, norm_zero]
    exact mul_nonneg (tensorNorm_nonneg ρ X) (norm_nonneg v)
  let w : EuclideanSpace 𝕜 (MultiIdx M I) := (‖X.toEuclideanLin v‖⁻¹ : 𝕜) • X.toEuclideanLin v
  let z : EuclideanSpace 𝕜 (MultiIdx N J) := (‖v‖⁻¹ : 𝕜) • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hXv)]
  have hz : ‖z‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hP : (rankOne w w).IsProj := isProj_rankOne_of_norm_eq_one hw
  have hQ : (rankOne z z).IsProj := isProj_rankOne_of_norm_eq_one hz
  have hinner : ⟪X.conjTranspose.toEuclideanLin w, z⟫_𝕜 =
      ((‖X.toEuclideanLin v‖ / ‖v‖ : ℝ) : 𝕜) := by
    rw [toEuclideanLin_conjTranspose, LinearMap.adjoint_inner_left]
    simp only [w, z, map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hconj : (starRingEnd 𝕜) ((‖X.toEuclideanLin v‖ : 𝕜)⁻¹) =
        (‖X.toEuclideanLin v‖ : 𝕜)⁻¹ := by simp
    rw [hconj]
    push_cast
    have hne : (‖X.toEuclideanLin v‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hXv)
    field_simp
  have hsand : ((rankOne w w).mul X).mul (rankOne z z) =
      ((‖X.toEuclideanLin v‖ / ‖v‖ : ℝ) : 𝕜) • rankOne w z := by
    rw [rankOne_mul, rankOne_mul_rankOne, hinner]
  have hbound : ‖X.toEuclideanLin v‖ / ‖v‖ ≤ tensorNorm ρ X := by
    have h1 := tensorNorm_isProj_mul_isProj_le ρ hP X hQ
    rw [hsand, tensorNorm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      IsNormalizedTensorNorm.rankOne_eq_one w z hw hz, _root_.mul_one] at h1
    exact h1
  exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp hbound

/-- Definiteness: for a normalized unitarily invariant tensor norm, `tensorNorm ρ X = 0 ↔ X = 0`. -/
@[simp]
theorem tensorNorm_eq_zero_iff (ρ : TensorSeminorm 𝕜 I J) [IsNormalizedTensorNorm ρ]
    (X : BipartiteTensor 𝕜 I J) :
    tensorNorm ρ X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ tensorNorm_zero ρ⟩
  have h0 := (opNorm_le_tensorNorm ρ X).trans h.le
  rw [norm_le_zero_iff] at h0
  exact toEuclideanLin_inj.mp (by simpa using LinearMap.toContinuousLinearMap.map_eq_zero_iff.mp h0)

/-- Strict positivity on nonzero tensors for a normalized unitarily invariant tensor norm. -/
theorem tensorNorm_pos_of_ne_zero (ρ : TensorSeminorm 𝕜 I J) [IsNormalizedTensorNorm ρ]
    {X : BipartiteTensor 𝕜 I J} (hX : X ≠ 0) :
    0 < tensorNorm ρ X :=
  lt_of_le_of_ne (tensorNorm_nonneg ρ X) (fun h ↦ hX ((tensorNorm_eq_zero_iff ρ X).mp h.symm))

/-- Right ideal inequality: `tensorNorm ρ (X.mul Y) ≤ tensorNorm ρ X * tensorNorm σ Y` when `σ` is
normalized. -/
theorem tensorNorm_mul_le_right (ρ : TensorSeminorm 𝕜 I J) (σ : TensorSeminorm 𝕜 J J)
    [IsNormalizedTensorNorm σ] (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J J) :
    tensorNorm ρ (X.mul Y) ≤ tensorNorm ρ X * tensorNorm σ Y := by
  rw [tensorNorm_def, toEuclideanLin_mul, mul_comm]
  refine (ρ.map_comp_le_right X.toEuclideanLin Y.toEuclideanLin (c := tensorNorm σ Y)
    fun y ↦ ?_).trans_eq rfl
  exact (Y.toEuclideanLin.toContinuousLinearMap.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_tensorNorm σ Y) (norm_nonneg y))

/-- Left ideal inequality: `tensorNorm ρ (X.mul Y) ≤ tensorNorm σ X * tensorNorm ρ Y` when `σ` is
normalized. -/
theorem tensorNorm_mul_le_left (σ : TensorSeminorm 𝕜 I I) (ρ : TensorSeminorm 𝕜 I K)
    [IsNormalizedTensorNorm σ] (X : BipartiteTensor 𝕜 I I) (Y : BipartiteTensor 𝕜 I K) :
    tensorNorm ρ (X.mul Y) ≤ tensorNorm σ X * tensorNorm ρ Y := by
  rw [tensorNorm_def, toEuclideanLin_mul]
  refine ρ.map_comp_le_left X.toEuclideanLin Y.toEuclideanLin (c := tensorNorm σ X) fun y ↦ ?_
  exact (X.toEuclideanLin.toContinuousLinearMap.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_tensorNorm σ X) (norm_nonneg y))

/-- Submultiplicativity of a normalized unitarily invariant tensor norm on square tensors. -/
theorem tensorNorm_mul_le (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    (X Y : BipartiteTensor 𝕜 I I) :
    tensorNorm ρ (X.mul Y) ≤ tensorNorm ρ X * tensorNorm ρ Y :=
  tensorNorm_mul_le_right ρ ρ X Y

end Normalized

/-! ### 3. Canonical Tensor Norm Families and Order-4 Witness Evaluations -/

section Families

variable {𝕜 : Type*} [RCLike 𝕜] {M N L : ℕ}
  {I : Fin M → ℕ} {J : Fin N → ℕ} {K : Fin L → ℕ}

/-- Operator (spectral) tensor seminorm on `BipartiteTensor 𝕜 I J`. -/
noncomputable def opTensorSeminorm (I : Fin M → ℕ) (J : Fin N → ℕ) : TensorSeminorm 𝕜 I J :=
  TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜
    (EuclideanSpace 𝕜 (MultiIdx N J)) (EuclideanSpace 𝕜 (MultiIdx M I))

/-- Frobenius (Hilbert–Schmidt) tensor seminorm on `BipartiteTensor 𝕜 I J`. -/
noncomputable def frobeniusTensorSeminorm (I : Fin M → ℕ) (J : Fin N → ℕ) :
    TensorSeminorm 𝕜 I J :=
  TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
    (EuclideanSpace 𝕜 (MultiIdx N J)) (EuclideanSpace 𝕜 (MultiIdx M I))

/-- Nuclear (trace) tensor seminorm on `BipartiteTensor 𝕜 I J`. -/
noncomputable def nuclearTensorSeminorm (I : Fin M → ℕ) (J : Fin N → ℕ) : TensorSeminorm 𝕜 I J :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜
    (EuclideanSpace 𝕜 (MultiIdx N J)) (EuclideanSpace 𝕜 (MultiIdx M I))

/-- Ky Fan `k`-tensor seminorm on `BipartiteTensor 𝕜 I J`. -/
noncomputable def kyFanTensorSeminorm (I : Fin M → ℕ) (J : Fin N → ℕ) (k : ℕ) :
    TensorSeminorm 𝕜 I J :=
  TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜
    (EuclideanSpace 𝕜 (MultiIdx N J)) (EuclideanSpace 𝕜 (MultiIdx M I)) k

/-- Schatten `p`-tensor seminorm (`1 ≤ p ≤ ∞`) on `BipartiteTensor 𝕜 I J`. -/
noncomputable def schattenTensorSeminorm (I : Fin M → ℕ) (J : Fin N → ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : TensorSeminorm 𝕜 I J :=
  TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜
    (EuclideanSpace 𝕜 (MultiIdx N J)) (EuclideanSpace 𝕜 (MultiIdx M I)) p

/-- `opTensorSeminorm I J` evaluates to the Euclidean operator norm of `X.toEuclideanLin`. -/
@[simp]
theorem opTensorSeminorm_apply (X : BipartiteTensor 𝕜 I J) :
    tensorNorm (opTensorSeminorm I J) X = ‖X.toEuclideanLin.toContinuousLinearMap‖ :=
  TauCeti.UnitarilyInvariantSeminorm.opNorm_apply X.toEuclideanLin

/-- `frobeniusTensorSeminorm I J` evaluates to the Euclidean tensor norm `‖X‖`. -/
@[simp]
theorem frobeniusTensorSeminorm_apply (X : BipartiteTensor 𝕜 I J) :
    tensorNorm (frobeniusTensorSeminorm I J) X = ‖X‖ := by
  have hsq : tensorNorm (frobeniusTensorSeminorm I J) X ^ 2 = ‖X‖ ^ 2 := by
    rw [tensorNorm_def, frobeniusTensorSeminorm,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
        (EuclideanSpace.basisFun (MultiIdx N J) 𝕜) (EuclideanSpace.basisFun (MultiIdx M I) 𝕜)]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply, PiLp.single_apply, toEuclideanLin_apply]
  exact (sq_eq_sq₀ (tensorNorm_nonneg _ _) (norm_nonneg _)).mp hsq

private theorem opNorm_toEuclideanLin_rankOne (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    ‖(rankOne u v).toEuclideanLin.toContinuousLinearMap‖ = ‖u‖ * ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      fun w ↦ ?_
    simp only [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_rankOne, norm_smul]
    calc
      ‖⟪v, w⟫_𝕜‖ * ‖u‖ ≤ (‖v‖ * ‖w‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm v w) (norm_nonneg u)
      _ = (‖u‖ * ‖v‖) * ‖w‖ := by ring
  · by_cases hv : v = 0
    · subst hv; simp
    have hle := (rankOne u v).toEuclideanLin.toContinuousLinearMap.le_opNorm v
    simp only [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_rankOne,
      inner_self_eq_norm_sq_to_K, norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
      (norm_nonneg v)] at hle
    have hle' : (‖u‖ * ‖v‖) * ‖v‖ ≤ ‖(rankOne u v).toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hle' (norm_pos_iff.mpr hv)

private theorem norm_rankOne (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    ‖rankOne u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖rankOne u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [rankOne_apply, norm_mul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private theorem singularValues_toEuclideanLin_rankOne
    {u : EuclideanSpace 𝕜 (MultiIdx M I)} {v : EuclideanSpace 𝕜 (MultiIdx N J)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (rankOne u v).toEuclideanLin.singularValues = Finsupp.single 0 (1 : ℝ) := by
  classical
  set A := (rankOne u v).toEuclideanLin
  have hnt : Nontrivial (EuclideanSpace 𝕜 (MultiIdx N J)) :=
    ⟨⟨v, 0, fun h ↦ by simp [h] at hv⟩⟩
  have hpos : 0 < finrank 𝕜 (EuclideanSpace 𝕜 (MultiIdx N J)) := Module.finrank_pos
  have hs0 : A.singularValues 0 = 1 := by
    rw [← A.norm_toContinuousLinearMap_eq_singularValues_zero, opNorm_toEuclideanLin_rankOne,
      hu, hv, _root_.mul_one]
  have hfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 (MultiIdx N J)) (EuclideanSpace 𝕜 (MultiIdx M I)) A = 1 := by
    change tensorNorm (frobeniusTensorSeminorm I J) (rankOne u v) = 1
    rw [frobeniusTensorSeminorm_apply, norm_rankOne, hu, hv, _root_.mul_one]
  have hsum : ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (MultiIdx N J))),
      A.singularValues i ^ 2 = 1 := by
    rw [← A.sq_frobenius_apply_eq_sum_sq_singularValues, hfrob, one_pow]
  let i0 : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (MultiIdx N J))) := ⟨0, hpos⟩
  have hsplit : ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (MultiIdx N J))), A.singularValues i ^ 2 =
      A.singularValues 0 ^ 2 +
        ∑ i ∈ Finset.univ.erase i0, A.singularValues i ^ 2 :=
    (Finset.add_sum_erase Finset.univ
      (fun i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (MultiIdx N J))) ↦ A.singularValues i ^ 2)
      (Finset.mem_univ i0)).symm
  rw [hsplit, hs0, one_pow] at hsum
  have hsum' : ∑ i ∈ Finset.univ.erase i0, A.singularValues i ^ 2 = 0 := by linarith
  have hzero : ∀ i ∈ Finset.univ.erase i0, A.singularValues i = 0 := by
    intro i hi
    have hsq0 : A.singularValues i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun (j : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (MultiIdx N J)))) _ ↦
          sq_nonneg (A.singularValues j))).mp hsum' i hi
    exact sq_eq_zero_iff.mp hsq0
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hs0]
  · simp only [Finsupp.single_apply, hm.symm, ite_false]
    by_cases hlt : m < finrank 𝕜 (EuclideanSpace 𝕜 (MultiIdx N J))
    · have hne : (⟨m, hlt⟩ : Fin (finrank 𝕜 (EuclideanSpace 𝕜 (MultiIdx N J)))) ≠ i0 :=
        Fin.ne_of_val_ne hm
      exact hzero ⟨m, hlt⟩ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    · exact A.singularValues_of_finrank_le (le_of_not_gt hlt)

/-- `opTensorSeminorm I J` is a normalized unitarily invariant tensor norm. -/
instance instIsNormalizedTensorNormOp (I : Fin M → ℕ) (J : Fin N → ℕ) :
    IsNormalizedTensorNorm (opTensorSeminorm (𝕜 := 𝕜) I J) where
  rankOne_eq_one u v hu hv := by
    rw [opTensorSeminorm_apply, opNorm_toEuclideanLin_rankOne, hu, hv, _root_.mul_one]

/-- `frobeniusTensorSeminorm I J` is a normalized unitarily invariant tensor norm. -/
instance instIsNormalizedTensorNormFrobenius (I : Fin M → ℕ) (J : Fin N → ℕ) :
    IsNormalizedTensorNorm (frobeniusTensorSeminorm (𝕜 := 𝕜) I J) where
  rankOne_eq_one u v hu hv := by
    rw [frobeniusTensorSeminorm_apply, norm_rankOne, hu, hv, _root_.mul_one]

/-- `kyFanTensorSeminorm I J (k + 1)` is a normalized unitarily invariant tensor norm for every
`k : ℕ`. -/
instance instIsNormalizedTensorNormKyFan (I : Fin M → ℕ) (J : Fin N → ℕ) (k : ℕ) :
    IsNormalizedTensorNorm (kyFanTensorSeminorm (𝕜 := 𝕜) I J (k + 1)) where
  rankOne_eq_one u v hu hv := by
    rw [tensorNorm_def, kyFanTensorSeminorm, TauCeti.UnitarilyInvariantSeminorm.kyFan_apply,
      LinearMap.kyFanSum_def, singularValues_toEuclideanLin_rankOne hu hv]
    simp [Finsupp.single_apply]

/-- `nuclearTensorSeminorm I J` is a normalized unitarily invariant tensor norm. -/
instance instIsNormalizedTensorNormNuclear (I : Fin M → ℕ) (J : Fin N → ℕ) :
    IsNormalizedTensorNorm (nuclearTensorSeminorm (𝕜 := 𝕜) I J) where
  rankOne_eq_one u v hu hv := by
    rw [tensorNorm_def, nuclearTensorSeminorm, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
      singularValues_toEuclideanLin_rankOne hu hv, Finsupp.sum_single_index rfl]

/-- `schattenTensorSeminorm I J p` is a normalized unitarily invariant tensor norm for every
`1 ≤ p ≤ ∞`. -/
instance instIsNormalizedTensorNormSchatten (I : Fin M → ℕ) (J : Fin N → ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsNormalizedTensorNorm (schattenTensorSeminorm (𝕜 := 𝕜) I J p) where
  rankOne_eq_one u v hu hv := by
    obtain rfl | hp := eq_or_ne p ∞
    · rw [tensorNorm_def, schattenTensorSeminorm, TauCeti.UnitarilyInvariantSeminorm.schatten_top]
      exact IsNormalizedTensorNorm.rankOne_eq_one (ρ := opTensorSeminorm I J) u v hu hv
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
      rw [tensorNorm_def, schattenTensorSeminorm,
        TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp,
        singularValues_toEuclideanLin_rankOne hu hv,
        Finsupp.sum_single_index (by simp [hp0.ne'])]
      simp

/-- Rectangular submultiplicativity of `opTensorSeminorm`. -/
theorem opTensorSeminorm_mul_le (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) :
    tensorNorm (opTensorSeminorm I K) (X.mul Y) ≤
      tensorNorm (opTensorSeminorm I J) X * tensorNorm (opTensorSeminorm J K) Y := by
  rw [opTensorSeminorm_apply, opTensorSeminorm_apply, opTensorSeminorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound (X.mul Y).toEuclideanLin.toContinuousLinearMap
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v ↦ ?_
  change ‖(X.mul Y).toEuclideanLin v‖ ≤
    (‖X.toEuclideanLin.toContinuousLinearMap‖ * ‖Y.toEuclideanLin.toContinuousLinearMap‖) * ‖v‖
  rw [toEuclideanLin_mul, LinearMap.comp_apply]
  calc
    ‖X.toEuclideanLin (Y.toEuclideanLin v)‖
        ≤ ‖X.toEuclideanLin.toContinuousLinearMap‖ * ‖Y.toEuclideanLin v‖ :=
        X.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖X.toEuclideanLin.toContinuousLinearMap‖ *
          (‖Y.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (Y.toEuclideanLin.toContinuousLinearMap.le_opNorm v)
          (norm_nonneg _)
    _ = (‖X.toEuclideanLin.toContinuousLinearMap‖ * ‖Y.toEuclideanLin.toContinuousLinearMap‖) *
          ‖v‖ := by
        ring

/-- Rectangular submultiplicativity of `frobeniusTensorSeminorm`. -/
theorem frobeniusTensorSeminorm_mul_le (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) :
    tensorNorm (frobeniusTensorSeminorm I K) (X.mul Y) ≤
      tensorNorm (frobeniusTensorSeminorm I J) X * tensorNorm (frobeniusTensorSeminorm J K) Y := by
  rw [frobeniusTensorSeminorm_apply, frobeniusTensorSeminorm_apply, frobeniusTensorSeminorm_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hentry (i : MultiIdx M I) (k : MultiIdx L K) :
      ‖(X.mul Y) (i, k)‖ ^ 2 ≤ (∑ j, ‖X (i, j)‖ ^ 2) * (∑ j, ‖Y (j, k)‖ ^ 2) := by
    rw [mul_apply]
    calc
      ‖∑ j, X (i, j) * Y (j, k)‖ ^ 2
          ≤ (∑ j, ‖X (i, j) * Y (j, k)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ j, ‖X (i, j)‖ * ‖Y (j, k)‖) ^ 2 := by
          simp only [norm_mul]
      _ ≤ (∑ j, ‖X (i, j)‖ ^ 2) * (∑ j, ‖Y (j, k)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖X (i, j)‖) (fun j ↦ ‖Y (j, k)‖)
  calc
    ∑ i : MultiIdx M I, ∑ k : MultiIdx L K, ‖(X.mul Y) (i, k)‖ ^ 2
        ≤ ∑ i : MultiIdx M I, ∑ k : MultiIdx L K,
            (∑ j, ‖X (i, j)‖ ^ 2) * (∑ j, ‖Y (j, k)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hentry i k
    _ = (∑ i : MultiIdx M I, ∑ j : MultiIdx N J, ‖X (i, j)‖ ^ 2) *
          (∑ j : MultiIdx N J, ∑ k : MultiIdx L K, ‖Y (j, k)‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
        refine congrArg _ (Finset.sum_comm)
    _ = ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-! ### 4. Order-4 Witness Norm Evaluations -/

/-- `orderFourHermitianWitness` is nonzero. -/
theorem orderFourHermitianWitness_ne_zero : orderFourHermitianWitness ≠ 0 := by
  intro h
  have h0 := congrArg
    (fun T : BipartiteTensor ℂ (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2) ↦
      T ((fun _ : Fin 2 ↦ (0 : Fin 2)), (fun _ : Fin 2 ↦ (1 : Fin 2)))) h
  exact orderFourHermitianWitness_offDiag_ne_zero h0

/-- Every normalized unitarily invariant tensor norm is strictly positive on
`orderFourHermitianWitness`. -/
theorem orderFourHermitianWitness_tensorNorm_pos
    (ρ : TensorSeminorm ℂ (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2))
    [IsNormalizedTensorNorm ρ] :
    0 < tensorNorm ρ orderFourHermitianWitness :=
  tensorNorm_pos_of_ne_zero ρ orderFourHermitianWitness_ne_zero

/-- Support vector for `orderFourNormWitness` in
`EuclideanSpace ℂ (MultiIdx 2 (fun _ : Fin 2 ↦ 2))`. -/
noncomputable def orderFourNormWitnessVec :
    EuclideanSpace ℂ (MultiIdx 2 (fun _ : Fin 2 ↦ 2)) :=
  PiLp.single 2 (fun _ : Fin 2 ↦ (0 : Fin 2)) (1 : ℂ) +
    PiLp.single 2 (fun _ : Fin 2 ↦ (1 : Fin 2)) (1 + Complex.I : ℂ)

/-- Concrete non-diagonal complex Hermitian positive-definite order-4 tensor on `Fin 2 × Fin 2`
for explicit spectral and Frobenius norm evaluation. -/
noncomputable def orderFourNormWitness :
    BipartiteTensor ℂ (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2) :=
  one (fun _ : Fin 2 ↦ 2) + rankOne orderFourNormWitnessVec orderFourNormWitnessVec

/-- `orderFourNormWitness` is Hermitian. -/
theorem orderFourNormWitness_isHermitian : orderFourNormWitness.IsHermitian :=
  (isHermitian_one _).add (isHermitian_rankOne_self orderFourNormWitnessVec)

/-- `orderFourNormWitness` is positive definite. -/
theorem orderFourNormWitness_isPosDef : orderFourNormWitness.IsPosDef :=
  (isPosDef_one _).add_isPosSemidef (isPosSemidef_rankOne_self orderFourNormWitnessVec)

private theorem norm_sq_orderFourNormWitnessVec : ‖orderFourNormWitnessVec‖ ^ 2 = 3 := by
  have hne : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 2 ↦ (1 : Fin 2)) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have horth : ⟪(PiLp.single 2 (fun _ : Fin 2 ↦ (0 : Fin 2)) (1 : ℂ) :
      EuclideanSpace ℂ (MultiIdx 2 (fun _ : Fin 2 ↦ 2))),
      PiLp.single 2 (fun _ : Fin 2 ↦ (1 : Fin 2)) (1 + Complex.I : ℂ)⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, PiLp.single_apply, hne]
  rw [orderFourNormWitnessVec]
  simp only [sq]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  simp only [← sq, PiLp.norm_single, norm_one, one_pow]
  have h1I : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  linarith

/-- The operator tensor norm of `orderFourNormWitness` equals `4`. -/
theorem orderFourNormWitness_opTensorSeminorm :
    tensorNorm (opTensorSeminorm (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2))
      orderFourNormWitness = 4 := by
  rw [opTensorSeminorm_apply]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hlin : orderFourNormWitness.toEuclideanLin x =
        x + ⟪orderFourNormWitnessVec, x⟫_ℂ • orderFourNormWitnessVec := by
      simp [orderFourNormWitness]
    have hsq : ‖orderFourNormWitness.toEuclideanLin x‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
      rw [hlin, norm_add_sq (𝕜 := ℂ)]
      have hre : ⟪x, ⟪orderFourNormWitnessVec, x⟫_ℂ • orderFourNormWitnessVec⟫_ℂ =
          ((‖⟪orderFourNormWitnessVec, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, ← inner_conj_symm x orderFourNormWitnessVec,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [hre, RCLike.re_to_complex, Complex.ofReal_re, norm_smul, mul_pow,
        norm_sq_orderFourNormWitnessVec]
      have hcs : ‖⟪orderFourNormWitnessVec, x⟫_ℂ‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 := by
        calc
          ‖⟪orderFourNormWitnessVec, x⟫_ℂ‖ ^ 2
              ≤ (‖orderFourNormWitnessVec‖ * ‖x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
          _ = ‖orderFourNormWitnessVec‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
          _ = 3 * ‖x‖ ^ 2 := by rw [norm_sq_orderFourNormWitnessVec]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hw0 : orderFourNormWitnessVec ≠ 0 := by
      intro h
      have hsq := norm_sq_orderFourNormWitnessVec
      rw [h] at hsq
      norm_num at hsq
    have hle :=
      orderFourNormWitness.toEuclideanLin.toContinuousLinearMap.le_opNorm orderFourNormWitnessVec
    have hact : orderFourNormWitness.toEuclideanLin orderFourNormWitnessVec =
        (4 : ℂ) • orderFourNormWitnessVec := by
      rw [orderFourNormWitness, map_add, LinearMap.add_apply, toEuclideanLin_one,
        LinearMap.id_apply, toEuclideanLin_rankOne, inner_self_eq_norm_sq_to_K,
        ← map_pow (algebraMap ℝ ℂ), norm_sq_orderFourNormWitnessVec]
      ext k
      simp
      ring
    rw [LinearMap.coe_toContinuousLinearMap', hact, norm_smul] at hle
    norm_num at hle
    nlinarith [norm_pos_iff.mpr hw0]

/-- The Frobenius tensor norm of `orderFourNormWitness` equals `√19`. -/
theorem orderFourNormWitness_frobeniusTensorSeminorm :
    tensorNorm (frobeniusTensorSeminorm (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2))
      orderFourNormWitness = Real.sqrt 19 := by
  rw [frobeniusTensorSeminorm_apply]
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by norm_num)]
  have hinner : ⟪one (𝕜 := ℂ) (fun _ : Fin 2 ↦ 2),
      rankOne orderFourNormWitnessVec orderFourNormWitnessVec⟫_ℂ = (3 : ℂ) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hdiag (i : MultiIdx 2 (fun _ : Fin 2 ↦ 2)) :
        (∑ j : MultiIdx 2 (fun _ : Fin 2 ↦ 2),
          ⟪(one (𝕜 := ℂ) (fun _ : Fin 2 ↦ 2)) (i, j),
            rankOne orderFourNormWitnessVec orderFourNormWitnessVec (i, j)⟫_ℂ) =
          ((‖orderFourNormWitnessVec i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single i]
      · simp [one_apply, rankOne_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro j _ hji
        simp [one_apply, hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq,
      norm_sq_orderFourNormWitnessVec]
    norm_num
  rw [orderFourNormWitness, norm_add_sq (𝕜 := ℂ), hinner]
  have hone : ‖(one (𝕜 := ℂ) (fun _ : Fin 2 ↦ 2))‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [one_apply, apply_ite]
  have hrk : ‖rankOne orderFourNormWitnessVec orderFourNormWitnessVec‖ ^ 2 = 9 := by
    rw [norm_rankOne, mul_pow, norm_sq_orderFourNormWitnessVec]
    norm_num
  rw [hone, hrk]
  norm_num

end Families

end BipartiteTensor
