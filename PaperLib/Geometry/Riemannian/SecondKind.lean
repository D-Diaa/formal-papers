/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.RayleighTrace
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import PaperLib.Geometry.Riemannian.SecondKindAlgebra

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Curvature Operator of the Second Kind on Riemannian Manifolds

Riemannian-manifold theory of the **curvature operator of the second kind** on smooth Riemannian
manifolds (`namespace CovariantDerivative`), together with concrete round-sphere witnesses,
building on `PaperLib.Geometry.Riemannian.SecondKindAlgebra` under standard Lean axioms.

## Main declarations

* `CovariantDerivative.curvatureSecondKind`: the self-adjoint endomorphism of
  `TracelessSymmTwoTensor (TangentSpace I x)` induced by `cov.riemannCurvatureTensor x`.
* `CovariantDerivative.isSymmetric_curvatureSecondKind`,
  `CovariantDerivative.curvatureSecondKindEigenvalues`,
  `CovariantDerivative.curvatureSecondKindEigenvalues_monotone`,
  `CovariantDerivative.sum_curvatureSecondKindEigenvalues_eq_trace`,
  `CovariantDerivative.curvatureSecondKindAvg`,
  `CovariantDerivative.sum_curvatureSecondKindEigenvalues_eq_mul_avg`: spectrum and average
  eigenvalue API.
* `CovariantDerivative.scalarCurvature_eq_of_curvatureSecondKindAvg`:
  `Scal(x) = n (n - 1) λ̄` for `2 ≤ dim T_x M`.
* `CovariantDerivative.curvatureSecondKind_eq_smul_id_of_hasSectionalCurvatureAt`,
  `CovariantDerivative.curvatureSecondKindEigenvalues_of_hasSectionalCurvatureAt`,
  `CovariantDerivative.curvatureSecondKindAvg_of_hasSectionalCurvatureAt`: constant sectional
  curvature characterization.
* `CovariantDerivative.curvatureSecondKind_eq_weyl_add_avg_smul_id_of_isEinsteinAt`,
  `CovariantDerivative.quadHilbertSchmidtNormSq_riemann_eq_of_isEinsteinAt`,
  `CovariantDerivative.sum_sq_curvatureSecondKindEigenvalues_eq_of_isEinsteinAt`,
  `CovariantDerivative.quadHilbertSchmidtNormSq_riemann_eq_sum_sq_of_isEinsteinAt`,
  `CovariantDerivative.quadHilbertSchmidtNormSq_weyl_eq_of_isEinsteinAt`: Einstein norm-squared
  identities in dimension `n ≥ 3`.
* `CovariantDerivative.weylTensor_eq_zero_of_curvatureSecondKindEigenvalues_const`,
  `CovariantDerivative.curvatureSecondKindEigenvalues_not_one_and_const_of_isEinsteinAt`: Weyl
  vanishing for constant eigenvalues and exclusion of eigenvalue multiplicity `(1, N - 1)`.
* `CovariantDerivative.curvatureSecondKind_sphere`,
  `CovariantDerivative.curvatureSecondKindEigenvalues_sphere`,
  `CovariantDerivative.curvatureSecondKindAvg_sphere`: round-sphere witnesses.
-/

public section

open Bundle LinearMap.BilinForm Manifold Metric Module
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace CovariantDerivative

section SecondKindManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]
  (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
  (ht : cov.torsion = 0)

/-- The **curvature operator of the second kind** at `x : M`, acting as a self-adjoint
endomorphism of `TracelessSymmTwoTensor (TangentSpace I x)`. -/
def curvatureSecondKind (x : M) : Module.End ℝ (TracelessSymmTwoTensor (TangentSpace I x)) :=
  quadSecondKindOp (cov.riemannCurvatureTensor x)
    (IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcov ht x)

/-- Definitional unfolding of `curvatureSecondKind`. -/
theorem curvatureSecondKind_def (x : M) :
    cov.curvatureSecondKind hcov ht x = quadSecondKindOp (cov.riemannCurvatureTensor x)
      (IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcov ht x) := (rfl)

/-- The curvature operator of the second kind is self-adjoint at every point `x : M`. -/
theorem isSymmetric_curvatureSecondKind (x : M) :
    (cov.curvatureSecondKind hcov ht x).IsSymmetric :=
  isSymmetric_quadSecondKindOp (cov.riemannCurvatureTensor x)
    (cov.riemannCurvatureTensor_antisymm_first x)
    (IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hcov x)
    (IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcov ht x)

/-- Ascending eigenvalues `λ₀ ≤ ⋯ ≤ λ_{N-1}` of the curvature operator of the second kind. -/
def curvatureSecondKindEigenvalues (x : M) :
    Fin (Module.finrank ℝ (TracelessSymmTwoTensor (TangentSpace I x))) → ℝ :=
  (cov.isSymmetric_curvatureSecondKind hcov ht x).eigenvaluesAsc rfl

/-- Definitional unfolding of `curvatureSecondKindEigenvalues`. -/
theorem curvatureSecondKindEigenvalues_def (x : M) :
    cov.curvatureSecondKindEigenvalues hcov ht x =
      (cov.isSymmetric_curvatureSecondKind hcov ht x).eigenvaluesAsc rfl := (rfl)

/-- The eigenvalues `curvatureSecondKindEigenvalues` are nondecreasing. -/
theorem curvatureSecondKindEigenvalues_monotone (x : M) :
    Monotone (cov.curvatureSecondKindEigenvalues hcov ht x) :=
  (cov.isSymmetric_curvatureSecondKind hcov ht x).eigenvaluesAsc_monotone rfl

/-- The sum of the eigenvalues of the curvature operator of the second kind equals its trace. -/
theorem sum_curvatureSecondKindEigenvalues_eq_trace (x : M) :
    ∑ j, cov.curvatureSecondKindEigenvalues hcov ht x j =
      LinearMap.trace ℝ (TracelessSymmTwoTensor (TangentSpace I x))
        (cov.curvatureSecondKind hcov ht x) := by
  simpa [curvatureSecondKindEigenvalues_def] using
    (cov.isSymmetric_curvatureSecondKind hcov ht x).sum_eigenvaluesAsc_eq_re_trace rfl

/-- Average eigenvalue `λ̄ = (1 / N) ∑ j, λ_j` of the curvature operator of the second kind. -/
def curvatureSecondKindAvg (x : M) : ℝ :=
  (∑ j, cov.curvatureSecondKindEigenvalues hcov ht x j) /
    (Module.finrank ℝ (TracelessSymmTwoTensor (TangentSpace I x)) : ℝ)

/-- Definitional unfolding of `curvatureSecondKindAvg`. -/
theorem curvatureSecondKindAvg_def (x : M) :
    cov.curvatureSecondKindAvg hcov ht x =
      (∑ j, cov.curvatureSecondKindEigenvalues hcov ht x j) /
        (Module.finrank ℝ (TracelessSymmTwoTensor (TangentSpace I x)) : ℝ) := (rfl)

private lemma finrank_traceless_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hn : 2 ≤ Module.finrank ℝ V) :
    (Module.finrank ℝ (TracelessSymmTwoTensor V) : ℝ) ≠ 0 := by
  rw [finrank_tracelessSymmTwoTensor_cast (by omega)]
  have hn_r : (2 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
  exact (show 0 < ((Module.finrank ℝ V : ℝ) - 1) * ((Module.finrank ℝ V : ℝ) + 2) / 2 by
    nlinarith).ne'

/-- In dimension `2 ≤ dim T_x M`, the sum of eigenvalues equals `N * avg`. -/
theorem sum_curvatureSecondKindEigenvalues_eq_mul_avg (x : M)
    (hn : 2 ≤ Module.finrank ℝ (TangentSpace I x)) :
    ∑ j, cov.curvatureSecondKindEigenvalues hcov ht x j =
      (Module.finrank ℝ (TracelessSymmTwoTensor (TangentSpace I x)) : ℝ) *
        cov.curvatureSecondKindAvg hcov ht x := by
  rw [curvatureSecondKindAvg_def, mul_div_cancel₀ _ (finrank_traceless_ne_zero hn)]

/-- **Scalar curvature from the average second-kind eigenvalue**: for `2 ≤ dim T_x M`,
`Scal(x) = n (n - 1) λ̄`. -/
theorem scalarCurvature_eq_of_curvatureSecondKindAvg (x : M)
    (hn : 2 ≤ Module.finrank ℝ (TangentSpace I x)) :
    cov.scalarCurvature x = (Module.finrank ℝ (TangentSpace I x) : ℝ) *
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) *
      cov.curvatureSecondKindAvg hcov ht x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htr : ∑ j, cov.curvatureSecondKindEigenvalues hcov ht x j =
      (((Module.finrank ℝ (TangentSpace I x) : ℝ) + 2) /
        (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ))) * cov.scalarCurvature x := by
    rw [cov.sum_curvatureSecondKindEigenvalues_eq_trace hcov ht x, curvatureSecondKind_def,
      trace_quadSecondKindOp_eq _ (cov.riemannCurvatureTensor_antisymm_first x)
        (IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hcov x)
        (IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcov ht x) (by omega) b,
      cov.scalarCurvature_eq_sum_riemannCurvatureTensor x b, Finset.sum_comm]
  have hN := finrank_tracelessSymmTwoTensor_cast (W := TangentSpace I x) (by omega)
  have hn_r : (2 : ℝ) ≤ Module.finrank ℝ (TangentSpace I x) := by exact_mod_cast hn
  have h0 : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by linarith
  have h1 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (Module.finrank ℝ (TangentSpace I x) : ℝ) + 2 ≠ 0 := by linarith
  rw [curvatureSecondKindAvg_def, htr, hN]; field_simp

/-- Constant sectional curvature `κ` at `x` implies `cov.curvatureSecondKind hcov ht x = κ • id`. -/
theorem curvatureSecondKind_eq_smul_id_of_hasSectionalCurvatureAt {x : M} {κ : ℝ}
    (hsec : cov.HasSectionalCurvatureAt hcov x κ) :
    cov.curvatureSecondKind hcov ht x = κ • LinearMap.id := by
  have hgg := (isSymm_iff.mpr (isSymm_inner (E := TangentSpace I x))).kulkarniNomizu_swap_pairs
    (isSymm_iff.mpr isSymm_inner)
  have hRm : cov.riemannCurvatureTensor x =
      (κ / 2) • kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x)) := by
    ext u v w z
    rw [riemannCurvatureTensor_apply, hsec.curvatureTensor_eq_smul_inner_sub ht]
    simp only [LinearMap.smul_apply, kulkarniNomizu_apply, innerₗ_apply_apply, smul_eq_mul,
      inner_smul_left, inner_sub_left, RCLike.conj_to_real]; ring
  rw [curvatureSecondKind_def, quadSecondKindOp_congr hRm _ (fun u v w z ↦ by simp [hgg u v w z]),
    quadSecondKindOp_smul (κ / 2) _ hgg, quadSecondKindOp_kulkarniNomizu_innerₗ, smul_smul]
  norm_num

/-- Constant sectional curvature `κ` at `x` forces every second-kind eigenvalue to equal `κ`. -/
theorem curvatureSecondKindEigenvalues_of_hasSectionalCurvatureAt {x : M} {κ : ℝ}
    (hsec : cov.HasSectionalCurvatureAt hcov x κ) :
    cov.curvatureSecondKindEigenvalues hcov ht x = fun _ ↦ κ := by
  let hR := cov.isSymmetric_curvatureSecondKind hcov ht x
  let b := stdOrthonormalBasis ℝ (TracelessSymmTwoTensor (TangentSpace I x))
  have heig : hR.eigenvalues rfl = fun _ ↦ κ :=
    hR.eigenvalues_eq_of_eigenbasis rfl b (fun _ _ _ ↦ le_rfl) fun j ↦ by
      rw [cov.curvatureSecondKind_eq_smul_id_of_hasSectionalCurvatureAt hcov ht hsec]; rfl
  ext j; rw [curvatureSecondKindEigenvalues_def, LinearMap.IsSymmetric.eigenvaluesAsc_def, heig]

/-- Constant sectional curvature `κ` at `x` (`2 ≤ dim T_x M`) gives average eigenvalue `κ`. -/
theorem curvatureSecondKindAvg_of_hasSectionalCurvatureAt {x : M} {κ : ℝ}
    (hsec : cov.HasSectionalCurvatureAt hcov x κ) (hn : 2 ≤ Module.finrank ℝ (TangentSpace I x)) :
    cov.curvatureSecondKindAvg hcov ht x = κ := by
  rw [curvatureSecondKindAvg_def,
    cov.curvatureSecondKindEigenvalues_of_hasSectionalCurvatureAt hcov ht hsec,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (finrank_traceless_ne_zero hn)]

/-- On an Einstein tangent space (`3 ≤ dim T_x M`), `R_ring = W_ring + λ̄ • id`. -/
theorem curvatureSecondKind_eq_weyl_add_avg_smul_id_of_isEinsteinAt {x : M}
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) (heinst : cov.IsEinsteinAt x) :
    cov.curvatureSecondKind hcov ht x =
      quadSecondKindOp (cov.weylTensor x)
        (IsMetricCompatible.weylTensor_swap_pairs cov hcov ht x) +
      cov.curvatureSecondKindAvg hcov ht x • LinearMap.id := by
  have hn_r : (3 : ℝ) ≤ Module.finrank ℝ (TangentSpace I x) := by exact_mod_cast hn
  have h0 : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by linarith
  have h1 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 ≠ 0 := by linarith
  have hcoeff : cov.scalarCurvature x / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) =
      cov.curvatureSecondKindAvg hcov ht x / 2 := by
    rw [cov.scalarCurvature_eq_of_curvatureSecondKindAvg hcov ht x (by omega)]; field_simp
  have hRm : cov.riemannCurvatureTensor x = cov.weylTensor x +
      (cov.curvatureSecondKindAvg hcov ht x / 2) •
        kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x)) := by
    have hd := cov.riemannCurvatureTensor_eq_weyl_add_tracelessRicci_add_scalar x hn
    have h0' : cov.tracelessRicciTensor x = 0 := (cov.isEinsteinAt_iff x).mp heinst
    rw [h0', map_zero, LinearMap.zero_apply, smul_zero, add_zero, hcoeff] at hd; exact hd
  have hW := IsMetricCompatible.weylTensor_swap_pairs cov hcov ht x
  have hgg := (isSymm_iff.mpr (isSymm_inner (E := TangentSpace I x))).kulkarniNomizu_swap_pairs
    (isSymm_iff.mpr isSymm_inner)
  have hsmul : ∀ u v w z, ((cov.curvatureSecondKindAvg hcov ht x / 2) •
        kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))) u v w z =
      ((cov.curvatureSecondKindAvg hcov ht x / 2) •
        kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))) w z u v :=
    fun u v w z ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, hgg u v w z]
  have hadd : ∀ u v w z, (cov.weylTensor x + (cov.curvatureSecondKindAvg hcov ht x / 2) •
        kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))) u v w z =
      (cov.weylTensor x + (cov.curvatureSecondKindAvg hcov ht x / 2) •
        kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))) w z u v :=
    fun u v w z ↦ by simp only [LinearMap.add_apply]; rw [hW u v w z, hsmul u v w z]
  rw [curvatureSecondKind_def, quadSecondKindOp_congr hRm _ hadd,
    quadSecondKindOp_add _ _ hW hsmul, quadSecondKindOp_smul _ _ hgg,
    quadSecondKindOp_kulkarniNomizu_innerₗ, smul_smul]; congr 2; ring

private theorem sum_sq_eigenvaluesAsc_eq_trace_comp_self {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : V →ₗ[ℝ] V} (hT : T.IsSymmetric) :
    ∑ j, (hT.eigenvaluesAsc rfl j) ^ 2 = LinearMap.trace ℝ V (T ∘ₗ T) := by
  let b := hT.eigenvectorBasis rfl
  rw [LinearMap.trace_eq_sum_inner (T ∘ₗ T) b,
    Fintype.sum_equiv Fin.revPerm (fun j ↦ (hT.eigenvaluesAsc rfl j) ^ 2)
      (fun j ↦ (hT.eigenvalues rfl j) ^ 2) (fun j ↦ by
        simp [LinearMap.IsSymmetric.eigenvaluesAsc_def])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.comp_apply, hT.apply_eigenvectorBasis rfl j, map_smul,
    hT.apply_eigenvectorBasis rfl j, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 j]
  simp only [RCLike.ofReal_real_eq_id, id_eq]; ring

/-- **Einstein Riemann norm-squared identity** (`3 ≤ dim T_x M`):
`‖Rm_x‖_HS² = ‖W_x‖_HS² + 2 n (n - 1) λ̄²`. -/
theorem quadHilbertSchmidtNormSq_riemann_eq_of_isEinsteinAt {x : M}
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) (heinst : cov.IsEinsteinAt x) :
    quadHilbertSchmidtNormSq (cov.riemannCurvatureTensor x) =
      quadHilbertSchmidtNormSq (cov.weylTensor x) +
        2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) *
          (cov.curvatureSecondKindAvg hcov ht x) ^ 2 := by
  have hn_r : (3 : ℝ) ≤ Module.finrank ℝ (TangentSpace I x) := by exact_mod_cast hn
  have h0 : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by linarith
  have h1 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 ≠ 0 := by linarith
  rw [cov.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_tracelessRicci hcov ht x hn,
    (cov.isEinsteinAt_iff x).mp heinst, hilbertSchmidtNormSq_zero, mul_zero, add_zero,
    cov.scalarCurvature_eq_of_curvatureSecondKindAvg hcov ht x (by omega)]; field_simp

/-- **Einstein second-kind eigenvalue sum-of-squares identity** (`3 ≤ dim T_x M`):
`∑ j, λ_j² = (3 / 4) ‖W_x‖_HS² + N λ̄²`. -/
theorem sum_sq_curvatureSecondKindEigenvalues_eq_of_isEinsteinAt {x : M}
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) (heinst : cov.IsEinsteinAt x) :
    ∑ j, (cov.curvatureSecondKindEigenvalues hcov ht x j) ^ 2 =
      (3 / 4 : ℝ) * quadHilbertSchmidtNormSq (cov.weylTensor x) +
        (Module.finrank ℝ (TracelessSymmTwoTensor (TangentSpace I x)) : ℝ) *
          (cov.curvatureSecondKindAvg hcov ht x) ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let Wop := quadSecondKindOp (cov.weylTensor x)
    (IsMetricCompatible.weylTensor_swap_pairs cov hcov ht x)
  let a := cov.curvatureSecondKindAvg hcov ht x
  have hsq : cov.curvatureSecondKind hcov ht x ∘ₗ cov.curvatureSecondKind hcov ht x =
      Wop ∘ₗ Wop + (2 * a) • Wop + (a ^ 2) • LinearMap.id := by
    rw [cov.curvatureSecondKind_eq_weyl_add_avg_smul_id_of_isEinsteinAt hcov ht hn heinst]
    ext1 X; simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul]; module
  have htrW := trace_quadSecondKindOp_eq_zero (cov.weylTensor x) (cov.weylTensor_antisymm_first x)
    (IsMetricCompatible.weylTensor_antisymm_last cov hcov x)
    (IsMetricCompatible.weylTensor_swap_pairs cov hcov ht x)
    (cov.sum_weylTensor_eq_zero x (by omega) b)
  have htrW2 := trace_comp_self_quadSecondKindOp_weyl (cov.weylTensor x)
    (cov.weylTensor_antisymm_first x) (IsMetricCompatible.weylTensor_antisymm_last cov hcov x)
    (IsMetricCompatible.weylTensor_swap_pairs cov hcov ht x)
    (IsMetricCompatible.weylTensor_cyclic_eq_zero cov hcov ht x)
    (cov.sum_weylTensor_eq_zero x (by omega) b)
  rw [curvatureSecondKindEigenvalues_def, sum_sq_eigenvaluesAsc_eq_trace_comp_self, hsq,
    map_add, map_add, map_smul, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul,
    htrW2, htrW]; ring

/-- Einstein Riemann norm-squared via second-kind eigenvalues (`3 ≤ dim T_x M`):
`‖Rm_x‖_HS² = (4 / 3) ∑ j, λ_j² + (4 / 3) (n - 1)² λ̄²`. -/
theorem quadHilbertSchmidtNormSq_riemann_eq_sum_sq_of_isEinsteinAt {x : M}
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) (heinst : cov.IsEinsteinAt x) :
    quadHilbertSchmidtNormSq (cov.riemannCurvatureTensor x) =
      (4 / 3 : ℝ) * (∑ j, (cov.curvatureSecondKindEigenvalues hcov ht x j) ^ 2) +
        (4 / 3 : ℝ) * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) ^ 2 *
          (cov.curvatureSecondKindAvg hcov ht x) ^ 2 := by
  rw [cov.quadHilbertSchmidtNormSq_riemann_eq_of_isEinsteinAt hcov ht hn heinst,
    cov.sum_sq_curvatureSecondKindEigenvalues_eq_of_isEinsteinAt hcov ht hn heinst,
    finrank_tracelessSymmTwoTensor_cast (by omega)]; ring

/-- **Einstein Weyl norm-squared identity** (`3 ≤ dim T_x M`):
`‖W_x‖_HS² = (4 / 3) ∑ j, (λ_j - λ̄)²`. -/
theorem quadHilbertSchmidtNormSq_weyl_eq_of_isEinsteinAt {x : M}
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) (heinst : cov.IsEinsteinAt x) :
    quadHilbertSchmidtNormSq (cov.weylTensor x) =
      (4 / 3 : ℝ) * ∑ j, (cov.curvatureSecondKindEigenvalues hcov ht x j -
        cov.curvatureSecondKindAvg hcov ht x) ^ 2 := by
  have hsum := cov.sum_curvatureSecondKindEigenvalues_eq_mul_avg hcov ht x (by omega)
  have hsq := cov.sum_sq_curvatureSecondKindEigenvalues_eq_of_isEinsteinAt hcov ht hn heinst
  have hexp : ∑ j, (cov.curvatureSecondKindEigenvalues hcov ht x j -
        cov.curvatureSecondKindAvg hcov ht x) ^ 2 =
      (∑ j, (cov.curvatureSecondKindEigenvalues hcov ht x j) ^ 2) -
        2 * cov.curvatureSecondKindAvg hcov ht x *
          (∑ j, cov.curvatureSecondKindEigenvalues hcov ht x j) +
        (Module.finrank ℝ (TracelessSymmTwoTensor (TangentSpace I x)) : ℝ) *
          (cov.curvatureSecondKindAvg hcov ht x) ^ 2 := by
    have hpt (j : _) : (cov.curvatureSecondKindEigenvalues hcov ht x j -
          cov.curvatureSecondKindAvg hcov ht x) ^ 2 =
        (cov.curvatureSecondKindEigenvalues hcov ht x j) ^ 2 -
          2 * cov.curvatureSecondKindAvg hcov ht x *
            cov.curvatureSecondKindEigenvalues hcov ht x j +
          (cov.curvatureSecondKindAvg hcov ht x) ^ 2 := by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, hsum, hsq]; ring

/-- On an Einstein tangent space (`3 ≤ dim T_x M`), if all second-kind eigenvalues equal their
average `λ̄`, then `cov.weylTensor x = 0`. -/
theorem weylTensor_eq_zero_of_curvatureSecondKindEigenvalues_const {x : M}
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) (heinst : cov.IsEinsteinAt x)
    (hconst : ∀ j, cov.curvatureSecondKindEigenvalues hcov ht x j =
      cov.curvatureSecondKindAvg hcov ht x) : cov.weylTensor x = 0 := by
  rw [← quadHilbertSchmidtNormSq_eq_zero_iff,
    cov.quadHilbertSchmidtNormSq_weyl_eq_of_isEinsteinAt hcov ht hn heinst]; simp [hconst]

/-- **Einstein exclusion of eigenvalue multiplicity `(1, N - 1)`** (`3 ≤ dim T_x M`): if `cov` is
Einstein at `x` and all second-kind eigenvalues except possibly one equal `b`, then `b = λ̄`,
every eigenvalue equals `λ̄`, and `cov.weylTensor x = 0`. -/
theorem curvatureSecondKindEigenvalues_not_one_and_const_of_isEinsteinAt {x : M}
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) (heinst : cov.IsEinsteinAt x) {b : ℝ}
    (hmult : ∃ j₀, ∀ j ≠ j₀, cov.curvatureSecondKindEigenvalues hcov ht x j = b) :
    b = cov.curvatureSecondKindAvg hcov ht x ∧
      (∀ j, cov.curvatureSecondKindEigenvalues hcov ht x j =
        cov.curvatureSecondKindAvg hcov ht x) ∧
      cov.weylTensor x = 0 := by
  obtain ⟨j₀, hj₀⟩ := hmult
  let hR := cov.isSymmetric_curvatureSecondKind hcov ht x
  let e := hR.eigenvectorBasis rfl; let S₀ := e j₀.rev
  have hperp : ∀ X : TracelessSymmTwoTensor (TangentSpace I x), ⟪X, S₀⟫_ℝ = 0 →
      quadSecondKindOp (cov.weylTensor x)
        (IsMetricCompatible.weylTensor_swap_pairs cov hcov ht x) X =
      (b - cov.curvatureSecondKindAvg hcov ht x) • X := by
    intro X hX
    have hRX : cov.curvatureSecondKind hcov ht x X = b • X := by
      conv_lhs => rw [← e.sum_repr' X]
      conv_rhs => rw [← e.sum_repr' X]
      simp only [map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hR.apply_eigenvectorBasis rfl k]
      by_cases hk : k = j₀.rev
      · subst hk; rw [real_inner_comm] at hX; simp [S₀, hX]
      · have hk' : k.rev ≠ j₀ := fun h ↦ hk (by rw [← h, Fin.rev_rev])
        have hlam : hR.eigenvalues rfl k = b := by
          have := hj₀ k.rev hk'
          rwa [curvatureSecondKindEigenvalues_def, LinearMap.IsSymmetric.eigenvaluesAsc_rev] at this
        simp only [hlam, RCLike.ofReal_real_eq_id, id_eq, e]; rw [smul_comm]
    have hdec := congrArg (fun F ↦ F X)
      (cov.curvatureSecondKind_eq_weyl_add_avg_smul_id_of_isEinsteinAt hcov ht hn heinst)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hRX] at hdec
    rw [sub_smul]; exact eq_sub_of_add_eq hdec.symm
  have hb_sub : b - cov.curvatureSecondKindAvg hcov ht x = 0 :=
    eq_zero_of_quadSecondKindOp_eq_smul_on_orth (cov.weylTensor x)
      (cov.weylTensor_antisymm_first x) (IsMetricCompatible.weylTensor_antisymm_last cov hcov x)
      (IsMetricCompatible.weylTensor_swap_pairs cov hcov ht x)
      (cov.sum_weylTensor_eq_zero x (by omega) (stdOrthonormalBasis ℝ _)) (by omega) S₀ _ hperp
  have hb : b = cov.curvatureSecondKindAvg hcov ht x := sub_eq_zero.mp hb_sub
  have hall : ∀ j, cov.curvatureSecondKindEigenvalues hcov ht x j =
      cov.curvatureSecondKindAvg hcov ht x := by
    intro j; by_cases hj : j = j₀
    · rw [hj]; have htot := cov.sum_curvatureSecondKindEigenvalues_eq_mul_avg hcov ht x (by omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at htot
      have herase : ∑ k ∈ Finset.univ.erase j₀, cov.curvatureSecondKindEigenvalues hcov ht x k =
          ((Module.finrank ℝ (TracelessSymmTwoTensor (TangentSpace I x)) - 1 : ℕ) : ℝ) *
            cov.curvatureSecondKindAvg hcov ht x := by
        rw [Finset.sum_congr rfl fun k hk ↦ (hj₀ k (Finset.mem_erase.mp hk).1).trans hb,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [herase, Nat.cast_sub (Nat.succ_le_of_lt j₀.pos), Nat.cast_one] at htot; linarith
    · exact (hj₀ j hj).trans hb
  exact ⟨hb, hall, cov.weylTensor_eq_zero_of_curvatureSecondKindEigenvalues_const hcov ht hn
    heinst hall⟩

end SecondKindManifold

/-! ### Round-sphere witnesses -/

section SphereSecondKindWitness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]
local notation "∇S" => CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)

/-- On the round unit `n`-sphere, the curvature operator of the second kind is the identity. -/
@[simp] theorem curvatureSecondKind_sphere (p : sphere (0 : E) 1) :
    ∇S.curvatureSecondKind (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n)) p = LinearMap.id := by
  simpa only [one_smul] using ∇S.curvatureSecondKind_eq_smul_id_of_hasSectionalCurvatureAt
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n))
    (TauCeti.hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt p)

/-- On the round unit `n`-sphere, every second-kind eigenvalue equals `1`. -/
@[simp] theorem curvatureSecondKindEigenvalues_sphere (p : sphere (0 : E) 1) :
    ∇S.curvatureSecondKindEigenvalues
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n)) p = fun _ ↦ 1 :=
  ∇S.curvatureSecondKindEigenvalues_of_hasSectionalCurvatureAt
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n))
    (TauCeti.hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt p)

/-- On the round unit `n`-sphere (`2 ≤ n`), the average second-kind eigenvalue equals `1`. -/
theorem curvatureSecondKindAvg_sphere (hn : 2 ≤ n) (p : sphere (0 : E) 1) :
    ∇S.curvatureSecondKindAvg
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n)) p = 1 :=
  ∇S.curvatureSecondKindAvg_of_hasSectionalCurvatureAt
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n))
    (TauCeti.hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt p)
    (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; exact hn)
end SphereSecondKindWitness

end CovariantDerivative

end

