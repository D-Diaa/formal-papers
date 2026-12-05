module

public import PaperLib.Geometry.Riemannian.SymmetricTwoTensor
public import PaperLib.Analysis.InnerProductSpace.InterpolatedSpectrum

import TauCeti.Geometry.Manifold.IsManifold.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# The Curvature Operator of the Second Kind

This module under standard Lean axioms formalizes algebraic curvature tensors on
finite-dimensional real inner product spaces, the induced self-adjoint curvature operator of the
second kind `R̊ : S₀²(W) →ₗ[ℝ] S₀²(W)` acting on traceless symmetric two-tensors, its ascending
spectrum, trace and Hilbert–Schmidt norm identities (including the Weyl eigenvalue squared-sum
formula on Einstein manifolds), and the weighted Weyl lower bound for `symActionQuad`.
-/

public section

noncomputable section

open Bundle CovariantDerivative LinearMap.BilinForm Manifold Module TauCeti
open LinearMap (BilinForm)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

namespace RiemannianGeometry

private abbrev QuadForm (W : Type*) [AddCommGroup W] [Module ℝ W] :=
  W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ

/-! ### 1. Algebraic Curvature Tensors, Ricci Contraction, and Scalar Trace -/

section AlgebraicCurvature

section CoreDef

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A quadrilinear form `T : W⁴ → ℝ` is an **algebraic curvature tensor** if it is antisymmetric
in its first and last pairs, symmetric under pair exchange, and satisfies the first Bianchi
identity. -/
structure IsAlgebraicCurvatureTensor
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Prop where
  /-- Antisymmetry in the first two arguments: `T(u, v, w, z) = -T(v, u, w, z)`. -/
  antisymm_first : ∀ u v w z, T u v w z = -T v u w z
  /-- Antisymmetry in the last two arguments: `T(u, v, w, z) = -T(u, v, z, w)`. -/
  antisymm_last : ∀ u v w z, T u v w z = -T u v z w
  /-- Pair-interchange symmetry: `T(u, v, w, z) = T(w, z, u, v)`. -/
  swap_pairs : ∀ u v w z, T u v w z = T w z u v
  /-- First algebraic Bianchi identity: `T(u, v, w, z) + T(v, w, u, z) + T(w, u, v, z) = 0`. -/
  cyclic_eq_zero : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0

namespace IsAlgebraicCurvatureTensor

/-- Repeated arguments in the first pair vanish: `T(u, u, w, z) = 0`. -/
theorem diag_first {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) (u w z : W) : T u u w z = 0 := by
  linarith [hT.antisymm_first u u w z]

/-- Repeated arguments in the last pair vanish: `T(u, v, w, w) = 0`. -/
theorem diag_last {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) (u v w : W) : T u v w w = 0 := by
  linarith [hT.antisymm_last u v w w]

/-- The zero quadrilinear form is an algebraic curvature tensor. -/
theorem zero : IsAlgebraicCurvatureTensor (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- Addition preserves algebraic curvature tensors. -/
theorem add {S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hS : IsAlgebraicCurvatureTensor S) (hT : IsAlgebraicCurvatureTensor T) :
    IsAlgebraicCurvatureTensor (S + T) :=
  ⟨fun _ _ _ _ ↦ by simp only [LinearMap.add_apply]; rw [hS.1, hT.1]; ring,
   fun _ _ _ _ ↦ by simp only [LinearMap.add_apply]; rw [hS.2, hT.2]; ring,
   fun _ _ _ _ ↦ by simp only [LinearMap.add_apply]; rw [hS.3, hT.3],
   fun u v w z ↦ by simp only [LinearMap.add_apply]; linarith [hS.4 u v w z, hT.4 u v w z]⟩

/-- Scalar multiplication preserves algebraic curvature tensors. -/
theorem smul (c : ℝ) {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) : IsAlgebraicCurvatureTensor (c • T) :=
  ⟨fun _ _ _ _ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul]; rw [hT.1]; ring,
   fun _ _ _ _ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul]; rw [hT.2]; ring,
   fun _ _ _ _ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul]; rw [hT.3],
   fun u v w z ↦ by
     simp only [LinearMap.smul_apply, smul_eq_mul]; rw [← mul_add, ← mul_add, hT.4, mul_zero]⟩

/-- Negation preserves algebraic curvature tensors. -/
theorem neg {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) : IsAlgebraicCurvatureTensor (-T) := by
  rw [show (-T) = (-1 : ℝ) • T from (neg_one_smul ℝ T).symm]; exact hT.smul (-1)

/-- Subtraction preserves algebraic curvature tensors. -/
theorem sub {S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hS : IsAlgebraicCurvatureTensor S) (hT : IsAlgebraicCurvatureTensor T) :
    IsAlgebraicCurvatureTensor (S - T) := by
  rw [show S - T = S + (-T) from sub_eq_add_neg S T]; exact hS.add hT.neg

/-- The Kulkarni–Nomizu product of two symmetric bilinear forms is an algebraic curvature
tensor. -/
theorem kulkarniNomizu {h k : BilinForm ℝ W} (hh : h.IsSymm) (hk : k.IsSymm) :
    IsAlgebraicCurvatureTensor (BilinForm.kulkarniNomizu h k) :=
  ⟨kulkarniNomizu_antisymm_first h k, kulkarniNomizu_antisymm_last h k,
   hh.kulkarniNomizu_swap_pairs hk, hh.kulkarniNomizu_cyclic_eq_zero hk⟩

end IsAlgebraicCurvatureTensor

end CoreDef

/-- `(κ / 2) • (innerₗ W ⊙ innerₗ W)` is an algebraic curvature tensor. -/
theorem IsAlgebraicCurvatureTensor.constCurvature {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (κ : ℝ) :
    IsAlgebraicCurvatureTensor ((κ / 2) • BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) :=
  (IsAlgebraicCurvatureTensor.kulkarniNomizu
    (BilinForm.isSymm_iff.mpr isSymm_inner) (BilinForm.isSymm_iff.mpr isSymm_inner)).smul (κ / 2)

section ManifoldCurvatureInstances

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y)]
  (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
  [ContMDiffCovariantDerivative cov ∞]

/-- `cov.riemannCurvatureTensor x` of a metric-compatible torsion-free connection is an algebraic
curvature tensor. -/
theorem IsAlgebraicCurvatureTensor.riemannCurvatureTensor
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) : IsAlgebraicCurvatureTensor (cov.riemannCurvatureTensor x) :=
  ⟨cov.riemannCurvatureTensor_antisymm_first x,
   IsMetricCompatible.riemannCurvatureTensor_antisymm_last (cov := cov) hcov x,
   IsMetricCompatible.riemannCurvatureTensor_swap_pairs (cov := cov) hcov ht x,
   cov.riemannCurvatureTensor_cyclic_eq_zero ht x⟩

/-- `cov.weylTensor x` of a metric-compatible torsion-free connection is an algebraic curvature
tensor. -/
theorem IsAlgebraicCurvatureTensor.weylTensor
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) : IsAlgebraicCurvatureTensor (cov.weylTensor x) :=
  ⟨cov.weylTensor_antisymm_first x,
   IsMetricCompatible.weylTensor_antisymm_last (cov := cov) hcov x,
   IsMetricCompatible.weylTensor_swap_pairs (cov := cov) hcov ht x,
   IsMetricCompatible.weylTensor_cyclic_eq_zero (cov := cov) hcov ht x⟩

end ManifoldCurvatureInstances

section Contractions

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma sum_bilin_diag {ι : Type*} [Fintype ι] (B : BilinForm ℝ W)
    (b : OrthonormalBasis ι ℝ W) :
    ∑ k, B (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W k) = ∑ k, B (b k) (b k) := by
  rw [← bilinFormTrace_eq_sum B (stdOrthonormalBasis ℝ W), ← bilinFormTrace_eq_sum]

/-- Metric Ricci contraction `(u, v) ↦ ∑ k, T(e_k, u, v, e_k)` of `T : W⁴ → ℝ`. -/
def algebraicRicci (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ k, T (stdOrthonormalBasis ℝ W k) u v (stdOrthonormalBasis ℝ W k))
    (fun _ _ _ ↦ by simp [Finset.sum_add_distrib]) (fun _ _ _ ↦ by simp [Finset.mul_sum])
    (fun _ _ _ ↦ by simp [Finset.sum_add_distrib]) (fun _ _ _ ↦ by simp [Finset.mul_sum])

/-- Unfolding formula for `algebraicRicci T` in the standard orthonormal basis. -/
theorem algebraicRicci_def (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u v : W) :
    algebraicRicci T u v =
      ∑ k, T (stdOrthonormalBasis ℝ W k) u v (stdOrthonormalBasis ℝ W k) := by rfl

/-- Orthonormal-basis formula for `algebraicRicci T`. -/
theorem algebraicRicci_eq_sum {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) (u v : W) :
    algebraicRicci T u v = ∑ k, T (b k) u v (b k) :=
  sum_bilin_diag (LinearMap.mk₂ ℝ (fun x y ↦ T x u v y)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) b

/-- Evaluating `algebraicRicci` on `0` gives `0`. -/
@[simp] theorem algebraicRicci_zero :
    algebraicRicci (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by
  ext u v; simp [algebraicRicci_def]

/-- `algebraicRicci` is additive. -/
theorem algebraicRicci_add (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    algebraicRicci (S + T) = algebraicRicci S + algebraicRicci T := by
  ext u v; simp [algebraicRicci_def, Finset.sum_add_distrib]

/-- `algebraicRicci` is homogeneous. -/
@[simp] theorem algebraicRicci_smul (c : ℝ) (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    algebraicRicci (c • T) = c • algebraicRicci T := by
  ext u v; simp [algebraicRicci_def, Finset.mul_sum]

/-- `algebraicRicci` of an algebraic curvature tensor is a symmetric bilinear form. -/
theorem isSymm_algebraicRicci {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) : (algebraicRicci T).IsSymm :=
  ⟨fun _ _ ↦ by
    simp only [RingHom.id_apply, algebraicRicci_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [hT.swap_pairs, hT.antisymm_first, hT.antisymm_last, neg_neg]⟩

/-- Metric scalar trace `∑ k, algebraicRicci T (e_k, e_k)` of `T`. -/
def algebraicScalar (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
  bilinFormTrace (algebraicRicci T)

/-- Definitional unfolding of `algebraicScalar T`. -/
theorem algebraicScalar_def (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    algebraicScalar T = bilinFormTrace (algebraicRicci T) := by rfl

/-- Orthonormal-basis formula for `algebraicScalar T`. -/
theorem algebraicScalar_eq_sum {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) :
    algebraicScalar T = ∑ k, algebraicRicci T (b k) (b k) := bilinFormTrace_eq_sum _ b

/-- `algebraicScalar` of `0` is `0`. -/
@[simp] theorem algebraicScalar_zero :
    algebraicScalar (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by simp [algebraicScalar_def]

/-- `algebraicScalar` is additive. -/
theorem algebraicScalar_add (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    algebraicScalar (S + T) = algebraicScalar S + algebraicScalar T := by
  simp only [algebraicScalar_def, algebraicRicci_add, map_add]

/-- `algebraicScalar` is homogeneous. -/
@[simp] theorem algebraicScalar_smul (c : ℝ) (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    algebraicScalar (c • T) = c * algebraicScalar T := by
  simp only [algebraicScalar_def, algebraicRicci_smul, map_smul, smul_eq_mul]

/-- The algebraic Ricci tensor of `(κ / 2) • (g ⊙ g)` equals `κ (dim W - 1) g`. -/
theorem algebraicRicci_constCurvature (κ : ℝ) :
    algebraicRicci ((κ / 2) • BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) =
      (κ * ((finrank ℝ W : ℝ) - 1)) • innerₗ W := by
  ext u v; simp only [algebraicRicci_smul, LinearMap.smul_apply, algebraicRicci_def,
    sum_kulkarniNomizu_innerₗ, bilinFormTrace_inner, innerₗ_apply_apply, smul_eq_mul]; ring

/-- The algebraic scalar curvature of `(κ / 2) • (g ⊙ g)` equals `κ dim W (dim W - 1)`. -/
theorem algebraicScalar_constCurvature (κ : ℝ) :
    algebraicScalar ((κ / 2) • BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) =
      κ * (finrank ℝ W : ℝ) * ((finrank ℝ W : ℝ) - 1) := by
  rw [algebraicScalar_def, algebraicRicci_constCurvature, map_smul, bilinFormTrace_inner,
    smul_eq_mul]; ring

end Contractions

section ManifoldContractions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
  [ContMDiffCovariantDerivative cov ∞]

/-- `algebraicRicci` of `cov.riemannCurvatureTensor x` equals `cov.ricciTensor x`. -/
@[simp] theorem algebraicRicci_riemannCurvatureTensor (x : M) :
    algebraicRicci (cov.riemannCurvatureTensor x) = cov.ricciTensor x := by
  ext u v; rw [algebraicRicci_def,
    ← cov.ricciTensor_eq_sum_riemannCurvatureTensor x (stdOrthonormalBasis ℝ _) u v]

/-- `algebraicScalar` of `cov.riemannCurvatureTensor x` equals `cov.scalarCurvature x`. -/
@[simp] theorem algebraicScalar_riemannCurvatureTensor (x : M) :
    algebraicScalar (cov.riemannCurvatureTensor x) = cov.scalarCurvature x := by
  rw [algebraicScalar_def, algebraicRicci_riemannCurvatureTensor, ← cov.scalarCurvature_apply]

/-- Away from dimension `2`, the Weyl tensor has vanishing Ricci contraction in any basis. -/
theorem weylTensor_ricci_eq_zero {ι : Type*} [Fintype ι] (x : M)
    (hn : finrank ℝ (TangentSpace I x) ≠ 2) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) : ∑ k, cov.weylTensor x (b k) u v (b k) = 0 :=
  cov.sum_weylTensor_eq_zero x hn b u v

/-- Away from dimension `2`, `algebraicRicci (cov.weylTensor x) = 0`. -/
theorem algebraicRicci_weylTensor_eq_zero (x : M)
    (hn : finrank ℝ (TangentSpace I x) ≠ 2) : algebraicRicci (cov.weylTensor x) = 0 := by
  ext u v; rw [algebraicRicci_def, cov.sum_weylTensor_eq_zero x hn (stdOrthonormalBasis ℝ _) u v,
    LinearMap.zero_apply, LinearMap.zero_apply]

/-- Away from dimension `2`, `algebraicScalar (cov.weylTensor x) = 0`. -/
theorem algebraicScalar_weylTensor_eq_zero (x : M)
    (hn : finrank ℝ (TangentSpace I x) ≠ 2) : algebraicScalar (cov.weylTensor x) = 0 := by
  rw [algebraicScalar_def, algebraicRicci_weylTensor_eq_zero cov x hn, map_zero]

end ManifoldContractions

end AlgebraicCurvature

/-! ### 2. Induced Operator and Curvature Operator of the Second Kind -/

section CurvatureOperator

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Induced linear operator `R̄(T) : S²(W) →ₗ[ℝ] S²(W)`, symmetrized so that
`(R̄(T) φ)(u, v) = ∑ k, T(u, e_k, v, φ.toEnd(e_k))` for algebraic curvature tensors `T`. -/
def barCurvatureOp (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    SymmetricTwoTensor W →ₗ[ℝ] SymmetricTwoTensor W where
  toFun φ :=
    { toBilinForm := LinearMap.mk₂ ℝ (fun u v ↦ (1 / 2 : ℝ) *
        ((∑ k, T u (stdOrthonormalBasis ℝ W k) v (φ.toEnd (stdOrthonormalBasis ℝ W k))) +
         (∑ k, T v (stdOrthonormalBasis ℝ W k) u (φ.toEnd (stdOrthonormalBasis ℝ W k)))))
        (fun _ _ _ ↦ by simp [Finset.sum_add_distrib]; ring)
        (fun _ _ _ ↦ by simp [← Finset.mul_sum]; ring)
        (fun _ _ _ ↦ by simp [Finset.sum_add_distrib]; ring)
        (fun _ _ _ ↦ by simp [← Finset.mul_sum]; ring)
      isSymm' := BilinForm.isSymm_def.mpr fun _ _ ↦ by simp only [LinearMap.mk₂_apply]; ring }
  map_add' φ ψ := by
    ext u v; change (1 / 2 : ℝ) * _ = _
    simp only [SymmetricTwoTensor.add_apply, SymmetricTwoTensor.toEnd_add, LinearMap.add_apply,
      map_add, Finset.sum_add_distrib]; change _ = (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _; ring
  map_smul' c φ := by
    ext u v; change (1 / 2 : ℝ) * _ = c * ((1 / 2 : ℝ) * _)
    simp [SymmetricTwoTensor.toEnd_smul, ← Finset.mul_sum]; ring

/-- Raw orthonormal-basis formula for `barCurvatureOp T φ u v`. -/
theorem barCurvatureOp_apply_raw {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W)
    (φ : SymmetricTwoTensor W) (u v : W) : barCurvatureOp T φ u v =
      (1 / 2 : ℝ) * ((∑ k, T u (b k) v (φ.toEnd (b k))) + ∑ k, T v (b k) u (φ.toEnd (b k))) := by
  have htr (x y : W) := sum_bilin_diag (LinearMap.mk₂ ℝ (fun a c ↦ T x a y (φ.toEnd c))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) b
  change (1 / 2 : ℝ) * _ = _; simp only [LinearMap.mk₂_apply] at htr; rw [htr u v, htr v u]

/-- Orthonormal-basis formula `(R̄(T) φ)(u, v) = ∑ k, T(u, b_k, v, φ.toEnd(b_k))` for algebraic
curvature tensors `T`. -/
theorem barCurvatureOp_apply {ι : Type*} [Fintype ι]
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (b : OrthonormalBasis ι ℝ W) (φ : SymmetricTwoTensor W) (u v : W) :
    barCurvatureOp T φ u v = ∑ k, T u (b k) v (φ.toEnd (b k)) := by
  rw [barCurvatureOp_apply_raw T b φ u v]
  have hswap : (∑ k, T v (b k) u (φ.toEnd (b k))) = ∑ k, T u (b k) v (φ.toEnd (b k)) := by
    simp_rw [φ.toEnd_apply_eq_sum b, map_sum, map_smul, smul_eq_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hT.swap_pairs, φ.comm (b k) (b l)]
  rw [hswap]; ring

/-- Evaluating `barCurvatureOp` at `0` gives `0`. -/
@[simp] theorem barCurvatureOp_zero :
    barCurvatureOp (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by
  ext φ u v; simp [barCurvatureOp_apply_raw _ (stdOrthonormalBasis ℝ W)]

/-- Additivity of `barCurvatureOp` in the quadrilinear form. -/
theorem barCurvatureOp_add (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    barCurvatureOp (S + T) = barCurvatureOp S + barCurvatureOp T := by
  ext φ u v; simp only [barCurvatureOp_apply_raw _ (stdOrthonormalBasis ℝ W), LinearMap.add_apply,
    SymmetricTwoTensor.add_apply, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `barCurvatureOp` in the quadrilinear form. -/
@[simp] theorem barCurvatureOp_smul (c : ℝ) (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    barCurvatureOp (c • T) = c • barCurvatureOp T := by
  ext φ u v; simp only [barCurvatureOp_apply_raw _ (stdOrthonormalBasis ℝ W),
    LinearMap.smul_apply, SymmetricTwoTensor.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

private lemma sum_congr₃ {ι : Type*} [Fintype ι] {F G : ι → ι → ι → ℝ}
    (h : ∀ i j k, F i j k = G i j k) : (∑ i, ∑ j, ∑ k, F i j k) = ∑ i, ∑ j, ∑ k, G i j k :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ h i j k

private lemma sum_congr₄ {ι : Type*} [Fintype ι] {F G : ι → ι → ι → ι → ℝ}
    (h : ∀ i j k l, F i j k l = G i j k l) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, G i j k l :=
  Finset.sum_congr rfl fun i _ ↦ sum_congr₃ (h i)

private lemma ricci_contract_24 {ι : Type*} [Fintype ι] {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (htr : algebraicRicci T = 0)
    (b : OrthonormalBasis ι ℝ W) (u v : W) : ∑ a, T u (b a) v (b a) = 0 := by
  have h0 := congrArg (fun B : BilinForm ℝ W ↦ B u v) htr
  rw [algebraicRicci_eq_sum T b, LinearMap.zero_apply, LinearMap.zero_apply] at h0
  rw [show (∑ a, T u (b a) v (b a)) = -∑ a, T (b a) u v (b a) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ ↦ hT.1 u (b a) v (b a),
    h0, neg_zero]

private lemma sum_three_swap₁ {ι α : Type*} [Fintype ι] [Fintype α] (F : ι → α → α → ℝ) :
    (∑ j : ι, ∑ k : α, ∑ l : α, F j k l) = ∑ k : α, ∑ l : α, ∑ j : ι, F j k l :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

private lemma sum_four_swap₁ {ι α : Type*} [Fintype ι] [Fintype α] (F : ι → α → α → α → ℝ) :
    (∑ i : ι, ∑ j : α, ∑ k : α, ∑ l : α, F i j k l) =
      ∑ j : α, ∑ k : α, ∑ l : α, ∑ i : ι, F i j k l :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ sum_three_swap₁ _)

private lemma sum_four_cycle_last {α : Type*} [Fintype α] (F : α → α → α → α → ℝ) :
    (∑ a : α, ∑ k : α, ∑ l : α, ∑ p : α, F a k l p) =
      ∑ p : α, ∑ a : α, ∑ k : α, ∑ l : α, F a k l p :=
  (sum_four_swap₁ _).trans ((sum_four_swap₁ _).trans (sum_four_swap₁ _))

private lemma sum_swap_pairs {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l :=
  (sum_four_swap₁ F).trans (sum_four_swap₁ _)

private lemma sum_ite_left {α : Type*} [Fintype α] (a : α) (f : α → ℝ)
    [∀ x, Decidable (a = x)] : (∑ x, if a = x then f x else 0) = f a := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp

private lemma sum_j_traceless_contract {ι ι₀ : Type*} [Fintype ι] [Fintype ι₀]
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (hn : 1 ≤ finrank ℝ W)
    (b : OrthonormalBasis ι₀ ℝ W) (F : ι₀ → ι₀ → ι₀ → ι₀ → ℝ) :
    (∑ j, ∑ p, ∑ q, ∑ r, ∑ s, F p q r s * ((S j : SymmetricTwoTensor W) (b p) (b q) *
        (S j : SymmetricTwoTensor W) (b r) (b s))) =
      (1 / 2 : ℝ) * (∑ p, ∑ q, F p q p q) + (1 / 2 : ℝ) * (∑ p, ∑ q, F p q q p) -
        (1 / (finrank ℝ W : ℝ)) * (∑ p, ∑ r, F p p r r) := by
  classical
  rw [Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ sum_four_swap₁ _)]
  simp_rw [← Finset.mul_sum, sum_orthonormalBasis_tracelessSubspace S hn,
    b.inner_eq_ite, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hi1 (p q r : ι₀) : (∑ s, F p q r s * ((1 / 2 : ℝ) *
      ((if p = r then (1 : ℝ) else 0) * (if q = s then 1 else 0)))) =
      if p = r then (1 / 2 : ℝ) * F p q r q else 0 := by by_cases h : p = r <;> simp [h]; ring
  have hi2 (p q r : ι₀) : (∑ s, F p q r s * ((1 / 2 : ℝ) *
      ((if p = s then (1 : ℝ) else 0) * (if q = r then 1 else 0)))) =
      if q = r then (1 / 2 : ℝ) * F p q r p else 0 := by by_cases h : q = r <;> simp [h]; ring
  have hi3 (p q : ι₀) : (∑ r, ∑ s, F p q r s * ((1 / (finrank ℝ W : ℝ)) *
      (if p = q then (1 : ℝ) else 0) * (if r = s then 1 else 0))) =
      if p = q then (1 / (finrank ℝ W : ℝ)) * ∑ r, F p q r r else 0 := by
    by_cases h : p = q
    · simp only [h, ↓reduceIte, mul_one, mul_ite, mul_zero, sum_ite_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [h]
  simp_rw [hi1, hi2, hi3, sum_ite_left, ← Finset.mul_sum]

/-- Hilbert–Schmidt pairing formula for `barCurvatureOp T` in any orthonormal basis `b`. -/
theorem inner_barCurvatureOp_eq_sum {ι : Type*} [Fintype ι]
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (b : OrthonormalBasis ι ℝ W) (φ ψ : SymmetricTwoTensor W) : ⟪barCurvatureOp T φ, ψ⟫_ℝ =
      ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * φ (b k) (b l) * ψ (b i) (b j) := by
  rw [SymmetricTwoTensor.inner_eq_sum _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [barCurvatureOp_apply hT b φ (b i) (b j)]
  simp_rw [φ.toEnd_apply_eq_sum b, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For any algebraic curvature tensor `T`, `barCurvatureOp T` is self-adjoint on `S²(W)`. -/
theorem isSymmetric_barCurvatureOp {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) : (barCurvatureOp T).IsSymmetric := by
  intro φ ψ; let b := stdOrthonormalBasis ℝ W
  rw [inner_barCurvatureOp_eq_sum hT b φ ψ, real_inner_comm,
    inner_barCurvatureOp_eq_sum hT b ψ φ, sum_swap_pairs]
  exact sum_congr₄ fun k l i j ↦ by
    rw [hT.antisymm_first (b k) (b i), hT.antisymm_last (b i) (b k) (b l) (b j), neg_neg]; ring

/-- Metric trace of `barCurvatureOp T φ` in any orthonormal basis `b`. -/
theorem traceMap_barCurvatureOp_eq_sum {ι : Type*} [Fintype ι]
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (b : OrthonormalBasis ι ℝ W) (φ : SymmetricTwoTensor W) : traceMap W (barCurvatureOp T φ) =
      -∑ k, ∑ l, algebraicRicci T (b k) (b l) * φ (b k) (b l) := by
  rw [traceMap_eq_sum _ _ b]
  simp_rw [barCurvatureOp_apply hT b φ, φ.toEnd_apply_eq_sum b, map_sum, map_smul, smul_eq_mul]
  rw [sum_three_swap₁, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [algebraicRicci_eq_sum T b, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hT.antisymm_last (b i) (b k) (b l) (b i)]; ring

/-- If `algebraicRicci T = 0`, then `barCurvatureOp T` maps into `tracelessSubspace W`. -/
theorem barCurvatureOp_mem_tracelessSubspace_of_ricci_eq_zero
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (htr : algebraicRicci T = 0) (φ : SymmetricTwoTensor W) :
    barCurvatureOp T φ ∈ tracelessSubspace W := by
  rw [mem_tracelessSubspace_iff, traceMap_barCurvatureOp_eq_sum hT (stdOrthonormalBasis ℝ W)]
  simp [htr]

/-- The **curvature operator of the second kind** `R̊(T) : S₀²(W) →ₗ[ℝ] S₀²(W)` obtained by
compressing `barCurvatureOp T` to `tracelessSubspace W`. -/
def curvatureOpSecondKind (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    tracelessSubspace W →ₗ[ℝ] tracelessSubspace W :=
  (tracelessSubspace W).orthogonalProjectionOnto.toLinearMap ∘ₗ
    barCurvatureOp T ∘ₗ (tracelessSubspace W).subtype

/-- Unfolding formula for `curvatureOpSecondKind T`. -/
theorem curvatureOpSecondKind_def (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    curvatureOpSecondKind T = (tracelessSubspace W).orthogonalProjectionOnto.toLinearMap ∘ₗ
      barCurvatureOp T ∘ₗ (tracelessSubspace W).subtype := by rfl

/-- Pointwise evaluation formula for `curvatureOpSecondKind T φ`. -/
@[simp] theorem coe_curvatureOpSecondKind_apply
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : tracelessSubspace W) :
    (curvatureOpSecondKind T φ : SymmetricTwoTensor W) =
      (tracelessSubspace W).starProjection (barCurvatureOp T (φ : SymmetricTwoTensor W)) := by
  simp [curvatureOpSecondKind_def]

/-- When `algebraicRicci T = 0`, `curvatureOpSecondKind T φ` equals `barCurvatureOp T φ`. -/
theorem coe_curvatureOpSecondKind_of_ricci_eq_zero
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (htr : algebraicRicci T = 0) (φ : tracelessSubspace W) :
    (curvatureOpSecondKind T φ : SymmetricTwoTensor W) =
      barCurvatureOp T (φ : SymmetricTwoTensor W) := by
  rw [coe_curvatureOpSecondKind_apply, Submodule.starProjection_eq_self_iff.mpr
    (barCurvatureOp_mem_tracelessSubspace_of_ricci_eq_zero hT htr _)]

/-- Inner product identity on `S₀²(W)`: `⟪R̊(T) φ, ψ⟫_ℝ = ⟪R̄(T) φ, ψ⟫_ℝ`. -/
theorem inner_curvatureOpSecondKind_eq
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ ψ : tracelessSubspace W) :
    ⟪curvatureOpSecondKind T φ, ψ⟫_ℝ =
      ⟪barCurvatureOp T (φ : SymmetricTwoTensor W), (ψ : SymmetricTwoTensor W)⟫_ℝ := by
  rw [real_inner_comm, curvatureOpSecondKind_def, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]

/-- For any algebraic curvature tensor `T`, `curvatureOpSecondKind T` is symmetric on `S₀²(W)`. -/
theorem isSymmetric_curvatureOpSecondKind {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) : (curvatureOpSecondKind T).IsSymmetric := by
  intro φ ψ; rw [inner_curvatureOpSecondKind_eq, isSymmetric_barCurvatureOp hT, real_inner_comm,
    ← inner_curvatureOpSecondKind_eq, real_inner_comm]

/-- `curvatureOpSecondKind 0 = 0`. -/
@[simp] theorem curvatureOpSecondKind_zero :
    curvatureOpSecondKind (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by
  ext φ u v; simp [curvatureOpSecondKind_def]

/-- Additivity of `curvatureOpSecondKind` in `T`. -/
theorem curvatureOpSecondKind_add (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    curvatureOpSecondKind (S + T) = curvatureOpSecondKind S + curvatureOpSecondKind T := by
  ext φ u v; simp [barCurvatureOp_add]

/-- Scalar homogeneity of `curvatureOpSecondKind` in `T`. -/
@[simp] theorem curvatureOpSecondKind_smul (c : ℝ) (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    curvatureOpSecondKind (c • T) = c • curvatureOpSecondKind T := by
  ext φ u v; simp [barCurvatureOp_smul]

/-- Action of `barCurvatureOp` on `(κ / 2) • (g ⊙ g)`. -/
theorem barCurvatureOp_constCurvature (κ : ℝ) (φ : SymmetricTwoTensor W) :
    barCurvatureOp ((κ / 2) • BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) φ =
      κ • φ - (κ * traceMap W φ) • metricTwoTensor W := by
  let b := stdOrthonormalBasis ℝ W; ext u v
  rw [barCurvatureOp_apply (IsAlgebraicCurvatureTensor.constCurvature κ) b φ u v]
  simp only [LinearMap.smul_apply, kulkarniNomizu_apply, innerₗ_apply_apply, smul_eq_mul,
    SymmetricTwoTensor.sub_apply, SymmetricTwoTensor.smul_apply, metricTwoTensor_apply]
  have h1 : ∑ k, ⟪u, φ.toEnd (b k)⟫_ℝ * ⟪b k, v⟫_ℝ = φ u v := by
    simp_rw [φ.inner_toEnd_right, ← φ.inner_toEnd_left]
    rw [b.sum_inner_mul_inner, φ.inner_toEnd_left]
  have htr : ∑ k, ⟪b k, φ.toEnd (b k)⟫_ℝ = traceMap W φ := by
    simp_rw [φ.inner_toEnd_right, ← traceMap_eq_sum W φ b]
  rw [← Finset.mul_sum]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    h1, show ∑ k, ⟪b k, v⟫_ℝ * ⟪u, φ.toEnd (b k)⟫_ℝ = φ u v by
      simpa only [mul_comm] using h1, htr]; ring

/-- On `(κ / 2) • (g ⊙ g)`, `curvatureOpSecondKind` equals `+κ • LinearMap.id`. -/
theorem curvatureOpSecondKind_constCurvature (κ : ℝ) :
    curvatureOpSecondKind ((κ / 2) • BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) =
      κ • LinearMap.id := by
  ext φ u v; rw [coe_curvatureOpSecondKind_apply, barCurvatureOp_constCurvature,
    (mem_tracelessSubspace_iff W).mp φ.2, mul_zero, zero_smul, sub_zero,
    Submodule.starProjection_eq_self_iff.mpr ((tracelessSubspace W).smul_mem κ φ.2)]; simp

/-- Ascending eigenvalues `λ₀ ≤ ⋯ ≤ λ_{N-1}` of `curvatureOpSecondKind T`. -/
def secondKindEigenvalues {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) : Fin (finrank ℝ (tracelessSubspace W)) → ℝ :=
  (isSymmetric_curvatureOpSecondKind hT).eigenvaluesAsc rfl

/-- Definitional unfolding of `secondKindEigenvalues hT`. -/
theorem secondKindEigenvalues_def {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) :
    secondKindEigenvalues hT = (isSymmetric_curvatureOpSecondKind hT).eigenvaluesAsc rfl := by rfl

/-- `secondKindEigenvalues hT` is nondecreasing. -/
theorem secondKindEigenvalues_monotone {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) : Monotone (secondKindEigenvalues hT) :=
  (isSymmetric_curvatureOpSecondKind hT).eigenvaluesAsc_monotone rfl

/-- Proof irrelevance in `T` for `secondKindEigenvalues`. -/
theorem secondKindEigenvalues_congr {S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (h : S = T) (hS : IsAlgebraicCurvatureTensor S) (hT : IsAlgebraicCurvatureTensor T) :
    secondKindEigenvalues hS = secondKindEigenvalues hT := by subst h; rfl

/-- Orthonormal eigenbasis of `tracelessSubspace W` realizing `secondKindEigenvalues hT`. -/
theorem exists_orthonormalBasis_eigenvectors_secondKind
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ (tracelessSubspace W))) ℝ (tracelessSubspace W),
      ∀ j, curvatureOpSecondKind T (b j) = secondKindEigenvalues hT j • b j := by
  let b₀ := (isSymmetric_curvatureOpSecondKind hT).eigenvectorBasis rfl
  refine ⟨b₀.reindex Fin.revPerm, fun j ↦ ?_⟩
  simp only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply, b₀,
    secondKindEigenvalues_def, LinearMap.IsSymmetric.eigenvaluesAsc_def]
  exact (isSymmetric_curvatureOpSecondKind hT).apply_eigenvectorBasis rfl j.rev

private lemma secondKindEigenvalues_eq_of_eq_smul_id {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (κ : ℝ) (hop : curvatureOpSecondKind T = κ • LinearMap.id)
    (j : Fin (finrank ℝ (tracelessSubspace W))) : secondKindEigenvalues hT j = κ := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eigenvectors_secondKind hT
  have h1 := congrArg (fun x ↦ ⟪x, b j⟫_ℝ) (hb j)
  simp only [hop, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one] at h1; exact h1.symm

/-- Every second-kind eigenvalue of the zero tensor is `0`. -/
@[simp] theorem secondKindEigenvalues_zero (j : Fin (finrank ℝ (tracelessSubspace W))) :
    secondKindEigenvalues (IsAlgebraicCurvatureTensor.zero (W := W)) j = 0 :=
  secondKindEigenvalues_eq_of_eq_smul_id _ 0 (by simp) j

/-- On `(κ / 2) • (g ⊙ g)`, every second-kind eigenvalue equals `κ`. -/
theorem secondKindEigenvalues_constCurvature (κ : ℝ) (j : Fin (finrank ℝ (tracelessSubspace W))) :
    secondKindEigenvalues (IsAlgebraicCurvatureTensor.constCurvature (W := W) κ) j = κ :=
  secondKindEigenvalues_eq_of_eq_smul_id _ κ (curvatureOpSecondKind_constCurvature κ) j
end CurvatureOperator

/-! ### 3. Trace and Norm Identities -/

section TraceAndNorm

section AlgebraicTraceNorm

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma two_dvd_sub_one_mul_add_two (n : ℕ) : 2 ∣ (n - 1) * (n + 2) := by
  rcases n with _ | m; · simp
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp only [Nat.add_sub_cancel]
  · exact ⟨k * (2 * k + 3), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 2), by ring⟩

private lemma cast_finrank_tracelessSubspace (hn : 1 ≤ finrank ℝ W) :
    (finrank ℝ (tracelessSubspace W) : ℝ) =
      ((finrank ℝ W : ℝ) - 1) * ((finrank ℝ W : ℝ) + 2) / 2 := by
  rw [finrank_tracelessSubspace,
    Nat.cast_div (two_dvd_sub_one_mul_add_two (finrank ℝ W)) (by norm_num)]; push_cast [hn]; ring

/-- Trace formula for the curvature operator of the second kind:
`tr R̊(T) = ((n + 2) / (2 n)) * algebraicScalar T` whenever `1 ≤ dim W`. -/
theorem trace_curvatureOpSecondKind {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) (hn : 1 ≤ finrank ℝ W) :
    LinearMap.trace ℝ (tracelessSubspace W) (curvatureOpSecondKind T) =
      ((finrank ℝ W : ℝ) + 2) / (2 * (finrank ℝ W : ℝ)) * algebraicScalar T := by
  let S := stdOrthonormalBasis ℝ (tracelessSubspace W); let b := stdOrthonormalBasis ℝ W
  have hn0 : (finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (j : Fin (finrank ℝ (tracelessSubspace W))) :
      ⟪S j, curvatureOpSecondKind T (S j)⟫_ℝ = ∑ k, ∑ l, ∑ i, ∑ p, T (b i) (b k) (b p) (b l) *
        ((S j : SymmetricTwoTensor W) (b k) (b l) *
          (S j : SymmetricTwoTensor W) (b i) (b p)) := by
    rw [real_inner_comm, inner_curvatureOpSecondKind_eq, inner_barCurvatureOp_eq_sum hT b,
      sum_swap_pairs]; exact sum_congr₄ fun _ _ _ _ ↦ by ring
  rw [LinearMap.trace_eq_sum_inner _ S]
  simp_rw [hterm, sum_j_traceless_contract S hn b (fun k l i p ↦ T (b i) (b k) (b p) (b l))]
  have h2 : (∑ k, ∑ l, T (b l) (b k) (b k) (b l)) = algebraicScalar T := by
    simp_rw [algebraicScalar_eq_sum T b, algebraicRicci_eq_sum T b]
  have h3 : (∑ k, ∑ i, T (b i) (b k) (b i) (b k)) = -algebraicScalar T := by
    simp_rw [algebraicScalar_eq_sum T b, algebraicRicci_eq_sum T b,
      fun k i ↦ hT.2 (b i) (b k) (b i) (b k), Finset.sum_neg_distrib]
  simp only [hT.diag_first, Finset.sum_const_zero, h2, h3]; field_simp; ring

/-- Sum of the ascending eigenvalues of `curvatureOpSecondKind T`:
`∑ j, λ_j = ((n + 2) / (2 n)) * algebraicScalar T` whenever `1 ≤ dim W`. -/
theorem sum_secondKindEigenvalues_eq {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hT : IsAlgebraicCurvatureTensor T) (hn : 1 ≤ finrank ℝ W) :
    ∑ j, secondKindEigenvalues hT j =
      ((finrank ℝ W : ℝ) + 2) / (2 * (finrank ℝ W : ℝ)) * algebraicScalar T := by
  rw [secondKindEigenvalues_def,
    (isSymmetric_curvatureOpSecondKind hT).sum_eigenvaluesAsc_eq_re_trace rfl,
    RCLike.re_to_real, trace_curvatureOpSecondKind hT hn]

private lemma trace_comp_self_eq_sum_norm_sq {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] {A : V →ₗ[ℝ] V}
    (hA : A.IsSymmetric) (b : OrthonormalBasis ι ℝ V) :
    LinearMap.trace ℝ V (A ∘ₗ A) = ∑ k, ‖A (b k)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [LinearMap.comp_apply, ← hA, real_inner_self_eq_norm_sq]

private lemma sum_sq_eigenvaluesAsc_eq_sum_norm_sq {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι] {A : V →ₗ[ℝ] V}
    (hA : A.IsSymmetric) {N : ℕ} (hn : finrank ℝ V = N) (b : OrthonormalBasis ι ℝ V) :
    ∑ j, (hA.eigenvaluesAsc hn j) ^ 2 = ∑ k, ‖A (b k)‖ ^ 2 := by
  let e := hA.eigenvectorBasis hn
  have hLHS : ∑ j, (hA.eigenvaluesAsc hn j) ^ 2 = ∑ i, ‖A (e i)‖ ^ 2 := by
    rw [show ∑ j, (hA.eigenvaluesAsc hn j) ^ 2 = ∑ i, (hA.eigenvalues hn i) ^ 2 from
      Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
        simp [LinearMap.IsSymmetric.eigenvaluesAsc_def]]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [e, hA.apply_eigenvectorBasis hn i, norm_smul, e.orthonormal.1 i]
  exact (hLHS.trans (trace_comp_self_eq_sum_norm_sq hA e).symm).trans
    (trace_comp_self_eq_sum_norm_sq hA b)

private lemma sum_four_swap_second_fourth_eq_half {ι : Type*} [Fintype ι] {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ p, ∑ a, ∑ c, T (b i) (b a) (b p) (b c) * T (b i) (b c) (b p) (b a) =
      (1 / 2 : ℝ) * quadHilbertSchmidtNormSq T := by
  let X := ∑ i, ∑ p, ∑ a, ∑ c, T (b i) (b a) (b p) (b c) * T (b i) (b c) (b p) (b a)
  let Y := ∑ i, ∑ p, ∑ a, ∑ c, T (b i) (b a) (b p) (b c) * T (b i) (b p) (b a) (b c)
  have hXY : X = Y := Finset.sum_congr rfl fun i _ ↦ (sum_congr₃ fun p a c ↦ by
    rw [hT.2 (b i) (b a) (b p) (b c), hT.2 (b i) (b c) (b p) (b a)]; ring).trans
      ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))
  have hcyc (i p a c : ι) : T (b i) (b a) (b p) (b c) * T (b i) (b c) (b p) (b a) =
      (T (b i) (b a) (b p) (b c)) ^ 2 -
        T (b i) (b a) (b p) (b c) * T (b i) (b p) (b a) (b c) := by
    have hc := hT.4 (b i) (b c) (b p) (b a)
    rw [hT.3 (b c) (b p) (b i) (b a), hT.2 (b i) (b a) (b c) (b p),
      hT.1 (b p) (b i), hT.2 (b i) (b p) (b c) (b a), neg_neg] at hc
    rw [show T (b i) (b c) (b p) (b a) = T (b i) (b a) (b p) (b c) - T (b i) (b p) (b a) (b c)
      from by linarith]; ring
  have hXY_sum : X = quadHilbertSchmidtNormSq T - Y := by
    rw [quadHilbertSchmidtNormSq_eq_sum T b]; simp_rw [X, hcyc, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm) rfl
  change X = _; linarith

/-- For any algebraic curvature tensor `T` with `algebraicRicci T = 0`, the sum of squares of
its second-kind eigenvalues equals `(3 / 4) * quadHilbertSchmidtNormSq T`. -/
theorem sum_sq_secondKindEigenvalues_of_ricci_eq_zero
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (htr : algebraicRicci T = 0) :
    ∑ j, (secondKindEigenvalues hT j) ^ 2 = (3 / 4 : ℝ) * quadHilbertSchmidtNormSq T := by
  rcases Nat.eq_zero_or_pos (finrank ℝ W) with hn0 | hn
  · have : IsEmpty (Fin (finrank ℝ (tracelessSubspace W))) :=
      (by rw [finrank_tracelessSubspace, hn0] :
        finrank ℝ (tracelessSubspace W) = 0) ▸ inferInstance
    have : IsEmpty (Fin (finrank ℝ W)) := hn0 ▸ inferInstance
    simp [quadHilbertSchmidtNormSq_eq_sum T (stdOrthonormalBasis ℝ W)]
  · let S := stdOrthonormalBasis ℝ (tracelessSubspace W); let b := stdOrthonormalBasis ℝ W
    rw [secondKindEigenvalues_def, sum_sq_eigenvaluesAsc_eq_sum_norm_sq
      (V := tracelessSubspace W) (isSymmetric_curvatureOpSecondKind hT) rfl S]
    have hnorm (j : Fin (finrank ℝ (tracelessSubspace W))) : ‖curvatureOpSecondKind T (S j)‖ ^ 2 =
        ∑ i, ∑ p, ∑ a, ∑ c, ∑ d, ∑ q, T (b i) (b a) (b p) (b c) * T (b i) (b d) (b p) (b q) *
          ((S j : SymmetricTwoTensor W) (b a) (b c) *
            (S j : SymmetricTwoTensor W) (b d) (b q)) := by
      rw [← Submodule.norm_coe, coe_curvatureOpSecondKind_of_ricci_eq_zero hT htr (S j),
        SymmetricTwoTensor.norm_sq_eq_sum _ b]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [barCurvatureOp_apply hT b]; simp_rw [(S j : SymmetricTwoTensor W).toEnd_apply_eq_sum b,
        map_sum, map_smul, smul_eq_mul, sq, Finset.sum_mul, Finset.mul_sum]
      exact sum_congr₄ fun _ _ _ _ ↦ by ring
    simp_rw [hnorm]; rw [sum_three_swap₁]
    simp_rw [fun i p ↦ sum_j_traceless_contract S hn b
      (fun a c d q ↦ T (b i) (b a) (b p) (b c) * T (b i) (b d) (b p) (b q)),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hp1 : (∑ i, ∑ p, ∑ a, ∑ c, T (b i) (b a) (b p) (b c) * T (b i) (b a) (b p) (b c)) =
        quadHilbertSchmidtNormSq T := by
      rw [quadHilbertSchmidtNormSq_eq_sum T b]; simp_rw [← sq]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hp1, sum_four_swap_second_fourth_eq_half hT b]
    simp_rw [ricci_contract_24 hT htr b, mul_zero, Finset.sum_const_zero]; ring

/-- Dual form of `sum_sq_secondKindEigenvalues_of_ricci_eq_zero`:
`‖T‖_HS² = (4 / 3) * ∑ j, (secondKindEigenvalues hT j) ^ 2`. -/
theorem quadHilbertSchmidtNormSq_eq_mul_sum_sq_secondKindEigenvalues_of_ricci_eq_zero
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (htr : algebraicRicci T = 0) :
    quadHilbertSchmidtNormSq T = (4 / 3 : ℝ) * ∑ j, (secondKindEigenvalues hT j) ^ 2 := by
  rw [sum_sq_secondKindEigenvalues_of_ricci_eq_zero hT htr]; ring
end AlgebraicTraceNorm

section EinsteinIdentities

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
  [ContMDiffCovariantDerivative cov ∞]

/-- On an Einstein manifold of dimension `n ≥ 3`, the curvature operator of the second kind of
`Rm_x` shifts that of `W_x` by `λ̄ • id`, where `λ̄ = Scal(x) / (n (n - 1))`. -/
theorem curvatureOpSecondKind_riemannCurvatureTensor_of_isEinsteinAt
    (x : M) (heinst : cov.IsEinsteinAt x) (hn : 3 ≤ finrank ℝ (TangentSpace I x)) :
    curvatureOpSecondKind (cov.riemannCurvatureTensor x) =
      curvatureOpSecondKind (cov.weylTensor x) + (cov.scalarCurvature x /
        ((finrank ℝ (TangentSpace I x) : ℝ) * ((finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
        LinearMap.id := by
  have hn_r : (3 : ℝ) ≤ finrank ℝ (TangentSpace I x) := by exact_mod_cast hn
  let n : ℝ := finrank ℝ (TangentSpace I x)
  have hRm := cov.riemannCurvatureTensor_eq_weyl_add_tracelessRicci_add_scalar x hn
  rw [isEinsteinAt_iff] at heinst
  rw [heinst, map_zero, LinearMap.zero_apply, smul_zero, add_zero] at hRm
  have hdiv : cov.scalarCurvature x / (2 * n * (n - 1)) =
      (cov.scalarCurvature x / (n * (n - 1))) / 2 := by
    field_simp [show n ≠ 0 by linarith, show n - 1 ≠ 0 by linarith]
  rw [hRm, hdiv, curvatureOpSecondKind_add, curvatureOpSecondKind_constCurvature]

/-- Scalar-average formula for the sum of second-kind eigenvalues of
`cov.riemannCurvatureTensor x` when `2 ≤ dim T_x M`: `∑ j, λ_j = N * (Scal(x) / (n (n - 1)))`. -/
theorem sum_secondKindEigenvalues_riemannCurvatureTensor
    [IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y)]
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 2 ≤ finrank ℝ (TangentSpace I x)) :
    ∑ j, secondKindEigenvalues
        (IsAlgebraicCurvatureTensor.riemannCurvatureTensor cov hcov ht x) j =
      (finrank ℝ (tracelessSubspace (TangentSpace I x)) : ℝ) * (cov.scalarCurvature x /
        ((finrank ℝ (TangentSpace I x) : ℝ) * ((finrank ℝ (TangentSpace I x) : ℝ) - 1))) := by
  have hn_r : (2 : ℝ) ≤ finrank ℝ (TangentSpace I x) := by exact_mod_cast hn
  have hn0 : (finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by linarith
  have hn1 : (finrank ℝ (TangentSpace I x) : ℝ) - 1 ≠ 0 := by linarith
  rw [sum_secondKindEigenvalues_eq _ (by omega), algebraicScalar_riemannCurvatureTensor,
    cast_finrank_tracelessSubspace (by omega)]; field_simp

private lemma eigenvaluesAsc_add_smul_id {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (c : ℝ) {n : ℕ} (hn : finrank ℝ V = n)
    (hAc : (A + c • (LinearMap.id : V →ₗ[ℝ] V)).IsSymmetric) (j : Fin n) :
    hAc.eigenvaluesAsc hn j = hA.eigenvaluesAsc hn j + c := by
  let w := hA.eigenvectorBasis hn; let μ : Fin n → ℝ := fun i ↦ hA.eigenvalues hn i + c
  have hw : ∀ i, (A + c • (LinearMap.id : V →ₗ[ℝ] V)) (w i) = μ i • w i := fun i ↦ by
    simp [w, μ, hA.apply_eigenvectorBasis hn i, add_smul]
  have heq := hAc.eigenvalues_eq_of_eigenbasis hn w
    (fun _ _ hik ↦ add_le_add (hA.eigenvalues_antitone hn hik) le_rfl) hw
  simp only [LinearMap.IsSymmetric.eigenvaluesAsc_def, heq]

/-- On an Einstein manifold of dimension `n ≥ 3`, each ascending eigenvalue of `R̊(Rm_x)` equals
the corresponding eigenvalue of `R̊(W_x)` shifted by `λ̄ = Scal(x) / (n (n - 1))`. -/
theorem secondKindEigenvalues_riemannCurvatureTensor_eq_weyl_add
    [IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y)]
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (heinst : cov.IsEinsteinAt x)
    (hn : 3 ≤ finrank ℝ (TangentSpace I x))
    (j : Fin (finrank ℝ (tracelessSubspace (TangentSpace I x)))) :
    secondKindEigenvalues (IsAlgebraicCurvatureTensor.riemannCurvatureTensor cov hcov ht x) j =
      secondKindEigenvalues (IsAlgebraicCurvatureTensor.weylTensor cov hcov ht x) j +
        cov.scalarCurvature x / ((finrank ℝ (TangentSpace I x) : ℝ) *
          ((finrank ℝ (TangentSpace I x) : ℝ) - 1)) := by
  have hop := curvatureOpSecondKind_riemannCurvatureTensor_of_isEinsteinAt cov x heinst hn
  have hsymW := isSymmetric_curvatureOpSecondKind
    (IsAlgebraicCurvatureTensor.weylTensor cov hcov ht x)
  have hsymRm := isSymmetric_curvatureOpSecondKind
    (IsAlgebraicCurvatureTensor.riemannCurvatureTensor cov hcov ht x)
  rw [secondKindEigenvalues_def, secondKindEigenvalues_def,
    hsymRm.eigenvaluesAsc_congr hop (hop ▸ hsymRm) rfl]
  exact eigenvaluesAsc_add_smul_id hsymW _ rfl (hop ▸ hsymRm) j

/-- **Weyl eigenvalue squared-sum formula on Einstein manifolds (`n ≥ 3`)**:
`‖W_x‖_HS² = (4 / 3) * (∑ j, λ_j(R̊_x)² - N * λ̄²)`, where `λ̄ = Scal(x) / (n (n - 1))`. -/
theorem quadHilbertSchmidtNormSq_weylTensor_eq_of_isEinsteinAt
    [IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y)]
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (heinst : cov.IsEinsteinAt x)
    (hn : 3 ≤ finrank ℝ (TangentSpace I x)) :
    quadHilbertSchmidtNormSq (cov.weylTensor x) = (4 / 3 : ℝ) *
      ((∑ j, (secondKindEigenvalues
          (IsAlgebraicCurvatureTensor.riemannCurvatureTensor cov hcov ht x) j) ^ 2) -
        (finrank ℝ (tracelessSubspace (TangentSpace I x)) : ℝ) *
          (cov.scalarCurvature x / ((finrank ℝ (TangentSpace I x) : ℝ) *
            ((finrank ℝ (TangentSpace I x) : ℝ) - 1))) ^ 2) := by
  have hW_curv := IsAlgebraicCurvatureTensor.weylTensor cov hcov ht x
  have hW_sum0 : ∑ j, secondKindEigenvalues hW_curv j = 0 := by
    rw [sum_secondKindEigenvalues_eq hW_curv (by omega),
      algebraicScalar_weylTensor_eq_zero cov x (by omega), mul_zero]
  simp_rw [secondKindEigenvalues_riemannCurvatureTensor_eq_weyl_add cov hcov ht x heinst hn,
    add_sq, Finset.sum_add_distrib, show ∀ a b : ℝ, 2 * a * b = (2 * b) * a from
      fun _ _ ↦ by ring, ← Finset.mul_sum, hW_sum0, mul_zero, add_zero, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, add_sub_cancel_right,
    ← quadHilbertSchmidtNormSq_eq_mul_sum_sq_secondKindEigenvalues_of_ricci_eq_zero hW_curv
      (algebraicRicci_weylTensor_eq_zero cov x (by omega))]
end EinsteinIdentities
end TraceAndNorm

/-! ### 4. Action Norm Identity, Pointwise Unit Bound, and Weighted Weyl Estimate -/

section WeightedWeylEstimate

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private def slotQuad₁ (S : SymmetricTwoTensor W) (T : QuadForm W) : QuadForm W := T ∘ₗ S.toEnd

private def slotQuad₂ (S : SymmetricTwoTensor W) (T : QuadForm W) : QuadForm W :=
  (T.flip ∘ₗ S.toEnd).flip

private def quadMap34 (L : (W →ₗ[ℝ] W →ₗ[ℝ] ℝ) →ₗ[ℝ] (W →ₗ[ℝ] W →ₗ[ℝ] ℝ))
    (T : QuadForm W) : QuadForm W :=
  LinearMap.mk₂ ℝ (fun u v ↦ L (T u v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private def slotQuad₃ (S : SymmetricTwoTensor W) (T : QuadForm W) : QuadForm W :=
  quadMap34 (LinearMap.lcomp ℝ (W →ₗ[ℝ] ℝ) S.toEnd) T

private def slotQuad₄ (S : SymmetricTwoTensor W) (T : QuadForm W) : QuadForm W :=
  quadMap34 ⟨⟨fun B ↦ (B.flip ∘ₗ S.toEnd).flip, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ T

private lemma slotQuad₁_basis {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (T : QuadForm W) (b : OrthonormalBasis ι ℝ W) (i a k l : ι) :
    slotQuad₁ S T (b i) (b a) (b k) (b l) =
      ∑ p, T (b p) (b a) (b k) (b l) * S (b i) (b p) := by
  change T (S.toEnd (b i)) (b a) (b k) (b l) = _; simp [S.toEnd_apply_eq_sum b, mul_comm]

private lemma slotQuad₂_basis {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (T : QuadForm W) (b : OrthonormalBasis ι ℝ W) (i a k l : ι) :
    slotQuad₂ S T (b i) (b a) (b k) (b l) =
      ∑ p, T (b i) (b p) (b k) (b l) * S (b a) (b p) := by
  change T (b i) (S.toEnd (b a)) (b k) (b l) = _; simp [S.toEnd_apply_eq_sum b, mul_comm]

private lemma slotQuad₃_basis {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (T : QuadForm W) (b : OrthonormalBasis ι ℝ W) (i a k l : ι) :
    slotQuad₃ S T (b i) (b a) (b k) (b l) =
      ∑ p, T (b i) (b a) (b p) (b l) * S (b k) (b p) := by
  change T (b i) (b a) (S.toEnd (b k)) (b l) = _; simp [S.toEnd_apply_eq_sum b, mul_comm]

private lemma quadHS_neg12 (F F' G G' : QuadForm W)
    (hF : ∀ u v w z, F' u v w z = -F v u w z) (hG : ∀ u v w z, G' u v w z = -G v u w z) :
    quadHilbertSchmidtInner F' G' = quadHilbertSchmidtInner F G := by
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtInner_eq_sum _ _ b, quadHilbertSchmidtInner_eq_sum _ _ b, Finset.sum_comm]
  exact sum_congr₄ fun _ _ _ _ ↦ by rw [hF, hG, neg_mul_neg]

private lemma quadHS_neg34 (F F' G G' : QuadForm W)
    (hF : ∀ u v w z, F' u v w z = -F u v z w) (hG : ∀ u v w z, G' u v w z = -G u v z w) :
    quadHilbertSchmidtInner F' G' = quadHilbertSchmidtInner F G := by
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtInner_eq_sum _ _ b, quadHilbertSchmidtInner_eq_sum _ _ b]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hF, hG, neg_mul_neg])

private lemma quadHS_swapPairs (F F' G G' : QuadForm W)
    (hF : ∀ u v w z, F' u v w z = F w z u v) (hG : ∀ u v w z, G' u v w z = G w z u v) :
    quadHilbertSchmidtInner F' G' = quadHilbertSchmidtInner F G := by
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtInner_eq_sum _ _ b, quadHilbertSchmidtInner_eq_sum _ _ b, sum_swap_pairs]
  exact sum_congr₄ fun _ _ _ _ ↦ by rw [hF, hG]

private lemma quadHilbertSchmidtNormSq_symActionQuad_expand {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (S : SymmetricTwoTensor W) :
    quadHilbertSchmidtNormSq (symActionQuad S T) =
      4 * quadHilbertSchmidtNormSq (slotQuad₁ S T) +
      4 * quadHilbertSchmidtInner (slotQuad₁ S T) (slotQuad₂ S T) +
      8 * quadHilbertSchmidtInner (slotQuad₁ S T) (slotQuad₃ S T) := by
  let A₁ := slotQuad₁ S T; let A₂ := slotQuad₂ S T
  let A₃ := slotQuad₃ S T; let A₄ := slotQuad₄ S T
  have h22 := quadHS_neg12 A₁ A₂ A₁ A₂ (fun _ _ _ _ ↦ hT.1 _ _ _ _)
    fun _ _ _ _ ↦ hT.1 _ _ _ _
  have h33 := quadHS_swapPairs A₁ A₃ A₁ A₃ (fun _ _ _ _ ↦ hT.3 _ _ _ _)
    fun _ _ _ _ ↦ hT.3 _ _ _ _
  have h44 := (quadHS_swapPairs A₂ A₄ A₂ A₄ (fun _ _ _ _ ↦ hT.3 _ _ _ _)
    fun _ _ _ _ ↦ hT.3 _ _ _ _).trans h22
  have h34 := quadHS_swapPairs A₁ A₃ A₂ A₄ (fun _ _ _ _ ↦ hT.3 _ _ _ _)
    fun _ _ _ _ ↦ hT.3 _ _ _ _
  have h14 := quadHS_neg34 A₁ A₁ A₃ A₄ (fun _ _ _ _ ↦ hT.2 _ _ _ _)
    fun _ _ _ _ ↦ hT.2 _ _ _ _
  have h23 := quadHS_neg12 A₁ A₂ A₃ A₃ (fun _ _ _ _ ↦ hT.1 _ _ _ _)
    fun _ _ _ _ ↦ hT.1 _ _ _ _
  have h24 := (quadHS_neg12 A₁ A₂ A₄ A₄ (fun _ _ _ _ ↦ hT.1 _ _ _ _)
    fun _ _ _ _ ↦ hT.1 _ _ _ _).trans h14
  have hsplit : symActionQuad S T = A₁ + A₂ + A₃ + A₄ := by
    ext u v w z; simp only [symActionQuad_apply, LinearMap.add_apply]; rfl
  rw [hsplit, quadHilbertSchmidtNormSq_def]
  simp only [quadHilbertSchmidtInner_add_left, quadHilbertSchmidtInner_add_right]
  rw [h22, h33, h44, quadHilbertSchmidtInner_comm A₂ A₁, quadHilbertSchmidtInner_comm A₃ A₁,
    quadHilbertSchmidtInner_comm A₄ A₁, quadHilbertSchmidtInner_comm A₃ A₂,
    quadHilbertSchmidtInner_comm A₄ A₂, quadHilbertSchmidtInner_comm A₄ A₃, h34, h14, h23, h24]
  simp only [← quadHilbertSchmidtNormSq_def]; ring

private lemma sum_slot1_normSq {ι : Type*} [Fintype ι] (T : QuadForm W) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) :
    (∑ j : ι, quadHilbertSchmidtNormSq (slotQuad₁ (S j : SymmetricTwoTensor W) T)) =
      ((finrank ℝ (tracelessSubspace W) : ℝ) / (finrank ℝ W : ℝ)) *
        quadHilbertSchmidtNormSq T := by
  classical
  let b := stdOrthonormalBasis ℝ W
  have hn0 : (finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M (p q : Fin (finrank ℝ W)) : ℝ :=
    ∑ a, ∑ k, ∑ l, T (b p) (b a) (b k) (b l) * T (b q) (b a) (b k) (b l)
  have hterm (j : ι) : quadHilbertSchmidtNormSq (slotQuad₁ (S j : SymmetricTwoTensor W) T) =
      ∑ i, ∑ p, ∑ r, ∑ q, (if i = r then M p q else 0) * ((S j : SymmetricTwoTensor W)
        (b i) (b p) * (S j : SymmetricTwoTensor W) (b r) (b q)) := by
    rw [quadHilbertSchmidtNormSq_eq_sum _ b]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ p, ∑ q, M p q *
        ((S j : SymmetricTwoTensor W) (b i) (b p) * (S j : SymmetricTwoTensor W) (b i) (b q))
    · simp_rw [sq, slotQuad₁_basis, Finset.sum_mul, Finset.mul_sum]; rw [sum_four_cycle_last]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [sum_four_cycle_last]
      exact Finset.sum_congr rfl fun q _ ↦ by
        simp_rw [M, Finset.sum_mul]; exact sum_congr₃ fun _ _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun p _ ↦ ?_; symm; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ by simp_rw [ite_mul, zero_mul, sum_ite_left]
  simp_rw [hterm]
  rw [sum_j_traceless_contract S hn b (fun i p r q ↦ if i = r then M p q else 0)]
  have hM : ∑ p, M p p = quadHilbertSchmidtNormSq T := by
    rw [quadHilbertSchmidtNormSq_eq_sum T b]; simp_rw [M, ← sq]
  simp only [ite_true, sum_ite_left, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hM,
    cast_finrank_tracelessSubspace hn]; field_simp; ring

private lemma sum_slot1_slot2 {ι : Type*} [Fintype ι] {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) :
    (∑ j : ι, quadHilbertSchmidtInner
        (slotQuad₁ (S j : SymmetricTwoTensor W) T) (slotQuad₂ (S j : SymmetricTwoTensor W) T)) =
      (-(1 / 2 : ℝ) - 1 / (finrank ℝ W : ℝ)) * quadHilbertSchmidtNormSq T := by
  let b := stdOrthonormalBasis ℝ W
  have hterm (j : ι) : quadHilbertSchmidtInner
        (slotQuad₁ (S j : SymmetricTwoTensor W) T) (slotQuad₂ (S j : SymmetricTwoTensor W) T) =
      ∑ k, ∑ l, ∑ i, ∑ p, ∑ a, ∑ q, (T (b p) (b a) (b k) (b l) * T (b i) (b q) (b k) (b l)) *
        ((S j : SymmetricTwoTensor W) (b i) (b p) *
          (S j : SymmetricTwoTensor W) (b a) (b q)) := by
    rw [quadHilbertSchmidtInner_eq_sum _ _ b, sum_swap_pairs]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [slotQuad₁_basis, slotQuad₂_basis, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (sum_congr₃ fun _ _ _ ↦ by ring)
  simp_rw [hterm]; rw [sum_three_swap₁]
  simp_rw [fun k l ↦ sum_j_traceless_contract S hn b
    (fun i p a q ↦ T (b p) (b a) (b k) (b l) * T (b i) (b q) (b k) (b l)),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp1 : (∑ k, ∑ l, ∑ i, ∑ p, T (b p) (b i) (b k) (b l) * T (b i) (b p) (b k) (b l)) =
      -quadHilbertSchmidtNormSq T := by
    simp_rw [fun k l i p ↦ show T (b p) (b i) (b k) (b l) * T (b i) (b p) (b k) (b l) =
      -(T (b i) (b p) (b k) (b l)) ^ 2 by rw [hT.1 (b p) (b i)]; ring, Finset.sum_neg_distrib]
    rw [quadHilbertSchmidtNormSq_eq_sum T b, sum_swap_pairs]
  have hp3 : (∑ k, ∑ l, ∑ i, ∑ a, T (b i) (b a) (b k) (b l) * T (b i) (b a) (b k) (b l)) =
      quadHilbertSchmidtNormSq T := by
    rw [quadHilbertSchmidtNormSq_eq_sum T b, sum_swap_pairs]; simp_rw [← sq]
  simp only [hT.diag_first, zero_mul, Finset.sum_const_zero, hp1, hp3]; ring

private lemma sum_slot1_slot3 {ι : Type*} [Fintype ι] {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (htr : algebraicRicci T = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) :
    (∑ j : ι, quadHilbertSchmidtInner
        (slotQuad₁ (S j : SymmetricTwoTensor W) T) (slotQuad₃ (S j : SymmetricTwoTensor W) T)) =
      ((1 / 4 : ℝ) - 1 / (finrank ℝ W : ℝ)) * quadHilbertSchmidtNormSq T := by
  let b := stdOrthonormalBasis ℝ W
  have hterm (j : ι) : quadHilbertSchmidtInner
        (slotQuad₁ (S j : SymmetricTwoTensor W) T) (slotQuad₃ (S j : SymmetricTwoTensor W) T) =
      ∑ a, ∑ l, ∑ i, ∑ p, ∑ k, ∑ q, (T (b p) (b a) (b k) (b l) * T (b i) (b a) (b q) (b l)) *
        ((S j : SymmetricTwoTensor W) (b i) (b p) *
          (S j : SymmetricTwoTensor W) (b k) (b q)) := by
    rw [quadHilbertSchmidtInner_eq_sum _ _ b, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [sum_three_swap₁, sum_three_swap₁]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [slotQuad₁_basis, slotQuad₃_basis, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (sum_congr₃ fun _ _ _ ↦ by ring)
  simp_rw [hterm]; rw [sum_three_swap₁]
  simp_rw [fun a l ↦ sum_j_traceless_contract S hn b
    (fun i p k q ↦ T (b p) (b a) (b k) (b l) * T (b i) (b a) (b q) (b l)),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp1 : (∑ a, ∑ l, ∑ p, ∑ q, T (b q) (b a) (b p) (b l) * T (b p) (b a) (b q) (b l)) =
      (1 / 2 : ℝ) * quadHilbertSchmidtNormSq T := by
    rw [← sum_four_swap_second_fourth_eq_half hT b]
    exact sum_congr₄ fun a l p q ↦ by
      rw [hT.1 (b q) (b a), hT.2 (b a) (b q) (b p) (b l),
        hT.1 (b p) (b a), hT.2 (b a) (b p) (b q) (b l)]; ring
  have hp2 : (∑ a, ∑ l, ∑ p, ∑ q, T (b q) (b a) (b q) (b l) * T (b p) (b a) (b p) (b l)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      have hric : ∑ p, T (b p) (b a) (b p) (b l) = 0 := by
        simp_rw [fun p ↦ show T (b p) (b a) (b p) (b l) = T (b a) (b p) (b l) (b p) by
          rw [hT.1 (b p) (b a), hT.2 (b a) (b p), neg_neg],
          ricci_contract_24 hT htr b (b a) (b l)]
      simp_rw [← Finset.sum_mul, hric, zero_mul, Finset.sum_const_zero]
  have hp3 : (∑ a, ∑ l, ∑ p, ∑ r, T (b p) (b a) (b r) (b l) * T (b p) (b a) (b r) (b l)) =
      quadHilbertSchmidtNormSq T := by
    rw [quadHilbertSchmidtNormSq_eq_sum T b]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [sum_three_swap₁]; simp_rw [← sq]
  rw [hp1, hp2, hp3]; ring

/-- **Action norm identity on traceless orthonormal bases**: for an algebraic curvature tensor
`T` with `algebraicRicci T = 0` (`1 ≤ dim W`) and an orthonormal basis `S` of `S₀²(W)`,
`∑ j, ‖S_j · T‖_HS² = 4 * ((dim S₀²(W) - 3) / dim W) * ‖T‖_HS²`. -/
theorem sum_quadHilbertSchmidtNormSq_symActionQuad {ι : Type*} [Fintype ι]
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (htr : algebraicRicci T = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) :
    ∑ j : ι, quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) T) =
      (4 * (((finrank ℝ (tracelessSubspace W) : ℝ) - 3) / (finrank ℝ W : ℝ))) *
        quadHilbertSchmidtNormSq T := by
  have hn0 : (finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [quadHilbertSchmidtNormSq_symActionQuad_expand hT, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [sum_slot1_normSq T hn S, sum_slot1_slot2 hT hn S, sum_slot1_slot3 hT htr hn S]
  field_simp; ring

/-- **Pointwise unit bound**: for any quadrilinear form `T` antisymmetric in both its first and
last pairs, and any traceless `S : SymmetricTwoTensor W` (`traceMap W S = 0`), when `3 ≤ dim W`:
`‖S · T‖_HS² ≤ (8 * (dim W - 2) / dim W) * ‖S‖_HS² * ‖T‖_HS²`. -/
theorem quadHilbertSchmidtNormSq_symActionQuad_le
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    {S : SymmetricTwoTensor W} (htr : traceMap W S = 0) (hn : 3 ≤ finrank ℝ W) :
    quadHilbertSchmidtNormSq (symActionQuad S T) ≤
      (8 * ((finrank ℝ W : ℝ) - 2) / (finrank ℝ W : ℝ)) *
        ‖S‖ ^ 2 * quadHilbertSchmidtNormSq T := by
  classical
  let n := finrank ℝ W; have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let b := S.isSymmetric_toEnd.eigenvectorBasis (rfl : finrank ℝ W = n)
  let s := S.isSymmetric_toEnd.eigenvalues (rfl : finrank ℝ W = n)
  have hsum : ∑ i, s i = 0 := by
    have htr_eq : LinearMap.trace ℝ W S.toEnd = ∑ i, s i := by
      simpa [s] using S.isSymmetric_toEnd.trace_eq_sum_eigenvalues (rfl : finrank ℝ W = n)
    rw [← htr_eq, LinearMap.trace_eq_sum_inner _ b]
    simpa only [SymmetricTwoTensor.inner_toEnd_right, ← traceMap_eq_sum W S b] using htr
  have hnorm : ∑ i, (s i) ^ 2 = ‖S‖ ^ 2 := by
    rw [SymmetricTwoTensor.norm_sq_eq_sum S b]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij (j : Fin n) : S (b i) (b j) = if i = j then s i else 0 := by
      dsimp only [s]; rw [← S.inner_toEnd_left, S.isSymmetric_toEnd.apply_eigenvectorBasis rfl i,
        real_inner_smul_left, b.inner_eq_ite]; simp
    simp [hij]
  have hpair {i j : Fin n} (hij : i ≠ j) :
      (s i + s j) ^ 2 ≤ (2 * ((n : ℝ) - 2) / (n : ℝ)) * ‖S‖ ^ 2 := by
    let A : Finset (Fin n) := Finset.univ \ {i, j}
    have hcard : (A.card : ℝ) = (n : ℝ) - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hij, Nat.cast_sub (by omega)]; norm_num
    have hsumA : ∑ x ∈ A, s x = -(s i + s j) := by
      have := Finset.sum_sdiff (Finset.subset_univ {i, j}) (f := s)
      rw [Finset.sum_pair hij] at this; linarith
    have hsqA : ∑ x ∈ A, (s x) ^ 2 = ‖S‖ ^ 2 - ((s i) ^ 2 + (s j) ^ 2) := by
      have := Finset.sum_sdiff (Finset.subset_univ {i, j}) (f := fun x ↦ (s x) ^ 2)
      rw [Finset.sum_pair hij, hnorm] at this; linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := s)
    rw [hsumA, neg_sq, hcard, hsqA] at hcs; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith) (sq_nonneg (s i - s j))]
  have hd₁ : ∀ x y z, T x x y z = 0 := fun x y z ↦ by linarith [h₁ x x y z]
  have hd₂ : ∀ x y z, T x y z z = 0 := fun x y z ↦ by linarith [h₂ x y z z]
  have hterm (i j k l : Fin n) : (symActionQuad S T (b i) (b j) (b k) (b l)) ^ 2 ≤
      (8 * ((n : ℝ) - 2) / (n : ℝ)) * ‖S‖ ^ 2 * (T (b i) (b j) (b k) (b l)) ^ 2 := by
    rw [show symActionQuad S T (b i) (b j) (b k) (b l) =
        (s i + s j + s k + s l) * T (b i) (b j) (b k) (b l) by
      simp only [b, s, symActionQuad_apply, S.isSymmetric_toEnd.apply_eigenvectorBasis rfl,
        map_smul, LinearMap.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]; ring,
      mul_pow]
    by_cases hij : i = j
    · subst hij; simp [hd₁]
    by_cases hkl : k = l
    · subst hkl; simp [hd₂]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsq2 : (s i + s j + s k + s l) ^ 2 ≤ 2 * ((s i + s j) ^ 2 + (s k + s l) ^ 2) := by
      nlinarith [sq_nonneg ((s i + s j) - (s k + s l))]
    linarith [hpair hij, hpair hkl, show 2 * (2 * ((n : ℝ) - 2) / (n : ℝ) * ‖S‖ ^ 2 +
      2 * ((n : ℝ) - 2) / (n : ℝ) * ‖S‖ ^ 2) = (8 * ((n : ℝ) - 2) / (n : ℝ)) * ‖S‖ ^ 2 by ring]
  rw [quadHilbertSchmidtNormSq_eq_sum _ b, quadHilbertSchmidtNormSq_eq_sum T b]
  iterate 4 (rw [Finset.mul_sum]; refine Finset.sum_le_sum fun _ _ ↦ ?_)
  exact hterm _ _ _ _

/-- **Weighted Weyl eigenvalue lower bound** (interpolated eigenvalue estimate): for `3 ≤ dim W`,
`0 < α ≤ (N - 3) / (2 (n - 2))`, a monotone sequence `lam : Fin N → ℝ` with
`(1 / α) * interpolatedEigenSum lam α ≥ -c * lamBar`, an orthonormal family `S : Fin N → S₀²(W)`,
and any Ricci-free algebraic curvature tensor `W_ten`,
`∑ j, lam j * ‖S_j · W_ten‖_HS² ≥ -(4 * (N - 3) / n) * c * lamBar * ‖W_ten‖_HS²`. -/
theorem weighted_weyl_eigenvalue_bound
    (hn : 3 ≤ finrank ℝ W) {α : ℝ} (hα0 : 0 < α)
    (hα_le : α ≤ ((finrank ℝ (tracelessSubspace W) : ℝ) - 3) / (2 * ((finrank ℝ W : ℝ) - 2)))
    {lam : Fin (finrank ℝ (tracelessSubspace W)) → ℝ} (hmono : Monotone lam)
    (lamBar c : ℝ) (havg : -c * lamBar ≤ (1 / α) * InnerProductSpace.interpolatedEigenSum lam α)
    {S : Fin (finrank ℝ (tracelessSubspace W)) → tracelessSubspace W}
    (hS : Orthonormal ℝ S) {W_ten : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hW : IsAlgebraicCurvatureTensor W_ten) (hW_ric : algebraicRicci W_ten = 0) :
    -(4 * ((finrank ℝ (tracelessSubspace W) : ℝ) - 3) / (finrank ℝ W : ℝ)) *
        c * lamBar * quadHilbertSchmidtNormSq W_ten ≤
      ∑ j, lam j *
        quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) := by
  let n := finrank ℝ W; let N := finrank ℝ (tracelessSubspace W)
  have hN5 : 5 ≤ N := by
    dsimp [N]; rw [finrank_tracelessSubspace, Nat.le_div_iff_mul_le (by norm_num)]
    exact (by norm_num : 5 * 2 ≤ 2 * 5).trans (Nat.mul_le_mul (by omega) (by omega))
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  let bS : OrthonormalBasis (Fin N) ℝ (tracelessSubspace W) :=
    (basisOfOrthonormalOfCardEqFinrank hS (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hS)
  let w : Fin N → ℝ := fun j ↦
    quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten)
  let Wtot : ℝ := (4 * (((N : ℝ) - 3) / (n : ℝ))) * quadHilbertSchmidtNormSq W_ten
  have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hN_r : (5 : ℝ) ≤ N := by exact_mod_cast hN5
  have hW_sq_nn : 0 ≤ quadHilbertSchmidtNormSq W_ten := quadHilbertSchmidtNormSq_nonneg W_ten
  have hWtot_nn : 0 ≤ Wtot :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))) hW_sq_nn
  have hsum : ∑ j, w j = Wtot := by
    simpa [w, bS, Wtot, Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
      using sum_quadHilbertSchmidtNormSq_symActionQuad hW hW_ric (by omega) bS
  have hw_le (j : Fin N) : w j ≤ Wtot / α := by
    have hpt := quadHilbertSchmidtNormSq_symActionQuad_le
      hW.1 hW.2 ((mem_tracelessSubspace_iff W).mp (S j).2) hn
    rw [show ‖(S j : SymmetricTwoTensor W)‖ ^ 2 = 1 by rw [Submodule.norm_coe, hS.1 j, one_pow],
      mul_one] at hpt
    have h1 : α * (2 * ((n : ℝ) - 2)) ≤ (N : ℝ) - 3 := (le_div_iff₀ (by linarith)).mp hα_le
    have hcoeff : (8 * ((n : ℝ) - 2) / (n : ℝ)) ≤ (4 * (((N : ℝ) - 3) / (n : ℝ))) / α := by
      rw [le_div_iff₀ hα0]
      change 8 * ((n : ℝ) - 2) / (n : ℝ) * α ≤ 4 * (((N : ℝ) - 3) / (n : ℝ))
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    simpa [Wtot, div_mul_eq_mul_div] using hpt.trans (mul_le_mul_of_nonneg_right hcoeff hW_sq_nn)
  have hαN : α ≤ (N : ℝ) := le_trans hα_le ((div_le_div_of_nonneg_left (by linarith) (by norm_num)
    (by linarith : (2 : ℝ) ≤ 2 * ((n : ℝ) - 2))).trans (by linarith))
  have hgreedy := InnerProductSpace.mul_interpolatedEigenSum_le_mul_sum_mul hmono hα0 hαN
    (fun _ ↦ quadHilbertSchmidtNormSq_nonneg _) hw_le hsum
  have havg' : -(α * c * lamBar) ≤ InnerProductSpace.interpolatedEigenSum lam α := by
    have h := mul_le_mul_of_nonneg_left havg hα0.le; field_simp [hα0.ne'] at h; linarith
  refine le_of_mul_le_mul_left ?_ hα0
  rw [show α * (-(4 * ((N : ℝ) - 3) / (n : ℝ)) * c * lamBar * quadHilbertSchmidtNormSq W_ten) =
      Wtot * (-(α * c * lamBar)) by dsimp [Wtot]; ring,
    congrArg (α * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)]
  exact (mul_le_mul_of_nonneg_left havg' hWtot_nn).trans hgreedy

/-- Specialized weighted Weyl lower bound on manifolds of dimension `n ≥ 3`: for the ascending
eigenvalues `secondKindEigenvalues hRm` of `R̊(Rm_x)` and any orthonormal family
`S : Fin N → S₀²(T_x M)`, if `(1 / α) * ∑_j^{α} λ_j(R̊_x) ≥ -c λ̄` with
`λ̄ = Scal(x) / (n (n - 1))`, then `∑ j, λ_j(R̊_x) * ‖S_j · W_x‖_HS² ≥
-(4 * (N - 3) / n) * c * λ̄ * ‖W_x‖_HS²`. -/
theorem weighted_weyl_eigenvalue_bound_of_isEinsteinAt
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y)]
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ finrank ℝ (TangentSpace I x))
    {α : ℝ} (hα0 : 0 < α)
    (hα_le : α ≤ ((finrank ℝ (tracelessSubspace (TangentSpace I x)) : ℝ) - 3) /
      (2 * ((finrank ℝ (TangentSpace I x) : ℝ) - 2))) (c : ℝ)
    (havg : -c * (cov.scalarCurvature x / ((finrank ℝ (TangentSpace I x) : ℝ) *
        ((finrank ℝ (TangentSpace I x) : ℝ) - 1))) ≤
      (1 / α) * InnerProductSpace.interpolatedEigenSum (secondKindEigenvalues
        (IsAlgebraicCurvatureTensor.riemannCurvatureTensor cov hcov ht x)) α)
    {S : Fin (finrank ℝ (tracelessSubspace (TangentSpace I x))) →
        tracelessSubspace (TangentSpace I x)} (hS : Orthonormal ℝ S) :
    -(4 * ((finrank ℝ (tracelessSubspace (TangentSpace I x)) : ℝ) - 3) /
          (finrank ℝ (TangentSpace I x) : ℝ)) * c * (cov.scalarCurvature x /
        ((finrank ℝ (TangentSpace I x) : ℝ) * ((finrank ℝ (TangentSpace I x) : ℝ) - 1))) *
        quadHilbertSchmidtNormSq (cov.weylTensor x) ≤
      ∑ j, secondKindEigenvalues
          (IsAlgebraicCurvatureTensor.riemannCurvatureTensor cov hcov ht x) j *
        quadHilbertSchmidtNormSq
          (symActionQuad (S j : SymmetricTwoTensor (TangentSpace I x)) (cov.weylTensor x)) :=
  weighted_weyl_eigenvalue_bound hn hα0 hα_le (secondKindEigenvalues_monotone _) _ c havg hS
    (IsAlgebraicCurvatureTensor.weylTensor cov hcov ht x)
    (algebraicRicci_weylTensor_eq_zero cov x (by omega))
end WeightedWeylEstimate

/-! ### 5. Six-Dimensional Euclidean and Unit-Sphere Witnesses -/

section SixDimensionalWitness

/-- On `EuclideanSpace ℝ (Fin 6)`, `dim S₀²(ℝ⁶) = 20`, `R̊(constCurvature 1) = id`, and the
eigenvalue sum equals `20`. -/
theorem witness_secondKind_euclideanSix :
    finrank ℝ (tracelessSubspace (EuclideanSpace ℝ (Fin 6))) = 20 ∧
      curvatureOpSecondKind (((1 : ℝ) / 2) • BilinForm.kulkarniNomizu
          (innerₗ (EuclideanSpace ℝ (Fin 6))) (innerₗ (EuclideanSpace ℝ (Fin 6)))) =
        LinearMap.id ∧ (∑ j, secondKindEigenvalues
          (IsAlgebraicCurvatureTensor.constCurvature (W := EuclideanSpace ℝ (Fin 6)) 1) j) =
        20 := by
  refine ⟨by rw [finrank_tracelessSubspace, finrank_euclideanSpace_fin],
    by rw [curvatureOpSecondKind_constCurvature 1, one_smul], ?_⟩
  rw [Finset.sum_congr rfl fun j _ ↦ secondKindEigenvalues_constCurvature 1 j]
  simp [finrank_tracelessSubspace]

private lemma witness_sphere_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : n = 6) (p : Metric.sphere (0 : E) 1) :
    let nabS := leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)
    let hRm := IsAlgebraicCurvatureTensor.riemannCurvatureTensor nabS
      (isMetricCompatible_leviCivitaConnection (𝓡 n))
      (torsion_leviCivitaConnection_eq_zero (𝓡 n)) p
    curvatureOpSecondKind (nabS.riemannCurvatureTensor p) = LinearMap.id ∧
      (∑ j, secondKindEigenvalues hRm j) = 20 ∧
      quadHilbertSchmidtNormSq (nabS.weylTensor p) = 0 := by
  intro nabS hRm
  have hdim : finrank ℝ (TangentSpace (𝓡 n) p) = 6 := by
    rw [finrank_tangentSpace, finrank_euclideanSpace_fin, hn]
  have hW0 : nabS.weylTensor p = 0 := weylTensor_sphere (by omega) p
  have hlam : nabS.scalarCurvature p / ((finrank ℝ (TangentSpace (𝓡 n) p) : ℝ) *
      ((finrank ℝ (TangentSpace (𝓡 n) p) : ℝ) - 1)) = 1 := by
    rw [hdim, scalarCurvature_sphere, hn]; norm_num
  refine ⟨?_, ?_, by rw [hW0, quadHilbertSchmidtNormSq_zero]⟩
  · rw [curvatureOpSecondKind_riemannCurvatureTensor_of_isEinsteinAt nabS p
      (isEinsteinAt_sphere p) (by omega), hW0, curvatureOpSecondKind_zero, zero_add, hlam,
      one_smul]
  · rw [sum_secondKindEigenvalues_riemannCurvatureTensor nabS
      (isMetricCompatible_leviCivitaConnection (𝓡 n))
      (torsion_leviCivitaConnection_eq_zero (𝓡 n)) p (by omega),
      hlam, finrank_tracelessSubspace, hdim]; norm_num

/-- On the round unit `6`-sphere `sphere (0 : EuclideanSpace ℝ (Fin 7)) 1`, the Levi-Civita
curvature operator of the second kind is `LinearMap.id`, its eigenvalue sum is `20`, and the
Weyl tensor has zero Hilbert–Schmidt norm. -/
theorem witness_secondKind_sphereSix (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :
    let nabS := leviCivitaConnection (𝓡 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)
    let hRm := IsAlgebraicCurvatureTensor.riemannCurvatureTensor nabS
      (isMetricCompatible_leviCivitaConnection (𝓡 6))
      (torsion_leviCivitaConnection_eq_zero (𝓡 6)) p
    curvatureOpSecondKind (nabS.riemannCurvatureTensor p) = LinearMap.id ∧
      (∑ j, secondKindEigenvalues hRm j) = 20 ∧
      quadHilbertSchmidtNormSq (nabS.weylTensor p) = 0 :=
  @witness_sphere_aux (EuclideanSpace ℝ (Fin 7)) _ _ 6 ⟨finrank_euclideanSpace_fin⟩ rfl p
end SixDimensionalWitness
end RiemannianGeometry
