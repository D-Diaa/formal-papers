/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Metric Pair Contractions, Two-Dimensional Trace Identities, and Variational Stress-Energy

Basis-free bilinear pair contractions, traceless decompositions, two-dimensional Cayley--Hamilton
and determinant identities, Gram nonnegativity for pullback metrics, Fréchet variational Hilbert
stress-energy tensors, and manifold-level integrated flow functionals over
`TauCeti.Manifold.ContMDiffNondegenerateMetric.volume`.

## Main declarations

- **Metric pair contraction, product, and traceless decomposition** (`LinearMap.BilinForm`):
  `metricPairContract`, `metricPairContract_comm`, `metricPairContract_eq_sum_dualBasis`,
  `metricPairContract_eq_sum_dualBasis_symm`, `metricPairContract_eq_sum_pseudoOrthonormal`,
  `metricPairContract_eq_sum_pseudoOrthonormal_symm`, `metricPairContract_neg_metric`, `metricMul`,
  `tracelessPart`, `metricTrace_tracelessPart`, `tracelessPart_tracelessPart`,
  `tracelessPart_smul_metric`, `metricPairContract_tracelessPart_self`, `tracelessPart_neg_metric`.
- **Two-dimensional Cayley--Hamilton, higher traces, determinants, and Gram nonnegativity**:
  `Matrix.two_by_two_cayley_hamilton`, `Matrix.two_mul_det_matrix_eq_trace_sq_sub_trace_sq`,
  `Matrix.two_by_two_trace_cube`, `Matrix.two_by_two_trace_fourth`,
  `LinearMap.two_by_two_cayley_hamilton_of_basis`,
  `LinearMap.two_mul_det_eq_trace_sq_sub_trace_sq_of_basis`,
  `LinearMap.two_mul_trace_cube_eq_of_basis`, `LinearMap.two_mul_trace_fourth_eq_of_basis`,
  `LinearMap.two_by_two_cayley_hamilton_eq`, `LinearMap.two_mul_det_eq_trace_sq_sub_trace_sq`,
  `LinearMap.two_mul_trace_cube_eq`, `LinearMap.two_mul_trace_fourth_eq`,
  `LinearMap.BilinForm.neg_det_metricOp_eq`, `neg_det_metricOp_tracelessPart_eq`,
  `neg_det_metricOp_tracelessPart_eq_sub`, `exists_pseudoOrthonormal_basis_of_finrank_eq`,
  `zero_le_two_mul_pairContract_sub_trace_sq`,
  `pairContract_sub_trace_sq_eq_zero_of_rank_le_one`,
  `pairContract_sub_trace_sq_eq_zero_of_finrank_eq_one`,
  `det_metricOp_comp_eq_zero_of_finrank_eq_one`,
  `two_mul_pairContract_sub_trace_sq_eq_zero_iff_of_finrank_eq_one`,
  `exists_strict_pos_two_mul_pairContract_sub_trace_sq`.
- **Inverse metrics and Hilbert stress-energy variation** (`LinearMap.BilinForm`):
  `invMetricDual`, `invMetricDual_comm`, `invMetricDual_isSymm`, `invMetricDual_nondegenerate`,
  `invMetricBilin`, `invMetricDualCLM`, `contractionOp`, `contractionOp_invMetricDualCLM`,
  `dualRankOne`, `contractionTrace`, `contractionTraceSq`, `hilbertStressTensor`,
  `hilbertStressTensor_eq_of_hasFDerivAt`, `hilbertStressTensor_freeScalar_eq_tracelessPart`.
- **Manifold-level integrated operators and deformed action flows**
  (`TauCeti.Manifold.ContMDiffNondegenerateMetric`):
  `ttbarDensity`, `ttbarDensity_eq_det_metricOp`, `integratedTTbarOp`, `deformedAction`,
  `hasDerivAt_deformedAction_of_hasDerivAt_integrand`,
  `hasDerivAt_deformedAction_of_continuousOn_deriv`,
  `hasDerivAt_deformedAction_eq_integratedTTbarOp`.
-/

@[expose] public section

open Bundle FiberBundle Manifold MeasureTheory
open LinearMap (BilinForm)
open scoped ContDiff Manifold Matrix Topology

noncomputable section

/-! ### 1. Metric Pair Contraction, Metric Product, and Traceless Decomposition -/

namespace LinearMap.BilinForm

section PairContract

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (g : BilinForm K V) (hnd : g.Nondegenerate)

/-- The **metric pair contraction** `tr(A♯_g ∘ B♯_g)` of two bilinear forms `A` and `B` with
respect to a nondegenerate bilinear form `g`, representing `A^{μν} B_{μν}` when `g`, `A`, and `B`
are symmetric. -/
def metricPairContract (A B : BilinForm K V) : K :=
  LinearMap.trace K V ((g.metricOp hnd A).comp (g.metricOp hnd B))

theorem metricPairContract_def (A B : BilinForm K V) :
    g.metricPairContract hnd A B =
      LinearMap.trace K V ((g.metricOp hnd A).comp (g.metricOp hnd B)) := rfl

@[simp] theorem metricPairContract_zero_left (B : BilinForm K V) :
    g.metricPairContract hnd 0 B = 0 := by simp [metricPairContract_def]

@[simp] theorem metricPairContract_zero_right (A : BilinForm K V) :
    g.metricPairContract hnd A 0 = 0 := by simp [metricPairContract_def]

@[simp] theorem metricPairContract_add_left (A₁ A₂ B : BilinForm K V) :
    g.metricPairContract hnd (A₁ + A₂) B =
      g.metricPairContract hnd A₁ B + g.metricPairContract hnd A₂ B := by
  simp [metricPairContract_def, LinearMap.add_comp]

@[simp] theorem metricPairContract_add_right (A B₁ B₂ : BilinForm K V) :
    g.metricPairContract hnd A (B₁ + B₂) =
      g.metricPairContract hnd A B₁ + g.metricPairContract hnd A B₂ := by
  simp [metricPairContract_def, LinearMap.comp_add]

@[simp] theorem metricPairContract_smul_left (c : K) (A B : BilinForm K V) :
    g.metricPairContract hnd (c • A) B = c * g.metricPairContract hnd A B := by
  simp [metricPairContract_def, LinearMap.smul_comp]

@[simp] theorem metricPairContract_smul_right (c : K) (A B : BilinForm K V) :
    g.metricPairContract hnd A (c • B) = c * g.metricPairContract hnd A B := by
  simp [metricPairContract_def, LinearMap.comp_smul]

@[simp] theorem metricPairContract_neg_left (A B : BilinForm K V) :
    g.metricPairContract hnd (-A) B = -g.metricPairContract hnd A B := by
  simp [metricPairContract_def, LinearMap.neg_comp]

@[simp] theorem metricPairContract_neg_right (A B : BilinForm K V) :
    g.metricPairContract hnd A (-B) = -g.metricPairContract hnd A B := by
  simp [metricPairContract_def, LinearMap.comp_neg]

@[simp] theorem metricPairContract_sub_left (A₁ A₂ B : BilinForm K V) :
    g.metricPairContract hnd (A₁ - A₂) B =
      g.metricPairContract hnd A₁ B - g.metricPairContract hnd A₂ B := by simp [sub_eq_add_neg]

@[simp] theorem metricPairContract_sub_right (A B₁ B₂ : BilinForm K V) :
    g.metricPairContract hnd A (B₁ - B₂) =
      g.metricPairContract hnd A B₁ - g.metricPairContract hnd A B₂ := by simp [sub_eq_add_neg]

/-- Symmetry of `metricPairContract` in its two bilinear form arguments. -/
theorem metricPairContract_comm (A B : BilinForm K V) :
    g.metricPairContract hnd A B = g.metricPairContract hnd B A := by
  rw [metricPairContract_def, metricPairContract_def]
  exact LinearMap.trace_comp_comm' (g.metricOp hnd B) (g.metricOp hnd A)

@[simp] theorem metricPairContract_self_left (B : BilinForm K V) :
    g.metricPairContract hnd g B = g.metricTrace hnd B := by
  simp [metricPairContract_def, metricTrace_def]

@[simp] theorem metricPairContract_self_right (A : BilinForm K V) :
    g.metricPairContract hnd A g = g.metricTrace hnd A := by
  simp [metricPairContract_def, metricTrace_def]

/-- Contracting the metric `g` with itself yields `Module.finrank K V`. -/
theorem metricPairContract_self_metric :
    g.metricPairContract hnd g g = (Module.finrank K V : K) := by
  rw [metricPairContract_self_left, metricTrace_self]

/-- Dual-basis expansion of `metricPairContract` in any finite basis `b`. -/
theorem metricPairContract_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : BilinForm K V) (b : Module.Basis ι K V) :
    g.metricPairContract hnd A B =
      ∑ i, ∑ j, A (g.dualBasis hnd b j) (b i) * B (g.dualBasis hnd b i) (b j) := by
  let d := g.dualBasis hnd b
  rw [metricPairContract_def, LinearMap.trace_eq_matrix_trace K d]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply]
  dsimp only [d]; rw [dualBasis_repr_apply, apply_metricOp_apply]
  conv_lhs => rw [← (g.dualBasis hnd b).sum_repr (g.metricOp hnd B (g.dualBasis hnd b i))]
  simp only [dualBasis_repr_apply, apply_metricOp_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- Dual-basis expansion of `metricPairContract` when `g` is symmetric. -/
theorem metricPairContract_eq_sum_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (A B : BilinForm K V) (b : Module.Basis ι K V) :
    g.metricPairContract hnd A B =
      ∑ i, ∑ j, A (b i) (b j) * B (g.dualBasis hnd b j) (g.dualBasis hnd b i) := by
  let d := g.dualBasis hnd b
  have hdd : g.dualBasis hnd d = b := dualBasis_dualBasis hnd hg b
  rw [metricPairContract_def, LinearMap.trace_eq_matrix_trace K d]
  simp only [Matrix.trace, Matrix.diag_apply]
  have hsum : (∑ i, (LinearMap.toMatrix d d ((g.metricOp hnd A).comp (g.metricOp hnd B))) i i) =
      ∑ i, ∑ j, A (b j) (b i) * B (d i) (d j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply]
    dsimp only [d]; rw [dualBasis_repr_apply, apply_metricOp_apply]
    conv_lhs => rw [← b.sum_repr (g.metricOp hnd B (g.dualBasis hnd b i))]
    have hbrep : ∀ v j, b.repr v j = g v (g.dualBasis hnd b j) := fun v j ↦ by
      conv_lhs => rw [← hdd]; exact dualBasis_repr_apply _ _ _ _
    simp only [hbrep, apply_metricOp_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [hsum, Finset.sum_comm]

omit [FiniteDimensional K V] in
private theorem dualBasis_eq_pseudoOrthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (ε : ι → K) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    (g.dualBasis hnd b : ι → V) = fun i ↦ ε i • b i := by
  refine (dualBasis_eq_iff hnd b (fun i ↦ ε i • b i)).2 fun i j ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb i j]
  rcases eq_or_ne i j with rfl | hij
  · simp [← sq, hε]
  · simp [hij, hij.symm]

/-- Pseudo-orthonormal basis expansion of `metricPairContract`. -/
theorem metricPairContract_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : BilinForm K V) (b : Module.Basis ι K V) (ε : ι → K)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    g.metricPairContract hnd A B = ∑ i, ∑ j, ε i * ε j * A (b j) (b i) * B (b i) (b j) := by
  have hd := dualBasis_eq_pseudoOrthonormal g hnd b ε hε hb
  rw [metricPairContract_eq_sum_dualBasis g hnd A B b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [congrFun hd j, congrFun hd i]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Pseudo-orthonormal basis expansion of `metricPairContract` when `A` is symmetric. -/
theorem metricPairContract_eq_sum_pseudoOrthonormal_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : BilinForm K V} (hA : A.IsSymm) (B : BilinForm K V) (b : Module.Basis ι K V)
    (ε : ι → K) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    g.metricPairContract hnd A B = ∑ i, ∑ j, ε i * ε j * A (b i) (b j) * B (b i) (b j) := by
  rw [metricPairContract_eq_sum_pseudoOrthonormal g hnd A B b ε hε hb]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.eq (b j) (b i)]

omit [FiniteDimensional K V] in
/-- A bilinear form `-g` is nondegenerate if and only if `g` is nondegenerate. -/
theorem nondegenerate_neg_iff {g : BilinForm K V} :
    (-g).Nondegenerate ↔ g.Nondegenerate := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ h.1 x fun y ↦ ?_, fun y hy ↦ h.2 y fun x ↦ ?_⟩,
    fun h ↦ ⟨fun x hx ↦ h.1 x fun y ↦ ?_, fun y hy ↦ h.2 y fun x ↦ ?_⟩⟩ <;> simp_all

/-- Negating `g` negates `metricOp`. -/
theorem metricOp_neg_metric (hnd_neg : (-g).Nondegenerate) (A : BilinForm K V) :
    (-g).metricOp hnd_neg A = -g.metricOp hnd A :=
  ((eq_metricOp_iff hnd_neg A (-g.metricOp hnd A)).2 fun u v ↦ by simp).symm

/-- Negating `g` negates `metricTrace`. -/
theorem metricTrace_neg_metric (hnd_neg : (-g).Nondegenerate) (A : BilinForm K V) :
    (-g).metricTrace hnd_neg A = -g.metricTrace hnd A := by
  rw [metricTrace_def, metricOp_neg_metric g hnd hnd_neg A, map_neg, ← metricTrace_def]

/-- `metricPairContract` is invariant under overall sign flip `g ↦ -g` of the metric. -/
theorem metricPairContract_neg_metric (hnd_neg : (-g).Nondegenerate) (A B : BilinForm K V) :
    (-g).metricPairContract hnd_neg A B = g.metricPairContract hnd A B := by
  rw [metricPairContract_def, metricOp_neg_metric g hnd hnd_neg A,
    metricOp_neg_metric g hnd hnd_neg B, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg,
    ← metricPairContract_def]

/-- The **metric product** `(A ·_g B)(u, v) = A(B♯_g u, v)` of two bilinear forms `A` and `B`
with respect to `g`, representing `A_{μα} g^{αβ} B_{βν}` when `g`, `A`, and `B` are symmetric. -/
def metricMul (A B : BilinForm K V) : BilinForm K V := A.compLeft (g.metricOp hnd B)

theorem metricMul_def (A B : BilinForm K V) :
    g.metricMul hnd A B = A.compLeft (g.metricOp hnd B) := rfl

@[simp] theorem metricMul_apply (A B : BilinForm K V) (u v : V) :
    g.metricMul hnd A B u v = A (g.metricOp hnd B u) v := rfl

@[simp] theorem metricOp_metricMul (A B : BilinForm K V) :
    g.metricOp hnd (g.metricMul hnd A B) = (g.metricOp hnd A).comp (g.metricOp hnd B) :=
  ((eq_metricOp_iff hnd (g.metricMul hnd A B) _).2 fun u v ↦ by simp).symm

@[simp] theorem metricTrace_metricMul (A B : BilinForm K V) :
    g.metricTrace hnd (g.metricMul hnd A B) = g.metricPairContract hnd A B := by
  rw [metricTrace_def, metricOp_metricMul, metricPairContract_def]

/-- When `g` and `A` are symmetric, the self-product `g.metricMul hnd A A` is symmetric. -/
theorem metricMul_self_isSymm {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {A : BilinForm K V} (hA : A.IsSymm) : (g.metricMul hnd A A).IsSymm := ⟨fun u v ↦ by
  rw [metricMul_apply, metricMul_apply, ← apply_metricOp_apply g hnd A,
    apply_metricOp_comm hg hnd hA, apply_metricOp_apply, hA.eq]⟩

/-- The **traceless part** `T - (tr_g(T) / dim V) • g` of a bilinear form `T` with respect to
a nondegenerate bilinear form `g`. -/
def tracelessPart (T : BilinForm K V) : BilinForm K V :=
  T - ((g.metricTrace hnd T) / (Module.finrank K V : K)) • g

theorem tracelessPart_def (T : BilinForm K V) :
    g.tracelessPart hnd T = T - ((g.metricTrace hnd T) / (Module.finrank K V : K)) • g := rfl

@[simp] theorem tracelessPart_zero : g.tracelessPart hnd 0 = 0 := by simp [tracelessPart_def]

@[simp] theorem tracelessPart_add (A B : BilinForm K V) :
    g.tracelessPart hnd (A + B) = g.tracelessPart hnd A + g.tracelessPart hnd B := by
  simp only [tracelessPart_def, metricTrace_add, add_div, add_smul]; abel

@[simp] theorem tracelessPart_smul (c : K) (T : BilinForm K V) :
    g.tracelessPart hnd (c • T) = c • g.tracelessPart hnd T := by
  simp only [tracelessPart_def, metricTrace_smul, mul_div_assoc, smul_sub, smul_smul]

@[simp] theorem tracelessPart_neg (T : BilinForm K V) :
    g.tracelessPart hnd (-T) = -g.tracelessPart hnd T := by
  simpa using g.tracelessPart_smul hnd (-1) T

@[simp] theorem tracelessPart_sub (A B : BilinForm K V) :
    g.tracelessPart hnd (A - B) = g.tracelessPart hnd A - g.tracelessPart hnd B := by
  simp [sub_eq_add_neg]

/-- When `(dim V : K) ≠ 0`, `tracelessPart` has zero metric trace. -/
theorem metricTrace_tracelessPart (hD : (Module.finrank K V : K) ≠ 0) (T : BilinForm K V) :
    g.metricTrace hnd (g.tracelessPart hnd T) = 0 := by
  rw [tracelessPart_def, metricTrace_sub, metricTrace_smul, metricTrace_self,
    div_mul_cancel₀ _ hD, sub_self]

/-- `tracelessPart` is idempotent. -/
@[simp] theorem tracelessPart_tracelessPart (T : BilinForm K V) :
    g.tracelessPart hnd (g.tracelessPart hnd T) = g.tracelessPart hnd T := by
  by_cases hD : (Module.finrank K V : K) = 0
  · simp [tracelessPart_def, hD]
  · rw [tracelessPart_def, g.metricTrace_tracelessPart hnd hD T, zero_div, zero_smul, sub_zero]

/-- When `(dim V : K) ≠ 0`, `tracelessPart` annihilates any scalar multiple of `g`. -/
theorem tracelessPart_smul_metric (hD : (Module.finrank K V : K) ≠ 0) (c : K) :
    g.tracelessPart hnd (c • g) = 0 := by
  rw [tracelessPart_def, metricTrace_smul, metricTrace_self, mul_div_cancel_right₀ _ hD, sub_self]

@[simp] theorem tracelessPart_self (hD : (Module.finrank K V : K) ≠ 0) :
    g.tracelessPart hnd g = 0 := by simpa using g.tracelessPart_smul_metric hnd hD 1

/-- Left contraction with `tracelessPart`. -/
theorem metricPairContract_tracelessPart_left (A B : BilinForm K V) :
    g.metricPairContract hnd (g.tracelessPart hnd A) B =
      g.metricPairContract hnd A B -
        (g.metricTrace hnd A * g.metricTrace hnd B) / (Module.finrank K V : K) := by
  rw [tracelessPart_def, metricPairContract_sub_left, metricPairContract_smul_left,
    metricPairContract_self_left, div_mul_eq_mul_div]

/-- Right contraction with `tracelessPart`. -/
theorem metricPairContract_tracelessPart_right (A B : BilinForm K V) :
    g.metricPairContract hnd A (g.tracelessPart hnd B) =
      g.metricPairContract hnd A B -
        (g.metricTrace hnd A * g.metricTrace hnd B) / (Module.finrank K V : K) := by
  rw [metricPairContract_comm, g.metricPairContract_tracelessPart_left hnd B A,
    metricPairContract_comm, mul_comm (g.metricTrace hnd B)]

/-- Pair contraction of two traceless parts. -/
theorem metricPairContract_tracelessPart_tracelessPart (hD : (Module.finrank K V : K) ≠ 0)
    (A B : BilinForm K V) :
    g.metricPairContract hnd (g.tracelessPart hnd A) (g.tracelessPart hnd B) =
      g.metricPairContract hnd A B -
        (g.metricTrace hnd A * g.metricTrace hnd B) / (Module.finrank K V : K) := by
  rw [g.metricPairContract_tracelessPart_left hnd A (g.tracelessPart hnd B),
    g.metricTrace_tracelessPart hnd hD B, mul_zero, zero_div, sub_zero,
    g.metricPairContract_tracelessPart_right hnd A B]

/-- Squared norm identity for the traceless part: `tr_g(T̃²) = tr_g(T²) - (tr_g T)² / dim V`. -/
theorem metricPairContract_tracelessPart_self (hD : (Module.finrank K V : K) ≠ 0)
    (T : BilinForm K V) :
    g.metricPairContract hnd (g.tracelessPart hnd T) (g.tracelessPart hnd T) =
      g.metricPairContract hnd T T - (g.metricTrace hnd T) ^ 2 / (Module.finrank K V : K) := by
  rw [g.metricPairContract_tracelessPart_tracelessPart hnd hD T T, sq]

/-- `tracelessPart` is invariant under overall sign flip `g ↦ -g`. -/
theorem tracelessPart_neg_metric (hnd_neg : (-g).Nondegenerate) (T : BilinForm K V) :
    (-g).tracelessPart hnd_neg T = g.tracelessPart hnd T := by
  rw [tracelessPart_def, tracelessPart_def, metricTrace_neg_metric g hnd hnd_neg T,
    neg_div, neg_smul_neg]

/-- Symmetry is preserved by `tracelessPart` when `g` is symmetric. -/
theorem tracelessPart_isSymm {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {T : BilinForm K V} (hT : T.IsSymm) : (g.tracelessPart hnd T).IsSymm := by
  rw [tracelessPart_def]; exact hT.sub (hg.smul _)

end PairContract

end LinearMap.BilinForm

/-! ### 2. Two-Dimensional Cayley--Hamilton, Trace Identities, Determinants, and Gram Positivity -/

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **Two-dimensional Cayley--Hamilton theorem** over any commutative ring `R`:
`M ^ 2 - M.trace • M + M.det • 1 = 0`. -/
theorem two_by_two_cayley_hamilton (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two] <;> ring

private theorem two_by_two_sq_eq (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have h := two_by_two_cayley_hamilton M
  calc M ^ 2 = M ^ 2 - (M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) R)) := by
          rw [h, sub_zero]
    _ = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by abel

/-- Two-dimensional determinant in terms of traces: `2 * M.det = M.trace ^ 2 - (M ^ 2).trace`. -/
theorem two_mul_det_matrix_eq_trace_sq_sub_trace_sq (M : Matrix (Fin 2) (Fin 2) R) :
    2 * M.det = M.trace ^ 2 - (M ^ 2).trace := by
  have htr := congrArg Matrix.trace (two_by_two_sq_eq M)
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, smul_eq_mul, ← sq] at htr
  linear_combination htr

/-- Two-dimensional cubic trace identity over any commutative ring `R`:
`2 * (M ^ 3).trace = 3 * M.trace * (M ^ 2).trace - M.trace ^ 3`. -/
theorem two_by_two_trace_cube (M : Matrix (Fin 2) (Fin 2) R) :
    2 * (M ^ 3).trace = 3 * M.trace * (M ^ 2).trace - M.trace ^ 3 := by
  have hM3 : M ^ 3 = M.trace • M ^ 2 - M.det • M := by
    calc M ^ 3 = M ^ 2 * M := pow_succ M 2
      _ = (M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R)) * M := by rw [two_by_two_sq_eq]
      _ = M.trace • M ^ 2 - M.det • M := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← sq]
  have htr := congrArg Matrix.trace hM3
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr
  linear_combination 2 * htr - M.trace * two_mul_det_matrix_eq_trace_sq_sub_trace_sq M

/-- Two-dimensional quartic trace identity over any commutative ring `R`:
`2 * (M ^ 4).trace = 2 * M.trace ^ 2 * (M ^ 2).trace - M.trace ^ 4 + (M ^ 2).trace ^ 2`. -/
theorem two_by_two_trace_fourth (M : Matrix (Fin 2) (Fin 2) R) :
    2 * (M ^ 4).trace = 2 * M.trace ^ 2 * (M ^ 2).trace - M.trace ^ 4 + (M ^ 2).trace ^ 2 := by
  have hM4 : M ^ 4 = M.trace • M ^ 3 - M.det • M ^ 2 := by
    calc M ^ 4 = M ^ 2 * M ^ 2 := by rw [← pow_add]
      _ = (M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R)) * M ^ 2 := by
          rw [two_by_two_sq_eq]
      _ = M.trace • M ^ 3 - M.det • M ^ 2 := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ' M 2]
  have htr := congrArg Matrix.trace hM4
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr
  linear_combination 2 * htr + M.trace * two_by_two_trace_cube M -
    (M ^ 2).trace * two_mul_det_matrix_eq_trace_sq_sub_trace_sq M

end Matrix

namespace LinearMap

section BasisTwo

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Two-dimensional Cayley--Hamilton identity for an endomorphism with a `Fin 2`-basis. -/
theorem two_by_two_cayley_hamilton_of_basis (b : Module.Basis (Fin 2) R V) (L : V →ₗ[R] V) :
    L ^ 2 - LinearMap.trace R V L • L + LinearMap.det L • LinearMap.id = 0 := by
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [map_add, map_sub, map_smul, map_smul, map_pow, map_zero,
    show LinearMap.toMatrixAlgEquiv b L = LinearMap.toMatrix b b L from rfl,
    show LinearMap.toMatrixAlgEquiv b LinearMap.id = 1 from
      map_one (LinearMap.toMatrixAlgEquiv b),
    LinearMap.trace_eq_matrix_trace R b L, ← LinearMap.det_toMatrix b L]
  exact Matrix.two_by_two_cayley_hamilton (LinearMap.toMatrix b b L)

/-- Two-dimensional determinant-trace identity for an endomorphism with a `Fin 2`-basis. -/
theorem two_mul_det_eq_trace_sq_sub_trace_sq_of_basis
    (b : Module.Basis (Fin 2) R V) (L : V →ₗ[R] V) :
    2 * LinearMap.det L = LinearMap.trace R V L ^ 2 - LinearMap.trace R V (L ^ 2) := by
  rw [← LinearMap.det_toMatrix b L, LinearMap.trace_eq_matrix_trace R b L,
    LinearMap.trace_eq_matrix_trace R b (L ^ 2), ← LinearMap.toMatrix_pow]
  exact Matrix.two_mul_det_matrix_eq_trace_sq_sub_trace_sq (LinearMap.toMatrix b b L)

/-- Two-dimensional cubic trace identity for an endomorphism with a `Fin 2`-basis. -/
theorem two_mul_trace_cube_eq_of_basis (b : Module.Basis (Fin 2) R V) (L : V →ₗ[R] V) :
    2 * LinearMap.trace R V (L ^ 3) =
      3 * LinearMap.trace R V L * LinearMap.trace R V (L ^ 2) - LinearMap.trace R V L ^ 3 := by
  rw [LinearMap.trace_eq_matrix_trace R b (L ^ 3), LinearMap.trace_eq_matrix_trace R b L,
    LinearMap.trace_eq_matrix_trace R b (L ^ 2), ← LinearMap.toMatrix_pow, ← LinearMap.toMatrix_pow]
  exact Matrix.two_by_two_trace_cube (LinearMap.toMatrix b b L)

/-- Two-dimensional quartic trace identity for an endomorphism with a `Fin 2`-basis. -/
theorem two_mul_trace_fourth_eq_of_basis (b : Module.Basis (Fin 2) R V) (L : V →ₗ[R] V) :
    2 * LinearMap.trace R V (L ^ 4) =
      2 * LinearMap.trace R V L ^ 2 * LinearMap.trace R V (L ^ 2) -
        LinearMap.trace R V L ^ 4 + LinearMap.trace R V (L ^ 2) ^ 2 := by
  rw [LinearMap.trace_eq_matrix_trace R b (L ^ 4), LinearMap.trace_eq_matrix_trace R b L,
    LinearMap.trace_eq_matrix_trace R b (L ^ 2), ← LinearMap.toMatrix_pow, ← LinearMap.toMatrix_pow]
  exact Matrix.two_by_two_trace_fourth (LinearMap.toMatrix b b L)

end BasisTwo

section FieldTwo

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Basis-free two-dimensional Cayley--Hamilton identity over a field `K`. -/
theorem two_by_two_cayley_hamilton_eq (h2 : Module.finrank K V = 2) (L : V →ₗ[K] V) :
    L ^ 2 - LinearMap.trace K V L • L + LinearMap.det L • LinearMap.id = 0 := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  exact two_by_two_cayley_hamilton_of_basis (Module.finBasisOfFinrankEq K V h2) L

/-- Basis-free two-dimensional determinant-trace identity over a field `K`. -/
theorem two_mul_det_eq_trace_sq_sub_trace_sq (h2 : Module.finrank K V = 2) (L : V →ₗ[K] V) :
    2 * LinearMap.det L = LinearMap.trace K V L ^ 2 - LinearMap.trace K V (L ^ 2) := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  exact two_mul_det_eq_trace_sq_sub_trace_sq_of_basis (Module.finBasisOfFinrankEq K V h2) L

/-- Basis-free two-dimensional cubic trace identity over a field `K`. -/
theorem two_mul_trace_cube_eq (h2 : Module.finrank K V = 2) (L : V →ₗ[K] V) :
    2 * LinearMap.trace K V (L ^ 3) =
      3 * LinearMap.trace K V L * LinearMap.trace K V (L ^ 2) - LinearMap.trace K V L ^ 3 := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  exact two_mul_trace_cube_eq_of_basis (Module.finBasisOfFinrankEq K V h2) L

/-- Basis-free two-dimensional quartic trace identity over a field `K`. -/
theorem two_mul_trace_fourth_eq (h2 : Module.finrank K V = 2) (L : V →ₗ[K] V) :
    2 * LinearMap.trace K V (L ^ 4) =
      2 * LinearMap.trace K V L ^ 2 * LinearMap.trace K V (L ^ 2) -
        LinearMap.trace K V L ^ 4 + LinearMap.trace K V (L ^ 2) ^ 2 := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  exact two_mul_trace_fourth_eq_of_basis (Module.finBasisOfFinrankEq K V h2) L

end FieldTwo

end LinearMap

namespace LinearMap.BilinForm

section TwoDimMetricDet

variable {K : Type*} [Field K] [NeZero (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (g : BilinForm K V) (hnd : g.Nondegenerate)

/-- Basis-free two-dimensional determinant identity for `g.metricOp hnd T`:
`-det(T♯_g) = (1 / 2) * (tr_g(T²) - (tr_g T)²)`. -/
theorem neg_det_metricOp_eq (T : BilinForm K V) (h2 : Module.finrank K V = 2) :
    -LinearMap.det (g.metricOp hnd T) =
      (1 / 2 : K) * (g.metricPairContract hnd T T - (g.metricTrace hnd T) ^ 2) := by
  have hdet := LinearMap.two_mul_det_eq_trace_sq_sub_trace_sq h2 (g.metricOp hnd T)
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  rw [← metricTrace_def] at hdet
  rw [show LinearMap.trace K V (g.metricOp hnd T ^ 2) = g.metricPairContract hnd T T from rfl]
    at hdet
  field_simp [h2ne]; linear_combination -hdet

/-- Basis-free two-dimensional determinant of the traceless part:
`-det(T̃♯_g) = (1 / 2) * tr_g(T̃²)`. -/
theorem neg_det_metricOp_tracelessPart_eq (T : BilinForm K V) (h2 : Module.finrank K V = 2) :
    -LinearMap.det (g.metricOp hnd (g.tracelessPart hnd T)) =
      (1 / 2 : K) * g.metricPairContract hnd (g.tracelessPart hnd T) (g.tracelessPart hnd T) := by
  have hD : (Module.finrank K V : K) ≠ 0 := by rw [h2]; simpa using NeZero.ne (2 : K)
  rw [g.neg_det_metricOp_eq hnd (g.tracelessPart hnd T) h2,
    g.metricTrace_tracelessPart hnd hD T, sq, mul_zero, sub_zero]

/-- Expanded two-dimensional determinant of the traceless part:
`-det(T̃♯_g) = (1 / 2) * tr_g(T²) - (1 / 4) * (tr_g T)²`. -/
theorem neg_det_metricOp_tracelessPart_eq_sub (T : BilinForm K V) (h2 : Module.finrank K V = 2) :
    -LinearMap.det (g.metricOp hnd (g.tracelessPart hnd T)) =
      (1 / 2 : K) * g.metricPairContract hnd T T - (1 / 4 : K) * (g.metricTrace hnd T) ^ 2 := by
  have hD : (Module.finrank K V : K) ≠ 0 := by rw [h2]; simpa using NeZero.ne (2 : K)
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  have h4ne : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
  rw [g.neg_det_metricOp_tracelessPart_eq hnd T h2,
    g.metricPairContract_tracelessPart_self hnd hD T, h2, Nat.cast_ofNat]
  field_simp [h2ne, h4ne]; ring

end TwoDimMetricDet

section GramPositivity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Every nondegenerate symmetric bilinear form `g` on an `n`-dimensional real vector space admits
a pseudo-orthonormal basis `(b, ε)` with `ε i ^ 2 = 1` and
`g (b i) (b j) = if i = j then ε i else 0`. -/
theorem exists_pseudoOrthonormal_basis_of_finrank_eq (g : BilinForm ℝ V) (hg : g.IsSymm)
    (hnd : g.Nondegenerate) {n : ℕ} (hn : Module.finrank ℝ V = n) :
    ∃ (b : Module.Basis (Fin n) ℝ V) (ε : Fin n → ℝ),
      (∀ i, ε i ^ 2 = 1) ∧ (∀ i j, g (b i) (b j) = if i = j then ε i else 0) := by
  obtain ⟨v₀, hv₀⟩ := g.exists_orthogonal_basis (isSymm_iff.1 hg)
  let v := v₀.reindex (finCongr hn)
  have hv : g.iIsOrtho v := fun i j hij ↦ by
    change g (v i) (v j) = 0
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hv₀ ((finCongr hn).symm.injective.ne hij)
  have hdiag : ∀ i, g (v i) (v i) ≠ 0 := hv.not_isOrtho_basis_self_of_nondegenerate hnd
  let c : Fin n → ℝ := fun i ↦ (Real.sqrt |g (v i) (v i)|)⁻¹
  have hc : ∀ i, IsUnit (c i) := fun i ↦
    (inv_ne_zero (Real.sqrt_pos.2 (abs_pos.2 (hdiag i))).ne').isUnit
  let ε : Fin n → ℝ := fun i ↦ if 0 < g (v i) (v i) then 1 else -1
  refine ⟨v.isUnitSMul hc, ε, fun i ↦ by dsimp [ε]; split_ifs <;> norm_num, fun i j ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simp only [Module.Basis.isUnitSMul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ↓reduceIte, ε, c]
    have hne : Real.sqrt |g (v i) (v i)| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (hdiag i))).ne'
    split_ifs with hpos
    · have hs : Real.sqrt |g (v i) (v i)| ^ 2 = g (v i) (v i) := by
        rw [abs_of_pos hpos, Real.sq_sqrt hpos.le]
      field_simp [hne]; linarith
    · have hneg : g (v i) (v i) < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hdiag i)
      have hs : Real.sqrt |g (v i) (v i)| ^ 2 = -g (v i) (v i) := by
        rw [abs_of_neg hneg, Real.sq_sqrt (by linarith)]
      field_simp [hne]; linarith
  · simp [Module.Basis.isUnitSMul_apply, hij, hv hij]

private theorem two_dim_pullback_quad_identity (g : BilinForm ℝ V) (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (h2 : Module.finrank ℝ V = 2)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (G : BilinForm ℝ W) (hG_symm : G.IsSymm)
    (Φ : V →ₗ[ℝ] W) :
    ∃ (b : Module.Basis (Fin 2) ℝ V) (ε : Fin 2 → ℝ), (∀ i, ε i ^ 2 = 1) ∧
      let u := Φ (b 0)
      let v := Φ (b 1)
      (g.metricPairContract hnd (G.comp Φ Φ) (G.comp Φ Φ) -
        (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 =
        2 * (ε 0 * ε 1) * (G u v ^ 2 - G u u * G v v)) ∧
      (2 * g.metricPairContract hnd (G.comp Φ Φ) (G.comp Φ Φ) -
        (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 =
        (ε 0 * G u u + ε 1 * G v v) ^ 2 + 4 * (ε 0 * ε 1) * (G u v ^ 2 - G u u * G v v)) := by
  obtain ⟨b, ε, hε, hb⟩ := exists_pseudoOrthonormal_basis_of_finrank_eq g hg hnd h2
  refine ⟨b, ε, hε, ?_⟩
  set X₁ := G.comp Φ Φ
  have hX₁ : X₁.IsSymm := ⟨fun x y ↦ hG_symm.eq (Φ x) (Φ y)⟩
  have h0 : ε 0 ^ 2 - 1 = 0 := sub_eq_zero.2 (hε 0)
  have h1 : ε 1 ^ 2 - 1 = 0 := sub_eq_zero.2 (hε 1)
  have htr : g.metricTrace hnd X₁ = ε 0 * G (Φ (b 0)) (Φ (b 0)) + ε 1 * G (Φ (b 1)) (Φ (b 1)) := by
    rw [metricTrace_eq_sum_pseudoOrthonormal g hnd X₁ b ε hε hb, Fin.sum_univ_two]; rfl
  have hpc : g.metricPairContract hnd X₁ X₁ =
      G (Φ (b 0)) (Φ (b 0)) ^ 2 + 2 * (ε 0 * ε 1) * G (Φ (b 0)) (Φ (b 1)) ^ 2 +
        G (Φ (b 1)) (Φ (b 1)) ^ 2 := by
    rw [metricPairContract_eq_sum_pseudoOrthonormal_symm g hnd hX₁ X₁ b ε hε hb,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [X₁, comp_apply]; rw [hG_symm.eq (Φ (b 1)) (Φ (b 0))]
    linear_combination G (Φ (b 0)) (Φ (b 0)) ^ 2 * h0 + G (Φ (b 1)) (Φ (b 1)) ^ 2 * h1
  rw [htr, hpc]
  refine ⟨?_, ?_⟩
  · linear_combination -G (Φ (b 0)) (Φ (b 0)) ^ 2 * h0 - G (Φ (b 1)) (Φ (b 1)) ^ 2 * h1
  · linear_combination -2 * G (Φ (b 0)) (Φ (b 0)) ^ 2 * h0 - 2 * G (Φ (b 1)) (Φ (b 1)) ^ 2 * h1

/-- **Basis-free two-dimensional Gram nonnegativity** for pullback metrics `X₁ = G ∘ (Φ, Φ)`:
for any 2D symmetric nondegenerate metric `g` (Euclidean or Lorentzian) and any symmetric positive
semidefinite bilinear form `G`, `0 ≤ 2 * tr_g(X₁²) - (tr_g X₁)²`. -/
theorem zero_le_two_mul_pairContract_sub_trace_sq (h2 : Module.finrank ℝ V = 2)
    (g : BilinForm ℝ V) (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (G : BilinForm ℝ W) (hG_symm : G.IsSymm) (hG_pos : ∀ w, 0 ≤ G w w) (Φ : V →ₗ[ℝ] W) :
    0 ≤ 2 * g.metricPairContract hnd (G.comp Φ Φ) (G.comp Φ Φ) -
      (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 := by
  obtain ⟨b, ε, hε, -, hid⟩ := two_dim_pullback_quad_identity g hg hnd h2 G hG_symm Φ
  rw [hid]
  set u := Φ (b 0); set v := Φ (b 1)
  have h0 : ε 0 ^ 2 - 1 = 0 := sub_eq_zero.2 (hε 0)
  have h1 : ε 1 ^ 2 - 1 = 0 := sub_eq_zero.2 (hε 1)
  rcases sq_eq_one_iff.1 (show (ε 0 * ε 1) ^ 2 = 1 by rw [mul_pow, hε 0, hε 1, one_mul]) with
    hsign | hsign
  · have hs : ε 0 * ε 1 - 1 = 0 := sub_eq_zero.2 hsign
    have heq : (ε 0 * G u u + ε 1 * G v v) ^ 2 + 4 * (ε 0 * ε 1) * (G u v ^ 2 - G u u * G v v) =
        (G u u - G v v) ^ 2 + 4 * G u v ^ 2 := by
      linear_combination G u u ^ 2 * h0 + G v v ^ 2 * h1 +
        (4 * G u v ^ 2 - 2 * G u u * G v v) * hs
    rw [heq]; positivity
  · have hs : ε 0 * ε 1 - (-1) = 0 := sub_eq_zero.2 hsign
    have heq : (ε 0 * G u u + ε 1 * G v v) ^ 2 + 4 * (ε 0 * ε 1) * (G u v ^ 2 - G u u * G v v) =
        (G u u - G v v) ^ 2 + 4 * (G u u * G v v - G u v ^ 2) := by
      linear_combination G u u ^ 2 * h0 + G v v ^ 2 * h1 +
        (4 * G u v ^ 2 - 2 * G u u * G v v) * hs
    have hcs : G u v ^ 2 ≤ G u u * G v v := G.apply_sq_le_of_symm hG_pos (isSymm_iff.1 hG_symm) u v
    rw [heq]; nlinarith [sq_nonneg (G u u - G v v)]

private theorem apply_sq_eq_mul_of_finrank_le_one {W : Type*} [AddCommGroup W] [Module ℝ W]
    (G : BilinForm ℝ W) {S : Submodule ℝ W} [Module.Finite ℝ S] (hS : Module.finrank ℝ S ≤ 1)
    {u v : W} (hu : u ∈ S) (hv : v ∈ S) : G u v ^ 2 = G u u * G v v := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h0 | h1
  · have hbot : S = ⊥ := Submodule.finrank_eq_zero.1 h0
    rw [hbot, Submodule.mem_bot] at hu hv; rw [hu, hv]; simp
  · let bS := Module.finBasisOfFinrankEq ℝ S h1
    have hu' : u = bS.repr ⟨u, hu⟩ 0 • (bS 0 : W) :=
      congrArg Subtype.val (by simpa [Fin.sum_univ_one] using (bS.sum_repr ⟨u, hu⟩).symm)
    have hv' : v = bS.repr ⟨v, hv⟩ 0 • (bS 0 : W) :=
      congrArg Subtype.val (by simpa [Fin.sum_univ_one] using (bS.sum_repr ⟨v, hv⟩).symm)
    rw [hu', hv']; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- When `Φ` has rank at most `1`, `tr_g(X₁²) - (tr_g X₁)² = 0` for every 2D symmetric `g`. -/
theorem pairContract_sub_trace_sq_eq_zero_of_rank_le_one (h2 : Module.finrank ℝ V = 2)
    (g : BilinForm ℝ V) (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (G : BilinForm ℝ W) (hG_symm : G.IsSymm)
    (Φ : V →ₗ[ℝ] W) (hrank : Module.finrank ℝ (LinearMap.range Φ) ≤ 1) :
    g.metricPairContract hnd (G.comp Φ Φ) (G.comp Φ Φ) -
      (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 = 0 := by
  obtain ⟨b, ε, -, hdiff, -⟩ := two_dim_pullback_quad_identity g hg hnd h2 G hG_symm Φ
  have hcs := apply_sq_eq_mul_of_finrank_le_one G hrank
    (LinearMap.mem_range_self Φ (b 0)) (LinearMap.mem_range_self Φ (b 1))
  rw [hdiff, hcs, sub_self, mul_zero]

/-- When `dim W = 1`, `tr_g(X₁²) - (tr_g X₁)² = 0` and `det(X₁♯_g) = 0`. -/
theorem pairContract_sub_trace_sq_eq_zero_of_finrank_eq_one (h2 : Module.finrank ℝ V = 2)
    (g : BilinForm ℝ V) (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (hW : Module.finrank ℝ W = 1)
    (G : BilinForm ℝ W) (hG_symm : G.IsSymm) (Φ : V →ₗ[ℝ] W) :
    g.metricPairContract hnd (G.comp Φ Φ) (G.comp Φ Φ) -
      (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 = 0 := by
  have : Module.Finite ℝ W := Module.finite_of_finrank_pos (by omega)
  exact pairContract_sub_trace_sq_eq_zero_of_rank_le_one h2 g hg hnd G hG_symm Φ
    (by have := Submodule.finrank_le (LinearMap.range Φ); omega)

/-- When `dim W = 1`, the determinant of `g.metricOp hnd (G.comp Φ Φ)` vanishes identically. -/
theorem det_metricOp_comp_eq_zero_of_finrank_eq_one (h2 : Module.finrank ℝ V = 2)
    (g : BilinForm ℝ V) (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (hW : Module.finrank ℝ W = 1)
    (G : BilinForm ℝ W) (hG_symm : G.IsSymm) (Φ : V →ₗ[ℝ] W) :
    LinearMap.det (g.metricOp hnd (G.comp Φ Φ)) = 0 := by
  have hneg := g.neg_det_metricOp_eq hnd (G.comp Φ Φ) h2
  rw [pairContract_sub_trace_sq_eq_zero_of_finrank_eq_one h2 g hg hnd hW G hG_symm Φ,
    mul_zero, neg_eq_zero] at hneg
  exact hneg

/-- When `dim W = 1`, `2 * tr_g(X₁²) - (tr_g X₁)² = (tr_g X₁)²`, so it vanishes iff `tr_g X₁ = 0`
(the chiral/null-wave condition in Lorentzian signature). -/
theorem two_mul_pairContract_sub_trace_sq_eq_zero_iff_of_finrank_eq_one
    (h2 : Module.finrank ℝ V = 2) (g : BilinForm ℝ V) (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (hW : Module.finrank ℝ W = 1)
    (G : BilinForm ℝ W) (hG_symm : G.IsSymm) (Φ : V →ₗ[ℝ] W) :
    2 * g.metricPairContract hnd (G.comp Φ Φ) (G.comp Φ Φ) -
      (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 = 0 ↔ g.metricTrace hnd (G.comp Φ Φ) = 0 := by
  have hsub := pairContract_sub_trace_sq_eq_zero_of_finrank_eq_one h2 g hg hnd hW G hG_symm Φ
  have heq : 2 * g.metricPairContract hnd (G.comp Φ Φ) (G.comp Φ Φ) -
      (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 = (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 := by
    linear_combination 2 * hsub
  rw [heq, sq_eq_zero_iff]

/-- Strict positivity witness on `Fin 2 → ℝ` with Euclidean target metric
`(1 : Matrix (Fin 2) (Fin 2) ℝ).toBilin'` and Lorentzian metric
`(Matrix.diagonal ![-1, 1]).toBilin'`. -/
theorem exists_strict_pos_two_mul_pairContract_sub_trace_sq :
    ∃ (g : BilinForm ℝ (Fin 2 → ℝ)) (hnd : g.Nondegenerate)
      (Φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      let G := (1 : Matrix (Fin 2) (Fin 2) ℝ).toBilin'
      0 < 2 * g.metricPairContract hnd (G.comp Φ Φ) (G.comp Φ Φ) -
        (g.metricTrace hnd (G.comp Φ Φ)) ^ 2 := by
  let ε : Fin 2 → ℝ := ![-1, 1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  let g : BilinForm ℝ (Fin 2 → ℝ) := (Matrix.diagonal ε).toBilin'
  have hdet : (Matrix.diagonal ε).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num [ε]
  have hnd : g.Nondegenerate := nondegenerate_toBilin'_of_det_ne_zero' _ hdet
  refine ⟨g, hnd, LinearMap.id, ?_⟩
  let G := (1 : Matrix (Fin 2) (Fin 2) ℝ).toBilin'
  have hb : ∀ i j, g (Pi.basisFun ℝ (Fin 2) i) (Pi.basisFun ℝ (Fin 2) j) =
      if i = j then ε i else 0 := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij <;> simp [g, Matrix.toBilin'_apply', *]
  have htr : g.metricTrace hnd (G.comp LinearMap.id LinearMap.id) = 0 := by
    rw [metricTrace_eq_sum_pseudoOrthonormal g hnd _ (Pi.basisFun ℝ (Fin 2)) ε hε hb,
      Fin.sum_univ_two]
    simp [G, Matrix.toBilin'_apply', ε]
  have hpc : g.metricPairContract hnd (G.comp LinearMap.id LinearMap.id)
      (G.comp LinearMap.id LinearMap.id) = 2 := by
    rw [metricPairContract_eq_sum_pseudoOrthonormal g hnd _ _ (Pi.basisFun ℝ (Fin 2)) ε hε hb,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [G, Matrix.toBilin'_apply', ε]; norm_num
  dsimp only; rw [htr, hpc]; norm_num

end GramPositivity

/-! ### 3. Inverse Metric Duals and Variational Hilbert Stress-Energy Tensor -/

section HilbertStress

section DualMetric

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (g : BilinForm K V) (hnd : g.Nondegenerate)

/-- The **inverse metric on the dual space** `V*`, defined by `g⁻¹(α, β) = α(β♯_g)`. -/
def invMetricDual : BilinForm K (Module.Dual K V) :=
  LinearMap.mk₂ K (fun α β ↦ α (g.metricSharp hnd β))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp] theorem invMetricDual_apply (α β : Module.Dual K V) :
    g.invMetricDual hnd α β = α (g.metricSharp hnd β) := rfl

/-- When `g` is symmetric, `g.invMetricDual hnd` is symmetric. -/
theorem invMetricDual_comm {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (α β : Module.Dual K V) : g.invMetricDual hnd α β = g.invMetricDual hnd β α := by
  rw [invMetricDual_apply, invMetricDual_apply, ← apply_metricSharp_apply g hnd α, hg.eq,
    apply_metricSharp_apply]

/-- Symmetry predicate `(g.invMetricDual hnd).IsSymm` for symmetric `g`. -/
theorem invMetricDual_isSymm {g : BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate) :
    (g.invMetricDual hnd).IsSymm := ⟨invMetricDual_comm hg hnd⟩

/-- The inverse metric `g.invMetricDual hnd` is nondegenerate. -/
theorem invMetricDual_nondegenerate : (g.invMetricDual hnd).Nondegenerate := by
  refine ⟨fun α hα ↦ LinearMap.ext fun v ↦ ?_, fun β hβ ↦ (g.metricSharp hnd).injective ?_⟩
  · have h := hα (g.toDual hnd v); rwa [invMetricDual_apply, metricSharp_toDual_apply] at h
  · rw [map_zero]; refine hnd.2 _ fun v ↦ ?_
    have h := hβ (g.toDual hnd v); rwa [invMetricDual_apply, toDual_def] at h

end DualMetric

section InnerProductInverse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On an inner product space `(V, ⟪·, ·⟫)`, the **inverse metric bilinear form**
`g.invMetricBilin hnd` on `V` transported from `g.invMetricDual hnd` via `innerSL ℝ`. -/
def invMetricBilin (g : BilinForm ℝ V) (hnd : g.Nondegenerate) : BilinForm ℝ V :=
  (g.invMetricDual hnd).comp
    ((ContinuousLinearMap.coeLM ℝ).comp (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).toLinearMap)
    ((ContinuousLinearMap.coeLM ℝ).comp (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).toLinearMap)

@[simp] theorem invMetricBilin_apply (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (u v : V) :
    g.invMetricBilin hnd u v =
      inner ℝ u (g.metricSharp hnd ((innerSL ℝ v : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ)) := rfl

end InnerProductInverse

section ContinuousDualAndVariation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **continuous inverse metric** `g⁻¹ : V* →L[ℝ] V* →L[ℝ] ℝ` on `V →L[ℝ] ℝ`. -/
def invMetricDualCLM (g : BilinForm ℝ V) (hnd : g.Nondegenerate) :
    (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ((g.invMetricDual hnd).comp (ContinuousLinearMap.coeLM ℝ)
    (ContinuousLinearMap.coeLM ℝ)).toContinuousBilinearMap

@[simp] theorem invMetricDualCLM_apply (g : BilinForm ℝ V) (hnd : g.Nondegenerate)
    (α β : V →L[ℝ] ℝ) :
    g.invMetricDualCLM hnd α β = α (g.metricSharp hnd (β : V →ₗ[ℝ] ℝ)) := by
  simp [invMetricDualCLM]

/-- Endomorphism `contractionOp γ X : V →L[ℝ] V` obtained by contracting a contravariant bilinear
form `γ` on `V*` against a covariant bilinear form `X` on `V`. -/
def contractionOp (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (X : BilinForm ℝ V) :
    V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (Module.evalEquiv ℝ V).symm
        { toFun := fun β ↦ γ (X.toContinuousBilinearMap u) β.toContinuousLinearMap
          map_add' := fun β₁ β₂ ↦ by simp
          map_smul' := fun c β ↦ by simp }
      map_add' := fun u₁ u₂ ↦ by apply (Module.evalEquiv ℝ V).injective; ext β; simp
      map_smul' := fun c u ↦ by apply (Module.evalEquiv ℝ V).injective; ext β; simp }

@[simp] theorem apply_contractionOp (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (X : BilinForm ℝ V) (u : V) (β : V →L[ℝ] ℝ) :
    β (contractionOp γ X u) = γ (X.toContinuousBilinearMap u) β :=
  Module.apply_evalEquiv_symm_apply ℝ V (β : V →ₗ[ℝ] ℝ)
    { toFun := fun ψ : V →ₗ[ℝ] ℝ ↦ γ (X.toContinuousBilinearMap u) ψ.toContinuousLinearMap
      map_add' := fun ψ₁ ψ₂ ↦ by simp
      map_smul' := fun c ψ ↦ by simp }

private theorem apply_contractionOp_dual (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (X : BilinForm ℝ V) (u : V) (β : Module.Dual ℝ V) :
    β (contractionOp γ X u) = γ (X.toContinuousBilinearMap u) β.toContinuousLinearMap :=
  apply_contractionOp γ X u β.toContinuousLinearMap

private def contractionOpCLM (X : BilinForm ℝ V) :
    ((V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun γ ↦ contractionOp γ X
      map_add' := fun γ₁ γ₂ ↦ by
        ext u; apply (Module.evalEquiv ℝ V).injective; ext β
        simp [Module.evalEquiv_apply, apply_contractionOp_dual]
      map_smul' := fun c γ ↦ by
        ext u; apply (Module.evalEquiv ℝ V).injective; ext β
        simp [Module.evalEquiv_apply, apply_contractionOp_dual] }

/-- When `g` is symmetric, contracting `g.invMetricDualCLM hnd` against `X` recovers
`g.metricOp hnd X`. -/
theorem contractionOp_invMetricDualCLM {g : BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (X : BilinForm ℝ V) :
    (contractionOp (g.invMetricDualCLM hnd) X : V →ₗ[ℝ] V) = g.metricOp hnd X := by
  ext u; apply (Module.evalEquiv ℝ V).injective; ext β
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, ContinuousLinearMap.coe_coe]
  rw [apply_contractionOp_dual, invMetricDualCLM_apply]
  simp only [LinearMap.toContinuousBilinearMap_apply, LinearMap.coe_toContinuousLinearMap]
  rw [← apply_metricOp_apply g hnd X, hg.eq, apply_metricSharp_apply]

omit [FiniteDimensional ℝ V] in
/-- Rank-one contravariant tensor `u ⊗ v` on `V*`, sending `(α, β) ↦ α u * β v`. -/
def dualRankOne (u v : V) : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).smulRight (ContinuousLinearMap.apply ℝ ℝ v)

omit [FiniteDimensional ℝ V] in
@[simp] theorem dualRankOne_apply (u v : V) (α β : V →L[ℝ] ℝ) :
    dualRankOne u v α β = α u * β v := rfl

private theorem trace_contractionOp_dualRankOne (B : BilinForm ℝ V) (u v : V) :
    LinearMap.trace ℝ V (contractionOp (dualRankOne u v) B : V →ₗ[ℝ] V) = B v u := by
  have hcomp : (contractionOp (dualRankOne u v) B : V →ₗ[ℝ] V) = (B.flip u).smulRight v := by
    ext w; apply (Module.evalEquiv ℝ V).injective; ext β
    simp [Module.evalEquiv_apply, apply_contractionOp_dual]
  rw [hcomp, LinearMap.trace_smulRight, flip_apply]

/-- Linear contraction trace `tr(γ X) = tr(contractionOp γ X)` for a contravariant form `γ`. -/
def contractionTrace (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (X : BilinForm ℝ V) : ℝ :=
  LinearMap.trace ℝ V (contractionOp γ X : V →ₗ[ℝ] V)

theorem contractionTrace_def (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (X : BilinForm ℝ V) :
    contractionTrace γ X = LinearMap.trace ℝ V (contractionOp γ X : V →ₗ[ℝ] V) := rfl

/-- Quadratic contraction trace `tr((γ X)²)` for a contravariant form `γ`. -/
def contractionTraceSq (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (X : BilinForm ℝ V) : ℝ :=
  LinearMap.trace ℝ V ((contractionOp γ X).comp (contractionOp γ X) : V →ₗ[ℝ] V)

theorem contractionTraceSq_def (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (X : BilinForm ℝ V) :
    contractionTraceSq γ X =
      LinearMap.trace ℝ V ((contractionOp γ X).comp (contractionOp γ X) : V →ₗ[ℝ] V) := rfl

@[simp] theorem contractionTrace_invMetricDualCLM {g : BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (X : BilinForm ℝ V) :
    contractionTrace (g.invMetricDualCLM hnd) X = g.metricTrace hnd X := by
  rw [contractionTrace_def, contractionOp_invMetricDualCLM hg hnd X, metricTrace_def]

@[simp] theorem contractionTraceSq_invMetricDualCLM {g : BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (X : BilinForm ℝ V) :
    contractionTraceSq (g.invMetricDualCLM hnd) X = g.metricPairContract hnd X X := by
  rw [contractionTraceSq_def, ContinuousLinearMap.toLinearMap_comp,
    contractionOp_invMetricDualCLM hg hnd X, metricPairContract_def]

private theorem hasFDerivAt_contractionTrace (X : BilinForm ℝ V)
    (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) :
    HasFDerivAt (fun γ' ↦ contractionTrace γ' X)
      ((TauCeti.traceCLM ℝ V).comp (contractionOpCLM X)) γ := by
  have h : (fun γ' ↦ contractionTrace γ' X) =
      ⇑((TauCeti.traceCLM ℝ V).comp (contractionOpCLM X)) :=
    funext fun γ' ↦ by simp [contractionTrace_def, contractionOpCLM, TauCeti.traceCLM_apply]
  rw [h]; exact ((TauCeti.traceCLM ℝ V).comp (contractionOpCLM X)).hasFDerivAt

private theorem hasFDerivAt_contractionTraceSq (X : BilinForm ℝ V)
    (γ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) :
    HasFDerivAt (fun γ' ↦ contractionTraceSq γ' X)
      ((TauCeti.traceCLM ℝ V).comp
        ((ContinuousLinearMap.compL ℝ V V V (contractionOpCLM X γ)).comp (contractionOpCLM X) +
          ((ContinuousLinearMap.compL ℝ V V V).flip (contractionOpCLM X γ)).comp
            (contractionOpCLM X))) γ := by
  have h : (fun γ' ↦ contractionTraceSq γ' X) =
      fun γ' ↦ TauCeti.traceCLM ℝ V ((contractionOpCLM X γ').comp (contractionOpCLM X γ')) :=
    funext fun γ' ↦ by simp [contractionTraceSq_def, contractionOpCLM, TauCeti.traceCLM_apply]
  rw [h]
  exact (TauCeti.traceCLM ℝ V).hasFDerivAt.comp γ
    ((contractionOpCLM X).hasFDerivAt.clm_comp (contractionOpCLM X).hasFDerivAt)

private theorem contractionOp_comp_invMetricDualCLM {g : BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (δγ : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (X : BilinForm ℝ V) :
    ((contractionOp δγ X).comp (contractionOp (g.invMetricDualCLM hnd) X) : V →ₗ[ℝ] V) =
      (contractionOp δγ (g.metricMul hnd X X) : V →ₗ[ℝ] V) := by
  ext w; apply (Module.evalEquiv ℝ V).injective; ext β
  have hop := LinearMap.congr_fun (contractionOp_invMetricDualCLM hg hnd X) w
  simp only [ContinuousLinearMap.coe_coe] at hop
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  rw [apply_contractionOp_dual, apply_contractionOp_dual, hop]; rfl

/-- The **Hilbert stress-energy tensor** of a functional `ℒ` of the inverse metric `g⁻¹`:
`T(u, v) = -2 * Dℒ(g⁻¹)(u ⊗ v) + ℒ(g⁻¹) * g(u, v)`. -/
def hilbertStressTensor (g : BilinForm ℝ V) (hnd : g.Nondegenerate)
    (ℒ : ((V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) → ℝ) : BilinForm ℝ V :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      -2 * fderiv ℝ ℒ (g.invMetricDualCLM hnd) (dualRankOne u v) +
        ℒ (g.invMetricDualCLM hnd) * g u v)
    (fun u₁ u₂ v ↦ by
      rw [show dualRankOne (u₁ + u₂) v = dualRankOne u₁ v + dualRankOne u₂ v from by
        ext; simp [add_mul], map_add, map_add, LinearMap.add_apply]; ring)
    (fun c u v ↦ by
      rw [show dualRankOne (c • u) v = c • dualRankOne u v from by ext; simp [mul_assoc],
        map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      rw [show dualRankOne u (v₁ + v₂) = dualRankOne u v₁ + dualRankOne u v₂ from by
        ext; simp [mul_add], map_add, map_add]; ring)
    (fun c u v ↦ by
      rw [show dualRankOne u (c • v) = c • dualRankOne u v from by ext; simp [mul_left_comm],
        map_smul, map_smul, smul_eq_mul]; ring)

@[simp] theorem hilbertStressTensor_apply (g : BilinForm ℝ V) (hnd : g.Nondegenerate)
    (ℒ : ((V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) → ℝ) (u v : V) :
    g.hilbertStressTensor hnd ℒ u v =
      -2 * fderiv ℝ ℒ (g.invMetricDualCLM hnd) (dualRankOne u v) +
        ℒ (g.invMetricDualCLM hnd) * g u v := rfl

/-- **Variational Hilbert stress-energy formula**: if `ℒ(γ) = F(x₀, tr(γ X₁), tr((γ X₁)²))` on a
neighborhood of `g⁻¹` with `HasFDerivAt F DF (x₀, tr_g X₁, tr_g(X₁²))` for symmetric `g` and `X₁`,
then `hilbertStressTensor g hnd ℒ = (-2 * ∂₁F) • X₁ - (4 * ∂₂F) • (X₁ ·_g X₁) + F • g`. -/
theorem hilbertStressTensor_eq_of_hasFDerivAt {g : BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) {X₁ : BilinForm ℝ V} (hX₁ : X₁.IsSymm)
    {ℒ : ((V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) → ℝ}
    {F : ℝ × ℝ × ℝ → ℝ} {DF : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {x₀ : ℝ}
    (hF : HasFDerivAt F DF (x₀, g.metricTrace hnd X₁, g.metricPairContract hnd X₁ X₁))
    (hℒ : ℒ =ᶠ[𝓝 (g.invMetricDualCLM hnd)]
      fun γ ↦ F (x₀, contractionTrace γ X₁, contractionTraceSq γ X₁)) :
    g.hilbertStressTensor hnd ℒ =
      (-2 * DF (0, 1, 0)) • X₁ - (4 * DF (0, 0, 1)) • (g.metricMul hnd X₁ X₁) +
        F (x₀, g.metricTrace hnd X₁, g.metricPairContract hnd X₁ X₁) • g := by
  let γ₀ := g.invMetricDualCLM hnd
  have htr1 : contractionTrace γ₀ X₁ = g.metricTrace hnd X₁ :=
    contractionTrace_invMetricDualCLM hg hnd X₁
  have htr2 : contractionTraceSq γ₀ X₁ = g.metricPairContract hnd X₁ X₁ :=
    contractionTraceSq_invMetricDualCLM hg hnd X₁
  have hℒ₀ : ℒ γ₀ = F (x₀, g.metricTrace hnd X₁, g.metricPairContract hnd X₁ X₁) := by
    simpa [γ₀, htr1, htr2] using hℒ.eq_of_nhds
  let D₁ := (TauCeti.traceCLM ℝ V).comp (contractionOpCLM X₁)
  let D₂ := (TauCeti.traceCLM ℝ V).comp
    ((ContinuousLinearMap.compL ℝ V V V (contractionOpCLM X₁ γ₀)).comp (contractionOpCLM X₁) +
      ((ContinuousLinearMap.compL ℝ V V V).flip (contractionOpCLM X₁ γ₀)).comp
        (contractionOpCLM X₁))
  have hF' : HasFDerivAt F DF (x₀, contractionTrace γ₀ X₁, contractionTraceSq γ₀ X₁) := by
    simpa [htr1, htr2] using hF
  have hfderiv : fderiv ℝ ℒ γ₀ = DF.comp ((0 : _ →L[ℝ] ℝ).prod (D₁.prod D₂)) :=
    ((hF'.comp γ₀ ((hasFDerivAt_const x₀ γ₀).prodMk
      ((hasFDerivAt_contractionTrace X₁ γ₀).prodMk
        (hasFDerivAt_contractionTraceSq X₁ γ₀)))).congr_of_eventuallyEq hℒ).fderiv
  ext u v
  have hD₁ : D₁ (dualRankOne u v) = X₁ u v := by
    simp [D₁, contractionOpCLM, TauCeti.traceCLM_apply, trace_contractionOp_dualRankOne, hX₁.eq]
  have hD₂ : D₂ (dualRankOne u v) = 2 * (g.metricMul hnd X₁ X₁) u v := by
    have hcomm : TauCeti.traceCLM ℝ V
        ((contractionOp γ₀ X₁).comp (contractionOp (dualRankOne u v) X₁)) =
        TauCeti.traceCLM ℝ V
          ((contractionOp (dualRankOne u v) X₁).comp (contractionOp γ₀ X₁)) :=
      ContinuousLinearMap.traceCLM_comp_comm _ _
    have hmul : TauCeti.traceCLM ℝ V
        ((contractionOp (dualRankOne u v) X₁).comp (contractionOp γ₀ X₁)) =
        (g.metricMul hnd X₁ X₁) u v := by
      dsimp only [γ₀]
      rw [TauCeti.traceCLM_apply, contractionOp_comp_invMetricDualCLM hg hnd (dualRankOne u v) X₁,
        trace_contractionOp_dualRankOne, (metricMul_self_isSymm hg hnd hX₁).eq]
    change TauCeti.traceCLM ℝ V
        ((contractionOp γ₀ X₁).comp (contractionOp (dualRankOne u v) X₁) +
          (contractionOp (dualRankOne u v) X₁).comp (contractionOp γ₀ X₁)) =
      2 * (g.metricMul hnd X₁ X₁) u v
    rw [map_add, hcomm, hmul, two_mul]
  have hvec : ((0 : ℝ), D₁ (dualRankOne u v), D₂ (dualRankOne u v)) =
      D₁ (dualRankOne u v) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        D₂ (dualRankOne u v) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hilbertStressTensor_apply, show fderiv ℝ ℒ (g.invMetricDualCLM hnd) = fderiv ℝ ℒ γ₀ from rfl,
    hfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.prod_apply, _root_.zero_apply, hvec, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, hD₁, hD₂, hℒ₀]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- In dimension `2`, the free-scalar kinetic Lagrangian `ℒ(γ) = -(1 / 2) * tr(γ X₁)` has Hilbert
stress-energy tensor equal to the traceless part `g.tracelessPart hnd X₁`. -/
theorem hilbertStressTensor_freeScalar_eq_tracelessPart (h2 : Module.finrank ℝ V = 2)
    {g : BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {X₁ : BilinForm ℝ V} (hX₁ : X₁.IsSymm) :
    g.hilbertStressTensor hnd (fun γ ↦ -(1 / 2 : ℝ) * contractionTrace γ X₁) =
      g.tracelessPart hnd X₁ := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ -(1 / 2 : ℝ) * p.2.1
  let DF : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    -(1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hF : HasFDerivAt F DF (0, g.metricTrace hnd X₁, g.metricPairContract hnd X₁ X₁) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_smul (-(1 / 2 : ℝ))
  have hres :=
    hilbertStressTensor_eq_of_hasFDerivAt hg hnd hX₁ hF (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hres, tracelessPart_def, h2, Nat.cast_ofNat]
  ext u v
  simp only [DF, F, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    smul_eq_mul]
  ring

end ContinuousDualAndVariation

end HilbertStress

end LinearMap.BilinForm

/-! ### 4. Manifold-Level Integrated Flow Operators and Deformed Action -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Pointwise quadratic `T\bar{T}` scalar density `(1 / 2) * ((tr_g T)² - tr_g(T²))`. -/
def ttbarDensity (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (x : M) : ℝ :=
  (1 / 2 : ℝ) * ((g x).toBilinForm.metricTrace (g.nondegenerate x) (T x) ^ 2 -
    (g x).toBilinForm.metricPairContract (g.nondegenerate x) (T x) (T x))

theorem ttbarDensity_def (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (x : M) :
    g.ttbarDensity T x =
      (1 / 2 : ℝ) * ((g x).toBilinForm.metricTrace (g.nondegenerate x) (T x) ^ 2 -
        (g x).toBilinForm.metricPairContract (g.nondegenerate x) (T x) (T x)) := rfl

/-- On a two-dimensional manifold, `g.ttbarDensity T x` equals `det(T♯_g(x))`. -/
theorem ttbarDensity_eq_det_metricOp (h2 : Module.finrank ℝ E = 2)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (x : M) :
    g.ttbarDensity T x =
      LinearMap.det ((g x).toBilinForm.metricOp (g.nondegenerate x) (T x)) := by
  have hneg := (g x).toBilinForm.neg_det_metricOp_eq (g.nondegenerate x) (T x) h2
  rw [ttbarDensity_def]; linarith [hneg]

section IntegratedFunctionals

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- The **integrated `T\bar{T}` functional** `∫_M ttbarDensity g T ∂g.volume`. -/
def integratedTTbarOp (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : ℝ :=
  ∫ x, g.ttbarDensity T x ∂g.volume

theorem integratedTTbarOp_def (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    g.integratedTTbarOp T = ∫ x, g.ttbarDensity T x ∂g.volume := rfl

/-- A **deformed action functional** `S(λ) = ∫_M L(λ, x) ∂g.volume` over `g.volume`. -/
def deformedAction (L : ℝ → M → ℝ) (lam : ℝ) : ℝ := ∫ x, L lam x ∂g.volume

theorem deformedAction_def (L : ℝ → M → ℝ) (lam : ℝ) :
    g.deformedAction L lam = ∫ x, L lam x ∂g.volume := rfl

/-- **Leibniz differentiation rule for deformed actions** under `g.volume` via dominated
convergence. -/
theorem hasDerivAt_deformedAction_of_hasDerivAt_integrand
    {L L' : ℝ → M → ℝ} {bound : M → ℝ} {s : Set ℝ} {lam₀ : ℝ}
    (hs : s ∈ 𝓝 lam₀) (hL_meas : ∀ᶠ lam in 𝓝 lam₀, AEStronglyMeasurable (L lam) g.volume)
    (hL_int : Integrable (L lam₀) g.volume) (hL'_meas : AEStronglyMeasurable (L' lam₀) g.volume)
    (h_bound : ∀ᵐ x ∂g.volume, ∀ lam ∈ s, ‖L' lam x‖ ≤ bound x)
    (hbound_int : Integrable bound g.volume)
    (h_diff : ∀ᵐ x ∂g.volume, ∀ lam ∈ s, HasDerivAt (L · x) (L' lam x) lam) :
    Integrable (L' lam₀) g.volume ∧
      HasDerivAt (g.deformedAction L) (∫ x, L' lam₀ x ∂g.volume) lam₀ :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hL_meas hL_int hL'_meas h_bound
    hbound_int h_diff

/-- On a compact manifold, joint continuity of `L` and `L'` on `closedBall λ₀ r ×ˢ univ`
(`0 < r`) implies `HasDerivAt (g.deformedAction L) (∫ x, L' lam₀ x ∂g.volume) lam₀`. -/
theorem hasDerivAt_deformedAction_of_continuousOn_deriv [CompactSpace M]
    {L L' : ℝ → M → ℝ} {lam₀ r : ℝ} (hr : 0 < r)
    (hL_cont : ContinuousOn (Function.uncurry L) (Metric.closedBall lam₀ r ×ˢ Set.univ))
    (hL'_cont : ContinuousOn (Function.uncurry L') (Metric.closedBall lam₀ r ×ˢ Set.univ))
    (h_diff : ∀ x : M, ∀ lam ∈ Metric.ball lam₀ r, HasDerivAt (L · x) (L' lam x) lam) :
    HasDerivAt (g.deformedAction L) (∫ x, L' lam₀ x ∂g.volume) lam₀ := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hcomp : IsCompact (Metric.closedBall lam₀ r ×ˢ (Set.univ : Set M)) :=
      (isCompact_closedBall lam₀ r).prod isCompact_univ
    have hne : (Metric.closedBall lam₀ r ×ˢ (Set.univ : Set M)).Nonempty :=
      ⟨(lam₀, x₀), Metric.mem_closedBall_self hr.le, Set.mem_univ _⟩
    obtain ⟨⟨lam_m, x_m⟩, _, hmax⟩ := hcomp.exists_isMaxOn hne hL'_cont.norm
    let B : ℝ := ‖L' lam_m x_m‖
    have hcont : ∀ lam ∈ Metric.closedBall lam₀ r, Continuous (L lam) := fun lam hlam ↦
      continuousOn_univ.1 (hL_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x _ ↦ ⟨hlam, Set.mem_univ x⟩)
    have hcont' : Continuous (L' lam₀) :=
      continuousOn_univ.1 (hL'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x _ ↦ ⟨Metric.mem_closedBall_self hr.le, Set.mem_univ x⟩)
    have hL_meas : ∀ᶠ lam in 𝓝 lam₀, AEStronglyMeasurable (L lam) g.volume := by
      filter_upwards [Metric.closedBall_mem_nhds lam₀ hr] with lam hlam
      exact (hcont lam hlam).aestronglyMeasurable
    have hL_int : Integrable (L lam₀) g.volume :=
      (hcont lam₀ (Metric.mem_closedBall_self hr.le)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_bound : ∀ᵐ x ∂g.volume, ∀ lam ∈ Metric.ball lam₀ r, ‖L' lam x‖ ≤ B :=
      Filter.Eventually.of_forall fun x lam hlam ↦
        hmax (⟨Metric.ball_subset_closedBall hlam, Set.mem_univ x⟩ :
          (lam, x) ∈ Metric.closedBall lam₀ r ×ˢ Set.univ)
    exact (g.hasDerivAt_deformedAction_of_hasDerivAt_integrand (Metric.ball_mem_nhds lam₀ hr)
      hL_meas hL_int hcont'.aestronglyMeasurable h_bound (integrable_const B)
      (Filter.Eventually.of_forall h_diff)).2
  · have : IsEmpty M := not_nonempty_iff.1 hM
    have hzero : g.deformedAction L = fun _ ↦ 0 := funext fun lam ↦ by
      simp [deformedAction_def, MeasureTheory.integral_of_isEmpty]
    rw [hzero, MeasureTheory.integral_of_isEmpty]; exact hasDerivAt_const lam₀ 0

/-- **Action flow along the `T\bar{T}` trajectory**: `d/dλ S(λ) = g.integratedTTbarOp (T λ₀)`. -/
theorem hasDerivAt_deformedAction_eq_integratedTTbarOp
    {L : ℝ → M → ℝ} {T : ℝ → (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    {bound : M → ℝ} {s : Set ℝ} {lam₀ : ℝ}
    (hs : s ∈ 𝓝 lam₀) (hL_meas : ∀ᶠ lam in 𝓝 lam₀, AEStronglyMeasurable (L lam) g.volume)
    (hL_int : Integrable (L lam₀) g.volume)
    (hT_meas : AEStronglyMeasurable (g.ttbarDensity (T lam₀)) g.volume)
    (h_bound : ∀ᵐ x ∂g.volume, ∀ lam ∈ s, ‖g.ttbarDensity (T lam) x‖ ≤ bound x)
    (hbound_int : Integrable bound g.volume)
    (h_diff : ∀ᵐ x ∂g.volume, ∀ lam ∈ s, HasDerivAt (L · x) (g.ttbarDensity (T lam) x) lam) :
    HasDerivAt (g.deformedAction L) (g.integratedTTbarOp (T lam₀)) lam₀ :=
  (g.hasDerivAt_deformedAction_of_hasDerivAt_integrand hs hL_meas hL_int hT_meas h_bound
    hbound_int h_diff).2

end IntegratedFunctionals

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
