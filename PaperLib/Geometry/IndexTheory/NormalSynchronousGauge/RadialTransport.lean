/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Radial Parallel Transport on General Riemannian Vector Bundles

Constructs radial parallel transport along exponential rays `t ↦ exp_{x₀}(t • v)` for any smooth
finite-rank Riemannian vector bundle `(F, V)` with a smooth metric-compatible covariant derivative
`cov`. Using a local orthonormal frame `u` covering the ray, the parallel-transport ODE reduces to
a skew-symmetric linear ODE on `EuclideanSpace ℝ (Fin d)` solved via `TauCeti.dysonSeriesLeft`,
yielding a frame-independent `LinearIsometryEquiv` `V x₀ ≃ₗᵢ[ℝ] V (exp_{x₀} v)`.

## Main declarations

- `TauCeti.hasDerivAt_euclideanSpace`, `TauCeti.sum_neg_conn_cancel`: coordinatewise
  curve derivatives in Euclidean space and frame change-of-basis cancellation along radial rays.
- `TauCeti.bundleFrameOrthonormalBasis`, `TauCeti.bundleFrameConnCoeff`,
  `TauCeti.bundleFrameConnOp`, `TauCeti.bundleFrameConnCoeff_add_swap`,
  `TauCeti.bundleFrameConnOp_skew`, `TauCeti.contDiffOn_bundleFrameConnOp_radial`:
  frame connection matrix, skew-symmetry, and radial smoothness.
- `TauCeti.frameRadialPropagator`, `TauCeti.frameRadialParallel`,
  `TauCeti.eq_zero_of_hasDerivAt_skew_inner`, `TauCeti.frameRadialParallel_eq_of_frames`,
  `TauCeti.frameRadialParallel_eq_of_cov_zero`, `TauCeti.cov_eq_zero_of_frameRadialParallel`:
  frame-based radial parallel transport, frame independence, and covariant compatibility.
- `TauCeti.HasRadialFrameCover`, `TauCeti.radialParallelBundle`,
  `TauCeti.radialParallelBundle_eq_frameRadialParallel`,
  `TauCeti.radialParallelBundle_smul_eq_frameRadialParallel`,
  `TauCeti.radialParallelBundle_zero_totalSpace`, `TauCeti.heq_radialParallelBundle_zero`,
  `TauCeti.radialParallelBundle_eq_of_cov_zero`, `TauCeti.cov_eq_zero_of_radialParallelBundle`:
  canonical radial parallel transport on general Riemannian vector bundles.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### 1. Orthonormal bundle frame connection matrix and skew-symmetry -/

private theorem eq_of_totalSpace_mk_eq {M F : Type*} {V : M → Type*} {α : Type*}
    (f : ∀ x, V x → α) {x₁ x₂ : M} {z₁ : V x₁} {z₂ : V x₂}
    (h : TotalSpace.mk' F x₁ z₁ = TotalSpace.mk' F x₂ z₂) : f x₁ z₁ = f x₂ z₂ := by
  obtain ⟨hx, h₂⟩ := Bundle.TotalSpace.ext_iff.mp h
  dsimp only at hx h₂; subst hx; rw [eq_of_heq h₂]

section FrameBasisConn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]

/-- Orthonormal basis of the fibre `V x` induced by a smooth orthonormal local frame at `x ∈ W`. -/
def bundleFrameOrthonormalBasis {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (hu : IsLocalFrameOn I F ∞ u W) (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x))
    {x : M} (hx : x ∈ W) : OrthonormalBasis (Fin d) ℝ (V x) :=
  OrthonormalBasis.mk (hu_orth x hx) (hu.generating hx)

@[simp]
theorem bundleFrameOrthonormalBasis_apply {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (hu : IsLocalFrameOn I F ∞ u W) (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x))
    {x : M} (hx : x ∈ W) (a : Fin d) : bundleFrameOrthonormalBasis hu hu_orth hx a = u a x := by
  simp [bundleFrameOrthonormalBasis]

private theorem totalSpace_mk_basis_repr_symm_eq {d : ℕ} {W : Set M}
    {u : Fin d → (x : M) → V x} (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) {q₁ q₂ : M} (hq : q₁ = q₂)
    (hq₁ : q₁ ∈ W) (hq₂ : q₂ ∈ W) {z₁ z₂ : EuclideanSpace ℝ (Fin d)} (hz : z₁ = z₂) :
    TotalSpace.mk' F q₁ ((bundleFrameOrthonormalBasis hu hu_orth hq₁).repr.symm z₁) =
      TotalSpace.mk' F q₂ ((bundleFrameOrthonormalBasis hu hu_orth hq₂).repr.symm z₂) := by
  subst hq hz; rfl

/-- Expands a vector `z : V q` in an orthonormal local frame `u` from its frame inner products.
-/
theorem eq_sum_frame_of_inner_eq {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (hu : IsLocalFrameOn I F ∞ u W) (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x))
    {q : M} (hq : q ∈ W) (z : V q) (c : Fin d → ℝ)
    (hc : ∀ a : Fin d, ⟪u a q, z⟫_ℝ = c a) : z = ∑ a : Fin d, c a • u a q := by
  let b := bundleFrameOrthonormalBasis hu hu_orth hq
  refine (b.sum_repr z).symm.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
  congr 1
  · simp only [OrthonormalBasis.repr_apply_apply, b, bundleFrameOrthonormalBasis_apply]; exact hc a
  · exact bundleFrameOrthonormalBasis_apply hu hu_orth hq a

/-- Connection coefficient matrix entry `⟪∇_X (u b), u a⟫` of a covariant derivative in a bundle
frame `u`. -/
def bundleFrameConnCoeff {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (a b : Fin d) (q : M) (X : TangentSpace I q) : ℝ :=
  ⟪cov (u b) q X, u a q⟫_ℝ

/-- Definitional unfolding of `TauCeti.bundleFrameConnCoeff`. -/
theorem bundleFrameConnCoeff_def {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (a b : Fin d) (q : M) (X : TangentSpace I q) :
    bundleFrameConnCoeff cov u a b q X = ⟪cov (u b) q X, u a q⟫_ℝ := by rfl

/-- Connection coefficients are additive in the tangent direction. -/
theorem bundleFrameConnCoeff_add_dir {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (a b : Fin d) (q : M) (X Y : TangentSpace I q) :
    bundleFrameConnCoeff cov u a b q (X + Y) = bundleFrameConnCoeff cov u a b q X +
      bundleFrameConnCoeff cov u a b q Y := by
  simp only [bundleFrameConnCoeff_def, map_add, inner_add_left]

/-- Connection coefficients are homogeneous in the tangent direction. -/
theorem bundleFrameConnCoeff_smul_dir {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (a b : Fin d) (q : M) (c : ℝ) (X : TangentSpace I q) :
    bundleFrameConnCoeff cov u a b q (c • X) =
      c * bundleFrameConnCoeff cov u a b q X := by
  simp only [bundleFrameConnCoeff_def, map_smul, real_inner_smul_left]

@[simp]
theorem bundleFrameConnCoeff_zero_dir {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (a b : Fin d) (q : M) :
    bundleFrameConnCoeff cov u a b q 0 = 0 := by
  simp only [bundleFrameConnCoeff_def, map_zero, inner_zero_left]

/-- Connection operator on `EuclideanSpace ℝ (Fin d)` associated to a covariant derivative in a
bundle frame `u` at point `q` in direction `X`. -/
def bundleFrameConnOp {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (q : M) (X : TangentSpace I q) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ a : Fin d, ∑ b : Fin d, bundleFrameConnCoeff cov u a b q X •
    InnerProductSpace.rankOne ℝ (EuclideanSpace.basisFun (Fin d) ℝ a)
      (EuclideanSpace.basisFun (Fin d) ℝ b)

/-- Coordinate evaluation of `TauCeti.bundleFrameConnOp`. -/
theorem bundleFrameConnOp_apply_coord {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (q : M) (X : TangentSpace I q)
    (z : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    bundleFrameConnOp cov u q X z a = ∑ b : Fin d, bundleFrameConnCoeff cov u a b q X * z b := by
  classical
  rw [← EuclideanSpace.basisFun_inner (Fin d) ℝ (bundleFrameConnOp cov u q X z) a]
  simp only [bundleFrameConnOp, sum_apply, smul_apply, inner_sum, real_inner_smul_right,
    InnerProductSpace.rankOne_apply]
  simp only [EuclideanSpace.basisFun_inner,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Extensional vanishing criterion for `TauCeti.bundleFrameConnOp`. -/
theorem bundleFrameConnOp_eq_zero_of_coeffs {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (q : M) (X : TangentSpace I q)
    (h : ∀ a b : Fin d, bundleFrameConnCoeff cov u a b q X = 0) :
    bundleFrameConnOp cov u q X = 0 := by
  ext z a
  simp [bundleFrameConnOp_apply_coord, h]

/-- The bundle-frame connection operator is additive in the tangent direction. -/
theorem bundleFrameConnOp_add_dir {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (q : M) (X Y : TangentSpace I q) :
    bundleFrameConnOp cov u q (X + Y) = bundleFrameConnOp cov u q X +
      bundleFrameConnOp cov u q Y := by
  simp only [bundleFrameConnOp, bundleFrameConnCoeff_add_dir, add_smul, Finset.sum_add_distrib]

/-- The bundle-frame connection operator is homogeneous in the tangent direction. -/
theorem bundleFrameConnOp_smul_dir {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (q : M) (c : ℝ) (X : TangentSpace I q) :
    bundleFrameConnOp cov u q (c • X) = c • bundleFrameConnOp cov u q X := by
  simp only [bundleFrameConnOp, bundleFrameConnCoeff_smul_dir, mul_smul, Finset.smul_sum]

@[simp]
theorem bundleFrameConnOp_zero_dir {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (q : M) : bundleFrameConnOp cov u q 0 = 0 := by
  simp only [bundleFrameConnOp, bundleFrameConnCoeff_zero_dir, zero_smul, Finset.sum_const_zero]

/-- Expands the covariant derivative `cov (u k) q X` of a frame element in the orthonormal frame
`u`. -/
theorem cov_frame_eq_sum {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) {q : M} (hq : q ∈ W)
    (X : TangentSpace I q) (k : Fin d) :
    cov (u k) q X = ∑ b : Fin d, bundleFrameConnCoeff cov u b k q X • u b q :=
  eq_sum_frame_of_inner_eq hu hu_orth hq _ _ fun b ↦
    (real_inner_comm _ _).trans (bundleFrameConnCoeff_def cov u b k q X).symm

variable [IsManifold I ∞ M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- Skew-symmetry of the connection matrix of a metric-compatible covariant derivative in a smooth
orthonormal bundle frame. -/
theorem bundleFrameConnCoeff_add_swap {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (hW : IsOpen W)
    (hu : IsLocalFrameOn I F ∞ u W) (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x))
    (a b : Fin d) {q : M} (hq : q ∈ W) (X : TangentSpace I q) :
    bundleFrameConnCoeff cov u a b q X + bundleFrameConnCoeff cov u b a q X = 0 := by
  classical
  have hd (k : Fin d) : MDiffAt (T% (u k)) q := (hu.contMDiffAt hW hq k).mdifferentiableAt (by simp)
  have heq : (fun x ↦ ⟪u b x, u a x⟫_ℝ) =ᶠ[𝓝 q] fun _ ↦ if b = a then 1 else 0 := by
    filter_upwards [hW.mem_nhds hq] with x hx; exact orthonormal_iff_ite.mp (hu_orth x hx) b a
  have hmetric := hcov.mvfderiv_inner_eq (FiberBundle.extend E X) (hd b) (hd a)
  rw [heq.mvfderiv_eq, mvfderiv_const, zero_apply] at hmetric; dsimp only at hmetric
  rw [FiberBundle.extend_apply_self, real_inner_comm (cov (u a) q X) (u b q)] at hmetric
  rw [bundleFrameConnCoeff_def, bundleFrameConnCoeff_def]; exact hmetric.symm

/-- Skew-symmetry of the bundle-frame connection operator on `EuclideanSpace ℝ (Fin d)`. -/
theorem bundleFrameConnOp_skew {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (hW : IsOpen W)
    (hu : IsLocalFrameOn I F ∞ u W) (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x))
    {q : M} (hq : q ∈ W) (X : TangentSpace I q) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, bundleFrameConnOp cov u q X z⟫_ℝ = 0 := by
  have hinner : ⟪z, bundleFrameConnOp cov u q X z⟫_ℝ =
      ∑ a : Fin d, ∑ b : Fin d, bundleFrameConnCoeff cov u a b q X * (z a * z b) := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    simp_rw [bundleFrameConnOp_apply_coord, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hneg : (∑ a : Fin d, ∑ b : Fin d, bundleFrameConnCoeff cov u a b q X * (z a * z b)) =
      -(∑ a : Fin d, ∑ b : Fin d, bundleFrameConnCoeff cov u a b q X * (z a * z b)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    linear_combination (z a * z b) * bundleFrameConnCoeff_add_swap hcov hW hu hu_orth b a hq X
  linarith

/-- Expresses `⟪cov (u a) q X, z⟫` via skew-symmetry of `bundleFrameConnCoeff` when `z` is
expanded in the orthonormal frame `u`. -/
theorem sum_conn_skew_rem {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (hW : IsOpen W)
    (hu : IsLocalFrameOn I F ∞ u W) (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x))
    {q : M} (hq : q ∈ W) (X : TangentSpace I q) (a : Fin d) (z : V q) (c : Fin d → ℝ)
    (hz : z = ∑ l : Fin d, c l • u l q) :
    ⟪cov (u a) q X, z⟫_ℝ = -(∑ l : Fin d, bundleFrameConnCoeff cov u a l q X * c l) := by
  rw [hz, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [real_inner_smul_right]
  rw [← bundleFrameConnCoeff_def]
  linear_combination c l * bundleFrameConnCoeff_add_swap hcov hW hu hu_orth a l hq X

end FrameBasisConn

section HasRadialFrameCoverSec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]

variable (F V) [VectorBundle ℝ F V] in
private theorem finrank_fiber_eq (x : M) : Module.finrank ℝ (V x) = Module.finrank ℝ F :=
  ((trivializationAt F V x).linearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).finrank_eq

variable [FiniteDimensional ℝ F] [VectorBundle ℝ F V] in
variable (F) in
private def fiberFallbackIsometry (x₀ x₁ : M) : V x₀ ≃ₗᵢ[ℝ] V x₁ :=
  have hfd (x : M) : FiniteDimensional ℝ (V x) := ((trivializationAt F V x).linearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).symm.finiteDimensional
  let _ := hfd x₀; let _ := hfd x₁
  (stdOrthonormalBasis ℝ (V x₀)).equiv (stdOrthonormalBasis ℝ (V x₁))
    (finCongr ((finrank_fiber_eq F V x₀).trans (finrank_fiber_eq F V x₁).symm))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I F V) in
/-- Predicate asserting that the radial geodesic segment `t ↦ exp_{x₀}(t • v)` (`t ∈ [0, 1]`)
lies in `expDomain I M x₀` and is covered by a smooth orthonormal local frame of `V`. -/
def HasRadialFrameCover (x₀ : M) (v : TangentSpace I x₀) : Prop :=
  ∃ (W : Set M) (u : Fin (Module.finrank ℝ F) → (x : M) → V x),
    IsOpen W ∧ IsLocalFrameOn I F ∞ u W ∧ (∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)

/-- Definitional unfolding of `TauCeti.HasRadialFrameCover`. -/
theorem hasRadialFrameCover_def (x₀ : M) (v : TangentSpace I x₀) :
    HasRadialFrameCover I F V x₀ v ↔
      ∃ (W : Set M) (u : Fin (Module.finrank ℝ F) → (x : M) → V x),
        IsOpen W ∧ IsLocalFrameOn I F ∞ u W ∧ (∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W) := Iff.rfl

/-- A radial frame cover restricts along scaled subsegments `s • v` for `s ∈ [0, 1]`. -/
theorem HasRadialFrameCover.smul {x₀ : M} {v : TangentSpace I x₀}
    (h : HasRadialFrameCover I F V x₀ v) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasRadialFrameCover I F V x₀ (s • v) := by
  obtain ⟨W, u, hW, hu, hu_orth, hray⟩ := h
  refine ⟨W, u, hW, hu, hu_orth, fun t ht ↦ ?_⟩
  rw [← mul_smul]; exact hray (t * s) ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩

/-- Any smooth orthonormal frame containing `exp_{x₀} '' Metric.ball 0 r` provides a radial frame
cover for every `v ∈ Metric.ball 0 r` when `Metric.ball 0 r ⊆ expDomain I M x₀`. -/
theorem hasRadialFrameCover_of_subset {W : Set M}
    {u : Fin (Module.finrank ℝ F) → (x : M) → V x} (hW : IsOpen W)
    (hu : IsLocalFrameOn I F ∞ u W) (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x))
    {x₀ : M} {r : ℝ} (hr_dom : Metric.ball (0 : TangentSpace I x₀) r ⊆ expDomain I M x₀)
    (hr_sub : riemannianExp I M x₀ '' Metric.ball (0 : TangentSpace I x₀) r ⊆ W)
    {v : TangentSpace I x₀} (hv : v ∈ Metric.ball 0 r) : HasRadialFrameCover I F V x₀ v := by
  refine ⟨W, u, hW, hu, hu_orth, fun t ht ↦ ?_⟩
  have htv : t • v ∈ Metric.ball (0 : TangentSpace I x₀) r := by
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) hv
  exact ⟨hr_dom htv, hr_sub (Set.mem_image_of_mem _ htv)⟩

end HasRadialFrameCoverSec

section RiemannianMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

private theorem isOpen_radialRayDomain {W : Set M} (hW : IsOpen W) (x₀ : M)
    (v : TangentSpace I x₀) :
    IsOpen {t : ℝ | t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W} := by
  rw [isOpen_iff_mem_nhds]; intro t ht
  have hcont : Continuous fun s : ℝ ↦ s • v := continuous_id.smul continuous_const
  exact Filter.inter_mem (((isOpen_expDomain (I := I) x₀).preimage hcont).mem_nhds ht.1)
    ((ContinuousAt.comp (f := fun s : ℝ ↦ s • v) (g := riemannianExp I M x₀)
      (continuousAt_riemannianExp ht.1) (hcont.continuousAt (x := t))).preimage_mem_nhds
      (hW.mem_nhds ht.2))

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- Smoothness of the radial bundle-frame connection operator along `t ↦ exp_{x₀}(t • v)` on the
open parameter set where the ray remains in `expDomain I M x₀` and `W`. -/
theorem contDiffOn_bundleFrameConnOp_radial {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M) (v : TangentSpace I x₀) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ bundleFrameConnOp cov u (riemannianExp I M x₀ (t • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v))
      {t : ℝ | t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W} := by
  let S : Set ℝ := {t : ℝ | t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W}
  let γ : ℝ → M := fun t ↦ riemannianExp I M x₀ (t • v)
  let γ' : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v
  have hlin : ContMDiff 𝓘(ℝ) 𝓘(ℝ, TangentSpace I x₀) ∞ (fun t : ℝ ↦ t • v) :=
    (contDiff_id.smul (contDiff_const (c := v))).contMDiff
  have hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ S :=
    (contMDiffOn_riemannianExp x₀).comp hlin.contMDiffOn (fun _ ht ↦ ht.1)
  have hγ' : ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t : ℝ ↦ (TotalSpace.mk' E (γ t) (γ' t) : TangentBundle I M)) S :=
    ((contMDiffOn_riemannianExp x₀).contMDiffOn_totalSpaceMk_mfderiv_apply
      (by simp) (isOpen_expDomain x₀) v).comp hlin.contMDiffOn (fun _ ht ↦ ht.1)
  have hcovOn := CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (F := F)
    (n := (⊤ : ℕ∞)) cov hW
  have hcoeff (a b : Fin d) :
      ContDiffOn ℝ ∞ (fun t : ℝ ↦ bundleFrameConnCoeff cov u a b (γ t) (γ' t)) S := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hcov_ub : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] V y) y (cov (u b) y)) W := by
      have hub : CMDiff[W] ((⊤ : ℕ∞) + 1) (T% (u b)) := by simpa using hu.contMDiffOn b
      simpa using hcovOn.contMDiff hub
    exact ContMDiffOn.inner_bundle ((hcov_ub.comp hγ (fun _ ht ↦ ht.2)).clm_bundle_apply hγ')
      ((hu.contMDiffOn a).comp hγ (fun _ ht ↦ ht.2))
  exact ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ (hcoeff a b).smul contDiffOn_const

/-! ### 2. Explicit frame-based radial parallel transport -/

/-- Uniqueness for linear ODEs `y' t = A t (y t)` with skew-symmetric `A t` on `[0, b]` in a real
inner product space. -/
theorem eq_zero_of_hasDerivAt_skew_inner {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] {A : ℝ → P →L[ℝ] P} {y : ℝ → P} {b : ℝ}
    (hcont : ContinuousOn y (Set.Icc 0 b))
    (hskew : ∀ t ∈ Set.Ioo 0 b, ∀ x : P, ⟪x, A t x⟫_ℝ = 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt y (A t (y t)) t) (h0 : y 0 = 0) :
    ∀ t ∈ Set.Icc 0 b, y t = 0 := by
  intro t ht; by_cases ht0 : t = 0
  · rw [ht0, h0]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hφd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r ↦ ⟪y r, y r⟫_ℝ) 0 s := fun s hs ↦ by
      have hs' : s ∈ Set.Ioo 0 b := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      refine ((hderiv s hs').inner ℝ (hderiv s hs')).congr_deriv ?_
      rw [real_inner_comm (y s) (A s (y s)), hskew s hs' (y s), add_zero]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun r ↦ ⟪y r, y r⟫_ℝ) (fun _ ↦ 0) htpos
      ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).inner
        (hcont.mono (Set.Icc_subset_Icc_right ht.2))) hφd
    rw [show ⟪y 0, y 0⟫_ℝ = 0 by simp [h0], sub_zero, sub_zero] at hc
    exact inner_self_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (ne_of_gt htpos))

/-- Assembles `HasDerivAt` for a curve into `EuclideanSpace ℝ (Fin d)` from coordinatewise
derivatives. -/
theorem hasDerivAt_euclideanSpace {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : ∀ a : Fin d, HasDerivAt (fun s ↦ f s a) (f' a) t) : HasDerivAt f f' t := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      (hf a).smul_const (e a)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simpa only [e, EuclideanSpace.basisFun_inner] using (e.sum_repr' (f s)).symm)).congr_deriv
    (by simpa only [e, EuclideanSpace.basisFun_inner] using e.sum_repr' f')

/-- Algebraic cancellation identity for frame change-of-basis derivatives along a radial ray. -/
theorem sum_neg_conn_cancel {d₁ d₂ : ℕ} (C : Fin d₂ → Fin d₁ → ℝ)
    (ψ : Fin d₁ → ℝ) (M : Fin d₂ → ℝ) (D : Fin d₁ → ℝ)
    (hD : ∀ k : Fin d₁, D k = ∑ b : Fin d₂, C b k * M b) :
    (∑ b : Fin d₂, -(∑ k : Fin d₁, C b k * ψ k) * M b) + (∑ k : Fin d₁, ψ k * D k) = 0 := by
  simp_rw [hD, neg_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm, neg_add_eq_zero.mpr (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring)]

/-- Evaluating a radial ray condition at `t = 0` shows `x₀ ∈ W`. -/
theorem mem_of_radialRay_zero {W : Set M} {x₀ : M} {v : TangentSpace I x₀}
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W) : x₀ ∈ W := by
  have h0 := (hray 0 ⟨le_rfl, zero_le_one⟩).2; rwa [zero_smul, riemannianExp_zero] at h0

private def frameRadialConnExt {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W) :
    ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Classical.choose <| (contDiffOn_bundleFrameConnOp_radial cov hW hu x₀ v).neg
    |>.exists_contDiff_eventuallyEq_on_isCompact isCompact_Icc (isOpen_radialRayDomain hW x₀ v) hray

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem frameRadialConnExt_spec {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W) :
    ContDiff ℝ ∞ (frameRadialConnExt cov hW hu x₀ v hray) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, frameRadialConnExt cov hW hu x₀ v hray =ᶠ[𝓝 t]
        (fun s : ℝ ↦ -bundleFrameConnOp cov u (riemannianExp I M x₀ (s • v))
          (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v)) :=
  have hs := Classical.choose_spec <| (contDiffOn_bundleFrameConnOp_radial cov hW hu x₀ v).neg
    |>.exists_contDiff_eventuallyEq_on_isCompact isCompact_Icc (isOpen_radialRayDomain hW x₀ v) hray
  ⟨hs.1, hs.2.2.2.2⟩

/-- Dyson-series propagator on `EuclideanSpace ℝ (Fin d)` solving the radial parallel transport
equation in a smooth local bundle frame `(W, u)`. -/
def frameRadialPropagator {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (t : ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  TauCeti.dysonSeriesLeft (frameRadialConnExt cov hW hu x₀ v hray) t

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
@[simp]
theorem frameRadialPropagator_zero {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W) :
    frameRadialPropagator cov hW hu x₀ v hray 0 = 1 := TauCeti.dysonSeriesLeft_zero _

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- On `[0, 1]`, the frame radial propagator satisfies the operator ODE
`Ψ'(t) = -bundleFrameConnOp ... * Ψ(t)`. -/
theorem hasDerivAt_frameRadialPropagator {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (frameRadialPropagator cov hW hu x₀ v hray)
      (-bundleFrameConnOp cov u (riemannianExp I M x₀ (t • v))
          (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v) *
        frameRadialPropagator cov hW hu x₀ v hray t) t := by
  have hs := frameRadialConnExt_spec cov hW hu x₀ v hray
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft hs.1.continuous t
  rwa [(hs.2 t ht).eq_of_nhds] at hd

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- On `[0, 1]`, the vector trajectory `t ↦ frameRadialPropagator ... t z` solves the skew linear
ODE `y'(t) = -bundleFrameConnOp ... (y t)`. -/
theorem hasDerivAt_frameRadialPropagator_apply {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ frameRadialPropagator cov hW hu x₀ v hray s z)
      (-bundleFrameConnOp cov u (riemannianExp I M x₀ (t • v))
          (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v)
        (frameRadialPropagator cov hW hu x₀ v hray t z)) t := by
  have hs := frameRadialConnExt_spec cov hW hu x₀ v hray
  simpa only [(hs.2 t ht).eq_of_nhds, frameRadialPropagator, neg_apply] using
    TauCeti.hasDerivAt_dysonSeriesLeft_apply hs.1.continuous z t

omit [I.Boundaryless] [T2Space M] in
/-- Uniqueness along a radial ray for two solutions of the frame parallel-transport ODE. -/
theorem radialRay_ode_unique {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible) (hW : IsOpen W)
    (hu : IsLocalFrameOn I F ∞ u W) (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x))
    (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    {y z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (-bundleFrameConnOp cov u
      (riemannianExp I M x₀ (s • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v) (y s)) s)
    (hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt z (-bundleFrameConnOp cov u
      (riemannianExp I M x₀ (s • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v) (z s)) s)
    (h0 : y 0 = z 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : y t = z t :=
  sub_eq_zero.mp <| eq_zero_of_hasDerivAt_skew_inner (b := 1) (y := fun s ↦ y s - z s)
    (A := fun s ↦ -bundleFrameConnOp cov u (riemannianExp I M x₀ (s • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v))
    (fun s hs ↦ ((hy s hs).sub (hz s hs)).continuousAt.continuousWithinAt)
    (fun s hs x ↦ by
      simp only [neg_apply, inner_neg_right, neg_eq_zero]
      exact bundleFrameConnOp_skew hcov hW hu hu_orth (hray s ⟨hs.1.le, hs.2.le⟩).2 _ x)
    (fun s hs ↦ ((hy s ⟨hs.1.le, hs.2.le⟩).sub (hz s ⟨hs.1.le, hs.2.le⟩)).congr_deriv
      ((-bundleFrameConnOp cov u (riemannianExp I M x₀ (s • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v)).map_sub
          (y s) (z s)).symm) (sub_eq_zero.mpr h0) t ht

/-- On `[0, 1]`, the frame radial propagator preserves inner products on `EuclideanSpace ℝ (Fin d)`.
-/
theorem inner_frameRadialPropagator_apply {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ⟪frameRadialPropagator cov hW hu x₀ v hray t z₁,
      frameRadialPropagator cov hW hu x₀ v hray t z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  by_cases ht0 : t = 0
  · simp [ht0, one_apply_eq_self]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let Ψ := frameRadialPropagator cov hW hu x₀ v hray
    let φ : ℝ → ℝ := fun s ↦ ⟪Ψ s z₁, Ψ s z₂⟫_ℝ
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 s := fun s hs ↦ by
      let T := bundleFrameConnOp cov u (riemannianExp I M x₀ (s • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v)
      have hskew (x) : ⟪x, T x⟫_ℝ = 0 := bundleFrameConnOp_skew hcov hW hu hu_orth (hray s hs).2 _ x
      have hpol := hskew (Ψ s z₂ + Ψ s z₁)
      simp only [map_add, inner_add_left, inner_add_right, hskew] at hpol
      refine ((hasDerivAt_frameRadialPropagator_apply cov hW hu x₀ v hray z₁ hs).inner ℝ
        (hasDerivAt_frameRadialPropagator_apply cov hW hu x₀ v hray z₂ hs)).congr_deriv ?_
      simp only [inner_neg_left, inner_neg_right]; linarith [real_inner_comm (Ψ s z₂) (T (Ψ s z₁))]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) htpos
      (fun s hs ↦ (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    simpa [φ, Ψ, one_apply_eq_self] using
      sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht0))

/-- Scaling invariance of the frame radial propagator: for `s ∈ [0, 1]`, propagating along `s • v`
for time `1` equals propagating along `v` for time `s`. -/
theorem frameRadialPropagator_smul {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hray_smul : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • (s • v) ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • (s • v)) ∈ W) :
    frameRadialPropagator cov hW hu x₀ (s • v) hray_smul 1 =
      frameRadialPropagator cov hW hu x₀ v hray s := by
  ext1 z
  let y₁ := fun t ↦ frameRadialPropagator cov hW hu x₀ (s • v) hray_smul t z
  let y₂ := fun t ↦ frameRadialPropagator cov hW hu x₀ v hray (t * s) z
  have hy₂_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y₂ (-bundleFrameConnOp cov u
      (riemannianExp I M x₀ (t • (s • v)))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • (s • v)) (s • v))
      (y₂ t)) t := fun t ht ↦ by
    have hts : t * s ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.2, hs.1, hs.2]⟩
    refine ((hasDerivAt_frameRadialPropagator_apply cov hW hu x₀ v hray z hts).scomp t
      (by simpa using (hasDerivAt_id t).mul_const s)).congr_deriv ?_
    have hlin_mf : mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • (s • v))
        (s • v) = s • mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀)
        (t • (s • v)) v :=
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • (s • v))).map_smul s v
    rw [mul_smul t s v]; simp only [y₂, smul_neg, neg_inj]
    rw [hlin_mf, bundleFrameConnOp_smul_dir]; rfl
  simpa only [y₂, one_mul] using radialRay_ode_unique cov hcov hW hu hu_orth x₀ (s • v) hray_smul
    (fun t ht ↦ hasDerivAt_frameRadialPropagator_apply cov hW hu x₀ (s • v) hray_smul z ht)
    hy₂_d (by simp [y₂]) ⟨zero_le_one, le_rfl⟩

/-- Radial parallel transport along `t ↦ exp_{x₀}(t • v)` defined by conjugating the Dyson
propagator `frameRadialPropagator` with `bundleFrameOrthonormalBasis`. -/
def frameRadialParallel {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : V x₀ ≃ₗᵢ[ℝ] V (riemannianExp I M x₀ (t • v)) :=
  let P : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := (frameRadialPropagator cov hW hu x₀ v hray t).toLinearMap
      norm_map' := fun z ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        simpa only [ContinuousLinearMap.coe_coe, real_inner_self_eq_norm_sq] using
          inner_frameRadialPropagator_apply cov hcov hW hu hu_orth x₀ v hray z z ht) }
  (bundleFrameOrthonormalBasis hu hu_orth (mem_of_radialRay_zero hray)).repr.trans
    ((LinearIsometryEquiv.ofSurjective P
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := P.toLinearMap) rfl).mp
          P.injective)).trans (bundleFrameOrthonormalBasis hu hu_orth (hray t ht).2).repr.symm)

/-- Unfolds `frameRadialParallel` in terms of `frameRadialPropagator` and the local orthonormal
frame bases at `x₀` and `exp_{x₀}(t • v)`. -/
theorem frameRadialParallel_apply {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : V x₀) :
    let hx₀ : x₀ ∈ W := by
      simpa only [zero_smul, riemannianExp_zero] using (hray 0 ⟨le_rfl, zero_le_one⟩).2
    frameRadialParallel cov hcov hW hu hu_orth x₀ v hray t ht w =
      (bundleFrameOrthonormalBasis hu hu_orth (hray t ht).2).repr.symm
        (frameRadialPropagator cov hW hu x₀ v hray t
          ((bundleFrameOrthonormalBasis hu hu_orth hx₀).repr w)) := by rfl

/-- Expresses frame coordinates of `frameRadialParallel` via `frameRadialPropagator`. -/
@[simp]
theorem inner_frameRadialParallel_frame {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : V x₀) (a : Fin d) :
    let hx₀ : x₀ ∈ W := by
      simpa only [zero_smul, riemannianExp_zero] using (hray 0 ⟨le_rfl, zero_le_one⟩).2
    ⟪u a (riemannianExp I M x₀ (t • v)),
      frameRadialParallel cov hcov hW hu hu_orth x₀ v hray t ht w⟫_ℝ =
      frameRadialPropagator cov hW hu x₀ v hray t
        ((bundleFrameOrthonormalBasis hu hu_orth hx₀).repr w) a := by
  intro hx₀; rw [frameRadialParallel_apply]
  let bt := bundleFrameOrthonormalBasis hu hu_orth (hray t ht).2
  rw [← bundleFrameOrthonormalBasis_apply hu hu_orth (hray t ht).2 a, ← bt.repr_apply_apply,
    bt.repr.apply_symm_apply]

/-- At `t = 0`, `frameRadialParallel` agrees with the identity in the bundle total space. -/
theorem frameRadialParallel_zero_totalSpace {d : ℕ} {W : Set M}
    {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (w : V x₀) :
    TotalSpace.mk' F (riemannianExp I M x₀ ((0 : ℝ) • v))
      (frameRadialParallel cov hcov hW hu hu_orth x₀ v hray 0 ⟨le_rfl, zero_le_one⟩ w) =
      TotalSpace.mk' F x₀ w := by
  rw [frameRadialParallel_apply cov hcov hW hu hu_orth x₀ v hray 0 ⟨le_rfl, zero_le_one⟩ w,
    frameRadialPropagator_zero, one_apply_eq_self]
  exact (totalSpace_mk_basis_repr_symm_eq hu hu_orth (by simp)
    (hray 0 ⟨le_rfl, zero_le_one⟩).2 (mem_of_radialRay_zero hray) rfl).trans (by simp)

/-- Uniqueness criterion identifying a curve `z s` along `t ↦ exp_{x₀}(t • v)` whose frame
coordinates solve the parallel-transport ODE with `frameRadialParallel`. -/
theorem frameRadialParallel_eq_of_frame_curve {d : ℕ} {W : Set M}
    {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (z : ∀ s ∈ Set.Icc (0 : ℝ) 1, V (riemannianExp I M x₀ (s • v)))
    (y : ℝ → EuclideanSpace ℝ (Fin d))
    (hy_inner : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin d),
      y s a = ⟪u a (riemannianExp I M x₀ (s • v)), z s hs⟫_ℝ)
    (hy_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (-bundleFrameConnOp cov u
      (riemannianExp I M x₀ (s • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v) (y s)) s)
    (w₀ : V x₀) (h0 : ∀ a : Fin d, y 0 a = ⟪u a x₀, w₀⟫_ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    frameRadialParallel cov hcov hW hu hu_orth x₀ v hray t ht w₀ = z t ht := by
  let b₀ := bundleFrameOrthonormalBasis hu hu_orth (mem_of_radialRay_zero hray)
  have hy0 : y 0 = frameRadialPropagator cov hW hu x₀ v hray 0 (b₀.repr w₀) := by
    ext a; rw [h0 a, frameRadialPropagator_zero, one_apply_eq_self]
    rw [← bundleFrameOrthonormalBasis_apply hu hu_orth (mem_of_radialRay_zero hray) a]
    exact (b₀.repr_apply_apply w₀ a).symm
  have hyt := radialRay_ode_unique cov hcov hW hu hu_orth x₀ v hray hy_deriv
    (fun s hs ↦ hasDerivAt_frameRadialPropagator_apply cov hW hu x₀ v hray (b₀.repr w₀) hs)
    hy0 ht
  let bt := bundleFrameOrthonormalBasis hu hu_orth (hray t ht).2
  refine bt.toBasis.ext_elem fun a ↦ ?_
  simpa only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    bt, bundleFrameOrthonormalBasis_apply] using
    ((inner_frameRadialParallel_frame cov hcov hW hu hu_orth x₀ v hray t ht w₀ a).trans
      (congrArg (fun p ↦ p a) hyt).symm).trans (hy_inner t ht a)

/-- Computes the derivative of `s ↦ ⟪u a (exp_{x₀}(s • v)), σ (exp_{x₀}(s • v))⟫` along a radial
geodesic ray using metric compatibility of `cov`. -/
theorem hasDerivAt_inner_frame_comp {d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible) (hW : IsOpen W)
    (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    {σ : Π x, V x} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hσ : MDiffAt (T% σ) (riemannianExp I M x₀ (t • v))) (a : Fin d) :
    HasDerivAt (fun s : ℝ ↦ ⟪u a (riemannianExp I M x₀ (s • v)),
        σ (riemannianExp I M x₀ (s • v))⟫_ℝ)
      (⟪cov (u a) (riemannianExp I M x₀ (t • v))
          (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v),
          σ (riemannianExp I M x₀ (t • v))⟫_ℝ +
        ⟪u a (riemannianExp I M x₀ (t • v)),
          cov σ (riemannianExp I M x₀ (t • v))
            (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v)⟫_ℝ) t := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M x₀ (s • v)
  let γ' := mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v
  let vE : E := v
  have hlin_d : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, TangentSpace I x₀) (fun s : ℝ ↦ s • v) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight vE) :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const vE).hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v)
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v)) :=
    ((contMDiffAt_riemannianExp (hray t ht).1).mdifferentiableAt (by simp)).hasMFDerivAt
  have hγ : HasMFDerivAt 𝓘(ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight γ') := by
    have hcomp := hexp.comp t hlin_d
    have heqL : (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight vE) = (1 : ℝ →L[ℝ] ℝ).smulRight γ' := by
      apply ContinuousLinearMap.ext
      intro r
      change mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) (r • v) =
        r • mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v
      exact map_smul _ r v
    exact hcomp.congr_mfderiv heqL
  have hua := (hu.contMDiffAt hW (hray t ht).2 a).mdifferentiableAt (by simp)
  have hmetric := hcov.mvfderiv_inner_eq (FiberBundle.extend E γ') hua hσ
  dsimp only at hmetric; rw [FiberBundle.extend_apply_self] at hmetric
  exact (hasDerivAt_comp_curve (hua.inner_bundle hσ) hγ).congr_deriv hmetric

/-- Transfers a parallel-transport ODE solution `ψ` in an arbitrary frame `σ` along the radial
geodesic ray to the orthonormal-frame coordinates `y` in `u`. -/
theorem frame_linear_comb_hasDerivAt {d₁ d₂ : ℕ} {W : Set M}
    {u : Fin d₁ → (x : M) → V x} {σ : Fin d₂ → (x : M) → V x}
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible)
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (ψ : ℝ → EuclideanSpace ℝ (Fin d₂)) (C : ℝ → Fin d₂ → Fin d₂ → ℝ)
    (hψ : ∀ (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) (b : Fin d₂),
      HasDerivAt (fun r ↦ ψ r b) (-(∑ k : Fin d₂, C s b k * ψ s k)) s)
    (hσ_diff : ∀ (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) (b : Fin d₂),
      MDiffAt (T% (σ b)) (riemannianExp I M x₀ (s • v)))
    (hσ_cov : ∀ (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) (k : Fin d₂),
      cov (σ k) (riemannianExp I M x₀ (s • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v) =
        ∑ b : Fin d₂, C s b k • σ b (riemannianExp I M x₀ (s • v)))
    (y : ℝ → EuclideanSpace ℝ (Fin d₁))
    (hy_def : ∀ s a, y s a = ∑ b : Fin d₂, ψ s b *
      ⟪u a (riemannianExp I M x₀ (s • v)), σ b (riemannianExp I M x₀ (s • v))⟫_ℝ)
    (P : ∀ s ∈ Set.Icc (0 : ℝ) 1, V (riemannianExp I M x₀ (s • v)))
    (hP_sum1 : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      P s hs = ∑ l : Fin d₁, y s l • u l (riemannianExp I M x₀ (s • v)))
    (hP_sum2 : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      P s hs = ∑ b : Fin d₂, ψ s b • σ b (riemannianExp I M x₀ (s • v))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (-bundleFrameConnOp cov u
      (riemannianExp I M x₀ (s • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v) (y s)) s := fun s hs ↦ by
  let γ : ℝ → M := fun r ↦ riemannianExp I M x₀ (r • v)
  let γ' := mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v
  refine hasDerivAt_euclideanSpace fun a ↦ ((HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
    (hψ s hs b).mul (hasDerivAt_inner_frame_comp cov hcov hW hu x₀ v hray hs (hσ_diff s hs b)
      a)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [Pi.mul_apply, hy_def r a])).congr_deriv ?_
  simp only [PiLp.neg_apply, bundleFrameConnOp_apply_coord]
  have hD (k : Fin d₂) : ⟪u a (γ s), cov (σ k) (γ s) γ'⟫_ℝ =
      ∑ b : Fin d₂, C s b k * ⟪u a (γ s), σ b (γ s)⟫_ℝ := by
    rw [hσ_cov s hs k, inner_sum]; exact Finset.sum_congr rfl fun b _ ↦ real_inner_smul_right _ _ _
  have hrem : (∑ b : Fin d₂, ψ s b * ⟪cov (u a) (γ s) γ', σ b (γ s)⟫_ℝ) =
      -(∑ l : Fin d₁, bundleFrameConnCoeff cov u a l (γ s) γ' * y s l) :=
    ((by rw [hP_sum2 s hs, inner_sum]
         exact Finset.sum_congr rfl fun b _ ↦ (real_inner_smul_right _ _ _).symm :
      _ = ⟪cov (u a) (γ s) γ', P s hs⟫_ℝ).trans
      (sum_conn_skew_rem hcov hW hu hu_orth (hray s hs).2 γ' a (P s hs) (y s) (hP_sum1 s hs)))
  rw [show (∑ b : Fin d₂, (-(∑ k : Fin d₂, C s b k * ψ s k) * ⟪u a (γ s), σ b (γ s)⟫_ℝ +
        ψ s b * (⟪cov (u a) (γ s) γ', σ b (γ s)⟫_ℝ + ⟪u a (γ s), cov (σ b) (γ s) γ'⟫_ℝ))) =
      ((∑ b : Fin d₂, -(∑ k : Fin d₂, C s b k * ψ s k) * ⟪u a (γ s), σ b (γ s)⟫_ℝ) +
        ∑ k : Fin d₂, ψ s k * ⟪u a (γ s), cov (σ k) (γ s) γ'⟫_ℝ) +
        ∑ b : Fin d₂, ψ s b * ⟪cov (u a) (γ s) γ', σ b (γ s)⟫_ℝ by
      simp only [mul_add, Finset.sum_add_distrib]; ring,
    sum_neg_conn_cancel (C s) (ψ s) _ _ hD, zero_add, hrem]

/-- Frame independence of `frameRadialParallel`: two smooth orthonormal frames covering the radial
geodesic segment yield the exact same `LinearIsometryEquiv`. -/
theorem frameRadialParallel_eq_of_frames {d₁ d₂ : ℕ} {W₁ W₂ : Set M}
    {u₁ : Fin d₁ → (x : M) → V x} {u₂ : Fin d₂ → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW₁ : IsOpen W₁) (hu₁ : IsLocalFrameOn I F ∞ u₁ W₁)
    (hu₁_orth : ∀ x ∈ W₁, Orthonormal ℝ (fun a ↦ u₁ a x)) (hW₂ : IsOpen W₂)
    (hu₂ : IsLocalFrameOn I F ∞ u₂ W₂) (hu₂_orth : ∀ x ∈ W₂, Orthonormal ℝ (fun a ↦ u₂ a x))
    (x₀ : M) (v : TangentSpace I x₀)
    (hray₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W₁)
    (hray₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W₂)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    frameRadialParallel cov hcov hW₁ hu₁ hu₁_orth x₀ v hray₁ t ht =
      frameRadialParallel cov hcov hW₂ hu₂ hu₂_orth x₀ v hray₂ t ht := by
  ext w
  let b₂₀ := bundleFrameOrthonormalBasis hu₂ hu₂_orth (mem_of_radialRay_zero hray₂)
  let ψ₂ := fun s ↦ frameRadialPropagator cov hW₂ hu₂ x₀ v hray₂ s (b₂₀.repr w)
  let γ : ℝ → M := fun s ↦ riemannianExp I M x₀ (s • v)
  let G : ℝ → EuclideanSpace ℝ (Fin d₁) := fun s ↦ (WithLp.equiv 2 (Fin d₁ → ℝ)).symm
    (fun a ↦ ∑ b : Fin d₂, ψ₂ s b * ⟪u₁ a (γ s), u₂ b (γ s)⟫_ℝ)
  let P₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, V (γ s) :=
    fun s hs ↦ frameRadialParallel cov hcov hW₂ hu₂ hu₂_orth x₀ v hray₂ s hs w
  have hG_inner (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin d₁) :
      G s a = ⟪u₁ a (γ s), P₂ s hs⟫_ℝ := by
    have hP₂ := eq_sum_frame_of_inner_eq hu₂ hu₂_orth (hray₂ s hs).2 _ _
      (inner_frameRadialParallel_frame cov hcov hW₂ hu₂ hu₂_orth x₀ v hray₂ s hs w)
    change (∑ b : Fin d₂, ψ₂ s b * ⟪u₁ a (γ s), u₂ b (γ s)⟫_ℝ) = _
    dsimp only [P₂]; rw [hP₂, inner_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (real_inner_smul_right _ _ _).symm
  have hG_deriv := frame_linear_comb_hasDerivAt cov hcov hW₁ hu₁ hu₁_orth x₀ v hray₁ ψ₂
    (fun s b k ↦ bundleFrameConnCoeff cov u₂ b k (γ s)
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v))
    (fun s hs b ↦ by
      simpa only [neg_apply, PiLp.neg_apply, bundleFrameConnOp_apply_coord,
        EuclideanSpace.basisFun_inner, inner_zero_left, add_zero] using
        (hasDerivAt_const s (EuclideanSpace.basisFun (Fin d₂) ℝ b)).inner ℝ
          (hasDerivAt_frameRadialPropagator_apply cov hW₂ hu₂ x₀ v hray₂ (b₂₀.repr w) hs))
    (fun s hs b ↦ (hu₂.contMDiffAt hW₂ (hray₂ s hs).2 b).mdifferentiableAt (by simp))
    (fun s hs k ↦ cov_frame_eq_sum cov hu₂ hu₂_orth (hray₂ s hs).2 _ k) G (fun _ _ ↦ rfl) P₂
    (fun s hs ↦ eq_sum_frame_of_inner_eq hu₁ hu₁_orth (hray₁ s hs).2 _ _ fun l ↦
      (hG_inner s hs l).symm)
    (fun s hs ↦ eq_sum_frame_of_inner_eq hu₂ hu₂_orth (hray₂ s hs).2 _ _
      (inner_frameRadialParallel_frame cov hcov hW₂ hu₂ hu₂_orth x₀ v hray₂ s hs w))
  exact frameRadialParallel_eq_of_frame_curve cov hcov hW₁ hu₁ hu₁_orth x₀ v hray₁ P₂ G
    hG_inner hG_deriv w (fun a ↦ (hG_inner 0 ⟨le_rfl, zero_le_one⟩ a).trans
      (eq_of_totalSpace_mk_eq (fun q z ↦ ⟪u₁ a q, z⟫_ℝ)
        (frameRadialParallel_zero_totalSpace cov hcov hW₂ hu₂ hu₂_orth x₀ v hray₂ w))) ht

/-- Ambient covariant-derivative compatibility (forward): a `C^1` section `σ` on an open
neighborhood of the radial geodesic whose covariant derivative along the radial velocity vanishes
agrees with `frameRadialParallel` applied to `σ x₀`. -/
theorem frameRadialParallel_eq_of_cov_zero {d : ℕ} {W U : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (hU : IsOpen U) (hγU : (fun t : ℝ ↦ riemannianExp I M x₀ (t • v)) '' Set.Icc 0 1 ⊆ U)
    {σ : Π x, V x} (hσ : CMDiff[U] 1 (T% σ))
    (hcov_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, cov σ (riemannianExp I M x₀ (t • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v) = 0) :
    ∀ t : ℝ, ∀ ht : t ∈ Set.Icc (0 : ℝ) 1, σ (riemannianExp I M x₀ (t • v)) =
      frameRadialParallel cov hcov hW hu hu_orth x₀ v hray t ht (σ x₀) := by
  intro t ht; let γ : ℝ → M := fun s ↦ riemannianExp I M x₀ (s • v)
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⟪u a (γ s), σ (γ s)⟫_ℝ)
  exact (frameRadialParallel_eq_of_frame_curve cov hcov hW hu hu_orth x₀ v hray
    (fun s _ ↦ σ (γ s)) z (fun _ _ _ ↦ rfl) (fun s hs ↦ hasDerivAt_euclideanSpace fun a ↦ by
      have hd := hasDerivAt_inner_frame_comp cov hcov hW hu x₀ v hray hs
        ((hσ.contMDiffAt (hU.mem_nhds (hγU ⟨s, hs, rfl⟩))).mdifferentiableAt one_ne_zero) a
      rw [hcov_zero s hs, inner_zero_right, add_zero] at hd; refine hd.congr_deriv ?_
      rw [sum_conn_skew_rem hcov hW hu hu_orth (hray s hs).2 _ a (σ (γ s)) (z s)
        (eq_sum_frame_of_inner_eq hu hu_orth (hray s hs).2 (σ (γ s)) (z s) (fun _ ↦ rfl))]
      simp [bundleFrameConnOp_apply_coord]) (σ x₀)
    (fun a ↦ by
      change ⟪u a (riemannianExp I M x₀ ((0 : ℝ) • v)),
        σ (riemannianExp I M x₀ ((0 : ℝ) • v))⟫_ℝ = ⟪u a x₀, σ x₀⟫_ℝ
      rw [zero_smul, riemannianExp_zero]) ht).symm

/-- Ambient covariant-derivative compatibility (converse): a `C^1` section on an open neighborhood
of the radial geodesic that agrees with `frameRadialParallel ... t ht w` has vanishing covariant
derivative along the radial velocity. -/
theorem cov_eq_zero_of_frameRadialParallel {d : ℕ} {W U : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (hU : IsOpen U) (hγU : (fun t : ℝ ↦ riemannianExp I M x₀ (t • v)) '' Set.Icc 0 1 ⊆ U)
    {σ : Π x, V x} (hσ : CMDiff[U] 1 (T% σ)) (w : V x₀)
    (hpar : ∀ t : ℝ, ∀ ht : t ∈ Set.Icc (0 : ℝ) 1, σ (riemannianExp I M x₀ (t • v)) =
      frameRadialParallel cov hcov hW hu hu_orth x₀ v hray t ht w) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, cov σ (riemannianExp I M x₀ (t • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v) = 0 := by
  intro t ht
  let b₀ := bundleFrameOrthonormalBasis hu hu_orth (mem_of_radialRay_zero hray)
  let γ : ℝ → M := fun s ↦ riemannianExp I M x₀ (s • v)
  let γ' : ℝ → _ := fun s ↦ mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v
  refine (bundleFrameOrthonormalBasis hu hu_orth (hray t ht).2).toBasis.ext_elem fun a ↦ ?_
  have heq_on : Set.EqOn (fun s : ℝ ↦ ⟪u a (γ s), σ (γ s)⟫_ℝ)
      (fun s : ℝ ↦ frameRadialPropagator cov hW hu x₀ v hray s (b₀.repr w) a) (Set.Icc 0 1) :=
    fun s hs ↦ by
      change ⟪u a (γ s), σ (γ s)⟫_ℝ = _; rw [hpar s hs]
      exact inner_frameRadialParallel_frame cov hcov hW hu hu_orth x₀ v hray s hs w a
  have huniq := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
    ((hasDerivAt_inner_frame_comp cov hcov hW hu x₀ v hray ht
      ((hσ.contMDiffAt (hU.mem_nhds (hγU ⟨t, ht, rfl⟩))).mdifferentiableAt one_ne_zero)
        a).hasDerivWithinAt (s := Set.Icc 0 1))
    ((by
      simpa only [PiLp.neg_apply, EuclideanSpace.basisFun_inner, inner_zero_left, zero_add,
        add_zero] using
        (hasDerivAt_const t (EuclideanSpace.basisFun (Fin d) ℝ a)).inner ℝ
          (hasDerivAt_frameRadialPropagator_apply cov hW hu x₀ v hray (b₀.repr w) ht)
      : HasDerivAt (fun s ↦ frameRadialPropagator cov hW hu x₀ v hray s (b₀.repr w) a)
          (-bundleFrameConnOp cov u (γ t) (γ' t)
            (frameRadialPropagator cov hW hu x₀ v hray t (b₀.repr w)) a) t).hasDerivWithinAt
      |>.congr (f₁ := fun s : ℝ ↦ ⟪u a (γ s), σ (γ s)⟫_ℝ) (fun s hs ↦ heq_on hs) (heq_on ht))
  have hconn_eq : -bundleFrameConnOp cov u (γ t) (γ' t)
      (frameRadialPropagator cov hW hu x₀ v hray t (b₀.repr w)) a =
      ⟪cov (u a) (γ t) (γ' t), σ (γ t)⟫_ℝ := by
    rw [sum_conn_skew_rem hcov hW hu hu_orth (hray t ht).2 (γ' t) a (σ (γ t))
      (frameRadialPropagator cov hW hu x₀ v hray t (b₀.repr w))
      (eq_sum_frame_of_inner_eq hu hu_orth (hray t ht).2 (σ (γ t)) _ fun l ↦ by
        change ⟪u l (γ t), σ (γ t)⟫_ℝ = _; rw [hpar t ht]
        exact inner_frameRadialParallel_frame cov hcov hW hu hu_orth x₀ v hray t ht w l),
      bundleFrameConnOp_apply_coord]
  dsimp only [γ, γ'] at hconn_eq huniq
  have hzero : ⟪u a (riemannianExp I M x₀ (t • v)),
      cov σ (riemannianExp I M x₀ (t • v))
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v)⟫_ℝ = 0 := by linarith
  simpa only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    bundleFrameOrthonormalBasis_apply, map_zero, Finsupp.zero_apply] using hzero

/-! ### 3. Canonical radial parallel transport -/

/-- The zero radial vector always admits a smooth orthonormal frame cover. -/
theorem hasRadialFrameCover_zero (x₀ : M) : HasRadialFrameCover I F V x₀ 0 := by
  obtain ⟨W, hW, hx₀, u, hu, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := F) (V := V) x₀
  refine ⟨W, u, hW, hu, hu_orth, fun _ _ ↦ ?_⟩
  rw [smul_zero, riemannianExp_zero]; exact ⟨zero_mem_expDomain x₀, hx₀⟩

/-- Canonical radial parallel transport along the exponential ray from `x₀` to `exp_{x₀}(v)` for a
metric-compatible smooth connection `cov` on `(F, V)`. On `HasRadialFrameCover I F V x₀ v`, it is
computed by any smooth orthonormal frame covering the ray and is independent of the choice. -/
def radialParallelBundle (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (v : TangentSpace I x₀) :
    V x₀ ≃ₗᵢ[ℝ] V (riemannianExp I M x₀ v) := by
  classical
  exact if h : HasRadialFrameCover I F V x₀ v then
    let hu := h.choose_spec.choose_spec
    (one_smul ℝ v).symm ▸
      frameRadialParallel cov hcov hu.1 hu.2.1 hu.2.2.1 x₀ v hu.2.2.2 1 ⟨zero_le_one, le_rfl⟩
  else
    fiberFallbackIsometry F x₀ (riemannianExp I M x₀ v)

/-- Total-space agreement between `radialParallelBundle` and `frameRadialParallel` at `v`. -/
theorem totalSpace_mk_radialParallelBundle_eq_frameRadialParallel {d : ℕ} {W : Set M}
    {u : Fin d → (x : M) → V x} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (w : V x₀) :
    TotalSpace.mk' F (riemannianExp I M x₀ v) (radialParallelBundle cov hcov x₀ v w) =
      TotalSpace.mk' F (riemannianExp I M x₀ ((1 : ℝ) • v))
        (frameRadialParallel cov hcov hW hu hu_orth x₀ v hray 1 ⟨zero_le_one, le_rfl⟩ w) := by
  classical
  have hcov_has : HasRadialFrameCover I F V x₀ v := by
    have : FiniteDimensional ℝ (V x₀) := ((trivializationAt F V x₀).linearEquivAt ℝ x₀
      (FiberBundle.mem_baseSet_trivializationAt' x₀)).symm.finiteDimensional
    have hd_eq : d = Module.finrank ℝ F := by
      have hcard := Module.finrank_eq_card_basis (hu.toBasisAt (mem_of_radialRay_zero hray))
      rw [Fintype.card_fin] at hcard; exact hcard.symm.trans (finrank_fiber_eq F V x₀)
    refine ⟨W, u ∘ finCongr hd_eq.symm, hW,
      ⟨fun hx ↦ (hu.linearIndependent hx).comp _ (finCongr _).injective, fun {x} hx ↦ by
        change ⊤ ≤ Submodule.span ℝ (Set.range ((fun a ↦ u a x) ∘ finCongr hd_eq.symm))
        rw [(finCongr hd_eq.symm).surjective.range_comp]; exact hu.generating hx,
        fun i ↦ hu.contMDiffOn _⟩,
      fun x hx ↦ (hu_orth x hx).comp _ (finCongr _).injective, hray⟩
  dsimp only [radialParallelBundle]; split_ifs
  have hcast : ∀ (v₁ v₂ : TangentSpace I x₀) (hv : v₁ = v₂)
      (T : V x₀ ≃ₗᵢ[ℝ] V (riemannianExp I M x₀ v₁)),
      TotalSpace.mk' F (riemannianExp I M x₀ v₂) ((hv ▸ T) w) =
        TotalSpace.mk' F (riemannianExp I M x₀ v₁) (T w) := by
    intro v₁ v₂ hv T; subst hv; rfl
  rw [hcast ((1 : ℝ) • v) v (one_smul ℝ v) _]
  exact congrArg (TotalSpace.mk' F (riemannianExp I M x₀ ((1 : ℝ) • v)))
    (congrArg (· w) (frameRadialParallel_eq_of_frames cov hcov _ _ _ hW hu hu_orth x₀ v _ hray 1
      ⟨zero_le_one, le_rfl⟩))

/-- Agreement between `radialParallelBundle` and `frameRadialParallel` at `v` (via `HEq`) for any
smooth orthonormal frame `(W, u)` covering the radial ray `[0, 1] ↦ exp_{x₀}(t • v)`. -/
theorem radialParallelBundle_eq_frameRadialParallel {d : ℕ} {W : Set M}
    {u : Fin d → (x : M) → V x} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    (w : V x₀) :
    HEq (radialParallelBundle cov hcov x₀ v w)
      (frameRadialParallel cov hcov hW hu hu_orth x₀ v hray 1 ⟨zero_le_one, le_rfl⟩ w) :=
  (Bundle.TotalSpace.ext_iff.mp
    (totalSpace_mk_radialParallelBundle_eq_frameRadialParallel cov hcov hW hu hu_orth x₀ v hray
      w)).2

/-- Exact equality between `radialParallelBundle` at `s • v` (`s ∈ [0, 1]`) and
`frameRadialParallel ... s`. -/
theorem radialParallelBundle_smul_eq_frameRadialParallel {d : ℕ} {W : Set M}
    {u : Fin d → (x : M) → V x} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    (hu_orth : ∀ x ∈ W, Orthonormal ℝ (fun a ↦ u a x)) (x₀ : M) (v : TangentSpace I x₀)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • v) ∈ W)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (w : V x₀) :
    radialParallelBundle cov hcov x₀ (s • v) w =
      frameRadialParallel cov hcov hW hu hu_orth x₀ v hray s hs w := by
  have hray_smul : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • (s • v) ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • (s • v)) ∈ W := fun t ht ↦ by
    rw [← mul_smul]
    exact hray (t * s) ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
  have hmk := totalSpace_mk_radialParallelBundle_eq_frameRadialParallel cov hcov hW hu hu_orth
    x₀ (s • v) hray_smul w
  let b₀ := bundleFrameOrthonormalBasis hu hu_orth (mem_of_radialRay_zero hray)
  have hmk2 : TotalSpace.mk' F (riemannianExp I M x₀ ((1 : ℝ) • (s • v)))
        (frameRadialParallel cov hcov hW hu hu_orth x₀ (s • v) hray_smul 1
          ⟨zero_le_one, le_rfl⟩ w) = TotalSpace.mk' F (riemannianExp I M x₀ (s • v))
        (frameRadialParallel cov hcov hW hu hu_orth x₀ v hray s hs w) := by
    rw [frameRadialParallel_apply cov hcov hW hu hu_orth x₀ (s • v) hray_smul 1
        ⟨zero_le_one, le_rfl⟩ w, frameRadialParallel_apply cov hcov hW hu hu_orth x₀ v hray s hs w]
    exact totalSpace_mk_basis_repr_symm_eq hu hu_orth (by rw [one_smul])
      (hray_smul 1 ⟨zero_le_one, le_rfl⟩).2 (hray s hs).2 (congrArg (· (b₀.repr w))
        (frameRadialPropagator_smul cov hcov hW hu hu_orth x₀ v hray hs hray_smul))
  exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp (hmk.trans hmk2)).2

/-- At `v = 0`, `radialParallelBundle` acts as the identity in the total space. -/
@[simp]
theorem radialParallelBundle_zero_totalSpace (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (w : V x₀) :
    TotalSpace.mk' F (riemannianExp I M x₀ 0) (radialParallelBundle cov hcov x₀ 0 w) =
      TotalSpace.mk' F x₀ w := by
  obtain ⟨W, u, hW, hu, hu_orth, hray⟩ := hasRadialFrameCover_zero (I := I) (F := F) (V := V) x₀
  conv_lhs => rw [← zero_smul ℝ (0 : TangentSpace I x₀)]
  rw [radialParallelBundle_smul_eq_frameRadialParallel cov hcov hW hu hu_orth x₀ 0 hray
    ⟨le_rfl, zero_le_one⟩ w]
  exact frameRadialParallel_zero_totalSpace cov hcov hW hu hu_orth x₀ 0 hray w

/-- At `v = 0`, `radialParallelBundle` is heterogeneously equal to `w`. -/
theorem heq_radialParallelBundle_zero (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (w : V x₀) :
    HEq (radialParallelBundle cov hcov x₀ 0 w) w :=
  (Bundle.TotalSpace.ext_iff.mp (radialParallelBundle_zero_totalSpace cov hcov x₀ w)).2

/-- Ambient covariant-derivative compatibility for `radialParallelBundle` (forward). -/
theorem radialParallelBundle_eq_of_cov_zero (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (v : TangentSpace I x₀)
    (hcover : HasRadialFrameCover I F V x₀ v) {U : Set M} (hU : IsOpen U)
    (hγU : (fun t : ℝ ↦ riemannianExp I M x₀ (t • v)) '' Set.Icc 0 1 ⊆ U)
    {σ : Π x, V x} (hσ : CMDiff[U] 1 (T% σ))
    (hcov_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, cov σ (riemannianExp I M x₀ (t • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      σ (riemannianExp I M x₀ (t • v)) = radialParallelBundle cov hcov x₀ (t • v) (σ x₀) := by
  obtain ⟨W, u, hW, hu, hu_orth, hray⟩ := hcover; intro t ht
  rw [radialParallelBundle_smul_eq_frameRadialParallel cov hcov hW hu hu_orth x₀ v hray ht]
  exact frameRadialParallel_eq_of_cov_zero cov hcov hW hu hu_orth x₀ v hray hU hγU hσ hcov_zero t ht

/-- Ambient covariant-derivative compatibility for `radialParallelBundle` (converse). -/
theorem cov_eq_zero_of_radialParallelBundle (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (v : TangentSpace I x₀)
    (hcover : HasRadialFrameCover I F V x₀ v) {U : Set M} (hU : IsOpen U)
    (hγU : (fun t : ℝ ↦ riemannianExp I M x₀ (t • v)) '' Set.Icc 0 1 ⊆ U)
    {σ : Π x, V x} (hσ : CMDiff[U] 1 (T% σ)) (w : V x₀)
    (hpar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      σ (riemannianExp I M x₀ (t • v)) = radialParallelBundle cov hcov x₀ (t • v) w) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, cov σ (riemannianExp I M x₀ (t • v))
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (t • v) v) = 0 := by
  obtain ⟨W, u, hW, hu, hu_orth, hray⟩ := hcover
  refine cov_eq_zero_of_frameRadialParallel cov hcov hW hu hu_orth x₀ v hray hU hγU hσ w
    fun t ht ↦ ?_
  rw [← radialParallelBundle_smul_eq_frameRadialParallel cov hcov hW hu hu_orth x₀ v hray ht w]
  exact hpar t ht

end RiemannianMain

end TauCeti

end
