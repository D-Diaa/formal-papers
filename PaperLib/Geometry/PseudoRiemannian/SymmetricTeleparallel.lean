/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection
public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity

import PaperLib.Geometry.Manifold.StatisticalManifold.DifferenceTensor
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Symmetric Teleparallel Connections, Non-Metricity, and the STGR Boundary Identity

Symmetric teleparallel geometry on smooth pseudo-Riemannian manifolds `(M, g)`: torsion-free flat
connections, the non-metricity tensor `Q = ∇g` and its metric traces, disformation and Levi-Civita
splitting `∇ = ∇^{LC} + L`, the superpotential `P`, non-metricity scalar `Q`, boundary term
`B = R^{LC} - Q`, the STGR identity `R^{LC} - R^∇ = Q - div(ξ)`, boundary integral vanishing, and
Levi-Civita and 4D Minkowski witnesses.

## Main declarations

- `IsSymmetricTeleparallel` (`_def`, `_iff`, `.torsion_eq_zero`, `.curvatureTensor_eq_zero`,
  `.ricciTensor_eq_zero`, `.scalarCurvature_eq_zero`).
- `nonmetricityTensor`, `nonmetricityTrace`, `nonmetricityCrossTrace` (basis, symmetry, and
  Levi-Civita vanishing lemmas).
- `disformationOneForm`, `two_mul_apply_disformationOneForm`, `apply_disformationOneForm`,
  `disformationOneForm_comm`, `covariantDerivative_sub_leviCivita_eq_disformationOneForm`,
  `addOneForm_disformationOneForm_eq_of_torsion_eq_zero`, and curvature/Ricci/scalar coincidence.
- `superpotentialTensor`, `fullContract3`, `nonmetricityScalar`,
  `nonmetricityScalar_eq_quadratic`, `boundaryTerm`, `stgrBoundaryVec`.
- `exists_contMDiff_eventuallyEq_dualLocalFrame`, `contMDiff_nonmetricityTensor_apply`,
  `contMDiff_stgrBoundaryVec`,
  `scalarCurvature_leviCivita_sub_scalarCurvature_eq_nonmetricityScalar_sub_divVec`,
  `boundaryTerm_eq_neg_divVec`, `integral_boundaryTerm_eq_zero_of_compactSupport`
  (`integral_boundaryTerm_eq_zero_of_compactSpace`).
- `nonmetricity_leviCivita_witness`, `exists_nonmetric_symmetricTeleparallel_witness`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti.Manifold
open VectorField
open scoped ContDiff Manifold Matrix Topology TauCeti.Manifold.ContMDiffNondegenerateMetric

noncomputable section

namespace PseudoRiemannian

section AlgebraicDualHelpers
private lemma dualBasis_eq_pseudoOrthonormal {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Finite ι] [DecidableEq ι] (B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate)
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, B (b i) (b j) = if i = j then ε i else 0) :
    (B.dualBasis hnd b : ι → V) = fun i ↦ ε i • b i := by
  refine (LinearMap.BilinForm.dualBasis_eq_iff hnd b (fun i ↦ ε i • b i)).2 fun i j ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb i j]
  split_ifs <;> simp_all [← sq, eq_comm]

private lemma dualBasis_eq_iff_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (y : M)
    (F D : Fin (Module.finrank ℝ E) → TangentSpace I y)
    (hFD : ∀ i j, g y (D i) (F j) = if i = j then 1 else 0) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y)), (⇑b = F) ∧
      (((g y).toBilinForm.dualBasis (g.nondegenerate y) b :
        Fin (Module.finrank ℝ E) → TangentSpace I y) = D) := by
  have hli : LinearIndependent ℝ F := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    have hp := congrArg (g y (D i)) hc; rw [map_sum, map_zero] at hp; simpa [hFD] using hp
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I y) :=
    (Fintype.card_fin _).trans (tangentSpaceCastModel I y).toLinearEquiv.finrank_eq
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' F hli hcard,
    coe_basisOfLinearIndependentOfCardEqFinrank' F hli hcard,
    (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate y) _ D).2 fun i j ↦ ?_⟩
  simpa [ContinuousLinearMap.toBilinForm_apply, coe_basisOfLinearIndependentOfCardEqFinrank',
    eq_comm] using hFD i j

private lemma sum_dualBasis_flip {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (b : Module.Basis ι ℝ V) (f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ i, f (b i) (B.dualBasis hnd b i) = ∑ i, f (B.dualBasis hnd b i) (b i) := by
  simpa only [LinearMap.BilinForm.dualBasis_dualBasis hnd hB b] using
    LinearMap.sum_apply_dualBasis_eq f hnd b (B.dualBasis hnd b)

private lemma sum_dualBasis_mul {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (b : Module.Basis ι ℝ V) (f g : V →ₗ[ℝ] ℝ) :
    ∑ i, f (b i) * g (B.dualBasis hnd b i) = ∑ i, f (B.dualBasis hnd b i) * g (b i) :=
  sum_dualBasis_flip hB hnd b <| LinearMap.mk₂ ℝ (fun u v ↦ f u * g v)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring)

private lemma sum_dualBasis_eq_mul {V : Type*} [AddCommGroup V] [Module ℝ V] {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {B : LinearMap.BilinForm ℝ V}
    (hnd : B.Nondegenerate) (b : Module.Basis ι ℝ V) (c : Module.Basis ι' ℝ V) (f g : V →ₗ[ℝ] ℝ) :
    ∑ i, f (B.dualBasis hnd b i) * g (b i) = ∑ j, f (B.dualBasis hnd c j) * g (c j) :=
  LinearMap.sum_apply_dualBasis_eq (LinearMap.mk₂ ℝ (fun u v ↦ f v * g u)
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp; ring)) hnd b c

private def clm3Slot1 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : V →ₗ[ℝ] ℝ :=
  LinearMap.mk ⟨fun u ↦ T u v w, fun _ _ ↦ by simp⟩ (fun _ _ ↦ by simp)

private def clm3Slot2 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (u w : V) : V →ₗ[ℝ] ℝ :=
  LinearMap.mk ⟨fun v ↦ T u v w, fun _ _ ↦ by simp⟩ (fun _ _ ↦ by simp)

private def clm3Slot3 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (u v : V) : V →ₗ[ℝ] ℝ :=
  LinearMap.mk ⟨fun w ↦ T u v w, fun _ _ ↦ by simp⟩ (fun _ _ ↦ by simp)

private lemma triple_flip₁ {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (b : Module.Basis ι ℝ V) (f g : ι → ι → V →ₗ[ℝ] ℝ) :
    ∑ i, ∑ j, ∑ k, f j k (b i) * g j k (B.dualBasis hnd b i) =
      ∑ i, ∑ j, ∑ k, f j k (B.dualBasis hnd b i) * g j k (b i) :=
  Finset.sum_comm.trans <| (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans <|
    (Finset.sum_congr rfl fun k _ ↦ sum_dualBasis_mul hB hnd b (f j k) (g j k)).trans
      Finset.sum_comm).trans Finset.sum_comm

private lemma triple_flip₂ {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (b : Module.Basis ι ℝ V) (f g : ι → ι → V →ₗ[ℝ] ℝ) :
    ∑ i, ∑ j, ∑ k, f i k (b j) * g i k (B.dualBasis hnd b j) =
      ∑ i, ∑ j, ∑ k, f i k (B.dualBasis hnd b j) * g i k (b j) :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans <|
    (Finset.sum_congr rfl fun k _ ↦ sum_dualBasis_mul hB hnd b (f i k) (g i k)).trans
      Finset.sum_comm
end AlgebraicDualHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Symmetric Teleparallel Connections -/

section SymmetricTeleparallelPred
variable [T2Space M]
/-- A smooth connection `cov` on `TM` is **symmetric teleparallel** when it is torsion-free and
flat everywhere (`cov.torsion = 0` and `∀ x, cov.curvatureTensor x = 0`). -/
def IsSymmetricTeleparallel (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] : Prop :=
  cov.torsion = 0 ∧ ∀ x : M, cov.curvatureTensor x = 0

/-- Unfolding lemma for `PseudoRiemannian.IsSymmetricTeleparallel`. -/
theorem isSymmetricTeleparallel_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    IsSymmetricTeleparallel cov ↔ cov.torsion = 0 ∧ ∀ x : M, cov.curvatureTensor x = 0 := Iff.rfl

/-- Simp characterization of `PseudoRiemannian.IsSymmetricTeleparallel`. -/
@[simp, grind =] theorem isSymmetricTeleparallel_iff
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    IsSymmetricTeleparallel cov ↔ cov.torsion = 0 ∧ ∀ x : M, cov.curvatureTensor x = 0 := Iff.rfl

/-- A symmetric teleparallel connection is torsion-free. -/
theorem IsSymmetricTeleparallel.torsion_eq_zero
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsSymmetricTeleparallel cov) : cov.torsion = 0 :=
  h.1

/-- A symmetric teleparallel connection has vanishing pointwise curvature tensor everywhere. -/
theorem IsSymmetricTeleparallel.curvatureTensor_eq_zero
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsSymmetricTeleparallel cov) (x : M) :
    cov.curvatureTensor x = 0 := h.2 x

/-- A symmetric teleparallel connection has vanishing Ricci tensor everywhere. -/
theorem IsSymmetricTeleparallel.ricciTensor_eq_zero
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsSymmetricTeleparallel cov) (x : M) :
    cov.ricciTensor x = 0 :=
  cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x (h.curvatureTensor_eq_zero x)

/-- A symmetric teleparallel connection has vanishing scalar curvature for every metric `g`. -/
theorem IsSymmetricTeleparallel.scalarCurvature_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsSymmetricTeleparallel cov) (x : M) :
    g.scalarCurvature cov x = 0 :=
  g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov x (h.curvatureTensor_eq_zero x)
end SymmetricTeleparallelPred

/-! ### 2. Non-Metricity Tensor and Traces -/

section Nonmetricity
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
section GeneralNonmetricity
variable (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
/-- The **non-metricity tensor** `Q_x(u, v, w) = (∇_u g)_x(v, w)` of a connection `cov` on `TM`
with respect to a smooth nondegenerate metric `g`. -/
def nonmetricityTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := g.cubicForm cov x

/-- Definitional characterization of `PseudoRiemannian.nonmetricityTensor`. -/
theorem nonmetricityTensor_def (x : M) :
    nonmetricityTensor g cov x = g.cubicForm cov x := by rw [nonmetricityTensor]

/-- Pointwise evaluation `Q_x(u, v, w) = (∇_u g)_x(v, w)` of `nonmetricityTensor`. -/
@[simp, grind =] theorem nonmetricityTensor_apply (x : M) (u v w : TangentSpace I x) :
    nonmetricityTensor g cov x u v w = cov.derivBilinearTensor g x v w u :=
  g.cubicForm_apply cov x u v w

/-- The non-metricity tensor agrees identically with `g.cubicForm cov`. -/
theorem nonmetricityTensor_eq_cubicForm (x : M) :
    nonmetricityTensor g cov x = g.cubicForm cov x := nonmetricityTensor_def g cov x

/-- Symmetry of `nonmetricityTensor` in its last two slots: `Q_x(u, v, w) = Q_x(u, w, v)`. -/
theorem nonmetricityTensor_comm_snd_thd (x : M) (u v w : TangentSpace I x) :
    nonmetricityTensor g cov x u v w = nonmetricityTensor g cov x u w v :=
  g.cubicForm_swap_second_third cov x u v w

/-- A connection is compatible with `g` iff its non-metricity tensor vanishes everywhere. -/
theorem nonmetricityTensor_eq_zero_iff_isMetricCompatible :
    (∀ x : M, nonmetricityTensor g cov x = 0) ↔ g.IsMetricCompatible cov := by
  rw [g.isMetricCompatible_iff_derivBilinearTensor_eq_zero]
  exact ⟨fun h x ↦ by ext v w u; simpa using congr($(h x) u v w),
    fun h x ↦ by ext u v w; simp [h x]⟩
end GeneralNonmetricity

/-- The non-metricity tensor of the Levi-Civita connection vanishes identically. -/
@[simp] theorem nonmetricityTensor_leviCivita_eq_zero (x : M) :
    nonmetricityTensor g g.leviCivitaConnection x = 0 :=
  (nonmetricityTensor_eq_zero_iff_isMetricCompatible g g.leviCivitaConnection).2
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible x

section Traces
variable (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
/-- The **first non-metricity trace** `Q_λ = Q_λ{}^μ{}_μ = tr_g((v, w) ↦ Q_x(u, v, w))`. -/
def nonmetricityTrace (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u := (g x).toBilinForm.metricTrace (g.nondegenerate x)
    (nonmetricityTensor g cov x u).toBilinForm
  map_add' u₁ u₂ := by rw [show (nonmetricityTensor g cov x (u₁ + u₂)).toBilinForm =
    (nonmetricityTensor g cov x u₁).toBilinForm + (nonmetricityTensor g cov x u₂).toBilinForm
      from by ext; simp, LinearMap.BilinForm.metricTrace_add]
  map_smul' c u := by rw [show (nonmetricityTensor g cov x (c • u)).toBilinForm =
    c • (nonmetricityTensor g cov x u).toBilinForm from by ext; simp,
    LinearMap.BilinForm.metricTrace_smul]; rfl

/-- Definitional evaluation of `PseudoRiemannian.nonmetricityTrace`. -/
theorem nonmetricityTrace_def (x : M) (u : TangentSpace I x) :
    nonmetricityTrace g cov x u = (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (nonmetricityTensor g cov x u).toBilinForm := by rw [nonmetricityTrace]; rfl

/-- Dual-basis formula for `nonmetricityTrace`: `Q_u = ∑ i, Q(u, d_i, b_i)`. -/
theorem nonmetricityTrace_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    nonmetricityTrace g cov x u = ∑ i, nonmetricityTensor g cov x u
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) :=
  (nonmetricityTrace_def g cov x u).trans <|
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b

/-- Symmetric dual-basis formula for `nonmetricityTrace`: `Q_u = ∑ i, Q(u, b_i, d_i)`. -/
theorem nonmetricityTrace_eq_sum_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    nonmetricityTrace g cov x u = ∑ i, nonmetricityTensor g cov x u
      (b i) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) :=
  (nonmetricityTrace_def g cov x u).trans <|
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b

/-- Pseudo-orthonormal basis formula for `nonmetricityTrace`: `Q_u = ∑ i, ε_i * Q(u,b_i,b_i)`. -/
theorem nonmetricityTrace_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) (u : TangentSpace I x) :
    nonmetricityTrace g cov x u = ∑ i, ε i * nonmetricityTensor g cov x u (b i) (b i) :=
  (nonmetricityTrace_def g cov x u).trans <|
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)

private def nonmetricityCrossSlice (x : M) (z : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ nonmetricityTensor g cov x u v z)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The **cross non-metricity trace** `\bar Q_μ = Q^λ{}_{λμ} = tr_g((u,v) ↦ Q(u,v,z))`. -/
def nonmetricityCrossTrace (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun z := (g x).toBilinForm.metricTrace (g.nondegenerate x) (nonmetricityCrossSlice g cov x z)
  map_add' z₁ z₂ := by rw [show nonmetricityCrossSlice g cov x (z₁ + z₂) =
    nonmetricityCrossSlice g cov x z₁ + nonmetricityCrossSlice g cov x z₂ from by
      ext; simp [nonmetricityCrossSlice], LinearMap.BilinForm.metricTrace_add]
  map_smul' c z := by rw [show nonmetricityCrossSlice g cov x (c • z) =
    c • nonmetricityCrossSlice g cov x z from by ext; simp [nonmetricityCrossSlice],
    LinearMap.BilinForm.metricTrace_smul]; rfl

/-- Definitional evaluation of `PseudoRiemannian.nonmetricityCrossTrace`. -/
theorem nonmetricityCrossTrace_def (x : M) (z : TangentSpace I x) :
    nonmetricityCrossTrace g cov x z = (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (LinearMap.mk₂ ℝ (fun u v ↦ nonmetricityTensor g cov x u v z) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by
  rw [nonmetricityCrossTrace]; rfl

/-- Dual-basis formula for `nonmetricityCrossTrace`: `\bar Q_z = ∑ i, Q(d_i, b_i, z)`. -/
theorem nonmetricityCrossTrace_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (z : TangentSpace I x) :
    nonmetricityCrossTrace g cov x z = ∑ i, nonmetricityTensor g cov x
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) z :=
  (nonmetricityCrossTrace_def g cov x z).trans <|
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b

/-- Symmetric dual-basis formula for `nonmetricityCrossTrace`. -/
theorem nonmetricityCrossTrace_eq_sum_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (z : TangentSpace I x) :
    nonmetricityCrossTrace g cov x z = ∑ i, nonmetricityTensor g cov x
      (b i) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) z :=
  (nonmetricityCrossTrace_def g cov x z).trans <|
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b

/-- Pseudo-orthonormal basis formula for `nonmetricityCrossTrace`. -/
theorem nonmetricityCrossTrace_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    nonmetricityCrossTrace g cov x z = ∑ i, ε i * nonmetricityTensor g cov x (b i) (b i) z :=
  (nonmetricityCrossTrace_def g cov x z).trans <|
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)
end Traces

/-- The first non-metricity trace of the Levi-Civita connection vanishes identically. -/
@[simp] theorem nonmetricityTrace_leviCivita_eq_zero (x : M) :
    nonmetricityTrace g g.leviCivitaConnection x = 0 := by
  ext u; rw [nonmetricityTrace_eq_sum_dualBasis g _ x (Module.finBasis ℝ _)]; simp

/-- The cross non-metricity trace of the Levi-Civita connection vanishes identically. -/
@[simp] theorem nonmetricityCrossTrace_leviCivita_eq_zero (x : M) :
    nonmetricityCrossTrace g g.leviCivitaConnection x = 0 := by
  ext z; rw [nonmetricityCrossTrace_eq_sum_dualBasis g _ x (Module.finBasis ℝ _)]; simp
end Nonmetricity

/-! ### 3. Disformation One-Form and Levi-Civita Splitting -/

section Disformation
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
section GeneralDisformation
variable (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
private def disformationCovector (x : M) (u v : TangentSpace I x) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <| LinearMap.mk ⟨fun w ↦ (1 / 2 : ℝ) *
    (nonmetricityTensor g cov x w u v - nonmetricityTensor g cov x u v w -
      nonmetricityTensor g cov x v u w), fun _ _ ↦ by simp; ring⟩ (fun _ _ ↦ by simp; ring)

/-- The **disformation one-form** `L_x : T_x M →L[ℝ] T_x M →L[ℝ] T_x M`, uniquely characterized
by `2 g_x(L_x(u, v), w) = Q_x(w, u, v) - Q_x(u, v, w) - Q_x(v, u, w)`. -/
def disformationOneForm (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ g.sharp x (disformationCovector g cov x u v).toLinearMap)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp [disformationCovector]; ring)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp [disformationCovector]; ring)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp [disformationCovector]; ring)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp [disformationCovector]; ring)

/-- Definitional evaluation of `PseudoRiemannian.disformationOneForm` via `g.sharp`. -/
theorem disformationOneForm_def (x : M) (u v : TangentSpace I x) :
    disformationOneForm g cov x u v = g.sharp x (LinearMap.mk ⟨fun w ↦ (1 / 2 : ℝ) *
      (nonmetricityTensor g cov x w u v - nonmetricityTensor g cov x u v w -
        nonmetricityTensor g cov x v u w), fun _ _ ↦ by simp; ring⟩
      (fun _ _ ↦ by simp; ring)) := by rw [disformationOneForm]; rfl

/-- Doubled metric pairing: `2 * g_x(L_x(u, v), w) = Q(w,u,v) - Q(u,v,w) - Q(v,u,w)`. -/
theorem two_mul_apply_disformationOneForm (x : M) (u v w : TangentSpace I x) :
    2 * g x (disformationOneForm g cov x u v) w = nonmetricityTensor g cov x w u v -
      nonmetricityTensor g cov x u v w - nonmetricityTensor g cov x v u w := by
  rw [disformationOneForm_def, g.apply_sharp_apply]; simp

/-- Left metric pairing: `g_x(L_x(u, v), w) = (1/2)*(Q(w,u,v) - Q(u,v,w) - Q(v,u,w))`. -/
@[simp, grind =] theorem apply_disformationOneForm (x : M) (u v w : TangentSpace I x) :
    g x (disformationOneForm g cov x u v) w = (1 / 2 : ℝ) * (nonmetricityTensor g cov x w u v -
      nonmetricityTensor g cov x u v w - nonmetricityTensor g cov x v u w) := by
  linarith [two_mul_apply_disformationOneForm g cov x u v w]

/-- Right-slot metric pairing of `disformationOneForm`. -/
@[simp, grind =] theorem apply_apply_disformationOneForm (x : M) (w u v : TangentSpace I x) :
    g x w (disformationOneForm g cov x u v) = (1 / 2 : ℝ) * (nonmetricityTensor g cov x w u v -
      nonmetricityTensor g cov x u v w - nonmetricityTensor g cov x v u w) := by
  rw [g.apply_comm, apply_disformationOneForm]

/-- Symmetry of the disformation one-form in its two arguments (`L_x(u, v) = L_x(v, u)`). -/
theorem disformationOneForm_comm (x : M) (u v : TangentSpace I x) :
    disformationOneForm g cov x u v = disformationOneForm g cov x v u := by
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ ?_)
  change g x (disformationOneForm g cov x u v - disformationOneForm g cov x v u) w = 0
  rw [map_sub, sub_apply, apply_disformationOneForm, apply_disformationOneForm,
    nonmetricityTensor_comm_snd_thd g cov x w u v]; ring
end GeneralDisformation

/-- The disformation one-form of the Levi-Civita connection vanishes identically. -/
@[simp] theorem disformationOneForm_leviCivita_eq_zero (x : M) :
    disformationOneForm g g.leviCivitaConnection x = 0 := by
  ext u v; refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x (disformationOneForm g g.leviCivitaConnection x u v) w = 0; simp

private lemma derivBilinearTensor_addOneForm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) (y z v : TangentSpace I x) : (cov.addOneForm A).derivBilinearTensor g x y z v =
      cov.derivBilinearTensor g x y z v - g x (A x y v) z - g x y (A x z v) := by
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun w ↦ g w (σ w) (τ w)) x := fun _ _ ↦ g.mdifferentiableAt_apply
  rw [(cov.addOneForm A).derivBilinearTensor_apply_eq_extend hb,
    cov.derivBilinearTensor_apply_eq_extend hb]
  simp only [CovariantDerivative.addOneForm_apply, add_apply, extend_apply_self, map_add]; ring

/-- **Levi-Civita splitting**: for any torsion-free connection `cov` and section `σ`
differentiable at `x`, `cov σ x v - g.leviCivitaConnection σ x v = L_x(σ x, v)`. -/
theorem covariantDerivative_sub_leviCivita_eq_disformationOneForm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (ht : cov.torsion = 0)
    {σ : Π y : M, TangentSpace I y} {x : M} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov σ x v - g.leviCivitaConnection σ x v = disformationOneForm g cov x (σ x) v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let L := disformationOneForm g cov; let covLC := cov.addOneForm (-L)
  have htLC : covLC.torsion = 0 := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
    ((PaperLib.Manifold.isTorsionFree_addOneForm_iff
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr ht) (-L)).mpr
        fun y a b ↦ by simp [L, disformationOneForm_comm g cov y a b])
  have hmcLC : g.IsMetricCompatible covLC := by
    rw [g.isMetricCompatible_iff_derivBilinearTensor_eq_zero]; intro y; ext a b u
    rw [derivBilinearTensor_addOneForm]
    simp only [L, Pi.neg_apply, neg_apply, map_neg, apply_disformationOneForm,
      apply_apply_disformationOneForm, ← nonmetricityTensor_apply, zero_apply]
    rw [nonmetricityTensor_comm_snd_thd g cov y b a u, nonmetricityTensor_comm_snd_thd g cov y a
      b u, nonmetricityTensor_comm_snd_thd g cov y u a b]; ring
  rw [g.isLeviCivitaConnection_leviCivitaConnection.uniqueness ⟨hmcLC, htLC⟩ hσ v]
  change cov σ x v - (cov σ x v + (-L x) (σ x) v) = L x (σ x) v; simp

/-- **Reconstruction of a torsion-free connection from Levi-Civita plus disformation**:
`(g.leviCivitaConnection.addOneForm (disformationOneForm g cov)) σ x v = cov σ x v`. -/
theorem addOneForm_disformationOneForm_eq_of_torsion_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (ht : cov.torsion = 0)
    {σ : Π y : M, TangentSpace I y} {x : M} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)) σ x v = cov σ x v := by
  rw [CovariantDerivative.addOneForm_apply, add_apply,
    ← covariantDerivative_sub_leviCivita_eq_disformationOneForm g cov ht hσ v]; abel

omit [FiniteDimensional ℝ E] in
private lemma contMDiff_metric_apply {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U))
    (hV : CMDiff ∞ (T% V)) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (U y) (V y)) := fun y ↦ by
  simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hU y) (hV y))).2

/-- The non-metricity tensor of a `C^∞` connection maps `C^∞` vector fields to a `C^∞` scalar. -/
theorem contMDiff_nonmetricityTensor_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {U V W : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ nonmetricityTensor g cov y (U y) (V y) (W y)) := by
  have hderiv : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I (fun z ↦ g z (V z) (W z)) y (U y)) :=
    contMDiffOn_univ.mp <| (contMDiff_metric_apply g hV hW).contMDiffOn.contMDiffOn_mvfderiv_apply
      isOpen_univ hU.contMDiffOn (by simp)
  refine ((hderiv.sub (contMDiff_metric_apply g (cov.contMDiff_apply hU (by simpa using hV)) hW
    )).sub (contMDiff_metric_apply g hV (cov.contMDiff_apply hU (by simpa using hW)))).congr
      fun y ↦ ?_
  rw [nonmetricityTensor_apply, cov.derivBilinearTensor_apply
    (fun _ _ ↦ g.mdifferentiableAt_apply) ((hV y).mdifferentiableAt (by simp))
    ((hW y).mdifferentiableAt (by simp)) (U y)]

/-- Coincidence of the curvature operator of a torsion-free `C^∞` connection `cov` and that of
`g.leviCivitaConnection.addOneForm (disformationOneForm g cov)` on `C^∞` vector fields. -/
theorem curvatureOperator_eq_addOneForm_disformationOneForm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0)
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) : cov.curvatureOperator X Y Z x =
      (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)).curvatureOperator
        X Y Z x := by
  let cov' := g.leviCivitaConnection.addOneForm (disformationOneForm g cov)
  have ha (W : Π y : M, TangentSpace I y) (y : M) (hW : CMDiff ∞ (T% W)) v :
      cov' W y v = cov W y v :=
    addOneForm_disformationOneForm_eq_of_torsion_eq_zero g cov ht
      ((hW y).mdifferentiableAt (by simp)) v
  change cov.curvatureOperator X Y Z x = cov'.curvatureOperator X Y Z x
  rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    show (fun y ↦ cov' Z y (Y y)) = fun y ↦ cov Z y (Y y) from funext fun y ↦ ha Z y hZ _,
    show (fun y ↦ cov' Z y (X y)) = fun y ↦ cov Z y (X y) from funext fun y ↦ ha Z y hZ _,
    ha _ x (cov.contMDiff_apply hY hZ) (X x), ha _ x (cov.contMDiff_apply hX hZ) (Y x),
    ha Z x hZ (mlieBracket I X Y x)]

section HausdorffCurvature
variable [T2Space M]
private lemma contMDiff_sharp_of_apply (α : Π y : M, TangentSpace I y →L[ℝ] ℝ)
    (hα : ∀ U : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% U) → ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ α y (U y))) :
    CMDiff ∞ (T% (fun y ↦ g.sharp y (α y).toLinearMap)) := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) :=
    (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := ℝ) (W := Bundle.Trivial M ℝ) α).2 fun U hU y ↦ contMDiffAt_totalSpace_iff.2
      ⟨contMDiffAt_id, by simpa [Bundle.Trivial.eq_trivialization] using hα U hU y⟩
  exact (g.contMDiff_sharp le_rfl hΦ).congr fun _ ↦ rfl

variable (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The disformation one-form of a `C^∞` connection maps `C^∞` vector fields to a `C^∞` field. -/
theorem contMDiff_disformationOneForm_apply {U V : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% (fun y ↦ disformationOneForm g cov y (U y) (V y))) :=
  (contMDiff_sharp_of_apply g (fun y ↦ disformationCovector g cov y (U y) (V y))
    fun W hW ↦ contMDiff_const.mul (((contMDiff_nonmetricityTensor_apply g cov hW hU hV).sub
      (contMDiff_nonmetricityTensor_apply g cov hU hV hW)).sub
      (contMDiff_nonmetricityTensor_apply g cov hV hU hW))).congr fun y ↦
    congrArg (TotalSpace.mk' E y) (by rw [disformationOneForm_def]; rfl)

/-- Perturbing the Levi-Civita connection of `g` by the disformation one-form yields a `C^∞`
connection on `TM`. -/
theorem contMDiffCovariantDerivative_addOneForm_disformationOneForm :
    ContMDiffCovariantDerivative
      (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)) ∞ :=
  PaperLib.Manifold.contMDiffCovariantDerivative_addOneForm g.leviCivitaConnection
    fun _ _ hX hY ↦ contMDiff_disformationOneForm_apply g cov hX hY

/-- Coincidence of the curvature tensor of a torsion-free `C^∞` connection `cov` and that of
`g.leviCivitaConnection.addOneForm (disformationOneForm g cov)`. -/
theorem curvatureTensor_eq_addOneForm_disformationOneForm (ht : cov.torsion = 0) (x : M) :
    let _ : ContMDiffCovariantDerivative
        (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)) ∞ :=
      contMDiffCovariantDerivative_addOneForm_disformationOneForm g cov
    cov.curvatureTensor x =
      (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)).curvatureTensor x := by
  intro _; exact cov.curvatureTensor_congr (fun σ hσ y ↦ by ext v; exact
    (addOneForm_disformationOneForm_eq_of_torsion_eq_zero g cov ht
      ((hσ y).mdifferentiableAt (by simp)) v).symm) x

/-- Coincidence of the Ricci tensor of a torsion-free `C^∞` connection `cov` and that of
`g.leviCivitaConnection.addOneForm (disformationOneForm g cov)`. -/
theorem ricciTensor_eq_addOneForm_disformationOneForm (ht : cov.torsion = 0) (x : M) :
    let _ : ContMDiffCovariantDerivative
        (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)) ∞ :=
      contMDiffCovariantDerivative_addOneForm_disformationOneForm g cov
    cov.ricciTensor x =
      (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)).ricciTensor x := by
  intro _; ext u v; rw [cov.ricciTensor_apply, CovariantDerivative.ricciTensor_apply,
    curvatureTensor_eq_addOneForm_disformationOneForm g cov ht x]

/-- Coincidence of the scalar curvature of a torsion-free `C^∞` connection `cov` and that of
`g.leviCivitaConnection.addOneForm (disformationOneForm g cov)`. -/
theorem scalarCurvature_eq_addOneForm_disformationOneForm (ht : cov.torsion = 0) (x : M) :
    let _ : ContMDiffCovariantDerivative
        (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)) ∞ :=
      contMDiffCovariantDerivative_addOneForm_disformationOneForm g cov
    g.scalarCurvature cov x =
      g.scalarCurvature (g.leviCivitaConnection.addOneForm (disformationOneForm g cov)) x := by
  intro _; rw [g.scalarCurvature_def, g.scalarCurvature_def,
    ricciTensor_eq_addOneForm_disformationOneForm g cov ht x]
end HausdorffCurvature
end Disformation

/-! ### 4. Superpotential, Triple Contraction, Non-Metricity Scalar, and Boundary Term -/

section SuperpotentialAndBoundary
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
section Superpotential
variable (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
/-- The **superpotential (non-metricity conjugate) tensor** `P_x(u, v, w)` in STGR. -/
def superpotentialTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ LinearMap.toContinuousLinearMap <| LinearMap.mk ⟨fun w ↦
      -(1 / 4 : ℝ) * nonmetricityTensor g cov x u v w +
        (1 / 4 : ℝ) * (nonmetricityTensor g cov x v u w + nonmetricityTensor g cov x w u v) +
        (1 / 4 : ℝ) * (nonmetricityTrace g cov x u - nonmetricityCrossTrace g cov x u) * g x v w
        - (1 / 8 : ℝ) * (g x u v * nonmetricityTrace g cov x w +
          g x u w * nonmetricityTrace g cov x v), fun _ _ ↦ by simp; ring⟩
      (fun _ _ ↦ by simp; ring))
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)

/-- Definitional characterization of `PseudoRiemannian.superpotentialTensor`. -/
theorem superpotentialTensor_def (x : M) (u v w : TangentSpace I x) :
    superpotentialTensor g cov x u v w = -(1 / 4 : ℝ) * nonmetricityTensor g cov x u v w +
      (1 / 4 : ℝ) * (nonmetricityTensor g cov x v u w + nonmetricityTensor g cov x w u v) +
      (1 / 4 : ℝ) * (nonmetricityTrace g cov x u - nonmetricityCrossTrace g cov x u) * g x v w -
      (1 / 8 : ℝ) * (g x u v * nonmetricityTrace g cov x w +
        g x u w * nonmetricityTrace g cov x v) := by simp [superpotentialTensor]

/-- Pointwise evaluation of `PseudoRiemannian.superpotentialTensor`. -/
@[simp, grind =] theorem superpotentialTensor_apply (x : M) (u v w : TangentSpace I x) :
    superpotentialTensor g cov x u v w = -(1 / 4 : ℝ) * nonmetricityTensor g cov x u v w +
      (1 / 4 : ℝ) * (nonmetricityTensor g cov x v u w + nonmetricityTensor g cov x w u v) +
      (1 / 4 : ℝ) * (nonmetricityTrace g cov x u - nonmetricityCrossTrace g cov x u) * g x v w -
      (1 / 8 : ℝ) * (g x u v * nonmetricityTrace g cov x w +
        g x u w * nonmetricityTrace g cov x v) := superpotentialTensor_def g cov x u v w

/-- Symmetry of `superpotentialTensor` in its second and third arguments. -/
theorem superpotentialTensor_comm_snd_thd (x : M) (u v w : TangentSpace I x) :
    superpotentialTensor g cov x u v w = superpotentialTensor g cov x u w v := by
  simp only [superpotentialTensor_apply]
  rw [nonmetricityTensor_comm_snd_thd g cov x u w v, g.apply_comm x w v]; ring
end Superpotential

/-- The superpotential tensor of the Levi-Civita connection vanishes identically. -/
@[simp] theorem superpotentialTensor_leviCivita_eq_zero (x : M) :
    superpotentialTensor g g.leviCivitaConnection x = 0 := by ext u v w; simp

/-- Basis-free **full contraction of two trilinear forms** `T₁, T₂` on `T_x M` against `g_x`. -/
def fullContract3 (x : M)
    (T₁ T₂ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  ∑ i, ∑ j, ∑ k, T₁ (d i) (d j) (d k) * T₂ (b i) (b j) (b k)

/-- Definitional characterization of `PseudoRiemannian.fullContract3`. -/
theorem fullContract3_def (x : M)
    (T₁ T₂ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    fullContract3 g x T₁ T₂ = let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, ∑ j, ∑ k, T₁ (d i) (d j) (d k) * T₂ (b i) (b j) (b k) := by rw [fullContract3]

/-- **Basis independence of `fullContract3`**: for any finite basis `b` of `T_x M` with
`g_x`-dual basis `d`, `fullContract3 g x T₁ T₂ = ∑ i j k, T₁(d i, d j, d k) * T₂(b i, b j, b k)`.
-/
theorem fullContract3_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (T₁ T₂ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    fullContract3 g x T₁ T₂ = ∑ i, ∑ j, ∑ k,
      T₁ ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b k) * T₂ (b i) (b j) (b k) := by
  classical
  let b₀ := Module.finBasis ℝ (TangentSpace I x)
  let d₀ := (g x).toBilinForm.dualBasis (g.nondegenerate x) b₀
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have s₁ (j k) := sum_dualBasis_eq_mul (g.nondegenerate x) b₀ b
    (clm3Slot1 T₁ (d₀ j) (d₀ k)) (clm3Slot1 T₂ (b₀ j) (b₀ k))
  have s₂ (i' k) := sum_dualBasis_eq_mul (g.nondegenerate x) b₀ b
    (clm3Slot2 T₁ (d i') (d₀ k)) (clm3Slot2 T₂ (b i') (b₀ k))
  have s₃ (i' j') := sum_dualBasis_eq_mul (g.nondegenerate x) b₀ b
    (clm3Slot3 T₁ (d i') (d j')) (clm3Slot3 T₂ (b i') (b j'))
  simp only [clm3Slot1, clm3Slot2, clm3Slot3, LinearMap.coe_mk, AddHom.coe_mk] at s₁ s₂ s₃
  rw [fullContract3_def]
  calc ∑ i, ∑ j, ∑ k, T₁ (d₀ i) (d₀ j) (d₀ k) * T₂ (b₀ i) (b₀ j) (b₀ k)
      = ∑ j, ∑ k, ∑ i, T₁ (d₀ i) (d₀ j) (d₀ k) * T₂ (b₀ i) (b₀ j) (b₀ k) :=
        Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i', ∑ j, ∑ k, T₁ (d i') (d₀ j) (d₀ k) * T₂ (b i') (b₀ j) (b₀ k) :=
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ s₁ j k).trans
          ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm)
    _ = ∑ i', ∑ j', ∑ k, T₁ (d i') (d j') (d₀ k) * T₂ (b i') (b j') (b₀ k) :=
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm.trans <|
          (Finset.sum_congr rfl fun k _ ↦ s₂ i' k).trans Finset.sum_comm
    _ = ∑ i', ∑ j', ∑ k', T₁ (d i') (d j') (d k') * T₂ (b i') (b j') (b k') :=
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ s₃ i' j'

/-- Symmetry of `fullContract3` in its two trilinear arguments. -/
theorem fullContract3_comm (x : M)
    (T₁ T₂ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    fullContract3 g x T₁ T₂ = fullContract3 g x T₂ T₁ := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [fullContract3_eq_sum_dualBasis g x T₁ T₂
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) b),
    LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b,
    fullContract3_eq_sum_dualBasis g x T₂ T₁ b]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Pseudo-orthonormal basis formula for `fullContract3`. -/
theorem fullContract3_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (T₁ T₂ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    fullContract3 g x T₁ T₂ =
      ∑ i, ∑ j, ∑ k, (ε i * ε j * ε k) * (T₁ (b i) (b j) (b k) * T₂ (b i) (b j) (b k)) := by
  have hd := dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)
  rw [fullContract3_eq_sum_dualBasis g x T₁ T₂ b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [congrFun hd i, congrFun hd j, congrFun hd k]
  simp only [map_smul, smul_apply, smul_eq_mul]; ring

/-- The **non-metricity scalar** `Q = Q^{λμν} P_{λμν} = fullContract3 g x Q P`. -/
def nonmetricityScalar (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) : ℝ := fullContract3 g x (nonmetricityTensor g cov x) (superpotentialTensor g cov x)

/-- Definitional characterization of `PseudoRiemannian.nonmetricityScalar`. -/
theorem nonmetricityScalar_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) : nonmetricityScalar g cov x = fullContract3 g x
      (nonmetricityTensor g cov x) (superpotentialTensor g cov x) := by rw [nonmetricityScalar]

/-- **Quadratic expansion of the non-metricity scalar** in any finite basis `b` and its
`g_x`-dual basis `d`. -/
theorem nonmetricityScalar_eq_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    let Q := nonmetricityTensor g cov x
    let trQ := nonmetricityTrace g cov x; let ctrQ := nonmetricityCrossTrace g cov x
    nonmetricityScalar g cov x =
      -(1 / 4 : ℝ) * (∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * Q (b i) (b j) (b k)) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * Q (b j) (b i) (b k)) +
        (1 / 4 : ℝ) * (∑ i, trQ (d i) * trQ (b i)) -
        (1 / 2 : ℝ) * (∑ i, trQ (d i) * ctrQ (b i)) := by
  intro d Q trQ ctrQ; rw [nonmetricityScalar_def, fullContract3_eq_sum_dualBasis g x Q _ b]
  change ∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * superpotentialTensor g cov x (b i) (b j) (b k) = _
  have hQ_comm := nonmetricityTensor_comm_snd_thd g cov x
  have hd_b_sum := LinearMap.BilinForm.sum_apply_smul_dualBasis (g.nondegenerate x) b
  have htrQ_eq (i : ι) : ∑ j, ∑ k, Q (d i) (d j) (d k) * g x (b j) (b k) = trQ (d i) := by
    have h1 (j : ι) : ∑ k, Q (d i) (d j) (d k) * g x (b j) (b k) = Q (d i) (d j) (b j) := by
      conv_rhs => rw [← hd_b_sum (b j)]
      simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [h1]; exact (nonmetricityTrace_eq_sum_dualBasis g cov x b (d i)).symm
  have hctrQ_eq (k : ι) : ∑ i, ∑ j, Q (d i) (d j) (d k) * g x (b i) (b j) = ctrQ (d k) := by
    have h1 (j : ι) : ∑ i, Q (d i) (d j) (d k) * g x (b i) (b j) = Q (b j) (d j) (d k) := by
      conv_rhs => rw [← hd_b_sum (b j)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.toBilinForm_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [d]; rw [g.apply_comm x (b i), mul_comm]
    rw [Finset.sum_comm]; simp_rw [h1]
    exact (nonmetricityCrossTrace_eq_sum_dualBasis_symm g cov x b (d k)).symm
  have hctrQ_eq' (j : ι) : ∑ i, ∑ k, Q (d i) (d j) (d k) * g x (b i) (b k) = ctrQ (d j) :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hQ_comm]).trans
      (hctrQ_eq j)
  have hflip_tr : ∑ i, ctrQ (d i) * trQ (b i) = ∑ i, trQ (d i) * ctrQ (b i) := by
    simpa only [mul_comm] using (sum_dualBasis_mul (g.symm x) (g.nondegenerate x) b ctrQ trQ).symm
  have hcross : ∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * Q (b k) (b i) (b j) =
      ∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * Q (b j) (b i) (b k) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [hQ_comm (d i)]
  have hexpand (i j k : ι) : Q (d i) (d j) (d k) * superpotentialTensor g cov x (b i) (b j) (b k)
      = -(1 / 4 : ℝ) * (Q (d i) (d j) (d k) * Q (b i) (b j) (b k)) +
        (1 / 4 : ℝ) * (Q (d i) (d j) (d k) * Q (b j) (b i) (b k)) +
        (1 / 4 : ℝ) * (Q (d i) (d j) (d k) * Q (b k) (b i) (b j)) +
        (1 / 4 : ℝ) * ((Q (d i) (d j) (d k) * g x (b j) (b k)) * (trQ (b i) - ctrQ (b i))) -
        (1 / 8 : ℝ) * ((Q (d i) (d j) (d k) * g x (b i) (b j)) * trQ (b k) +
          (Q (d i) (d j) (d k) * g x (b i) (b k)) * trQ (b j)) := by
    rw [superpotentialTensor_apply]; ring
  simp_rw [hexpand]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have ht4a : ∑ i, ∑ j, ∑ k, (Q (d i) (d j) (d k) * g x (b i) (b j)) * trQ (b k) =
      ∑ i, trQ (d i) * ctrQ (b i) := by
    rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hctrQ_eq, hflip_tr]
  have ht4b : ∑ i, ∑ j, (∑ k, Q (d i) (d j) (d k) * g x (b i) (b k)) * trQ (b j) =
      ∑ i, trQ (d i) * ctrQ (b i) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hctrQ_eq', hflip_tr]
  simp_rw [htrQ_eq, mul_sub, Finset.sum_sub_distrib]; rw [hcross, ht4a, ht4b]; ring

/-- The non-metricity scalar of the Levi-Civita connection vanishes identically. -/
@[simp] theorem nonmetricityScalar_leviCivita_eq_zero (x : M) :
    nonmetricityScalar g g.leviCivitaConnection x = 0 := by
  rw [nonmetricityScalar_def, nonmetricityTensor_leviCivita_eq_zero,
    superpotentialTensor_leviCivita_eq_zero, fullContract3_def]; simp

section BoundaryTerm
variable [T2Space M]
/-- The **STGR boundary term** `B = R^{LC} - Q`. -/
def boundaryTerm (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  g.scalarCurvature g.leviCivitaConnection x - nonmetricityScalar g cov x

/-- Unapplied definitional characterization of `PseudoRiemannian.boundaryTerm`. -/
theorem boundaryTerm_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    boundaryTerm g cov = fun x ↦ g.scalarCurvature g.leviCivitaConnection x -
      nonmetricityScalar g cov x := funext fun x ↦ by rw [boundaryTerm]

/-- Pointwise difference expression for `PseudoRiemannian.boundaryTerm`. -/
theorem boundaryTerm_eq_sub (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) : boundaryTerm g cov x = g.scalarCurvature g.leviCivitaConnection x -
      nonmetricityScalar g cov x := by rw [boundaryTerm]

/-- For the Levi-Civita connection, `boundaryTerm` reduces to the Levi-Civita scalar curvature. -/
@[simp] theorem boundaryTerm_leviCivita (x : M) :
    boundaryTerm g g.leviCivitaConnection x = g.scalarCurvature g.leviCivitaConnection x := by
  rw [boundaryTerm_eq_sub, nonmetricityScalar_leviCivita_eq_zero, sub_zero]
end BoundaryTerm

/-- The **STGR boundary vector field** `ξ = (Q^♯ - \bar Q^♯)`. -/
def stgrBoundaryVec (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x := g.sharp x (nonmetricityTrace g cov x - nonmetricityCrossTrace g cov x)

/-- Definitional characterization of `PseudoRiemannian.stgrBoundaryVec`. -/
theorem stgrBoundaryVec_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) : stgrBoundaryVec g cov x = g.sharp x (nonmetricityTrace g cov x -
      nonmetricityCrossTrace g cov x) := by rw [stgrBoundaryVec]

/-- Left-slot metric pairing of `stgrBoundaryVec`. -/
@[simp, grind =] theorem apply_stgrBoundaryVec_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (w : TangentSpace I x) : g x (stgrBoundaryVec g cov x) w =
      nonmetricityTrace g cov x w - nonmetricityCrossTrace g cov x w := by
  rw [stgrBoundaryVec_def, g.apply_sharp_apply, LinearMap.sub_apply]

/-- Right-slot metric pairing of `stgrBoundaryVec`. -/
@[simp, grind =] theorem apply_apply_stgrBoundaryVec
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (w : TangentSpace I x) : g x w (stgrBoundaryVec g cov x) =
      nonmetricityTrace g cov x w - nonmetricityCrossTrace g cov x w := by
  rw [g.apply_comm, apply_stgrBoundaryVec_apply]

/-- The STGR boundary vector field of the Levi-Civita connection vanishes identically. -/
@[simp] theorem stgrBoundaryVec_leviCivita_eq_zero (x : M) :
    stgrBoundaryVec g g.leviCivitaConnection x = 0 := by
  rw [stgrBoundaryVec_def, nonmetricityTrace_leviCivita_eq_zero,
    nonmetricityCrossTrace_leviCivita_eq_zero, sub_self, map_zero]
end SuperpotentialAndBoundary

/-! ### 5. Smooth Dual Frames and the Fundamental STGR Divergence Identity -/

section STGRIdentity
private def stgrChartCoordCLM (a : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
    ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ y)

private lemma stgrChartCoordCLM_localFrame (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet)
    (i j : Fin (Module.finrank ℝ E)) : stgrChartCoordCLM (I := I) a i y
      ((trivializationAt E (TangentSpace I) a).localFrame (Module.finBasis ℝ E) j y) =
      if i = j then 1 else 0 := by
  rw [stgrChartCoordCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    TauCeti.Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E) hy j,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [FiniteDimensional ℝ E] in
private lemma contMDiff_finsetSum_section {ι : Type*} (s : Finset ι)
    (σ : ι → Π y : M, TangentSpace I y) (hσ : ∀ i ∈ s, CMDiff ∞ (T% (σ i))) :
    CMDiff ∞ (T% (fun y ↦ ∑ i ∈ s, σ i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).congr fun y ↦
      congrArg (TotalSpace.mk' E y) Finset.sum_empty
  | insert a s ha ih =>
    exact ((hσ a (Finset.mem_insert_self a s)).add_section
      (ih fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi))).congr fun y ↦
      congrArg (TotalSpace.mk' E y) (Finset.sum_insert ha)

omit [FiniteDimensional ℝ E] in
private lemma covariantDerivative_finsetSum {ι : Type*}
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (s : Finset ι)
    (σ : ι → Π y : M, TangentSpace I y) {x : M} (hσ : ∀ i ∈ s, CMDiff ∞ (T% (σ i)))
    (v : TangentSpace I x) : cov (fun y ↦ ∑ i ∈ s, σ i y) x v = ∑ i ∈ s, cov (σ i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; change cov 0 x v = 0; simp [cov.zero]
  | insert a s ha ih =>
    have hσ' : ∀ i ∈ s, CMDiff ∞ (T% (σ i)) := fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi)
    have hadd := cov.isCovariantDerivativeOnUniv.add
      ((hσ a (Finset.mem_insert_self a s) x).mdifferentiableAt (by simp))
      ((contMDiff_finsetSum_section s σ hσ' x).mdifferentiableAt (by simp))
    simp only [Finset.sum_insert ha]
    change cov (σ a + fun y ↦ ∑ i ∈ s, σ i y) x v = cov (σ a) x v + ∑ i ∈ s, cov (σ i) x v
    rw [hadd, add_apply, ih hσ']

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private lemma trQ_disformation_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ j, g x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j)
        (disformationOneForm g cov x v (b j)) = -(1 / 2 : ℝ) * nonmetricityTrace g cov x v := by
  set Q := nonmetricityTensor g cov x
  simp_rw [apply_apply_disformationOneForm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hcancel : ∑ j, Q ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) v (b j) =
      ∑ j, Q (b j) v ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) :=
    (sum_dualBasis_flip (g.symm x) (g.nondegenerate x) b (LinearMap.mk₂ ℝ (fun u w ↦ Q u v w)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp))).symm
  rw [hcancel, sub_right_comm, sub_self, zero_sub,
    ← nonmetricityTrace_eq_sum_dualBasis_symm g cov x b v]; ring

private theorem scalarCurvature_diff_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    let L := disformationOneForm g cov x
    ∑ i, ∑ j, (g x (d j) (L (L (b i) (d i)) (b j)) - g x (d j) (L (L (b i) (b j)) (d i))) =
      -nonmetricityScalar g cov x := by
  intro d L; set Q := nonmetricityTensor g cov x
  set trQ := nonmetricityTrace g cov x; set ctrQ := nonmetricityCrossTrace g cov x
  have hd_b := LinearMap.BilinForm.sum_apply_smul_dualBasis (g.nondegenerate x) b
  have hb_d := LinearMap.BilinForm.sum_apply_dualBasis_smul (g.nondegenerate x) b
  have hpart1 : ∑ i, ∑ j, g x (d j) (L (L (b i) (d i)) (b j)) =
      -(1 / 4 : ℝ) * (∑ i, trQ (d i) * trQ (b i)) +
        (1 / 2 : ℝ) * (∑ i, trQ (d i) * ctrQ (b i)) := by
    dsimp only [d, L]
    simp_rw [trQ_disformation_sum g cov x b, ← Finset.mul_sum]; let sTr := g.sharp x trQ
    have hLsum : ∑ i, g x (L (b i) (d i)) sTr = (1 / 2 : ℝ) * trQ sTr - ctrQ sTr := by
      dsimp only [L]
      simp_rw [apply_disformationOneForm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      dsimp only [Q, d]; rw [← nonmetricityTrace_eq_sum_dualBasis_symm g cov x b sTr,
        ← nonmetricityCrossTrace_eq_sum_dualBasis_symm g cov x b sTr,
        ← nonmetricityCrossTrace_eq_sum_dualBasis g cov x b sTr]; ring
    have hs_exp : sTr = ∑ i, trQ (b i) • d i := (hd_b sTr).symm.trans <| Finset.sum_congr rfl
      fun i _ ↦ by rw [ContinuousLinearMap.toBilinForm_apply, g.apply_sharp_apply]
    rw [show ∑ i, trQ (L (b i) (d i)) = ∑ i, g x (L (b i) (d i)) sTr from
      Finset.sum_congr rfl fun i _ ↦ by rw [← g.apply_sharp_apply x trQ, g.apply_comm], hLsum]
    conv_lhs => rw [hs_exp]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [show ∑ i, trQ (b i) * trQ (d i) = ∑ i, trQ (d i) * trQ (b i) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      sum_dualBasis_mul (g.symm x) (g.nondegenerate x) b trQ ctrQ]; ring
  have hpart2 : ∑ i, ∑ j, g x (d j) (L (L (b i) (b j)) (d i)) =
      -(1 / 4 : ℝ) * (∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * Q (b i) (b j) (b k)) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * Q (b j) (b i) (b k)) := by
    have hQ_comm := nonmetricityTensor_comm_snd_thd g cov x
    have hexpand_L (i j : ι) : g x (d j) (L (L (b i) (b j)) (d i)) =
        ∑ k, g x (L (b i) (b j)) (d k) * g x (L (b k) (d i)) (d j) := by
      conv_lhs => rw [(hb_d (L (b i) (b j))).symm.trans <| Finset.sum_congr rfl fun k _ ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [g.apply_comm x (d j)]
    simp_rw [hexpand_L]
    let t₁ (i j k : ι) := Q (d k) (b i) (b j); let t₂ (i j k : ι) := Q (b i) (b j) (d k)
    let t₃ (i j k : ι) := Q (b j) (b i) (d k); let s₁ (i j k : ι) := Q (d j) (b k) (d i)
    let s₂ (i j k : ι) := Q (b k) (d i) (d j); let s₃ (i j k : ι) := Q (d i) (b k) (d j)
    have hprod (i j k : ι) : g x (L (b i) (b j)) (d k) * g x (L (b k) (d i)) (d j) =
        (1 / 4 : ℝ) * ((t₁ i j k * s₁ i j k - t₁ i j k * s₃ i j k) - t₁ i j k * s₂ i j k -
          (t₂ i j k * (s₁ i j k - s₂ i j k - s₃ i j k) +
            t₃ i j k * (s₁ i j k - s₂ i j k - s₃ i j k))) := by
      rw [apply_disformationOneForm, apply_disformationOneForm]
      dsimp only [t₁, t₂, t₃, s₁, s₂, s₃, Q]; ring
    simp_rw [hprod, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ht1_cancel : ∑ i, ∑ j, ∑ k, t₁ i j k * s₁ i j k = ∑ i, ∑ j, ∑ k, t₁ i j k * s₃ i j k :=
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by dsimp only [t₁, s₁, s₃]; rw [hQ_comm (d _) (b _) (b _)]
    have ht1s2 : ∑ i, ∑ j, ∑ k, t₁ i j k * s₂ i j k =
        ∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * Q (b i) (b j) (b k) := by
      have hf₁ := triple_flip₁ (g.symm x) (g.nondegenerate x) b
        (fun j k ↦ clm3Slot2 Q (d k) (b j)) (fun j k ↦ clm3Slot2 Q (b k) (d j))
      have hf₂ := triple_flip₂ (g.symm x) (g.nondegenerate x) b
        (fun i k ↦ clm3Slot3 Q (d k) (d i)) (fun i k ↦ clm3Slot3 Q (b k) (b i))
      dsimp only [clm3Slot2, clm3Slot3, LinearMap.coe_mk, AddHom.coe_mk] at hf₁ hf₂
      exact hf₁.trans <| hf₂.trans <| (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
        Finset.sum_comm
    have ht2s2 : ∑ i, ∑ j, ∑ k, t₂ i j k * s₂ i j k =
        ∑ i, ∑ j, ∑ k, Q (d i) (d j) (d k) * Q (b j) (b i) (b k) := by
      have hf₁ := triple_flip₁ (g.symm x) (g.nondegenerate x) b
        (fun j k ↦ clm3Slot1 Q (b j) (d k)) (fun j k ↦ clm3Slot2 Q (b k) (d j))
      have hf₂ := triple_flip₂ (g.symm x) (g.nondegenerate x) b
        (fun i k ↦ clm3Slot2 Q (d i) (d k)) (fun i k ↦ clm3Slot3 Q (b k) (b i))
      dsimp only [clm3Slot1, clm3Slot2, clm3Slot3, LinearMap.coe_mk, AddHom.coe_mk] at hf₁ hf₂
      exact hf₁.trans <| hf₂.trans <| Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans <|
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hQ_comm (d i)]
    have ht3_swap : ∑ i, ∑ j, ∑ k, t₃ i j k * (s₁ i j k - s₂ i j k - s₃ i j k) =
        ∑ i, ∑ j, ∑ k, t₂ i j k * (s₃ i j k - s₂ i j k - s₁ i j k) :=
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by
          dsimp only [t₂, t₃, s₁, s₂, s₃]; rw [hQ_comm (b _) (d _) (d _)]
    have hsub_comb : (∑ i, ∑ j, ∑ k, t₂ i j k * (s₁ i j k - s₂ i j k - s₃ i j k)) +
        (∑ i, ∑ j, ∑ k, t₃ i j k * (s₁ i j k - s₂ i j k - s₃ i j k)) =
        -(2 : ℝ) * ∑ i, ∑ j, ∑ k, t₂ i j k * s₂ i j k := by
      rw [ht3_swap, ← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ht1_cancel, sub_self, zero_sub, hsub_comb, ht1s2, ht2s2]; ring
  simp_rw [Finset.sum_sub_distrib]
  rw [hpart1, hpart2, nonmetricityScalar_eq_quadratic g cov x b]; ring

variable [T2Space M]
/-- Near any point `x : M`, there exist globally `C^∞` vector fields `(F_i, D_i)` satisfying the
duality relation `g_y(D_i(y), F_j(y)) = δ_{ij}` on a neighborhood of `x`. -/
theorem exists_contMDiff_eventuallyEq_dualLocalFrame (x : M) :
    ∃ (F D : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y),
      (∀ i, CMDiff ∞ (T% (F i))) ∧ (∀ i, CMDiff ∞ (T% (D i))) ∧
        ∀ i j, ∀ᶠ y in 𝓝 x, g y (D i y) (F j y) = if i = j then 1 else 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt E (TangentSpace I : M → Type _) x; let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hnhds : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
  obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp hnhds
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  have hΦ (i : Fin (Module.finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
        (stgrChartCoordCLM (I := I) x i y)) e.baseSet :=
    TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b
      contMDiffOn_id (fun y hy ↦ ⟨hy, by simp [e', Bundle.Trivial.eq_trivialization]⟩)
      fun j y hy ↦ contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id,
        (contMDiffWithinAt_const (c := if i = j then (1 : ℝ) else 0)).congr
          (fun z hz ↦ by simpa [Bundle.Trivial.eq_trivialization, e] using
            stgrChartCoordCLM_localFrame x hz i j)
          (by simpa [Bundle.Trivial.eq_trivialization, e] using
            stgrChartCoordCLM_localFrame x hy i j)⟩
  let Dloc (i) (y : M) := g.sharp y (stgrChartCoordCLM (I := I) x i y)
  refine ⟨F, fun i ↦ (ρ : M → ℝ) • Dloc i, hF, fun i ↦
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
      (g.contMDiffOn_sharp le_rfl (hΦ i)), fun i j ↦ ?_⟩
  filter_upwards [hnhds, ρ.eventuallyEq_one, hFeq j] with y hy hρy hFy
  rw [show ((ρ : M → ℝ) • Dloc i) y = Dloc i y by simp [hρy], hFy]
  change g y (g.sharp y (stgrChartCoordCLM (I := I) x i y)) _ = _
  rw [g.apply_sharp_apply]; exact stgrChartCoordCLM_localFrame x hy i j

private lemma contMDiff_nonmetricityTraces_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {U : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ nonmetricityTrace g cov y (U y)) ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ nonmetricityCrossTrace g cov y (U y)) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    obtain ⟨F, D, hF, hD, hFD⟩ := exists_contMDiff_eventuallyEq_dualLocalFrame g x
  · refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦
      contMDiff_nonmetricityTensor_apply g cov hU (hD i) (hF i) x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 (hFD i)] with y hy
    obtain ⟨b, hb, hd⟩ := dualBasis_eq_iff_dual g y (fun i ↦ F i y) (fun i ↦ D i y) hy
    rw [nonmetricityTrace_eq_sum_dualBasis g cov y b (U y), hb, hd]
  · refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦
      contMDiff_nonmetricityTensor_apply g cov (hD i) (hF i) hU x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 (hFD i)] with y hy
    obtain ⟨b, hb, hd⟩ := dualBasis_eq_iff_dual g y (fun i ↦ F i y) (fun i ↦ D i y) hy
    rw [nonmetricityCrossTrace_eq_sum_dualBasis g cov y b (U y), hb, hd]

/-- The STGR boundary vector field `stgrBoundaryVec g cov` of a `C^∞` connection is `C^∞`. -/
theorem contMDiff_stgrBoundaryVec (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] : CMDiff ∞ (T% (stgrBoundaryVec g cov)) :=
  (contMDiff_sharp_of_apply g (fun y ↦ (nonmetricityTrace g cov y -
      nonmetricityCrossTrace g cov y).toContinuousLinearMap) fun _ hU ↦
    (contMDiff_nonmetricityTraces_apply g cov hU).1.sub
      (contMDiff_nonmetricityTraces_apply g cov hU).2).congr fun y ↦
    congrArg (TotalSpace.mk' E y) (by rw [stgrBoundaryVec_def]; rfl)

/-- **Fundamental STGR Curvature-Difference Identity**: for any torsion-free `C^∞` connection
`cov` on `(M, g)`, `R^{LC}(x) - R^∇(x) = Q(x) - div_{∇^{LC}}(ξ)(x)`. -/
theorem scalarCurvature_leviCivita_sub_scalarCurvature_eq_nonmetricityScalar_sub_divVec
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x - g.scalarCurvature cov x =
      nonmetricityScalar g cov x - divVec g.leviCivitaConnection (stgrBoundaryVec g cov) x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  set lc := g.leviCivitaConnection; set L := disformationOneForm g cov
  set cov' := lc.addOneForm L
  let _ : ContMDiffCovariantDerivative cov' ∞ :=
    contMDiffCovariantDerivative_addOneForm_disformationOneForm g cov
  let md {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :=
    (hZ x).mdifferentiableAt (by simp)
  have hlc_mc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  rw [scalarCurvature_eq_addOneForm_disformationOneForm g cov ht x]
  obtain ⟨F, D, hF, hD, hFD⟩ := exists_contMDiff_eventuallyEq_dualLocalFrame g x
  obtain ⟨b, hb, hd⟩ := dualBasis_eq_iff_dual g x (fun i ↦ F i x) (fun i ↦ D i x)
    fun i j ↦ (hFD i j).self_of_nhds
  have hFx : ∀ i, F i x = b i := congrFun hb.symm
  have hDx : ∀ i, D i x = (g x).toBilinForm.dualBasis (g.nondegenerate x) b i := congrFun hd.symm
  have hdb (v : TangentSpace I x) : ∑ i, g x v (F i x) • D i x = v := by
    simpa only [ContinuousLinearMap.toBilinForm_apply, ← hFx, ← hDx] using
      LinearMap.BilinForm.sum_apply_smul_dualBasis (g.nondegenerate x) b v
  have hbd (v : TangentSpace I x) : ∑ i, g x (D i x) v • F i x = v := by
    simpa only [ContinuousLinearMap.toBilinForm_apply, ← hFx, ← hDx] using
      LinearMap.BilinForm.sum_apply_dualBasis_smul (g.nondegenerate x) b v
  have hscal (c : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
      [ContMDiffCovariantDerivative c ∞] : g.scalarCurvature c x =
        ∑ i, ∑ j, g x (D j x) (c.curvatureOperator (F j) (D i) (F i) x) := by
    rw [g.scalarCurvature_def, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _
      (g.nondegenerate x) _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [c.ricciTensor_apply, ← LinearMap.BilinForm.sum_apply_dualBasis_eq_trace
      (g.nondegenerate x) b]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← hFx j, ← hFx i, ← hDx i, ← hDx j, ContinuousLinearMap.toBilinForm_apply,
        LinearMap.flip_apply, LinearMap.flip_apply,
        c.curvatureTensor_apply x (hF j) (hD i) (hF i)]
  let W₁ : Π y : M, TangentSpace I y := fun y ↦ ∑ i, L y (F i y) (D i y)
  let W₂ : Π y : M, TangentSpace I y :=
    fun y ↦ g.sharp y ((-(1 / 2 : ℝ)) • nonmetricityTrace g cov y)
  have hLFD (i j) := contMDiff_disformationOneForm_apply g cov (hF i) (hD j)
  have hLFF (i j) := contMDiff_disformationOneForm_apply g cov (hF i) (hF j)
  have hW₁ : CMDiff ∞ (T% W₁) := contMDiff_finsetSum_section _ _ fun i _ ↦ hLFD i i
  have hW₂ : CMDiff ∞ (T% W₂) := (contMDiff_sharp_of_apply g (fun y ↦ ((-(1 / 2 : ℝ)) •
      nonmetricityTrace g cov y).toContinuousLinearMap) fun _ hU ↦ (contMDiff_const
      (c := -(1 / 2 : ℝ))).mul (contMDiff_nonmetricityTraces_apply g cov hU).1).congr fun _ ↦ rfl
  have hev : ∀ᶠ y in 𝓝 x, ∀ i j, g y (D i y) (F j y) = if i = j then 1 else 0 :=
    eventually_all.2 fun i ↦ eventually_all.2 (hFD i)
  have hWdiff : (fun y ↦ W₁ y - W₂ y) =ᶠ[𝓝 x] stgrBoundaryVec g cov := by
    filter_upwards [hev] with y hy
    obtain ⟨by_, hby, hdy⟩ := dualBasis_eq_iff_dual g y (fun i ↦ F i y) (fun i ↦ D i y) hy
    refine sub_eq_zero.mp ((g.nondegenerate y).1 _ fun w ↦ ?_)
    change g y (W₁ y - W₂ y - stgrBoundaryVec g cov y) w = 0
    rw [map_sub, sub_apply, map_sub, sub_apply, apply_stgrBoundaryVec_apply]
    have hW1w : g y (W₁ y) w =
        (1 / 2 : ℝ) * nonmetricityTrace g cov y w - nonmetricityCrossTrace g cov y w := by
      simp only [W₁, map_sum, FunLike.coe_sum, Finset.sum_apply, L, apply_disformationOneForm,
        ← Finset.mul_sum, Finset.sum_sub_distrib, ← congrFun hby, ← congrFun hdy]
      rw [← nonmetricityTrace_eq_sum_dualBasis_symm g cov y by_ w,
        ← nonmetricityCrossTrace_eq_sum_dualBasis_symm g cov y by_ w,
        ← nonmetricityCrossTrace_eq_sum_dualBasis g cov y by_ w]; ring
    rw [hW1w, show g y (W₂ y) w = -(1 / 2 : ℝ) * nonmetricityTrace g cov y w by
      rw [g.apply_sharp_apply, LinearMap.smul_apply, smul_eq_mul]]; ring
  have hdiv_eq : divVec lc (stgrBoundaryVec g cov) x = divVec lc W₁ x - divVec lc W₂ x := by
    rw [divVec_def, lc.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (md (contMDiff_stgrBoundaryVec g cov)) (md (hW₁.sub_section hW₂)) univ_mem hWdiff.symm,
      lc.isCovariantDerivativeOnUniv.sub (md hW₁) (md hW₂),
      ContinuousLinearMap.toLinearMap_sub, map_sub, divVec_def, divVec_def]
  have hdiv_W (W : Π y : M, TangentSpace I y) :
      divVec lc W x = ∑ i, g x (D i x) (lc W x (F i x)) := by
    rw [divVec_def, ← LinearMap.BilinForm.sum_apply_dualBasis_eq_trace (g.nondegenerate x) b]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hDx, hFx]; rfl
  have hdiv_W' (W : Π y : M, TangentSpace I y) :
      divVec lc W x = ∑ i, g x (lc W x (D i x)) (F i x) := by
    rw [divVec_def, ← LinearMap.BilinForm.sum_apply_dualBasis_eq_trace (g.nondegenerate x)
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) b)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b, ← hFx, ← hDx,
        g.apply_comm]; rfl
  have hlc_F (m) (v : TangentSpace I x) :
      lc (F m) x v = ∑ k, (-g x (lc (D k) x v) (F m x)) • F k x := by
    rw [← hbd (lc (F m) x v)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd0 : mvfderiv I (fun y ↦ g y (D k y) (F m y)) x v = 0 := by
      rw [EventuallyEq.mvfderiv_eq (hFD k m), mvfderiv_const, zero_apply]
    have hleib := hlc_mc.mvfderiv_eq (md (hD k)) (md (hF m)) v
    rw [show g x (D k x) (lc (F m) x v) = -g x (lc (D k) x v) (F m x) by linarith]
  have hcurv_diff : g.scalarCurvature cov' x - g.scalarCurvature lc x =
      ∑ i, ∑ j, g x (D j x)
        ((lc (fun y ↦ L y (F i y) (D i y)) x (F j x) - L x (lc (F i) x (F j x)) (D i x) -
            L x (F i x) (lc (D i) x (F j x))) -
          (lc (fun y ↦ L y (F i y) (F j y)) x (D i x) - L x (lc (F i) x (D i x)) (F j x) -
            L x (F i x) (lc (F j) x (D i x))) +
          (L x (L x (F i x) (D i x)) (F j x) - L x (L x (F i x) (F j x)) (D i x))) := by
    rw [hscal cov', hscal lc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← map_sub]; congr 2
    have hop := CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero lc
      g.isLeviCivitaConnection_leviCivitaConnection.torsion L (md (hF j)) (md (hD i))
      (md (lc.contMDiff_apply (hF j) (hF i))) (md (lc.contMDiff_apply (hD i) (hF i)))
      (md (hLFF i j)) (md (hLFD i i))
    change cov'.curvatureOperator (F j) (D i) (F i) x -
      lc.curvatureOperator (F j) (D i) (F i) x = _; rw [hop]; abel
  have hT1 :
      ∑ i, ∑ j, g x (D j x) (lc (fun y ↦ L y (F i y) (D i y)) x (F j x)) = divVec lc W₁ x := by
    rw [hdiv_W W₁]; simp_rw [show ∀ j, lc W₁ x (F j x) = _ from
      fun j ↦ covariantDerivative_finsetSum lc _ _ (fun i _ ↦ hLFD i i) (F j x), map_sum]
    exact Finset.sum_comm
  have hT2 (i) : ∑ j, g x (D j x) (lc (fun y ↦ L y (F i y) (F j y)) x (D i x)) =
      g x (lc W₂ x (D i x)) (F i x) + g x (W₂ x) (lc (F i) x (D i x)) -
        ∑ j, g x (lc (D j) x (D i x)) (L x (F i x) (F j x)) := by
    have hpair (j) : g x (D j x) (lc (fun y ↦ L y (F i y) (F j y)) x (D i x)) =
        mvfderiv I (fun y ↦ g y (D j y) (L y (F i y) (F j y))) x (D i x) -
          g x (lc (D j) x (D i x)) (L x (F i x) (F j x)) := by
      have hleib := hlc_mc.mvfderiv_eq (md (hD j)) (md (hLFF i j)) (D i x); linarith
    have hsum_ev : (fun y ↦ ∑ j, g y (D j y) (L y (F i y) (F j y))) =ᶠ[𝓝 x]
        fun y ↦ g y (W₂ y) (F i y) := by
      filter_upwards [hev] with y hy
      obtain ⟨by_, hby, hdy⟩ := dualBasis_eq_iff_dual g y (fun j ↦ F j y) (fun j ↦ D j y) hy
      simp_rw [W₂, congrFun hby.symm, congrFun hdy.symm, g.apply_sharp_apply,
        LinearMap.smul_apply, smul_eq_mul]; exact trQ_disformation_sum g cov y by_ (by_ i)
    have hder_sum : ∑ j, mvfderiv I (fun y ↦ g y (D j y) (L y (F i y) (F j y))) x (D i x) =
        g x (lc W₂ x (D i x)) (F i x) + g x (W₂ x) (lc (F i) x (D i x)) := by
      rw [← sum_apply, ← TauCeti.mvfderiv_fun_sum fun j _ ↦
        g.mdifferentiableAt_apply (md (hD j)) (md (hLFF i j)), hsum_ev.mvfderiv_eq,
        hlc_mc.mvfderiv_eq (md hW₂) (md (hF i)) (D i x)]
    simp_rw [hpair, Finset.sum_sub_distrib, hder_sum]
  have hA12 : ∑ i, ∑ j, g x (D j x) (L x (lc (F i) x (F j x)) (D i x)) +
      ∑ i, ∑ j, g x (D j x) (L x (F i x) (lc (D i) x (F j x))) = 0 := by
    have step (i j) : g x (D j x) (L x (lc (F i) x (F j x)) (D i x)) =
        ∑ k, -(g x (lc (D k) x (F j x)) (F i x) * g x (D j x) (L x (F k x) (D i x))) := by
      rw [hlc_F i (F j x)]; simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        neg_mul]
    have hA1 : ∑ i, ∑ j, g x (D j x) (L x (lc (F i) x (F j x)) (D i x)) =
        -(∑ k, ∑ j, g x (D j x) (L x (F k x) (lc (D k) x (F j x)))) := by
      simp_rw [step, Finset.sum_neg_distrib]; refine congrArg Neg.neg ?_
      rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_comm
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [← hdb (lc (D k) x (F j x))]; simp only [map_sum, map_smul, smul_eq_mul]
    linarith
  have hB13 : ∑ i, ∑ j, g x (D j x) (L x (lc (F i) x (D i x)) (F j x)) -
      ∑ i, g x (W₂ x) (lc (F i) x (D i x)) = 0 := by
    simp_rw [show ∀ i, ∑ j, g x (D j x) (L x (lc (F i) x (D i x)) (F j x)) =
      g x (W₂ x) (lc (F i) x (D i x)) from fun i ↦ by
        simp_rw [hDx, hFx]; rw [trQ_disformation_sum g cov x b, g.apply_sharp_apply,
          LinearMap.smul_apply, smul_eq_mul], sub_self]
  have hB24 : ∑ i, ∑ j, g x (lc (D j) x (D i x)) (L x (F i x) (F j x)) +
      ∑ i, ∑ j, g x (D j x) (L x (F i x) (lc (F j) x (D i x))) = 0 := by
    have step (i j) : g x (D j x) (L x (F i x) (lc (F j) x (D i x))) =
        ∑ k, -(g x (lc (D k) x (D i x)) (F j x) * g x (D j x) (L x (F i x) (F k x))) := by
      rw [hlc_F j (D i x)]; simp only [map_sum, map_smul, smul_eq_mul, neg_mul]
    have hB4 : ∑ i, ∑ j, g x (D j x) (L x (F i x) (lc (F j) x (D i x))) =
        ∑ i, -(∑ k, g x (lc (D k) x (D i x)) (L x (F i x) (F k x))) := by
      simp_rw [step]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; simp_rw [Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_; conv_rhs => rw [← hdb (lc (D k) x (D i x))]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_neg_distrib] at hB4; linarith
  have hquad : ∑ i, ∑ j, g x (D j x) (L x (L x (F i x) (D i x)) (F j x)) -
      ∑ i, ∑ j, g x (D j x) (L x (L x (F i x) (F j x)) (D i x)) =
      -nonmetricityScalar g cov x := by
    simpa only [Finset.sum_sub_distrib, hFx, hDx] using scalarCurvature_diff_quad g cov x b
  have hT2sum : ∑ i, ∑ j, g x (D j x) (lc (fun y ↦ L y (F i y) (F j y)) x (D i x)) =
      divVec lc W₂ x + ∑ i, g x (W₂ x) (lc (F i) x (D i x)) -
        ∑ i, ∑ j, g x (lc (D j) x (D i x)) (L x (F i x) (F j x)) := by
    simp_rw [hT2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hdiv_W' W₂]
  simp only [map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hcurv_diff
  linarith [hcurv_diff, hT1, hT2sum, hquad, hA12, hB13, hB24, hdiv_eq]

/-- For any symmetric teleparallel connection `cov`, `B = -div_{∇^{LC}}(ξ)`. -/
theorem boundaryTerm_eq_neg_divVec (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (h : IsSymmetricTeleparallel cov) (x : M) :
    boundaryTerm g cov x = -divVec g.leviCivitaConnection (stgrBoundaryVec g cov) x := by
  have hid := scalarCurvature_leviCivita_sub_scalarCurvature_eq_nonmetricityScalar_sub_divVec
    g cov h.torsion_eq_zero x
  rw [h.scalarCurvature_eq_zero g x, sub_zero] at hid; rw [boundaryTerm_eq_sub]; linarith

/-- **STGR Integral Boundary Vanishing Theorem**: on a boundaryless `σ`-compact manifold `(M, g)`
with a symmetric teleparallel connection `cov` whose boundary vector field `ξ` has compact
support, `∫ x, boundaryTerm g cov x ∂g.volume = 0`. -/
theorem integral_boundaryTerm_eq_zero_of_compactSupport
    [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (h : IsSymmetricTeleparallel cov)
    (hc : HasCompactSupport (β := E) (stgrBoundaryVec g cov)) :
    ∫ x, boundaryTerm g cov x ∂g.volume = 0 := by
  rw [show boundaryTerm g cov = _ from funext (boundaryTerm_eq_neg_divVec g cov h),
    MeasureTheory.integral_neg,
    g.integral_divVec_eq_zero ((contMDiff_stgrBoundaryVec g cov).of_le (by simp)) hc, neg_zero]

/-- Compact-manifold specialization of `integral_boundaryTerm_eq_zero_of_compactSupport`. -/
theorem integral_boundaryTerm_eq_zero_of_compactSpace
    [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (h : IsSymmetricTeleparallel cov) :
    ∫ x, boundaryTerm g cov x ∂g.volume = 0 :=
  integral_boundaryTerm_eq_zero_of_compactSupport g cov h
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport (α := E) _) (subset_univ _))
end STGRIdentity

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- **Levi-Civita non-metricity witness**: for `g.leviCivitaConnection`, the non-metricity tensor,
traces, disformation, superpotential, non-metricity scalar, and STGR boundary vector field all
vanish, while `boundaryTerm = g.scalarCurvature`. -/
theorem nonmetricity_leviCivita_witness [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    nonmetricityTensor g g.leviCivitaConnection x = 0 ∧
      nonmetricityTrace g g.leviCivitaConnection x = 0 ∧
      nonmetricityCrossTrace g g.leviCivitaConnection x = 0 ∧
      disformationOneForm g g.leviCivitaConnection x = 0 ∧
      superpotentialTensor g g.leviCivitaConnection x = 0 ∧
      nonmetricityScalar g g.leviCivitaConnection x = 0 ∧
      stgrBoundaryVec g g.leviCivitaConnection x = 0 ∧
      boundaryTerm g g.leviCivitaConnection x = g.scalarCurvature g.leviCivitaConnection x := by
  simp

local notation "M4" => EuclideanSpace ℝ (Fin 4)

private def minkowski4Cvec (z : M4) : Π y : M4, TangentSpace 𝓘(ℝ, M4) y :=
  fun y ↦ (NormedSpace.fromTangentSpace y).symm z

private lemma contMDiff_minkowski4Cvec (z : M4) : CMDiff ∞ (T% (minkowski4Cvec z)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

private lemma basisFun4_apply (i j : Fin 4) :
    (EuclideanSpace.basisFun (Fin 4) ℝ i : M4) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

private lemma minkowski4_lc_eq_fderiv (W : Π y : M4, TangentSpace 𝓘(ℝ, M4) y) {x : M4}
    (hW : DifferentiableAt ℝ (W : M4 → M4) x) (u : TangentSpace 𝓘(ℝ, M4) x) :
    NormedSpace.fromTangentSpace x (minkowskiMetric4.leviCivitaConnection W x u) =
      fderiv ℝ (W : M4 → M4) x (NormedSpace.fromTangentSpace x u) := by
  rw [minkowskiMetric4_def, leviCivitaConnection_constNondegenerateMetric_apply _ _ _
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hW) u,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) hW
    (tangentSpaceCastModel 𝓘(ℝ, M4) x u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hf; exact hf

private lemma minkowski4_lc_const (y z : M4) :
    minkowskiMetric4.leviCivitaConnection (minkowski4Cvec z) y = 0 := by
  ext c; refine (NormedSpace.fromTangentSpace y).injective ?_
  rw [minkowski4_lc_eq_fderiv (minkowski4Cvec z) (differentiableAt_const z) c]
  change fderiv ℝ (fun _ : M4 ↦ z) y _ = _; simp

private lemma minkowski4_lc_curvatureTensor (x : M4) :
    minkowskiMetric4.leviCivitaConnection.curvatureTensor x = 0 := by
  let lc := minkowskiMetric4.leviCivitaConnection; ext u v w
  let cu := NormedSpace.fromTangentSpace x u; let cv := NormedSpace.fromTangentSpace x v
  let cw := NormedSpace.fromTangentSpace x w
  rw [← (NormedSpace.fromTangentSpace x).symm_apply_apply u,
    ← (NormedSpace.fromTangentSpace x).symm_apply_apply v,
    ← (NormedSpace.fromTangentSpace x).symm_apply_apply w]
  change (lc.curvatureTensor x (minkowski4Cvec cu x) (minkowski4Cvec cv x))
    (minkowski4Cvec cw x) = 0
  rw [lc.curvatureTensor_apply x (contMDiff_minkowski4Cvec cu) (contMDiff_minkowski4Cvec cv)
    (contMDiff_minkowski4Cvec cw), CovariantDerivative.curvatureOperator_apply]
  have h0 (z₁ z₂ : M4) : (fun y ↦ lc (minkowski4Cvec z₁) y (minkowski4Cvec z₂ y)) = 0 :=
    funext fun y ↦ by rw [minkowski4_lc_const]; rfl
  rw [h0, h0, minkowski4_lc_const]; simp [lc.zero]

private def minkowski4K (y : M4) :
    TangentSpace 𝓘(ℝ, M4) y →L[ℝ] TangentSpace 𝓘(ℝ, M4) y →L[ℝ] TangentSpace 𝓘(ℝ, M4) y :=
  let φ := (NormedSpace.fromTangentSpace y).toContinuousLinearMap
  let e1 := (NormedSpace.fromTangentSpace y).symm (EuclideanSpace.basisFun (Fin 4) ℝ 1)
  let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp φ
  let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp φ
  p0.smulRight (p1.smulRight e1) + p1.smulRight (p0.smulRight e1) +
    (y 1) • p0.smulRight (p0.smulRight e1)

private lemma minkowski4K_apply (y : M4) (u v : TangentSpace 𝓘(ℝ, M4) y) :
    NormedSpace.fromTangentSpace y (minkowski4K y u v) =
      (NormedSpace.fromTangentSpace y u 0 * NormedSpace.fromTangentSpace y v 1 +
        NormedSpace.fromTangentSpace y u 1 * NormedSpace.fromTangentSpace y v 0 +
        y 1 * NormedSpace.fromTangentSpace y u 0 * NormedSpace.fromTangentSpace y v 0) •
        EuclideanSpace.basisFun (Fin 4) ℝ 1 := by
  simp only [minkowski4K, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, EuclideanSpace.proj, PiLp.proj_apply, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, smul_smul, ← add_smul]; congr 1

/-- **Non-metric symmetric teleparallel witness on 4D Minkowski space**: perturbing the
Levi-Civita connection of `(EuclideanSpace ℝ (Fin 4), minkowskiMetric4)` by
`K_x(u, v) = (u₀ v₁ + u₁ v₀ + x₁ u₀ v₀) e₁` produces a smooth symmetric teleparallel connection
`cov` with `Q ≠ 0`, `Q = -1`, `B = 1`, and `ξ(x) = e₀ - x₁ e₁ ≠ 0`. -/
theorem exists_nonmetric_symmetricTeleparallel_witness :
    ∃ (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) → Type _))
      (_ : ContMDiffCovariantDerivative cov ∞),
      IsSymmetricTeleparallel cov ∧
        (∀ x : EuclideanSpace ℝ (Fin 4), nonmetricityTensor minkowskiMetric4 cov x ≠ 0) ∧
        (∀ x : EuclideanSpace ℝ (Fin 4), nonmetricityScalar minkowskiMetric4 cov x = -1) ∧
        (∀ x : EuclideanSpace ℝ (Fin 4), boundaryTerm minkowskiMetric4 cov x = 1) ∧
        (∀ x : EuclideanSpace ℝ (Fin 4), stgrBoundaryVec minkowskiMetric4 cov x ≠ 0) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let bT (x : M4) (i : Fin 4) : TangentSpace 𝓘(ℝ, M4) x := minkowski4Cvec (b i) x
  let p0 : M4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
  let p1 : M4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  have hK_symm (y : M4) (u v : TangentSpace 𝓘(ℝ, M4) y) : minkowski4K y u v = minkowski4K y v u :=
    (NormedSpace.fromTangentSpace y).injective <| by
      rw [minkowski4K_apply, minkowski4K_apply]; congr 1; ring
  have hK_smooth : ∀ ⦃U V : Π y : M4, TangentSpace 𝓘(ℝ, M4) y⦄, CMDiff ∞ (T% U) →
      CMDiff ∞ (T% V) → CMDiff ∞ (T% (fun y ↦ minkowski4K y (U y) (V y))) := fun U V hU hV ↦ by
    have hUc := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hU
    have hVc := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hV
    refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ?_
    change ContDiff ℝ ∞ (fun y ↦ NormedSpace.fromTangentSpace y (minkowski4K y (U y) (V y)))
    simp_rw [minkowski4K_apply]
    exact ((((p0.contDiff.comp hUc).mul (p1.contDiff.comp hVc)).add ((p1.contDiff.comp hUc).mul
      (p0.contDiff.comp hVc))).add ((p1.contDiff.mul (p0.contDiff.comp hUc)).mul
      (p0.contDiff.comp hVc))).smul contDiff_const
  let lc := minkowskiMetric4.leviCivitaConnection; let cov := lc.addOneForm minkowski4K
  have : ContMDiffCovariantDerivative cov ∞ :=
    PaperLib.Manifold.contMDiffCovariantDerivative_addOneForm lc hK_smooth
  let _ : IsManifold 𝓘(ℝ, M4) 2 M4 := IsManifold.of_le (n := ∞) (by simp)
  have ht0 : lc.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero lc).mpr
    minkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection.torsion
  have htor : cov.torsion = 0 := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mp
    ((PaperLib.Manifold.isTorsionFree_addOneForm_iff ht0 minkowski4K).mpr hK_symm)
  have hflat : ∀ x : M4, cov.curvatureTensor x = 0 := fun x ↦ by
    ext u v w
    let md {Z : Π y : M4, TangentSpace 𝓘(ℝ, M4) y} (hZ : CMDiff ∞ (T% Z)) :=
      (hZ x).mdifferentiableAt (by simp)
    let cu := NormedSpace.fromTangentSpace x u; let cv := NormedSpace.fromTangentSpace x v
    let cw := NormedSpace.fromTangentSpace x w
    let U := minkowski4Cvec cu; let V := minkowski4Cvec cv; let W := minkowski4Cvec cw
    have hU := contMDiff_minkowski4Cvec cu; have hV := contMDiff_minkowski4Cvec cv
    have hW := contMDiff_minkowski4Cvec cw
    rw [← ContinuousLinearEquiv.symm_apply_apply (NormedSpace.fromTangentSpace x) u,
      ← ContinuousLinearEquiv.symm_apply_apply (NormedSpace.fromTangentSpace x) v,
      ← ContinuousLinearEquiv.symm_apply_apply (NormedSpace.fromTangentSpace x) w]
    change (cov.curvatureTensor x (U x) (V x)) (W x) = 0
    rw [cov.curvatureTensor_apply x hU hV hW]
    have hcurvOp := CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero lc
      minkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection.torsion minkowski4K (md hU)
      (md hV) (md (lc.contMDiff_apply hU hW)) (md (lc.contMDiff_apply hV hW))
      (md (hK_smooth hW hU)) (md (hK_smooth hW hV))
    have hlc_curv : lc.curvatureOperator U V W x = 0 := by
      rw [← lc.curvatureTensor_apply x hU hV hW, minkowski4_lc_curvatureTensor x]; simp
    have hderivK (a b_ : M4) (c : TangentSpace 𝓘(ℝ, M4) x) : NormedSpace.fromTangentSpace x
        (lc (fun y ↦ minkowski4K y (minkowski4Cvec a y) (minkowski4Cvec b_ y)) x c) =
        (a 0 * b_ 0 * NormedSpace.fromTangentSpace x c 1) • b 1 := by
      let f : M4 → M4 := fun y ↦ ((a 0 * b_ 1 + a 1 * b_ 0) + (a 0 * b_ 0) * p1 y) • b 1
      have hfd : HasFDerivAt f (((a 0 * b_ 0) • p1).smulRight (b 1)) x :=
        (((hasFDerivAt_const _ x).add (p1.hasFDerivAt.const_mul (a 0 * b_ 0))).congr_fderiv
          (by ext v'; simp)).smul_const (b 1)
      have hfdef : ((fun y ↦ minkowski4K y (minkowski4Cvec a y) (minkowski4Cvec b_ y)) :
          M4 → M4) = f := funext fun y ↦ by
        change NormedSpace.fromTangentSpace y (minkowski4K y _ _) = _
        rw [minkowski4K_apply]; congr 1; simp [minkowski4Cvec, p1, EuclideanSpace.proj]; ring
      rw [minkowski4_lc_eq_fderiv _ (hfdef ▸ hfd.differentiableAt) c, hfdef, hfd.fderiv]
      simp [p1, EuclideanSpace.proj]
    change cov.curvatureOperator U V W x = 0
    rw [hcurvOp, hlc_curv, minkowski4_lc_const, minkowski4_lc_const, minkowski4_lc_const]
    simp only [zero_apply, map_zero, sub_zero, zero_add]
    refine (NormedSpace.fromTangentSpace x).injective ?_; simp only [map_zero, map_add, map_sub]
    rw [hderivK _ _ (U x), hderivK _ _ (V x)]; dsimp only [U, V, W, minkowski4Cvec, b]
    simp only [minkowski4K_apply, ContinuousLinearEquiv.apply_symm_apply, PiLp.smul_apply,
      smul_eq_mul, basisFun4_apply]; norm_num
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply]; ring
  have hQ_eval (x : M4) (u v w : TangentSpace 𝓘(ℝ, M4) x) :
      nonmetricityTensor minkowskiMetric4 cov x u v w = -(minkowskiMetric4 x
        (minkowski4K x v u) w + minkowskiMetric4 x v (minkowski4K x w u)) := by
    have hm := minkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection
    rw [nonmetricityTensor_apply, derivBilinearTensor_addOneForm,
      show lc.derivBilinearTensor minkowskiMetric4 x v w u = 0 from by
        rw [hm.derivBilinearTensor_eq_zero]; rfl]; ring
  have hQ_ne (x : M4) : nonmetricityTensor minkowskiMetric4 cov x ≠ 0 := fun h0 ↦ by
    have hval := congr($(h0) (bT x 1) (bT x 1) (bT x 0))
    rw [hQ_eval, minkowskiMetric4_apply, minkowskiMetric4_apply, minkowskiBilin4CLM_apply,
      minkowskiBilin4CLM_apply, minkowski4K_apply, minkowski4K_apply] at hval
    simp only [bT, minkowski4Cvec, ContinuousLinearEquiv.apply_symm_apply, PiLp.smul_apply,
      smul_eq_mul, b, basisFun4_apply] at hval; norm_num at hval
  let ε : Fin 4 → ℝ := ![(-1 : ℝ), 1, 1, 1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  have hb_orth (x : M4) (i j : Fin 4) :
      minkowskiMetric4 x (bT x i) (bT x j) = if i = j then ε i else 0 := by
    rw [minkowskiMetric4_apply, minkowskiBilin4CLM_apply]
    fin_cases i <;> fin_cases j <;> simp [bT, minkowski4Cvec, b, ε]
  let B4 (x : M4) : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, M4) x) :=
    b.toBasis.map (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
  have hB4 (x : M4) (i : Fin 4) : B4 x i = bT x i := rfl
  have htrQ (x : M4) (u : TangentSpace 𝓘(ℝ, M4) x) :
      nonmetricityTrace minkowskiMetric4 cov x u = -2 * NormedSpace.fromTangentSpace x u 0 := by
    rw [nonmetricityTrace_eq_sum_pseudoOrthonormal minkowskiMetric4 cov x (B4 x) ε hε
      (fun i j ↦ by simpa only [hB4] using hb_orth x i j)]
    simp only [hB4, Fin.sum_univ_four, hQ_eval, minkowskiMetric4_apply, minkowskiBilin4CLM_apply,
      minkowski4K_apply, bT, minkowski4Cvec, ContinuousLinearEquiv.apply_symm_apply,
      PiLp.smul_apply, smul_eq_mul, b, basisFun4_apply]; norm_num [ε]; ring
  have hctrQ (x : M4) (w : TangentSpace 𝓘(ℝ, M4) x) :
      nonmetricityCrossTrace minkowskiMetric4 cov x w =
        -NormedSpace.fromTangentSpace x w 0 + x 1 * NormedSpace.fromTangentSpace x w 1 := by
    rw [nonmetricityCrossTrace_eq_sum_pseudoOrthonormal minkowskiMetric4 cov x (B4 x) ε hε
      (fun i j ↦ by simpa only [hB4] using hb_orth x i j)]
    simp only [hB4, Fin.sum_univ_four, hQ_eval, minkowskiMetric4_apply, minkowskiBilin4CLM_apply,
      minkowski4K_apply, bT, minkowski4Cvec, ContinuousLinearEquiv.apply_symm_apply,
      PiLp.smul_apply, smul_eq_mul, b, basisFun4_apply]; norm_num [ε]; ring
  have hξ_eq (x : M4) : NormedSpace.fromTangentSpace x (stgrBoundaryVec minkowskiMetric4 cov x) =
      b 0 - (x 1) • b 1 := by
    rw [show stgrBoundaryVec minkowskiMetric4 cov x = bT x 0 - (x 1) • bT x 1 from
      sub_eq_zero.mp ((minkowskiMetric4.nondegenerate x).1 _ fun w ↦ by
        change minkowskiMetric4 x (stgrBoundaryVec minkowskiMetric4 cov x -
          (bT x 0 - (x 1) • bT x 1)) w = 0
        rw [map_sub, sub_apply, apply_stgrBoundaryVec_apply, htrQ, hctrQ, map_sub, sub_apply,
          map_smul, smul_apply, smul_eq_mul, minkowskiMetric4_apply, minkowskiMetric4_apply,
          minkowskiBilin4CLM_apply, minkowskiBilin4CLM_apply]
        simp only [bT, minkowski4Cvec, ContinuousLinearEquiv.apply_symm_apply, b, basisFun4_apply]
        norm_num; ring)]
    simp [bT, minkowski4Cvec]
  have hξ_ne (x : M4) : stgrBoundaryVec minkowskiMetric4 cov x ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v ↦ NormedSpace.fromTangentSpace x v 0) h0
    rw [hξ_eq] at h00; simp [b] at h00
  have hdiv_ξ (x : M4) : divVec lc (stgrBoundaryVec minkowskiMetric4 cov) x = -1 := by
    have heq : (stgrBoundaryVec minkowskiMetric4 cov : M4 → M4) = fun y ↦ b 0 - p1 y • b 1 :=
      funext hξ_eq
    have hfd : HasFDerivAt (fun y : M4 ↦ b 0 - p1 y • b 1) (-p1.smulRight (b 1)) x := by
      convert (hasFDerivAt_const (b 0) x).sub (p1.hasFDerivAt.smul_const (b 1)) using 1; ext; simp
    have hlc_ξ (u : TangentSpace 𝓘(ℝ, M4) x) :
        NormedSpace.fromTangentSpace x (lc (stgrBoundaryVec minkowskiMetric4 cov) x u) =
          -(NormedSpace.fromTangentSpace x u 1) • b 1 := by
      rw [minkowski4_lc_eq_fderiv (stgrBoundaryVec minkowskiMetric4 cov)
        (heq ▸ hfd.differentiableAt) u, heq, hfd.fderiv]; simp [p1, EuclideanSpace.proj]
    rw [divVec_def, LinearMap.trace_eq_matrix_trace ℝ (B4 x)]
    simp [Matrix.trace, LinearMap.toMatrix_apply, show ∀ i : Fin 4, (B4 x).repr
      (lc (stgrBoundaryVec minkowskiMetric4 cov) x (B4 x i)) i = if i = 1 then -1 else 0 from
      fun i ↦ by
        change b.repr (NormedSpace.fromTangentSpace x
          (lc (stgrBoundaryVec minkowskiMetric4 cov) x (bT x i))) i = _
        rw [hlc_ξ]; fin_cases i <;> simp [bT, minkowski4Cvec, b]]
  have hst : IsSymmetricTeleparallel cov := ⟨htor, hflat⟩
  have hB (x : M4) : boundaryTerm minkowskiMetric4 cov x = 1 := by
    rw [boundaryTerm_eq_neg_divVec minkowskiMetric4 cov hst x, hdiv_ξ]; norm_num
  have hQscal (x : M4) : nonmetricityScalar minkowskiMetric4 cov x = -1 := by
    linarith [hB x, boundaryTerm_eq_sub minkowskiMetric4 cov x,
      minkowskiMetric4.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero lc x
        (minkowski4_lc_curvatureTensor x)]
  exact ⟨cov, inferInstance, hst, hQ_ne, hQscal, hB, hξ_ne⟩
end Witnesses
end PseudoRiemannian
end
