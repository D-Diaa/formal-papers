/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.CliffordFiltration
public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.RadialEquivariance
public import Mathlib.Analysis.Quaternion
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Clifford Curvature Commutator and Filtration Membership

Establishes the Clifford curvature commutator formula
`[R^∇(u, v), c(w)] = c(R^{LC}(u, v) w)` for any smooth covariant derivative `cov` on a
finite-rank vector bundle equipped with a smooth bundle action satisfying the covariant Leibniz
rule with respect to the Levi-Civita connection, deduces membership of `R^∇(u, v)` in degree `2`
of the Berline–Getzler–Vergne Clifford filtration when `c` is a Clifford action, proves preservation
under radial parallel transport conjugation, and provides a non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)` with trivial bundle `Quaternion ℝ`.

## Main declarations

- `TauCeti.curvatureTensor_clifford_commutator`: curvature commutator identity
  `[R^∇(u, v), c(w)] = c(R^{LC}(u, v) w)`.
- `TauCeti.curvatureTensor_mem_cliffordFiltration_two`: degree-2 Clifford filtration membership
  of `cov.curvatureTensor x u v` for a Clifford action `c`.
- `TauCeti.conj_curvatureTensor_mem_cliffordFiltration_two`: degree-2 Clifford filtration
  membership of the radial-parallel-transport conjugate of `cov.curvatureTensor` at `exp_{x₀}(v)`.
- `TauCeti.curvatureTensor_clifford_euclideanSpace_witness`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with trivial bundle `Quaternion ℝ` and `quaternionCliffordAction`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Finset Module Set TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### 1. Curvature commutator and degree-2 Clifford filtration membership -/

section OperatorCommutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private theorem curvatureOperator_clifford_commutator
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    {X Y Z : Π x : M, TangentSpace I x} {σ : Π x : M, V x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hσ : CMDiff ∞ (T% σ)) (x : M) :
    cov.curvatureOperator X Y (fun y ↦ c y (Z y) (σ y)) x -
        c x (Z x) (cov.curvatureOperator X Y σ x) =
      c x ((leviCivitaConnection I M).curvatureOperator X Y Z x) (σ x) := by
  let lc := leviCivitaConnection I M
  let τ : Π y : M, V y := fun y ↦ c y (Z y) (σ y)
  have hc_univ : ∀ {A : Π y : M, TangentSpace I y} {ρ : Π y : M, V y},
      CMDiff ∞ (fun y ↦ (TotalSpace.mk' E y (A y) : TangentBundle I M)) →
      CMDiff ∞ (T% ρ) → CMDiff ∞ (T% (fun y ↦ c y (A y) (ρ y))) :=
    fun hA hρ ↦ contMDiffOn_univ.mp
      (hc_smooth Set.univ isOpen_univ _ _ hA.contMDiffOn hρ.contMDiffOn)
  have hleib_univ : ∀ {A : Π y : M, TangentSpace I y} {ρ : Π y : M, V y},
      CMDiff ∞ (fun y ↦ (TotalSpace.mk' E y (A y) : TangentBundle I M)) →
      CMDiff ∞ (T% ρ) → ∀ y (U : TangentSpace I y),
        cov (fun z ↦ c z (A z) (ρ z)) y U = c y (lc A y U) (ρ y) + c y (A y) (cov ρ y U) :=
    fun hA hρ y U ↦ hc_leibniz Set.univ isOpen_univ _ _ hA.contMDiffOn hρ.contMDiffOn
      y (Set.mem_univ y) U
  have hYZ : CMDiff ∞ (T% (fun y ↦ lc Z y (Y y))) := lc.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% (fun y ↦ lc Z y (X y))) := lc.contMDiff_apply hX hZ
  have hYσ : CMDiff ∞ (T% (fun y ↦ cov σ y (Y y))) := cov.contMDiff_apply hY hσ
  have hXσ : CMDiff ∞ (T% (fun y ↦ cov σ y (X y))) := cov.contMDiff_apply hX hσ
  have hA₁ : CMDiff ∞ (T% (fun y ↦ c y (lc Z y (Y y)) (σ y))) := hc_univ hYZ hσ
  have hB₁ : CMDiff ∞ (T% (fun y ↦ c y (Z y) (cov σ y (Y y)))) := hc_univ hZ hYσ
  have hA₂ : CMDiff ∞ (T% (fun y ↦ c y (lc Z y (X y)) (σ y))) := hc_univ hXZ hσ
  have hB₂ : CMDiff ∞ (T% (fun y ↦ c y (Z y) (cov σ y (X y)))) := hc_univ hZ hXσ
  have hcovY : (fun y ↦ cov τ y (Y y)) =
      (fun y ↦ c y (lc Z y (Y y)) (σ y)) + fun y ↦ c y (Z y) (cov σ y (Y y)) :=
    funext fun y ↦ hleib_univ hZ hσ y (Y y)
  have hcovX : (fun y ↦ cov τ y (X y)) =
      (fun y ↦ c y (lc Z y (X y)) (σ y)) + fun y ↦ c y (Z y) (cov σ y (X y)) :=
    funext fun y ↦ hleib_univ hZ hσ y (X y)
  have htermY : cov (fun y ↦ cov τ y (Y y)) x (X x) =
      c x (lc (fun y ↦ lc Z y (Y y)) x (X x)) (σ x) +
        c x (lc Z x (Y x)) (cov σ x (X x)) +
        (c x (lc Z x (X x)) (cov σ x (Y x)) +
        c x (Z x) (cov (fun y ↦ cov σ y (Y y)) x (X x))) := by
    rw [hcovY, cov.isCovariantDerivativeOnUniv.add (hA₁.mdifferentiable (by simp) x)
      (hB₁.mdifferentiable (by simp) x), add_apply, hleib_univ hYZ hσ x (X x),
      hleib_univ hZ hYσ x (X x)]
  have htermX : cov (fun y ↦ cov τ y (X y)) x (Y x) =
      c x (lc (fun y ↦ lc Z y (X y)) x (Y x)) (σ x) +
        c x (lc Z x (X x)) (cov σ x (Y x)) +
        (c x (lc Z x (Y x)) (cov σ x (X x)) +
        c x (Z x) (cov (fun y ↦ cov σ y (X y)) x (Y x))) := by
    rw [hcovX, cov.isCovariantDerivativeOnUniv.add (hA₂.mdifferentiable (by simp) x)
      (hB₂.mdifferentiable (by simp) x), add_apply, hleib_univ hXZ hσ x (Y x),
      hleib_univ hZ hXσ x (Y x)]
  have htermLie : cov τ x (mlieBracket I X Y x) =
      c x (lc Z x (mlieBracket I X Y x)) (σ x) +
        c x (Z x) (cov σ x (mlieBracket I X Y x)) :=
    hleib_univ hZ hσ x (mlieBracket I X Y x)
  rw [curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply,
    htermY, htermX, htermLie]
  simp only [map_sub, LinearMap.sub_apply]
  abel

end OperatorCommutator

section CurvatureCommutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Clifford curvature commutator formula**: for a smooth covariant derivative `cov` and a
smooth bundle action `c` satisfying the covariant Leibniz rule with respect to the Levi-Civita
connection, the commutator of `cov.curvatureTensor x u v` with `c x w` equals
`c x ((leviCivitaConnection I M).curvatureTensor x u v w)`. -/
theorem curvatureTensor_clifford_commutator
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    (x : M) (u v w : TangentSpace I x) (s : V x) :
    cov.curvatureTensor x u v (c x w s) - c x w (cov.curvatureTensor x u v s) =
      c x ((leviCivitaConnection I M).curvatureTensor x u v w) s := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ s
  have hτ : CMDiff ∞ (T% (fun y ↦ c y (Z y) (σ y))) :=
    contMDiffOn_univ.mp (hc_smooth Set.univ isOpen_univ _ _ hZ.contMDiffOn hσ.contMDiffOn)
  rw [cov.curvatureTensor_apply x hX hY hτ, cov.curvatureTensor_apply x hX hY hσ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ]
  exact curvatureOperator_clifford_commutator cov c hc_smooth hc_leibniz hX hY hZ hσ x

/-- **Degree-2 Clifford filtration membership of curvature**: under a smooth Clifford action `c`
satisfying the covariant Leibniz rule, the curvature endomorphism `cov.curvatureTensor x u v` lies
in degree `2` of `cliffordFiltration (c x)`. -/
theorem curvatureTensor_mem_cliffordFiltration_two
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_cliff : ∀ x : M, IsCliffordAction (c x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    (x : M) (u v : TangentSpace I x) :
    (cov.curvatureTensor x u v : Module.End ℝ (V x)) ∈ cliffordFiltration (c x) 2 := by
  refine mem_cliffordFiltration_two_of_commutator_eq (hc_cliff x)
    ((isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg x u v) fun w ↦ ?_
  ext s
  exact curvatureTensor_clifford_commutator cov c hc_smooth hc_leibniz x u v w s

end CurvatureCommutator

/-! ### 2. Radial-parallel-transport conjugation of curvature -/

section RadialConjugation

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

/-- Radial-parallel-transport conjugation maps the curvature endomorphism
`cov.curvatureTensor (exp_{x₀} v) X Y` into degree `2` of `cliffordFiltration (c x₀)`. -/
theorem conj_curvatureTensor_mem_cliffordFiltration_two
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_cliff : ∀ x : M, IsCliffordAction (c x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    (x₀ : M) (v : TangentSpace I x₀)
    (hcover_TM : HasRadialFrameCover I E (TangentSpace I) x₀ v)
    (hcover_V : HasRadialFrameCover I F V x₀ v)
    (X Y : TangentSpace I (riemannianExp I M x₀ v)) :
    (radialParallelBundle cov hcov x₀ v).symm.toLinearMap.comp
        ((cov.curvatureTensor (riemannianExp I M x₀ v) X Y).comp
          (radialParallelBundle cov hcov x₀ v).toLinearMap) ∈
      cliffordFiltration (c x₀) 2 := by
  have hinter : ∀ (w : TangentSpace I x₀) (s : V x₀),
      (radialParallelBundle cov hcov x₀ v).toLinearEquiv (c x₀ w s) =
        c (riemannianExp I M x₀ v)
          ((radialParallelBundle (leviCivitaConnection I M)
            (isMetricCompatible_leviCivitaConnection I) x₀ v).toLinearEquiv w)
          ((radialParallelBundle cov hcov x₀ v).toLinearEquiv s) :=
    fun w s ↦ radialParallelBundle_intertwine_clifford cov hcov c hc_smooth hc_leibniz
      x₀ v hcover_TM hcover_V w s
  exact conj_mem_cliffordFiltration
    (radialParallelBundle cov hcov x₀ v).toLinearEquiv
    (radialParallelBundle (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) x₀ v).toLinearEquiv
    hinter
    (curvatureTensor_mem_cliffordFiltration_two cov c hc_cliff hc_smooth hc_leibniz
      (riemannianExp I M x₀ v) X Y)

end RadialConjugation

/-! ### 3. Non-vacuity witness on Euclidean space -/

section Witness

private theorem trivial_covariantDerivative_isMetricCompatible :
    (CovariantDerivative.trivial (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (M := EuclideanSpace ℝ (Fin 2)) (Quaternion ℝ)).IsMetricCompatible := by
  rw [_root_.CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have hσ' : DifferentiableAt ℝ (σ : EuclideanSpace ℝ (Fin 2) → Quaternion ℝ) x := by
    have hm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Quaternion ℝ) σ x := by
      simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hσ
    exact mdifferentiableAt_iff_differentiableAt.mp hm
  have hτ' : DifferentiableAt ℝ (τ : EuclideanSpace ℝ (Fin 2) → Quaternion ℝ) x := by
    have hm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Quaternion ℝ) τ x := by
      simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hτ
    exact mdifferentiableAt_iff_differentiableAt.mp hm
  have hid := (hσ'.hasFDerivAt.inner ℝ hτ'.hasFDerivAt).fderiv
  have hcomp := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
    L (NormedSpace.fromTangentSpace x (X x))) hid
  simpa only [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, real_inner_comm (σ x),
    add_comm] using hcomp

private theorem quaternionCliffordAction_smooth_and_leibniz :
    let E := EuclideanSpace ℝ (Fin 2)
    let I := 𝓘(ℝ, E)
    let cov := CovariantDerivative.trivial (I := I) (M := E) (Quaternion ℝ)
    let c : ∀ x : E, TangentSpace I x →ₗ[ℝ] Module.End ℝ (Bundle.Trivial E (Quaternion ℝ) x) :=
      fun _ ↦ quaternionCliffordAction
    (∀ (W : Set E), IsOpen W → ∀ (Y : Π x : E, TangentSpace I x)
        (σ : Π x : E, Bundle.Trivial E (Quaternion ℝ) x),
        ContMDiffOn I I.tangent ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I E)) W →
        ContMDiffOn I (I.prod 𝓘(ℝ, Quaternion ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (Quaternion ℝ) x (σ x)) W →
        ContMDiffOn I (I.prod 𝓘(ℝ, Quaternion ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (Quaternion ℝ) x (c x (Y x) (σ x))) W) ∧
      (∀ (W : Set E), IsOpen W → ∀ (Y : Π x : E, TangentSpace I x)
        (σ : Π x : E, Bundle.Trivial E (Quaternion ℝ) x),
        ContMDiffOn I I.tangent ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I E)) W →
        ContMDiffOn I (I.prod 𝓘(ℝ, Quaternion ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (Quaternion ℝ) x (σ x)) W →
        ∀ x ∈ W, ∀ X : TangentSpace I x,
          cov (fun y ↦ c y (Y y) (σ y)) x X =
            c x (leviCivitaConnection I E Y x X) (σ x) + c x (Y x) (cov σ x X)) := by
  intro E I cov c
  let B : E →L[ℝ] Quaternion ℝ →L[ℝ] Quaternion ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ LinearMap.toContinuousLinearMap (quaternionCliffordAction v)
        map_add' := fun u v ↦
          ContinuousLinearMap.coe_injective (map_add quaternionCliffordAction u v)
        map_smul' := fun r v ↦
          ContinuousLinearMap.coe_injective (map_smul quaternionCliffordAction r v) }
  constructor
  · intro W _ Y σ hY hσ x hx
    let Y₀ : E → E := fun y ↦ Y y
    let σ₀ : E → Quaternion ℝ := fun y ↦ σ y
    have hY' : ContDiffWithinAt ℝ ∞ Y₀ W x :=
      contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mp (hY x hx)
    have hσ' : ContDiffWithinAt ℝ ∞ σ₀ W x := by
      have hm : ContMDiffWithinAt I 𝓘(ℝ, Quaternion ℝ) ∞ σ₀ W x := by
        simpa only [contMDiffWithinAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.trivialization_apply] using hσ x hx
      exact contMDiffWithinAt_iff_contDiffWithinAt.mp hm
    have hcomp : ContDiffWithinAt ℝ ∞ (fun y : E ↦ B (Y₀ y) (σ₀ y)) W x :=
      B.isBoundedBilinearMap.contDiff.contDiffAt.comp_contDiffWithinAt x (hY'.prodMk hσ')
    change ContMDiffWithinAt I (I.prod 𝓘(ℝ, Quaternion ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (Quaternion ℝ) y (B (Y₀ y) (σ₀ y))) W x
    simpa only [contMDiffWithinAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hcomp.contMDiffWithinAt
  · intro W hW Y σ hY hσ x hx X
    let Y₀ : E → E := fun y ↦ Y y
    let σ₀ : E → Quaternion ℝ := fun y ↦ σ y
    let X₀ : E := tangentSpaceCastModel I x X
    have hY' : DifferentiableAt ℝ Y₀ x := by
      have hm : MDifferentiableAt I I.tangent
          (fun y ↦ (TotalSpace.mk' E y (Y y) : TangentBundle I E)) x :=
        ((hY x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
      exact mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hm
    have hσ' : DifferentiableAt ℝ σ₀ x := by
      have hm : MDifferentiableAt I (I.prod 𝓘(ℝ, Quaternion ℝ))
          (fun y ↦ TotalSpace.mk' (Quaternion ℝ) y (σ y)) x :=
        ((hσ x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
      have hsec : MDifferentiableAt I 𝓘(ℝ, Quaternion ℝ) σ₀ x := by
        simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.trivialization_apply] using hm
      exact mdifferentiableAt_iff_differentiableAt.mp hsec
    have hfd := (B.isBoundedBilinearMap.hasFDerivAt (Y₀ x, σ₀ x)).comp x
      (hY'.hasFDerivAt.prodMk hσ'.hasFDerivAt)
    have hf : fderiv ℝ (fun y : E ↦ B (Y₀ y) (σ₀ y)) x X₀ =
        B (fderiv ℝ Y₀ x X₀) (σ₀ x) + B (Y₀ x) (fderiv ℝ σ₀ x X₀) := by
      change fderiv ℝ ((fun p : E × Quaternion ℝ ↦ B p.1 p.2) ∘ fun y ↦ (Y₀ y, σ₀ y)) x X₀ = _
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv_apply]
      rw [add_comm]
    have hlc : (leviCivitaConnection I E Y x X : E) = fderiv ℝ Y₀ x X₀ :=
      leviCivitaConnection_eq_fderiv_model_space (F := E) hY' X₀
    have hcov_lhs : cov (fun y ↦ c y (Y y) (σ y)) x X =
        fderiv ℝ (fun y : E ↦ B (Y₀ y) (σ₀ y)) x X₀ := by
      change CovariantDerivative.trivial (I := I) (M := E) (Quaternion ℝ)
          (fun y ↦ B (Y₀ y) (σ₀ y)) x X = _
      rw [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv]
      rfl
    have hcov_rhs : cov σ x X = fderiv ℝ σ₀ x X₀ := by
      rw [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv]
      rfl
    rw [hcov_lhs, hf, ← hlc, hcov_rhs]
    rfl

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with the trivial bundle `Quaternion ℝ`,
showing that the hypotheses and conclusions of `curvatureTensor_clifford_commutator`,
`curvatureTensor_mem_cliffordFiltration_two`, and `conj_curvatureTensor_mem_cliffordFiltration_two`
are jointly inhabited. -/
theorem curvatureTensor_clifford_euclideanSpace_witness
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀)
    (X Y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x₀ v)) :
    let E := EuclideanSpace ℝ (Fin 2)
    let I := 𝓘(ℝ, E)
    let cov := CovariantDerivative.trivial (I := I) (M := E) (Quaternion ℝ)
    let c : ∀ x : E, TangentSpace I x →ₗ[ℝ] Module.End ℝ (Bundle.Trivial E (Quaternion ℝ) x) :=
      fun _ ↦ quaternionCliffordAction
    ∃ hcov : cov.IsMetricCompatible,
      (radialParallelBundle cov hcov x₀ v).symm.toLinearMap.comp
          ((cov.curvatureTensor (riemannianExp I E x₀ v) X Y).comp
            (radialParallelBundle cov hcov x₀ v).toLinearMap) ∈
        cliffordFiltration (c x₀) 2 := by
  intro E I cov c
  have hcov : cov.IsMetricCompatible := trivial_covariantDerivative_isMetricCompatible
  obtain ⟨hc_smooth, hc_leibniz⟩ := quaternionCliffordAction_smooth_and_leibniz
  have hc_cliff : ∀ x : E, IsCliffordAction (c x) := fun _ ↦ by
    rw [isCliffordAction_def]
    intro u w
    exact (isCliffordAction_def _).mp isCliffordAction_quaternionCliffordAction (u : E) (w : E)
  have hcover_TM : HasRadialFrameCover I E (TangentSpace I) x₀ v :=
    hasRadialFrameCover_euclideanSpace x₀ v
  have hcover_V : HasRadialFrameCover I (Quaternion ℝ) (Bundle.Trivial E (Quaternion ℝ)) x₀ v := by
    let b := stdOrthonormalBasis ℝ (Quaternion ℝ)
    rw [hasRadialFrameCover_def]
    refine ⟨Set.univ, fun a _ ↦ b a, isOpen_univ,
      ⟨fun _ ↦ b.toBasis.linearIndependent, fun _ ↦ by
          change ⊤ ≤ Submodule.span ℝ (Set.range (b : _ → Quaternion ℝ))
          rw [← b.coe_toBasis, b.toBasis.span_eq],
        fun a x _ ↦ by
          change ContMDiffWithinAt I (I.prod 𝓘(ℝ, Quaternion ℝ)) ∞
            (fun y ↦ TotalSpace.mk' (Quaternion ℝ) y (b a)) Set.univ x
          simpa only [contMDiffWithinAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
            Bundle.Trivial.trivialization_apply] using
            (contMDiffWithinAt_const : ContMDiffWithinAt I 𝓘(ℝ, Quaternion ℝ) ∞
              (fun _ : E ↦ b a) Set.univ x)⟩,
      fun _ _ ↦ b.orthonormal,
      fun _ _ ↦ ⟨by rw [expDomain_model_space]; exact Set.mem_univ _, Set.mem_univ _⟩⟩
  exact ⟨hcov, conj_curvatureTensor_mem_cliffordFiltration_two cov hcov c hc_cliff
    hc_smooth hc_leibniz x₀ v hcover_TM hcover_V X Y⟩

end Witness

end TauCeti

end
