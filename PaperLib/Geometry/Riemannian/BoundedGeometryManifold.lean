module

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.IteratedCurvatureBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness

import Mathlib.Topology.Connected.Clopen
import TauCeti.Geometry.Manifold.Riemannian.Convex
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Radius

/-!
# Riemannian Manifolds of $k$-Bounded and Bounded Geometry

Reusable Riemannian bounded-geometry theory built on `TauCeti.Manifold.injectivityRadius` and
`CovariantDerivative.iteratedCovariantDeriv`:
1. **Multilinear fiber evaluation & iterated covariant derivatives of curvature**
   (`CovariantDerivative.evalIteratedHomFiber`, `CovariantDerivative.iteratedCurvatureDeriv`,
   `CovariantDerivative.contMDiff_iteratedCurvatureDeriv`,
   `CovariantDerivative.evalIteratedCurvatureDeriv`).
2. **Uniform curvature-derivative bounds, $k$-bounded geometry, and bounded geometry**
   (`RiemannianGeometry.HasBoundedCurvatureDeriv`, `RiemannianGeometry.HasKBoundedGeometry`,
   `RiemannianGeometry.HasBoundedGeometryManifold`, `RiemannianGeometry.HasKBoundedGeometry.mono`,
   `RiemannianGeometry.hasBoundedGeometryManifold_iff_forall_hasKBoundedGeometry`).
3. **Compact manifolds & flat spaces have bounded geometry, plus separating counterexample**
   (`RiemannianGeometry.hasBoundedCurvatureDeriv_of_compactSpace`,
   `RiemannianGeometry.hasKBoundedGeometry_of_compactSpace`,
   `RiemannianGeometry.hasBoundedGeometryManifold_of_compactSpace`,
   `RiemannianGeometry.injectivityRadius_model_space_eq_top`,
   `RiemannianGeometry.hasBoundedGeometryManifold_model_space`,
   `RiemannianGeometry.shrinkingBallsOpen`,
   `RiemannianGeometry.injectivityRadius_shrinkingBallsOpen_eq_zero`,
   `RiemannianGeometry.not_hasBoundedGeometryManifold_shrinkingBallsOpen`).

## Main declarations

* `CovariantDerivative.evalIteratedHomFiber`, `CovariantDerivative.iteratedCurvatureDeriv`,
  `CovariantDerivative.contMDiff_iteratedCurvatureDeriv`,
  `CovariantDerivative.evalIteratedCurvatureDeriv`
* `RiemannianGeometry.HasBoundedCurvatureDeriv`, `RiemannianGeometry.HasKBoundedGeometry`,
  `RiemannianGeometry.HasBoundedGeometryManifold`, `RiemannianGeometry.HasKBoundedGeometry.mono`,
  `RiemannianGeometry.hasBoundedGeometryManifold_iff_forall_hasKBoundedGeometry`
* `RiemannianGeometry.hasBoundedCurvatureDeriv_of_compactSpace`,
  `RiemannianGeometry.hasKBoundedGeometry_of_compactSpace`,
  `RiemannianGeometry.hasBoundedGeometryManifold_of_compactSpace`
* `RiemannianGeometry.injectivityRadius_model_space_eq_top`,
  `RiemannianGeometry.hasBoundedGeometryManifold_model_space`,
  `RiemannianGeometry.shrinkingBallsOpen`,
  `RiemannianGeometry.injectivityRadius_shrinkingBallsOpen_eq_zero`,
  `RiemannianGeometry.not_hasBoundedGeometryManifold_shrinkingBallsOpen`
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
  TopologicalSpace
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  Topology

noncomputable section

/-! ### 1. Multilinear fiber evaluation & iterated covariant derivatives of curvature -/

namespace CovariantDerivative

section EvalIteratedHom

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {W : M → Type u}
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- Recursive evaluation of an `m`-fold iterated continuous linear bundle map
`T : iteratedHomFiber I W m x` on `u : Fin m → TangentSpace I x`, landing in `W x`. -/
def evalIteratedHomFiber :
    ∀ (m : ℕ) {x : M}, iteratedHomFiber I W m x → (Fin m → TangentSpace I x) → W x
  | 0, _, T, _ => T
  | m + 1, x, T, u =>
    evalIteratedHomFiber m
      ((T : TangentSpace I x →L[ℝ] iteratedHomFiber I W m x) (u 0))
      (fun i ↦ u i.succ)

/-- Base case `m = 0` of `evalIteratedHomFiber`. -/
@[simp]
theorem evalIteratedHomFiber_zero {x : M} (T : iteratedHomFiber I W 0 x)
    (u : Fin 0 → TangentSpace I x) :
    evalIteratedHomFiber (I := I) (W := W) 0 T u = T := by rfl

/-- Successor step `m + 1` of `evalIteratedHomFiber`. -/
@[simp]
theorem evalIteratedHomFiber_succ (m : ℕ) {x : M} (T : iteratedHomFiber I W (m + 1) x)
    (u : Fin (m + 1) → TangentSpace I x) :
    evalIteratedHomFiber (I := I) (W := W) (m + 1) T u =
      evalIteratedHomFiber (I := I) (W := W) m
        ((T : TangentSpace I x →L[ℝ] iteratedHomFiber I W m x) (u 0))
        (fun i ↦ u i.succ) := by rfl

/-- Evaluating the zero section in `iteratedHomFiber I W m x` gives `0`. -/
@[simp]
theorem evalIteratedHomFiber_zero_section :
    ∀ (m : ℕ) {x : M} (u : Fin m → TangentSpace I x),
      evalIteratedHomFiber (I := I) (W := W) m (0 : iteratedHomFiber I W m x) u = 0
  | 0, _, _ => rfl
  | m + 1, x, u => by
    rw [evalIteratedHomFiber_succ]
    change evalIteratedHomFiber m
      ((0 : TangentSpace I x →L[ℝ] iteratedHomFiber I W m x) (u 0)) (fun i ↦ u i.succ) = 0
    rw [_root_.zero_apply, evalIteratedHomFiber_zero_section m]

end EvalIteratedHom

section IteratedCurvature

universe u v w

private lemma zero_apply_covariantDerivative
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : M → Type u} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
    (covW : _root_.CovariantDerivative I G W) :
    covW (0 : Π x : M, W x) = 0 := by
  funext x
  ext v
  have h0 : MDiffAt (T% (0 : Π y : M, W y)) x := by
    have hz : (fun y ↦ TotalSpace.mk' G y ((0 : Π z : M, W z) y)) = zeroSection G W := rfl
    rw [hz]
    exact (Bundle.contMDiff_zeroSection (IB := I) (𝕜 := ℝ) (n := ∞) (F := G) (E := W) x)
      |>.mdifferentiableAt (by simp)
  have hadd : covW ((0 : Π y : M, W y) + 0) x v =
      covW (0 : Π y : M, W y) x v + covW (0 : Π y : M, W y) x v := by
    rw [covW.isCovariantDerivativeOnUniv.add h0 h0]; rfl
  rw [add_zero] at hadd
  have hsub := congrArg (· - covW (0 : Π y : M, W y) x v) hadd
  simp only [sub_self, add_sub_cancel_right] at hsub
  exact hsub.symm

private lemma iteratedCovariantDeriv_zero_section
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type u} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) :
    ∀ m : ℕ, iteratedCovariantDeriv cov covT m (0 : Π x : M, V x) = 0
  | 0 => rfl
  | m + 1 => by
    rw [iteratedCovariantDeriv_succ, iteratedCovariantDeriv_zero_section cov covT m]
    exact zero_apply_covariantDerivative (iteratedHomCov cov covT m)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

private def curvatureIteratedSection (x : M) :
    iteratedHomFiber I (TangentSpace I) 3 x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ (iteratedHomFiber I (TangentSpace I) 1 x) :=
    inferInstanceAs (FiniteDimensional ℝ (TangentSpace I x →L[ℝ] TangentSpace I x))
  let _ : FiniteDimensional ℝ (iteratedHomFiber I (TangentSpace I) 2 x) :=
    inferInstanceAs (FiniteDimensional ℝ
      (TangentSpace I x →L[ℝ] iteratedHomFiber I (TangentSpace I) 1 x))
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((cov.curvatureTensor x).compr₂ LinearMap.toContinuousLinearMap.toLinearMap))

private lemma curvatureIteratedSection_apply (x : M) (u v w : TangentSpace I x) :
    evalIteratedHomFiber (I := I) (W := TangentSpace I) 3
      (cov.curvatureIteratedSection x) ![u, v, w] =
      cov.curvatureTensor x u v w := by
  rfl

private lemma contMDiff_curvatureIteratedSection :
    ContMDiff I (I.prod 𝓘(ℝ, iteratedHomModel E E 3)) ∞
      (fun x ↦ TotalSpace.mk' (iteratedHomModel E E 3)
        (E := iteratedHomFiber I (TangentSpace I) 3) x
        (cov.curvatureIteratedSection x)) := by
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  apply (TauCeti.Manifold.contMDiff_hom_iff
    (F := E) (V := fun x : M ↦ TangentSpace I x)
    (G := iteratedHomModel E E 2) (W := iteratedHomFiber I (TangentSpace I) 2) _).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff
    (F := E) (V := fun x : M ↦ TangentSpace I x)
    (G := iteratedHomModel E E 1) (W := iteratedHomFiber I (TangentSpace I) 1) _).2
  intro Y hY
  apply (TauCeti.Manifold.contMDiff_hom_iff
    (F := E) (V := fun x : M ↦ TangentSpace I x)
    (G := E) (W := fun x : M ↦ TangentSpace I x) _).2
  intro σ hσ
  convert cov.contMDiff_curvatureOperator hX hY hσ using 1
  funext x
  congr 1
  rw [← curvatureTensor_apply cov x hX hY hσ]
  rfl

/-- The `m`-th iterated covariant derivative `∇^m R` of the `(1, 3)` curvature tensor, as a
section of `iteratedHomFiber I (iteratedHomFiber I (TangentSpace I) 3) m`. -/
def iteratedCurvatureDeriv (m : ℕ) :
    Π x : M, iteratedHomFiber I (iteratedHomFiber I (TangentSpace I) 3) m x :=
  iteratedCovariantDeriv (F := iteratedHomModel E E 3)
    (V := iteratedHomFiber I (TangentSpace I) 3)
    (iteratedHomCov (F := E) (V := TangentSpace I) cov cov 3) cov m
    cov.curvatureIteratedSection

/-- Smoothness (`C^∞`) of the `m`-th iterated covariant derivative `∇^m R`. -/
theorem contMDiff_iteratedCurvatureDeriv (m : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, iteratedHomModel E (iteratedHomModel E E 3) m)) ∞
      (fun x ↦ TotalSpace.mk' (iteratedHomModel E (iteratedHomModel E E 3) m) x
        (cov.iteratedCurvatureDeriv m x)) :=
  contMDiff_iteratedCovariantDeriv
    (F := iteratedHomModel E E 3) (V := iteratedHomFiber I (TangentSpace I) 3)
    (iteratedHomCov (F := E) (V := TangentSpace I) cov cov 3) cov
    cov.contMDiff_curvatureIteratedSection m

/-- Pointwise evaluation `(∇^m_{u_0, …, u_{m-1}} R)(v_1, v_2) v_3 ∈ T_x M` of the `m`-th covariant
derivative of curvature. -/
def evalIteratedCurvatureDeriv (m : ℕ) (x : M) (u : Fin m → TangentSpace I x)
    (v₁ v₂ v₃ : TangentSpace I x) : TangentSpace I x :=
  evalIteratedHomFiber (I := I) (W := TangentSpace I) 3
    (evalIteratedHomFiber (I := I) (W := iteratedHomFiber I (TangentSpace I) 3) m
      (cov.iteratedCurvatureDeriv m x) u)
    ![v₁, v₂, v₃]

/-- At order `0`, `evalIteratedCurvatureDeriv 0` evaluates the curvature tensor itself. -/
@[simp]
theorem evalIteratedCurvatureDeriv_zero (x : M) (u : Fin 0 → TangentSpace I x)
    (v₁ v₂ v₃ : TangentSpace I x) :
    cov.evalIteratedCurvatureDeriv 0 x u v₁ v₂ v₃ = cov.curvatureTensor x v₁ v₂ v₃ := by
  rfl

/-- When `cov.curvatureTensor` vanishes identically, all iterated covariant derivatives `∇^m R`
evaluate to zero. -/
theorem evalIteratedCurvatureDeriv_eq_zero_of_curvatureTensor_eq_zero
    (h0 : ∀ (x : M) (v₁ v₂ v₃ : TangentSpace I x), cov.curvatureTensor x v₁ v₂ v₃ = 0)
    (m : ℕ) (x : M) (u : Fin m → TangentSpace I x) (v₁ v₂ v₃ : TangentSpace I x) :
    cov.evalIteratedCurvatureDeriv m x u v₁ v₂ v₃ = 0 := by
  have hR0 : cov.curvatureIteratedSection = 0 := by
    funext y
    refine ContinuousLinearMap.ext fun a ↦
      ContinuousLinearMap.ext fun b ↦
        ContinuousLinearMap.ext fun c ↦ ?_
    exact h0 y a b c
  have hm0 : cov.iteratedCurvatureDeriv m = 0 := by
    unfold iteratedCurvatureDeriv
    rw [hR0]
    exact iteratedCovariantDeriv_zero_section _ _ m
  unfold evalIteratedCurvatureDeriv
  rw [hm0, Pi.zero_apply, evalIteratedHomFiber_zero_section, evalIteratedHomFiber_zero_section]

end IteratedCurvature

end CovariantDerivative

/-! ### 2. $k$-bounded geometry, bounded geometry, and compactness / flat-space theorems -/

namespace RiemannianGeometry

section BoundedGeometryDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold `(M, g)` has **uniformly bounded `m`-th covariant derivative of
curvature** (`|∇^m R| ≤ C`) if the multilinear operator norm of `∇^m R` on unit tangent vectors is
uniformly bounded across `M`. -/
def HasBoundedCurvatureDeriv (m : ℕ) : Prop :=
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (u : Fin m → TangentSpace I x) (v₁ v₂ v₃ : TangentSpace I x),
    (∀ i, ‖u i‖ ≤ 1) → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ‖v₃‖ ≤ 1 →
      ‖(leviCivitaConnection I M).evalIteratedCurvatureDeriv m x u v₁ v₂ v₃‖ ≤ C

/-- Definitional unfolding of `HasBoundedCurvatureDeriv`. -/
theorem hasBoundedCurvatureDeriv_iff {m : ℕ} :
    HasBoundedCurvatureDeriv I M m ↔
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (u : Fin m → TangentSpace I x) (v₁ v₂ v₃ : TangentSpace I x),
        (∀ i, ‖u i‖ ≤ 1) → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ‖v₃‖ ≤ 1 →
          ‖(leviCivitaConnection I M).evalIteratedCurvatureDeriv m x u v₁ v₂ v₃‖ ≤ C := by rfl

/-- A smooth Riemannian manifold `(M, g)` has **`k$-bounded geometry** if its global injectivity
radius is strictly positive (`0 < injectivityRadius I M`) and `∇^m R` is uniformly bounded on `M`
for every `0 ≤ m ≤ k`. -/
structure HasKBoundedGeometry (k : ℕ) : Prop where
  /-- Strictly positive global injectivity radius. -/
  injectivityRadius_pos : 0 < injectivityRadius I M
  /-- Uniform operator-norm bounds on `∇^m R` for all `m ≤ k`. -/
  bounded_curvatureDeriv : ∀ m ≤ k, HasBoundedCurvatureDeriv I M m

/-- A smooth Riemannian manifold `(M, g)` has **bounded geometry** (`∞`-bounded geometry) if its
global injectivity radius is strictly positive and `∇^m R` is uniformly bounded on `M` for all
`m : ℕ`. -/
structure HasBoundedGeometryManifold : Prop where
  /-- Strictly positive global injectivity radius. -/
  injectivityRadius_pos : 0 < injectivityRadius I M
  /-- Uniform operator-norm bounds on `∇^m R` for every order `m : ℕ`. -/
  bounded_curvatureDeriv : ∀ m : ℕ, HasBoundedCurvatureDeriv I M m

variable {I M}

/-- Monotonicity of `$k$-bounded geometry` in the order `k`. -/
theorem HasKBoundedGeometry.mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : HasKBoundedGeometry I M k₂) : HasKBoundedGeometry I M k₁ :=
  ⟨h.injectivityRadius_pos, fun m hm ↦ h.bounded_curvatureDeriv m (hm.trans hle)⟩

/-- `M` has bounded geometry if and only if `M` has `k`-bounded geometry for every `k : ℕ`. -/
theorem hasBoundedGeometryManifold_iff_forall_hasKBoundedGeometry :
    HasBoundedGeometryManifold I M ↔ ∀ k : ℕ, HasKBoundedGeometry I M k :=
  ⟨fun h _ ↦ ⟨h.injectivityRadius_pos, fun m _ ↦ h.bounded_curvatureDeriv m⟩,
   fun h ↦ ⟨(h 0).injectivityRadius_pos, fun m ↦ (h m).bounded_curvatureDeriv m le_rfl⟩⟩

/-- Projection from `HasBoundedGeometryManifold` to `HasKBoundedGeometry` at any order `k`. -/
theorem HasBoundedGeometryManifold.hasKBoundedGeometry (h : HasBoundedGeometryManifold I M)
    (k : ℕ) : HasKBoundedGeometry I M k :=
  hasBoundedGeometryManifold_iff_forall_hasKBoundedGeometry.mp h k

end BoundedGeometryDefs

/-! ### 3. Compact smooth boundaryless Riemannian manifolds have bounded geometry -/

section CompactBoundedGeometry

universe u v w p_u

private lemma continuousOn_evalIteratedHomFiber
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : M → Type u} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
    {P : Type p_u} [TopologicalSpace P] {s : Set P} {b : P → M} :
    ∀ (m : ℕ) {T : Π p : P, iteratedHomFiber I W m (b p)}
      (_ : ContinuousOn
        (fun p ↦ TotalSpace.mk' (iteratedHomModel E G m) (b p) (T p)) s)
      {u : Fin m → Π p : P, TangentSpace I (b p)}
      (_ : ∀ i, ContinuousOn (fun p ↦ TotalSpace.mk' E (b p) (u i p)) s),
      ContinuousOn (fun p ↦ TotalSpace.mk' G (b p)
        (evalIteratedHomFiber (I := I) (W := W) m (T p) (fun i ↦ u i p))) s
  | 0, _, hT, _, _ => hT
  | m + 1, T, hT, u, hu => by
    have hstep : ContinuousOn
        (fun p ↦ TotalSpace.mk' (iteratedHomModel E G m)
          (E := iteratedHomFiber I W m) (b p)
          ((T p : TangentSpace I (b p) →L[ℝ] iteratedHomFiber I W m (b p)) (u 0 p))) s :=
      hT.clm_bundle_apply (F₁ := E) (F₂ := iteratedHomModel E G m)
        (E₁ := TangentSpace I) (E₂ := iteratedHomFiber I W m) (hu 0)
    exact continuousOn_evalIteratedHomFiber m hstep (fun i ↦ hu i.succ)

private lemma exists_nhds_prod_compact_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {K : Set Y} {f : X × Y → ℝ} {x₀ : X}
    (hs : s ∈ 𝓝 x₀) (hK : IsCompact K) (hf : ContinuousOn f (s ×ˢ univ)) :
    ∃ U ∈ 𝓝 x₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ K, f (x, y) ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨univ, univ_mem, 0, le_rfl, fun _ _ _ hy ↦ False.elim hy⟩
  obtain ⟨s₀, hs₀s, hs₀open, hx₀s₀⟩ := mem_nhds_iff.mp hs
  have hpoint : ∀ y ∈ K, ∃ U_y V_y, IsOpen U_y ∧ x₀ ∈ U_y ∧ U_y ⊆ s₀ ∧
      IsOpen V_y ∧ y ∈ V_y ∧ ∀ x ∈ U_y, ∀ z ∈ V_y, f (x, z) ≤ |f (x₀, y)| + 1 := by
    intro y _
    have hcontAt : ContinuousAt f (x₀, y) :=
      (hf (x₀, y) ⟨hs₀s hx₀s₀, mem_univ y⟩).continuousAt
        (mem_nhds_prod_iff.mpr ⟨s, hs, univ, univ_mem, Subset.rfl⟩)
    have hev : {p : X × Y | f p < |f (x₀, y)| + 1} ∈ 𝓝 (x₀, y) :=
      hcontAt.eventually (Iio_mem_nhds (by linarith [le_abs_self (f (x₀, y))]))
    obtain ⟨U₁, hU₁, V₁, hV₁, hsub⟩ := mem_nhds_prod_iff.mp hev
    obtain ⟨U₂, hU₂sub, hU₂open, hx₀U₂⟩ := mem_nhds_iff.mp hU₁
    obtain ⟨V₂, hV₂sub, hV₂open, hyV₂⟩ := mem_nhds_iff.mp hV₁
    refine ⟨U₂ ∩ s₀, V₂, hU₂open.inter hs₀open, ⟨hx₀U₂, hx₀s₀⟩, inter_subset_right,
      hV₂open, hyV₂, fun x hx z hz ↦ (hsub ⟨hU₂sub hx.1, hV₂sub hz⟩).le⟩
  choose! U_y V_y hUopen hx₀U _ hVopen hyV hbound using hpoint
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover V_y fun y hy ↦ (hVopen y hy).mem_nhds (hyV y hy)
  have htne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨y₀, hy₀⟩ := hKne
      exact False.elim (by simpa using hKt hy₀)
    · exact hne
  refine ⟨⋂ y ∈ t, U_y y, (biInter_finset_mem t).mpr fun y hy ↦
    (hUopen y (htK y hy)).mem_nhds (hx₀U y (htK y hy)),
    t.sup' htne (fun y ↦ |f (x₀, y)| + 1), ?_, ?_⟩
  · obtain ⟨y₀, hy₀⟩ := htne
    exact (by positivity : (0 : ℝ) ≤ |f (x₀, y₀)| + 1).trans
      (Finset.le_sup' (fun z ↦ |f (x₀, z)| + 1) hy₀)
  · intro x hx y hy
    obtain ⟨y₁, hy₁t, hyV₁⟩ := mem_iUnion₂.mp (hKt hy)
    have hxU₁ : x ∈ U_y y₁ := (mem_iInter₂.mp hx) y₁ hy₁t
    exact (hbound y₁ (htK y₁ hy₁t) x hxU₁ y hyV₁).trans
      (Finset.le_sup' (fun z ↦ |f (x₀, z)| + 1) hy₁t)

/-- On any compact smooth Riemannian manifold, `∇^m R` is uniformly bounded in operator norm for
every `m : ℕ`. -/
theorem hasBoundedCurvatureDeriv_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] (m : ℕ) :
    HasBoundedCurvatureDeriv I M m := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  rcases isEmpty_or_nonempty M with hEmp | hNe
  · exact ⟨0, le_rfl, fun x ↦ isEmptyElim x⟩
  have hlocal : ∀ b : M, ∃ U ∈ 𝓝 b, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ U, ∀ (u : Fin m → TangentSpace I y) (v₁ v₂ v₃ : TangentSpace I y),
        (∀ i, ‖u i‖ ≤ 1) → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ‖v₃‖ ≤ 1 →
          ‖(leviCivitaConnection I M).evalIteratedCurvatureDeriv m y u v₁ v₂ v₃‖ ≤ C := by
    intro b
    let e := trivializationAt E (TangentSpace I) b
    have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) b
    obtain ⟨R, hRpos, hRbound⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) b
    let Param := (Fin m → E) × (Fin 3 → E)
    have hsymm_cont : ∀ (g : M × Param → E), Continuous g →
        ContinuousOn (fun p : M × Param ↦ TotalSpace.mk' E p.1 (e.symm p.1 (g p)))
          (e.baseSet ×ˢ univ) := fun g hg ↦
      e.continuousOn_symm.comp (continuous_fst.prodMk hg).continuousOn
        (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
    have hS_cont : ContinuousOn
        (fun p : M × Param ↦ TotalSpace.mk'
          (iteratedHomModel E (iteratedHomModel E E 3) m) p.1
          ((leviCivitaConnection I M).iteratedCurvatureDeriv m p.1))
        (e.baseSet ×ˢ univ) :=
      (((leviCivitaConnection I M).contMDiff_iteratedCurvatureDeriv m).continuous.comp
        continuous_fst).continuousOn
    have hEval_m := continuousOn_evalIteratedHomFiber (I := I)
      (G := iteratedHomModel E E 3) (W := iteratedHomFiber I (TangentSpace I) 3)
      (s := e.baseSet ×ˢ (univ : Set Param)) (b := Prod.fst) m hS_cont
      (u := fun i p ↦ e.symm p.1 (p.2.1 i))
      (fun i ↦ hsymm_cont _ ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
    have hEval_3 := continuousOn_evalIteratedHomFiber (I := I)
      (G := E) (W := fun x : M ↦ TangentSpace I x)
      (s := e.baseSet ×ˢ (univ : Set Param)) (b := Prod.fst) 3 hEval_m
      (u := fun j p ↦ e.symm p.1 (p.2.2 j))
      (fun j ↦ hsymm_cont _ ((continuous_apply j).comp (continuous_snd.comp continuous_snd)))
    have hNorm_cont : ContinuousOn
        (fun p : M × Param ↦ ‖(leviCivitaConnection I M).evalIteratedCurvatureDeriv m p.1
          (fun i ↦ e.symm p.1 (p.2.1 i)) (e.symm p.1 (p.2.2 0))
          (e.symm p.1 (p.2.2 1)) (e.symm p.1 (p.2.2 2))‖) (e.baseSet ×ˢ univ) :=
      ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn
        hEval_3).congr fun _ _ ↦ rfl
    let B_R : Set E := Metric.closedBall (0 : E) R
    have hBR : IsCompact B_R := ProperSpace.isCompact_closedBall (0 : E) R
    let K : Set Param := (Set.pi univ fun _ : Fin m ↦ B_R) ×ˢ (Set.pi univ fun _ : Fin 3 ↦ B_R)
    have hK : IsCompact K :=
      (isCompact_univ_pi fun _ ↦ hBR).prod (isCompact_univ_pi fun _ ↦ hBR)
    obtain ⟨U₀, hU₀, C, hC0, hC⟩ := exists_nhds_prod_compact_le
      (e.open_baseSet.mem_nhds hb) hK hNorm_cont
    refine ⟨U₀ ∩ (e.baseSet ∩ {y | ‖e.continuousLinearMapAt ℝ y‖ < R}),
      Filter.inter_mem hU₀ (Filter.inter_mem (e.open_baseSet.mem_nhds hb) hRbound),
      C, hC0, ?_⟩
    rintro y ⟨hyU₀, hybase, hyR⟩ u v₁ v₂ v₃ hu hv₁ hv₂ hv₃
    have hmap_mem : ∀ v : TangentSpace I y, ‖v‖ ≤ 1 → e.continuousLinearMapAt ℝ y v ∈ B_R := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖e.continuousLinearMapAt ℝ y v‖
          ≤ ‖e.continuousLinearMapAt ℝ y‖ * ‖v‖ := (e.continuousLinearMapAt ℝ y).le_opNorm v
        _ ≤ R * 1 := mul_le_mul hyR.le hv (norm_nonneg _) hRpos.le
        _ = R := mul_one R
    have hsymm_inv : ∀ v : TangentSpace I y, e.symm y (e.continuousLinearMapAt ℝ y v) = v := by
      intro v
      rw [e.continuousLinearMapAt_apply_of_mem ℝ hybase]
      exact (e.continuousLinearEquivAt ℝ y hybase).symm_apply_apply v
    let vVec : Fin 3 → TangentSpace I y := fun j ↦
      match j with
      | 0 => v₁
      | 1 => v₂
      | 2 => v₃
    have hvVec : ∀ j : Fin 3, ‖vVec j‖ ≤ 1 := by
      intro j; fin_cases j <;> assumption
    let q : Param := (fun i ↦ e.continuousLinearMapAt ℝ y (u i),
      fun j ↦ e.continuousLinearMapAt ℝ y (vVec j))
    have hqK : q ∈ K := ⟨fun i _ ↦ hmap_mem (u i) (hu i),
      fun j _ ↦ hmap_mem (vVec j) (hvVec j)⟩
    have hval := hC y hyU₀ q hqK
    simpa only [q, vVec, hsymm_inv] using hval
  choose U hU C hC0 hC using hlocal
  obtain ⟨t, -, hUt⟩ := isCompact_univ.elim_nhds_subcover U fun b _ ↦ hU b
  have htne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨b₀⟩ := hNe
      exact False.elim (by simpa using hUt (mem_univ b₀))
    · exact hne
  refine ⟨t.sup' htne C, ?_, fun x u v₁ v₂ v₃ hu hv₁ hv₂ hv₃ ↦ ?_⟩
  · obtain ⟨b₀, hb₀⟩ := htne
    exact (hC0 b₀).trans (Finset.le_sup' C hb₀)
  · obtain ⟨b, hbt, hxb⟩ := mem_iUnion₂.mp (hUt (mem_univ x))
    exact (hC b x hxb u v₁ v₂ v₃ hu hv₁ hv₂ hv₃).trans (Finset.le_sup' C hbt)

/-- **Compact Riemannian manifolds have $k$-bounded geometry**: every compact smooth boundaryless
Riemannian manifold has strictly positive global injectivity radius and uniform bounds on `∇^m R`
for all `m ≤ k`. -/
theorem hasKBoundedGeometry_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] (k : ℕ) :
    HasKBoundedGeometry I M k :=
  ⟨injectivityRadius_pos_of_compactSpace, fun m _ ↦ hasBoundedCurvatureDeriv_of_compactSpace m⟩

/-- **Compact Riemannian manifolds have bounded geometry**: every compact smooth boundaryless
Riemannian manifold has `∞`-bounded geometry. -/
theorem hasBoundedGeometryManifold_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] :
    HasBoundedGeometryManifold I M :=
  ⟨injectivityRadius_pos_of_compactSpace, hasBoundedCurvatureDeriv_of_compactSpace⟩

end CompactBoundedGeometry

/-! ### 4. Flat Euclidean model spaces and non-bounded-geometry counterexample -/

section EuclideanAndCounterexample

/-- On any finite-dimensional real inner-product space `F`, the Levi–Civita curvature tensor
vanishes identically. -/
theorem curvatureTensor_leviCivita_model_space_eq_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x : F) (u v w : TangentSpace 𝓘(ℝ, F) x) :
    (leviCivitaConnection 𝓘(ℝ, F) F).curvatureTensor x u v w = 0 := by
  let C (a : F) : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
  have hC (a : F) : CMDiff ∞ (T% (C a)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : F ↦ a)).2 contDiff_const
  change (leviCivitaConnection 𝓘(ℝ, F) F).curvatureTensor x (C u x) (C v x) (C w x) = 0
  rw [curvatureTensor_apply (leviCivitaConnection 𝓘(ℝ, F) F) x (hC u) (hC v) (hC w),
    curvatureOperator_apply]
  have hconst (a : F) : leviCivitaConnection 𝓘(ℝ, F) F (C a) = 0 :=
    funext fun y ↦ leviCivitaConnection_const_model_space a y
  have hzeroSec : (fun y ↦ leviCivitaConnection 𝓘(ℝ, F) F (C w) y (C v y)) = C 0 := by
    funext y
    rw [hconst w]
    rfl
  have hzeroSec' : (fun y ↦ leviCivitaConnection 𝓘(ℝ, F) F (C w) y (C u y)) = C 0 := by
    funext y
    rw [hconst w]
    rfl
  rw [hzeroSec, hzeroSec', hconst 0, hconst w]
  simp

/-- Every finite-dimensional real inner-product space `F` has global injectivity radius `⊤`. -/
theorem injectivityRadius_model_space_eq_top
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    injectivityRadius 𝓘(ℝ, F) F = ⊤ := by
  rw [eq_top_iff]
  refine le_iInf fun p ↦ le_iInf fun v ↦ ?_
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  refine le_of_forall_lt fun c hc ↦ ?_
  have hne : c ≠ ⊤ := ne_top_of_lt hc
  set t : ℝ := c.toReal + 1
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hct : c < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by dsimp [t]; linarith)
  have hdist : dist p (riemannianExp 𝓘(ℝ, F) F p (t • v.1)) = t := by
    rw [riemannianExp_model_space, dist_eq_norm, sub_add_cancel_left, norm_neg,
      ← norm_tangentSpace_vectorSpace, norm_smul, Real.norm_of_nonneg ht_pos.le, hv, mul_one]
  exact hct.trans_le (le_cutTime_of_dist_eq ht_pos.le hdist)

/-- **Flat Euclidean model spaces have bounded geometry**: every finite-dimensional real
inner-product space `F` (including noncompact `EuclideanSpace ℝ (Fin n)` for `n ≥ 1`) has
`∞`-bounded geometry with infinite injectivity radius and identically zero curvature derivatives. -/
theorem hasBoundedGeometryManifold_model_space
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    HasBoundedGeometryManifold 𝓘(ℝ, F) F := by
  refine ⟨by rw [injectivityRadius_model_space_eq_top F]; exact ENNReal.zero_lt_top, fun m ↦ ?_⟩
  refine ⟨0, le_rfl, fun x u v₁ v₂ v₃ _ _ _ _ ↦ ?_⟩
  rw [(leviCivitaConnection 𝓘(ℝ, F) F).evalIteratedCurvatureDeriv_eq_zero_of_curvatureTensor_eq_zero
    curvatureTensor_leviCivita_model_space_eq_zero m x u v₁ v₂ v₃, norm_zero]

/-- Disjoint union of shrinking open intervals `⋃ n : ℕ, (4n - 1/(n+1), 4n + 1/(n+1)) ⊆ ℝ` as a
smooth 1-dimensional open Riemannian submanifold of `ℝ` whose global injectivity radius vanishes. -/
def shrinkingBallsOpen : Opens ℝ :=
  ⟨⋃ n : ℕ, Metric.ball (4 * (n : ℝ)) (1 / ((n : ℝ) + 1)),
    isOpen_iUnion fun _ ↦ Metric.isOpen_ball⟩

/-- On `shrinkingBallsOpen`, the global injectivity radius equals `0`. -/
theorem injectivityRadius_shrinkingBallsOpen_eq_zero :
    injectivityRadius 𝓘(ℝ, ℝ) shrinkingBallsOpen = 0 := by
  have hle_n : ∀ n : ℕ,
      injectivityRadius 𝓘(ℝ, ℝ) shrinkingBallsOpen ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    set r_n : ℝ := 1 / ((n : ℝ) + 1)
    have hr_pos : 0 < r_n := by dsimp [r_n]; positivity
    have hr_le_one : r_n ≤ 1 := by
      dsimp [r_n]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    let p_n : shrinkingBallsOpen :=
      ⟨4 * (n : ℝ), mem_iUnion.mpr ⟨n, Metric.mem_ball_self hr_pos⟩⟩
    let w : TangentSpace 𝓘(ℝ, ℝ) p_n :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p_n).symm
        ((NormedSpace.fromTangentSpace p_n.1).symm (1 : ℝ))
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : (NormedSpace.fromTangentSpace p_n.1).symm (1 : ℝ) = 0 :=
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p_n).symm.injective
          (hw0.trans (map_zero _).symm)
      have h2 : (1 : ℝ) = 0 :=
        (NormedSpace.fromTangentSpace p_n.1).symm.injective (h1.trans (map_zero _).symm)
      exact one_ne_zero h2
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let v_n : TangentSpace 𝓘(ℝ, ℝ) p_n := ‖w‖⁻¹ • w
    have hv_n : ‖v_n‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    refine (injectivityRadius_le_cutTime p_n hv_n).trans (iSup₂_le fun t ⟨ht0, hdist⟩ ↦
      ENNReal.ofReal_le_ofReal ?_)
    by_cases hdom : t • v_n ∈ expDomain 𝓘(ℝ, ℝ) shrinkingBallsOpen p_n
    · let B_n : Set shrinkingBallsOpen := {q | |(q : ℝ) - 4 * (n : ℝ)| < r_n}
      have hBopen : IsOpen B_n :=
        isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
          continuous_const
      have hBeq : B_n = {q : shrinkingBallsOpen | |(q : ℝ) - 4 * (n : ℝ)| ≤ 2} := by
        ext q
        constructor
        · intro hq
          exact (lt_of_lt_of_le hq (hr_le_one.trans (by norm_num))).le
        · intro hq
          have hq_le : |(q : ℝ) - 4 * (n : ℝ)| ≤ 2 := hq
          obtain ⟨m, hm⟩ := mem_iUnion.mp q.2
          have hqm : |(q : ℝ) - 4 * (m : ℝ)| < 1 / ((m : ℝ) + 1) := by
            simpa [Metric.mem_ball, Real.dist_eq] using hm
          have hmn : m = n := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
                rw [abs_of_nonpos (by linarith)]; linarith
              · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
                rw [abs_of_nonneg (by linarith)]; linarith
            have hm_le_one : 1 / ((m : ℝ) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
            have htri : |4 * (m : ℝ) - 4 * (n : ℝ)| ≤
                |(q : ℝ) - 4 * (m : ℝ)| + |(q : ℝ) - 4 * (n : ℝ)| := by
              have heq : 4 * (m : ℝ) - 4 * (n : ℝ) =
                  ((q : ℝ) - 4 * (n : ℝ)) - ((q : ℝ) - 4 * (m : ℝ)) := by ring
              rw [heq]
              exact (abs_sub _ _).trans (by rw [add_comm])
            have h4 : (4 : ℝ) ≤ |4 * (m : ℝ) - 4 * (n : ℝ)| := by
              have heq : 4 * (m : ℝ) - 4 * (n : ℝ) = 4 * ((m : ℝ) - (n : ℝ)) := by ring
              rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              linarith
            linarith
          subst hmn
          exact hqm
      have hBclosed : IsClosed B_n := by
        rw [hBeq]
        exact isClosed_le
          (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
          (continuous_const : Continuous fun _ : shrinkingBallsOpen ↦ (2 : ℝ))
      have hBclopen : IsClopen B_n := ⟨hBclosed, hBopen⟩
      have hsub : Icc (0 : ℝ) 1 ⊆
          geodesicInterval 𝓘(ℝ, ℝ) shrinkingBallsOpen p_n (t • v_n) :=
        ordConnected_geodesicInterval.out zero_mem_geodesicInterval (mem_expDomain_iff.mp hdom)
      let γ := maximalGeodesic 𝓘(ℝ, ℝ) shrinkingBallsOpen p_n (t • v_n)
      have hγ_cont : ContinuousOn γ (Icc 0 1) :=
        (isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓘(ℝ, ℝ)) (p := p_n)
          (v := t • v_n)).isGeodesicCurveOn.continuousOn.mono hsub
      have hpB : p_n ∈ B_n := by
        change |4 * (n : ℝ) - 4 * (n : ℝ)| < r_n
        simpa using hr_pos
      have himg_sub : γ '' Icc 0 1 ⊆ B_n :=
        (isPreconnected_Icc.image γ hγ_cont).subset_isClopen hBclopen
          ⟨p_n, ⟨0, left_mem_Icc.mpr zero_le_one, maximalGeodesic_zero p_n (t • v_n)⟩, hpB⟩
      have h1B : riemannianExp 𝓘(ℝ, ℝ) shrinkingBallsOpen p_n (t • v_n) ∈ B_n := by
        rw [riemannianExp_def]
        exact himg_sub ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
      have hdist_val : dist p_n (riemannianExp 𝓘(ℝ, ℝ) shrinkingBallsOpen p_n (t • v_n)) =
          |(riemannianExp 𝓘(ℝ, ℝ) shrinkingBallsOpen p_n (t • v_n) : ℝ) - 4 * (n : ℝ)| := by
        change dist (4 * (n : ℝ))
          (riemannianExp 𝓘(ℝ, ℝ) shrinkingBallsOpen p_n (t • v_n) : ℝ) = _
        rw [Real.dist_eq, abs_sub_comm]
      linarith [show |(riemannianExp 𝓘(ℝ, ℝ) shrinkingBallsOpen p_n (t • v_n) : ℝ) -
        4 * (n : ℝ)| < r_n from h1B]
    · rw [riemannianExp_of_notMem_expDomain hdom, dist_self] at hdist
      linarith
  by_contra hne0
  have hpos : 0 < injectivityRadius 𝓘(ℝ, ℝ) shrinkingBallsOpen := pos_iff_ne_zero.mpr hne0
  let m0 : ℝ≥0∞ := min (injectivityRadius 𝓘(ℝ, ℝ) shrinkingBallsOpen) 1
  have hm0_pos : 0 < m0 := lt_min hpos zero_lt_one
  have hm0_top : m0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδ : 0 < m0.toReal := ENNReal.toReal_pos hm0_pos.ne' hm0_top
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hlt : ENNReal.ofReal (1 / ((N : ℝ) + 1)) < m0 := by
    rw [← ENNReal.ofReal_toReal hm0_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hN
  exact (hlt.trans_le (min_le_left _ _)).not_ge (hle_n N)

/-- `shrinkingBallsOpen` does not have `k`-bounded geometry for any `k : ℕ`. -/
theorem not_hasKBoundedGeometry_shrinkingBallsOpen (k : ℕ) :
    ¬ HasKBoundedGeometry 𝓘(ℝ, ℝ) shrinkingBallsOpen k := by
  intro h
  have hpos := h.injectivityRadius_pos
  rw [injectivityRadius_shrinkingBallsOpen_eq_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `shrinkingBallsOpen` is a smooth boundaryless Riemannian manifold that does **not** have bounded
geometry. -/
theorem not_hasBoundedGeometryManifold_shrinkingBallsOpen :
    ¬ HasBoundedGeometryManifold 𝓘(ℝ, ℝ) shrinkingBallsOpen := by
  intro h
  exact not_hasKBoundedGeometry_shrinkingBallsOpen 0 (h.hasKBoundedGeometry 0)

end EuclideanAndCounterexample

end RiemannianGeometry
