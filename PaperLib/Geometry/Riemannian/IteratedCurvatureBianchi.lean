/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CurveParallelTransport
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Schur
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom

/-!
# Iterated Covariant Derivatives, Curvature Symmetries, Bianchi Identities, and Witnesses

Smooth Riemannian geometry for inductive iterated covariant differentiation `∇^k σ` and the Ricci
identity, Riemann curvature algebraic and differential Bianchi symmetries, Einstein rigidity and
Schur's lemma, and concrete geometric witnesses (`ℝ^n`, `S²` holonomy, `ℍ^m`, `Nil`).

## Main declarations

* `CovariantDerivative.iteratedHomModel`, `CovariantDerivative.iteratedHomFiber`,
  `CovariantDerivative.iteratedHomCov`, `CovariantDerivative.iteratedCovariantDeriv`,
  `CovariantDerivative.contMDiff_iteratedCovariantDeriv`,
  `CovariantDerivative.iteratedHomCov_leibniz_apply`,
  `CovariantDerivative.iteratedCovariantDeriv_two_sub_swap`,
  `CovariantDerivative.iteratedCovariantDeriv_two_sub_swap_of_isTorsionFree`: inductive iterated
  covariant derivatives, Leibniz rule, and Ricci commutator identity.
* `CovariantDerivative.derivRiemannCurvatureTensor`,
  `CovariantDerivative.derivRiemannCurvatureTensor_cyclic_eq_zero`,
  `CovariantDerivative.riemannCurvatureTensor_symmetries_and_bianchi`,
  `CovariantDerivative.scalarCurvature_eq_const_of_ricciTensor_eq_smul_inner`,
  `CovariantDerivative.ricciTensor_eq_const_smul_inner_of_einstein`,
  `CovariantDerivative.schur_hasConstantSectionalCurvature`: curvature symmetries, Bianchi
  identities, Einstein rigidity, and Schur's lemma.
* `RiemannianGeometry.euclidean_parallelTransport_eq`,
  `RiemannianGeometry.sphere_latitudeLoop_nontrivial_holonomy`,
  `TauCeti.UpperHalfSpace.ricciTensor_eq_smul_inner`, `TauCeti.UpperHalfSpace.weylTensor_eq_zero`,
  `TauCeti.Nil.orthoBasis`, `TauCeti.Nil.sectionalCurvature_ortho_zero_one`,
  `TauCeti.Nil.sectionalCurvature_ortho_zero_two`, `TauCeti.Nil.not_exists_hasSectionalCurvatureAt`,
  `RiemannianGeometry.spaceForm_vs_nil_curvature_witness`:
  flat Euclidean parallel transport, nontrivial `S²` holonomy loop, and space-form vs. `Nil`
  curvature comparisons.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Inductive iterated covariant derivatives and Ricci identity -/

namespace CovariantDerivative

section IteratedCovariantDerivative

universe u v w

/-- Recursive model-space and normed-vector-space pack for the `k`-th iterated covariant
derivative `(E →L[ℝ] ... →L[ℝ] F)`. -/
@[expose] def iteratedHomModelPack (E F : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    (G : Type u) ×' (n : NormedAddCommGroup G) ×' @NormedSpace ℝ G _ n.toSeminormedAddCommGroup :=
  match k with
  | 0 => ⟨F, inferInstance, inferInstance⟩
  | k + 1 =>
    let ⟨G, nG, sG⟩ := iteratedHomModelPack E F k
    let _ := nG; let _ := sG
    ⟨E →L[ℝ] G, inferInstance, inferInstance⟩

/-- Inductive model fibre `(E →L[ℝ] ... →L[ℝ] F)` for the `k`-th iterated covariant derivative. -/
@[expose] def iteratedHomModel (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) : Type u :=
  (iteratedHomModelPack E F k).1

/-- `NormedAddCommGroup` instance on the inductive model fibre `iteratedHomModel E F k`. -/
instance instNormedAddCommGroupIteratedHomModel (E F : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    NormedAddCommGroup (iteratedHomModel E F k) :=
  (iteratedHomModelPack E F k).2.1

/-- `NormedSpace ℝ` instance on the inductive model fibre `iteratedHomModel E F k`. -/
instance instNormedSpaceIteratedHomModel (E F : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    NormedSpace ℝ (iteratedHomModel E F k) :=
  (iteratedHomModelPack E F k).2.2

/-- `FiniteDimensional ℝ` instance on the inductive model fibre `iteratedHomModel E F k` when `E`
and `F` are finite-dimensional. -/
instance instFiniteDimensionalIteratedHomModel (E F : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : (k : ℕ) → FiniteDimensional ℝ (iteratedHomModel E F k)
  | 0 => inferInstanceAs (FiniteDimensional ℝ F)
  | k + 1 =>
    let _ := instFiniteDimensionalIteratedHomModel E F k
    inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] iteratedHomModel E F k))

section IteratedFiberInstances

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type u)
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- Recursive fiber pack for `TangentSpace I x →L[ℝ] ... →L[ℝ] V x` with its vector-space and
topological instances. -/
@[expose] def iteratedHomFiberPack (k : ℕ) (x : M) :
    (W : Type u) ×'
    (t : TopologicalSpace W) ×'
    (a : AddCommGroup W) ×'
    (_ : @Module ℝ W _ a.toAddCommMonoid) ×'
    (@IsTopologicalAddGroup W t a.toAddGroup) ×'
    (@ContinuousSMul ℝ W _ _ t) :=
  match k with
  | 0 => ⟨V x, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  | k + 1 =>
    let ⟨W, tW, aW, mW, tgW, csW⟩ := iteratedHomFiberPack k x
    let _ := tW; let _ := aW; let _ := mW; let _ := tgW; let _ := csW
    ⟨TangentSpace I x →L[ℝ] W, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩

/-- Inductive fibre `TangentSpace I x →L[ℝ] ... →L[ℝ] V x` for the `k`-th covariant derivative. -/
@[expose] def iteratedHomFiber (k : ℕ) (x : M) : Type u :=
  (iteratedHomFiberPack I V k x).1

/-- `TopologicalSpace` instance on the inductive fibre `iteratedHomFiber I V k x`. -/
instance instTopologicalSpaceIteratedHomFiber (k : ℕ) (x : M) :
    TopologicalSpace (iteratedHomFiber I V k x) :=
  (iteratedHomFiberPack I V k x).2.1

/-- `AddCommGroup` instance on the inductive fibre `iteratedHomFiber I V k x`. -/
instance instAddCommGroupIteratedHomFiber (k : ℕ) (x : M) :
    AddCommGroup (iteratedHomFiber I V k x) :=
  (iteratedHomFiberPack I V k x).2.2.1

/-- `Module ℝ` instance on the inductive fibre `iteratedHomFiber I V k x`. -/
instance instModuleIteratedHomFiber (k : ℕ) (x : M) :
    Module ℝ (iteratedHomFiber I V k x) :=
  (iteratedHomFiberPack I V k x).2.2.2.1

/-- `IsTopologicalAddGroup` instance on the inductive fibre `iteratedHomFiber I V k x`. -/
instance instIsTopologicalAddGroupIteratedHomFiber (k : ℕ) (x : M) :
    IsTopologicalAddGroup (iteratedHomFiber I V k x) :=
  (iteratedHomFiberPack I V k x).2.2.2.2.1

/-- `ContinuousSMul ℝ` instance on the inductive fibre `iteratedHomFiber I V k x`. -/
instance instContinuousSMulIteratedHomFiber (k : ℕ) (x : M) :
    ContinuousSMul ℝ (iteratedHomFiber I V k x) :=
  (iteratedHomFiberPack I V k x).2.2.2.2.2

/-- Function coercion on `iteratedHomFiber I V (k + 1) x`, viewing it as a map
`TangentSpace I x → iteratedHomFiber I V k x`. -/
instance instCoeFunIteratedHomFiberSucc (k : ℕ) (x : M) :
    CoeFun (iteratedHomFiber I V (k + 1) x)
      (fun _ ↦ TangentSpace I x → iteratedHomFiber I V k x) where
  coe f := DFunLike.coe (show TangentSpace I x →L[ℝ] iteratedHomFiber I V k x from f)

variable {I V}
variable [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

section BundleAndCov

variable [IsManifold I ∞ M]

/-- Recursive bundle-structure pack (`TopologicalSpace TotalSpace`, `FiberBundle`,
`VectorBundle`) for `iteratedHomFiber I V k`. -/
@[expose] def iteratedHomBundlePack (k : ℕ) :
    (t : TopologicalSpace (TotalSpace (iteratedHomModel E F k) (iteratedHomFiber I V k))) ×'
    (fb : let _ := t; FiberBundle (iteratedHomModel E F k) (iteratedHomFiber I V k)) ×'
    (let _ := t; let _ := fb; VectorBundle ℝ (iteratedHomModel E F k) (iteratedHomFiber I V k)) :=
  match k with
  | 0 =>
    ⟨inferInstanceAs (TopologicalSpace (TotalSpace F V)),
     inferInstanceAs (FiberBundle F V),
     inferInstanceAs (VectorBundle ℝ F V)⟩
  | k + 1 =>
    let ⟨t, fb, vb⟩ := iteratedHomBundlePack k
    let _ := t; let _ := fb; let _ := vb
    ⟨inferInstanceAs (TopologicalSpace (TotalSpace (E →L[ℝ] iteratedHomModel E F k)
        (fun x ↦ TangentSpace I x →L[ℝ] iteratedHomFiber I V k x))),
     inferInstanceAs (FiberBundle (E →L[ℝ] iteratedHomModel E F k)
        (fun x ↦ TangentSpace I x →L[ℝ] iteratedHomFiber I V k x)),
     inferInstanceAs (VectorBundle ℝ (E →L[ℝ] iteratedHomModel E F k)
        (fun x ↦ TangentSpace I x →L[ℝ] iteratedHomFiber I V k x))⟩

/-- `TopologicalSpace` instance on the total space of `iteratedHomFiber I V k`. -/
instance instTopologicalSpaceTotalSpaceIteratedHomFiber (k : ℕ) :
    TopologicalSpace (TotalSpace (iteratedHomModel E F k) (iteratedHomFiber I V k)) :=
  (iteratedHomBundlePack (E := E) (I := I) (F := F) (V := V) k).1

/-- `FiberBundle` instance for the inductive homomorphism bundle `iteratedHomFiber I V k`. -/
instance instFiberBundleIteratedHomFiber (k : ℕ) :
    FiberBundle (iteratedHomModel E F k) (iteratedHomFiber I V k) :=
  (iteratedHomBundlePack (E := E) (I := I) (F := F) (V := V) k).2.1

/-- `VectorBundle ℝ` instance for the inductive homomorphism bundle `iteratedHomFiber I V k`. -/
instance instVectorBundleIteratedHomFiber (k : ℕ) :
    VectorBundle ℝ (iteratedHomModel E F k) (iteratedHomFiber I V k) :=
  (iteratedHomBundlePack (E := E) (I := I) (F := F) (V := V) k).2.2

/-- `ContMDiffVectorBundle ∞` instance for the inductive homomorphism bundle
`iteratedHomFiber I V k`. -/
instance instContMDiffVectorBundleIteratedHomFiber [ContMDiffVectorBundle ∞ F V I] :
    (k : ℕ) → ContMDiffVectorBundle ∞ (iteratedHomModel E F k) (iteratedHomFiber I V k) I
  | 0 => inferInstanceAs (ContMDiffVectorBundle ∞ F V I)
  | k + 1 =>
    let _ := instContMDiffVectorBundleIteratedHomFiber k
    inferInstanceAs (ContMDiffVectorBundle ∞ (E →L[ℝ] iteratedHomModel E F k)
      (fun x ↦ TangentSpace I x →L[ℝ] iteratedHomFiber I V k x) I)

section IteratedCov

variable [FiniteDimensional ℝ E]

/-- Inductive covariant derivative connection on `iteratedHomFiber I V k`. -/
@[expose] def iteratedHomCov (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (k : ℕ) → _root_.CovariantDerivative I (iteratedHomModel E F k) (iteratedHomFiber I V k)
  | 0 => cov
  | k + 1 =>
    covT.hom (G := iteratedHomModel E F k) (W := iteratedHomFiber I V k)
      (iteratedHomCov cov covT k)

/-- Unfolding identity for `iteratedHomCov` at `k = 0`. -/
@[simp] theorem iteratedHomCov_zero (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) :
    iteratedHomCov cov covT 0 = cov := rfl

/-- Unfolding identity for `iteratedHomCov` at `k + 1`. -/
@[simp] theorem iteratedHomCov_succ (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℕ) :
    iteratedHomCov cov covT (k + 1) =
      covT.hom (G := iteratedHomModel E F k) (W := iteratedHomFiber I V k)
        (iteratedHomCov cov covT k) := rfl

/-- Smoothness (`ContMDiffCovariantDerivative ... ∞`) of the inductive connection
`iteratedHomCov cov covT k`. -/
instance instContMDiffCovariantDerivativeIteratedHomCov
    [ContMDiffVectorBundle ∞ F V I]
    [T2Space M] (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative covT ∞] (k : ℕ) :
    ContMDiffCovariantDerivative (iteratedHomCov cov covT k) ∞ := by
  induction k with
  | zero => exact inferInstanceAs (ContMDiffCovariantDerivative cov ∞)
  | succ k ih =>
    let _ := ih
    exact ⟨(inferInstance : ContMDiffCovariantDerivative
      (covT.hom (G := iteratedHomModel E F k) (W := iteratedHomFiber I V k)
        (iteratedHomCov cov covT k)) ∞).contMDiff⟩

/-- **Inductive `k`-th covariant derivative** `∇^k σ` of a section `σ` of `V`. -/
@[expose] def iteratedCovariantDeriv (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (k : ℕ) → (Π x : M, V x) → Π x : M, iteratedHomFiber I V k x
  | 0, σ => σ
  | k + 1, σ => iteratedHomCov cov covT k (iteratedCovariantDeriv cov covT k σ)

/-- Unfolding identity for `iteratedCovariantDeriv` at `k = 0`. -/
@[simp, grind =] theorem iteratedCovariantDeriv_zero
    (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (σ : Π x : M, V x) :
    iteratedCovariantDeriv cov covT 0 σ = σ := rfl

/-- Unfolding identity for `iteratedCovariantDeriv` at `k + 1`. -/
@[simp, grind =] theorem iteratedCovariantDeriv_succ
    (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℕ) (σ : Π x : M, V x) :
    iteratedCovariantDeriv cov covT (k + 1) σ =
      iteratedHomCov cov covT k (iteratedCovariantDeriv cov covT k σ) := rfl

/-- Every `C^∞` section `σ` has a `C^∞` `k`-th iterated covariant derivative `∇^k σ`. -/
theorem contMDiff_iteratedCovariantDeriv [ContMDiffVectorBundle ∞ F V I]
    [T2Space M] (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative covT ∞] {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) :
    ∀ k : ℕ, ContMDiff I (I.prod 𝓘(ℝ, iteratedHomModel E F k)) ∞
      (fun x ↦ TotalSpace.mk' (iteratedHomModel E F k) x
        (iteratedCovariantDeriv cov covT k σ x))
  | 0 => hσ
  | k + 1 => contMDiffOn_univ.mp
      ((instContMDiffCovariantDerivativeIteratedHomCov cov covT k).contMDiff.contMDiff
        (by simpa using (contMDiff_iteratedCovariantDeriv cov covT hσ k).contMDiffOn))

/-- Leibniz rule for `iteratedHomCov` on a scalar-multiplied `k`-tensor section `f • T`. -/
theorem iteratedHomCov_leibniz_apply
    (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℕ) {x : M} {f : M → ℝ} (hf : MDiffAt f x)
    {T : Π y : M, iteratedHomFiber I V k y}
    (hT : MDifferentiableAt I (I.prod 𝓘(ℝ, iteratedHomModel E F k))
      (fun y ↦ TotalSpace.mk' (iteratedHomModel E F k) y (T y)) x)
    (v : TangentSpace I x) :
    iteratedHomCov cov covT k (f • T) x v =
      f x • iteratedHomCov cov covT k T x v + d% f x v • T x := by
  rw [(iteratedHomCov cov covT k).isCovariantDerivativeOnUniv.leibniz hT hf]; simp

/-- At `k = 2`, `iteratedCovariantDeriv` agrees with
`CovariantDerivative.secondCovariantDerivative`. -/
theorem iteratedCovariantDeriv_two_apply [T2Space M]
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) (x : M) (u v : TangentSpace I x) :
    (cov.iteratedCovariantDeriv covT 2 σ x :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x) u v =
      cov.secondCovariantDerivative covT σ x u v := by
  have hD : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] V z) y (cov σ y)) :=
    contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff
      (by simpa using hσ.contMDiffOn))
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  change (cov.iteratedCovariantDeriv covT 2 σ x :
    TangentSpace I x →L[ℝ] iteratedHomFiber I V 1 x) u (Y x) =
      cov.secondCovariantDerivative covT σ x u (Y x)
  rw [iteratedCovariantDeriv_succ, iteratedCovariantDeriv_succ, iteratedCovariantDeriv_zero,
    iteratedHomCov_succ, iteratedHomCov_zero]
  exact (CovariantDerivative.hom_apply covT cov (hD.mdifferentiable (by simp) x)
    (hY.mdifferentiable (by simp) x) u).trans
    (secondCovariantDerivative_apply cov covT hσ x hY u).symm

/-- **Ricci identity for `iteratedCovariantDeriv` at `k = 2`** (with torsion correction). -/
theorem iteratedCovariantDeriv_two_sub_swap [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I] [T2Space M]
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) (x : M) (u v : TangentSpace I x) :
    (cov.iteratedCovariantDeriv covT 2 σ x :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x) u v -
      (cov.iteratedCovariantDeriv covT 2 σ x :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x) v u =
      cov.curvatureTensor x u v (σ x) - cov σ x (covT.torsion x u v) := by
  rw [iteratedCovariantDeriv_two_apply cov covT hσ, iteratedCovariantDeriv_two_apply cov covT hσ]
  exact cov.secondCovariantDerivative_sub_swap covT hσ x u v

/-- **Ricci identity for `iteratedCovariantDeriv` at `k = 2`** when `covT` is torsion-free. -/
theorem iteratedCovariantDeriv_two_sub_swap_of_isTorsionFree [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I] [T2Space M]
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (ht : covT.IsTorsionFree) {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ))
    (x : M) (u v : TangentSpace I x) :
    (cov.iteratedCovariantDeriv covT 2 σ x :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x) u v -
      (cov.iteratedCovariantDeriv covT 2 σ x :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x) v u =
      cov.curvatureTensor x u v (σ x) := by
  rw [iteratedCovariantDeriv_two_apply cov covT hσ, iteratedCovariantDeriv_two_apply cov covT hσ]
  exact cov.secondCovariantDerivative_sub_swap_of_isTorsionFree covT ht hσ x u v

end IteratedCov

end BundleAndCov

end IteratedFiberInstances

end IteratedCovariantDerivative

/-! ### 2. Curvature tensor symmetries, Bianchi identities, Einstein rigidity, and Schur -/

section CurvatureAndBianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Covariant derivative `(∇_x Rm)(u, v, w, z) = ⟨(∇_x R)(u, v) w, z⟩`. -/
@[expose] def derivRiemannCurvatureTensor (x : M) (dir u v w z : TangentSpace I x) : ℝ :=
  ⟪cov.derivCurvatureTensor cov x dir u v w, z⟫_ℝ

/-- Unfolding identity for `derivRiemannCurvatureTensor`. -/
@[simp, grind =] theorem derivRiemannCurvatureTensor_apply (x : M)
    (dir u v w z : TangentSpace I x) :
    cov.derivRiemannCurvatureTensor x dir u v w z =
      ⟪cov.derivCurvatureTensor cov x dir u v w, z⟫_ℝ := rfl

/-- **Second Bianchi identity for the metric-lowered Riemann curvature tensor `∇Rm`**. -/
theorem derivRiemannCurvatureTensor_cyclic_eq_zero (ht : cov.torsion = 0) (x : M)
    (u v w y z : TangentSpace I x) :
    cov.derivRiemannCurvatureTensor x u v w y z +
      cov.derivRiemannCurvatureTensor x v w u y z +
      cov.derivRiemannCurvatureTensor x w u v y z = 0 := by
  simp only [derivRiemannCurvatureTensor_apply, ← inner_add_left]
  have h := congr($(cov.derivCurvatureTensor_cyclic_eq_zero cov ht x u v w) y)
  simp only [LinearMap.add_apply, LinearMap.zero_apply] at h; rw [h, inner_zero_left]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Consolidated curvature package**: algebraic symmetries of `Rm`, first/second Bianchi,
and twice-contracted Bianchi `2 div Ric = d Scal`. -/
theorem riemannCurvatureTensor_symmetries_and_bianchi
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) :
    (∀ x u v w z, cov.riemannCurvatureTensor x u v w z = -cov.riemannCurvatureTensor x v u w z) ∧
    (∀ x u v w z, cov.riemannCurvatureTensor x u v w z = -cov.riemannCurvatureTensor x u v z w) ∧
    (∀ x u v w z, cov.riemannCurvatureTensor x u v w z = cov.riemannCurvatureTensor x w z u v) ∧
    (∀ x u v w z, cov.riemannCurvatureTensor x u v w z + cov.riemannCurvatureTensor x v w u z +
      cov.riemannCurvatureTensor x w u v z = 0) ∧
    (∀ x u v w y z, cov.derivRiemannCurvatureTensor x u v w y z +
      cov.derivRiemannCurvatureTensor x v w u y z +
      cov.derivRiemannCurvatureTensor x w u v y z = 0) ∧
    (∀ (x : M) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
        (v : TangentSpace I x),
      2 * ∑ i, cov.derivRicciTensor x (b i) v (b i) = mvfderiv I cov.scalarCurvature x v) :=
  ⟨fun x u v w z ↦ cov.riemannCurvatureTensor_antisymm_first x u v w z,
   fun x u v w z ↦ hcov.riemannCurvatureTensor_antisymm_last (cov := cov) x u v w z,
   fun x u v w z ↦ hcov.riemannCurvatureTensor_swap_pairs (cov := cov) ht x u v w z,
   fun x u v w z ↦ cov.riemannCurvatureTensor_cyclic_eq_zero ht x u v w z,
   fun x u v w y z ↦ cov.derivRiemannCurvatureTensor_cyclic_eq_zero ht x u v w y z,
   fun x b v ↦ hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b v⟩

/-- **Einstein constancy of scalar curvature** on preconnected manifolds (`m ≠ 2`). -/
theorem scalarCurvature_eq_const_of_ricciTensor_eq_smul_inner [PreconnectedSpace M]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E ≠ 2) {a : M → ℝ}
    (ha : ∀ y : M, cov.ricciTensor y = a y • innerₗ (TangentSpace I y)) (x y : M) :
    cov.scalarCurvature x = cov.scalarCurvature y := by
  have haeq : a x = a y := eq_of_ricciTensor_eq_smul_inner hcov ht hdim ha x y
  rw [cov.scalarCurvature_eq_of_ricciTensor_eq_smul_inner x (a x) (ha x),
    cov.scalarCurvature_eq_of_ricciTensor_eq_smul_inner y (a y) (ha y), haeq,
    TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]

/-- **Einstein rigidity via `Ric = (Scal / m) g`** on preconnected manifolds (`m ≠ 2`). -/
theorem ricciTensor_eq_const_smul_inner_of_einstein [PreconnectedSpace M]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E ≠ 2)
    (heinst : ∀ y : M, cov.ricciTensor y =
      (cov.scalarCurvature y / Module.finrank ℝ E) • innerₗ (TangentSpace I y))
    (x₀ x : M) :
    cov.ricciTensor x =
      (cov.scalarCurvature x₀ / Module.finrank ℝ E) • innerₗ (TangentSpace I x) := by
  rw [heinst x, scalarCurvature_eq_const_of_ricciTensor_eq_smul_inner cov hcov ht hdim heinst x x₀]

/-- **Schur's lemma for the Levi–Civita connection**: on a preconnected Riemannian manifold of
dimension `m ≥ 3`, pointwise isotropic sectional curvature forces globally constant curvature. -/
theorem schur_hasConstantSectionalCurvature [PreconnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E) {κ : M → ℝ}
    (hκ : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x (κ x)) (x₀ : M) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (κ x₀) :=
  hasConstantSectionalCurvature_of_forall_hasSectionalCurvatureAt
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) hdim hκ x₀

end CurvatureAndBianchi

end CovariantDerivative

/-! ### 3. Geometric witnesses: flat Euclidean, round-sphere holonomy, `ℍ^m`, and `Nil` -/

namespace RiemannianGeometry

open TauCeti

section EuclideanAndSphereHolonomy

/-- On Euclidean model space `E`, parallel transport along any smooth curve is the identity. -/
theorem euclidean_parallelTransport_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {γ : ℝ → E} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) (a b : ℝ) (v : TangentSpace 𝓘(ℝ, E) (γ a)) :
    (RiemannianGeometry.parallelTransport (I := 𝓘(ℝ, E)) hγ a b v : E) = v := by
  let vE : E := v
  let C : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ vE
  have hC (t : ℝ) : MDiffAt (T% C) (γ t) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
      (V := fun _ : E ↦ vE)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  have hcoord (t : ℝ) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ C (γ r)) (γ t)) t :=
    differentiableAt_sectionCoord γ _ ((hC t).comp t ((hγ t).mdifferentiableAt (by simp)))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) _)
  have hpar (t : ℝ) : alongCurve (leviCivitaConnection 𝓘(ℝ, E) E) γ (fun r ↦ C (γ r)) t = 0 := by
    rw [alongCurve_pullback (leviCivitaConnection 𝓘(ℝ, E) E) γ C
      (hasMFDerivAt_curveVelocity ((hγ t).mdifferentiableAt (by simp))) (hC t)]
    change leviCivitaConnection 𝓘(ℝ, E) E (fun _ : E ↦ vE) (γ t) (curveVelocity 𝓘(ℝ, E) γ t) = 0
    rw [TauCeti.Manifold.leviCivitaConnection_const_model_space, zero_apply]
  have hV := CovariantDerivative.eq_curveParallelSection_of_alongCurve_eq_zero
    (leviCivitaConnection 𝓘(ℝ, E) E)
    RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn
    hγ (t₀ := a) hcoord hpar rfl b
  simpa [RiemannianGeometry.parallelTransport_def, RiemannianGeometry.parallelSection_def, C,
    vE] using hV.symm

/-- Latitude circle on `S² ⊂ ℝ³` at colatitude `π / 4`. -/
@[expose] def sphereLatitudeLoop (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos t / Real.sqrt 2, Real.sin t / Real.sqrt 2, 1 / Real.sqrt 2], by
    have hsq : ∑ i : Fin 3,
        ((![Real.cos t / Real.sqrt 2, Real.sin t / Real.sqrt 2, 1 / Real.sqrt 2] :
          Fin 3 → ℝ) i) ^ 2 = 1 := by
      simp [Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [Real.cos_sq_add_sin_sq t]
    rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [show ∑ i : Fin 3, (![Real.cos t / Real.sqrt 2, Real.sin t / Real.sqrt 2,
      1 / Real.sqrt 2] : Fin 3 → ℝ) i ^ 2 = 1 from hsq, Real.sqrt_one]⟩

@[simp] private theorem sphereLatitudeLoop_apply (t : ℝ) :
    (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![Real.cos t / Real.sqrt 2, Real.sin t / Real.sqrt 2, 1 / Real.sqrt 2] := rfl

/-- `sphereLatitudeLoop` is `C^∞`. -/
theorem contMDiff_sphereLatitudeLoop : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ sphereLatitudeLoop := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hpi : ContDiff ℝ ∞ (fun t (i : Fin 3) ↦
      ![Real.cos t / Real.sqrt 2, Real.sin t / Real.sqrt 2, 1 / Real.sqrt 2] i) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact Real.contDiff_cos.div_const _
      · exact Real.contDiff_sin.div_const _
      · exact contDiff_const
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
    hpi).contMDiff.codRestrict_sphere _

/-- `sphereLatitudeLoop` is `2 * π`-periodic (`γ(2π) = γ(0)`). -/
theorem sphereLatitudeLoop_two_pi : sphereLatitudeLoop (2 * Real.pi) = sphereLatitudeLoop 0 := by
  ext i; fin_cases i <;> simp [Real.cos_two_pi, Real.sin_two_pi]

private def sphereLatitudeVector (θ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let α := θ - t / Real.sqrt 2
  WithLp.toLp 2
    ![Real.cos α * (-Real.sin t) - Real.sin α * (Real.cos t / Real.sqrt 2),
      Real.cos α * Real.cos t - Real.sin α * (Real.sin t / Real.sqrt 2),
      Real.sin α / Real.sqrt 2]

private theorem inner_sphereLatitudeLoop_sphereLatitudeVector (θ t : ℝ) :
    inner ℝ (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3)) (sphereLatitudeVector θ t) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [sphereLatitudeLoop_apply, sphereLatitudeVector]; ring_nf
  have hfac : -((Real.sqrt 2)⁻¹ ^ 2 * Real.sin t ^ 2 * Real.sin (θ - t * (Real.sqrt 2)⁻¹)) +
      (Real.sqrt 2)⁻¹ ^ 2 * Real.sin (θ - t * (Real.sqrt 2)⁻¹) -
      (Real.sqrt 2)⁻¹ ^ 2 * Real.sin (θ - t * (Real.sqrt 2)⁻¹) * Real.cos t ^ 2 =
      (Real.sqrt 2)⁻¹ ^ 2 * Real.sin (θ - t * (Real.sqrt 2)⁻¹) *
        (1 - (Real.cos t ^ 2 + Real.sin t ^ 2)) := by ring
  rw [hfac, Real.cos_sq_add_sin_sq t, sub_self, mul_zero]

private theorem hasDerivAt_sphereLatitudeVector (θ t : ℝ) :
    HasDerivAt (sphereLatitudeVector θ)
      (-(Real.cos (θ - t / Real.sqrt 2) / Real.sqrt 2) •
        (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3))) t := by
  set α : ℝ → ℝ := fun s ↦ θ - s / Real.sqrt 2
  have hα : HasDerivAt α (-(1 / Real.sqrt 2)) t := by
    simpa [α, one_div] using ((hasDerivAt_id t).div_const (Real.sqrt 2)).const_sub θ
  have hcosα := (Real.hasDerivAt_cos (α t)).comp t hα
  have hsinα := (Real.hasDerivAt_sin (α t)).comp t hα
  have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hd0 : HasDerivAt (fun s ↦ sphereLatitudeVector θ s 0)
      (-(Real.cos (θ - t / Real.sqrt 2) / Real.sqrt 2) *
        (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3)) 0) t := by
    have hd := (hcosα.mul (Real.hasDerivAt_sin t).neg).sub
      (hsinα.mul ((Real.hasDerivAt_cos t).div_const (Real.sqrt 2)))
    convert hd using 1
    · ext s; simp [sphereLatitudeVector, α]
    · simp only [α, Function.comp_apply, Pi.neg_apply, sphereLatitudeLoop_apply,
        PiLp.toLp_apply, Matrix.cons_val_zero, div_eq_mul_inv]
      ring_nf; rw [hs2]; ring
  have hd1 : HasDerivAt (fun s ↦ sphereLatitudeVector θ s 1)
      (-(Real.cos (θ - t / Real.sqrt 2) / Real.sqrt 2) *
        (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3)) 1) t := by
    have hd := (hcosα.mul (Real.hasDerivAt_cos t)).sub
      (hsinα.mul ((Real.hasDerivAt_sin t).div_const (Real.sqrt 2)))
    have hl1 : (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3)) 1 =
        Real.sin t / Real.sqrt 2 := rfl
    rw [hl1]
    convert hd using 1
    · ext s; simp [sphereLatitudeVector, α]
    · simp only [α, Function.comp_apply, div_eq_mul_inv]
      ring_nf; rw [hs2]; ring
  have hd2 : HasDerivAt (fun s ↦ sphereLatitudeVector θ s 2)
      (-(Real.cos (θ - t / Real.sqrt 2) / Real.sqrt 2) *
        (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3)) 2) t := by
    have hd := hsinα.div_const (Real.sqrt 2)
    have hl2 : (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3)) 2 =
        1 / Real.sqrt 2 := rfl
    rw [hl2]
    convert hd using 1
    · ext s; simp [sphereLatitudeVector, α]
    · simp only [α, div_eq_mul_inv]
      ring
  have hpi : HasDerivAt (fun s (i : Fin 3) ↦ sphereLatitudeVector θ s i)
      (fun i ↦ -(Real.cos (θ - t / Real.sqrt 2) / Real.sqrt 2) *
        (sphereLatitudeLoop t : EuclideanSpace ℝ (Fin 3)) i) t :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [hd0, hd1, hd2]
  have hcle :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi)
  convert hcle using 1
  · ext x i; rfl
  · ext i; rfl

private lemma instFactFinrankThreeICB :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

attribute [local instance] instFactFinrankThreeICB

private noncomputable def sphereLatitudeTangent (θ t : ℝ) :
    TangentSpace (𝓡 2) (sphereLatitudeLoop t) :=
  (sphereTangentEquiv (sphereLatitudeLoop t)).symm ⟨sphereLatitudeVector θ t, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_sphereLatitudeLoop_sphereLatitudeVector θ t⟩

private theorem mvfderiv_coe_sphereLatitudeTangent (θ t : ℝ) :
    mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      (sphereLatitudeLoop t) (sphereLatitudeTangent θ t) = sphereLatitudeVector θ t := by
  rw [sphereLatitudeTangent, mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply]

private theorem parallelTransport_sphereLatitudeTangent (θ : ℝ) :
    RiemannianGeometry.parallelTransport contMDiff_sphereLatitudeLoop 0 (2 * Real.pi)
      (sphereLatitudeTangent θ 0) = sphereLatitudeTangent θ (2 * Real.pi) := by
  let γ := sphereLatitudeLoop
  let e : ∀ t, TangentSpace (𝓡 2) (γ t) := sphereLatitudeTangent θ
  let G (i : Fin 3) (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : TangentSpace (𝓡 2) q :=
    Manifold.mgradient (𝓡 2)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (x : EuclideanSpace ℝ (Fin 3))) q
  have hG_smooth (i : Fin 3) : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun q ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) q (G i q)) :=
    Manifold.contMDiff_mgradient
      (((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contMDiff.comp
        contMDiff_coe_sphere).of_le le_top)
  have he_expand (t : ℝ) : e t = ∑ i : Fin 3, (sphereLatitudeVector θ t i) • G i (γ t) := by
    apply (sphereTangentEquiv (γ t)).injective; apply Subtype.ext
    rw [coe_sphereTangentEquiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_coe_sphereLatitudeTangent θ t, coe_sphereTangentEquiv_apply,
      ← mvfderiv_apply_eq_mfderiv_apply, map_sum]
    have hG (i : Fin 3) :
        mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) (γ t) (G i (γ t)) =
          EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (γ t : EuclideanSpace ℝ (Fin 3)) •
              (γ t : EuclideanSpace ℝ (Fin 3)) :=
      mvfderiv_coe_mgradient_inner_coe_sphere _ (γ t)
    simp only [map_smul, hG, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hsum1 : ∑ i : Fin 3, sphereLatitudeVector θ t i • EuclideanSpace.single i (1 : ℝ) =
        sphereLatitudeVector θ t := by ext j; fin_cases j <;> simp [Fin.sum_univ_three]
    have hsum2 : ∑ i : Fin 3, sphereLatitudeVector θ t i *
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (γ t : EuclideanSpace ℝ (Fin 3)) = 0 := by
      have hinner := inner_sphereLatitudeLoop_sphereLatitudeVector θ t
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hinner
      simp only [Fin.sum_univ_three, EuclideanSpace.inner_single_left, RCLike.inner_apply,
        conj_trivial] at hinner ⊢; linarith
    rw [hsum1, hsum2, zero_smul, sub_zero]
  have he_coord (t : ℝ) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin 2)) γ e (γ t)) t := by
    have he_eq : sectionCoord ℝ (F := EuclideanSpace ℝ (Fin 2)) γ e (γ t) = fun r ↦
        ∑ i : Fin 3, sphereLatitudeVector θ r i •
          sectionCoord ℝ (F := EuclideanSpace ℝ (Fin 2)) γ (fun s ↦ G i (γ s)) (γ t) r := by
      ext r; simp only [sectionCoord_apply, he_expand r, map_sum, map_smul]
    rw [he_eq]; refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    have hcoef : DifferentiableAt ℝ (fun r ↦ sphereLatitudeVector θ r i) t := by
      have hα : ContDiff ℝ ∞ (fun r : ℝ ↦ θ - r / Real.sqrt 2) :=
        contDiff_const.sub (contDiff_id.div_const _)
      fin_cases i
      · exact ((Real.contDiff_cos.comp hα).mul Real.contDiff_sin.neg |>.sub
          ((Real.contDiff_sin.comp hα).mul
            (Real.contDiff_cos.div_const _))).contDiffAt.differentiableAt (by simp)
      · exact ((Real.contDiff_cos.comp hα).mul Real.contDiff_cos |>.sub
          ((Real.contDiff_sin.comp hα).mul
            (Real.contDiff_sin.div_const _))).contDiffAt.differentiableAt (by simp)
      · exact ((Real.contDiff_sin.comp hα).div_const _).contDiffAt.differentiableAt (by simp)
    exact hcoef.smul (differentiableAt_sectionCoord γ _
      ((((hG_smooth i).comp contMDiff_sphereLatitudeLoop) t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt _ (TangentSpace (𝓡 2)) _))
  have he_par (t : ℝ) : alongCurve
      (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) γ e t = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_; rw [inner_zero_left]
    have ha : HasDerivAt
        (fun r ↦ mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) (γ r) (e r))
        (-(Real.cos (θ - t / Real.sqrt 2) / Real.sqrt 2) •
          (γ t : EuclideanSpace ℝ (Fin 3))) t :=
      (hasDerivAt_sphereLatitudeVector θ t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ mvfderiv_coe_sphereLatitudeTangent θ r)
    rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_alongCurve_eq_inner
        (contMDiff_coe_sphere (m := 2) (γ t)) inner_tangentSpace_sphere
        (contMDiff_sphereLatitudeLoop.mdifferentiable (by simp) t) (he_coord t) ha w,
      real_inner_smul_left, inner_coe_mvfderiv_subtypeVal_sphere, mul_zero]
  have hpt := CovariantDerivative.eq_curveParallelSection_of_alongCurve_eq_zero
    (leviCivitaConnection (𝓡 2) _)
    RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn
    contMDiff_sphereLatitudeLoop (t₀ := 0) he_coord he_par rfl (2 * Real.pi)
  rw [RiemannianGeometry.parallelTransport_def, RiemannianGeometry.parallelSection_def, ← hpt]

/-- **Nontrivial Levi–Civita holonomy witness on `S²`**: parallel transport once around the
colatitude `π / 4` loop rotates `T_{γ(0)} S²` by exact angle `π √2`. -/
theorem sphere_latitudeLoop_nontrivial_holonomy :
    let γ := sphereLatitudeLoop
    let p₀ := γ 0
    let P : TangentSpace (𝓡 2) p₀ → TangentSpace (𝓡 2) p₀ := fun v ↦
      tangentSpaceCast (𝓡 2) (γ (2 * Real.pi)) p₀
        (RiemannianGeometry.parallelTransport
          contMDiff_sphereLatitudeLoop 0 (2 * Real.pi) v)
    (∃ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p₀),
      P (b 0) = Real.cos (Real.pi * Real.sqrt 2) • b 0 +
        Real.sin (Real.pi * Real.sqrt 2) • b 1 ∧
      P (b 1) = -Real.sin (Real.pi * Real.sqrt 2) • b 0 +
        Real.cos (Real.pi * Real.sqrt 2) • b 1) ∧
      (∀ v : TangentSpace (𝓡 2) p₀,
        inner ℝ (P v) v = Real.cos (Real.pi * Real.sqrt 2) * ‖v‖ ^ 2) ∧
      (∀ v : TangentSpace (𝓡 2) p₀, v ≠ 0 → P v ≠ v) := by
  intro γ p₀ P
  let b₀ : TangentSpace (𝓡 2) p₀ := sphereLatitudeTangent 0 0
  let b₁ : TangentSpace (𝓡 2) p₀ := sphereLatitudeTangent (-Real.pi / 2) 0
  have hb₀_coe : mvfderiv (𝓡 2)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p₀ b₀ =
      WithLp.toLp 2 ![0, 1, 0] := by
    rw [mvfderiv_coe_sphereLatitudeTangent]
    ext i; fin_cases i <;> simp [sphereLatitudeVector]
  have hb₁_coe : mvfderiv (𝓡 2)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p₀ b₁ =
      WithLp.toLp 2 ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2] := by
    rw [mvfderiv_coe_sphereLatitudeTangent]
    ext i; fin_cases i <;> simp [sphereLatitudeVector, neg_div]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have horth : Orthonormal ℝ ![b₀, b₁] := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [inner_tangentSpace_sphere, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [hb₀_coe, hb₁_coe]
    field_simp; linarith
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![b₀, b₁]) := by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
      TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p₀) := OrthonormalBasis.mk horth hsp
  have hb0 : b 0 = b₀ := by simp [b]
  have hb1 : b 1 = b₁ := by simp [b]
  have hcast : ∀ (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hq : q = p₀)
      (u : TangentSpace (𝓡 2) q),
      mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p₀
        (tangentSpaceCast (𝓡 2) q p₀ u) =
      mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        q u := by rintro q rfl u; rfl
  have hP_coe (θ : ℝ) :
      mvfderiv (𝓡 2)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p₀
        (P (sphereLatitudeTangent θ 0)) = sphereLatitudeVector θ (2 * Real.pi) := by
    dsimp only [P]
    rw [parallelTransport_sphereLatitudeTangent θ, hcast _ sphereLatitudeLoop_two_pi,
      mvfderiv_coe_sphereLatitudeTangent]
  have h2pi : 2 * Real.pi / Real.sqrt 2 = Real.pi * Real.sqrt 2 := by field_simp; linarith
  have hinj : Function.Injective (mvfderiv (𝓡 2)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p₀) :=
    injective_mvfderiv_subtypeVal_sphere p₀
  have hPb0 : P (b 0) =
      Real.cos (Real.pi * Real.sqrt 2) • b 0 + Real.sin (Real.pi * Real.sqrt 2) • b 1 := by
    apply hinj
    rw [hb0, hb1, hP_coe 0, map_add, map_smul, map_smul, hb₀_coe, hb₁_coe]
    ext i; fin_cases i <;>
      simp [sphereLatitudeVector, h2pi, Real.sin_two_pi, Real.cos_two_pi, neg_div]; ring
  have hPb1 : P (b 1) =
      -Real.sin (Real.pi * Real.sqrt 2) • b 0 + Real.cos (Real.pi * Real.sqrt 2) • b 1 := by
    have hvec : sphereLatitudeVector (-Real.pi / 2) (2 * Real.pi) =
        WithLp.toLp 2 ![Real.cos (Real.pi * Real.sqrt 2) / Real.sqrt 2,
          -Real.sin (Real.pi * Real.sqrt 2),
          -Real.cos (Real.pi * Real.sqrt 2) / Real.sqrt 2] := by
      have harg : -Real.pi / 2 - 2 * Real.pi / Real.sqrt 2 =
          -(Real.pi * Real.sqrt 2 + Real.pi / 2) := by rw [h2pi]; ring
      dsimp only [sphereLatitudeVector]
      rw [harg, Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
        Real.cos_two_pi, Real.sin_two_pi]
      ext i; fin_cases i <;> simp; ring
    apply hinj
    rw [hb0, hb1, hP_coe (-Real.pi / 2), hvec, map_add, map_smul, map_smul, hb₀_coe, hb₁_coe]
    ext i; fin_cases i <;> simp [neg_div] <;> ring
  have hP_add (u w : TangentSpace (𝓡 2) p₀) : P (u + w) = P u + P w := by
    dsimp only [P]
    rw [map_add]
    have hcast_add : ∀ (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hq : q = p₀)
        (a c : TangentSpace (𝓡 2) q),
        tangentSpaceCast (𝓡 2) q p₀ (a + c) =
          tangentSpaceCast (𝓡 2) q p₀ a + tangentSpaceCast (𝓡 2) q p₀ c := by
      rintro q rfl a c; rfl
    exact hcast_add _ sphereLatitudeLoop_two_pi _ _
  have hP_smul (c : ℝ) (u : TangentSpace (𝓡 2) p₀) : P (c • u) = c • P u := by
    dsimp only [P]
    rw [map_smul]
    have hcast_smul : ∀ (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hq : q = p₀)
        (a : TangentSpace (𝓡 2) q),
        tangentSpaceCast (𝓡 2) q p₀ (c • a) = c • tangentSpaceCast (𝓡 2) q p₀ a := by
      rintro q rfl a; rfl
    exact hcast_smul _ sphereLatitudeLoop_two_pi _
  have hinner_all (v : TangentSpace (𝓡 2) p₀) :
      inner ℝ (P v) v = Real.cos (Real.pi * Real.sqrt 2) * ‖v‖ ^ 2 := by
    have hb00 : inner ℝ (b 0) (b 0) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
    have hb11 : inner ℝ (b 1) (b 1) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
    have hb01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
    have hb10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
    have hv : v = inner ℝ (b 0) v • b 0 + inner ℝ (b 1) v • b 1 := by
      have h := (b.sum_repr' v).symm
      simpa [Fin.sum_univ_two] using h
    have hnorm : ‖v‖ ^ 2 = inner ℝ (b 0) v ^ 2 + inner ℝ (b 1) v ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hv]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hb00, hb01, hb10, hb11]
      ring
    conv_lhs => rw [hv, hP_add, hP_smul, hP_smul, hPb0, hPb1]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb00, hb01, hb10, hb11]
    rw [hnorm]
    ring
  have hcos_lt : Real.cos (Real.pi * Real.sqrt 2) < 1 := by
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt1 : Real.pi < Real.pi * Real.sqrt 2 :=
      lt_mul_of_one_lt_right Real.pi_pos hsqrt_gt
    have hlt2 : Real.pi * Real.sqrt 2 < 2 * Real.pi := by nlinarith [Real.pi_pos]
    have hcos_eq :
        Real.cos (Real.pi * Real.sqrt 2) = Real.cos (2 * Real.pi - Real.pi * Real.sqrt 2) := by
      rw [Real.cos_two_pi_sub]
    rw [hcos_eq, ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  refine ⟨⟨b, hPb0, hPb1⟩, hinner_all, fun v hv hPv ↦ ?_⟩
  have hsq : ‖v‖ ^ 2 = Real.cos (Real.pi * Real.sqrt 2) * ‖v‖ ^ 2 := by
    calc ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
      _ = inner ℝ (P v) v := by rw [hPv]
      _ = Real.cos (Real.pi * Real.sqrt 2) * ‖v‖ ^ 2 := hinner_all v
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

end EuclideanAndSphereHolonomy

end RiemannianGeometry

namespace TauCeti.UpperHalfSpace

open CovariantDerivative

/-- On the upper half-space model `ℍ^{d+1}`, the Ricci tensor is `-d • g`. -/
theorem ricciTensor_eq_smul_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x : UpperHalfSpace E) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)).ricciTensor x =
      (-(Module.finrank ℝ E : ℝ)) • innerₗ (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) := by
  ext u v
  rw [ricciTensor_eq, LinearMap.smul_apply, LinearMap.smul_apply,
    innerₗ_apply_apply, smul_eq_mul]

/-- On `ℍ^{d+1}` (`d ≠ 1`), the Weyl tensor vanishes identically. -/
theorem weylTensor_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x : UpperHalfSpace E) (hdim : Module.finrank ℝ E ≠ 1) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)).weylTensor x = 0 := by
  have hn : Module.finrank ℝ (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) ≠ 2 := by
    rw [TauCeti.finrank_tangentSpace, (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq,
      Module.finrank_prod, Module.finrank_self]; omega
  exact CovariantDerivative.weylTensor_eq_zero_of_curvatureTensor_eq_smul_inner_sub _
    x (-1) hn (curvatureTensor_eq x)

end TauCeti.UpperHalfSpace

namespace TauCeti.Nil

open CovariantDerivative

/-- Left-invariant orthonormal basis of `Nil` at `p`. -/
@[expose] def orthoBasis (p : Nil) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  let f : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := fun i ↦ match i with
    | 0 => (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm (1, 0, 0)
    | 1 => (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm (0, 1, p.x)
    | 2 => (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm (0, 0, 1)
  OrthonormalBasis.mk (v := f)
    (by refine orthonormal_iff_ite.mpr fun i j ↦ ?_
        rw [inner_def p (f i) (f j)]; fin_cases i <;> fin_cases j <;> simp [f])
    (by rw [top_le_iff]; refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
        set V := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v
        have hv : v = V.1 • f 0 + V.2.1 • f 1 + (V.2.2 - p.x * V.2.1) • f 2 := by
          apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).injective
          simp only [f, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
          exact Prod.ext (by simp [V]) (Prod.ext (by simp [V]) (by simp [V]; ring))
        rw [hv]; exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

private theorem orthoBasis_pair_orthonormal (p : Nil) {i j : Fin 3} (hij : i ≠ j) :
    Orthonormal ℝ ![orthoBasis p i, orthoBasis p j] := by
  convert (orthoBasis p).orthonormal.comp ![i, j] (fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all) using 1
  ext k; fin_cases k <;> rfl

/-- On `Nil`, the horizontal two-plane `span{e₀, e₁}` has sectional curvature `-3 / 4`. -/
theorem sectionalCurvature_ortho_zero_one (p : Nil) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) p
      (orthoBasis p 0) (orthoBasis p 1) = -3 / 4 := by
  rw [sectionalCurvature_eq_of_orthonormal (cov := leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil)
    (h := orthoBasis_pair_orthonormal p (by decide)), inner_def]
  simp [orthoBasis, curvatureTensor_eq]

/-- On `Nil`, the vertical two-plane `span{e₀, e₂}` has sectional curvature `1 / 4`. -/
theorem sectionalCurvature_ortho_zero_two (p : Nil) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) p
      (orthoBasis p 0) (orthoBasis p 2) = 1 / 4 := by
  rw [sectionalCurvature_eq_of_orthonormal (cov := leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil)
    (h := orthoBasis_pair_orthonormal p (by decide)), inner_def]
  simp [orthoBasis, curvatureTensor_eq]

/-- At every point of `Nil`, sectional curvature is non-constant (`-3/4 ≠ 1/4`). -/
theorem not_exists_hasSectionalCurvatureAt (p : Nil) :
    ¬ ∃ κ : ℝ, (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) p κ := by
  rintro ⟨κ, hκ⟩
  have heq₁ := hκ.sectionalCurvature_eq _ _
    (orthoBasis_pair_orthonormal p (by decide : (0 : Fin 3) ≠ 1)).linearIndependent
  have heq₂ := hκ.sectionalCurvature_eq _ _
    (orthoBasis_pair_orthonormal p (by decide : (0 : Fin 3) ≠ 2)).linearIndependent
  rw [sectionalCurvature_ortho_zero_one] at heq₁
  rw [sectionalCurvature_ortho_zero_two] at heq₂
  linarith

end TauCeti.Nil

namespace RiemannianGeometry

open TauCeti

/-- **Comparative curvature witness**: `S³` and `ℍ³` have constant sectional curvature `1` and
`-1`, whereas `Nil` does not have pointwise constant sectional curvature. -/
theorem spaceForm_vs_nil_curvature_witness :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
    ((leviCivitaConnection (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 3)) 1) ∧
    ((leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection _) (-1)) ∧
    (∀ p : Nil, ¬ ∃ κ : ℝ,
      (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ)) p κ) :=
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  ⟨hasConstantSectionalCurvature_sphere,
   UpperHalfSpace.hasConstantSectionalCurvature,
   Nil.not_exists_hasSectionalCurvatureAt⟩

end RiemannianGeometry
