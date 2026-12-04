/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.HybridizableDG.Mesh
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Broken Polynomial Spaces, Trace Faithfulness, and Integration by Parts

Formalizes multivariate bounded-degree polynomial spaces, ambient evaluation and differential
operators, restricted polynomial spaces on cells and mesh facets, broken scalar/velocity and
homogeneous-Dirichlet skeleton finite-element spaces on general conforming polyhedral meshes
(`PolyhedralMesh`), cellwise and facetwise weighted $L^2$ trace faithfulness, exact
finite-element dimension formulas (including the hyperplane-ideal restriction kernel dimension and
low-dimensional specializations), constant-kernel characterization for the polynomial gradient,
broken integration by parts, interior-facet flux conservation, and elementwise mass conservation.

## Main definitions

* `PaperLib.HybridizableDG.mvPolySpace`, `polyEval`, `polyEvalLM`, `polyGrad`, `polyEvalVec`,
  `polyDiv`, `polyRestrictLM`, `restrictedPolySpace`, `polyRestrictTo`
* `PaperLib.HybridizableDG.BrokenScalarSpace`, `BrokenVelocitySpace`, `SkeletonSpace`,
  `singleIntFaceSkeleton`, `brokenGrad`, `brokenDiv`, `singleCellScalar`, `cellIndicatorScalar`,
  `singleCellVelocity`, `evalBrokenScalar`, `evalBrokenVelocity`, `extendFaceFun`, `evalSkeleton`,
  `volumeScalarPairing`, `volumeVecPairing`, `bdryPairing`, `velocityNormalTrace`

## Main results

* `PaperLib.HybridizableDG.eq_zero_of_polyEval_eq_zero_on_isOpen`,
  `eq_zero_of_setIntegral_weight_sq_polyEval_eq_zero`,
  `eq_zero_of_setIntegral_cell_sq_polyEval_eq_zero`,
  `eq_zero_of_setIntegral_cell_norm_sq_polyEvalVec_eq_zero`,
  `mvPolySpaceEquivRestrictedOfIsOpen`, `brokenScalarEquivCellRestricted`,
  `brokenScalarEquivClosureCellRestricted`, `finrank_restrictedPolySpace_cell`,
  `finrank_brokenScalarSpace`, `finrank_brokenVelocitySpace`
* `PaperLib.HybridizableDG.eq_zero_on_face_of_setIntegral_weight_sq_eq_zero`,
  `eq_zero_of_setIntegral_face_weight_sq_eq_zero`, `finrank_restrictedPolySpace_face`,
  `skeletonSpaceEquivIntFaces`, `finrank_skeletonSpace`,
  `polyGrad_eq_zero_on_cell_iff_exists_const`, `finrank_ker_polyRestrictTo_face`
* `PaperLib.HybridizableDG.cell_integration_by_parts_poly`, `broken_integration_by_parts`,
  `bdryPairing_skeleton_eq_zero_iff_intFace_sum_eq_zero`,
  `sum_face_integral_eq_cell_integral_of_mass_balance`

## References

* Bernardo Cockburn, Jayadeep Gopalakrishnan, and Raytcho Lazarov, *Unified Hybridization of
  Discontinuous Galerkin, Mixed, and Continuous Galerkin Methods for Second Order Elliptic
  Problems*, SIAM J. Numer. Anal. 47 (2009), 1319–1365. DOI `10.1137/070706616`.
* Susanne C. Brenner and L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  Springer, 2008. DOI `10.1007/978-0-387-75934-0`.
* Gary Cohen and Sébastien Pernet, *Finite Element and Discontinuous Galerkin Methods for
  Transient Wave Equations*, Springer, 2017. DOI `10.1007/978-94-017-7761-2`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.HybridizableDG

/-! ### 1. Multivariate Polynomial Spaces, Evaluation, and Differential Operators -/

section MvPolyCalculus

/-- Space $\mathcal{P}_k(\mathbb{R}^d)$ of formal $d$-variate real polynomials of total degree at
most $k$. -/
def mvPolySpace (d k : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin d) ℝ k

/-- Definitional unfolding of `mvPolySpace`. -/
theorem mvPolySpace_def (d k : ℕ) :
    mvPolySpace d k = MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by rfl

@[simp, grind =]
theorem mem_mvPolySpace_iff {d k : ℕ} {p : MvPolynomial (Fin d) ℝ} :
    p ∈ mvPolySpace d k ↔ p.totalDegree ≤ k :=
  MvPolynomial.mem_restrictTotalDegree (Fin d) k p

/-- Exact real dimension $\dim_{\mathbb{R}} \mathcal{P}_k(\mathbb{R}^d) = \binom{d + k}{k}$. -/
theorem finrank_mvPolySpace (d k : ℕ) :
    Module.finrank ℝ (mvPolySpace d k) = (d + k).choose k := by
  rw [mvPolySpace_def, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
    add_comm k d, Nat.choose_symm_add]

/-- Every bounded-degree multivariate polynomial space `mvPolySpace d k` is finite-dimensional over
`ℝ`. -/
instance finiteDimensional_mvPolySpace (d k : ℕ) : FiniteDimensional ℝ (mvPolySpace d k) :=
  Module.finite_of_finrank_pos <| by
    rw [finrank_mvPolySpace]; exact Nat.choose_pos (Nat.le_add_left k d)

/-- Degree monotonicity `k₁ ≤ k₂ → mvPolySpace d k₁ ≤ mvPolySpace d k₂`. -/
theorem mvPolySpace_mono {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : mvPolySpace d k₁ ≤ mvPolySpace d k₂ :=
  MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ h
/-- Every constant polynomial `MvPolynomial.C c` belongs to `mvPolySpace d k`. -/
theorem const_mem_mvPolySpace {d k : ℕ} (c : ℝ) : MvPolynomial.C c ∈ mvPolySpace d k := by simp
/-- The constant polynomial `1` belongs to `mvPolySpace d k`. -/
theorem one_mem_mvPolySpace (d k : ℕ) : (1 : MvPolynomial (Fin d) ℝ) ∈ mvPolySpace d k := by simp

variable {d : ℕ}

/-- Evaluate a formal $d$-variate real polynomial $p$ at a point $x \in \mathbb{R}^d$. -/
def polyEval (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) p

/-- Definitional unfolding of `polyEval`. -/
theorem polyEval_def (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyEval p x = MvPolynomial.eval (fun i ↦ x i) p := by rfl

@[simp, grind =] theorem polyEval_zero (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (0 : MvPolynomial (Fin d) ℝ) x = 0 := by simp [polyEval_def]
@[simp, grind =] theorem polyEval_one (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (1 : MvPolynomial (Fin d) ℝ) x = 1 := by simp [polyEval_def]
@[simp, grind =] theorem polyEval_C (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) x = c := by simp [polyEval_def]
@[simp, grind =] theorem polyEval_X (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) x = x i := by simp [polyEval_def]
@[simp, grind =] theorem polyEval_add (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (p + q) x = polyEval p x + polyEval q x := by
  simp [polyEval_def]
@[simp, grind =] theorem polyEval_neg (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (-p) x = -polyEval p x := by simp [polyEval_def]
@[simp, grind =] theorem polyEval_sub (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (p - q) x = polyEval p x - polyEval q x := by
  simp [polyEval_def]
@[simp, grind =] theorem polyEval_mul (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (p * q) x = polyEval p x * polyEval q x := by
  simp [polyEval_def]
@[simp, grind =] theorem polyEval_pow (p : MvPolynomial (Fin d) ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (p ^ n) x = (polyEval p x) ^ n := by
  simp [polyEval_def]
@[simp, grind =] theorem polyEval_smul (c : ℝ) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (c • p) x = c * polyEval p x := by
  simp [polyEval_def, Algebra.smul_def]
@[simp] theorem polyEval_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (∑ a ∈ s, f a) x = ∑ a ∈ s, polyEval (f a) x := by simp [polyEval_def]

/-- Linear map evaluating formal $d$-variate polynomials as functions on `EuclideanSpace ℝ (Fin d)`.
-/
def polyEvalLM (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun p x := polyEval p x
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp
/-- Definitional unfolding of `polyEvalLM`. -/
theorem polyEvalLM_def (d : ℕ) (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyEvalLM d p x = polyEval p x := by rfl
@[simp, grind =] theorem polyEvalLM_apply (d : ℕ) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEvalLM d p x = polyEval p x := by rfl

/-- Ambient evaluation of any multivariate polynomial on $\mathbb{R}^d$ is smooth of arbitrary
order. -/
theorem contDiff_polyEval {n : WithTop ℕ∞} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ n (polyEval p) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap p).contDiff
/-- Ambient evaluation of any multivariate polynomial on $\mathbb{R}^d$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_polyEval (p : MvPolynomial (Fin d) ℝ) : Continuous (polyEval p) :=
  (contDiff_polyEval (n := 0) p).continuous
/-- Polynomial evaluation is integrable on every cell of a conforming polyhedral mesh. -/
theorem integrableOn_cell_polyEval {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) (K : M.Cell) (p : MvPolynomial (Fin d) ℝ) :
    IntegrableOn (polyEval p) (M.cell K) volume :=
  ((continuous_polyEval p).continuousOn.integrableOn_compact
    (M.isCompact_closure_cell K)).mono_set subset_closure

/-- Formal gradient $\nabla p = (\partial_0 p, \dots, \partial_{d-1} p)$ of a $d$-variate
polynomial. -/
def polyGrad (p : MvPolynomial (Fin d) ℝ) : Fin d → MvPolynomial (Fin d) ℝ :=
  fun i ↦ MvPolynomial.pderiv i p
/-- Definitional unfolding of `polyGrad`. -/
theorem polyGrad_def (p : MvPolynomial (Fin d) ℝ) : polyGrad p = fun i ↦ MvPolynomial.pderiv i p :=
  by rfl
@[simp, grind =] theorem polyGrad_apply (p : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    polyGrad p i = MvPolynomial.pderiv i p := by rfl

/-- Evaluate a $d$-tuple of formal polynomials at $x \in \mathbb{R}^d$ as a vector in
`EuclideanSpace ℝ (Fin d)`. -/
def polyEvalVec (v : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ polyEval (v i) x
/-- Definitional unfolding of `polyEvalVec`. -/
theorem polyEvalVec_def (v : Fin d → MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyEvalVec v x = WithLp.toLp 2 fun i ↦ polyEval (v i) x := by rfl

@[simp, grind =] theorem polyEvalVec_apply (v : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : polyEvalVec v x i = polyEval (v i) x := by rfl
@[simp, grind =] theorem polyEvalVec_zero (x : EuclideanSpace ℝ (Fin d)) :
    polyEvalVec (0 : Fin d → MvPolynomial (Fin d) ℝ) x = 0 := by ext i; simp
@[simp, grind =] theorem polyEvalVec_add (u v : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    polyEvalVec (u + v) x = polyEvalVec u x + polyEvalVec v x := by ext i; simp
@[simp, grind =] theorem polyEvalVec_neg (v : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEvalVec (-v) x = -polyEvalVec v x := by ext i; simp
@[simp, grind =] theorem polyEvalVec_sub (u v : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    polyEvalVec (u - v) x = polyEvalVec u x - polyEvalVec v x := by ext i; simp
@[simp, grind =] theorem polyEvalVec_smul (c : ℝ) (v : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEvalVec (c • v) x = c • polyEvalVec v x := by ext i; simp

/-- Formal divergence $\mathrm{div}\,v = \sum_{i=0}^{d-1} \partial_i v_i$ of a $d$-tuple of formal
polynomials. -/
def polyDiv (v : Fin d → MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, MvPolynomial.pderiv i (v i)

/-- Definitional unfolding of `polyDiv`. -/
theorem polyDiv_def (v : Fin d → MvPolynomial (Fin d) ℝ) :
    polyDiv v = ∑ i : Fin d, MvPolynomial.pderiv i (v i) := by rfl

/-- The Fréchet derivative of `polyEval p` at `x` is the inner product functional against the
evaluated formal gradient `polyEvalVec (polyGrad p) x`. -/
theorem hasFDerivAt_polyEval (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (polyEval p) (innerSL ℝ (polyEvalVec (polyGrad p) x)) x :=
  ((p.hasFDerivAt_eval (EuclideanSpace.equiv (Fin d) ℝ x)).comp x
    (EuclideanSpace.equiv (Fin d) ℝ).hasFDerivAt).congr_fderiv <| by
    ext w
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, polyEval_def,
      PiLp.coe_continuousLinearEquiv, mul_comm]

/-- Applying `fderiv ℝ (polyEval p) x` to a direction `w` computes the Euclidean inner product
`⟪polyEvalVec (polyGrad p) x, w⟫`. -/
theorem fderiv_polyEval_apply (p : MvPolynomial (Fin d) ℝ) (x w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (polyEval p) x w = ⟪polyEvalVec (polyGrad p) x, w⟫ := by
  rw [(hasFDerivAt_polyEval p x).fderiv, innerSL_apply_apply]

/-- Ambient evaluation of any polynomial vector field on $\mathbb{R}^d$ is smooth of arbitrary
order. -/
theorem contDiff_polyEvalVec {n : WithTop ℕ∞} (v : Fin d → MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ n (polyEvalVec v) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun i ↦ contDiff_polyEval (v i))

/-- The trace of the Fréchet derivative of `polyEvalVec v` at `x` agrees with the evaluated formal
divergence `polyEval (polyDiv v) x`. -/
theorem trace_fderiv_polyEvalVec (v : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (polyEvalVec v) x).toLinearMap =
      polyEval (polyDiv v) x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b, polyDiv_def, polyEval_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : HasFDerivAt (polyEval (v i))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (polyEvalVec v) x)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := polyEvalVec v x)).comp x
      ((contDiff_polyEvalVec (n := 1) v).differentiable one_ne_zero x).hasFDerivAt
  have hproj := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (b i)) hcomp.fderiv.symm
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at hproj
  have hb : b i = EuclideanSpace.single i (1 : ℝ) := EuclideanSpace.basisFun_apply (Fin d) ℝ i
  rw [ContinuousLinearMap.coe_coe, hb, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [hb] at hproj
  rw [hproj, fderiv_polyEval_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    polyEvalVec_apply, polyGrad_apply]

/-- Partial differentiation lowers total degree: if `p ∈ mvPolySpace d (k + 1)`, then every
gradient component `polyGrad p i` belongs to `mvPolySpace d k`. -/
theorem polyGrad_mem_mvPolySpace_of_succ {k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ mvPolySpace d (k + 1)) (i : Fin d) : polyGrad p i ∈ mvPolySpace d k := by
  rw [mem_mvPolySpace_iff] at hp; rw [mem_mvPolySpace_iff, polyGrad_apply]
  have := MvPolynomial.totalDegree_pderiv_le i p; omega

/-- Every gradient component of `p ∈ mvPolySpace d k` remains in `mvPolySpace d k`. -/
theorem polyGrad_mem_mvPolySpace {k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ mvPolySpace d k) (i : Fin d) : polyGrad p i ∈ mvPolySpace d k := by
  rw [mem_mvPolySpace_iff] at hp; rw [mem_mvPolySpace_iff, polyGrad_apply]
  have := MvPolynomial.totalDegree_pderiv_le i p; omega

/-- The formal divergence of a polynomial vector field in `[mvPolySpace d (k + 1)]^d` belongs to
`mvPolySpace d k`. -/
theorem polyDiv_mem_mvPolySpace_of_succ {k : ℕ} {v : Fin d → MvPolynomial (Fin d) ℝ}
    (hv : ∀ i, v i ∈ mvPolySpace d (k + 1)) : polyDiv v ∈ mvPolySpace d k :=
  sum_mem fun i _ ↦ polyGrad_mem_mvPolySpace_of_succ (hv i) i
/-- The formal divergence of a polynomial vector field in `[mvPolySpace d k]^d` belongs to
`mvPolySpace d k`. -/
theorem polyDiv_mem_mvPolySpace {k : ℕ} {v : Fin d → MvPolynomial (Fin d) ℝ}
    (hv : ∀ i, v i ∈ mvPolySpace d k) : polyDiv v ∈ mvPolySpace d k :=
  sum_mem fun i _ ↦ polyGrad_mem_mvPolySpace (hv i) i

end MvPolyCalculus

/-! ### 2. Restricted Polynomial Spaces and Broken HDG Spaces -/

section BrokenSpaces

/-- Linear map restricting formal $d$-variate polynomials to real-valued functions on a subset
$S \subseteq \mathbb{R}^d$. -/
def polyRestrictLM (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] (S → ℝ) where
  toFun p x := polyEval p x.1
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- Definitional unfolding of `polyRestrictLM`. -/
theorem polyRestrictLM_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : MvPolynomial (Fin d) ℝ) (x : S) : polyRestrictLM d S p x = polyEval p x.1 := by rfl
@[simp, grind =] theorem polyRestrictLM_apply (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : MvPolynomial (Fin d) ℝ) (x : S) : polyRestrictLM d S p x = polyEval p x.1 := by rfl

/-- Restricted polynomial space $P_k(S) \subseteq \mathbb{R}^S$, defined as the image of
`mvPolySpace d k` under pointwise restriction to $S \subseteq \mathbb{R}^d$. -/
def restrictedPolySpace (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (S → ℝ) :=
  (mvPolySpace d k).map (polyRestrictLM d S)

/-- Definitional unfolding of `restrictedPolySpace`. -/
theorem restrictedPolySpace_def (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    restrictedPolySpace d k S = (mvPolySpace d k).map (polyRestrictLM d S) := by rfl
@[grind =] theorem mem_restrictedPolySpace_iff {d k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {g : S → ℝ} :
    g ∈ restrictedPolySpace d k S ↔ ∃ p ∈ mvPolySpace d k, (fun x : S ↦ polyEval p x.1) = g :=
  Submodule.mem_map

/-- Every restricted polynomial space `restrictedPolySpace d k S` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_restrictedPolySpace (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    FiniteDimensional ℝ (restrictedPolySpace d k S) :=
  inferInstanceAs (Module.Finite ℝ ((mvPolySpace d k).map (polyRestrictLM d S)))

/-- Every function in `restrictedPolySpace d k S` is continuous on `S` in the subspace topology. -/
theorem continuous_of_mem_restrictedPolySpace {d k : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {g : S → ℝ} (hg : g ∈ restrictedPolySpace d k S) : Continuous g := by
  obtain ⟨p, _, rfl⟩ := mem_restrictedPolySpace_iff.1 hg
  exact (continuous_polyEval p).comp continuous_subtype_val

/-- Degree monotonicity `k₁ ≤ k₂ → restrictedPolySpace d k₁ S ≤ restrictedPolySpace d k₂ S`. -/
theorem restrictedPolySpace_mono {d k₁ k₂ : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (h : k₁ ≤ k₂) :
    restrictedPolySpace d k₁ S ≤ restrictedPolySpace d k₂ S :=
  Submodule.map_mono (mvPolySpace_mono h)

/-- Surjective linear restriction map `mvPolySpace d k →ₗ[ℝ] restrictedPolySpace d k S`. -/
def polyRestrictTo (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    mvPolySpace d k →ₗ[ℝ] restrictedPolySpace d k S where
  toFun p := ⟨polyRestrictLM d S p.1, Submodule.mem_map_of_mem p.2⟩
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- Definitional unfolding of `polyRestrictTo`. -/
theorem polyRestrictTo_def (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) (p : mvPolySpace d k) :
    (polyRestrictTo d k S p : S → ℝ) = polyRestrictLM d S p.1 := by rfl
@[simp, grind =] theorem coe_polyRestrictTo_apply (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : mvPolySpace d k) (x : S) : (polyRestrictTo d k S p : S → ℝ) x = polyEval p.1 x.1 := by rfl

/-- `polyRestrictTo d k S` is surjective onto `restrictedPolySpace d k S`. -/
theorem surjective_polyRestrictTo (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Function.Surjective (polyRestrictTo d k S) := fun ⟨_, hg⟩ ↦
  let ⟨p, hp, hpg⟩ := Submodule.mem_map.1 hg; ⟨⟨p, hp⟩, Subtype.ext hpg⟩

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Broken scalar polynomial space $W_h^k = \prod_{K \in \mathcal{M}_h} \mathcal{P}_k(\mathbb{R}^d)$
on a conforming polyhedral mesh `M`. -/
@[expose] def BrokenScalarSpace (M : PolyhedralMesh d Ω) (k : ℕ) := M.Cell → mvPolySpace d k
/-- Definitional unfolding of `BrokenScalarSpace`. -/
theorem brokenScalarSpace_def (M : PolyhedralMesh d Ω) (k : ℕ) :
    BrokenScalarSpace M k = (M.Cell → mvPolySpace d k) := rfl
/-- Additive commutative group structure on `BrokenScalarSpace M k`. -/
instance instAddCommGroupBrokenScalarSpace (M : PolyhedralMesh d Ω) (k : ℕ) :
    AddCommGroup (BrokenScalarSpace M k) :=
  inferInstanceAs (AddCommGroup (M.Cell → mvPolySpace d k))
/-- Real vector space structure on `BrokenScalarSpace M k`. -/
instance instModuleBrokenScalarSpace (M : PolyhedralMesh d Ω) (k : ℕ) :
    Module ℝ (BrokenScalarSpace M k) := inferInstanceAs (Module ℝ (M.Cell → mvPolySpace d k))
/-- Finite-dimensionality of `BrokenScalarSpace M k` over `ℝ`. -/
instance instFiniteDimensionalBrokenScalarSpace (M : PolyhedralMesh d Ω) (k : ℕ) :
    FiniteDimensional ℝ (BrokenScalarSpace M k) :=
  inferInstanceAs (FiniteDimensional ℝ (M.Cell → mvPolySpace d k))

/-- Broken vector polynomial velocity space
$\bm{V}_h^k = \prod_{K \in \mathcal{M}_h} [\mathcal{P}_k(\mathbb{R}^d)]^d$ on `M`. -/
@[expose] def BrokenVelocitySpace (M : PolyhedralMesh d Ω) (k : ℕ) :=
  M.Cell → Fin d → mvPolySpace d k

/-- Definitional unfolding of `BrokenVelocitySpace`. -/
theorem brokenVelocitySpace_def (M : PolyhedralMesh d Ω) (k : ℕ) :
    BrokenVelocitySpace M k = (M.Cell → Fin d → mvPolySpace d k) := rfl

/-- Additive commutative group structure on `BrokenVelocitySpace M k`. -/
instance instAddCommGroupBrokenVelocitySpace (M : PolyhedralMesh d Ω) (k : ℕ) :
    AddCommGroup (BrokenVelocitySpace M k) :=
  inferInstanceAs (AddCommGroup (M.Cell → Fin d → mvPolySpace d k))
/-- Real vector space structure on `BrokenVelocitySpace M k`. -/
instance instModuleBrokenVelocitySpace (M : PolyhedralMesh d Ω) (k : ℕ) :
    Module ℝ (BrokenVelocitySpace M k) :=
  inferInstanceAs (Module ℝ (M.Cell → Fin d → mvPolySpace d k))
/-- Finite-dimensionality of `BrokenVelocitySpace M k` over `ℝ`. -/
instance instFiniteDimensionalBrokenVelocitySpace (M : PolyhedralMesh d Ω) (k : ℕ) :
    FiniteDimensional ℝ (BrokenVelocitySpace M k) :=
  inferInstanceAs (FiniteDimensional ℝ (M.Cell → Fin d → mvPolySpace d k))

/-- Homogeneous-Dirichlet skeleton polynomial trace space $M_h^k$. -/
def SkeletonSpace (M : PolyhedralMesh d Ω) (k : ℕ) :
    Submodule ℝ (∀ F : M.Face, restrictedPolySpace d k (M.face F)) where
  carrier := {μ | ∀ F ∈ M.bdryFaces, μ F = 0}
  add_mem' h₁ h₂ F hF := by simp [h₁ F hF, h₂ F hF]
  zero_mem' _ _ := rfl
  smul_mem' c _ h F hF := by simp [h F hF]

/-- Definitional unfolding of `SkeletonSpace`. -/
theorem skeletonSpace_def (M : PolyhedralMesh d Ω) (k : ℕ) :
    (SkeletonSpace M k : Set (∀ F : M.Face, restrictedPolySpace d k (M.face F))) =
      {μ | ∀ F ∈ M.bdryFaces, μ F = 0} := by rfl
/-- Finite-dimensionality of `SkeletonSpace M k` over `ℝ`. -/
instance finiteDimensional_skeletonSpace (M : PolyhedralMesh d Ω) (k : ℕ) :
    FiniteDimensional ℝ (SkeletonSpace M k) := inferInstance

section SpaceOps

variable {M : PolyhedralMesh d Ω} {k : ℕ}

@[ext] theorem BrokenScalarSpace.ext {w₁ w₂ : BrokenScalarSpace M k}
    (h : ∀ K : M.Cell, w₁ K = w₂ K) : w₁ = w₂ := funext h
@[simp] theorem BrokenScalarSpace.zero_apply (K : M.Cell) :
    (0 : BrokenScalarSpace M k) K = 0 := rfl
@[simp, grind =] theorem BrokenScalarSpace.add_apply (w₁ w₂ : BrokenScalarSpace M k) (K : M.Cell) :
    (w₁ + w₂) K = w₁ K + w₂ K := rfl
@[simp, grind =] theorem BrokenScalarSpace.neg_apply (w : BrokenScalarSpace M k) (K : M.Cell) :
    (-w) K = -(w K) := rfl
@[simp, grind =] theorem BrokenScalarSpace.sub_apply (w₁ w₂ : BrokenScalarSpace M k) (K : M.Cell) :
    (w₁ - w₂) K = w₁ K - w₂ K := rfl
@[simp, grind =] theorem BrokenScalarSpace.smul_apply (c : ℝ) (w : BrokenScalarSpace M k)
    (K : M.Cell) : (c • w) K = c • w K := rfl

@[ext] theorem BrokenVelocitySpace.ext {v₁ v₂ : BrokenVelocitySpace M k}
    (h : ∀ (K : M.Cell) (i : Fin d), v₁ K i = v₂ K i) : v₁ = v₂ := funext₂ h
@[simp] theorem BrokenVelocitySpace.zero_apply (K : M.Cell) (i : Fin d) :
    (0 : BrokenVelocitySpace M k) K i = 0 := rfl
@[simp, grind =] theorem BrokenVelocitySpace.add_apply (u v : BrokenVelocitySpace M k)
    (K : M.Cell) (i : Fin d) : (u + v) K i = u K i + v K i := rfl
@[simp, grind =] theorem BrokenVelocitySpace.neg_apply (v : BrokenVelocitySpace M k)
    (K : M.Cell) (i : Fin d) : (-v) K i = -(v K i) := rfl
@[simp, grind =] theorem BrokenVelocitySpace.sub_apply (u v : BrokenVelocitySpace M k)
    (K : M.Cell) (i : Fin d) : (u - v) K i = u K i - v K i := rfl
@[simp, grind =] theorem BrokenVelocitySpace.smul_apply (c : ℝ) (v : BrokenVelocitySpace M k)
    (K : M.Cell) (i : Fin d) : (c • v) K i = c • v K i := rfl

@[grind =] theorem mem_skeletonSpace_iff
    {μ : ∀ F : M.Face, restrictedPolySpace d k (M.face F)} :
    μ ∈ SkeletonSpace M k ↔ ∀ F ∈ M.bdryFaces, μ F = 0 := Iff.rfl

/-- Every skeleton trace `μ : SkeletonSpace M k` vanishes on every boundary face `F ∈ M.bdryFaces`.
-/
theorem apply_eq_zero_of_mem_bdryFaces (μ : SkeletonSpace M k) {F : M.Face}
    (hF : F ∈ M.bdryFaces) : μ.1 F = 0 := μ.2 F hF

/-- Construct an element of `SkeletonSpace M k` supported on a single interior face `F ∈ M.intFaces`
with prescribed trace `g : restrictedPolySpace d k (M.face F)` and zero on all other faces. -/
def singleIntFaceSkeleton {F : M.Face} (hF : F ∈ M.intFaces)
    (g : restrictedPolySpace d k (M.face F)) : SkeletonSpace M k := by
  classical
  refine ⟨Pi.single (M := fun F' ↦ restrictedPolySpace d k (M.face F')) F g, fun F' hF' ↦ ?_⟩
  refine Pi.single_eq_of_ne (M := fun F' ↦ restrictedPolySpace d k (M.face F')) ?_ g
  rintro rfl
  exact Finset.disjoint_left.1 M.disjoint_int_bdry hF hF'

@[simp] theorem singleIntFaceSkeleton_apply_self {F : M.Face} (hF : F ∈ M.intFaces)
    (g : restrictedPolySpace d k (M.face F)) :
    (singleIntFaceSkeleton hF g).1 F = g := by
  classical exact Pi.single_eq_same (M := fun F' ↦ restrictedPolySpace d k (M.face F')) F g

@[simp] theorem singleIntFaceSkeleton_apply_of_ne {F F' : M.Face} (hF : F ∈ M.intFaces)
    (g : restrictedPolySpace d k (M.face F)) (hne : F' ≠ F) :
    (singleIntFaceSkeleton hF g).1 F' = 0 := by
  classical exact Pi.single_eq_of_ne (M := fun F' ↦ restrictedPolySpace d k (M.face F')) hne g

/-- Cellwise polynomial gradient $\nabla_h : W_h^k \to \bm{V}_h^k$. -/
def brokenGrad : BrokenScalarSpace M k →ₗ[ℝ] BrokenVelocitySpace M k where
  toFun w K i := ⟨polyGrad (w K).1 i, polyGrad_mem_mvPolySpace (w K).2 i⟩
  map_add' w₁ w₂ := BrokenVelocitySpace.ext fun K i ↦ Subtype.ext <| by
    change polyGrad (w₁ K + w₂ K).1 i = polyGrad (w₁ K).1 i + polyGrad (w₂ K).1 i; simp
  map_smul' c w := BrokenVelocitySpace.ext fun K i ↦ Subtype.ext <| by
    change polyGrad (c • w K).1 i = c • polyGrad (w K).1 i; simp

/-- Definitional unfolding of `brokenGrad`. -/
theorem brokenGrad_def (w : BrokenScalarSpace M k) (K : M.Cell) (i : Fin d) :
    (brokenGrad w K i).1 = polyGrad (w K).1 i := by rfl
@[simp, grind =] theorem coe_brokenGrad_apply (w : BrokenScalarSpace M k) (K : M.Cell)
    (i : Fin d) : (brokenGrad w K i).1 = polyGrad (w K).1 i := by rfl

/-- Cellwise polynomial divergence $\nabla_h \cdot : \bm{V}_h^k \to W_h^k$. -/
def brokenDiv : BrokenVelocitySpace M k →ₗ[ℝ] BrokenScalarSpace M k where
  toFun v K := ⟨polyDiv (fun i ↦ (v K i).1), polyDiv_mem_mvPolySpace fun i ↦ (v K i).2⟩
  map_add' v₁ v₂ := BrokenScalarSpace.ext fun K ↦ Subtype.ext <| by
    change polyDiv (fun i ↦ (v₁ K i + v₂ K i).1) =
      polyDiv (fun i ↦ (v₁ K i).1) + polyDiv (fun i ↦ (v₂ K i).1)
    simp [polyDiv_def, Finset.sum_add_distrib]
  map_smul' c v := BrokenScalarSpace.ext fun K ↦ Subtype.ext <| by
    change polyDiv (fun i ↦ (c • v K i).1) = c • polyDiv (fun i ↦ (v K i).1)
    simp [polyDiv_def, Finset.smul_sum]

/-- Definitional unfolding of `brokenDiv`. -/
theorem brokenDiv_def (v : BrokenVelocitySpace M k) (K : M.Cell) :
    (brokenDiv v K).1 = polyDiv (fun i ↦ (v K i).1) := by rfl
@[simp, grind =] theorem coe_brokenDiv_apply (v : BrokenVelocitySpace M k) (K : M.Cell) :
    (brokenDiv v K).1 = polyDiv (fun i ↦ (v K i).1) := by rfl

/-- Broken scalar polynomial equal to `p` on cell `K` and `0` on all other cells. -/
def singleCellScalar (K : M.Cell) (p : mvPolySpace d k) : BrokenScalarSpace M k := by
  classical exact Pi.single (M := fun _ : M.Cell ↦ mvPolySpace d k) K p
@[simp] theorem singleCellScalar_apply_self (K : M.Cell) (p : mvPolySpace d k) :
    singleCellScalar K p K = p := by
  classical exact Pi.single_eq_same (M := fun _ : M.Cell ↦ mvPolySpace d k) K p
@[simp] theorem singleCellScalar_apply_of_ne {K L : M.Cell} (p : mvPolySpace d k) (hne : L ≠ K) :
    singleCellScalar K p L = 0 := by
  classical exact Pi.single_eq_of_ne (M := fun _ : M.Cell ↦ mvPolySpace d k) hne p

/-- Cell indicator broken scalar polynomial $\bm{1}_K \in W_h^k$, equal to `1` on cell `K` and `0`
on all `L ≠ K`. -/
def cellIndicatorScalar (K : M.Cell) : BrokenScalarSpace M k :=
  singleCellScalar K ⟨1, one_mem_mvPolySpace d k⟩
/-- Definitional unfolding of `cellIndicatorScalar`. -/
theorem cellIndicatorScalar_def (K : M.Cell) :
    cellIndicatorScalar (k := k) K = singleCellScalar K ⟨1, one_mem_mvPolySpace d k⟩ := by rfl
@[simp] theorem coe_cellIndicatorScalar_self (K : M.Cell) :
    (cellIndicatorScalar (k := k) K K).1 = 1 := by simp [cellIndicatorScalar_def]
@[simp] theorem cellIndicatorScalar_apply_of_ne {K L : M.Cell} (hne : L ≠ K) :
    cellIndicatorScalar (k := k) K L = 0 := by simp [cellIndicatorScalar_def, hne]
@[simp] theorem brokenGrad_cellIndicatorScalar (K : M.Cell) :
    brokenGrad (cellIndicatorScalar (k := k) K) = 0 := by
  classical
  refine BrokenVelocitySpace.ext fun L i ↦ Subtype.ext ?_
  by_cases hLK : L = K
  · subst hLK; simp
  · simp [cellIndicatorScalar_apply_of_ne hLK]

/-- Broken polynomial velocity field equal to `v` on cell `K` and `0` on all other cells. -/
def singleCellVelocity (K : M.Cell) (v : Fin d → mvPolySpace d k) : BrokenVelocitySpace M k := by
  classical exact Pi.single (M := fun _ : M.Cell ↦ Fin d → mvPolySpace d k) K v
@[simp] theorem singleCellVelocity_apply_self (K : M.Cell) (v : Fin d → mvPolySpace d k) :
    singleCellVelocity K v K = v := by
  classical exact Pi.single_eq_same (M := fun _ : M.Cell ↦ Fin d → mvPolySpace d k) K v
@[simp] theorem singleCellVelocity_apply_of_ne {K L : M.Cell} (v : Fin d → mvPolySpace d k)
    (hne : L ≠ K) : singleCellVelocity K v L = 0 := by
  classical exact Pi.single_eq_of_ne (M := fun _ : M.Cell ↦ Fin d → mvPolySpace d k) hne v

/-- Ambient cellwise evaluation of a broken scalar polynomial `w : BrokenScalarSpace M k`. -/
def evalBrokenScalar (w : BrokenScalarSpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := polyEval (w K).1 x

/-- Definitional unfolding of `evalBrokenScalar`. -/
theorem evalBrokenScalar_def (w : BrokenScalarSpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) : evalBrokenScalar w K x = polyEval (w K).1 x := by rfl

@[simp, grind =] theorem evalBrokenScalar_zero (K : M.Cell) (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenScalar (0 : BrokenScalarSpace M k) K x = 0 := by simp [evalBrokenScalar_def]
@[simp, grind =] theorem evalBrokenScalar_add (w₁ w₂ : BrokenScalarSpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenScalar (w₁ + w₂) K x = evalBrokenScalar w₁ K x + evalBrokenScalar w₂ K x := by
  simp [evalBrokenScalar_def]
@[simp, grind =] theorem evalBrokenScalar_neg (w : BrokenScalarSpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenScalar (-w) K x = -evalBrokenScalar w K x := by simp [evalBrokenScalar_def]
@[simp, grind =] theorem evalBrokenScalar_sub (w₁ w₂ : BrokenScalarSpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenScalar (w₁ - w₂) K x = evalBrokenScalar w₁ K x - evalBrokenScalar w₂ K x := by
  simp [evalBrokenScalar_def]
@[simp, grind =] theorem evalBrokenScalar_smul (c : ℝ) (w : BrokenScalarSpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenScalar (c • w) K x = c * evalBrokenScalar w K x := by simp [evalBrokenScalar_def]
@[simp] theorem evalBrokenScalar_cellIndicator_self (K : M.Cell) (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenScalar (cellIndicatorScalar (k := k) K) K x = 1 := by simp [evalBrokenScalar_def]
@[simp] theorem evalBrokenScalar_cellIndicator_of_ne {K L : M.Cell} (hne : L ≠ K)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenScalar (cellIndicatorScalar (k := k) K) L x = 0 := by
  simp [evalBrokenScalar_def, cellIndicatorScalar_apply_of_ne hne]

/-- Ambient cellwise evaluation of a broken velocity polynomial `v : BrokenVelocitySpace M k`. -/
def evalBrokenVelocity (v : BrokenVelocitySpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  polyEvalVec (fun i ↦ (v K i).1) x

/-- Definitional unfolding of `evalBrokenVelocity`. -/
theorem evalBrokenVelocity_def (v : BrokenVelocitySpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenVelocity v K x = polyEvalVec (fun i ↦ (v K i).1) x := by rfl

@[simp, grind =] theorem evalBrokenVelocity_apply (v : BrokenVelocitySpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    evalBrokenVelocity v K x i = polyEval (v K i).1 x := by rfl
@[simp, grind =] theorem evalBrokenVelocity_zero (K : M.Cell) (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenVelocity (0 : BrokenVelocitySpace M k) K x = 0 := by ext i; simp
@[simp, grind =] theorem evalBrokenVelocity_add (u v : BrokenVelocitySpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenVelocity (u + v) K x = evalBrokenVelocity u K x + evalBrokenVelocity v K x := by
  ext i; simp
@[simp, grind =] theorem evalBrokenVelocity_neg (v : BrokenVelocitySpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenVelocity (-v) K x = -evalBrokenVelocity v K x := by ext i; simp
@[simp, grind =] theorem evalBrokenVelocity_sub (u v : BrokenVelocitySpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenVelocity (u - v) K x = evalBrokenVelocity u K x - evalBrokenVelocity v K x := by
  ext i; simp
@[simp, grind =] theorem evalBrokenVelocity_smul (c : ℝ) (v : BrokenVelocitySpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenVelocity (c • v) K x = c • evalBrokenVelocity v K x := by ext i; simp
@[simp] theorem evalBrokenVelocity_brokenGrad (w : BrokenScalarSpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenVelocity (brokenGrad w) K x = polyEvalVec (polyGrad (w K).1) x := by rfl
@[simp] theorem evalBrokenScalar_brokenDiv (v : BrokenVelocitySpace M k) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalBrokenScalar (brokenDiv v) K x = polyEval (polyDiv fun i ↦ (v K i).1) x := by rfl

/-- Extend a function `g : F → ℝ` defined on a subset `F ⊆ ℝ^d` by `0` outside `F`. -/
def extendFaceFun {F : Set (EuclideanSpace ℝ (Fin d))} (g : F → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  have := Classical.propDecidable (y ∈ F)
  if hy : y ∈ F then g ⟨y, hy⟩ else 0
/-- Definitional unfolding of `extendFaceFun`. -/
theorem extendFaceFun_def {F : Set (EuclideanSpace ℝ (Fin d))} (g : F → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    extendFaceFun g y =
      @dite ℝ (y ∈ F) (Classical.propDecidable _) (fun hy ↦ g ⟨y, hy⟩) (fun _ ↦ 0) := by rfl
@[simp, grind =] theorem extendFaceFun_of_mem {F : Set (EuclideanSpace ℝ (Fin d))} (g : F → ℝ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ F) : extendFaceFun g y = g ⟨y, hy⟩ := by
  simp [extendFaceFun_def, hy]
@[simp, grind =] theorem extendFaceFun_of_notMem {F : Set (EuclideanSpace ℝ (Fin d))} (g : F → ℝ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ F) : extendFaceFun g y = 0 := by
  simp [extendFaceFun_def, hy]

/-- Ambient facetwise evaluation of a skeleton trace `μ : SkeletonSpace M k`, extended by `0`
outside `M.face F`. -/
def evalSkeleton (μ : SkeletonSpace M k) (F : M.Face) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  extendFaceFun (μ.1 F).1 y
/-- Definitional unfolding of `evalSkeleton`. -/
theorem evalSkeleton_def (μ : SkeletonSpace M k) (F : M.Face) (y : EuclideanSpace ℝ (Fin d)) :
    evalSkeleton μ F y = extendFaceFun (μ.1 F).1 y := by rfl
@[simp, grind =] theorem evalSkeleton_of_mem (μ : SkeletonSpace M k) (F : M.Face)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ M.face F) :
    evalSkeleton μ F y = (μ.1 F).1 ⟨y, hy⟩ := extendFaceFun_of_mem (μ.1 F).1 hy
@[simp, grind =] theorem evalSkeleton_of_notMem (μ : SkeletonSpace M k) (F : M.Face)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ M.face F) :
    evalSkeleton μ F y = 0 := extendFaceFun_of_notMem (μ.1 F).1 hy
/-- `evalSkeleton μ F` vanishes identically on $\mathbb{R}^d$ for every boundary face
`F ∈ M.bdryFaces`. -/
theorem evalSkeleton_eq_zero_of_mem_bdryFaces (μ : SkeletonSpace M k) {F : M.Face}
    (hF : F ∈ M.bdryFaces) (y : EuclideanSpace ℝ (Fin d)) : evalSkeleton μ F y = 0 := by
  by_cases hy : y ∈ M.face F <;> simp [hy, apply_eq_zero_of_mem_bdryFaces μ hF]

/-- Outward normal trace $\bm{v}_{h,K}(y) \cdot n_{K,F}$ of a broken polynomial velocity field
`v : BrokenVelocitySpace M k` on `(K, F)`. -/
def velocityNormalTrace (v : BrokenVelocitySpace M k) (K : M.Cell) (F : M.Face)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪evalBrokenVelocity v K y, M.outNormal K F⟫
/-- Definitional unfolding of `velocityNormalTrace`. -/
theorem velocityNormalTrace_def (v : BrokenVelocitySpace M k) (K : M.Cell) (F : M.Face)
    (y : EuclideanSpace ℝ (Fin d)) :
    velocityNormalTrace v K F y = ⟪evalBrokenVelocity v K y, M.outNormal K F⟫ := by rfl
/-- Restricting `velocityNormalTrace v K F` to `M.face F` defines an element of
`restrictedPolySpace d k (M.face F)`. -/
theorem velocityNormalTrace_mem_restrictedPolySpace (v : BrokenVelocitySpace M k) (K : M.Cell)
    (F : M.Face) :
    (fun y : M.face F ↦ velocityNormalTrace v K F y.1) ∈ restrictedPolySpace d k (M.face F) := by
  rw [mem_restrictedPolySpace_iff]
  refine ⟨∑ i : Fin d, M.outNormal K F i • (v K i).1,
    sum_mem fun i _ ↦ Submodule.smul_mem _ _ (v K i).2, ?_⟩
  ext y
  simp [velocityNormalTrace_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

end SpaceOps

/-- Broken scalar volume pairing $(\varphi, \psi)_{\mathcal{T}_h} = \sum_{K \in \mathcal{M}_h}
\int_K \varphi_K(x)\,\psi_K(x)\,dx$. -/
def volumeScalarPairing (M : PolyhedralMesh d Ω)
    (φ ψ : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ K : M.Cell, ∫ x in M.cell K, φ K x * ψ K x
/-- Definitional unfolding of `volumeScalarPairing`. -/
theorem volumeScalarPairing_def (M : PolyhedralMesh d Ω)
    (φ ψ : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ) :
    volumeScalarPairing M φ ψ = ∑ K : M.Cell, ∫ x in M.cell K, φ K x * ψ K x := by rfl

/-- Broken vector volume pairing $(\bm{u}, \bm{v})_{\mathcal{T}_h} = \sum_{K \in \mathcal{M}_h}
\int_K \langle \bm{u}_K(x), \bm{v}_K(x) \rangle\,dx$. -/
def volumeVecPairing (M : PolyhedralMesh d Ω)
    (u v : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ K : M.Cell, ∫ x in M.cell K, ⟪u K x, v K x⟫
/-- Definitional unfolding of `volumeVecPairing`. -/
theorem volumeVecPairing_def (M : PolyhedralMesh d Ω)
    (u v : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    volumeVecPairing M u v = ∑ K : M.Cell, ∫ x in M.cell K, ⟪u K x, v K x⟫ := by rfl

/-- Broken cell-boundary pairing $\langle \varphi, \psi \rangle_{\partial \mathcal{T}_h} =
\sum_{K \in \mathcal{M}_h} \sum_{F \in \mathcal{E}_K} \int_F \varphi_{K,F}(y)\,\psi_{K,F}(y)\,
d\mathcal{H}^{d-1}(y)$. -/
def bdryPairing (M : PolyhedralMesh d Ω)
    (φ ψ : M.Cell → M.Face → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ K : M.Cell, ∑ F ∈ M.cellFaces K, ∫ y in M.face F, φ K F y * ψ K F y ∂μHE[d - 1]
/-- Definitional unfolding of `bdryPairing`. -/
theorem bdryPairing_def (M : PolyhedralMesh d Ω)
    (φ ψ : M.Cell → M.Face → EuclideanSpace ℝ (Fin d) → ℝ) :
    bdryPairing M φ ψ =
      ∑ K : M.Cell, ∑ F ∈ M.cellFaces K, ∫ y in M.face F, φ K F y * ψ K F y ∂μHE[d - 1] := by rfl

end BrokenSpaces

/-! ### 3. Polynomial Nondegeneracy, Dimensions, and Constant Kernel -/

section FaithfulnessAndDimensions

private lemma eval_linePoly {d : ℕ} (x₀ v : EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) (t : ℝ) :
    Polynomial.eval t
        (MvPolynomial.aeval
          (fun i : Fin d ↦ Polynomial.C (x₀ i) + Polynomial.C (v i) * Polynomial.X) p) =
      polyEval p (x₀ + t • v) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm (v i) t]

/-- If a formal multivariate polynomial `p` vanishes at every point of a nonempty open set
`U ⊆ ℝ^d`, then `p = 0`. -/
theorem eq_zero_of_polyEval_eq_zero_on_isOpen {d : ℕ} {p : MvPolynomial (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, polyEval p x = 0) : p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hall (y : EuclideanSpace ℝ (Fin d)) : polyEval p y = 0 := by
    let v := y - x₀
    let P : Polynomial ℝ :=
      MvPolynomial.aeval
        (fun i : Fin d ↦ Polynomial.C (x₀ i) + Polynomial.C (v i) * Polynomial.X) p
    have hline_open : IsOpen ((fun t : ℝ ↦ x₀ + t • v) ⁻¹' U) :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hline_open 0 (by simpa using hx₀)
    have hP0 : P = 0 := by
      by_contra hP
      let pts : Fin (P.natDegree + 1) → ℝ := fun m ↦ (δ / 2) / ((m : ℝ) + 1)
      have hinj : Function.Injective pts := fun m₁ m₂ hm ↦ by
        have hpos₁ : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
        have hpos₂ : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
        have hmul := mul_left_cancel₀ (half_pos hδ).ne' ((div_eq_div_iff hpos₁.ne' hpos₂.ne').1 hm)
        exact Fin.ext (Nat.cast_injective (by linarith : (m₁ : ℝ) = (m₂ : ℝ)))
      have hsub : Finset.univ.image pts ⊆ P.roots.toFinset := fun t ht ↦ by
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(m : ℕ).cast_nonneg (α := ℝ)]
        have hpts_pos : 0 < pts m := by dsimp [pts]; positivity
        have hpts_le : pts m ≤ δ / 2 := div_le_self (half_pos hδ).le hm1
        refine (eval_linePoly x₀ v p (pts m)).trans (hzero _ (hball ?_))
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpts_pos]; linarith
      have hcard₁ : P.natDegree + 1 = (Finset.univ.image pts).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hcard₂ : (Finset.univ.image pts).card ≤ P.natDegree :=
        (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
      omega
    have heval1 : polyEval p (x₀ + (1 : ℝ) • v) = 0 := by
      rw [← eval_linePoly, show MvPolynomial.aeval _ p = P from rfl, hP0, Polynomial.eval_zero]
    simpa [v] using heval1
  exact MvPolynomial.funext fun z ↦ hall (WithLp.toLp 2 z)

private lemma eq_zero_on_isOpen_of_setIntegral_eq_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f U) (hf_nn : ∀ x ∈ U, 0 ≤ f x)
    (hf_int : IntegrableOn f U volume) (hint0 : ∫ x in U, f x = 0) : ∀ x ∈ U, f x = 0 := by
  have hae_nn : 0 ≤ᵐ[volume.restrict U] f := (ae_restrict_mem hU.measurableSet).mono hf_nn
  have hae0 : f =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hf_int).1 hint0
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet] at hae0
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨r₂, hr₂, hosc⟩ := Metric.continuousOn_iff.1 hf_cont x₀ hx₀ (f x₀ / 2) (half_pos hpos)
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hsub : ball x₀ (min r₁ r₂) ⊆ {x | ¬(x ∈ U → f x = 0)} := fun x hx himp ↦ by
    have hxU : x ∈ U := hballU (lt_of_lt_of_le (mem_ball.1 hx) (min_le_left _ _))
    have hdist := hosc x hxU (lt_of_lt_of_le (mem_ball.1 hx) (min_le_right _ _))
    rw [Real.dist_eq, himp hxU, zero_sub, abs_neg, abs_of_pos hpos] at hdist
    linarith
  exact (isOpen_ball.measure_pos volume (nonempty_ball.2 hr)).ne'
    (measure_mono_null hsub (ae_iff.1 hae0))

/-- **Weighted $L^2$ nondegeneracy on nonempty open sets**: if `U ⊆ ℝ^d` is nonempty and open,
`ω` is continuous and strictly positive on `U`, `ω * (polyEval p)^2` is integrable on `U`, and
`∫ x in U, ω x * (polyEval p x) ^ 2 = 0`, then `p = 0`. -/
theorem eq_zero_of_setIntegral_weight_sq_polyEval_eq_zero {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty)
    {ω : EuclideanSpace ℝ (Fin d) → ℝ} (hω_cont : ContinuousOn ω U)
    (hω_pos : ∀ x ∈ U, 0 < ω x) {p : MvPolynomial (Fin d) ℝ}
    (hint : IntegrableOn (fun x ↦ ω x * (polyEval p x) ^ 2) U volume)
    (hzero : ∫ x in U, ω x * (polyEval p x) ^ 2 = 0) : p = 0 := by
  have hpt := eq_zero_on_isOpen_of_setIntegral_eq_zero hU
    (hω_cont.mul (((continuous_polyEval p).pow 2).continuousOn))
    (fun x hx ↦ mul_nonneg (hω_pos x hx).le (sq_nonneg _)) hint hzero
  exact eq_zero_of_polyEval_eq_zero_on_isOpen hU hne fun x hx ↦
    sq_eq_zero_iff.1 ((mul_eq_zero.1 (hpt x hx)).resolve_left (hω_pos x hx).ne')

/-- Restriction `polyRestrictTo d k S` is bijective whenever `S` contains a nonempty open set `U`.
-/
theorem bijective_polyRestrictTo_of_superset_isOpen {d : ℕ} (k : ℕ)
    {U S : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) (hUS : U ⊆ S) :
    Function.Bijective (polyRestrictTo d k S) :=
  ⟨fun p q hpq ↦ Subtype.ext <| sub_eq_zero.1 <|
    eq_zero_of_polyEval_eq_zero_on_isOpen hU hne fun x hx ↦ by
      have hxS := congrFun (congrArg Subtype.val hpq) ⟨x, hUS hx⟩
      simp only [coe_polyRestrictTo_apply] at hxS; simp [hxS],
   surjective_polyRestrictTo d k S⟩

/-- Linear isomorphism $\mathcal{P}_k(\mathbb{R}^d) \simeq_{\mathbb{R}} P_k(S)$ whenever $S$
contains a nonempty open set $U \subseteq S$. -/
def mvPolySpaceEquivRestrictedOfSupersetIsOpen {d : ℕ} (k : ℕ)
    {U S : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) (hUS : U ⊆ S) :
    mvPolySpace d k ≃ₗ[ℝ] restrictedPolySpace d k S :=
  LinearEquiv.ofBijective (polyRestrictTo d k S)
    (bijective_polyRestrictTo_of_superset_isOpen k hU hne hUS)

@[simp] theorem coe_mvPolySpaceEquivRestrictedOfSupersetIsOpen_apply {d : ℕ} (k : ℕ)
    {U S : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) (hUS : U ⊆ S)
    (p : mvPolySpace d k) (x : S) :
    (mvPolySpaceEquivRestrictedOfSupersetIsOpen k hU hne hUS p : S → ℝ) x = polyEval p.1 x.1 :=
  congrFun (congrArg Subtype.val (LinearEquiv.ofBijective_apply
    (f := polyRestrictTo d k S)
    (hf := bijective_polyRestrictTo_of_superset_isOpen k hU hne hUS) p)) x

/-- Linear isomorphism $\mathcal{P}_k(\mathbb{R}^d) \simeq_{\mathbb{R}} P_k(U)$ for any nonempty
open set $U \subseteq \mathbb{R}^d$. -/
def mvPolySpaceEquivRestrictedOfIsOpen {d : ℕ} (k : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) :
    mvPolySpace d k ≃ₗ[ℝ] restrictedPolySpace d k U :=
  mvPolySpaceEquivRestrictedOfSupersetIsOpen k hU hne Subset.rfl

@[simp] theorem coe_mvPolySpaceEquivRestrictedOfIsOpen_apply {d : ℕ} (k : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty)
    (p : mvPolySpace d k) (x : U) :
    (mvPolySpaceEquivRestrictedOfIsOpen k hU hne p : U → ℝ) x = polyEval p.1 x.1 :=
  coe_mvPolySpaceEquivRestrictedOfSupersetIsOpen_apply k hU hne Subset.rfl p x

section MeshFaithfulness

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Cellwise $L^2$ faithfulness: if `∫ x in M.cell K, (polyEval p x) ^ 2 = 0`, then `p = 0`. -/
theorem eq_zero_of_setIntegral_cell_sq_polyEval_eq_zero (K : M.Cell)
    {p : MvPolynomial (Fin d) ℝ} (h : ∫ x in M.cell K, (polyEval p x) ^ 2 = 0) : p = 0 :=
  eq_zero_of_setIntegral_weight_sq_polyEval_eq_zero (M.isOpen_cell K) (M.cell_nonempty K)
    continuousOn_const (fun _ _ ↦ one_pos)
    ((((continuous_polyEval p).pow 2).const_mul 1).continuousOn.integrableOn_compact
      (M.isCompact_closure_cell K) |>.mono_set subset_closure) (by simpa using h)

/-- Cellwise vector $L^2$ faithfulness: if `∫ x in M.cell K, ‖polyEvalVec v x‖ ^ 2 = 0`, then
`v = 0`. -/
theorem eq_zero_of_setIntegral_cell_norm_sq_polyEvalVec_eq_zero (K : M.Cell)
    {v : Fin d → MvPolynomial (Fin d) ℝ}
    (h : ∫ x in M.cell K, ‖polyEvalVec v x‖ ^ 2 = 0) : v = 0 := by
  have hcont : Continuous fun x ↦ ‖polyEvalVec v x‖ ^ 2 :=
    (contDiff_polyEvalVec (n := 0) v).continuous.norm.pow 2
  have hpt := eq_zero_on_isOpen_of_setIntegral_eq_zero (M.isOpen_cell K) hcont.continuousOn
    (fun _ _ ↦ sq_nonneg _)
    ((hcont.continuousOn.integrableOn_compact (M.isCompact_closure_cell K)).mono_set
      subset_closure) h
  funext i
  refine eq_zero_of_polyEval_eq_zero_on_isOpen (M.isOpen_cell K) (M.cell_nonempty K) fun x hx ↦ ?_
  have hv0 : polyEvalVec v x = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (hpt x hx))
  simpa using congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) hv0

/-- Linear isomorphism $W_h^k \simeq_{\mathbb{R}} \prod_{K \in \mathcal{M}_h} P_k(K)$. -/
def brokenScalarEquivCellRestricted (k : ℕ) :
    BrokenScalarSpace M k ≃ₗ[ℝ] ∀ K : M.Cell, restrictedPolySpace d k (M.cell K) :=
  LinearEquiv.piCongrRight fun K ↦
    mvPolySpaceEquivRestrictedOfIsOpen k (M.isOpen_cell K) (M.cell_nonempty K)

@[simp] theorem coe_brokenScalarEquivCellRestricted_apply (k : ℕ) (w : BrokenScalarSpace M k)
    (K : M.Cell) (x : M.cell K) :
    (brokenScalarEquivCellRestricted M k w K : M.cell K → ℝ) x = evalBrokenScalar w K x.1 :=
  coe_mvPolySpaceEquivRestrictedOfIsOpen_apply k (M.isOpen_cell K) (M.cell_nonempty K) (w K) x

/-- Linear isomorphism $W_h^k \simeq_{\mathbb{R}} \prod_{K \in \mathcal{M}_h} P_k(\overline{K})$. -/
def brokenScalarEquivClosureCellRestricted (k : ℕ) :
    BrokenScalarSpace M k ≃ₗ[ℝ] ∀ K : M.Cell, restrictedPolySpace d k (closure (M.cell K)) :=
  LinearEquiv.piCongrRight fun K ↦
    mvPolySpaceEquivRestrictedOfSupersetIsOpen k (M.isOpen_cell K) (M.cell_nonempty K)
      subset_closure

@[simp] theorem coe_brokenScalarEquivClosureCellRestricted_apply (k : ℕ)
    (w : BrokenScalarSpace M k) (K : M.Cell) (x : closure (M.cell K)) :
    (brokenScalarEquivClosureCellRestricted M k w K : closure (M.cell K) → ℝ) x =
      evalBrokenScalar w K x.1 :=
  coe_mvPolySpaceEquivRestrictedOfSupersetIsOpen_apply k (M.isOpen_cell K) (M.cell_nonempty K)
    subset_closure (w K) x

/-- Exact cell polynomial dimension $\dim_{\mathbb{R}} P_k(K) = \binom{d + k}{k}$. -/
theorem finrank_restrictedPolySpace_cell (k : ℕ) (K : M.Cell) :
    Module.finrank ℝ (restrictedPolySpace d k (M.cell K)) = (d + k).choose k := by
  rw [← (mvPolySpaceEquivRestrictedOfIsOpen k (M.isOpen_cell K) (M.cell_nonempty K)).finrank_eq,
    finrank_mvPolySpace]

/-- Exact broken scalar space dimension
$\dim_{\mathbb{R}} W_h^k = (\#\mathcal{M}_h) \binom{d + k}{k}$. -/
theorem finrank_brokenScalarSpace (k : ℕ) :
    Module.finrank ℝ (BrokenScalarSpace M k) = Fintype.card M.Cell * (d + k).choose k := by
  change Module.finrank ℝ (M.Cell → mvPolySpace d k) = _
  rw [Module.finrank_pi_fintype]; simp [finrank_mvPolySpace]

/-- Exact broken velocity space dimension
$\dim_{\mathbb{R}} \bm{V}_h^k = d\,(\#\mathcal{M}_h) \binom{d + k}{k}$. -/
theorem finrank_brokenVelocitySpace (k : ℕ) :
    Module.finrank ℝ (BrokenVelocitySpace M k) = d * Fintype.card M.Cell * (d + k).choose k := by
  change Module.finrank ℝ (M.Cell → Fin d → mvPolySpace d k) = _
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, finrank_mvPolySpace, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-! #### Facet Hyperplane Isometry, Trace Nondegeneracy, and Skeleton Dimensions -/

private lemma nonempty_faceOrthoBasis (F : M.Face) :
    Nonempty (OrthonormalBasis (Fin (d - 1)) ℝ (ℝ ∙ M.faceNormal F)ᗮ) := by
  have hν0 : M.faceNormal F ≠ 0 := norm_ne_zero_iff.1 (M.faceNormal_norm F ▸ one_ne_zero)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact (Nat.sub_add_cancel M.dim_pos).symm⟩
  have hdim : Module.finrank ℝ (ℝ ∙ M.faceNormal F)ᗮ = d - 1 :=
    Submodule.finrank_orthogonal_span_singleton hν0
  exact ⟨(stdOrthonormalBasis ℝ (ℝ ∙ M.faceNormal F)ᗮ).reindex (finCongr hdim)⟩

section FacetChart

variable {F : M.Face} (b : OrthonormalBasis (Fin (d - 1)) ℝ (ℝ ∙ M.faceNormal F)ᗮ)

private def faceChart (w : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  M.faceOffset F • M.faceNormal F + (b.repr.symm w : EuclideanSpace ℝ (Fin d))

private lemma isometry_faceChart : Isometry (faceChart M b) :=
  (TauCeti.isometry_smul_add_coe (ν := M.faceNormal F) (M.faceOffset F)).comp b.repr.symm.isometry

private lemma range_faceChart :
    range (faceChart M b) = {x | ⟪x, M.faceNormal F⟫ = M.faceOffset F} := by
  ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    have hz : ⟪((b.repr.symm w : (ℝ ∙ M.faceNormal F)ᗮ) : EuclideanSpace ℝ (Fin d)),
        M.faceNormal F⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (b.repr.symm w).2
    simp [faceChart, inner_add_left, real_inner_smul_left, M.faceNormal_norm F, hz]
  · have hz : x - M.faceOffset F • M.faceNormal F ∈ (ℝ ∙ M.faceNormal F)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, M.faceNormal_norm F, hx.out]; ring
    exact ⟨b.repr ⟨x - M.faceOffset F • M.faceNormal F, hz⟩, by simp [faceChart]⟩

private lemma setIntegral_face_eq_preimage (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y in M.face F, Φ y ∂μHE[d - 1] =
      ∫ w in faceChart M b ⁻¹' M.face F, Φ (faceChart M b w) := by
  let H := {x : EuclideanSpace ℝ (Fin d) | ⟪x, M.faceNormal F⟫ = M.faceOffset F}
  have hHF : H ∩ M.face F = M.face F := inter_eq_right.2 (M.face_subset_hyperplane F)
  have hpre_meas : MeasurableSet (faceChart M b ⁻¹' M.face F) :=
    (M.measurableSet_face F).preimage (isometry_faceChart M b).continuous.measurable
  have hcomp := (b.measurePreserving_repr_symm.integral_comp
    b.repr.symm.isometry.isClosedEmbedding.measurableEmbedding
    (fun z : (ℝ ∙ M.faceNormal F)ᗮ ↦
      (M.face F).indicator Φ (M.faceOffset F • M.faceNormal F + z))).symm
  have hind : (fun w ↦ (M.face F).indicator Φ (faceChart M b w)) =
      (faceChart M b ⁻¹' M.face F).indicator (fun w ↦ Φ (faceChart M b w)) := by
    ext w; by_cases hw : faceChart M b w ∈ M.face F <;> simp [hw]
  calc ∫ y in M.face F, Φ y ∂μHE[d - 1]
      = ∫ y in H, (M.face F).indicator Φ y ∂μHE[d - 1] := by
        rw [setIntegral_indicator (M.measurableSet_face F), hHF]
    _ = ∫ y in H, (M.face F).indicator Φ y
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
        rw [finrank_euclideanSpace_fin]
    _ = ∫ z : (ℝ ∙ M.faceNormal F)ᗮ,
          (M.face F).indicator Φ (M.faceOffset F • M.faceNormal F + z) :=
        TauCeti.setIntegral_setOf_inner_eq (M.faceNormal_norm F) (M.faceOffset F) _
    _ = ∫ w : EuclideanSpace ℝ (Fin (d - 1)), (M.face F).indicator Φ (faceChart M b w) := hcomp
    _ = ∫ w in faceChart M b ⁻¹' M.face F, Φ (faceChart M b w) := by
        rw [hind, integral_indicator hpre_meas]

private lemma convex_preimage_faceChart : Convex ℝ (faceChart M b ⁻¹' M.face F) := by
  intro u hu v hv t₁ t₂ ht₁ ht₂ hsum
  have hlin : faceChart M b (t₁ • u + t₂ • v) = t₁ • faceChart M b u + t₂ • faceChart M b v := by
    simp only [faceChart, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
    calc M.faceOffset F • M.faceNormal F +
          (t₁ • (b.repr.symm u : EuclideanSpace ℝ (Fin d)) +
            t₂ • (b.repr.symm v : EuclideanSpace ℝ (Fin d)))
        = (t₁ + t₂) • (M.faceOffset F • M.faceNormal F) +
          (t₁ • (b.repr.symm u : EuclideanSpace ℝ (Fin d)) +
            t₂ • (b.repr.symm v : EuclideanSpace ℝ (Fin d))) := by rw [hsum, one_smul]
      _ = t₁ • (M.faceOffset F • M.faceNormal F + (b.repr.symm u : EuclideanSpace ℝ (Fin d))) +
          t₂ • (M.faceOffset F • M.faceNormal F + (b.repr.symm v : EuclideanSpace ℝ (Fin d))) := by
          module
  change faceChart M b (t₁ • u + t₂ • v) ∈ M.face F
  rw [hlin]; exact M.face_convex F hu hv ht₁ ht₂ hsum

private lemma interior_preimage_faceChart_nonempty :
    (interior (faceChart M b ⁻¹' M.face F)).Nonempty := by
  refine (convex_preimage_faceChart M b).addHaar_pos_iff_interior_nonempty (μ := volume) |>.1 ?_
  have h1 := setIntegral_face_eq_preimage M b (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, ← M.faceMeasure_def F] at h1
  have hpos : 0 < volume.real (faceChart M b ⁻¹' M.face F) := h1 ▸ M.faceMeasure_pos F
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0; simp [Measure.real, h0] at hpos

private def facePullCoord (i : Fin d) : MvPolynomial (Fin (d - 1)) ℝ :=
  MvPolynomial.C (M.faceOffset F * M.faceNormal F i) +
    ∑ j : Fin (d - 1), MvPolynomial.C ((b j : EuclideanSpace ℝ (Fin d)) i) * MvPolynomial.X j

private def faceLiftCoord (j : Fin (d - 1)) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, MvPolynomial.C ((b j : EuclideanSpace ℝ (Fin d)) i) * MvPolynomial.X i

private lemma totalDegree_facePullCoord_le (i : Fin d) :
    (facePullCoord M b i).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by rw [MvPolynomial.totalDegree_C]; exact zero_le_one) ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]

private lemma totalDegree_faceLiftCoord_le (j : Fin (d - 1)) :
    (faceLiftCoord M b j).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]

private lemma polyEval_aeval_facePullCoord (p : MvPolynomial (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d - 1))) :
    polyEval (MvPolynomial.aeval (facePullCoord M b) p) w = polyEval p (faceChart M b w) := by
  have hcoord (i : Fin d) : polyEval (facePullCoord M b i) w = faceChart M b w i := by
    have hrepr := congrArg (fun z : (ℝ ∙ M.faceNormal F)ᗮ ↦
      EuclideanSpace.proj (𝕜 := ℝ) i (z : EuclideanSpace ℝ (Fin d))) (b.sum_repr_symm w).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, PiLp.proj_apply,
      smul_eq_mul] at hrepr
    simp [facePullCoord, faceChart, hrepr, mul_comm]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, polyEval_add, polyEval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, polyEval_mul, polyEval_mul, polyEval_X, hp, hcoord i]

private lemma polyEval_aeval_faceLiftCoord (q : MvPolynomial (Fin (d - 1)) ℝ)
    (w : EuclideanSpace ℝ (Fin (d - 1))) :
    polyEval (MvPolynomial.aeval (faceLiftCoord M b) q) (faceChart M b w) = polyEval q w := by
  have hcoord (j : Fin (d - 1)) : polyEval (faceLiftCoord M b j) (faceChart M b w) = w j := by
    have horth : ⟪(b j : EuclideanSpace ℝ (Fin d)), M.faceNormal F⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (b j).2
    have hinner : polyEval (faceLiftCoord M b j) (faceChart M b w) =
        ⟪(b j : EuclideanSpace ℝ (Fin d)), faceChart M b w⟫ := by
      simp [faceLiftCoord, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, faceChart, inner_add_right, real_inner_smul_right, horth, mul_zero, zero_add]
    change ⟪b j, b.repr.symm w⟫ = w j
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q₁ q₂ h₁ h₂ => rw [map_add, polyEval_add, polyEval_add, h₁, h₂]
  | mul_X q₁ j h₁ =>
    rw [map_mul, MvPolynomial.aeval_X, polyEval_mul, polyEval_mul, polyEval_X, h₁, hcoord j]

end FacetChart

/-- **Ambient facet weighted $L^2$ nondegeneracy**: for any facet `F`, if `g` and `ω` are
continuous on `M.face F`, `ω > 0` on `M.face F`, and
`∫ y in M.face F, ω y * (g y) ^ 2 ∂μHE[d - 1] = 0`, then `g` vanishes identically on `M.face F`. -/
theorem eq_zero_on_face_of_setIntegral_weight_sq_eq_zero (F : M.Face)
    {g ω : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (M.face F))
    (hω : ContinuousOn ω (M.face F)) (hω_pos : ∀ y ∈ M.face F, 0 < ω y)
    (hzero : ∫ y in M.face F, ω y * (g y) ^ 2 ∂μHE[d - 1] = 0) :
    ∀ y ∈ M.face F, g y = 0 := by
  obtain ⟨b⟩ := nonempty_faceOrthoBasis M F
  let S := faceChart M b ⁻¹' M.face F
  let G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun w ↦ g (faceChart M b w)
  let W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun w ↦ ω (faceChart M b w)
  have hmaps : MapsTo (faceChart M b) S (M.face F) := fun _ hw ↦ hw
  have hG_cont : ContinuousOn G S := hg.comp (isometry_faceChart M b).continuous.continuousOn hmaps
  have hW_cont : ContinuousOn W S := hω.comp (isometry_faceChart M b).continuous.continuousOn hmaps
  have hS_compact : IsCompact S :=
    (isometry_faceChart M b).isClosedEmbedding.isCompact_preimage (M.isCompact_face F)
  have hFG_cont : ContinuousOn (fun w ↦ W w * (G w) ^ 2) S := hW_cont.mul (hG_cont.pow 2)
  have hFG_int : IntegrableOn (fun w ↦ W w * (G w) ^ 2) S volume :=
    hFG_cont.integrableOn_compact hS_compact
  have hintS : ∫ w in S, W w * (G w) ^ 2 = 0 :=
    (setIntegral_face_eq_preimage M b (fun y ↦ ω y * (g y) ^ 2)).symm.trans hzero
  have hint_int : ∫ w in interior S, W w * (G w) ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ w in interior S, W w * (G w) ^ 2 :=
      setIntegral_nonneg isOpen_interior.measurableSet fun w hw ↦
        mul_nonneg (hω_pos _ (hmaps (interior_subset hw))).le (sq_nonneg _)
    have hle : (∫ w in interior S, W w * (G w) ^ 2) ≤ ∫ w in S, W w * (G w) ^ 2 :=
      setIntegral_mono_set hFG_int
        ((ae_restrict_mem hS_compact.isClosed.measurableSet).mono fun w hw ↦
          mul_nonneg (hω_pos _ hw).le (sq_nonneg _))
        (Eventually.of_forall interior_subset)
    linarith
  have hG_int : ∀ w ∈ interior S, G w = 0 := fun w hw ↦ by
    have hpt := eq_zero_on_isOpen_of_setIntegral_eq_zero isOpen_interior
      (hFG_cont.mono interior_subset)
      (fun u hu ↦ mul_nonneg (hω_pos _ (hmaps (interior_subset hu))).le (sq_nonneg _))
      (hFG_int.mono_set interior_subset) hint_int w hw
    exact sq_eq_zero_iff.1
      ((mul_eq_zero.1 hpt).resolve_left (hω_pos _ (hmaps (interior_subset hw))).ne')
  have hS_cl : closure (interior S) = S :=
    ((convex_preimage_faceChart M b).closure_interior_eq_closure_of_nonempty_interior
      (interior_preimage_faceChart_nonempty M b)).trans hS_compact.isClosed.closure_eq
  have hG_S : ∀ w ∈ S, G w = 0 := fun w hw ↦ by
    by_contra hne
    obtain ⟨δ, hδ, hosc⟩ := Metric.continuousOn_iff.1 hG_cont w hw |G w| (abs_pos.2 hne)
    obtain ⟨u, hu_int, hu_dist⟩ := Metric.mem_closure_iff.1 (hS_cl.symm ▸ hw) δ hδ
    have hlt := hosc u (interior_subset hu_int) (by rwa [dist_comm])
    simp [Real.dist_eq, hG_int u hu_int] at hlt
  intro y hy
  obtain ⟨w, rfl⟩ := (range_faceChart M b).symm.subset (M.face_subset_hyperplane F hy)
  exact hG_S w hy

/-- **Intrinsic facet weighted $L^2$ nondegeneracy**: for any facet `F : M.Face`, continuous
`g : M.face F → ℝ`, and continuous positive weight `ω : M.face F → ℝ`, if
`∫ y in M.face F, extendFaceFun ω y * (extendFaceFun g y) ^ 2 ∂μHE[d - 1] = 0`, then `g = 0`. -/
theorem eq_zero_of_setIntegral_face_weight_sq_eq_zero (F : M.Face)
    {g ω : M.face F → ℝ} (hg : Continuous g) (hω : Continuous ω) (hω_pos : ∀ y, 0 < ω y)
    (hzero : ∫ y in M.face F, extendFaceFun ω y * (extendFaceFun g y) ^ 2 ∂μHE[d - 1] = 0) :
    g = 0 := by
  have hg_on : ContinuousOn (extendFaceFun g) (M.face F) :=
    continuousOn_iff_continuous_domRestrict.2 (by simpa [domRestrict_def] using hg)
  have hω_on : ContinuousOn (extendFaceFun ω) (M.face F) :=
    continuousOn_iff_continuous_domRestrict.2 (by simpa [domRestrict_def] using hω)
  have hpt := eq_zero_on_face_of_setIntegral_weight_sq_eq_zero M F hg_on hω_on
    (fun y hy ↦ by simpa [hy] using hω_pos ⟨y, hy⟩) hzero
  ext ⟨y, hy⟩; simpa [hy] using hpt y hy

/-- Exact facet polynomial dimension $\dim_{\mathbb{R}} P_k(F) = \binom{d - 1 + k}{k}$. -/
theorem finrank_restrictedPolySpace_face (k : ℕ) (F : M.Face) :
    Module.finrank ℝ (restrictedPolySpace d k (M.face F)) = (d - 1 + k).choose k := by
  obtain ⟨b⟩ := nonempty_faceOrthoBasis M F
  let S := faceChart M b ⁻¹' M.face F
  have hbij : Function.Bijective (fun w : S ↦ (⟨faceChart M b w.1, w.2⟩ : M.face F)) :=
    ⟨fun w₁ w₂ hw ↦ Subtype.ext ((isometry_faceChart M b).injective (congrArg Subtype.val hw)),
     fun ⟨y, hy⟩ ↦ by
       obtain ⟨w, rfl⟩ := (range_faceChart M b).symm.subset (M.face_subset_hyperplane F hy)
       exact ⟨⟨w, hy⟩, rfl⟩⟩
  let eSet : S ≃ M.face F := Equiv.ofBijective _ hbij
  let fPull : restrictedPolySpace d k (M.face F) →ₗ[ℝ] restrictedPolySpace (d - 1) k S :=
    { toFun := fun g ↦ ⟨fun w ↦ g.1 (eSet w), by
        obtain ⟨p, hp, hpg⟩ := mem_restrictedPolySpace_iff.1 g.2
        refine mem_restrictedPolySpace_iff.2
          ⟨MvPolynomial.aeval (facePullCoord M b) p,
           MvPolynomial.aeval_mem_restrictTotalDegree (totalDegree_facePullCoord_le M b) hp, ?_⟩
        ext w; exact (polyEval_aeval_facePullCoord M b p w.1).trans (congrFun hpg (eSet w))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ePull : restrictedPolySpace d k (M.face F) ≃ₗ[ℝ] restrictedPolySpace (d - 1) k S :=
    LinearEquiv.ofBijective fPull
      ⟨fun g₁ g₂ hEq ↦ Subtype.ext <| funext fun y ↦ by
        obtain ⟨w, rfl⟩ := eSet.surjective y; exact congrFun (congrArg Subtype.val hEq) w,
       fun h ↦ by
        obtain ⟨q, hq, hqh⟩ := mem_restrictedPolySpace_iff.1 h.2
        refine ⟨⟨fun y ↦ polyEval (MvPolynomial.aeval (faceLiftCoord M b) q) y.1,
          mem_restrictedPolySpace_iff.2 ⟨MvPolynomial.aeval (faceLiftCoord M b) q,
            MvPolynomial.aeval_mem_restrictTotalDegree (totalDegree_faceLiftCoord_le M b) hq,
            rfl⟩⟩, ?_⟩
        ext w; exact (polyEval_aeval_faceLiftCoord M b q w.1).trans (congrFun hqh w)⟩
  have hS := mvPolySpaceEquivRestrictedOfSupersetIsOpen (d := d - 1) k isOpen_interior
    (interior_preimage_faceChart_nonempty M b) (interior_subset (s := S))
  rw [ePull.finrank_eq, ← hS.finrank_eq, finrank_mvPolySpace]

/-- Linear isomorphism $M_h^k \simeq_{\mathbb{R}} \prod_{F \in \mathcal{E}_h^{\mathrm{int}}}
P_k(F)$ identifying `SkeletonSpace M k` with unconstrained polynomial traces on interior faces. -/
def skeletonSpaceEquivIntFaces (k : ℕ) :
    SkeletonSpace M k ≃ₗ[ℝ] ∀ F : M.intFaces, restrictedPolySpace d k (M.face F.1) where
  toFun μ F := μ.1 F.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun η := by
    classical
    refine ⟨fun F ↦ if hF : F ∈ M.intFaces then η ⟨F, hF⟩ else 0, fun F hFb ↦ ?_⟩
    exact dite_eq_right (M.not_mem_intFaces_iff_mem_bdryFaces.2 hFb)
  left_inv μ := by
    classical
    refine Subtype.ext (funext fun F ↦ ?_)
    by_cases hF : F ∈ M.intFaces
    · simp [hF]
    · have h0 := apply_eq_zero_of_mem_bdryFaces μ (M.not_mem_intFaces_iff_mem_bdryFaces.1 hF)
      simp [hF, h0]
  right_inv η := by classical ext ⟨F, hF⟩ x; simp [hF]

@[simp] theorem skeletonSpaceEquivIntFaces_apply (k : ℕ) (μ : SkeletonSpace M k)
    (F : M.intFaces) : skeletonSpaceEquivIntFaces M k μ F = μ.1 F.1 := by rfl

/-- Exact skeleton space dimension
$\dim_{\mathbb{R}} M_h^k = (\#\mathcal{E}_h^{\mathrm{int}}) \binom{d - 1 + k}{k}$. -/
theorem finrank_skeletonSpace (k : ℕ) :
    Module.finrank ℝ (SkeletonSpace M k) = M.intFaces.card * (d - 1 + k).choose k := by
  rw [(skeletonSpaceEquivIntFaces M k).finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_restrictedPolySpace_face]

/-- A polynomial `p` has identically zero gradient on a cell `M.cell K` if and only if `p` is a
constant polynomial `MvPolynomial.C c`. -/
theorem polyGrad_eq_zero_on_cell_iff_exists_const (K : M.Cell) (p : MvPolynomial (Fin d) ℝ) :
    (∀ x ∈ M.cell K, polyEvalVec (polyGrad p) x = 0) ↔ ∃ c : ℝ, p = MvPolynomial.C c := by
  refine ⟨fun hgrad ↦ ?_, fun ⟨c, hc⟩ x _ ↦ by subst hc; ext i; simp⟩
  have hpderiv (i : Fin d) : MvPolynomial.pderiv i p = 0 :=
    eq_zero_of_polyEval_eq_zero_on_isOpen (M.isOpen_cell K) (M.cell_nonempty K) fun x hx ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hgrad x hx)
  refine ⟨p.coeff 0, MvPolynomial.ext _ _ fun s ↦ ?_⟩
  by_cases hs : s = 0
  · subst hs; simp
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, s i ≠ 0 := by
      by_contra hall; push Not at hall; exact hs (Finsupp.ext hall)
    let m : Fin d →₀ ℕ := s - Finsupp.single i 1
    have hms : m + Finsupp.single i 1 = s := by
      ext j; by_cases hji : j = i
      · subst hji; simp [m]; omega
      · simp [m, Finsupp.single_eq_of_ne hji]
    have hcoeff : p.coeff s * ((m i : ℝ) + 1) = 0 := by
      have h0 := congrArg (fun q : MvPolynomial (Fin d) ℝ ↦ q.coeff m) (hpderiv i)
      rw [MvPolynomial.coeff_pderiv, hms] at h0
      exact h0
    have hpos : ((m i : ℝ) + 1) ≠ 0 := by positivity
    simp [(mul_eq_zero.1 hcoeff).resolve_right hpos, MvPolynomial.coeff_C, Ne.symm hs]

/-- Exact dimension of the facet restriction kernel for `1 ≤ k`:
$\dim_{\mathbb{R}} \ker(\mathcal{P}_k(\mathbb{R}^d) \to P_k(F)) = \binom{d + k - 1}{k - 1}$. -/
theorem finrank_ker_polyRestrictTo_face {k : ℕ} (hk : 1 ≤ k) (F : M.Face) :
    Module.finrank ℝ (LinearMap.ker (polyRestrictTo d k (M.face F))) =
      (d + k - 1).choose (k - 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (polyRestrictTo d k (M.face F))
  have hd : 0 < d := M.dim_pos
  rw [LinearMap.range_eq_top.2 (surjective_polyRestrictTo d k (M.face F)), finrank_top,
    finrank_restrictedPolySpace_face M k F, finrank_mvPolySpace,
    show d - 1 + k = d + k - 1 by omega] at hrn
  have hpascal := Nat.choose_succ_succ' (d + k - 1) (k - 1)
  rw [show d + k - 1 + 1 = d + k by omega, show k - 1 + 1 = k by omega] at hpascal
  omega

end MeshFaithfulness

end FaithfulnessAndDimensions

/-! ### 4. Broken Integration by Parts, Conservation, and Low-Dimensional DOFs -/

section IntegrationByPartsAndConservation

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Cellwise Green's integration-by-parts identity for formal scalar and vector polynomials on cell
`K`:
$\int_K \langle \nabla p(x), \bm{v}(x) \rangle\,dx + \int_K p(x)\,\mathrm{div}\,\bm{v}(x)\,dx
  = \sum_{F \in \mathcal{E}_K} \int_F p(y)\,\langle \bm{v}(y), n_{K,F} \rangle\,
    d\mathcal{H}^{d-1}(y)$. -/
theorem cell_integration_by_parts_poly (K : M.Cell)
    (p : MvPolynomial (Fin d) ℝ) (v : Fin d → MvPolynomial (Fin d) ℝ) :
    (∫ x in M.cell K, ⟪polyEvalVec (polyGrad p) x, polyEvalVec v x⟫) +
      (∫ x in M.cell K, polyEval p x * polyEval (polyDiv v) x) =
      ∑ F ∈ M.cellFaces K,
        ∫ y in M.face F, polyEval p y * ⟪polyEvalVec v y, M.outNormal K F⟫ ∂μHE[d - 1] := by
  simpa [fderiv_polyEval_apply, trace_fderiv_polyEvalVec] using
    M.setIntegral_cell_grad_inner_add_div K (contDiff_polyEval p) (contDiff_polyEvalVec v)

/-- **Broken integration by parts** across a conforming polyhedral mesh `M`:
$(\nabla_h q_h, \bm{v}_h)_{\mathcal{T}_h} + (q_h, \nabla_h \cdot \bm{v}_h)_{\mathcal{T}_h}
  = \langle q_h, \bm{v}_h \cdot \bm{n} \rangle_{\partial \mathcal{T}_h}$. -/
theorem broken_integration_by_parts {k₁ k₂ : ℕ}
    (q : BrokenScalarSpace M k₁) (v : BrokenVelocitySpace M k₂) :
    volumeVecPairing M (evalBrokenVelocity (brokenGrad q)) (evalBrokenVelocity v) +
      volumeScalarPairing M (evalBrokenScalar q) (evalBrokenScalar (brokenDiv v)) =
    bdryPairing M (fun K _ y ↦ evalBrokenScalar q K y) (velocityNormalTrace v) := by
  rw [volumeVecPairing_def, volumeScalarPairing_def, bdryPairing_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun K _ ↦
    cell_integration_by_parts_poly M K (q K).1 (fun i ↦ (v K i).1)

private lemma bdryPairing_evalSkeleton_eq_sum_intFaces {k : ℕ}
    (σ : M.Cell → M.Face → EuclideanSpace ℝ (Fin d) → ℝ) (μ : SkeletonSpace M k) :
    bdryPairing M σ (fun _ F y ↦ evalSkeleton μ F y) =
      ∑ F ∈ M.intFaces, ∑ K ∈ M.incidentCells F,
        ∫ y in M.face F, σ K F y * evalSkeleton μ F y ∂μHE[d - 1] := by
  classical
  have hswap : bdryPairing M σ (fun _ F y ↦ evalSkeleton μ F y) =
      ∑ F : M.Face, ∑ K ∈ M.incidentCells F,
        ∫ y in M.face F, σ K F y * evalSkeleton μ F y ∂μHE[d - 1] := by
    rw [bdryPairing_def]
    calc ∑ K : M.Cell, ∑ F ∈ M.cellFaces K,
            ∫ y in M.face F, σ K F y * evalSkeleton μ F y ∂μHE[d - 1]
        = ∑ K : M.Cell, ∑ F : M.Face,
            (if F ∈ M.cellFaces K then ∫ y in M.face F, σ K F y * evalSkeleton μ F y ∂μHE[d - 1]
             else 0) :=
          Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.sum_filter]; simp
      _ = ∑ F : M.Face, ∑ K : M.Cell,
            (if F ∈ M.cellFaces K then ∫ y in M.face F, σ K F y * evalSkeleton μ F y ∂μHE[d - 1]
             else 0) := Finset.sum_comm
      _ = ∑ F : M.Face, ∑ K ∈ M.incidentCells F,
            ∫ y in M.face F, σ K F y * evalSkeleton μ F y ∂μHE[d - 1] :=
          Finset.sum_congr rfl fun F _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext K; simp [M.mem_incidentCells_iff]
  rw [hswap]; symm
  refine Finset.sum_subset (Finset.subset_univ M.intFaces) fun F _ hFnot ↦ ?_
  have hFb : F ∈ M.bdryFaces := M.not_mem_intFaces_iff_mem_bdryFaces.1 hFnot
  exact Finset.sum_eq_zero fun K _ ↦ by simp [evalSkeleton_eq_zero_of_mem_bdryFaces μ hFb]

private lemma integrableOn_face_mul_restricted {k₁ k₂ : ℕ} (F : M.Face)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : (fun y : M.face F ↦ f y.1) ∈ restrictedPolySpace d k₁ (M.face F))
    (hg : (fun y : M.face F ↦ g y.1) ∈ restrictedPolySpace d k₂ (M.face F)) :
    IntegrableOn (fun y ↦ f y * g y) (M.face F) μHE[d - 1] := by
  obtain ⟨p, -, hp⟩ := mem_restrictedPolySpace_iff.1 hf
  obtain ⟨q, -, hq⟩ := mem_restrictedPolySpace_iff.1 hg
  have hpq : IntegrableOn (polyEval (p * q)) (M.face F) μHE[d - 1] :=
    let ⟨_, hC⟩ := (M.isCompact_face F).exists_bound_of_continuousOn
      (continuous_polyEval (p * q)).continuousOn
    Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top F).ne
      (continuous_polyEval (p * q)).aestronglyMeasurable
      ((ae_restrict_mem (M.measurableSet_face F)).mono hC)
  refine hpq.congr_fun (fun y hy ↦ ?_) (M.measurableSet_face F)
  have hpy := congrFun hp ⟨y, hy⟩
  have hqy := congrFun hq ⟨y, hy⟩
  dsimp only at hpy hqy
  rw [polyEval_mul, hpy, hqy]

/-- **Interior-facet flux conservation criterion**: for any cell-facet flux family `σ` whose facet
restrictions belong to `restrictedPolySpace d k (M.face F)` whenever `F ∈ M.cellFaces K`, the
skeleton pairing `⟨σ, μ⟩_{∂T_h}` vanishes for all `μ : SkeletonSpace M k` if and only if
`σ K F + σ L F = 0` pointwise on every interior facet `F ∈ M.intFaces` shared by distinct cells
`K ≠ L`. -/
theorem bdryPairing_skeleton_eq_zero_iff_intFace_sum_eq_zero {k : ℕ}
    (σ : M.Cell → M.Face → EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ : ∀ (K : M.Cell) (F : M.Face), F ∈ M.cellFaces K →
      (fun y : M.face F ↦ σ K F y.1) ∈ restrictedPolySpace d k (M.face F)) :
    (∀ μ : SkeletonSpace M k, bdryPairing M σ (fun _ F y ↦ evalSkeleton μ F y) = 0) ↔
      ∀ F ∈ M.intFaces, ∀ K L : M.Cell, K ≠ L →
        F ∈ M.cellFaces K → F ∈ M.cellFaces L → ∀ y ∈ M.face F, σ K F y + σ L F y = 0 := by
  classical
  have hσ_cont {K : M.Cell} {F : M.Face} (hKF : F ∈ M.cellFaces K) :
      ContinuousOn (σ K F) (M.face F) :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_of_mem_restrictedPolySpace (hσ K F hKF))
  have hμ_mem (μ : SkeletonSpace M k) (F : M.Face) :
      (fun y : M.face F ↦ evalSkeleton μ F y.1) ∈ restrictedPolySpace d k (M.face F) := by
    convert (μ.1 F).2 using 1; ext ⟨y, hy⟩; exact evalSkeleton_of_mem μ F hy
  refine ⟨fun hpair F₀ hF₀ K L hKL hFK hFL ↦ ?_, fun hcons μ ↦ ?_⟩
  · let g : restrictedPolySpace d k (M.face F₀) :=
      ⟨fun y ↦ σ K F₀ y.1, hσ K F₀ hFK⟩ + ⟨fun y ↦ σ L F₀ y.1, hσ L F₀ hFL⟩
    let μ := singleIntFaceSkeleton hF₀ g
    have h0 := (bdryPairing_evalSkeleton_eq_sum_intFaces M σ μ).symm.trans (hpair μ)
    rw [Finset.sum_eq_single F₀
      (fun F _ hne ↦ Finset.sum_eq_zero fun C _ ↦ setIntegral_eq_zero_of_forall_eq_zero
        fun y hy ↦ by
          simp [μ, evalSkeleton_of_mem _ _ hy, singleIntFaceSkeleton_apply_of_ne hF₀ g hne])
      (fun hnot ↦ absurd hF₀ hnot),
      M.incidentCells_int hKL hFK hFL hF₀, Finset.sum_pair hKL] at h0
    have hint_add := (integral_add
      (integrableOn_face_mul_restricted M F₀ (hσ K F₀ hFK) (hμ_mem μ F₀))
      (integrableOn_face_mul_restricted M F₀ (hσ L F₀ hFL) (hμ_mem μ F₀))).trans h0
    have hsq : ∫ y in M.face F₀, (1 : ℝ) * (σ K F₀ y + σ L F₀ y) ^ 2 ∂μHE[d - 1] = 0 := by
      refine (setIntegral_congr_fun (M.measurableSet_face F₀) fun y hy ↦ ?_).trans hint_add
      simp only [μ, g, evalSkeleton_of_mem _ _ hy, singleIntFaceSkeleton_apply_self,
        Submodule.coe_add, Pi.add_apply]
      ring
    exact eq_zero_on_face_of_setIntegral_weight_sq_eq_zero M F₀
      ((hσ_cont hFK).add (hσ_cont hFL)) continuousOn_const (fun _ _ ↦ one_pos) hsq
  · rw [bdryPairing_evalSkeleton_eq_sum_intFaces]
    refine Finset.sum_eq_zero fun F hFi ↦ ?_
    obtain ⟨K, L, hKL, hiff, -⟩ := M.intFaces_spec F hFi
    have hFK : F ∈ M.cellFaces K := (hiff K).2 (Or.inl rfl)
    have hFL : F ∈ M.cellFaces L := (hiff L).2 (Or.inr rfl)
    rw [M.incidentCells_int hKL hFK hFL hFi, Finset.sum_pair hKL]
    refine (integral_add
      (integrableOn_face_mul_restricted M F (hσ K F hFK) (hμ_mem μ F))
      (integrableOn_face_mul_restricted M F (hσ L F hFL) (hμ_mem μ F))).symm.trans ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    change σ K F y * evalSkeleton μ F y + σ L F y * evalSkeleton μ F y = 0
    rw [← add_mul, hcons F hFi K L hKL hFK hFL y hy, zero_mul]

/-- **Elementwise local mass conservation**: if the discrete mass balance
$-(\bm{u}_h, \nabla_h q_h)_{\mathcal{T}_h} + \langle \sigma, q_h \rangle_{\partial \mathcal{T}_h}
= (f, q_h)_{\mathcal{T}_h}$ holds for all $q_h \in W_h^k$, then on every cell $K \in \mathcal{M}_h$,
$\sum_{F \in \mathcal{E}_K} \int_F \sigma_{K,F}(y)\,d\mathcal{H}^{d-1}(y) = \int_K f_K(x)\,dx$. -/
theorem sum_face_integral_eq_cell_integral_of_mass_balance {k : ℕ}
    {u : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : M.Cell → M.Face → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmass : ∀ q : BrokenScalarSpace M k,
      -volumeVecPairing M u (evalBrokenVelocity (brokenGrad q)) +
        bdryPairing M σ (fun K _ y ↦ evalBrokenScalar q K y) =
      volumeScalarPairing M f (evalBrokenScalar q)) (K : M.Cell) :
    (∑ F ∈ M.cellFaces K, ∫ y in M.face F, σ K F y ∂μHE[d - 1]) = ∫ x in M.cell K, f K x := by
  classical
  have hK := hmass (cellIndicatorScalar K)
  have hgrad0 : volumeVecPairing M u
      (evalBrokenVelocity (brokenGrad (cellIndicatorScalar (M := M) (k := k) K))) = 0 := by
    simp [volumeVecPairing_def]
  have hbdry : bdryPairing M σ (fun C _ y ↦ evalBrokenScalar (cellIndicatorScalar (k := k) K) C y) =
      ∑ F ∈ M.cellFaces K, ∫ y in M.face F, σ K F y ∂μHE[d - 1] := by
    rw [bdryPairing_def, Finset.sum_eq_single K (fun L _ hLK ↦ Finset.sum_eq_zero fun F _ ↦ by
      simp [evalBrokenScalar_cellIndicator_of_ne hLK]) (fun h ↦ absurd (Finset.mem_univ K) h)]
    simp
  have hvol : volumeScalarPairing M f (evalBrokenScalar (cellIndicatorScalar (k := k) K)) =
      ∫ x in M.cell K, f K x := by
    rw [volumeScalarPairing_def, Finset.sum_eq_single K (fun L _ hLK ↦ by
      simp [evalBrokenScalar_cellIndicator_of_ne hLK]) (fun h ↦ absurd (Finset.mem_univ K) h)]
    simp
  linarith

end IntegrationByPartsAndConservation

/-! ### 5. Low-Dimensional and Lowest-Order DOF Specializations -/

section LowDimDOFs

/-- Lowest-order ($k = 0$) broken scalar dimension $\dim_{\mathbb{R}} W_h^0 = \#\mathcal{M}_h$. -/
@[simp] theorem finrank_brokenScalarSpace_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) : Module.finrank ℝ (BrokenScalarSpace M 0) = Fintype.card M.Cell := by
  simp [finrank_brokenScalarSpace]

/-- Lowest-order ($k = 0$) broken velocity dimension
$\dim_{\mathbb{R}} \bm{V}_h^0 = d\,\#\mathcal{M}_h$. -/
@[simp] theorem finrank_brokenVelocitySpace_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) :
    Module.finrank ℝ (BrokenVelocitySpace M 0) = d * Fintype.card M.Cell := by
  simp [finrank_brokenVelocitySpace]

/-- Lowest-order ($k = 0$) skeleton dimension
$\dim_{\mathbb{R}} M_h^0 = \#\mathcal{E}_h^{\mathrm{int}}$. -/
@[simp] theorem finrank_skeletonSpace_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) : Module.finrank ℝ (SkeletonSpace M 0) = M.intFaces.card := by
  simp [finrank_skeletonSpace]

/-- On `splitUnitSquareTriMesh`, lowest-order scalar space $W_h^0$ has dimension `2`. -/
theorem finrank_brokenScalarSpace_splitUnitSquareTriMesh_zero :
    Module.finrank ℝ (BrokenScalarSpace splitUnitSquareTriMesh 0) = 2 :=
  (finrank_brokenScalarSpace_zero splitUnitSquareTriMesh).trans card_splitUnitSquareTriMesh_cell

/-- On `splitUnitSquareTriMesh`, lowest-order velocity space $\bm{V}_h^0$ has dimension `4`. -/
theorem finrank_brokenVelocitySpace_splitUnitSquareTriMesh_zero :
    Module.finrank ℝ (BrokenVelocitySpace splitUnitSquareTriMesh 0) = 4 := by
  rw [finrank_brokenVelocitySpace_zero, card_splitUnitSquareTriMesh_cell]

/-- On `splitUnitSquareTriMesh`, lowest-order skeleton space $M_h^0$ has dimension `1`. -/
theorem finrank_skeletonSpace_splitUnitSquareTriMesh_zero :
    Module.finrank ℝ (SkeletonSpace splitUnitSquareTriMesh 0) = 1 :=
  (finrank_skeletonSpace_zero splitUnitSquareTriMesh).trans card_splitUnitSquareTriMesh_intFaces

/-- In dimension $d = 2$, $\dim_{\mathbb{R}} P_k(K) = (k + 1)(k + 2) / 2$. -/
theorem finrank_restrictedPolySpace_cell_dim2 {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (M : PolyhedralMesh 2 Ω) (k : ℕ) (K : M.Cell) :
    Module.finrank ℝ (restrictedPolySpace 2 k (M.cell K)) = (k + 1) * (k + 2) / 2 := by
  rw [finrank_restrictedPolySpace_cell, add_comm 2 k, Nat.choose_symm_add, Nat.choose_two_right,
    show k + 2 - 1 = k + 1 by omega, mul_comm (k + 2) (k + 1)]

/-- In dimension $d = 2$, $\dim_{\mathbb{R}} P_k(F) = k + 1$. -/
theorem finrank_restrictedPolySpace_face_dim2 {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (M : PolyhedralMesh 2 Ω) (k : ℕ) (F : M.Face) :
    Module.finrank ℝ (restrictedPolySpace 2 k (M.face F)) = k + 1 := by
  rw [finrank_restrictedPolySpace_face, show 2 - 1 + k = k + 1 by omega, Nat.choose_succ_self_right]

/-- In dimension $d = 3$, $\dim_{\mathbb{R}} P_k(K) = (k + 1)(k + 2)(k + 3) / 6$. -/
theorem finrank_restrictedPolySpace_cell_dim3 {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) (k : ℕ) (K : M.Cell) :
    Module.finrank ℝ (restrictedPolySpace 3 k (M.cell K)) = (k + 1) * (k + 2) * (k + 3) / 6 := by
  rw [finrank_restrictedPolySpace_cell, add_comm 3 k, Nat.choose_symm_add]
  have h2 : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := by
    rw [Nat.choose_two_right, show k + 3 - 1 = k + 2 by omega]
    exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self (k + 2)).two_dvd)
  have h3 : 3 * (k + 3).choose 3 = (k + 3).choose 2 * (k + 1) := by
    have hrec := Nat.choose_succ_right_eq (k + 3) 2
    rw [show k + 3 - 2 = k + 1 by omega] at hrec; linarith
  have h6 : (k + 1) * (k + 2) * (k + 3) = 6 * (k + 3).choose 3 := by nlinarith [h2, h3]
  rw [h6, Nat.mul_div_cancel_left _ (by norm_num)]

/-- In dimension $d = 3$, $\dim_{\mathbb{R}} P_k(F) = (k + 1)(k + 2) / 2$. -/
theorem finrank_restrictedPolySpace_face_dim3 {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) (k : ℕ) (F : M.Face) :
    Module.finrank ℝ (restrictedPolySpace 3 k (M.face F)) = (k + 1) * (k + 2) / 2 := by
  rw [finrank_restrictedPolySpace_face, show 3 - 1 + k = k + 2 by omega, Nat.choose_symm_add,
    Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega, mul_comm (k + 2) (k + 1)]

end LowDimDOFs

end PaperLib.HybridizableDG
