module

public import PaperLib.Geometry.MetricLieGroup.BottConnection
public import PaperLib.Geometry.MetricLieGroup.LeftTrivialization
public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Ray
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Interior
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Euler–Arnold Equations and Left-Invariant Pseudo-Riemannian Geodesics

This file develops the Euler–Arnold equation on finite-dimensional real Lie algebras equipped with
nondegenerate (possibly indefinite) bilinear forms, the reduction of left-invariant
pseudo-Riemannian geodesics on real Lie groups to Euler–Arnold trajectories, explicit incomplete
radial null coset geodesics, and nontrivial 2D affine Lie algebra witnesses.

## Main declarations

* `LinearMap.BilinForm.adAdjoint`, `LinearMap.BilinForm.apply_adAdjoint`,
  `LinearMap.BilinForm.eq_adAdjoint_iff`: the $q$-adjoint transpose $\mathrm{ad}_u^\top$.
* `LieAlgebra.pseudoLeviCivita_eq_adAdjoint`, `LieAlgebra.pseudoLeviCivita_self_eq_neg_adAdjoint`,
  `LieAlgebra.eulerArnoldField`, `LieAlgebra.IsRadialEulerArnold`,
  `LieAlgebra.IsRadialEulerArnold.isNullVec`: algebraic Levi-Civita diagonal, Euler–Arnold field,
  and isotropy of non-stationary radial vectors ($c \ne 0 \implies q(v, v) = 0$).
* `LieAlgebra.IsEulerArnoldSolutionOn`, `LieAlgebra.IsEulerArnoldSolution`,
  `LieAlgebra.IsDirectionPeriodicSolutionOn`: Euler–Arnold trajectories, scaling covariance,
  conservation of $q(u(t), u(t))$, bi-invariant and quadratic Lax reductions, and `Module.Ray ℝ L`
  direction-periodicity.
* `TauCeti.Manifold.leviCivitaConnection_mulInvariantVectorField_eq_pseudoLeviCivita`,
  `TauCeti.Manifold.isPseudoGeodesicCurveOn_leftInvariant_iff`,
  `TauCeti.Manifold.isPseudoGeodesicCurve_coset_iff_adAdjoint_eq_zero`: geodesic reduction and
  left coset geodesic criterion.
* `TauCeti.Manifold.radialDomain`, `TauCeti.Manifold.radialCosetGeodesic`,
  `TauCeti.Manifold.isPseudoGeodesicCurveOnFrom_radialCosetGeodesic`,
  `TauCeti.Manifold.pseudoGeodesicInterval_radialCosetGeodesic`,
  `TauCeti.Manifold.not_isPseudoGeodesicComplete_of_isRadialEulerArnold`: maximal incomplete null
  coset geodesics $t \mapsto x_0 \exp(-c^{-1} \log(1 - c t) v)$ on $\{t \mid 0 < 1 - c t\}$.
* `LieAlgebra.AffineLie2`, `LieAlgebra.affineHyperbolicForm`: 2D non-abelian Lorentzian witnesses.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Set VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Algebraic Adjoint Transpose and the Euler–Arnold Vector Field -/

namespace LinearMap.BilinForm

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The **$q$-adjoint transpose** $(u, v) \mapsto \mathrm{ad}_u^\top v$ of `LieAlgebra.ad` on
`(L, q)`, defined via `q.metricSharp hnd`. -/
def adAdjoint (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) : L →ₗ[ℝ] L →ₗ[ℝ] L :=
  LinearMap.mk₂ ℝ (fun u v ↦ q.metricSharp hnd ((q v).comp (LieAlgebra.ad ℝ L u)))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)

theorem adAdjoint_def (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (u v : L) :
    q.adAdjoint hnd u v = q.metricSharp hnd ((q v).comp (LieAlgebra.ad ℝ L u)) := rfl

/-- Defining pairing identity `q (q.adAdjoint hnd u v) w = q v ⁅u, w⁆`. -/
@[simp, grind =]
theorem apply_adAdjoint (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (u v w : L) :
    q (q.adAdjoint hnd u v) w = q v ⁅u, w⁆ := by
  rw [adAdjoint_def, q.apply_metricSharp_apply hnd, LinearMap.comp_apply, LieAlgebra.ad_apply]

/-- Uniqueness characterization of `q.adAdjoint hnd u v` by pairing against all vectors. -/
theorem eq_adAdjoint_iff {q : LinearMap.BilinForm ℝ L} (hnd : q.Nondegenerate) (u v x : L) :
    x = q.adAdjoint hnd u v ↔ ∀ w : L, q x w = q v ⁅u, w⁆ := by
  rw [adAdjoint_def, eq_metricSharp_iff hnd]; rfl

end LinearMap.BilinForm

namespace LieAlgebra

section Algebraic

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Equivalence between $\forall x\,y\,z,\; q([x, y], z) + q(y, [x, z]) = 0$ and `lieInvariant`. -/
theorem isAdInvariant_iff_lieInvariant (q : LinearMap.BilinForm ℝ L) :
    (∀ x y z : L, q ⁅x, y⁆ z + q y ⁅x, z⁆ = 0) ↔ q.lieInvariant L :=
  ⟨fun h x y z ↦ eq_neg_of_add_eq_zero_left (h x y z),
    fun h x y z ↦ by rw [h x y z, neg_add_cancel]⟩

variable [FiniteDimensional ℝ L]

/-- Decomposition $\nabla^q_u v = \frac{1}{2}([u, v] - \mathrm{ad}_u^\top v -
\mathrm{ad}_v^\top u)$ for symmetric `q`. -/
theorem pseudoLeviCivita_eq_adAdjoint {q : LinearMap.BilinForm ℝ L} (hsymm : q.IsSymm)
    (hnd : q.Nondegenerate) (u v : L) :
    pseudoLeviCivita q hnd u v =
      (1 / 2 : ℝ) • (⁅u, v⁆ - q.adAdjoint hnd u v - q.adAdjoint hnd v u) := by
  symm; rw [eq_pseudoLeviCivita_iff]; intro w
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    q.apply_adAdjoint hnd]
  rw [hsymm.eq v ⁅u, w⁆, ← lie_skew w u, map_neg, LinearMap.neg_apply, hsymm.eq u ⁅v, w⁆]; ring

/-- Along the diagonal $v = u$, $\nabla^q_u u = -\mathrm{ad}_u^\top u$ for symmetric `q`. -/
@[simp]
theorem pseudoLeviCivita_self_eq_neg_adAdjoint {q : LinearMap.BilinForm ℝ L} (hsymm : q.IsSymm)
    (hnd : q.Nondegenerate) (u : L) : pseudoLeviCivita q hnd u u = -q.adAdjoint hnd u u := by
  rw [pseudoLeviCivita_eq_adAdjoint hsymm hnd, lie_self, zero_sub]; module

/-- The **Euler–Arnold vector field** $u \mapsto \mathrm{ad}_u^\top u$ on `(L, q)`. -/
def eulerArnoldField (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (u : L) : L :=
  q.adAdjoint hnd u u

theorem eulerArnoldField_def (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (u : L) :
    eulerArnoldField q hnd u = q.adAdjoint hnd u u := rfl

@[simp, grind =]
theorem eulerArnoldField_zero (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) :
    eulerArnoldField q hnd 0 = 0 := by simp [eulerArnoldField_def]

/-- Quadratic homogeneity $\mathrm{ad}_{c u}^\top (c u) = c^2 \mathrm{ad}_u^\top u$. -/
theorem eulerArnoldField_smul (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (c : ℝ)
    (u : L) : eulerArnoldField q hnd (c • u) = (c ^ 2) • eulerArnoldField q hnd u := by
  rw [eulerArnoldField_def, eulerArnoldField_def]; simp [map_smul, smul_smul, sq]

/-- Pointwise orthogonality $q(\mathrm{ad}_u^\top u, u) = 0$. -/
@[simp, grind =]
theorem apply_eulerArnoldField_self (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (u : L) :
    q (eulerArnoldField q hnd u) u = 0 := by
  rw [eulerArnoldField_def, q.apply_adAdjoint hnd, lie_self, map_zero]

/-- Symmetric right-slot orthogonality $q(u, \mathrm{ad}_u^\top u) = 0$. -/
theorem apply_self_eulerArnoldField {q : LinearMap.BilinForm ℝ L} (hsymm : q.IsSymm)
    (hnd : q.Nondegenerate) (u : L) : q u (eulerArnoldField q hnd u) = 0 := by
  rw [hsymm.eq, apply_eulerArnoldField_self]

/-- A vector $v \in L$ is **radial** for the Euler–Arnold field with eigenvalue $c \in \mathbb{R}$
if $v \ne 0$ and $\mathrm{ad}_v^\top v = c v$. -/
def IsRadialEulerArnold (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (v : L) (c : ℝ) :
    Prop := v ≠ 0 ∧ q.adAdjoint hnd v v = c • v

theorem isRadialEulerArnold_def (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (v : L)
    (c : ℝ) : IsRadialEulerArnold q hnd v c = (v ≠ 0 ∧ q.adAdjoint hnd v v = c • v) := rfl

@[simp, grind =]
theorem isRadialEulerArnold_iff {q : LinearMap.BilinForm ℝ L} {hnd : q.Nondegenerate} {v : L}
    {c : ℝ} : IsRadialEulerArnold q hnd v c ↔ v ≠ 0 ∧ q.adAdjoint hnd v v = c • v := Iff.rfl

namespace IsRadialEulerArnold

variable {q : LinearMap.BilinForm ℝ L} {hnd : q.Nondegenerate} {v : L} {c : ℝ}

theorem ne_zero (h : IsRadialEulerArnold q hnd v c) : v ≠ 0 := h.1

theorem eulerArnoldField_eq (h : IsRadialEulerArnold q hnd v c) :
    eulerArnoldField q hnd v = c • v := h.2

/-- Nonzero scalar multiples of a radial vector remain radial with rescaled eigenvalue. -/
theorem smul {a : ℝ} (h : IsRadialEulerArnold q hnd v c) (ha : a ≠ 0) :
    IsRadialEulerArnold q hnd (a • v) (a * c) := by
  refine ⟨smul_ne_zero ha h.ne_zero, ?_⟩
  rw [← eulerArnoldField_def, eulerArnoldField_smul, h.eulerArnoldField_eq, smul_smul, smul_smul]
  congr 1; ring

/-- Every non-stationary radial Euler–Arnold vector ($c \ne 0$) is isotropic (`IsNullVec q v`). -/
theorem isNullVec (h : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) :
    TauCeti.Manifold.IsNullVec q v := by
  rw [TauCeti.Manifold.isNullVec_iff]
  have horth : q (eulerArnoldField q hnd v) v = 0 := apply_eulerArnoldField_self q hnd v
  rw [h.eulerArnoldField_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at horth
  exact (mul_eq_zero.mp horth).resolve_left hc

end IsRadialEulerArnold

/-- `q` is $\mathrm{ad}$-invariant iff $\mathrm{ad}_u^\top = -\mathrm{ad}_u$. -/
theorem isAdInvariant_iff_adAdjoint_eq_neg_ad (q : LinearMap.BilinForm ℝ L)
    (hnd : q.Nondegenerate) :
    (∀ x y z : L, q ⁅x, y⁆ z + q y ⁅x, z⁆ = 0) ↔
      ∀ u : L, q.adAdjoint hnd u = -LieAlgebra.ad ℝ L u := by
  refine ⟨fun h u ↦ LinearMap.ext fun v ↦ ?_, fun h x y z ↦ ?_⟩
  · symm; rw [q.eq_adAdjoint_iff hnd]; intro w
    rw [LinearMap.neg_apply, LieAlgebra.ad_apply, map_neg, LinearMap.neg_apply]; linarith [h u v w]
  · have hadj := q.apply_adAdjoint hnd x y z
    rw [h x, LinearMap.neg_apply, LieAlgebra.ad_apply, map_neg, LinearMap.neg_apply] at hadj
    linarith

/-- For an $\mathrm{ad}$-invariant form, `eulerArnoldField` vanishes identically. -/
theorem eulerArnoldField_eq_zero_of_adInvariant {q : LinearMap.BilinForm ℝ L}
    (hnd : q.Nondegenerate) (had : ∀ x y z : L, q ⁅x, y⁆ z + q y ⁅x, z⁆ = 0) (u : L) :
    eulerArnoldField q hnd u = 0 := by
  rw [eulerArnoldField_def, (isAdInvariant_iff_adAdjoint_eq_neg_ad q hnd).mp had u,
    LinearMap.neg_apply, LieAlgebra.ad_apply, lie_self, neg_zero]

/-- **Quadratic Lie algebra Lax identity:** if `κ` is symmetric and $\mathrm{ad}$-invariant,
`A : L ≃ₗ[ℝ] L` is `κ`-self-adjoint, and `q x y = κ x (A y)`, then
$A(\mathrm{ad}_u^\top v) = [A v, u]$. -/
theorem apply_adAdjoint_of_quadratic {q κ : LinearMap.BilinForm ℝ L} (hnd : q.Nondegenerate)
    (hκ_symm : κ.IsSymm) (hκ_inv : ∀ x y z : L, κ ⁅x, y⁆ z + κ y ⁅x, z⁆ = 0)
    (A : L ≃ₗ[ℝ] L) (hA_symm : ∀ x y : L, κ (A x) y = κ x (A y))
    (hq : ∀ x y : L, q x y = κ x (A y)) (u v : L) : A (q.adAdjoint hnd u v) = ⁅A v, u⁆ := by
  suffices h : A.symm ⁅A v, u⁆ = q.adAdjoint hnd u v by rw [← h, A.apply_symm_apply]
  rw [q.eq_adAdjoint_iff hnd]; intro w
  rw [hq, ← hA_symm (A.symm ⁅A v, u⁆) w, A.apply_symm_apply, hq v ⁅u, w⁆, ← hA_symm v ⁅u, w⁆,
    hκ_symm.eq (A v) ⁅u, w⁆]
  have hinv := hκ_inv u w (A v)
  rw [← lie_skew u (A v), map_neg, hκ_symm.eq w ⁅A v, u⁆] at hinv; linarith

/-- Diagonal quadratic Lie algebra Lax identity $A(\mathrm{ad}_u^\top u) = [A u, u]$. -/
theorem apply_adAdjoint_self_of_quadratic {q κ : LinearMap.BilinForm ℝ L} (hnd : q.Nondegenerate)
    (hκ_symm : κ.IsSymm) (hκ_inv : ∀ x y z : L, κ ⁅x, y⁆ z + κ y ⁅x, z⁆ = 0)
    (A : L ≃ₗ[ℝ] L) (hA_symm : ∀ x y : L, κ (A x) y = κ x (A y))
    (hq : ∀ x y : L, q x y = κ x (A y)) (u : L) : A (q.adAdjoint hnd u u) = ⁅A u, u⁆ :=
  apply_adAdjoint_of_quadratic hnd hκ_symm hκ_inv A hA_symm hq u u

end Algebraic

/-! #### Euler–Arnold differential equation, conservation law, and direction-periodicity -/

section TVSCalculusHelpers

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

private theorem tvs_derivWithin_univ (u : ℝ → V) (t : ℝ) :
    derivWithin u Set.univ t = deriv u t :=
  congrArg (fun ψ : ℝ → ℝ →L[ℝ] V ↦ ψ t 1) (fderivWithin_univ (𝕜 := ℝ) (f := u))

private theorem tvs_derivWithin_of_isOpen {u : ℝ → V} {s : Set ℝ} {t : ℝ} (hs : IsOpen s)
    (ht : t ∈ s) : derivWithin u s t = deriv u t :=
  congrArg (fun φ : ℝ →L[ℝ] V ↦ φ 1) (fderivWithin_of_isOpen hs ht)

private theorem clm_comp_hasFDerivWithinAt (g' : V →L[ℝ] W)
    {u : ℝ → V} {f' : ℝ →L[ℝ] V} {s : Set ℝ} {t : ℝ} (hf : HasFDerivWithinAt u f' s t) :
    HasFDerivWithinAt (fun r ↦ g' (u r)) (g'.comp f') s t :=
  .of_isLittleOTVS <| (g'.isBigOTVS_comp.trans_isLittleOTVS hf.isLittleOTVS).congr_left
    fun _ ↦ by simp [map_sub]

private theorem clm_comp_hasDerivWithinAt [ContinuousSMul ℝ V] [ContinuousSMul ℝ W]
    (g' : V →L[ℝ] W)
    {u : ℝ → V} {u' : V} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ g' (u r)) (g' u') s t := by
  simpa using hasFDerivWithinAt_iff_hasDerivWithinAt.mp
    (clm_comp_hasFDerivWithinAt g' hf.hasFDerivWithinAt)

private theorem tvs_hasDerivWithinAt_sum [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {ι : Type*} (J : Finset ι) {u : ι → ℝ → V} {u' : ι → V} {s : Set ℝ} {t : ℝ}
    (hu : ∀ i ∈ J, HasDerivWithinAt (u i) (u' i) s t) :
    HasDerivWithinAt (fun r ↦ ∑ i ∈ J, u i r) (∑ i ∈ J, u' i) s t := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simpa using hasFDerivWithinAt_iff_hasDerivWithinAt.mp (hasFDerivWithinAt_const (0 : V) t s)
  | insert a J ha ih =>
    have h1 := (hu a (Finset.mem_insert_self a J)).hasFDerivWithinAt
    have h2 := (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)).hasFDerivWithinAt
    have hadd : HasFDerivWithinAt (fun r ↦ u a r + ∑ i ∈ J, u i r)
        (ContinuousLinearMap.toSpanSingleton ℝ (u' a) +
          ContinuousLinearMap.toSpanSingleton ℝ (∑ i ∈ J, u' i)) s t :=
      .of_isLittleOTVS <| (h1.isLittleOTVS.add h2.isLittleOTVS).congr_left fun _ ↦ by
        simp only [Pi.add_apply, add_apply, ContinuousLinearMap.toSpanSingleton_apply]; module
    simpa [Finset.sum_insert ha] using hasFDerivWithinAt_iff_hasDerivWithinAt.mp hadd

end TVSCalculusHelpers

section Trajectories

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [TopologicalSpace L]

/-- A curve `u : ℝ → L` is an **Euler–Arnold solution on `s`** for `(q, hnd)` if `s` has unique
derivatives, `u` is differentiable on `s`, and `derivWithin u s t = q.adAdjoint hnd (u t) (u t)`. -/
def IsEulerArnoldSolutionOn (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (u : ℝ → L)
    (s : Set ℝ) : Prop :=
  UniqueDiffOn ℝ s ∧ DifferentiableOn ℝ u s ∧
    ∀ t ∈ s, derivWithin u s t = q.adAdjoint hnd (u t) (u t)

/-- An all-time **Euler–Arnold solution** `u : ℝ → L` on `Set.univ`. -/
def IsEulerArnoldSolution (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate) (u : ℝ → L) :
    Prop := IsEulerArnoldSolutionOn q hnd u Set.univ

variable {q : LinearMap.BilinForm ℝ L} {hnd : q.Nondegenerate} {u : ℝ → L} {s : Set ℝ}

theorem isEulerArnoldSolutionOn_def (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate)
    (u : ℝ → L) (s : Set ℝ) : IsEulerArnoldSolutionOn q hnd u s = (UniqueDiffOn ℝ s ∧
      DifferentiableOn ℝ u s ∧ ∀ t ∈ s, derivWithin u s t = q.adAdjoint hnd (u t) (u t)) := rfl

@[simp, grind =]
theorem isEulerArnoldSolutionOn_iff : IsEulerArnoldSolutionOn q hnd u s ↔
    UniqueDiffOn ℝ s ∧ DifferentiableOn ℝ u s ∧
      ∀ t ∈ s, derivWithin u s t = q.adAdjoint hnd (u t) (u t) := Iff.rfl

theorem isEulerArnoldSolution_def (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate)
    (u : ℝ → L) : IsEulerArnoldSolution q hnd u = IsEulerArnoldSolutionOn q hnd u Set.univ := rfl

@[grind =]
theorem isEulerArnoldSolutionOn_univ :
    IsEulerArnoldSolutionOn q hnd u Set.univ ↔ IsEulerArnoldSolution q hnd u := Iff.rfl

/-- Characterization of an all-time `IsEulerArnoldSolution` via `Differentiable` and `deriv`. -/
theorem isEulerArnoldSolution_iff :
    IsEulerArnoldSolution q hnd u ↔
      Differentiable ℝ u ∧ ∀ t : ℝ, deriv u t = q.adAdjoint hnd (u t) (u t) := by
  rw [isEulerArnoldSolution_def, isEulerArnoldSolutionOn_iff, and_iff_right uniqueDiffOn_univ,
    differentiableOn_univ]
  simp_rw [mem_univ, forall_true_left, tvs_derivWithin_univ]

/-- On an open set `s`, `IsEulerArnoldSolutionOn` reduces to `DifferentiableOn` and `deriv`. -/
theorem isEulerArnoldSolutionOn_iff_of_isOpen (hs : IsOpen s) :
    IsEulerArnoldSolutionOn q hnd u s ↔
      DifferentiableOn ℝ u s ∧ ∀ t ∈ s, deriv u t = q.adAdjoint hnd (u t) (u t) := by
  rw [isEulerArnoldSolutionOn_iff, and_iff_right hs.uniqueDiffOn]
  exact and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ by rw [tvs_derivWithin_of_isOpen hs ht]

/-- On a quadratic Lie algebra with $q(x, y) = \kappa(x, A y)$, `IsEulerArnoldSolutionOn` on an
open set `s` is equivalent to the Lax equation $A(u'(t)) = [A(u(t)), u(t)]$. -/
theorem isEulerArnoldSolutionOn_iff_quadratic {κ : LinearMap.BilinForm ℝ L}
    (hnd : q.Nondegenerate) (hκ_symm : κ.IsSymm)
    (hκ_inv : ∀ x y z : L, κ ⁅x, y⁆ z + κ y ⁅x, z⁆ = 0)
    (A : L ≃ₗ[ℝ] L) (hA_symm : ∀ x y : L, κ (A x) y = κ x (A y))
    (hq : ∀ x y : L, q x y = κ x (A y)) (hs : IsOpen s) :
    IsEulerArnoldSolutionOn q hnd u s ↔
      DifferentiableOn ℝ u s ∧ ∀ t ∈ s, A (deriv u t) = ⁅A (u t), u t⁆ := by
  rw [isEulerArnoldSolutionOn_iff_of_isOpen hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have hlax := apply_adAdjoint_self_of_quadratic hnd hκ_symm hκ_inv A hA_symm hq (u t)
  exact ⟨fun h ↦ h ▸ hlax, fun h ↦ A.injective (h.trans hlax.symm)⟩

section Calculus

variable [ContinuousSMul ℝ L]

/-- Pointwise `HasDerivWithinAt` form of `IsEulerArnoldSolutionOn`. -/
theorem IsEulerArnoldSolutionOn.hasDerivWithinAt (hu : IsEulerArnoldSolutionOn q hnd u s) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt u (q.adAdjoint hnd (u t) (u t)) s t := by
  rw [← hu.2.2 t ht]
  exact hasFDerivWithinAt_iff_hasDerivWithinAt.mp (hu.2.1 t ht).hasFDerivWithinAt

variable [IsTopologicalAddGroup L] [T2Space L]

/-- Monotonicity of `IsEulerArnoldSolutionOn` to a subset with unique derivatives. -/
theorem IsEulerArnoldSolutionOn.mono {s' : Set ℝ} (hu : IsEulerArnoldSolutionOn q hnd u s)
    (hsub : s' ⊆ s) (hs' : UniqueDiffOn ℝ s') : IsEulerArnoldSolutionOn q hnd u s' :=
  ⟨hs', hu.2.1.mono hsub, fun t ht ↦ by
    have hfd := (hu.hasDerivWithinAt (hsub ht)).hasFDerivWithinAt.mono hsub
    simpa [derivWithin] using congrArg (fun φ : ℝ →L[ℝ] L ↦ φ 1) (hfd.fderivWithin (hs' t ht))⟩

/-- **Affine scaling and time-translation covariance** of `IsEulerArnoldSolutionOn`. -/
theorem IsEulerArnoldSolutionOn.comp_smul {s' : Set ℝ} (hu : IsEulerArnoldSolutionOn q hnd u s)
    (c t₀ : ℝ) (hs' : UniqueDiffOn ℝ s') (hmaps : MapsTo (fun t ↦ c * t + t₀) s' s) :
    IsEulerArnoldSolutionOn q hnd (fun t ↦ c • u (c * t + t₀)) s' := by
  have hpoint : ∀ t ∈ s', HasDerivWithinAt (fun r ↦ c • u (c * r + t₀))
      (q.adAdjoint hnd (c • u (c * t + t₀)) (c • u (c * t + t₀))) s' t := fun t ht ↦ by
    have haff : HasFDerivWithinAt (fun r : ℝ ↦ c * r + t₀)
        (ContinuousLinearMap.toSpanSingleton ℝ c) s' t := by
      have h1 : HasDerivWithinAt (fun r : ℝ ↦ c * r + t₀) c s' t := by
        simpa only [mul_one, add_zero] using
          ((hasDerivAt_id' t).hasDerivWithinAt.const_mul c).add_const t₀
      exact h1.hasFDerivWithinAt
    have hcomp : HasDerivWithinAt (fun r ↦ u (c * r + t₀))
        (c • q.adAdjoint hnd (u (c * t + t₀)) (u (c * t + t₀))) s' t := by
      simpa [Function.comp_def] using hasFDerivWithinAt_iff_hasDerivWithinAt.mp
        (HasFDerivWithinAt.comp t (hu.hasDerivWithinAt (hmaps ht)).hasFDerivWithinAt haff hmaps)
    simpa only [smul_apply, ContinuousLinearMap.id_apply, map_smul, LinearMap.smul_apply] using
      clm_comp_hasDerivWithinAt (c • ContinuousLinearMap.id ℝ L) hcomp
  refine ⟨hs', fun t ht ↦ (hpoint t ht).hasFDerivWithinAt.differentiableWithinAt, fun t ht ↦ ?_⟩
  simpa [derivWithin] using
    congrArg (fun φ : ℝ →L[ℝ] L ↦ φ 1) ((hpoint t ht).hasFDerivWithinAt.fderivWithin (hs' t ht))

/-- All-time affine scaling covariance of `IsEulerArnoldSolution`. -/
theorem IsEulerArnoldSolution.comp_smul (hu : IsEulerArnoldSolution q hnd u) (c t₀ : ℝ) :
    IsEulerArnoldSolution q hnd (fun t ↦ c • u (c * t + t₀)) :=
  IsEulerArnoldSolutionOn.comp_smul hu c t₀ uniqueDiffOn_univ (mapsTo_univ _ _)

private theorem hasDerivWithinAt_bilinForm (q : LinearMap.BilinForm ℝ L) {u v : ℝ → L} {u' v' : L}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ q (u r) (v r)) (q u' (v t) + q (u t) v') s t := by
  let e := Module.finBasis ℝ L
  let coord (i) : L →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.coord i)
  have hexpand (x y : L) : q x y = ∑ i, ∑ j, (coord i x * coord j y) * q (e i) (e j) := by
    conv_lhs => rw [(e.sum_repr x).symm]
    rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; conv_lhs => rw [(e.sum_repr y).symm]
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    change e.repr x i * (e.repr y j * q (e i) (e j)) = (e.repr x i * e.repr y j) * q (e i) (e j)
    ring
  rw [show (fun r ↦ q (u r) (v r)) = ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
    fun r ↦ (coord i (u r) * coord j (v r)) * q (e i) (e j) from
      funext fun r ↦ by simp [hexpand (u r) (v r), Finset.sum_apply]]
  refine (HasDerivWithinAt.sum fun i _ ↦ HasDerivWithinAt.sum fun j _ ↦
    ((clm_comp_hasDerivWithinAt (coord i) hu).mul
      (clm_comp_hasDerivWithinAt (coord j) hv)).mul_const (q (e i) (e j))).congr_deriv ?_
  rw [hexpand u' (v t), hexpand (u t) v', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Along any Euler–Arnold trajectory of symmetric `q`, `r ↦ q (u r) (u r)` has zero derivative. -/
theorem IsEulerArnoldSolutionOn.hasDerivWithinAt_apply_self (hsymm : q.IsSymm)
    (hu : IsEulerArnoldSolutionOn q hnd u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ q (u r) (u r)) 0 s t :=
  (hasDerivWithinAt_bilinForm q (hu.hasDerivWithinAt ht) (hu.hasDerivWithinAt ht)).congr_deriv
    (by rw [← eulerArnoldField_def, apply_eulerArnoldField_self, apply_self_eulerArnoldField hsymm,
      add_zero])

omit [FiniteDimensional ℝ L] [ContinuousSMul ℝ L] [IsTopologicalAddGroup L] [T2Space L] in
private theorem eq_of_ordConnected_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
  have hsub : Icc t₁ t₂ ⊆ s := hs.out ht₁ ht₂
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
    (fun r hr ↦ (hf r (hsub hr)).continuousWithinAt.mono hsub) fun r hr ↦
    ((hf r (hsub (Ioo_subset_Icc_self hr))).mono (Ioo_subset_Icc_self.trans hsub)).hasDerivAt
      (Ioo_mem_nhds hr.1 hr.2)
  linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- **Conservation of $q(u(t), u(t))$** along any Euler–Arnold solution on preconnected `s`. -/
theorem IsEulerArnoldSolutionOn.apply_self_eq (hsymm : q.IsSymm)
    (hu : IsEulerArnoldSolutionOn q hnd u s) (hs : IsPreconnected s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s)
    (ht₂ : t₂ ∈ s) : q (u t₁) (u t₁) = q (u t₂) (u t₂) :=
  eq_of_ordConnected_of_hasDerivWithinAt_zero hs.ordConnected
    (fun _ ht ↦ hu.hasDerivWithinAt_apply_self hsymm ht) ht₁ ht₂

/-- All-time conservation `q (u t) (u t) = q (u 0) (u 0)`. -/
theorem IsEulerArnoldSolution.apply_self_eq (hsymm : q.IsSymm)
    (hu : IsEulerArnoldSolution q hnd u) (t : ℝ) : q (u t) (u t) = q (u 0) (u 0) :=
  IsEulerArnoldSolutionOn.apply_self_eq hsymm hu isPreconnected_univ (mem_univ t) (mem_univ 0)

/-- Invariance of `{v : L | q v v = c}` under Euler–Arnold evolution on a preconnected set `s`. -/
theorem IsEulerArnoldSolutionOn.mapsTo_levelSet (hsymm : q.IsSymm)
    (hu : IsEulerArnoldSolutionOn q hnd u s) (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {c : ℝ} (hc : q (u t₀) (u t₀) = c) : MapsTo u s {v : L | q v v = c} :=
  fun _ ht ↦ (hu.apply_self_eq hsymm hs ht ht₀).trans hc

/-- Invariance of the null cone `{v : L | q v v = 0}` on a preconnected set `s`. -/
theorem IsEulerArnoldSolutionOn.mapsTo_nullCone (hsymm : q.IsSymm)
    (hu : IsEulerArnoldSolutionOn q hnd u s) (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hnull : q (u t₀) (u t₀) = 0) : MapsTo u s {v : L | q v v = 0} :=
  hu.mapsTo_levelSet hsymm hs ht₀ hnull

/-- For an $\mathrm{ad}$-invariant form, every Euler–Arnold solution on preconnected `s` is
constant. -/
theorem IsEulerArnoldSolutionOn.eq_of_adInvariant
    (had : ∀ x y z : L, q ⁅x, y⁆ z + q y ⁅x, z⁆ = 0) (hu : IsEulerArnoldSolutionOn q hnd u s)
    (hs : IsPreconnected s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : u t₁ = u t₂ := by
  let e := Module.finBasis ℝ L
  rw [← e.sum_repr (u t₁), ← e.sum_repr (u t₂)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let φ : L →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.coord i)
  have hzero : ∀ t ∈ s, HasDerivWithinAt (fun r ↦ φ (u r)) 0 s t := fun t ht ↦ by
    have h0 : q.adAdjoint hnd (u t) (u t) = 0 :=
      eulerArnoldField_eq_zero_of_adInvariant hnd had (u t)
    simpa [h0] using clm_comp_hasDerivWithinAt φ (hu.hasDerivWithinAt ht)
  exact congrArg (· • e i)
    (eq_of_ordConnected_of_hasDerivWithinAt_zero hs.ordConnected hzero ht₁ ht₂)

/-- For an $\mathrm{ad}$-invariant form, every all-time Euler–Arnold solution is constant. -/
theorem IsEulerArnoldSolution.eq_const_of_adInvariant
    (had : ∀ x y z : L, q ⁅x, y⁆ z + q y ⁅x, z⁆ = 0) (hu : IsEulerArnoldSolution q hnd u) (t : ℝ) :
    u t = u 0 :=
  IsEulerArnoldSolutionOn.eq_of_adInvariant had hu isPreconnected_univ (mem_univ t) (mem_univ 0)

end Calculus

/-- An Euler–Arnold trajectory `u` on `s` is **direction-periodic** (in `Module.Ray ℝ L`) if there
exist `t₁, t₂ ∈ s` and `μ > 0` with `t₁ ≠ t₂`, `u t₂ ≠ 0`, and `u t₁ = μ • u t₂`. -/
def IsDirectionPeriodicSolutionOn (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate)
    (u : ℝ → L) (s : Set ℝ) : Prop :=
  IsEulerArnoldSolutionOn q hnd u s ∧
    ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ μ : ℝ, t₁ ≠ t₂ ∧ 0 < μ ∧ u t₂ ≠ 0 ∧ u t₁ = μ • u t₂

theorem isDirectionPeriodicSolutionOn_def (q : LinearMap.BilinForm ℝ L) (hnd : q.Nondegenerate)
    (u : ℝ → L) (s : Set ℝ) : IsDirectionPeriodicSolutionOn q hnd u s =
      (IsEulerArnoldSolutionOn q hnd u s ∧
        ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ μ : ℝ, t₁ ≠ t₂ ∧ 0 < μ ∧ u t₂ ≠ 0 ∧ u t₁ = μ • u t₂) := rfl

@[simp, grind =]
theorem isDirectionPeriodicSolutionOn_iff : IsDirectionPeriodicSolutionOn q hnd u s ↔
    IsEulerArnoldSolutionOn q hnd u s ∧
      ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ μ : ℝ, t₁ ≠ t₂ ∧ 0 < μ ∧ u t₂ ≠ 0 ∧ u t₁ = μ • u t₂ := Iff.rfl

/-- `Module.Ray ℝ L` characterization of `IsDirectionPeriodicSolutionOn`. -/
theorem isDirectionPeriodicSolutionOn_iff_ray :
    IsDirectionPeriodicSolutionOn q hnd u s ↔
      IsEulerArnoldSolutionOn q hnd u s ∧
        ∃ t₁ ∈ s, ∃ t₂ ∈ s, t₁ ≠ t₂ ∧ ∃ (ht₁ : u t₁ ≠ 0) (ht₂ : u t₂ ≠ 0),
          rayOfNeZero ℝ (u t₁) ht₁ = rayOfNeZero ℝ (u t₂) ht₂ := by
  rw [isDirectionPeriodicSolutionOn_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t₁, ht₁s, t₂, ht₂s, μ, hne, hμ, hut₂, heq⟩
    have hut₁ : u t₁ ≠ 0 := by rw [heq]; exact smul_ne_zero hμ.ne' hut₂
    exact ⟨t₁, ht₁s, t₂, ht₂s, hne, hut₁, hut₂,
      (ray_eq_iff hut₁ hut₂).mpr ((exists_pos_right_iff_sameRay hut₁ hut₂).mp ⟨μ, hμ, heq⟩)⟩
  · rintro ⟨t₁, ht₁s, t₂, ht₂s, hne, hut₁, hut₂, hray⟩
    obtain ⟨μ, hμ, heq⟩ := (exists_pos_right_iff_sameRay hut₁ hut₂).mpr
      ((ray_eq_iff hut₁ hut₂).mp hray)
    exact ⟨t₁, ht₁s, t₂, ht₂s, μ, hne, hμ, hut₂, heq⟩

end Trajectories

end LieAlgebra

/-! ### 2. Left-Invariant Pseudo-Riemannian Geodesic Reduction and Coset Criterion -/

namespace TauCeti.Manifold

open _root_.LieAlgebra

section LeftInvariantGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private noncomputable local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_leftTrivializeTangentE :
    ContMDiff I.tangent 𝓘(ℝ, E) ∞ (fun z : TangentBundle I G ↦
      tangentSpaceCastModel I (1 : G) (mfderiv I I (z.proj⁻¹ * ·) z.proj z.snd)) := by
  let F : TangentBundle I G → TangentBundle I G :=
    fun z ↦ TotalSpace.mk' E (1 : G) (mfderiv I I (z.proj⁻¹ * ·) z.proj z.snd)
  have hF : ContMDiff I.tangent I.tangent ∞ F := by
    have hmul := contMDiff_tangentMap_mul_prod (I := I) (G := G) (m := ∞) (n := ∞) le_rfl
    have hinv : ContMDiff I.tangent I.tangent ∞
        (fun z : TangentBundle I G ↦ (TotalSpace.mk' E z.proj⁻¹ 0 : TangentBundle I G)) :=
      (contMDiff_zeroSection ℝ (TangentSpace I : G → Type _)).comp
        ((contMDiff_inv I ∞).comp (Bundle.contMDiff_proj (TangentSpace I : G → Type _)))
    refine (hmul.comp (hinv.prodMk contMDiff_id)).congr fun z ↦ ?_
    simp only [Function.comp_apply, F]; rw [tangentMap_mul_prod_apply]
    simp only [map_zero, zero_add]; dsimp only [id_eq]; rw [inv_mul_cancel]; rfl
  intro z
  refine ((contMDiffAt_totalSpace_iff.mp (hF.contMDiffAt (x := z))).2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  have h := Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (TangentSpace I) (1 : G))
    (FiberBundle.mem_baseSet_trivializationAt E _ (1 : G))
    (mfderiv I I (w.proj⁻¹ * ·) w.proj w.snd)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H (1 : G))]
    at h
  exact ((tangentBundleCore I G).coordChange_self _ _ (mem_chart_source H (1 : G)) _).symm.trans h

omit [FiniteDimensional ℝ E] in
/-- Differentiability on `s` of `leftTrivializedVelocityWithin` for a `C²` curve `γ`. -/
theorem differentiableOn_leftTrivializedVelocityWithin {γ : ℝ → G} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    DifferentiableOn ℝ (leftTrivializedVelocityWithin I γ s) s := by
  have hE : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
      (fun r ↦ tangentSpaceCastModel I (1 : G) (leftTrivializedVelocityWithin I γ s r)) s :=
    ((contMDiff_leftTrivializeTangentE (I := I) (G := G)).of_le (by simp) |>.comp_contMDiffOn
      (hγ.contMDiffOn_curveVelocityLiftWithin (m := 1) le_rfl hs.uniqueMDiffOn)).congr fun r _ ↦ by
      dsimp only [Function.comp_apply]
      rw [leftTrivializedVelocityWithin_def, curveVelocityLiftWithin_proj,
        curveVelocityLiftWithin_snd]
  intro t ht
  exact (clm_comp_hasFDerivWithinAt
    ((tangentSpaceCastModel I (1 : G)).symm : E →L[ℝ] GroupLieAlgebra I G)
    ((hE t ht).mdifferentiableWithinAt one_ne_zero).differentiableWithinAt.hasFDerivWithinAt
    |>.differentiableWithinAt).congr
    (fun _ _ ↦ ((tangentSpaceCastModel I (1 : G)).symm_apply_apply _).symm)
    ((tangentSpaceCastModel I (1 : G)).symm_apply_apply _).symm

omit [FiniteDimensional ℝ E] in
/-- Continuity on `s` of `leftTrivializedVelocityWithin` for a `C²` curve `γ`. -/
theorem continuousOn_leftTrivializedVelocityWithin {γ : ℝ → G} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    ContinuousOn (leftTrivializedVelocityWithin I γ s) s := by
  have hE := ((contMDiff_leftTrivializeTangentE (I := I) (G := G)).of_le (by simp)
    |>.comp_contMDiffOn (hγ.contMDiffOn_curveVelocityLiftWithin (m := 1) le_rfl
      hs.uniqueMDiffOn)).continuousOn
  refine ((tangentSpaceCastModel I (1 : G)).symm.continuous.comp_continuousOn hE).congr fun r _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd,
    ← leftTrivializedVelocityWithin_def, (tangentSpaceCastModel I (1 : G)).symm_apply_apply]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
private theorem mulInvariantVectorField_sum {ι : Type*} (s : Finset ι)
    (f : ι → GroupLieAlgebra I G) (x : G) :
    (∑ i ∈ s, mulInvariantVectorField (f i) x) = mulInvariantVectorField (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mulInvariantVectorField_add, Pi.add_apply, ih]

/-- Left-trivialized velocity of `mulInvariantIntegralCurve v x₀` is constant with value `v`. -/
@[simp]
theorem leftTrivializedVelocity_mulInvariantIntegralCurve [T2Space G]
    (v : GroupLieAlgebra I G) (x₀ : G) :
    leftTrivializedVelocity I (mulInvariantIntegralCurve v x₀) = fun _ ↦ v := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  funext t
  have hγ := isMIntegralCurve_mulInvariantIntegralCurve v x₀ t
  rw [leftTrivializedVelocity_def, ← curveVelocityWithin_univ,
    curveVelocityWithin_eq_of_hasMFDerivWithinAt hγ.hasMFDerivWithinAt uniqueDiffWithinAt_univ,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

section WithMetric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := G))
  (q : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hnd : q.Nondegenerate)
  (hL : ∀ (x : G) (u v : GroupLieAlgebra I G),
    g x (mulInvariantVectorField u x) (mulInvariantVectorField v x) = q u v)
include hL

omit [FiniteDimensional ℝ E] hnd in
/-- Left-invariance of a pseudo-Riemannian metric `g` forces symmetry of `q`. -/
theorem isSymm_of_leftInvariant : q.IsSymm :=
  ⟨fun u v ↦ by
    rw [← hL 1 u v, ← hL 1 v u, mulInvariantVectorField_one, mulInvariantVectorField_one,
      g.apply_comm]⟩

/-- **Left-invariant pseudo-Riemannian Levi-Civita formula:**
$\nabla_{X_u} X_v = X_{\nabla^q_u v}$. -/
theorem leviCivitaConnection_mulInvariantVectorField_eq_pseudoLeviCivita
    (u v : GroupLieAlgebra I G) (x : G) :
    g.leviCivitaConnection (mulInvariantVectorField v) x (mulInvariantVectorField u x) =
      mulInvariantVectorField (pseudoLeviCivita q hnd u v) x := by
  have hdiff (w : GroupLieAlgebra I G) : MDiffAt (T% (mulInvariantVectorField w)) x :=
    (contMDiff_mulInvariantVectorField_infty w).mdifferentiable (by simp) x
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun z ↦ ?_)
  obtain ⟨w, rfl⟩ : ∃ w : GroupLieAlgebra I G, mulInvariantVectorField w x = z :=
    ⟨_, TauCeti.mulInvariantVectorField_mfderiv_inv_mul z⟩
  change g x (g.leviCivitaConnection (mulInvariantVectorField v) x (mulInvariantVectorField u x) -
      mulInvariantVectorField (pseudoLeviCivita q hnd u v) x) (mulInvariantVectorField w x) = 0
  rw [map_sub, sub_apply]
  have hkoszul := g.two_apply_leviCivitaConnection_eq_koszul (hdiff u) (hdiff v) (hdiff w)
  rw [g.koszul_apply] at hkoszul
  have hconst (a c : GroupLieAlgebra I G) :
      (fun y : G ↦ g y (mulInvariantVectorField a y) (mulInvariantVectorField c y)) =
        fun _ ↦ q a c := funext fun y ↦ hL y a c
  rw [hconst v w, hconst w u, hconst u v, mvfderiv_const, mvfderiv_const, mvfderiv_const,
    zero_apply, zero_apply, zero_apply, ← mulInvariantVector_mlieBracket,
    ← GroupLieAlgebra.bracket_def, ← mulInvariantVector_mlieBracket, ← GroupLieAlgebra.bracket_def,
    ← mulInvariantVector_mlieBracket, ← GroupLieAlgebra.bracket_def,
    hL x ⁅u, v⁆ w, hL x ⁅u, w⁆ v, hL x ⁅v, w⁆ u] at hkoszul
  have halg := two_mul_apply_pseudoLeviCivita q hnd u v w
  have hskew : q ⁅w, u⁆ v = -q ⁅u, w⁆ v := by rw [← lie_skew w u, map_neg, LinearMap.neg_apply]
  rw [hL x (pseudoLeviCivita q hnd u v) w]; linarith

/-- Left-trivialized formula for the Levi-Civita covariant acceleration of `γ` on `s`:
$\nabla_{\gamma'} \gamma'(t) =
  d(L_{\gamma(t)})_1(\dot{u}_s(t) - \mathrm{ad}_{u(t)}^\top u(t))$. -/
theorem accelerationWithin_leftInvariant_eq {γ : ℝ → G} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s) :
    accelerationWithin g.leviCivitaConnection γ s t =
      mulInvariantVectorField
        (derivWithin (leftTrivializedVelocityWithin I γ s) s t -
          q.adAdjoint hnd (leftTrivializedVelocityWithin I γ s t)
            (leftTrivializedVelocityWithin I γ s t)) (γ t) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let u := leftTrivializedVelocityWithin I γ s
  have hu_diff : DifferentiableWithinAt ℝ u s t :=
    differentiableOn_leftTrivializedVelocityWithin hs hγ t ht
  have hγ_diff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t :=
    (hγ t ht).mdifferentiableWithinAt (by simp)
  let e := Module.finBasis ℝ (GroupLieAlgebra I G)
  let coord (i) : GroupLieAlgebra I G →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.coord i)
  let c (i) (r : ℝ) : ℝ := coord i (u r)
  have hc_diff (i) : DifferentiableWithinAt ℝ (c i) s t :=
    (clm_comp_hasFDerivWithinAt (coord i) hu_diff.hasFDerivWithinAt).differentiableWithinAt
  have hei_coord (i) : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ mulInvariantVectorField (e i) (γ r)) (γ t)) s t :=
    differentiableWithinAt_sectionCoord γ (fun r ↦ mulInvariantVectorField (e i) (γ r))
      (((contMDiff_mulInvariantVectorField_infty (e i)).mdifferentiable (by simp)
        (γ t)).comp_mdifferentiableWithinAt t hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hvel_eq : curveVelocityWithin I γ s =
      fun r ↦ ∑ i, c i r • mulInvariantVectorField (e i) (γ r) := funext fun r ↦ by
    rw [← mulInvariantVectorField_leftTrivializedVelocityWithin γ s r]
    change mulInvariantVectorField (u r) (γ r) = _
    conv_lhs => rw [← e.sum_repr (u r)]
    rw [← mulInvariantVectorField_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mulInvariantVectorField_smul]; rfl
  rw [accelerationWithin_def, hvel_eq,
    g.leviCivitaConnection.alongCurveWithin_sum γ Finset.univ _ fun i _ ↦ by
      rw [sectionCoord_fun_smul]; exact (hc_diff i).smul (hei_coord i)]
  have hterm (i) : g.leviCivitaConnection.alongCurveWithin γ
      (fun r ↦ c i r • mulInvariantVectorField (e i) (γ r)) s t =
      mulInvariantVectorField (derivWithin (c i) s t • e i +
        c i t • pseudoLeviCivita q hnd (u t) (e i)) (γ t) := by
    rw [g.leviCivitaConnection.alongCurveWithin_smul γ _ (c i) s (hc_diff i) (hei_coord i),
      g.leviCivitaConnection.alongCurveWithin_pullback_curveVelocityWithin γ
        (mulInvariantVectorField (e i)) (hs t ht) hγ_diff
        ((contMDiff_mulInvariantVectorField_infty (e i)).mdifferentiable (by simp) (γ t)),
      ← mulInvariantVectorField_leftTrivializedVelocityWithin γ s t,
      leviCivitaConnection_mulInvariantVectorField_eq_pseudoLeviCivita g q hnd hL,
      mulInvariantVectorField_add, mulInvariantVectorField_smul, mulInvariantVectorField_smul]
    rfl
  simp_rw [hterm, mulInvariantVectorField_sum]
  have hderiv_u : derivWithin u s t = ∑ i, derivWithin (c i) s t • e i := by
    have hsum := tvs_hasDerivWithinAt_sum Finset.univ fun i _ ↦ by
      simpa using clm_comp_hasDerivWithinAt ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
        (hc_diff i).hasDerivWithinAt
    conv_lhs => rw [show u = fun r ↦ ∑ i, c i r • e i from funext fun r ↦ (e.sum_repr (u r)).symm]
    simpa [derivWithin] using congrArg (fun φ : ℝ →L[ℝ] GroupLieAlgebra I G ↦ φ 1)
      (hsum.hasFDerivWithinAt.fderivWithin (hs t ht))
  have hconn_u : pseudoLeviCivita q hnd (u t) (u t) =
      ∑ i, c i t • pseudoLeviCivita q hnd (u t) (e i) := by
    rw [congrArg (pseudoLeviCivita q hnd (u t)) (e.sum_repr (u t)).symm, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  congr 1
  rw [Finset.sum_add_distrib, ← hderiv_u, ← hconn_u,
    pseudoLeviCivita_self_eq_neg_adAdjoint (isSymm_of_leftInvariant g q hL) hnd, sub_eq_add_neg]

/-- **Euler–Arnold Geodesic Theorem (on `s`):** `γ` is a pseudo-Riemannian geodesic of `g` on `s`
iff `γ` is `C²` on `s` and its left-trivialized velocity solves the Euler–Arnold equation on `s`. -/
theorem isPseudoGeodesicCurveOn_leftInvariant_iff (γ : ℝ → G) (s : Set ℝ) :
    g.IsPseudoGeodesicCurveOn γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧
      IsEulerArnoldSolutionOn q hnd (leftTrivializedVelocityWithin I γ s) s := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  rw [isEulerArnoldSolutionOn_iff]
  refine ⟨fun h ↦ ⟨h.contMDiffOn, h.uniqueDiffOn,
      differentiableOn_leftTrivializedVelocityWithin h.uniqueDiffOn h.contMDiffOn, fun t ht ↦ ?_⟩,
    fun ⟨hγ, hs, _, hea⟩ ↦ ⟨hs, hγ, fun t ht ↦ ?_⟩⟩
  · have hacc := h.accelerationWithin_eq_zero t ht
    rw [accelerationWithin_leftInvariant_eq g q hnd hL h.uniqueDiffOn h.contMDiffOn ht] at hacc
    have h1 := TauCeti.mfderiv_inv_mul_mulInvariantVectorField (I := I)
      (derivWithin (leftTrivializedVelocityWithin I γ s) s t -
        q.adAdjoint hnd (leftTrivializedVelocityWithin I γ s t)
          (leftTrivializedVelocityWithin I γ s t)) (γ t)
    rw [hacc, map_zero] at h1; exact sub_eq_zero.mp h1.symm
  · rw [accelerationWithin_leftInvariant_eq g q hnd hL hs hγ ht, hea t ht, sub_self,
      mulInvariantVectorField_zero, Pi.zero_apply]

/-- **All-time Euler–Arnold Geodesic Theorem:** `γ : ℝ → G` is a global pseudo-geodesic iff `γ`
is `C²` and `leftTrivializedVelocity I γ` is an all-time `IsEulerArnoldSolution`. -/
theorem isPseudoGeodesicCurve_leftInvariant_iff (γ : ℝ → G) :
    g.IsPseudoGeodesicCurve γ ↔
      ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧ IsEulerArnoldSolution q hnd (leftTrivializedVelocity I γ) := by
  rw [← g.isPseudoGeodesicCurveOn_univ, isPseudoGeodesicCurveOn_leftInvariant_iff g q hnd hL,
    contMDiffOn_univ, leftTrivializedVelocityWithin_univ, isEulerArnoldSolutionOn_univ]

/-- **Coset Geodesic Criterion:** `t ↦ x₀ * mulInvariantExp (t • v)` is a global pseudo-geodesic of
`(G, g)` iff `q.adAdjoint hnd v v = 0`. -/
theorem isPseudoGeodesicCurve_coset_iff_adAdjoint_eq_zero [T2Space G]
    (x₀ : G) (v : GroupLieAlgebra I G) :
    g.IsPseudoGeodesicCurve (fun t : ℝ ↦ x₀ * mulInvariantExp (I := I) (G := G) (t • v)) ↔
      q.adAdjoint hnd v v = 0 := by
  have heq : (fun t : ℝ ↦ x₀ * mulInvariantExp (I := I) (G := G) (t • v)) =
      mulInvariantIntegralCurve v x₀ := funext fun r ↦ by
    rw [mulInvariantExp_smul]; exact congrFun (mulInvariantIntegralCurve_eq_const_mul v x₀).symm r
  rw [heq, isPseudoGeodesicCurve_leftInvariant_iff g q hnd hL,
    leftTrivializedVelocity_mulInvariantIntegralCurve, isEulerArnoldSolution_iff]
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 (mulInvariantIntegralCurve v x₀) :=
    (contMDiff_mulInvariantIntegralCurve v x₀).of_le (by simp)
  simp [hsmooth, differentiable_const v, show ∀ t : ℝ, deriv (fun _ : ℝ ↦ v) t = 0 by simp [deriv],
    eq_comm]

include hnd in
/-- For a bi-invariant left-invariant pseudo-Riemannian metric on `G`, every left coset
`t ↦ x₀ * mulInvariantExp (t • v)` is a global pseudo-geodesic. -/
theorem isPseudoGeodesicCurve_coset_of_adInvariant [T2Space G]
    (had : ∀ x y z : GroupLieAlgebra I G, q ⁅x, y⁆ z + q y ⁅x, z⁆ = 0)
    (x₀ : G) (v : GroupLieAlgebra I G) :
    g.IsPseudoGeodesicCurve (fun t : ℝ ↦ x₀ * mulInvariantExp (I := I) (G := G) (t • v)) :=
  (isPseudoGeodesicCurve_coset_iff_adAdjoint_eq_zero g q hnd hL x₀ v).mpr
    (eulerArnoldField_eq_zero_of_adInvariant hnd had v)

end WithMetric

end LeftInvariantGeodesic

/-! ### 3. Explicit Incomplete Radial Null Coset Geodesics -/

section RadialDomain

/-- Maximal affine parameter domain `I_c = {t : ℝ | 0 < 1 - c * t}` of a radial trajectory. -/
def radialDomain (c : ℝ) : Set ℝ := {t : ℝ | 0 < 1 - c * t}

theorem radialDomain_def (c : ℝ) : radialDomain c = {t : ℝ | 0 < 1 - c * t} := rfl

@[simp, grind =] theorem mem_radialDomain_iff {c t : ℝ} : t ∈ radialDomain c ↔ 0 < 1 - c * t :=
  Iff.rfl

theorem zero_mem_radialDomain (c : ℝ) : (0 : ℝ) ∈ radialDomain c := by simp

@[simp] theorem radialDomain_zero : radialDomain 0 = Set.univ := by ext t; simp

/-- For `0 < c`, `radialDomain c = (-∞, c⁻¹)`. -/
theorem radialDomain_eq_Iio {c : ℝ} (hc : 0 < c) : radialDomain c = Set.Iio c⁻¹ := by
  ext t; rw [mem_radialDomain_iff, mem_Iio, sub_pos, inv_eq_one_div, lt_div_iff₀' hc]

/-- For `c < 0`, `radialDomain c = (c⁻¹, ∞)`. -/
theorem radialDomain_eq_Ioi {c : ℝ} (hc : c < 0) : radialDomain c = Set.Ioi c⁻¹ := by
  ext t; rw [mem_radialDomain_iff, mem_Ioi, sub_pos, inv_eq_one_div, div_lt_iff_of_neg hc, mul_comm]

/-- `radialDomain c` is open in `ℝ`. -/
theorem isOpen_radialDomain (c : ℝ) : IsOpen (radialDomain c) :=
  isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))

/-- `radialDomain c` is order-connected. -/
theorem ordConnected_radialDomain (c : ℝ) : (radialDomain c).OrdConnected :=
  ⟨fun _ ha _ hb _ ht ↦ by
    rw [mem_radialDomain_iff] at ha hb ⊢
    rcases le_or_gt 0 c with _ | _ <;> [nlinarith [ht.2]; nlinarith [ht.1]]⟩

/-- `radialDomain c` is preconnected. -/
theorem isPreconnected_radialDomain (c : ℝ) : IsPreconnected (radialDomain c) :=
  (ordConnected_radialDomain c).isPreconnected

/-- The blowup parameter `c⁻¹` lies outside `radialDomain c` whenever `c ≠ 0`. -/
theorem inv_notMem_radialDomain {c : ℝ} (hc : c ≠ 0) : c⁻¹ ∉ radialDomain c := by
  rw [mem_radialDomain_iff, mul_inv_cancel₀ hc, sub_self]; exact lt_irrefl 0

private theorem exists_Ioo_subset_radialDomain {c t : ℝ} (ht : t ∈ radialDomain c) :
    ∃ a d : ℝ, Ioo a d ⊆ radialDomain c ∧ (0 : ℝ) ∈ Ioo a d ∧ t ∈ Ioo a d := by
  have hmin : min t 0 ∈ radialDomain c := by
    rcases min_cases t 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; exacts [ht, zero_mem_radialDomain c]
  have hmax : max t 0 ∈ radialDomain c := by
    rcases max_cases t 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; exacts [ht, zero_mem_radialDomain c]
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_radialDomain c) (min t 0) hmin
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_radialDomain c) (max t 0) hmax
  refine ⟨min t 0 - δ₁ / 2, max t 0 + δ₂ / 2, fun _ hr ↦ (ordConnected_radialDomain c).out ?_ ?_
    ⟨hr.1.le, hr.2.le⟩, ⟨by linarith [min_le_right t 0], by linarith [le_max_right t 0]⟩,
    ⟨by linarith [min_le_left t 0], by linarith [le_max_left t 0]⟩⟩
  · exact hball₁ (by rw [Metric.mem_ball, Real.dist_eq, show min t 0 - δ₁ / 2 - min t 0 = -(δ₁ / 2)
      by ring, abs_neg, abs_of_pos (half_pos hδ₁)]; linarith)
  · exact hball₂ (by rw [Metric.mem_ball, Real.dist_eq, show max t 0 + δ₂ / 2 - max t 0 = δ₂ / 2
      by ring, abs_of_pos (half_pos hδ₂)]; linarith)

end RadialDomain

section RadialTrajectoryAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

/-- Any radial vector `v` generates the blowup Euler–Arnold trajectory `t ↦ (1 - c * t)⁻¹ • v` on
`radialDomain c`. -/
theorem _root_.LieAlgebra.IsRadialEulerArnold.isEulerArnoldSolutionOn_radialDomain
    {q : LinearMap.BilinForm ℝ L} {hnd : q.Nondegenerate} {v : L} {c : ℝ}
    (hv : _root_.LieAlgebra.IsRadialEulerArnold q hnd v c) :
    _root_.LieAlgebra.IsEulerArnoldSolutionOn q hnd (fun t ↦ (1 - c * t)⁻¹ • v)
      (radialDomain c) := by
  have hderiv : ∀ t ∈ radialDomain c, HasFDerivAt (fun s : ℝ ↦ (1 - c * s)⁻¹ • v)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (c * ((1 - c * t)⁻¹) ^ 2))) t := fun t ht ↦ by
    have hpos : 0 < 1 - c * t := ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - c * s) (-c) t := by
      simpa only [mul_one, zero_sub] using ((hasDerivAt_id' t).const_mul c).const_sub (1 : ℝ)
    exact HasFDerivAt.comp t ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt
      ((hlin.inv hpos.ne').congr_deriv (by field_simp [hpos.ne'])).hasFDerivAt
  rw [_root_.LieAlgebra.isEulerArnoldSolutionOn_iff_of_isOpen (isOpen_radialDomain c)]
  refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
  have hd : deriv (fun s : ℝ ↦ (1 - c * s)⁻¹ • v) t = (c * ((1 - c * t)⁻¹) ^ 2) • v := by
    simpa [deriv] using congrArg (fun φ : ℝ →L[ℝ] L ↦ φ 1) (hderiv t ht).fderiv
  rw [hd, ← _root_.LieAlgebra.eulerArnoldField_def, _root_.LieAlgebra.eulerArnoldField_smul,
    hv.eulerArnoldField_eq, smul_smul, mul_comm]

/-- For `c ≠ 0`, `t ↦ (1 - c * t)⁻¹ • v` on `radialDomain c` is direction-periodic (`μ = 2`). -/
theorem _root_.LieAlgebra.IsRadialEulerArnold.isDirectionPeriodicSolutionOn_radialDomain
    {q : LinearMap.BilinForm ℝ L} {hnd : q.Nondegenerate} {v : L} {c : ℝ}
    (hv : _root_.LieAlgebra.IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) :
    _root_.LieAlgebra.IsDirectionPeriodicSolutionOn q hnd (fun t ↦ (1 - c * t)⁻¹ • v)
      (radialDomain c) := by
  refine ⟨hv.isEulerArnoldSolutionOn_radialDomain, (2 * c)⁻¹, ?_, 0, zero_mem_radialDomain c,
    2, inv_ne_zero (mul_ne_zero two_ne_zero hc), by norm_num, by simpa using hv.ne_zero, ?_⟩
  · rw [mem_radialDomain_iff, show c * (2 * c)⁻¹ = 1 / 2 by field_simp [hc]]; linarith
  · dsimp only; rw [show (1 - c * (2 * c)⁻¹)⁻¹ = (2 : ℝ) by field_simp [hc]; norm_num]; simp

end RadialTrajectoryAlgebra

section RadialCosetGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private noncomputable local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- Reparametrized coset curve $\gamma(t) = x_0 \exp(-c^{-1} \log(1 - c t)\, v)$ for a radial
Euler–Arnold direction `v` with eigenvalue `c`. -/
noncomputable def radialCosetGeodesic (x₀ : G) (v : GroupLieAlgebra I G) (c : ℝ) (t : ℝ) : G :=
  x₀ * mulInvariantExp (I := I) (G := G) ((-Real.log (1 - c * t) / c) • v)

theorem radialCosetGeodesic_def (x₀ : G) (v : GroupLieAlgebra I G) (c t : ℝ) :
    radialCosetGeodesic x₀ v c t =
      x₀ * mulInvariantExp (I := I) (G := G) ((-Real.log (1 - c * t) / c) • v) := rfl

@[simp, grind =]
theorem radialCosetGeodesic_zero (x₀ : G) (v : GroupLieAlgebra I G) (c : ℝ) :
    radialCosetGeodesic x₀ v c 0 = x₀ := by simp [radialCosetGeodesic]

/-- Expression of `radialCosetGeodesic` via `mulInvariantIntegralCurve`. -/
theorem radialCosetGeodesic_eq_mulInvariantIntegralCurve (x₀ : G) (v : GroupLieAlgebra I G)
    (c : ℝ) : radialCosetGeodesic x₀ v c =
      fun t ↦ mulInvariantIntegralCurve v x₀ (-Real.log (1 - c * t) / c) := funext fun _ ↦ by
  rw [radialCosetGeodesic_def, mulInvariantExp_smul]
  exact congrFun (mulInvariantIntegralCurve_eq_const_mul v x₀).symm _

private theorem hasDerivAt_neg_log_div {c t : ℝ} (hc : c ≠ 0) (ht : t ∈ radialDomain c) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (1 - c * s) / c) (1 - c * t)⁻¹ t := by
  have hpos : 0 < 1 - c * t := ht
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - c * s) (-c) t := by
    simpa only [mul_one, zero_sub] using ((hasDerivAt_id' t).const_mul c).const_sub (1 : ℝ)
  exact (((hlin.log hpos.ne').neg).div_const c).congr_deriv (by field_simp [hc, hpos.ne'])

/-- Smoothness (`C^∞`) of `radialCosetGeodesic x₀ v c` on `radialDomain c`. -/
theorem contMDiffOn_radialCosetGeodesic (x₀ : G) (v : GroupLieAlgebra I G) (c : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (radialCosetGeodesic x₀ v c) (radialDomain c) := by
  rw [radialCosetGeodesic_eq_mulInvariantIntegralCurve]
  exact (contMDiff_mulInvariantIntegralCurve v x₀).comp_contMDiffOn
    (((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).log
      fun _ hs ↦ ne_of_gt hs).neg.div_const c).contMDiffOn

/-- Velocity of `radialCosetGeodesic x₀ v c` on `radialDomain c` for `c ≠ 0`. -/
theorem curveVelocityWithin_radialCosetGeodesic (x₀ : G) (v : GroupLieAlgebra I G) {c t : ℝ}
    (hc : c ≠ 0) (ht : t ∈ radialDomain c) :
    curveVelocityWithin I (radialCosetGeodesic x₀ v c) (radialDomain c) t =
      mulInvariantVectorField ((1 - c * t)⁻¹ • v) (radialCosetGeodesic x₀ v c t) := by
  let φ : ℝ → ℝ := fun s ↦ -Real.log (1 - c * s) / c
  have hγ := isMIntegralCurve_mulInvariantIntegralCurve v x₀ (φ t)
  have hφ := (hasDerivAt_neg_log_div hc ht).hasFDerivAt.hasMFDerivAt
  have hrad : HasMFDerivAt 𝓘(ℝ, ℝ) I (radialCosetGeodesic x₀ v c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField ((1 - c * t)⁻¹ • v) (radialCosetGeodesic x₀ v c t))) := by
    rw [radialCosetGeodesic_eq_mulInvariantIntegralCurve]
    refine (hγ.comp t hφ).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    rw [mulInvariantVectorField_smul]; let r' : ℝ := r
    change (r' * (1 - c * t)⁻¹) • mulInvariantVectorField v (mulInvariantIntegralCurve v x₀ (φ t)) =
      r' • ((1 - c * t)⁻¹ • mulInvariantVectorField v (mulInvariantIntegralCurve v x₀ (φ t)))
    rw [smul_smul]
  rw [curveVelocityWithin_of_mem_nhds ((isOpen_radialDomain c).mem_nhds ht),
    ← curveVelocityWithin_univ]
  exact curveVelocityWithin_eq_of_hasMFDerivWithinAt hrad.hasMFDerivWithinAt uniqueDiffWithinAt_univ

/-- Left-trivialized velocity $D_\gamma(t) = (1 - c t)^{-1} v$ on `radialDomain c`. -/
theorem leftTrivializedVelocityWithin_radialCosetGeodesic (x₀ : G) (v : GroupLieAlgebra I G)
    {c t : ℝ} (hc : c ≠ 0) (ht : t ∈ radialDomain c) :
    leftTrivializedVelocityWithin I (radialCosetGeodesic x₀ v c) (radialDomain c) t =
      (1 - c * t)⁻¹ • v := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  rw [leftTrivializedVelocityWithin_def, curveVelocityWithin_radialCosetGeodesic x₀ v hc ht,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

omit [FiniteDimensional ℝ E] [Group G] [LieGroup I ∞ G] [T2Space G] in
private theorem mk_tangentSpaceCast {x₁ x₂ : G} (h : x₁ = x₂) (w : TangentSpace I x₂) :
    TotalSpace.mk' E x₁ (tangentSpaceCast I x₂ x₁ w) = TotalSpace.mk' E x₂ w := by cases h; rfl

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] in
private theorem leftTrivializedVelocityWithin_eq_of_eventuallyEq {γ₁ γ₂ : ℝ → G} {s₁ s₂ : Set ℝ}
    {t : ℝ} (hev : γ₁ =ᶠ[𝓝 t] γ₂) (hs₁ : s₁ ∈ 𝓝 t) (hs₂ : s₂ ∈ 𝓝 t) :
    leftTrivializedVelocityWithin I γ₁ s₁ t = leftTrivializedVelocityWithin I γ₂ s₂ t := by
  have hmk : TotalSpace.mk' E (γ₁ t) (curveVelocityWithin I γ₁ s₁ t) =
      TotalSpace.mk' E (γ₂ t) (curveVelocityWithin I γ₂ s₂ t) := by
    rw [curveVelocityWithin_of_mem_nhds hs₁, curveVelocityWithin_of_mem_nhds hs₂,
      curveVelocity_apply, curveVelocity_apply, hev.mfderiv_eq]
    exact mk_tangentSpaceCast hev.eq_of_nhds _
  exact congrArg (fun z : TangentBundle I G ↦ mfderiv I I (z.proj⁻¹ * ·) z.proj z.snd) hmk

section WithMetric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := G))
  (q : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hnd : q.Nondegenerate)
  (hL : ∀ (x : G) (u v : GroupLieAlgebra I G),
    g x (mulInvariantVectorField u x) (mulInvariantVectorField v x) = q u v)
include hL

/-- **Explicit Radial Coset Geodesic Theorem:** for `IsRadialEulerArnold q hnd v c` with `c ≠ 0`,
`radialCosetGeodesic x₀ v c` is a pseudo-geodesic on `radialDomain c` from `(x₀, X_v(x₀))`. -/
theorem isPseudoGeodesicCurveOnFrom_radialCosetGeodesic (x₀ : G) {v : GroupLieAlgebra I G} {c : ℝ}
    (hv : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) :
    g.IsPseudoGeodesicCurveOnFrom (radialCosetGeodesic x₀ v c) (radialDomain c) x₀
      (mulInvariantVectorField v x₀) := by
  have hvel_eq : EqOn (leftTrivializedVelocityWithin I (radialCosetGeodesic x₀ v c)
      (radialDomain c)) (fun t ↦ (1 - c * t)⁻¹ • v) (radialDomain c) :=
    fun _ ht ↦ leftTrivializedVelocityWithin_radialCosetGeodesic x₀ v hc ht
  have hea_rhs := hv.isEulerArnoldSolutionOn_radialDomain
  have hea : IsEulerArnoldSolutionOn q hnd
      (leftTrivializedVelocityWithin I (radialCosetGeodesic x₀ v c) (radialDomain c))
      (radialDomain c) := by
    refine ⟨(isOpen_radialDomain c).uniqueDiffOn, hea_rhs.2.1.congr hvel_eq, fun t ht ↦ ?_⟩
    have hdf := congrArg (fun φ : ℝ →L[ℝ] GroupLieAlgebra I G ↦ φ 1)
      (fderivWithin_congr hvel_eq (hvel_eq ht))
    change derivWithin _ _ _ = derivWithin _ _ _ at hdf
    rw [hdf, hea_rhs.2.2 t ht, hvel_eq ht]
  refine ⟨(isPseudoGeodesicCurveOn_leftInvariant_iff g q hnd hL _ _).2
    ⟨(contMDiffOn_radialCosetGeodesic x₀ v c).of_le (by simp), hea⟩, zero_mem_radialDomain c, ?_⟩
  rw [curveVelocityWithin_radialCosetGeodesic x₀ v hc (zero_mem_radialDomain c),
    show (1 - c * (0 : ℝ))⁻¹ • v = v by simp]
  exact congrArg (fun y ↦ TotalSpace.mk' E y (mulInvariantVectorField v y))
    (radialCosetGeodesic_zero x₀ v c)

/-- At every `t ∈ radialDomain c`, `radialCosetGeodesic x₀ v c` has nonzero lightlike velocity. -/
theorem isNullAt_curveVelocityWithin_radialCosetGeodesic (x₀ : G) {v : GroupLieAlgebra I G}
    {c t : ℝ} (hv : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) (ht : t ∈ radialDomain c) :
    curveVelocityWithin I (radialCosetGeodesic x₀ v c) (radialDomain c) t ≠ 0 ∧
      g.IsNullAt (radialCosetGeodesic x₀ v c t)
        (curveVelocityWithin I (radialCosetGeodesic x₀ v c) (radialDomain c) t) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hnull : q v v = 0 := isNullVec_iff _ _ |>.mp (hv.isNullVec hc)
  rw [curveVelocityWithin_radialCosetGeodesic x₀ v hc ht, g.isNullAt_iff]
  have hpos : 0 < 1 - c * t := ht
  have hw_ne : (1 - c * t)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hpos.ne') hv.ne_zero
  refine ⟨fun h0 ↦ hw_ne ?_, by rw [hL]; simp [map_smul, hnull]⟩
  have h1 := congrArg (mfderiv I I ((radialCosetGeodesic x₀ v c t)⁻¹ * ·)
    (radialCosetGeodesic x₀ v c t)) h0
  rwa [TauCeti.mfderiv_inv_mul_mulInvariantVectorField, map_zero] at h1

/-- Every parameter in `radialDomain c` belongs to `g.pseudoGeodesicInterval x₀ (X_v(x₀))`. -/
theorem radialDomain_subset_pseudoGeodesicInterval (x₀ : G) {v : GroupLieAlgebra I G} {c : ℝ}
    (hv : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) :
    radialDomain c ⊆ g.pseudoGeodesicInterval x₀ (mulInvariantVectorField v x₀) := fun _ ht ↦ by
  obtain ⟨a, d, hsub, h0, ht_mem⟩ := exists_Ioo_subset_radialDomain ht
  exact ((isPseudoGeodesicCurveOnFrom_radialCosetGeodesic g q hnd hL x₀ hv hc).mono
    (uniqueDiffOn_Ioo a d) hsub h0).subset_pseudoGeodesicInterval ht_mem

section Maximality

variable [I.Boundaryless]

/-- On `radialDomain c`, `g.maximalPseudoGeodesic` agrees with `radialCosetGeodesic x₀ v c`. -/
theorem eqOn_maximalPseudoGeodesic_radialCosetGeodesic (x₀ : G) {v : GroupLieAlgebra I G} {c : ℝ}
    (hv : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) :
    EqOn (g.maximalPseudoGeodesic x₀ (mulInvariantVectorField v x₀))
      (radialCosetGeodesic x₀ v c) (radialDomain c) := fun _ ht ↦ by
  have hsub := radialDomain_subset_pseudoGeodesicInterval g q hnd hL x₀ hv hc
  obtain ⟨a, d, hsub₂, h0₂, ht₂⟩ := exists_Ioo_subset_radialDomain ht
  exact ((g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic x₀
      (mulInvariantVectorField v x₀)).mono (uniqueDiffOn_Ioo a d) (hsub₂.trans hsub) h0₂
    |>.eqOn_of_inter ((isPseudoGeodesicCurveOnFrom_radialCosetGeodesic g q hnd hL x₀ hv hc).mono
      (uniqueDiffOn_Ioo a d) hsub₂ h0₂)) ⟨max_lt ht₂.1 ht₂.1, lt_min ht₂.2 ht₂.2⟩

/-- **Maximality of `radialDomain c`:** for `IsRadialEulerArnold q hnd v c` with `c ≠ 0`,
`g.pseudoGeodesicInterval x₀ (mulInvariantVectorField v x₀) = radialDomain c`. -/
theorem pseudoGeodesicInterval_radialCosetGeodesic (x₀ : G) {v : GroupLieAlgebra I G} {c : ℝ}
    (hv : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) :
    g.pseudoGeodesicInterval x₀ (mulInvariantVectorField v x₀) = radialDomain c := by
  let J := g.pseudoGeodesicInterval x₀ (mulInvariantVectorField v x₀)
  have hsub : radialDomain c ⊆ J := radialDomain_subset_pseudoGeodesicInterval g q hnd hL x₀ hv hc
  refine Subset.antisymm (fun t ht ↦ ?_) hsub
  by_contra ht_not
  have hle : 1 - c * t ≤ 0 := not_lt.mp ht_not
  have h0J : (0 : ℝ) ∈ J := hsub (zero_mem_radialDomain c)
  have hinv_mem : c⁻¹ ∈ J := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hmul :=
        mul_le_mul_of_nonpos_left (show 1 ≤ c * t by linarith) (inv_lt_zero.mpr hc_neg).le
      rw [mul_one, inv_mul_cancel_left₀ hc] at hmul
      exact (g.ordConnected_pseudoGeodesicInterval _ _).out ht h0J
        ⟨hmul, (inv_lt_zero.mpr hc_neg).le⟩
    · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ c * t by linarith) (inv_pos.mpr hc_pos).le
      rw [mul_one, inv_mul_cancel_left₀ hc] at hmul
      exact (g.ordConnected_pseudoGeodesicInterval _ _).out h0J ht ⟨(inv_pos.mpr hc_pos).le, hmul⟩
  let γMax := g.maximalPseudoGeodesic x₀ (mulInvariantVectorField v x₀)
  have hmax := g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic x₀ (mulInvariantVectorField v x₀)
  have hJ_open := g.isOpen_pseudoGeodesicInterval x₀ (mulInvariantVectorField v x₀)
  have hu_cont : ContinuousAt (leftTrivializedVelocityWithin I γMax J) c⁻¹ :=
    (continuousOn_leftTrivializedVelocityWithin hJ_open.uniqueDiffOn
      hmax.isPseudoGeodesicCurveOn.contMDiffOn).continuousAt (hJ_open.mem_nhds hinv_mem)
  let s (n : ℕ) : ℝ := c⁻¹ * (1 - ((n : ℝ) + 1)⁻¹)
  have hs_mem (n : ℕ) : s n ∈ radialDomain c := by
    rw [mem_radialDomain_iff, show 1 - c * s n = ((n : ℝ) + 1)⁻¹ by
      dsimp [s]; field_simp [hc]; ring]
    exact inv_pos.mpr (by positivity)
  have hs_tendsto : Tendsto s atTop (𝓝 c⁻¹) := by
    have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).const_mul c⁻¹
  have heq_on := eqOn_maximalPseudoGeodesic_radialCosetGeodesic g q hnd hL x₀ hv hc
  have hu_val (n : ℕ) : leftTrivializedVelocityWithin I γMax J (s n) = ((n : ℝ) + 1) • v := by
    have hR_nhds : radialDomain c ∈ 𝓝 (s n) := (isOpen_radialDomain c).mem_nhds (hs_mem n)
    rw [leftTrivializedVelocityWithin_eq_of_eventuallyEq
        (Filter.eventually_iff.mpr (Filter.mem_of_superset hR_nhds heq_on))
        (hJ_open.mem_nhds (hsub (hs_mem n))) hR_nhds,
      leftTrivializedVelocityWithin_radialCosetGeodesic x₀ v hc (hs_mem n)]
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show (1 - c * s n)⁻¹ = (n : ℝ) + 1 by dsimp [s]; field_simp [hc, hpos]; ring]
  have hex_w : ∃ w : GroupLieAlgebra I G, q v w ≠ 0 := by
    by_contra! hall; exact hv.ne_zero (hnd.1 v hall)
  obtain ⟨w, hqw⟩ := hex_w
  let φ : GroupLieAlgebra I G →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (q.flip w)
  have hlim : Tendsto (fun n : ℕ ↦ φ (leftTrivializedVelocityWithin I γMax J (s n)))
      atTop (𝓝 (φ (leftTrivializedVelocityWithin I γMax J c⁻¹))) :=
    (φ.continuous.tendsto _).comp (hu_cont.tendsto.comp hs_tendsto)
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      φ (leftTrivializedVelocityWithin I γMax J (s (n + 1))) -
        φ (leftTrivializedVelocityWithin I γMax J (s n))) atTop (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hlim).sub hlim
  have hdiff_const : (fun n : ℕ ↦
      φ (leftTrivializedVelocityWithin I γMax J (s (n + 1))) -
        φ (leftTrivializedVelocityWithin I γMax J (s n))) = fun _ ↦ q v w := funext fun n ↦ by
    rw [hu_val (n + 1), hu_val n, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change (((n + 1 : ℕ) : ℝ) + 1) * q v w - ((n : ℝ) + 1) * q v w = q v w
    push_cast; ring
  rw [hdiff_const, tendsto_const_nhds_iff] at hdiff_lim; exact hqw hdiff_lim

/-- **Lightlike Geodesic Incompleteness from a Radial Direction:** if `(𝔤, q)` admits a radial
Euler–Arnold vector with `c ≠ 0`, then `(G, g)` is not lightlike geodesically complete. -/
theorem not_isLightlikeGeodesicComplete_of_isRadialEulerArnold {v : GroupLieAlgebra I G} {c : ℝ}
    (hv : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) : ¬ g.IsLightlikeGeodesicComplete :=
  fun hcomp ↦ by
    have huniv := hcomp 1 (mulInvariantVectorField v 1)
      (by rw [hL]; exact isNullVec_iff _ _ |>.mp (hv.isNullVec hc))
    rw [pseudoGeodesicInterval_radialCosetGeodesic g q hnd hL 1 hv hc] at huniv
    exact inv_notMem_radialDomain hc (huniv.symm ▸ mem_univ c⁻¹)

/-- **Geodesic Incompleteness from a Radial Direction:** if `(𝔤, q)` admits a radial Euler–Arnold
vector with `c ≠ 0`, then `(G, g)` is not pseudo-geodesically complete. -/
theorem not_isPseudoGeodesicComplete_of_isRadialEulerArnold {v : GroupLieAlgebra I G} {c : ℝ}
    (hv : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) : ¬ g.IsPseudoGeodesicComplete :=
  fun hcomp ↦ not_isLightlikeGeodesicComplete_of_isRadialEulerArnold g q hnd hL hv hc
    hcomp.isLightlikeGeodesicComplete

end Maximality

end WithMetric

end RadialCosetGeodesic

end TauCeti.Manifold

/-! ### 4. Concrete `[Nontrivial]` Witnesses on the 2D Real Affine Lie Algebra -/

namespace LieAlgebra

/-- The 2-dimensional non-abelian real affine Lie algebra $\mathfrak{aff}(1, \mathbb{R})$ with
basis $e_0 = (1, 0)$, $e_1 = (0, 1)$ and $[e_0, e_1] = e_1$. -/
@[ext]
structure AffineLie2 where
  /-- Coefficient along $e_0$. -/
  fst : ℝ
  /-- Coefficient along $e_1$. -/
  snd : ℝ

namespace AffineLie2

/-- Canonical pair projection `AffineLie2 → ℝ × ℝ`. -/
def toProd (u : AffineLie2) : ℝ × ℝ := (u.fst, u.snd)

instance : Zero AffineLie2 := ⟨⟨0, 0⟩⟩

instance : Add AffineLie2 := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

instance : Neg AffineLie2 := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

instance : Sub AffineLie2 := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

instance : SMul ℝ AffineLie2 := ⟨fun c u ↦ ⟨c * u.fst, c * u.snd⟩⟩

@[simp, grind =] theorem fst_zero : (0 : AffineLie2).fst = 0 := rfl

@[simp, grind =] theorem snd_zero : (0 : AffineLie2).snd = 0 := rfl

@[simp, grind =] theorem fst_add (u v : AffineLie2) : (u + v).fst = u.fst + v.fst := rfl

@[simp, grind =] theorem snd_add (u v : AffineLie2) : (u + v).snd = u.snd + v.snd := rfl

@[simp, grind =] theorem fst_neg (u : AffineLie2) : (-u).fst = -u.fst := rfl

@[simp, grind =] theorem snd_neg (u : AffineLie2) : (-u).snd = -u.snd := rfl

@[simp, grind =] theorem fst_sub (u v : AffineLie2) : (u - v).fst = u.fst - v.fst := rfl

@[simp, grind =] theorem snd_sub (u v : AffineLie2) : (u - v).snd = u.snd - v.snd := rfl

@[simp, grind =] theorem fst_smul (c : ℝ) (u : AffineLie2) : (c • u).fst = c * u.fst := rfl

@[simp, grind =] theorem snd_smul (c : ℝ) (u : AffineLie2) : (c • u).snd = c * u.snd := rfl

instance : AddCommGroup AffineLie2 where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ AffineLie2 where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Linear isomorphism `AffineLie2 ≃ₗ[ℝ] ℝ × ℝ`. -/
def linearEquivProd : AffineLie2 ≃ₗ[ℝ] ℝ × ℝ :=
  { toFun := toProd, invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

instance : FiniteDimensional ℝ AffineLie2 := LinearEquiv.finiteDimensional linearEquivProd.symm

instance : TopologicalSpace AffineLie2 := TopologicalSpace.induced toProd inferInstance

private theorem isEmbedding_toProd : Topology.IsEmbedding toProd :=
  ⟨⟨rfl⟩, fun _ _ h ↦ AffineLie2.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

instance : T2Space AffineLie2 := isEmbedding_toProd.t2Space

instance : IsTopologicalAddGroup AffineLie2 :=
  isEmbedding_toProd.toIsInducing.isTopologicalAddGroup linearEquivProd.toAddMonoidHom

instance : ContinuousSMul ℝ AffineLie2 :=
  isEmbedding_toProd.toIsInducing.continuousSMul continuous_id fun {_ _} ↦ rfl

/-- Continuous linear equivalence `AffineLie2 ≃L[ℝ] ℝ × ℝ`. -/
def equivProdL : AffineLie2 ≃L[ℝ] ℝ × ℝ :=
  { linearEquivProd with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

/-- Basis vector $e_0 = (1, 0)$. -/
def e₀ : AffineLie2 := ⟨1, 0⟩

/-- Basis vector $e_1 = (0, 1)$. -/
def e₁ : AffineLie2 := ⟨0, 1⟩

instance : Nontrivial AffineLie2 := ⟨⟨e₀, 0, fun h ↦ one_ne_zero (congrArg fst h)⟩⟩

instance : LieRing AffineLie2 where
  bracket u v := ⟨0, u.fst * v.snd - u.snd * v.fst⟩
  add_lie _ _ _ := by ext <;> simp; ring
  lie_add _ _ _ := by ext <;> simp; ring
  lie_self _ := by ext <;> simp; ring
  leibniz_lie u v w := by
    ext; · exact (add_zero (0 : ℝ)).symm
    change u.fst * (v.fst * w.snd - v.snd * w.fst) - u.snd * 0 =
      (0 * w.snd - (u.fst * v.snd - u.snd * v.fst) * w.fst) +
        (v.fst * (u.fst * w.snd - u.snd * w.fst) - v.snd * 0); ring

instance : LieAlgebra ℝ AffineLie2 where
  lie_smul c u v := by
    ext; · exact (mul_zero c).symm
    change u.fst * (c * v.snd) - u.snd * (c * v.fst) = c * (u.fst * v.snd - u.snd * v.fst); ring

@[simp, grind =] theorem fst_lie (u v : AffineLie2) : ⁅u, v⁆.fst = 0 := rfl

@[simp, grind =] theorem snd_lie (u v : AffineLie2) :
    ⁅u, v⁆.snd = u.fst * v.snd - u.snd * v.fst := rfl

@[simp] theorem lie_e₀_e₁ : ⁅e₀, e₁⁆ = e₁ := by ext <;> simp [e₀, e₁]

end AffineLie2

/-- Lorentzian hyperbolic-plane bilinear form $q(u, w) = u_0 w_1 + u_1 w_0$ on `AffineLie2`. -/
def affineHyperbolicForm : LinearMap.BilinForm ℝ AffineLie2 :=
  LinearMap.mk₂ ℝ (fun u w ↦ u.fst * w.snd + u.snd * w.fst)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

theorem affineHyperbolicForm_def (u w : AffineLie2) :
    affineHyperbolicForm u w = u.fst * w.snd + u.snd * w.fst := rfl

@[simp, grind =] theorem affineHyperbolicForm_apply (u w : AffineLie2) :
    affineHyperbolicForm u w = u.fst * w.snd + u.snd * w.fst := rfl

/-- `affineHyperbolicForm` is symmetric. -/
theorem isSymm_affineHyperbolicForm : affineHyperbolicForm.IsSymm := ⟨fun _ _ ↦ by simp; ring⟩

/-- `affineHyperbolicForm` is nondegenerate. -/
theorem nondegenerate_affineHyperbolicForm : affineHyperbolicForm.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
  rw [LinearMap.mem_ker] at hu
  have h0 : affineHyperbolicForm u AffineLie2.e₁ = 0 := LinearMap.congr_fun hu AffineLie2.e₁
  have h1 : affineHyperbolicForm u AffineLie2.e₀ = 0 := LinearMap.congr_fun hu AffineLie2.e₀
  simp only [affineHyperbolicForm_apply, AffineLie2.e₀, AffineLie2.e₁, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1
  exact AffineLie2.ext h0 h1

/-- Explicit `adAdjoint` formula $\mathrm{ad}_u^\top v = (u_0 v_0,\; - u_1 v_0)$. -/
@[simp] theorem adAdjoint_affineHyperbolicForm (u v : AffineLie2) :
    affineHyperbolicForm.adAdjoint nondegenerate_affineHyperbolicForm u v =
      ⟨u.fst * v.fst, -u.snd * v.fst⟩ := by
  symm; rw [affineHyperbolicForm.eq_adAdjoint_iff nondegenerate_affineHyperbolicForm]; intro w
  simp only [affineHyperbolicForm_apply, AffineLie2.fst_lie, AffineLie2.snd_lie]; ring

/-- Explicit `eulerArnoldField` formula $\mathrm{ad}_u^\top u = (u_0^2,\; - u_0 u_1)$. -/
@[simp] theorem eulerArnoldField_affineHyperbolicForm (u : AffineLie2) :
    eulerArnoldField affineHyperbolicForm nondegenerate_affineHyperbolicForm u =
      ⟨u.fst ^ 2, -u.fst * u.snd⟩ := by
  rw [eulerArnoldField_def, adAdjoint_affineHyperbolicForm]; ext <;> simp [sq]; ring

/-- Positive `[Nontrivial]` witness for `IsRadialEulerArnold` with `c = 1 ≠ 0` (hence null). -/
theorem isRadialEulerArnold_affineLie2_e₀ :
    IsRadialEulerArnold affineHyperbolicForm nondegenerate_affineHyperbolicForm
      AffineLie2.e₀ 1 := by
  refine ⟨fun h ↦ one_ne_zero (congrArg AffineLie2.fst h), ?_⟩
  rw [adAdjoint_affineHyperbolicForm]; ext <;> simp [AffineLie2.e₀]

/-- Negative `[Nontrivial]` witness for `IsRadialEulerArnold`: `(1, 1)` is never radial. -/
theorem not_isRadialEulerArnold_affineLie2_one_one (c : ℝ) :
    ¬ IsRadialEulerArnold affineHyperbolicForm nondegenerate_affineHyperbolicForm ⟨1, 1⟩ c := by
  rintro ⟨_, hrad⟩; rw [adAdjoint_affineHyperbolicForm] at hrad
  have h0 := congrArg AffineLie2.fst hrad; have h1 := congrArg AffineLie2.snd hrad
  simp only [AffineLie2.fst_smul, AffineLie2.snd_smul] at h0 h1; linarith

/-- Positive `[Nontrivial]` witness for `IsEulerArnoldSolutionOn` on `radialDomain 1`. -/
theorem isEulerArnoldSolutionOn_affineLie2_radial :
    IsEulerArnoldSolutionOn affineHyperbolicForm nondegenerate_affineHyperbolicForm
      (fun t ↦ (1 - 1 * t)⁻¹ • AffineLie2.e₀) (TauCeti.Manifold.radialDomain 1) :=
  isRadialEulerArnold_affineLie2_e₀.isEulerArnoldSolutionOn_radialDomain

/-- Negative `[Nontrivial]` witness for `IsEulerArnoldSolutionOn` on `radialDomain 1`. -/
theorem not_isEulerArnoldSolutionOn_affineLie2_const_e₀ :
    ¬ IsEulerArnoldSolutionOn affineHyperbolicForm nondegenerate_affineHyperbolicForm
      (fun _ ↦ AffineLie2.e₀) (TauCeti.Manifold.radialDomain 1) := fun h ↦ by
  have h0 := ((isEulerArnoldSolutionOn_iff_of_isOpen
    (TauCeti.Manifold.isOpen_radialDomain 1)).mp h).2 0
    (TauCeti.Manifold.zero_mem_radialDomain 1)
  rw [show deriv (fun _ : ℝ ↦ AffineLie2.e₀) 0 = 0 by simp [deriv],
    adAdjoint_affineHyperbolicForm] at h0
  have hfst := congrArg AffineLie2.fst h0; simp [AffineLie2.e₀] at hfst

/-- Positive `[Nontrivial]` witness for global `IsEulerArnoldSolution` on `ℝ`. -/
theorem isEulerArnoldSolution_affineLie2_const_e₁ :
    IsEulerArnoldSolution affineHyperbolicForm nondegenerate_affineHyperbolicForm
      (fun _ ↦ AffineLie2.e₁) := by
  rw [isEulerArnoldSolution_iff]; refine ⟨differentiable_const _, fun t ↦ ?_⟩
  rw [show deriv (fun _ : ℝ ↦ AffineLie2.e₁) t = 0 by simp [deriv],
    adAdjoint_affineHyperbolicForm]; ext <;> simp [AffineLie2.e₁]

/-- Negative `[Nontrivial]` witness for global `IsEulerArnoldSolution` on `ℝ`. -/
theorem not_isEulerArnoldSolution_affineLie2_const_e₀ :
    ¬ IsEulerArnoldSolution affineHyperbolicForm nondegenerate_affineHyperbolicForm
      (fun _ ↦ AffineLie2.e₀) := fun h ↦ not_isEulerArnoldSolutionOn_affineLie2_const_e₀
  (h.mono (subset_univ _) (TauCeti.Manifold.isOpen_radialDomain 1).uniqueDiffOn)

/-- Positive `[Nontrivial]` witness for `IsDirectionPeriodicSolutionOn` (`μ = 2`). -/
theorem isDirectionPeriodicSolutionOn_affineLie2_radial :
    IsDirectionPeriodicSolutionOn affineHyperbolicForm nondegenerate_affineHyperbolicForm
      (fun t ↦ (1 - 1 * t)⁻¹ • AffineLie2.e₀) (TauCeti.Manifold.radialDomain 1) :=
  isRadialEulerArnold_affineLie2_e₀.isDirectionPeriodicSolutionOn_radialDomain one_ne_zero

/-- Non-constant hyperbolic Euler–Arnold trajectory `t ↦ ⟨(1 - t)⁻¹, 1 - t⟩` on `radialDomain 1`. -/
theorem isEulerArnoldSolutionOn_affineLie2_hyperbola :
    IsEulerArnoldSolutionOn affineHyperbolicForm nondegenerate_affineHyperbolicForm
      (fun t ↦ (⟨(1 - t)⁻¹, 1 - t⟩ : AffineLie2)) (TauCeti.Manifold.radialDomain 1) := by
  have hderiv : ∀ t ∈ TauCeti.Manifold.radialDomain 1,
      HasFDerivAt (fun s ↦ (⟨(1 - s)⁻¹, 1 - s⟩ : AffineLie2))
        (ContinuousLinearMap.toSpanSingleton ℝ (⟨((1 - t)⁻¹) ^ 2, -1⟩ : AffineLie2)) t := by
    intro t ht; have hpos : 0 < 1 - t := by simpa using ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (((1 - t)⁻¹) ^ 2) t :=
      (hlin.inv hpos.ne').congr_deriv (by field_simp [hpos.ne'])
    exact (HasFDerivAt.comp t AffineLie2.equivProdL.symm.toContinuousLinearMap.hasFDerivAt
      (hinv.hasFDerivAt.prodMk hlin.hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp <;> rfl)
  rw [isEulerArnoldSolutionOn_iff_of_isOpen (TauCeti.Manifold.isOpen_radialDomain 1)]
  refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
  have hpos : 0 < 1 - t := by simpa using ht
  have hd : deriv (fun s ↦ (⟨(1 - s)⁻¹, 1 - s⟩ : AffineLie2)) t = ⟨((1 - t)⁻¹) ^ 2, -1⟩ := by
    simpa [deriv] using congrArg (fun φ : ℝ →L[ℝ] AffineLie2 ↦ φ 1) (hderiv t ht).fderiv
  rw [hd, adAdjoint_affineHyperbolicForm]; ext
  · simp [sq]
  · dsimp only; field_simp [hpos.ne']

/-- Negative `[Nontrivial]` witness for `IsDirectionPeriodicSolutionOn`: the genuine non-constant
Euler–Arnold trajectory `t ↦ ⟨(1 - t)⁻¹, 1 - t⟩` on `radialDomain 1` never revisits any ray. -/
theorem not_isDirectionPeriodicSolutionOn_affineLie2_hyperbola :
    ¬ IsDirectionPeriodicSolutionOn affineHyperbolicForm nondegenerate_affineHyperbolicForm
      (fun t ↦ (⟨(1 - t)⁻¹, 1 - t⟩ : AffineLie2)) (TauCeti.Manifold.radialDomain 1) := by
  rintro ⟨_, t₁, ht₁, t₂, ht₂, μ, hne, hμ, _, heq⟩
  have hp₁ : 0 < 1 - t₁ := by simpa using ht₁
  have hp₂ : 0 < 1 - t₂ := by simpa using ht₂
  have h0 := congrArg AffineLie2.fst heq; have h1 := congrArg AffineLie2.snd heq
  simp only [AffineLie2.fst_smul, AffineLie2.snd_smul] at h0 h1
  have hmul : (1 - t₁)⁻¹ * (1 - t₁) = (μ * (1 - t₂)⁻¹) * (μ * (1 - t₂)) := by rw [← h0, ← h1]
  rw [inv_mul_cancel₀ hp₁.ne', show (μ * (1 - t₂)⁻¹) * (μ * (1 - t₂)) = μ ^ 2 by
    field_simp [hp₂.ne']] at hmul
  have hμ1 : μ = 1 := by nlinarith
  rw [hμ1, one_mul] at h1; exact hne (by linarith)

end LieAlgebra
