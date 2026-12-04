module

public import PaperLib.Optimization.MonotoneOperator.PolyhedralMultifunction
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Convex Piecewise Linear-Quadratic Functions, Subdifferential Polyhedrality, and Calmness

Foundational theory for continuous convex piecewise linear-quadratic (CPLQ) functions on
finite-dimensional real inner product spaces:

1. **Convex quadratic pieces (`PaperLib.Optimization.QuadraticPiece`)**: polyhedral cell, symmetric
   positive semidefinite Hessian operator, linear slope, constant term, value/gradient evaluation,
   exact second-order Taylor identity `eval_sub_eq_add_inner_grad`, convexity, and pullback along a
   continuous linear operator (`QuadraticPiece.preimage`).
2. **Convex piecewise linear-quadratic functions (`PaperLib.Optimization.IsConvexPwlQuadratic`)**:
   global convexity coupled with a finite polyhedral cover of quadratic pieces, continuity, closure
   under continuous linear precomposition, and the exact active-piece intersection formula
   `mem_erealSubdifferential_iff_forall_mem_polyhedron` for the convex subdifferential.
3. **Coordinate projections and linear images of convex polyhedra**: Fourier–Motzkin /
   Minkowski–Weyl transfer (`PaperLib.Optimization.isConvexPolyhedron_fst_image`) and continuous
   linear or affine images (`PaperLib.Optimization.isConvexPolyhedron_image_continuousLinearMap`,
   `PaperLib.Optimization.isConvexPolyhedron_image_continuousAffineMap`).
4. **Subdifferential polyhedrality and isolated calmness**: graph polyhedrality of the convex
   subdifferential of any CPLQ function
   (`PaperLib.MonotoneOperator.isPolyhedralMultifunction_subdifferential_of_isConvexPwlQuadratic`)
   and local linear metric subregularity (isolated calmness) of linearly constrained convex
   optimization problems under unique solution attainment
   (`PaperLib.Optimization.exists_isolatedCalmness_of_isPolyhedralMultifunction`,
   `PaperLib.Optimization.exists_isolatedCalmness_of_isConvexPwlQuadratic`,
   `PaperLib.Optimization.exists_isolatedCalmness_of_isConvexPwlQuadratic_comp`).
5. **Domain-authentic examples on `ℝ`**: `abs` as a two-piece CPLQ function with subdifferential
   `[-1, 1]` at `0`, contrasted against `-|x|` which fails global convexity.

## Main definitions

- `PaperLib.Optimization.QuadraticPiece`, `PaperLib.Optimization.QuadraticPiece.eval`,
  `PaperLib.Optimization.QuadraticPiece.grad`, `PaperLib.Optimization.QuadraticPiece.preimage`.
- `PaperLib.Optimization.IsConvexPwlQuadratic`.
- `PaperLib.Optimization.absPiecePos`, `PaperLib.Optimization.absPieceNeg`.

## Main results

- `PaperLib.Optimization.QuadraticPiece.eval_def`,
  `PaperLib.Optimization.QuadraticPiece.eval_apply`,
  `PaperLib.Optimization.QuadraticPiece.continuous_eval`,
  `PaperLib.Optimization.QuadraticPiece.grad_def`,
  `PaperLib.Optimization.QuadraticPiece.grad_apply`,
  `PaperLib.Optimization.QuadraticPiece.eval_sub_eq_add_inner_grad`,
  `PaperLib.Optimization.QuadraticPiece.convexOn_eval`,
  `PaperLib.Optimization.QuadraticPiece.preimage_polyhedron`,
  `PaperLib.Optimization.QuadraticPiece.preimage_eval`,
  `PaperLib.Optimization.QuadraticPiece.preimage_grad`.
- `PaperLib.Optimization.isConvexPwlQuadratic_def`,
  `PaperLib.Optimization.IsConvexPwlQuadratic.convexOn`,
  `PaperLib.Optimization.IsConvexPwlQuadratic.continuous`,
  `PaperLib.Optimization.IsConvexPwlQuadratic.comp_continuousLinearMap`,
  `PaperLib.Optimization.mem_erealSubdifferential_iff_forall_mem_polyhedron`.
- `PaperLib.Optimization.isConvexPolyhedron_fst_image`,
  `PaperLib.Optimization.isConvexPolyhedron_fst_image_prodLp`,
  `PaperLib.Optimization.isConvexPolyhedron_image_continuousLinearMap`,
  `PaperLib.Optimization.isConvexPolyhedron_image_continuousAffineMap`.
- `PaperLib.MonotoneOperator.isPolyhedralMultifunction_subdifferential_of_isConvexPwlQuadratic`,
  `PaperLib.MonotoneOperator.isPolyhedralMultifunction_erealSubdifferential_of_isConvexPwlQuadratic`
- `PaperLib.Optimization.exists_isolatedCalmness_of_isPolyhedralMultifunction`,
  `PaperLib.Optimization.exists_isolatedCalmness_of_isConvexPwlQuadratic`,
  `PaperLib.Optimization.exists_isolatedCalmness_of_isConvexPwlQuadratic_comp`.
- `PaperLib.Optimization.isConvexPwlQuadratic_abs`,
  `PaperLib.Optimization.erealSubdifferential_abs_zero`,
  `PaperLib.Optimization.not_isConvexPwlQuadratic_neg_abs`.

## References

- S. M. Robinson, *Some continuity properties of polyhedral multifunctions*, Mathematical
  Programming at Oberwolfach, Springer, 1981, DOI: 10.1007/bfb0120929.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, DOI: 10.1007/978-3-642-02431-3.
- A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings*, 2nd ed.,
  Springer, 2014, DOI: 10.1007/978-1-4939-1037-3.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### Convex Quadratic Pieces -/

section QuadraticPiece

/-- A convex quadratic piece on a real inner product space $E$, consisting of a closed convex
polyhedron $P$, a symmetric positive semidefinite continuous linear operator $A : E \to E$, a
linear slope $b \in E$, and a scalar offset $c \in \mathbb{R}$. -/
@[ext]
structure QuadraticPiece (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Polyhedral domain cell of the quadratic piece. -/
  polyhedron : Set E
  /-- Symmetric positive semidefinite Hessian operator. -/
  hessian : E →L[ℝ] E
  /-- Linear slope vector. -/
  linear : E
  /-- Constant scalar term. -/
  const : ℝ
  /-- The domain cell is a convex polyhedron. -/
  isConvexPolyhedron_polyhedron : TauCeti.IsConvexPolyhedron polyhedron
  /-- Symmetry of the Hessian operator. -/
  isSymmetric_hessian : hessian.IsSymmetric
  /-- Positive semidefiniteness of the Hessian operator. -/
  nonneg_inner_hessian : ∀ x : E, 0 ≤ ⟪hessian x, x⟫_ℝ

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic value $q(x) = \frac{1}{2}\langle A x, x\rangle + \langle b, x\rangle + c$ of a
`QuadraticPiece`. -/
noncomputable def QuadraticPiece.eval (q : QuadraticPiece E) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪q.hessian x, x⟫_ℝ + ⟪q.linear, x⟫_ℝ + q.const

/-- Definitional unfolding of `PaperLib.Optimization.QuadraticPiece.eval`. -/
theorem QuadraticPiece.eval_def (q : QuadraticPiece E) (x : E) :
    q.eval x = (1 / 2 : ℝ) * ⟪q.hessian x, x⟫_ℝ + ⟪q.linear, x⟫_ℝ + q.const := by rfl

/-- Evaluation formula for `PaperLib.Optimization.QuadraticPiece.eval`. -/
@[simp, grind =]
theorem QuadraticPiece.eval_apply (q : QuadraticPiece E) (x : E) :
    q.eval x = (1 / 2 : ℝ) * ⟪q.hessian x, x⟫_ℝ + ⟪q.linear, x⟫_ℝ + q.const := by rfl

/-- Every `QuadraticPiece.eval` is continuous on `E`. -/
@[continuity]
theorem QuadraticPiece.continuous_eval (q : QuadraticPiece E) : Continuous q.eval :=
  ((continuous_const.mul (q.hessian.continuous.inner continuous_id)).add
    (continuous_const.inner continuous_id)).add continuous_const

/-- Gradient $\nabla q(x) = A x + b$ of a `QuadraticPiece`. -/
def QuadraticPiece.grad (q : QuadraticPiece E) (x : E) : E :=
  q.hessian x + q.linear

/-- Definitional unfolding of `PaperLib.Optimization.QuadraticPiece.grad`. -/
theorem QuadraticPiece.grad_def (q : QuadraticPiece E) (x : E) :
    q.grad x = q.hessian x + q.linear := by rfl

/-- Evaluation formula for `PaperLib.Optimization.QuadraticPiece.grad`. -/
@[simp, grind =]
theorem QuadraticPiece.grad_apply (q : QuadraticPiece E) (x : E) :
    q.grad x = q.hessian x + q.linear := by rfl

/-- Exact second-order Taylor remainder identity for a symmetric quadratic piece:
$q(y) - (q(x) + \langle \nabla q(x), y - x\rangle) = \frac{1}{2}\langle A(y - x), y - x\rangle$. -/
theorem QuadraticPiece.eval_sub_eq_add_inner_grad (q : QuadraticPiece E) (x y : E) :
    q.eval y - (q.eval x + ⟪q.grad x, y - x⟫_ℝ) =
      (1 / 2 : ℝ) * ⟪q.hessian (y - x), y - x⟫_ℝ := by
  have hsym : ⟪q.hessian y, x⟫_ℝ = ⟪q.hessian x, y⟫_ℝ := by
    rw [q.isSymmetric_hessian.apply_clm y x, real_inner_comm]
  have hquad : ⟪q.hessian (y - x), y - x⟫_ℝ =
      ⟪q.hessian y, y⟫_ℝ - 2 * ⟪q.hessian x, y⟫_ℝ + ⟪q.hessian x, x⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
    ring
  have hlin : ⟪q.grad x, y - x⟫_ℝ =
      ⟪q.hessian x, y⟫_ℝ - ⟪q.hessian x, x⟫_ℝ + ⟪q.linear, y⟫_ℝ - ⟪q.linear, x⟫_ℝ := by
    rw [QuadraticPiece.grad_apply, inner_add_left, inner_sub_right, inner_sub_right]
    ring
  rw [QuadraticPiece.eval_apply, QuadraticPiece.eval_apply, hquad, hlin]
  ring

/-- Global convexity of `q.eval` on `Set.univ` from positive semidefiniteness of `q.hessian`. -/
theorem QuadraticPiece.convexOn_eval (q : QuadraticPiece E) : ConvexOn ℝ Set.univ q.eval := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hx : q.eval z + ⟪q.grad z, x - z⟫_ℝ ≤ q.eval x := by
    linarith [q.eval_sub_eq_add_inner_grad z x, q.nonneg_inner_hessian (x - z)]
  have hy : q.eval z + ⟪q.grad z, y - z⟫_ℝ ≤ q.eval y := by
    linarith [q.eval_sub_eq_add_inner_grad z y, q.nonneg_inner_hessian (y - z)]
  have hcombo : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by
          rw [smul_sub, smul_sub, add_smul]
          abel
      _ = z - (1 : ℝ) • z := by rw [hab]
      _ = 0 := by simp
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hinner : a * ⟪q.grad z, x - z⟫_ℝ + b * ⟪q.grad z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcombo,
      inner_zero_right]
  have hval : a * (q.eval z + ⟪q.grad z, x - z⟫_ℝ) + b * (q.eval z + ⟪q.grad z, y - z⟫_ℝ) =
      q.eval z := by
    linear_combination (q.eval z) * hab + hinner
  simpa only [smul_eq_mul] using hval.symm.trans_le hcomb

/-- Pullback of a `QuadraticPiece` on `E` along a continuous linear map `K : X →L[ℝ] E`. -/
noncomputable def QuadraticPiece.preimage [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [CompleteSpace E] (q : QuadraticPiece E) (K : X →L[ℝ] E) :
    QuadraticPiece X where
  polyhedron := K ⁻¹' q.polyhedron
  hessian := K.adjoint.comp (q.hessian.comp K)
  linear := K.adjoint q.linear
  const := q.const
  isConvexPolyhedron_polyhedron := by
    exact q.isConvexPolyhedron_polyhedron.preimage K.toContinuousAffineMap
  isSymmetric_hessian := by
    intro x y
    change ⟪K.adjoint (q.hessian (K x)), y⟫_ℝ = ⟪x, K.adjoint (q.hessian (K y))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, q.isSymmetric_hessian.apply_clm (K x) (K y),
      ← ContinuousLinearMap.adjoint_inner_right]
  nonneg_inner_hessian := by
    intro x
    change 0 ≤ ⟪K.adjoint (q.hessian (K x)), x⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact q.nonneg_inner_hessian (K x)

/-- The polyhedron of `q.preimage K` is the preimage `K ⁻¹' q.polyhedron`. -/
@[simp]
theorem QuadraticPiece.preimage_polyhedron [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [CompleteSpace E] (q : QuadraticPiece E) (K : X →L[ℝ] E) :
    (q.preimage K).polyhedron = K ⁻¹' q.polyhedron := by rfl

/-- Evaluation of `q.preimage K` at `x` agrees with `q.eval (K x)`. -/
theorem QuadraticPiece.preimage_eval [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [CompleteSpace E] (q : QuadraticPiece E) (K : X →L[ℝ] E) (x : X) :
    (q.preimage K).eval x = q.eval (K x) := by
  change (1 / 2 : ℝ) * ⟪K.adjoint (q.hessian (K x)), x⟫_ℝ + ⟪K.adjoint q.linear, x⟫_ℝ + q.const =
    (1 / 2 : ℝ) * ⟪q.hessian (K x), K x⟫_ℝ + ⟪q.linear, K x⟫_ℝ + q.const
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- Gradient of `q.preimage K` at `x` equals `K.adjoint (q.grad (K x))`. -/
theorem QuadraticPiece.preimage_grad [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [CompleteSpace E] (q : QuadraticPiece E) (K : X →L[ℝ] E) (x : X) :
    (q.preimage K).grad x = K.adjoint (q.grad (K x)) := by
  change K.adjoint (q.hessian (K x)) + K.adjoint q.linear =
    K.adjoint (q.hessian (K x) + q.linear)
  rw [← map_add]

end QuadraticPiece

/-! ### Convex Piecewise Linear-Quadratic Functions and Subdifferential Intersection -/

section ConvexPwlQuadratic

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real-valued function $R : E \to \mathbb{R}$ is *convex piecewise linear-quadratic* (CPLQ) if
it is convex on $E$ and there exists a finite cover of $E$ by convex quadratic pieces on each of
which $R$ agrees with the piece's quadratic form. -/
def IsConvexPwlQuadratic (R : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ R ∧
    ∃ (n : ℕ) (pieces : Fin n → QuadraticPiece E),
      (∀ x : E, ∃ i, x ∈ (pieces i).polyhedron) ∧
        ∀ (i : Fin n) (x : E), x ∈ (pieces i).polyhedron → R x = (pieces i).eval x

/-- Definitional unfolding of `PaperLib.Optimization.IsConvexPwlQuadratic`. -/
theorem isConvexPwlQuadratic_def (R : E → ℝ) :
    IsConvexPwlQuadratic R =
      (ConvexOn ℝ Set.univ R ∧
        ∃ (n : ℕ) (pieces : Fin n → QuadraticPiece E),
          (∀ x : E, ∃ i, x ∈ (pieces i).polyhedron) ∧
            ∀ (i : Fin n) (x : E), x ∈ (pieces i).polyhedron → R x = (pieces i).eval x) := by
  rfl

/-- Convexity projection from `PaperLib.Optimization.IsConvexPwlQuadratic`. -/
theorem IsConvexPwlQuadratic.convexOn {R : E → ℝ} (hR : IsConvexPwlQuadratic R) :
    ConvexOn ℝ Set.univ R :=
  hR.1

/-- Every `IsConvexPwlQuadratic` function on a real inner product space is continuous, by pasting
across the finitely many closed polyhedral cells covering `E`. -/
theorem IsConvexPwlQuadratic.continuous {R : E → ℝ} (hR : IsConvexPwlQuadratic R) :
    Continuous R := by
  obtain ⟨_, n, pieces, hcov, heq⟩ := hR
  rw [continuous_iff_continuousAt]
  intro x
  have huniv : (Set.univ : Set E) = ⋃ i : Fin n, (pieces i).polyhedron := by
    ext z
    simp [hcov z]
  have hnhds : 𝓝 x = ⨆ i : Fin n, 𝓝[(pieces i).polyhedron] x := by
    rw [← nhdsWithin_univ, huniv, nhdsWithin_iUnion]
  rw [ContinuousAt, hnhds, Filter.tendsto_iSup]
  intro i
  by_cases hxi : x ∈ (pieces i).polyhedron
  · have hcont : ContinuousWithinAt R (pieces i).polyhedron x :=
      (pieces i).continuous_eval.continuousAt.continuousWithinAt.congr
        (fun z hz ↦ heq i z hz) (heq i x hxi)
    exact hcont
  · have hnotcl : x ∉ closure (pieces i).polyhedron := by
      rwa [(pieces i).isConvexPolyhedron_polyhedron.isClosed.closure_eq]
    rw [mem_closure_iff_nhdsWithin_neBot, Filter.not_neBot] at hnotcl
    rw [hnotcl]
    exact Filter.tendsto_bot

/-- Precomposing a `IsConvexPwlQuadratic` function with a continuous linear operator preserves
`IsConvexPwlQuadratic`. -/
theorem IsConvexPwlQuadratic.comp_continuousLinearMap
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace E]
    {R : E → ℝ} (hR : IsConvexPwlQuadratic R) (K : X →L[ℝ] E) :
    IsConvexPwlQuadratic (fun x ↦ R (K x)) := by
  obtain ⟨hconv, n, pieces, hcov, heq⟩ := hR
  refine ⟨hconv.comp_linearMap K.toLinearMap, n, fun i ↦ (pieces i).preimage K,
    fun x ↦ (hcov (K x)).imp fun _ hi ↦ hi, fun i x hx ↦ ?_⟩
  rw [QuadraticPiece.preimage_eval]
  exact heq i (K x) hx

/-- **Active-piece intersection formula for CPLQ subdifferentials**: if $R : E \to \mathbb{R}$ is
convex and agrees on a finite polyhedral cover $(P_i, q_i)_{i=1}^n$ with the quadratic forms $q_i$,
then for all $x, v \in E$, $v \in \partial R(x)$ if and only if
$v - \nabla q_i(x) \in N_{P_i}(x)$ for every $i$ with $x \in P_i$. -/
theorem mem_erealSubdifferential_iff_forall_mem_polyhedron
    {R : E → ℝ} (hR : ConvexOn ℝ Set.univ R) {n : ℕ} (pieces : Fin n → QuadraticPiece E)
    (hcov : ∀ x : E, ∃ i, x ∈ (pieces i).polyhedron)
    (heq : ∀ (i : Fin n) (x : E), x ∈ (pieces i).polyhedron → R x = (pieces i).eval x)
    {x v : E} :
    v ∈ erealSubdifferential (fun z ↦ (R z : EReal)) x ↔
      ∀ i : Fin n, x ∈ (pieces i).polyhedron →
        v - (pieces i).grad x ∈ normalCone (pieces i).polyhedron x := by
  simp only [mem_erealSubdifferential_iff, ne_eq, EReal.coe_ne_bot, not_false_eq_true,
    EReal.coe_ne_top, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff, mem_normalCone_iff]
  constructor
  · intro hv i hx
    refine ⟨hx, fun y hy ↦ ?_⟩
    set C : ℝ := (1 / 2 : ℝ) * ⟪(pieces i).hessian (y - x), y - x⟫_ℝ
    have hC : 0 ≤ C := mul_nonneg (by norm_num) ((pieces i).nonneg_inner_hessian (y - x))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set t : ℝ := min 1 (ε / (C + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
    have ht_le : t ≤ 1 := min_le_left 1 _
    set xt : E := (1 - t) • x + t • y
    have hxt_mem : xt ∈ (pieces i).polyhedron :=
      (pieces i).isConvexPolyhedron_polyhedron.convex hx hy (sub_nonneg.mpr ht_le) ht_pos.le
        (sub_add_cancel 1 t)
    have hxt_sub : xt - x = t • (y - x) := by
      dsimp only [xt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hsub := hv xt
    rw [heq i x hx, heq i xt hxt_mem, hxt_sub, real_inner_smul_right] at hsub
    have htay := (pieces i).eval_sub_eq_add_inner_grad x xt
    rw [hxt_sub, map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right] at htay
    have hmul : t * ⟪v - (pieces i).grad x, y - x⟫_ℝ ≤ t * (t * C) := by
      rw [inner_sub_left, mul_sub]
      dsimp only [C]
      linarith
    have hdiv : ⟪v - (pieces i).grad x, y - x⟫_ℝ ≤ t * C :=
      (mul_le_mul_iff_right₀ ht_pos).mp (by linarith)
    have htC : t * C ≤ ε := by
      calc t * C ≤ (ε / (C + 1)) * C :=
            mul_le_mul_of_nonneg_right (min_le_right 1 _) hC
        _ ≤ (ε / (C + 1)) * (C + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)
    exact hdiv.trans htC
  · intro hnorm y
    let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let z : ℕ → E := fun k ↦ (1 - s k) • x + s k • y
    have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ inv_pos.mpr (by positivity)
    have hs_le : ∀ k : ℕ, s k ≤ 1 := fun k ↦
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    choose idx hidx using fun k : ℕ ↦ hcov (z k)
    obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber idx
    obtain ⟨k₁, hk₁⟩ := hinf.nonempty
    have hz₁_mem : z k₁ ∈ (pieces i₀).polyhedron := hk₁ ▸ hidx k₁
    have hx_mem : x ∈ (pieces i₀).polyhedron := by
      rw [← (pieces i₀).isConvexPolyhedron_polyhedron.isClosed.closure_eq,
        Metric.mem_closure_iff]
      intro ε hε
      have hz_lim : Tendsto z atTop (𝓝 x) := by
        have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hs_lim : Tendsto s atTop (𝓝 0) := by
          simpa [s, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hz0 : (1 - (0 : ℝ)) • x + (0 : ℝ) • y = x := by simp
        exact hz0 ▸ (hcont.tendsto 0).comp hs_lim
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_lim ε hε
      obtain ⟨k, hk_mem, hk_ge⟩ :=
        not_bddAbove_iff.mp (Set.infinite_coe_iff.mp hinf).not_bddAbove N
      have hzk_mem : z k ∈ (pieces i₀).polyhedron :=
        (show idx k = i₀ from hk_mem) ▸ hidx k
      exact ⟨z k, hzk_mem, by simpa [dist_comm] using hN k hk_ge.le⟩
    set s₁ : ℝ := s k₁
    have hs₁_pos : 0 < s₁ := hs_pos k₁
    have hs₁_le : s₁ ≤ 1 := hs_le k₁
    have hz₁_sub : z k₁ - x = s₁ • (y - x) := by
      dsimp only [z, s₁]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hni : ⟪v - (pieces i₀).grad x, z k₁ - x⟫_ℝ ≤ 0 :=
      (hnorm i₀ hx_mem).2 (z k₁) hz₁_mem
    have htay := (pieces i₀).eval_sub_eq_add_inner_grad x (z k₁)
    have hhess : 0 ≤ (1 / 2 : ℝ) * ⟪(pieces i₀).hessian (z k₁ - x), z k₁ - x⟫_ℝ :=
      mul_nonneg (by norm_num) ((pieces i₀).nonneg_inner_hessian (z k₁ - x))
    rw [← heq i₀ x hx_mem, ← heq i₀ (z k₁) hz₁_mem, hz₁_sub] at htay
    rw [hz₁_sub] at hhess
    have hsec : R x + s₁ * ⟪v, y - x⟫_ℝ ≤ R (z k₁) := by
      have h1 : ⟪v, z k₁ - x⟫_ℝ ≤ ⟪(pieces i₀).grad x, z k₁ - x⟫_ℝ := by
        rw [inner_sub_left] at hni
        linarith
      rw [hz₁_sub] at h1
      nth_rw 1 [real_inner_smul_right] at h1
      linarith
    have hcvx : R (z k₁) ≤ (1 - s₁) * R x + s₁ * R y := by
      simpa [z, s₁, smul_eq_mul] using
        hR.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr hs₁_le) hs₁_pos.le
          (sub_add_cancel 1 s₁)
    have hmul : s₁ * (R x + ⟪v, y - x⟫_ℝ) ≤ s₁ * R y := by linarith
    exact (mul_le_mul_iff_right₀ hs₁_pos).mp hmul

end ConvexPwlQuadratic

end PaperLib.Optimization

/-! ### Coordinate Projections and Linear Images of Convex Polyhedra -/

namespace PaperLib.Optimization

section PolyhedronProjection

open TauCeti

/-- **Coordinate projection of a convex polyhedron**: in finite-dimensional real inner product
spaces `E` and `F`, the first-coordinate projection `{x : E | ∃ y : F, (x, y) ∈ P}` of any convex
polyhedron `P : Set (E × F)` is a convex polyhedron. -/
theorem isConvexPolyhedron_fst_image {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set (E × F)} (hP : IsConvexPolyhedron P) :
    IsConvexPolyhedron {x : E | ∃ y : F, (x, y) ∈ P} := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  have hP₂ : IsConvexPolyhedron (e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P) :=
    hP.preimage e.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨m, a, b, hP₂_eq⟩ := isConvexPolyhedron_iff_exists_inner_le.mp hP₂
  let a₁ : Fin m → E := fun i ↦ (a i).ofLp.1
  let a₂ : Fin m → F := fun i ↦ (a i).ofLp.2
  let bE := stdOrthonormalBasis ℝ E
  let bF := stdOrthonormalBasis ℝ F
  let ιx := Fin (Module.finrank ℝ E)
  let ιz := Fin (Module.finrank ℝ F)
  let G : Matrix (Fin m) ιz ℝ := Matrix.of fun i k ↦ (bF.repr (a₂ i)).ofLp k
  let W : Fin m → ℝ := b
  let S : Matrix (Fin m) ιx ℝ := Matrix.of fun i j ↦ -(bE.repr (a₁ i)).ofLp j
  let toCoordE : E →L[ℝ] (ιx → ℝ) :=
    ContinuousLinearMap.pi fun j : ιx ↦
      (EuclideanSpace.proj j).comp bE.repr.toLinearIsometry.toContinuousLinearMap
  have hinnerE (u v : E) : ⟪u, v⟫_ℝ = (bE.repr u).ofLp ⬝ᵥ (bE.repr v).ofLp := by
    rw [← bE.repr.inner_map_map u v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  have hinnerF (u v : F) : ⟪u, v⟫_ℝ = (bF.repr u).ofLp ⬝ᵥ (bF.repr v).ofLp := by
    rw [← bF.repr.inner_map_map u v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  have hmemP (x : E) (y : F) :
      (x, y) ∈ P ↔ ∀ i : Fin m, ⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ ≤ b i := by
    have h1 : (x, y) ∈ P ↔
        WithLp.toLp 2 (x, y) ∈ e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P :=
      Iff.rfl
    rw [h1, hP₂_eq]
    simp only [Set.mem_ofPred_eq, WithLp.prod_inner_apply, a₁, a₂]
  have hset : {x : E | ∃ y : F, (x, y) ∈ P} =
      toCoordE.toContinuousAffineMap ⁻¹' PaperLib.Optimization.mpqpFeasibleParams G W S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ContinuousLinearMap.coe_toContinuousAffineMap,
      PaperLib.Optimization.mem_mpqpFeasibleParams_iff,
      PaperLib.Optimization.isMPQPFeasible_iff, hmemP]
    have hS (i : Fin m) : Matrix.mulVec S (toCoordE x) i = -⟪a₁ i, x⟫_ℝ := by
      rw [hinnerE (a₁ i) x, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [S, toCoordE]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(bF.repr y).ofLp, fun i ↦ ?_⟩
      have hG : Matrix.mulVec G (bF.repr y).ofLp i = ⟪a₂ i, y⟫_ℝ := by
        rw [hinnerF (a₂ i) y, Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [G]
      change Matrix.mulVec G (bF.repr y).ofLp i ≤ W i + Matrix.mulVec S (toCoordE x) i
      rw [hG, hS i]
      linarith [hy i]
    · rintro ⟨z, hz⟩
      refine ⟨bF.repr.symm (WithLp.toLp 2 z), fun i ↦ ?_⟩
      have hG : Matrix.mulVec G z i = ⟪a₂ i, bF.repr.symm (WithLp.toLp 2 z)⟫_ℝ := by
        rw [hinnerF (a₂ i) (bF.repr.symm (WithLp.toLp 2 z)), bF.repr.apply_symm_apply,
          Matrix.mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [G]
      have hzi : Matrix.mulVec G z i ≤ W i + Matrix.mulVec S (toCoordE x) i := hz i
      rw [hG, hS i] at hzi
      linarith
  rw [hset]
  exact (PaperLib.Optimization.isConvexPolyhedron_mpqpFeasibleParams G W S).preimage
    toCoordE.toContinuousAffineMap

/-- First-coordinate projection of a convex polyhedron in `WithLp 2 (E × F)`. -/
theorem isConvexPolyhedron_fst_image_prodLp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set (WithLp 2 (E × F))} (hP : IsConvexPolyhedron P) :
    IsConvexPolyhedron {x : E | ∃ y : F, WithLp.toLp 2 (x, y) ∈ P} := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  have hP' : IsConvexPolyhedron (e.symm.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P) :=
    hP.preimage e.symm.toContinuousLinearMap.toContinuousAffineMap
  simpa [e] using isConvexPolyhedron_fst_image hP'

/-- **Continuous linear image of a convex polyhedron**: if `P : Set F` is a convex polyhedron and
`L : F →L[ℝ] E` is continuous linear between finite-dimensional real inner product spaces, then
`L '' P` is a convex polyhedron. -/
theorem isConvexPolyhedron_image_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set F} (hP : IsConvexPolyhedron P) (L : F →L[ℝ] E) :
    IsConvexPolyhedron (L '' P) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  let πE : WithLp 2 (E × F) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E F).comp e.toContinuousLinearMap
  let πF : WithLp 2 (E × F) →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ E F).comp e.toContinuousLinearMap
  let Q : Set (WithLp 2 (E × F)) :=
    {p ∈ πF.toContinuousAffineMap ⁻¹' P | (πE - L.comp πF) p = 0}
  have hQ : IsConvexPolyhedron Q :=
    isConvexPolyhedron_inter_affine
      (hP.preimage πF.toContinuousAffineMap) (πE - L.comp πF) (0 : E)
  have himg : L '' P = {x : E | ∃ y : F, WithLp.toLp 2 (x, y) ∈ Q} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Q, Set.mem_preimage,
      ContinuousLinearMap.coe_toContinuousAffineMap, sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, πE, πF, e,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_eq_zero]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx.symm⟩, fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, hxy.symm⟩⟩
  rw [himg]
  exact isConvexPolyhedron_fst_image_prodLp hQ

/-- **Continuous affine image of a convex polyhedron**: if `P : Set F` is a convex polyhedron and
`A : F →ᴬ[ℝ] E` is continuous affine between finite-dimensional real inner product spaces, then
`A '' P` is a convex polyhedron. -/
theorem isConvexPolyhedron_image_continuousAffineMap {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set F} (hP : IsConvexPolyhedron P) (A : F →ᴬ[ℝ] E) :
    IsConvexPolyhedron (A '' P) := by
  have hA (y : F) : A y = A.contLinear y + A 0 := by
    have h := A.contLinear_apply_vsub y 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    exact eq_add_of_sub_eq h.symm
  have himg : A '' P =
      (ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E (A 0)) ⁻¹'
        (A.contLinear '' P) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, ContinuousAffineMap.coe_sub,
      ContinuousAffineMap.coe_id, ContinuousAffineMap.coe_const, Pi.sub_apply, id_eq,
      Function.const_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx, hA y, add_sub_cancel_right]⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [hA y, hyx, sub_add_cancel]⟩⟩
  rw [himg]
  exact (isConvexPolyhedron_image_continuousLinearMap hP A.contLinear).preimage _

end PolyhedronProjection

end PaperLib.Optimization

/-! ### Polyhedrality of CPLQ Subdifferentials and Isolated Calmness -/

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

section PolyhedralSubdifferential

private lemma isFiniteUnion_polyhedra_inter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {A B : Set E}
    (hA : ∃ s : Finset (Set E), (∀ P ∈ s, TauCeti.IsConvexPolyhedron P) ∧ A = ⋃ P ∈ s, P)
    (hB : ∃ t : Finset (Set E), (∀ Q ∈ t, TauCeti.IsConvexPolyhedron Q) ∧ B = ⋃ Q ∈ t, Q) :
    ∃ u : Finset (Set E), (∀ R ∈ u, TauCeti.IsConvexPolyhedron R) ∧ A ∩ B = ⋃ R ∈ u, R := by
  classical
  obtain ⟨s, hs, rfl⟩ := hA
  obtain ⟨t, ht, rfl⟩ := hB
  refine ⟨(s ×ˢ t).image (fun p ↦ p.1 ∩ p.2), fun R hR ↦ ?_, ?_⟩
  · obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := Finset.mem_image.mp hR
    rw [Finset.mem_product] at hPQ
    exact (hs P hPQ.1).inter (ht Q hPQ.2)
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨⟨P, hP, hxP⟩, ⟨Q, hQ, hxQ⟩⟩ ↦ ⟨P ∩ Q, ⟨P, Q, ⟨hP, hQ⟩, rfl⟩, hxP, hxQ⟩,
      fun ⟨_, ⟨P, Q, ⟨hP, hQ⟩, heq⟩, hx⟩ ↦ by
        rw [← heq] at hx
        exact ⟨⟨P, hP, hx.1⟩, ⟨Q, hQ, hx.2⟩⟩⟩

private lemma isFiniteUnion_polyhedra_biInter {ι E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] (S : Finset ι) (G : ι → Set E)
    (hG : ∀ i, ∃ s : Finset (Set E),
      (∀ P ∈ s, TauCeti.IsConvexPolyhedron P) ∧ G i = ⋃ P ∈ s, P) :
    ∃ u : Finset (Set E), (∀ Q ∈ u, TauCeti.IsConvexPolyhedron Q) ∧
      (⋂ i ∈ S, G i) = ⋃ Q ∈ u, Q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{Set.univ}, fun Q hQ ↦ ?_, by simp⟩
    rw [Finset.mem_singleton.mp hQ]
    exact TauCeti.isConvexPolyhedron_univ
  | insert i S _ ih =>
    have heq : (⋂ j ∈ insert i S, G j) = G i ∩ ⋂ j ∈ S, G j := by
      ext x
      simp [Finset.mem_insert]
    rw [heq]
    exact isFiniteUnion_polyhedra_inter (hG i) ih

/-- **Polyhedrality of CPLQ subdifferentials**: on a finite-dimensional real inner product space
`E`, the convex subdifferential of any `PaperLib.Optimization.IsConvexPwlQuadratic` function
`R : E → ℝ` is a polyhedral multifunction. -/
theorem isPolyhedralMultifunction_subdifferential_of_isConvexPwlQuadratic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → ℝ} (hR : Optimization.IsConvexPwlQuadratic R) :
    IsPolyhedralMultifunction
      (fun x ↦ TauCeti.subdifferential (innerₗ E) (fun z ↦ (R z : EReal)) x) := by
  classical
  have hR_cont : Continuous R := hR.continuous
  obtain ⟨hR_conv, n, pieces, hcov, heq⟩ := hR
  let F : E → Set E := fun x ↦ TauCeti.subdifferential (innerₗ E) (fun z ↦ (R z : EReal)) x
  have hclosed_graph : IsClosed (graph F) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu_mem hu_lim
    change p.2 ∈ _root_.Optimization.erealSubdifferential (fun z ↦ (R z : EReal)) p.1
    rw [_root_.Optimization.mem_erealSubdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hle : ∀ k : ℕ, R (u k).1 + ⟪(u k).2, y - (u k).1⟫_ℝ ≤ R y := fun k ↦ by
      have hk := hu_mem k
      change (u k).2 ∈ _root_.Optimization.erealSubdifferential (fun z ↦ (R z : EReal)) (u k).1
        at hk
      rw [_root_.Optimization.mem_erealSubdifferential_iff] at hk
      have hky := hk.2.2 y
      rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hky
    have htend : Tendsto (fun k : ℕ ↦ R (u k).1 + ⟪(u k).2, y - (u k).1⟫_ℝ) atTop
        (𝓝 (R p.1 + ⟪p.2, y - p.1⟫_ℝ)) :=
      (hR_cont.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hu_lim)).add
        ((continuous_snd.continuousAt.tendsto.comp hu_lim).inner
          (tendsto_const_nhds.sub (continuous_fst.continuousAt.tendsto.comp hu_lim)))
    exact le_of_tendsto htend (Eventually.of_forall hle)
  have hg_exists : ∀ i : Fin n, ∃ (m : ℕ) (g : Fin m → (E →ᴬ[ℝ] ℝ)),
      (pieces i).polyhedron = {x : E | ∀ j, g j x ≤ 0} := fun i ↦
    TauCeti.isConvexPolyhedron_iff.mp (pieces i).isConvexPolyhedron_polyhedron
  choose m g hg_eq using hg_exists
  let G (i : Fin n) : Set (E × E) :=
    {p : E × E |
      p.2 - (pieces i).grad p.1 ∈ _root_.Optimization.normalCone (pieces i).polyhedron p.1}
  have hG_poly : ∀ i : Fin n, ∃ s : Finset (Set (E × E)),
      (∀ P ∈ s, TauCeti.IsConvexPolyhedron P) ∧ G i = ⋃ P ∈ s, P := fun i ↦ by
    obtain ⟨s, hs, hgr⟩ :=
      isPolyhedralMultifunction_convexNormalCone (pieces i).isConvexPolyhedron_polyhedron
    let gradAff : E →ᴬ[ℝ] E :=
      (pieces i).hessian.toContinuousAffineMap + ContinuousAffineMap.const ℝ E (pieces i).linear
    let shift : E × E →ᴬ[ℝ] E × E :=
      ContinuousAffineMap.prod (ContinuousLinearMap.fst ℝ E E).toContinuousAffineMap
        ((ContinuousLinearMap.snd ℝ E E).toContinuousAffineMap -
          gradAff.comp (ContinuousLinearMap.fst ℝ E E).toContinuousAffineMap)
    have hG_eq : G i =
        shift ⁻¹' graph (VariationalAnalysis.convexNormalCone (pieces i).polyhedron) := by
      ext ⟨x, v⟩
      rfl
    refine ⟨s.image (fun P ↦ shift ⁻¹' P), fun Q hQ ↦ ?_, ?_⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
      exact (hs P hP).preimage shift
    · rw [hG_eq, hgr]
      ext p
      simp
  choose u hu_poly hu_eq using fun S : Finset (Fin n) ↦ isFiniteUnion_polyhedra_biInter S G hG_poly
  let StratumIdx := Sigma fun S : Finset (Fin n) ↦
    (∀ i : {i : Fin n // i ∉ S}, Fin (m i.1)) × {Q : Set (E × E) // Q ∈ u S}
  let U (idx : StratumIdx) : Set (E × E) :=
    {p : E × E | ∀ i : {i : Fin n // i ∉ idx.1}, 0 < g i.1 (idx.2.1 i) p.1}
  let W (idx : StratumIdx) : Set (E × E) :=
    {p : E × E | ∀ i : {i : Fin n // i ∉ idx.1}, 0 ≤ g i.1 (idx.2.1 i) p.1}
  let A (idx : StratumIdx) : Set (E × E) := idx.2.2.1 ∩ U idx
  have hgraph_eq : graph F = ⋃ idx : StratumIdx, A idx := by
    ext ⟨x, v⟩
    have hmemF : (x, v) ∈ graph F ↔ ∀ i : Fin n, x ∈ (pieces i).polyhedron → (x, v) ∈ G i :=
      Optimization.mem_erealSubdifferential_iff_forall_mem_polyhedron hR_conv pieces hcov heq
    rw [hmemF, Set.mem_iUnion]
    constructor
    · intro hx
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x ∈ (pieces i).polyhedron
      have hnotS : ∀ i : {i : Fin n // i ∉ S}, ∃ j : Fin (m i.1), 0 < g i.1 j x := by
        intro i
        have hnot : x ∉ (pieces i.1).polyhedron := by
          intro hmem
          exact i.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, hmem⟩)
        rw [hg_eq i.1] at hnot
        simpa using hnot
      choose σ hσ using hnotS
      have hxCS : (x, v) ∈ ⋂ i ∈ S, G i := by
        simp only [Set.mem_iInter]
        intro i hi
        exact hx i (Finset.mem_filter.mp hi).2
      rw [hu_eq S, Set.mem_iUnion₂] at hxCS
      obtain ⟨Q, hQ, hxQ⟩ := hxCS
      exact ⟨⟨S, σ, ⟨Q, hQ⟩⟩, hxQ, hσ⟩
    · rintro ⟨⟨S, σ, ⟨Q, hQ⟩⟩, hxQ, hxU⟩ i hxi
      have hiS : i ∈ S := by
        by_contra hi
        have hpos : 0 < g i (σ ⟨i, hi⟩) x := hxU ⟨i, hi⟩
        have hle : g i (σ ⟨i, hi⟩) x ≤ 0 := (hg_eq i ▸ hxi) (σ ⟨i, hi⟩)
        linarith
      have hxCS : (x, v) ∈ ⋂ j ∈ S, G j := by
        rw [hu_eq S]
        exact Set.mem_biUnion hQ hxQ
      exact (Set.mem_iInter₂.mp hxCS) i hiS
  have hpoly_cl : ∀ idx : StratumIdx, TauCeti.IsConvexPolyhedron (closure (A idx)) := fun idx ↦ by
    rcases idx with ⟨S, σ, ⟨Q, hQ⟩⟩
    by_cases hne : (Q ∩ U ⟨S, σ, ⟨Q, hQ⟩⟩).Nonempty
    · obtain ⟨p₀, hp₀Q, hp₀U⟩ := hne
      let hAff : {i : Fin n // i ∉ S} → (E × E →ᴬ[ℝ] ℝ) := fun i ↦
        -((g i.1 (σ i)).comp (ContinuousLinearMap.fst ℝ E E).toContinuousAffineMap)
      have hW_poly : TauCeti.IsConvexPolyhedron (W ⟨S, σ, ⟨Q, hQ⟩⟩) := by
        convert TauCeti.isConvexPolyhedron_setOf_forall hAff using 1
        ext p
        simp [W, hAff]
      have hcl_eq : closure (A ⟨S, σ, ⟨Q, hQ⟩⟩) = Q ∩ W ⟨S, σ, ⟨Q, hQ⟩⟩ := by
        refine Subset.antisymm (closure_minimal (fun p ⟨hpQ, hpU⟩ ↦
          ⟨hpQ, fun i ↦ (hpU i).le⟩) ((hu_poly S Q hQ).isClosed.inter hW_poly.isClosed)) ?_
        rintro p ⟨hpQ, hpW⟩
        let γ : ℝ → E × E := fun t ↦ (1 - t) • p + t • p₀
        let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
        have hmem_seq : ∀ k : ℕ, γ (tseq k) ∈ A ⟨S, σ, ⟨Q, hQ⟩⟩ := fun k ↦ by
          have hk_pos : 0 < tseq k := inv_pos.mpr (by positivity)
          have hk_le : tseq k ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          refine ⟨(hu_poly S Q hQ).convex hpQ hp₀Q (sub_nonneg.mpr hk_le) hk_pos.le
            (sub_add_cancel 1 (tseq k)), fun i ↦ ?_⟩
          let φ : E →ᴬ[ℝ] ℝ := g i.1 (σ i)
          have hfst : (γ (tseq k)).1 = tseq k • (p₀.1 - p.1) + p.1 := by
            change (1 - tseq k) • p.1 + tseq k • p₀.1 = tseq k • (p₀.1 - p.1) + p.1
            rw [sub_smul, one_smul, smul_sub]
            abel
          have hval : φ (γ (tseq k)).1 = (1 - tseq k) * φ p.1 + tseq k * φ p₀.1 := by
            rw [hfst, ← vadd_eq_add, φ.map_vadd, map_smul, smul_eq_mul, vadd_eq_add]
            have hsub : φ.contLinear (p₀.1 - p.1) = φ p₀.1 - φ p.1 :=
              φ.contLinear_apply_vsub p₀.1 p.1
            rw [hsub]
            ring
          change 0 < φ (γ (tseq k)).1
          rw [hval]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hk_le) (hpW i))
            (mul_pos hk_pos (hp₀U i))
        have htend : Tendsto (fun k : ℕ ↦ γ (tseq k)) atTop (𝓝 p) := by
          have hcont : Continuous γ :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          have ht0 : Tendsto tseq atTop (𝓝 0) := by
            simpa [tseq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hγ0 : γ 0 = p := by simp [γ]
          rw [← hγ0]
          exact (hcont.tendsto 0).comp ht0
        exact mem_closure_of_tendsto htend (Eventually.of_forall hmem_seq)
      rw [hcl_eq]
      exact (hu_poly S Q hQ).inter hW_poly
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [show A ⟨S, σ, ⟨Q, hQ⟩⟩ = ∅ from hne, closure_empty]
      exact TauCeti.isConvexPolyhedron_empty
  let _ := Fintype.ofFinite StratumIdx
  have huni : (⋃ idx : StratumIdx, A idx) =
      ⋃ idx ∈ (Finset.univ : Finset StratumIdx), A idx := by
    ext x
    simp
  have hgraph_cl : graph F = ⋃ idx ∈ (Finset.univ : Finset StratumIdx), closure (A idx) := by
    rw [← hclosed_graph.closure_eq, hgraph_eq, huni, Finset.closure_biUnion]
  refine ⟨Finset.univ.image (fun idx : StratumIdx ↦ closure (A idx)), fun P hP ↦ ?_, ?_⟩
  · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hP
    exact hpoly_cl idx
  · rw [hgraph_cl]
    simp

/-- Polyhedrality of `Optimization.erealSubdifferential` for any
`PaperLib.Optimization.IsConvexPwlQuadratic` function on a finite-dimensional real inner product
space. -/
theorem isPolyhedralMultifunction_erealSubdifferential_of_isConvexPwlQuadratic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → ℝ} (hR : Optimization.IsConvexPwlQuadratic R) :
    IsPolyhedralMultifunction (_root_.Optimization.erealSubdifferential (fun z ↦ (R z : EReal))) :=
  isPolyhedralMultifunction_subdifferential_of_isConvexPwlQuadratic hR

end PolyhedralSubdifferential

end PaperLib.MonotoneOperator

namespace PaperLib.Optimization

open _root_.Optimization

section IsolatedCalmness

private lemma exists_mem_subdifferential_eq_adjoint_of_isMinOn
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (Φ : X →L[ℝ] Y) {R : X → ℝ} (hR_conv : ConvexOn ℝ Set.univ R)
    {x : X} (hx : ∀ x' : X, Φ x' = Φ x → R x ≤ R x') :
    ∃ v ∈ TauCeti.subdifferential (innerₗ X) (fun z ↦ (R z : EReal)) x,
      ∃ y : Y, v = Φ.adjoint y := by
  have hR_cont : Continuous R := hR_conv.locallyLipschitz.continuous
  let K : Submodule ℝ X := Φ.ker
  let ιK : K →L[ℝ] X := K.subtypeL
  let f : K → EReal := fun _ ↦ (0 : EReal)
  let g : X → EReal := fun z ↦ (R (x + z) : EReal)
  have hf : Convex ℝ {p : K × ℝ | f p.1 ≤ p.2} := by
    rintro ⟨k₁, r₁⟩ hr₁ ⟨k₂, r₂⟩ hr₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, f, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    exact add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)
  have hg : Convex ℝ {q : X × ℝ | g q.1 ≤ q.2} := by
    rintro ⟨z₁, r₁⟩ hr₁ ⟨z₂, r₂⟩ hr₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, g, EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    have hcomb : x + (a • z₁ + b • z₂) = a • (x + z₁) + b • (x + z₂) := by
      calc x + (a • z₁ + b • z₂) = (1 : ℝ) • x + (a • z₁ + b • z₂) := by rw [one_smul]
        _ = (a + b) • x + (a • z₁ + b • z₂) := by rw [hab]
        _ = a • (x + z₁) + b • (x + z₂) := by rw [add_smul, smul_add, smul_add]; abel
    have hcvx := hR_conv.2 (Set.mem_univ (x + z₁)) (Set.mem_univ (x + z₂)) ha hb hab
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    exact hcvx.trans (add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
      (mul_le_mul_of_nonneg_left hr₂ hb))
  have hf_bot : ∀ k : K, f k ≠ ⊥ := fun _ ↦ EReal.zero_ne_bot
  have hg_bot : ∀ z : X, g z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot (R (x + z))
  have hqual : ∃ k₀ : K, f k₀ ≠ ⊤ ∧ g (ιK k₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (ιK k₀), g w ≤ M := by
    refine ⟨0, EReal.zero_ne_top, by simp [g], R x + 1, ?_⟩
    have htend : Tendsto (fun w : X ↦ R (x + w)) (𝓝 0) (𝓝 (R x)) := by
      have hcont : Continuous (fun w : X ↦ R (x + w)) :=
        hR_cont.comp (continuous_const.add continuous_id)
      simpa using hcont.tendsto 0
    have hev : ∀ᶠ w in 𝓝 (0 : X), R (x + w) < R x + 1 :=
      htend.eventually (isOpen_Iio.mem_nhds (lt_add_one (R x)))
    simpa [ιK, g] using hev.mono fun w hw ↦ EReal.coe_le_coe_iff.2 hw.le
  have hinf_eq : (⨅ k : K, (f k + g (ιK k))) = (R x : EReal) := by
    refine le_antisymm ?_ (le_iInf fun k ↦ ?_)
    · simpa [f, g, ιK] using iInf_le (fun k : K ↦ f k + g (ιK k)) 0
    · have hΦ : Φ (x + ιK k) = Φ x := by
        rw [map_add, show Φ (ιK k) = 0 from k.2, add_zero]
      simpa [f, g] using EReal.coe_le_coe_iff.2 (hx (x + ιK k) hΦ)
  have hμ_bot : (⨅ k : K, (f k + g (ιK k))) ≠ ⊥ := by
    rw [hinf_eq]
    exact EReal.coe_ne_bot (R x)
  obtain ⟨_, ⟨u, hu_f, _, hgap⟩, -⟩ :=
    TauCeti.fenchel_rockafellar_duality_innerₗ ιK hf hg hf_bot hg_bot hqual hμ_bot
  have hu_orth : ∀ k : K, ⟪ιK k, u⟫_ℝ = 0 := by
    intro k
    by_contra hne
    have h0_le : (0 : EReal) ≤ TauCeti.fenchelConjugate (innerₗ K) f (ιK.adjoint u) := by
      simpa [f] using TauCeti.sub_le_fenchelConjugate (innerₗ K) f 0 (ιK.adjoint u)
    have hbot_f : TauCeti.fenchelConjugate (innerₗ K) f (ιK.adjoint u) ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h0_le)
    set C : ℝ := (TauCeti.fenchelConjugate (innerₗ K) f (ιK.adjoint u)).toReal
    set t : ℝ := (C + 1) / ⟪ιK k, u⟫_ℝ
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ K) f (t • k) (ιK.adjoint u)
    rw [← EReal.coe_toReal hu_f hbot_f] at hle
    simp only [f, innerₗ_apply_apply, sub_zero, EReal.coe_le_coe_iff] at hle
    have hinner : ⟪t • k, ιK.adjoint u⟫_ℝ = C + 1 := by
      rw [ContinuousLinearMap.adjoint_inner_right, map_smul, real_inner_smul_left]
      dsimp only [t]
      exact div_mul_cancel₀ (C + 1) hne
    linarith
  have hf_conj_zero : TauCeti.fenchelConjugate (innerₗ K) f (ιK.adjoint u) = 0 := by
    rw [TauCeti.fenchelConjugate_apply]
    have hzero : ∀ k : K, ((innerₗ K k (ιK.adjoint u) : ℝ) : EReal) - f k = 0 := fun k ↦ by
      simp [f, ContinuousLinearMap.adjoint_inner_right, hu_orth k]
    simp_rw [hzero]
    exact iSup_const
  rw [hinf_eq, hf_conj_zero, neg_zero, zero_sub] at hgap
  have hg_sub : -u ∈ TauCeti.subdifferential (innerₗ X) g 0 := by
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
    have hgx : g 0 = (R x : EReal) := by simp [g]
    have hconj : TauCeti.fenchelConjugate (innerₗ X) g (-u) = -(R x : EReal) := by
      rw [hgap, neg_neg]
    rw [hgx, hconj, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    simp
  have hv_sub : -u ∈ TauCeti.subdifferential (innerₗ X) (fun z ↦ (R z : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ X) hg_sub (x' - x)
    simp only [g, add_zero, sub_zero, add_sub_cancel, innerₗ_apply_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    exact h1
  have hu_mem_ker : -u ∈ Φ.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    have h0 := hu_orth ⟨k, hk⟩
    change ⟪k, u⟫_ℝ = 0 at h0
    rw [inner_neg_right, h0, neg_zero]
  have hu_range : -u ∈ Φ.adjoint.range := by
    have hclosed : IsClosed (Φ.adjoint.range : Set X) :=
      Submodule.isClosed_of_finiteDimensional Φ.adjoint.range
    have hcl : Φ.adjoint.range.topologicalClosure = Φ.adjoint.range :=
      hclosed.submodule_topologicalClosure_eq
    have horth := Φ.orthogonal_ker
    rw [hcl] at horth
    exact horth ▸ hu_mem_ker
  obtain ⟨y, hy⟩ := hu_range
  exact ⟨-u, hv_sub, y, hy.symm⟩

private lemma withLp2_eq {V : Type*} (u v : WithLp 2 V) (h : u.ofLp = v.ofLp) : u = v := by
  rcases u with ⟨u⟩
  rcases v with ⟨v⟩
  subst h
  rfl

/-- **Isolated calmness of linearly constrained polyhedral optimization**: if `Φ : X →L[ℝ] Y` is
continuous linear, `R : X → ℝ` is convex with a polyhedral subdifferential `∂R`, and `x₀` is the
unique minimizer of `R` subject to `Φ x = b₀`, then for every radius `r ≥ 0` there exists `κ > 0`
such that `‖x - x₀‖ ≤ κ * ‖b - b₀‖` for every `b : Y` and every minimizer `x` of `R` subject to
`Φ x = b` satisfying `‖x - x₀‖ ≤ r`. -/
theorem exists_isolatedCalmness_of_isPolyhedralMultifunction
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (Φ : X →L[ℝ] Y) {R : X → ℝ} (hR_conv : ConvexOn ℝ Set.univ R)
    (hR_poly : _root_.MonotoneOperator.IsPolyhedralMultifunction
      (fun x ↦ TauCeti.subdifferential (innerₗ X) (fun z ↦ (R z : EReal)) x))
    (b₀ : Y) {x₀ : X}
    (hx₀ : Φ x₀ = b₀ ∧ ∀ x, Φ x = b₀ → R x₀ ≤ R x ∧ (R x ≤ R x₀ → x = x₀))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ κ > 0, ∀ (b : Y) (x : X),
      Φ x = b → (∀ x', Φ x' = b → R x ≤ R x') → ‖x - x₀‖ ≤ r → ‖x - x₀‖ ≤ κ * ‖b - b₀‖ := by
  classical
  let subdiffR : X → Set X := fun x ↦ TauCeti.subdifferential (innerₗ X) (fun z ↦ (R z : EReal)) x
  let G : X → Set (WithLp 2 (Y × X)) := fun x ↦
    {p | p.ofLp.1 = Φ x - b₀ ∧ ∃ v ∈ subdiffR x, ∃ y : Y, p.ofLp.2 = v - Φ.adjoint y}
  have hG_poly : _root_.MonotoneOperator.IsPolyhedralMultifunction G := by
    obtain ⟨s, hs, hgr⟩ := hR_poly
    let eXX := WithLp.prodContinuousLinearEquiv 2 ℝ X X
    let eYX := (WithLp.prodContinuousLinearEquiv 2 ℝ Y X).symm
    let eDom := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × X)) Y
    let eCod := WithLp.prodContinuousLinearEquiv 2 ℝ X (WithLp 2 (Y × X))
    let π₁ : WithLp 2 (WithLp 2 (X × X) × Y) →L[ℝ] X :=
      (ContinuousLinearMap.fst ℝ X X).comp
        (eXX.toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ (WithLp 2 (X × X)) Y).comp eDom.toContinuousLinearMap))
    let π₂ : WithLp 2 (WithLp 2 (X × X) × Y) →L[ℝ] X :=
      (ContinuousLinearMap.snd ℝ X X).comp
        (eXX.toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ (WithLp 2 (X × X)) Y).comp eDom.toContinuousLinearMap))
    let π₃ : WithLp 2 (WithLp 2 (X × X) × Y) →L[ℝ] Y :=
      (ContinuousLinearMap.snd ℝ (WithLp 2 (X × X)) Y).comp eDom.toContinuousLinearMap
    let Llin : WithLp 2 (WithLp 2 (X × X) × Y) →L[ℝ] WithLp 2 (X × WithLp 2 (Y × X)) :=
      eCod.symm.toContinuousLinearMap.comp
        (π₁.prod (eYX.toContinuousLinearMap.comp ((Φ.comp π₁).prod (π₂ - Φ.adjoint.comp π₃))))
    let L : WithLp 2 (WithLp 2 (X × X) × Y) →ᴬ[ℝ] WithLp 2 (X × WithLp 2 (Y × X)) :=
      Llin.toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (WithLp 2 (WithLp 2 (X × X) × Y))
          (WithLp.toLp 2 ((0 : X), WithLp.toLp 2 (-b₀, (0 : X))))
    have hL_apply (x v : X) (y : Y) :
        L (WithLp.toLp 2 (WithLp.toLp 2 (x, v), y)) =
          WithLp.toLp 2 (x, WithLp.toLp 2 (Φ x - b₀, v - Φ.adjoint y)) := by
      have h1 : (L (WithLp.toLp 2 (WithLp.toLp 2 (x, v), y))).ofLp.1 = x := by
        change x + (0 : X) = x
        exact add_zero x
      have h2 : (L (WithLp.toLp 2 (WithLp.toLp 2 (x, v), y))).ofLp.2.ofLp.1 = Φ x - b₀ := by
        change Φ x + -b₀ = Φ x - b₀
        exact (sub_eq_add_neg (Φ x) b₀).symm
      have h3 :
          (L (WithLp.toLp 2 (WithLp.toLp 2 (x, v), y))).ofLp.2.ofLp.2 = v - Φ.adjoint y := by
        change (v - Φ.adjoint y) + (0 : X) = v - Φ.adjoint y
        exact add_zero _
      exact withLp2_eq _ _ (Prod.ext h1 (withLp2_eq _ _ (Prod.ext h2 h3)))
    let πXX : WithLp 2 (WithLp 2 (X × X) × Y) →ᴬ[ℝ] X × X :=
      (eXX.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ (WithLp 2 (X × X)) Y).comp
          eDom.toContinuousLinearMap)).toContinuousAffineMap
    let lift (P : Set (X × X)) : Set (WithLp 2 (WithLp 2 (X × X) × Y)) := πXX ⁻¹' P
    refine ⟨s.image (fun P ↦ eCod.symm.toContinuousLinearMap.toContinuousAffineMap ⁻¹'
        (L '' lift P)), fun Q hQ ↦ ?_, ?_⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
      exact (isConvexPolyhedron_image_continuousAffineMap ((hs P hP).preimage πXX) L).preimage _
    · ext ⟨x, p⟩
      simp only [_root_.MonotoneOperator.mem_graph_iff, Set.mem_ofPred_eq, G, Finset.mem_image,
        Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hp1, v, hv, y, hp2⟩
        have hxv : (x, v) ∈ _root_.MonotoneOperator.graph subdiffR := hv
        rw [hgr, Set.mem_iUnion₂] at hxv
        obtain ⟨P, hP, hxP⟩ := hxv
        refine ⟨_, ⟨P, hP, rfl⟩, WithLp.toLp 2 (WithLp.toLp 2 (x, v), y), ?_, ?_⟩
        · simpa [lift, πXX, eXX, eDom] using hxP
        · rw [hL_apply]
          exact withLp2_eq _ _ (Prod.ext rfl (withLp2_eq _ _ (Prod.ext hp1.symm hp2.symm)))
      · rintro ⟨_, ⟨P, hP, rfl⟩, z, hzP, heq⟩
        rcases z with ⟨⟨⟨x', v⟩, y⟩⟩
        have hxP : (x', v) ∈ P := by simpa [lift, πXX, eXX, eDom] using hzP
        have hxv : (x', v) ∈ _root_.MonotoneOperator.graph subdiffR := by
          rw [hgr]
          exact Set.mem_biUnion hP hxP
        change L (WithLp.toLp 2 (WithLp.toLp 2 (x', v), y)) = eCod.symm (x, p) at heq
        rw [hL_apply] at heq
        have heq' := congrArg WithLp.ofLp heq
        have hx_eq : x' = x := congrArg Prod.fst heq'
        have hp_eq : WithLp.toLp 2 (Φ x' - b₀, v - Φ.adjoint y) = p := congrArg Prod.snd heq'
        subst hx_eq
        refine ⟨(congrArg (fun q : WithLp 2 (Y × X) ↦ q.ofLp.1) hp_eq).symm, v, hxv, y,
          (congrArg (fun q : WithLp 2 (Y × X) ↦ q.ofLp.2) hp_eq).symm⟩
  have hzer : _root_.MonotoneOperator.zeroSet G = {x₀} := by
    ext x
    simp only [_root_.MonotoneOperator.mem_zeroSet_iff, Set.mem_ofPred_eq, G, WithLp.ofLp_zero,
      Prod.fst_zero, Prod.snd_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hΦx, v, hv, y, hvy⟩
      have hΦx' : Φ x = b₀ := eq_of_sub_eq_zero hΦx.symm
      have hv_eq : v = Φ.adjoint y := eq_of_sub_eq_zero hvy.symm
      have hle : R x ≤ R x₀ := by
        rw [TauCeti.mem_subdifferential_coe_iff] at hv
        have hsub := hv x₀
        have hinner : ⟪v, x₀ - x⟫_ℝ = 0 := by
          rw [hv_eq, ContinuousLinearMap.adjoint_inner_left, map_sub, hΦx', hx₀.1, sub_self,
            inner_zero_right]
        rw [innerₗ_apply_apply, real_inner_comm] at hsub
        linarith
      exact (hx₀.2 x hΦx').2 hle
    · rintro rfl
      refine ⟨(sub_eq_zero.mpr hx₀.1).symm, ?_⟩
      obtain ⟨v, hv, y, hvy⟩ := exists_mem_subdifferential_eq_adjoint_of_isMinOn Φ hR_conv
        (fun x' hx' ↦ (hx₀.2 x' (hx'.trans hx₀.1)).1)
      exact ⟨v, hv, y, (sub_eq_zero.mpr hvy).symm⟩
  obtain ⟨κ, hκ, hbound⟩ :=
    _root_.MonotoneOperator.exists_metricSubregularity_of_isPolyhedralMultifunction hG_poly hr
  refine ⟨κ, hκ, fun b x hΦx hmin hball ↦ ?_⟩
  have hdist : Metric.infDist x (_root_.MonotoneOperator.zeroSet G) = ‖x - x₀‖ := by
    rw [hzer, Metric.infDist_singleton, dist_eq_norm]
  obtain ⟨v, hv, y, hvy⟩ := exists_mem_subdifferential_eq_adjoint_of_isMinOn Φ hR_conv
    (fun x' hx' ↦ hmin x' (hx'.trans hΦx))
  let p : WithLp 2 (Y × X) := WithLp.toLp 2 (b - b₀, (0 : X))
  have hpG : p ∈ G x := ⟨by simp [p, hΦx], v, hv, y, by simp [p, hvy]⟩
  have hp_norm : ‖p‖ = ‖b - b₀‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg p) (norm_nonneg (b - b₀)), WithLp.prod_norm_sq_eq_of_L2]
    have h1 : p.fst = b - b₀ := rfl
    have h2 : p.snd = (0 : X) := rfl
    rw [h1, h2]
    simp
  have hineq := hbound x (hdist.le.trans hball) p hpG
  rwa [hdist, hp_norm] at hineq

/-- **Isolated calmness of linearly constrained CPLQ optimization**: if `Φ : X →L[ℝ] Y` is
continuous linear, `R : X → ℝ` is `IsConvexPwlQuadratic`, and `x₀` is the unique minimizer of `R`
subject to `Φ x = b₀`, then for every radius `r ≥ 0` there exists `κ > 0` such that
`‖x - x₀‖ ≤ κ * ‖b - b₀‖` whenever `Φ x = b`, `x` minimizes `R` subject to `Φ x' = b`, and
`‖x - x₀‖ ≤ r`. -/
theorem exists_isolatedCalmness_of_isConvexPwlQuadratic
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (Φ : X →L[ℝ] Y) {R : X → ℝ} (hR : IsConvexPwlQuadratic R)
    (b₀ : Y) {x₀ : X}
    (hx₀ : Φ x₀ = b₀ ∧ ∀ x, Φ x = b₀ → R x₀ ≤ R x ∧ (R x ≤ R x₀ → x = x₀))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ κ > 0, ∀ (b : Y) (x : X),
      Φ x = b → (∀ x', Φ x' = b → R x ≤ R x') → ‖x - x₀‖ ≤ r → ‖x - x₀‖ ≤ κ * ‖b - b₀‖ :=
  exists_isolatedCalmness_of_isPolyhedralMultifunction Φ hR.1
    (PaperLib.MonotoneOperator.isPolyhedralMultifunction_subdifferential_of_isConvexPwlQuadratic hR)
    b₀ hx₀ hr

/-- **Isolated calmness of composite CPLQ optimization**: corollary for objectives `x ↦ h (K x)`
where `h : E → ℝ` is `IsConvexPwlQuadratic` and `K : X →L[ℝ] E` is continuous linear. -/
theorem exists_isolatedCalmness_of_isConvexPwlQuadratic_comp
    {X E Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (Φ : X →L[ℝ] Y) (K : X →L[ℝ] E) {h : E → ℝ} (hh : IsConvexPwlQuadratic h)
    (b₀ : Y) {x₀ : X}
    (hx₀ : Φ x₀ = b₀ ∧ ∀ x, Φ x = b₀ → h (K x₀) ≤ h (K x) ∧ (h (K x) ≤ h (K x₀) → x = x₀))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ κ > 0, ∀ (b : Y) (x : X),
      Φ x = b → (∀ x', Φ x' = b → h (K x) ≤ h (K x')) → ‖x - x₀‖ ≤ r → ‖x - x₀‖ ≤ κ * ‖b - b₀‖ :=
  exists_isolatedCalmness_of_isConvexPwlQuadratic Φ (hh.comp_continuousLinearMap K) b₀ hx₀ hr

end IsolatedCalmness

/-! ### Domain-Authentic Positive and Negative Sharpness Witnesses -/

section Witnesses

private lemma isConvexPolyhedron_Ici_zero : TauCeti.IsConvexPolyhedron (Set.Ici (0 : ℝ)) := by
  let g : ℝ →ᴬ[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_le g using 1
  ext x
  simp [g]

private lemma isConvexPolyhedron_Iic_zero : TauCeti.IsConvexPolyhedron (Set.Iic (0 : ℝ)) := by
  let g : ℝ →ᴬ[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_le g using 1
  ext x
  simp [g]

/-- Positive linear piece `[0, ∞)` of `abs` on `ℝ`. -/
noncomputable def absPiecePos : QuadraticPiece ℝ where
  polyhedron := Set.Ici (0 : ℝ)
  hessian := 0
  linear := 1
  const := 0
  isConvexPolyhedron_polyhedron := by exact isConvexPolyhedron_Ici_zero
  isSymmetric_hessian := by exact LinearMap.IsSymmetric.zero
  nonneg_inner_hessian := by intro _; simp

/-- Negative linear piece `(-∞, 0]` of `abs` on `ℝ`. -/
noncomputable def absPieceNeg : QuadraticPiece ℝ where
  polyhedron := Set.Iic (0 : ℝ)
  hessian := 0
  linear := -1
  const := 0
  isConvexPolyhedron_polyhedron := by exact isConvexPolyhedron_Iic_zero
  isSymmetric_hessian := by exact LinearMap.IsSymmetric.zero
  nonneg_inner_hessian := by intro _; simp

/-- `abs : ℝ → ℝ` is `IsConvexPwlQuadratic` with the two linear pieces `absPiecePos` and
`absPieceNeg`. -/
theorem isConvexPwlQuadratic_abs : IsConvexPwlQuadratic (abs : ℝ → ℝ) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩, 2,
    fun i : Fin 2 ↦ if i = 0 then absPiecePos else absPieceNeg, fun x ↦ ?_, fun i x hx ↦ ?_⟩
  · simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  · rcases le_total 0 x with hx | hx
    · exact ⟨0, by simpa [absPiecePos] using hx⟩
    · exact ⟨1, by simpa [absPieceNeg] using hx⟩
  · fin_cases i
    · have hx' : 0 ≤ x := by simpa [absPiecePos] using hx
      simp [absPiecePos, abs_of_nonneg hx']
    · have hx' : x ≤ 0 := by simpa [absPieceNeg] using hx
      simp [absPieceNeg, abs_of_nonpos hx']

/-- At `x = 0`, the subdifferential of `abs : ℝ → ℝ` equals `Set.Icc (-1) 1`, computed via the
CPLQ subdifferential intersection formula. -/
theorem erealSubdifferential_abs_zero :
    erealSubdifferential (fun z : ℝ ↦ ((abs z : ℝ) : EReal)) 0 = Set.Icc (-1 : ℝ) 1 := by
  let pieces : Fin 2 → QuadraticPiece ℝ := fun i ↦ if i = 0 then absPiecePos else absPieceNeg
  have hcov : ∀ x : ℝ, ∃ i, x ∈ (pieces i).polyhedron := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · exact ⟨0, by simpa [pieces, absPiecePos] using hx⟩
    · exact ⟨1, by simpa [pieces, absPieceNeg] using hx⟩
  have heq : ∀ (i : Fin 2) (x : ℝ), x ∈ (pieces i).polyhedron →
      abs x = (pieces i).eval x := fun i x hx ↦ by
    fin_cases i
    · have hx' : 0 ≤ x := by simpa [pieces, absPiecePos] using hx
      simp [pieces, absPiecePos, abs_of_nonneg hx']
    · have hx' : x ≤ 0 := by simpa [pieces, absPieceNeg] using hx
      simp [pieces, absPieceNeg, abs_of_nonpos hx']
  ext v
  rw [mem_erealSubdifferential_iff_forall_mem_polyhedron isConvexPwlQuadratic_abs.1 pieces hcov heq,
    Fin.forall_fin_two, Set.mem_Icc]
  have h0 : (0 : ℝ) ∈ (pieces 0).polyhedron := by simp [pieces, absPiecePos]
  have h1 : (0 : ℝ) ∈ (pieces 1).polyhedron := by simp [pieces, absPieceNeg]
  simp only [h0, h1, true_implies, mem_normalCone_iff, true_and]
  have hgrad0 : (pieces 0).grad 0 = 1 := by simp [pieces, absPiecePos]
  have hgrad1 : (pieces 1).grad 0 = -1 := by simp [pieces, absPieceNeg]
  rw [hgrad0, hgrad1]
  constructor
  · rintro ⟨hv0, hv1⟩
    have hle1 : v - 1 ≤ 0 := by
      have := hv0 1 (by simp [pieces, absPiecePos])
      simpa using this
    have hge1 : -1 ≤ v := by
      have := hv1 (-1) (by simp [pieces, absPieceNeg])
      simp only [sub_neg_eq_add, sub_zero, RCLike.inner_apply, conj_trivial] at this
      linarith
    exact ⟨hge1, by linarith⟩
  · rintro ⟨hv_ge, hv_le⟩
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hy' : 0 ≤ y := by simpa [pieces, absPiecePos] using hy
      simp only [sub_zero, RCLike.inner_apply, conj_trivial]
      nlinarith
    · have hy' : y ≤ 0 := by simpa [pieces, absPieceNeg] using hy
      simp only [sub_neg_eq_add, sub_zero, RCLike.inner_apply, conj_trivial]
      nlinarith

/-- Positive isolated-calmness witness on `ℝ`: minimizing `abs` subject to `(id : ℝ →L[ℝ] ℝ) x = b`
around `b₀ = 0`, `x₀ = 0`. -/
private theorem exists_isolatedCalmness_abs_id_witness {r : ℝ} (hr : 0 ≤ r) :
    ∃ κ > 0, ∀ (b x : ℝ),
      (ContinuousLinearMap.id ℝ ℝ) x = b →
      (∀ x', (ContinuousLinearMap.id ℝ ℝ) x' = b → |x| ≤ |x'|) →
      ‖x - 0‖ ≤ r → ‖x - 0‖ ≤ κ * ‖b - 0‖ :=
  exists_isolatedCalmness_of_isConvexPwlQuadratic (ContinuousLinearMap.id ℝ ℝ)
    isConvexPwlQuadratic_abs 0
    ⟨rfl, fun _ hx ↦ ⟨by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact abs_nonneg _, fun _ ↦ hx⟩⟩
    hr

/-- Negative sharpness witness: `fun x : ℝ ↦ -|x|` is not `IsConvexPwlQuadratic` because it fails
convexity on `Set.univ`. -/
theorem not_isConvexPwlQuadratic_neg_abs :
    ¬ IsConvexPwlQuadratic (fun x : ℝ ↦ -|x|) := by
  rintro ⟨hconv, -⟩
  have hineq := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  norm_num at hineq

/-- Comprehensive sharpness witness for `fun x : ℝ ↦ -|x|`: it admits a two-piece quadratic cover
with zero (hence positive semidefinite) Hessians, yet fails `IsConvexPwlQuadratic`, has empty
subdifferential at `0`, and violates the subdifferential intersection equivalence at `x = 1`. -/
private theorem neg_abs_quadratic_cover_sharpness_witness :
    ¬ IsConvexPwlQuadratic (fun x : ℝ ↦ -|x|) ∧
    erealSubdifferential (fun z : ℝ ↦ ((-abs z : ℝ) : EReal)) 0 = ∅ ∧
    ∃ pieces : Fin 2 → QuadraticPiece ℝ,
      (∀ i, (pieces i).hessian = 0) ∧
      (∀ x : ℝ, ∃ i, x ∈ (pieces i).polyhedron) ∧
      (∀ (i : Fin 2) (x : ℝ), x ∈ (pieces i).polyhedron → -abs x = (pieces i).eval x) ∧
      ¬ (∀ x v : ℝ, v ∈ erealSubdifferential (fun z : ℝ ↦ ((-abs z : ℝ) : EReal)) x ↔
        ∀ i : Fin 2, x ∈ (pieces i).polyhedron →
          v - (pieces i).grad x ∈ normalCone (pieces i).polyhedron x) := by
  let negAbsPos : QuadraticPiece ℝ :=
    { polyhedron := Set.Ici (0 : ℝ)
      hessian := 0
      linear := -1
      const := 0
      isConvexPolyhedron_polyhedron := by exact isConvexPolyhedron_Ici_zero
      isSymmetric_hessian := by exact LinearMap.IsSymmetric.zero
      nonneg_inner_hessian := by intro _; simp }
  let negAbsNeg : QuadraticPiece ℝ :=
    { polyhedron := Set.Iic (0 : ℝ)
      hessian := 0
      linear := 1
      const := 0
      isConvexPolyhedron_polyhedron := by exact isConvexPolyhedron_Iic_zero
      isSymmetric_hessian := by exact LinearMap.IsSymmetric.zero
      nonneg_inner_hessian := by intro _; simp }
  let pieces : Fin 2 → QuadraticPiece ℝ := fun i ↦ if i = 0 then negAbsPos else negAbsNeg
  have hemp : erealSubdifferential (fun z : ℝ ↦ ((-abs z : ℝ) : EReal)) 0 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
    rw [mem_erealSubdifferential_iff] at hv
    have h1 := hv.2.2 1
    have h2 := hv.2.2 (-1)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    simp only [abs_zero, neg_zero, zero_add, sub_zero, abs_one, abs_neg,
      RCLike.inner_apply, conj_trivial] at h1 h2
    linarith
  refine ⟨not_isConvexPwlQuadratic_neg_abs, hemp, pieces, fun i ↦ ?_, fun x ↦ ?_,
    fun i x hx ↦ ?_, fun hiff ↦ ?_⟩
  · fin_cases i <;> rfl
  · rcases le_total 0 x with hx | hx
    · exact ⟨0, by simpa [pieces, negAbsPos] using hx⟩
    · exact ⟨1, by simpa [pieces, negAbsNeg] using hx⟩
  · fin_cases i
    · have hx' : 0 ≤ x := by simpa [pieces, negAbsPos] using hx
      simp [pieces, negAbsPos, abs_of_nonneg hx']
    · have hx' : x ≤ 0 := by simpa [pieces, negAbsNeg] using hx
      simp [pieces, negAbsNeg, abs_of_nonpos hx']
  · have hrhs : ∀ i : Fin 2, (1 : ℝ) ∈ (pieces i).polyhedron →
        (-1 : ℝ) - (pieces i).grad 1 ∈ normalCone (pieces i).polyhedron 1 := by
      intro i hi
      fin_cases i
      · change (-1 : ℝ) - (pieces 0).grad 1 ∈ normalCone (pieces 0).polyhedron 1
        have hgrad : (pieces 0).grad 1 = -1 := by simp [pieces, negAbsPos]
        rw [hgrad, sub_self]
        exact zero_mem_normalCone hi
      · have hle : (1 : ℝ) ≤ 0 := by simpa [pieces, negAbsNeg] using hi
        linarith
    have hlhs := (hiff 1 (-1)).mpr hrhs
    rw [mem_erealSubdifferential_iff] at hlhs
    have hneg1 := hlhs.2.2 (-1)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hneg1
    simp only [abs_one, abs_neg, RCLike.inner_apply, conj_trivial] at hneg1
    norm_num at hneg1

end Witnesses

end PaperLib.Optimization
