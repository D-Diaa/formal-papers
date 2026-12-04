/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ViscosityInterop.HopfLaxBridge
public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet
public import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Contraction

/-!
# Elliptic Contact Sets, Viscosity Semijets, and ABP Maximum Principle Bridges

Cross-stack interoperability bridges connecting upper contact sets
(`TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet`), uniformly elliptic operators
(`TauCeti.Analysis.PDE.Ellipticity.Basic`), second-order viscosity semijets
(`PaperLib.Analysis.Viscosity.Semijet`), first-order semijets
(`PaperLib.Analysis.PDE.ViscosityInterop.HopfLaxBridge`), the Aleksandrov–Bakelman–Pucci
maximum principle (`TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic`),
and Stampacchia global `L^∞` weak-solution bounds
(`TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Upper contact sets and semijets**:
  `PDE.ViscosityInterop.mem_upperSemijet_zero_of_forall_le_add_inner`,
  `PDE.ViscosityInterop.mem_upperSemijet_of_isPositive_of_forall_le_add_inner`,
  `PDE.ViscosityInterop.mem_upperContactSet_iff_exists_global_affine_touch`,
  `PDE.ViscosityInterop.upperContactSet_implies_viscositySubjet`,
  `PDE.ViscosityInterop.upperContactSet_contDiffOn_superjet_neg_semidef`.
* **Elliptic trace contraction and classical ↔ viscosity consistency**:
  `PDE.ViscosityInterop.ellipticTraceOp`, `PDE.ViscosityInterop.linearEllipticOperator`,
  `PDE.ViscosityInterop.isDegenerateElliptic_linearEllipticOperator`,
  `PDE.ViscosityInterop.isDegenerateElliptic_linearEllipticOperator_of_uniformlyEllipticOn`,
  `PDE.ViscosityInterop.uniformElliptic_classical_is_viscosity`,
  `PDE.ViscosityInterop.uniformElliptic_classical_supersolution_iff_viscosity`,
  `PDE.ViscosityInterop.uniformElliptic_classical_solution_iff_viscosity`.
* **ABP and global `L^∞` viscosity transfer**:
  `PDE.ViscosityInterop.abp_upper_bound_of_viscositySubsolution`,
  `PDE.ViscosityInterop.abp_upper_bound_uniformElliptic_of_viscositySubsolution`,
  `PDE.ViscosityInterop.abp_upper_bound_uniformElliptic_of_viscositySubsolution_domain`,
  `PDE.ViscosityInterop.viscositySubsolution_maximumPrinciple_of_uniformElliptic`,
  `PDE.ViscosityInterop.abp_lInfty_bound_viscosityTransfer`,
  `PDE.ViscosityInterop.globalBoundedness_pointwise_of_continuousOn`.
* **Non-vacuity and sharpness witnesses**:
  `PDE.ViscosityInterop.elliptic_abp_quadratic_witness`,
  `PDE.ViscosityInterop.not_isDegenerateElliptic_neg_one`,
  `PDE.ViscosityInterop.upperContactSet_norm_sq_ball_eq_empty`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace PDE.ViscosityInterop

/-! ### Section 1: Upper Contact Sets ↔ Global Affine Touching & Second-Order Semijets -/

section ContactSemijets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A global affine upper support hyperplane with slope `p` at `y ∈ Ω` places `(p, 0)` in the
second-order upper semijet `TauCeti.PDE.upperSemijet Ω u y`. -/
theorem mem_upperSemijet_zero_of_forall_le_add_inner {Ω : Set E} {u : E → ℝ} {y p : E}
    (hy : y ∈ Ω) (hp : ∀ x ∈ Ω, u x ≤ u y + ⟪p, x - y⟫_ℝ) :
    (p, (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.upperSemijet Ω u y := by
  rw [TauCeti.PDE.mem_upperSemijet_iff]
  refine ⟨hy, fun v w ↦ by simp, fun ε hε ↦ ?_⟩
  refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
  have h1 : u x ≤ u y + ⟪p, x - y⟫_ℝ := hp x hx
  have h2 : 0 ≤ ε * ‖x - y‖ ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  simp only [zero_apply, inner_zero_left, mul_zero, add_zero]
  linarith

/-- A global affine upper support hyperplane with slope `p` at `y ∈ Ω` places `(p, X)` in
`TauCeti.PDE.upperSemijet Ω u y` for every positive semidefinite operator `X`. -/
theorem mem_upperSemijet_of_isPositive_of_forall_le_add_inner {Ω : Set E} {u : E → ℝ} {y p : E}
    {X : E →L[ℝ] E} (hy : y ∈ Ω) (hp : ∀ x ∈ Ω, u x ≤ u y + ⟪p, x - y⟫_ℝ)
    (hX : X.IsPositive) :
    (p, X) ∈ TauCeti.PDE.upperSemijet Ω u y := by
  have hX' := (ContinuousLinearMap.isPositive_iff X).mp hX
  refine TauCeti.PDE.upperSemijet_mono_right
    (mem_upperSemijet_zero_of_forall_le_add_inner hy hp) hX'.1 fun v ↦ ?_
  simpa using hX'.2 v

/-- Membership in the upper contact set `TauCeti.PDE.upperContactSet u Ω` is equivalent to the
existence of a global affine supporting function touching `u` from above at `y` on `Ω`. -/
theorem mem_upperContactSet_iff_exists_global_affine_touch {Ω : Set E} {u : E → ℝ} {y : E} :
    y ∈ TauCeti.PDE.upperContactSet u Ω ↔
      y ∈ Ω ∧ ∃ p : E, (∀ x ∈ Ω, u x ≤ u y + ⟪p, x - y⟫_ℝ) ∧
        TauCeti.PDE.TouchesFromAboveOn Ω u (fun x ↦ u y + ⟪p, x - y⟫_ℝ) y := by
  rw [TauCeti.PDE.mem_upperContactSet]
  refine ⟨fun ⟨hy, p, hp⟩ ↦ ⟨hy, p, hp, ?_⟩, fun ⟨hy, p, hp, _⟩ ↦ ⟨hy, p, hp⟩⟩
  rw [TauCeti.PDE.touchesFromAboveOn_iff]
  exact ⟨hy, by simp, eventually_nhdsWithin_of_forall hp⟩

/-- **Upper contact set to viscosity semijet bridge**: every point `y` of the upper contact set
`TauCeti.PDE.upperContactSet u Ω` admits a slope `p` furnishing a global affine upper support,
touching from above on `Ω`, a first-order superjet, a second-order upper semijet `(p, 0)`, and a
second-order lower semijet `(-p, 0)` for `-u`. -/
theorem upperContactSet_implies_viscositySubjet {Ω : Set E} {u : E → ℝ} {y : E}
    (hy : y ∈ TauCeti.PDE.upperContactSet u Ω) :
    ∃ p : E,
      (∀ x ∈ Ω, u x ≤ u y + ⟪p, x - y⟫_ℝ) ∧
      TauCeti.PDE.TouchesFromAboveOn Ω u (fun x ↦ u y + ⟪p, x - y⟫_ℝ) y ∧
      p ∈ firstOrderSuperjet Ω u y ∧
      (p, (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.upperSemijet Ω u y ∧
      (-p, (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.lowerSemijet Ω (-u) y := by
  obtain ⟨hyΩ, p, hp, htouch⟩ := mem_upperContactSet_iff_exists_global_affine_touch.mp hy
  have hjet : (p, (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.upperSemijet Ω u y :=
    mem_upperSemijet_zero_of_forall_le_add_inner hyΩ hp
  have hfirst : p ∈ firstOrderSuperjet Ω u y :=
    mem_firstOrderSuperjet_of_mem_upperSemijet hjet
  have hlow : (-p, (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.lowerSemijet Ω (-u) y := by
    simpa only [neg_zero] using
      TauCeti.PDE.mem_upperSemijet_iff_neg_mem_lowerSemijet.mp hjet
  exact ⟨p, hp, htouch, hfirst, hjet, hlow⟩

/-- For a `C²` function `u` on an open set `Ω` in a real Hilbert space, at every point `y` of the
upper contact set both `(∇ u y, 0)` and `(∇ u y, D²u(y))` belong to `upperSemijet Ω u y`, while
`-D²u(y)` is positive semidefinite. -/
theorem upperContactSet_contDiffOn_superjet_neg_semidef [CompleteSpace E] {Ω : Set E}
    {u : E → ℝ} {y : E} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hy : y ∈ TauCeti.PDE.upperContactSet u Ω) :
    (∇ u y, (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.upperSemijet Ω u y ∧
    (∇ u y, TauCeti.hessianOperator u y) ∈ TauCeti.PDE.upperSemijet Ω u y ∧
    (-TauCeti.hessianOperator u y).IsPositive ∧
    (∀ v : E, ⟪TauCeti.hessianOperator u y v, v⟫_ℝ ≤ 0) := by
  have hdiff : DifferentiableOn ℝ u Ω := hu.differentiableOn (by norm_num)
  obtain ⟨hyΩ, hp⟩ := (TauCeti.PDE.mem_upperContactSet_iff_gradient hΩ hdiff).mp hy
  have hzero : (∇ u y, (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.upperSemijet Ω u y :=
    mem_upperSemijet_zero_of_forall_le_add_inner hyΩ hp
  have hself : TauCeti.PDE.TouchesFromAboveOn Ω u u y := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff]
    exact ⟨hyΩ, rfl, eventually_nhdsWithin_of_forall fun _ _ ↦ le_rfl⟩
  have hhess : (∇ u y, TauCeti.hessianOperator u y) ∈ TauCeti.PDE.upperSemijet Ω u y :=
    TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn (hu.contDiffAt (hΩ.mem_nhds hyΩ)) hself
  have hpos : (-TauCeti.hessianOperator u y).IsPositive :=
    TauCeti.PDE.isPositive_neg_hessianOperator_of_mem_upperContactSet hΩ hu hy
  have hnonpos : ∀ v : E, ⟪TauCeti.hessianOperator u y v, v⟫_ℝ ≤ 0 := fun v ↦ by
    have hv := ((ContinuousLinearMap.isPositive_iff _).mp hpos).2 v
    simpa only [neg_apply, inner_neg_left, neg_nonneg] using hv
  exact ⟨hzero, hhess, hpos, hnonpos⟩

end ContactSemijets

/-! ### Section 2: Uniformly Elliptic Operators, Trace Contraction, and Classical ↔ Viscosity -/

section EllipticOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix–operator trace contraction `tr(A X) = ∑_j (X e_j)ᵀ A e_j` defined via
`TauCeti.PDE.matrixBilinearForm`. -/
def ellipticTraceOp (A : Matrix ι ι ℝ)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  ∑ j : ι, TauCeti.PDE.matrixBilinearForm A (X (EuclideanSpace.single j 1))
    (EuclideanSpace.single j 1)

/-- Definitional unfolding of `ellipticTraceOp`. -/
theorem ellipticTraceOp_def (A : Matrix ι ι ℝ)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ellipticTraceOp A X =
      ∑ j : ι, TauCeti.PDE.matrixBilinearForm A (X (EuclideanSpace.single j 1))
        (EuclideanSpace.single j 1) := by rfl

/-- Coordinate double-sum expansion of `ellipticTraceOp`. -/
theorem ellipticTraceOp_eq_sum (A : Matrix ι ι ℝ)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ellipticTraceOp A X = ∑ i : ι, ∑ j : ι, A i j * X (EuclideanSpace.single j 1) i := by
  rw [ellipticTraceOp_def]
  have hterm : ∀ j : ι,
      TauCeti.PDE.matrixBilinearForm A (X (EuclideanSpace.single j 1))
        (EuclideanSpace.single j 1) =
        ∑ i : ι, A i j * X (EuclideanSpace.single j 1) i := fun j ↦ by
    rw [TauCeti.PDE.matrixBilinearForm_apply]
    have hsing : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j 1 := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hsing, Matrix.mulVec_single_one, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.col_apply, mul_comm]
  simp_rw [hterm]
  exact Finset.sum_comm

@[simp]
theorem ellipticTraceOp_zero (A : Matrix ι ι ℝ) :
    ellipticTraceOp A (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = 0 := by
  simp [ellipticTraceOp_eq_sum]

@[simp]
theorem ellipticTraceOp_add (A : Matrix ι ι ℝ)
    (X Y : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ellipticTraceOp A (X + Y) = ellipticTraceOp A X + ellipticTraceOp A Y := by
  simp only [ellipticTraceOp_eq_sum, add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem ellipticTraceOp_neg (A : Matrix ι ι ℝ)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ellipticTraceOp A (-X) = -ellipticTraceOp A X := by
  simp only [ellipticTraceOp_eq_sum, neg_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp]
theorem ellipticTraceOp_sub (A : Matrix ι ι ℝ)
    (X Y : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ellipticTraceOp A (X - Y) = ellipticTraceOp A X - ellipticTraceOp A Y := by
  rw [sub_eq_add_neg, ellipticTraceOp_add, ellipticTraceOp_neg, ← sub_eq_add_neg]

@[simp]
theorem ellipticTraceOp_smul (A : Matrix ι ι ℝ) (c : ℝ)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ellipticTraceOp A (c • X) = c * ellipticTraceOp A X := by
  simp only [ellipticTraceOp_eq_sum, smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For any symmetric operator `X`, `ellipticTraceOp` depends only on the symmetric part of `A`. -/
theorem ellipticTraceOp_coefficientSymmetricPart {A : Matrix ι ι ℝ}
    {X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hX : X.IsSymmetric) :
    ellipticTraceOp (TauCeti.PDE.coefficientSymmetricPart A) X = ellipticTraceOp A X := by
  have hsymm_entry : ∀ i j : ι,
      X (EuclideanSpace.single j 1) i = X (EuclideanSpace.single i 1) j := fun i j ↦ by
    have h1 : ⟪X (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ =
        X (EuclideanSpace.single j 1) i := by
      simp [EuclideanSpace.inner_single_right]
    have h2 : ⟪X (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        X (EuclideanSpace.single i 1) j := by
      simp [EuclideanSpace.inner_single_right]
    have hsym := hX (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    dsimp only [ContinuousLinearMap.coe_coe] at hsym
    rw [← h1, ← h2, hsym, real_inner_comm]
  rw [ellipticTraceOp_eq_sum, ellipticTraceOp_eq_sum]
  have hsplit :
      ∑ i : ι, ∑ j : ι, TauCeti.PDE.coefficientSymmetricPart A i j *
          X (EuclideanSpace.single j 1) i =
        (∑ i : ι, ∑ j : ι, A i j * X (EuclideanSpace.single j 1) i) / 2 +
          (∑ i : ι, ∑ j : ι, A j i * X (EuclideanSpace.single j 1) i) / 2 := by
    simp only [TauCeti.PDE.coefficientSymmetricPart_apply, add_div, add_mul,
      Finset.sum_add_distrib, Finset.sum_div]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap :
      ∑ i : ι, ∑ j : ι, A j i * X (EuclideanSpace.single j 1) i =
        ∑ i : ι, ∑ j : ι, A i j * X (EuclideanSpace.single j 1) i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hsymm_entry j i]
  rw [hsplit, hswap, add_halves]

/-- Continuity of `ellipticTraceOp A` in the operator argument. -/
theorem continuous_ellipticTraceOp (A : Matrix ι ι ℝ) :
    Continuous (ellipticTraceOp A) := by
  have hfun : ellipticTraceOp A = fun X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦
      ∑ j : ι, (TauCeti.PDE.matrixBilinearForm A).flip (EuclideanSpace.single j 1)
        (X (EuclideanSpace.single j 1)) := by
    ext X
    rw [ellipticTraceOp_def]
    exact Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hfun]
  fun_prop

/-- On a `C²` function, `ellipticTraceOp A` applied to `TauCeti.hessianOperator u y` equals the
classical second-order principal part `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu(y)`. -/
theorem ellipticTraceOp_hessianOperator_eq_sum (A : Matrix ι ι ℝ)
    {u : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u y) :
    ellipticTraceOp A (TauCeti.hessianOperator u y) =
      ∑ i : ι, ∑ j : ι, A i j *
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [ellipticTraceOp_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [TauCeti.hessianOperator_single_apply hu i j]

/-- Trace pairing of a matrix `A` with nonnegative quadratic form against a positive semidefinite
operator `X` is nonnegative (without requiring symmetry of `A`). -/
theorem ellipticTraceOp_nonneg_of_quadraticForm_nonneg {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ)
    {X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hX : X.IsPositive) :
    0 ≤ ellipticTraceOp A X := by
  have hX' := (ContinuousLinearMap.isPositive_iff X).mp hX
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ X (EuclideanSpace.single j 1) i
  have hM_coord : ∀ v : EuclideanSpace ℝ ι,
      ⟪X v, v⟫_ℝ = ∑ i : ι, ∑ j : ι, v i * v j * M i j := fun v ↦ by
    conv_lhs =>
      rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      sum_inner, inner_sum, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
      PiLp.smul_apply, smul_eq_mul, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [M, Matrix.of_apply]
      ring
  have hM : M.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, M]
      have h1 : ⟪X (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          X (EuclideanSpace.single i 1) j := by simp [EuclideanSpace.inner_single_right]
      have h2 : ⟪X (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ =
          X (EuclideanSpace.single j 1) i := by simp [EuclideanSpace.inner_single_right]
      have hsym := hX'.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      dsimp only [ContinuousLinearMap.coe_coe] at hsym
      rw [← h1, ← h2, hsym, real_inner_comm]
    · have hv : 0 ≤ ⟪X (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ := hX'.2 (WithLp.toLp 2 v)
      rw [hM_coord (WithLp.toLp 2 v)] at hv
      have heq : star v ⬝ᵥ (M *ᵥ v) = ∑ i : ι, ∑ j : ι, v i * v j * M i j := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simpa only [heq] using hv
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  have hMv : ∀ i j : ι, M i j = ∑ k : Fin m, v k i * v k j := fun i j ↦ by
    have h := congrFun (congrFun hv i) j
    simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial] using h
  have hkey : ellipticTraceOp A X = ∑ k : Fin m, A.toQuadraticForm' (WithLp.toLp 2 (v k)) := by
    rw [ellipticTraceOp_eq_sum]
    have h1 : ∑ i : ι, ∑ j : ι, A i j * X (EuclideanSpace.single j 1) i =
        ∑ i : ι, ∑ j : ι, A i j * M i j := rfl
    rw [h1]
    simp only [hMv, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc ∑ i : ι, ∑ j : ι, ∑ k : Fin m, A i j * (v k i * v k j)
        = ∑ i : ι, ∑ k : Fin m, ∑ j : ι, A i j * (v k i * v k j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin m, ∑ i : ι, ∑ j : ι, v k i * (A i j * v k j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hkey]
  exact Finset.sum_nonneg fun k _ ↦ hA (WithLp.toLp 2 (v k))

/-- Monotonicity of `ellipticTraceOp A` with respect to the Loewner order on symmetric operators
whenever `A` has nonnegative quadratic form. -/
theorem ellipticTraceOp_mono_of_quadraticForm_nonneg {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ)
    {X Y : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    (hXY : ∀ v : EuclideanSpace ℝ ι, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    ellipticTraceOp A X ≤ ellipticTraceOp A Y := by
  have hpos : (Y - X).IsPositive :=
    (TauCeti.PDE.isPositive_sub_iff_of_isSymmetric hX hY).mpr hXY
  have hnn : 0 ≤ ellipticTraceOp A (Y - X) :=
    ellipticTraceOp_nonneg_of_quadraticForm_nonneg hA hpos
  rw [ellipticTraceOp_sub, sub_nonneg] at hnn
  exact hnn

/-- Second-order linear elliptic operator in Crandall–Ishii–Lions viscosity sign convention:
`F(x, r, p, X) = -tr(a(x) X) - ⟪b(x), p⟫ + c(x) r + f(x)`. -/
def linearEllipticOperator (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  -ellipticTraceOp (a x) X - ⟪b x, p⟫_ℝ + c x * r + f x

/-- Definitional unfolding of `linearEllipticOperator`. -/
theorem linearEllipticOperator_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    linearEllipticOperator a b c f x r p X =
      -ellipticTraceOp (a x) X - ⟪b x, p⟫_ℝ + c x * r + f x := by rfl

@[simp, grind =]
theorem linearEllipticOperator_apply (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    linearEllipticOperator a b c f x r p X =
      -ellipticTraceOp (a x) X - ⟪b x, p⟫_ℝ + c x * r + f x := by rfl

/-- `linearEllipticOperator a b c f` is degenerate elliptic whenever `a x` has nonnegative
quadratic form at every point `x`. -/
theorem isDegenerateElliptic_linearEllipticOperator {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ x, ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (a x).toQuadraticForm' ξ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c f : EuclideanSpace ℝ ι → ℝ) :
    TauCeti.PDE.IsDegenerateElliptic (linearEllipticOperator a b c f) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  intro x r p X Y hX hY hXY
  simp only [linearEllipticOperator_apply]
  linarith [ellipticTraceOp_mono_of_quadraticForm_nonneg (ha x) hX hY hXY]

/-- A globally uniformly elliptic coefficient field yields a degenerate elliptic
`linearEllipticOperator`. -/
theorem isDegenerateElliptic_linearEllipticOperator_of_uniformlyEllipticOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : TauCeti.PDE.UniformlyEllipticOn univ a lam Lam)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c f : EuclideanSpace ℝ ι → ℝ) :
    TauCeti.PDE.IsDegenerateElliptic (linearEllipticOperator a b c f) :=
  isDegenerateElliptic_linearEllipticOperator
    (fun x ξ ↦ ha.quadraticForm_nonneg (mem_univ x) ξ) b c f

/-- **Classical ↔ viscosity subsolution equivalence for uniformly elliptic operators**:
for a `C²` function `u` on an open set `Ω` with coefficients `a` uniformly elliptic on `Ω`,
the classical subsolution inequality, the second-order upper-semijet inequality, and the
`C²`-touching-from-above viscosity subsolution condition are all equivalent. -/
theorem uniformElliptic_classical_is_viscosity {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f u : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
    (hΩ : IsOpen Ω) (ha : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam)
    (hu : ContDiffOn ℝ 2 u Ω) :
    ((∀ x ∈ Ω, -∑ i : ι, ∑ j : ι, a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ⟪b x, ∇ u x⟫_ℝ + c x * u x + f x ≤ 0) ↔
      (∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
        (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x →
        linearEllipticOperator a b c f x (u x) p X ≤ 0)) ∧
    ((∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
        (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x →
        linearEllipticOperator a b c f x (u x) p X ≤ 0) ↔
      (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiffAt ℝ 2 φ x →
        TauCeti.PDE.TouchesFromAboveOn Ω u φ x →
        linearEllipticOperator a b c f x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0)) := by
  have h12 :
      (∀ x ∈ Ω, -∑ i : ι, ∑ j : ι, a x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          ⟪b x, ∇ u x⟫_ℝ + c x * u x + f x ≤ 0) ↔
        (∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
          (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x →
          linearEllipticOperator a b c f x (u x) p X ≤ 0) := by
    refine ⟨fun hcl x hx p X hjet ↦ ?_, fun hvisc x hx ↦ ?_⟩
    · have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
      obtain ⟨rfl, hle⟩ :=
        TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ hcd hjet
      have hXsymm : X.IsSymmetric := (TauCeti.PDE.mem_upperSemijet_iff.mp hjet).2.1
      have hHsymm : (TauCeti.hessianOperator u x).IsSymmetric :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hcd.isSelfAdjoint_hessianOperator
      have htr : ellipticTraceOp (a x) (TauCeti.hessianOperator u x) ≤
          ellipticTraceOp (a x) X :=
        ellipticTraceOp_mono_of_quadraticForm_nonneg (ha.quadraticForm_nonneg hx) hHsymm hXsymm hle
      have hclx := hcl x hx
      rw [← ellipticTraceOp_hessianOperator_eq_sum (a x) hcd] at hclx
      simp only [linearEllipticOperator_apply]
      linarith
    · have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
      have hself : TauCeti.PDE.TouchesFromAboveOn Ω u u x := by
        rw [TauCeti.PDE.touchesFromAboveOn_iff]
        exact ⟨hx, rfl, eventually_nhdsWithin_of_forall fun _ _ ↦ le_rfl⟩
      have hjet := TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hcd hself
      have hv := hvisc x hx (∇ u x) (TauCeti.hessianOperator u x) hjet
      simpa only [linearEllipticOperator_apply,
        ellipticTraceOp_hessianOperator_eq_sum (a x) hcd] using hv
  have h23 :
      (∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
          (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x →
          linearEllipticOperator a b c f x (u x) p X ≤ 0) ↔
        (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiffAt ℝ 2 φ x →
          TauCeti.PDE.TouchesFromAboveOn Ω u φ x →
          linearEllipticOperator a b c f x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0) := by
    refine ⟨fun hvisc x hx φ hφ htouch ↦
      hvisc x hx (∇ φ x) (TauCeti.hessianOperator φ x)
        (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ htouch), fun htouch ↦ ?_⟩
    apply h12.mp
    intro x hx
    have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
    have hself : TauCeti.PDE.TouchesFromAboveOn Ω u u x := by
      rw [TauCeti.PDE.touchesFromAboveOn_iff]
      exact ⟨hx, rfl, eventually_nhdsWithin_of_forall fun _ _ ↦ le_rfl⟩
    have hv := htouch x hx u hcd hself
    simpa only [linearEllipticOperator_apply,
      ellipticTraceOp_hessianOperator_eq_sum (a x) hcd] using hv
  exact ⟨h12, h23⟩

/-- **Classical ↔ viscosity supersolution equivalence for uniformly elliptic operators**. -/
theorem uniformElliptic_classical_supersolution_iff_viscosity {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f u : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
    (hΩ : IsOpen Ω) (ha : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam)
    (hu : ContDiffOn ℝ 2 u Ω) :
    ((∀ x ∈ Ω, 0 ≤ -∑ i : ι, ∑ j : ι, a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ⟪b x, ∇ u x⟫_ℝ + c x * u x + f x) ↔
      (∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
        (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x →
        0 ≤ linearEllipticOperator a b c f x (u x) p X)) ∧
    ((∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
        (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x →
        0 ≤ linearEllipticOperator a b c f x (u x) p X) ↔
      (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiffAt ℝ 2 φ x →
        TauCeti.PDE.TouchesFromBelowOn Ω u φ x →
        0 ≤ linearEllipticOperator a b c f x (u x) (∇ φ x) (TauCeti.hessianOperator φ x))) := by
  have h12 :
      (∀ x ∈ Ω, 0 ≤ -∑ i : ι, ∑ j : ι, a x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          ⟪b x, ∇ u x⟫_ℝ + c x * u x + f x) ↔
        (∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
          (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x →
          0 ≤ linearEllipticOperator a b c f x (u x) p X) := by
    refine ⟨fun hcl x hx p X hjet ↦ ?_, fun hvisc x hx ↦ ?_⟩
    · have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
      obtain ⟨rfl, hle⟩ :=
        TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet hΩ hcd hjet
      have hXsymm : X.IsSymmetric := (TauCeti.PDE.mem_lowerSemijet_iff.mp hjet).2.1
      have hHsymm : (TauCeti.hessianOperator u x).IsSymmetric :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hcd.isSelfAdjoint_hessianOperator
      have htr : ellipticTraceOp (a x) X ≤
          ellipticTraceOp (a x) (TauCeti.hessianOperator u x) :=
        ellipticTraceOp_mono_of_quadraticForm_nonneg (ha.quadraticForm_nonneg hx) hXsymm hHsymm hle
      have hclx := hcl x hx
      rw [← ellipticTraceOp_hessianOperator_eq_sum (a x) hcd] at hclx
      simp only [linearEllipticOperator_apply]
      linarith
    · have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
      have hself : TauCeti.PDE.TouchesFromBelowOn Ω u u x := by
        rw [TauCeti.PDE.touchesFromBelowOn_iff]
        exact ⟨hx, rfl, eventually_nhdsWithin_of_forall fun _ _ ↦ le_rfl⟩
      have hjet := TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hcd hself
      have hv := hvisc x hx (∇ u x) (TauCeti.hessianOperator u x) hjet
      simpa only [linearEllipticOperator_apply,
        ellipticTraceOp_hessianOperator_eq_sum (a x) hcd] using hv
  have h23 :
      (∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
          (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x →
          0 ≤ linearEllipticOperator a b c f x (u x) p X) ↔
        (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiffAt ℝ 2 φ x →
          TauCeti.PDE.TouchesFromBelowOn Ω u φ x →
          0 ≤ linearEllipticOperator a b c f x (u x) (∇ φ x) (TauCeti.hessianOperator φ x)) := by
    refine ⟨fun hvisc x hx φ hφ htouch ↦
      hvisc x hx (∇ φ x) (TauCeti.hessianOperator φ x)
        (TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ htouch), fun htouch ↦ ?_⟩
    apply h12.mp
    intro x hx
    have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
    have hself : TauCeti.PDE.TouchesFromBelowOn Ω u u x := by
      rw [TauCeti.PDE.touchesFromBelowOn_iff]
      exact ⟨hx, rfl, eventually_nhdsWithin_of_forall fun _ _ ↦ le_rfl⟩
    have hv := htouch x hx u hcd hself
    simpa only [linearEllipticOperator_apply,
      ellipticTraceOp_hessianOperator_eq_sum (a x) hcd] using hv
  exact ⟨h12, h23⟩

/-- **Classical ↔ viscosity two-sided solution equivalence for uniformly elliptic operators**. -/
theorem uniformElliptic_classical_solution_iff_viscosity {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f u : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
    (hΩ : IsOpen Ω) (ha : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam)
    (hu : ContDiffOn ℝ 2 u Ω) :
    (∀ x ∈ Ω, -∑ i : ι, ∑ j : ι, a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ⟪b x, ∇ u x⟫_ℝ + c x * u x + f x = 0) ↔
      ((∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
          (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x →
          linearEllipticOperator a b c f x (u x) p X ≤ 0) ∧
        (∀ x ∈ Ω, ∀ (p : EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
          (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x →
          0 ≤ linearEllipticOperator a b c f x (u x) p X)) := by
  have hsub := (uniformElliptic_classical_is_viscosity (b := b) (c := c) (f := f) hΩ ha hu).1
  have hsup :=
    (uniformElliptic_classical_supersolution_iff_viscosity (b := b) (c := c) (f := f) hΩ ha hu).1
  rw [← hsub, ← hsup]
  refine ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).le, fun x hx ↦ (h x hx).ge⟩,
    fun ⟨h1, h2⟩ x hx ↦ le_antisymm (h1 x hx) (h2 x hx)⟩

end EllipticOperators

/-! ### Section 3: ABP Maximum Principle & Global `L^∞` A Priori Bound Viscosity Transfer -/

section ABPTransfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **ABP upper bound for `C²` viscosity subsolutions**: transfers the determinant-weighted
Aleksandrov–Bakelman–Pucci estimate from `TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow`
directly to semijet viscosity subsolutions of `linearEllipticOperator a 0 0 f`. -/
theorem abp_upper_bound_of_viscositySubsolution [Nonempty ι] {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f u : EuclideanSpace ℝ ι → ℝ} {lam Lam m : ℝ}
    {x : EuclideanSpace ℝ ι}
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (ha : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam)
    (ha_symm : ∀ y ∈ Ω, (a y).IsSymm)
    (hvisc : ∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ ι)
      (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (p, X) ∈ TauCeti.PDE.upperSemijet Ω u y →
      linearEllipticOperator a 0 0 f y (u y) p X ≤ 0)
    (hf_lp : MemLp (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet u Ω)))
    (hm : ∀ z ∈ frontier Ω, u z ≤ m) (hx : x ∈ Ω) :
    u x ≤ m + Metric.diam Ω / (Fintype.card ι *
        (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
      (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
        (Fintype.card ι) (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal := by
  have hcl := (uniformElliptic_classical_is_viscosity (b := 0) (c := 0) (f := f) hΩ ha hu).1.mpr
    hvisc
  refine TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow hΩb hΩ hcont hu
    (fun y hy ↦ ha.posDef (TauCeti.PDE.upperContactSet_subset hy)
      (ha_symm y (TauCeti.PDE.upperContactSet_subset hy)))
    (fun y hy ↦ ?_) hf_lp hm hx
  have hyΩ : y ∈ Ω := TauCeti.PDE.upperContactSet_subset hy
  have hcl_y := hcl y hyΩ
  simp only [Pi.zero_apply, inner_zero_left, sub_zero, zero_mul, add_zero] at hcl_y
  linarith

/-- **Uniformly elliptic ABP upper bound for `C²` viscosity subsolutions** with explicit `1 / lam`
factor and clean `MemLp f n (volume.restrict Ω)` regularity on the right-hand side. -/
theorem abp_upper_bound_uniformElliptic_of_viscositySubsolution [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {f u : EuclideanSpace ℝ ι → ℝ} {lam Lam m : ℝ} {x : EuclideanSpace ℝ ι}
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (ha : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam)
    (ha_symm : ∀ y ∈ Ω, (a y).IsSymm)
    (ha_meas : AEStronglyMeasurable a (volume.restrict Ω))
    (hvisc : ∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ ι)
      (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (p, X) ∈ TauCeti.PDE.upperSemijet Ω u y →
      linearEllipticOperator a 0 0 f y (u y) p X ≤ 0)
    (hf_lp : MemLp f (Fintype.card ι) (volume.restrict Ω))
    (hm : ∀ z ∈ frontier Ω, u z ≤ m) (hx : x ∈ Ω) :
    u x ≤ m + Metric.diam Ω / (Fintype.card ι * lam *
        (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
      (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
        (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal := by
  let Γ : Set (EuclideanSpace ℝ ι) := TauCeti.PDE.upperContactSet u Ω
  let n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hΓ_sub : Γ ⊆ Ω := TauCeti.PDE.upperContactSet_subset
  have hΓ_meas : MeasurableSet Γ :=
    TauCeti.PDE.measurableSet_upperContactSet hΩ (hu.of_le (by norm_num))
  have hle_meas : volume.restrict Γ ≤ volume.restrict Ω :=
    Measure.restrict_mono hΓ_sub le_rfl
  have hf_lp_Γ : MemLp f n (volume.restrict Γ) := hf_lp.mono_measure hle_meas
  have hlam_le_det : ∀ y ∈ Ω, lam ≤ (a y).det ^ (n : ℝ)⁻¹ := fun y hy ↦ by
    have hpow : lam ^ n ≤ (a y).det := ha.pow_card_le_det hy (ha_symm y hy)
    have h1 : (lam ^ n) ^ (n : ℝ)⁻¹ ≤ (a y).det ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (pow_nonneg ha.pos.le n) hpow (inv_nonneg.mpr hn_pos.le)
    rw [← Real.rpow_natCast lam n, ← Real.rpow_mul ha.pos.le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at h1
    exact h1
  have hpt : ∀ y ∈ Γ,
      ‖(f y)⁻ / (a y).det ^ (n : ℝ)⁻¹‖ ≤ ‖(lam⁻¹ • fun z ↦ (f z)⁻) y‖ := fun y hy ↦ by
    have hdet : lam ≤ (a y).det ^ (n : ℝ)⁻¹ := hlam_le_det y (hΓ_sub hy)
    have hdet_pos : 0 < (a y).det ^ (n : ℝ)⁻¹ := ha.pos.trans_le hdet
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (negPart_nonneg _) hdet_pos.le),
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ha.pos.le) (negPart_nonneg _)),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha.pos hdet) (negPart_nonneg _)
  have hpt_f : ∀ y ∈ Γ, ‖(f y)⁻ / (a y).det ^ (n : ℝ)⁻¹‖ ≤ ‖lam⁻¹ * f y‖ := fun y hy ↦ by
    refine (hpt y hy).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (negPart_nonneg _), negPart_def]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have haesm_g : AEStronglyMeasurable
      (fun y ↦ (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹) (volume.restrict Γ) :=
    TauCeti.PDE.aestronglyMeasurable_negPart_div_det_rpow
      (ha_meas.mono_measure hle_meas) hf_lp_Γ.aestronglyMeasurable
  have haesm_fneg : AEStronglyMeasurable (fun y ↦ (f y)⁻) (volume.restrict Γ) :=
    (continuous_neg.max continuous_const).comp_aestronglyMeasurable hf_lp_Γ.aestronglyMeasurable
  have hg_lp : MemLp (fun y ↦ (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹) n (volume.restrict Γ) :=
    (hf_lp_Γ.const_mul lam⁻¹).mono haesm_g ((ae_restrict_mem hΓ_meas).mono hpt_f)
  have hbase := abp_upper_bound_of_viscositySubsolution hΩb hΩ hcont hu ha ha_symm hvisc hg_lp hm hx
  have hnorm_le :
      MeasureTheory.eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹) n (volume.restrict Γ) ≤
        ENNReal.ofReal lam⁻¹ *
          MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ) := by
    calc MeasureTheory.eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹) n (volume.restrict Γ)
        ≤ MeasureTheory.eLpNorm (lam⁻¹ • fun y ↦ (f y)⁻) n (volume.restrict Γ) :=
          eLpNorm_mono_ae haesm_g ((ae_restrict_mem hΓ_meas).mono hpt)
      _ = ENNReal.ofReal |lam⁻¹| *
            MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ) := by
          simpa [Real.eNorm_eq_ofReal_abs] using
            eLpNorm_const_smul (lam⁻¹) (fun y ↦ (f y)⁻) n (volume.restrict Γ)
      _ = ENNReal.ofReal lam⁻¹ *
            MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ) := by
          rw [abs_of_nonneg (inv_nonneg.mpr ha.pos.le)]
  have hf_neg_lt_top :
      MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ) < ∞ := by
    refine lt_of_le_of_lt ?_ hf_lp_Γ.eLpNorm_lt_top
    exact eLpNorm_mono haesm_fneg fun y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _), negPart_def]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have htoReal :
      (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹) n
          (volume.restrict Γ)).toReal ≤
        lam⁻¹ * (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ)).toReal := by
    have hmul_ne : ENNReal.ofReal lam⁻¹ *
        MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_neg_lt_top.ne
    have h1 := ENNReal.toReal_mono hmul_ne hnorm_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.pos.le)] at h1
  have hcoeff_nonneg : 0 ≤ Metric.diam Ω / (n *
      (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (n : ℝ)⁻¹) :=
    div_nonneg Metric.diam_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have halg :
      Metric.diam Ω / (n * (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (n : ℝ)⁻¹) *
        (lam⁻¹ * (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ)).toReal) =
      Metric.diam Ω / (n * lam *
          (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (n : ℝ)⁻¹) *
        (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ)).toReal := by
    ring
  calc u x
      ≤ m + Metric.diam Ω / (n *
            (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (n : ℝ)⁻¹) *
          (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (n : ℝ)⁻¹) n
            (volume.restrict Γ)).toReal := hbase
    _ ≤ m + Metric.diam Ω / (n *
            (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (n : ℝ)⁻¹) *
          (lam⁻¹ * (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ)).toReal) := by
        gcongr
    _ = m + Metric.diam Ω / (n * lam *
            (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (n : ℝ)⁻¹) *
          (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict Γ)).toReal := by
        rw [halg]

/-- Domain-norm form of `abp_upper_bound_uniformElliptic_of_viscositySubsolution`, replacing the
contact-set norm of `f⁻` by the full domain `Lⁿ(Ω)` norm of `f`. -/
theorem abp_upper_bound_uniformElliptic_of_viscositySubsolution_domain [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {f u : EuclideanSpace ℝ ι → ℝ} {lam Lam m : ℝ} {x : EuclideanSpace ℝ ι}
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (ha : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam)
    (ha_symm : ∀ y ∈ Ω, (a y).IsSymm)
    (ha_meas : AEStronglyMeasurable a (volume.restrict Ω))
    (hvisc : ∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ ι)
      (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (p, X) ∈ TauCeti.PDE.upperSemijet Ω u y →
      linearEllipticOperator a 0 0 f y (u y) p X ≤ 0)
    (hf_lp : MemLp f (Fintype.card ι) (volume.restrict Ω))
    (hm : ∀ z ∈ frontier Ω, u z ≤ m) (hx : x ∈ Ω) :
    u x ≤ m + Metric.diam Ω / (Fintype.card ι * lam *
        (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
      (MeasureTheory.eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal := by
  have h1 := abp_upper_bound_uniformElliptic_of_viscositySubsolution hΩb hΩ hcont hu ha ha_symm
    ha_meas hvisc hf_lp hm hx
  have hle_meas : volume.restrict (TauCeti.PDE.upperContactSet u Ω) ≤ volume.restrict Ω :=
    Measure.restrict_mono TauCeti.PDE.upperContactSet_subset le_rfl
  have haesm_fneg : AEStronglyMeasurable (fun y ↦ (f y)⁻)
      (volume.restrict (TauCeti.PDE.upperContactSet u Ω)) :=
    (continuous_neg.max continuous_const).comp_aestronglyMeasurable
      (hf_lp.aestronglyMeasurable.mono_measure hle_meas)
  have hle_norm :
      MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
          (volume.restrict (TauCeti.PDE.upperContactSet u Ω)) ≤
        MeasureTheory.eLpNorm f (Fintype.card ι) (volume.restrict Ω) := by
    calc MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
            (volume.restrict (TauCeti.PDE.upperContactSet u Ω))
        ≤ MeasureTheory.eLpNorm f (Fintype.card ι)
            (volume.restrict (TauCeti.PDE.upperContactSet u Ω)) :=
          eLpNorm_mono haesm_fneg fun y ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _), negPart_def]
            exact max_le (neg_le_abs _) (abs_nonneg _)
      _ ≤ MeasureTheory.eLpNorm f (Fintype.card ι) (volume.restrict Ω) :=
          eLpNorm_mono_measure _ hle_meas
  have htoReal :
      (MeasureTheory.eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
          (volume.restrict (TauCeti.PDE.upperContactSet u Ω))).toReal ≤
        (MeasureTheory.eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal :=
    ENNReal.toReal_mono hf_lp.eLpNorm_lt_top.ne hle_norm
  have hcoeff_nonneg : 0 ≤ Metric.diam Ω / (Fintype.card ι * lam *
      (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) :=
    div_nonneg Metric.diam_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha.pos.le)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  exact h1.trans (by gcongr)

/-- **Maximum principle for `C²` viscosity subsolutions** of uniformly elliptic operators with
nonnegative forcing `0 ≤ f` on `Ω` (in particular `f = 0`). -/
theorem viscositySubsolution_maximumPrinciple_of_uniformElliptic [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {f u : EuclideanSpace ℝ ι → ℝ} {lam Lam m : ℝ} {x : EuclideanSpace ℝ ι}
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (ha : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam)
    (ha_symm : ∀ y ∈ Ω, (a y).IsSymm)
    (hf_nonneg : ∀ y ∈ Ω, 0 ≤ f y)
    (hvisc : ∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ ι)
      (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (p, X) ∈ TauCeti.PDE.upperSemijet Ω u y →
      linearEllipticOperator a 0 0 f y (u y) p X ≤ 0)
    (hm : ∀ z ∈ frontier Ω, u z ≤ m) (hx : x ∈ Ω) :
    u x ≤ m := by
  have hΓ_meas : MeasurableSet (TauCeti.PDE.upperContactSet u Ω) :=
    TauCeti.PDE.measurableSet_upperContactSet hΩ (hu.of_le (by norm_num))
  have hae_zero :
      (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) =ᵐ[
        volume.restrict (TauCeti.PDE.upperContactSet u Ω)] 0 := by
    filter_upwards [ae_restrict_mem hΓ_meas] with y hy
    have h0 : (f y)⁻ = 0 :=
      negPart_eq_zero.mpr (hf_nonneg y (TauCeti.PDE.upperContactSet_subset hy))
    simp [h0]
  have hf_lp : MemLp (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (TauCeti.PDE.upperContactSet u Ω)) :=
    (MemLp.zero).ae_eq hae_zero.symm
  have hbase := abp_upper_bound_of_viscositySubsolution hΩb hΩ hcont hu ha ha_symm hvisc hf_lp hm hx
  have hnorm_zero :
      MeasureTheory.eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹)
        (Fintype.card ι) (volume.restrict (TauCeti.PDE.upperContactSet u Ω)) = 0 := by
    rw [eLpNorm_congr_ae hae_zero, eLpNorm_zero]
  simpa only [hnorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] using hbase

/-- **Two-sided ABP `L^∞` a priori bound transferred from viscosity solutions**:
for a `C²` viscosity solution `u` (both upper-semijet subsolution and lower-semijet supersolution)
of `linearEllipticOperator a 0 0 f` on a bounded open set `Ω`, `|u x|` is controlled uniformly by
the boundary supremum and the `Lⁿ(Ω)` norm of `f`. -/
theorem abp_lInfty_bound_viscosityTransfer [Nonempty ι] {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f u : EuclideanSpace ℝ ι → ℝ} {lam Lam m : ℝ}
    {x : EuclideanSpace ℝ ι}
    (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω) (ha : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam)
    (ha_symm : ∀ y ∈ Ω, (a y).IsSymm)
    (ha_meas : AEStronglyMeasurable a (volume.restrict Ω))
    (hf_lp : MemLp f (Fintype.card ι) (volume.restrict Ω))
    (hsub : ∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ ι)
      (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (p, X) ∈ TauCeti.PDE.upperSemijet Ω u y →
      linearEllipticOperator a 0 0 f y (u y) p X ≤ 0)
    (hsup : ∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ ι)
      (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u y →
      0 ≤ linearEllipticOperator a 0 0 f y (u y) p X)
    (hm : ∀ z ∈ frontier Ω, |u z| ≤ m) (hx : x ∈ Ω) :
    |u x| ≤ m + Metric.diam Ω / (Fintype.card ι * lam *
        (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹) *
      (MeasureTheory.eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal := by
  have hup := abp_upper_bound_uniformElliptic_of_viscositySubsolution_domain hΩb hΩ hcont hu ha
    ha_symm ha_meas hsub hf_lp (fun z hz ↦ (abs_le.mp (hm z hz)).2) hx
  have hsub_neg : ∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ ι)
      (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (p, X) ∈ TauCeti.PDE.upperSemijet Ω (-u) y →
      linearEllipticOperator a 0 0 (-f) y ((-u) y) p X ≤ 0 := fun y hy p X hjet ↦ by
    have hlow : (-p, -X) ∈ TauCeti.PDE.lowerSemijet Ω u y := by
      have hjet' : (- -p, - -X) ∈ TauCeti.PDE.upperSemijet Ω (-u) y := by
        simpa only [neg_neg] using hjet
      exact TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet.mpr hjet'
    have hv := hsup y hy (-p) (-X) hlow
    simp only [linearEllipticOperator_apply, Pi.zero_apply, Pi.neg_apply, inner_zero_left,
      sub_zero, zero_mul, add_zero, ellipticTraceOp_neg, neg_neg] at hv ⊢
    linarith
  have hlo := abp_upper_bound_uniformElliptic_of_viscositySubsolution_domain hΩb hΩ hcont.neg
    hu.neg ha ha_symm ha_meas hsub_neg hf_lp.neg
    (fun z hz ↦ by simpa only [Pi.neg_apply] using neg_le.mp (abs_le.mp (hm z hz)).1) hx
  rw [eLpNorm_neg] at hlo
  simp only [Pi.neg_apply] at hlo
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- **Pointwise upgrade of Stampacchia global `L^∞` weak-solution boundedness**:
any continuous representative `u_rep` of a Dirichlet weak solution `u ∈ H¹₀(Ω)` satisfies the
scale-invariant `TauCeti.PDE.exists_ae_abs_value_le_mul_div_mul_rpow` bound at every point
`x ∈ Ω`. -/
theorem globalBoundedness_pointwise_of_continuousOn [Nonempty ι] {r : ℝ≥0} (hr : 1 < r)
    (hrn : (Fintype.card ι : ℝ) < 2 * r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam gamma : ℝ}
      {f u_rep : EuclideanSpace ℝ ι → ℝ} {u : TauCeti.W1p0 volume Omega 2},
      volume (Omega : Set (EuclideanSpace ℝ ι)) ≠ ∞ →
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (volume.restrict Omega) →
      AEStronglyMeasurable c (volume.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (volume.restrict Omega) →
      (∀ v : TauCeti.W1p0 volume Omega 2,
        TauCeti.PDE.energyFormH1 a 0 c (u : TauCeti.W1p volume Omega 2)
          (v : TauCeti.W1p volume Omega 2) =
          ∫ x in Omega, f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) →
      ContinuousOn u_rep Omega →
      u_rep =ᵐ[volume.restrict Omega] TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) →
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |u_rep x| ≤
        C * (MeasureTheory.eLpNorm f r (volume.restrict Omega)).toReal / lam *
          volume.real (Omega : Set (EuclideanSpace ℝ ι)) ^
            (2 / (Fintype.card ι : ℝ) - (r : ℝ)⁻¹) := by
  obtain ⟨C, hC, hmain⟩ :=
    TauCeti.PDE.exists_ae_abs_value_le_mul_div_mul_rpow (ι := ι) (mu := volume) hr hrn
  refine ⟨C, hC, fun {Omega a c lam Lam gamma f u_rep u} hΩ ha_ell ha hc hc_bound hc_nn hf hsol
      hcont hae x hx ↦ ?_⟩
  let M : ℝ := C * (MeasureTheory.eLpNorm f r (volume.restrict Omega)).toReal / lam *
    volume.real (Omega : Set (EuclideanSpace ℝ ι)) ^ (2 / (Fintype.card ι : ℝ) - (r : ℝ)⁻¹)
  have hae_rep : ∀ᵐ y ∂volume.restrict Omega, |u_rep y| ≤ M := by
    filter_upwards [hae, hmain hΩ ha_ell ha hc hc_bound hc_nn hf hsol] with y hy_eq hy_le
    rwa [hy_eq]
  by_contra hgt
  push Not at hgt
  have hopen : IsOpen ((Omega : Set (EuclideanSpace ℝ ι)) ∩ {y | M < |u_rep y|}) :=
    hcont.abs.isOpen_inter_preimage Omega.isOpen isOpen_Ioi
  have hmem : x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ {y | M < |u_rep y|} := ⟨hx, hgt⟩
  have hpos : 0 < volume ((Omega : Set (EuclideanSpace ℝ ι)) ∩ {y | M < |u_rep y|}) :=
    hopen.measure_pos volume ⟨x, hmem⟩
  have hzero : volume ((Omega : Set (EuclideanSpace ℝ ι)) ∩ {y | M < |u_rep y|}) = 0 := by
    have hsub : (Omega : Set (EuclideanSpace ℝ ι)) ∩ {y | M < |u_rep y|} ⊆
        {y | ¬ |u_rep y| ≤ M} := fun y hy ↦ not_le.mpr hy.2
    have hmeas_zero : volume.restrict Omega {y | ¬ |u_rep y| ≤ M} = 0 := by
      simpa only [ae_iff] using hae_rep
    have hle : volume.restrict Omega ((Omega : Set (EuclideanSpace ℝ ι)) ∩ {y | M < |u_rep y|}) ≤
        volume.restrict Omega {y | ¬ |u_rep y| ≤ M} := measure_mono hsub
    have hset : ((Omega : Set (EuclideanSpace ℝ ι)) ∩ {y | M < |u_rep y|}) ∩ Omega =
        (Omega : Set (EuclideanSpace ℝ ι)) ∩ {y | M < |u_rep y|} := by
      ext z; simp
    rw [Measure.restrict_apply hopen.measurableSet, hset] at hle
    exact le_antisymm (hle.trans_eq hmeas_zero) bot_le
  exact hpos.ne' hzero

end ABPTransfer

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for the elliptic contact and ABP viscosity transfer bridge**:
on the unit ball `B(0, 1) ⊆ ℝ¹` with `a ≡ 1`, `u(x) = 1 - ‖x‖²`, and `f ≡ -2`, all hypotheses of
`abp_lInfty_bound_viscosityTransfer` hold simultaneously, `0` lies in the upper contact set, and
the transferred ABP bound applies non-vacuously at `x = 0` where `u(0) = 1`. -/
theorem elliptic_abp_quadratic_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ -2
    TauCeti.PDE.UniformlyEllipticOn Ω a 1 1 ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ TauCeti.PDE.upperContactSet u Ω ∧
    (∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ (Fin 1))
      (X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      (p, X) ∈ TauCeti.PDE.upperSemijet Ω u y →
      linearEllipticOperator a 0 0 f y (u y) p X ≤ 0) ∧
    (∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ (Fin 1))
      (X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u y →
      0 ≤ linearEllipticOperator a 0 0 f y (u y) p X) ∧
    (∀ z ∈ frontier Ω, |u z| ≤ 0) ∧
    u 0 = 1 ∧
    |u 0| ≤ 0 + Metric.diam Ω / (Fintype.card (Fin 1) * (1 : ℝ) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal ^
          (Fintype.card (Fin 1) : ℝ)⁻¹) *
      (MeasureTheory.eLpNorm f (Fintype.card (Fin 1)) (volume.restrict Ω)).toReal := by
  intro Ω a u f
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩb : Bornology.IsBounded Ω := Metric.isBounded_ball
  have ha : TauCeti.PDE.UniformlyEllipticOn Ω a 1 1 :=
    TauCeti.PDE.uniformlyEllipticOn_const_one_one Ω
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := by simp [Ω]
  have hcontact : (0 : EuclideanSpace ℝ (Fin 1)) ∈ TauCeti.PDE.upperContactSet u Ω := by
    rw [TauCeti.PDE.mem_upperContactSet]
    refine ⟨h0_mem, 0, fun x _ ↦ ?_⟩
    simp only [u, norm_zero, sq, mul_zero, sub_zero, inner_zero_left, add_zero, sub_le_self_iff]
    exact mul_self_nonneg ‖x‖
  have hu_cd : ContDiff ℝ 2 u :=
    contDiff_const.sub (contDiff_id.norm_sq ℝ)
  have hu_fderiv : ∀ y : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ u y = (-2 : ℝ) • innerSL ℝ y := fun y ↦ by
    have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ y) y := by
      have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
      have h' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) _ y :=
        h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      refine h'.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
      rw [real_inner_comm y v]; ring
    have hsub := (hasFDerivAt_const (1 : ℝ) y).sub hsq
    refine hsub.fderiv.trans ?_
    ext v; simp
  have hu_fderiv2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fderiv ℝ u) y = (-2 : ℝ) • innerSL ℝ := fun y ↦ by
    have hfun : fderiv ℝ u = (-2 : ℝ) • innerSL ℝ := funext hu_fderiv
    rw [hfun]
    exact (((-2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).hasFDerivAt).fderiv
  have hcl : ∀ y ∈ Ω, -∑ i : Fin 1, ∑ j : Fin 1, a y i j *
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      ⟪(0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) y, ∇ u y⟫_ℝ +
      (0 : EuclideanSpace ℝ (Fin 1) → ℝ) y * u y + f y = 0 := fun y _ ↦ by
    rw [hu_fderiv2 y]
    simp only [a, f, smul_apply, smul_eq_mul, Pi.zero_apply, inner_zero_left, sub_zero, zero_mul,
      add_zero, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, neg_mul, neg_neg]
    rw [innerSL_apply_apply ℝ]
    simp
  obtain ⟨hsub, hsup⟩ :=
    (uniformElliptic_classical_solution_iff_viscosity (b := 0) (c := 0) (f := f) hΩ ha
      hu_cd.contDiffOn).mp hcl
  have hbdry : ∀ z ∈ frontier Ω, |u z| ≤ 0 := fun z hz ↦ by
    have hz_sphere : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      have hfr : frontier Ω ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
        simpa [Ω] using frontier_ball_subset_sphere (x := (0 : EuclideanSpace ℝ (Fin 1))) (ε := 1)
      exact hfr hz
    rw [Metric.mem_sphere, dist_zero_right] at hz_sphere
    simp [u, hz_sphere]
  have hf_lp : MemLp f (Fintype.card (Fin 1)) (volume.restrict Ω) := by
    have hfin : volume Ω < ∞ := measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
    exact memLp_const (-2 : ℝ)
  have habp := abp_lInfty_bound_viscosityTransfer hΩb hΩ hu_cd.continuous.continuousOn
    hu_cd.contDiffOn ha (fun _ _ ↦ Matrix.isSymm_one) aestronglyMeasurable_const hf_lp
    hsub hsup hbdry h0_mem
  refine ⟨ha, hcontact, hsub, hsup, hbdry, by simp [u], habp⟩

/-- **Sharpness witness**: dropping nonnegativity of the coefficient quadratic form breaks
degenerate ellipticity (`a ≡ -1` is not degenerate elliptic). -/
theorem not_isDegenerateElliptic_neg_one :
    ¬TauCeti.PDE.IsDegenerateElliptic
      (linearEllipticOperator
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ -(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 0) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  push Not
  refine ⟨0, 0, 0, 0, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)),
    fun v w ↦ by simp, fun v w ↦ by simp, fun v ↦ by simp, ?_⟩
  simp [linearEllipticOperator_apply, ellipticTraceOp_eq_sum]

/-- **Separation witness**: the strictly convex function `x ↦ ‖x‖²` has empty upper contact set on
the open unit ball `B(0, 1) ⊆ ℝ¹`. -/
theorem upperContactSet_norm_sq_ball_eq_empty :
    TauCeti.PDE.upperContactSet (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
      (Metric.ball 0 1) = ∅ := by
  ext y
  simp only [mem_empty_iff_false, iff_false]
  intro hy
  rw [TauCeti.PDE.mem_upperContactSet] at hy
  rcases hy with ⟨hy_ball, p, hp⟩
  rw [Metric.mem_ball, dist_zero_right] at hy_ball
  let t : ℝ := (1 - ‖y‖) / 2
  have ht : 0 < t := by dsimp only [t]; linarith
  let v : EuclideanSpace ℝ (Fin 1) := t • EuclideanSpace.single (0 : Fin 1) 1
  have hv_norm : ‖v‖ = t := by
    simp [v, norm_smul, Real.norm_of_nonneg ht.le]
  have hplus : y + v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖y + v‖ ≤ ‖y‖ + ‖v‖ := norm_add_le y v
      _ = ‖y‖ + t := by rw [hv_norm]
      _ < 1 := by dsimp only [t]; linarith
  have hminus : y - v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖y - v‖ ≤ ‖y‖ + ‖v‖ := norm_sub_le y v
      _ = ‖y‖ + t := by rw [hv_norm]
      _ < 1 := by dsimp only [t]; linarith
  have h1 := hp (y + v) hplus
  have h2 := hp (y - v) hminus
  have hpar : ‖y + v‖ ^ 2 + ‖y - v‖ ^ 2 = 2 * ‖y‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ y v
    nlinarith
  have hsub1 : y + v - y = v := by abel
  have hsub2 : y - v - y = -v := by abel
  rw [hsub1] at h1
  rw [hsub2, inner_neg_right] at h2
  have hv_pos : 0 < ‖v‖ ^ 2 := by rw [hv_norm]; exact sq_pos_of_pos ht
  linarith

end Witnesses

end PDE.ViscosityInterop
