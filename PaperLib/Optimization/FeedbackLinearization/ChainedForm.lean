/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FeedbackLinearization.NormalForm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Three-State Chained Form and Li–Respondek State-Flatness Equivalence

Differential-geometric theory of two-input driftless control-affine systems
$\dot{x} = u_0 g_1(x) + u_1 g_2(x)$ and local equivalence to the canonical three-state chained
form on real normed vector spaces, following Murray and Sastry (*IEEE Trans. Autom. Control* 38,
700–716, 1993), Martin and Rouchon (*Math. Control Signals Systems* 7, 235–254, 1994), Li and
Respondek (*IFAC Proceedings Volumes* 43, 683–688, 2010), and Nijmeijer and van der Schaft
(*Nonlinear Dynamical Control Systems*, Springer, 1990).

## Main declarations

* `Dynamics.driftlessTwoInput`, `Dynamics.driftlessTwoInput_def`,
  `Dynamics.driftlessTwoInput_apply`, `Dynamics.hasDerivAt_comp_driftlessTwoInput`,
  `Dynamics.IsSecondInputDecoupledOn`, `Dynamics.isSecondInputDecoupledOn_def`,
  `Dynamics.isSecondInputDecoupledOn_iff`,
  `Dynamics.hasDerivAt_output_of_isSecondInputDecoupledOn`,
  `Dynamics.lieDeriv_second_lieDeriv_first_eq_neg_lieBracket`.
* `Dynamics.flatnessLieMatrix`, `Dynamics.flatnessLieMatrix_def`,
  `Dynamics.flatnessLieMatrix_apply_zero`, `Dynamics.flatnessLieMatrix_apply_one`,
  `Dynamics.det_flatnessLieMatrix_eq`, `Dynamics.lieDeriv_second_slope_eq_neg_det_div_sq`.
* `Dynamics.chainedFormField₁`, `Dynamics.chainedFormField₁_def`,
  `Dynamics.chainedFormField₁_apply_zero`, `Dynamics.chainedFormField₁_apply_one`,
  `Dynamics.chainedFormField₁_apply_two`, `Dynamics.chainedFormField₂`,
  `Dynamics.chainedFormField₂_def`, `Dynamics.chainedFormField₂_apply_zero`,
  `Dynamics.chainedFormField₂_apply_one`, `Dynamics.chainedFormField₂_apply_two`,
  `Dynamics.chainedFormOutput`,
  `Dynamics.lieBracket_chainedFormField`, `Dynamics.isSecondInputDecoupledOn_chainedForm`,
  `Dynamics.lieDeriv_chainedFormField₁_output_zero`,
  `Dynamics.lieDeriv_chainedFormField₁_output_one`,
  `Dynamics.lieDeriv_chainedFormField₂_output_zero`,
  `Dynamics.lieDeriv_chainedFormField₂_output_one`,
  `Dynamics.lieDeriv_lieBracket_chainedForm_output_zero`,
  `Dynamics.lieDeriv_lieBracket_chainedForm_output_one`,
  `Dynamics.det_flatnessLieMatrix_chainedForm`.
* `Dynamics.IsLiRespondekFlatOutputAt`, `Dynamics.IsChainedFormEquivalentAt`,
  `Dynamics.isLiRespondekFlatOutputAt_iff_det_ne_zero`,
  `Dynamics.isChainedFormEquivalentAt_of_det_ne_zero`,
  `Dynamics.det_ne_zero_of_isChainedFormEquivalentAt`,
  `Dynamics.isChainedFormEquivalentAt_iff_det_ne_zero`,
  `Dynamics.isChainedFormEquivalentAt_iff_isLiRespondekFlatOutputAt`.
* `Dynamics.involutiveTwoInputField₁`, `Dynamics.involutiveTwoInputField₁_def`,
  `Dynamics.isLiRespondekFlatOutputAt_chainedForm`,
  `Dynamics.isChainedFormEquivalentAt_chainedForm`, `Dynamics.involutiveTwoInput_sharpness`.
-/

public section

open Filter
open scoped ContDiff Manifold Matrix Topology

namespace Dynamics

/-! ### 1. Two-Input Driftless Control-Affine Systems and Second-Input Decoupling -/

section DriftlessTwoInput

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two-input driftless control-affine vector field `u 0 • g₁ x + u 1 • g₂ x` evaluated at
control `u : Fin 2 → ℝ` and state `x : E`. -/
def driftlessTwoInput (g₁ g₂ : E → E) (u : Fin 2 → ℝ) (x : E) : E :=
  u 0 • g₁ x + u 1 • g₂ x

/-- Unapplied function-level characterization of `Dynamics.driftlessTwoInput`. -/
theorem driftlessTwoInput_def (g₁ g₂ : E → E) (u : Fin 2 → ℝ) :
    driftlessTwoInput g₁ g₂ u = fun x ↦ u 0 • g₁ x + u 1 • g₂ x := by rfl

/-- Pointwise evaluation of `Dynamics.driftlessTwoInput`. -/
@[simp, grind =]
theorem driftlessTwoInput_apply (g₁ g₂ : E → E) (u : Fin 2 → ℝ) (x : E) :
    driftlessTwoInput g₁ g₂ u x = u 0 • g₁ x + u 1 • g₂ x := by rfl

/-- Chain rule along a two-input driftless trajectory `x'(t) = u 0 • g₁(x t) + u 1 • g₂(x t)`. -/
theorem hasDerivAt_comp_driftlessTwoInput {g₁ g₂ : E → E} {φ : E → F} {x : ℝ → E}
    {u : Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (driftlessTwoInput g₁ g₂ u (x t)) t)
    (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivAt (fun s ↦ φ (x s))
      (u 0 • lieDeriv g₁ φ (x t) + u 1 • lieDeriv g₂ φ (x t)) t := by
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, driftlessTwoInput_apply, lieDeriv_def, map_add, map_smul]
    using hcomp

/-- A two-component output `φ : E → Fin 2 → ℝ` is decoupled from the second control vector field
`g₂` on `U ⊆ E` if both scalar components have zero Lie derivative along `g₂` throughout `U`. -/
def IsSecondInputDecoupledOn (g₂ : E → E) (φ : E → Fin 2 → ℝ) (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ i : Fin 2, lieDeriv g₂ (fun y ↦ φ y i) x = 0

/-- Propositional unfolding of `Dynamics.IsSecondInputDecoupledOn`. -/
theorem isSecondInputDecoupledOn_def (g₂ : E → E) (φ : E → Fin 2 → ℝ) (U : Set E) :
    IsSecondInputDecoupledOn g₂ φ U =
      (∀ x ∈ U, ∀ i : Fin 2, lieDeriv g₂ (fun y ↦ φ y i) x = 0) := by rfl

/-- Equivalence characterization of `Dynamics.IsSecondInputDecoupledOn`. -/
@[simp, grind =]
theorem isSecondInputDecoupledOn_iff {g₂ : E → E} {φ : E → Fin 2 → ℝ} {U : Set E} :
    IsSecondInputDecoupledOn g₂ φ U ↔
      ∀ x ∈ U, ∀ i : Fin 2, lieDeriv g₂ (fun y ↦ φ y i) x = 0 := by rfl

/-- Under `IsSecondInputDecoupledOn g₂ φ U`, each output component along a driftless trajectory
satisfies `(φ (x s) i)'(t) = u 0 * L_{g₁} φᵢ(x t)` whenever `x t ∈ U`. -/
theorem hasDerivAt_output_of_isSecondInputDecoupledOn
    {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {U : Set E}
    (hdec : IsSecondInputDecoupledOn g₂ φ U) {x : ℝ → E} {u : Fin 2 → ℝ} {t : ℝ}
    (hxU : x t ∈ U) (hx : HasDerivAt x (driftlessTwoInput g₁ g₂ u (x t)) t)
    {i : Fin 2} (hφ : DifferentiableAt ℝ (fun y ↦ φ y i) (x t)) :
    HasDerivAt (fun s ↦ φ (x s) i) (u 0 * lieDeriv g₁ (fun y ↦ φ y i) (x t)) t := by
  have hd := hasDerivAt_comp_driftlessTwoInput hx hφ
  rw [isSecondInputDecoupledOn_iff.mp hdec (x t) hxU i, smul_zero, add_zero, smul_eq_mul] at hd
  exact hd

/-- On an open set `U` where `L_{g₂} φᵢ = 0`, the mixed Lie derivative satisfies
`L_{g₂}(L_{g₁} φᵢ)(x) = -L_{[g₁, g₂]} φᵢ(x)`. -/
theorem lieDeriv_second_lieDeriv_first_eq_neg_lieBracket
    {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {U : Set E} {x : E} {n : ℕ∞ω} {i : Fin 2}
    (hU : IsOpen U) (hx : x ∈ U) (hdec : IsSecondInputDecoupledOn g₂ φ U)
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x)
    (hφ : ContDiffAt ℝ n (fun y ↦ φ y i) x) (hn : (2 : ℕ∞ω) ≤ n) :
    lieDeriv g₂ (lieDeriv g₁ (fun y ↦ φ y i)) x =
      -lieDeriv (lieBracket g₁ g₂) (fun y ↦ φ y i) x := by
  have hcomm := lieDeriv_lieBracket_eq hg₁ hg₂ hφ hn
  have hev : lieDeriv g₂ (fun y ↦ φ y i) =ᶠ[𝓝 x] (0 : E → ℝ) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦
      isSecondInputDecoupledOn_iff.mp hdec y hy i
  have hzero : lieDeriv g₁ (lieDeriv g₂ (fun y ↦ φ y i)) x = 0 := by
    simp [lieDeriv_def, hev.fderiv_eq]
  rw [hzero, zero_sub, neg_eq_iff_eq_neg] at hcomm
  exact hcomm

end DriftlessTwoInput

/-! ### 2. Flatness Lie Matrix and Slope-Quotient Lie Derivative -/

section FlatnessLieMatrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $2 \times 2$ flatness Lie matrix whose columns are the Lie derivatives of the two output
components along `g₁` and `lieBracket g₁ g₂` at `x`. -/
noncomputable def flatnessLieMatrix (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x : E) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (lieDeriv g₁ (fun y ↦ φ y i) x)
      (fun _ ↦ lieDeriv (lieBracket g₁ g₂) (fun y ↦ φ y i) x) j

/-- Matrix-constructor unfolding of `Dynamics.flatnessLieMatrix`. -/
theorem flatnessLieMatrix_def (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x : E) :
    flatnessLieMatrix g₁ g₂ φ x =
      Matrix.of fun i j ↦
        Fin.cases (lieDeriv g₁ (fun y ↦ φ y i) x)
          (fun _ ↦ lieDeriv (lieBracket g₁ g₂) (fun y ↦ φ y i) x) j := by rfl

/-- First column of `Dynamics.flatnessLieMatrix`. -/
@[simp, grind =]
theorem flatnessLieMatrix_apply_zero (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x : E) (i : Fin 2) :
    flatnessLieMatrix g₁ g₂ φ x i 0 = lieDeriv g₁ (fun y ↦ φ y i) x := by rfl

/-- Second column of `Dynamics.flatnessLieMatrix`. -/
@[simp, grind =]
theorem flatnessLieMatrix_apply_one (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x : E) (i : Fin 2) :
    flatnessLieMatrix g₁ g₂ φ x i 1 = lieDeriv (lieBracket g₁ g₂) (fun y ↦ φ y i) x := by rfl

/-- Explicit $2 \times 2$ determinant formula for `Dynamics.flatnessLieMatrix`. -/
theorem det_flatnessLieMatrix_eq (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x : E) :
    (flatnessLieMatrix g₁ g₂ φ x).det =
      lieDeriv g₁ (fun y ↦ φ y 0) x * lieDeriv (lieBracket g₁ g₂) (fun y ↦ φ y 1) x -
        lieDeriv (lieBracket g₁ g₂) (fun y ↦ φ y 0) x * lieDeriv g₁ (fun y ↦ φ y 1) x := by
  rw [Matrix.det_fin_two]
  simp only [flatnessLieMatrix_apply_zero, flatnessLieMatrix_apply_one]

private lemma lieDeriv_div_of_differentiableAt
    {V : E → E} {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (ha₀ : a x ≠ 0) :
    lieDeriv V (fun y ↦ b y / a y) x =
      (lieDeriv V b x * a x - b x * lieDeriv V a x) / (a x) ^ 2 := by
  let q : E → ℝ := fun y ↦ b y / a y
  have hq : DifferentiableAt ℝ q x := by
    have heq : q = fun y ↦ b y * (a y)⁻¹ := funext fun y ↦ div_eq_mul_inv (b y) (a y)
    rw [heq]
    exact hb.mul (ha.inv ha₀)
  have hev : (fun y ↦ q y * a y) =ᶠ[𝓝 x] b := by
    have hmem : {y : E | a y ≠ 0} ∈ 𝓝 x :=
      ha.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds ha₀)
    exact Filter.eventuallyEq_of_mem hmem fun y hy ↦ div_mul_cancel₀ (b y) hy
  have hprod : lieDeriv V b x = lieDeriv V q x * a x + q x * lieDeriv V a x := by
    have heq_f : lieDeriv V (fun y ↦ q y * a y) x = lieDeriv V b x := by
      rw [lieDeriv_def, lieDeriv_def, hev.fderiv_eq]
    rw [← heq_f, lieDeriv_fun_mul hq ha]
  have hsol : lieDeriv V q x * a x = lieDeriv V b x - (b x / a x) * lieDeriv V a x := by
    dsimp only [q] at hprod
    linarith
  change lieDeriv V q x = _
  field_simp [ha₀]
  have hmul : lieDeriv V q x * a x ^ 2 = (lieDeriv V q x * a x) * a x := by ring
  rw [hmul, hsol]
  field_simp [ha₀]

/-- **Slope-quotient Lie derivative identity**: on an open set `U` where `φ` is decoupled from
`g₂`, differentiating the output-slope ratio `y ↦ L_{g₁} φ₁(y) / L_{g₁} φ₀(y)` along `g₂` yields
`-(flatnessLieMatrix g₁ g₂ φ x).det / (L_{g₁} φ₀(x)) ^ 2` wherever `L_{g₁} φ₀(x) ≠ 0`. -/
theorem lieDeriv_second_slope_eq_neg_det_div_sq
    {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {U : Set E} {x : E} {n m : ℕ∞ω}
    (hU : IsOpen U) (hx : x ∈ U) (hdec : IsSecondInputDecoupledOn g₂ φ U)
    (hg₁ : ContDiffOn ℝ n g₁ U) (hg₂ : DifferentiableAt ℝ g₂ x)
    (hφ : ∀ i : Fin 2, ContDiffOn ℝ m (fun y ↦ φ y i) U)
    (hn : (1 : ℕ∞ω) ≤ n) (hm : (2 : ℕ∞ω) ≤ m)
    (ha₀ : lieDeriv g₁ (fun y ↦ φ y 0) x ≠ 0) :
    lieDeriv g₂ (fun y ↦ lieDeriv g₁ (fun z ↦ φ z 1) y / lieDeriv g₁ (fun z ↦ φ z 0) y) x =
      -(flatnessLieMatrix g₁ g₂ φ x).det / (lieDeriv g₁ (fun y ↦ φ y 0) x) ^ 2 := by
  have hg₁_diff : DifferentiableAt ℝ g₁ x :=
    (hg₁.contDiffAt (hU.mem_nhds hx)).differentiableAt
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))
  have hφ0_cd : ContDiffAt ℝ m (fun y ↦ φ y 0) x := (hφ 0).contDiffAt (hU.mem_nhds hx)
  have hφ1_cd : ContDiffAt ℝ m (fun y ↦ φ y 1) x := (hφ 1).contDiffAt (hU.mem_nhds hx)
  have ha_diff : DifferentiableAt ℝ (lieDeriv g₁ (fun z ↦ φ z 0)) x :=
    differentiableAt_lieDeriv hg₁_diff hφ0_cd hm
  have hb_diff : DifferentiableAt ℝ (lieDeriv g₁ (fun z ↦ φ z 1)) x :=
    differentiableAt_lieDeriv hg₁_diff hφ1_cd hm
  have h0 := lieDeriv_second_lieDeriv_first_eq_neg_lieBracket hU hx hdec hg₁_diff hg₂ hφ0_cd hm
  have h1 := lieDeriv_second_lieDeriv_first_eq_neg_lieBracket hU hx hdec hg₁_diff hg₂ hφ1_cd hm
  rw [lieDeriv_div_of_differentiableAt ha_diff hb_diff ha₀, h0, h1, det_flatnessLieMatrix_eq]
  ring

end FlatnessLieMatrix

/-! ### 3. Canonical Three-State Chained Form on `EuclideanSpace ℝ (Fin 3)` -/

section CanonicalChainedForm

/-- First input vector field `b₁(z) = (1, z₂, 0)` of the canonical three-state chained form on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def chainedFormField₁ (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, z 2, 0]

/-- Unapplied function-level characterization of `Dynamics.chainedFormField₁`. -/
theorem chainedFormField₁_def :
    chainedFormField₁ = fun z : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![1, z 2, 0] := by rfl

/-- Pointwise evaluation of `Dynamics.chainedFormField₁`. -/
@[simp, grind =]
theorem chainedFormField₁_apply (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₁ z = WithLp.toLp 2 ![1, z 2, 0] := by rfl

/-- Zeroth coordinate of `chainedFormField₁ z`. -/
theorem chainedFormField₁_apply_zero (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₁ z 0 = 1 := by rfl

/-- First coordinate of `chainedFormField₁ z`. -/
theorem chainedFormField₁_apply_one (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₁ z 1 = z 2 := by rfl

/-- Second coordinate of `chainedFormField₁ z`. -/
theorem chainedFormField₁_apply_two (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₁ z 2 = 0 := by rfl

/-- Second input vector field `b₂(z) = (0, 0, 1)` of the canonical three-state chained form on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def chainedFormField₂ (_ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- Unapplied function-level characterization of `Dynamics.chainedFormField₂`. -/
theorem chainedFormField₂_def :
    chainedFormField₂ = fun _ : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![0, 0, 1] := by rfl

/-- Pointwise evaluation of `Dynamics.chainedFormField₂`. -/
@[simp, grind =]
theorem chainedFormField₂_apply (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₂ z = WithLp.toLp 2 ![0, 0, 1] := by rfl

/-- Zeroth coordinate of `chainedFormField₂ z`. -/
theorem chainedFormField₂_apply_zero (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₂ z 0 = 0 := by rfl

/-- First coordinate of `chainedFormField₂ z`. -/
theorem chainedFormField₂_apply_one (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₂ z 1 = 0 := by rfl

/-- Second coordinate of `chainedFormField₂ z`. -/
theorem chainedFormField₂_apply_two (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₂ z 2 = 1 := by rfl

/-- Canonical flat output `h(z) = (z₀, z₁)` of the three-state chained form. -/
def chainedFormOutput (z : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  ![z 0, z 1]

/-- Unapplied function-level characterization of `Dynamics.chainedFormOutput`. -/
theorem chainedFormOutput_def :
    chainedFormOutput = fun z : EuclideanSpace ℝ (Fin 3) ↦ ![z 0, z 1] := by rfl

/-- Pointwise evaluation of `Dynamics.chainedFormOutput`. -/
@[simp, grind =]
theorem chainedFormOutput_apply (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormOutput z = ![z 0, z 1] := by rfl

/-- Zeroth component of `chainedFormOutput z`. -/
@[simp]
theorem chainedFormOutput_apply_zero (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormOutput z 0 = z 0 := by rfl

/-- First component of `chainedFormOutput z`. -/
@[simp]
theorem chainedFormOutput_apply_one (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormOutput z 1 = z 1 := by rfl

private lemma hasFDerivAt_euclideanSpace_proj (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

private lemma contDiff_euclideanSpace_mk {n : ℕ∞ω} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fin 3 → E → ℝ}
    (hf : ∀ i : Fin 3, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ (WithLp.toLp 2 (fun i ↦ f i x) : EuclideanSpace ℝ (Fin 3))) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr hf)

private lemma contDiffOn_euclideanSpace_mk {n : ℕ∞ω} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : Fin 3 → E → ℝ}
    (hf : ∀ i : Fin 3, ContDiffOn ℝ n (f i) s) :
    ContDiffOn ℝ n (fun x ↦ (WithLp.toLp 2 (fun i ↦ f i x) : EuclideanSpace ℝ (Fin 3))) s :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr hf)

private lemma hasFDerivAt_euclideanSpace_mk {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fin 3 → E → ℝ} {f' : Fin 3 → (E →L[ℝ] ℝ)}
    {x : E} (hf : ∀ i : Fin 3, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ (WithLp.toLp 2 (fun i ↦ f i y) : EuclideanSpace ℝ (Fin 3)))
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm :
          (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (ContinuousLinearMap.pi f')) x :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm :
    (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp x (hasFDerivAt_pi.mpr hf)

private lemma lieDeriv_euclideanSpace_coord
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv V (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) z = V z i := by
  rw [lieDeriv_def, (hasFDerivAt_euclideanSpace_proj i z).fderiv]
  rfl

/-- Lie bracket `[b₁, b₂](z) = (0, -1, 0)` of the canonical three-state chained-form fields. -/
@[simp, grind =]
theorem lieBracket_chainedFormField (z : EuclideanSpace ℝ (Fin 3)) :
    lieBracket chainedFormField₁ chainedFormField₂ z = WithLp.toLp 2 ![0, -1, 0] := by
  have hb₁ : HasFDerivAt chainedFormField₁
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm :
          (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (ContinuousLinearMap.pi ![0, EuclideanSpace.proj (𝕜 := ℝ) 2, 0])) z := by
    have heq : chainedFormField₁ =
        fun y : EuclideanSpace ℝ (Fin 3) ↦
          WithLp.toLp 2 (fun i : Fin 3 ↦
            (![(fun _ ↦ (1 : ℝ)), (fun w ↦ w 2), (fun _ ↦ 0)] i) y) := by
      ext y i; fin_cases i <;> rfl
    rw [heq]
    refine hasFDerivAt_euclideanSpace_mk fun i ↦ ?_
    fin_cases i
    · simpa using hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z
    · exact hasFDerivAt_euclideanSpace_proj 2 z
    · simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z
  have hb₂ : fderiv ℝ chainedFormField₂ z = 0 := by
    rw [chainedFormField₂_def, fderiv_const_apply]
  rw [lieBracket_def, hb₁.fderiv, hb₂]
  ext i
  fin_cases i <;> simp

/-- `L_{b₁} h₀(z) = 1` for the canonical chained form. -/
theorem lieDeriv_chainedFormField₁_output_zero (z : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv chainedFormField₁ (fun y ↦ chainedFormOutput y 0) z = 1 := by
  rw [funext chainedFormOutput_apply_zero, lieDeriv_euclideanSpace_coord,
    chainedFormField₁_apply_zero]

/-- `L_{b₁} h₁(z) = z₂` for the canonical chained form. -/
theorem lieDeriv_chainedFormField₁_output_one (z : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv chainedFormField₁ (fun y ↦ chainedFormOutput y 1) z = z 2 := by
  rw [funext chainedFormOutput_apply_one, lieDeriv_euclideanSpace_coord,
    chainedFormField₁_apply_one]

/-- `L_{b₂} h₀(z) = 0` for the canonical chained form. -/
theorem lieDeriv_chainedFormField₂_output_zero (z : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv chainedFormField₂ (fun y ↦ chainedFormOutput y 0) z = 0 := by
  rw [funext chainedFormOutput_apply_zero, lieDeriv_euclideanSpace_coord,
    chainedFormField₂_apply_zero]

/-- `L_{b₂} h₁(z) = 0` for the canonical chained form. -/
theorem lieDeriv_chainedFormField₂_output_one (z : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv chainedFormField₂ (fun y ↦ chainedFormOutput y 1) z = 0 := by
  rw [funext chainedFormOutput_apply_one, lieDeriv_euclideanSpace_coord,
    chainedFormField₂_apply_one]

/-- `chainedFormOutput` is decoupled from `chainedFormField₂` on every set `U`. -/
theorem isSecondInputDecoupledOn_chainedForm (U : Set (EuclideanSpace ℝ (Fin 3))) :
    IsSecondInputDecoupledOn chainedFormField₂ chainedFormOutput U := by
  rw [isSecondInputDecoupledOn_iff]
  intro z _ i
  fin_cases i
  · exact lieDeriv_chainedFormField₂_output_zero z
  · exact lieDeriv_chainedFormField₂_output_one z

/-- `L_{[b₁, b₂]} h₀(z) = 0` for the canonical chained form. -/
theorem lieDeriv_lieBracket_chainedForm_output_zero (z : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv (lieBracket chainedFormField₁ chainedFormField₂)
      (fun y ↦ chainedFormOutput y 0) z = 0 := by
  rw [funext chainedFormOutput_apply_zero, lieDeriv_euclideanSpace_coord,
    lieBracket_chainedFormField]
  rfl

/-- `L_{[b₁, b₂]} h₁(z) = -1` for the canonical chained form. -/
theorem lieDeriv_lieBracket_chainedForm_output_one (z : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv (lieBracket chainedFormField₁ chainedFormField₂)
      (fun y ↦ chainedFormOutput y 1) z = -1 := by
  rw [funext chainedFormOutput_apply_one, lieDeriv_euclideanSpace_coord,
    lieBracket_chainedFormField]
  rfl

/-- The flatness Lie matrix of the canonical chained form has constant determinant `-1`. -/
@[simp, grind =]
theorem det_flatnessLieMatrix_chainedForm (z : EuclideanSpace ℝ (Fin 3)) :
    (flatnessLieMatrix chainedFormField₁ chainedFormField₂ chainedFormOutput z).det = -1 := by
  rw [det_flatnessLieMatrix_eq, lieDeriv_chainedFormField₁_output_zero,
    lieDeriv_chainedFormField₁_output_one, lieDeriv_lieBracket_chainedForm_output_zero,
    lieDeriv_lieBracket_chainedForm_output_one]
  ring

end CanonicalChainedForm

/-! ### 4. Li–Respondek Geometric Flatness Criterion and Chained-Form Equivalence -/

section ChainedFormEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Li–Respondek geometric state-flatness criterion** at `x₀ : E` for a two-input driftless
system `(g₁, g₂)` and candidate two-component output `φ : E → Fin 2 → ℝ`:
1. `{g₁ x₀, g₂ x₀, [g₁, g₂] x₀}` spans `E`;
2. `dφ₀(x₀)` and `dφ₁(x₀)` are linearly independent over `ℝ`;
3. `ker dφ(x₀) ⊆ span ℝ {g₁ x₀, g₂ x₀}`;
4. `span ℝ {g₁ x₀, g₂ x₀}` is not contained in `ker dφ(x₀)`. -/
def IsLiRespondekFlatOutputAt (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x₀ : E) : Prop :=
  Submodule.span ℝ {g₁ x₀, g₂ x₀, lieBracket g₁ g₂ x₀} = ⊤ ∧
    LinearIndependent ℝ (fun i : Fin 2 ↦ fderiv ℝ (fun x ↦ φ x i) x₀) ∧
    ({v : E | ∀ i : Fin 2, fderiv ℝ (fun x ↦ φ x i) x₀ v = 0} : Set E) ⊆
      (Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) ∧
    ¬ ((Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) ⊆
      {v : E | ∀ i : Fin 2, fderiv ℝ (fun x ↦ φ x i) x₀ v = 0})

/-- Propositional unfolding of `Dynamics.IsLiRespondekFlatOutputAt`. -/
theorem isLiRespondekFlatOutputAt_def (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x₀ : E) :
    IsLiRespondekFlatOutputAt g₁ g₂ φ x₀ =
      (Submodule.span ℝ {g₁ x₀, g₂ x₀, lieBracket g₁ g₂ x₀} = ⊤ ∧
        LinearIndependent ℝ (fun i : Fin 2 ↦ fderiv ℝ (fun x ↦ φ x i) x₀) ∧
        ({v : E | ∀ i : Fin 2, fderiv ℝ (fun x ↦ φ x i) x₀ v = 0} : Set E) ⊆
          (Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) ∧
        ¬ ((Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) ⊆
          {v : E | ∀ i : Fin 2, fderiv ℝ (fun x ↦ φ x i) x₀ v = 0})) := by rfl

/-- Equivalence characterization of `Dynamics.IsLiRespondekFlatOutputAt`. -/
@[simp, grind =]
theorem isLiRespondekFlatOutputAt_iff {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {x₀ : E} :
    IsLiRespondekFlatOutputAt g₁ g₂ φ x₀ ↔
      Submodule.span ℝ {g₁ x₀, g₂ x₀, lieBracket g₁ g₂ x₀} = ⊤ ∧
        LinearIndependent ℝ (fun i : Fin 2 ↦ fderiv ℝ (fun x ↦ φ x i) x₀) ∧
        ({v : E | ∀ i : Fin 2, fderiv ℝ (fun x ↦ φ x i) x₀ v = 0} : Set E) ⊆
          (Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) ∧
        ¬ ((Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) ⊆
          {v : E | ∀ i : Fin 2, fderiv ℝ (fun x ↦ φ x i) x₀ v = 0}) := by rfl

/-- Bracket-generating span projection of `Dynamics.IsLiRespondekFlatOutputAt`. -/
theorem IsLiRespondekFlatOutputAt.span_eq_top {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {x₀ : E}
    (h : IsLiRespondekFlatOutputAt g₁ g₂ φ x₀) :
    Submodule.span ℝ {g₁ x₀, g₂ x₀, lieBracket g₁ g₂ x₀} = ⊤ :=
  (isLiRespondekFlatOutputAt_iff.mp h).1

/-- Output-differential linear independence projection of `Dynamics.IsLiRespondekFlatOutputAt`. -/
theorem IsLiRespondekFlatOutputAt.linearIndependent_fderiv {g₁ g₂ : E → E}
    {φ : E → Fin 2 → ℝ} {x₀ : E} (h : IsLiRespondekFlatOutputAt g₁ g₂ φ x₀) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ fderiv ℝ (fun x ↦ φ x i) x₀) :=
  (isLiRespondekFlatOutputAt_iff.mp h).2.1

/-- Kernel-in-input-distribution projection of `Dynamics.IsLiRespondekFlatOutputAt`. -/
theorem IsLiRespondekFlatOutputAt.ker_subset_span {g₁ g₂ : E → E}
    {φ : E → Fin 2 → ℝ} {x₀ : E} (h : IsLiRespondekFlatOutputAt g₁ g₂ φ x₀) :
    ({v : E | ∀ i : Fin 2, fderiv ℝ (fun x ↦ φ x i) x₀ v = 0} : Set E) ⊆
      (Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) :=
  (isLiRespondekFlatOutputAt_iff.mp h).2.2.1

/-- Non-annihilation projection of `Dynamics.IsLiRespondekFlatOutputAt`. -/
theorem IsLiRespondekFlatOutputAt.not_span_subset_ker {g₁ g₂ : E → E}
    {φ : E → Fin 2 → ℝ} {x₀ : E} (h : IsLiRespondekFlatOutputAt g₁ g₂ φ x₀) :
    ¬ ((Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) ⊆
      {v : E | ∀ i : Fin 2, fderiv ℝ (fun x ↦ φ x i) x₀ v = 0}) :=
  (isLiRespondekFlatOutputAt_iff.mp h).2.2.2

/-- **Local static-feedback equivalence to the three-state chained form** around `x₀` inside `U`
with output `φ` (up to a permutation `σ : Equiv.Perm (Fin 2)` of the two output components):
there exist open neighborhoods `W ⊆ U` of `x₀` and `V ⊆ EuclideanSpace ℝ (Fin 3)`, a `C^∞`
diffeomorphism `Φ_z : W ≃ₘ^∞ V` represented on `W` by `φ_z : E → EuclideanSpace ℝ (Fin 3)` whose
first two coordinates equal `(φ · (σ 0), φ · (σ 1))`, and an entrywise `C^∞` invertible `2 × 2`
input transformation `Φ_v` on `W` pushing driftless trajectories bijectively onto the canonical
chained-form trajectories with control `v = Φ_v(x) *ᵥ u`. -/
def IsChainedFormEquivalentAt (U : Set E) (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ)
    (x₀ : E) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 2)) (W : TopologicalSpace.Opens E)
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (Φ_z : W ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ V)
    (φ_z : E → EuclideanSpace ℝ (Fin 3))
    (Φ_v : E → Matrix (Fin 2) (Fin 2) ℝ),
    x₀ ∈ W ∧ (W : Set E) ⊆ U ∧
      (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ Φ_v x i j) W) ∧
      (∀ x ∈ W, IsUnit (Φ_v x)) ∧
      (∀ x : W, ((Φ_z x : V) : EuclideanSpace ℝ (Fin 3)) = φ_z x.1) ∧
      (∀ x ∈ W, φ_z x 0 = φ x (σ 0) ∧ φ_z x 1 = φ x (σ 1)) ∧
      (∀ (x : ℝ → E) (u : Fin 2 → ℝ) (t : ℝ), (∀ᶠ s in 𝓝 t, x s ∈ W) →
        (HasDerivAt x (driftlessTwoInput g₁ g₂ u (x t)) t ↔
          HasDerivAt (fun s ↦ φ_z (x s))
            (driftlessTwoInput chainedFormField₁ chainedFormField₂ (Φ_v (x t) *ᵥ u)
              (φ_z (x t))) t))

/-- Propositional unfolding of `Dynamics.IsChainedFormEquivalentAt`. -/
theorem isChainedFormEquivalentAt_def (U : Set E) (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ)
    (x₀ : E) :
    IsChainedFormEquivalentAt U g₁ g₂ φ x₀ =
      (∃ (σ : Equiv.Perm (Fin 2)) (W : TopologicalSpace.Opens E)
        (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
        (Φ_z : W ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ V)
        (φ_z : E → EuclideanSpace ℝ (Fin 3))
        (Φ_v : E → Matrix (Fin 2) (Fin 2) ℝ),
        x₀ ∈ W ∧ (W : Set E) ⊆ U ∧
          (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ Φ_v x i j) W) ∧
          (∀ x ∈ W, IsUnit (Φ_v x)) ∧
          (∀ x : W, ((Φ_z x : V) : EuclideanSpace ℝ (Fin 3)) = φ_z x.1) ∧
          (∀ x ∈ W, φ_z x 0 = φ x (σ 0) ∧ φ_z x 1 = φ x (σ 1)) ∧
          (∀ (x : ℝ → E) (u : Fin 2 → ℝ) (t : ℝ), (∀ᶠ s in 𝓝 t, x s ∈ W) →
            (HasDerivAt x (driftlessTwoInput g₁ g₂ u (x t)) t ↔
              HasDerivAt (fun s ↦ φ_z (x s))
                (driftlessTwoInput chainedFormField₁ chainedFormField₂ (Φ_v (x t) *ᵥ u)
                  (φ_z (x t))) t))) := by rfl

/-- Equivalence characterization of `Dynamics.IsChainedFormEquivalentAt`. -/
@[simp, grind =]
theorem isChainedFormEquivalentAt_iff {U : Set E} {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ}
    {x₀ : E} :
    IsChainedFormEquivalentAt U g₁ g₂ φ x₀ ↔
      ∃ (σ : Equiv.Perm (Fin 2)) (W : TopologicalSpace.Opens E)
        (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
        (Φ_z : W ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ V)
        (φ_z : E → EuclideanSpace ℝ (Fin 3))
        (Φ_v : E → Matrix (Fin 2) (Fin 2) ℝ),
        x₀ ∈ W ∧ (W : Set E) ⊆ U ∧
          (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ Φ_v x i j) W) ∧
          (∀ x ∈ W, IsUnit (Φ_v x)) ∧
          (∀ x : W, ((Φ_z x : V) : EuclideanSpace ℝ (Fin 3)) = φ_z x.1) ∧
          (∀ x ∈ W, φ_z x 0 = φ x (σ 0) ∧ φ_z x 1 = φ x (σ 1)) ∧
          (∀ (x : ℝ → E) (u : Fin 2 → ℝ) (t : ℝ), (∀ᶠ s in 𝓝 t, x s ∈ W) →
            (HasDerivAt x (driftlessTwoInput g₁ g₂ u (x t)) t ↔
              HasDerivAt (fun s ↦ φ_z (x s))
                (driftlessTwoInput chainedFormField₁ chainedFormField₂ (Φ_v (x t) *ᵥ u)
                  (φ_z (x t))) t)) := by rfl

private lemma range_fin_two_eq_pair {α : Type*} (v₁ v₂ : α) :
    Set.range ![v₁, v₂] = {v₁, v₂} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]

private lemma range_fin_three_eq_triple {α : Type*} (v₁ v₂ v₃ : α) :
    Set.range ![v₁, v₂, v₃] = {v₁, v₂, v₃} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff, eq_comm]

private lemma det_flatnessLieMatrix_perm_eq (σ : Equiv.Perm (Fin 2))
    (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x : E) :
    (flatnessLieMatrix g₁ g₂ (fun y i ↦ φ y (σ i)) x).det =
      (Equiv.Perm.sign σ : ℤ) * (flatnessLieMatrix g₁ g₂ φ x).det := by
  have hsub : flatnessLieMatrix g₁ g₂ (fun y i ↦ φ y (σ i)) x =
      (flatnessLieMatrix g₁ g₂ φ x).submatrix σ id := by
    ext i j
    fin_cases j <;> simp
  rw [hsub, Matrix.det_permute]

private lemma det_flatnessLieMatrix_perm_ne_zero_iff (σ : Equiv.Perm (Fin 2))
    (g₁ g₂ : E → E) (φ : E → Fin 2 → ℝ) (x : E) :
    (flatnessLieMatrix g₁ g₂ (fun y i ↦ φ y (σ i)) x).det ≠ 0 ↔
      (flatnessLieMatrix g₁ g₂ φ x).det ≠ 0 := by
  rw [det_flatnessLieMatrix_perm_eq]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact mul_ne_zero_iff_left hsign

private lemma eq_zero_of_det_two_ne_zero {a₀ b₀ a₁ b₁ p q : ℝ}
    (hdet : a₀ * b₁ - b₀ * a₁ ≠ 0)
    (h0 : a₀ * p + b₀ * q = 0) (h1 : a₁ * p + b₁ * q = 0) :
    p = 0 ∧ q = 0 := by
  have hp : (a₀ * b₁ - b₀ * a₁) * p = b₁ * (a₀ * p + b₀ * q) - b₀ * (a₁ * p + b₁ * q) := by
    ring
  have hq : (a₀ * b₁ - b₀ * a₁) * q = a₀ * (a₁ * p + b₁ * q) - a₁ * (a₀ * p + b₀ * q) := by
    ring
  rw [h0, h1, mul_zero, mul_zero, sub_self] at hp hq
  exact ⟨(mul_eq_zero.mp hp).resolve_left hdet, (mul_eq_zero.mp hq).resolve_left hdet⟩

/-- **Algebraic characterization of Li–Respondek state-flatness in dimension three**: when
`Module.finrank ℝ E = 3`, `g₂ x₀ ≠ 0`, and `L_{g₂} φ(x₀) = 0` (via `IsSecondInputDecoupledOn g₂ φ U`
with `x₀ ∈ U`), `IsLiRespondekFlatOutputAt g₁ g₂ φ x₀` holds if and only if
`(flatnessLieMatrix g₁ g₂ φ x₀).det ≠ 0`. -/
theorem isLiRespondekFlatOutputAt_iff_det_ne_zero
    {U : Set E} {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {x₀ : E}
    (hdim : Module.finrank ℝ E = 3) (hx₀ : x₀ ∈ U)
    (hdec : IsSecondInputDecoupledOn g₂ φ U) (hg₂_ne : g₂ x₀ ≠ 0) :
    IsLiRespondekFlatOutputAt g₁ g₂ φ x₀ ↔ (flatnessLieMatrix g₁ g₂ φ x₀).det ≠ 0 := by
  have hfd : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let α : Fin 2 → (E →L[ℝ] ℝ) := fun i ↦ fderiv ℝ (fun x ↦ φ x i) x₀
  have hα_g₂ : ∀ i : Fin 2, α i (g₂ x₀) = 0 := fun i ↦ by
    simpa only [α, ← lieDeriv_def] using isSecondInputDecoupledOn_iff.mp hdec x₀ hx₀ i
  have hdet_α : (flatnessLieMatrix g₁ g₂ φ x₀).det =
      α 0 (g₁ x₀) * α 1 (lieBracket g₁ g₂ x₀) -
        α 0 (lieBracket g₁ g₂ x₀) * α 1 (g₁ x₀) := by
    simpa only [α, lieDeriv_def] using det_flatnessLieMatrix_eq g₁ g₂ φ x₀
  constructor
  · intro hflat hdet0
    rw [hdet_α] at hdet0
    have ha_ne : α 0 (g₁ x₀) ≠ 0 ∨ α 1 (g₁ x₀) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      refine hflat.not_span_subset_ker ?_
      intro v hv
      refine Submodule.span_induction (p := fun w _ ↦ ∀ i : Fin 2, α i w = 0) ?_
        (fun i ↦ map_zero (α i))
        (fun _ _ _ _ hw₁ hw₂ i ↦ by rw [map_add, hw₁ i, hw₂ i, add_zero])
        (fun c _ _ hw i ↦ by rw [map_smul, hw i, smul_zero]) hv
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw₂
      · intro i; fin_cases i
        · exact hboth.1
        · exact hboth.2
      · rw [Set.mem_singleton_iff.mp hw₂]
        exact hα_g₂
    have hprop : ∃ μ : ℝ, α 0 (lieBracket g₁ g₂ x₀) = μ * α 0 (g₁ x₀) ∧
        α 1 (lieBracket g₁ g₂ x₀) = μ * α 1 (g₁ x₀) := by
      rcases ha_ne with ha₀ | ha₁
      · refine ⟨α 0 (lieBracket g₁ g₂ x₀) / α 0 (g₁ x₀), (div_mul_cancel₀ _ ha₀).symm, ?_⟩
        apply mul_right_cancel₀ ha₀
        have hcalc : (α 0 (lieBracket g₁ g₂ x₀) / α 0 (g₁ x₀) * α 1 (g₁ x₀)) * α 0 (g₁ x₀) =
            (α 0 (lieBracket g₁ g₂ x₀) / α 0 (g₁ x₀) * α 0 (g₁ x₀)) * α 1 (g₁ x₀) := by ring
        rw [hcalc, div_mul_cancel₀ _ ha₀]
        linarith
      · refine ⟨α 1 (lieBracket g₁ g₂ x₀) / α 1 (g₁ x₀), ?_, (div_mul_cancel₀ _ ha₁).symm⟩
        apply mul_right_cancel₀ ha₁
        have hcalc : (α 1 (lieBracket g₁ g₂ x₀) / α 1 (g₁ x₀) * α 0 (g₁ x₀)) * α 1 (g₁ x₀) =
            (α 1 (lieBracket g₁ g₂ x₀) / α 1 (g₁ x₀) * α 1 (g₁ x₀)) * α 0 (g₁ x₀) := by ring
        rw [hcalc, div_mul_cancel₀ _ ha₁]
        linarith
    obtain ⟨μ, hμ0, hμ1⟩ := hprop
    have hw_ker : lieBracket g₁ g₂ x₀ - μ • g₁ x₀ ∈
        ({v : E | ∀ i : Fin 2, α i v = 0} : Set E) := by
      intro i
      rw [map_sub, map_smul, smul_eq_mul]
      fin_cases i
      · change α 0 (lieBracket g₁ g₂ x₀) - μ * α 0 (g₁ x₀) = 0; linarith
      · change α 1 (lieBracket g₁ g₂ x₀) - μ * α 1 (g₁ x₀) = 0; linarith
    have hw_span : lieBracket g₁ g₂ x₀ - μ • g₁ x₀ ∈ Submodule.span ℝ {g₁ x₀, g₂ x₀} :=
      hflat.ker_subset_span hw_ker
    have hv₃_span : lieBracket g₁ g₂ x₀ ∈ Submodule.span ℝ {g₁ x₀, g₂ x₀} := by
      have hg₁_mem : μ • g₁ x₀ ∈ Submodule.span ℝ {g₁ x₀, g₂ x₀} :=
        Submodule.smul_mem _ μ (Submodule.subset_span (Set.mem_insert _ _))
      simpa only [sub_add_cancel] using Submodule.add_mem _ hw_span hg₁_mem
    have htop_le : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ {g₁ x₀, g₂ x₀} := by
      rw [← hflat.span_eq_top, Submodule.span_le]
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · rcases Set.mem_insert_iff.mp hw' with rfl | hw''
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        · rw [Set.mem_singleton_iff.mp hw'']
          exact hv₃_span
    have hfin_le : Module.finrank ℝ (⊤ : Submodule ℝ E) ≤
        Module.finrank ℝ (Submodule.span ℝ {g₁ x₀, g₂ x₀}) :=
      Submodule.finrank_mono htop_le
    have hspan2 : Module.finrank ℝ (Submodule.span ℝ {g₁ x₀, g₂ x₀}) ≤ 2 := by
      rw [← range_fin_two_eq_pair]
      exact (finrank_range_le_card ![g₁ x₀, g₂ x₀]).trans (by simp)
    rw [finrank_top, hdim] at hfin_le
    omega
  · intro hdet
    rw [hdet_α] at hdet
    have hsolve_vec : ∀ c : Fin 3 → ℝ,
        (∀ i : Fin 2, α i (c 0 • g₁ x₀ + c 1 • g₂ x₀ + c 2 • lieBracket g₁ g₂ x₀) = 0) →
          c 0 = 0 ∧ c 2 = 0 := by
      intro c hc_α
      have hc0 : α 0 (g₁ x₀) * c 0 + α 0 (lieBracket g₁ g₂ x₀) * c 2 = 0 := by
        have h := hc_α 0
        rw [map_add, map_add, map_smul, map_smul, map_smul, hα_g₂ 0] at h
        simp only [smul_eq_mul, mul_zero, add_zero] at h
        linarith
      have hc1 : α 1 (g₁ x₀) * c 0 + α 1 (lieBracket g₁ g₂ x₀) * c 2 = 0 := by
        have h := hc_α 1
        rw [map_add, map_add, map_smul, map_smul, map_smul, hα_g₂ 1] at h
        simp only [smul_eq_mul, mul_zero, add_zero] at h
        linarith
      exact eq_zero_of_det_two_ne_zero hdet hc0 hc1
    have hli3 : LinearIndependent ℝ ![g₁ x₀, g₂ x₀, lieBracket g₁ g₂ x₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      change c 0 • g₁ x₀ + c 1 • g₂ x₀ + c 2 • lieBracket g₁ g₂ x₀ = 0 at hc
      obtain ⟨hc0, hc2⟩ := hsolve_vec c fun i ↦ by rw [hc, map_zero]
      have hc1 : c 1 = 0 := by
        simp only [hc0, hc2, zero_smul, zero_add, add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right hg₂_ne
      intro i; fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have hspan_top : Submodule.span ℝ {g₁ x₀, g₂ x₀, lieBracket g₁ g₂ x₀} = ⊤ := by
      rw [← range_fin_three_eq_triple]
      exact Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli3, Fintype.card_fin, hdim])
    have hli_α : LinearIndependent ℝ α := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have hv₁ : α 0 (g₁ x₀) * c 0 + α 1 (g₁ x₀) * c 1 = 0 := by
        have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L (g₁ x₀)) hc
        simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at h
        linarith
      have hv₃ : α 0 (lieBracket g₁ g₂ x₀) * c 0 + α 1 (lieBracket g₁ g₂ x₀) * c 1 = 0 := by
        have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L (lieBracket g₁ g₂ x₀)) hc
        simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at h
        linarith
      have hdet_tr : α 0 (g₁ x₀) * α 1 (lieBracket g₁ g₂ x₀) -
          α 1 (g₁ x₀) * α 0 (lieBracket g₁ g₂ x₀) ≠ 0 := by
        intro h0; apply hdet; linarith
      obtain ⟨hc0, hc1⟩ := eq_zero_of_det_two_ne_zero hdet_tr hv₁ hv₃
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    have hker_sub : ({v : E | ∀ i : Fin 2, α i v = 0} : Set E) ⊆
        (Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) := by
      intro v hv
      have hmem_top : v ∈ Submodule.span ℝ (Set.range ![g₁ x₀, g₂ x₀, lieBracket g₁ g₂ x₀]) := by
        rw [range_fin_three_eq_triple, hspan_top]
        exact Submodule.mem_top
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem_top
      rw [Fin.sum_univ_three] at hv ⊢
      change (c 0 • g₁ x₀ + c 1 • g₂ x₀ + c 2 • lieBracket g₁ g₂ x₀) ∈ _ at hv ⊢
      obtain ⟨hc0, hc2⟩ := hsolve_vec c hv
      simp only [hc0, hc2, zero_smul, zero_add, add_zero]
      exact Submodule.smul_mem _ (c 1) (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    have hnot_sub : ¬ ((Submodule.span ℝ {g₁ x₀, g₂ x₀} : Set E) ⊆
        {v : E | ∀ i : Fin 2, α i v = 0}) := by
      intro hsub
      have hg₁_ker := hsub (Submodule.subset_span (Set.mem_insert _ _))
      apply hdet
      rw [hg₁_ker 0, hg₁_ker 1]
      ring
    exact isLiRespondekFlatOutputAt_iff.mpr ⟨hspan_top, hli_α, hker_sub, hnot_sub⟩

private def diffeomorphOfOpenPartialHomeomorphCF
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Θ : OpenPartialHomeomorph E G) {Φ : E → G}
    (hΘ : (Θ : E → G) = Φ) (hΦ : ContDiffOn ℝ ∞ Φ Θ.source)
    (hsymm : ContDiffOn ℝ ∞ Θ.symm Θ.target) :
    (⟨Θ.source, Θ.open_source⟩ : TopologicalSpace.Opens E) ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, G)⟯
      (⟨Θ.target, Θ.open_target⟩ : TopologicalSpace.Opens G) :=
  Diffeomorph.ofContDiffOn ⟨Θ.source, Θ.open_source⟩ ⟨Θ.target, Θ.open_target⟩ Φ Θ.symm
    (fun _ hx ↦ hΘ ▸ Θ.map_source hx) (fun _ hy ↦ Θ.map_target hy)
    (fun _ hx ↦ by rw [← hΘ]; exact Θ.left_inv hx)
    (fun _ hy ↦ by rw [← hΘ]; exact Θ.right_inv hy) hΦ hsymm

/-- **Sufficiency for local chained-form equivalence in dimension three**: if `U ⊆ E` is open,
`Module.finrank ℝ E = 3`, `g₁, g₂` and `φ` are `C^∞` on `U`, `φ` is decoupled from `g₂` on `U`,
and `(flatnessLieMatrix g₁ g₂ φ x₀).det ≠ 0` at `x₀ ∈ U`, then `(g₁, g₂, φ)` is locally
equivalent to the canonical three-state chained form at `x₀`. -/
theorem isChainedFormEquivalentAt_of_det_ne_zero
    {U : Set E} {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {x₀ : E}
    (hdim : Module.finrank ℝ E = 3) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U)
    (hφ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ φ x i) U)
    (hdec : IsSecondInputDecoupledOn g₂ φ U)
    (hdet : (flatnessLieMatrix g₁ g₂ φ x₀).det ≠ 0) :
    IsChainedFormEquivalentAt U g₁ g₂ φ x₀ := by
  classical
  have hfd : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let σ : Equiv.Perm (Fin 2) :=
    if lieDeriv g₁ (fun x ↦ φ x 0) x₀ ≠ 0 then 1 else Equiv.swap 0 1
  let φs : E → Fin 2 → ℝ := fun x i ↦ φ x (σ i)
  have hφs_cd : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ φs x i) U := fun i ↦ hφ (σ i)
  have hdec_s : IsSecondInputDecoupledOn g₂ φs U :=
    isSecondInputDecoupledOn_iff.mpr fun x hx i ↦
      isSecondInputDecoupledOn_iff.mp hdec x hx (σ i)
  have hdet_s₀ : (flatnessLieMatrix g₁ g₂ φs x₀).det ≠ 0 :=
    (det_flatnessLieMatrix_perm_ne_zero_iff σ g₁ g₂ φ x₀).mpr hdet
  have ha₀ : lieDeriv g₁ (fun x ↦ φs x 0) x₀ ≠ 0 := by
    dsimp only [φs, σ]
    split_ifs with h0
    · exact h0
    · push Not at h0
      intro h1
      apply hdet
      rw [det_flatnessLieMatrix_eq, h0]
      have hswap : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
      rw [hswap] at h1
      rw [h1]
      ring
  let a : E → ℝ := lieDeriv g₁ (fun y ↦ φs y 0)
  let b : E → ℝ := lieDeriv g₁ (fun y ↦ φs y 1)
  have ha_cd : ContDiffOn ℝ ∞ a U := contDiffOn_lieDeriv hU hg₁ (hφs_cd 0) (by simp)
  have hb_cd : ContDiffOn ℝ ∞ b U := contDiffOn_lieDeriv hU hg₁ (hφs_cd 1) (by simp)
  have hbr_cd : ContDiffOn ℝ ∞ (lieBracket g₁ g₂) U :=
    contDiffOn_lieBracket hU hg₁ hg₂ (by simp)
  have hdet_cd : ContDiffOn ℝ ∞ (fun x ↦ (flatnessLieMatrix g₁ g₂ φs x).det) U := by
    have heq : (fun x ↦ (flatnessLieMatrix g₁ g₂ φs x).det) =
        fun x ↦ a x * lieDeriv (lieBracket g₁ g₂) (fun y ↦ φs y 1) x -
          lieDeriv (lieBracket g₁ g₂) (fun y ↦ φs y 0) x * b x :=
      funext fun x ↦ det_flatnessLieMatrix_eq g₁ g₂ φs x
    rw [heq]
    exact (ha_cd.mul (contDiffOn_lieDeriv hU hbr_cd (hφs_cd 1) (by simp))).sub
      ((contDiffOn_lieDeriv hU hbr_cd (hφs_cd 0) (by simp)).mul hb_cd)
  let U' : Set E := U ∩ {x : E | a x ≠ 0} ∩ {x : E | (flatnessLieMatrix g₁ g₂ φs x).det ≠ 0}
  have hU'_open : IsOpen U' := by
    have h1 : IsOpen (U ∩ {x : E | a x ≠ 0}) :=
      ha_cd.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    exact (hdet_cd.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage h1
      isOpen_compl_singleton
  have hU'_sub : U' ⊆ U := fun _ hx ↦ hx.1.1
  have hx₀U' : x₀ ∈ U' := ⟨⟨hx₀, ha₀⟩, hdet_s₀⟩
  let sl : E → ℝ := fun x ↦ b x / a x
  have hsl_cd : ContDiffOn ℝ ∞ sl U' :=
    (hb_cd.mono hU'_sub).div (ha_cd.mono hU'_sub) fun _ hx ↦ hx.1.2
  let φ_z : E → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![φs x 0, φs x 1, sl x]
  have hφ_z_cd : ContDiffOn ℝ ∞ φ_z U' := by
    have heq : φ_z = fun x ↦ WithLp.toLp 2
        (fun i : Fin 3 ↦ (![(fun y ↦ φs y 0), (fun y ↦ φs y 1), sl] i) x) := by
      ext x i; fin_cases i <;> rfl
    rw [heq]
    refine contDiffOn_euclideanSpace_mk fun i ↦ ?_
    fin_cases i
    · exact (hφs_cd 0).mono hU'_sub
    · exact (hφs_cd 1).mono hU'_sub
    · exact hsl_cd
  have hφ_z_fderiv_apply : ∀ x ∈ U', ∀ v : E, ∀ i : Fin 3,
      (fderiv ℝ φ_z x v) i =
        (![fderiv ℝ (fun y ↦ φs y 0) x v, fderiv ℝ (fun y ↦ φs y 1) x v,
          fderiv ℝ sl x v] : Fin 3 → ℝ) i := by
    intro x hx v i
    have h0 : DifferentiableAt ℝ (fun y ↦ φs y 0) x :=
      ((hφs_cd 0).contDiffAt (hU.mem_nhds (hU'_sub hx))).differentiableAt (by simp)
    have h1 : DifferentiableAt ℝ (fun y ↦ φs y 1) x :=
      ((hφs_cd 1).contDiffAt (hU.mem_nhds (hU'_sub hx))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ sl x :=
      (hsl_cd.contDiffAt (hU'_open.mem_nhds hx)).differentiableAt (by simp)
    have hmk : HasFDerivAt φ_z
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm :
            (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          (ContinuousLinearMap.pi
            ![fderiv ℝ (fun y ↦ φs y 0) x, fderiv ℝ (fun y ↦ φs y 1) x, fderiv ℝ sl x])) x := by
      have heq : φ_z = fun y ↦ WithLp.toLp 2
          (fun j : Fin 3 ↦ (![(fun w ↦ φs w 0), (fun w ↦ φs w 1), sl] j) y) := by
        ext y j; fin_cases j <;> rfl
      rw [heq]
      refine hasFDerivAt_euclideanSpace_mk fun j ↦ ?_
      fin_cases j
      · exact h0.hasFDerivAt
      · exact h1.hasFDerivAt
      · exact h2.hasFDerivAt
    rw [hmk.fderiv]
    fin_cases i <;> simp
  have hsl_g₂ : ∀ x ∈ U', lieDeriv g₂ sl x =
      -(flatnessLieMatrix g₁ g₂ φs x).det / (a x) ^ 2 := by
    intro x hx
    have hg₂_diff : DifferentiableAt ℝ g₂ x :=
      (hg₂.contDiffAt (hU.mem_nhds (hU'_sub hx))).differentiableAt (by simp)
    exact lieDeriv_second_slope_eq_neg_det_div_sq hU (hU'_sub hx) hdec_s hg₁ hg₂_diff hφs_cd
      (by simp) (by simp) hx.1.2
  have hbij : Function.Bijective (fderiv ℝ φ_z x₀) := by
    have hsurj : Function.Surjective (fderiv ℝ φ_z x₀) := by
      intro w
      have hM_det : IsUnit (flatnessLieMatrix g₁ g₂ φs x₀).det := Ne.isUnit hdet_s₀
      let c : Fin 2 → ℝ := (flatnessLieMatrix g₁ g₂ φs x₀)⁻¹ *ᵥ ![w 0, w 1]
      have hc_eq : flatnessLieMatrix g₁ g₂ φs x₀ *ᵥ c = ![w 0, w 1] := by
        dsimp only [c]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec]
      let u₁₃ : E := c 0 • g₁ x₀ + c 1 • lieBracket g₁ g₂ x₀
      have hsl_ne : lieDeriv g₂ sl x₀ ≠ 0 := by
        rw [hsl_g₂ x₀ hx₀U']
        exact div_ne_zero (neg_ne_zero.mpr hdet_s₀) (pow_ne_zero 2 ha₀)
      let c₂ : ℝ := (w 2 - (fderiv ℝ φ_z x₀ u₁₃) 2) / lieDeriv g₂ sl x₀
      refine ⟨u₁₃ + c₂ • g₂ x₀, ?_⟩
      ext i
      rw [map_add, map_smul]
      have hi_u : ∀ j : Fin 3, (fderiv ℝ φ_z x₀ u₁₃) j =
          c 0 * (fderiv ℝ φ_z x₀ (g₁ x₀)) j +
            c 1 * (fderiv ℝ φ_z x₀ (lieBracket g₁ g₂ x₀)) j := fun j ↦ by
        dsimp only [u₁₃]
        rw [map_add, map_smul, map_smul]
        rfl
      have hi_add : ∀ j : Fin 3,
          (fderiv ℝ φ_z x₀ u₁₃ + c₂ • fderiv ℝ φ_z x₀ (g₂ x₀)) j =
            (fderiv ℝ φ_z x₀ u₁₃) j + c₂ * (fderiv ℝ φ_z x₀ (g₂ x₀)) j := fun _ ↦ rfl
      rcases i with ⟨_ | _ | _ | _, hi⟩
      · change (fderiv ℝ φ_z x₀ u₁₃ + c₂ • fderiv ℝ φ_z x₀ (g₂ x₀)) 0 = w 0
        rw [hi_add 0, hi_u 0, hφ_z_fderiv_apply x₀ hx₀U' (g₁ x₀) 0,
          hφ_z_fderiv_apply x₀ hx₀U' (lieBracket g₁ g₂ x₀) 0,
          hφ_z_fderiv_apply x₀ hx₀U' (g₂ x₀) 0]
        simp only [Matrix.cons_val_zero, ← lieDeriv_def,
          isSecondInputDecoupledOn_iff.mp hdec_s x₀ hx₀ 0, mul_zero, add_zero]
        have hrow0 := congrFun hc_eq 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, flatnessLieMatrix_apply_zero,
          flatnessLieMatrix_apply_one, Matrix.cons_val_zero] at hrow0
        linarith
      · change (fderiv ℝ φ_z x₀ u₁₃ + c₂ • fderiv ℝ φ_z x₀ (g₂ x₀)) 1 = w 1
        rw [hi_add 1, hi_u 1, hφ_z_fderiv_apply x₀ hx₀U' (g₁ x₀) 1,
          hφ_z_fderiv_apply x₀ hx₀U' (lieBracket g₁ g₂ x₀) 1,
          hφ_z_fderiv_apply x₀ hx₀U' (g₂ x₀) 1]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← lieDeriv_def,
          isSecondInputDecoupledOn_iff.mp hdec_s x₀ hx₀ 1, mul_zero, add_zero]
        have hrow1 := congrFun hc_eq 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, flatnessLieMatrix_apply_zero,
          flatnessLieMatrix_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hrow1
        linarith
      · change (fderiv ℝ φ_z x₀ u₁₃ + c₂ • fderiv ℝ φ_z x₀ (g₂ x₀)) 2 = w 2
        rw [hi_add 2, hφ_z_fderiv_apply x₀ hx₀U' (g₂ x₀) 2]
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ← lieDeriv_def]
        dsimp only [c₂]
        field_simp [hsl_ne]
        ring
      · omega
    have hinj : Function.Injective (fderiv ℝ φ_z x₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hdim, finrank_euclideanSpace_fin])).mpr hsurj
    exact ⟨hinj, hsurj⟩
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofBijective (fderiv ℝ φ_z x₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      hbij).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, hx₀Θ, hΘU', hΘsymm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hφ_z_cd hU'_open hx₀U' (by simp)
      (e := e) (by ext v; rfl)
  let W : TopologicalSpace.Opens E := ⟨Θ.source, Θ.open_source⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Θ.target, Θ.open_target⟩
  let Φ_z : W ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ V :=
    diffeomorphOfOpenPartialHomeomorphCF Θ hΘ (hφ_z_cd.mono hΘU') hΘsymm
  let Φ_v : E → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x ↦ Matrix.of ![![a x, 0], ![lieDeriv g₁ sl x, lieDeriv g₂ sl x]]
  have hWU : (W : Set E) ⊆ U := hΘU'.trans hU'_sub
  have hΦ_v_cd : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ Φ_v x i j) W := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [Φ_v, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact ha_cd.mono hWU
    · exact contDiffOn_const
    · exact (contDiffOn_lieDeriv hU'_open (hg₁.mono hU'_sub) hsl_cd (by simp)).mono hΘU'
    · exact (contDiffOn_lieDeriv hU'_open (hg₂.mono hU'_sub) hsl_cd (by simp)).mono hΘU'
  have hΦ_v_unit : ∀ x ∈ W, IsUnit (Φ_v x) := by
    intro x hxW
    have hxU' : x ∈ U' := hΘU' hxW
    rw [Matrix.isUnit_iff_isUnit_det (Φ_v x)]
    refine Ne.isUnit ?_
    rw [Matrix.det_fin_two]
    dsimp only [Φ_v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsl_g₂ x hxU', zero_mul, sub_zero]
    have ha_ne : a x ≠ 0 := hxU'.1.2
    have hdet_ne : (flatnessLieMatrix g₁ g₂ φs x).det ≠ 0 := hxU'.2
    exact mul_ne_zero ha_ne (div_ne_zero (neg_ne_zero.mpr hdet_ne) (pow_ne_zero 2 ha_ne))
  have hΦ_z_coe : ∀ x : W, ((Φ_z x : V) : EuclideanSpace ℝ (Fin 3)) = φ_z x.1 := fun _ ↦ rfl
  have hpush : ∀ x ∈ U', ∀ u : Fin 2 → ℝ,
      fderiv ℝ φ_z x (driftlessTwoInput g₁ g₂ u x) =
        driftlessTwoInput chainedFormField₁ chainedFormField₂ (Φ_v x *ᵥ u) (φ_z x) := by
    intro x hxU' u
    ext i
    rw [driftlessTwoInput_apply, map_add, map_smul, map_smul, driftlessTwoInput_apply]
    have hadd : ∀ j : Fin 3,
        (u 0 • fderiv ℝ φ_z x (g₁ x) + u 1 • fderiv ℝ φ_z x (g₂ x)) j =
          u 0 * (fderiv ℝ φ_z x (g₁ x)) j + u 1 * (fderiv ℝ φ_z x (g₂ x)) j := fun _ ↦ rfl
    have hrhs : ∀ j : Fin 3,
        (((Φ_v x *ᵥ u) 0 • chainedFormField₁ (φ_z x) +
          (Φ_v x *ᵥ u) 1 • chainedFormField₂ (φ_z x)) : EuclideanSpace ℝ (Fin 3)) j =
          (Φ_v x *ᵥ u) 0 * chainedFormField₁ (φ_z x) j +
            (Φ_v x *ᵥ u) 1 * chainedFormField₂ (φ_z x) j := fun _ ↦ rfl
    have hv0 : (Φ_v x *ᵥ u) 0 = a x * u 0 := by
      simp [Φ_v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : (Φ_v x *ᵥ u) 1 = lieDeriv g₁ sl x * u 0 + lieDeriv g₂ sl x * u 1 := by
      simp [Φ_v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · change (u 0 • fderiv ℝ φ_z x (g₁ x) + u 1 • fderiv ℝ φ_z x (g₂ x)) 0 =
        ((Φ_v x *ᵥ u) 0 • chainedFormField₁ (φ_z x) +
          (Φ_v x *ᵥ u) 1 • chainedFormField₂ (φ_z x)) 0
      rw [hadd 0, hrhs 0, hv0, hv1, hφ_z_fderiv_apply x hxU' (g₁ x) 0,
        hφ_z_fderiv_apply x hxU' (g₂ x) 0, chainedFormField₁_apply_zero,
        chainedFormField₂_apply_zero]
      simp only [Matrix.cons_val_zero, ← lieDeriv_def,
        isSecondInputDecoupledOn_iff.mp hdec_s x (hU'_sub hxU') 0]
      dsimp only [a]
      ring
    · change (u 0 • fderiv ℝ φ_z x (g₁ x) + u 1 • fderiv ℝ φ_z x (g₂ x)) 1 =
        ((Φ_v x *ᵥ u) 0 • chainedFormField₁ (φ_z x) +
          (Φ_v x *ᵥ u) 1 • chainedFormField₂ (φ_z x)) 1
      rw [hadd 1, hrhs 1, hv0, hv1, hφ_z_fderiv_apply x hxU' (g₁ x) 1,
        hφ_z_fderiv_apply x hxU' (g₂ x) 1, chainedFormField₁_apply_one,
        chainedFormField₂_apply_one]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← lieDeriv_def,
        isSecondInputDecoupledOn_iff.mp hdec_s x (hU'_sub hxU') 1]
      have hφz2 : φ_z x 2 = b x / a x := rfl
      rw [hφz2]
      dsimp only [a, b]
      have ha_ne : lieDeriv g₁ (fun y ↦ φs y 0) x ≠ 0 := hxU'.1.2
      field_simp [ha_ne]
      ring
    · change (u 0 • fderiv ℝ φ_z x (g₁ x) + u 1 • fderiv ℝ φ_z x (g₂ x)) 2 =
        ((Φ_v x *ᵥ u) 0 • chainedFormField₁ (φ_z x) +
          (Φ_v x *ᵥ u) 1 • chainedFormField₂ (φ_z x)) 2
      rw [hadd 2, hrhs 2, hv0, hv1, hφ_z_fderiv_apply x hxU' (g₁ x) 2,
        hφ_z_fderiv_apply x hxU' (g₂ x) 2, chainedFormField₁_apply_two,
        chainedFormField₂_apply_two]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ← lieDeriv_def]
      ring
    · omega
  refine isChainedFormEquivalentAt_iff.mpr
    ⟨σ, W, V, Φ_z, φ_z, Φ_v, hx₀Θ, hWU, hΦ_v_cd, hΦ_v_unit, hΦ_z_coe,
      fun x _ ↦ ⟨rfl, rfl⟩, ?_⟩
  intro x u t hxW
  have hxtW : x t ∈ W := hxW.self_of_nhds
  have hxtU' : x t ∈ U' := hΘU' hxtW
  have hφ_z_diff : DifferentiableAt ℝ φ_z (x t) :=
    differentiableAt_of_diffeomorph (by simp) Φ_z (fun y hy ↦ hΦ_z_coe ⟨y, hy⟩) hxtW
  constructor
  · intro hx_deriv
    have hcomp_d := hφ_z_diff.hasFDerivAt.comp_hasDerivAt t hx_deriv
    rw [Function.comp_def, hpush (x t) hxtU' u] at hcomp_d
    exact hcomp_d
  · intro hz_deriv
    let ψ : EuclideanSpace ℝ (Fin 3) → E :=
      fun p ↦ if hp : p ∈ V then (Φ_z.symm ⟨p, hp⟩).1 else 0
    have hψ_eq : ∀ (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ V),
        (Φ_z.symm ⟨p, hp⟩).1 = ψ p := by
      intro p hp
      dsimp only [ψ]
      split_ifs
      rfl
    have hφxt_V : φ_z (x t) ∈ V := by
      rw [← hΦ_z_coe ⟨x t, hxtW⟩]
      exact (Φ_z ⟨x t, hxtW⟩).2
    have hψ_diff : DifferentiableAt ℝ ψ (φ_z (x t)) :=
      differentiableAt_of_diffeomorph (by simp) Φ_z.symm hψ_eq hφxt_V
    rw [← hpush (x t) hxtU' u] at hz_deriv
    have hback := hψ_diff.hasFDerivAt.comp_hasDerivAt t hz_deriv
    have hcancel :
        fderiv ℝ ψ (φ_z (x t)) (fderiv ℝ φ_z (x t) (driftlessTwoInput g₁ g₂ u (x t))) =
          driftlessTwoInput g₁ g₂ u (x t) := by
      rw [← ContinuousLinearMap.comp_apply,
        fderiv_comp_diffeomorph_symm (by simp) Φ_z (fun y hy ↦ hΦ_z_coe ⟨y, hy⟩) hψ_eq hxtW,
        ContinuousLinearMap.id_apply]
    rw [Function.comp_def, hcancel] at hback
    have hev : (fun s ↦ ψ (φ_z (x s))) =ᶠ[𝓝 t] x := by
      refine hxW.mono fun s hs ↦ ?_
      dsimp only
      have hsV : φ_z (x s) ∈ V := by
        rw [← hΦ_z_coe ⟨x s, hs⟩]
        exact (Φ_z ⟨x s, hs⟩).2
      rw [← hψ_eq (φ_z (x s)) hsV]
      have hsub : (⟨φ_z (x s), hsV⟩ : V) = Φ_z ⟨x s, hs⟩ :=
        Subtype.ext (hΦ_z_coe ⟨x s, hs⟩).symm
      rw [hsub, Φ_z.symm_apply_apply]
    exact hback.congr_of_eventuallyEq hev.symm

/-- **Necessity of nonvanishing input field and flatness determinant**: if `(g₁, g₂, φ)` is
locally equivalent to the canonical three-state chained form at `x₀` inside open `U`, with `g₁, g₂`
and `φ` smooth on `U` and `φ` decoupled from `g₂` on `U`, then `g₂ x₀ ≠ 0` and
`(flatnessLieMatrix g₁ g₂ φ x₀).det ≠ 0`. -/
theorem det_ne_zero_of_isChainedFormEquivalentAt
    {U : Set E} {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {x₀ : E}
    (hU : IsOpen U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U)
    (hφ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ φ x i) U)
    (hdec : IsSecondInputDecoupledOn g₂ φ U)
    (hcf : IsChainedFormEquivalentAt U g₁ g₂ φ x₀) :
    g₂ x₀ ≠ 0 ∧ (flatnessLieMatrix g₁ g₂ φ x₀).det ≠ 0 := by
  obtain ⟨σ, W, V, Φ_z, φ_z, Φ_v, hx₀W, hWU, hΦ_v_cd, hΦ_v_unit, hΦ_z_coe, hφ_z_out, hode⟩ :=
    isChainedFormEquivalentAt_iff.mp hcf
  have hx₀U : x₀ ∈ U := hWU hx₀W
  have hpush : ∀ y ∈ W, ∀ u : Fin 2 → ℝ,
      fderiv ℝ φ_z y (driftlessTwoInput g₁ g₂ u y) =
        driftlessTwoInput chainedFormField₁ chainedFormField₂ (Φ_v y *ᵥ u) (φ_z y) := by
    intro y hyW u
    let v : E := driftlessTwoInput g₁ g₂ u y
    let γ : ℝ → E := fun s ↦ y + s • v
    have hγ0 : γ 0 = y := by simp [γ]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγW : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ W :=
      hγ_cont.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds (hγ0.symm ▸ hyW))
    have hγ_v : HasDerivAt γ v 0 := by
      have hid : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id' (0 : ℝ)).smul_const v
      rw [one_smul] at hid
      exact hid.const_add y
    have hγ_deriv : HasDerivAt γ (driftlessTwoInput g₁ g₂ u (γ 0)) 0 := by
      rw [hγ0]; exact hγ_v
    have h1 := (hode γ u 0 hγW).mp hγ_deriv
    rw [hγ0] at h1
    have hφ_z_diff : DifferentiableAt ℝ φ_z (γ 0) := by
      rw [hγ0]
      exact differentiableAt_of_diffeomorph (by simp) Φ_z (fun z hz ↦ hΦ_z_coe ⟨z, hz⟩) hyW
    have h2 : HasDerivAt (fun s ↦ φ_z (γ s)) (fderiv ℝ φ_z y v) 0 := by
      have hc := hφ_z_diff.hasFDerivAt.comp_hasDerivAt 0 hγ_v
      rw [hγ0, Function.comp_def] at hc
      exact hc
    exact h2.unique h1
  have hpush_g₁ : ∀ y ∈ W,
      fderiv ℝ φ_z y (g₁ y) =
        Φ_v y 0 0 • chainedFormField₁ (φ_z y) + Φ_v y 1 0 • chainedFormField₂ (φ_z y) := by
    intro y hyW
    have hp := hpush y hyW ![1, 0]
    simp only [driftlessTwoInput_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      zero_smul, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_one, mul_zero] at hp
    exact hp
  have hpush_g₂ : ∀ y ∈ W,
      fderiv ℝ φ_z y (g₂ y) =
        Φ_v y 0 1 • chainedFormField₁ (φ_z y) + Φ_v y 1 1 • chainedFormField₂ (φ_z y) := by
    intro y hyW
    have hp := hpush y hyW ![0, 1]
    simp only [driftlessTwoInput_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul,
      one_smul, zero_add, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_zero, mul_one] at hp
    exact hp
  have hcoord_lieDeriv : ∀ y ∈ W, ∀ (X : E → E) (i : Fin 3),
      lieDeriv X (fun z ↦ φ_z z i) y = (fderiv ℝ φ_z y (X y)) i := by
    intro y hyW X i
    have hφ_z_diff : DifferentiableAt ℝ φ_z y :=
      differentiableAt_of_diffeomorph (by simp) Φ_z (fun z hz ↦ hΦ_z_coe ⟨z, hz⟩) hyW
    have hcomp : HasFDerivAt (fun z ↦ φ_z z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ φ_z y)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
        y hφ_z_diff.hasFDerivAt
    rw [lieDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hout0_eq : ∀ y ∈ W, ∀ (X : E → E),
      lieDeriv X (fun z ↦ φ z (σ 0)) y = (fderiv ℝ φ_z y (X y)) 0 := by
    intro y hyW X
    have hev : (fun z ↦ φ z (σ 0)) =ᶠ[𝓝 y] (fun z ↦ φ_z z 0) :=
      Filter.eventuallyEq_of_mem (W.isOpen.mem_nhds hyW) fun z hz ↦ (hφ_z_out z hz).1.symm
    rw [lieDeriv_def, hev.fderiv_eq, ← lieDeriv_def, hcoord_lieDeriv y hyW X 0]
  have hout1_eq : ∀ y ∈ W, ∀ (X : E → E),
      lieDeriv X (fun z ↦ φ z (σ 1)) y = (fderiv ℝ φ_z y (X y)) 1 := by
    intro y hyW X
    have hev : (fun z ↦ φ z (σ 1)) =ᶠ[𝓝 y] (fun z ↦ φ_z z 1) :=
      Filter.eventuallyEq_of_mem (W.isOpen.mem_nhds hyW) fun z hz ↦ (hφ_z_out z hz).2.symm
    rw [lieDeriv_def, hev.fderiv_eq, ← lieDeriv_def, hcoord_lieDeriv y hyW X 1]
  have hΦv01_zero : Φ_v x₀ 0 1 = 0 := by
    have h0 := hout0_eq x₀ hx₀W g₂
    rw [isSecondInputDecoupledOn_iff.mp hdec x₀ hx₀U (σ 0), hpush_g₂ x₀ hx₀W] at h0
    have hrhs : (Φ_v x₀ 0 1 • chainedFormField₁ (φ_z x₀) +
        Φ_v x₀ 1 1 • chainedFormField₂ (φ_z x₀)) 0 = Φ_v x₀ 0 1 := by
      change Φ_v x₀ 0 1 * chainedFormField₁ (φ_z x₀) 0 +
        Φ_v x₀ 1 1 * chainedFormField₂ (φ_z x₀) 0 = Φ_v x₀ 0 1
      simp
    rw [hrhs] at h0
    exact h0.symm
  have hdet_Φv : (Φ_v x₀).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (Φ_v x₀)).mp (hΦ_v_unit x₀ hx₀W)).ne_zero
  have hprod_ne : Φ_v x₀ 0 0 * Φ_v x₀ 1 1 ≠ 0 := by
    rw [Matrix.det_fin_two, hΦv01_zero, zero_mul, sub_zero] at hdet_Φv
    exact hdet_Φv
  have hΦv00_ne : Φ_v x₀ 0 0 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hΦv11_ne : Φ_v x₀ 1 1 ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hg₂_ne : g₂ x₀ ≠ 0 := by
    intro hg₂0
    have hp := hpush_g₂ x₀ hx₀W
    rw [hg₂0, map_zero] at hp
    have hc2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hp
    change (0 : ℝ) = Φ_v x₀ 0 1 * chainedFormField₁ (φ_z x₀) 2 +
      Φ_v x₀ 1 1 * chainedFormField₂ (φ_z x₀) 2 at hc2
    simp only [chainedFormField₁_apply_two, chainedFormField₂_apply_two, mul_zero, mul_one,
      zero_add] at hc2
    exact hΦv11_ne hc2.symm
  refine ⟨hg₂_ne, ?_⟩
  rw [← det_flatnessLieMatrix_perm_ne_zero_iff σ]
  have hL0_eq : ∀ y ∈ W, lieDeriv g₁ (fun z ↦ φ z (σ 0)) y = Φ_v y 0 0 := by
    intro y hyW
    rw [hout0_eq y hyW g₁, hpush_g₁ y hyW]
    change Φ_v y 0 0 * chainedFormField₁ (φ_z y) 0 +
      Φ_v y 1 0 * chainedFormField₂ (φ_z y) 0 = Φ_v y 0 0
    simp
  have hL1_eq : ∀ y ∈ W, lieDeriv g₁ (fun z ↦ φ z (σ 1)) y = Φ_v y 0 0 * φ_z y 2 := by
    intro y hyW
    rw [hout1_eq y hyW g₁, hpush_g₁ y hyW]
    change Φ_v y 0 0 * chainedFormField₁ (φ_z y) 1 +
      Φ_v y 1 0 * chainedFormField₂ (φ_z y) 1 = Φ_v y 0 0 * φ_z y 2
    simp
  have hg₂_φz2 : lieDeriv g₂ (fun z ↦ φ_z z 2) x₀ = Φ_v x₀ 1 1 := by
    rw [hcoord_lieDeriv x₀ hx₀W g₂ 2, hpush_g₂ x₀ hx₀W]
    change Φ_v x₀ 0 1 * chainedFormField₁ (φ_z x₀) 2 +
      Φ_v x₀ 1 1 * chainedFormField₂ (φ_z x₀) 2 = Φ_v x₀ 1 1
    simp
  have hΦv00_diff : DifferentiableAt ℝ (fun y ↦ Φ_v y 0 0) x₀ :=
    ((hΦ_v_cd 0 0).contDiffAt (W.isOpen.mem_nhds hx₀W)).differentiableAt (by simp)
  have hφz2_diff : DifferentiableAt ℝ (fun y ↦ φ_z y 2) x₀ := by
    have hφ_z_diff : DifferentiableAt ℝ φ_z x₀ :=
      differentiableAt_of_diffeomorph (by simp) Φ_z (fun z hz ↦ hΦ_z_coe ⟨z, hz⟩) hx₀W
    exact
      ((EuclideanSpace.proj (𝕜 := ℝ) 2 :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt).comp
        x₀ hφ_z_diff
  have hev0 : lieDeriv g₁ (fun z ↦ φ z (σ 0)) =ᶠ[𝓝 x₀] (fun y ↦ Φ_v y 0 0) :=
    Filter.eventuallyEq_of_mem (W.isOpen.mem_nhds hx₀W) hL0_eq
  have hev1 : lieDeriv g₁ (fun z ↦ φ z (σ 1)) =ᶠ[𝓝 x₀] (fun y ↦ Φ_v y 0 0 * φ_z y 2) :=
    Filter.eventuallyEq_of_mem (W.isOpen.mem_nhds hx₀W) hL1_eq
  have hg₁_diff : DifferentiableAt ℝ g₁ x₀ :=
    (hg₁.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt (by simp)
  have hg₂_diff : DifferentiableAt ℝ g₂ x₀ :=
    (hg₂.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt (by simp)
  have hdec_s : IsSecondInputDecoupledOn g₂ (fun y i ↦ φ y (σ i)) U :=
    isSecondInputDecoupledOn_iff.mpr fun y hy i ↦
      isSecondInputDecoupledOn_iff.mp hdec y hy (σ i)
  have hbr0 : lieDeriv (lieBracket g₁ g₂) (fun z ↦ φ z (σ 0)) x₀ =
      -lieDeriv g₂ (fun y ↦ Φ_v y 0 0) x₀ := by
    have hcomm := lieDeriv_second_lieDeriv_first_eq_neg_lieBracket hU hx₀U hdec_s hg₁_diff hg₂_diff
      ((hφ (σ 0)).contDiffAt (hU.mem_nhds hx₀U)) (by simp) (i := 0)
    have hcongr : lieDeriv g₂ (lieDeriv g₁ (fun z ↦ φ z (σ 0))) x₀ =
        lieDeriv g₂ (fun y ↦ Φ_v y 0 0) x₀ := by
      rw [lieDeriv_def, lieDeriv_def, hev0.fderiv_eq]
    linarith
  have hbr1 : lieDeriv (lieBracket g₁ g₂) (fun z ↦ φ z (σ 1)) x₀ =
      -(lieDeriv g₂ (fun y ↦ Φ_v y 0 0) x₀ * φ_z x₀ 2 + Φ_v x₀ 0 0 * Φ_v x₀ 1 1) := by
    have hcomm := lieDeriv_second_lieDeriv_first_eq_neg_lieBracket hU hx₀U hdec_s hg₁_diff hg₂_diff
      ((hφ (σ 1)).contDiffAt (hU.mem_nhds hx₀U)) (by simp) (i := 1)
    have hcongr : lieDeriv g₂ (lieDeriv g₁ (fun z ↦ φ z (σ 1))) x₀ =
        lieDeriv g₂ (fun y ↦ Φ_v y 0 0) x₀ * φ_z x₀ 2 + Φ_v x₀ 0 0 * Φ_v x₀ 1 1 := by
      rw [lieDeriv_def, hev1.fderiv_eq, ← lieDeriv_def, lieDeriv_fun_mul hΦv00_diff hφz2_diff,
        hg₂_φz2]
    linarith
  have hdet_val : (flatnessLieMatrix g₁ g₂ (fun y i ↦ φ y (σ i)) x₀).det =
      -(Φ_v x₀ 0 0) ^ 2 * Φ_v x₀ 1 1 := by
    rw [det_flatnessLieMatrix_eq, hL0_eq x₀ hx₀W, hL1_eq x₀ hx₀W, hbr0, hbr1]
    ring
  rw [hdet_val]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hΦv00_ne)) hΦv11_ne

/-- **Determinant characterization of local chained-form equivalence in dimension three**: under
smoothness and second-input decoupling on open `U ⊆ E` with `Module.finrank ℝ E = 3` and
`x₀ ∈ U`, `(g₁, g₂, φ)` is locally chained-form equivalent at `x₀` if and only if `g₂ x₀ ≠ 0` and
`(flatnessLieMatrix g₁ g₂ φ x₀).det ≠ 0`. -/
theorem isChainedFormEquivalentAt_iff_det_ne_zero
    {U : Set E} {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {x₀ : E}
    (hdim : Module.finrank ℝ E = 3) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U)
    (hφ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ φ x i) U)
    (hdec : IsSecondInputDecoupledOn g₂ φ U) :
    IsChainedFormEquivalentAt U g₁ g₂ φ x₀ ↔
      g₂ x₀ ≠ 0 ∧ (flatnessLieMatrix g₁ g₂ φ x₀).det ≠ 0 := by
  refine ⟨det_ne_zero_of_isChainedFormEquivalentAt hU hg₁ hg₂ hφ hdec, ?_⟩
  rintro ⟨_, hdet⟩
  exact isChainedFormEquivalentAt_of_det_ne_zero hdim hU hx₀ hg₁ hg₂ hφ hdec hdet

/-- **Equivalence of local chained-form transformability and Li–Respondek state-flatness in
dimension three**: under smoothness and second-input decoupling on open `U ⊆ E` with
`Module.finrank ℝ E = 3` and `x₀ ∈ U`, `IsChainedFormEquivalentAt U g₁ g₂ φ x₀` holds if and only
if `g₂ x₀ ≠ 0` and `IsLiRespondekFlatOutputAt g₁ g₂ φ x₀`. -/
theorem isChainedFormEquivalentAt_iff_isLiRespondekFlatOutputAt
    {U : Set E} {g₁ g₂ : E → E} {φ : E → Fin 2 → ℝ} {x₀ : E}
    (hdim : Module.finrank ℝ E = 3) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U)
    (hφ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ φ x i) U)
    (hdec : IsSecondInputDecoupledOn g₂ φ U) :
    IsChainedFormEquivalentAt U g₁ g₂ φ x₀ ↔
      g₂ x₀ ≠ 0 ∧ IsLiRespondekFlatOutputAt g₁ g₂ φ x₀ := by
  rw [isChainedFormEquivalentAt_iff_det_ne_zero hdim hU hx₀ hg₁ hg₂ hφ hdec]
  exact and_congr_right fun hg₂_ne ↦
    (isLiRespondekFlatOutputAt_iff_det_ne_zero hdim hx₀ hdec hg₂_ne).symm

end ChainedFormEquivalence

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section ChainedFormWitnesses

private lemma chainedFormField₂_ne_zero (z : EuclideanSpace ℝ (Fin 3)) :
    chainedFormField₂ z ≠ 0 := by
  intro h0
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h0
  simp only [chainedFormField₂_apply_two] at h2
  exact one_ne_zero h2

private lemma contDiffOn_chainedFormField₁ (U : Set (EuclideanSpace ℝ (Fin 3))) :
    ContDiffOn ℝ ∞ chainedFormField₁ U := by
  have heq : chainedFormField₁ = fun z : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (fun i : Fin 3 ↦
        (![(fun _ ↦ (1 : ℝ)), (fun w ↦ w 2), (fun _ ↦ 0)] i) z) := by
    ext z i; fin_cases i <;> rfl
  rw [heq]
  refine (contDiff_euclideanSpace_mk fun i ↦ ?_).contDiffOn
  fin_cases i
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  · exact contDiff_const

private lemma contDiffOn_chainedFormField₂ (U : Set (EuclideanSpace ℝ (Fin 3))) :
    ContDiffOn ℝ ∞ chainedFormField₂ U := by
  rw [chainedFormField₂_def]
  exact contDiffOn_const

private lemma contDiffOn_chainedFormOutput (U : Set (EuclideanSpace ℝ (Fin 3))) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦ chainedFormOutput z i) U := by
  rcases i with ⟨_ | _ | _, hi⟩
  · change ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦ chainedFormOutput z 0) U
    rw [funext chainedFormOutput_apply_zero]
    exact (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffOn
  · change ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦ chainedFormOutput z 1) U
    rw [funext chainedFormOutput_apply_one]
    exact (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffOn
  · omega

/-- The canonical chained form satisfies `IsLiRespondekFlatOutputAt` at every point
`z₀ : EuclideanSpace ℝ (Fin 3)`. -/
theorem isLiRespondekFlatOutputAt_chainedForm (z₀ : EuclideanSpace ℝ (Fin 3)) :
    IsLiRespondekFlatOutputAt chainedFormField₁ chainedFormField₂ chainedFormOutput z₀ := by
  rw [isLiRespondekFlatOutputAt_iff_det_ne_zero (U := Set.univ) (by simp) (Set.mem_univ z₀)
    (isSecondInputDecoupledOn_chainedForm Set.univ) (chainedFormField₂_ne_zero z₀),
    det_flatnessLieMatrix_chainedForm]
  exact neg_ne_zero.mpr one_ne_zero

/-- The canonical chained form satisfies `IsChainedFormEquivalentAt Set.univ` at every point
`z₀ : EuclideanSpace ℝ (Fin 3)`. -/
theorem isChainedFormEquivalentAt_chainedForm (z₀ : EuclideanSpace ℝ (Fin 3)) :
    IsChainedFormEquivalentAt Set.univ chainedFormField₁ chainedFormField₂
      chainedFormOutput z₀ := by
  refine isChainedFormEquivalentAt_of_det_ne_zero (by simp) isOpen_univ (Set.mem_univ z₀)
    (contDiffOn_chainedFormField₁ Set.univ) (contDiffOn_chainedFormField₂ Set.univ)
    (contDiffOn_chainedFormOutput Set.univ) (isSecondInputDecoupledOn_chainedForm Set.univ) ?_
  rw [det_flatnessLieMatrix_chainedForm]
  exact neg_ne_zero.mpr one_ne_zero

/-- Constant first input field `e₀ = (1, 0, 0)` of the involutive non-flat sharpness witness on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def involutiveTwoInputField₁ (_ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Unapplied function-level characterization of `Dynamics.involutiveTwoInputField₁`. -/
theorem involutiveTwoInputField₁_def :
    involutiveTwoInputField₁ =
      fun _ : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![1, 0, 0] := by rfl

/-- Pointwise evaluation of `Dynamics.involutiveTwoInputField₁`. -/
@[simp, grind =]
theorem involutiveTwoInputField₁_apply (z : EuclideanSpace ℝ (Fin 3)) :
    involutiveTwoInputField₁ z = WithLp.toLp 2 ![1, 0, 0] := by rfl

/-- **Involutive non-flatness sharpness witness**: for `g₁(z) = (1, 0, 0)`, `g₂(z) = (0, 0, 1)`,
and `φ(z) = (z₀, z₁)` on `EuclideanSpace ℝ (Fin 3)`, at every `z₀`:
- `dφ₀(z₀)` and `dφ₁(z₀)` are linearly independent;
- `ker dφ(z₀) ⊆ span ℝ {g₁ z₀, g₂ z₀}` and `¬ (span ℝ {g₁ z₀, g₂ z₀} ⊆ ker dφ(z₀))`;
- `g₂ z₀ ≠ 0` and `IsSecondInputDecoupledOn g₂ φ Set.univ`;
yet `lieBracket g₁ g₂ z₀ = 0`, so neither `IsLiRespondekFlatOutputAt` nor
`IsChainedFormEquivalentAt Set.univ` holds at `z₀`. -/
theorem involutiveTwoInput_sharpness (z₀ : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ
        (fun i : Fin 2 ↦ fderiv ℝ (fun z ↦ chainedFormOutput z i) z₀) ∧
      ({v : EuclideanSpace ℝ (Fin 3) |
          ∀ i : Fin 2, fderiv ℝ (fun z ↦ chainedFormOutput z i) z₀ v = 0} :
          Set (EuclideanSpace ℝ (Fin 3))) ⊆
        (Submodule.span ℝ {involutiveTwoInputField₁ z₀, chainedFormField₂ z₀} :
          Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ ((Submodule.span ℝ {involutiveTwoInputField₁ z₀, chainedFormField₂ z₀} :
            Set (EuclideanSpace ℝ (Fin 3))) ⊆
          {v : EuclideanSpace ℝ (Fin 3) |
            ∀ i : Fin 2, fderiv ℝ (fun z ↦ chainedFormOutput z i) z₀ v = 0}) ∧
      chainedFormField₂ z₀ ≠ 0 ∧
      IsSecondInputDecoupledOn chainedFormField₂ chainedFormOutput Set.univ ∧
      lieBracket involutiveTwoInputField₁ chainedFormField₂ z₀ = 0 ∧
      ¬ IsLiRespondekFlatOutputAt involutiveTwoInputField₁ chainedFormField₂
          chainedFormOutput z₀ ∧
      ¬ IsChainedFormEquivalentAt Set.univ involutiveTwoInputField₁ chainedFormField₂
          chainedFormOutput z₀ := by
  have hd0 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ chainedFormOutput z 0) z₀ =
      EuclideanSpace.proj (𝕜 := ℝ) 0 := by
    rw [funext chainedFormOutput_apply_zero, (hasFDerivAt_euclideanSpace_proj 0 z₀).fderiv]
  have hd1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ chainedFormOutput z 1) z₀ =
      EuclideanSpace.proj (𝕜 := ℝ) 1 := by
    rw [funext chainedFormOutput_apply_one, (hasFDerivAt_euclideanSpace_proj 1 z₀).fderiv]
  have hli : LinearIndependent ℝ
      (fun i : Fin 2 ↦ fderiv ℝ (fun z ↦ chainedFormOutput z i) z₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two, hd0, hd1] at hc
    have h0 : c 0 = 0 := by
      simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
        L (WithLp.toLp 2 ![1, 0, 0])) hc
    have h1 : c 1 = 0 := by
      simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
        L (WithLp.toLp 2 ![0, 1, 0])) hc
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hker_sub : ({v : EuclideanSpace ℝ (Fin 3) |
      ∀ i : Fin 2, fderiv ℝ (fun z ↦ chainedFormOutput z i) z₀ v = 0} :
      Set (EuclideanSpace ℝ (Fin 3))) ⊆
      (Submodule.span ℝ {involutiveTwoInputField₁ z₀, chainedFormField₂ z₀} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    intro v hv
    have hv0 : v 0 = 0 := by have h := hv 0; rw [hd0] at h; exact h
    have hv1 : v 1 = 0 := by have h := hv 1; rw [hd1] at h; exact h
    have hveq : v = v 2 • chainedFormField₂ z₀ := by
      ext i; fin_cases i <;> simp [hv0, hv1]
    rw [hveq]
    exact Submodule.smul_mem _ (v 2) (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hnot_sub : ¬ ((Submodule.span ℝ {involutiveTwoInputField₁ z₀, chainedFormField₂ z₀} :
      Set (EuclideanSpace ℝ (Fin 3))) ⊆
      {v : EuclideanSpace ℝ (Fin 3) |
        ∀ i : Fin 2, fderiv ℝ (fun z ↦ chainedFormOutput z i) z₀ v = 0}) := by
    intro hsub
    have hmem := hsub (Submodule.subset_span (Set.mem_insert _ _)) 0
    rw [hd0, involutiveTwoInputField₁_apply] at hmem
    exact one_ne_zero hmem
  have hbr0 : lieBracket involutiveTwoInputField₁ chainedFormField₂ z₀ = 0 := by
    have hb₁ : fderiv ℝ involutiveTwoInputField₁ z₀ = 0 := by
      rw [involutiveTwoInputField₁_def, fderiv_const_apply]
    have hb₂ : fderiv ℝ chainedFormField₂ z₀ = 0 := by
      rw [chainedFormField₂_def, fderiv_const_apply]
    rw [lieBracket_def, hb₁, hb₂]
    simp
  have hdet0 :
      (flatnessLieMatrix involutiveTwoInputField₁ chainedFormField₂ chainedFormOutput z₀).det =
        0 := by
    rw [det_flatnessLieMatrix_eq]
    have hl0 : lieDeriv (lieBracket involutiveTwoInputField₁ chainedFormField₂)
        (fun y ↦ chainedFormOutput y 0) z₀ = 0 := by rw [lieDeriv_def, hbr0, map_zero]
    have hl1 : lieDeriv (lieBracket involutiveTwoInputField₁ chainedFormField₂)
        (fun y ↦ chainedFormOutput y 1) z₀ = 0 := by rw [lieDeriv_def, hbr0, map_zero]
    rw [hl0, hl1]
    ring
  have hnot_lr :
      ¬ IsLiRespondekFlatOutputAt involutiveTwoInputField₁ chainedFormField₂
          chainedFormOutput z₀ := by
    rw [isLiRespondekFlatOutputAt_iff_det_ne_zero (U := Set.univ) (by simp) (Set.mem_univ z₀)
      (isSecondInputDecoupledOn_chainedForm Set.univ) (chainedFormField₂_ne_zero z₀)]
    exact not_not.mpr hdet0
  have hnot_cf :
      ¬ IsChainedFormEquivalentAt Set.univ involutiveTwoInputField₁ chainedFormField₂
          chainedFormOutput z₀ := by
    have hg₁_cd : ContDiffOn ℝ ∞ involutiveTwoInputField₁ Set.univ := by
      rw [involutiveTwoInputField₁_def]
      exact contDiffOn_const
    rw [isChainedFormEquivalentAt_iff_det_ne_zero (by simp) isOpen_univ (Set.mem_univ z₀)
      hg₁_cd (contDiffOn_chainedFormField₂ Set.univ)
      (contDiffOn_chainedFormOutput Set.univ) (isSecondInputDecoupledOn_chainedForm Set.univ)]
    rintro ⟨_, hne⟩
    exact hne hdet0
  exact ⟨hli, hker_sub, hnot_sub, chainedFormField₂_ne_zero z₀,
    isSecondInputDecoupledOn_chainedForm Set.univ, hbr0, hnot_lr, hnot_cf⟩

end ChainedFormWitnesses

end Dynamics
