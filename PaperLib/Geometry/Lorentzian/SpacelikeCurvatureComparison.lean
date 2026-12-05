/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Geometry.PseudoRiemannian.Lorentzian.SpacelikeLegendreDual
import PaperLib.Geometry.PseudoRiemannian.Lorentzian.SpacelikeMongeAmpere
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Curvature and Null-Support Comparison for Spacelike Graphs in `ℝ^{2,1}`

Theory of entire spacelike graphs `z = f(x, y)` in three-dimensional Minkowski space
`ℝ^{2,1}` (`dx² + dy² - dz²`), their intrinsic Gaussian curvature `spacelikeGaussCurvature`, their
null support function `spacelikeGraphNullSupport`, the Bonsante--Seppi--Smillie curvature and
null-support comparison theorem, its `iff` and constant-curvature uniqueness corollaries, and
necessity, interior maximum comparison, curved-hyperboloid benchmark, and sharpness counterexamples,
all proved unconditionally under standard Lean axioms.

## Main declarations

* Coordinate partial derivatives, gradient norm squared, Hessian determinant, Gaussian curvature,
  and null support function (`namespace Lorentzian`):
  `Lorentzian.spacelikePartialX`, `Lorentzian.spacelikePartialY`,
  `Lorentzian.spacelikeGradNormSq`, `Lorentzian.spacelikeHessianDet`,
  `Lorentzian.spacelikeGaussCurvature`, `Lorentzian.spacelikeGraphNullSupport`,
  `Lorentzian.spacelikeGradNormSq_eq_fderiv`,
  `Lorentzian.spacelikeGaussCurvature_eq_symm_fderiv`.
* Necessity, convexity curvature sign, and interior maximum comparison (standard Lean axioms):
  `Lorentzian.spacelikeGraphNullSupport_le_of_le`,
  `Lorentzian.spacelikeGaussCurvature_nonpos_of_convexOn`,
  `Lorentzian.spacelikeGaussCurvature_le_of_isLocalMax_sub`,
  `Lorentzian.not_isLocalMax_sub_of_spacelikeGaussCurvature_lt`.
* Curved hyperboloid family, intended-domain witness, and sharpness counterexamples (standard Lean
  axioms):
  `Lorentzian.spacelikeHyperboloid`,
  `Lorentzian.spacelikeGaussCurvature_spacelikeHyperboloid`,
  `Lorentzian.spacelikeGaussCurvature_unitHyperboloid`,
  `Lorentzian.spacelikeGraphNullSupport_spacelikeHyperboloid`,
  `Lorentzian.curved_hyperboloid_comparison_witness`,
  `Lorentzian.flat_planes_counterexample_zero_curvature_gap`,
  `Lorentzian.concave_hyperboloid_counterexample_without_convexity`.
* Bonsante--Seppi--Smillie comparison theorem and characterizations (proved under standard Lean
  axioms):
  `Lorentzian.spacelikeGraph_le_of_gaussCurvature_and_nullSupport`
  (Bonsante--Seppi--Smillie 2019, *Math. Ann.* 374(3-4), 1261--1309, Proposition 3.11),
  `Lorentzian.spacelikeGraph_le_iff_nullSupport_le`,
  `Lorentzian.spacelikeGraph_eq_of_gaussCurvature_eq_and_nullSupport_eq`,
  `Lorentzian.spacelikeGraph_eq_iff_nullSupport_eq`.

## Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Lorentzian

/-! ### 1. Partial Derivatives, Gradient Norm, Gaussian Curvature, and Null Support -/

section Definitions

/-- First coordinate partial derivative `f_x(q)` of a graph height function `f : ℝ × ℝ → ℝ` at
`q ∈ ℝ²`. -/
def spacelikePartialX (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, q.2)) q.1

/-- Second coordinate partial derivative `f_y(q)` of a graph height function `f : ℝ × ℝ → ℝ` at
`q ∈ ℝ²`. -/
def spacelikePartialY (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ f (q.1, y)) q.2

/-- Euclidean squared gradient norm `‖∇f(q)‖² = f_x(q)² + f_y(q)²` of `f : ℝ × ℝ → ℝ` at `q ∈ ℝ²`;
the graph `z = f(x, y)` in `ℝ^{2,1}` (`dx² + dy² - dz²`) is spacelike at `q` precisely when
`spacelikeGradNormSq f q < 1`. -/
def spacelikeGradNormSq (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (deriv (fun x ↦ f (x, q.2)) q.1) ^ 2 + (deriv (fun y ↦ f (q.1, y)) q.2) ^ 2

/-- Hessian determinant `f_{xx}(q) f_{yy}(q) - f_{xy}(q)²` of `f : ℝ × ℝ → ℝ` at `q ∈ ℝ²`. -/
def spacelikeHessianDet (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  spacelikePartialX (spacelikePartialX f) q * spacelikePartialY (spacelikePartialY f) q -
    spacelikePartialY (spacelikePartialX f) q ^ 2

/-- Intrinsic Gaussian curvature
`K_f(q) = -(f_{xx}(q) f_{yy}(q) - f_{xy}(q)²) / (1 - f_x(q)² - f_y(q)²)²` of the induced Riemannian
first fundamental form `dx² + dy² - df²` on a spacelike graph `z = f(x, y)` in `ℝ^{2,1}`. -/
def spacelikeGaussCurvature (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -spacelikeHessianDet f q / (1 - spacelikeGradNormSq f q) ^ 2

/-- Extended-real null support function
`φ_f(θ) = sup_{q ∈ ℝ²} (q_1 cos θ + q_2 sin θ - f(q)) ∈ EReal` of an entire graph `z = f(x, y)` in
`ℝ^{2,1}`, equal to `sup_{p ∈ Σ} ⟨p, (cos θ, sin θ, 1)⟩_{2,1}`. -/
def spacelikeGraphNullSupport (f : ℝ × ℝ → ℝ) (θ : ℝ) : EReal :=
  ⨆ q : ℝ × ℝ, ((q.1 * Real.cos θ + q.2 * Real.sin θ - f q : ℝ) : EReal)

theorem spacelikePartialX_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikePartialX f q = deriv (fun x ↦ f (x, q.2)) q.1 := rfl

theorem spacelikePartialY_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikePartialY f q = deriv (fun y ↦ f (q.1, y)) q.2 := rfl

theorem spacelikeGradNormSq_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikeGradNormSq f q =
      (deriv (fun x ↦ f (x, q.2)) q.1) ^ 2 + (deriv (fun y ↦ f (q.1, y)) q.2) ^ 2 := rfl

theorem spacelikeGradNormSq_eq_add_sq (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikeGradNormSq f q = spacelikePartialX f q ^ 2 + spacelikePartialY f q ^ 2 := rfl

theorem spacelikeHessianDet_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikeHessianDet f q =
      spacelikePartialX (spacelikePartialX f) q * spacelikePartialY (spacelikePartialY f) q -
        spacelikePartialY (spacelikePartialX f) q ^ 2 := rfl

theorem spacelikeGaussCurvature_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikeGaussCurvature f q =
      -spacelikeHessianDet f q / (1 - spacelikeGradNormSq f q) ^ 2 := rfl

theorem spacelikeGraphNullSupport_def (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    spacelikeGraphNullSupport f θ =
      ⨆ q : ℝ × ℝ, ((q.1 * Real.cos θ + q.2 * Real.sin θ - f q : ℝ) : EReal) := rfl

/-- `spacelikeGraphNullSupport` expressed as `sSup (Set.range ...)`. -/
theorem spacelikeGraphNullSupport_eq_sSup_range (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    spacelikeGraphNullSupport f θ =
      sSup (Set.range fun q : ℝ × ℝ ↦
        ((q.1 * Real.cos θ + q.2 * Real.sin θ - f q : ℝ) : EReal)) := rfl

/-- Nonnegativity of `spacelikeGradNormSq`. -/
theorem spacelikeGradNormSq_nonneg (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    0 ≤ spacelikeGradNormSq f q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp] theorem spacelikePartialX_const (c : ℝ) (q : ℝ × ℝ) :
    spacelikePartialX (fun _ ↦ c) q = 0 := deriv_const q.1 c

@[simp] theorem spacelikePartialY_const (c : ℝ) (q : ℝ × ℝ) :
    spacelikePartialY (fun _ ↦ c) q = 0 := deriv_const q.2 c

@[simp] theorem spacelikeGradNormSq_const (c : ℝ) (q : ℝ × ℝ) :
    spacelikeGradNormSq (fun _ ↦ c) q = 0 := by simp [spacelikeGradNormSq_eq_add_sq]

@[simp] theorem spacelikeHessianDet_const (c : ℝ) (q : ℝ × ℝ) :
    spacelikeHessianDet (fun _ ↦ c) q = 0 := by
  have hx : spacelikePartialX (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := funext (spacelikePartialX_const c)
  have hy : spacelikePartialY (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := funext (spacelikePartialY_const c)
  simp [spacelikeHessianDet_def, hx, hy]

@[simp] theorem spacelikeGaussCurvature_const (c : ℝ) (q : ℝ × ℝ) :
    spacelikeGaussCurvature (fun _ ↦ c) q = 0 := by simp [spacelikeGaussCurvature_def]

@[simp] theorem spacelikePartialX_neg (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikePartialX (-f) q = -spacelikePartialX f q :=
  show deriv (fun x ↦ -f (x, q.2)) q.1 = -deriv (fun x ↦ f (x, q.2)) q.1 from deriv.neg

@[simp] theorem spacelikePartialY_neg (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikePartialY (-f) q = -spacelikePartialY f q :=
  show deriv (fun y ↦ -f (q.1, y)) q.2 = -deriv (fun y ↦ f (q.1, y)) q.2 from deriv.neg

@[simp] theorem spacelikeGradNormSq_neg (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikeGradNormSq (-f) q = spacelikeGradNormSq f q := by simp [spacelikeGradNormSq_eq_add_sq]

@[simp] theorem spacelikeHessianDet_neg (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikeHessianDet (-f) q = spacelikeHessianDet f q := by
  have hx : spacelikePartialX (-f) = -spacelikePartialX f := funext (spacelikePartialX_neg f)
  have hy : spacelikePartialY (-f) = -spacelikePartialY f := funext (spacelikePartialY_neg f)
  rw [spacelikeHessianDet_def, spacelikeHessianDet_def, hx, hy,
    spacelikePartialX_neg, spacelikePartialY_neg, spacelikePartialY_neg]; ring

/-- Horizontal reflection `f ↦ -f` preserves `spacelikeGaussCurvature`. -/
@[simp] theorem spacelikeGaussCurvature_neg (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spacelikeGaussCurvature (-f) q = spacelikeGaussCurvature f q := by
  simp [spacelikeGaussCurvature_def]

/-- At any spacelike point (`spacelikeGradNormSq f q < 1`), `spacelikeGaussCurvature f q ≤ 0` holds
if and only if `0 ≤ spacelikeHessianDet f q`. -/
theorem spacelikeGaussCurvature_nonpos_iff_hessianDet_nonneg {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hsp : spacelikeGradNormSq f q < 1) :
    spacelikeGaussCurvature f q ≤ 0 ↔ 0 ≤ spacelikeHessianDet f q := by
  have hpos : 0 < (1 - spacelikeGradNormSq f q) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsp)
  rw [spacelikeGaussCurvature_def, div_nonpos_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨by linarith, hpos.le⟩⟩
  rcases h with ⟨_, hle⟩ | ⟨h1, _⟩ <;> linarith

/-- Pointwise evaluation bound `q_1 cos θ + q_2 sin θ - f(q) ≤ spacelikeGraphNullSupport f θ`. -/
theorem le_spacelikeGraphNullSupport (f : ℝ × ℝ → ℝ) (θ : ℝ) (q : ℝ × ℝ) :
    ((q.1 * Real.cos θ + q.2 * Real.sin θ - f q : ℝ) : EReal) ≤ spacelikeGraphNullSupport f θ :=
  le_iSup (fun p : ℝ × ℝ ↦ ((p.1 * Real.cos θ + p.2 * Real.sin θ - f p : ℝ) : EReal)) q

@[grind =] theorem spacelikeGraphNullSupport_le_iff {f : ℝ × ℝ → ℝ} {θ : ℝ} {b : EReal} :
    spacelikeGraphNullSupport f θ ≤ b ↔
      ∀ q : ℝ × ℝ, ((q.1 * Real.cos θ + q.2 * Real.sin θ - f q : ℝ) : EReal) ≤ b := iSup_le_iff

@[grind =] theorem spacelikeGraphNullSupport_le_coe_iff {f : ℝ × ℝ → ℝ} {θ c : ℝ} :
    spacelikeGraphNullSupport f θ ≤ (c : EReal) ↔
      ∀ q : ℝ × ℝ, q.1 * Real.cos θ + q.2 * Real.sin θ - f q ≤ c := by
  rw [spacelikeGraphNullSupport_le_iff]; simp only [EReal.coe_le_coe_iff]

/-- The null support function of an entire graph never takes the value `⊥`. -/
theorem spacelikeGraphNullSupport_ne_bot (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    spacelikeGraphNullSupport f θ ≠ ⊥ := fun hbot ↦ by
  have hle := le_spacelikeGraphNullSupport f θ (0, 0)
  rw [hbot, le_bot_iff] at hle; exact EReal.coe_ne_bot _ hle

@[simp] theorem spacelikeGraphNullSupport_add_two_pi (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    spacelikeGraphNullSupport f (θ + 2 * Real.pi) = spacelikeGraphNullSupport f θ := by
  simp [spacelikeGraphNullSupport_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem ereal_eq_top_of_forall_coe_le {x : EReal}
    (h : ∀ M : ℝ, (M : EReal) ≤ x) : x = ⊤ := by
  cases x with
  | top => rfl
  | bot => exact False.elim (EReal.coe_ne_bot 0 (le_bot_iff.mp (h 0)))
  | coe r =>
    exact False.elim (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (lt_add_one r)) (h (r + 1)))

private theorem mul_cos_add_mul_sin (t θ : ℝ) :
    t * Real.cos θ * Real.cos θ + t * Real.sin θ * Real.sin θ = t := by
  calc t * Real.cos θ * Real.cos θ + t * Real.sin θ * Real.sin θ
    _ = t * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = t := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Every constant horizontal plane `z = c` has null support function identically equal to `⊤`. -/
@[simp]
theorem spacelikeGraphNullSupport_const (c θ : ℝ) :
    spacelikeGraphNullSupport (fun _ ↦ c) θ = ⊤ := by
  refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
  refine le_trans ?_
    (le_spacelikeGraphNullSupport (fun _ ↦ c) θ ((M + c) * Real.cos θ, (M + c) * Real.sin θ))
  rw [EReal.coe_le_coe_iff]
  linarith [mul_cos_add_mul_sin (M + c) θ]

end Definitions

/-! ### 2. Fréchet-Derivative Bridges, Necessity, Convexity Sign, and Interior Maximum Principle -/

section CalculusAndMaximumPrinciple

private theorem hasDerivAt_lineSlice {g : ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ} (u : ℝ × ℝ) {t : ℝ}
    (hg : DifferentiableAt ℝ g (q₀ + t • u)) :
    HasDerivAt (fun s : ℝ ↦ g (q₀ + s • u)) (fderiv ℝ g (q₀ + t • u) u) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ q₀ + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add q₀
  exact hg.hasFDerivAt.comp_hasDerivAt t hline

/-- At a differentiable point `q`, `spacelikePartialX f q` agrees with `fderiv ℝ f q (1, 0)`. -/
theorem spacelikePartialX_eq_fderiv {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    spacelikePartialX f q = fderiv ℝ f q (1, 0) := by
  have hpt : ((0 : ℝ), q.2) + q.1 • ((1 : ℝ), (0 : ℝ)) = q := by ext <;> simp
  have hd := hasDerivAt_lineSlice (q₀ := ((0 : ℝ), q.2)) ((1 : ℝ), (0 : ℝ)) (t := q.1)
    (hpt.symm ▸ hf)
  have hfun : (fun s : ℝ ↦ f (((0 : ℝ), q.2) + s • ((1 : ℝ), (0 : ℝ)))) = fun x ↦ f (x, q.2) := by
    ext s; congr 1; ext <;> simp
  rw [hfun, hpt] at hd
  exact hd.deriv

/-- At a differentiable point `q`, `spacelikePartialY f q` agrees with `fderiv ℝ f q (0, 1)`. -/
theorem spacelikePartialY_eq_fderiv {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    spacelikePartialY f q = fderiv ℝ f q (0, 1) := by
  have hpt : (q.1, (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) = q := by ext <;> simp
  have hd := hasDerivAt_lineSlice (q₀ := (q.1, (0 : ℝ))) ((0 : ℝ), (1 : ℝ)) (t := q.2)
    (hpt.symm ▸ hf)
  have hfun : (fun s : ℝ ↦ f ((q.1, (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ)))) = fun y ↦ f (q.1, y) := by
    ext s; congr 1; ext <;> simp
  rw [hfun, hpt] at hd
  exact hd.deriv

/-- At a differentiable point `q`, `fderiv ℝ f q u = u.1 * f_x(q) + u.2 * f_y(q)`. -/
theorem fderiv_apply_eq_spacelikePartials {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) (u : ℝ × ℝ) :
    fderiv ℝ f q u = u.1 * spacelikePartialX f q + u.2 * spacelikePartialY f q := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← spacelikePartialX_eq_fderiv hf, ← spacelikePartialY_eq_fderiv hf]

/-- At a differentiable point `q`, `spacelikeGradNormSq f q` agrees with
`(fderiv ℝ f q (1, 0))² + (fderiv ℝ f q (0, 1))²`. -/
theorem spacelikeGradNormSq_eq_fderiv {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    spacelikeGradNormSq f q = (fderiv ℝ f q (1, 0)) ^ 2 + (fderiv ℝ f q (0, 1)) ^ 2 := by
  rw [spacelikeGradNormSq_eq_add_sq, spacelikePartialX_eq_fderiv hf, spacelikePartialY_eq_fderiv hf]

private theorem contDiff_one_spacelikePartial {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f)
    (v : ℝ × ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ f p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hc2.fderiv_right (by norm_num))

private theorem fderiv_spacelikePartial_apply {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f)
    (v w : ℝ × ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ f p v) q w = fderiv ℝ (fderiv ℝ f) q w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hc2.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have happ : HasFDerivAt (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ f p))
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) q)) q :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q hd.hasFDerivAt
  change fderiv ℝ (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ f p)) q w = _
  rw [happ.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private theorem spacelikePartialX_eq_fun_fderiv {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f) :
    spacelikePartialX f = fun p ↦ fderiv ℝ f p (1, 0) :=
  funext fun p ↦ spacelikePartialX_eq_fderiv (hc2.differentiable (by decide) p)

private theorem spacelikePartialY_eq_fun_fderiv {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f) :
    spacelikePartialY f = fun p ↦ fderiv ℝ f p (0, 1) :=
  funext fun p ↦ spacelikePartialY_eq_fderiv (hc2.differentiable (by decide) p)

private theorem differentiable_spacelikePartialX {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f) :
    Differentiable ℝ (spacelikePartialX f) := by
  rw [spacelikePartialX_eq_fun_fderiv hc2]
  exact (contDiff_one_spacelikePartial hc2 (1, 0)).differentiable one_ne_zero

private theorem differentiable_spacelikePartialY {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f) :
    Differentiable ℝ (spacelikePartialY f) := by
  rw [spacelikePartialY_eq_fun_fderiv hc2]
  exact (contDiff_one_spacelikePartial hc2 (0, 1)).differentiable one_ne_zero

/-- Symmetry of mixed partial derivatives `f_{xy}(q) = f_{yx}(q)` for `C²` functions on `ℝ²`. -/
theorem spacelikePartialY_spacelikePartialX_eq {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f)
    (q : ℝ × ℝ) :
    spacelikePartialY (spacelikePartialX f) q = spacelikePartialX (spacelikePartialY f) q := by
  have hdx := differentiable_spacelikePartialX hc2 q
  have hdy := differentiable_spacelikePartialY hc2 q
  rw [spacelikePartialY_eq_fderiv hdx, spacelikePartialX_eq_fderiv hdy,
    spacelikePartialX_eq_fun_fderiv hc2, spacelikePartialY_eq_fun_fderiv hc2,
    fderiv_spacelikePartial_apply hc2, fderiv_spacelikePartial_apply hc2]
  exact hc2.contDiffAt.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

/-- Expresses `spacelikeGaussCurvature` of a `C²` function via iterated Fréchet derivatives and the
symmetrized mixed partial derivative `((f_{xy} + f_{yx}) / 2)²`. -/
theorem spacelikeGaussCurvature_eq_symm_fderiv {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f)
    (q : ℝ × ℝ) :
    spacelikeGaussCurvature f q =
      -(fderiv ℝ (fun p ↦ fderiv ℝ f p (1, 0)) q (1, 0) *
          fderiv ℝ (fun p ↦ fderiv ℝ f p (0, 1)) q (0, 1) -
        ((fderiv ℝ (fun p ↦ fderiv ℝ f p (1, 0)) q (0, 1) +
            fderiv ℝ (fun p ↦ fderiv ℝ f p (0, 1)) q (1, 0)) / 2) ^ 2) /
        (1 - ((fderiv ℝ f q (1, 0)) ^ 2 + (fderiv ℝ f q (0, 1)) ^ 2)) ^ 2 := by
  have hdx := differentiable_spacelikePartialX hc2 q
  have hdy := differentiable_spacelikePartialY hc2 q
  have hpx := spacelikePartialX_eq_fun_fderiv hc2
  have hpy := spacelikePartialY_eq_fun_fderiv hc2
  have hsym := (spacelikePartialY_spacelikePartialX_eq hc2 q).symm
  rw [spacelikeGaussCurvature_def, spacelikeHessianDet_def,
    spacelikeGradNormSq_eq_fderiv (hc2.differentiable (by decide) q),
    ← hpx, ← hpy, ← spacelikePartialX_eq_fderiv hdx, ← spacelikePartialY_eq_fderiv hdy,
    ← spacelikePartialY_eq_fderiv hdx, ← spacelikePartialX_eq_fderiv hdy, hsym]
  ring

/-- **Necessity of null-support domination**: if `f_-(q) ≤ f_+(q)` for all `q ∈ ℝ²` (equivalently,
the graph of `f_+` lies in the causal future of the graph of `f_-`), then
`φ_{f_+}(θ) ≤ φ_{f_-}(θ)` for all `θ ∈ ℝ`. -/
theorem spacelikeGraphNullSupport_le_of_le {fPlus fMinus : ℝ × ℝ → ℝ}
    (hle : ∀ q : ℝ × ℝ, fMinus q ≤ fPlus q) (θ : ℝ) :
    spacelikeGraphNullSupport fPlus θ ≤ spacelikeGraphNullSupport fMinus θ := by
  rw [spacelikeGraphNullSupport_le_iff]
  intro q
  refine le_trans ?_ (le_spacelikeGraphNullSupport fMinus θ q)
  rw [EReal.coe_le_coe_iff]
  linarith [hle q]

private theorem hasDerivAt_directionalFirstDeriv {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f)
    (q₀ u : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (q₀ + s • u))
      (u.1 * spacelikePartialX f (q₀ + t • u) + u.2 * spacelikePartialY f (q₀ + t • u)) t := by
  have hd : DifferentiableAt ℝ f (q₀ + t • u) := (hc2.differentiable (by decide)) _
  exact (hasDerivAt_lineSlice u hd).congr_deriv (fderiv_apply_eq_spacelikePartials hd u)

private theorem hasDerivAt_directionalSecondDeriv {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f)
    (q₀ u : ℝ × ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ u.1 * spacelikePartialX f (q₀ + s • u) + u.2 * spacelikePartialY f (q₀ + s • u))
      (spacelikePartialX (spacelikePartialX f) q₀ * u.1 ^ 2 +
        2 * spacelikePartialY (spacelikePartialX f) q₀ * u.1 * u.2 +
        spacelikePartialY (spacelikePartialY f) q₀ * u.2 ^ 2) 0 := by
  have hdx := differentiable_spacelikePartialX hc2 (q₀ + (0 : ℝ) • u)
  have hdy := differentiable_spacelikePartialY hc2 (q₀ + (0 : ℝ) • u)
  have hx := hasDerivAt_lineSlice (q₀ := q₀) u (t := 0) hdx
  have hy := hasDerivAt_lineSlice (q₀ := q₀) u (t := 0) hdy
  rw [fderiv_apply_eq_spacelikePartials hdx u] at hx
  rw [fderiv_apply_eq_spacelikePartials hdy u] at hy
  simp only [zero_smul, add_zero] at hx hy
  have hsym := spacelikePartialY_spacelikePartialX_eq hc2 q₀
  exact ((hx.const_mul u.1).add (hy.const_mul u.2)).congr_deriv (by rw [← hsym]; ring)

private theorem quadForm_nonneg_of_convexOn {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) (q₀ u : ℝ × ℝ) :
    0 ≤ spacelikePartialX (spacelikePartialX f) q₀ * u.1 ^ 2 +
      2 * spacelikePartialY (spacelikePartialX f) q₀ * u.1 * u.2 +
      spacelikePartialY (spacelikePartialY f) q₀ * u.2 ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ f (q₀ + s • u)
  let ψ : ℝ → ℝ := fun s ↦
    u.1 * spacelikePartialX f (q₀ + s • u) + u.2 * spacelikePartialY f (q₀ + s • u)
  have hconv_φ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hpt : q₀ + (a * s + b * t) • u = a • (q₀ + s • u) + b • (q₀ + t • u) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -q₀.1 * hab
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -q₀.2 * hab
    simpa only [φ, smul_eq_mul, hpt] using hconv.2 (mem_univ _) (mem_univ _) ha hb hab
  have hd_φ : ∀ s, HasDerivAt φ (ψ s) s := hasDerivAt_directionalFirstDeriv hc2 q₀ u
  have hderiv_eq : deriv φ = ψ := funext fun s ↦ (hd_φ s).deriv
  have hmono : Monotone ψ := by
    intro s t hst
    have hm := hconv_φ.monotoneOn_deriv (fun r _ ↦ (hd_φ r).differentiableAt) (mem_univ s)
      (mem_univ t) hst
    rwa [hderiv_eq] at hm
  have hd2 := hasDerivAt_directionalSecondDeriv hc2 q₀ u
  have hslope : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ slope ψ 0 s := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hmono hs.le)) hs.le
  exact ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp hd2).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht))
    hslope

private theorem quadForm2_det_nonneg {a b c : ℝ}
    (h : ∀ u : ℝ × ℝ, 0 ≤ a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2) :
    0 ≤ a * c - b ^ 2 := by
  have ha : 0 ≤ a := by simpa using h (1, 0)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb : b = 0 := by
      by_contra hb0
      have h1 := h ((c + 1) / (2 * b), -1)
      have h2 : 0 * ((c + 1) / (2 * b)) ^ 2 + 2 * b * ((c + 1) / (2 * b)) * (-1) +
          c * (-1) ^ 2 = -1 := by field_simp [hb0]; ring
      linarith
    simp [hb]
  · have h1 := h (b, -a)
    have h2 : a * (a * b ^ 2 + 2 * b * b * (-a) + c * (-a) ^ 2) = a ^ 2 * (a * c - b ^ 2) := by
      ring
    exact nonneg_of_mul_nonneg_right (h2 ▸ mul_nonneg ha_pos.le h1) (sq_pos_of_pos ha_pos)

private theorem quadForm2_det_mono {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hA : ∀ u : ℝ × ℝ, 0 ≤ a₁ * u.1 ^ 2 + 2 * b₁ * u.1 * u.2 + c₁ * u.2 ^ 2)
    (hAB : ∀ u : ℝ × ℝ,
      a₁ * u.1 ^ 2 + 2 * b₁ * u.1 * u.2 + c₁ * u.2 ^ 2 ≤
        a₂ * u.1 ^ 2 + 2 * b₂ * u.1 * u.2 + c₂ * u.2 ^ 2) :
    a₁ * c₁ - b₁ ^ 2 ≤ a₂ * c₂ - b₂ ^ 2 := by
  let da := a₂ - a₁
  let db := b₂ - b₁
  let dc := c₂ - c₁
  have hD : ∀ u : ℝ × ℝ, 0 ≤ da * u.1 ^ 2 + 2 * db * u.1 * u.2 + dc * u.2 ^ 2 := fun u ↦ by
    dsimp only [da, db, dc]; linarith [hAB u]
  have hdetA : 0 ≤ a₁ * c₁ - b₁ ^ 2 := quadForm2_det_nonneg hA
  have hdetD : 0 ≤ da * dc - db ^ 2 := quadForm2_det_nonneg hD
  have ha₁ : 0 ≤ a₁ := by simpa using hA (1, 0)
  have hc₁ : 0 ≤ c₁ := by simpa using hA (0, 1)
  have hda : 0 ≤ da := by simpa using hD (1, 0)
  have hcross : 0 ≤ a₁ * dc - 2 * b₁ * db + c₁ * da := by
    rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
    · have hb₁ : b₁ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg b₁))
      rw [hb₁]; simp [mul_nonneg hc₁ hda]
    · have htest := hD (b₁, -a₁)
      have hid : a₁ * (a₁ * dc - 2 * b₁ * db + c₁ * da) =
          (da * b₁ ^ 2 + 2 * db * b₁ * (-a₁) + dc * (-a₁) ^ 2) + (a₁ * c₁ - b₁ ^ 2) * da := by
        ring
      exact nonneg_of_mul_nonneg_right
        (hid.symm ▸ add_nonneg htest (mul_nonneg hdetA hda)) ha₁_pos
  have hexp : (a₂ * c₂ - b₂ ^ 2) - (a₁ * c₁ - b₁ ^ 2) =
      (da * dc - db ^ 2) + (a₁ * dc - 2 * b₁ * db + c₁ * da) := by
    dsimp only [da, db, dc]; ring
  linarith

/-- **Convexity implies nonpositive Gaussian curvature**: every `C²` convex function on `ℝ²`
satisfies `spacelikeGaussCurvature f q ≤ 0` at every spacelike point `q`. -/
theorem spacelikeGaussCurvature_nonpos_of_convexOn {f : ℝ × ℝ → ℝ}
    (hc2 : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {q : ℝ × ℝ} (hsp : spacelikeGradNormSq f q < 1) :
    spacelikeGaussCurvature f q ≤ 0 := by
  rw [spacelikeGaussCurvature_nonpos_iff_hessianDet_nonneg hsp, spacelikeHessianDet_def]
  exact quadForm2_det_nonneg (quadForm_nonneg_of_convexOn hc2 hconv q)

/-- **Classical interior maximum comparison**: if `fPlus, fMinus : ℝ × ℝ → ℝ` are `C²`, `fMinus` is
convex on `ℝ²` and spacelike at `q₀`, and `fMinus - fPlus` attains a local maximum at `q₀`, then
`spacelikeGaussCurvature fPlus q₀ ≤ spacelikeGaussCurvature fMinus q₀`. -/
theorem spacelikeGaussCurvature_le_of_isLocalMax_sub {fPlus fMinus : ℝ × ℝ → ℝ}
    (hc2Plus : ContDiff ℝ 2 fPlus) (hc2Minus : ContDiff ℝ 2 fMinus)
    (hconvMinus : ConvexOn ℝ Set.univ fMinus) {q₀ : ℝ × ℝ}
    (hspMinus : spacelikeGradNormSq fMinus q₀ < 1)
    (hmax : IsLocalMax (fun q ↦ fMinus q - fPlus q) q₀) :
    spacelikeGaussCurvature fPlus q₀ ≤ spacelikeGaussCurvature fMinus q₀ := by
  have hdPlus : Differentiable ℝ fPlus := hc2Plus.differentiable (by decide)
  have hdMinus : Differentiable ℝ fMinus := hc2Minus.differentiable (by decide)
  have hfderiv0 : fderiv ℝ (fMinus - fPlus) q₀ = 0 := hmax.fderiv_eq_zero
  have hfderiv_eq : fderiv ℝ fMinus q₀ = fderiv ℝ fPlus q₀ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hsub := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L v)
      (fderiv_sub (hdMinus q₀) (hdPlus q₀))
    rw [hfderiv0] at hsub
    simp only [zero_apply, sub_apply] at hsub
    linarith
  have hgrad_eq : spacelikeGradNormSq fPlus q₀ = spacelikeGradNormSq fMinus q₀ := by
    rw [spacelikeGradNormSq_eq_fderiv (hdPlus q₀), spacelikeGradNormSq_eq_fderiv (hdMinus q₀),
      hfderiv_eq]
  have hquad_le : ∀ u : ℝ × ℝ,
      spacelikePartialX (spacelikePartialX fMinus) q₀ * u.1 ^ 2 +
        2 * spacelikePartialY (spacelikePartialX fMinus) q₀ * u.1 * u.2 +
        spacelikePartialY (spacelikePartialY fMinus) q₀ * u.2 ^ 2 ≤
      spacelikePartialX (spacelikePartialX fPlus) q₀ * u.1 ^ 2 +
        2 * spacelikePartialY (spacelikePartialX fPlus) q₀ * u.1 * u.2 +
        spacelikePartialY (spacelikePartialY fPlus) q₀ * u.2 ^ 2 := by
    intro u
    let φ : ℝ → ℝ := fun s ↦ fMinus (q₀ + s • u) - fPlus (q₀ + s • u)
    let ψ : ℝ → ℝ := fun s ↦
      (u.1 * spacelikePartialX fMinus (q₀ + s • u) +
          u.2 * spacelikePartialY fMinus (q₀ + s • u)) -
        (u.1 * spacelikePartialX fPlus (q₀ + s • u) +
          u.2 * spacelikePartialY fPlus (q₀ + s • u))
    have hmax_φ : IsLocalMax φ 0 := by
      have htend : Tendsto (fun s : ℝ ↦ q₀ + s • u) (𝓝 0) (𝓝 q₀) := by
        simpa using (show ContinuousAt (fun s : ℝ ↦ q₀ + s • u) 0 by fun_prop).tendsto
      simpa [IsLocalMax, IsMaxFilter, φ] using htend.eventually hmax
    have hd_φ : ∀ s, HasDerivAt φ (ψ s) s := fun s ↦
      (hasDerivAt_directionalFirstDeriv hc2Minus q₀ u s).sub
        (hasDerivAt_directionalFirstDeriv hc2Plus q₀ u s)
    have hψ0 : ψ 0 = 0 := by
      have h0 := hmax_φ.deriv_eq_zero
      rwa [(hd_φ 0).deriv] at h0
    have hd2_ψ := (hasDerivAt_directionalSecondDeriv hc2Minus q₀ u).sub
      (hasDerivAt_directionalSecondDeriv hc2Plus q₀ u)
    by_contra! hgt
    have hpos : 0 <
        (spacelikePartialX (spacelikePartialX fMinus) q₀ * u.1 ^ 2 +
          2 * spacelikePartialY (spacelikePartialX fMinus) q₀ * u.1 * u.2 +
          spacelikePartialY (spacelikePartialY fMinus) q₀ * u.2 ^ 2) -
        (spacelikePartialX (spacelikePartialX fPlus) q₀ * u.1 ^ 2 +
          2 * spacelikePartialY (spacelikePartialX fPlus) q₀ * u.1 * u.2 +
          spacelikePartialY (spacelikePartialY fPlus) q₀ * u.2 ^ 2) := sub_pos.mpr hgt
    rcases Metric.mem_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp hd2_ψ).eventually (lt_mem_nhds hpos)) with ⟨δ₁, hδ₁, hb₁⟩
    rcases Metric.mem_nhds_iff.mp hmax_φ with ⟨δ₂, hδ₂, hb₂⟩
    let t : ℝ := min δ₁ δ₂ / 2
    have ht_pos : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have ht_δ₁ : t < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
    have ht_δ₂ : t < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
    rcases exists_hasDerivAt_eq_slope φ ψ ht_pos
      (fun s _ ↦ (hd_φ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hd_φ s) with ⟨c, hc_Ioo, hc_eq⟩
    have hφt : φ t ≤ φ 0 := hb₂ (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht_pos]; exact ht_δ₂)
    have hψc_le : ψ c ≤ 0 := by
      rw [hc_eq, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφt) ht_pos.le
    have hslope_pos : 0 < slope ψ 0 c := hb₁ ⟨by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hc_Ioo.1]
      exact hc_Ioo.2.trans ht_δ₁, hc_Ioo.1.ne'⟩
    rw [slope_def_field, hψ0, sub_zero, sub_zero, div_pos_iff_of_pos_right hc_Ioo.1] at hslope_pos
    linarith
  have hdet_le : spacelikeHessianDet fMinus q₀ ≤ spacelikeHessianDet fPlus q₀ := by
    rw [spacelikeHessianDet_def, spacelikeHessianDet_def]
    exact quadForm2_det_mono (quadForm_nonneg_of_convexOn hc2Minus hconvMinus q₀) hquad_le
  have hdenom_pos : 0 < (1 - spacelikeGradNormSq fMinus q₀) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hspMinus)
  rw [spacelikeGaussCurvature_def, spacelikeGaussCurvature_def, hgrad_eq]
  exact div_le_div_of_nonneg_right (neg_le_neg hdet_le) hdenom_pos.le

/-- **Strict interior maximum obstruction**: under a strict Gaussian curvature gap
`spacelikeGaussCurvature fMinus q₀ < spacelikeGaussCurvature fPlus q₀` with `fMinus` convex and
spacelike at `q₀`, `fMinus - fPlus` cannot attain a local maximum at `q₀`. -/
theorem not_isLocalMax_sub_of_spacelikeGaussCurvature_lt {fPlus fMinus : ℝ × ℝ → ℝ}
    (hc2Plus : ContDiff ℝ 2 fPlus) (hc2Minus : ContDiff ℝ 2 fMinus)
    (hconvMinus : ConvexOn ℝ Set.univ fMinus) {q₀ : ℝ × ℝ}
    (hspMinus : spacelikeGradNormSq fMinus q₀ < 1)
    (hcurv : spacelikeGaussCurvature fMinus q₀ < spacelikeGaussCurvature fPlus q₀) :
    ¬ IsLocalMax (fun q ↦ fMinus q - fPlus q) q₀ :=
  fun hmax ↦ not_le_of_gt hcurv
    (spacelikeGaussCurvature_le_of_isLocalMax_sub hc2Plus hc2Minus hconvMinus hspMinus hmax)

end CalculusAndMaximumPrinciple

/-! ### 3. Curved Hyperboloids, Intended-Domain Witness, and Sharpness Counterexamples -/

section HyperboloidAndWitnesses

/-- The future hyperboloid height function `f_a(x, y) = √(a + x² + y²)` on `ℝ²`, whose graph for
`a > 0` is the rescaled hyperbolic plane `√a · ℍ² ⊂ ℝ^{2,1}` of constant Gaussian curvature `-1/a`
and identically vanishing null support function. -/
def spacelikeHyperboloid (a : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (a + q.1 ^ 2 + q.2 ^ 2)

theorem spacelikeHyperboloid_def (a : ℝ) (q : ℝ × ℝ) :
    spacelikeHyperboloid a q = Real.sqrt (a + q.1 ^ 2 + q.2 ^ 2) := rfl

@[simp]
theorem spacelikeHyperboloid_apply (a : ℝ) (q : ℝ × ℝ) :
    spacelikeHyperboloid a q = Real.sqrt (a + q.1 ^ 2 + q.2 ^ 2) := rfl

private theorem hyperboloid_radicand_pos {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    0 < a + q.1 ^ 2 + q.2 ^ 2 :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha (sq_nonneg q.1)) (sq_nonneg q.2)

/-- For `a > 0`, `spacelikeHyperboloid a` is `C^n` smooth on `ℝ²` for every `n`. -/
theorem contDiff_spacelikeHyperboloid {a : ℝ} (ha : 0 < a) {n : WithTop ℕ∞} :
    ContDiff ℝ n (spacelikeHyperboloid a) := by
  have hrad : ContDiff ℝ n (fun q : ℝ × ℝ ↦ a + q.1 ^ 2 + q.2 ^ 2) :=
    (contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)
  exact hrad.sqrt fun q ↦ (hyperboloid_radicand_pos ha q).ne'

/-- For `a ≥ 0`, `spacelikeHyperboloid a` is convex on `ℝ²`. -/
theorem convexOn_spacelikeHyperboloid {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (spacelikeHyperboloid a) := by
  refine ⟨convex_univ, fun p _ q _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  let Rp := Real.sqrt (a + p.1 ^ 2 + p.2 ^ 2)
  let Rq := Real.sqrt (a + q.1 ^ 2 + q.2 ^ 2)
  have hRp_sq : Rp ^ 2 = a + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hRq_sq : Rq ^ 2 = a + q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs_sq : (a + p.1 * q.1 + p.2 * q.2) ^ 2 ≤ (Rp * Rq) ^ 2 := by
    rw [mul_pow, hRp_sq, hRq_sq]
    have hid : (a + p.1 ^ 2 + p.2 ^ 2) * (a + q.1 ^ 2 + q.2 ^ 2) -
        (a + p.1 * q.1 + p.2 * q.2) ^ 2 =
        a * (p.1 - q.1) ^ 2 + a * (p.2 - q.2) ^ 2 + (p.1 * q.2 - p.2 * q.1) ^ 2 := by ring
    linarith [mul_nonneg ha (sq_nonneg (p.1 - q.1)), mul_nonneg ha (sq_nonneg (p.2 - q.2)),
      sq_nonneg (p.1 * q.2 - p.2 * q.1)]
  have hcs : a + p.1 * q.1 + p.2 * q.2 ≤ Rp * Rq :=
    (abs_le_of_sq_le_sq' hcs_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  have hcomb_sq : a + (t₁ * p.1 + t₂ * q.1) ^ 2 + (t₁ * p.2 + t₂ * q.2) ^ 2 ≤
      (t₁ * Rp + t₂ * Rq) ^ 2 := by
    have ha_eq : a = (t₁ + t₂) ^ 2 * a := by rw [ht, one_pow, one_mul]
    calc a + (t₁ * p.1 + t₂ * q.1) ^ 2 + (t₁ * p.2 + t₂ * q.2) ^ 2
      _ = (t₁ + t₂) ^ 2 * a + (t₁ * p.1 + t₂ * q.1) ^ 2 + (t₁ * p.2 + t₂ * q.2) ^ 2 := by
            conv_lhs => rw [ha_eq]
      _ = t₁ ^ 2 * (a + p.1 ^ 2 + p.2 ^ 2) + 2 * t₁ * t₂ * (a + p.1 * q.1 + p.2 * q.2) +
            t₂ ^ 2 * (a + q.1 ^ 2 + q.2 ^ 2) := by ring
      _ = t₁ ^ 2 * Rp ^ 2 + 2 * (t₁ * t₂) * (a + p.1 * q.1 + p.2 * q.2) + t₂ ^ 2 * Rq ^ 2 := by
            rw [hRp_sq, hRq_sq]; ring
      _ ≤ t₁ ^ 2 * Rp ^ 2 + 2 * (t₁ * t₂) * (Rp * Rq) + t₂ ^ 2 * Rq ^ 2 := by gcongr
      _ = (t₁ * Rp + t₂ * Rq) ^ 2 := by ring
  have hnonneg : 0 ≤ t₁ * Rp + t₂ * Rq :=
    add_nonneg (mul_nonneg ht₁ (Real.sqrt_nonneg _)) (mul_nonneg ht₂ (Real.sqrt_nonneg _))
  simp only [spacelikeHyperboloid_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  change Real.sqrt _ ≤ t₁ * Rp + t₂ * Rq
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hcomb_sq

private theorem hasDerivAt_sqrt_quad_fst {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (a + t ^ 2 + y ^ 2))
      (x / Real.sqrt (a + x ^ 2 + y ^ 2)) x := by
  have hpos := hyperboloid_radicand_pos ha (x, y)
  have hrad : HasDerivAt (fun t : ℝ ↦ a + t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (((hasDerivAt_pow 2 x).const_add a).add_const (y ^ 2))
  exact (hrad.sqrt hpos.ne').congr_deriv (by
    have hne : Real.sqrt (a + x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne])

private theorem hasDerivAt_sqrt_quad_snd {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (a + x ^ 2 + t ^ 2))
      (y / Real.sqrt (a + x ^ 2 + y ^ 2)) y := by
  have hpos := hyperboloid_radicand_pos ha (x, y)
  have hrad : HasDerivAt (fun t : ℝ ↦ a + x ^ 2 + t ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).const_add (a + x ^ 2))
  exact (hrad.sqrt hpos.ne').congr_deriv (by
    have hne : Real.sqrt (a + x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne])

/-- First `x`-partial derivative of `spacelikeHyperboloid a` (`a > 0`). -/
theorem spacelikePartialX_spacelikeHyperboloid {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    spacelikePartialX (spacelikeHyperboloid a) q =
      q.1 / Real.sqrt (a + q.1 ^ 2 + q.2 ^ 2) :=
  (hasDerivAt_sqrt_quad_fst ha q.1 q.2).deriv

/-- First `y`-partial derivative of `spacelikeHyperboloid a` (`a > 0`). -/
theorem spacelikePartialY_spacelikeHyperboloid {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    spacelikePartialY (spacelikeHyperboloid a) q =
      q.2 / Real.sqrt (a + q.1 ^ 2 + q.2 ^ 2) :=
  (hasDerivAt_sqrt_quad_snd ha q.1 q.2).deriv

/-- Squared Euclidean gradient norm of `spacelikeHyperboloid a` (`a > 0`). -/
theorem spacelikeGradNormSq_spacelikeHyperboloid {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    spacelikeGradNormSq (spacelikeHyperboloid a) q =
      (q.1 ^ 2 + q.2 ^ 2) / (a + q.1 ^ 2 + q.2 ^ 2) := by
  have hpos := hyperboloid_radicand_pos ha q
  rw [spacelikeGradNormSq_eq_add_sq, spacelikePartialX_spacelikeHyperboloid ha,
    spacelikePartialY_spacelikeHyperboloid ha, div_pow, div_pow, Real.sq_sqrt hpos.le, add_div]

/-- For `a > 0`, `spacelikeHyperboloid a` is everywhere spacelike (`spacelikeGradNormSq < 1`). -/
theorem spacelikeGradNormSq_spacelikeHyperboloid_lt_one {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    spacelikeGradNormSq (spacelikeHyperboloid a) q < 1 := by
  rw [spacelikeGradNormSq_spacelikeHyperboloid ha,
    div_lt_one (hyperboloid_radicand_pos ha q)]
  linarith

/-- For `a > 0`, the rescaled hyperboloid `f_a(x, y) = √(a + x² + y²)` has constant intrinsic
Gaussian curvature `-a⁻¹` at every point `q ∈ ℝ²`. -/
theorem spacelikeGaussCurvature_spacelikeHyperboloid {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    spacelikeGaussCurvature (spacelikeHyperboloid a) q = -a⁻¹ := by
  let S := a + q.1 ^ 2 + q.2 ^ 2
  let R := Real.sqrt S
  have hS_pos : 0 < S := hyperboloid_radicand_pos ha q
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hS_pos
  have hR_sq : R ^ 2 = S := Real.sq_sqrt hS_pos.le
  have hpx : spacelikePartialX (spacelikeHyperboloid a) =
      fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (a + p.1 ^ 2 + p.2 ^ 2) :=
    funext (spacelikePartialX_spacelikeHyperboloid ha)
  have hpy : spacelikePartialY (spacelikeHyperboloid a) =
      fun p : ℝ × ℝ ↦ p.2 / Real.sqrt (a + p.1 ^ 2 + p.2 ^ 2) :=
    funext (spacelikePartialY_spacelikeHyperboloid ha)
  have hxx : spacelikePartialX (spacelikePartialX (spacelikeHyperboloid a)) q =
      (a + q.2 ^ 2) / (S * R) := by
    rw [spacelikePartialX_def, hpx]
    refine ((hasDerivAt_id q.1).div (hasDerivAt_sqrt_quad_fst ha q.1 q.2) hR_pos.ne').deriv.trans ?_
    have h1 : (1 * R - q.1 * (q.1 / R)) / R ^ 2 = (R ^ 2 - q.1 ^ 2) / (R ^ 2 * R) := by
      field_simp [hR_pos.ne']
    change (1 * R - q.1 * (q.1 / R)) / R ^ 2 = (a + q.2 ^ 2) / (S * R)
    rw [h1, hR_sq]; dsimp only [S]; ring
  have hyy : spacelikePartialY (spacelikePartialY (spacelikeHyperboloid a)) q =
      (a + q.1 ^ 2) / (S * R) := by
    rw [spacelikePartialY_def, hpy]
    refine ((hasDerivAt_id q.2).div (hasDerivAt_sqrt_quad_snd ha q.1 q.2) hR_pos.ne').deriv.trans ?_
    have h1 : (1 * R - q.2 * (q.2 / R)) / R ^ 2 = (R ^ 2 - q.2 ^ 2) / (R ^ 2 * R) := by
      field_simp [hR_pos.ne']
    change (1 * R - q.2 * (q.2 / R)) / R ^ 2 = (a + q.1 ^ 2) / (S * R)
    rw [h1, hR_sq]; dsimp only [S]; ring
  have hxy : spacelikePartialY (spacelikePartialX (spacelikeHyperboloid a)) q =
      -(q.1 * q.2) / (S * R) := by
    rw [spacelikePartialY_def, hpx]
    refine ((hasDerivAt_const q.2 q.1).div (hasDerivAt_sqrt_quad_snd ha q.1 q.2)
      hR_pos.ne').deriv.trans ?_
    have h1 : (0 * R - q.1 * (q.2 / R)) / R ^ 2 = -(q.1 * q.2) / (R ^ 2 * R) := by
      field_simp [hR_pos.ne']; ring
    change (0 * R - q.1 * (q.2 / R)) / R ^ 2 = -(q.1 * q.2) / (S * R)
    rw [h1, hR_sq]
  have hdet : spacelikeHessianDet (spacelikeHyperboloid a) q = a / S ^ 2 := by
    rw [spacelikeHessianDet_def, hxx, hyy, hxy]
    have h1 : (a + q.2 ^ 2) / (S * R) * ((a + q.1 ^ 2) / (S * R)) -
        (-(q.1 * q.2) / (S * R)) ^ 2 =
        ((a + q.2 ^ 2) * (a + q.1 ^ 2) - q.1 ^ 2 * q.2 ^ 2) / (S ^ 2 * R ^ 2) := by
      field_simp [hS_pos.ne', hR_pos.ne']
    rw [h1, hR_sq, show (a + q.2 ^ 2) * (a + q.1 ^ 2) - q.1 ^ 2 * q.2 ^ 2 = a * S by
      dsimp only [S]; ring]
    field_simp [hS_pos.ne']
  have h1m : 1 - spacelikeGradNormSq (spacelikeHyperboloid a) q = a / S := by
    rw [spacelikeGradNormSq_spacelikeHyperboloid ha]
    change 1 - (q.1 ^ 2 + q.2 ^ 2) / S = a / S
    field_simp [hS_pos.ne']; dsimp only [S]; ring
  rw [spacelikeGaussCurvature_def, hdet, h1m]
  field_simp [ha.ne', hS_pos.ne']

/-- Benchmark check: the future unit hyperboloid `f(x, y) = √(1 + x² + y²)` (`ℍ² ⊂ ℝ^{2,1}`) has
intrinsic Gaussian curvature identically equal to `-1` everywhere on `ℝ²` (in particular at
`(0, 0)`). -/
@[simp] theorem spacelikeGaussCurvature_unitHyperboloid (q : ℝ × ℝ) :
    spacelikeGaussCurvature (fun p : ℝ × ℝ ↦ Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)) q = -1 := by
  have hfn : (fun p : ℝ × ℝ ↦ Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)) = spacelikeHyperboloid 1 := rfl
  rw [hfn, spacelikeGaussCurvature_spacelikeHyperboloid zero_lt_one]; norm_num

/-- For every `a > 0`, the null support function of `spacelikeHyperboloid a` vanishes identically on
`ℝ`. -/
@[simp]
theorem spacelikeGraphNullSupport_spacelikeHyperboloid {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    spacelikeGraphNullSupport (spacelikeHyperboloid a) θ = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← EReal.coe_zero, spacelikeGraphNullSupport_le_coe_iff]
    intro q
    have hcs_sq : (q.1 * Real.cos θ + q.2 * Real.sin θ) ^ 2 ≤ a + q.1 ^ 2 + q.2 ^ 2 := by
      have hid : (q.1 ^ 2 + q.2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          (q.1 * Real.cos θ + q.2 * Real.sin θ) ^ 2 =
          (q.1 * Real.sin θ - q.2 * Real.cos θ) ^ 2 := by ring
      rw [Real.cos_sq_add_sin_sq, mul_one] at hid
      linarith [sq_nonneg (q.1 * Real.sin θ - q.2 * Real.cos θ), ha]
    have hsq : (q.1 * Real.cos θ + q.2 * Real.sin θ) ^ 2 ≤
        Real.sqrt (a + q.1 ^ 2 + q.2 ^ 2) ^ 2 := by
      rwa [Real.sq_sqrt (hyperboloid_radicand_pos ha q).le]
    have hle := (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    simpa [spacelikeHyperboloid_apply] using sub_nonpos.mpr hle
  · cases hval : spacelikeGraphNullSupport (spacelikeHyperboloid a) θ with
    | top => exact le_top
    | bot => exact False.elim (spacelikeGraphNullSupport_ne_bot _ θ hval)
    | coe c =>
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t : ℝ := a / (2 * ε)
      have ht_pos : 0 < t := by positivity
      let q : ℝ × ℝ := (t * Real.cos θ, t * Real.sin θ)
      have hle_c : q.1 * Real.cos θ + q.2 * Real.sin θ - spacelikeHyperboloid a q ≤ c := by
        have h := le_spacelikeGraphNullSupport (spacelikeHyperboloid a) θ q
        rwa [hval, EReal.coe_le_coe_iff] at h
      have hdot : q.1 * Real.cos θ + q.2 * Real.sin θ = t := mul_cos_add_mul_sin t θ
      have hnorm : q.1 ^ 2 + q.2 ^ 2 = t ^ 2 := by
        dsimp only [q]
        calc (t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2
          _ = t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hsqrt_le : Real.sqrt (a + t ^ 2) ≤ t + ε := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ t + ε)]
        refine Real.sqrt_le_sqrt ?_
        have h2tε : 2 * t * ε = a := by dsimp only [t]; field_simp [hε.ne']
        nlinarith [sq_nonneg ε]
      have hrad_eq : a + q.1 ^ 2 + q.2 ^ 2 = a + t ^ 2 := by linarith [hnorm]
      rw [spacelikeHyperboloid_apply, hdot, hrad_eq] at hle_c
      linarith

/-- For every `a ∈ ℝ`, the reflected hyperboloid `-spacelikeHyperboloid a` has null support
function identically equal to `⊤`. -/
@[simp]
theorem spacelikeGraphNullSupport_neg_spacelikeHyperboloid (a θ : ℝ) :
    spacelikeGraphNullSupport (-spacelikeHyperboloid a) θ = ⊤ := by
  refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
  let t : ℝ := max M 0
  let q : ℝ × ℝ := (t * Real.cos θ, t * Real.sin θ)
  refine le_trans ?_ (le_spacelikeGraphNullSupport (-spacelikeHyperboloid a) θ q)
  rw [EReal.coe_le_coe_iff]
  have hdot : q.1 * Real.cos θ + q.2 * Real.sin θ = t := mul_cos_add_mul_sin t θ
  have hge : M ≤ t := le_max_left M 0
  have hsqrt : 0 ≤ Real.sqrt (a + q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_nonneg _
  simp only [Pi.neg_apply, spacelikeHyperboloid_apply, sub_neg_eq_add]
  linarith

/-- **Genuine curved intended-domain witness**: the curved hyperboloids
`f_+(x, y) = √(2 + x² + y²)` (`K ≡ -1/2`) and `f_-(x, y) = √(1 + x² + y²)` (`K ≡ -1`) jointly
satisfy every hypothesis of `spacelikeGraph_le_of_gaussCurvature_and_nullSupport` with `C = 1/2 > 0`
and satisfy `f_-(q) < f_+(q)` for all `q ∈ ℝ²`. -/
theorem curved_hyperboloid_comparison_witness :
    let fPlus : ℝ × ℝ → ℝ := spacelikeHyperboloid 2
    let fMinus : ℝ × ℝ → ℝ := spacelikeHyperboloid 1
    ContDiff ℝ 2 fPlus ∧ ContDiff ℝ 2 fMinus ∧
      ConvexOn ℝ Set.univ fPlus ∧ ConvexOn ℝ Set.univ fMinus ∧
      (∀ q : ℝ × ℝ, spacelikeGradNormSq fPlus q < 1) ∧
      (∀ q : ℝ × ℝ, spacelikeGradNormSq fMinus q < 1) ∧
      (0 : ℝ) < 1 / 2 ∧
      (∀ q : ℝ × ℝ, spacelikeGaussCurvature fMinus q ≤ -(1 / 2)) ∧
      (∀ q : ℝ × ℝ, -(1 / 2) ≤ spacelikeGaussCurvature fPlus q) ∧
      (∀ θ : ℝ, spacelikeGraphNullSupport fPlus θ = 0 ∧ spacelikeGraphNullSupport fMinus θ = 0) ∧
      (∀ q : ℝ × ℝ, fMinus q < fPlus q) := by
  refine ⟨contDiff_spacelikeHyperboloid two_pos, contDiff_spacelikeHyperboloid zero_lt_one,
    convexOn_spacelikeHyperboloid zero_le_two, convexOn_spacelikeHyperboloid zero_le_one,
    spacelikeGradNormSq_spacelikeHyperboloid_lt_one two_pos,
    spacelikeGradNormSq_spacelikeHyperboloid_lt_one zero_lt_one, by norm_num,
    fun q ↦ by rw [spacelikeGaussCurvature_spacelikeHyperboloid zero_lt_one]; norm_num,
    fun q ↦ by rw [spacelikeGaussCurvature_spacelikeHyperboloid two_pos]; norm_num,
    fun θ ↦ ⟨spacelikeGraphNullSupport_spacelikeHyperboloid two_pos θ,
      spacelikeGraphNullSupport_spacelikeHyperboloid zero_lt_one θ⟩,
    fun q ↦ Real.sqrt_lt_sqrt (by positivity) (by linarith)⟩

/-- **Sharpness counterexample 1 (`C = 0` fails)**: the flat horizontal planes `f_+ ≡ -1` and
`f_- ≡ 0` are `C²`, convex, and spacelike on `ℝ²` with `K_{f_-} = K_{f_+} = 0` and identical null
support functions `φ_{f_+}(θ) = φ_{f_-}(θ) = ⊤`, yet `¬ (f_-(0, 0) ≤ f_+(0, 0))`. -/
theorem flat_planes_counterexample_zero_curvature_gap :
    let fPlus : ℝ × ℝ → ℝ := fun _ ↦ -1
    let fMinus : ℝ × ℝ → ℝ := fun _ ↦ 0
    ContDiff ℝ 2 fPlus ∧ ContDiff ℝ 2 fMinus ∧
      ConvexOn ℝ Set.univ fPlus ∧ ConvexOn ℝ Set.univ fMinus ∧
      (∀ q : ℝ × ℝ, spacelikeGradNormSq fPlus q < 1 ∧ spacelikeGradNormSq fMinus q < 1) ∧
      (∀ q : ℝ × ℝ, spacelikeGaussCurvature fMinus q = 0 ∧ spacelikeGaussCurvature fPlus q = 0) ∧
      (∀ θ : ℝ, spacelikeGraphNullSupport fPlus θ ≤ spacelikeGraphNullSupport fMinus θ) ∧
      ¬ (fMinus (0, 0) ≤ fPlus (0, 0)) := by
  refine ⟨contDiff_const, contDiff_const, convexOn_const (-1) convex_univ,
    convexOn_const 0 convex_univ, fun q ↦ by simp, fun q ↦ by simp,
    fun θ ↦ by simp, by norm_num⟩

/-- **Sharpness counterexample 2 (dropping convexity fails even for `C = 1/2 > 0`)**: the concave
reflected hyperboloids `f_+(x, y) = -√(2 + x² + y²)` (`K ≡ -1/2`) and
`f_-(x, y) = -√(1 + x² + y²)` (`K ≡ -1`) are `C²` entire spacelike graphs satisfying
`K_{f_-}(q) ≤ -1/2 ≤ K_{f_+}(q) ≤ 0` for all `q ∈ ℝ²` and
`φ_{f_+}(θ) = φ_{f_-}(θ) = ⊤` for all `θ ∈ ℝ`, yet `¬ (f_-(0, 0) ≤ f_+(0, 0))`. -/
theorem concave_hyperboloid_counterexample_without_convexity :
    let fPlus : ℝ × ℝ → ℝ := -spacelikeHyperboloid 2
    let fMinus : ℝ × ℝ → ℝ := -spacelikeHyperboloid 1
    ContDiff ℝ 2 fPlus ∧ ContDiff ℝ 2 fMinus ∧
      (∀ q : ℝ × ℝ, spacelikeGradNormSq fPlus q < 1 ∧ spacelikeGradNormSq fMinus q < 1) ∧
      (∀ q : ℝ × ℝ, spacelikeGaussCurvature fMinus q ≤ -(1 / 2) ∧
        -(1 / 2) ≤ spacelikeGaussCurvature fPlus q ∧ spacelikeGaussCurvature fPlus q ≤ 0) ∧
      (∀ θ : ℝ, spacelikeGraphNullSupport fPlus θ = ⊤ ∧ spacelikeGraphNullSupport fMinus θ = ⊤) ∧
      (∀ θ : ℝ, spacelikeGraphNullSupport fPlus θ ≤ spacelikeGraphNullSupport fMinus θ) ∧
      ¬ (fMinus (0, 0) ≤ fPlus (0, 0)) := by
  refine ⟨(contDiff_spacelikeHyperboloid two_pos).neg,
    (contDiff_spacelikeHyperboloid zero_lt_one).neg,
    fun q ↦ ⟨by simpa using spacelikeGradNormSq_spacelikeHyperboloid_lt_one two_pos q,
      by simpa using spacelikeGradNormSq_spacelikeHyperboloid_lt_one zero_lt_one q⟩,
    fun q ↦ ⟨by rw [spacelikeGaussCurvature_neg,
        spacelikeGaussCurvature_spacelikeHyperboloid zero_lt_one]; norm_num,
      by rw [spacelikeGaussCurvature_neg,
        spacelikeGaussCurvature_spacelikeHyperboloid two_pos]; norm_num,
      by rw [spacelikeGaussCurvature_neg,
        spacelikeGaussCurvature_spacelikeHyperboloid two_pos]; norm_num⟩,
    fun θ ↦ ⟨spacelikeGraphNullSupport_neg_spacelikeHyperboloid 2 θ,
      spacelikeGraphNullSupport_neg_spacelikeHyperboloid 1 θ⟩,
    fun θ ↦ by simp,
    ?_⟩
  simp only [Pi.neg_apply, spacelikeHyperboloid_apply, sq, mul_zero, add_zero, Real.sqrt_one,
    neg_le_neg_iff, not_le]
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

end HyperboloidAndWitnesses

/-! ### 4. Bonsante--Seppi--Smillie Comparison Theorem and Corollaries -/

section ComparisonProof

open PaperLib.Lorentzian

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private def prodToE2 : (ℝ × ℝ) ≃L[ℝ] E2 :=
  ({ toFun := fun q : ℝ × ℝ ↦ ![q.1, q.2]
     map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
     map_smul' := fun c q ↦ by ext i; fin_cases i <;> rfl
     invFun := fun v : Fin 2 → ℝ ↦ (v 0, v 1)
     left_inv := fun ⟨_, _⟩ ↦ rfl
     right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
     continuous_toFun := by
       refine continuous_pi fun i ↦ ?_
       fin_cases i
       · exact continuous_fst
       · exact continuous_snd
     continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) } :
      (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ)).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv

private theorem prodToE2_apply_0 (q : ℝ × ℝ) : prodToE2 q 0 = q.1 := rfl

private theorem prodToE2_apply_1 (q : ℝ × ℝ) : prodToE2 q 1 = q.2 := rfl

private theorem prodToE2_symm_apply (x : E2) : prodToE2.symm x = (x 0, x 1) := rfl

private theorem prodToE2_symm_single0 :
    prodToE2.symm (EuclideanSpace.single 0 (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := by
  ext <;> simp [prodToE2_symm_apply]

private theorem prodToE2_symm_single1 :
    prodToE2.symm (EuclideanSpace.single 1 (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp [prodToE2_symm_apply]

private theorem inner_E2_eq (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem norm_sq_E2_eq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E2_eq]; ring

private theorem lift_contDiff {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun x : E2 ↦ f (prodToE2.symm x)) :=
  hc2.comp prodToE2.symm.contDiff

private theorem lift_convexOn {f : ℝ × ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun x : E2 ↦ f (prodToE2.symm x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hmap : prodToE2.symm (a • x + b • y) = a • prodToE2.symm x + b • prodToE2.symm y := by
    rw [map_add, map_smul, map_smul]
  rw [hmap]
  exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab

private theorem gradient_lift_apply {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f) (x : E2) :
    gradient (fun z : E2 ↦ f (prodToE2.symm z)) x =
      prodToE2 (spacelikePartialX f (prodToE2.symm x), spacelikePartialY f (prodToE2.symm x)) := by
  have hd : DifferentiableAt ℝ f (prodToE2.symm x) :=
    hc2.differentiable (by norm_num) (prodToE2.symm x)
  have hcomp : HasFDerivAt (fun z : E2 ↦ f (prodToE2.symm z))
      ((fderiv ℝ f (prodToE2.symm x)).comp (prodToE2.symm : E2 →L[ℝ] (ℝ × ℝ))) x :=
    hd.hasFDerivAt.comp x prodToE2.symm.hasFDerivAt
  have hgrad : HasGradientAt (fun z : E2 ↦ f (prodToE2.symm z))
      (prodToE2 (spacelikePartialX f (prodToE2.symm x),
        spacelikePartialY f (prodToE2.symm x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, inner_E2_eq, prodToE2_apply_0, prodToE2_apply_1]
    rw [fderiv_apply_eq_spacelikePartials hd (prodToE2.symm v), prodToE2_symm_apply]
    simp only [prodToE2_symm_apply]
    ring
  exact hgrad.gradient

private theorem norm_gradient_lift_sq {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f) (x : E2) :
    ‖gradient (fun z : E2 ↦ f (prodToE2.symm z)) x‖ ^ 2 =
      spacelikeGradNormSq f (prodToE2.symm x) := by
  rw [gradient_lift_apply hc2 x, norm_sq_E2_eq, prodToE2_apply_0, prodToE2_apply_1,
    spacelikeGradNormSq_eq_add_sq]

private theorem norm_gradient_lift_lt_one {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f)
    (hsp : ∀ q : ℝ × ℝ, spacelikeGradNormSq f q < 1) (x : E2) :
    ‖gradient (fun z : E2 ↦ f (prodToE2.symm z)) x‖ < 1 := by
  have hsq : ‖gradient (fun z : E2 ↦ f (prodToE2.symm z)) x‖ ^ 2 < 1 := by
    rw [norm_gradient_lift_sq hc2 x]
    exact hsp (prodToE2.symm x)
  nlinarith [norm_nonneg (gradient (fun z : E2 ↦ f (prodToE2.symm z)) x)]

private theorem det_fderiv_gradient_lift {f : ℝ × ℝ → ℝ} (hc2 : ContDiff ℝ 2 f) (x : E2) :
    (fderiv ℝ (gradient (fun z : E2 ↦ f (prodToE2.symm z))) x).det =
      spacelikeHessianDet f (prodToE2.symm x) := by
  let F : E2 → ℝ := fun z ↦ f (prodToE2.symm z)
  have hgrad_eq : gradient F = fun z : E2 ↦
      prodToE2 (spacelikePartialX f (prodToE2.symm z), spacelikePartialY f (prodToE2.symm z)) :=
    funext (gradient_lift_apply hc2)
  have hdx := differentiable_spacelikePartialX hc2 (prodToE2.symm x)
  have hdy := differentiable_spacelikePartialY hc2 (prodToE2.symm x)
  have hpair : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (spacelikePartialX f q, spacelikePartialY f q))
      ((fderiv ℝ (spacelikePartialX f) (prodToE2.symm x)).prod
        (fderiv ℝ (spacelikePartialY f) (prodToE2.symm x)))
      (prodToE2.symm x) :=
    hdx.hasFDerivAt.prodMk hdy.hasFDerivAt
  have hcomp : HasFDerivAt (gradient F)
      ((prodToE2 : (ℝ × ℝ) →L[ℝ] E2).comp
        (((fderiv ℝ (spacelikePartialX f) (prodToE2.symm x)).prod
          (fderiv ℝ (spacelikePartialY f) (prodToE2.symm x))).comp
          (prodToE2.symm : E2 →L[ℝ] (ℝ × ℝ)))) x := by
    rw [hgrad_eq]
    exact prodToE2.hasFDerivAt.comp x (hpair.comp x prodToE2.symm.hasFDerivAt)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : E2 →L[ℝ] E2 := fderiv ℝ (gradient F) x
  have hL : L = (prodToE2 : (ℝ × ℝ) →L[ℝ] E2).comp
      (((fderiv ℝ (spacelikePartialX f) (prodToE2.symm x)).prod
        (fderiv ℝ (spacelikePartialY f) (prodToE2.symm x))).comp
        (prodToE2.symm : E2 →L[ℝ] (ℝ × ℝ))) := hcomp.fderiv
  have hdet : L.det = (LinearMap.toMatrix b b L.toLinearMap).det :=
    (LinearMap.det_toMatrix b L.toLinearMap).symm
  have hM00 : (LinearMap.toMatrix b b L.toLinearMap) 0 0 =
      spacelikePartialX (spacelikePartialX f) (prodToE2.symm x) := by
    rw [LinearMap.toMatrix_apply]
    change (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 = _
    rw [hL]
    simp [prodToE2_symm_single0, prodToE2_apply_0, spacelikePartialX_eq_fderiv hdx]
  have hM10 : (LinearMap.toMatrix b b L.toLinearMap) 1 0 =
      spacelikePartialX (spacelikePartialY f) (prodToE2.symm x) := by
    rw [LinearMap.toMatrix_apply]
    change (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = _
    rw [hL]
    simp [prodToE2_symm_single0, prodToE2_apply_1, spacelikePartialX_eq_fderiv hdy]
  have hM01 : (LinearMap.toMatrix b b L.toLinearMap) 0 1 =
      spacelikePartialY (spacelikePartialX f) (prodToE2.symm x) := by
    rw [LinearMap.toMatrix_apply]
    change (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 = _
    rw [hL]
    simp [prodToE2_symm_single1, prodToE2_apply_0, spacelikePartialY_eq_fderiv hdx]
  have hM11 : (LinearMap.toMatrix b b L.toLinearMap) 1 1 =
      spacelikePartialY (spacelikePartialY f) (prodToE2.symm x) := by
    rw [LinearMap.toMatrix_apply]
    change (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 = _
    rw [hL]
    simp [prodToE2_symm_single1, prodToE2_apply_1, spacelikePartialY_eq_fderiv hdy]
  have hsym := spacelikePartialY_spacelikePartialX_eq hc2 (prodToE2.symm x)
  rw [show (fderiv ℝ (gradient F) x).det = L.det from rfl, hdet, Matrix.det_fin_two,
    hM00, hM11, hM01, hM10, ← hsym, spacelikeHessianDet_def]
  ring

private theorem exists_cos_sin_of_mem_sphere {y : E2} (hy : y ∈ Metric.sphere (0 : E2) 1) :
    ∃ θ : ℝ, Real.cos θ = y 0 ∧ Real.sin θ = y 1 := by
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  have hsq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    rw [← norm_sq_E2_eq, hy_norm, one_pow]
  let c : ℂ := ⟨y 0, y 1⟩
  have hcnorm : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (y 0 * y 0 + y 1 * y 1) = 1
    rw [← sq, ← sq, hsq, Real.sqrt_one]
  have hcne : c ≠ 0 := by
    intro h0
    have : ‖c‖ = 0 := by simp [h0]
    linarith
  refine ⟨c.arg, ?_, ?_⟩
  · simpa [c, hcnorm] using Complex.cos_arg hcne
  · simpa [c, hcnorm] using Complex.sin_arg c

private theorem spacelikeDual_lift_eq_nullSupport_of_cos_sin (f : ℝ × ℝ → ℝ) {y : E2} {θ : ℝ}
    (hcos : Real.cos θ = y 0) (hsin : Real.sin θ = y 1) :
    spacelikeDual (fun z : E2 ↦ f (prodToE2.symm z)) y = spacelikeGraphNullSupport f θ := by
  rw [spacelikeDual_apply, spacelikeGraphNullSupport_def]
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    refine le_trans ?_ (le_iSup (fun q : ℝ × ℝ ↦
      ((q.1 * Real.cos θ + q.2 * Real.sin θ - f q : ℝ) : EReal)) (prodToE2.symm x))
    rw [inner_E2_eq, prodToE2_symm_apply, hcos, hsin]
  · refine iSup_le fun q ↦ ?_
    refine le_trans ?_ (le_iSup (fun x : E2 ↦
      ((inner ℝ x y - f (prodToE2.symm x) : ℝ) : EReal)) (prodToE2 q))
    rw [inner_E2_eq, prodToE2_apply_0, prodToE2_apply_1, hcos, hsin]
    simp

private theorem subgradientImage_spacelikeDual_le_of_curv {F : E2 → ℝ} {C : ℝ}
    (hc2 : ContDiff ℝ 2 F) (hconv : ConvexOn ℝ Set.univ F)
    (hsp : ∀ x : E2, ‖gradient F x‖ < 1) (hC : 0 < C)
    (hdet : ∀ x : E2, C * (1 - ‖gradient F x‖ ^ 2) ^ 2 ≤ (fderiv ℝ (gradient F) x).det)
    {S : Set E2} (hS : MeasurableSet S) (hSball : S ⊆ Metric.ball 0 1) :
    MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) (spacelikeDual F) S) ≤
      ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume := by
  have hd : Differentiable ℝ F := hc2.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (gradient F) := hc2.gradient_right (by norm_num)
  have hdet_pos : ∀ x : E2, 0 < (fderiv ℝ (gradient F) x).det := fun x ↦ by
    have h1 : 0 < 1 - ‖gradient F x‖ ^ 2 := by
      nlinarith [hsp x, norm_nonneg (gradient F x)]
    exact lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos h1)) (hdet x)
  have hsub_int : ∀ x : E2, gradient F x ∈ interior {y | spacelikeDual F y ≠ ⊤} := by
    intro x
    let e : E2 ≃L[ℝ] E2 :=
      (fderiv ℝ (gradient F) x).toContinuousLinearEquivOfDetNeZero (hdet_pos x).ne'
    have hfd : HasFDerivAt (gradient F) (e : E2 →L[ℝ] E2) x := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hg1.differentiable one_ne_zero x).hasFDerivAt
    let φ := (hg1.contDiffAt (x := x)).toOpenPartialHomeomorph (gradient F) hfd one_ne_zero
    have hcoe : (φ : E2 → E2) = gradient F :=
      (hg1.contDiffAt (x := x)).toOpenPartialHomeomorph_coe hfd one_ne_zero
    have hx_src : x ∈ φ.source :=
      (hg1.contDiffAt (x := x)).mem_toOpenPartialHomeomorph_source hfd one_ne_zero
    have htarget_sub : φ.target ⊆ {y | spacelikeDual F y ≠ ⊤} := by
      intro y hy
      have hinv : gradient F (φ.symm y) = y := by
        simpa [hcoe] using φ.right_inv hy
      exact TauCeti.ne_top_of_mem_subdifferential (B := innerₗ E2)
        ((mem_subdifferential_spacelikeDual_iff hconv hd).mpr hinv.symm)
    have hmem_target : gradient F x ∈ φ.target := by
      simpa [hcoe] using φ.map_source hx_src
    exact interior_maximal htarget_sub φ.open_target hmem_target
  have hMA_eq :
      TauCeti.mongeAmpereMeasure MeasureTheory.volume (spacelikeDual F) S =
        MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) (spacelikeDual F) S) := by
    rw [mongeAmpereMeasure_spacelikeDual_eq hconv hd hS, subgradientImage_spacelikeDual hconv hd]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub_int x⟩⟩
  rw [← hMA_eq]
  exact mongeAmpereMeasure_spacelikeDual_le hc2 hconv hsp hC hdet hS hSball

end ComparisonProof

open PaperLib.Lorentzian in
/-- **Bonsante--Seppi--Smillie Spacelike Curvature Comparison Principle**
(F. Bonsante, A. Seppi, P. Smillie (2019), "Entire surfaces of constant curvature in Minkowski
3-space", *Math. Ann.* **374**(3-4), 1261--1309, Prop. 3.11):
let $f_+, f_- : \mathbb{R}^2 \to \mathbb{R}$ be $C^2$ convex entire spacelike graphs in
$\mathbb{R}^{2,1}$ whose intrinsic Gaussian curvatures satisfy
$K_{f_-}(q) \le -C \le K_{f_+}(q)$ for all $q \in \mathbb{R}^2$ for some constant $C > 0$.
If their null support functions satisfy $\phi_{f_+}(\theta) \le \phi_{f_-}(\theta)$ for all
$\theta \in \mathbb{R}$, then $f_-(q) \le f_+(q)$ for all $q \in \mathbb{R}^2$ (equivalently,
the graph of $f_+$ lies in the causal future of the graph of $f_-$). -/
theorem spacelikeGraph_le_of_gaussCurvature_and_nullSupport
    {fPlus fMinus : ℝ × ℝ → ℝ} {C : ℝ}
    (hc2Plus : ContDiff ℝ 2 fPlus) (hc2Minus : ContDiff ℝ 2 fMinus)
    (hconvPlus : ConvexOn ℝ Set.univ fPlus) (hconvMinus : ConvexOn ℝ Set.univ fMinus)
    (hspPlus : ∀ q : ℝ × ℝ, spacelikeGradNormSq fPlus q < 1)
    (hspMinus : ∀ q : ℝ × ℝ, spacelikeGradNormSq fMinus q < 1)
    (hC : 0 < C)
    (hKMinus : ∀ q : ℝ × ℝ, spacelikeGaussCurvature fMinus q ≤ -C)
    (hKPlus : ∀ q : ℝ × ℝ, -C ≤ spacelikeGaussCurvature fPlus q)
    (hsupp : ∀ θ : ℝ, spacelikeGraphNullSupport fPlus θ ≤ spacelikeGraphNullSupport fMinus θ)
    (q : ℝ × ℝ) :
    fMinus q ≤ fPlus q := by
  let FPlus : E2 → ℝ := fun x ↦ fPlus (prodToE2.symm x)
  let FMinus : E2 → ℝ := fun x ↦ fMinus (prodToE2.symm x)
  have hc2P : ContDiff ℝ 2 FPlus := lift_contDiff hc2Plus
  have hc2M : ContDiff ℝ 2 FMinus := lift_contDiff hc2Minus
  have hconvP : ConvexOn ℝ Set.univ FPlus := lift_convexOn hconvPlus
  have hconvM : ConvexOn ℝ Set.univ FMinus := lift_convexOn hconvMinus
  have hspP : ∀ x : E2, ‖gradient FPlus x‖ < 1 := norm_gradient_lift_lt_one hc2Plus hspPlus
  have hspM : ∀ x : E2, ‖gradient FMinus x‖ < 1 := norm_gradient_lift_lt_one hc2Minus hspMinus
  have hdetM : ∀ x : E2,
      C * (1 - ‖gradient FMinus x‖ ^ 2) ^ 2 ≤ (fderiv ℝ (gradient FMinus) x).det := by
    intro x
    rw [norm_gradient_lift_sq hc2Minus x, det_fderiv_gradient_lift hc2Minus x]
    set p := prodToE2.symm x
    have h1 : 0 < (1 - spacelikeGradNormSq fMinus p) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (hspMinus p))
    have hK := hKMinus p
    rw [spacelikeGaussCurvature_def, div_le_iff₀ h1] at hK
    linarith
  have hdetP : ∀ x : E2,
      (fderiv ℝ (gradient FPlus) x).det ≤ C * (1 - ‖gradient FPlus x‖ ^ 2) ^ 2 := by
    intro x
    rw [norm_gradient_lift_sq hc2Plus x, det_fderiv_gradient_lift hc2Plus x]
    set p := prodToE2.symm x
    have h1 : 0 < (1 - spacelikeGradNormSq fPlus p) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (hspPlus p))
    have hK := hKPlus p
    rw [spacelikeGaussCurvature_def, le_div_iff₀ h1] at hK
    linarith
  have hsphere : ∀ y ∈ Metric.sphere (0 : E2) 1,
      spacelikeDual FPlus y ≤ spacelikeDual FMinus y := by
    intro y hy
    obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_of_mem_sphere hy
    rw [spacelikeDual_lift_eq_nullSupport_of_cos_sin fPlus hcos hsin,
      spacelikeDual_lift_eq_nullSupport_of_cos_sin fMinus hcos hsin]
    exact hsupp θ
  have hstep1 : ∀ y ∈ Metric.closedBall (0 : E2) 1,
      spacelikeDual FPlus y ≤
        spacelikeDual FMinus y + ((C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt : ℝ) : EReal) := by
    intro y hy
    rw [spacelikeDual_apply]
    refine iSup_le fun x ↦ ?_
    have hsph_x : ∀ z ∈ Metric.sphere (0 : E2) 1,
        ((inner ℝ x z - FPlus x : ℝ) : EReal) ≤ spacelikeDual FMinus z := fun z hz ↦
      (le_spacelikeDual FPlus x z).trans (hsphere z hz)
    have hbar := le_add_hyperboloidDual_of_subgradientImage_le
      (spacelikeDual_convex_epigraph FMinus) (spacelikeDual_lowerSemicontinuous FMinus)
      (spacelikeDual_ne_bot FMinus) hC
      (fun S hS hSball ↦ subgradientImage_spacelikeDual_le_of_curv
        hc2M hconvM hspM hC hdetM hS hSball)
      x (FPlus x) hsph_x hy
    set s : ℝ := C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt
    have hbar' : ((inner ℝ x y - FPlus x : ℝ) : EReal) - (s : EReal) ≤ spacelikeDual FMinus y := by
      rw [← EReal.coe_sub]; exact hbar
    cases hval : spacelikeDual FMinus y with
    | bot => exact False.elim (spacelikeDual_ne_bot FMinus y hval)
    | top => rw [EReal.top_add_coe]; exact le_top
    | coe r =>
      rw [hval, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hbar'
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hdual_le : ∀ y : E2, spacelikeDual FPlus y ≤ spacelikeDual FMinus y :=
    le_of_hyperbolic_mongeAmpere_comparison_of_subgradientImage
      (spacelikeDual_convex_epigraph FPlus) (spacelikeDual_lowerSemicontinuous FPlus)
      (spacelikeDual_ne_bot FPlus)
      (spacelikeDual_convex_epigraph FMinus) (spacelikeDual_lowerSemicontinuous FMinus)
      (spacelikeDual_ne_bot FMinus)
      (fun y hy ↦ spacelikeDual_eq_top_of_one_lt_norm (hc2M.differentiable (by norm_num)) hspM hy)
      hC
      (interior_effectiveDomain_spacelikeDual_nonempty hc2M hconvM hspM hC hdetM)
      hstep1
      (fun S hS hSball ↦ subgradientImage_spacelikeDual_le_of_curv
        hc2M hconvM hspM hC hdetM hS hSball)
      (fun ε hε η S hS hSint ↦ le_mongeAmpereMeasure_spacelikeDual_add_quad
        hc2P hconvP hspP hC hdetP hε η hS hSint)
  have hle_E2 := le_of_spacelikeDual_le hconvP hc2P.continuous hconvM hc2M.continuous hdual_le
    (prodToE2 q)
  simpa [FPlus, FMinus] using hle_E2

/-- **Equivalence between causal graph ordering and null-support domination** for `C²` convex entire
spacelike graphs in `ℝ^{2,1}` separated by a strictly negative curvature threshold `-C < 0`. -/
theorem spacelikeGraph_le_iff_nullSupport_le
    {fPlus fMinus : ℝ × ℝ → ℝ} {C : ℝ}
    (hc2Plus : ContDiff ℝ 2 fPlus) (hc2Minus : ContDiff ℝ 2 fMinus)
    (hconvPlus : ConvexOn ℝ Set.univ fPlus) (hconvMinus : ConvexOn ℝ Set.univ fMinus)
    (hspPlus : ∀ q : ℝ × ℝ, spacelikeGradNormSq fPlus q < 1)
    (hspMinus : ∀ q : ℝ × ℝ, spacelikeGradNormSq fMinus q < 1)
    (hC : 0 < C)
    (hKMinus : ∀ q : ℝ × ℝ, spacelikeGaussCurvature fMinus q ≤ -C)
    (hKPlus : ∀ q : ℝ × ℝ, -C ≤ spacelikeGaussCurvature fPlus q) :
    (∀ q : ℝ × ℝ, fMinus q ≤ fPlus q) ↔
      (∀ θ : ℝ, spacelikeGraphNullSupport fPlus θ ≤ spacelikeGraphNullSupport fMinus θ) :=
  ⟨spacelikeGraphNullSupport_le_of_le,
    spacelikeGraph_le_of_gaussCurvature_and_nullSupport
      hc2Plus hc2Minus hconvPlus hconvMinus hspPlus hspMinus hC hKMinus hKPlus⟩

/-- **Uniqueness of entire constant-negative-curvature spacelike graphs from their null support
function**: two `C²` convex entire spacelike graphs in `ℝ^{2,1}` of identical constant Gaussian
curvature `-C < 0` with equal null support functions agree everywhere on `ℝ²`. -/
theorem spacelikeGraph_eq_of_gaussCurvature_eq_and_nullSupport_eq
    {f₁ f₂ : ℝ × ℝ → ℝ} {C : ℝ}
    (hc2₁ : ContDiff ℝ 2 f₁) (hc2₂ : ContDiff ℝ 2 f₂)
    (hconv₁ : ConvexOn ℝ Set.univ f₁) (hconv₂ : ConvexOn ℝ Set.univ f₂)
    (hsp₁ : ∀ q : ℝ × ℝ, spacelikeGradNormSq f₁ q < 1)
    (hsp₂ : ∀ q : ℝ × ℝ, spacelikeGradNormSq f₂ q < 1)
    (hC : 0 < C)
    (hK₁ : ∀ q : ℝ × ℝ, spacelikeGaussCurvature f₁ q = -C)
    (hK₂ : ∀ q : ℝ × ℝ, spacelikeGaussCurvature f₂ q = -C)
    (hsupp : ∀ θ : ℝ, spacelikeGraphNullSupport f₁ θ = spacelikeGraphNullSupport f₂ θ)
    (q : ℝ × ℝ) :
    f₁ q = f₂ q :=
  le_antisymm
    (spacelikeGraph_le_of_gaussCurvature_and_nullSupport hc2₂ hc2₁ hconv₂ hconv₁ hsp₂ hsp₁ hC
      (fun p ↦ (hK₁ p).le) (fun p ↦ (hK₂ p).ge) (fun θ ↦ (hsupp θ).symm.le) q)
    (spacelikeGraph_le_of_gaussCurvature_and_nullSupport hc2₁ hc2₂ hconv₁ hconv₂ hsp₁ hsp₂ hC
      (fun p ↦ (hK₂ p).le) (fun p ↦ (hK₁ p).ge) (fun θ ↦ (hsupp θ).le) q)

/-- **Null-support rigidity `iff`** for `C²` convex entire spacelike graphs of constant Gaussian
curvature `-C < 0` in `ℝ^{2,1}`. -/
theorem spacelikeGraph_eq_iff_nullSupport_eq
    {f₁ f₂ : ℝ × ℝ → ℝ} {C : ℝ}
    (hc2₁ : ContDiff ℝ 2 f₁) (hc2₂ : ContDiff ℝ 2 f₂)
    (hconv₁ : ConvexOn ℝ Set.univ f₁) (hconv₂ : ConvexOn ℝ Set.univ f₂)
    (hsp₁ : ∀ q : ℝ × ℝ, spacelikeGradNormSq f₁ q < 1)
    (hsp₂ : ∀ q : ℝ × ℝ, spacelikeGradNormSq f₂ q < 1)
    (hC : 0 < C)
    (hK₁ : ∀ q : ℝ × ℝ, spacelikeGaussCurvature f₁ q = -C)
    (hK₂ : ∀ q : ℝ × ℝ, spacelikeGaussCurvature f₂ q = -C) :
    (∀ q : ℝ × ℝ, f₁ q = f₂ q) ↔
      (∀ θ : ℝ, spacelikeGraphNullSupport f₁ θ = spacelikeGraphNullSupport f₂ θ) :=
  ⟨fun heq θ ↦ by rw [funext heq],
    spacelikeGraph_eq_of_gaussCurvature_eq_and_nullSupport_eq
      hc2₁ hc2₂ hconv₁ hconv₂ hsp₁ hsp₂ hC hK₁ hK₂⟩

end Lorentzian

end
