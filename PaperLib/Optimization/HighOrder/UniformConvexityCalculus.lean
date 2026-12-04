/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.HighOrder.NormPower
public import PaperLib.Optimization.HighOrder.PowerRegularizer
public import PaperLib.Optimization.HighOrder.Taylor
public import PaperLib.Optimization.HighOrder.UniformConvexity
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Calculus of High-Order Uniform Convexity and Saddle Uniform Monotonicity

Calculus rules for domain-restricted high-order derivative Lipschitz continuity, gradient-based
$p$-th order uniform convexity and concavity on subsets of real inner product spaces, and uniform
monotonicity of monotone inclusions associated with uniformly-convex-uniformly-concave saddle
functions. All results are proved under standard Lean axioms.

## Main declarations

1. **Domain-restricted high-order derivative Lipschitzness**:
   - `Optimization.HasLipschitzIteratedFDerivOn`,
     `Optimization.hasLipschitzIteratedFDerivOn_def`,
     `Optimization.hasLipschitzIteratedFDerivOn_iff`,
     `Optimization.hasLipschitzIteratedFDerivOn_univ_iff`,
     `Optimization.HasLipschitzIteratedFDerivOn.add`,
     `Optimization.HasLipschitzIteratedFDerivOn.const_mul`,
     `Optimization.HasLipschitzIteratedFDerivOn.neg`.
   - `Optimization.contDiff_norm_sub_pow_div`,
     `Optimization.hasLipschitzIteratedFDeriv_norm_sub_pow_div`,
     `Optimization.hasLipschitzIteratedFDeriv_norm_pow_div`.
2. **Gradient-based $p$-th order uniform convexity and concavity**:
   - `Optimization.IsUniformlyConvexGradOn`, `Optimization.IsUniformlyConcaveGradOn`,
     algebraic closure (`.add_convex`, `.add`, `.const_mul`), and equivalence with
     `PaperLib.Optimization.IsUniformlyConvexDegOn`.
   - `Optimization.IsUniformlyConvexGradOn.le_sub_of_isMinOn`,
     `Optimization.IsUniformlyConvexGradOn.sub_le_grad_rpow`,
     `Optimization.isUniformlyConvexGradOn_norm_sub_pow_div`,
     `Optimization.isUniformlyConvexGradOn_norm_pow_div`,
     `Optimization.IsUniformlyConvexGradOn.inner_sub_ge`.
3. **Uniformly-convex-uniformly-concave saddle operators**:
   - `Optimization.IsUniformlyConvexConcaveOn`,
     `Optimization.pow_add_pow_ge_two_rpow_mul_sq_add_sq_rpow`,
     `Optimization.IsUniformlyConvexConcaveOn.inner_saddleGradOp_add_normalCone_ge_sum`,
     `Optimization.IsUniformlyConvexConcaveOn.inner_saddleGradOp_add_normalCone_ge`,
     `Optimization.IsUniformlyConvexConcaveOn.inner_saddleGradOp_add_normalCone_ge_two`,
     `Optimization.IsUniformlyConvexConcaveOn.norm_saddleGradOp_add_normalCone_ge`.
4. **Benchmark and sharpness witnesses**:
   - `Optimization.isUniformlyConvexConcaveOn_quartic_saddle_witness`,
     `Optimization.not_hasLipschitzIteratedFDeriv_norm_cube_div_three`,
     `Optimization.not_hasLipschitzIteratedFDeriv_norm_cube_div_three_two`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Section 1: Domain-Restricted High-Order Derivative Lipschitzness -/

section LipschitzOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: unconditional scalar-multiplication linearity of `iteratedFDeriv` over `ℝ`. -/
private lemma iteratedFDeriv_const_mul_eq (p : ℕ) (c : ℝ) (g : E → ℝ) (x : E) :
    iteratedFDeriv ℝ p (fun w ↦ c * g w) x = c • iteratedFDeriv ℝ p g x := by
  induction p generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ p ih =>
    ext m
    rw [smul_apply, iteratedFDeriv_succ_apply_left,
      iteratedFDeriv_succ_apply_left]
    have hfun : iteratedFDeriv ℝ p (fun w ↦ c * g w) = c • iteratedFDeriv ℝ p g := by
      funext w
      exact ih w
    rw [hfun, congr_fun (fderiv_const_smul_field (f := iteratedFDeriv ℝ p g) c) x]
    simp

/-- A function `g : E → ℝ` has an `L_p`-Lipschitz `p`-th iterated Fréchet derivative on `S`
if `0 ≤ L_p` and `‖D^p g(x) - D^p g(y)‖ ≤ L_p * ‖x - y‖` for all `x, y ∈ S`. -/
def HasLipschitzIteratedFDerivOn (g : E → ℝ) (S : Set E) (p : ℕ) (L_p : ℝ) : Prop :=
  0 ≤ L_p ∧ ∀ x ∈ S, ∀ y ∈ S, ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ L_p * ‖x - y‖

/-- Definitional unfolding of `HasLipschitzIteratedFDerivOn`. -/
theorem hasLipschitzIteratedFDerivOn_def (g : E → ℝ) (S : Set E) (p : ℕ) (L_p : ℝ) :
    HasLipschitzIteratedFDerivOn g S p L_p =
      (0 ≤ L_p ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ L_p * ‖x - y‖) :=
  propext Iff.rfl

/-- Unfolding equivalence for `HasLipschitzIteratedFDerivOn`. -/
@[simp, grind =]
theorem hasLipschitzIteratedFDerivOn_iff (g : E → ℝ) (S : Set E) (p : ℕ) (L_p : ℝ) :
    HasLipschitzIteratedFDerivOn g S p L_p ↔
      0 ≤ L_p ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ L_p * ‖x - y‖ :=
  Iff.rfl

/-- Nonnegativity of the Lipschitz constant in `HasLipschitzIteratedFDerivOn`. -/
theorem HasLipschitzIteratedFDerivOn.nonneg {g : E → ℝ} {S : Set E} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDerivOn g S p L_p) : 0 ≤ L_p :=
  (hasLipschitzIteratedFDerivOn_iff g S p L_p).mp hg |>.1

/-- Operator-norm Lipschitz bound on `S` from `HasLipschitzIteratedFDerivOn`. -/
theorem HasLipschitzIteratedFDerivOn.norm_sub_le {g : E → ℝ} {S : Set E} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDerivOn g S p L_p) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ ≤ L_p * ‖x - y‖ :=
  ((hasLipschitzIteratedFDerivOn_iff g S p L_p).mp hg).2 x hx y hy

/-- Monotonicity of `HasLipschitzIteratedFDerivOn` in the Lipschitz constant. -/
theorem HasLipschitzIteratedFDerivOn.mono {g : E → ℝ} {S : Set E} {p : ℕ} {L₁ L₂ : ℝ}
    (hg : HasLipschitzIteratedFDerivOn g S p L₁) (hL : L₁ ≤ L₂) :
    HasLipschitzIteratedFDerivOn g S p L₂ :=
  (hasLipschitzIteratedFDerivOn_iff g S p L₂).mpr
    ⟨hg.nonneg.trans hL, fun _ hx _ hy ↦
      (hg.norm_sub_le hx hy).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

/-- Restriction of `HasLipschitzIteratedFDerivOn` to a subset. -/
theorem HasLipschitzIteratedFDerivOn.mono_set {g : E → ℝ} {S S' : Set E} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDerivOn g S p L_p) (hS : S' ⊆ S) :
    HasLipschitzIteratedFDerivOn g S' p L_p :=
  (hasLipschitzIteratedFDerivOn_iff g S' p L_p).mpr
    ⟨hg.nonneg, fun _ hx _ hy ↦ hg.norm_sub_le (hS hx) (hS hy)⟩

/-- On `Set.univ`, `HasLipschitzIteratedFDerivOn` is equivalent to `HasLipschitzIteratedFDeriv`. -/
theorem hasLipschitzIteratedFDerivOn_univ_iff (g : E → ℝ) (p : ℕ) (L_p : ℝ) :
    HasLipschitzIteratedFDerivOn g Set.univ p L_p ↔ HasLipschitzIteratedFDeriv g p L_p := by
  rw [hasLipschitzIteratedFDerivOn_iff, hasLipschitzIteratedFDeriv_iff]
  simp

/-- Global `HasLipschitzIteratedFDeriv` implies `HasLipschitzIteratedFDerivOn` on any set `S`. -/
theorem HasLipschitzIteratedFDeriv.hasLipschitzIteratedFDerivOn {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDeriv g p L_p) (S : Set E) :
    HasLipschitzIteratedFDerivOn g S p L_p :=
  ((hasLipschitzIteratedFDerivOn_univ_iff g p L_p).mpr hg).mono_set (Set.subset_univ S)

/-- Additivity of `HasLipschitzIteratedFDerivOn` for `C^p` functions on `S`. -/
theorem HasLipschitzIteratedFDerivOn.add {f g : E → ℝ} {S : Set E} {p : ℕ} {Lf Lg : ℝ}
    (hf : HasLipschitzIteratedFDerivOn f S p Lf) (hg : HasLipschitzIteratedFDerivOn g S p Lg)
    (hf_cd : ∀ x ∈ S, ContDiffAt ℝ p f x) (hg_cd : ∀ x ∈ S, ContDiffAt ℝ p g x) :
    HasLipschitzIteratedFDerivOn (fun x ↦ f x + g x) S p (Lf + Lg) := by
  rw [hasLipschitzIteratedFDerivOn_iff]
  refine ⟨add_nonneg hf.nonneg hg.nonneg, fun x hx y hy ↦ ?_⟩
  have hfx : iteratedFDeriv ℝ p (fun z ↦ f z + g z) x =
      iteratedFDeriv ℝ p f x + iteratedFDeriv ℝ p g x :=
    iteratedFDeriv_add_apply (hf_cd x hx) (hg_cd x hx)
  have hfy : iteratedFDeriv ℝ p (fun z ↦ f z + g z) y =
      iteratedFDeriv ℝ p f y + iteratedFDeriv ℝ p g y :=
    iteratedFDeriv_add_apply (hf_cd y hy) (hg_cd y hy)
  rw [hfx, hfy, add_sub_add_comm]
  calc
    ‖(iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y) +
        (iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y)‖
      ≤ ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ +
          ‖iteratedFDeriv ℝ p g x - iteratedFDeriv ℝ p g y‖ := norm_add_le _ _
    _ ≤ Lf * ‖x - y‖ + Lg * ‖x - y‖ :=
        add_le_add (hf.norm_sub_le hx hy) (hg.norm_sub_le hx hy)
    _ = (Lf + Lg) * ‖x - y‖ := (add_mul Lf Lg ‖x - y‖).symm

/-- Scalar multiplication rule for `HasLipschitzIteratedFDerivOn`. -/
theorem HasLipschitzIteratedFDerivOn.const_mul {g : E → ℝ} {S : Set E} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDerivOn g S p L_p) (c : ℝ) :
    HasLipschitzIteratedFDerivOn (fun x ↦ c * g x) S p (|c| * L_p) := by
  rw [hasLipschitzIteratedFDerivOn_iff]
  refine ⟨mul_nonneg (abs_nonneg c) hg.nonneg, fun x hx y hy ↦ ?_⟩
  rw [iteratedFDeriv_const_mul_eq p c g x, iteratedFDeriv_const_mul_eq p c g y,
    ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.norm_sub_le hx hy) (abs_nonneg c)

/-- Negation rule for `HasLipschitzIteratedFDerivOn`. -/
theorem HasLipschitzIteratedFDerivOn.neg {g : E → ℝ} {S : Set E} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDerivOn g S p L_p) :
    HasLipschitzIteratedFDerivOn (fun x ↦ -g x) S p L_p := by
  simpa using hg.const_mul (-1)

/-- Global scalar multiplication rule for `HasLipschitzIteratedFDeriv`. -/
theorem HasLipschitzIteratedFDeriv.const_mul {g : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hg : HasLipschitzIteratedFDeriv g p L_p) (c : ℝ) :
    HasLipschitzIteratedFDeriv (fun x ↦ c * g x) p (|c| * L_p) :=
  (hasLipschitzIteratedFDerivOn_univ_iff _ p _).mp <|
    ((hasLipschitzIteratedFDerivOn_univ_iff g p L_p).mpr hg).const_mul c

end LipschitzOn

section NormPowerDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `p ≥ 2` and `x₀ : E`, the normalized shifted norm power `x ↦ ‖x - x₀‖ ^ p / p` is
`C^{p - 1}` on `E`. -/
theorem contDiff_norm_sub_pow_div {p : ℕ} (hp : 2 ≤ p) (x₀ : E) :
    ContDiff ℝ (p - 1) (fun x : E ↦ ‖x - x₀‖ ^ p / (p : ℝ)) := by
  have hp1 : p - 1 + 1 = p := by omega
  have h := contDiff_norm_sub_pow (p - 1) x₀
  rw [hp1] at h
  exact h.div_const (p : ℝ)

/-- For `p ≥ 2` and `x₀ : E`, `x ↦ ‖x - x₀‖ ^ p / p` has `(p - 1)!`-Lipschitz `(p - 1)`-th
iterated Fréchet derivative. -/
theorem hasLipschitzIteratedFDeriv_norm_sub_pow_div {p : ℕ} (hp : 2 ≤ p) (x₀ : E) :
    HasLipschitzIteratedFDeriv (fun x : E ↦ ‖x - x₀‖ ^ p / (p : ℝ)) (p - 1)
      ((p - 1).factorial : ℝ) := by
  have hp1 : p - 1 + 1 = p := by omega
  have hraw := hasLipschitzIteratedFDeriv_norm_sub_pow (p := p - 1) (by omega) x₀
  rw [hp1] at hraw
  have hscaled := hraw.const_mul ((p : ℝ)⁻¹)
  have hfun : (fun x : E ↦ (p : ℝ)⁻¹ * ‖x - x₀‖ ^ p) = fun x : E ↦ ‖x - x₀‖ ^ p / (p : ℝ) := by
    ext x; rw [div_eq_inv_mul]
  have hconst : |(p : ℝ)⁻¹| * (p.factorial : ℝ) = ((p - 1).factorial : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    rw [abs_of_nonneg (inv_nonneg.mpr hp_pos.le)]
    have hfac : p.factorial = p * (p - 1).factorial := by
      conv_lhs => rw [← hp1, Nat.factorial_succ, hp1]
    rw [hfac, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
  rwa [hfun, hconst] at hscaled

/-- For `p ≥ 2`, `x ↦ ‖x‖ ^ p / p` has `(p - 1)!`-Lipschitz `(p - 1)`-th iterated Fréchet
derivative. -/
theorem hasLipschitzIteratedFDeriv_norm_pow_div {p : ℕ} (hp : 2 ≤ p) :
    HasLipschitzIteratedFDeriv (fun x : E ↦ ‖x‖ ^ p / (p : ℝ)) (p - 1)
      ((p - 1).factorial : ℝ) := by
  simpa using hasLipschitzIteratedFDeriv_norm_sub_pow_div (E := E) hp 0

end NormPowerDiv

/-! ### Section 2: Gradient-Based `p`-th Order Uniform Convexity and Concavity -/

section UniformConvexGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper: directional derivative of a Fréchet-differentiable function along the ray
`t ↦ z' + t • (z - z')` at `t = 0`. -/
private lemma hasDerivAt_ray_inner {h : E → ℝ} {g : E → E} {z' z : E}
    (hgrad : HasFDerivAt h (innerSL ℝ (g z')) z') :
    HasDerivAt (fun t : ℝ ↦ h (z' + t • (z - z'))) ⟪g z', z - z'⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ z' + t • (z - z')) (z - z') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - z')).const_add z'
  have hgz' : HasFDerivAt h (innerSL ℝ (g z')) (z' + (0 : ℝ) • (z - z')) := by
    simpa using hgrad
  simpa [Function.comp_def, innerSL_apply_apply] using hgz'.comp_hasDerivAt 0 hline

/-- Helper: first-order supporting hyperplane inequality for a Fréchet-differentiable convex
function on a convex set `Z`, without requiring `[CompleteSpace E]`. -/
private lemma tangent_le_of_convexOn_hasFDerivAt {Z : Set E} {φ : E → ℝ} {gφ : E → E}
    (hφ : ConvexOn ℝ Z φ) {z' z : E} (hz' : z' ∈ Z) (hz : z ∈ Z)
    (hgrad : HasFDerivAt φ (innerSL ℝ (gφ z')) z') :
    φ z' + ⟪gφ z', z - z'⟫_ℝ ≤ φ z := by
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (z' + t • (z - z')) - φ z'))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gφ z', z - z'⟫_ℝ) := by
    simpa [smul_eq_mul, zero_smul, add_zero, sub_zero] using
      (hasDerivAt_ray_inner hgrad).tendsto_slope_zero_right
  have hle : ⟪gφ z', z - z'⟫_ℝ ≤ φ z - φ z' := by
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : z' + t • (z - z') = (1 - t) • z' + t • z := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hconv := hφ.2 hz' hz (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hmul : φ (z' + t • (z - z')) - φ z' ≤ t * (φ z - φ z') := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hdiv
  linarith

/-- A function `h : E → ℝ` with gradient map `g : E → E` is **`p`-th order uniformly convex on `Z`
with constant `μ > 0`** if `h z' + ⟪g z', z - z'⟫_ℝ + (μ / p) * ‖z - z'‖ ^ p ≤ h z` for all
`z, z' ∈ Z`. -/
def IsUniformlyConvexGradOn (Z : Set E) (p : ℕ) (μ : ℝ) (h : E → ℝ) (g : E → E) : Prop :=
  0 < μ ∧ ∀ z ∈ Z, ∀ z' ∈ Z, h z' + ⟪g z', z - z'⟫_ℝ + (μ / (p : ℝ)) * ‖z - z'‖ ^ p ≤ h z

/-- Definitional unfolding of `IsUniformlyConvexGradOn`. -/
theorem isUniformlyConvexGradOn_def (Z : Set E) (p : ℕ) (μ : ℝ) (h : E → ℝ) (g : E → E) :
    IsUniformlyConvexGradOn Z p μ h g =
      (0 < μ ∧
        ∀ z ∈ Z, ∀ z' ∈ Z, h z' + ⟪g z', z - z'⟫_ℝ + (μ / (p : ℝ)) * ‖z - z'‖ ^ p ≤ h z) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsUniformlyConvexGradOn`. -/
@[simp, grind =]
theorem isUniformlyConvexGradOn_iff (Z : Set E) (p : ℕ) (μ : ℝ) (h : E → ℝ) (g : E → E) :
    IsUniformlyConvexGradOn Z p μ h g ↔
      0 < μ ∧
        ∀ z ∈ Z, ∀ z' ∈ Z, h z' + ⟪g z', z - z'⟫_ℝ + (μ / (p : ℝ)) * ‖z - z'‖ ^ p ≤ h z :=
  Iff.rfl

/-- Positivity of the modulus `μ` in `IsUniformlyConvexGradOn`. -/
theorem IsUniformlyConvexGradOn.mu_pos {Z : Set E} {p : ℕ} {μ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConvexGradOn Z p μ h g) : 0 < μ :=
  (isUniformlyConvexGradOn_iff Z p μ h g).mp hh |>.1

/-- Supporting power-growth inequality from `IsUniformlyConvexGradOn`. -/
theorem IsUniformlyConvexGradOn.ineq {Z : Set E} {p : ℕ} {μ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConvexGradOn Z p μ h g) {z z' : E} (hz : z ∈ Z) (hz' : z' ∈ Z) :
    h z' + ⟪g z', z - z'⟫_ℝ + (μ / (p : ℝ)) * ‖z - z'‖ ^ p ≤ h z :=
  ((isUniformlyConvexGradOn_iff Z p μ h g).mp hh).2 z hz z' hz'

/-- Monotonicity of `IsUniformlyConvexGradOn` in the modulus `μ`. -/
theorem IsUniformlyConvexGradOn.mono_mu {Z : Set E} {p : ℕ} {μ₁ μ₂ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConvexGradOn Z p μ₂ h g) (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    IsUniformlyConvexGradOn Z p μ₁ h g := by
  rw [isUniformlyConvexGradOn_iff]
  refine ⟨hμ₁, fun z hz z' hz' ↦ ?_⟩
  have hle := hh.ineq hz hz'
  have hterm : (μ₁ / (p : ℝ)) * ‖z - z'‖ ^ p ≤ (μ₂ / (p : ℝ)) * ‖z - z'‖ ^ p := by
    gcongr
  linarith

/-- Restriction of `IsUniformlyConvexGradOn` to a subset. -/
theorem IsUniformlyConvexGradOn.mono_set {Z Z' : Set E} {p : ℕ} {μ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConvexGradOn Z p μ h g) (hZ : Z' ⊆ Z) :
    IsUniformlyConvexGradOn Z' p μ h g :=
  (isUniformlyConvexGradOn_iff Z' p μ h g).mpr
    ⟨hh.mu_pos, fun _ hz _ hz' ↦ hh.ineq (hZ hz) (hZ hz')⟩

/-- Any function satisfying `IsUniformlyConvexGradOn` on a convex set `Z` is convex on `Z`. -/
theorem IsUniformlyConvexGradOn.convexOn {Z : Set E} (hZ : Convex ℝ Z) {p : ℕ} {μ : ℝ}
    {h : E → ℝ} {g : E → E} (hh : IsUniformlyConvexGradOn Z p μ h g) :
    ConvexOn ℝ Z h := by
  refine ⟨hZ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set w : E := a • x + b • y
  have hw : w ∈ Z := hZ hx hy ha hb hab
  have hx_le : h w + ⟪g w, x - w⟫_ℝ ≤ h x := by
    have h1 := hh.ineq hx hw
    have hnn : 0 ≤ (μ / (p : ℝ)) * ‖x - w‖ ^ p := by
      have hμ := hh.mu_pos.le
      positivity
    linarith
  have hy_le : h w + ⟪g w, y - w⟫_ℝ ≤ h y := by
    have h1 := hh.ineq hy hw
    have hnn : 0 ≤ (μ / (p : ℝ)) * ‖y - w‖ ^ p := by
      have hμ := hh.mu_pos.le
      positivity
    linarith
  have hlin : a * ⟪g w, x - w⟫_ℝ + b * ⟪g w, y - w⟫_ℝ = 0 := by
    have hvec : a • (x - w) + b • (y - w) = 0 := by
      simp only [smul_sub, w]
      have h1 : a • x + b • y - (a • (a • x + b • y) + b • (a • x + b • y)) =
          (1 - (a + b)) • (a • x + b • y) := by
        rw [sub_smul, one_smul, add_smul]
      calc
        a • x - a • (a • x + b • y) + (b • y - b • (a • x + b • y))
          = a • x + b • y - (a • (a • x + b • y) + b • (a • x + b • y)) := by abel
        _ = (1 - (a + b)) • (a • x + b • y) := h1
        _ = 0 := by rw [hab, sub_self, zero_smul]
    calc
      a * ⟪g w, x - w⟫_ℝ + b * ⟪g w, y - w⟫_ℝ
        = ⟪g w, a • (x - w) + b • (y - w)⟫_ℝ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hvec, inner_zero_right]
  calc
    h w = (a + b) * h w := by rw [hab, one_mul]
    _ = a * (h w + ⟪g w, x - w⟫_ℝ) + b * (h w + ⟪g w, y - w⟫_ℝ) := by linarith
    _ ≤ a * h x + b * h y :=
        add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)

/-- Adding a Fréchet-differentiable convex function preserves `IsUniformlyConvexGradOn` with the
same modulus `μ`. -/
theorem IsUniformlyConvexGradOn.add_convex {Z : Set E} {p : ℕ} {μ : ℝ}
    {h φ : E → ℝ} {g gφ : E → E} (hh : IsUniformlyConvexGradOn Z p μ h g)
    (hφ : ConvexOn ℝ Z φ) (hgφ : ∀ z ∈ Z, HasFDerivAt φ (innerSL ℝ (gφ z)) z) :
    IsUniformlyConvexGradOn Z p μ (fun z ↦ h z + φ z) (fun z ↦ g z + gφ z) := by
  rw [isUniformlyConvexGradOn_iff]
  refine ⟨hh.mu_pos, fun z hz z' hz' ↦ ?_⟩
  have h1 := hh.ineq hz hz'
  have h2 := tangent_le_of_convexOn_hasFDerivAt hφ hz' hz (hgφ z' hz')
  rw [inner_add_left]
  linarith

/-- Sum of two `p`-th order uniformly convex functions is `p`-th order uniformly convex with the
sum of their moduli. -/
theorem IsUniformlyConvexGradOn.add {Z : Set E} {p : ℕ} {μ₁ μ₂ : ℝ}
    {h₁ h₂ : E → ℝ} {g₁ g₂ : E → E}
    (h1 : IsUniformlyConvexGradOn Z p μ₁ h₁ g₁) (h2 : IsUniformlyConvexGradOn Z p μ₂ h₂ g₂) :
    IsUniformlyConvexGradOn Z p (μ₁ + μ₂) (fun z ↦ h₁ z + h₂ z) (fun z ↦ g₁ z + g₂ z) := by
  rw [isUniformlyConvexGradOn_iff]
  refine ⟨add_pos h1.mu_pos h2.mu_pos, fun z hz z' hz' ↦ ?_⟩
  have hi1 := h1.ineq hz hz'
  have hi2 := h2.ineq hz hz'
  rw [inner_add_left, add_div, add_mul]
  linarith

/-- Positive scalar multiplication preserves `IsUniformlyConvexGradOn`. -/
theorem IsUniformlyConvexGradOn.const_mul {Z : Set E} {p : ℕ} {μ c : ℝ}
    {h : E → ℝ} {g : E → E} (hc : 0 < c) (hh : IsUniformlyConvexGradOn Z p μ h g) :
    IsUniformlyConvexGradOn Z p (c * μ) (fun z ↦ c * h z) (fun z ↦ c • g z) := by
  rw [isUniformlyConvexGradOn_iff]
  refine ⟨mul_pos hc hh.mu_pos, fun z hz z' hz' ↦ ?_⟩
  have hle := mul_le_mul_of_nonneg_left (hh.ineq hz hz') hc.le
  rw [real_inner_smul_left]
  have hring : c * (h z' + ⟪g z', z - z'⟫_ℝ + μ / (p : ℝ) * ‖z - z'‖ ^ p) =
      c * h z' + c * ⟪g z', z - z'⟫_ℝ + c * μ / (p : ℝ) * ‖z - z'‖ ^ p := by ring
  linarith

/-- A Fréchet-differentiable function satisfying `IsUniformlyConvexGradOn` on a convex set `Z`
for `p ≥ 2` satisfies `PaperLib.Optimization.IsUniformlyConvexDegOn`. -/
theorem IsUniformlyConvexGradOn.isUniformlyConvexDegOn {Z : Set E} (hZ : Convex ℝ Z)
    {p : ℕ} (hp : 2 ≤ p) {μ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConvexGradOn Z p μ h g)
    (hgrad : ∀ z ∈ Z, HasFDerivAt h (innerSL ℝ (g z)) z) :
    PaperLib.Optimization.IsUniformlyConvexDegOn h Z (p : ℝ) μ :=
  PaperLib.Optimization.isUniformlyConvexDegOn_of_hasFDerivAt hZ (by exact_mod_cast hp) hh.mu_pos
    hgrad fun x hx y hy ↦ by
      have hle := hh.ineq hy hx
      rwa [norm_sub_rev, ← Real.rpow_natCast] at hle

/-- Conversely, a Fréchet-differentiable convex function satisfying
`PaperLib.Optimization.IsUniformlyConvexDegOn` satisfies `IsUniformlyConvexGradOn`. -/
theorem IsUniformlyConvexDegOn.isUniformlyConvexGradOn {Z : Set E} {p : ℕ} {μ : ℝ}
    {h : E → ℝ} {g : E → E} (hh : PaperLib.Optimization.IsUniformlyConvexDegOn h Z (p : ℝ) μ)
    (hconv : ConvexOn ℝ Z h) (hgrad : ∀ z ∈ Z, HasFDerivAt h (innerSL ℝ (g z)) z) :
    IsUniformlyConvexGradOn Z p μ h g := by
  rw [isUniformlyConvexGradOn_iff]
  refine ⟨hh.sigma_pos, fun z hz z' hz' ↦ ?_⟩
  have hsub : ∀ w ∈ Z, h z' + ⟪g z', w - z'⟫_ℝ ≤ h w :=
    fun w hw ↦ tangent_le_of_convexOn_hasFDerivAt hconv hz' hw (hgrad z' hz')
  have hle := hh.tangent_le hz' hz hsub
  rwa [norm_sub_rev, Real.rpow_natCast] at hle

/-- A function `h : E → ℝ` with gradient map `g : E → E` is **`p`-th order uniformly concave on `Z`
with constant `μ > 0`** if `-h` with `-g` is `p`-th order uniformly convex on `Z`. -/
def IsUniformlyConcaveGradOn (Z : Set E) (p : ℕ) (μ : ℝ) (h : E → ℝ) (g : E → E) : Prop :=
  IsUniformlyConvexGradOn Z p μ (fun z ↦ -h z) (fun z ↦ -g z)

/-- Definitional unfolding of `IsUniformlyConcaveGradOn`. -/
theorem isUniformlyConcaveGradOn_def (Z : Set E) (p : ℕ) (μ : ℝ) (h : E → ℝ) (g : E → E) :
    IsUniformlyConcaveGradOn Z p μ h g =
      IsUniformlyConvexGradOn Z p μ (fun z ↦ -h z) (fun z ↦ -g z) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsUniformlyConcaveGradOn`. -/
@[simp, grind =]
theorem isUniformlyConcaveGradOn_iff (Z : Set E) (p : ℕ) (μ : ℝ) (h : E → ℝ) (g : E → E) :
    IsUniformlyConcaveGradOn Z p μ h g ↔
      0 < μ ∧
        ∀ z ∈ Z, ∀ z' ∈ Z, h z + (μ / (p : ℝ)) * ‖z - z'‖ ^ p ≤ h z' + ⟪g z', z - z'⟫_ℝ := by
  rw [isUniformlyConcaveGradOn_def, isUniformlyConvexGradOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ forall₂_congr fun z' _ ↦ ?_
  rw [inner_neg_left]
  constructor <;> intro hle <;> linarith

/-- Positivity of the modulus `μ` in `IsUniformlyConcaveGradOn`. -/
theorem IsUniformlyConcaveGradOn.mu_pos {Z : Set E} {p : ℕ} {μ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConcaveGradOn Z p μ h g) : 0 < μ :=
  (isUniformlyConcaveGradOn_iff Z p μ h g).mp hh |>.1

/-- Supporting power-growth inequality from `IsUniformlyConcaveGradOn`. -/
theorem IsUniformlyConcaveGradOn.ineq {Z : Set E} {p : ℕ} {μ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConcaveGradOn Z p μ h g) {z z' : E} (hz : z ∈ Z) (hz' : z' ∈ Z) :
    h z + (μ / (p : ℝ)) * ‖z - z'‖ ^ p ≤ h z' + ⟪g z', z - z'⟫_ℝ :=
  ((isUniformlyConcaveGradOn_iff Z p μ h g).mp hh).2 z hz z' hz'

/-- Monotonicity of `IsUniformlyConcaveGradOn` in the modulus `μ`. -/
theorem IsUniformlyConcaveGradOn.mono_mu {Z : Set E} {p : ℕ} {μ₁ μ₂ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConcaveGradOn Z p μ₂ h g) (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    IsUniformlyConcaveGradOn Z p μ₁ h g :=
  IsUniformlyConvexGradOn.mono_mu hh hμ₁ hμ

/-- **Power error bound at a minimizer**: if `Z` is convex, `h` is `p`-th order uniformly convex
on `Z` with gradient `g`, and `zStar ∈ Z` minimizes `h` on `Z`, then
`(μ / p) * ‖z - zStar‖ ^ p ≤ h z - h zStar` for all `z ∈ Z`. -/
theorem IsUniformlyConvexGradOn.le_sub_of_isMinOn {Z : Set E} (hZ : Convex ℝ Z)
    {p : ℕ} {μ : ℝ} {h : E → ℝ} {g : E → E}
    (hh : IsUniformlyConvexGradOn Z p μ h g) {zStar : E} (hzStar : zStar ∈ Z)
    (hgrad : HasFDerivAt h (innerSL ℝ (g zStar)) zStar) (hmin : IsMinOn h Z zStar)
    {z : E} (hz : z ∈ Z) :
    (μ / (p : ℝ)) * ‖z - zStar‖ ^ p ≤ h z - h zStar := by
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (h (zStar + t • (z - zStar)) - h zStar))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪g zStar, z - zStar⟫_ℝ) := by
    simpa [smul_eq_mul, zero_smul, add_zero, sub_zero] using
      (hasDerivAt_ray_inner hgrad).tendsto_slope_zero_right
  have hinner_nonneg : 0 ≤ ⟪g zStar, z - zStar⟫_ℝ := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have hmem : zStar + t • (z - zStar) ∈ Z := by
      have hcomb : zStar + t • (z - zStar) = (1 - t) • zStar + t • z := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hcomb]
      exact hZ hzStar hz (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin hmem))
  have hle := hh.ineq hz hzStar
  linarith

/-- **Gradient dominance (Łojasiewicz / Polyak–Łojasiewicz inequality of degree `p ≥ 2`)**:
for any `z, zStar ∈ Z`,
`h z - h zStar ≤ ((p - 1) / p) * (1 / μ) ^ (1 / (p - 1)) * ‖g z‖ ^ (p / (p - 1))`. -/
theorem IsUniformlyConvexGradOn.sub_le_grad_rpow {Z : Set E} {p : ℕ} (hp : 2 ≤ p) {μ : ℝ}
    {h : E → ℝ} {g : E → E} (hh : IsUniformlyConvexGradOn Z p μ h g)
    {z zStar : E} (hz : z ∈ Z) (hzStar : zStar ∈ Z) :
    h z - h zStar ≤
      (((p : ℝ) - 1) / (p : ℝ)) * (1 / μ) ^ (1 / ((p : ℝ) - 1)) *
        ‖g z‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hle := hh.ineq hzStar hz
  have hfy := fenchelYoung_norm_rpow (p := (p : ℝ)) (θ := μ) hpR hh.mu_pos (g z) (z - zStar)
  rw [Real.rpow_natCast] at hfy
  have hinner : ⟪g z, zStar - z⟫_ℝ = -⟪g z, z - zStar⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hnorm : ‖zStar - z‖ = ‖z - zStar‖ := norm_sub_rev zStar z
  have hμ_pos : 0 < μ := hh.mu_pos
  have hrhs : (‖g z‖ ^ (p : ℝ) / μ) ^ (1 / ((p : ℝ) - 1)) =
      (1 / μ) ^ (1 / ((p : ℝ) - 1)) * ‖g z‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [div_eq_mul_inv, ← one_div, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), mul_comm, mul_one_div]
  rw [hinner, hnorm] at hle
  rw [hrhs] at hfy
  linarith

/-- The shifted normalized norm power `z ↦ ‖z - z₀‖ ^ p / p` (`p ≥ 2`) is `p`-th order uniformly
convex on any set `Z` with modulus `(1 / 2) ^ (p - 2)`. -/
theorem isUniformlyConvexGradOn_norm_sub_pow_div {p : ℕ} (hp : 2 ≤ p) (Z : Set E) (z₀ : E) :
    IsUniformlyConvexGradOn Z p ((1 / 2 : ℝ) ^ (p - 2))
      (fun z ↦ ‖z - z₀‖ ^ p / (p : ℝ)) (fun z ↦ ‖z - z₀‖ ^ (p - 2) • (z - z₀)) := by
  rw [isUniformlyConvexGradOn_iff]
  refine ⟨by positivity, fun z _ z' _ ↦ ?_⟩
  have h := norm_sub_pow_div_sub_inner_ge hp z₀ z z'
  rw [real_inner_smul_left]
  have hcoef : (1 / (p : ℝ)) * (1 / 2 : ℝ) ^ (p - 2) * ‖z - z'‖ ^ p =
      (1 / 2 : ℝ) ^ (p - 2) / (p : ℝ) * ‖z - z'‖ ^ p := by ring
  linarith

/-- The normalized norm power `z ↦ ‖z‖ ^ p / p` (`p ≥ 2`) is `p`-th order uniformly convex on
any set `Z` with modulus `(1 / 2) ^ (p - 2)`. -/
theorem isUniformlyConvexGradOn_norm_pow_div {p : ℕ} (hp : 2 ≤ p) (Z : Set E) :
    IsUniformlyConvexGradOn Z p ((1 / 2 : ℝ) ^ (p - 2))
      (fun z ↦ ‖z‖ ^ p / (p : ℝ)) (fun z ↦ ‖z‖ ^ (p - 2) • z) := by
  simpa using isUniformlyConvexGradOn_norm_sub_pow_div hp Z (0 : E)

/-- **Single-variable uniform monotonicity with normal cone**: for `z₁, z₂ ∈ Z` and normal-cone
elements `u₁ ∈ N_Z(z₁)`, `u₂ ∈ N_Z(z₂)`,
`(2 * μ / p) * ‖z₁ - z₂‖ ^ p ≤ ⟪(g z₁ + u₁) - (g z₂ + u₂), z₁ - z₂⟫_ℝ`. -/
theorem IsUniformlyConvexGradOn.inner_sub_ge {Z : Set E} {p : ℕ} {μ : ℝ}
    {h : E → ℝ} {g : E → E} (hh : IsUniformlyConvexGradOn Z p μ h g)
    {z₁ z₂ u₁ u₂ : E} (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z)
    (hu₁ : u₁ ∈ normalCone Z z₁) (hu₂ : u₂ ∈ normalCone Z z₂) :
    (2 * μ / (p : ℝ)) * ‖z₁ - z₂‖ ^ p ≤ ⟪(g z₁ + u₁) - (g z₂ + u₂), z₁ - z₂⟫_ℝ := by
  have h1 := hh.ineq hz₂ hz₁
  have h2 := hh.ineq hz₁ hz₂
  rw [norm_sub_rev z₂ z₁] at h1
  have hu1_le : ⟪u₁, z₂ - z₁⟫_ℝ ≤ 0 := ((mem_normalCone_iff).mp hu₁).2 z₂ hz₂
  have hu2_le : ⟪u₂, z₁ - z₂⟫_ℝ ≤ 0 := ((mem_normalCone_iff).mp hu₂).2 z₁ hz₁
  have hinner_g1 : ⟪g z₁, z₂ - z₁⟫_ℝ = -⟪g z₁, z₁ - z₂⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hinner_u1 : ⟪u₁, z₂ - z₁⟫_ℝ = -⟪u₁, z₁ - z₂⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner_g1] at h1
  rw [hinner_u1] at hu1_le
  have hexp : ⟪(g z₁ + u₁) - (g z₂ + u₂), z₁ - z₂⟫_ℝ =
      ⟪g z₁, z₁ - z₂⟫_ℝ - ⟪g z₂, z₁ - z₂⟫_ℝ + ⟪u₁, z₁ - z₂⟫_ℝ - ⟪u₂, z₁ - z₂⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, inner_add_left]
    ring
  rw [hexp]
  have hmul : (2 * μ / (p : ℝ)) * ‖z₁ - z₂‖ ^ p =
      (μ / (p : ℝ)) * ‖z₁ - z₂‖ ^ p + (μ / (p : ℝ)) * ‖z₁ - z₂‖ ^ p := by ring
  linarith

end UniformConvexGrad

/-! ### Section 3: Uniformly-Convex-Uniformly-Concave Saddle Functions and Monotonicity -/

section SaddleUniformMonotone

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- A saddle function `f : E₁ → E₂ → ℝ` with partial gradient maps `gx, gy` is
**`p`-th order `(μx, μy)`-uniformly-convex-uniformly-concave on `X × Y`** if `x ↦ f x y` is
`μx`-uniformly convex of order `p` on `X` for every `y ∈ Y` and `y ↦ f x y` is `μy`-uniformly
concave of order `p` on `Y` for every `x ∈ X`. -/
def IsUniformlyConvexConcaveOn (X : Set E₁) (Y : Set E₂) (p : ℕ) (μx μy : ℝ)
    (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) : Prop :=
  (∀ y ∈ Y, IsUniformlyConvexGradOn X p μx (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
    (∀ x ∈ X, IsUniformlyConcaveGradOn Y p μy (fun y ↦ f x y) (fun y ↦ gy x y))

/-- Definitional unfolding of `IsUniformlyConvexConcaveOn`. -/
theorem isUniformlyConvexConcaveOn_def (X : Set E₁) (Y : Set E₂) (p : ℕ) (μx μy : ℝ)
    (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) :
    IsUniformlyConvexConcaveOn X Y p μx μy f gx gy =
      ((∀ y ∈ Y, IsUniformlyConvexGradOn X p μx (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
        (∀ x ∈ X, IsUniformlyConcaveGradOn Y p μy (fun y ↦ f x y) (fun y ↦ gy x y))) :=
  propext Iff.rfl

/-- Unfolding equivalence for `IsUniformlyConvexConcaveOn`. -/
@[simp, grind =]
theorem isUniformlyConvexConcaveOn_iff (X : Set E₁) (Y : Set E₂) (p : ℕ) (μx μy : ℝ)
    (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) :
    IsUniformlyConvexConcaveOn X Y p μx μy f gx gy ↔
      (∀ y ∈ Y, IsUniformlyConvexGradOn X p μx (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
        (∀ x ∈ X, IsUniformlyConcaveGradOn Y p μy (fun y ↦ f x y) (fun y ↦ gy x y)) :=
  Iff.rfl

/-- First-variable uniform convexity from `IsUniformlyConvexConcaveOn`. -/
theorem IsUniformlyConvexConcaveOn.convex_fst {X : Set E₁} {Y : Set E₂} {p : ℕ} {μx μy : ℝ}
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hf : IsUniformlyConvexConcaveOn X Y p μx μy f gx gy) {y : E₂} (hy : y ∈ Y) :
    IsUniformlyConvexGradOn X p μx (fun x ↦ f x y) (fun x ↦ gx x y) :=
  ((isUniformlyConvexConcaveOn_iff X Y p μx μy f gx gy).mp hf).1 y hy

/-- Second-variable uniform concavity from `IsUniformlyConvexConcaveOn`. -/
theorem IsUniformlyConvexConcaveOn.concave_snd {X : Set E₁} {Y : Set E₂} {p : ℕ} {μx μy : ℝ}
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hf : IsUniformlyConvexConcaveOn X Y p μx μy f gx gy) {x : E₁} (hx : x ∈ X) :
    IsUniformlyConcaveGradOn Y p μy (fun y ↦ f x y) (fun y ↦ gy x y) :=
  ((isUniformlyConvexConcaveOn_iff X Y p μx μy f gx gy).mp hf).2 x hx

/-- **Separable saddle uniform monotonicity** (exact four-inequality sum): for a
`(μ, μ)`-uniformly-convex-uniformly-concave saddle function on `X × Y` and normal-cone selections
`c₁ ∈ N_{X×Y}(z₁)`, `c₂ ∈ N_{X×Y}(z₂)`,
`(2 * μ / p) * (‖z₁.fst - z₂.fst‖ ^ p + ‖z₁.snd - z₂.snd‖ ^ p) ≤
  ⟪(saddleGradOp gx gy z₁ + c₁) - (saddleGradOp gx gy z₂ + c₂), z₁ - z₂⟫_ℝ`. -/
theorem IsUniformlyConvexConcaveOn.inner_saddleGradOp_add_normalCone_ge_sum
    {X : Set E₁} {Y : Set E₂} {p : ℕ} {μ : ℝ}
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hf : IsUniformlyConvexConcaveOn X Y p μ μ f gx gy)
    {z₁ z₂ c₁ c₂ : WithLp 2 (E₁ × E₂)}
    (hz₁ : z₁ ∈ prodSetLp X Y) (hz₂ : z₂ ∈ prodSetLp X Y)
    (hc₁ : c₁ ∈ normalCone (prodSetLp X Y) z₁) (hc₂ : c₂ ∈ normalCone (prodSetLp X Y) z₂) :
    (2 * μ / (p : ℝ)) * (‖z₁.fst - z₂.fst‖ ^ p + ‖z₁.snd - z₂.snd‖ ^ p) ≤
      ⟪(saddleGradOp gx gy z₁ + c₁) - (saddleGradOp gx gy z₂ + c₂), z₁ - z₂⟫_ℝ := by
  obtain ⟨hx₁, hy₁⟩ := (mem_prodSetLp_iff).mp hz₁
  obtain ⟨hx₂, hy₂⟩ := (mem_prodSetLp_iff).mp hz₂
  have h1 := (hf.convex_fst hy₁).ineq hx₂ hx₁
  have h2 := (hf.convex_fst hy₂).ineq hx₁ hx₂
  have h3 := (hf.concave_snd hx₁).ineq hy₂ hy₁
  have h4 := (hf.concave_snd hx₂).ineq hy₁ hy₂
  rw [norm_sub_rev z₂.fst z₁.fst] at h1
  rw [norm_sub_rev z₂.snd z₁.snd] at h3
  have hg1 : ⟪gx z₁.fst z₁.snd, z₂.fst - z₁.fst⟫_ℝ = -⟪gx z₁.fst z₁.snd, z₁.fst - z₂.fst⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hg3 : ⟪gy z₁.fst z₁.snd, z₂.snd - z₁.snd⟫_ℝ = -⟪gy z₁.fst z₁.snd, z₁.snd - z₂.snd⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hg1] at h1
  rw [hg3] at h3
  have hc1_le : ⟪c₁, z₂ - z₁⟫_ℝ ≤ 0 := ((mem_normalCone_iff).mp hc₁).2 z₂ hz₂
  have hc2_le : ⟪c₂, z₁ - z₂⟫_ℝ ≤ 0 := ((mem_normalCone_iff).mp hc₂).2 z₁ hz₁
  have hc1_neg : ⟪c₁, z₂ - z₁⟫_ℝ = -⟪c₁, z₁ - z₂⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hc1_neg] at hc1_le
  have hsplit : ⟪(saddleGradOp gx gy z₁ + c₁) - (saddleGradOp gx gy z₂ + c₂), z₁ - z₂⟫_ℝ =
      ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ +
        ⟪c₁, z₁ - z₂⟫_ℝ - ⟪c₂, z₁ - z₂⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_sub_left]
    ring
  have hsaddle : ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ =
      (⟪gx z₁.fst z₁.snd, z₁.fst - z₂.fst⟫_ℝ - ⟪gx z₂.fst z₂.snd, z₁.fst - z₂.fst⟫_ℝ) +
        (⟪gy z₂.fst z₂.snd, z₁.snd - z₂.snd⟫_ℝ - ⟪gy z₁.fst z₁.snd, z₁.snd - z₂.snd⟫_ℝ) := by
    rw [WithLp.prod_inner_apply]
    change ⟪(saddleGradOp gx gy z₁).fst - (saddleGradOp gx gy z₂).fst, z₁.fst - z₂.fst⟫_ℝ +
        ⟪(saddleGradOp gx gy z₁).snd - (saddleGradOp gx gy z₂).snd, z₁.snd - z₂.snd⟫_ℝ = _
    rw [saddleGradOp_fst, saddleGradOp_fst, saddleGradOp_snd, saddleGradOp_snd,
      inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left]
    ring
  rw [hsplit, hsaddle]
  have hlhs : (2 * μ / (p : ℝ)) * (‖z₁.fst - z₂.fst‖ ^ p + ‖z₁.snd - z₂.snd‖ ^ p) =
      (μ / (p : ℝ)) * ‖z₁.fst - z₂.fst‖ ^ p + (μ / (p : ℝ)) * ‖z₁.fst - z₂.fst‖ ^ p +
        (μ / (p : ℝ)) * ‖z₁.snd - z₂.snd‖ ^ p + (μ / (p : ℝ)) * ‖z₁.snd - z₂.snd‖ ^ p := by
    ring
  linarith

/-- **Power-mean / $L^2$-to-$L^p$ inequality**: for `p ≥ 2` and `a, b ≥ 0`,
`2 ^ (1 - p / 2) * (a ^ 2 + b ^ 2) ^ (p / 2) ≤ a ^ p + b ^ p`. -/
theorem pow_add_pow_ge_two_rpow_mul_sq_add_sq_rpow {p : ℕ} (hp : 2 ≤ p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 : ℝ) ^ (1 - (p : ℝ) / 2) * (a ^ 2 + b ^ 2) ^ ((p : ℝ) / 2) ≤ a ^ p + b ^ p := by
  have hr : (1 : ℝ) ≤ (p : ℝ) / 2 := by
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hconv := convexOn_rpow hr
  have hj := hconv.2 (Set.mem_Ici.mpr (sq_nonneg a)) (Set.mem_Ici.mpr (sq_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hj
  have ha_pow : (a ^ 2) ^ ((p : ℝ) / 2) = a ^ p := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha,
      show ((2 : ℕ) : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hb_pow : (b ^ 2) ^ ((p : ℝ) / 2) = b ^ p := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb,
      show ((2 : ℕ) : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [ha_pow, hb_pow] at hj
  have hcomb : (1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 = (a ^ 2 + b ^ 2) / 2 := by ring
  rw [hcomb, Real.div_rpow (by positivity) (by norm_num)] at hj
  have h2mul := mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 2)
  have hrhs : (2 : ℝ) * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) = a ^ p + b ^ p := by ring
  have hlhs : (2 : ℝ) * ((a ^ 2 + b ^ 2) ^ ((p : ℝ) / 2) / (2 : ℝ) ^ ((p : ℝ) / 2)) =
      (2 : ℝ) ^ (1 - (p : ℝ) / 2) * (a ^ 2 + b ^ 2) ^ ((p : ℝ) / 2) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  rwa [hlhs, hrhs] at h2mul

/-- **Joint Euclidean-norm saddle uniform monotonicity** (sharp constant for `p ≥ 2`):
for a `(μ, μ)`-uniformly-convex-uniformly-concave saddle function on `X × Y`,
`(2 * μ / (p * 2 ^ (p / 2 - 1))) * ‖z₁ - z₂‖ ^ p ≤
  ⟪(saddleGradOp gx gy z₁ + c₁) - (saddleGradOp gx gy z₂ + c₂), z₁ - z₂⟫_ℝ`. -/
theorem IsUniformlyConvexConcaveOn.inner_saddleGradOp_add_normalCone_ge
    {X : Set E₁} {Y : Set E₂} {p : ℕ} (hp : 2 ≤ p) {μ : ℝ}
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hf : IsUniformlyConvexConcaveOn X Y p μ μ f gx gy)
    {z₁ z₂ c₁ c₂ : WithLp 2 (E₁ × E₂)}
    (hz₁ : z₁ ∈ prodSetLp X Y) (hz₂ : z₂ ∈ prodSetLp X Y)
    (hc₁ : c₁ ∈ normalCone (prodSetLp X Y) z₁) (hc₂ : c₂ ∈ normalCone (prodSetLp X Y) z₂) :
    (2 * μ / ((p : ℝ) * (2 : ℝ) ^ ((p : ℝ) / 2 - 1))) * ‖z₁ - z₂‖ ^ p ≤
      ⟪(saddleGradOp gx gy z₁ + c₁) - (saddleGradOp gx gy z₂ + c₂), z₁ - z₂⟫_ℝ := by
  have hsum := hf.inner_saddleGradOp_add_normalCone_ge_sum hz₁ hz₂ hc₁ hc₂
  have hpm := pow_add_pow_ge_two_rpow_mul_sq_add_sq_rpow hp
    (norm_nonneg (z₁.fst - z₂.fst)) (norm_nonneg (z₁.snd - z₂.snd))
  have hsq : ‖z₁ - z₂‖ ^ 2 = ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hnorm_pow : (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) ^ ((p : ℝ) / 2) =
      ‖z₁ - z₂‖ ^ p := by
    rw [← hsq, ← Real.rpow_natCast ‖z₁ - z₂‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hnorm_pow] at hpm
  have hμ_pos : 0 < μ := (hf.convex_fst ((mem_prodSetLp_iff).mp hz₁).2).mu_pos
  have hcoef_nonneg : 0 ≤ 2 * μ / (p : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hpm hcoef_nonneg
  have hconst : (2 * μ / (p : ℝ)) * ((2 : ℝ) ^ (1 - (p : ℝ) / 2) * ‖z₁ - z₂‖ ^ p) =
      (2 * μ / ((p : ℝ) * (2 : ℝ) ^ ((p : ℝ) / 2 - 1))) * ‖z₁ - z₂‖ ^ p := by
    have hexp : (2 : ℝ) ^ (1 - (p : ℝ) / 2) = ((2 : ℝ) ^ ((p : ℝ) / 2 - 1))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub]
    rw [hexp]
    ring
  rw [hconst] at hscaled
  exact hscaled.trans hsum

/-- Exact quadratic (`p = 2`) specialization of joint Euclidean-norm saddle uniform monotonicity
with modulus `μ`. -/
theorem IsUniformlyConvexConcaveOn.inner_saddleGradOp_add_normalCone_ge_two
    {X : Set E₁} {Y : Set E₂} {μ : ℝ}
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hf : IsUniformlyConvexConcaveOn X Y 2 μ μ f gx gy)
    {z₁ z₂ c₁ c₂ : WithLp 2 (E₁ × E₂)}
    (hz₁ : z₁ ∈ prodSetLp X Y) (hz₂ : z₂ ∈ prodSetLp X Y)
    (hc₁ : c₁ ∈ normalCone (prodSetLp X Y) z₁) (hc₂ : c₂ ∈ normalCone (prodSetLp X Y) z₂) :
    μ * ‖z₁ - z₂‖ ^ 2 ≤
      ⟪(saddleGradOp gx gy z₁ + c₁) - (saddleGradOp gx gy z₂ + c₂), z₁ - z₂⟫_ℝ := by
  have h := hf.inner_saddleGradOp_add_normalCone_ge (by omega) hz₁ hz₂ hc₁ hc₂
  norm_num at h
  exact h

/-- **Norm lower bound at a saddle inclusion zero**: if `saddleGradOp gx gy zStar + cStar = 0`,
then for every `z ∈ X × Y` and `c ∈ N_{X×Y}(z)`,
`(2 * μ / (p * 2 ^ (p / 2 - 1))) * ‖z - zStar‖ ^ (p - 1) ≤ ‖saddleGradOp gx gy z + c‖`. -/
theorem IsUniformlyConvexConcaveOn.norm_saddleGradOp_add_normalCone_ge
    {X : Set E₁} {Y : Set E₂} {p : ℕ} (hp : 2 ≤ p) {μ : ℝ}
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hf : IsUniformlyConvexConcaveOn X Y p μ μ f gx gy)
    {z zStar c cStar : WithLp 2 (E₁ × E₂)}
    (hz : z ∈ prodSetLp X Y) (hzStar : zStar ∈ prodSetLp X Y)
    (hc : c ∈ normalCone (prodSetLp X Y) z) (hcStar : cStar ∈ normalCone (prodSetLp X Y) zStar)
    (hzero : saddleGradOp gx gy zStar + cStar = 0) :
    (2 * μ / ((p : ℝ) * (2 : ℝ) ^ ((p : ℝ) / 2 - 1))) * ‖z - zStar‖ ^ (p - 1) ≤
      ‖saddleGradOp gx gy z + c‖ := by
  by_cases hzz : z = zStar
  · subst hzz
    have hp1 : p - 1 ≠ 0 := by omega
    simp [zero_pow hp1]
  · have hnorm_pos : 0 < ‖z - zStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz)
    have hmon := hf.inner_saddleGradOp_add_normalCone_ge hp hz hzStar hc hcStar
    rw [hzero, sub_zero] at hmon
    have hcs : ⟪saddleGradOp gx gy z + c, z - zStar⟫_ℝ ≤
        ‖saddleGradOp gx gy z + c‖ * ‖z - zStar‖ :=
      real_inner_le_norm _ _
    have hcomb := hmon.trans hcs
    have hpow : ‖z - zStar‖ ^ p = ‖z - zStar‖ ^ (p - 1) * ‖z - zStar‖ := by
      have hp1 : p - 1 + 1 = p := by omega
      conv_lhs => rw [← hp1, pow_succ]
    rw [hpow, ← mul_assoc] at hcomb
    exact le_of_mul_le_mul_right hcomb hnorm_pos

end SaddleUniformMonotone

/-! ### Section 4: Benchmark and Sharpness Witnesses -/

section Witnesses

/-- **Quartic saddle benchmark and tightness witness**: `f(x, y) = x^4 / 4 - y^4 / 4` on `ℝ × ℝ`
is `4`-th order `(1/3, 1/3)`-uniformly-convex-uniformly-concave on `Set.univ × Set.univ`, and at
`z₁ = (1, 1)`, `z₂ = (-1, -1)`,
`⟪F z₁ - F z₂, z₁ - z₂⟫_ℝ = 8 < 32 / 3 = (2 * (1 / 3) / 4) * ‖z₁ - z₂‖ ^ 4`,
demonstrating that the dimensional factor `2 ^ (p / 2 - 1)` in
`IsUniformlyConvexConcaveOn.inner_saddleGradOp_add_normalCone_ge` cannot be omitted. -/
theorem isUniformlyConvexConcaveOn_quartic_saddle_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x ^ 4 / 4 - y ^ 4 / 4
    let gx : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 3
    let gy : ℝ → ℝ → ℝ := fun _ y ↦ -(y ^ 3)
    let z₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
    let z₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((-1 : ℝ), (-1 : ℝ))
    IsUniformlyConvexConcaveOn Set.univ Set.univ 4 (1 / 3) (1 / 3) f gx gy ∧
      ⟪saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂, z₁ - z₂⟫_ℝ = 8 ∧
      (8 : ℝ) < (2 * (1 / 3 : ℝ) / (4 : ℝ)) * ‖z₁ - z₂‖ ^ 4 := by
  dsimp only
  have hquartic : ∀ u v : ℝ,
      v ^ 4 / 4 + v ^ 3 * (u - v) + ((1 / 3 : ℝ) / (4 : ℝ)) * ‖u - v‖ ^ 4 ≤ u ^ 4 / 4 := by
    intro u v
    have hnorm : ‖u - v‖ ^ 4 = (u - v) ^ 4 := by
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hnorm]
    have hid : u ^ 4 / 4 - (v ^ 4 / 4 + v ^ 3 * (u - v) + ((1 / 3 : ℝ) / 4) * (u - v) ^ 4) =
        (u - v) ^ 2 * (3 * v + (u - v)) ^ 2 / 6 := by ring
    have hnn : 0 ≤ (u - v) ^ 2 * (3 * v + (u - v)) ^ 2 / 6 := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [isUniformlyConvexConcaveOn_iff]
    refine ⟨fun y _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [isUniformlyConvexGradOn_iff]
      refine ⟨by norm_num, fun u _ v _ ↦ ?_⟩
      simp only [RCLike.inner_apply, conj_trivial]
      linarith [hquartic u v]
    · rw [isUniformlyConcaveGradOn_iff]
      refine ⟨by norm_num, fun u _ v _ ↦ ?_⟩
      simp only [RCLike.inner_apply, conj_trivial]
      linarith [hquartic u v]
  · rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num
  · have hsq : ‖WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)) - WithLp.toLp 2 ((-1 : ℝ), (-1 : ℝ))‖ ^ 2 = 8 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs]
      norm_num
    have hpow4 :
        ‖WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)) - WithLp.toLp 2 ((-1 : ℝ), (-1 : ℝ))‖ ^ 4 = 64 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
      norm_num
    rw [hpow4]
    norm_num

/-- **Derivative-order sharpness witness**: on `ℝ`, the normalized cube `x ↦ ‖x‖ ^ 3 / 3` does
not have a Lipschitz `3`-rd iterated Fréchet derivative for any Lipschitz constant `L : ℝ`
(its third derivative jumps from `-2` to `2` across `0`), showing that the order `p - 1 = 2` in
`hasLipschitzIteratedFDeriv_norm_pow_div` is sharp. -/
theorem not_hasLipschitzIteratedFDeriv_norm_cube_div_three (L : ℝ) :
    ¬ HasLipschitzIteratedFDeriv (fun x : ℝ ↦ ‖x‖ ^ 3 / 3) 3 L := by
  intro hg
  let f : ℝ → ℝ := fun x ↦ ‖x‖ ^ 3 / 3
  have hpos : ∀ {t : ℝ}, 0 < t → iteratedDeriv 3 f t = 2 := fun {t} ht ↦ by
    have hev : f =ᶠ[𝓝 t] (fun x : ℝ ↦ (1 / 3 : ℝ) * x ^ 3) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      dsimp only [f]
      rw [Real.norm_of_nonneg hs.le]
      ring
    rw [hev.iteratedDeriv_eq 3, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
  have hneg : ∀ {t : ℝ}, t < 0 → iteratedDeriv 3 f t = -2 := fun {t} ht ↦ by
    have hev : f =ᶠ[𝓝 t] (fun x : ℝ ↦ (-1 / 3 : ℝ) * x ^ 3) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_neg hs]
      ring
    rw [hev.iteratedDeriv_eq 3, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
  let ε : ℝ := 1 / (L + 1)
  have hL_nn : 0 ≤ L := hg.nonneg
  have hε_pos : 0 < ε := by positivity
  have hbound : ‖iteratedFDeriv ℝ 3 f ε - iteratedFDeriv ℝ 3 f (-ε)‖ ≤ L * ‖ε - (-ε)‖ :=
    hg.norm_sub_le ε (-ε)
  let D : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℝ) ℝ :=
    iteratedFDeriv ℝ 3 f ε - iteratedFDeriv ℝ 3 f (-ε)
  have heval : ‖D (fun _ : Fin 3 ↦ (1 : ℝ))‖ ≤ ‖D‖ := by
    simpa using D.le_opNorm (fun _ : Fin 3 ↦ (1 : ℝ))
  have hval : D (fun _ : Fin 3 ↦ (1 : ℝ)) = 4 := by
    dsimp only [D]
    simp only [sub_apply, ← iteratedDeriv_eq_iteratedFDeriv]
    rw [hpos hε_pos, hneg (neg_lt_zero.mpr hε_pos)]
    norm_num
  have hdist : ‖ε - (-ε)‖ = 2 * ε := by
    rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]
  rw [hval] at heval
  rw [hdist] at hbound
  have h4le : (4 : ℝ) ≤ L * (2 * ε) := by
    have hnorm4 : ‖(4 : ℝ)‖ = 4 := by norm_num
    rw [hnorm4] at heval
    exact heval.trans hbound
  have hlt : L * (2 * ε) < 2 := by
    dsimp only [ε]
    have hden : 0 < L + 1 := by linarith
    rw [show L * (2 * (1 / (L + 1))) = 2 * L / (L + 1) by ring, div_lt_iff₀ hden]
    linarith
  linarith

/-- Specialization of derivative-order sharpness: `x ↦ ‖x‖ ^ 3 / 3` on `ℝ` does not have a
`2`-Lipschitz `3`-rd iterated Fréchet derivative. -/
theorem not_hasLipschitzIteratedFDeriv_norm_cube_div_three_two :
    ¬ HasLipschitzIteratedFDeriv (fun x : ℝ ↦ ‖x‖ ^ 3 / 3) 3 2 :=
  not_hasLipschitzIteratedFDeriv_norm_cube_div_three 2

end Witnesses

end Optimization
