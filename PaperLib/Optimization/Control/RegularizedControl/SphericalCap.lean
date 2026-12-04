module

public import PaperLib.Optimization.Control.RegularizedControl.Smoothing
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closed-Form Linear Minimization over Spherical Caps

Domain-independent coordinate-free theory for minimizing a linear functional `α ↦ ⟪p, α⟫` over
a closed spherical cap
`sphericalCap e δMax = {α : E | ‖α‖ = 1 ∧ Real.cos δMax ≤ ⟪e, α⟫}`
in an arbitrary real inner product space `E`, where `‖e‖ = 1` and `δMax ∈ (0, π)`:

1. **Orthogonal decomposition and cap definition**: `PaperLib.Optimization.capParallel`,
   `PaperLib.Optimization.capPerp`, and `PaperLib.Optimization.sphericalCap`, together with
   Pythagorean norm decomposition `‖p‖ ^ 2 = capParallel e p ^ 2 + ‖capPerp e p‖ ^ 2` and
   monotonicity of caps.
2. **Closed-form switch, multiplier, and minimizer**:
   `PaperLib.Optimization.sphericalCapSwitch`, `PaperLib.Optimization.sphericalCapMultiplier`,
   `PaperLib.Optimization.sphericalCapMinimizerVec`, and
   `PaperLib.Optimization.sphericalCapMinimizer`, together with positive-scaling homogeneity.
3. **Geometric switching equivalence**: exact equivalence
   `sphericalCapSwitch e δMax p ≤ 0 ↔ -(‖p‖⁻¹ • p) ∈ sphericalCap e δMax` across all three
   angular regimes `δMax < π / 2`, `δMax = π / 2`, and `δMax > π / 2`.
4. **Nondegeneracy, feasibility, global optimality, and uniqueness**: necessary and sufficient
   nondegeneracy `sphericalCapMinimizerVec e δMax p ≠ 0 ↔ capPerp e p ≠ 0 ∨ capParallel e p < 0`,
   cap membership, active-boundary equation `⟪e, α*⟫ = Real.cos δMax` when `0 ≤ S` and
   `capPerp e p ≠ 0`, exact dual-gap identity
   `⟪p, α⟫ - ⟪p, α*⟫ = ‖w‖ * (1 - ⟪α*, α⟫) + μ* * (⟪e, α⟫ - ⟪e, α*⟫)`, strict global
   optimality and uniqueness, and characterization of degenerate-ray rim minimizers.
5. **KKT equivalence and scaling invariance**: primal-dual KKT stationarity and complementarity
   for minimizing `T * ⟪p, α⟫` (`T > 0`) on `sphericalCap e δMax`, showing independence of `T`.
6. **Smooth $L^2$-regularized continuation**: `PaperLib.Optimization.regSphericalCapMultiplier`,
   `PaperLib.Optimization.regSphericalCapMinimizerVec`, and
   `PaperLib.Optimization.regSphericalCapMinimizer` built from `PaperLib.Optimization.l2PosPart`,
   with convergence to the nonsmooth multiplier and minimizer as `ρ → 0`.

## Main definitions

* `PaperLib.Optimization.capParallel`: parallel component `⟪e, p⟫` of `p` along axis `e`.
* `PaperLib.Optimization.capPerp`: orthogonal component `p - capParallel e p • e`.
* `PaperLib.Optimization.sphericalCap`: closed spherical cap
  `{α : E | ‖α‖ = 1 ∧ Real.cos δMax ≤ ⟪e, α⟫}`.
* `PaperLib.Optimization.sphericalCapSwitch`: switching function
  `capParallel e p + Real.cot δMax * ‖capPerp e p‖`.
* `PaperLib.Optimization.sphericalCapMultiplier`: Lagrange multiplier `max 0 (S_δ(p))`.
* `PaperLib.Optimization.sphericalCapMinimizerVec`: unnormalized minimizer vector
  `-(p - μ*(p) • e)`.
* `PaperLib.Optimization.sphericalCapMinimizer`: unit spherical-cap minimizer `‖w(p)‖⁻¹ • w(p)`.
* `PaperLib.Optimization.regSphericalCapMultiplier`: $L^2$-smoothed multiplier
  `l2PosPart ρ (S_δ(p))`.
* `PaperLib.Optimization.regSphericalCapMinimizerVec`: $L^2$-smoothed minimizer vector.
* `PaperLib.Optimization.regSphericalCapMinimizer`: $L^2$-smoothed normalized direction.

## Main results

* Orthogonal decomposition and cap properties: `PaperLib.Optimization.inner_capPerp_left`,
  `PaperLib.Optimization.norm_sq_eq_capParallel_sq_add_norm_sq_capPerp`,
  `PaperLib.Optimization.self_mem_sphericalCap`, `PaperLib.Optimization.sphericalCap_mono`.
* Switching and feasibility: `PaperLib.Optimization.sphericalCapSwitch_le_zero_iff`,
  `PaperLib.Optimization.sphericalCapMinimizerVec_ne_zero_iff`,
  `PaperLib.Optimization.norm_sphericalCapMinimizer_eq_one`,
  `PaperLib.Optimization.inner_sphericalCapMinimizer_eq_cos`,
  `PaperLib.Optimization.sphericalCapMinimizer_mem`,
  `PaperLib.Optimization.sphericalCapMinimizer_eq_neg_inv_smul_of_nonpos`.
* Global optimality and uniqueness: `PaperLib.Optimization.inner_sub_inner_sphericalCapMinimizer`,
  `PaperLib.Optimization.isMinOn_sphericalCapMinimizer`,
  `PaperLib.Optimization.inner_sphericalCapMinimizer_lt_of_ne`,
  `PaperLib.Optimization.eq_sphericalCapMinimizer_of_isMinOn`,
  `PaperLib.Optimization.isMinOn_sphericalCap_degenerate_rim`.
* KKT and scaling invariance: `PaperLib.Optimization.sphericalCapMinimizer_kkt_stationarity`,
  `PaperLib.Optimization.sphericalCapMinimizer_kkt_complementarity`,
  `PaperLib.Optimization.isMinOn_smul_sphericalCap`,
  `PaperLib.Optimization.sphericalCapMinimizer_smul`.
* Regularized convergence: `PaperLib.Optimization.tendsto_regSphericalCapMultiplier`,
  `PaperLib.Optimization.tendsto_regSphericalCapMinimizerVec`,
  `PaperLib.Optimization.tendsto_regSphericalCapMinimizer`.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  doi:10.1017/cbo9780511804441.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer Series in Operations Research and
  Financial Engineering, Springer (2006), doi:10.1007/978-0-387-40065-5.
* Y. Nesterov, *Smooth minimization of non-smooth functions*, Math. Program. (2005),
  doi:10.1007/s10107-004-0552-5.
* O. L. Mangasarian and S. Fromovitz, *The Fritz John necessary optimality conditions in the
  presence of equality and inequality constraints*, J. Math. Anal. Appl. (1967),
  doi:10.1016/0022-247x(67)90163-1.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

section Decomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parallel component `⟪e, p⟫` of `p` along the cap axis `e`. -/
noncomputable def capParallel (e p : E) : ℝ := inner ℝ e p

/-- Definitional unfolding of `PaperLib.Optimization.capParallel`. -/
theorem capParallel_def (e p : E) : capParallel e p = inner ℝ e p := by rfl

/-- Evaluation of `PaperLib.Optimization.capParallel` at `p = 0`. -/
@[simp, grind =]
theorem capParallel_zero_right (e : E) : capParallel e 0 = 0 := by simp [capParallel_def]

/-- Negation property of `PaperLib.Optimization.capParallel` in the second argument. -/
@[simp, grind =]
theorem capParallel_neg_right (e p : E) : capParallel e (-p) = -capParallel e p := by
  simp [capParallel_def]

/-- Additivity of `PaperLib.Optimization.capParallel` in the second argument. -/
theorem capParallel_add_right (e p q : E) :
    capParallel e (p + q) = capParallel e p + capParallel e q := by
  simp [capParallel_def, inner_add_right]

/-- Scaling homogeneity of `PaperLib.Optimization.capParallel` in the second argument. -/
theorem capParallel_smul_right (e : E) (c : ℝ) (p : E) :
    capParallel e (c • p) = c * capParallel e p := by
  simp [capParallel_def, inner_smul_right]

/-- Parallel component of a unit axis `e` along itself equals `1`. -/
theorem capParallel_self {e : E} (he : ‖e‖ = 1) : capParallel e e = 1 := by
  rw [capParallel_def, real_inner_self_eq_norm_sq, he, one_pow]

/-- Orthogonal component `p - capParallel e p • e` of `p` relative to the cap axis `e`. -/
noncomputable def capPerp (e p : E) : E := p - capParallel e p • e

/-- Definitional unfolding of `PaperLib.Optimization.capPerp`. -/
theorem capPerp_def (e p : E) : capPerp e p = p - capParallel e p • e := by rfl

/-- Evaluation of `PaperLib.Optimization.capPerp` at `p = 0`. -/
@[simp, grind =]
theorem capPerp_zero_right (e : E) : capPerp e 0 = 0 := by simp [capPerp_def]

/-- Negation property of `PaperLib.Optimization.capPerp` in the second argument. -/
@[simp, grind =]
theorem capPerp_neg_right (e p : E) : capPerp e (-p) = -capPerp e p := by
  simp [capPerp_def, sub_eq_add_neg]; module

/-- Additivity of `PaperLib.Optimization.capPerp` in the second argument. -/
theorem capPerp_add_right (e p q : E) : capPerp e (p + q) = capPerp e p + capPerp e q := by
  simp only [capPerp_def, capParallel_add_right, add_smul]; module

/-- Scaling homogeneity of `PaperLib.Optimization.capPerp` in the second argument. -/
theorem capPerp_smul_right (e : E) (c : ℝ) (p : E) : capPerp e (c • p) = c • capPerp e p := by
  simp only [capPerp_def, capParallel_smul_right, mul_smul, smul_sub]

/-- Orthogonal component of a unit axis `e` relative to itself vanishes. -/
theorem capPerp_self {e : E} (he : ‖e‖ = 1) : capPerp e e = 0 := by
  simp [capPerp_def, capParallel_self he]

/-- Reconstruction `capPerp e p + capParallel e p • e = p`. -/
theorem capPerp_add_capParallel_smul (e p : E) : capPerp e p + capParallel e p • e = p := by
  simp [capPerp_def]

/-- Orthogonality of `capPerp e p` on the right to a unit vector `e`. -/
theorem inner_capPerp_left {e : E} (he : ‖e‖ = 1) (p : E) : inner ℝ e (capPerp e p) = 0 := by
  rw [capPerp_def, capParallel_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one, sub_self]

/-- Orthogonality of `capPerp e p` on the left to a unit vector `e`. -/
theorem inner_capPerp_right {e : E} (he : ‖e‖ = 1) (p : E) : inner ℝ (capPerp e p) e = 0 := by
  rw [real_inner_comm, inner_capPerp_left he p]

/-- Pythagorean norm identity `‖p‖ ^ 2 = capParallel e p ^ 2 + ‖capPerp e p‖ ^ 2` for unit `e`. -/
theorem norm_sq_eq_capParallel_sq_add_norm_sq_capPerp {e : E} (he : ‖e‖ = 1) (p : E) :
    ‖p‖ ^ 2 = capParallel e p ^ 2 + ‖capPerp e p‖ ^ 2 := by
  have hp : p = capPerp e p + capParallel e p • e := (capPerp_add_capParallel_smul e p).symm
  conv_lhs => rw [hp]
  rw [norm_add_sq_real, inner_smul_right, inner_capPerp_right he p, mul_zero, mul_zero, add_zero,
    norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, add_comm]

/-- Characterization `capPerp e p = 0 ↔ p = capParallel e p • e`. -/
theorem capPerp_eq_zero_iff (e p : E) : capPerp e p = 0 ↔ p = capParallel e p • e := by
  rw [capPerp_def, sub_eq_zero]

/-- Nondegeneracy `capPerp e p ≠ 0 ∨ capParallel e p < 0` implies `p ≠ 0`. -/
theorem ne_zero_of_capPerp_ne_zero_or_capParallel_lt_zero {e p : E}
    (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) : p ≠ 0 := by
  rintro rfl
  rcases hp with h | h
  · exact h (capPerp_zero_right e)
  · simp at h

/-- Closed spherical cap `{α : E | ‖α‖ = 1 ∧ Real.cos δMax ≤ inner ℝ e α}` about axis `e` of
half-angle `δMax`. -/
def sphericalCap (e : E) (δMax : ℝ) : Set E :=
  {α : E | ‖α‖ = 1 ∧ Real.cos δMax ≤ inner ℝ e α}

/-- Definitional unfolding of `PaperLib.Optimization.sphericalCap`. -/
theorem sphericalCap_def (e : E) (δMax : ℝ) :
    sphericalCap e δMax = {α : E | ‖α‖ = 1 ∧ Real.cos δMax ≤ inner ℝ e α} := by rfl

/-- Membership characterization for `PaperLib.Optimization.sphericalCap`. -/
@[grind =]
theorem mem_sphericalCap_iff {e α : E} {δMax : ℝ} :
    α ∈ sphericalCap e δMax ↔ ‖α‖ = 1 ∧ Real.cos δMax ≤ inner ℝ e α := by rfl

/-- A unit axis `e` always lies in `sphericalCap e δMax`. -/
theorem self_mem_sphericalCap {e : E} (he : ‖e‖ = 1) (δMax : ℝ) : e ∈ sphericalCap e δMax :=
  ⟨he, by rw [real_inner_self_eq_norm_sq, he, one_pow]; exact Real.cos_le_one δMax⟩

/-- Monotonicity of `sphericalCap e` in the half-angle `δMax ∈ [0, π]`. -/
@[gcongr]
theorem sphericalCap_mono (e : E) {δ₁ δ₂ : ℝ} (h₁ : δ₁ ∈ Icc 0 Real.pi)
    (h₂ : δ₂ ∈ Icc 0 Real.pi) (h₁₂ : δ₁ ≤ δ₂) : sphericalCap e δ₁ ⊆ sphericalCap e δ₂ :=
  fun _ hα ↦ ⟨hα.1, (Real.strictAntiOn_cos.antitoneOn h₁ h₂ h₁₂).trans hα.2⟩

end Decomposition

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cap-activation switching function `S_δ(p) = capParallel e p + Real.cot δMax * ‖capPerp e p‖`. -/
noncomputable def sphericalCapSwitch (e : E) (δMax : ℝ) (p : E) : ℝ :=
  capParallel e p + Real.cot δMax * ‖capPerp e p‖

/-- Definitional unfolding of `PaperLib.Optimization.sphericalCapSwitch`. -/
theorem sphericalCapSwitch_def (e : E) (δMax : ℝ) (p : E) :
    sphericalCapSwitch e δMax p = capParallel e p + Real.cot δMax * ‖capPerp e p‖ := by rfl

/-- Positive scaling homogeneity of `PaperLib.Optimization.sphericalCapSwitch`. -/
theorem sphericalCapSwitch_smul (e : E) (δMax : ℝ) {c : ℝ} (hc : 0 ≤ c) (p : E) :
    sphericalCapSwitch e δMax (c • p) = c * sphericalCapSwitch e δMax p := by
  rw [sphericalCapSwitch_def, sphericalCapSwitch_def, capParallel_smul_right, capPerp_smul_right,
    norm_smul, Real.norm_of_nonneg hc]
  ring

/-- Evaluation of `PaperLib.Optimization.sphericalCapSwitch` on the axis `capPerp e p = 0`. -/
theorem sphericalCapSwitch_of_capPerp_eq_zero {e p : E} (δMax : ℝ) (h : capPerp e p = 0) :
    sphericalCapSwitch e δMax p = capParallel e p := by
  simp [sphericalCapSwitch_def, h]

/-- Evaluation of `PaperLib.Optimization.sphericalCapSwitch` at half-angle `π / 2`. -/
@[simp, grind =]
theorem sphericalCapSwitch_pi_div_two (e : E) (p : E) :
    sphericalCapSwitch e (Real.pi / 2) p = capParallel e p := by
  simp [sphericalCapSwitch_def, Real.cot_eq_cos_div_sin]

/-- Normalized spherical-cap Lagrange multiplier `μ*(p) = max 0 (sphericalCapSwitch e δMax p)`. -/
noncomputable def sphericalCapMultiplier (e : E) (δMax : ℝ) (p : E) : ℝ :=
  max 0 (sphericalCapSwitch e δMax p)

/-- Definitional unfolding of `PaperLib.Optimization.sphericalCapMultiplier`. -/
theorem sphericalCapMultiplier_def (e : E) (δMax : ℝ) (p : E) :
    sphericalCapMultiplier e δMax p = max 0 (sphericalCapSwitch e δMax p) := by rfl

/-- Nonnegativity of `PaperLib.Optimization.sphericalCapMultiplier`. -/
theorem sphericalCapMultiplier_nonneg (e : E) (δMax : ℝ) (p : E) :
    0 ≤ sphericalCapMultiplier e δMax p := le_max_left _ _

/-- Inactive branch of `PaperLib.Optimization.sphericalCapMultiplier` when
`sphericalCapSwitch ≤ 0`. -/
theorem sphericalCapMultiplier_eq_zero_of_nonpos {e : E} {δMax : ℝ} {p : E}
    (h : sphericalCapSwitch e δMax p ≤ 0) : sphericalCapMultiplier e δMax p = 0 :=
  max_eq_left h

/-- Active branch of `PaperLib.Optimization.sphericalCapMultiplier` when
`0 ≤ sphericalCapSwitch`. -/
theorem sphericalCapMultiplier_eq_switch_of_nonneg {e : E} {δMax : ℝ} {p : E}
    (h : 0 ≤ sphericalCapSwitch e δMax p) :
    sphericalCapMultiplier e δMax p = sphericalCapSwitch e δMax p :=
  max_eq_right h

/-- Nonnegative scaling homogeneity of `PaperLib.Optimization.sphericalCapMultiplier`. -/
theorem sphericalCapMultiplier_smul (e : E) (δMax : ℝ) {c : ℝ} (hc : 0 ≤ c) (p : E) :
    sphericalCapMultiplier e δMax (c • p) = c * sphericalCapMultiplier e δMax p := by
  rw [sphericalCapMultiplier_def, sphericalCapMultiplier_def, sphericalCapSwitch_smul e δMax hc p,
    mul_max_of_nonneg _ _ hc, mul_zero]

/-- Closed-form unnormalized minimizer vector `w(p) = -(p - sphericalCapMultiplier e δMax p • e)`.
-/
noncomputable def sphericalCapMinimizerVec (e : E) (δMax : ℝ) (p : E) : E :=
  -(p - sphericalCapMultiplier e δMax p • e)

/-- Definitional unfolding of `PaperLib.Optimization.sphericalCapMinimizerVec`. -/
theorem sphericalCapMinimizerVec_def (e : E) (δMax : ℝ) (p : E) :
    sphericalCapMinimizerVec e δMax p = -(p - sphericalCapMultiplier e δMax p • e) := by rfl

/-- Nonnegative scaling homogeneity of `PaperLib.Optimization.sphericalCapMinimizerVec`. -/
theorem sphericalCapMinimizerVec_smul (e : E) (δMax : ℝ) {c : ℝ} (hc : 0 ≤ c) (p : E) :
    sphericalCapMinimizerVec e δMax (c • p) = c • sphericalCapMinimizerVec e δMax p := by
  rw [sphericalCapMinimizerVec_def, sphericalCapMinimizerVec_def,
    sphericalCapMultiplier_smul e δMax hc p, mul_smul, ← smul_sub, smul_neg]

/-- Closed-form spherical-cap unit minimizer `α*(p) = ‖w(p)‖⁻¹ • w(p)`. -/
noncomputable def sphericalCapMinimizer (e : E) (δMax : ℝ) (p : E) : E :=
  (‖sphericalCapMinimizerVec e δMax p‖)⁻¹ • sphericalCapMinimizerVec e δMax p

/-- Definitional unfolding of `PaperLib.Optimization.sphericalCapMinimizer`. -/
theorem sphericalCapMinimizer_def (e : E) (δMax : ℝ) (p : E) :
    sphericalCapMinimizer e δMax p =
      (‖sphericalCapMinimizerVec e δMax p‖)⁻¹ • sphericalCapMinimizerVec e δMax p := by rfl

/-- Positive scaling invariance of `PaperLib.Optimization.sphericalCapMinimizer`. -/
theorem sphericalCapMinimizer_smul (e : E) (δMax : ℝ) {c : ℝ} (hc : 0 < c) (p : E) :
    sphericalCapMinimizer e δMax (c • p) = sphericalCapMinimizer e δMax p := by
  rw [sphericalCapMinimizer_def, sphericalCapMinimizer_def,
    sphericalCapMinimizerVec_smul e δMax hc.le p, norm_smul, Real.norm_of_nonneg hc.le, mul_inv,
    smul_smul, mul_assoc, mul_comm ‖sphericalCapMinimizerVec e δMax p‖⁻¹ c, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- $L^2$-smoothed spherical-cap multiplier `ψ_ρ(sphericalCapSwitch e δMax p)`. -/
noncomputable def regSphericalCapMultiplier (e : E) (δMax ρ : ℝ) (p : E) : ℝ :=
  l2PosPart ρ (sphericalCapSwitch e δMax p)

/-- Definitional unfolding of `PaperLib.Optimization.regSphericalCapMultiplier`. -/
theorem regSphericalCapMultiplier_def (e : E) (δMax ρ : ℝ) (p : E) :
    regSphericalCapMultiplier e δMax ρ p = l2PosPart ρ (sphericalCapSwitch e δMax p) := by rfl

/-- At `ρ = 0`, `PaperLib.Optimization.regSphericalCapMultiplier` recovers
`sphericalCapMultiplier`. -/
@[simp, grind =]
theorem regSphericalCapMultiplier_zero_left (e : E) (δMax : ℝ) (p : E) :
    regSphericalCapMultiplier e δMax 0 p = sphericalCapMultiplier e δMax p := by
  rw [regSphericalCapMultiplier_def, l2PosPart_zero_left, sphericalCapMultiplier_def]

/-- Evenness of `PaperLib.Optimization.regSphericalCapMultiplier` in `ρ`. -/
@[simp, grind =]
theorem regSphericalCapMultiplier_neg_left (e : E) (δMax ρ : ℝ) (p : E) :
    regSphericalCapMultiplier e δMax (-ρ) p = regSphericalCapMultiplier e δMax ρ p := by
  rw [regSphericalCapMultiplier_def, l2PosPart_neg_left, regSphericalCapMultiplier_def]

/-- $L^2$-smoothed unnormalized minimizer vector `-(p - regSphericalCapMultiplier e δMax ρ p • e)`.
-/
noncomputable def regSphericalCapMinimizerVec (e : E) (δMax ρ : ℝ) (p : E) : E :=
  -(p - regSphericalCapMultiplier e δMax ρ p • e)

/-- Definitional unfolding of `PaperLib.Optimization.regSphericalCapMinimizerVec`. -/
theorem regSphericalCapMinimizerVec_def (e : E) (δMax ρ : ℝ) (p : E) :
    regSphericalCapMinimizerVec e δMax ρ p =
      -(p - regSphericalCapMultiplier e δMax ρ p • e) := by rfl

/-- At `ρ = 0`, `PaperLib.Optimization.regSphericalCapMinimizerVec` recovers
`sphericalCapMinimizerVec`. -/
@[simp, grind =]
theorem regSphericalCapMinimizerVec_zero_left (e : E) (δMax : ℝ) (p : E) :
    regSphericalCapMinimizerVec e δMax 0 p = sphericalCapMinimizerVec e δMax p := by
  rw [regSphericalCapMinimizerVec_def, regSphericalCapMultiplier_zero_left,
    sphericalCapMinimizerVec_def]

/-- $L^2$-smoothed normalized spherical-cap direction. -/
noncomputable def regSphericalCapMinimizer (e : E) (δMax ρ : ℝ) (p : E) : E :=
  (‖regSphericalCapMinimizerVec e δMax ρ p‖)⁻¹ • regSphericalCapMinimizerVec e δMax ρ p

/-- Definitional unfolding of `PaperLib.Optimization.regSphericalCapMinimizer`. -/
theorem regSphericalCapMinimizer_def (e : E) (δMax ρ : ℝ) (p : E) :
    regSphericalCapMinimizer e δMax ρ p =
      (‖regSphericalCapMinimizerVec e δMax ρ p‖)⁻¹ • regSphericalCapMinimizerVec e δMax ρ p := by
  rfl

/-- At `ρ = 0`, `PaperLib.Optimization.regSphericalCapMinimizer` recovers
`sphericalCapMinimizer`. -/
@[simp, grind =]
theorem regSphericalCapMinimizer_zero_left (e : E) (δMax : ℝ) (p : E) :
    regSphericalCapMinimizer e δMax 0 p = sphericalCapMinimizer e δMax p := by
  rw [regSphericalCapMinimizer_def, regSphericalCapMinimizerVec_zero_left,
    sphericalCapMinimizer_def]

end Definitions

section Switching

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mul_le_neg_mul_iff_cos_mul_le_neg {a b r c s : ℝ}
    (hb : 0 ≤ b) (hr : 0 < r) (hrsq : r ^ 2 = a ^ 2 + b ^ 2)
    (hs : 0 < s) (hcs : s ^ 2 + c ^ 2 = 1) :
    c * b ≤ -(s * a) ↔ c * r ≤ -a := by
  have hlag : (-(s * a)) ^ 2 - (c * b) ^ 2 = (-a) ^ 2 - (c * r) ^ 2 := by
    have hcs' : s ^ 2 = 1 - c ^ 2 := by linarith
    calc
      (-(s * a)) ^ 2 - (c * b) ^ 2 = (1 - c ^ 2) * a ^ 2 - c ^ 2 * b ^ 2 := by
        rw [← hcs']; ring
      _ = a ^ 2 - c ^ 2 * (a ^ 2 + b ^ 2) := by ring
      _ = (-a) ^ 2 - (c * r) ^ 2 := by rw [← hrsq]; ring
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · set d : ℝ := -c
    have hd : 0 < d := neg_pos.mpr hc
    have hc_eq : c = -d := (neg_neg c).symm
    rw [hc_eq]
    simp only [neg_mul, neg_le_neg_iff]
    rcases le_or_gt a 0 with ha | ha
    · constructor <;> intro _
      · exact le_trans ha (mul_nonneg hd.le hr.le)
      · exact le_trans (by nlinarith) (mul_nonneg hd.le hb)
    · have hsq : (d * b) ^ 2 - (s * a) ^ 2 = (d * r) ^ 2 - a ^ 2 := by
        have : (-(s * a)) ^ 2 - ((-d) * b) ^ 2 = (-a) ^ 2 - ((-d) * r) ^ 2 := by
          rw [← hc_eq]; exact hlag
        linarith
      constructor <;> intro h
      · have hsq_le : a ^ 2 ≤ (d * r) ^ 2 := by
          have : (s * a) ^ 2 ≤ (d * b) ^ 2 :=
            sq_le_sq₀ (mul_pos hs ha).le (mul_nonneg hd.le hb) |>.mpr h
          linarith [hsq]
        exact (sq_le_sq₀ ha.le (mul_pos hd hr).le).mp hsq_le
      · have hsq_le : (s * a) ^ 2 ≤ (d * b) ^ 2 := by
          have : a ^ 2 ≤ (d * r) ^ 2 := sq_le_sq₀ ha.le (mul_pos hd hr).le |>.mpr h
          linarith [hsq]
        exact (sq_le_sq₀ (mul_pos hs ha).le (mul_nonneg hd.le hb)).mp hsq_le
  · simp only [zero_mul]
    constructor <;> intro h <;> nlinarith
  · constructor <;> intro h
    · have hcb : 0 ≤ c * b := mul_nonneg hc.le hb
      have hsa : 0 ≤ -(s * a) := hcb.trans h
      have ha_nonpos : a ≤ 0 := by nlinarith
      have hsq_le : (c * r) ^ 2 ≤ (-a) ^ 2 := by
        have : (c * b) ^ 2 ≤ (-(s * a)) ^ 2 := sq_le_sq₀ hcb hsa |>.mpr h
        linarith
      exact (sq_le_sq₀ (mul_pos hc hr).le (neg_nonneg.mpr ha_nonpos)).mp hsq_le
    · have hcr : 0 ≤ c * r := mul_nonneg hc.le hr.le
      have ha_neg : 0 ≤ -a := hcr.trans h
      have hsa : 0 ≤ -(s * a) := by nlinarith
      have hsq_le : (c * b) ^ 2 ≤ (-(s * a)) ^ 2 := by
        have : (c * r) ^ 2 ≤ (-a) ^ 2 := sq_le_sq₀ hcr ha_neg |>.mpr h
        linarith
      exact (sq_le_sq₀ (mul_nonneg hc.le hb) hsa).mp hsq_le

/-- Geometric switching equivalence: for nonzero `p`, unit axis `e`, and `δMax ∈ (0, π)`,
`sphericalCapSwitch e δMax p ≤ 0` holds if and only if the unconstrained unit minimizer
`-(‖p‖⁻¹ • p)` already belongs to `sphericalCap e δMax`. Covers `δMax < π / 2`, `δMax = π / 2`,
and `δMax > π / 2`. -/
theorem sphericalCapSwitch_le_zero_iff {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi) {p : E} (hp : p ≠ 0) :
    sphericalCapSwitch e δMax p ≤ 0 ↔ -(‖p‖⁻¹ • p) ∈ sphericalCap e δMax := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hs_pos : 0 < Real.sin δMax := Real.sin_pos_of_mem_Ioo hδ
  have hnorm_unit : ‖-(‖p‖⁻¹ • p)‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
      inv_mul_cancel₀ hp_pos.ne']
  have hinner : inner ℝ e (-(‖p‖⁻¹ • p)) = -capParallel e p / ‖p‖ := by
    rw [inner_neg_right, inner_smul_right, ← capParallel_def]; ring
  rw [mem_sphericalCap_iff, hinner]
  have hmem_iff : (‖-(‖p‖⁻¹ • p)‖ = 1 ∧ Real.cos δMax ≤ -capParallel e p / ‖p‖) ↔
      Real.cos δMax * ‖p‖ ≤ -capParallel e p := by
    simp only [hnorm_unit, true_and, le_div_iff₀ hp_pos]
  rw [hmem_iff]
  have hsw_iff : sphericalCapSwitch e δMax p ≤ 0 ↔
      Real.cos δMax * ‖capPerp e p‖ ≤ -(Real.sin δMax * capParallel e p) := by
    rw [sphericalCapSwitch_def, Real.cot_eq_cos_div_sin, ← mul_le_mul_iff_right₀ hs_pos, mul_zero]
    have hmul : Real.sin δMax * (capParallel e p + Real.cos δMax / Real.sin δMax * ‖capPerp e p‖) =
        Real.sin δMax * capParallel e p + Real.cos δMax * ‖capPerp e p‖ := by
      field_simp [hs_pos.ne']
    rw [hmul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsw_iff]
  exact mul_le_neg_mul_iff_cos_mul_le_neg (norm_nonneg _) hp_pos
    (norm_sq_eq_capParallel_sq_add_norm_sq_capPerp he p) hs_pos (Real.sin_sq_add_cos_sq δMax)

end Switching

section FeasibilityAndOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_neg_sub_smul {e : E} (he : ‖e‖ = 1) (μ : ℝ) (p : E) :
    ‖-(p - μ • e)‖ ^ 2 = ‖capPerp e p‖ ^ 2 + (capParallel e p - μ) ^ 2 := by
  have hdecomp : p - μ • e = capPerp e p + (capParallel e p - μ) • e := by
    rw [capPerp_def, sub_smul]; module
  rw [norm_neg, hdecomp, norm_add_sq_real, inner_smul_right, inner_capPerp_right he p, mul_zero,
    mul_zero, add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

private lemma inner_neg_sub_smul {e : E} (he : ‖e‖ = 1) (μ : ℝ) (p : E) :
    inner ℝ e (-(p - μ • e)) = μ - capParallel e p := by
  rw [inner_neg_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he,
    one_pow, mul_one, ← capParallel_def, neg_sub]

/-- Nondegeneracy equivalence: `sphericalCapMinimizerVec e δMax p ≠ 0` if and only if `p` does not
lie on the degenerate positive axis ray (`capPerp e p ≠ 0 ∨ capParallel e p < 0`). -/
theorem sphericalCapMinimizerVec_ne_zero_iff {e : E} (he : ‖e‖ = 1) (δMax : ℝ) (p : E) :
    sphericalCapMinimizerVec e δMax p ≠ 0 ↔ capPerp e p ≠ 0 ∨ capParallel e p < 0 := by
  rw [ne_eq, ← norm_eq_zero, ← sq_eq_zero_iff, sphericalCapMinimizerVec_def,
    norm_sq_neg_sub_smul he]
  have hsum : ‖capPerp e p‖ ^ 2 + (capParallel e p - sphericalCapMultiplier e δMax p) ^ 2 = 0 ↔
      capPerp e p = 0 ∧ capParallel e p = sphericalCapMultiplier e δMax p := by
    constructor
    · intro h
      have h1 : ‖capPerp e p‖ ^ 2 ≤ 0 := by
        linarith [sq_nonneg (capParallel e p - sphericalCapMultiplier e δMax p)]
      have h2 : (capParallel e p - sphericalCapMultiplier e δMax p) ^ 2 ≤ 0 := by
        linarith [sq_nonneg ‖capPerp e p‖]
      have hperp0 : capPerp e p = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))
      have hpar0 : capParallel e p = sphericalCapMultiplier e δMax p :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))
      exact ⟨hperp0, hpar0⟩
    · rintro ⟨hperp0, hpar0⟩
      simp [hperp0, hpar0]
  rw [hsum]
  constructor
  · intro hne
    by_contra hcon
    rw [not_or, not_ne_iff, not_lt] at hcon
    apply hne
    refine ⟨hcon.1, ?_⟩
    rw [sphericalCapMultiplier_def, sphericalCapSwitch_of_capPerp_eq_zero δMax hcon.1,
      max_eq_right hcon.2]
  · rintro (hperp | hpar) ⟨hperp0, hpar0⟩
    · exact hperp hperp0
    · rw [sphericalCapMultiplier_def, sphericalCapSwitch_of_capPerp_eq_zero δMax hperp0,
        max_eq_left hpar.le] at hpar0
      linarith

/-- Positive norm of `sphericalCapMinimizerVec e δMax p` under nondegeneracy. -/
theorem norm_sphericalCapMinimizerVec_pos {e : E} (he : ‖e‖ = 1) (δMax : ℝ) {p : E}
    (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) :
    0 < ‖sphericalCapMinimizerVec e δMax p‖ :=
  norm_pos_iff.mpr ((sphericalCapMinimizerVec_ne_zero_iff he δMax p).mpr hp)

/-- Unit norm of `sphericalCapMinimizer e δMax p` under nondegeneracy. -/
theorem norm_sphericalCapMinimizer_eq_one {e : E} (he : ‖e‖ = 1) (δMax : ℝ) {p : E}
    (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) :
    ‖sphericalCapMinimizer e δMax p‖ = 1 := by
  have hw : 0 < ‖sphericalCapMinimizerVec e δMax p‖ := norm_sphericalCapMinimizerVec_pos he δMax hp
  rw [sphericalCapMinimizer_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
    inv_mul_cancel₀ hw.ne']

/-- Exact closed-form norm `‖w(p)‖ = ‖capPerp e p‖ / Real.sin δMax` on the active branch
`0 ≤ sphericalCapSwitch e δMax p`. -/
theorem norm_sphericalCapMinimizerVec_of_nonneg {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi) {p : E}
    (hsw : 0 ≤ sphericalCapSwitch e δMax p) :
    ‖sphericalCapMinimizerVec e δMax p‖ = ‖capPerp e p‖ / Real.sin δMax := by
  have hs : 0 < Real.sin δMax := Real.sin_pos_of_mem_Ioo hδ
  have hsq : ‖sphericalCapMinimizerVec e δMax p‖ ^ 2 = (‖capPerp e p‖ / Real.sin δMax) ^ 2 := by
    rw [sphericalCapMinimizerVec_def, norm_sq_neg_sub_smul he,
      sphericalCapMultiplier_eq_switch_of_nonneg hsw, sphericalCapSwitch_def,
      Real.cot_eq_cos_div_sin]
    have hpar_sub : capParallel e p -
        (capParallel e p + Real.cos δMax / Real.sin δMax * ‖capPerp e p‖) =
        -(Real.cos δMax / Real.sin δMax * ‖capPerp e p‖) := by ring
    rw [hpar_sub, neg_sq]
    have htrig : 1 + (Real.cos δMax / Real.sin δMax) ^ 2 = (Real.sin δMax)⁻¹ ^ 2 := by
      field_simp [hs.ne']
      rw [Real.sin_sq_add_cos_sq]
    calc
      ‖capPerp e p‖ ^ 2 + (Real.cos δMax / Real.sin δMax * ‖capPerp e p‖) ^ 2 =
          ‖capPerp e p‖ ^ 2 * (1 + (Real.cos δMax / Real.sin δMax) ^ 2) := by ring
      _ = ‖capPerp e p‖ ^ 2 * (Real.sin δMax)⁻¹ ^ 2 := by rw [htrig]
      _ = (‖capPerp e p‖ / Real.sin δMax) ^ 2 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hs.le)).mp hsq

/-- Active boundary identity `inner ℝ e (sphericalCapMinimizer e δMax p) = Real.cos δMax` whenever
`0 ≤ sphericalCapSwitch e δMax p` and `capPerp e p ≠ 0`. -/
theorem inner_sphericalCapMinimizer_eq_cos {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi) {p : E}
    (hsw : 0 ≤ sphericalCapSwitch e δMax p) (hperp : capPerp e p ≠ 0) :
    inner ℝ e (sphericalCapMinimizer e δMax p) = Real.cos δMax := by
  have hs : 0 < Real.sin δMax := Real.sin_pos_of_mem_Ioo hδ
  have hp_norm : 0 < ‖capPerp e p‖ := norm_pos_iff.mpr hperp
  have hw_norm : ‖sphericalCapMinimizerVec e δMax p‖ = ‖capPerp e p‖ / Real.sin δMax :=
    norm_sphericalCapMinimizerVec_of_nonneg he hδ hsw
  have hinner_w : inner ℝ e (sphericalCapMinimizerVec e δMax p) =
      Real.cot δMax * ‖capPerp e p‖ := by
    rw [sphericalCapMinimizerVec_def, inner_neg_sub_smul he,
      sphericalCapMultiplier_eq_switch_of_nonneg hsw, sphericalCapSwitch_def]
    ring
  rw [sphericalCapMinimizer_def, inner_smul_right, hinner_w, hw_norm, Real.cot_eq_cos_div_sin]
  field_simp [hs.ne', hp_norm.ne']

/-- On the inactive branch `sphericalCapSwitch e δMax p ≤ 0`, `sphericalCapMinimizer` reduces to
the unconstrained unit minimizer `-(‖p‖⁻¹ • p)`. -/
theorem sphericalCapMinimizer_eq_neg_inv_smul_of_nonpos {e : E} {δMax : ℝ} {p : E}
    (hsw : sphericalCapSwitch e δMax p ≤ 0) :
    sphericalCapMinimizer e δMax p = -(‖p‖⁻¹ • p) := by
  have hw : sphericalCapMinimizerVec e δMax p = -p := by
    rw [sphericalCapMinimizerVec_def, sphericalCapMultiplier_eq_zero_of_nonpos hsw, zero_smul,
      sub_zero]
  rw [sphericalCapMinimizer_def, hw, norm_neg, smul_neg]

/-- Cap feasibility: under nondegeneracy `capPerp e p ≠ 0 ∨ capParallel e p < 0`,
`sphericalCapMinimizer e δMax p` belongs to `sphericalCap e δMax`. -/
theorem sphericalCapMinimizer_mem {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi) {p : E}
    (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) :
    sphericalCapMinimizer e δMax p ∈ sphericalCap e δMax := by
  rcases le_or_gt (sphericalCapSwitch e δMax p) 0 with hsw | hsw
  · rw [sphericalCapMinimizer_eq_neg_inv_smul_of_nonpos hsw]
    exact (sphericalCapSwitch_le_zero_iff he hδ
      (ne_zero_of_capPerp_ne_zero_or_capParallel_lt_zero hp)).mp hsw
  · have hperp : capPerp e p ≠ 0 := by
      intro h0
      rcases hp with h | h
      · exact h h0
      · rw [sphericalCapSwitch_of_capPerp_eq_zero δMax h0] at hsw
        linarith
    rw [mem_sphericalCap_iff, inner_sphericalCapMinimizer_eq_cos he hδ hsw.le hperp]
    exact ⟨norm_sphericalCapMinimizer_eq_one he δMax hp, le_rfl⟩

/-- Exact dual-gap identity for linear minimization over a spherical cap:
`⟪p, α⟫ - ⟪p, α*⟫ = ‖w‖ * (1 - ⟪α*, α⟫) + μ* * (⟪e, α⟫ - ⟪e, α*⟫)`. -/
theorem inner_sub_inner_sphericalCapMinimizer {e : E} (he : ‖e‖ = 1) (δMax : ℝ)
    {p : E} (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) (α : E) :
    inner ℝ p α - inner ℝ p (sphericalCapMinimizer e δMax p) =
      ‖sphericalCapMinimizerVec e δMax p‖ * (1 - inner ℝ (sphericalCapMinimizer e δMax p) α) +
        sphericalCapMultiplier e δMax p *
          (inner ℝ e α - inner ℝ e (sphericalCapMinimizer e δMax p)) := by
  set μ : ℝ := sphericalCapMultiplier e δMax p
  set w : E := sphericalCapMinimizerVec e δMax p
  set αStar : E := sphericalCapMinimizer e δMax p
  have hw_pos : 0 < ‖w‖ := norm_sphericalCapMinimizerVec_pos he δMax hp
  have hαStar_norm : ‖αStar‖ = 1 := norm_sphericalCapMinimizer_eq_one he δMax hp
  have hw_eq : ‖w‖ • αStar = w := by
    rw [show αStar = (‖w‖)⁻¹ • w from rfl, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  have hp_eq : p = μ • e - ‖w‖ • αStar := by
    rw [hw_eq, show w = -(p - μ • e) from rfl]; module
  have h1 : inner ℝ p α = μ * inner ℝ e α - ‖w‖ * inner ℝ αStar α := by
    conv_lhs => rw [hp_eq]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have h2 : inner ℝ p αStar = μ * inner ℝ e αStar - ‖w‖ := by
    conv_lhs => rw [hp_eq]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hαStar_norm, one_pow, mul_one]
  rw [h1, h2]
  ring

private lemma multiplier_mul_inner_sub_nonneg {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi) {p : E}
    (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) {α : E} (hα : α ∈ sphericalCap e δMax) :
    0 ≤ sphericalCapMultiplier e δMax p *
      (inner ℝ e α - inner ℝ e (sphericalCapMinimizer e δMax p)) := by
  rcases le_or_gt (sphericalCapSwitch e δMax p) 0 with hsw | hsw
  · rw [sphericalCapMultiplier_eq_zero_of_nonpos hsw, zero_mul]
  · have hperp : capPerp e p ≠ 0 := by
      intro h0
      rcases hp with h | h
      · exact h h0
      · rw [sphericalCapSwitch_of_capPerp_eq_zero δMax h0] at hsw
        linarith
    rw [inner_sphericalCapMinimizer_eq_cos he hδ hsw.le hperp]
    exact mul_nonneg (sphericalCapMultiplier_nonneg e δMax p) (sub_nonneg.mpr hα.2)

/-- Global optimality of `sphericalCapMinimizer e δMax p` for minimizing `inner ℝ p ·` on
`sphericalCap e δMax`. -/
theorem isMinOn_sphericalCapMinimizer {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi) {p : E}
    (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) :
    IsMinOn (inner ℝ p) (sphericalCap e δMax) (sphericalCapMinimizer e δMax p) := by
  intro α hα
  change inner ℝ p (sphericalCapMinimizer e δMax p) ≤ inner ℝ p α
  have hgap := inner_sub_inner_sphericalCapMinimizer he δMax hp α
  have hw_nn : 0 ≤ ‖sphericalCapMinimizerVec e δMax p‖ := norm_nonneg _
  have hcs : 0 ≤ 1 - inner ℝ (sphericalCapMinimizer e δMax p) α :=
    sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one
      (norm_sphericalCapMinimizer_eq_one he δMax hp) hα.1)
  have hterm1 : 0 ≤ ‖sphericalCapMinimizerVec e δMax p‖ *
      (1 - inner ℝ (sphericalCapMinimizer e δMax p) α) := mul_nonneg hw_nn hcs
  have hterm2 := multiplier_mul_inner_sub_nonneg he hδ hp hα
  linarith

/-- Strict global optimality of `sphericalCapMinimizer e δMax p` against every distinct feasible
vector `α ∈ sphericalCap e δMax`. -/
theorem inner_sphericalCapMinimizer_lt_of_ne {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi) {p : E}
    (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) {α : E}
    (hα : α ∈ sphericalCap e δMax) (hne : α ≠ sphericalCapMinimizer e δMax p) :
    inner ℝ p (sphericalCapMinimizer e δMax p) < inner ℝ p α := by
  have hgap := inner_sub_inner_sphericalCapMinimizer he δMax hp α
  have hw_pos : 0 < ‖sphericalCapMinimizerVec e δMax p‖ :=
    norm_sphericalCapMinimizerVec_pos he δMax hp
  have hlt : inner ℝ (sphericalCapMinimizer e δMax p) α < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one
      (norm_sphericalCapMinimizer_eq_one he δMax hp) hα.1).mpr hne.symm
  have hterm1 : 0 < ‖sphericalCapMinimizerVec e δMax p‖ *
      (1 - inner ℝ (sphericalCapMinimizer e δMax p) α) :=
    mul_pos hw_pos (sub_pos.mpr hlt)
  have hterm2 := multiplier_mul_inner_sub_nonneg he hδ hp hα
  linarith

/-- Uniqueness of the global minimizer of `inner ℝ p ·` on `sphericalCap e δMax` under
nondegeneracy. -/
theorem eq_sphericalCapMinimizer_of_isMinOn {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi) {p : E}
    (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) {α : E}
    (hα : α ∈ sphericalCap e δMax) (hmin : IsMinOn (inner ℝ p) (sphericalCap e δMax) α) :
    α = sphericalCapMinimizer e δMax p := by
  by_contra hne
  have hlt := inner_sphericalCapMinimizer_lt_of_ne he hδ hp hα hne
  have hle : inner ℝ p α ≤ inner ℝ p (sphericalCapMinimizer e δMax p) :=
    hmin (sphericalCapMinimizer_mem he hδ hp)
  linarith

/-- Degenerate-ray global optimality: when `capPerp e p = 0` and `0 ≤ capParallel e p`, every rim
point `α ∈ sphericalCap e δMax` with `inner ℝ e α = Real.cos δMax` minimizes `inner ℝ p ·` on
`sphericalCap e δMax`, achieving `capParallel e p * Real.cos δMax`. -/
theorem isMinOn_sphericalCap_degenerate_rim {e : E} (δMax : ℝ) {p : E}
    (hperp : capPerp e p = 0) (hpar : 0 ≤ capParallel e p) {α : E}
    (hcos : inner ℝ e α = Real.cos δMax) :
    IsMinOn (inner ℝ p) (sphericalCap e δMax) α := by
  have hp_eq : p = capParallel e p • e := (capPerp_eq_zero_iff e p).mp hperp
  intro β hβ
  change inner ℝ p α ≤ inner ℝ p β
  rw [hp_eq, real_inner_smul_left, real_inner_smul_left, hcos]
  exact mul_le_mul_of_nonneg_left hβ.2 hpar

/-- Exact minimum objective value `capParallel e p * Real.cos δMax` on the degenerate ray. -/
theorem inner_eq_capParallel_mul_cos_of_degenerate_rim {e p α : E} {δMax : ℝ}
    (hperp : capPerp e p = 0) (hcos : inner ℝ e α = Real.cos δMax) :
    inner ℝ p α = capParallel e p * Real.cos δMax := by
  conv_lhs => rw [(capPerp_eq_zero_iff e p).mp hperp]
  rw [real_inner_smul_left, hcos]

end FeasibilityAndOptimality

section KKTAndScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- KKT stationarity and multiplier sign conditions for minimizing `T * ⟪p, α⟫` (`T > 0`)
subject to `‖α‖ ^ 2 - 1 = 0` and `Real.cos δMax - ⟪e, α⟫ ≤ 0`, with multipliers
`μ₃ = (T / 2) * ‖w(p)‖ > 0` and `μ₄ = T * μ*(p) ≥ 0`. -/
theorem sphericalCapMinimizer_kkt_stationarity {e : E} (he : ‖e‖ = 1) (δMax : ℝ)
    {p : E} (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) {T : ℝ} (hT : 0 < T) :
    0 < (T / 2) * ‖sphericalCapMinimizerVec e δMax p‖ ∧
      0 ≤ T * sphericalCapMultiplier e δMax p ∧
      T • p + (2 * ((T / 2) * ‖sphericalCapMinimizerVec e δMax p‖)) •
        sphericalCapMinimizer e δMax p -
        (T * sphericalCapMultiplier e δMax p) • e = 0 := by
  set w : E := sphericalCapMinimizerVec e δMax p
  set μ : ℝ := sphericalCapMultiplier e δMax p
  have hw_pos : 0 < ‖w‖ := norm_sphericalCapMinimizerVec_pos he δMax hp
  have hμ_nn : 0 ≤ μ := sphericalCapMultiplier_nonneg e δMax p
  refine ⟨mul_pos (half_pos hT) hw_pos, mul_nonneg hT.le hμ_nn, ?_⟩
  have hw_eq : (2 * ((T / 2) * ‖w‖)) • sphericalCapMinimizer e δMax p = T • w := by
    rw [show 2 * ((T / 2) * ‖w‖) = T * ‖w‖ by ring, sphericalCapMinimizer_def, smul_smul,
      mul_assoc, mul_inv_cancel₀ hw_pos.ne', mul_one]
  rw [hw_eq, show w = -(p - μ • e) from rfl, smul_neg, smul_sub, mul_smul]
  module

/-- KKT complementarity condition `μ₄ * (Real.cos δMax - ⟪e, α*(p)⟫) = 0` for `μ₄ = T * μ*(p)`.
-/
theorem sphericalCapMinimizer_kkt_complementarity {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi)
    {p : E} (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) (T : ℝ) :
    (T * sphericalCapMultiplier e δMax p) *
      (Real.cos δMax - inner ℝ e (sphericalCapMinimizer e δMax p)) = 0 := by
  rcases le_or_gt (sphericalCapSwitch e δMax p) 0 with hsw | hsw
  · rw [sphericalCapMultiplier_eq_zero_of_nonpos hsw, mul_zero, zero_mul]
  · have hperp : capPerp e p ≠ 0 := by
      intro h0
      rcases hp with h | h
      · exact h h0
      · rw [sphericalCapSwitch_of_capPerp_eq_zero δMax h0] at hsw
        linarith
    rw [inner_sphericalCapMinimizer_eq_cos he hδ hsw.le hperp, sub_self, mul_zero]

/-- Positive-scaling invariance of optimality: `sphericalCapMinimizer e δMax p` minimizes
`α ↦ T * ⟪p, α⟫` over `sphericalCap e δMax` for any `T > 0`. -/
theorem isMinOn_smul_sphericalCap {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi)
    {p : E} (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) {T : ℝ} (hT : 0 < T) :
    IsMinOn (fun α ↦ T * inner ℝ p α) (sphericalCap e δMax)
      (sphericalCapMinimizer e δMax p) :=
  fun _ hα ↦ mul_le_mul_of_nonneg_left (isMinOn_sphericalCapMinimizer he hδ hp hα) hT.le

/-- Uniqueness of the minimizer of `α ↦ T * ⟪p, α⟫` over `sphericalCap e δMax` for `T > 0`. -/
theorem eq_sphericalCapMinimizer_of_isMinOn_smul {e : E} (he : ‖e‖ = 1)
    {δMax : ℝ} (hδ : δMax ∈ Ioo 0 Real.pi)
    {p : E} (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) {T : ℝ} (hT : 0 < T)
    {α : E} (hα : α ∈ sphericalCap e δMax)
    (hmin : IsMinOn (fun x ↦ T * inner ℝ p x) (sphericalCap e δMax) α) :
    α = sphericalCapMinimizer e δMax p := by
  refine eq_sphericalCapMinimizer_of_isMinOn he hδ hp hα fun β hβ ↦ ?_
  exact le_of_mul_le_mul_left (hmin hβ) hT

end KKTAndScaling

section RegularizedConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convergence of the $L^2$-smoothed spherical-cap multiplier to `sphericalCapMultiplier` as
`ρ → 0`. -/
theorem tendsto_regSphericalCapMultiplier (e : E) (δMax : ℝ) (p : E) :
    Tendsto (fun ρ ↦ regSphericalCapMultiplier e δMax ρ p) (𝓝 0)
      (𝓝 (sphericalCapMultiplier e δMax p)) := by
  simp only [regSphericalCapMultiplier_def, sphericalCapMultiplier_def]
  exact tendsto_l2PosPart (sphericalCapSwitch e δMax p)

/-- Convergence of the $L^2$-smoothed minimizer vector to `sphericalCapMinimizerVec` as `ρ → 0`.
-/
theorem tendsto_regSphericalCapMinimizerVec (e : E) (δMax : ℝ) (p : E) :
    Tendsto (fun ρ ↦ regSphericalCapMinimizerVec e δMax ρ p) (𝓝 0)
      (𝓝 (sphericalCapMinimizerVec e δMax p)) := by
  simp only [regSphericalCapMinimizerVec_def, sphericalCapMinimizerVec_def]
  exact (tendsto_const_nhds.sub
    ((tendsto_regSphericalCapMultiplier e δMax p).smul tendsto_const_nhds)).neg

/-- Convergence of the $L^2$-smoothed spherical-cap unit direction to `sphericalCapMinimizer` as
`ρ → 0` under nondegeneracy `capPerp e p ≠ 0 ∨ capParallel e p < 0`. -/
theorem tendsto_regSphericalCapMinimizer {e : E} (he : ‖e‖ = 1) (δMax : ℝ)
    {p : E} (hp : capPerp e p ≠ 0 ∨ capParallel e p < 0) :
    Tendsto (fun ρ ↦ regSphericalCapMinimizer e δMax ρ p) (𝓝 0)
      (𝓝 (sphericalCapMinimizer e δMax p)) := by
  set w : E := sphericalCapMinimizerVec e δMax p
  have hw : w ≠ 0 := (sphericalCapMinimizerVec_ne_zero_iff he δMax p).mpr hp
  have hnorm_cont : ContinuousAt (fun v : E ↦ (‖v‖)⁻¹ • v) w :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw)).smul continuousAt_id
  exact hnorm_cont.tendsto.comp (tendsto_regSphericalCapMinimizerVec e δMax p)

end RegularizedConvergence

section Witnesses

private lemma inner_toLp3 (a b c x y z : ℝ) :
    inner ℝ (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[x, y, z] = a * x + b * y + c * z := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma norm_toLp3 (x y z : ℝ) :
    ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc]

private lemma cot_pi_div_four : Real.cot (Real.pi / 4) = 1 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]

private lemma pi_div_four_mem_Ioo : Real.pi / 4 ∈ Ioo 0 Real.pi :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma norm_e3 : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [norm_toLp3]; norm_num

private lemma sqrt_five_pos : 0 < Real.sqrt 5 := by positivity

private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Concrete `EuclideanSpace ℝ (Fin 3)` witness for an inactive interior minimizer:
at `e = !₂[0, 0, 1]`, `δMax = π / 4`, and `p = !₂[-1, 0, -2]`, we have
`sphericalCapSwitch e (π / 4) p = -1 < 0`, `sphericalCapMultiplier e (π / 4) p = 0`,
`sphericalCapMinimizer e (π / 4) p = (Real.sqrt 5)⁻¹ • !₂[1, 0, 2]`, strict interior membership
`Real.cos (π / 4) < inner ℝ e (sphericalCapMinimizer e (π / 4) p)`, and global optimality. -/
private theorem sphericalCap_witness_inactive :
    let e : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let p : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, -2]
    sphericalCapSwitch e (Real.pi / 4) p = -1 ∧
      sphericalCapMultiplier e (Real.pi / 4) p = 0 ∧
      sphericalCapMinimizer e (Real.pi / 4) p =
        (Real.sqrt 5)⁻¹ • (!₂[1, 0, 2] : EuclideanSpace ℝ (Fin 3)) ∧
      Real.cos (Real.pi / 4) < inner ℝ e (sphericalCapMinimizer e (Real.pi / 4) p) ∧
      IsMinOn (inner ℝ p) (sphericalCap e (Real.pi / 4))
        (sphericalCapMinimizer e (Real.pi / 4) p) := by
  intro e p
  have hpar : capParallel e p = -2 := by rw [capParallel_def, inner_toLp3]; norm_num
  have hperp : capPerp e p = !₂[-1, 0, 0] := by
    ext i
    dsimp only [e, p]
    rw [capPerp_def, hpar]
    fin_cases i <;> simp
  have hperp_norm : ‖capPerp e p‖ = 1 := by rw [hperp, norm_toLp3]; norm_num
  have hsw : sphericalCapSwitch e (Real.pi / 4) p = -1 := by
    rw [sphericalCapSwitch_def, hpar, cot_pi_div_four, hperp_norm]; norm_num
  have hμ : sphericalCapMultiplier e (Real.pi / 4) p = 0 :=
    sphericalCapMultiplier_eq_zero_of_nonpos (by rw [hsw]; norm_num)
  have hnorm_p : ‖p‖ = Real.sqrt 5 := by
    rw [show p = !₂[-1, 0, -2] from rfl, norm_toLp3]; norm_num
  have hmin_eq : sphericalCapMinimizer e (Real.pi / 4) p =
      (Real.sqrt 5)⁻¹ • (!₂[1, 0, 2] : EuclideanSpace ℝ (Fin 3)) := by
    rw [sphericalCapMinimizer_eq_neg_inv_smul_of_nonpos (by rw [hsw]; norm_num),
      hnorm_p, ← smul_neg]
    congr 1
    ext i
    dsimp only [p]
    fin_cases i <;> simp
  have hstrict : Real.cos (Real.pi / 4) < inner ℝ e (sphericalCapMinimizer e (Real.pi / 4) p) := by
    rw [hmin_eq, inner_smul_right, show e = !₂[0, 0, 1] from rfl, inner_toLp3, Real.cos_pi_div_four]
    have hmul : (0 : ℝ) * 1 + 0 * 0 + 1 * 2 = 2 := by norm_num
    rw [hmul, mul_comm, ← div_eq_mul_inv, div_lt_div_iff₀ two_pos sqrt_five_pos]
    have hsq : (Real.sqrt 2 * Real.sqrt 5) ^ 2 < 4 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
  have hp_nd : capPerp e p ≠ 0 ∨ capParallel e p < 0 := Or.inr (by rw [hpar]; norm_num)
  exact ⟨hsw, hμ, hmin_eq, hstrict,
    isMinOn_sphericalCapMinimizer norm_e3 pi_div_four_mem_Ioo hp_nd⟩

/-- Concrete `EuclideanSpace ℝ (Fin 3)` witness for an active boundary minimizer:
at `e = !₂[0, 0, 1]`, `δMax = π / 4`, and `p = !₂[-2, 0, -1]`, we have
`sphericalCapSwitch e (π / 4) p = 1 > 0`, `sphericalCapMultiplier e (π / 4) p = 1`,
`sphericalCapMinimizer e (π / 4) p = !₂[Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2]`, active boundary
equality `inner ℝ e (sphericalCapMinimizer e (π / 4) p) = Real.cos (π / 4)`, and global optimality.
-/
private theorem sphericalCap_witness_active :
    let e : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let p : EuclideanSpace ℝ (Fin 3) := !₂[-2, 0, -1]
    sphericalCapSwitch e (Real.pi / 4) p = 1 ∧
      sphericalCapMultiplier e (Real.pi / 4) p = 1 ∧
      sphericalCapMinimizer e (Real.pi / 4) p =
        (!₂[Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] : EuclideanSpace ℝ (Fin 3)) ∧
      inner ℝ e (sphericalCapMinimizer e (Real.pi / 4) p) = Real.cos (Real.pi / 4) ∧
      IsMinOn (inner ℝ p) (sphericalCap e (Real.pi / 4))
        (sphericalCapMinimizer e (Real.pi / 4) p) := by
  intro e p
  have hpar : capParallel e p = -1 := by rw [capParallel_def, inner_toLp3]; norm_num
  have hperp : capPerp e p = !₂[-2, 0, 0] := by
    ext i
    dsimp only [e, p]
    rw [capPerp_def, hpar]
    fin_cases i <;> simp
  have hperp_norm : ‖capPerp e p‖ = 2 := by
    rw [hperp, norm_toLp3, show ((-2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsw : sphericalCapSwitch e (Real.pi / 4) p = 1 := by
    rw [sphericalCapSwitch_def, hpar, cot_pi_div_four, hperp_norm]; norm_num
  have hμ : sphericalCapMultiplier e (Real.pi / 4) p = 1 := by
    rw [sphericalCapMultiplier_eq_switch_of_nonneg (by rw [hsw]; norm_num), hsw]
  have hw_eq : sphericalCapMinimizerVec e (Real.pi / 4) p = !₂[2, 0, 2] := by
    ext i
    dsimp only [e, p]
    rw [sphericalCapMinimizerVec_def, hμ]
    fin_cases i <;> simp
    norm_num
  have hw_norm : ‖sphericalCapMinimizerVec e (Real.pi / 4) p‖ = 2 * Real.sqrt 2 := by
    rw [hw_eq, norm_toLp3, show (2 : ℝ) ^ 2 + 0 ^ 2 + 2 ^ 2 = 8 by norm_num, sqrt_eight_eq]
  have hmin_eq : sphericalCapMinimizer e (Real.pi / 4) p =
      (!₂[Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] : EuclideanSpace ℝ (Fin 3)) := by
    rw [sphericalCapMinimizer_def, hw_norm, hw_eq]
    have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs2]
      rw [Real.sq_sqrt (by norm_num)]
    ext i
    fin_cases i <;> simp [hinv]
  have hp_nd : capPerp e p ≠ 0 ∨ capParallel e p < 0 := Or.inr (by rw [hpar]; norm_num)
  have hperp_ne : capPerp e p ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hperp_norm
    norm_num at hperp_norm
  exact ⟨hsw, hμ, hmin_eq,
    inner_sphericalCapMinimizer_eq_cos norm_e3 pi_div_four_mem_Ioo (by rw [hsw]; norm_num) hperp_ne,
    isMinOn_sphericalCapMinimizer norm_e3 pi_div_four_mem_Ioo hp_nd⟩

/-- Concrete degenerate-ray witness at `e = !₂[0, 0, 1]`, `δMax = π / 4`, `p = !₂[0, 0, 2]`:
`sphericalCapMinimizerVec e (π / 4) p = 0` and two distinct rim points both minimize `inner ℝ p ·`
on `sphericalCap e (π / 4)`. -/
private theorem sphericalCap_witness_degenerate_ray :
    let e : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let p : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 2]
    let α₁ : EuclideanSpace ℝ (Fin 3) := !₂[Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2]
    let α₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, Real.sqrt 2 / 2, Real.sqrt 2 / 2]
    sphericalCapMinimizerVec e (Real.pi / 4) p = 0 ∧
      α₁ ∈ sphericalCap e (Real.pi / 4) ∧
      α₂ ∈ sphericalCap e (Real.pi / 4) ∧
      α₁ ≠ α₂ ∧
      IsMinOn (inner ℝ p) (sphericalCap e (Real.pi / 4)) α₁ ∧
      IsMinOn (inner ℝ p) (sphericalCap e (Real.pi / 4)) α₂ := by
  intro e p α₁ α₂
  have hpar : capParallel e p = 2 := by rw [capParallel_def, inner_toLp3]; norm_num
  have hperp : capPerp e p = 0 := by
    ext i
    dsimp only [e, p]
    rw [capPerp_def, hpar]
    fin_cases i <;> simp
  have hw0 : sphericalCapMinimizerVec e (Real.pi / 4) p = 0 := by
    by_contra hne
    have h := (sphericalCapMinimizerVec_ne_zero_iff norm_e3 (Real.pi / 4) p).mp hne
    rcases h with h | h
    · exact h hperp
    · rw [hpar] at h; norm_num at h
  have hnorm1 : ‖α₁‖ = 1 := by
    rw [show α₁ = !₂[Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] from rfl, norm_toLp3]
    have hsq : (Real.sqrt 2 / 2) ^ 2 + 0 ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, Real.sqrt_one]
  have hnorm2 : ‖α₂‖ = 1 := by
    rw [show α₂ = !₂[0, Real.sqrt 2 / 2, Real.sqrt 2 / 2] from rfl, norm_toLp3]
    have hsq : 0 ^ 2 + (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, Real.sqrt_one]
  have hcos1 : inner ℝ e α₁ = Real.cos (Real.pi / 4) := by
    rw [show e = !₂[0, 0, 1] from rfl, show α₁ = !₂[Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] from rfl,
      inner_toLp3, Real.cos_pi_div_four]
    ring
  have hcos2 : inner ℝ e α₂ = Real.cos (Real.pi / 4) := by
    rw [show e = !₂[0, 0, 1] from rfl, show α₂ = !₂[0, Real.sqrt 2 / 2, Real.sqrt 2 / 2] from rfl,
      inner_toLp3, Real.cos_pi_div_four]
    ring
  have hne : α₁ ≠ α₂ := by
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp [α₁, α₂] at h0
  exact ⟨hw0, ⟨hnorm1, hcos1.ge⟩, ⟨hnorm2, hcos2.ge⟩, hne,
    isMinOn_sphericalCap_degenerate_rim (Real.pi / 4) hperp (by rw [hpar]; norm_num) hcos1,
    isMinOn_sphericalCap_degenerate_rim (Real.pi / 4) hperp (by rw [hpar]; norm_num) hcos2⟩

/-- Concrete obtuse-cap (`δMax = 3 * π / 4 > π / 2`) witness at `e = !₂[0, 0, 1]` and
`p = !₂[-3, 0, 2]`: although `capParallel e p = 2 > 0`, the wide cap renders
`sphericalCapSwitch e (3 * π / 4) p = -1 < 0` so the unconstrained unit minimizer
`-(‖p‖⁻¹ • p)` already lies in `sphericalCap e (3 * π / 4)`. -/
private theorem sphericalCap_witness_obtuse :
    let e : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let p : EuclideanSpace ℝ (Fin 3) := !₂[-3, 0, 2]
    0 < capParallel e p ∧
      sphericalCapSwitch e (3 * Real.pi / 4) p = -1 ∧
      -(‖p‖⁻¹ • p) ∈ sphericalCap e (3 * Real.pi / 4) ∧
      IsMinOn (inner ℝ p) (sphericalCap e (3 * Real.pi / 4))
        (sphericalCapMinimizer e (3 * Real.pi / 4) p) := by
  intro e p
  have hδ : 3 * Real.pi / 4 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcot : Real.cot (3 * Real.pi / 4) = -1 := by
    have h34 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [Real.cot_eq_cos_div_sin, h34, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have hs : 0 < Real.sqrt 2 / 2 := by positivity
    field_simp [hs.ne']
  have hpar : capParallel e p = 2 := by rw [capParallel_def, inner_toLp3]; norm_num
  have hperp : capPerp e p = !₂[-3, 0, 0] := by
    ext i
    dsimp only [e, p]
    rw [capPerp_def, hpar]
    fin_cases i <;> simp
  have hperp_norm : ‖capPerp e p‖ = 3 := by
    rw [hperp, norm_toLp3, show ((-3 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsw : sphericalCapSwitch e (3 * Real.pi / 4) p = -1 := by
    rw [sphericalCapSwitch_def, hpar, hcot, hperp_norm]; norm_num
  have hp_nd : capPerp e p ≠ 0 ∨ capParallel e p < 0 := Or.inl (by
    intro h0; rw [h0, norm_zero] at hperp_norm; norm_num at hperp_norm)
  have hp0 : p ≠ 0 := ne_zero_of_capPerp_ne_zero_or_capParallel_lt_zero hp_nd
  exact ⟨by rw [hpar]; norm_num, hsw,
    (sphericalCapSwitch_le_zero_iff norm_e3 hδ hp0).mp (by rw [hsw]; norm_num),
    isMinOn_sphericalCapMinimizer norm_e3 hδ hp_nd⟩

end Witnesses

end PaperLib.Optimization
