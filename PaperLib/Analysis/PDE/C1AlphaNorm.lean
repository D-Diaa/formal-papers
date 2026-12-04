module

public import PaperLib.Analysis.PDE.EllipticParabolic.HolderRegularityNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extended and Guarded `C^{1, α}` Norms and Geometric Affine Approximation

This module extends `PaperLib.Analysis.PDE.EllipticParabolic.HolderRegularityNorm` with general
`C^{1, α}` (`α : ℝ≥0`) extended-real (`ℝ≥0∞`) and guarded real-valued (`ℝ`) norms on subsets of
normed spaces over `ℝ`, dilation/translation scaling and finite ball covering estimates, and
Caffarelli's geometric affine hyperplane approximation theorem for interior `C^{1, α}` regularity
on Euclidean balls.

## Main declarations

* `EllipticRegularity.eC1AlphaNormOn`, `EllipticRegularity.MemC1AlphaOn`,
  `EllipticRegularity.c1AlphaNormOn`: extended `C^{1, α}` norm `‖u‖_∞ + ‖Du‖_∞ + [Du]_{0, α}`,
  `C^1` regularity plus finiteness predicate, and guarded real-valued `C^{1, α}` norm on
  `s : Set E`.
* `EllipticRegularity.eC1AlphaNormOn_one_eq_eC11NormOn`: compatibility identity
  `eC1AlphaNormOn 1 u s = eC11NormOn u s`.
* `EllipticRegularity.memC1AlphaOn_and_c1AlphaNormOn_le_of_bounds`: conversion from pointwise bounds
  on `u`, `fderiv ℝ u`, and the `α`-Hölder difference quotient of `fderiv ℝ u` to `MemC1AlphaOn` and
  `c1AlphaNormOn α u s ≤ M₀ + M₁ + M₂`.
* `EllipticRegularity.fderiv_comp_add_smul`,
  `EllipticRegularity.memC1AlphaOn_and_c1AlphaNormOn_ball_half_smul_le`,
  `EllipticRegularity.exists_finset_ball_cover_closedBall_half`,
  `EllipticRegularity.memC1AlphaOn_and_c1AlphaNormOn_ball_half_of_finset_cover`,
  `EllipticRegularity.memC1AlphaOn_and_c1AlphaNormOn_ball_half_of_local_balls`: dilation/translation
  scaling on balls and finite ball covering estimates from local `r / 2` balls to `ball 0 (1 / 2)`.
* `EllipticRegularity.hasGradientAt_of_geometric_affine_approx`: geometric affine approximation at
  scales `R * ρ ^ k` implies convergence of the affine coefficients, pointwise differentiability
  (`HasGradientAt`), gradient proximity `‖∇ u x₀ - b 0‖ ≤ C₁ * M * R ^ α`, and quantitative
  `C^{1, α}` Taylor remainder `|u x - u x₀ - ⟪∇ u x₀, x - x₀⟫_ℝ| ≤ C₂ * M * r ^ (1 + α)`.
* `EllipticRegularity.memC1AlphaOn_and_c1AlphaNormOn_le_of_geometric_affine_approx`:
  Campanato–Caffarelli uniform interior `C^{1, α}` regularity and quantitative norm estimate from
  uniform geometric affine approximations on balls.
* `EllipticRegularity.memC1AlphaOn_norm_sq_ball`, `EllipticRegularity.not_memC1AlphaOn_norm_ball`:
  positive and negative `C^{1, 1/2}` benchmark witnesses on the unit ball of
  `EuclideanSpace ℝ (Fin 1)`.
-/

public section
noncomputable section

namespace EllipticRegularity

open Set Filter InnerProductSpace PaperLib.PDE
open scoped NNReal ENNReal Topology Gradient RealInnerProductSpace

/-! ### Extended and guarded `C^{1, α}` norms on sets -/

section C1AlphaNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma fderiv_neg_eq (u : E → F) : fderiv ℝ (-u) = -fderiv ℝ u := by
  ext x v; simp [fderiv_neg]

private lemma fderiv_const_smul_eq (c : ℝ) (u : E → F) :
    fderiv ℝ (c • u) = c • fderiv ℝ u := by
  ext x v
  by_cases hc : c = 0
  · simp [hc]
  · have : Invertible c := invertibleOfNonzero hc
    simpa [smul_apply] using congrArg (fun L ↦ L v)
      (fderiv_const_smul_of_invertible (𝕜 := ℝ) (f := u) (x := x) c)

/-- Extended `C^{1, α}` norm `‖u‖_∞ + ‖Du‖_∞ + [Du]_{0, α}` of `u : E → F` on `s : Set E`. -/
def eC1AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) : ℝ≥0∞ :=
  eSupNormOn u s + eSupNormOn (fderiv ℝ u) s + eHolderSeminormOn α (fderiv ℝ u) s

/-- Unfolding formula for `eC1AlphaNormOn`. -/
theorem eC1AlphaNormOn_def (α : ℝ≥0) (u : E → F) (s : Set E) :
    eC1AlphaNormOn α u s =
      eSupNormOn u s + eSupNormOn (fderiv ℝ u) s + eHolderSeminormOn α (fderiv ℝ u) s := by rfl

@[simp, grind =]
theorem eC1AlphaNormOn_empty (α : ℝ≥0) (u : E → F) : eC1AlphaNormOn α u ∅ = 0 := by
  simp [eC1AlphaNormOn_def]

@[simp, grind =]
theorem eC1AlphaNormOn_zero (α : ℝ≥0) (s : Set E) : eC1AlphaNormOn α (0 : E → F) s = 0 := by
  simp [eC1AlphaNormOn_def]

/-- Monotonicity of `eC1AlphaNormOn` under set inclusion. -/
theorem eC1AlphaNormOn_mono {α : ℝ≥0} {u : E → F} {s t : Set E} (hst : s ⊆ t) :
    eC1AlphaNormOn α u s ≤ eC1AlphaNormOn α u t :=
  add_le_add (add_le_add (eSupNormOn_mono hst) (eSupNormOn_mono hst)) (eHolderSeminormOn_mono hst)

@[simp, grind =]
theorem eC1AlphaNormOn_neg (α : ℝ≥0) (u : E → F) (s : Set E) :
    eC1AlphaNormOn α (-u) s = eC1AlphaNormOn α u s := by
  simp [eC1AlphaNormOn_def, fderiv_neg_eq]

/-- Scalar homogeneity of `eC1AlphaNormOn` for real scalars. -/
theorem eC1AlphaNormOn_smul (α : ℝ≥0) (c : ℝ) (u : E → F) (s : Set E) :
    eC1AlphaNormOn α (c • u) s = ‖c‖ₑ * eC1AlphaNormOn α u s := by
  rw [eC1AlphaNormOn_def, eC1AlphaNormOn_def, fderiv_const_smul_eq c u,
    eSupNormOn_const_smul c u s, eSupNormOn_const_smul c (fderiv ℝ u) s,
    eHolderSeminormOn_const_smul α c (fderiv ℝ u) s, mul_add, mul_add]

/-- Subadditivity of `eC1AlphaNormOn` for maps differentiable at every point of `s`. -/
theorem eC1AlphaNormOn_add_le {α : ℝ≥0} {u v : E → F} {s : Set E}
    (hu : ∀ x ∈ s, DifferentiableAt ℝ u x) (hv : ∀ x ∈ s, DifferentiableAt ℝ v x) :
    eC1AlphaNormOn α (u + v) s ≤ eC1AlphaNormOn α u s + eC1AlphaNormOn α v s := by
  have hfd : EqOn (fderiv ℝ (u + v)) (fderiv ℝ u + fderiv ℝ v) s := fun x hx ↦ by
    simpa [Pi.add_apply] using fderiv_add (hu x hx) (hv x hx)
  simp only [eC1AlphaNormOn_def]
  rw [eSupNormOn_congr hfd, eHolderSeminormOn_congr hfd]
  exact (add_le_add
    (add_le_add (eSupNormOn_add_le u v s) (eSupNormOn_add_le (fderiv ℝ u) (fderiv ℝ v) s))
    (eHolderSeminormOn_add_le α (fderiv ℝ u) (fderiv ℝ v) s)).trans_eq (by ac_rfl)

/-- At exponent `α = 1`, `eC1AlphaNormOn 1 u s` coincides with `eC11NormOn u s`. -/
theorem eC1AlphaNormOn_one_eq_eC11NormOn (u : E → F) (s : Set E) :
    eC1AlphaNormOn 1 u s = eC11NormOn u s := by
  rw [eC1AlphaNormOn_def, eC11NormOn_def]

/-- Component bound: `eSupNormOn u s ≤ eC1AlphaNormOn α u s`. -/
theorem eSupNormOn_le_eC1AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) :
    eSupNormOn u s ≤ eC1AlphaNormOn α u s := le_trans le_self_add le_self_add

/-- Component bound: `eSupNormOn (fderiv ℝ u) s ≤ eC1AlphaNormOn α u s`. -/
theorem eSupNormOn_fderiv_le_eC1AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) :
    eSupNormOn (fderiv ℝ u) s ≤ eC1AlphaNormOn α u s := le_trans le_add_self le_self_add

/-- Component bound: `eHolderSeminormOn α (fderiv ℝ u) s ≤ eC1AlphaNormOn α u s`. -/
theorem eHolderSeminormOn_fderiv_le_eC1AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) :
    eHolderSeminormOn α (fderiv ℝ u) s ≤ eC1AlphaNormOn α u s := le_add_self

/-- Membership predicate expressing that `u : E → F` is `C^1` on `s` and has finite extended
`C^{1, α}` norm on `s`. -/
def MemC1AlphaOn (α : ℝ≥0) (u : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ 1 u s ∧ eC1AlphaNormOn α u s < ⊤

/-- Unfolding characterization of `MemC1AlphaOn`. -/
theorem memC1AlphaOn_def (α : ℝ≥0) (u : E → F) (s : Set E) :
    MemC1AlphaOn α u s ↔ ContDiffOn ℝ 1 u s ∧ eC1AlphaNormOn α u s < ⊤ := by rfl

/-- Componentwise characterization of `MemC1AlphaOn`. -/
theorem memC1AlphaOn_iff (α : ℝ≥0) (u : E → F) (s : Set E) :
    MemC1AlphaOn α u s ↔ ContDiffOn ℝ 1 u s ∧ eSupNormOn u s < ⊤ ∧
      eSupNormOn (fderiv ℝ u) s < ⊤ ∧ eHolderSeminormOn α (fderiv ℝ u) s < ⊤ := by
  simp [memC1AlphaOn_def, eC1AlphaNormOn_def, ENNReal.add_lt_top, and_assoc]

@[simp]
theorem memC1AlphaOn_empty (α : ℝ≥0) (u : E → F) : MemC1AlphaOn α u ∅ :=
  ⟨contDiffOn_empty, by simp⟩

@[simp]
theorem memC1AlphaOn_zero (α : ℝ≥0) (s : Set E) : MemC1AlphaOn α (0 : E → F) s :=
  ⟨contDiffOn_const, by simp⟩

@[simp]
theorem memC1AlphaOn_neg_iff (α : ℝ≥0) (u : E → F) (s : Set E) :
    MemC1AlphaOn α (-u) s ↔ MemC1AlphaOn α u s := by
  have hcd : ContDiffOn ℝ 1 (-u) s ↔ ContDiffOn ℝ 1 u s :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  simp [memC1AlphaOn_def, hcd]

/-- Monotonicity of `MemC1AlphaOn` under set inclusion. -/
theorem MemC1AlphaOn.mono {α : ℝ≥0} {u : E → F} {s t : Set E} (hu : MemC1AlphaOn α u t)
    (hst : s ⊆ t) : MemC1AlphaOn α u s :=
  ⟨hu.1.mono hst, lt_of_le_of_lt (eC1AlphaNormOn_mono hst) hu.2⟩

/-- Closure of `MemC1AlphaOn` under real scalar multiplication. -/
theorem MemC1AlphaOn.smul {α : ℝ≥0} (c : ℝ) {u : E → F} {s : Set E}
    (hu : MemC1AlphaOn α u s) : MemC1AlphaOn α (c • u) s := by
  refine ⟨contDiffOn_const.smul hu.1, ?_⟩
  rw [eC1AlphaNormOn_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top hu.2

/-- Guarded real-valued `C^{1, α}` norm on `s` (pair with `eC1AlphaNormOn α u s < ⊤` or
`MemC1AlphaOn α u s`). -/
def c1AlphaNormOn (α : ℝ≥0) (u : E → F) (s : Set E) : ℝ := (eC1AlphaNormOn α u s).toReal

/-- Unfolding formula for `c1AlphaNormOn`. -/
theorem c1AlphaNormOn_def (α : ℝ≥0) (u : E → F) (s : Set E) :
    c1AlphaNormOn α u s = (eC1AlphaNormOn α u s).toReal := by rfl

@[simp]
theorem c1AlphaNormOn_empty (α : ℝ≥0) (u : E → F) : c1AlphaNormOn α u ∅ = 0 := by
  simp [c1AlphaNormOn_def]

@[simp]
theorem c1AlphaNormOn_zero (α : ℝ≥0) (s : Set E) : c1AlphaNormOn α (0 : E → F) s = 0 := by
  simp [c1AlphaNormOn_def]

/-- Nonnegativity of `c1AlphaNormOn`. -/
theorem c1AlphaNormOn_nonneg (α : ℝ≥0) (u : E → F) (s : Set E) : 0 ≤ c1AlphaNormOn α u s :=
  ENNReal.toReal_nonneg

@[simp]
theorem c1AlphaNormOn_neg (α : ℝ≥0) (u : E → F) (s : Set E) :
    c1AlphaNormOn α (-u) s = c1AlphaNormOn α u s := by simp [c1AlphaNormOn_def]

/-- Scalar homogeneity of `c1AlphaNormOn` for real scalars. -/
theorem c1AlphaNormOn_smul (α : ℝ≥0) (c : ℝ) (u : E → F) (s : Set E) :
    c1AlphaNormOn α (c • u) s = |c| * c1AlphaNormOn α u s := by
  rw [c1AlphaNormOn_def, eC1AlphaNormOn_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs,
    ← c1AlphaNormOn_def]

/-- Coercing `c1AlphaNormOn α u s` back to `ℝ≥0∞` recovers `eC1AlphaNormOn α u s` when finite. -/
theorem ofReal_c1AlphaNormOn_eq {α : ℝ≥0} {u : E → F} {s : Set E}
    (hfin : eC1AlphaNormOn α u s < ⊤) :
    ENNReal.ofReal (c1AlphaNormOn α u s) = eC1AlphaNormOn α u s :=
  ENNReal.ofReal_toReal hfin.ne

/-- Pointwise supremum bound `‖u x‖ ≤ c1AlphaNormOn α u s` guarded by `eC1AlphaNormOn α u s < ⊤`. -/
theorem norm_le_c1AlphaNormOn {α : ℝ≥0} {u : E → F} {s : Set E}
    (hfin : eC1AlphaNormOn α u s < ⊤) {x : E} (hx : x ∈ s) :
    ‖u x‖ ≤ c1AlphaNormOn α u s :=
  (norm_le_toReal_eSupNormOn (lt_of_le_of_lt (eSupNormOn_le_eC1AlphaNormOn α u s) hfin) hx).trans
    (ENNReal.toReal_mono hfin.ne (eSupNormOn_le_eC1AlphaNormOn α u s))

/-- Pointwise derivative bound `‖fderiv ℝ u x‖ ≤ c1AlphaNormOn α u s` guarded by finiteness. -/
theorem norm_fderiv_le_c1AlphaNormOn {α : ℝ≥0} {u : E → F} {s : Set E}
    (hfin : eC1AlphaNormOn α u s < ⊤) {x : E} (hx : x ∈ s) :
    ‖fderiv ℝ u x‖ ≤ c1AlphaNormOn α u s :=
  (norm_le_toReal_eSupNormOn
    (lt_of_le_of_lt (eSupNormOn_fderiv_le_eC1AlphaNormOn α u s) hfin) hx).trans
    (ENNReal.toReal_mono hfin.ne (eSupNormOn_fderiv_le_eC1AlphaNormOn α u s))

/-- Pointwise Hölder bound on `fderiv ℝ u` guarded by finiteness of `eC1AlphaNormOn α u s`. -/
theorem dist_fderiv_le_c1AlphaNormOn {α : ℝ≥0} {u : E → F} {s : Set E}
    (hfin : eC1AlphaNormOn α u s < ⊤) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ c1AlphaNormOn α u s * dist x y ^ (α : ℝ) :=
  (dist_le_toReal_eHolderSeminormOn
    (lt_of_le_of_lt (eHolderSeminormOn_fderiv_le_eC1AlphaNormOn α u s) hfin) hx hy).trans
    (mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono hfin.ne (eHolderSeminormOn_fderiv_le_eC1AlphaNormOn α u s))
      (Real.rpow_nonneg dist_nonneg _))

/-- Norm-form Hölder bound on `fderiv ℝ u` guarded by finiteness of `eC1AlphaNormOn α u s`. -/
theorem norm_fderiv_sub_le_c1AlphaNormOn {α : ℝ≥0} {u : E → F} {s : Set E}
    (hfin : eC1AlphaNormOn α u s < ⊤) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ c1AlphaNormOn α u s * ‖x - y‖ ^ (α : ℝ) := by
  simpa only [dist_eq_norm] using dist_fderiv_le_c1AlphaNormOn hfin hx hy

/-- Explicit pointwise bounds on `u`, `fderiv ℝ u`, and the `α`-Hölder difference quotient of
`fderiv ℝ u` yield `MemC1AlphaOn α u s` and `c1AlphaNormOn α u s ≤ M₀ + M₁ + M₂`. -/
theorem memC1AlphaOn_and_c1AlphaNormOn_le_of_bounds
    {α : ℝ≥0} {u : E → F} {s : Set E} {M₀ M₁ M₂ : ℝ}
    (hu : ContDiffOn ℝ 1 u s) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu₀ : ∀ x ∈ s, ‖u x‖ ≤ M₀)
    (hu₁ : ∀ x ∈ s, ‖fderiv ℝ u x‖ ≤ M₁)
    (hu₂ : ∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ M₂ * ‖x - y‖ ^ (α : ℝ)) :
    MemC1AlphaOn α u s ∧ c1AlphaNormOn α u s ≤ M₀ + M₁ + M₂ := by
  have htot : eC1AlphaNormOn α u s ≤ ENNReal.ofReal (M₀ + M₁ + M₂) := by
    rw [eC1AlphaNormOn_def, ENNReal.ofReal_add (add_nonneg hM₀ hM₁) hM₂,
      ENNReal.ofReal_add hM₀ hM₁]
    exact add_le_add (add_le_add (eSupNormOn_le_of_norm_le hu₀) (eSupNormOn_le_of_norm_le hu₁))
      (eHolderSeminormOn_le_of_le_mul_rpow hM₂ fun x hx y hy ↦ by
        simpa only [dist_eq_norm] using hu₂ x hx y hy)
  refine ⟨⟨hu, lt_of_le_of_lt htot ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [c1AlphaNormOn_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end C1AlphaNorm

/-! ### Dilation/translation scaling and finite ball covering on balls -/

section ScalingAndCovering

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasFDerivAt_add_smul (x₀ : E) (r : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ x₀ + r • y) (r • ContinuousLinearMap.id ℝ E) x := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) x₀ x).add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  rwa [zero_add] at h

/-- Chain rule for affine dilation/translation `y ↦ u (x₀ + r • y)`:
`fderiv ℝ (fun y ↦ u (x₀ + r • y)) x = r • fderiv ℝ u (x₀ + r • x)` unconditionally. -/
theorem fderiv_comp_add_smul (u : E → F) (x₀ : E) (r : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ u (x₀ + r • y)) x = r • fderiv ℝ u (x₀ + r • x) := by
  by_cases hr : r = 0
  · subst hr; simp [fderiv_const_apply]
  · by_cases hdiff : DifferentiableAt ℝ u (x₀ + r • x)
    · change fderiv ℝ (u ∘ fun y ↦ x₀ + r • y) x = _
      rw [(hdiff.hasFDerivAt.comp x (hasFDerivAt_add_smul x₀ r x)).fderiv]
      ext w; simp
    · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ u (x₀ + r • y)) x := fun hv ↦ by
        have hinv : DifferentiableAt ℝ (fun z : E ↦ r⁻¹ • (z - x₀)) (x₀ + r • x) :=
          (differentiableAt_id.sub (differentiableAt_const x₀)).const_smul r⁻¹
        have hpt : r⁻¹ • (x₀ + r • x - x₀) = x := by rw [add_sub_cancel_left, inv_smul_smul₀ hr]
        have hv' : DifferentiableAt ℝ (fun y ↦ u (x₀ + r • y))
            (r⁻¹ • (x₀ + r • x - x₀)) := by rwa [hpt]
        have hu' := hv'.comp (x₀ + r • x) hinv
        have heq : ((fun y ↦ u (x₀ + r • y)) ∘ fun z ↦ r⁻¹ • (z - x₀)) = u := by
          ext z; simp [Function.comp_apply, smul_inv_smul₀ hr]
        exact hdiff (heq ▸ hu')
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hdiff,
        smul_zero]

/-- Scaling estimate for `C^{1, α}` norms on balls: if `0 < r ≤ 1` and
`v x = u (x₀ + r • x)` belongs to `C^{1, α}` on `Metric.ball 0 (1 / 2)`, then `u` belongs to
`C^{1, α}` on `Metric.ball x₀ (r / 2)` with quantitative `(r ^ (1 + α))⁻¹` control. -/
theorem memC1AlphaOn_and_c1AlphaNormOn_ball_half_smul_le
    {α : ℝ≥0} {u : E → F} {x₀ : E} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (hv : MemC1AlphaOn α (fun x ↦ u (x₀ + r • x)) (Metric.ball (0 : E) (1 / 2))) :
    MemC1AlphaOn α u (Metric.ball x₀ (r / 2)) ∧
      c1AlphaNormOn α u (Metric.ball x₀ (r / 2)) ≤
        (r ^ (1 + (α : ℝ)))⁻¹ *
          c1AlphaNormOn α (fun x ↦ u (x₀ + r • x)) (Metric.ball (0 : E) (1 / 2)) := by
  set v : E → F := fun x ↦ u (x₀ + r • x)
  set B := Metric.ball (0 : E) (1 / 2)
  set c := (r ^ (1 + (α : ℝ)))⁻¹
  have hr_ne : r ≠ 0 := hr₀.ne'
  let φ : E → E := fun z ↦ r⁻¹ • (z - x₀)
  have hφ_maps : MapsTo φ (Metric.ball x₀ (r / 2)) B := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),
      ← dist_eq_norm, inv_mul_lt_iff₀ hr₀]
    linarith [Metric.mem_ball.mp hz]
  have hu_eq : EqOn (v ∘ φ) u (Metric.ball x₀ (r / 2)) := fun z _ ↦ by
    simp [v, φ, Function.comp_apply, smul_inv_smul₀ hr_ne]
  have hu_cd : ContDiffOn ℝ 1 u (Metric.ball x₀ (r / 2)) :=
    (hv.1.comp ((contDiffOn_id.sub contDiffOn_const).const_smul r⁻¹) hφ_maps).congr hu_eq.symm
  have hfd_rel : ∀ z, fderiv ℝ u z = r⁻¹ • fderiv ℝ v (φ z) := fun z ↦ by
    have h1 := fderiv_comp_add_smul u x₀ r (φ z)
    have hpt : x₀ + r • φ z = z := by simp [φ, smul_inv_smul₀ hr_ne]
    rw [hpt] at h1
    change fderiv ℝ v (φ z) = r • fderiv ℝ u z at h1
    rw [h1, inv_smul_smul₀ hr_ne]
  have hrpow_pos : 0 < r ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hr₀ _
  have hrpow_le_r : r ^ (1 + (α : ℝ)) ≤ r :=
    (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (by linarith [α.coe_nonneg])).trans_eq
      (Real.rpow_one r)
  have h1_le_c : 1 ≤ c := (one_le_inv₀ hrpow_pos).mpr (hrpow_le_r.trans hr₁)
  have hrinv_le : r⁻¹ ≤ c := inv_anti₀ hrpow_pos hrpow_le_r
  have hrinv_eq : r⁻¹ * (r⁻¹) ^ (α : ℝ) = c := by
    dsimp only [c]; rw [Real.inv_rpow hr₀.le, ← mul_inv, Real.rpow_add hr₀, Real.rpow_one]
  have hc_nn : 0 ≤ c := by positivity
  have hfin := (memC1AlphaOn_iff α v B).mp hv
  obtain ⟨hmem, hle⟩ := memC1AlphaOn_and_c1AlphaNormOn_le_of_bounds hu_cd
    (M₀ := c * (eSupNormOn v B).toReal) (M₁ := c * (eSupNormOn (fderiv ℝ v) B).toReal)
    (M₂ := c * (eHolderSeminormOn α (fderiv ℝ v) B).toReal)
    (mul_nonneg hc_nn ENNReal.toReal_nonneg) (mul_nonneg hc_nn ENNReal.toReal_nonneg)
    (mul_nonneg hc_nn ENNReal.toReal_nonneg)
    (fun z hz ↦ by
      have hvz := norm_le_toReal_eSupNormOn hfin.2.1 (hφ_maps hz)
      calc ‖u z‖ = 1 * ‖v (φ z)‖ := by rw [← hu_eq hz, one_mul]; rfl
        _ ≤ c * (eSupNormOn v B).toReal := mul_le_mul h1_le_c hvz (norm_nonneg _) hc_nn)
    (fun z hz ↦ by
      rw [hfd_rel z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      exact mul_le_mul hrinv_le (norm_le_toReal_eSupNormOn hfin.2.2.1 (hφ_maps hz))
        (norm_nonneg _) hc_nn)
    (fun z₁ hz₁ z₂ hz₂ ↦ by
      have hdist_φ : ‖φ z₁ - φ z₂‖ = r⁻¹ * ‖z₁ - z₂‖ := by
        simp only [φ, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      rw [hfd_rel z₁, hfd_rel z₂, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le), ← dist_eq_norm]
      have hhol := dist_le_toReal_eHolderSeminormOn hfin.2.2.2 (hφ_maps hz₁) (hφ_maps hz₂)
      rw [dist_eq_norm (φ z₁), hdist_φ, Real.mul_rpow (inv_nonneg.mpr hr₀.le) (norm_nonneg _)]
        at hhol
      calc r⁻¹ * dist (fderiv ℝ v (φ z₁)) (fderiv ℝ v (φ z₂))
          ≤ r⁻¹ * ((eHolderSeminormOn α (fderiv ℝ v) B).toReal *
              ((r⁻¹) ^ (α : ℝ) * ‖z₁ - z₂‖ ^ (α : ℝ))) :=
            mul_le_mul_of_nonneg_left hhol (inv_nonneg.mpr hr₀.le)
        _ = c * (eHolderSeminormOn α (fderiv ℝ v) B).toReal * ‖z₁ - z₂‖ ^ (α : ℝ) := by
            rw [← hrinv_eq]; ring)
  refine ⟨hmem, hle.trans_eq ?_⟩
  rw [← mul_add, ← mul_add, ← ENNReal.toReal_add hfin.2.1.ne hfin.2.2.1.ne,
    ← ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨hfin.2.1, hfin.2.2.1⟩).ne hfin.2.2.2.ne,
    ← eC1AlphaNormOn_def, ← c1AlphaNormOn_def]

end ScalingAndCovering

section BallCover

/-- In a proper normed space, `Metric.closedBall 0 (1 / 2)` admits a finite cover by balls of
radius `r / 4` centered in `Metric.closedBall 0 (1 / 2)` whose doubled balls `Metric.ball z (r / 2)`
all lie inside `Metric.ball 0 1` whenever `0 < r ≤ 1`. -/
theorem exists_finset_ball_cover_closedBall_half {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    ∃ t : Finset E,
      (∀ z ∈ t, z ∈ Metric.closedBall (0 : E) (1 / 2) ∧
        Metric.ball z (r / 2) ⊆ Metric.ball (0 : E) 1) ∧
      Metric.closedBall (0 : E) (1 / 2) ⊆ ⋃ z ∈ t, Metric.ball z (r / 4) := by
  have hcov : Metric.closedBall (0 : E) (1 / 2) ⊆
      ⋃ z ∈ Metric.closedBall (0 : E) (1 / 2), Metric.ball z (r / 4) := fun z hz ↦
    mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (isCompact_closedBall (0 : E) (1 / 2)).elim_finite_subcover_image
      (fun _ _ ↦ Metric.isOpen_ball) hcov
  refine ⟨ht_fin.toFinset, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · have hzt : z ∈ t := ht_fin.mem_toFinset.mp hz
    refine ⟨ht_sub hzt, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hyz : ‖y - z‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hz0 : ‖z‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht_sub hzt
    calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ < 1 := by linarith
  · obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_iUnion₂.mpr ⟨z, ht_fin.mem_toFinset.mpr hzt, hxz⟩

end BallCover

section CoveringGluing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite ball covering estimate: if `Metric.ball 0 (1 / 2)` is covered by `{ball z (r / 4)}`
for `z ∈ t` and `u` has `C^{1, α}` norm at most `M` on each doubled ball `Metric.ball z (r / 2)`,
then `u` belongs to `C^{1, α}` on `Metric.ball 0 (1 / 2)` with quantitative norm bound
`(3 + 2 * (4 / r) ^ α) * M`. -/
theorem memC1AlphaOn_and_c1AlphaNormOn_ball_half_of_finset_cover
    {α : ℝ≥0} {u : E → F} {r M : ℝ} {t : Finset E}
    (hr₀ : 0 < r) (hM : 0 ≤ M)
    (hcov : Metric.ball (0 : E) (1 / 2) ⊆ ⋃ z ∈ t, Metric.ball z (r / 4))
    (hloc : ∀ z ∈ t, MemC1AlphaOn α u (Metric.ball z (r / 2)) ∧
      c1AlphaNormOn α u (Metric.ball z (r / 2)) ≤ M) :
    MemC1AlphaOn α u (Metric.ball (0 : E) (1 / 2)) ∧
      c1AlphaNormOn α u (Metric.ball (0 : E) (1 / 2)) ≤
        (3 + 2 * (4 / r) ^ (α : ℝ)) * M := by
  have hq : ∀ z : E, Metric.ball z (r / 4) ⊆ Metric.ball z (r / 2) := fun z ↦
    Metric.ball_subset_ball (by linarith)
  have hu_cd : ContDiffOn ℝ 1 u (Metric.ball (0 : E) (1 / 2)) := fun x hx ↦ by
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (hcov hx)
    exact ((hloc z hzt).1.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hq z hxz))).contDiffWithinAt
  have hu₀ : ∀ x ∈ Metric.ball (0 : E) (1 / 2), ‖u x‖ ≤ M := fun x hx ↦ by
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (hcov hx)
    exact (norm_le_c1AlphaNormOn (hloc z hzt).1.2 (hq z hxz)).trans (hloc z hzt).2
  have hu₁ : ∀ x ∈ Metric.ball (0 : E) (1 / 2), ‖fderiv ℝ u x‖ ≤ M := fun x hx ↦ by
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (hcov hx)
    exact (norm_fderiv_le_c1AlphaNormOn (hloc z hzt).1.2 (hq z hxz)).trans (hloc z hzt).2
  set K := (1 + 2 * (4 / r) ^ (α : ℝ)) * M
  have hu₂ : ∀ x ∈ Metric.ball (0 : E) (1 / 2), ∀ y ∈ Metric.ball (0 : E) (1 / 2),
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ K * ‖x - y‖ ^ (α : ℝ) := by
    intro x hx y hy
    by_cases hxy : ‖x - y‖ < r / 4
    · obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (hcov hx)
      have hyz : y ∈ Metric.ball z (r / 2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hxz' : ‖x - z‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hxz
        calc ‖y - z‖ = ‖(x - z) - (x - y)‖ := by abel_nf
          _ ≤ ‖x - z‖ + ‖x - y‖ := norm_sub_le _ _
          _ < r / 2 := by linarith
      refine ((norm_fderiv_sub_le_c1AlphaNormOn (hloc z hzt).1.2 (hq z hxz) hyz).trans
        (mul_le_mul_of_nonneg_right (hloc z hzt).2 (Real.rpow_nonneg (norm_nonneg _) _))).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
      have : 0 ≤ 2 * (4 / r) ^ (α : ℝ) * M := by positivity
      linarith [show K = M + 2 * (4 / r) ^ (α : ℝ) * M by ring]
    · push Not at hxy
      have hrpow : 1 ≤ (4 / r) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact Real.one_le_rpow (by rw [div_mul_eq_mul_div, one_le_div hr₀]; linarith) α.coe_nonneg
      calc ‖fderiv ℝ u x - fderiv ℝ u y‖
          ≤ 2 * M * 1 := by linarith [norm_sub_le (fderiv ℝ u x) (fderiv ℝ u y), hu₁ x hx, hu₁ y hy]
        _ ≤ 2 * M * ((4 / r) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ K * ‖x - y‖ ^ (α : ℝ) := by
            nlinarith [hM, Real.rpow_nonneg (norm_nonneg (x - y)) (α : ℝ),
              show K = M + 2 * M * (4 / r) ^ (α : ℝ) by ring]
  obtain ⟨hmem, hle⟩ := memC1AlphaOn_and_c1AlphaNormOn_le_of_bounds hu_cd hM hM
    (by positivity) hu₀ hu₁ hu₂
  exact ⟨hmem, hle.trans_eq (by ring)⟩

/-- Local-to-global `C^{1, α}` estimate on `Metric.ball 0 (1 / 2)` from uniform bounds on local
`r / 2` balls centered in `Metric.closedBall 0 (1 / 2)` via finite ball covering. -/
theorem memC1AlphaOn_and_c1AlphaNormOn_ball_half_of_local_balls [ProperSpace E]
    {α : ℝ≥0} {u : E → F} {r M : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hM : 0 ≤ M)
    (hloc : ∀ z ∈ Metric.closedBall (0 : E) (1 / 2),
      MemC1AlphaOn α u (Metric.ball z (r / 2)) ∧
        c1AlphaNormOn α u (Metric.ball z (r / 2)) ≤ M) :
    MemC1AlphaOn α u (Metric.ball (0 : E) (1 / 2)) ∧
      c1AlphaNormOn α u (Metric.ball (0 : E) (1 / 2)) ≤
        (3 + 2 * (4 / r) ^ (α : ℝ)) * M := by
  obtain ⟨t, ht_mem, ht_cov⟩ := exists_finset_ball_cover_closedBall_half (E := E) hr₀ hr₁
  exact memC1AlphaOn_and_c1AlphaNormOn_ball_half_of_finset_cover hr₀ hM
    (Metric.ball_subset_closedBall.trans ht_cov) fun z hz ↦ hloc z (ht_mem z hz).1

end CoveringGluing

/-! ### Caffarelli's geometric affine hyperplane approximation theorem -/

section GeometricAffineApprox

/-- Quantitative step constant `8 / ρ` bounding consecutive linear slopes `‖b (k + 1) - b k‖` in
geometric affine approximation. -/
def affineApproxStepConst (ρ : ℝ) : ℝ := 8 / ρ

/-- Unfolding formula for `affineApproxStepConst`. -/
theorem affineApproxStepConst_def (ρ : ℝ) : affineApproxStepConst ρ = 8 / ρ := by rfl

/-- Positivity of `affineApproxStepConst ρ` for `0 < ρ`. -/
theorem affineApproxStepConst_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < affineApproxStepConst ρ :=
  div_pos (by norm_num) hρ

/-- Quantitative gradient proximity constant `8 / (ρ * (1 - ρ ^ α))` depending only on `(ρ, α)`. -/
def affineApproxGradConst (ρ α : ℝ) : ℝ := 8 / (ρ * (1 - ρ ^ α))

/-- Unfolding formula for `affineApproxGradConst`. -/
theorem affineApproxGradConst_def (ρ α : ℝ) :
    affineApproxGradConst ρ α = 8 / (ρ * (1 - ρ ^ α)) := by rfl

/-- Positivity of `affineApproxGradConst ρ α` for `0 < ρ < 1` and `0 < α`. -/
theorem affineApproxGradConst_pos {ρ α : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hα : 0 < α) :
    0 < affineApproxGradConst ρ α :=
  div_pos (by norm_num) (mul_pos hρ₀ (by linarith [Real.rpow_lt_one hρ₀.le hρ₁ hα]))

/-- Quantitative Taylor remainder constant `(2 + affineApproxGradConst ρ α) * (ρ⁻¹) ^ (1 + α)`
depending only on `(ρ, α)`. -/
def affineApproxTaylorConst (ρ α : ℝ) : ℝ :=
  (2 + affineApproxGradConst ρ α) * (ρ⁻¹) ^ (1 + α)

/-- Unfolding formula for `affineApproxTaylorConst`. -/
theorem affineApproxTaylorConst_def (ρ α : ℝ) :
    affineApproxTaylorConst ρ α = (2 + affineApproxGradConst ρ α) * (ρ⁻¹) ^ (1 + α) := by rfl

/-- Positivity of `affineApproxTaylorConst ρ α` for `0 < ρ < 1` and `0 < α`. -/
theorem affineApproxTaylorConst_pos {ρ α : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hα : 0 < α) :
    0 < affineApproxTaylorConst ρ α :=
  mul_pos (by linarith [affineApproxGradConst_pos hρ₀ hρ₁ hα])
    (Real.rpow_pos_of_pos (inv_pos.mpr hρ₀) _)

/-- Quantitative Campanato–Caffarelli `C^{1, α}` norm constant depending only on `(ρ, α)`. -/
def c1AlphaAffineApproxConst (ρ : ℝ) (α : ℝ≥0) : ℝ :=
  25 + 25 * affineApproxGradConst ρ (α : ℝ) + 27 * affineApproxTaylorConst ρ (α : ℝ)

/-- Unfolding formula for `c1AlphaAffineApproxConst`. -/
theorem c1AlphaAffineApproxConst_def (ρ : ℝ) (α : ℝ≥0) :
    c1AlphaAffineApproxConst ρ α =
      25 + 25 * affineApproxGradConst ρ (α : ℝ) + 27 * affineApproxTaylorConst ρ (α : ℝ) := by rfl

/-- Lower bound `1 ≤ c1AlphaAffineApproxConst ρ α` for `0 < ρ < 1` and `0 < α`. -/
theorem one_le_c1AlphaAffineApproxConst {ρ : ℝ} {α : ℝ≥0}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hα₀ : 0 < (α : ℝ)) :
    1 ≤ c1AlphaAffineApproxConst ρ α := by
  rw [c1AlphaAffineApproxConst_def]
  linarith [affineApproxGradConst_pos hρ₀ hρ₁ hα₀, affineApproxTaylorConst_pos hρ₀ hρ₁ hα₀]

private lemma norm_le_of_forall_unit_inner_le {N : ℕ} (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N)} {B : ℝ}
    (h : ∀ e : EuclideanSpace ℝ (Fin N), ‖e‖ = 1 → |⟪v, e⟫_ℝ| ≤ B) :
    ‖v‖ ≤ B := by
  by_cases hv : v = 0
  · subst hv
    let i₀ : Fin N := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).1 i₀
    simpa using h e₀ he₀
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : EuclideanSpace ℝ (Fin N) := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have habs : |⟪v, e⟫_ℝ| = ‖v‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
        inv_mul_cancel₀ hv_pos.ne', one_mul, abs_of_pos hv_pos]
    exact habs ▸ h e he

private lemma mul_pow_rpow {R ρ β : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (k : ℕ) :
    (R * ρ ^ k) ^ β = R ^ β * (ρ ^ β) ^ k := by
  rw [Real.mul_rpow hR (pow_nonneg hρ k), ← Real.rpow_natCast ρ k, ← Real.rpow_mul hρ,
    mul_comm (k : ℝ) β, Real.rpow_mul hρ, Real.rpow_natCast]

/-- Evaluating geometric affine approximations at `x = x₀` bounds consecutive constant terms
`|a (k + 1) - a k| ≤ 2 * M * (R * ρ ^ k) ^ (1 + α)`. -/
theorem abs_sub_le_of_geometric_affine_approx
    {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {ρ α M R : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hα : 0 < α) (hM : 0 ≤ M) (hR : 0 < R)
    {a : ℕ → ℝ} {b : ℕ → EuclideanSpace ℝ (Fin N)}
    (happrox : ∀ k : ℕ, ∀ x ∈ Metric.ball x₀ (R * ρ ^ k),
      |u x - (a k + ⟪b k, x - x₀⟫_ℝ)| ≤ M * (R * ρ ^ k) ^ (1 + α))
    (k : ℕ) :
    |a (k + 1) - a k| ≤ 2 * M * (R * ρ ^ k) ^ (1 + α) := by
  have hk0 : |u x₀ - a k| ≤ M * (R * ρ ^ k) ^ (1 + α) := by
    simpa using happrox k x₀ (Metric.mem_ball_self (mul_pos hR (pow_pos hρ₀ k)))
  have hk1 : |u x₀ - a (k + 1)| ≤ M * (R * ρ ^ (k + 1)) ^ (1 + α) := by
    simpa using happrox (k + 1) x₀ (Metric.mem_ball_self (mul_pos hR (pow_pos hρ₀ (k + 1))))
  have hr_le : R * ρ ^ (k + 1) ≤ R * ρ ^ k := by
    rw [pow_succ, ← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hρ₁.le
  have hrpow_le : (R * ρ ^ (k + 1)) ^ (1 + α) ≤ (R * ρ ^ k) ^ (1 + α) :=
    Real.rpow_le_rpow (by positivity) hr_le (by linarith)
  calc |a (k + 1) - a k|
      ≤ |u x₀ - a k| + |u x₀ - a (k + 1)| := by
        rw [show a (k + 1) - a k = (u x₀ - a k) - (u x₀ - a (k + 1)) by ring]
        exact abs_sub _ _
    _ ≤ 2 * M * (R * ρ ^ k) ^ (1 + α) := by nlinarith

/-- Evaluating geometric affine approximations along `(1 / 2 * R * ρ ^ (k + 1)) • e` for unit
vectors `e` bounds consecutive linear slopes `‖b (k + 1) - b k‖`. -/
theorem norm_sub_le_of_geometric_affine_approx
    {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {ρ α M R : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hα : 0 < α) (hM : 0 ≤ M) (hR : 0 < R)
    {a : ℕ → ℝ} {b : ℕ → EuclideanSpace ℝ (Fin N)}
    (happrox : ∀ k : ℕ, ∀ x ∈ Metric.ball x₀ (R * ρ ^ k),
      |u x - (a k + ⟪b k, x - x₀⟫_ℝ)| ≤ M * (R * ρ ^ k) ^ (1 + α))
    (k : ℕ) :
    ‖b (k + 1) - b k‖ ≤ affineApproxStepConst ρ * M * (R * ρ ^ k) ^ α := by
  refine norm_le_of_forall_unit_inner_le hN fun e he ↦ ?_
  set rk := R * ρ ^ k
  have hrk_pos : 0 < rk := mul_pos hR (pow_pos hρ₀ k)
  set s := (1 / 2 : ℝ) * (rk * ρ)
  have hs_pos : 0 < s := by positivity
  let x : EuclideanSpace ℝ (Fin N) := x₀ + s • e
  have hsub : x - x₀ = s • e := add_sub_cancel_left x₀ (s • e)
  have hnorm_sub : ‖x - x₀‖ = s := by
    rw [hsub, norm_smul, Real.norm_of_nonneg hs_pos.le, he, mul_one]
  have hx_k1 : x ∈ Metric.ball x₀ (R * ρ ^ (k + 1)) := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm_sub, pow_succ, ← mul_assoc]
    change (1 / 2 : ℝ) * (rk * ρ) < rk * ρ; linarith [mul_pos hrk_pos hρ₀]
  have hr_le : R * ρ ^ (k + 1) ≤ rk := by
    rw [pow_succ, ← mul_assoc]; exact mul_le_of_le_one_right hrk_pos.le hρ₁.le
  have h1 := happrox k x (Metric.ball_subset_ball hr_le hx_k1)
  have h2 := happrox (k + 1) x hx_k1
  have ha := abs_sub_le_of_geometric_affine_approx hρ₀ hρ₁ hα hM hR happrox k
  have hrpow_le : (R * ρ ^ (k + 1)) ^ (1 + α) ≤ rk ^ (1 + α) :=
    Real.rpow_le_rpow (by positivity) hr_le (by linarith)
  have hinner_s : s * |⟪b (k + 1) - b k, e⟫_ℝ| ≤ 4 * M * rk ^ (1 + α) := by
    have lhs_eq : |⟪b (k + 1) - b k, x - x₀⟫_ℝ| = s * |⟪b (k + 1) - b k, e⟫_ℝ| := by
      rw [hsub, inner_smul_right, abs_mul, abs_of_pos hs_pos]
    have hid : ⟪b (k + 1) - b k, x - x₀⟫_ℝ =
        (u x - (a k + ⟪b k, x - x₀⟫_ℝ)) - (u x - (a (k + 1) + ⟪b (k + 1), x - x₀⟫_ℝ)) -
          (a (k + 1) - a k) := by rw [inner_sub_left]; ring
    rw [← lhs_eq, hid]
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_; nlinarith
  have hrhs_eq : 4 * M * rk ^ (1 + α) = s * (affineApproxStepConst ρ * M * rk ^ α) := by
    rw [Real.rpow_add hrk_pos 1 α, Real.rpow_one, affineApproxStepConst_def]
    have hρ_ne : ρ ≠ 0 := hρ₀.ne'; simp only [s]; field_simp [hρ_ne]; ring
  exact le_of_mul_le_mul_left (hinner_s.trans_eq hrhs_eq) hs_pos

/-- Pointwise differentiability and quantitative `C^{1, α}` Taylor remainder from geometric affine
hyperplane approximations at scales `R * ρ ^ k`. -/
theorem hasGradientAt_of_geometric_affine_approx
    {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {ρ α M R : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hα : 0 < α) (hM : 0 ≤ M) (hR : 0 < R)
    {a : ℕ → ℝ} {b : ℕ → EuclideanSpace ℝ (Fin N)}
    (happrox : ∀ k : ℕ, ∀ x ∈ Metric.ball x₀ (R * ρ ^ k),
      |u x - (a k + ⟪b k, x - x₀⟫_ℝ)| ≤ M * (R * ρ ^ k) ^ (1 + α)) :
    Tendsto a Filter.atTop (𝓝 (u x₀)) ∧
      (∃ g : EuclideanSpace ℝ (Fin N), Tendsto b Filter.atTop (𝓝 g) ∧ HasGradientAt u g x₀) ∧
      ‖∇ u x₀ - b 0‖ ≤ affineApproxGradConst ρ α * M * R ^ α ∧
      ∀ r ∈ Set.Ioc 0 R, ∀ x ∈ Metric.ball x₀ r,
        |u x - u x₀ - ⟪∇ u x₀, x - x₀⟫_ℝ| ≤
          affineApproxTaylorConst ρ α * M * r ^ (1 + α) := by
  have ha_pt : ∀ k : ℕ, |u x₀ - a k| ≤ M * (R * ρ ^ k) ^ (1 + α) := fun k ↦ by
    simpa using happrox k x₀ (Metric.mem_ball_self (mul_pos hR (pow_pos hρ₀ k)))
  have ha_tendsto : Tendsto a atTop (𝓝 (u x₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow_zero : Tendsto (fun k : ℕ ↦ M * R ^ (1 + α) * (ρ ^ (1 + α)) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hρ₀.le _)
        (Real.rpow_lt_one hρ₀.le hρ₁ (by linarith))).const_mul (M * R ^ (1 + α))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_zero
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (ha_pt k).trans_eq (by rw [mul_pow_rpow hR.le hρ₀.le, ← mul_assoc])
  have hρα_lt : ρ ^ α < 1 := Real.rpow_lt_one hρ₀.le hρ₁ hα
  have h1_sub_pos : 0 < 1 - ρ ^ α := by linarith
  set Cb := affineApproxStepConst ρ * M * R ^ α
  have hb_dist : ∀ k : ℕ, dist (b k) (b (k + 1)) ≤ Cb * (ρ ^ α) ^ k := fun k ↦ by
    rw [dist_comm, dist_eq_norm]
    exact (norm_sub_le_of_geometric_affine_approx hN hρ₀ hρ₁ hα hM hR happrox k).trans_eq
      (by simp only [Cb, mul_pow_rpow hR.le hρ₀.le, mul_assoc])
  obtain ⟨g, hg_tendsto⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (ρ ^ α) Cb hρα_lt hb_dist)
  have hg_tail : ∀ k : ℕ, ‖g - b k‖ ≤ affineApproxGradConst ρ α * M * (R * ρ ^ k) ^ α := fun k ↦ by
    have hdist := dist_le_of_le_geometric_of_tendsto (ρ ^ α) Cb hρα_lt hb_dist hg_tendsto k
    rw [dist_comm, dist_eq_norm] at hdist
    refine hdist.trans_eq ?_
    simp only [Cb, mul_pow_rpow hR.le hρ₀.le, affineApproxGradConst_def, affineApproxStepConst_def]
    have hρ_ne : ρ ≠ 0 := hρ₀.ne'
    have hsub_ne : 1 - ρ ^ α ≠ 0 := h1_sub_pos.ne'
    field_simp [hρ_ne, hsub_ne]
  have htaylor_g : ∀ r ∈ Set.Ioc 0 R, ∀ x ∈ Metric.ball x₀ r,
      |u x - u x₀ - ⟪g, x - x₀⟫_ℝ| ≤ affineApproxTaylorConst ρ α * M * r ^ (1 + α) := by
    intro r ⟨hr_pos, hr_le_R⟩ x hx_ball
    have hex : ∃ m : ℕ, R * ρ ^ m < r := by
      have ht : Tendsto (fun m : ℕ ↦ R * ρ ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).const_mul R
      exact (ht.eventually (gt_mem_nhds hr_pos)).exists
    classical
    let m := Nat.find hex
    have hm_spec : R * ρ ^ m < r := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero, mul_one] at hm_spec; linarith
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    set rk := R * ρ ^ k
    have hrk_pos : 0 < rk := mul_pos hR (pow_pos hρ₀ k)
    have hr_le_rk : r ≤ rk := by
      have hnot : ¬ rk < r := Nat.find_min hex (show k < m by omega); linarith
    have hrk_le_inv : rk ≤ ρ⁻¹ * r := by
      rw [hk_eq, pow_succ, ← mul_assoc] at hm_spec; exact (le_inv_mul_iff₀ hρ₀).mpr (by linarith)
    have hx_rk : x ∈ Metric.ball x₀ rk := Metric.ball_subset_ball hr_le_rk hx_ball
    have hcs : |⟪g - b k, x - x₀⟫_ℝ| ≤ affineApproxGradConst ρ α * M * rk ^ (1 + α) := by
      calc |⟪g - b k, x - x₀⟫_ℝ| ≤ ‖g - b k‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (affineApproxGradConst ρ α * M * rk ^ α) * rk :=
            mul_le_mul (hg_tail k) (Metric.mem_ball.mp hx_rk).le (norm_nonneg _)
              (mul_nonneg (mul_nonneg (affineApproxGradConst_pos hρ₀ hρ₁ hα).le hM)
                (Real.rpow_nonneg hrk_pos.le α))
        _ = affineApproxGradConst ρ α * M * rk ^ (1 + α) := by
            rw [Real.rpow_add hrk_pos 1 α, Real.rpow_one]; ring
    have hrk_rpow : rk ^ (1 + α) ≤ (ρ⁻¹) ^ (1 + α) * r ^ (1 + α) :=
      (Real.rpow_le_rpow hrk_pos.le hrk_le_inv (by linarith)).trans_eq
        (Real.mul_rpow (inv_nonneg.mpr hρ₀.le) hr_pos.le)
    rw [show u x - u x₀ - ⟪g, x - x₀⟫_ℝ =
        (u x - (a k + ⟪b k, x - x₀⟫_ℝ)) - (u x₀ - a k) - ⟪g - b k, x - x₀⟫_ℝ by
      rw [inner_sub_left]; ring]
    calc |(u x - (a k + ⟪b k, x - x₀⟫_ℝ)) - (u x₀ - a k) - ⟪g - b k, x - x₀⟫_ℝ|
        ≤ (2 + affineApproxGradConst ρ α) * M * rk ^ (1 + α) := by
          have htri := (abs_sub (u x - (a k + ⟪b k, x - x₀⟫_ℝ) - (u x₀ - a k))
            ⟪g - b k, x - x₀⟫_ℝ).trans (add_le_add (abs_sub _ _) le_rfl)
          linarith [happrox k x hx_rk, ha_pt k, hcs]
      _ ≤ (2 + affineApproxGradConst ρ α) * M * ((ρ⁻¹) ^ (1 + α) * r ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hrk_rpow
            (mul_nonneg (by linarith [affineApproxGradConst_pos hρ₀ hρ₁ hα]) hM)
      _ = affineApproxTaylorConst ρ α * M * r ^ (1 + α) := by
          rw [affineApproxTaylorConst_def]; ring
  have hg_grad : HasGradientAt u g x₀ := by
    rw [hasGradientAt_iff_tendsto]
    set K := 2 ^ (1 + α) * affineApproxTaylorConst ρ α * M
    have hupper : Tendsto (fun x ↦ K * ‖x - x₀‖ ^ α) (𝓝 x₀) (𝓝 0) := by
      have hsub : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 ‖x₀ - x₀‖) :=
        (tendsto_id.sub tendsto_const_nhds).norm
      have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
        simpa using hsub
      have hrp := h0.rpow_const (Or.inr hα.le); rw [Real.zero_rpow hα.ne'] at hrp
      simpa using hrp.const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hR)] with x hx
    by_cases hxx₀ : x = x₀
    · subst hxx₀; simp [Real.zero_rpow hα.ne']
    · set d := ‖x - x₀‖
      have hd_pos : 0 < d := norm_sub_pos_iff.mpr hxx₀
      have hd_lt : d < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm, d] using hx
      have ht := htaylor_g (2 * d) ⟨by linarith, by linarith⟩ x
        (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
      rw [Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hd_pos.le)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) hd_pos.le, Real.rpow_add hd_pos 1 α, Real.rpow_one]
      simp only [K]; field_simp [hd_pos.ne']
  have hgrad_eq : ∇ u x₀ = g := hg_grad.gradient
  exact ⟨ha_tendsto, ⟨g, hg_tendsto, hg_grad⟩, hgrad_eq ▸ by simpa using hg_tail 0,
    fun r hr x hx ↦ hgrad_eq ▸ htaylor_g r hr x hx⟩

private lemma norm_gradient_sub_le_of_taylor_ball
    {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {α M C₁ C₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : 0 ≤ M) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hgrad_bdd : ∀ z ∈ Metric.ball x₀ (3 / 4), ‖∇ u z‖ ≤ (1 + C₁) * M)
    (htay : ∀ z ∈ Metric.ball x₀ (3 / 4), ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ w ∈ Metric.ball z r,
      |u w - u z - ⟪∇ u z, w - z⟫_ℝ| ≤ C₂ * M * r ^ (1 + α))
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)}
    (hz₁ : z₁ ∈ Metric.ball x₀ (3 / 4)) (hz₂ : z₂ ∈ Metric.ball x₀ (3 / 4)) :
    ‖∇ u z₁ - ∇ u z₂‖ ≤ (24 * (1 + C₁) + 27 * C₂) * M * ‖z₁ - z₂‖ ^ α := by
  set Ch := 24 * (1 + C₁) + 27 * C₂
  set d := ‖z₁ - z₂‖
  by_cases hd0 : d = 0
  · have hz_eq : z₁ = z₂ := sub_eq_zero.mp (norm_eq_zero.mp hd0)
    subst hz_eq; simp [d, Real.zero_rpow hα₀.ne']
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    by_cases hd_small : d ≤ 1 / 12
    · have hdiff_le : ‖∇ u z₁ - ∇ u z₂‖ ≤ 27 * C₂ * M * d ^ α := by
        refine norm_le_of_forall_unit_inner_le hN fun e he ↦ ?_
        let w : EuclideanSpace ℝ (Fin N) := z₁ + d • e
        have hw_sub_z1 : w - z₁ = d • e := add_sub_cancel_left z₁ (d • e)
        have hw_z1 : w ∈ Metric.ball z₁ (2 * d) := by
          rw [Metric.mem_ball, dist_eq_norm, hw_sub_z1, norm_smul, Real.norm_of_nonneg hd_pos.le,
            he, mul_one]; linarith
        have hw_z2 : w ∈ Metric.ball z₂ (3 * d) := by
          rw [Metric.mem_ball, dist_eq_norm]
          calc ‖w - z₂‖ = ‖(z₁ - z₂) + d • e‖ := by simp [w, add_sub_right_comm]
            _ ≤ ‖z₁ - z₂‖ + ‖d • e‖ := norm_add_le _ _
            _ = d + d := by rw [norm_smul, Real.norm_of_nonneg hd_pos.le, he, mul_one]
            _ < 3 * d := by linarith
        have hz1_z2 : z₁ ∈ Metric.ball z₂ (2 * d) := by rw [Metric.mem_ball, dist_eq_norm]; linarith
        have ht1 := htay z₁ hz₁ (2 * d) ⟨by linarith, by linarith⟩ w hw_z1
        have ht2 := htay z₂ hz₂ (3 * d) ⟨by linarith, by linarith⟩ w hw_z2
        have ht3 := htay z₂ hz₂ (2 * d) ⟨by linarith, by linarith⟩ z₁ hz1_z2
        rw [hw_sub_z1] at ht1
        have hid : ⟪∇ u z₁ - ∇ u z₂, d • e⟫_ℝ =
            (u w - u z₂ - ⟪∇ u z₂, w - z₂⟫_ℝ) - (u w - u z₁ - ⟪∇ u z₁, d • e⟫_ℝ) -
              (u z₁ - u z₂ - ⟪∇ u z₂, z₁ - z₂⟫_ℝ) := by
          have hlin : ⟪∇ u z₂, w - z₂⟫_ℝ - ⟪∇ u z₂, z₁ - z₂⟫_ℝ = ⟪∇ u z₂, d • e⟫_ℝ := by
            rw [← inner_sub_right, show (w - z₂) - (z₁ - z₂) = d • e by simp [w]]
          rw [inner_sub_left, ← hlin]; ring
        have h2_le_3 : (2 * d) ^ (1 + α) ≤ (3 * d) ^ (1 + α) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have h3_pow : (3 : ℝ) ^ (1 + α) ≤ 9 := by
          calc (3 : ℝ) ^ (1 + α)
              ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 9 := by norm_num
        have hsum_err : d * |⟪∇ u z₁ - ∇ u z₂, e⟫_ℝ| ≤ d * (27 * C₂ * M * d ^ α) := by
          have hlhs : |⟪∇ u z₁ - ∇ u z₂, d • e⟫_ℝ| = d * |⟪∇ u z₁ - ∇ u z₂, e⟫_ℝ| := by
            rw [inner_smul_right, abs_mul, abs_of_pos hd_pos]
          rw [← hlhs, hid]
          calc |(u w - u z₂ - ⟪∇ u z₂, w - z₂⟫_ℝ) - (u w - u z₁ - ⟪∇ u z₁, d • e⟫_ℝ) -
                  (u z₁ - u z₂ - ⟪∇ u z₂, z₁ - z₂⟫_ℝ)|
              ≤ 3 * C₂ * M * (3 * d) ^ (1 + α) := by
                refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
                nlinarith [mul_nonneg hC₂.le hM]
            _ = 3 * (3 : ℝ) ^ (1 + α) * (C₂ * M * (d * d ^ α)) := by
                rw [Real.mul_rpow (by norm_num) hd_pos.le, Real.rpow_add hd_pos 1 α, Real.rpow_one]
                ring
            _ ≤ 3 * 9 * (C₂ * M * (d * d ^ α)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3_pow (by norm_num))
                  (by positivity)
            _ = d * (27 * C₂ * M * d ^ α) := by ring
        exact le_of_mul_le_mul_left hsum_err hd_pos
      refine hdiff_le.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_pos.le _))
      have : 0 ≤ 24 * (1 + C₁) * M := by positivity
      linarith [show Ch * M = 24 * (1 + C₁) * M + 27 * C₂ * M by ring]
    · push Not at hd_small
      have hrpow : 1 ≤ (12 : ℝ) ^ α * d ^ α := by
        rw [← Real.mul_rpow (by norm_num) hd_pos.le]
        exact Real.one_le_rpow (by linarith) hα₀.le
      have h12_le : (12 : ℝ) ^ α ≤ 12 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁.le).trans_eq (Real.rpow_one 12)
      calc ‖∇ u z₁ - ∇ u z₂‖
          ≤ 2 * (1 + C₁) * M * 1 := by
            linarith [norm_sub_le (∇ u z₁) (∇ u z₂), hgrad_bdd z₁ hz₁, hgrad_bdd z₂ hz₂]
        _ ≤ 2 * (1 + C₁) * M * ((12 : ℝ) ^ α * d ^ α) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ 2 * (1 + C₁) * M * (12 * d ^ α) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h12_le (Real.rpow_nonneg hd_pos.le _)) (by positivity)
        _ = 24 * (1 + C₁) * M * d ^ α := by ring
        _ ≤ Ch * M * d ^ α := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_pos.le _)
            have : 0 ≤ 27 * C₂ * M := by positivity
            linarith [show Ch * M = 24 * (1 + C₁) * M + 27 * C₂ * M by ring]

/-- Campanato–Caffarelli uniform `C^{1, α}` theorem on balls: uniform geometric affine hyperplane
approximations centered at every `z ∈ Metric.ball x₀ (3 / 4)` imply `ContDiffOn ℝ 1 u` on
`Metric.ball x₀ (3 / 4)` and quantitative `C^{1, α}` regularity on `Metric.ball x₀ (1 / 2)` with a
constant depending only on `(ρ, α)` and independent of `N`. -/
theorem memC1AlphaOn_and_c1AlphaNormOn_le_of_geometric_affine_approx
    {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {ρ : ℝ} {α : ℝ≥0} {M₀ M : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hu_bdd : ∀ x ∈ Metric.ball x₀ 1, |u x| ≤ M₀)
    (happrox : ∀ z ∈ Metric.ball x₀ (3 / 4),
      ∃ (a : ℕ → ℝ) (b : ℕ → EuclideanSpace ℝ (Fin N)),
        ‖b 0‖ ≤ M ∧ ∀ k : ℕ, ∀ x ∈ Metric.ball z ((1 / 4) * ρ ^ k),
          |u x - (a k + ⟪b k, x - z⟫_ℝ)| ≤ M * ((1 / 4) * ρ ^ k) ^ (1 + (α : ℝ))) :
    ContDiffOn ℝ 1 u (Metric.ball x₀ (3 / 4)) ∧
      MemC1AlphaOn α u (Metric.ball x₀ (1 / 2)) ∧
      c1AlphaNormOn α u (Metric.ball x₀ (1 / 2)) ≤
        c1AlphaAffineApproxConst ρ α * (M₀ + M) := by
  set C₁ := affineApproxGradConst ρ (α : ℝ)
  set C₂ := affineApproxTaylorConst ρ (α : ℝ)
  set B34 := Metric.ball x₀ (3 / 4)
  have hC₁_pos : 0 < C₁ := affineApproxGradConst_pos hρ₀ hρ₁ hα₀
  have hC₂_pos : 0 < C₂ := affineApproxTaylorConst_pos hρ₀ hρ₁ hα₀
  have hpt : ∀ z ∈ B34, HasGradientAt u (∇ u z) z ∧ ‖∇ u z‖ ≤ (1 + C₁) * M ∧
      ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ w ∈ Metric.ball z r,
        |u w - u z - ⟪∇ u z, w - z⟫_ℝ| ≤ C₂ * M * r ^ (1 + (α : ℝ)) := fun z hz ↦ by
    obtain ⟨a, b, hb0, hab⟩ := happrox z hz
    obtain ⟨_, ⟨g, _, hg_grad⟩, hg_b0, htay⟩ :=
      hasGradientAt_of_geometric_affine_approx hN hρ₀ hρ₁ hα₀ hM (by norm_num) hab
    have hq_le : (1 / 4 : ℝ) ^ (α : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα₀.le
    have hg_b0' : ‖∇ u z - b 0‖ ≤ C₁ * M * (1 / 4 : ℝ) ^ (α : ℝ) := hg_b0
    have hnorm_grad : ‖∇ u z‖ ≤ (1 + C₁) * M := by
      calc ‖∇ u z‖ ≤ ‖∇ u z - b 0‖ + ‖b 0‖ := by
            simpa [sub_add_cancel] using norm_add_le (∇ u z - b 0) (b 0)
        _ ≤ C₁ * M * (1 / 4 : ℝ) ^ (α : ℝ) + M := add_le_add hg_b0' hb0
        _ ≤ C₁ * M * 1 + M :=
            add_le_add (mul_le_mul_of_nonneg_left hq_le (mul_nonneg hC₁_pos.le hM)) le_rfl
        _ = (1 + C₁) * M := by ring
    exact ⟨hg_grad.gradient ▸ hg_grad, hnorm_grad, htay⟩
  set Ch := 24 * (1 + C₁) + 27 * C₂
  have hgrad_holder : ∀ z₁ ∈ B34, ∀ z₂ ∈ B34,
      ‖∇ u z₁ - ∇ u z₂‖ ≤ Ch * M * ‖z₁ - z₂‖ ^ (α : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦
    norm_gradient_sub_le_of_taylor_ball hN hα₀ hα₁ hM hC₁_pos hC₂_pos
      (fun z hz ↦ (hpt z hz).2.1) (fun z hz ↦ (hpt z hz).2.2) hz₁ hz₂
  have hfderiv_norm : ∀ z, ‖fderiv ℝ u z‖ = ‖∇ u z‖ := fun z ↦ by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  have hfderiv_sub : ∀ z₁ z₂, ‖fderiv ℝ u z₁ - fderiv ℝ u z₂‖ = ‖∇ u z₁ - ∇ u z₂‖ := fun z₁ z₂ ↦ by
    rw [← toDual_gradient, ← toDual_gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  have hfderiv_cont_34 : ContinuousOn (fderiv ℝ u) B34 := by
    have hb : eHolderSeminormOn α (fderiv ℝ u) B34 ≤ ENNReal.ofReal (Ch * M) :=
      eHolderSeminormOn_le_of_le_mul_rpow (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, hfderiv_sub]; exact hgrad_holder z₁ hz₁ z₂ hz₂
    exact (holderOnWith_toNNReal_of_lt_top
      (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)).continuousOn (NNReal.coe_pos.mp hα₀)
  have hu_cd_34 : ContDiffOn ℝ 1 u B34 := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    exact ⟨fun z hz ↦ (hpt z hz).1.differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.mpr hfderiv_cont_34⟩
  have h12_34 : Metric.ball x₀ (1 / 2) ⊆ B34 := Metric.ball_subset_ball (by norm_num)
  have h12_1 : Metric.ball x₀ (1 / 2) ⊆ Metric.ball x₀ 1 := Metric.ball_subset_ball (by norm_num)
  obtain ⟨hmem_12, hnorm_12⟩ := memC1AlphaOn_and_c1AlphaNormOn_le_of_bounds
    (M₀ := M₀) (M₁ := (1 + C₁) * M) (M₂ := Ch * M)
    (hu_cd_34.mono h12_34) hM₀ (by positivity) (by positivity)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hu_bdd x (h12_1 hx))
    (fun x hx ↦ by rw [hfderiv_norm]; exact (hpt x (h12_34 hx)).2.1)
    (fun x hx y hy ↦ by rw [hfderiv_sub]; exact hgrad_holder x (h12_34 hx) y (h12_34 hy))
  refine ⟨hu_cd_34, hmem_12, hnorm_12.trans ?_⟩
  rw [c1AlphaAffineApproxConst_def]
  nlinarith [hC₁_pos.le, hC₂_pos.le, show Ch = 24 * (1 + C₁) + 27 * C₂ from rfl]

end GeometricAffineApprox

/-! ### Benchmark positive and negative witnesses -/

section Witnesses

/-- Positive benchmark witness: `x ↦ ‖x‖ ^ 2` belongs to `C^{1, 1/2}` on the unit ball of
`EuclideanSpace ℝ (Fin 1)`. -/
theorem memC1AlphaOn_norm_sq_ball :
    MemC1AlphaOn (1 / 2) (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  set B1 := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
  refine (memC1AlphaOn_and_c1AlphaNormOn_le_of_bounds ((contDiff_norm_sq ℝ).contDiffOn (s := B1))
    (M₀ := 1) (M₁ := 2) (M₂ := 4) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_).1
  · intro x hx
    have hx1 : ‖x‖ < 1 := by simpa [B1, Metric.mem_ball, dist_zero_right] using hx
    rw [Real.norm_of_nonneg (sq_nonneg ‖x‖)]; nlinarith [norm_nonneg x]
  · intro x hx
    have hx1 : ‖x‖ < 1 := by simpa [B1, Metric.mem_ball, dist_zero_right] using hx
    rw [fderiv_norm_sq_apply, two_smul]
    calc ‖innerSL ℝ x + innerSL ℝ x‖ ≤ ‖innerSL ℝ x‖ + ‖innerSL ℝ x‖ := norm_add_le _ _
      _ ≤ 2 := by rw [innerSL_apply_norm]; linarith
  · intro x hx y hy
    have hx1 : ‖x‖ < 1 := by simpa [B1, Metric.mem_ball, dist_zero_right] using hx
    have hy1 : ‖y‖ < 1 := by simpa [B1, Metric.mem_ball, dist_zero_right] using hy
    have hxy_le : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
    have hfd_sub : ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) x -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) y‖ ≤ 2 * ‖x - y‖ := by
      rw [fderiv_norm_sq_apply, fderiv_norm_sq_apply, ← smul_sub, ← map_sub, two_smul]
      exact (norm_add_le _ _).trans_eq (by rw [innerSL_apply_norm]; ring)
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num]
    refine hfd_sub.trans ?_
    by_cases hd : ‖x - y‖ = 0
    · simp [hd]
    · have hd_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      have hhalf_le : ‖x - y‖ ^ (1 / 2 : ℝ) ≤ 2 :=
        ((Real.rpow_le_rpow hd_pos.le hxy_le (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))).trans_eq (Real.rpow_one 2)
      have hsplit : ‖x - y‖ = ‖x - y‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hd_pos]; norm_num
      conv_lhs => rw [hsplit]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hhalf_le (Real.rpow_nonneg hd_pos.le _))
        (by norm_num)).trans_eq (by ring)

/-- Non-triviality benchmark witness: the `C^{1, 1/2}` norm of `x ↦ ‖x‖ ^ 2` on the unit ball of
`EuclideanSpace ℝ (Fin 1)` is strictly positive. -/
theorem c1AlphaNormOn_norm_sq_ball_pos :
    0 < c1AlphaNormOn (1 / 2) (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0, mul_one]
  have hx₀_mem : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]; norm_num
  have hle := norm_le_c1AlphaNormOn memC1AlphaOn_norm_sq_ball.2 hx₀_mem
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < ‖(1 / 2 : ℝ) ^ 2‖) (hx₀_norm ▸ hle)

/-- Negative benchmark witness: `x ↦ ‖x‖` does not belong to `C^{1, 1/2}` on the unit ball of
`EuclideanSpace ℝ (Fin 1)`. -/
theorem not_memC1AlphaOn_norm_ball :
    ¬ MemC1AlphaOn (1 / 2) (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro hmem
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  exact not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 1))
    ((hmem.1.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem))

end Witnesses

end EllipticRegularity
