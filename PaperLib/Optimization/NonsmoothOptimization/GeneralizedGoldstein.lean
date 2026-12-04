module

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Projected Gradient Mapping and Generalized Goldstein Stationarity

This module develops the projected gradient mapping and generalized Goldstein stationarity for
constrained nonsmooth optimization on a complete real inner product space `H`. Given a feasible set
`Θ ⊆ H`, a base point `x : H`, a subgradient or search direction `g : H`, and a step size `η : ℝ`,
the projected gradient mapping is
$$
  G_{Θ, η}(x, g) = η^{-1} \bigl(x - \mathrm{proj}_Θ(x - η g)\bigr),
$$
where the metric projection is `Optimization.metricProj`. For a function `f : H → ℝ` and smoothing
radius `ρ : ℝ`, the generalized Goldstein residual at `x` is the infimum of `‖G_{Θ, η}(x, g)‖` over
the Goldstein `ρ`-subdifferential `goldsteinSubdiff f ρ x`, and `x` is `(ε, ρ, η)`-generalized
Goldstein stationary if `η > 0`, `x ∈ Θ`, and some `g ∈ goldsteinSubdiff f ρ x` satisfies
`‖G_{Θ, η}(x, g)‖ ≤ ε`.

## Main definitions

* `NonsmoothOptimization.gradientMapping`: the projected gradient mapping
  `η⁻¹ • (x - Optimization.metricProj Θ (x - η • g))`.
* `NonsmoothOptimization.generalizedGoldsteinResidual`: the infimum of `‖gradientMapping Θ x g η‖`
  over `g ∈ goldsteinSubdiff f ρ x`.
* `NonsmoothOptimization.IsGeneralizedGoldsteinStationary`: constrained `(ε, ρ, η)`-generalized
  Goldstein stationarity (requiring `0 < η`).

## Main results

* `NonsmoothOptimization.norm_gradientMapping_le_norm`,
  `NonsmoothOptimization.norm_gradientMapping_sub_le`: non-expansiveness bounds in the direction.
* `NonsmoothOptimization.norm_gradientMapping_antitone_step`: monotonicity of the gradient mapping
  norm as a function of the step size `η > 0` on closed convex sets.
* `NonsmoothOptimization.norm_gradientMapping_sq_le_inner`: variational descent inequality
  `‖G_{Θ, η}(x, g)‖^2 ≤ ⟪g, G_{Θ, η}(x, g)⟫_ℝ`.
* `NonsmoothOptimization.isGeneralizedGoldsteinStationary_univ_iff`: equivalence with unconstrained
  approximate Goldstein stationarity when `Θ = Set.univ` and `0 < η`.
* `NonsmoothOptimization.IsApproxGoldsteinStationary.isGeneralizedGoldsteinStationary`:
  unconstrained Goldstein stationarity implies constrained generalized Goldstein stationarity.
* Concrete positive and negative witnesses on one-dimensional constrained linear objectives, and
  rejection of nonpositive step sizes (`not_isGeneralizedGoldsteinStationary_of_nonpos`).
-/

public section

open scoped InnerProductSpace

namespace NonsmoothOptimization

/-! ### Projected gradient mapping -/

section GradientMapping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The projected gradient mapping `η⁻¹ • (x - Optimization.metricProj Θ (x - η • g))` associated
with a constraint set `Θ`, point `x`, direction `g`, and step size `η`. -/
noncomputable def gradientMapping (Θ : Set H) (x g : H) (η : ℝ) : H :=
  η⁻¹ • (x - Optimization.metricProj Θ (x - η • g))

/-- Unapplied definitional unfolding of `NonsmoothOptimization.gradientMapping`. -/
theorem gradientMapping_def (Θ : Set H) (x g : H) :
    gradientMapping Θ x g =
      fun η ↦ η⁻¹ • (x - Optimization.metricProj Θ (x - η • g)) := by
  rfl

/-- Pointwise evaluation formula for `NonsmoothOptimization.gradientMapping`. -/
@[simp]
theorem gradientMapping_apply (Θ : Set H) (x g : H) (η : ℝ) :
    gradientMapping Θ x g η = η⁻¹ • (x - Optimization.metricProj Θ (x - η • g)) := by
  rfl

/-- At step size `η = 0`, the projected gradient mapping vanishes. -/
theorem gradientMapping_zero_step (Θ : Set H) (x g : H) :
    gradientMapping Θ x g 0 = 0 := by
  simp [gradientMapping_apply]

/-- At a feasible point `x ∈ Θ`, the projected gradient mapping of the zero direction vanishes. -/
theorem gradientMapping_zero_dir {Θ : Set H} {x : H} (hx : x ∈ Θ) (η : ℝ) :
    gradientMapping Θ x 0 η = 0 := by
  simp [gradientMapping_apply, Optimization.metricProj_eq_self hx]

/-- On the unconstrained space `Set.univ`, the gradient mapping recovers `g` for every `η ≠ 0`. -/
theorem gradientMapping_univ (x g : H) {η : ℝ} (hη : η ≠ 0) :
    gradientMapping Set.univ x g η = g := by
  rw [gradientMapping_apply, Optimization.metricProj_eq_self (Set.mem_univ _), sub_sub_cancel,
    inv_smul_smul₀ hη]

/-- The projected gradient mapping is non-expansive in the direction argument `g` for `η > 0`. -/
theorem norm_gradientMapping_sub_le (Θ : Set H) (x g₁ g₂ : H) {η : ℝ} (hη : 0 < η) :
    ‖gradientMapping Θ x g₁ η - gradientMapping Θ x g₂ η‖ ≤ ‖g₁ - g₂‖ := by
  have hdiff :
      gradientMapping Θ x g₁ η - gradientMapping Θ x g₂ η =
        η⁻¹ • (Optimization.metricProj Θ (x - η • g₂) -
          Optimization.metricProj Θ (x - η • g₁)) := by
    simp only [gradientMapping_apply, ← smul_sub]
    congr 1
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hη]
  have hlip :=
    (Optimization.lipschitzWith_one_metricProj Θ).norm_sub_le (x - η • g₂) (x - η • g₁)
  have hsub : (x - η • g₂) - (x - η • g₁) = η • (g₁ - g₂) := by
    rw [smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hlip
  simp only [NNReal.coe_one, one_mul] at hlip
  calc
    η⁻¹ * ‖Optimization.metricProj Θ (x - η • g₂) - Optimization.metricProj Θ (x - η • g₁)‖
        ≤ η⁻¹ * (η * ‖g₁ - g₂‖) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hη.le)
    _ = ‖g₁ - g₂‖ := by rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]

/-- At a feasible point `x ∈ Θ` with `η > 0`, the projected gradient mapping norm is bounded by
`‖g‖`. -/
theorem norm_gradientMapping_le_norm {Θ : Set H} {x : H} (hx : x ∈ Θ) (g : H) {η : ℝ}
    (hη : 0 < η) :
    ‖gradientMapping Θ x g η‖ ≤ ‖g‖ := by
  have h := norm_gradientMapping_sub_le Θ x g 0 hη
  rw [gradientMapping_zero_dir hx η, sub_zero, sub_zero] at h
  exact h

/-- For a closed convex constraint set `Θ`, the norm `‖gradientMapping Θ x g η‖` is antitone in
the step size `η > 0`. -/
theorem norm_gradientMapping_antitone_step {Θ : Set H} (hclosed : IsClosed Θ)
    (hconv : Convex ℝ Θ) {x : H} (hx : x ∈ Θ) (g : H) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁)
    (hη : η₁ ≤ η₂) :
    ‖gradientMapping Θ x g η₂‖ ≤ ‖gradientMapping Θ x g η₁‖ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  have hnorm : ∀ {η : ℝ}, 0 < η →
      ‖gradientMapping Θ x g η‖ = ‖Optimization.metricProj Θ (x - η • g) - x‖ / η := by
    intro η hηpos
    rw [gradientMapping_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hηpos,
      norm_sub_rev, inv_mul_eq_div]
  rw [hnorm hη₂, hnorm hη₁]
  exact Optimization.norm_metricProj_sub_smul_div_antitone hclosed hconv hx g hη₁ hη

/-- Variational descent inequality for the projected gradient mapping on a closed convex set `Θ`:
`‖gradientMapping Θ x g η‖ ^ 2 ≤ ⟪g, gradientMapping Θ x g η⟫_ℝ`. -/
theorem norm_gradientMapping_sq_le_inner {Θ : Set H} (hclosed : IsClosed Θ)
    (hconv : Convex ℝ Θ) {x : H} (hx : x ∈ Θ) (g : H) {η : ℝ} (hη : 0 < η) :
    ‖gradientMapping Θ x g η‖ ^ 2 ≤ ⟪g, gradientMapping Θ x g η⟫_ℝ := by
  have hdesc := Optimization.inner_neg_smul_metricProj_le hclosed hconv hx g hη
  have hneg : x - Optimization.metricProj Θ (x - η • g) =
      -(Optimization.metricProj Θ (x - η • g) - x) := by abel
  rw [gradientMapping_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hη,
    real_inner_smul_right, hneg, inner_neg_right, norm_neg]
  have hneg_le :
      (1 / η) * ‖Optimization.metricProj Θ (x - η • g) - x‖ ^ 2 ≤
        -⟪g, Optimization.metricProj Θ (x - η • g) - x⟫_ℝ := by
    linarith
  calc
    (η⁻¹ * ‖Optimization.metricProj Θ (x - η • g) - x‖) ^ 2
        = η⁻¹ * ((1 / η) * ‖Optimization.metricProj Θ (x - η • g) - x‖ ^ 2) := by
            ring
    _ ≤ η⁻¹ * (-⟪g, Optimization.metricProj Θ (x - η • g) - x⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hneg_le (inv_nonneg.mpr hη.le)

/-- For a closed convex constraint set `Θ`, `‖gradientMapping Θ x g η‖` is bounded above by the
norm of the projected gradient `Optimization.projectedGradient Θ g x`. -/
theorem norm_gradientMapping_le_norm_projectedGradient {Θ : Set H} (hclosed : IsClosed Θ)
    (hconv : Convex ℝ Θ) {x : H} (hx : x ∈ Θ) (g : H) {η : ℝ} (hη : 0 < η) :
    ‖gradientMapping Θ x g η‖ ≤ ‖Optimization.projectedGradient Θ g x‖ := by
  rw [gradientMapping_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hη,
    norm_sub_rev, inv_mul_eq_div]
  exact Optimization.norm_metricProj_sub_div_le_norm_projectedGradient hclosed hconv hx g hη

/-- On a closed convex set `Θ`, the projected gradient mapping vanishes at `x ∈ Θ` for `η > 0`
if and only if `-g` belongs to the normal cone `Optimization.normalCone Θ x`. -/
theorem gradientMapping_eq_zero_iff_neg_mem_normalCone {Θ : Set H} (hclosed : IsClosed Θ)
    (hconv : Convex ℝ Θ) {x : H} (hx : x ∈ Θ) (g : H) {η : ℝ} (hη : 0 < η) :
    gradientMapping Θ x g η = 0 ↔ -g ∈ Optimization.normalCone Θ x := by
  constructor
  · intro hzero
    rw [gradientMapping_apply, smul_eq_zero] at hzero
    have hproj : Optimization.metricProj Θ (x - η • g) = x := by
      rcases hzero with hinv | hsub
      · exact absurd (inv_eq_zero.mp hinv) hη.ne'
      · exact (sub_eq_zero.mp hsub).symm
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hvi := Optimization.inner_sub_metricProj_le_zero ⟨x, hx⟩ hclosed hconv (x - η • g) hy
    rw [hproj, show (x - η • g) - x = -(η • g) by abel, inner_neg_left,
      real_inner_smul_left] at hvi
    have hle : 0 ≤ η * ⟪g, y - x⟫_ℝ := by linarith
    have hge : 0 ≤ ⟪g, y - x⟫_ℝ := nonneg_of_mul_nonneg_right hle hη
    rw [inner_neg_left]
    linarith
  · intro hnorm
    rw [Optimization.mem_normalCone_iff] at hnorm
    have hproj : x = Optimization.metricProj Θ (x - η • g) := by
      rw [Optimization.eq_metricProj_iff ⟨x, hx⟩ hclosed hconv]
      refine ⟨hx, fun y hy ↦ ?_⟩
      have hy' := hnorm.2 y hy
      rw [inner_neg_left] at hy'
      rw [show (x - η • g) - x = -(η • g) by abel, inner_neg_left, real_inner_smul_left]
      have hge : 0 ≤ ⟪g, y - x⟫_ℝ := by linarith
      nlinarith
    rw [gradientMapping_apply, ← hproj, sub_self, smul_zero]

end GradientMapping

/-! ### Generalized Goldstein residual and stationarity -/

section GeneralizedGoldstein

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The generalized Goldstein stationarity residual at `x` with constraint set `Θ`, objective `f`,
Goldstein smoothing radius `ρ`, and projected-gradient step size `η`. -/
noncomputable def generalizedGoldsteinResidual (Θ : Set H) (f : H → ℝ) (ρ η : ℝ) (x : H) : ℝ :=
  sInf ((fun g ↦ ‖gradientMapping Θ x g η‖) '' goldsteinSubdiff f ρ x)

/-- Definitional unfolding of `NonsmoothOptimization.generalizedGoldsteinResidual`. -/
theorem generalizedGoldsteinResidual_def (Θ : Set H) (f : H → ℝ) (ρ η : ℝ) (x : H) :
    generalizedGoldsteinResidual Θ f ρ η x =
      sInf ((fun g ↦ ‖gradientMapping Θ x g η‖) '' goldsteinSubdiff f ρ x) := by
  rfl

/-- The generalized Goldstein residual is always nonnegative. -/
theorem generalizedGoldsteinResidual_nonneg (Θ : Set H) (f : H → ℝ) (ρ η : ℝ) (x : H) :
    0 ≤ generalizedGoldsteinResidual Θ f ρ η x := by
  rw [generalizedGoldsteinResidual_def]
  apply Real.sInf_nonneg
  rintro _ ⟨g, _, rfl⟩
  exact norm_nonneg _

/-- Any Goldstein subgradient `g ∈ goldsteinSubdiff f ρ x` bounds the generalized Goldstein
residual from above by `‖gradientMapping Θ x g η‖`. -/
theorem generalizedGoldsteinResidual_le_of_mem {Θ : Set H} {f : H → ℝ} {ρ η : ℝ} {x g : H}
    (hg : g ∈ goldsteinSubdiff f ρ x) :
    generalizedGoldsteinResidual Θ f ρ η x ≤ ‖gradientMapping Θ x g η‖ := by
  rw [generalizedGoldsteinResidual_def]
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hg)
  rintro _ ⟨g', _, rfl⟩
  exact norm_nonneg _

/-- At a feasible point `x ∈ Θ` with `η > 0`, any Goldstein subgradient
`g ∈ goldsteinSubdiff f ρ x` bounds the generalized Goldstein residual from above by `‖g‖`. -/
theorem generalizedGoldsteinResidual_le_norm_of_mem {Θ : Set H} {f : H → ℝ} {ρ η : ℝ} {x g : H}
    (hx : x ∈ Θ) (hη : 0 < η) (hg : g ∈ goldsteinSubdiff f ρ x) :
    generalizedGoldsteinResidual Θ f ρ η x ≤ ‖g‖ :=
  (generalizedGoldsteinResidual_le_of_mem hg).trans (norm_gradientMapping_le_norm hx g hη)

/-- On a closed convex set `Θ`, when `goldsteinSubdiff f ρ x` is nonempty, the generalized
Goldstein residual is antitone in the step size `η > 0`. -/
theorem generalizedGoldsteinResidual_antitone_step {Θ : Set H} (hclosed : IsClosed Θ)
    (hconv : Convex ℝ Θ) {f : H → ℝ} {ρ η₁ η₂ : ℝ} {x : H} (hx : x ∈ Θ)
    (hne : (goldsteinSubdiff f ρ x).Nonempty) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) :
    generalizedGoldsteinResidual Θ f ρ η₂ x ≤ generalizedGoldsteinResidual Θ f ρ η₁ x := by
  rw [generalizedGoldsteinResidual_def, generalizedGoldsteinResidual_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (generalizedGoldsteinResidual_le_of_mem hg).trans
    (norm_gradientMapping_antitone_step hclosed hconv hx g hη₁ hη)

/-- A point `x : H` is `(ε, ρ, η)`-generalized Goldstein stationary for `f` on `Θ` if `0 < η`,
`x ∈ Θ`, and there exists `g ∈ goldsteinSubdiff f ρ x` with `‖gradientMapping Θ x g η‖ ≤ ε`. -/
def IsGeneralizedGoldsteinStationary (Θ : Set H) (f : H → ℝ) (ε ρ η : ℝ) (x : H) : Prop :=
  0 < η ∧ x ∈ Θ ∧ ∃ g ∈ goldsteinSubdiff f ρ x, ‖gradientMapping Θ x g η‖ ≤ ε

/-- Definitional unfolding of `NonsmoothOptimization.IsGeneralizedGoldsteinStationary`. -/
theorem isGeneralizedGoldsteinStationary_def (Θ : Set H) (f : H → ℝ) (ε ρ η : ℝ) (x : H) :
    IsGeneralizedGoldsteinStationary Θ f ε ρ η x =
      (0 < η ∧ x ∈ Θ ∧ ∃ g ∈ goldsteinSubdiff f ρ x, ‖gradientMapping Θ x g η‖ ≤ ε) := by
  rfl

/-- Characterization of `NonsmoothOptimization.IsGeneralizedGoldsteinStationary`. -/
@[simp]
theorem isGeneralizedGoldsteinStationary_iff {Θ : Set H} {f : H → ℝ} {ε ρ η : ℝ} {x : H} :
    IsGeneralizedGoldsteinStationary Θ f ε ρ η x ↔
      0 < η ∧ x ∈ Θ ∧ ∃ g ∈ goldsteinSubdiff f ρ x, ‖gradientMapping Θ x g η‖ ≤ ε := by
  rfl

/-- Generalized Goldstein stationarity requires a strictly positive step size `0 < η`. -/
theorem IsGeneralizedGoldsteinStationary.pos_step {Θ : Set H} {f : H → ℝ} {ε ρ η : ℝ} {x : H}
    (h : IsGeneralizedGoldsteinStationary Θ f ε ρ η x) :
    0 < η :=
  h.1

/-- On the unconstrained space `Set.univ` with `0 < η`, generalized Goldstein stationarity
coincides with unconstrained approximate Goldstein stationarity. -/
theorem isGeneralizedGoldsteinStationary_univ_iff {f : H → ℝ} {ε ρ η : ℝ} {x : H}
    (hη : 0 < η) :
    IsGeneralizedGoldsteinStationary Set.univ f ε ρ η x ↔
      IsApproxGoldsteinStationary f ρ ε x := by
  simp only [isGeneralizedGoldsteinStationary_iff, hη, Set.mem_univ, true_and,
    isApproxGoldsteinStationary_iff, gradientMapping_univ x _ hη.ne']

/-- Unconstrained approximate Goldstein stationarity at a feasible point `x ∈ Θ` implies
generalized Goldstein stationarity for every positive step size `η > 0`. -/
theorem IsApproxGoldsteinStationary.isGeneralizedGoldsteinStationary {Θ : Set H} {f : H → ℝ}
    {ε ρ η : ℝ} {x : H} (hstat : IsApproxGoldsteinStationary f ρ ε x) (hx : x ∈ Θ)
    (hη : 0 < η) :
    IsGeneralizedGoldsteinStationary Θ f ε ρ η x := by
  rw [isApproxGoldsteinStationary_iff] at hstat
  rcases hstat with ⟨g, hg, hgnorm⟩
  exact ⟨hη, hx, g, hg, (norm_gradientMapping_le_norm hx g hη).trans hgnorm⟩

/-- Generalized Goldstein stationarity at tolerance `ε` implies that the generalized Goldstein
residual is at most `ε`. -/
theorem IsGeneralizedGoldsteinStationary.residual_le {Θ : Set H} {f : H → ℝ} {ε ρ η : ℝ} {x : H}
    (h : IsGeneralizedGoldsteinStationary Θ f ε ρ η x) :
    generalizedGoldsteinResidual Θ f ρ η x ≤ ε := by
  rcases h with ⟨_, _, g, hg, hle⟩
  exact (generalizedGoldsteinResidual_le_of_mem hg).trans hle

/-- Monotonicity of `IsGeneralizedGoldsteinStationary` in the tolerance `ε` and smoothing radius
`ρ`. -/
theorem IsGeneralizedGoldsteinStationary.mono {Θ : Set H} {f : H → ℝ} {ε₁ ε₂ ρ₁ ρ₂ η : ℝ} {x : H}
    (h : IsGeneralizedGoldsteinStationary Θ f ε₁ ρ₁ η x) (hε : ε₁ ≤ ε₂) (hρ : ρ₁ ≤ ρ₂) :
    IsGeneralizedGoldsteinStationary Θ f ε₂ ρ₂ η x := by
  rcases h with ⟨hη, hx, g, hg, hle⟩
  have hsub : goldsteinSubdiff f ρ₁ x ⊆ goldsteinSubdiff f ρ₂ x := by
    rw [goldsteinSubdiff_def, goldsteinSubdiff_def]
    refine closure_mono (convexHull_mono ?_)
    rw [clarkeGradBall_def, clarkeGradBall_def]
    exact Set.biUnion_subset_biUnion_left (Metric.closedBall_subset_closedBall hρ)
  exact ⟨hη, hx, g, hsub hg, hle.trans hε⟩

/-- On a closed convex constraint set `Θ`, generalized Goldstein stationarity is monotone in the
step size `η > 0`. -/
theorem IsGeneralizedGoldsteinStationary.mono_step {Θ : Set H} (hclosed : IsClosed Θ)
    (hconv : Convex ℝ Θ) {f : H → ℝ} {ε ρ η₁ η₂ : ℝ} {x : H}
    (h : IsGeneralizedGoldsteinStationary Θ f ε ρ η₁ x) (hη : η₁ ≤ η₂) :
    IsGeneralizedGoldsteinStationary Θ f ε ρ η₂ x := by
  rcases h with ⟨hη₁, hx, g, hg, hle⟩
  exact ⟨hη₁.trans_le hη, hx, g, hg,
    (norm_gradientMapping_antitone_step hclosed hconv hx g hη₁ hη).trans hle⟩

end GeneralizedGoldstein

/-! ### Concrete constrained linear witnesses -/

section Witnesses

private theorem clarkeGradSet_id_real (y : ℝ) :
    clarkeGradSet (fun x : ℝ ↦ x) y = {1} := by
  have hdual : InnerProductSpace.toDual ℝ ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    simp [InnerProductSpace.toDual_apply_apply]
  have hstrict : HasStrictFDerivAt (fun x : ℝ ↦ x) (InnerProductSpace.toDual ℝ ℝ (1 : ℝ)) y := by
    rw [hdual]
    exact hasStrictFDerivAt_id y
  exact hstrict.clarkeGradSet_eq_singleton

private theorem goldsteinSubdiff_id_real_zero (x : ℝ) :
    goldsteinSubdiff (fun z : ℝ ↦ z) 0 x = {1} := by
  rw [goldsteinSubdiff_def, clarkeGradBall_def]
  have hball : (⋃ y ∈ Metric.closedBall x 0, clarkeGradSet (fun z : ℝ ↦ z) y) = {1} := by
    ext g
    simp [clarkeGradSet_id_real]
  rw [hball, convexHull_singleton, closure_singleton]

/-- Positive witness: the linear objective `f(x) = x` on the half-line `Θ = [0, ∞)` is
`(0, 0, 1)`-generalized Goldstein stationary at `x = 0`, even though it is not unconstrained
`(0, 0)`-Goldstein stationary at `0` (its gradient norm is `1`). -/
theorem isGeneralizedGoldsteinStationary_id_Ici_zero :
    IsGeneralizedGoldsteinStationary (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x) 0 0 1 0 ∧
      ¬ IsApproxGoldsteinStationary (fun x : ℝ ↦ x) 0 0 0 := by
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  have hproj : (0 : ℝ) = Optimization.metricProj (Set.Ici (0 : ℝ)) ((0 : ℝ) - (1 : ℝ) • 1) := by
    rw [Optimization.eq_metricProj_iff ⟨0, h0mem⟩ isClosed_Ici (convex_Ici 0)]
    refine ⟨h0mem, fun y hy ↦ ?_⟩
    simp only [Set.mem_Ici] at hy
    simp only [smul_eq_mul, mul_one, zero_sub, sub_zero, RCLike.inner_apply, conj_trivial]
    nlinarith
  refine ⟨⟨by norm_num, h0mem, 1, ?_, ?_⟩, ?_⟩
  · rw [goldsteinSubdiff_id_real_zero]
    exact Set.mem_singleton 1
  · rw [gradientMapping_apply, ← hproj, sub_self, smul_zero, norm_zero]
  · rw [isApproxGoldsteinStationary_iff, goldsteinSubdiff_id_real_zero]
    rintro ⟨g, hg, hle⟩
    rw [Set.mem_singleton_iff] at hg
    subst hg
    norm_num at hle

/-- Negative witness: the linear objective `f(x) = x` on `Θ = [0, 1]` at the interior point
`x = 1 / 2` is not `(1 / 2, 0, 1 / 4)`-generalized Goldstein stationary. -/
theorem not_isGeneralizedGoldsteinStationary_id_Icc_half :
    ¬ IsGeneralizedGoldsteinStationary (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ x) (1 / 2) 0 (1 / 4)
        (1 / 2) := by
  rw [isGeneralizedGoldsteinStationary_iff, goldsteinSubdiff_id_real_zero]
  rintro ⟨_, _, g, hg, hle⟩
  rw [Set.mem_singleton_iff] at hg
  subst hg
  have hmem : (1 / 2 : ℝ) - (1 / 4 : ℝ) • (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> norm_num
  rw [gradientMapping_apply, Optimization.metricProj_eq_self hmem] at hle
  norm_num at hle

/-- Sharpness witness: nonpositive step sizes `η ≤ 0` are excluded from generalized Goldstein
stationarity, preventing spurious stationarity via `0⁻¹ = 0` or sign-flipped ascent steps. -/
theorem not_isGeneralizedGoldsteinStationary_of_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Θ : Set H) (f : H → ℝ) (ε ρ : ℝ) {η : ℝ}
    (hη : η ≤ 0) (x : H) :
    ¬ IsGeneralizedGoldsteinStationary Θ f ε ρ η x := by
  intro h
  exact not_lt_of_ge hη h.pos_step

end Witnesses

end NonsmoothOptimization
