module

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Norm
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# Planar Nonhyperbolic Stability Criteria and Discrete LaSalle Invariance

Reusable discrete-time stability infrastructure built on
`PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury`:

1. **Planar nonhyperbolic fixed points and Schur–Jury / triangular criteria** in
   `PaperLib.Dynamics`: introduces `PaperLib.Dynamics.IsPlanarNonhyperbolicFixedPt` (guarded by
   `Function.IsFixedPt` and `DifferentiableAt`), establishes mutual exclusivity and exhaustiveness
   alongside `PaperLib.Dynamics.IsPlanar{Attracting,Repelling,Saddle}FixedPt`, proves
   trace–determinant and triangular Jacobian characterizations, and provides concrete positive and
   negative witnesses.
2. **Discrete-time LaSalle invariance principle** in `PaperLib.Dynamics.NeimarkSacker`: on compact
   forward-invariant subsets of a Hausdorff space, yields monotonic Lyapunov convergence,
   invariance of cluster points on constant Lyapunov level sets, and convergence to a unique
   cluster point.

## Main declarations

- `PaperLib.Dynamics.IsPlanarNonhyperbolicFixedPt`,
  `PaperLib.Dynamics.isPlanarNonhyperbolicFixedPt_def`,
  `PaperLib.Dynamics.isPlanarNonhyperbolicFixedPt_iff`,
  `PaperLib.Dynamics.isPlanarNonhyperbolicFixedPt_iff_not_isPlanarHyperbolicFixedPt`,
  `PaperLib.Dynamics.isPlanarAttracting_or_repelling_or_saddle_or_nonhyperbolic`:
  differentiability-guarded nonhyperbolic fixed points, mutual-exclusion lemmas, and exhaustiveness.
- `PaperLib.Dynamics.monicQuadraticEval_planarCharPoly_one`,
  `PaperLib.Dynamics.monicQuadraticEval_planarCharPoly_neg_one`,
  `PaperLib.Dynamics.isPlanarAttractingFixedPt_iff_trace_det`,
  `PaperLib.Dynamics.isPlanarRepellingFixedPt_iff_trace_det`,
  `PaperLib.Dynamics.isPlanarRepellingFixedPt_iff_trace_det_of_pos`,
  `PaperLib.Dynamics.isPlanarRepellingFixedPt_iff_trace_det_of_neg`,
  `PaperLib.Dynamics.isPlanarSaddleFixedPt_iff_trace_det`,
  `PaperLib.Dynamics.isPlanarNonhyperbolicFixedPt_iff_trace_det`:
  trace–determinant stability criteria for `PaperLib.Dynamics.planarJacobianMatrix`.
- `PaperLib.Dynamics.isQuadraticRootPair_diag_of_triangular`,
  `PaperLib.Dynamics.isPlanarAttractingFixedPt_iff_of_triangular`,
  `PaperLib.Dynamics.isPlanarRepellingFixedPt_iff_of_triangular`,
  `PaperLib.Dynamics.isPlanarSaddleFixedPt_iff_of_triangular`,
  `PaperLib.Dynamics.isPlanarNonhyperbolicFixedPt_iff_of_triangular`:
  eigenvalue-modulus criteria for triangular planar Jacobians.
- `PaperLib.Dynamics.isPlanarNonhyperbolicFixedPt_linear_rotQuarter`,
  `PaperLib.Dynamics.not_isPlanarAttractingFixedPt_discontinuous`:
  nonhyperbolic rotation witness and differentiability-guard witness.
- `PaperLib.Dynamics.NeimarkSacker.antitone_lyapunov_iterate`,
  `PaperLib.Dynamics.NeimarkSacker.exists_tendsto_lyapunov_iterate`,
  `PaperLib.Dynamics.NeimarkSacker.discrete_lasalle_clusterPt`,
  `PaperLib.Dynamics.NeimarkSacker.discrete_lasalle_clusterPt_iterate`,
  `PaperLib.Dynamics.NeimarkSacker.tendsto_iterate_of_unique_clusterPt`:
  discrete-time LaSalle invariance principle on compact forward-invariant subsets.
-/

public section

/-! ### 1. Nonhyperbolic, Trace–Determinant, and Triangular Planar Stability Extensions -/

namespace PaperLib.Dynamics

section PlanarStabilityExtensions

/-- A planar equilibrium $z$ of $W$ is nonhyperbolic if $W(z) = z$, $W$ is Fréchet differentiable
at $z$, and at least one complex eigenvalue of $D W(z)$ lies on the unit circle $|\mu| = 1$. -/
@[expose] def IsPlanarNonhyperbolicFixedPt (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
    ∃ μ : ℂ, IsPlanarJacobianEigenvalue W z μ ∧ ‖μ‖ = 1

/-- Definitional unfolding of `PaperLib.Dynamics.IsPlanarNonhyperbolicFixedPt`. -/
lemma isPlanarNonhyperbolicFixedPt_def (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    IsPlanarNonhyperbolicFixedPt W z =
      (Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∃ μ : ℂ, IsPlanarJacobianEigenvalue W z μ ∧ ‖μ‖ = 1) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPlanarNonhyperbolicFixedPt`. -/
lemma isPlanarNonhyperbolicFixedPt_iff {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} :
    IsPlanarNonhyperbolicFixedPt W z ↔
      Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∃ μ : ℂ, IsPlanarJacobianEigenvalue W z μ ∧ ‖μ‖ = 1 := Iff.rfl

/-- A nonhyperbolic planar fixed point is fixed by $W$. -/
lemma IsPlanarNonhyperbolicFixedPt.isFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarNonhyperbolicFixedPt W z) : Function.IsFixedPt W z := h.1

/-- A nonhyperbolic planar fixed point is a point of Fréchet differentiability of $W$. -/
lemma IsPlanarNonhyperbolicFixedPt.differentiableAt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarNonhyperbolicFixedPt W z) : DifferentiableAt ℝ W z := h.2.1

/-- A differentiable fixed point is nonhyperbolic if and only if it is not hyperbolic. -/
theorem isPlanarNonhyperbolicFixedPt_iff_not_isPlanarHyperbolicFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z) :
    IsPlanarNonhyperbolicFixedPt W z ↔ ¬ IsPlanarHyperbolicFixedPt W z := by
  rw [isPlanarNonhyperbolicFixedPt_iff, isPlanarHyperbolicFixedPt_iff]
  constructor
  · rintro ⟨_, _, μ, hμ, h1⟩ ⟨_, _, hhyp⟩
    exact hhyp μ hμ h1
  · intro hnot
    refine ⟨hfix, hdiff, ?_⟩
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hfix, hdiff, hnone⟩

/-- A hyperbolic planar fixed point is never nonhyperbolic. -/
theorem IsPlanarHyperbolicFixedPt.not_isPlanarNonhyperbolicFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarHyperbolicFixedPt W z) :
    ¬ IsPlanarNonhyperbolicFixedPt W z :=
  fun hnh ↦
    ((isPlanarNonhyperbolicFixedPt_iff_not_isPlanarHyperbolicFixedPt
      h.isFixedPt h.differentiableAt).mp hnh) h

/-- An attracting planar fixed point is never nonhyperbolic. -/
theorem IsPlanarAttractingFixedPt.not_isPlanarNonhyperbolicFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarAttractingFixedPt W z) :
    ¬ IsPlanarNonhyperbolicFixedPt W z :=
  IsPlanarHyperbolicFixedPt.not_isPlanarNonhyperbolicFixedPt h.isPlanarHyperbolicFixedPt

/-- A repelling planar fixed point is never nonhyperbolic. -/
theorem IsPlanarRepellingFixedPt.not_isPlanarNonhyperbolicFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarRepellingFixedPt W z) :
    ¬ IsPlanarNonhyperbolicFixedPt W z :=
  IsPlanarHyperbolicFixedPt.not_isPlanarNonhyperbolicFixedPt h.isPlanarHyperbolicFixedPt

/-- A saddle planar fixed point is never nonhyperbolic. -/
theorem IsPlanarSaddleFixedPt.not_isPlanarNonhyperbolicFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarSaddleFixedPt W z) :
    ¬ IsPlanarNonhyperbolicFixedPt W z :=
  IsPlanarHyperbolicFixedPt.not_isPlanarNonhyperbolicFixedPt h.isPlanarHyperbolicFixedPt

/-- A nonhyperbolic planar fixed point is never attracting. -/
theorem IsPlanarNonhyperbolicFixedPt.not_isPlanarAttractingFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarNonhyperbolicFixedPt W z) :
    ¬ IsPlanarAttractingFixedPt W z :=
  fun ha ↦ IsPlanarAttractingFixedPt.not_isPlanarNonhyperbolicFixedPt ha h

/-- A nonhyperbolic planar fixed point is never repelling. -/
theorem IsPlanarNonhyperbolicFixedPt.not_isPlanarRepellingFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarNonhyperbolicFixedPt W z) :
    ¬ IsPlanarRepellingFixedPt W z :=
  fun hr ↦ IsPlanarRepellingFixedPt.not_isPlanarNonhyperbolicFixedPt hr h

/-- A nonhyperbolic planar fixed point is never a saddle. -/
theorem IsPlanarNonhyperbolicFixedPt.not_isPlanarSaddleFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarNonhyperbolicFixedPt W z) :
    ¬ IsPlanarSaddleFixedPt W z :=
  fun hs ↦ IsPlanarSaddleFixedPt.not_isPlanarNonhyperbolicFixedPt hs h

/-- Every differentiable planar fixed point is attracting, repelling, a saddle, or
nonhyperbolic. -/
theorem isPlanarAttracting_or_repelling_or_saddle_or_nonhyperbolic
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z) :
    IsPlanarAttractingFixedPt W z ∨ IsPlanarRepellingFixedPt W z ∨
      IsPlanarSaddleFixedPt W z ∨ IsPlanarNonhyperbolicFixedPt W z := by
  by_cases hhyp : IsPlanarHyperbolicFixedPt W z
  · by_cases ha : IsPlanarAttractingFixedPt W z
    · exact Or.inl ha
    · by_cases hr : IsPlanarRepellingFixedPt W z
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl ((isPlanarSaddleFixedPt_iff).mpr ⟨hhyp, ha, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr
      ((isPlanarNonhyperbolicFixedPt_iff_not_isPlanarHyperbolicFixedPt hfix hdiff).mpr hhyp)))

/-- Value of the Jacobian characteristic quadratic at $\lambda = 1$ in terms of trace and
determinant: $F(1) = 1 - \mathrm{tr}(DW(z)) + \det(DW(z))$. -/
theorem monicQuadraticEval_planarCharPoly_one (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1 =
      1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det := by
  rw [monicQuadraticEval_one, planarCharPolyB_apply, planarCharPolyC_apply]
  ring

/-- Value of the Jacobian characteristic quadratic at $\lambda = -1$ in terms of trace and
determinant: $F(-1) = 1 + \mathrm{tr}(DW(z)) + \det(DW(z))$. -/
theorem monicQuadraticEval_planarCharPoly_neg_one (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) (-1) =
      1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det := by
  rw [monicQuadraticEval_neg_one, planarCharPolyB_apply, planarCharPolyC_apply]
  ring

/-- Schur–Jury attracting fixed-point criterion in terms of trace and determinant. -/
theorem isPlanarAttractingFixedPt_iff_trace_det {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z) :
    IsPlanarAttractingFixedPt W z ↔
      0 < 1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det ∧
        0 < 1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det ∧
        (planarJacobianMatrix W z).det < 1 := by
  rw [isPlanarAttractingFixedPt_iff_jury hfix hdiff, monicQuadraticEval_planarCharPoly_one,
    monicQuadraticEval_planarCharPoly_neg_one, planarCharPolyC_apply]

/-- Sufficient trace–determinant condition for an attracting planar fixed point. -/
theorem isPlanarAttractingFixedPt_of_trace_det {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (h1 : 0 < 1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det)
    (h2 : 0 < 1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det)
    (hd : (planarJacobianMatrix W z).det < 1) :
    IsPlanarAttractingFixedPt W z :=
  (isPlanarAttractingFixedPt_iff_trace_det hfix hdiff).mpr ⟨h1, h2, hd⟩

/-- Trace–determinant criterion for a repelling planar fixed point when
$1 - \mathrm{tr} + \det > 0$. -/
theorem isPlanarRepellingFixedPt_iff_trace_det_of_pos {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (h1 : 0 < 1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det) :
    IsPlanarRepellingFixedPt W z ↔
      0 < 1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det ∧
        1 < (planarJacobianMatrix W z).det := by
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  have hF1 : 0 < monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1 := by
    rw [monicQuadraticEval_planarCharPoly_one]; exact h1
  rw [← monicQuadraticEval_planarCharPoly_neg_one, ← planarCharPolyC_apply W z,
    ← jury_norm_gt_one_of_pos_iff hroots hF1, isPlanarRepellingFixedPt_iff]
  constructor
  · intro hrep
    exact ⟨hrep.2.2 z₁
        ((isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl)),
      hrep.2.2 z₂
        ((isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl))⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
    rcases (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mp hμ with rfl | rfl <;>
      assumption

/-- Trace–determinant criterion for a repelling planar fixed point when
$1 - \mathrm{tr} + \det < 0$. -/
theorem isPlanarRepellingFixedPt_iff_trace_det_of_neg {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (h1 : 1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det < 0) :
    IsPlanarRepellingFixedPt W z ↔
      1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det < 0 := by
  have hF1 : monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1 < 0 := by
    rw [monicQuadraticEval_planarCharPoly_one]; exact h1
  rw [isPlanarRepellingFixedPt_iff_of_eval_one_neg hfix hdiff hF1,
    monicQuadraticEval_planarCharPoly_neg_one]

/-- Sufficient trace–determinant condition for a repelling planar fixed point when
$1 - \mathrm{tr} + \det > 0$. -/
theorem isPlanarRepellingFixedPt_of_trace_det {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (h1 : 0 < 1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det)
    (h2 : 0 < 1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det)
    (hd : 1 < (planarJacobianMatrix W z).det) :
    IsPlanarRepellingFixedPt W z :=
  (isPlanarRepellingFixedPt_iff_trace_det_of_pos hfix hdiff h1).mpr ⟨h2, hd⟩

/-- Trace–determinant criterion for a planar saddle fixed point: $z$ is a saddle if and only if
$F(1)$ and $F(-1)$ have strictly opposite signs, i.e.
$(1 - \mathrm{tr} + \det)(1 + \mathrm{tr} + \det) < 0$. -/
theorem isPlanarSaddleFixedPt_iff_trace_det {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z) :
    IsPlanarSaddleFixedPt W z ↔
      (1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det) *
        (1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det) < 0 := by
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  have heig : ∀ μ, IsPlanarJacobianEigenvalue W z μ ↔ μ = z₁ ∨ μ = z₂ :=
    fun μ ↦ isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots
  rw [← monicQuadraticEval_planarCharPoly_one W z, ← monicQuadraticEval_planarCharPoly_neg_one W z]
  set F1 := monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1
  set Fm1 := monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) (-1)
  rcases lt_trichotomy F1 0 with hneg | hzero | hpos
  · rw [isPlanarSaddleFixedPt_iff_of_eval_one_neg hfix hdiff hneg]
    exact ⟨fun hm ↦ mul_neg_of_neg_of_pos hneg hm, fun hprod ↦ pos_of_mul_neg_right hprod hneg.le⟩
  · constructor
    · intro hsad
      exfalso
      rcases jury_one_root_other_eq hroots hzero with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hsad.isPlanarHyperbolicFixedPt.2.2 1 ((heig 1).mpr (Or.inl rfl)) norm_one
      · exact hsad.isPlanarHyperbolicFixedPt.2.2 1 ((heig 1).mpr (Or.inr rfl)) norm_one
    · intro hprod
      rw [hzero, zero_mul] at hprod
      exact (lt_irrefl 0 hprod).elim
  · constructor
    · intro hsad
      obtain ⟨_, _, μ₁, μ₂, hμ₁, hμ₂, hlt, hgt⟩ :=
        (isPlanarSaddleFixedPt_iff_exists_eigenvalues).mp hsad
      have hm1 : Fm1 < 0 := by
        rw [← jury_saddle_roots_of_pos_iff hroots hpos]
        rcases (heig μ₁).mp hμ₁ with rfl | rfl <;> rcases (heig μ₂).mp hμ₂ with rfl | rfl
        · exact absurd (hgt.trans hlt) (lt_irrefl 1)
        · exact Or.inl ⟨hlt, hgt⟩
        · exact Or.inr ⟨hlt, hgt⟩
        · exact absurd (hgt.trans hlt) (lt_irrefl 1)
      exact mul_neg_of_pos_of_neg hpos hm1
    · intro hprod
      have hm1 : Fm1 < 0 := neg_of_mul_neg_right hprod hpos.le
      rcases (jury_saddle_roots_of_pos_iff hroots hpos).mpr hm1 with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact isPlanarSaddleFixedPt_iff_exists_eigenvalues.mpr
          ⟨hfix, hdiff, z₁, z₂, (heig z₁).mpr (Or.inl rfl), (heig z₂).mpr (Or.inr rfl), h1, h2⟩
      · exact isPlanarSaddleFixedPt_iff_exists_eigenvalues.mpr
          ⟨hfix, hdiff, z₂, z₁, (heig z₂).mpr (Or.inr rfl), (heig z₁).mpr (Or.inl rfl), h2, h1⟩

/-- Sufficient trace–determinant condition for a planar saddle fixed point. -/
theorem isPlanarSaddleFixedPt_of_trace_det {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (hprod : (1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det) *
      (1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det) < 0) :
    IsPlanarSaddleFixedPt W z :=
  (isPlanarSaddleFixedPt_iff_trace_det hfix hdiff).mpr hprod

private lemma real_or_conj_of_isQuadraticRootPair {B C : ℝ} {z₁ z₂ : ℂ}
    (h : IsQuadraticRootPair B C z₁ z₂) :
    (∃ r₁ r₂ : ℝ, z₁ = (r₁ : ℂ) ∧ z₂ = (r₂ : ℂ)) ∨
      (z₁.im ≠ 0 ∧ z₂ = starRingEnd ℂ z₁) := by
  have him_sum : z₁.im + z₂.im = 0 := by simpa using congr_arg Complex.im h.1
  have him_mul : z₁.re * z₂.im + z₁.im * z₂.re = 0 := by
    simpa [Complex.mul_im] using congr_arg Complex.im h.2
  by_cases him : z₁.im = 0
  · have him2 : z₂.im = 0 := by linarith
    exact Or.inl ⟨z₁.re, z₂.re, Complex.ext rfl (by simp [him]), Complex.ext rfl (by simp [him2])⟩
  · right
    have him2 : z₂.im = -z₁.im := by linarith
    have hre_eq : z₂.re = z₁.re := by
      have : z₁.im * (z₂.re - z₁.re) = 0 := by linear_combination him_mul - z₁.re * him2
      rcases mul_eq_zero.mp this with h0 | h0
      · exact (him h0).elim
      · linarith
    exact ⟨him, Complex.ext (by simp [hre_eq]) (by simp [him2])⟩

/-- Trace–determinant characterization of nonhyperbolic planar fixed points: $z$ is nonhyperbolic
if and only if $1 - \mathrm{tr} + \det = 0$, $1 + \mathrm{tr} + \det = 0$, or
$(-2 < \mathrm{tr} < 2 \land \det = 1)$. -/
theorem isPlanarNonhyperbolicFixedPt_iff_trace_det {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z) :
    IsPlanarNonhyperbolicFixedPt W z ↔
      1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det = 0 ∨
        1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det = 0 ∨
        (-2 < (planarJacobianMatrix W z).trace ∧ (planarJacobianMatrix W z).trace < 2 ∧
          (planarJacobianMatrix W z).det = 1) := by
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  have heig : ∀ μ, IsPlanarJacobianEigenvalue W z μ ↔ μ = z₁ ∨ μ = z₂ :=
    fun μ ↦ isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots
  rw [← monicQuadraticEval_planarCharPoly_one W z, ← monicQuadraticEval_planarCharPoly_neg_one W z]
  constructor
  · rintro ⟨_, _, μ, hμ, hnorm⟩
    have hcases : ‖z₁‖ = 1 ∨ ‖z₂‖ = 1 := by
      rcases (heig μ).mp hμ with rfl | rfl
      · exact Or.inl hnorm
      · exact Or.inr hnorm
    rcases real_or_conj_of_isQuadraticRootPair hroots with
      ⟨r₁, r₂, rfl, rfl⟩ | ⟨him, hconj⟩
    · have hsum : r₁ + r₂ = -planarCharPolyB W z :=
        Complex.ofReal_injective (by simpa using hroots.1)
      have hmul : r₁ * r₂ = planarCharPolyC W z :=
        Complex.ofReal_injective (by simpa using hroots.2)
      rw [monicQuadraticEval_one, monicQuadraticEval_neg_one]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)] at hcases
      rcases hcases with (rfl | rfl) | (rfl | rfl)
      · exact Or.inl (by nlinarith)
      · exact Or.inr (Or.inl (by nlinarith))
      · exact Or.inl (by nlinarith)
      · exact Or.inr (Or.inl (by nlinarith))
    · have hnorms : ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 := by
        have heq : ‖z₁‖ = ‖z₂‖ := by rw [hconj, Complex.norm_conj]
        rcases hcases with h | h <;> exact ⟨by linarith, by linarith⟩
      obtain ⟨hgt, hlt, hd⟩ := (jury_nonreal_unit_circle_iff hroots).mp
        ⟨him, hconj, hnorms.1, hnorms.2⟩
      rw [planarCharPolyB_apply] at hgt hlt
      rw [planarCharPolyC_apply] at hd
      exact Or.inr (Or.inr ⟨by linarith, by linarith, hd⟩)
  · rintro (hF1 | hFm1 | ⟨hgt, hlt, hd⟩)
    · refine ⟨hfix, hdiff, 1, ?_, norm_one⟩
      rw [heig]
      rcases jury_one_root_other_eq hroots hF1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ⟨hfix, hdiff, -1, ?_, by simp⟩
      rw [heig]
      by_cases hB2 : planarCharPolyB W z = 2
      · rcases (jury_neg_one_double_root_iff hroots).mpr ⟨hFm1, hB2⟩ with ⟨rfl, _⟩
        exact Or.inl rfl
      · rcases (jury_neg_one_single_root_iff hroots).mpr ⟨hFm1, hB2⟩ with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    · refine ⟨hfix, hdiff, z₁, (heig z₁).mpr (Or.inl rfl), ?_⟩
      have hB : -2 < planarCharPolyB W z ∧ planarCharPolyB W z < 2 := by
        rw [planarCharPolyB_apply]; exact ⟨by linarith, by linarith⟩
      have hC : planarCharPolyC W z = 1 := by rw [planarCharPolyC_apply]; exact hd
      exact ((jury_nonreal_unit_circle_iff hroots).mpr ⟨hB.1, hB.2, hC⟩).2.2.1

/-- Sufficient trace–determinant condition for a nonhyperbolic planar fixed point. -/
theorem isPlanarNonhyperbolicFixedPt_of_trace_det {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (h : 1 - (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det = 0 ∨
      1 + (planarJacobianMatrix W z).trace + (planarJacobianMatrix W z).det = 0 ∨
      (-2 < (planarJacobianMatrix W z).trace ∧ (planarJacobianMatrix W z).trace < 2 ∧
        (planarJacobianMatrix W z).det = 1)) :
    IsPlanarNonhyperbolicFixedPt W z :=
  (isPlanarNonhyperbolicFixedPt_iff_trace_det hfix hdiff).mpr h

/-- When `planarJacobianMatrix W z` is triangular (at least one off-diagonal entry vanishes), its
diagonal entries form a Vieta root pair of its characteristic polynomial. -/
theorem isQuadraticRootPair_diag_of_triangular {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (htri : planarJacobianMatrix W z 0 1 = 0 ∨ planarJacobianMatrix W z 1 0 = 0) :
    IsQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
      ((planarJacobianMatrix W z 0 0 : ℝ) : ℂ) ((planarJacobianMatrix W z 1 1 : ℝ) : ℂ) := by
  rw [isQuadraticRootPair_iff, planarCharPolyB_apply, planarCharPolyC_apply,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  constructor
  · push_cast; ring
  · rcases htri with h01 | h10
    · rw [h01]; push_cast; ring
    · rw [h10]; push_cast; ring

/-- Attracting criterion for a triangular Jacobian: $z$ is attracting iff both diagonal entries
have absolute value strictly less than $1$. -/
theorem isPlanarAttractingFixedPt_iff_of_triangular {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (htri : planarJacobianMatrix W z 0 1 = 0 ∨ planarJacobianMatrix W z 1 0 = 0) :
    IsPlanarAttractingFixedPt W z ↔
      |planarJacobianMatrix W z 0 0| < 1 ∧ |planarJacobianMatrix W z 1 1| < 1 := by
  have hroots := isQuadraticRootPair_diag_of_triangular htri
  have heig := fun μ ↦ isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots (μ := μ)
  rw [isPlanarAttractingFixedPt_iff]
  constructor
  · rintro ⟨_, _, hmu⟩
    refine ⟨?_, ?_⟩
    · simpa [Complex.norm_real, Real.norm_eq_abs] using hmu _ ((heig _).mpr (Or.inl rfl))
    · simpa [Complex.norm_real, Real.norm_eq_abs] using hmu _ ((heig _).mpr (Or.inr rfl))
  · rintro ⟨h0, h1⟩
    refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
    rcases (heig μ).mp hμ with rfl | rfl <;>
      simpa [Complex.norm_real, Real.norm_eq_abs]

/-- Repelling criterion for a triangular Jacobian: $z$ is repelling iff both diagonal entries
have absolute value strictly greater than $1$. -/
theorem isPlanarRepellingFixedPt_iff_of_triangular {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (htri : planarJacobianMatrix W z 0 1 = 0 ∨ planarJacobianMatrix W z 1 0 = 0) :
    IsPlanarRepellingFixedPt W z ↔
      1 < |planarJacobianMatrix W z 0 0| ∧ 1 < |planarJacobianMatrix W z 1 1| := by
  have hroots := isQuadraticRootPair_diag_of_triangular htri
  have heig := fun μ ↦ isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots (μ := μ)
  rw [isPlanarRepellingFixedPt_iff]
  constructor
  · rintro ⟨_, _, hmu⟩
    refine ⟨?_, ?_⟩
    · simpa [Complex.norm_real, Real.norm_eq_abs] using hmu _ ((heig _).mpr (Or.inl rfl))
    · simpa [Complex.norm_real, Real.norm_eq_abs] using hmu _ ((heig _).mpr (Or.inr rfl))
  · rintro ⟨h0, h1⟩
    refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
    rcases (heig μ).mp hμ with rfl | rfl <;>
      simpa [Complex.norm_real, Real.norm_eq_abs]

/-- Saddle criterion for a triangular Jacobian: $z$ is a saddle iff one diagonal entry has
absolute value $< 1$ and the other $> 1$. -/
theorem isPlanarSaddleFixedPt_iff_of_triangular {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (htri : planarJacobianMatrix W z 0 1 = 0 ∨ planarJacobianMatrix W z 1 0 = 0) :
    IsPlanarSaddleFixedPt W z ↔
      (|planarJacobianMatrix W z 0 0| < 1 ∧ 1 < |planarJacobianMatrix W z 1 1|) ∨
        (1 < |planarJacobianMatrix W z 0 0| ∧ |planarJacobianMatrix W z 1 1| < 1) := by
  have hroots := isQuadraticRootPair_diag_of_triangular htri
  have heig := fun μ ↦ isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots (μ := μ)
  rw [isPlanarSaddleFixedPt_iff_exists_eigenvalues]
  constructor
  · rintro ⟨_, _, μ₁, μ₂, hμ₁, hμ₂, hlt, hgt⟩
    rcases (heig μ₁).mp hμ₁ with rfl | rfl <;> rcases (heig μ₂).mp hμ₂ with rfl | rfl
    · exact absurd (hgt.trans hlt) (lt_irrefl 1)
    · exact Or.inl (by simpa [Complex.norm_real, Real.norm_eq_abs] using And.intro hlt hgt)
    · exact Or.inr (by simpa [Complex.norm_real, Real.norm_eq_abs] using And.intro hgt hlt)
    · exact absurd (hgt.trans hlt) (lt_irrefl 1)
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨hfix, hdiff, _, _, (heig _).mpr (Or.inl rfl), (heig _).mpr (Or.inr rfl),
        by simpa [Complex.norm_real, Real.norm_eq_abs] using h0,
        by simpa [Complex.norm_real, Real.norm_eq_abs] using h1⟩
    · exact ⟨hfix, hdiff, _, _, (heig _).mpr (Or.inr rfl), (heig _).mpr (Or.inl rfl),
        by simpa [Complex.norm_real, Real.norm_eq_abs] using h1,
        by simpa [Complex.norm_real, Real.norm_eq_abs] using h0⟩

/-- Nonhyperbolic criterion for a triangular Jacobian: $z$ is nonhyperbolic iff at least one
diagonal entry has absolute value $1$. -/
theorem isPlanarNonhyperbolicFixedPt_iff_of_triangular {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (htri : planarJacobianMatrix W z 0 1 = 0 ∨ planarJacobianMatrix W z 1 0 = 0) :
    IsPlanarNonhyperbolicFixedPt W z ↔
      |planarJacobianMatrix W z 0 0| = 1 ∨ |planarJacobianMatrix W z 1 1| = 1 := by
  have hroots := isQuadraticRootPair_diag_of_triangular htri
  have heig := fun μ ↦ isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots (μ := μ)
  rw [isPlanarNonhyperbolicFixedPt_iff]
  constructor
  · rintro ⟨_, _, μ, hμ, h1⟩
    rcases (heig μ).mp hμ with rfl | rfl
    · exact Or.inl (by simpa [Complex.norm_real, Real.norm_eq_abs] using h1)
    · exact Or.inr (by simpa [Complex.norm_real, Real.norm_eq_abs] using h1)
  · rintro (h0 | h1)
    · exact ⟨hfix, hdiff, _, (heig _).mpr (Or.inl rfl),
        by simpa [Complex.norm_real, Real.norm_eq_abs] using h0⟩
    · exact ⟨hfix, hdiff, _, (heig _).mpr (Or.inr rfl),
        by simpa [Complex.norm_real, Real.norm_eq_abs] using h1⟩

private def planarRotQuarterCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Positive nonhyperbolic witness: the quarter-turn rotation $(x, y) \mapsto (-y, x)$ has
$(0, 0)$ as a nonhyperbolic planar fixed point with unit-circle eigenvalues $\pm i$. -/
theorem isPlanarNonhyperbolicFixedPt_linear_rotQuarter :
    IsPlanarNonhyperbolicFixedPt (fun z : ℝ × ℝ ↦ (-z.2, z.1)) (0, 0) := by
  have hderiv : HasFDerivAt (fun z : ℝ × ℝ ↦ (-z.2, z.1)) planarRotQuarterCLM (0, 0) :=
    planarRotQuarterCLM.hasFDerivAt
  have hfix : Function.IsFixedPt (fun z : ℝ × ℝ ↦ (-z.2, z.1)) (0, 0) := by
    simp [Function.IsFixedPt]
  refine (isPlanarNonhyperbolicFixedPt_iff_trace_det hfix hderiv.differentiableAt).mpr ?_
  right; right
  rw [trace_planarJacobianMatrix_of_hasFDerivAt hderiv,
    det_planarJacobianMatrix_of_hasFDerivAt hderiv]
  simp [planarRotQuarterCLM]

/-- Negative guard witness: a discontinuous map fixing $(0, 0)$ whose totalized `fderiv` vanishes
is not classified as `PaperLib.Dynamics.IsPlanarAttractingFixedPt`. -/
theorem not_isPlanarAttractingFixedPt_discontinuous :
    ¬ IsPlanarAttractingFixedPt
      (fun z : ℝ × ℝ ↦ if z = (0, 0) then (0, 0) else (10, 10)) (0, 0) := by
  classical
  rintro ⟨_, hdiff, _⟩
  let F : ℝ × ℝ → ℝ × ℝ := fun z ↦ if z = (0, 0) then (0, 0) else (10, 10)
  have hcont : ContinuousAt F (0, 0) := hdiff.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hmap⟩ := hcont 1 zero_lt_one
  let z : ℝ × ℝ := (δ / 2, 0)
  have hz_ne : z ≠ (0, 0) := fun heq ↦ by
    have := congrArg Prod.fst heq
    dsimp [z] at this
    linarith
  have hz_dist : dist z (0, 0) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_zero,
      abs_of_pos (half_pos hδ)]
    exact max_lt (half_lt_self hδ) hδ
  have hlt : dist (F z) (F (0, 0)) < 1 := hmap hz_dist
  simp only [F, hz_ne, ↓reduceIte, Prod.dist_eq] at hlt
  norm_num at hlt

end PlanarStabilityExtensions

end PaperLib.Dynamics

/-! ### 2. Discrete-Time LaSalle Invariance Principle -/

namespace PaperLib.Dynamics.NeimarkSacker

section DiscreteLaSalle

open Filter Topology

private lemma iterate_mem_of_mapsTo {X : Type*} {T : X → X} {K : Set X}
    (hinv : Set.MapsTo T K K) {x₀ : X} (hx₀ : x₀ ∈ K) (n : ℕ) :
    T^[n] x₀ ∈ K := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hinv ih

/-- Along any orbit starting in a forward-invariant set $K$ on which $L(T(x)) \le L(x)$, the
Lyapunov sequence $n \mapsto L(T^n(x_0))$ is antitone. -/
theorem antitone_lyapunov_iterate {X : Type*} {T : X → X} {K : Set X}
    (hinv : Set.MapsTo T K K) {L : X → ℝ} (hdec : ∀ x ∈ K, L (T x) ≤ L x)
    {x₀ : X} (hx₀ : x₀ ∈ K) :
    Antitone (fun n ↦ L (T^[n] x₀)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hdec _ (iterate_mem_of_mapsTo hinv hx₀ n)

variable {X : Type*} [TopologicalSpace X]

/-- On a compact forward-invariant set $K$ with continuous Lyapunov function $L$ satisfying
$L(T(x)) \le L(x)$ on $K$, the Lyapunov sequence $n \mapsto L(T^n(x_0))$ converges to a finite
limit. -/
theorem exists_tendsto_lyapunov_iterate {T : X → X} {K : Set X}
    (hK : IsCompact K) (hinv : Set.MapsTo T K K) {L : X → ℝ}
    (hL : ContinuousOn L K) (hdec : ∀ x ∈ K, L (T x) ≤ L x)
    {x₀ : X} (hx₀ : x₀ ∈ K) :
    ∃ c : ℝ, Tendsto (fun n ↦ L (T^[n] x₀)) atTop (𝓝 c) := by
  have hanti : Antitone (fun n ↦ L (T^[n] x₀)) := antitone_lyapunov_iterate hinv hdec hx₀
  have hbdd : BddBelow (Set.range (fun n ↦ L (T^[n] x₀))) := by
    refine (hK.bddBelow_image hL).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨T^[n] x₀, iterate_mem_of_mapsTo hinv hx₀ n, rfl⟩
  exact ⟨⨅ n, L (T^[n] x₀), tendsto_atTop_ciInf hanti hbdd⟩

/-- Discrete-time LaSalle invariance principle: for a continuous self-map $T$ of a compact
forward-invariant subset $K$ of a Hausdorff space and a continuous Lyapunov function $L$ with
$L \circ T \le L$ on $K$, every cluster point $z$ of the orbit $T^n(x_0)$ ($x_0 \in K$) belongs to
$K$, satisfies $L(T(z)) = L(z)$, and has $T(z)$ as a cluster point of the same orbit. -/
theorem discrete_lasalle_clusterPt [T2Space X] {T : X → X} {K : Set X}
    (hK : IsCompact K) (hT : ContinuousOn T K) (hinv : Set.MapsTo T K K)
    {L : X → ℝ} (hL : ContinuousOn L K) (hdec : ∀ x ∈ K, L (T x) ≤ L x)
    {x₀ : X} (hx₀ : x₀ ∈ K) {z : X}
    (hz : MapClusterPt z atTop (fun n ↦ T^[n] x₀)) :
    z ∈ K ∧ L (T z) = L z ∧ MapClusterPt (T z) atTop (fun n ↦ T^[n] x₀) := by
  have hmem : ∀ n, T^[n] x₀ ∈ K := iterate_mem_of_mapsTo hinv hx₀
  have hmem_ev : ∀ᶠ n in atTop, T^[n] x₀ ∈ K := Eventually.of_forall hmem
  have hzK : z ∈ K := hK.isClosed.mem_of_mapClusterPt hz hmem_ev
  have hle_K : map (fun n ↦ T^[n] x₀) atTop ≤ 𝓟 K :=
    le_principal_iff.2 (mem_map.2 hmem_ev)
  have hTz_cl : MapClusterPt (T z) atTop (fun n ↦ T^[n] x₀) := by
    have hcomp : MapClusterPt (T z) atTop (T ∘ fun n ↦ T^[n] x₀) := by
      have hcont : Tendsto T (𝓝 z ⊓ map (fun n ↦ T^[n] x₀) atTop) (𝓝 (T z)) :=
        (hT.continuousWithinAt hzK).mono_left (inf_le_inf_left _ hle_K)
      exact hz.tendsto_comp' hcont
    have hshift : (T ∘ fun n ↦ T^[n] x₀) = (fun n ↦ T^[n] x₀) ∘ (fun n ↦ n + 1) := by
      ext n
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    rw [hshift, mapClusterPt_comp, map_add_atTop_eq_nat] at hcomp
    exact hcomp
  obtain ⟨c, hc⟩ := exists_tendsto_lyapunov_iterate hK hinv hL hdec hx₀
  have hL_eq : ∀ w ∈ K, MapClusterPt w atTop (fun n ↦ T^[n] x₀) → L w = c := by
    intro w hwK hwcl
    have hLcl : MapClusterPt (L w) atTop (L ∘ fun n ↦ T^[n] x₀) := by
      have hcont : Tendsto L (𝓝 w ⊓ map (fun n ↦ T^[n] x₀) atTop) (𝓝 (L w)) :=
        (hL.continuousWithinAt hwK).mono_left (inf_le_inf_left _ hle_K)
      exact hwcl.tendsto_comp' hcont
    have hne : NeBot (𝓝 (L w) ⊓ 𝓝 c) := (hLcl.clusterPt.mono hc).neBot
    exact eq_of_nhds_neBot hne
  exact ⟨hzK, (hL_eq (T z) (hinv hzK) hTz_cl).trans (hL_eq z hzK hz).symm, hTz_cl⟩

/-- Iterated form of the discrete-time LaSalle invariance principle: for every cluster point $z$ of
$T^n(x_0)$ and every $k \in \mathbb{N}$, $T^k(z) \in K$, $L(T^k(z)) = L(z)$, and $T^k(z)$ is also
a cluster point of the orbit. -/
theorem discrete_lasalle_clusterPt_iterate [T2Space X] {T : X → X} {K : Set X}
    (hK : IsCompact K) (hT : ContinuousOn T K) (hinv : Set.MapsTo T K K)
    {L : X → ℝ} (hL : ContinuousOn L K) (hdec : ∀ x ∈ K, L (T x) ≤ L x)
    {x₀ : X} (hx₀ : x₀ ∈ K) {z : X}
    (hz : MapClusterPt z atTop (fun n ↦ T^[n] x₀)) (k : ℕ) :
    T^[k] z ∈ K ∧ L (T^[k] z) = L z ∧ MapClusterPt (T^[k] z) atTop (fun n ↦ T^[n] x₀) := by
  induction k with
  | zero =>
    have hstep := discrete_lasalle_clusterPt hK hT hinv hL hdec hx₀ hz
    exact ⟨hstep.1, rfl, hz⟩
  | succ k ih =>
    have hstep := discrete_lasalle_clusterPt hK hT hinv hL hdec hx₀ ih.2.2
    rw [Function.iterate_succ_apply']
    exact ⟨hinv ih.1, hstep.2.1.trans ih.2.1, hstep.2.2⟩

/-- If an orbit $T^n(x_0)$ remains in a compact set $K$ and admits at most one cluster point $p$,
then $T^n(x_0) \to p$ as $n \to \infty$. -/
theorem tendsto_iterate_of_unique_clusterPt {T : X → X} {K : Set X}
    (hK : IsCompact K) {x₀ p : X} (hmem : ∀ n, T^[n] x₀ ∈ K)
    (huniq : ∀ z, MapClusterPt z atTop (fun n ↦ T^[n] x₀) → z = p) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) :=
  hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem)
    (fun z _ hz ↦ huniq z hz)

end DiscreteLaSalle

end PaperLib.Dynamics.NeimarkSacker
