/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MetricGraph.MorseHopf
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Hilbert $L^2$-Sphere, Constrained Calculus, and Mountain Pass Minimax Levels

This module defines the constrained $L^2$-sphere $S_\mu = \{u \in E \mid \|j u\|_H^2 = \mu\}$,
its tangent space $T_u S_\mu$, the constrained derivative norm $\|L|_{T_u S_\mu}\|$ together with
its exact Lagrange-multiplier representation, uniform closed-ball $\alpha$-Hölder continuity of
first and second Fréchet derivatives (`PaperLib.CalculusOfVariations.IsLocallyHolderDeriv`), the
constrained second derivative $D^2 \phi(u)$, the approximate constrained Morse index
$\tilde{m}_\theta(u)$, and the constrained mountain pass path space and minimax level
`PaperLib.CalculusOfVariations.sphereMountainPassPaths`,
`PaperLib.CalculusOfVariations.sphereMountainPassLevel`.

## Main declarations

- `PaperLib.CalculusOfVariations.hilbertSphere`,
  `PaperLib.CalculusOfVariations.hilbertSphereTangent`,
  `PaperLib.CalculusOfVariations.constrainedDerivNorm`:
  constrained $L^2$-sphere, tangent space, and constrained derivative norm with its exact
  Lagrange-multiplier representation
  (`PaperLib.CalculusOfVariations.constrainedDerivNorm_eq_norm_sub_lagrange`) and
  oblique tangent-projection estimate
  (`PaperLib.CalculusOfVariations.abs_sub_lagrange_le_constrainedDerivNorm`).
- `PaperLib.CalculusOfVariations.IsLocallyHolderDeriv`,
  `PaperLib.CalculusOfVariations.constrainedSecondDeriv`,
  `PaperLib.CalculusOfVariations.approxConstrainedMorseIndex`,
  `PaperLib.CalculusOfVariations.exists_finrank_eq_isNegDefOn_of_le_approxConstrainedMorseIndex`:
  uniform closed-ball $C^{2,\alpha}$ regularity on normed spaces, constrained second derivative
  $D^2 \phi(u)$, approximate constrained Morse index $\tilde{m}_\theta(u)$, and extraction of
  $k$-dimensional negative-definite subspaces of $T_u S_\mu$.
- `PaperLib.CalculusOfVariations.sphereMountainPassPaths`,
  `PaperLib.CalculusOfVariations.sphereMountainPassLevel`: mountain pass path space
  on `PaperLib.CalculusOfVariations.hilbertSphere` and its minimax level, together with monotonicity
  and a.e. differentiability (`PaperLib.CalculusOfVariations.antitone_sphereMountainPassLevel`,
  `PaperLib.CalculusOfVariations.ae_differentiableAt_deriv_nonpos_of_antitone`).

## Source correspondence

- Borthwick--Chang--Jeanjean--Soave (2024) / Fang--Ghoussoub (1994), Section 3 (preliminary
  definitions and monotonicity of the constrained minimax level).

## References

* J. Borthwick, X. Chang, L. Jeanjean, and N. Soave, *Bounded Palais--Smale sequences with
  Morse type information for some constrained functionals*, Trans. Amer. Math. Soc. **377**
  (2024), 4481--4517.
* G. Fang and N. Ghoussoub, *Morse-type information on Palais--Smale sequences obtained by
  minimax principles*, Comm. Pure Appl. Math. **47** (1994), 1595--1653.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace PaperLib.CalculusOfVariations

/-! ### Constrained $L^2$-sphere, tangent space, and Lagrange multiplier bounds -/

section SphereAndTangent

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The constrained $L^2$-sphere $\{u \in E \mid \|j u\|_H^2 = \mu\}$ associated to a continuous
linear map `j : E →L[ℝ] H` and level `μ : ℝ`. -/
def hilbertSphere (j : E →L[ℝ] H) (μ : ℝ) : Set E :=
  {u : E | ‖j u‖ ^ 2 = μ}

/-- Definitional equality for `PaperLib.CalculusOfVariations.hilbertSphere`. -/
theorem hilbertSphere_def (j : E →L[ℝ] H) (μ : ℝ) :
    hilbertSphere j μ = {u : E | ‖j u‖ ^ 2 = μ} := by rfl

/-- Membership characterization for `PaperLib.CalculusOfVariations.hilbertSphere`. -/
@[simp, grind =]
theorem mem_hilbertSphere_iff {j : E →L[ℝ] H} {μ : ℝ} {u : E} :
    u ∈ hilbertSphere j μ ↔ ‖j u‖ ^ 2 = μ := by exact Iff.rfl

/-- The constrained $L^2$-sphere `PaperLib.CalculusOfVariations.hilbertSphere j μ` is closed in
`E`. -/
theorem isClosed_hilbertSphere (j : E →L[ℝ] H) (μ : ℝ) :
    IsClosed (hilbertSphere j μ) :=
  isClosed_eq ((j.continuous.norm).pow 2) continuous_const

/-- The tangent space $T_u S_\mu = \ker \langle j u, j \cdot \rangle_H$ to the constrained
$L^2$-sphere at `u : E`. -/
noncomputable def hilbertSphereTangent (j : E →L[ℝ] H) (u : E) : Submodule ℝ E :=
  LinearMap.ker ((innerSL ℝ (j u)).comp j).toLinearMap

/-- Definitional equality for `PaperLib.CalculusOfVariations.hilbertSphereTangent`. -/
theorem hilbertSphereTangent_def (j : E →L[ℝ] H) (u : E) :
    hilbertSphereTangent j u = LinearMap.ker ((innerSL ℝ (j u)).comp j).toLinearMap := by rfl

/-- Membership characterization for `PaperLib.CalculusOfVariations.hilbertSphereTangent`. -/
@[simp, grind =]
theorem mem_hilbertSphereTangent_iff {j : E →L[ℝ] H} {u v : E} :
    v ∈ hilbertSphereTangent j u ↔ ⟪j u, j v⟫_ℝ = 0 := by exact Iff.rfl

/-- The tangent space `PaperLib.CalculusOfVariations.hilbertSphereTangent j u` is a closed subspace
of `E`. -/
theorem isClosed_hilbertSphereTangent (j : E →L[ℝ] H) (u : E) :
    IsClosed (hilbertSphereTangent j u : Set E) :=
  isClosed_eq ((innerSL ℝ (j u)).comp j).continuous continuous_const

/-- The norm `‖L|_{T_u S_\mu}‖` of a continuous linear functional `L : E →L[ℝ] ℝ` restricted to the
tangent space `PaperLib.CalculusOfVariations.hilbertSphereTangent j u`. -/
noncomputable def constrainedDerivNorm (j : E →L[ℝ] H) (u : E) (L : E →L[ℝ] ℝ) : ℝ :=
  ‖L.comp (hilbertSphereTangent j u).subtypeL‖

/-- Definitional equality for `PaperLib.CalculusOfVariations.constrainedDerivNorm`. -/
theorem constrainedDerivNorm_def (j : E →L[ℝ] H) (u : E) (L : E →L[ℝ] ℝ) :
    constrainedDerivNorm j u L = ‖L.comp (hilbertSphereTangent j u).subtypeL‖ := by rfl

/-- Nonnegativity of `PaperLib.CalculusOfVariations.constrainedDerivNorm`. -/
theorem constrainedDerivNorm_nonneg (j : E →L[ℝ] H) (u : E) (L : E →L[ℝ] ℝ) :
    0 ≤ constrainedDerivNorm j u L := by
  rw [constrainedDerivNorm_def]
  exact norm_nonneg (L.comp (hilbertSphereTangent j u).subtypeL)

/-- For `u ∈ hilbertSphere j μ` with `0 < μ`, the oblique tangent projection
`v - (⟪j u, j v⟫_ℝ / μ) • u` belongs to `hilbertSphereTangent j u`. -/
theorem sub_inner_div_smul_mem_hilbertSphereTangent {j : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {u : E} (hu : u ∈ hilbertSphere j μ) (v : E) :
    v - (⟪j u, j v⟫_ℝ / μ) • u ∈ hilbertSphereTangent j u := by
  rw [mem_hilbertSphereTangent_iff, map_sub, map_smul, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, mem_hilbertSphere_iff.mp hu]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  field_simp [hμ_ne]
  ring

/-- Lagrange-multiplier bound on `E`: for `u ∈ hilbertSphere j μ` (`0 < μ`), every `v : E`
satisfies `|L v - (L u / μ) * ⟪j u, j v⟫_ℝ| ≤ constrainedDerivNorm j u L *
‖v - (⟪j u, j v⟫_ℝ / μ) • u‖`. -/
theorem abs_sub_lagrange_le_constrainedDerivNorm {j : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {u : E} (hu : u ∈ hilbertSphere j μ) (L : E →L[ℝ] ℝ) (v : E) :
    |L v - (L u / μ) * ⟪j u, j v⟫_ℝ| ≤
      constrainedDerivNorm j u L * ‖v - (⟪j u, j v⟫_ℝ / μ) • u‖ := by
  let w : hilbertSphereTangent j u :=
    ⟨v - (⟪j u, j v⟫_ℝ / μ) • u, sub_inner_div_smul_mem_hilbertSphereTangent hμ hu v⟩
  have hval : L.comp (hilbertSphereTangent j u).subtypeL w = L v - (L u / μ) * ⟪j u, j v⟫_ℝ := by
    change L (v - (⟪j u, j v⟫_ℝ / μ) • u) = L v - (L u / μ) * ⟪j u, j v⟫_ℝ
    rw [map_sub, map_smul, smul_eq_mul]
    ring
  have hnorm := (L.comp (hilbertSphereTangent j u).subtypeL).le_opNorm w
  rw [hval, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- Exact Lagrange-multiplier norm identity on a Hilbert space `E`: for `u ∈ hilbertSphere j μ`
(`0 < μ`), letting `g` be the Riesz representative of `v ↦ ⟪j u, j v⟫_ℝ` in `E`,
`constrainedDerivNorm j u L = ‖L - (L g / ‖g‖ ^ 2) • ((innerSL ℝ (j u)).comp j)‖`. -/
theorem constrainedDerivNorm_eq_norm_sub_lagrange [CompleteSpace E]
    {j : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u : E} (hu : u ∈ hilbertSphere j μ)
    (L : E →L[ℝ] ℝ) :
    let g : E := (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ (j u)).comp j)
    constrainedDerivNorm j u L = ‖L - (L g / ‖g‖ ^ 2) • ((innerSL ℝ (j u)).comp j)‖ := by
  intro g
  let ψ : E →L[ℝ] ℝ := (innerSL ℝ (j u)).comp j
  let L₁ : E →L[ℝ] ℝ := L - (L g / ‖g‖ ^ 2) • ψ
  have hg_inner : ∀ x : E, ⟪g, x⟫_ℝ = ψ x := fun x ↦ by
    simp [g, ψ]
  have hψu : ψ u = μ := by
    simpa [ψ, real_inner_self_eq_norm_sq] using mem_hilbertSphere_iff.mp hu
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have h0 := hg_inner u
    rw [hg0, inner_zero_left, hψu] at h0
    linarith
  have hg_sq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
  have hL₁_g : L₁ g = 0 := by
    have hψg : ψ g = ‖g‖ ^ 2 := by
      rw [← hg_inner g, real_inner_self_eq_norm_sq]
    change L g - (L g / ‖g‖ ^ 2) * ψ g = 0
    rw [hψg]
    have hne : ‖g‖ ^ 2 ≠ 0 := hg_sq_pos.ne'
    field_simp [hne]
    ring
  refine le_antisymm ?_ ?_
  · rw [constrainedDerivNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L₁) fun w ↦ ?_
    have hψw : ψ w.1 = 0 := mem_hilbertSphereTangent_iff.mp w.2
    have hLw : L.comp (hilbertSphereTangent j u).subtypeL w = L₁ w.1 := by
      change L w.1 = L w.1 - (L g / ‖g‖ ^ 2) * ψ w.1
      rw [hψw, mul_zero, sub_zero]
    rw [hLw]
    exact L₁.le_opNorm w.1
  · refine ContinuousLinearMap.opNorm_le_bound _ (constrainedDerivNorm_nonneg j u L) fun v ↦ ?_
    let c : ℝ := ⟪g, v⟫_ℝ / ‖g‖ ^ 2
    let vT : E := v - c • g
    have hvT_inner : ⟪g, vT⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hne : ‖g‖ ^ 2 ≠ 0 := hg_sq_pos.ne'
      dsimp [c]
      field_simp [hne]
      ring
    have hvT_mem : vT ∈ hilbertSphereTangent j u := by
      rw [mem_hilbertSphereTangent_iff]
      exact (hg_inner vT).symm.trans hvT_inner
    have hv_eq : v = vT + c • g := by simp [vT]
    have hL₁_v : L₁ v = L vT := by
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, hL₁_g, smul_zero, add_zero]
      change L vT - (L g / ‖g‖ ^ 2) * ψ vT = L vT
      rw [← hg_inner vT, hvT_inner, mul_zero, sub_zero]
    have hnorm_sq : ‖v‖ ^ 2 = ‖vT‖ ^ 2 + ‖c • g‖ ^ 2 := by
      have hvT_inner' : ⟪vT, g⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvT_inner
      conv_lhs => rw [hv_eq]
      rw [norm_add_sq_real, inner_smul_right, hvT_inner', mul_zero, mul_zero, add_zero]
    have hvT_norm_le : ‖vT‖ ≤ ‖v‖ := by
      have hsq_le : ‖vT‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [hnorm_sq]
        linarith [sq_nonneg ‖c • g‖]
      nlinarith [hsq_le, norm_nonneg vT, norm_nonneg v]
    have hbound := (L.comp (hilbertSphereTangent j u).subtypeL).le_opNorm ⟨vT, hvT_mem⟩
    rw [hL₁_v]
    exact hbound.trans (mul_le_mul_of_nonneg_left hvT_norm_le (constrainedDerivNorm_nonneg j u L))

/-- If `0 ≤ δ < constrainedDerivNorm j u L`, there exists a unit tangent vector
`v ∈ hilbertSphereTangent j u` with `‖v‖ = 1` and `L v < -δ`. -/
theorem exists_unit_mem_tangent_apply_lt_neg {j : E →L[ℝ] H} {u : E} {L : E →L[ℝ] ℝ} {δ : ℝ}
    (hδ_nn : 0 ≤ δ) (hδ : δ < constrainedDerivNorm j u L) :
    ∃ v ∈ hilbertSphereTangent j u, ‖v‖ = 1 ∧ L v < -δ := by
  have hex : ∃ w : hilbertSphereTangent j u, ‖w‖ = 1 ∧ δ < |L w.1| := by
    by_contra! hle
    have hbound : constrainedDerivNorm j u L ≤ δ := by
      rw [constrainedDerivNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hδ_nn fun w ↦ ?_
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let w₁ : hilbertSphereTangent j u := (‖w‖⁻¹) • w
        have hw₁ : ‖w₁‖ = 1 := by
          change ‖(‖w‖⁻¹ : ℝ) • (w : E)‖ = 1
          have hwe : ‖(w : E)‖ = ‖w‖ := rfl
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hwe, inv_mul_cancel₀ hpos.ne']
        have h1 : |L w₁.1| ≤ δ := hle w₁ hw₁
        have hscale : L.comp (hilbertSphereTangent j u).subtypeL w = ‖w‖ * L w₁.1 := by
          change L w.1 = ‖w‖ * L (‖w‖⁻¹ • w.1)
          rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        rw [hscale, Real.norm_eq_abs, abs_mul, abs_of_pos hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 hpos.le
    linarith
  obtain ⟨w, hw_norm, hw_abs⟩ := hex
  rcases lt_or_ge (L w.1) 0 with hneg | hnonneg
  · refine ⟨w.1, w.2, hw_norm, ?_⟩
    rw [abs_of_neg hneg] at hw_abs
    linarith
  · refine ⟨-w.1, (hilbertSphereTangent j u).neg_mem w.2, by simpa using hw_norm, ?_⟩
    rw [abs_of_nonneg hnonneg] at hw_abs
    rw [map_neg]
    linarith

end SphereAndTangent

/-! ### Uniform closed-ball $\alpha$-Hölder derivatives -/

section HolderDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A $C^2$ functional `φ : E → ℝ` satisfies `IsLocallyHolderDeriv φ α` ($0 < \alpha \le 1$) if
on every bounded closed ball `‖u‖ ≤ R` (`R > 0`), both `fderiv ℝ φ` and
`fderiv ℝ (fderiv ℝ φ)` satisfy a uniform $\alpha$-Hölder estimate with some constant `M > 0`.
In infinite-dimensional normed spaces, this closed-ball uniformity is strictly stronger than
pointwise local $\alpha$-Hölder continuity. -/
@[expose]
def IsLocallyHolderDeriv (φ : E → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ContDiff ℝ 2 φ ∧
    ∀ R > 0, ∃ M > 0, ∀ u₁ u₂, ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
        ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α

/-- Definitional equality for `PaperLib.CalculusOfVariations.IsLocallyHolderDeriv`. -/
theorem isLocallyHolderDeriv_def (φ : E → ℝ) (α : ℝ) :
    IsLocallyHolderDeriv φ α =
      (0 < α ∧ α ≤ 1 ∧ ContDiff ℝ 2 φ ∧
        ∀ R > 0, ∃ M > 0, ∀ u₁ u₂, ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
          ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
            ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤
              M * ‖u₁ - u₂‖ ^ α) :=
  rfl

/-- Equivalence unfolding `PaperLib.CalculusOfVariations.IsLocallyHolderDeriv` into
$\alpha \in (0, 1]$, $C^2$ regularity, and uniform $\alpha$-Hölder bounds on first and second
Fréchet derivatives on every bounded closed ball `‖u‖ ≤ R`. -/
@[grind =]
theorem isLocallyHolderDeriv_iff {φ : E → ℝ} {α : ℝ} :
    IsLocallyHolderDeriv φ α ↔
      0 < α ∧ α ≤ 1 ∧ ContDiff ℝ 2 φ ∧
        ∀ R > 0, ∃ M > 0, ∀ u₁ u₂, ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
          ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
            ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤
              M * ‖u₁ - u₂‖ ^ α :=
  Iff.rfl

end HolderDeriv

/-! ### Constrained second derivative and approximate Morse index -/

section SecondDerivAndMorse

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The constrained second derivative bilinear form
$D^2 \phi(u)(v, w) =
\phi''(u)(v, w) - \frac{\phi'(u) u}{\|j u\|_H^2} \langle j v, j w \rangle_H$. -/
noncomputable def constrainedSecondDeriv (j : E →L[ℝ] H) (φ : E → ℝ) (u v w : E) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) u v w - (fderiv ℝ φ u u / ‖j u‖ ^ 2) * ⟪j v, j w⟫_ℝ

/-- Definitional equality for `PaperLib.CalculusOfVariations.constrainedSecondDeriv`. -/
theorem constrainedSecondDeriv_def (j : E →L[ℝ] H) (φ : E → ℝ) (u v w : E) :
    constrainedSecondDeriv j φ u v w =
      fderiv ℝ (fderiv ℝ φ) u v w - (fderiv ℝ φ u u / ‖j u‖ ^ 2) * ⟪j v, j w⟫_ℝ := by
  rfl

/-- Positive 2-homogeneity of the quadratic form `v ↦ constrainedSecondDeriv j φ u v v`. -/
theorem constrainedSecondDeriv_smul_self (j : E →L[ℝ] H) (φ : E → ℝ) (u : E) (r : ℝ) (v : E) :
    constrainedSecondDeriv j φ u (r • v) (r • v) =
      r ^ 2 * constrainedSecondDeriv j φ u v v := by
  simp only [constrainedSecondDeriv_def, map_smul, smul_apply, smul_eq_mul,
    inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- The approximate constrained Morse index $\tilde{m}_\theta(u)$ of `φ` at `u` with threshold
`θ`, defined as the extended $\mathbb{N}_\infty$ Morse index of the shifted quadratic form
$v \mapsto D^2 \phi(u)(v, v) + \theta \|v\|_E^2$ on
`PaperLib.CalculusOfVariations.hilbertSphereTangent j u`. -/
noncomputable def approxConstrainedMorseIndex (j : E →L[ℝ] H) (φ : E → ℝ)
    (u : E) (θ : ℝ) : ℕ∞ :=
  Submodule.enatMorseIndex
    (fun v : hilbertSphereTangent j u ↦ constrainedSecondDeriv j φ u v.1 v.1 + θ * ‖v.1‖ ^ 2)

/-- Definitional equality for `PaperLib.CalculusOfVariations.approxConstrainedMorseIndex`. -/
theorem approxConstrainedMorseIndex_def (j : E →L[ℝ] H) (φ : E → ℝ) (u : E) (θ : ℝ) :
    approxConstrainedMorseIndex j φ u θ =
      Submodule.enatMorseIndex
        (fun v : hilbertSphereTangent j u ↦
          constrainedSecondDeriv j φ u v.1 v.1 + θ * ‖v.1‖ ^ 2) := by
  rfl

/-- If `(k : ℕ∞) ≤ approxConstrainedMorseIndex j φ u θ`, there exists a `k`-dimensional
subspace `W ≤ hilbertSphereTangent j u` on which
`constrainedSecondDeriv j φ u w w + θ * ‖w‖ ^ 2 < 0` for every nonzero `w ∈ W`. -/
theorem exists_finrank_eq_isNegDefOn_of_le_approxConstrainedMorseIndex
    {j : E →L[ℝ] H} {φ : E → ℝ} {u : E} {θ : ℝ} {k : ℕ}
    (hk : (k : ℕ∞) ≤ approxConstrainedMorseIndex j φ u θ) :
    ∃ W : Submodule ℝ E, W ≤ hilbertSphereTangent j u ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = k ∧
      ∀ w ∈ W, w ≠ 0 → constrainedSecondDeriv j φ u w w + θ * ‖w‖ ^ 2 < 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨⊥, bot_le, inferInstance, finrank_bot ℝ E,
      fun w hw hw0 ↦ False.elim (hw0 ((Submodule.mem_bot ℝ).mp hw))⟩
  · let T := hilbertSphereTangent j u
    let Q : T → ℝ := fun v ↦ constrainedSecondDeriv j φ u v.1 v.1 + θ * ‖v.1‖ ^ 2
    have hex_Y : ∃ (Y : Submodule ℝ T) (_ : FiniteDimensional ℝ Y),
        Y.IsNegDefOn Q ∧ k ≤ Module.finrank ℝ Y := by
      by_contra! hno
      have hsup : Submodule.enatMorseIndex Q ≤ ((k - 1 : ℕ) : ℕ∞) := by
        rw [Submodule.enatMorseIndex_le_iff]
        intro Y hfd hY
        have hlt : Module.finrank ℝ Y < k := hno Y hfd hY
        have hle : Module.finrank ℝ Y ≤ k - 1 := Nat.le_sub_one_of_lt hlt
        exact_mod_cast hle
      have hk_le : (k : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := hk.trans hsup
      have hk_nat : k ≤ k - 1 := by exact_mod_cast hk_le
      omega
    obtain ⟨Y, hY_fd, hY_neg, hY_rank⟩ := hex_Y
    let b := Module.finBasis ℝ Y
    let f : Fin k → T := fun i ↦ Y.subtype (b (Fin.castLE hY_rank i))
    have hf_li : LinearIndependent ℝ f :=
      (b.linearIndependent.comp _ (Fin.castLE_injective hY_rank)).map'
        Y.subtype (Submodule.ker_subtype Y)
    let W_T : Submodule ℝ T := Submodule.span ℝ (Set.range f)
    let W : Submodule ℝ E := W_T.map T.subtype
    have hW_T_le : W_T ≤ Y := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b (Fin.castLE hY_rank i)).2
    have hW_le : W ≤ T := by
      rintro _ ⟨v, _, rfl⟩
      exact v.2
    have hW_T_fd : FiniteDimensional ℝ W_T :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    have hW_fd : FiniteDimensional ℝ W := Module.Finite.map W_T T.subtype
    have hW_T_rank : Module.finrank ℝ W_T = k := by
      simpa [W_T] using finrank_span_eq_card hf_li
    have hW_rank : Module.finrank ℝ W = k := by
      rw [Submodule.finrank_map_subtype_eq, hW_T_rank]
    refine ⟨W, hW_le, hW_fd, hW_rank, ?_⟩
    rintro w ⟨v, hv_mem, rfl⟩ hw_ne
    have hv_ne : v ≠ 0 := fun h0 ↦ hw_ne (by simp [h0])
    exact hY_neg v (hW_T_le hv_mem) hv_ne

/-- If `2 ≤ approxConstrainedMorseIndex j φ u θ`, there exists a $2$-dimensional subspace
`W ≤ hilbertSphereTangent j u` on which `constrainedSecondDeriv j φ u w w + θ * ‖w‖ ^ 2 < 0`
for every nonzero `w ∈ W`. -/
theorem exists_finrank_two_isNegDefOn_of_two_le_approxConstrainedMorseIndex
    {j : E →L[ℝ] H} {φ : E → ℝ} {u : E} {θ : ℝ}
    (h2 : 2 ≤ approxConstrainedMorseIndex j φ u θ) :
    ∃ W : Submodule ℝ E, W ≤ hilbertSphereTangent j u ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = 2 ∧
      ∀ w ∈ W, w ≠ 0 → constrainedSecondDeriv j φ u w w + θ * ‖w‖ ^ 2 < 0 :=
  exists_finrank_eq_isNegDefOn_of_le_approxConstrainedMorseIndex (k := 2) (by exact_mod_cast h2)

end SecondDerivAndMorse

/-! ### Continuous path suprema and mountain pass minimax levels -/

section ContinuousPathSup

variable {E : Type*} [TopologicalSpace E]

/-- Pointwise upper bound on a continuous function along a path by the supremum of its range. -/
theorem le_sSup_range_comp {Φ : E → ℝ} (hΦ : Continuous Φ) (γ : C(Icc (0 : ℝ) 1, E))
    (t : Icc (0 : ℝ) 1) : Φ (γ t) ≤ sSup (Set.range (Φ ∘ γ)) :=
  le_csSup (isCompact_range (hΦ.comp γ.continuous)).bddAbove (Set.mem_range_self t)

/-- Characterization of `sSup (Set.range (Φ ∘ γ)) ≤ M` for continuous `Φ`. -/
theorem sSup_range_comp_le_iff {Φ : E → ℝ} (hΦ : Continuous Φ)
    {γ : C(Icc (0 : ℝ) 1, E)} {M : ℝ} :
    sSup (Set.range (Φ ∘ γ)) ≤ M ↔ ∀ t : Icc (0 : ℝ) 1, Φ (γ t) ≤ M := by
  have hne : (Set.range (Φ ∘ γ)).Nonempty := ⟨Φ (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩), ⟨_, rfl⟩⟩
  exact ⟨fun h t ↦ (le_sSup_range_comp hΦ γ t).trans h,
    fun h ↦ csSup_le hne (Set.forall_mem_range.mpr h)⟩

end ContinuousPathSup

section MountainPassAndMonotonicity

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set of continuous paths on `PaperLib.CalculusOfVariations.hilbertSphere j μ` joining `w₁`
at `t = 0` to `w₂` at `t = 1`. -/
@[expose]
def sphereMountainPassPaths (j : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E) : Set C(Icc (0 : ℝ) 1, E) :=
  {γ | (∀ t, γ t ∈ hilbertSphere j μ) ∧
    γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = w₁ ∧
    γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = w₂}

/-- Definitional equality for `PaperLib.CalculusOfVariations.sphereMountainPassPaths`. -/
theorem sphereMountainPassPaths_def (j : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E) :
    sphereMountainPassPaths j μ w₁ w₂ =
      {γ | (∀ t, γ t ∈ hilbertSphere j μ) ∧
        γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = w₁ ∧
        γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = w₂} :=
  rfl

/-- Membership characterization for `PaperLib.CalculusOfVariations.sphereMountainPassPaths`. -/
@[grind =]
theorem mem_sphereMountainPassPaths_iff {j : E →L[ℝ] H} {μ : ℝ} {w₁ w₂ : E}
    {γ : C(Icc (0 : ℝ) 1, E)} :
    γ ∈ sphereMountainPassPaths j μ w₁ w₂ ↔
      (∀ t, γ t ∈ hilbertSphere j μ) ∧
        γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = w₁ ∧
        γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = w₂ :=
  Iff.rfl

/-- The mountain pass minimax level $\inf_{\gamma \in \Gamma} \sup_{t \in [0, 1]} \Phi(\gamma(t))$
over `PaperLib.CalculusOfVariations.sphereMountainPassPaths j μ w₁ w₂`. -/
noncomputable def sphereMountainPassLevel (j : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E)
    (Φ : E → ℝ) : ℝ :=
  sInf ((fun γ : C(Icc (0 : ℝ) 1, E) ↦ sSup (Set.range (Φ ∘ γ))) ''
    sphereMountainPassPaths j μ w₁ w₂)

/-- Definitional equality for `PaperLib.CalculusOfVariations.sphereMountainPassLevel`. -/
theorem sphereMountainPassLevel_def (j : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E) (Φ : E → ℝ) :
    sphereMountainPassLevel j μ w₁ w₂ Φ =
      sInf ((fun γ : C(Icc (0 : ℝ) 1, E) ↦ sSup (Set.range (Φ ∘ γ))) ''
        sphereMountainPassPaths j μ w₁ w₂) := by
  rfl

/-- The minimax set of path suprema over `sphereMountainPassPaths` is bounded below by
`Φ w₁`. -/
theorem bddBelow_sphereMountainPass {j : E →L[ℝ] H} {μ : ℝ} {w₁ w₂ : E} {Φ : E → ℝ}
    (hΦ : Continuous Φ) :
    BddBelow ((fun γ : C(Icc (0 : ℝ) 1, E) ↦ sSup (Set.range (Φ ∘ γ))) ''
      sphereMountainPassPaths j μ w₁ w₂) := by
  refine ⟨Φ w₁, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have h0 := (mem_sphereMountainPassPaths_iff.mp hγ).2.1
  have hle := le_sSup_range_comp hΦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  rwa [h0] at hle

/-- The mountain pass level `sphereMountainPassLevel` is bounded above by the supremum along any
admissible path. -/
theorem sphereMountainPassLevel_le_sSup {j : E →L[ℝ] H} {μ : ℝ} {w₁ w₂ : E} {Φ : E → ℝ}
    (hΦ : Continuous Φ) {γ : C(Icc (0 : ℝ) 1, E)} (hγ : γ ∈ sphereMountainPassPaths j μ w₁ w₂) :
    sphereMountainPassLevel j μ w₁ w₂ Φ ≤ sSup (Set.range (Φ ∘ γ)) :=
  csInf_le (bddBelow_sphereMountainPass hΦ) ⟨γ, hγ, rfl⟩

/-- If `B ≥ 0` on `hilbertSphere j μ`, then `ρ ↦ sphereMountainPassLevel j μ w₁ w₂ (A - ρ * B)`
is antitone. -/
theorem antitone_sphereMountainPassLevel {j : E →L[ℝ] H} {μ : ℝ} {w₁ w₂ : E}
    {A B : E → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hB_nn : ∀ u ∈ hilbertSphere j μ, 0 ≤ B u)
    (hΓ : (sphereMountainPassPaths j μ w₁ w₂).Nonempty) :
    Antitone (fun ρ : ℝ ↦ sphereMountainPassLevel j μ w₁ w₂ (fun u ↦ A u - ρ * B u)) := by
  intro ρ₁ ρ₂ hρ
  have hcont₁ : Continuous (fun u ↦ A u - ρ₁ * B u) := hA.sub (continuous_const.mul hB)
  have hcont₂ : Continuous (fun u ↦ A u - ρ₂ * B u) := hA.sub (continuous_const.mul hB)
  refine le_csInf ?_ ?_
  · obtain ⟨γ₀, hγ₀⟩ := hΓ
    exact ⟨_, ⟨γ₀, hγ₀, rfl⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    refine (sphereMountainPassLevel_le_sSup hcont₂ hγ).trans ?_
    rw [sSup_range_comp_le_iff hcont₂]
    intro t
    have hpt : A (γ t) - ρ₂ * B (γ t) ≤ A (γ t) - ρ₁ * B (γ t) := by
      have hmul : ρ₁ * B (γ t) ≤ ρ₂ * B (γ t) :=
        mul_le_mul_of_nonneg_right hρ (hB_nn (γ t) ((mem_sphereMountainPassPaths_iff.mp hγ).1 t))
      linarith
    exact hpt.trans (le_sSup_range_comp hcont₁ γ t)

/-- An antitone real function on `[a, b]` is differentiable with nonpositive derivative almost
everywhere on `(a, b)`. -/
theorem ae_differentiableAt_deriv_nonpos_of_antitone {a b : ℝ}
    {f : ℝ → ℝ} (hf : Antitone f) :
    ∀ᵐ ρ ∂volume.restrict (Icc a b), ρ ∈ Ioo a b ∧ DifferentiableAt ℝ f ρ ∧ deriv f ρ ≤ 0 := by
  have hmono : MonotoneOn (-f) (Icc a b) := hf.neg.monotoneOn (Icc a b)
  have hae_diff : ∀ᵐ ρ ∂volume.restrict (Icc a b), DifferentiableWithinAt ℝ (-f) (Icc a b) ρ :=
    hmono.ae_differentiableWithinAt measurableSet_Icc
  have hae_not_a : ∀ᵐ ρ ∂volume.restrict (Icc a b), ρ ≠ a :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hae_not_b : ∀ᵐ ρ ∂volume.restrict (Icc a b), ρ ≠ b :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hae_mem : ∀ᵐ ρ ∂volume.restrict (Icc a b), ρ ∈ Icc a b :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hae_diff, hae_not_a, hae_not_b, hae_mem] with ρ hdiff hna hnb hmem
  have hIoo : ρ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hmem.1 hna.symm, lt_of_le_of_ne hmem.2 hnb⟩
  have hdiff_neg : DifferentiableAt ℝ (-f) ρ :=
    hdiff.differentiableAt (Icc_mem_nhds hIoo.1 hIoo.2)
  have hdiff_f : DifferentiableAt ℝ f ρ := by simpa using hdiff_neg.neg
  have hderiv : deriv f ρ ≤ 0 := by
    have htend : Tendsto (fun t : ℝ ↦ (f t - f ρ) / (t - ρ)) (𝓝[>] ρ) (𝓝 (deriv f ρ)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope.mp hdiff_f.hasDerivAt).mono_left (nhdsGT_le_nhdsNE ρ)
      simpa only [slope_fun_def_field] using h0
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpt : f t ≤ f ρ := hf (le_of_lt ht)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpt) (sub_pos.mpr ht).le
  exact ⟨hIoo, hdiff_f, hderiv⟩

end MountainPassAndMonotonicity

end PaperLib.CalculusOfVariations
