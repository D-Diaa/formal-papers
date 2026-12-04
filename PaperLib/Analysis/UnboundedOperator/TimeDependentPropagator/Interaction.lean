/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.InteractionDyson

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Full Interaction-Picture Propagator and Schrödinger Equations

This module constructs the full interaction-picture time-dependent unitary propagator
`LinearPMap.interactionTimeDepPropagator` defined by
`U(t, s) = U₀(t) ∘L U_I(t, s) ∘L U₀(-s)` for an arbitrary self-adjoint operator
`H₀ : H →ₗ.[ℂ] H` perturbed by a strongly continuous and locally operator-norm bounded family
`V : ℝ → H →L[ℂ] H`:
1. **Groupoid law, unitarity, and joint strong continuity**
   (`LinearPMap.interactionTimeDepPropagator_comp`,
   `LinearPMap.interactionTimeDepPropagator_adjoint`,
   `LinearPMap.inner_interactionTimeDepPropagator`,
   `LinearPMap.continuous_interactionTimeDepPropagator_apply`,
   `LinearPMap.tendsto_interactionTimeDepPropagator_apply`).
2. **Mild Duhamel formula, weak Schrödinger equation, and weak-solution uniqueness**
   (`LinearPMap.interactionTimeDepPropagator_eq_free_sub_integral`,
   `LinearPMap.hasDerivAt_inner_interactionTimeDepPropagator`,
   `LinearPMap.eq_interactionTimeDepPropagator_apply_of_weak_within`,
   `LinearPMap.eq_interactionTimeDepPropagator_apply_of_weak`): holds for all strongly continuous,
   locally norm-bounded perturbations `V` without requiring `V` to be norm-differentiable.
3. **Shift-Duhamel identity and Phillips `C¹` strong Schrödinger equation**
   (`LinearPMap.interactionTimeDepPropagator_eq_shift_duhamel`,
   `LinearPMap.interactionTimeDepPropagator_mem_domain`,
   `LinearPMap.hasDerivAt_interactionTimeDepPropagator_apply`,
   `LinearPMap.interactionTimeDepPropagator_zero`,
   `LinearPMap.hasDerivAt_interactionTimeDepPropagator_zero`).

## Main declarations

* **Full propagator & algebraic/topological properties:** `LinearPMap.interactionTimeDepPropagator`,
  `LinearPMap.interactionTimeDepPropagator_def`, `LinearPMap.interactionTimeDepPropagator_apply`,
  `LinearPMap.interactionTimeDepPropagator_self`, `LinearPMap.interactionTimeDepPropagator_comp`,
  `LinearPMap.interactionTimeDepPropagator_adjoint`,
  `LinearPMap.inner_interactionTimeDepPropagator`,
  `LinearPMap.norm_interactionTimeDepPropagator_apply`,
  `LinearPMap.norm_interactionTimeDepPropagator_le_one`,
  `LinearPMap.continuous_interactionTimeDepPropagator_apply`,
  `LinearPMap.tendsto_interactionTimeDepPropagator_apply`.
* **Mild Duhamel & weak Schrödinger theory:**
  `LinearPMap.interactionTimeDepPropagator_eq_free_sub_integral`,
  `LinearPMap.hasDerivAt_inner_interactionTimeDepPropagator`,
  `LinearPMap.eq_interactionTimeDepPropagator_apply_of_weak_within`,
  `LinearPMap.eq_interactionTimeDepPropagator_apply_of_weak`.
* **Shift-Duhamel, `C¹` strong Schrödinger theory, & `V = 0` specialization:**
  `LinearPMap.interactionTimeDepPropagator_eq_shift_duhamel`,
  `LinearPMap.interactionTimeDepPropagator_mem_domain`,
  `LinearPMap.hasDerivAt_interactionTimeDepPropagator_apply`,
  `LinearPMap.interactionTimeDepPropagator_zero`,
  `LinearPMap.hasDerivAt_interactionTimeDepPropagator_zero`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap Interval

namespace LinearPMap

section InteractionTimeDepPropagator

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma cont_add_const (c : ℝ) : Continuous (fun τ : ℝ ↦ τ + c) :=
  continuous_id.add continuous_const

private lemma cont_const_add (c : ℝ) : Continuous (fun τ : ℝ ↦ c + τ) :=
  continuous_const.add continuous_id

private lemma norm_interactionPropagator_le_of_bound (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {t s M : ℝ} (hM : ∀ τ ∈ uIcc s t, ‖V τ‖ ≤ M) :
    ‖interactionPropagator H₀ hH₀ V hVs hVb t s‖ ≤ Real.exp (M * |t - s|) := by
  rw [interactionPropagator_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_of_norm_bounded (Real.summable_pow_div_factorial (M * |t - s|)).hasSum fun k ↦ ?_
  rw [mul_pow]; exact norm_dysonStrongTerm_opNorm_le H₀ hH₀ V hVs hVb hM k right_mem_uIcc

private lemma eq_of_dense_inner_left {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) {x y : H}
    (h : ∀ z : H₀.domain, ⟪(z : H), x⟫_ℂ = ⟪(z : H), y⟫_ℂ) : x = y := by
  refine ext_inner_left ℂ fun w ↦ ?_
  have hcl : _root_.IsClosed {v : H | ⟪v, x⟫_ℂ = ⟪v, y⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  exact hcl.closure_subset_iff.2 (fun v hv ↦ h ⟨v, hv⟩) (hH₀.dense_domain w)

private lemma continuousOn_interactionPotential_apply_within (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {I : Set ℝ} {w : ℝ → H} (hw : ContinuousOn w I) :
    ContinuousOn (fun τ ↦ interactionPotential H₀ hH₀ V τ (w τ)) I := by
  intro τ₀ hτ₀
  obtain ⟨M, hM⟩ := hVb (τ₀ - 1) (τ₀ + 1)
  have hnhds : uIcc (τ₀ - 1) (τ₀ + 1) ∈ 𝓝[I] τ₀ := nhdsWithin_le_nhds <| by
    rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
  exact tendsto_clm_apply_of_norm_le
    (eventually_of_mem hnhds fun τ hτ ↦ by rw [norm_interactionPotential]; exact hM τ hτ)
    ((continuous_interactionPotential_apply H₀ hH₀ hVs hVb (w τ₀)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (hw τ₀ hτ₀)

/-- Full interaction-picture time-dependent propagator
`U(t, s) = U₀(t) ∘L U_I(t, s) ∘L U₀(-s)` for a self-adjoint operator `H₀` perturbed by a
strongly continuous, locally operator-norm bounded family `V : ℝ → H →L[ℂ] H`. -/
def interactionTimeDepPropagator (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) : H →L[ℂ] H :=
  freePropagator H₀ hH₀ t ∘L interactionPropagator H₀ hH₀ V hVs hVb t s ∘L
    freePropagator H₀ hH₀ (-s)

theorem interactionTimeDepPropagator_def (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) :
    interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s =
      freePropagator H₀ hH₀ t ∘L interactionPropagator H₀ hH₀ V hVs hVb t s ∘L
        freePropagator H₀ hH₀ (-s) := rfl

theorem interactionTimeDepPropagator_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) (x : H) :
    interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x =
      freePropagator H₀ hH₀ t
        (interactionPropagator H₀ hH₀ V hVs hVb t s (freePropagator H₀ hH₀ (-s) x)) := rfl

@[simp] theorem interactionTimeDepPropagator_self (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (s : ℝ) :
    interactionTimeDepPropagator H₀ hH₀ V hVs hVb s s = 1 := by
  ext x; simp [interactionTimeDepPropagator_apply, ← ContinuousLinearMap.comp_apply]

/-- Chapman–Kolmogorov groupoid law `U(t, r) ∘L U(r, s) = U(t, s)`. -/
theorem interactionTimeDepPropagator_comp (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t r s : ℝ) :
    interactionTimeDepPropagator H₀ hH₀ V hVs hVb t r ∘L
        interactionTimeDepPropagator H₀ hH₀ V hVs hVb r s =
      interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s := by
  ext x
  simp only [interactionTimeDepPropagator_apply, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (freePropagator H₀ hH₀ (-r)),
    freePropagator_neg_comp_self, one_apply_eq_self,
    ← ContinuousLinearMap.comp_apply (interactionPropagator H₀ hH₀ V hVs hVb t r),
    interactionPropagator_comp]

/-- Adjoint reversal `U(t, s)† = U(s, t)` when `V(τ)` is self-adjoint for all `τ`. -/
theorem interactionTimeDepPropagator_adjoint (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) :
    (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s).adjoint =
      interactionTimeDepPropagator H₀ hH₀ V hVs hVb s t := by
  rw [interactionTimeDepPropagator_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, freePropagator_adjoint, freePropagator_adjoint, neg_neg,
    interactionPropagator_adjoint H₀ hH₀ hVs hVb hV_sa, ContinuousLinearMap.comp_assoc]; rfl

/-- Unitarity (inner-product preservation) of `interactionTimeDepPropagator` when `V(τ)` is
self-adjoint for all `τ`. -/
theorem inner_interactionTimeDepPropagator (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) (x y : H) :
    ⟪interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x,
      interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [interactionTimeDepPropagator_apply, inner_freePropagator,
    inner_interactionPropagator H₀ hH₀ hVs hVb hV_sa]

@[simp] theorem norm_interactionTimeDepPropagator_apply (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) (x : H) :
    ‖interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x‖ = ‖x‖ := by
  simp only [interactionTimeDepPropagator_apply, norm_freePropagator_apply,
    norm_interactionPropagator_apply H₀ hH₀ hVs hVb hV_sa]

/-- Uniform operator-norm bound `‖U(t, s)‖ ≤ 1` when `V(τ)` is self-adjoint for all `τ`. -/
theorem norm_interactionTimeDepPropagator_le_one (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) :
    ‖interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb hV_sa]

/-- Joint strong continuity of `(t, s) ↦ U(t, s) x` on `ℝ × ℝ`. -/
theorem continuous_interactionTimeDepPropagator_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (x : H) :
    Continuous (fun p : ℝ × ℝ ↦ interactionTimeDepPropagator H₀ hH₀ V hVs hVb p.1 p.2 x) := by
  rw [continuous_iff_continuousAt]; intro ⟨t₀, s₀⟩
  set R : ℝ := max |t₀| |s₀| + 1
  obtain ⟨M₀, hM₀⟩ := hVb (-R) R
  set M : ℝ := max M₀ 0
  have hM : ∀ r ∈ Icc (-R) R, ‖V r‖ ≤ M := fun r hr ↦ by
    rw [← uIcc_of_le (by linarith [abs_nonneg t₀, le_max_left |t₀| |s₀|] : -R ≤ R)] at hr
    exact (hM₀ r hr).trans (le_max_left _ _)
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hK_nhds : K ∈ 𝓝 (t₀, s₀) := prod_mem_nhds
    (Icc_mem_nhds (by linarith [neg_abs_le t₀, le_max_left |t₀| |s₀|])
      (by linarith [le_abs_self t₀, le_max_left |t₀| |s₀|]))
    (Icc_mem_nhds (by linarith [neg_abs_le s₀, le_max_right |t₀| |s₀|])
      (by linarith [le_abs_self s₀, le_max_right |t₀| |s₀|]))
  have hbd : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, s₀),
      ‖interactionPropagator H₀ hH₀ V hVs hVb p.1 p.2‖ ≤ Real.exp (M * (2 * R)) := by
    refine eventually_of_mem hK_nhds fun p hp ↦ ?_
    have hts : |p.1 - p.2| ≤ 2 * R := abs_le.2 ⟨by linarith [hp.1.1, hp.2.2],
      by linarith [hp.1.2, hp.2.1]⟩
    exact (norm_interactionPropagator_le_of_bound H₀ hH₀ hVs hVb (fun τ hτ ↦
      hM τ (uIcc_subset_Icc hp.2 hp.1 hτ))).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts (le_max_right _ _)))
  have hs : Tendsto (fun p : ℝ × ℝ ↦ freePropagator H₀ hH₀ (-p.2) x) (𝓝 (t₀, s₀))
      (𝓝 (freePropagator H₀ hH₀ (-s₀) x)) :=
    ((continuous_freePropagator_apply H₀ hH₀ x).comp continuous_snd.neg).continuousAt
  have hUI := tendsto_clm_apply_of_norm_le hbd
    (continuous_interactionPropagator_apply H₀ hH₀ hVs hVb _).continuousAt hs
  exact tendsto_freePropagator_apply H₀ hH₀ continuous_fst.continuousAt hUI

/-- Joint filter evaluation continuity `U(ft i, fs i) (gx i) → U(t, s) x`. -/
theorem tendsto_interactionTimeDepPropagator_apply {ι : Type*} {l : Filter ι}
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) {ft fs : ι → ℝ} {gx : ι → H}
    {t s : ℝ} {x : H} (hft : Tendsto ft l (𝓝 t)) (hfs : Tendsto fs l (𝓝 s))
    (hgx : Tendsto gx l (𝓝 x)) :
    Tendsto (fun i ↦ interactionTimeDepPropagator H₀ hH₀ V hVs hVb (ft i) (fs i) (gx i)) l
      (𝓝 (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x)) := by
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦
      interactionTimeDepPropagator H₀ hH₀ V hVs hVb p.1 p.2 x) (t, s) :=
    (continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb x).continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 (hcont.tendsto.comp (hft.prodMk_nhds hfs))
    (ε / 2) (half_pos hε), Metric.tendsto_nhds.1 hgx (ε / 2) (half_pos hε)] with i hi1 hi2
  rw [dist_eq_norm] at hi1 hi2 ⊢
  dsimp only [Function.comp_def] at hi1
  calc ‖interactionTimeDepPropagator H₀ hH₀ V hVs hVb (ft i) (fs i) (gx i) -
          interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x‖
      ≤ ‖interactionTimeDepPropagator H₀ hH₀ V hVs hVb (ft i) (fs i) (gx i - x)‖ +
          ‖interactionTimeDepPropagator H₀ hH₀ V hVs hVb (ft i) (fs i) x -
            interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x‖ := by
        rw [ContinuousLinearMap.map_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 * ‖gx i - x‖ +
          ‖interactionTimeDepPropagator H₀ hH₀ V hVs hVb (ft i) (fs i) x -
            interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x‖ :=
        add_le_add_left
          (((interactionTimeDepPropagator H₀ hH₀ V hVs hVb (ft i) (fs i)).le_opNorm
            (gx i - x)).trans (mul_le_mul_of_nonneg_right
              (norm_interactionTimeDepPropagator_le_one H₀ hH₀ hVs hVb hV_sa (ft i) (fs i))
              (norm_nonneg _))) _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- **Mild Duhamel formula**:
`U(t, s) x = U₀(t - s) x - i ∫ τ in s..t, U₀(t - τ) V(τ) U(τ, s) x`, valid for all strongly
continuous, locally norm-bounded perturbations `V`. -/
theorem interactionTimeDepPropagator_eq_free_sub_integral (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) (x : H) :
    interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x =
      freePropagator H₀ hH₀ (t - s) x -
        Complex.I • ∫ τ in s..t,
          freePropagator H₀ hH₀ (t - τ)
            (V τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) := by
  have heq := interactionPropagator_eq_one_sub_integral_apply H₀ hH₀ hVs hVb t s
    (freePropagator H₀ hH₀ (-s) x)
  have hcont_int : Continuous (fun τ ↦ interactionPotential H₀ hH₀ V τ
      (interactionPropagator H₀ hH₀ V hVs hVb τ s (freePropagator H₀ hH₀ (-s) x))) :=
    continuous_interactionPotential_comp H₀ hH₀ hVs hVb continuous_id
      ((continuous_interactionPropagator_apply H₀ hH₀ hVs hVb _).comp
        (continuous_id.prodMk continuous_const))
  have hcomm := ((freePropagator H₀ hH₀ t).restrictScalars ℝ).intervalIntegral_comp_comm
    (hcont_int.intervalIntegrable (μ := volume) s t)
  have hU0 := congrArg (freePropagator H₀ hH₀ t) heq
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at hU0
  change interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x =
    freePropagator H₀ hH₀ t (freePropagator H₀ hH₀ (-s) x) -
      Complex.I • ((freePropagator H₀ hH₀ t).restrictScalars ℝ)
        (∫ τ in s..t, interactionPotential H₀ hH₀ V τ
          (interactionPropagator H₀ hH₀ V hVs hVb τ s (freePropagator H₀ hH₀ (-s) x))) at hU0
  rw [← hcomm, ← freePropagator_add_apply, ← sub_eq_add_neg] at hU0
  have hint_eq : (∫ τ in s..t, ((freePropagator H₀ hH₀ t).restrictScalars ℝ)
      (interactionPotential H₀ hH₀ V τ
        (interactionPropagator H₀ hH₀ V hVs hVb τ s (freePropagator H₀ hH₀ (-s) x)))) =
      ∫ τ in s..t, freePropagator H₀ hH₀ (t - τ)
        (V τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change freePropagator H₀ hH₀ t (interactionPotential H₀ hH₀ V τ
        (interactionPropagator H₀ hH₀ V hVs hVb τ s (freePropagator H₀ hH₀ (-s) x))) = _
    rw [interactionPotential_apply, ← freePropagator_add_apply, ← sub_eq_add_neg]; rfl
  rwa [hint_eq] at hU0

/-- **Weak Schrödinger equation** for all strongly continuous, locally norm-bounded
perturbations `V`: for `y : H₀.domain` and `x : H`,
`d/dτ ⟪y, U(τ, s) x⟫ = -i ⟪H₀ y, U(t, s) x⟫ - i ⟪y, V(t) U(t, s) x⟫`. -/
theorem hasDerivAt_inner_interactionTimeDepPropagator (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (t s : ℝ) (y : H₀.domain) (x : H) :
    HasDerivAt
      (fun τ : ℝ ↦ ⟪(y : H), interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x⟫_ℂ)
      (-Complex.I * ⟪H₀ y, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x⟫_ℂ -
        Complex.I * ⟪(y : H),
          V t (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x)⟫_ℂ) t := by
  have heq : (fun τ : ℝ ↦ ⟪(y : H), interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x⟫_ℂ) =
      fun τ ↦ ⟪freePropagator H₀ hH₀ (-τ) (y : H),
        interactionPropagator H₀ hH₀ V hVs hVb τ s (freePropagator H₀ hH₀ (-s) x)⟫_ℂ :=
    funext fun τ ↦ by
      rw [interactionTimeDepPropagator_apply, ← ContinuousLinearMap.adjoint_inner_left,
        freePropagator_adjoint]
  have hd_left : HasDerivAt (fun τ : ℝ ↦ freePropagator H₀ hH₀ (-τ) (y : H))
      (Complex.I • freePropagator H₀ hH₀ (-t) (H₀ y)) t := by
    refine ((hasDerivAt_freePropagator H₀ hH₀ y (-t)).scomp (𝕜 := ℝ) t
      (hasDerivAt_neg t)).congr_deriv ?_
    rw [apply_freePropagator, neg_one_smul, neg_smul, neg_neg]
  rw [heq]
  refine (hd_left.inner ℂ (hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb t s
    (freePropagator H₀ hH₀ (-s) x))).congr_deriv ?_
  have hadj1 : ⟪freePropagator H₀ hH₀ (-t) (H₀ y),
      interactionPropagator H₀ hH₀ V hVs hVb t s (freePropagator H₀ hH₀ (-s) x)⟫_ℂ =
      ⟪H₀ y, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x⟫_ℂ := by
    rw [interactionTimeDepPropagator_apply,
      ← ContinuousLinearMap.adjoint_inner_left (freePropagator H₀ hH₀ t), freePropagator_adjoint]
  have hadj2 : ⟪freePropagator H₀ hH₀ (-t) (y : H),
      interactionPotential H₀ hH₀ V t
        (interactionPropagator H₀ hH₀ V hVs hVb t s (freePropagator H₀ hH₀ (-s) x))⟫_ℂ =
      ⟪(y : H), V t (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x)⟫_ℂ := by
    rw [interactionPotential_apply, interactionTimeDepPropagator_apply,
      inner_freePropagator H₀ hH₀ (-t)]
  simp only [inner_smul_left, Complex.conj_I, inner_smul_right, hadj1, hadj2]
  ring

private lemma hasDerivWithinAt_inner_freePropagator_weak (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H} {I : Set ℝ} {ψ : ℝ → H}
    (hdom : ∀ t ∈ I, ψ t ∈ H₀.domain)
    (hderiv : ∀ t (ht : t ∈ I),
      HasDerivWithinAt ψ (-Complex.I • (H₀ ⟨ψ t, hdom t ht⟩ + V t (ψ t))) I t)
    (z : H₀.domain) {τ : ℝ} (hτ : τ ∈ I) :
    HasDerivWithinAt (fun r : ℝ ↦ ⟪freePropagator H₀ hH₀ r (z : H), ψ r⟫_ℂ)
      (⟪(z : H), -Complex.I • interactionPotential H₀ hH₀ V τ
        (freePropagator H₀ hH₀ (-τ) (ψ τ))⟫_ℂ) I τ := by
  refine ((hasDerivAt_freePropagator H₀ hH₀ z τ).hasDerivWithinAt.inner ℂ
    (hderiv τ hτ)).congr_deriv ?_
  let u_τ : H₀.domain := ⟨freePropagator H₀ hH₀ τ (z : H), freePropagator_mem_domain H₀ hH₀ τ z⟩
  let v_τ : H₀.domain := ⟨ψ τ, hdom τ hτ⟩
  have hsym : ⟪H₀ u_τ, ψ τ⟫_ℂ = ⟪freePropagator H₀ hH₀ τ (z : H), H₀ v_τ⟫_ℂ :=
    hH₀.isFormalAdjoint u_τ v_τ
  have hadj : ⟪freePropagator H₀ hH₀ τ (z : H), V τ (ψ τ)⟫_ℂ =
      ⟪(z : H), interactionPotential H₀ hH₀ V τ (freePropagator H₀ hH₀ (-τ) (ψ τ))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right (freePropagator H₀ hH₀ τ), freePropagator_adjoint,
      interactionPotential_apply, ← freePropagator_add_apply, add_neg_cancel,
      freePropagator_zero, one_apply_eq_self]
  change ⟪freePropagator H₀ hH₀ τ (z : H), -Complex.I • (H₀ v_τ + V τ (ψ τ))⟫_ℂ +
    ⟪-Complex.I • H₀ u_τ, ψ τ⟫_ℂ = _
  simp only [inner_smul_left, inner_smul_right, inner_add_right, _root_.map_neg, Complex.conj_I,
    neg_neg]
  rw [hsym, hadj]
  ring

/-- **Weak-solution uniqueness on convex time intervals** (such as `Set.Ici s` or `Set.univ`):
any curve `ψ : ℝ → H` taking values in `H₀.domain` on `I` and solving the Schrödinger equation
within `I` coincides with `U(t, s) (ψ s)` for every `t ∈ I`, without requiring `V` to be
differentiable. -/
theorem eq_interactionTimeDepPropagator_apply_of_weak_within (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {I : Set ℝ} (hI : Convex ℝ I) {s : ℝ} (hs : s ∈ I) {ψ : ℝ → H}
    (hdom : ∀ t ∈ I, ψ t ∈ H₀.domain)
    (hderiv : ∀ t (ht : t ∈ I),
      HasDerivWithinAt ψ (-Complex.I • (H₀ ⟨ψ t, hdom t ht⟩ + V t (ψ t))) I t)
    {t : ℝ} (ht : t ∈ I) :
    ψ t = interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (ψ s) := by
  let w : ℝ → H := fun τ ↦ freePropagator H₀ hH₀ (-τ) (ψ τ)
  have hw_cont : ContinuousOn w I := fun τ₀ hτ₀ ↦
    tendsto_clm_apply_of_norm_le
      (Eventually.of_forall fun τ ↦ norm_freePropagator_le_one H₀ hH₀ (-τ))
      (((continuous_freePropagator_apply H₀ hH₀ (ψ τ₀)).comp
        continuous_neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hderiv τ₀ hτ₀).continuousWithinAt
  have h_int_cont : ContinuousOn (fun τ ↦ (-Complex.I) • interactionPotential H₀ hH₀ V τ (w τ)) I :=
    continuousOn_const.smul (continuousOn_interactionPotential_apply_within H₀ hH₀ hVs hVb hw_cont)
  have huIcc_sub : uIcc s t ⊆ I := segment_eq_uIcc s t ▸ hI.segment_subset hs ht
  have hw_volterra (r : ℝ) (hr : r ∈ uIcc s t) :
      w r = w s + ∫ τ in s..r, (-Complex.I) • interactionPotential H₀ hH₀ V τ (w τ) := by
    have hsr_sub : uIcc s r ⊆ I := (uIcc_subset_uIcc left_mem_uIcc hr).trans huIcc_sub
    have h_inner (z : H₀.domain) :
        ⟪(z : H), w r - ∫ τ in s..r, (-Complex.I) • interactionPotential H₀ hH₀ V τ (w τ)⟫_ℂ =
          ⟪(z : H), w s⟫_ℂ := by
      have hgz_deriv : ∀ τ ∈ uIcc s r,
          HasDerivWithinAt (fun u : ℝ ↦ ⟪freePropagator H₀ hH₀ u (z : H), ψ u⟫_ℂ)
            (⟪(z : H), (-Complex.I) • interactionPotential H₀ hH₀ V τ (w τ)⟫_ℂ) I τ :=
        fun τ hτ ↦ hasDerivWithinAt_inner_freePropagator_weak H₀ hH₀ hdom hderiv z (hsr_sub hτ)
      have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (fun τ hτ ↦ (hgz_deriv τ hτ).continuousWithinAt.mono hsr_sub)
        (fun τ hτ ↦ ((hgz_deriv τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2)
            (Set.Ioo_subset_Icc_self.trans hsr_sub))).hasDerivWithinAt)
        (((continuous_const.inner continuous_id).comp_continuousOn
          (h_int_cont.mono hsr_sub)).intervalIntegrable (μ := volume))
      have hcomm := ((innerSL ℂ (z : H)).restrictScalars ℝ).intervalIntegral_comp_comm
        ((h_int_cont.mono hsr_sub).intervalIntegrable (μ := volume))
      have hgz (τ : ℝ) : ⟪freePropagator H₀ hH₀ τ (z : H), ψ τ⟫_ℂ = ⟪(z : H), w τ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, freePropagator_adjoint, neg_neg]
      rw [hgz r, hgz s] at hint
      rw [inner_sub_right]
      change ⟪(z : H), w r⟫_ℂ -
        ((innerSL ℂ (z : H)).restrictScalars ℝ)
          (∫ τ in s..r, (-Complex.I) • interactionPotential H₀ hH₀ V τ (w τ)) = ⟪(z : H), w s⟫_ℂ
      rw [← hcomm]
      change ⟪(z : H), w r⟫_ℂ -
        ∫ τ in s..r, ⟪(z : H), (-Complex.I) • interactionPotential H₀ hH₀ V τ (w τ)⟫_ℂ =
        ⟪(z : H), w s⟫_ℂ
      rw [hint, sub_sub_cancel]
    exact eq_add_of_sub_eq <| eq_of_dense_inner_left hH₀ h_inner
  let clamp : ℝ → ℝ := fun τ ↦ max (min s t) (min τ (max s t))
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ uIcc s t := fun τ ↦
    ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩
  have hclamp_eq : ∀ τ ∈ uIcc s t, clamp τ = τ := fun τ hτ ↦ by
    simp only [clamp, min_eq_left hτ.2, max_eq_right hτ.1]
  let f_ext : ℝ → H := fun τ ↦
    (-Complex.I) • interactionPotential H₀ hH₀ V (clamp τ) (w (clamp τ))
  have hf_ext_cont : Continuous f_ext :=
    h_int_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun τ ↦ huIcc_sub (hclamp_mem τ)
  have hw_volterra_ext (r : ℝ) (hr : r ∈ uIcc s t) : w r = w s + ∫ τ in s..r, f_ext τ := by
    rw [hw_volterra r hr]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_st : τ ∈ uIcc s t := (uIcc_subset_uIcc left_mem_uIcc hr) hτ
    dsimp only [f_ext]; rw [hclamp_eq τ hτ_st]
  have h_eq_u : Icc (min s t) (max s t) = uIcc s t := rfl
  let φ : ℝ → H := fun r ↦ w r - interactionPropagator H₀ hH₀ V hVs hVb r s (w s)
  have hφ_deriv (r : ℝ) (hr : r ∈ Icc (min s t) (max s t)) :
      HasDerivWithinAt φ ((-Complex.I) • interactionPotential H₀ hH₀ V r (φ r))
        (Icc (min s t) (max s t)) r := by
    have hr_u : r ∈ uIcc s t := h_eq_u ▸ hr
    have h_ftc : HasDerivAt (fun u ↦ w s + ∫ τ in s..u, f_ext τ) (f_ext r) r :=
      (intervalIntegral.integral_hasDerivAt_right
        (hf_ext_cont.intervalIntegrable (μ := volume) s r)
        hf_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hf_ext_cont.continuousAt).const_add (w s)
    have hw_deriv : HasDerivWithinAt w ((-Complex.I) • interactionPotential H₀ hH₀ V r (w r))
        (Icc (min s t) (max s t)) r := by
      have h_ftc_eq : f_ext r = (-Complex.I) • interactionPotential H₀ hH₀ V r (w r) := by
        dsimp only [f_ext]; rw [hclamp_eq r hr_u]
      rw [← h_ftc_eq]
      exact h_ftc.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun u hu ↦ hw_volterra_ext u (h_eq_u ▸ hu))
        (hw_volterra_ext r hr_u)
    exact (hw_deriv.sub
      (hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb r s
        (w s)).hasDerivWithinAt).congr_deriv
      (by simp only [φ, ContinuousLinearMap.map_sub, smul_sub])
  obtain ⟨M, hM⟩ := hVb (min s t) (max s t)
  have hbd : ∀ r ∈ Icc (min s t) (max s t),
      ‖(-Complex.I) • interactionPotential H₀ hH₀ V r (φ r)‖ ≤ M * ‖φ r‖ := fun r hr ↦ by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_interactionPotential, ← uIcc_of_le (min_le_max : min s t ≤ max s t)] at *
    exact mul_le_mul_of_nonneg_right (hM r hr) (norm_nonneg _)
  have hφt : φ t = 0 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hφ_deriv hbd ⟨min_le_left s t, le_max_left s t⟩ (by simp [φ]) t
    ⟨min_le_right s t, le_max_right s t⟩
  have hwt := sub_eq_zero.1 hφt
  have hU0 := congrArg (freePropagator H₀ hH₀ t) hwt
  dsimp only [w] at hU0
  rwa [← freePropagator_add_apply, add_neg_cancel, freePropagator_zero, one_apply_eq_self] at hU0

/-- **Global weak-solution uniqueness**: any curve `ψ : ℝ → H` taking values in `H₀.domain` and
solving the Schrödinger equation on `ℝ` equals `U(t, s) (ψ s)` for all `t, s : ℝ`. -/
theorem eq_interactionTimeDepPropagator_apply_of_weak (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {s : ℝ} {ψ : ℝ → H} (hdom : ∀ t, ψ t ∈ H₀.domain)
    (hderiv : ∀ t, HasDerivAt ψ (-Complex.I • (H₀ ⟨ψ t, hdom t⟩ + V t (ψ t))) t)
    (t : ℝ) :
    ψ t = interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (ψ s) :=
  eq_interactionTimeDepPropagator_apply_of_weak_within H₀ hH₀ hVs hVb convex_univ (mem_univ s)
    (fun r _ ↦ hdom r) (fun r _ ↦ (hderiv r).hasDerivWithinAt) (mem_univ t)

/-- **Shift-Duhamel identity**:
`U(t + h, s + h) x - U(t, s) x = -i ∫ τ in s..t, U(t + h, τ + h) (V(τ + h) - V(τ)) U(τ, s) x`. -/
theorem interactionTimeDepPropagator_eq_shift_duhamel (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s h : ℝ) (x : H) :
    interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (s + h) x -
        interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x =
      -Complex.I • ∫ τ in s..t,
        interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)
          ((V (τ + h) - V τ) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) := by
  let g : ℝ → H := fun τ ↦
    interactionPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)
      (freePropagator H₀ hH₀ (-h)
        (interactionPropagator H₀ hH₀ V hVs hVb τ s (freePropagator H₀ hH₀ (-s) x)))
  have hg_deriv (τ : ℝ) : HasDerivAt g
      (Complex.I • interactionPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)
        (freePropagator H₀ hH₀ (-(τ + h))
          ((V (τ + h) - V τ) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)))) τ := by
    let F : ℝ → H →L[ℂ] H := fun σ ↦ interactionPropagator H₀ hH₀ V hVs hVb (t + h) (σ + h)
    let w : ℝ → H := fun σ ↦ freePropagator H₀ hH₀ (-h)
      (interactionPropagator H₀ hH₀ V hVs hVb σ s (freePropagator H₀ hH₀ (-s) x))
    have hF_deriv (z : H) : HasDerivAt (fun σ ↦ F σ z)
        (Complex.I • F τ (interactionPotential H₀ hH₀ V (τ + h) z)) τ := by
      simpa [F, Function.comp_def] using (hasDerivAt_interactionPropagator_right_apply
        H₀ hH₀ hVs hVb (t + h) (τ + h) z).scomp (𝕜 := ℝ) τ ((hasDerivAt_id τ).add_const h)
    have hw_deriv := hasDerivAt_clm_comp (freePropagator H₀ hH₀ (-h))
      (hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb τ s
        (freePropagator H₀ hH₀ (-s) x))
    refine (hasDerivAt_clm_apply_of_strong zero_lt_one
      (fun σ _ ↦ norm_interactionPropagator_le_one H₀ hH₀ hVs hVb hV_sa (t + h) (σ + h))
      ((continuous_interactionPropagator_apply H₀ hH₀ hVs hVb _).comp
        (continuous_const.prodMk (cont_add_const h))).continuousOn hF_deriv hw_deriv).congr_deriv ?_
    have h1 : interactionPotential H₀ hH₀ V (τ + h) (w τ) =
        freePropagator H₀ hH₀ (-(τ + h))
          (V (τ + h) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) := by
      dsimp only [w]
      rw [interactionPotential_apply, ← freePropagator_add_apply,
        show (τ + h) + -h = τ by ring]; rfl
    have h2 : F τ (freePropagator H₀ hH₀ (-h)
          (-Complex.I • interactionPotential H₀ hH₀ V τ
            (interactionPropagator H₀ hH₀ V hVs hVb τ s (freePropagator H₀ hH₀ (-s) x)))) =
        -Complex.I • F τ (freePropagator H₀ hH₀ (-(τ + h))
          (V τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x))) := by
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, interactionPotential_apply,
        ← freePropagator_add_apply, show -h + -τ = -(τ + h) by ring]; rfl
    rw [h1, h2]
    dsimp only [F]
    simp only [_root_.sub_apply, ContinuousLinearMap.map_sub, smul_sub, neg_smul]
    abel
  have hφ_deriv (τ : ℝ) : HasDerivAt (fun r ↦ freePropagator H₀ hH₀ (t + h) (g r))
      (Complex.I • interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)
        ((V (τ + h) - V τ) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x))) τ := by
    refine (hasDerivAt_clm_comp (freePropagator H₀ hH₀ (t + h)) (hg_deriv τ)).congr_deriv ?_
    rw [ContinuousLinearMap.map_smul]; rfl
  have hW_s : ∀ z : H, Continuous (fun τ : ℝ ↦ (V (τ + h) - V τ) z) := fun z ↦
    ((hVs z).comp (cont_add_const h)).sub (hVs z)
  have hW_b : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V (τ + h) - V τ‖ ≤ M := fun a b ↦ by
    obtain ⟨M₁, hM₁⟩ := hVb (a + h) (b + h)
    obtain ⟨M₂, hM₂⟩ := hVb a b
    refine ⟨M₁ + M₂, fun τ hτ ↦ (norm_sub_le _ _).trans (add_le_add (hM₁ (τ + h) ?_) (hM₂ τ hτ))⟩
    rcases Set.mem_uIcc.1 hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  have hcont : Continuous (fun τ : ℝ ↦
      Complex.I • interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)
        ((V (τ + h) - V τ) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x))) := by
    refine continuous_const.smul (continuous_iff_continuousAt.2 fun τ₀ ↦ ?_)
    have hw_c : Continuous (fun τ : ℝ ↦
        (V (τ + h) - V τ) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) :=
      continuous_apply_of_strong hW_s hW_b continuous_id
        ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb x).comp
          (continuous_id.prodMk continuous_const))
    exact tendsto_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb hV_sa
      tendsto_const_nhds (cont_add_const h).continuousAt hw_c.continuousAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hφ_deriv τ)
    (hcont.intervalIntegrable s t)
  have hφs : freePropagator H₀ hH₀ (t + h) (g s) =
      interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (s + h) x := by
    dsimp only [g]
    rw [interactionPropagator_self, one_apply_eq_self, ← freePropagator_add_apply,
      show -h + -s = -(s + h) by ring]; rfl
  have hφt : freePropagator H₀ hH₀ (t + h) (g t) =
      interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s x := by
    dsimp only [g]
    rw [interactionPropagator_self, one_apply_eq_self, ← freePropagator_add_apply,
      show (t + h) + -h = t by ring]; rfl
  rw [hφt, hφs, intervalIntegral.integral_smul] at hint
  have hneg := congrArg (-·) hint
  rw [neg_sub, ← neg_smul] at hneg
  exact hneg.symm

private lemma hasDerivAt_interactionTimeDepPropagator_at_self (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (s : ℝ) (x : H₀.domain) :
    HasDerivAt (fun h : ℝ ↦ interactionTimeDepPropagator H₀ hH₀ V hVs hVb (s + h) s (x : H))
      (-Complex.I • (H₀ x + V s (x : H))) 0 := by
  have heq (h : ℝ) : interactionTimeDepPropagator H₀ hH₀ V hVs hVb (s + h) s (x : H) - (x : H) =
      (freePropagator H₀ hH₀ h (x : H) - (x : H)) -
        Complex.I • ∫ τ in s..(s + h),
          freePropagator H₀ hH₀ (s + h - τ)
            (V τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s (x : H))) := by
    have hD := interactionTimeDepPropagator_eq_free_sub_integral H₀ hH₀ hVs hVb (s + h) s (x : H)
    rw [add_sub_cancel_left] at hD; rw [hD]; abel
  have h0_free : Tendsto (fun h : ℝ ↦
      (h⁻¹ : ℝ) • (freePropagator H₀ hH₀ h (x : H) - (x : H))) (𝓝[≠] 0)
      (𝓝 (-Complex.I • H₀ x)) := by
    have hd0 := hasDerivAt_freePropagator H₀ hH₀ x 0
    have hsub0 : (⟨freePropagator H₀ hH₀ 0 (x : H),
        freePropagator_mem_domain H₀ hH₀ 0 x⟩ : H₀.domain) = x := Subtype.ext (by simp)
    rw [hsub0] at hd0
    refine (hasDerivAt_iff_tendsto_slope.1 hd0).congr fun h ↦ ?_
    simp only [slope_def_module, sub_zero, freePropagator_zero, one_apply_eq_self]
  let g : ℝ → H := fun τ ↦ V τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s (x : H))
  have hg_cont : Continuous g := continuous_apply_of_strong hVs hVb continuous_id
    ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb (x : H)).comp
      (continuous_id.prodMk continuous_const))
  have h_int : Tendsto (fun h : ℝ ↦
      (h⁻¹ : ℝ) • (-Complex.I • ∫ τ in s..(s + h), freePropagator H₀ hH₀ (s + h - τ) (g τ)))
      (𝓝[≠] 0) (𝓝 (-Complex.I • g s)) := by
    have hint_core : Tendsto (fun h : ℝ ↦
        (h⁻¹ : ℝ) • (∫ τ in s..(s + h), freePropagator H₀ hH₀ (s + h - τ) (g τ)) - g s)
        (𝓝[≠] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.1
        hg_cont.continuousAt (ε / 3) (by positivity)
      obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.1
        ((continuous_freePropagator_apply H₀ hH₀ (g s)).continuousAt (x := (0 : ℝ)))
        (ε / 3) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh_ne hh_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hh_dist
      have hsub : (h⁻¹ : ℝ) • (∫ τ in s..(s + h), freePropagator H₀ hH₀ (s + h - τ) (g τ)) -
          g s = (h⁻¹ : ℝ) • ∫ τ in s..(s + h),
            (freePropagator H₀ hH₀ (s + h - τ) (g τ) - g s) := by
        have hcont_f : Continuous (fun τ ↦ freePropagator H₀ hH₀ (s + h - τ) (g τ)) :=
          continuous_iff_continuousAt.2 fun τ₀ ↦ tendsto_freePropagator_apply H₀ hH₀
            (continuous_const.sub continuous_id).continuousAt hg_cont.continuousAt
        rw [intervalIntegral.integral_sub (hcont_f.intervalIntegrable s (s + h))
          (continuous_const.intervalIntegrable s (s + h)), intervalIntegral.integral_const,
          add_sub_cancel_left, smul_sub, ← mul_smul, inv_mul_cancel₀ hh_ne, one_smul]
      rw [dist_eq_norm, sub_zero, hsub, norm_smul, Real.norm_eq_abs, abs_inv]
      have hbd : ∀ τ ∈ Ι s (s + h),
          ‖freePropagator H₀ hH₀ (s + h - τ) (g τ) - g s‖ ≤ 2 * ε / 3 := fun τ hτ ↦ by
        have hτ1 : |τ - s| < δ₁ :=
          (by simpa [add_sub_cancel_left] using abs_sub_le_of_mem_uIoc hτ : |τ - s| ≤ |h|).trans_lt
            (hh_dist.trans_le (min_le_left _ _))
        have hτ2 : |s + h - τ| < δ₂ := by
          have hle : |s + h - τ| ≤ |h| := by
            rcases Set.mem_uIcc.1 (Set.uIoc_subset_uIcc hτ) with ⟨a1, a2⟩ | ⟨a1, a2⟩
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          exact hle.trans_lt (hh_dist.trans_le (min_le_right _ _))
        have hd1 := hδ₁_bd (by simpa only [Real.dist_eq] using hτ1)
        have hd2 := hδ₂_bd (by simpa only [Real.dist_eq, sub_zero] using hτ2)
        rw [freePropagator_zero, one_apply_eq_self] at hd2
        rw [dist_eq_norm] at hd1 hd2
        calc ‖freePropagator H₀ hH₀ (s + h - τ) (g τ) - g s‖
            ≤ ‖freePropagator H₀ hH₀ (s + h - τ) (g τ - g s)‖ +
                ‖freePropagator H₀ hH₀ (s + h - τ) (g s) - g s‖ := by
              rw [ContinuousLinearMap.map_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖g τ - g s‖ + ‖freePropagator H₀ hH₀ (s + h - τ) (g s) - g s‖ := by
              rw [norm_freePropagator_apply]
          _ ≤ ε / 3 + ε / 3 := (add_lt_add hd1 hd2).le
          _ = 2 * ε / 3 := by ring
      have hi := intervalIntegral.norm_integral_le_abs_of_norm_le
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hbd)
        (continuous_const.intervalIntegrable (μ := volume) s (s + h))
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ε / 3), mul_comm |h|] at hi
      calc |h|⁻¹ * ‖∫ τ in s..(s + h), (freePropagator H₀ hH₀ (s + h - τ) (g τ) - g s)‖
          ≤ |h|⁻¹ * ((2 * ε / 3) * |h|) := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = 2 * ε / 3 := by
            rw [mul_comm (2 * ε / 3) |h|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hh_ne),
              one_mul]
        _ < ε := by linarith
    refine (tendsto_const_nhds.smul (tendsto_sub_nhds_zero_iff.1 hint_core)).congr fun h ↦ ?_
    rw [smul_comm]
  rw [hasDerivAt_iff_tendsto_slope]
  have hsub_lim : Tendsto (fun h : ℝ ↦
      (h⁻¹ : ℝ) • (interactionTimeDepPropagator H₀ hH₀ V hVs hVb (s + h) s (x : H) - (x : H)))
      (𝓝[≠] 0) (𝓝 (-Complex.I • (H₀ x + V s (x : H)))) := by
    have hg0 : g s = V s (x : H) := by simp [g]
    have hdiff := (h0_free.add h_int).congr fun h ↦ by
      rw [← smul_add, neg_smul, ← sub_eq_add_neg, ← heq h]
    simpa only [hg0, smul_add] using hdiff
  refine hsub_lim.congr fun h ↦ ?_
  rw [slope_def_module, sub_zero, add_zero, interactionTimeDepPropagator_self, one_apply_eq_self]

private lemma hasDerivAt_interactionTimeDepPropagator_shift (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V V' : ℝ → H →L[ℂ] H} (hV : Continuous V)
    (hV' : ∀ τ, HasDerivAt V (V' τ) τ) (hV'_cont : Continuous V')
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) (x : H) :
    HasDerivAt (fun h : ℝ ↦ interactionTimeDepPropagator H₀ hH₀ V
      (stronglyContinuous_of_continuous hV) (locallyNormBounded_of_continuous hV)
      (t + h) (s + h) x)
      (-Complex.I • ∫ τ in s..t, interactionTimeDepPropagator H₀ hH₀ V
        (stronglyContinuous_of_continuous hV) (locallyNormBounded_of_continuous hV) t τ
        (V' τ (interactionTimeDepPropagator H₀ hH₀ V (stronglyContinuous_of_continuous hV)
          (locallyNormBounded_of_continuous hV) τ s x))) 0 := by
  let hVs := stronglyContinuous_of_continuous hV
  let hVb := locallyNormBounded_of_continuous hV
  rw [hasDerivAt_iff_tendsto_slope]
  let F : ℝ → ℝ → H := fun h τ ↦ interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)
    (((h⁻¹ : ℝ) • (V (τ + h) - V τ)) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x))
  let G : ℝ → H := fun τ ↦ interactionTimeDepPropagator H₀ hH₀ V hVs hVb t τ
    (V' τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x))
  set a : ℝ := min s t - 1
  set b : ℝ := max s t + 1
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV'_cont.continuousOn (s := Icc a b))
  have hF_meas : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (F h) (volume.restrict (Ι s t)) := by
    refine Eventually.of_forall fun h ↦ Continuous.aestronglyMeasurable ?_
    refine continuous_iff_continuousAt.2 fun τ₀ ↦ ?_
    have hw : Continuous (fun τ ↦
        ((h⁻¹ : ℝ) • (V (τ + h) - V τ)) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) :=
      ((continuous_const (y := (h⁻¹ : ℝ))).smul
        ((hV.comp (cont_add_const h)).sub hV)).clm_apply
        ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb x).comp
          (continuous_id.prodMk continuous_const))
    exact tendsto_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb hV_sa tendsto_const_nhds
      (cont_add_const h).continuousAt hw.continuousAt
  have h_bound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ τ ∂volume, τ ∈ Ι s t → ‖F h τ‖ ≤ M' * ‖x‖ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
      self_mem_nhdsWithin] with h hh (hh_ne : h ≠ 0)
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hτ_icc : τ ∈ Icc (min s t) (max s t) := by
      rcases Set.mem_uIcc.1 (Set.uIoc_subset_uIcc hτ) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        exact ⟨by linarith [min_le_left s t, min_le_right s t],
          by linarith [le_max_left s t, le_max_right s t]⟩
    have hmv : ‖V (τ + h) - V τ‖ ≤ M' * |h| := by
      have habs := abs_lt.1 hh
      have ha : a ≤ min s t := by dsimp only [a]; linarith
      have hb : max s t ≤ b := by dsimp only [b]; linarith
      have hτh : τ + h ∈ Icc a b :=
        ⟨by dsimp only [a]; linarith [hτ_icc.1, habs.1],
         by dsimp only [b]; linarith [hτ_icc.2, habs.2]⟩
      simpa only [add_sub_cancel_left, Real.norm_eq_abs] using
        (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r _ ↦ (hV' r).hasDerivWithinAt) (fun r hr ↦ hM' r hr)
          ⟨ha.trans hτ_icc.1, hτ_icc.2.trans hb⟩ hτh
    have hslope : ‖(h⁻¹ : ℝ) • (V (τ + h) - V τ)‖ ≤ M' := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |h|⁻¹ * ‖V (τ + h) - V τ‖ ≤ |h|⁻¹ * (M' * |h|) :=
            mul_le_mul_of_nonneg_left hmv (by positivity)
        _ = M' := by rw [mul_comm M' |h|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hh_ne),
            one_mul]
    calc ‖F h τ‖ = ‖((h⁻¹ : ℝ) • (V (τ + h) - V τ))
            (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)‖ :=
          norm_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb hV_sa _ _ _
      _ ≤ ‖(h⁻¹ : ℝ) • (V (τ + h) - V τ)‖ *
            ‖interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M' * ‖x‖ := by
          rw [norm_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb hV_sa]
          exact mul_le_mul_of_nonneg_right hslope (norm_nonneg _)
  have h_lim : ∀ᵐ τ ∂volume, τ ∈ Ι s t → Tendsto (fun h : ℝ ↦ F h τ) (𝓝[≠] 0) (𝓝 (G τ)) := by
    refine Eventually.of_forall fun τ _ ↦ ?_
    have hd_V : Tendsto (fun h : ℝ ↦ (h⁻¹ : ℝ) • (V (τ + h) - V τ)) (𝓝[≠] 0) (𝓝 (V' τ)) := by
      have hcomp : HasDerivAt (fun h : ℝ ↦ V (τ + h)) (V' τ) 0 := by
        simpa [Function.comp_def] using
          (hV' (τ + 0)).scomp (𝕜 := ℝ) (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add τ)
      refine (hasDerivAt_iff_tendsto_slope.1 hcomp).congr fun h ↦ ?_
      simp only [slope_def_module, sub_zero, add_zero]
    have hτ_lim : Tendsto (fun h : ℝ ↦ τ + h) (𝓝[≠] 0) (𝓝 τ) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa [cont_const_add] using (cont_const_add τ).continuousAt (x := (0 : ℝ)).tendsto)
    have ht_lim : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa [cont_const_add] using (cont_const_add t).continuousAt (x := (0 : ℝ)).tendsto)
    have hvec_lim : Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) • (V (τ + h) - V τ))
        (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) (𝓝[≠] 0)
        (𝓝 (V' τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x))) :=
      ((ContinuousLinearMap.apply ℂ H
        (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)).continuous.continuousAt.tendsto).comp
        hd_V
    exact tendsto_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb hV_sa
      ht_lim hτ_lim hvec_lim
  have hint := (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M' * ‖x‖) hF_meas h_bound intervalIntegrable_const h_lim).const_smul (-Complex.I)
  refine hint.congr fun h ↦ ?_
  rw [slope_def_module, sub_zero, add_zero, add_zero,
    interactionTimeDepPropagator_eq_shift_duhamel H₀ hH₀ hVs hVb hV_sa]
  have hF_pull : ∫ τ in s..t, F h τ = (h⁻¹ : ℝ) • ∫ τ in s..t,
      interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)
        ((V (τ + h) - V τ) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) := by
    have hcongr : ∀ τ, F h τ = (h⁻¹ : ℝ) •
        interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)
          ((V (τ + h) - V τ) (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s x)) := fun τ ↦
      LinearMapClass.map_smul_of_tower
        (interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (τ + h)) (h⁻¹ : ℝ) _
    simp_rw [hcongr]
    exact intervalIntegral.integral_smul (h⁻¹ : ℝ) _
  rw [hF_pull, smul_comm]

private lemma interactionTimeDepPropagator_strong_and_mem_domain (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V V' : ℝ → H →L[ℂ] H} (hV : Continuous V)
    (hV' : ∀ τ, HasDerivAt V (V' τ) τ) (hV'_cont : Continuous V')
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) (x : H₀.domain) :
    ∃ hmem : interactionTimeDepPropagator H₀ hH₀ V
      (stronglyContinuous_of_continuous hV) (locallyNormBounded_of_continuous hV)
      t s (x : H) ∈ H₀.domain,
      HasDerivAt (fun τ : ℝ ↦ interactionTimeDepPropagator H₀ hH₀ V
        (stronglyContinuous_of_continuous hV) (locallyNormBounded_of_continuous hV) τ s (x : H))
        (-Complex.I • (H₀ ⟨interactionTimeDepPropagator H₀ hH₀ V
            (stronglyContinuous_of_continuous hV) (locallyNormBounded_of_continuous hV) t s (x : H),
            hmem⟩ +
          V t (interactionTimeDepPropagator H₀ hH₀ V (stronglyContinuous_of_continuous hV)
            (locallyNormBounded_of_continuous hV) t s (x : H)))) t := by
  let hVs := stronglyContinuous_of_continuous hV
  let hVb := locallyNormBounded_of_continuous hV
  have hd : HasDerivAt (fun τ : ℝ ↦ interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s (x : H))
      (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (-Complex.I • (H₀ x + V s (x : H))) +
        (-Complex.I • ∫ τ in s..t, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t τ
          (V' τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s (x : H))))) t := by
    let ψ_shift : ℝ → H := fun h ↦
      interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) s (x : H)
    have hd_at0 : HasDerivAt ψ_shift
        (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (-Complex.I • (H₀ x + V s (x : H))) +
          (-Complex.I • ∫ τ in s..t, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t τ
            (V' τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s (x : H))))) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hd1 : Tendsto (fun h : ℝ ↦
          (h⁻¹ : ℝ) • (interactionTimeDepPropagator H₀ hH₀ V hVs hVb (s + h) s (x : H) - (x : H)))
          (𝓝[≠] 0) (𝓝 (-Complex.I • (H₀ x + V s (x : H)))) := by
        have h0 := hasDerivAt_iff_tendsto_slope.1
          (hasDerivAt_interactionTimeDepPropagator_at_self H₀ hH₀ hVs hVb s x)
        refine h0.congr fun h ↦ ?_
        simp only [slope_def_module, sub_zero, add_zero, interactionTimeDepPropagator_self,
          one_apply_eq_self]
      have h1 := tendsto_clm_apply_of_norm_le
        (Eventually.of_forall fun h ↦
          norm_interactionTimeDepPropagator_le_one H₀ hH₀ hVs hVb hV_sa (t + h) (s + h))
        (((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb
          (-Complex.I • (H₀ x + V s (x : H)))).comp
          ((cont_const_add t).prodMk (cont_const_add s))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) hd1
      have h2 := hasDerivAt_iff_tendsto_slope.1
        (hasDerivAt_interactionTimeDepPropagator_shift H₀ hH₀ hV hV' hV'_cont hV_sa t s (x : H))
      have hsum : Tendsto (fun h : ℝ ↦
          interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (s + h)
            ((h⁻¹ : ℝ) •
              (interactionTimeDepPropagator H₀ hH₀ V hVs hVb (s + h) s (x : H) - (x : H))) +
          slope (fun h ↦
            interactionTimeDepPropagator H₀ hH₀ V hVs hVb (t + h) (s + h) (x : H)) 0 h)
          (𝓝[≠] 0)
          (𝓝 (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s
              (-Complex.I • (H₀ x + V s (x : H))) +
            (-Complex.I • ∫ τ in s..t, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t τ
              (V' τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s (x : H)))))) := by
        simpa only [Function.comp_def, add_zero] using h1.add h2
      refine hsum.congr fun h ↦ ?_
      simp only [ψ_shift, slope_def_module, sub_zero, add_zero]
      rw [LinearMapClass.map_smul_of_tower, ← smul_add]
      congr 1
      rw [ContinuousLinearMap.map_sub, sub_add_sub_cancel, ← ContinuousLinearMap.comp_apply,
        interactionTimeDepPropagator_comp]
    have hd_t : HasDerivAt (fun τ : ℝ ↦ ψ_shift (τ - t))
        (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (-Complex.I • (H₀ x + V s (x : H))) +
          (-Complex.I • ∫ τ in s..t, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t τ
            (V' τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s (x : H))))) t := by
      have hs := HasDerivAt.scomp (𝕜 := ℝ) t (sub_self t ▸ hd_at0) ((hasDerivAt_id t).sub_const t)
      rw [one_smul] at hs
      exact hs
    refine hd_t.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    dsimp only [ψ_shift]; rw [add_sub_cancel]
  set D := interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (-Complex.I • (H₀ x + V s (x : H))) +
    (-Complex.I • ∫ τ in s..t, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t τ
      (V' τ (interactionTimeDepPropagator H₀ hH₀ V hVs hVb τ s (x : H))))
  have hpair (y : H₀.domain) :
      ⟪Complex.I • D - V t (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H)), (y : H)⟫_ℂ =
        ⟪interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H), H₀ y⟫_ℂ := by
    have hweak := hasDerivAt_inner_interactionTimeDepPropagator H₀ hH₀ hVs hVb t s y (x : H)
    have hstrong := ((hasDerivAt_const t (y : H)).inner ℂ hd).congr_deriv (by
      rw [inner_zero_left, add_zero])
    have hI := congrArg (Complex.I * ·) (hstrong.unique hweak)
    have hI' : Complex.I * ⟪(y : H), D⟫_ℂ =
        ⟪H₀ y, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H)⟫_ℂ +
          ⟪(y : H), V t (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H))⟫_ℂ := by
      calc Complex.I * ⟪(y : H), D⟫_ℂ
          = Complex.I *
              (-Complex.I * ⟪H₀ y, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H)⟫_ℂ -
                Complex.I *
                  ⟪(y : H), V t (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H))⟫_ℂ) :=
            hI
        _ = _ := by rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I]; ring
    have hsym : ⟪H₀ y, interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H)⟫_ℂ =
        ⟪(y : H),
          Complex.I • D - V t (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H))⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, hI']; ring
    rw [← inner_conj_symm (y := (y : H)), ← hsym, inner_conj_symm]
  have hmem_adj : interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H) ∈ H₀†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hpair⟩
  have hmem : interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H) ∈ H₀.domain := by
    rwa [LinearPMap.isSelfAdjoint_def.1 hH₀] at hmem_adj
  have hadj := LinearPMap.adjoint_apply_eq hH₀.dense_domain
    ⟨interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H), hmem_adj⟩ hpair
  have hH₀_eq : H₀ ⟨interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H), hmem⟩ =
      Complex.I • D - V t (interactionTimeDepPropagator H₀ hH₀ V hVs hVb t s (x : H)) := by
    have h1 := (LinearPMap.ext_iff.1 (LinearPMap.isSelfAdjoint_def.1 hH₀)).2
      (hf := hmem_adj) (hg := hmem)
    rw [← h1]; exact hadj
  refine ⟨hmem, hd.congr_deriv ?_⟩
  rw [hH₀_eq, sub_add_cancel, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- **Domain invariance for `C¹` bounded perturbations**: `U(t, s)` leaves `H₀.domain` invariant
whenever `V` is norm-`C¹` and self-adjoint. -/
theorem interactionTimeDepPropagator_mem_domain (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V V' : ℝ → H →L[ℂ] H} (hV : Continuous V) (hV' : ∀ τ, HasDerivAt V (V' τ) τ)
    (hV'_cont : Continuous V') (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (t s : ℝ) (x : H₀.domain) :
    interactionTimeDepPropagator H₀ hH₀ V
      (stronglyContinuous_of_continuous hV) (locallyNormBounded_of_continuous hV)
      t s (x : H) ∈ H₀.domain :=
  (interactionTimeDepPropagator_strong_and_mem_domain H₀ hH₀ hV hV' hV'_cont hV_sa t s x).1

/-- **Strong Schrödinger equation** for `C¹` bounded self-adjoint perturbations `V`:
for `x : H₀.domain`, `d/dτ (U(τ, s) x) = -i (H₀ (U(t, s) x) + V(t) (U(t, s) x))` at `τ = t`. -/
theorem hasDerivAt_interactionTimeDepPropagator_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V V' : ℝ → H →L[ℂ] H} (hV : Continuous V) (hV' : ∀ τ, HasDerivAt V (V' τ) τ)
    (hV'_cont : Continuous V') (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (t s : ℝ) (x : H₀.domain) :
    HasDerivAt (fun τ : ℝ ↦ interactionTimeDepPropagator H₀ hH₀ V
      (stronglyContinuous_of_continuous hV) (locallyNormBounded_of_continuous hV) τ s (x : H))
      (-Complex.I • (H₀ ⟨interactionTimeDepPropagator H₀ hH₀ V
          (stronglyContinuous_of_continuous hV) (locallyNormBounded_of_continuous hV) t s (x : H),
          interactionTimeDepPropagator_mem_domain H₀ hH₀ hV hV' hV'_cont hV_sa t s x⟩ +
        V t (interactionTimeDepPropagator H₀ hH₀ V (stronglyContinuous_of_continuous hV)
          (locallyNormBounded_of_continuous hV) t s (x : H)))) t :=
  (interactionTimeDepPropagator_strong_and_mem_domain H₀ hH₀ hV hV' hV'_cont hV_sa t s x).2

/-- Specialization to `V = 0`: `interactionTimeDepPropagator` reduces to `freePropagator`. -/
theorem interactionTimeDepPropagator_zero (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (t s : ℝ) :
    interactionTimeDepPropagator H₀ hH₀ (0 : ℝ → H →L[ℂ] H)
      (stronglyContinuous_of_continuous continuous_const)
      (locallyNormBounded_of_continuous continuous_const) t s =
      freePropagator H₀ hH₀ (t - s) := by
  ext x
  have hUI : interactionPropagator H₀ hH₀ (0 : ℝ → H →L[ℂ] H)
      (stronglyContinuous_of_continuous continuous_const)
      (locallyNormBounded_of_continuous continuous_const) t s = 1 := by
    rw [interactionPropagator_def, tsum_eq_single 0 fun k hk ↦ by
      { obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        ext y
        simp [dysonStrongTerm_succ_apply, interactionPotential_apply] }]
    exact dysonStrongTerm_zero H₀ hH₀ 0 _ _ t s
  rw [interactionTimeDepPropagator_apply, hUI, one_apply_eq_self,
    ← freePropagator_add_apply, ← sub_eq_add_neg]

/-- Specialization of the strong Schrödinger equation to `V = 0`. -/
theorem hasDerivAt_interactionTimeDepPropagator_zero (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (t s : ℝ) (x : H₀.domain) :
    HasDerivAt (fun τ : ℝ ↦
        interactionTimeDepPropagator H₀ hH₀ (0 : ℝ → H →L[ℂ] H)
          (stronglyContinuous_of_continuous continuous_const)
          (locallyNormBounded_of_continuous continuous_const) τ s (x : H))
      (-Complex.I • H₀ ⟨freePropagator H₀ hH₀ (t - s) (x : H),
        freePropagator_mem_domain H₀ hH₀ (t - s) x⟩) t := by
  have hV' : ∀ τ : ℝ, HasDerivAt (0 : ℝ → H →L[ℂ] H) 0 τ := fun τ ↦ hasDerivAt_const τ 0
  have h := hasDerivAt_interactionTimeDepPropagator_apply H₀ hH₀ (V := 0) (V' := 0)
    continuous_const hV' continuous_const (fun _ ↦ _root_.IsSelfAdjoint.zero _) t s x
  refine h.congr_deriv ?_
  have hsub : (⟨interactionTimeDepPropagator H₀ hH₀ (0 : ℝ → H →L[ℂ] H)
        (stronglyContinuous_of_continuous continuous_const)
        (locallyNormBounded_of_continuous continuous_const) t s (x : H),
        interactionTimeDepPropagator_mem_domain H₀ hH₀ continuous_const hV'
          continuous_const (fun _ ↦ _root_.IsSelfAdjoint.zero _) t s x⟩ : H₀.domain) =
      ⟨freePropagator H₀ hH₀ (t - s) (x : H), freePropagator_mem_domain H₀ hH₀ (t - s) x⟩ :=
    Subtype.ext (congrArg (fun T : H →L[ℂ] H ↦ T (x : H))
      (interactionTimeDepPropagator_zero H₀ hH₀ t s))
  rw [hsub, Pi.zero_apply, _root_.zero_apply, add_zero]

end InteractionTimeDepPropagator

end LinearPMap

end
