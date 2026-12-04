/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Backward First-Order Hamilton–Jacobi Viscosity Solutions and Comparison Principle

Theory of backward time-dependent first-order Hamilton–Jacobi–Bellman viscosity subsolutions,
supersolutions, and solutions $-\partial_t v + H(t, x, \nabla_x v) = 0$ on space-time domains
$I \times \Omega \subseteq \mathbb{R} \times E$, together with the Crandall–Evans–Lions global
comparison principle and uniqueness theorem on $[t_0, t_f] \times E$:

1. Backward Hamilton–Jacobi viscosity predicates (`IsBackwardHJSubsolutionOn`,
   `IsBackwardHJSupersolutionOn`, `IsBackwardHJSolutionOn`) with `_def` and `_iff` lemmas,
   negation duality (`isBackwardHJSupersolutionOn_iff_neg`, `isBackwardHJSubsolutionOn_iff_neg`),
   open-subdomain monotonicity, congruence, additive constant invariance, strict-touching
   equivalences (`isBackwardHJSubsolutionOn_iff_strict`, `isBackwardHJSupersolutionOn_iff_strict`),
   classical $C^1$ equivalences on open `I` and open `Ω` (`isBackwardHJSubsolutionOn_iff_classical`,
   `isBackwardHJSupersolutionOn_iff_classical`, `isBackwardHJSolutionOn_iff_classical`), and exact
   time-reversal equivalences with forward evolutionary viscosity solutions
   (`isBackwardHJSolutionOn_iff_isEvolutiveHJSolutionOn`).
2. Crandall–Evans–Lions structural modulus condition for time-dependent backward Hamiltonians
   (`IsCrandallLionsBackwardHamiltonianOn`), global comparison principle on $[t_0, t_f] \times E$
   via doubling of variables with logarithmic spatial localization and singular initial-time barrier
   (`le_of_isBackwardHJSubsolutionOn_supersolutionOn`), global uniqueness of bounded continuous
   backward viscosity solutions (`eqOn_of_isBackwardHJSolutionOn`), and $L^\infty$ terminal-data
   contraction (`abs_sub_le_of_isBackwardHJSolutionOn`).
3. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`: explicit bounded nonlinear
   traveling-wave viscosity solution for $H(t, x, p) = \|p\| - \cos t$
   (`exists_isBackwardHJSolutionOn_norm_sub_cos_fin1`) and terminal-condition sharpness
   counterexample (`exists_not_le_of_drop_terminal_fin1`).

## Main declarations

* `Dynamics.IsBackwardHJSubsolutionOn`, `Dynamics.IsBackwardHJSupersolutionOn`,
  `Dynamics.IsBackwardHJSolutionOn`.
* `Dynamics.isBackwardHJSupersolutionOn_iff_neg`,
  `Dynamics.isBackwardHJSubsolutionOn_iff_strict`,
  `Dynamics.isBackwardHJSupersolutionOn_iff_strict`,
  `Dynamics.isBackwardHJSolutionOn_iff_classical`,
  `Dynamics.isBackwardHJSolutionOn_iff_isEvolutiveHJSolutionOn`.
* `Dynamics.IsCrandallLionsBackwardHamiltonianOn`,
  `Dynamics.le_of_isBackwardHJSubsolutionOn_supersolutionOn`,
  `Dynamics.eqOn_of_isBackwardHJSolutionOn`,
  `Dynamics.abs_sub_le_of_isBackwardHJSolutionOn`.
* `Dynamics.isCrandallLionsBackwardHamiltonianOn_norm_sub_cos`,
  `Dynamics.exists_isBackwardHJSolutionOn_norm_sub_cos_fin1`,
  `Dynamics.exists_not_le_of_drop_terminal_fin1`.
-/

open Filter InnerProductSpace Metric Set TauCeti.PDE Topology
open scoped Gradient

/-! ### Section 1: Backward Time-Dependent First-Order Hamilton–Jacobi Viscosity Predicates -/

section BackwardHJHelpers

namespace Dynamics

private lemma contDiffAt_uncurry_neg' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry (fun t x ↦ -φ t x)) (t₀, x₀) := by
  change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀)
  exact hφ.neg

private lemma deriv_add_spaceTimeQuad' {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀) :
    deriv (fun t ↦ φ t x₀ + ((t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2)) t₀ =
      deriv (fun t ↦ φ t x₀) t₀ := by
  have hq : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) 0 t₀ := by
    simpa using (((hasDerivAt_id' t₀).sub_const t₀).pow 2).add_const (‖x₀ - x₀‖ ^ 2)
  exact (hφt.hasDerivAt.add hq).deriv.trans (add_zero _)

private lemma contDiff_spaceTimeQuad' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t₀ : ℝ) (x₀ : E) :
    ContDiff ℝ ⊤ (fun q : ℝ × E ↦ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) :=
  ((contDiff_fst.sub contDiff_const).pow 2).add
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))

private lemma gradient_add_spaceTimeQuad' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀) :
    gradient (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      gradient (φ t₀) x₀ := by
  have hnorm : HasFDerivAt (fun x : E ↦ ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using ((hasFDerivAt_id x₀).sub_const x₀).norm_sq
  have hq : HasFDerivAt (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using hnorm.const_add ((t₀ - t₀) ^ 2)
  have htot : fderiv ℝ (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      fderiv ℝ (fun x ↦ φ t₀ x) x₀ :=
    (hφx.hasFDerivAt.add hq).fderiv.trans (add_zero _)
  simp only [gradient, htot]

private lemma deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn'
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {I : Set ℝ} {Ω : Set E} {v φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hv : ContDiffAt ℝ 1 (Function.uncurry v) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TouchesEvoFromAboveOn I Ω v φ t₀ x₀) :
    deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ v t x₀) t₀ ∧
      gradient (φ t₀) x₀ = gradient (v t₀) x₀ := by
  rw [touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  have hv_d := hv.differentiableAt one_ne_zero
  have hφ_d := hφ.differentiableAt one_ne_zero
  have hlt : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hlx : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hvt : DifferentiableAt ℝ (fun t ↦ v t x₀) t₀ := by
    simpa [Function.comp_def] using hv_d.comp t₀ hlt
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using hφ_d.comp t₀ hlt
  have hvx : DifferentiableAt ℝ (fun x ↦ v t₀ x) x₀ := by
    simpa [Function.comp_def] using hv_d.comp x₀ hlx
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using hφ_d.comp x₀ hlx
  have hmax_t : IsLocalMax (fun t ↦ v t x₀ - φ t x₀) t₀ := by
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle]
      with t ht_le
    dsimp at ht_le; linarith
  have hd_eq : deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ v t x₀) t₀ := by
    have h0 := hmax_t.deriv_eq_zero
    have hsub : deriv (fun t ↦ v t x₀ - φ t x₀) t₀ =
        deriv (fun t ↦ v t x₀) t₀ - deriv (fun t ↦ φ t x₀) t₀ :=
      (hvt.hasDerivAt.sub hφt.hasDerivAt).deriv
    linarith
  have hmax_x : IsLocalMax (fun x ↦ v t₀ x - φ t₀ x) x₀ := by
    filter_upwards [((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle]
      with x hx_le
    dsimp at hx_le; linarith
  have hf_eq : fderiv ℝ (fun x ↦ φ t₀ x) x₀ = fderiv ℝ (fun x ↦ v t₀ x) x₀ :=
    (sub_eq_zero.mp ((fderiv_sub hvx hφx).symm.trans hmax_x.fderiv_eq_zero)).symm
  exact ⟨hd_eq, by simp only [gradient, hf_eq]⟩

private lemma time_reversal_touch_and_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b tf s₀ : ℝ} {Ω : Set E} {w φ : ℝ → E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (s₀, x₀))
    (ht : TouchesEvoFromAboveOn (Ioo a b) Ω w φ s₀ x₀) :
    ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ φ (tf - t) x) (tf - s₀, x₀) ∧
      TouchesEvoFromAboveOn (Ioo (tf - b) (tf - a)) Ω (fun t x ↦ w (tf - t) x)
        (fun t x ↦ φ (tf - t) x) (tf - s₀) x₀ ∧
      deriv (fun t ↦ φ (tf - t) x₀) (tf - s₀) = -deriv (fun s ↦ φ s x₀) s₀ := by
  rw [touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨hs₀, hx₀, heq, hle⟩
  let Ψ : ℝ × E → ℝ × E := fun q ↦ (tf - q.1, q.2)
  have hΨ_cd : ContDiff ℝ 1 Ψ := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hΨ_eq : Ψ (tf - s₀, x₀) = (s₀, x₀) := by simp [Ψ]
  have hcd : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ φ (tf - t) x) (tf - s₀, x₀) := by
    change ContDiffAt ℝ 1 (Function.uncurry φ ∘ Ψ) (tf - s₀, x₀)
    exact (hΨ_eq ▸ hφ).comp (tf - s₀, x₀) hΨ_cd.contDiffAt
  have hmaps : MapsTo Ψ (Ioo (tf - b) (tf - a) ×ˢ Ω) (Ioo a b ×ˢ Ω) := by
    rintro ⟨t, x⟩ ⟨ht_m, hx_m⟩
    exact ⟨⟨by dsimp [Ψ]; linarith [ht_m.2], by dsimp [Ψ]; linarith [ht_m.1]⟩, hx_m⟩
  have htend : Tendsto Ψ (𝓝[Ioo (tf - b) (tf - a) ×ˢ Ω] (tf - s₀, x₀))
      (𝓝[Ioo a b ×ˢ Ω] (s₀, x₀)) := by
    rw [← hΨ_eq]; exact hΨ_cd.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps
  have htouch : TouchesEvoFromAboveOn (Ioo (tf - b) (tf - a)) Ω (fun t x ↦ w (tf - t) x)
      (fun t x ↦ φ (tf - t) x) (tf - s₀) x₀ := by
    rw [touchesEvoFromAboveOn_iff]
    refine ⟨⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩, hx₀, ?_,
      (htend.eventually hle).mono fun q hq ↦ hq⟩
    simpa only [sub_sub_cancel] using heq
  have hline : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x₀)) s₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hφs : DifferentiableAt ℝ (fun s ↦ φ s x₀) s₀ := by
    simpa [Function.comp_def] using (hφ.differentiableAt one_ne_zero).comp s₀ hline
  have hφ_at : HasDerivAt (fun s ↦ φ s x₀) (deriv (fun s ↦ φ s x₀) s₀) (tf - (tf - s₀)) := by
    rw [sub_sub_cancel]; exact hφs.hasDerivAt
  have hd : deriv (fun t ↦ φ (tf - t) x₀) (tf - s₀) = -deriv (fun s ↦ φ s x₀) s₀ := by
    simpa [Function.comp_def] using
      (hφ_at.comp (tf - s₀) ((hasDerivAt_id' (tf - s₀)).const_sub tf)).deriv
  exact ⟨hcd, htouch, hd⟩

end Dynamics

end BackwardHJHelpers

@[expose] public section

noncomputable section

namespace Dynamics

section BackwardHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `v : ℝ → E → ℝ` is a backward viscosity **subsolution** of
$-\partial_t v + H(t, x, \nabla_x v) = 0$ on `I ×ˢ Ω` if whenever a $C^1$ test function `φ`
touches `v` from above at `(t₀, x₀)` relative to `I ×ˢ Ω`, we have
`-deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (∇ (φ t₀) x₀) ≤ 0`. -/
def IsBackwardHJSubsolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (v : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromAboveOn I Ω v φ t₀ x₀ →
    -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0

/-- `v : ℝ → E → ℝ` is a backward viscosity **supersolution** of
$-\partial_t v + H(t, x, \nabla_x v) = 0$ on `I ×ˢ Ω` if whenever a $C^1$ test function `φ`
touches `v` from below at `(t₀, x₀)` relative to `I ×ˢ Ω`, we have
`0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (∇ (φ t₀) x₀)`. -/
def IsBackwardHJSupersolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (v : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromBelowOn I Ω v φ t₀ x₀ →
    0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀)

/-- `v : ℝ → E → ℝ` is a backward viscosity **solution** of
$-\partial_t v + H(t, x, \nabla_x v) = 0$ on `I ×ˢ Ω` if it is both a backward viscosity
subsolution and a backward viscosity supersolution on `I ×ˢ Ω`. -/
def IsBackwardHJSolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (v : ℝ → E → ℝ) : Prop :=
  IsBackwardHJSubsolutionOn H I Ω v ∧ IsBackwardHJSupersolutionOn H I Ω v

/-- Definitional unfolding of `IsBackwardHJSubsolutionOn`. -/
theorem isBackwardHJSubsolutionOn_def (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (v : ℝ → E → ℝ) :
    IsBackwardHJSubsolutionOn H I Ω v =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω v φ t₀ x₀ →
        -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsBackwardHJSubsolutionOn]

/-- Definitional unfolding of `IsBackwardHJSupersolutionOn`. -/
theorem isBackwardHJSupersolutionOn_def (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (v : ℝ → E → ℝ) :
    IsBackwardHJSupersolutionOn H I Ω v =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω v φ t₀ x₀ →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀)) := by
  rw [IsBackwardHJSupersolutionOn]

/-- Definitional unfolding of `IsBackwardHJSolutionOn`. -/
theorem isBackwardHJSolutionOn_def (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (v : ℝ → E → ℝ) :
    IsBackwardHJSolutionOn H I Ω v =
      (IsBackwardHJSubsolutionOn H I Ω v ∧ IsBackwardHJSupersolutionOn H I Ω v) := by
  rw [IsBackwardHJSolutionOn]

@[simp, grind =]
theorem isBackwardHJSubsolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn H I Ω v ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω v φ t₀ x₀ →
        -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSubsolutionOn_def]

@[simp, grind =]
theorem isBackwardHJSupersolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn H I Ω v ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω v φ t₀ x₀ →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSupersolutionOn_def]

@[simp, grind =]
theorem isBackwardHJSolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsBackwardHJSolutionOn H I Ω v ↔
      IsBackwardHJSubsolutionOn H I Ω v ∧ IsBackwardHJSupersolutionOn H I Ω v := by
  rw [isBackwardHJSolutionOn_def]

/-- Negation duality: `v` is a backward viscosity supersolution of
$-\partial_t v + H(t, x, \nabla_x v) = 0$ if and only if `-v` is a backward viscosity subsolution
of $-\partial_t w - H(t, x, -\nabla_x w) = 0$. -/
theorem isBackwardHJSupersolutionOn_iff_neg {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn H I Ω v ↔
      IsBackwardHJSubsolutionOn (fun t x p ↦ -H t x (-p)) I Ω (fun t x ↦ -v t x) := by
  rw [isBackwardHJSupersolutionOn_iff, isBackwardHJSubsolutionOn_iff]
  refine ⟨fun h t₀ x₀ φ hφ ht ↦ ?_, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  · have ht' : TouchesEvoFromBelowOn I Ω v (fun t x ↦ -φ t x) t₀ x₀ := by
      rw [touchesEvoFromBelowOn_iff_neg]; simpa only [neg_neg] using ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg' hφ) ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    simp only [hd, hg, neg_neg] at hneg; linarith
  · have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg' hφ)
      (touchesEvoFromBelowOn_iff_neg.mp ht)
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    simp only [hd, hg, neg_neg] at hneg; linarith

/-- Negation duality in the reverse direction for backward viscosity subsolutions. -/
theorem isBackwardHJSubsolutionOn_iff_neg {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn H I Ω v ↔
      IsBackwardHJSupersolutionOn (fun t x p ↦ -H t x (-p)) I Ω (fun t x ↦ -v t x) := by
  rw [isBackwardHJSupersolutionOn_iff_neg]; simp only [neg_neg]

/-- Negation duality for backward Hamilton–Jacobi viscosity solutions. -/
theorem IsBackwardHJSolutionOn.neg {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E} {v : ℝ → E → ℝ}
    (h : IsBackwardHJSolutionOn H I Ω v) :
    IsBackwardHJSolutionOn (fun t x p ↦ -H t x (-p)) I Ω (fun t x ↦ -v t x) :=
  ⟨isBackwardHJSupersolutionOn_iff_neg.mp h.2, isBackwardHJSubsolutionOn_iff_neg.mp h.1⟩

/-- Open-subdomain monotonicity for `IsBackwardHJSubsolutionOn`. -/
theorem IsBackwardHJSubsolutionOn.mono {H : ℝ → E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {v : ℝ → E → ℝ} (h : IsBackwardHJSubsolutionOn H I Ω v) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSubsolutionOn H I' Ω' v := by
  rw [isBackwardHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesEvoFromAboveOn_iff] at ht
  refine h t₀ x₀ φ hφ (touchesEvoFromAboveOn_iff.mpr ⟨hI ht.1, hΩ ht.2.1, ht.2.2.1, ?_⟩)
  have hle := ht.2.2.2
  rw [nhdsWithin_eq_nhds.mpr (hIΩ'.mem_nhds ⟨ht.1, ht.2.1⟩)] at hle
  exact hle.filter_mono nhdsWithin_le_nhds

/-- Open-subdomain monotonicity for `IsBackwardHJSupersolutionOn`. -/
theorem IsBackwardHJSupersolutionOn.mono {H : ℝ → E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {v : ℝ → E → ℝ} (h : IsBackwardHJSupersolutionOn H I Ω v) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSupersolutionOn H I' Ω' v :=
  isBackwardHJSupersolutionOn_iff_neg.mpr
    ((isBackwardHJSupersolutionOn_iff_neg.mp h).mono hIΩ' hI hΩ)

/-- Open-subdomain monotonicity for `IsBackwardHJSolutionOn`. -/
theorem IsBackwardHJSolutionOn.mono {H : ℝ → E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {v : ℝ → E → ℝ} (h : IsBackwardHJSolutionOn H I Ω v) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSolutionOn H I' Ω' v :=
  ⟨h.1.mono hIΩ' hI hΩ, h.2.mono hIΩ' hI hΩ⟩

/-- Congruence of `IsBackwardHJSubsolutionOn` under functions and Hamiltonians agreeing on
`I ×ˢ Ω`. -/
theorem IsBackwardHJSubsolutionOn.congr {H₁ H₂ : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v₁ v₂ : ℝ → E → ℝ} (h : IsBackwardHJSubsolutionOn H₁ I Ω v₁)
    (hH : ∀ t ∈ I, ∀ x ∈ Ω, ∀ p, H₁ t x p = H₂ t x p)
    (hv : ∀ t ∈ I, ∀ x ∈ Ω, v₁ t x = v₂ t x) :
    IsBackwardHJSubsolutionOn H₂ I Ω v₂ := by
  rw [isBackwardHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesEvoFromAboveOn_iff] at ht
  have hsub := h t₀ x₀ φ hφ (touchesEvoFromAboveOn_iff.mpr
    ⟨ht.1, ht.2.1, (hv t₀ ht.1 x₀ ht.2.1).trans ht.2.2.1, ?_⟩)
  · rwa [← hH t₀ ht.1 x₀ ht.2.1 (gradient (φ t₀) x₀)]
  · filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hmem
    rwa [hv q.1 hmem.1 q.2 hmem.2]

/-- Congruence of `IsBackwardHJSupersolutionOn` under functions and Hamiltonians agreeing on
`I ×ˢ Ω`. -/
theorem IsBackwardHJSupersolutionOn.congr {H₁ H₂ : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v₁ v₂ : ℝ → E → ℝ} (h : IsBackwardHJSupersolutionOn H₁ I Ω v₁)
    (hH : ∀ t ∈ I, ∀ x ∈ Ω, ∀ p, H₁ t x p = H₂ t x p)
    (hv : ∀ t ∈ I, ∀ x ∈ Ω, v₁ t x = v₂ t x) :
    IsBackwardHJSupersolutionOn H₂ I Ω v₂ := by
  rw [isBackwardHJSupersolutionOn_iff_neg] at h ⊢
  exact h.congr (fun t ht x hx p ↦ by rw [hH t ht x hx (-p)])
    fun t ht x hx ↦ by rw [hv t ht x hx]

/-- Congruence of `IsBackwardHJSolutionOn` under functions and Hamiltonians agreeing on
`I ×ˢ Ω`. -/
theorem IsBackwardHJSolutionOn.congr {H₁ H₂ : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v₁ v₂ : ℝ → E → ℝ} (h : IsBackwardHJSolutionOn H₁ I Ω v₁)
    (hH : ∀ t ∈ I, ∀ x ∈ Ω, ∀ p, H₁ t x p = H₂ t x p)
    (hv : ∀ t ∈ I, ∀ x ∈ Ω, v₁ t x = v₂ t x) :
    IsBackwardHJSolutionOn H₂ I Ω v₂ :=
  ⟨h.1.congr hH hv, h.2.congr hH hv⟩

/-- Shifting a backward viscosity subsolution by an additive constant preserves subsolution
status. -/
theorem IsBackwardHJSubsolutionOn.add_const {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} (h : IsBackwardHJSubsolutionOn H I Ω v) (c : ℝ) :
    IsBackwardHJSubsolutionOn H I Ω (fun t x ↦ v t x + c) := by
  rw [isBackwardHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesEvoFromAboveOn_iff] at ht
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x - c
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1 (fun q : ℝ × E ↦ Function.uncurry φ q - c) (t₀, x₀)
    exact hφ.sub contDiffAt_const
  have hψ_touch : TouchesEvoFromAboveOn I Ω v ψ t₀ x₀ := touchesEvoFromAboveOn_iff.mpr
    ⟨ht.1, ht.2.1, by dsimp [ψ]; linarith [ht.2.2.1],
      ht.2.2.2.mono fun q hq ↦ by dsimp [ψ]; linarith⟩
  have hlt : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using (hφ.differentiableAt one_ne_zero).comp t₀ hlt
  have hd : deriv (fun t ↦ ψ t x₀) t₀ = deriv (fun t ↦ φ t x₀) t₀ :=
    (hφt.hasDerivAt.sub_const c).deriv
  have hg : gradient (ψ t₀) x₀ = gradient (φ t₀) x₀ := by simp only [ψ, gradient, fderiv_sub_const]
  have hres := h t₀ x₀ ψ hψ_cd hψ_touch
  rwa [hd, hg] at hres

/-- Shifting a backward viscosity supersolution by an additive constant preserves supersolution
status. -/
theorem IsBackwardHJSupersolutionOn.add_const {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} (h : IsBackwardHJSupersolutionOn H I Ω v) (c : ℝ) :
    IsBackwardHJSupersolutionOn H I Ω (fun t x ↦ v t x + c) := by
  rw [isBackwardHJSupersolutionOn_iff_neg] at h ⊢
  exact (h.add_const (-c)).congr (fun _ _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ by ring

/-- Shifting a backward viscosity solution by an additive constant preserves solution status. -/
theorem IsBackwardHJSolutionOn.add_const {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} (h : IsBackwardHJSolutionOn H I Ω v) (c : ℝ) :
    IsBackwardHJSolutionOn H I Ω (fun t x ↦ v t x + c) :=
  ⟨h.1.add_const c, h.2.add_const c⟩

/-- **Strict-touching equivalence for backward subsolutions**: testing against
`TouchesEvoFromAboveOn` is equivalent to testing against `StrictTouchesEvoFromAboveOn`. -/
theorem isBackwardHJSubsolutionOn_iff_strict {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn H I Ω v ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromAboveOn I Ω v φ t₀ x₀ →
        -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSubsolutionOn_iff]
  refine ⟨fun h t₀ x₀ φ hφ ht ↦ h t₀ x₀ φ hφ ht.touchesEvoFromAboveOn, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ Function.uncurry φ q + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)) (t₀, x₀)
    exact hφ.add ((contDiff_spaceTimeQuad' t₀ x₀).contDiffAt.of_le le_top)
  have hψ_st : StrictTouchesEvoFromAboveOn I Ω v ψ t₀ x₀ := by
    rw [touchesEvoFromAboveOn_iff] at ht
    refine strictTouchesEvoFromAboveOn_iff.mpr
      ⟨ht.1, ht.2.1, by simp [ψ, ht.2.2.1], ht.2.2.2.mono fun q hq hne ↦ ?_⟩
    have hne' : q.1 ≠ t₀ ∨ q.2 ≠ x₀ := by
      by_contra hnot; push Not at hnot; exact hne (Prod.ext hnot.1 hnot.2)
    have hpos : 0 < (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 := by
      rcases hne' with htne | hxne
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr htne)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxne)))
    change v q.1 q.2 < φ q.1 q.2 + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)
    linarith
  have hφ_d := hφ.differentiableAt one_ne_zero
  have hlt : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hlx : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using hφ_d.comp t₀ hlt
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using hφ_d.comp x₀ hlx
  have hres := h t₀ x₀ ψ hψ_cd hψ_st
  rwa [deriv_add_spaceTimeQuad' φ t₀ x₀ hφt, gradient_add_spaceTimeQuad' φ t₀ x₀ hφx] at hres

/-- **Strict-touching equivalence for backward supersolutions**: testing against
`TouchesEvoFromBelowOn` is equivalent to testing against `StrictTouchesEvoFromBelowOn`. -/
theorem isBackwardHJSupersolutionOn_iff_strict {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn H I Ω v ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromBelowOn I Ω v φ t₀ x₀ →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSupersolutionOn_iff_neg, isBackwardHJSubsolutionOn_iff_strict]
  refine ⟨fun h t₀ x₀ φ hφ ht ↦ ?_, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  · have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg' hφ)
      (strictTouchesEvoFromBelowOn_iff_neg.mp ht)
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    simp only [hd, hg, neg_neg] at hneg; linarith
  · have ht' : StrictTouchesEvoFromBelowOn I Ω v (fun t x ↦ -φ t x) t₀ x₀ := by
      rw [strictTouchesEvoFromBelowOn_iff_neg]; simpa only [neg_neg] using ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg' hφ) ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    simp only [hd, hg, neg_neg] at hneg; linarith

/-- **Classical $C^1$ equivalence for backward subsolutions**: on open `I` and open `Ω`, a $C^1$
function `v` is a backward Hamilton–Jacobi viscosity subsolution if and only if
`-∂ₜ v(t₀, x₀) + H(t₀, x₀, ∇ v(t₀, x₀)) ≤ 0` pointwise on `I ×ˢ Ω`. -/
theorem isBackwardHJSubsolutionOn_iff_classical {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ Ω)) :
    IsBackwardHJSubsolutionOn H I Ω v ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, -deriv (fun t ↦ v t x₀) t₀ + H t₀ x₀ (gradient (v t₀) x₀) ≤ 0 := by
  have hIΩ : IsOpen (I ×ˢ Ω) := hI.prod hΩ
  rw [isBackwardHJSubsolutionOn_iff]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ ?_, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  · exact h t₀ x₀ v (hv.contDiffAt (hIΩ.mem_nhds ⟨ht₀, hx₀⟩))
      (touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
  · have ht_mem := touchesEvoFromAboveOn_iff.mp ht
    obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn' hIΩ
      (hv.contDiffAt (hIΩ.mem_nhds ⟨ht_mem.1, ht_mem.2.1⟩)) hφ ht
    rw [hd, hg]; exact h t₀ ht_mem.1 x₀ ht_mem.2.1

/-- **Classical $C^1$ equivalence for backward supersolutions**: on open `I` and open `Ω`, a $C^1$
function `v` is a backward Hamilton–Jacobi viscosity supersolution if and only if
`0 ≤ -∂ₜ v(t₀, x₀) + H(t₀, x₀, ∇ v(t₀, x₀))` pointwise on `I ×ˢ Ω`. -/
theorem isBackwardHJSupersolutionOn_iff_classical {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ Ω)) :
    IsBackwardHJSupersolutionOn H I Ω v ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, 0 ≤ -deriv (fun t ↦ v t x₀) t₀ + H t₀ x₀ (gradient (v t₀) x₀) := by
  have hv_neg : ContDiffOn ℝ 1 (Function.uncurry (fun t x ↦ -v t x)) (I ×ˢ Ω) := by
    change ContDiffOn ℝ 1 (fun q ↦ -Function.uncurry v q) (I ×ˢ Ω); exact hv.neg
  rw [isBackwardHJSupersolutionOn_iff_neg, isBackwardHJSubsolutionOn_iff_classical hI hΩ hv_neg]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ ?_, fun h t₀ ht₀ x₀ hx₀ ↦ ?_⟩
  · have hres := h t₀ ht₀ x₀ hx₀
    have hd : deriv (fun t ↦ -v t x₀) t₀ = -deriv (fun t ↦ v t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -v t₀ x) x₀ = -gradient (v t₀) x₀ := TauCeti.gradient_neg
    simp only [hd, hg, neg_neg] at hres; linarith
  · have hres := h t₀ ht₀ x₀ hx₀
    have hd : deriv (fun t ↦ -v t x₀) t₀ = -deriv (fun t ↦ v t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -v t₀ x) x₀ = -gradient (v t₀) x₀ := TauCeti.gradient_neg
    simp only [hd, hg, neg_neg]; linarith

/-- **Classical $C^1$ equivalence for backward viscosity solutions**: on open `I` and open `Ω`, a
$C^1$ function `v` is a backward Hamilton–Jacobi viscosity solution if and only if
`-∂ₜ v(t₀, x₀) + H(t₀, x₀, ∇ v(t₀, x₀)) = 0` pointwise on `I ×ˢ Ω`. -/
theorem isBackwardHJSolutionOn_iff_classical {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ Ω)) :
    IsBackwardHJSolutionOn H I Ω v ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, -deriv (fun t ↦ v t x₀) t₀ + H t₀ x₀ (gradient (v t₀) x₀) = 0 := by
  rw [isBackwardHJSolutionOn_iff, isBackwardHJSubsolutionOn_iff_classical hI hΩ hv,
    isBackwardHJSupersolutionOn_iff_classical hI hΩ hv]
  exact ⟨fun ⟨h1, h2⟩ t₀ ht₀ x₀ hx₀ ↦ le_antisymm (h1 t₀ ht₀ x₀ hx₀) (h2 t₀ ht₀ x₀ hx₀),
    fun h ↦ ⟨fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).le,
      fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).ge⟩⟩

/-- **Time-reversal equivalence for subsolutions**: for an autonomous Hamiltonian `H₀`, `v` is a
backward viscosity subsolution on `(t₀, tf) × Ω` if and only if `(s, x) ↦ v (tf - s) x` is a
forward evolutionary viscosity subsolution on `(0, tf - t₀) × Ω`. -/
theorem isBackwardHJSubsolutionOn_iff_isEvolutiveHJSubsolutionOn
    {H₀ : E → E → ℝ} {t₀ tf : ℝ} {Ω : Set E} {v : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn (fun _ ↦ H₀) (Ioo t₀ tf) Ω v ↔
      IsEvolutiveHJSubsolutionOn H₀ (Ioo 0 (tf - t₀)) Ω (fun s x ↦ v (tf - s) x) := by
  rw [isBackwardHJSubsolutionOn_iff, isEvolutiveHJSubsolutionOn_iff]
  constructor
  · intro h s₀ x₀ φ hφ ht
    obtain ⟨hcd, htouch, hd⟩ := time_reversal_touch_and_cd (tf := tf) hφ ht
    have htouch' : TouchesEvoFromAboveOn (Ioo t₀ tf) Ω v
        (fun t x ↦ φ (tf - t) x) (tf - s₀) x₀ := by
      simpa only [sub_sub_cancel, sub_zero] using htouch
    have hres := h (tf - s₀) x₀ (fun t x ↦ φ (tf - t) x) hcd htouch'
    have hg : gradient (fun x ↦ φ (tf - (tf - s₀)) x) x₀ = gradient (φ s₀) x₀ := by
      simp only [sub_sub_cancel]
    rw [hd, hg] at hres; linarith
  · intro h t₁ x₀ φ hφ ht
    obtain ⟨hcd, htouch, hd⟩ := time_reversal_touch_and_cd (tf := tf) hφ ht
    have htouch' : TouchesEvoFromAboveOn (Ioo 0 (tf - t₀)) Ω (fun s x ↦ v (tf - s) x)
        (fun s x ↦ φ (tf - s) x) (tf - t₁) x₀ := by
      simpa only [sub_self] using htouch
    have hres := h (tf - t₁) x₀ (fun s x ↦ φ (tf - s) x) hcd htouch'
    have hg : gradient (fun x ↦ φ (tf - (tf - t₁)) x) x₀ = gradient (φ t₁) x₀ := by
      simp only [sub_sub_cancel]
    rw [hd, hg] at hres; linarith

/-- **Time-reversal equivalence for supersolutions**: for an autonomous Hamiltonian `H₀`, `v` is a
backward viscosity supersolution on `(t₀, tf) × Ω` if and only if `(s, x) ↦ v (tf - s) x` is a
forward evolutionary viscosity supersolution on `(0, tf - t₀) × Ω`. -/
theorem isBackwardHJSupersolutionOn_iff_isEvolutiveHJSupersolutionOn
    {H₀ : E → E → ℝ} {t₀ tf : ℝ} {Ω : Set E} {v : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn (fun _ ↦ H₀) (Ioo t₀ tf) Ω v ↔
      IsEvolutiveHJSupersolutionOn H₀ (Ioo 0 (tf - t₀)) Ω (fun s x ↦ v (tf - s) x) := by
  rw [isBackwardHJSupersolutionOn_iff_neg, isEvolutiveHJSupersolutionOn_iff_neg]
  exact isBackwardHJSubsolutionOn_iff_isEvolutiveHJSubsolutionOn

/-- **Exact time-reversal equivalence for viscosity solutions**: for an autonomous Hamiltonian
`H₀ : E → E → ℝ`, `v` is a backward viscosity solution of $-\partial_t v + H_0(x, \nabla_x v) = 0$
on `(t₀, tf) × Ω` if and only if `(s, x) ↦ v (tf - s) x` is an evolutionary viscosity solution of
$\partial_s u + H_0(x, \nabla_x u) = 0$ on `(0, tf - t₀) × Ω`. -/
theorem isBackwardHJSolutionOn_iff_isEvolutiveHJSolutionOn
    {H₀ : E → E → ℝ} {t₀ tf : ℝ} {Ω : Set E} {v : ℝ → E → ℝ} :
    IsBackwardHJSolutionOn (fun _ ↦ H₀) (Ioo t₀ tf) Ω v ↔
      IsEvolutiveHJSolutionOn H₀ (Ioo 0 (tf - t₀)) Ω (fun s x ↦ v (tf - s) x) := by
  rw [isBackwardHJSolutionOn_iff, isEvolutiveHJSolutionOn_iff]
  exact and_congr isBackwardHJSubsolutionOn_iff_isEvolutiveHJSubsolutionOn
    isBackwardHJSupersolutionOn_iff_isEvolutiveHJSupersolutionOn

end BackwardHJ

/-! ### Section 2: Crandall–Evans–Lions Global Comparison Principle and Uniqueness -/

section CrandallLionsHamiltonian

variable {E : Type*} [NormedAddCommGroup E]

/-- Structural modulus condition of Crandall–Evans–Lions for a time-dependent backward Hamiltonian
`H : ℝ → E → E → ℝ` on a time set `I ⊆ ℝ`, permitting linear-growth Lipschitz dependence in the
momentum perturbation (`(1 + ‖x‖) * ‖q‖`) and spatial coupling `L * ‖x - y‖ * ‖p‖`. -/
def IsCrandallLionsBackwardHamiltonianOn (I : Set ℝ) (H : ℝ → E → E → ℝ) : Prop :=
  ∃ (L C₀ : ℝ), 0 ≤ L ∧ 0 ≤ C₀ ∧ ∀ ε > 0, ∃ δ > 0,
    ∀ t ∈ I, ∀ s ∈ I, ∀ (x y p q₁ q₂ : E),
      |t - s| + ‖x - y‖ < δ →
      H s y (p - q₂) - H t x (p + q₁) ≤
        L * ‖x - y‖ * ‖p‖ + C₀ * (1 + ‖x‖) * ‖q₁‖ + C₀ * (1 + ‖y‖) * ‖q₂‖ + ε

/-- Definitional unfolding of `IsCrandallLionsBackwardHamiltonianOn`. -/
theorem isCrandallLionsBackwardHamiltonianOn_def (I : Set ℝ) (H : ℝ → E → E → ℝ) :
    IsCrandallLionsBackwardHamiltonianOn I H =
      (∃ (L C₀ : ℝ), 0 ≤ L ∧ 0 ≤ C₀ ∧ ∀ ε > 0, ∃ δ > 0,
        ∀ t ∈ I, ∀ s ∈ I, ∀ (x y p q₁ q₂ : E),
          |t - s| + ‖x - y‖ < δ →
          H s y (p - q₂) - H t x (p + q₁) ≤
            L * ‖x - y‖ * ‖p‖ + C₀ * (1 + ‖x‖) * ‖q₁‖ + C₀ * (1 + ‖y‖) * ‖q₂‖ + ε) := by
  rw [IsCrandallLionsBackwardHamiltonianOn]

@[simp, grind =]
theorem isCrandallLionsBackwardHamiltonianOn_iff {I : Set ℝ} {H : ℝ → E → E → ℝ} :
    IsCrandallLionsBackwardHamiltonianOn I H ↔
      ∃ (L C₀ : ℝ), 0 ≤ L ∧ 0 ≤ C₀ ∧ ∀ ε > 0, ∃ δ > 0,
        ∀ t ∈ I, ∀ s ∈ I, ∀ (x y p q₁ q₂ : E),
          |t - s| + ‖x - y‖ < δ →
          H s y (p - q₂) - H t x (p + q₁) ≤
            L * ‖x - y‖ * ‖p‖ + C₀ * (1 + ‖x‖) * ‖q₁‖ + C₀ * (1 + ‖y‖) * ‖q₂‖ + ε := by
  rw [isCrandallLionsBackwardHamiltonianOn_def]

/-- Monotonicity of `IsCrandallLionsBackwardHamiltonianOn` with respect to the time domain `I`. -/
theorem IsCrandallLionsBackwardHamiltonianOn.mono {I I' : Set ℝ} {H : ℝ → E → E → ℝ}
    (h : IsCrandallLionsBackwardHamiltonianOn I H) (hI : I' ⊆ I) :
    IsCrandallLionsBackwardHamiltonianOn I' H := by
  rw [isCrandallLionsBackwardHamiltonianOn_iff] at h ⊢
  obtain ⟨L, C₀, hL, hC₀, hmod⟩ := h
  refine ⟨L, C₀, hL, hC₀, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hle⟩ := hmod ε hε
  exact ⟨δ, hδ, fun t ht s hs ↦ hle t (hI ht) s (hI hs)⟩

end CrandallLionsHamiltonian

section ComparisonHelpers

private lemma log_barrier_grad_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (hβ : 0 ≤ β) (x : E) :
    (1 + ‖x‖) * ‖(2 * β / (1 + ‖x‖ ^ 2)) • x‖ ≤ 3 * β := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have heq : (1 + ‖x‖) * (2 * β / (1 + ‖x‖ ^ 2) * ‖x‖) =
      (2 * β * ‖x‖ * (1 + ‖x‖)) / (1 + ‖x‖ ^ 2) := by ring
  rw [heq, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]

private lemma exists_interior_violation_point {E : Type*} [TopologicalSpace E]
    {t₀ tf : ℝ} {u w : ℝ → E → ℝ}
    (ht : t₀ < tf)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ tf ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ tf ×ˢ Set.univ))
    (hterm : ∀ x : E, u tf x ≤ w tf x)
    {t_raw : ℝ} (ht_raw : t_raw ∈ Icc t₀ tf) {x₀ : E} (hviol : w t_raw x₀ < u t_raw x₀) :
    ∃ t_star ∈ Ioo t₀ tf, 0 < u t_star x₀ - w t_star x₀ := by
  have ht_lt_tf : t_raw < tf := lt_of_le_of_ne ht_raw.2 fun h ↦ by linarith [h ▸ hviol, hterm x₀]
  by_cases ht_gt : t₀ < t_raw
  · exact ⟨t_raw, ⟨ht_gt, ht_lt_tf⟩, sub_pos.mpr hviol⟩
  · have ht_eq : t_raw = t₀ := le_antisymm (not_lt.mp ht_gt) ht_raw.1
    subst ht_eq
    let g : ℝ → ℝ := fun t ↦ u t x₀ - w t x₀
    have hg_cont : ContinuousOn g (Icc t_raw tf) :=
      (hu_cont.sub hw_cont).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht_m ↦ ⟨ht_m, trivial⟩
    have hg_pos : 0 < g t_raw := sub_pos.mpr hviol
    have hev : ∀ᶠ t in 𝓝[Icc t_raw tf] t_raw, g t_raw / 2 < g t :=
      (hg_cont t_raw ⟨le_rfl, ht.le⟩).eventually (Ioi_mem_nhds (half_lt_self hg_pos))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let t_star : ℝ := min ((t_raw + tf) / 2) (t_raw + r / 2)
    have ht_star_Ioo : t_star ∈ Ioo t_raw tf :=
      ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have ht_star_ball : t_star ∈ Metric.ball t_raw r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_star_Ioo.1)]
      linarith [min_le_right ((t_raw + tf) / 2) (t_raw + r / 2)]
    exact ⟨t_star, ht_star_Ioo, lt_trans (half_pos hg_pos)
      (hr_ball ⟨ht_star_ball, ⟨ht_star_Ioo.1.le, ht_star_Ioo.2.le⟩⟩)⟩

private def comparisonPenaltySlice {E : Type*} [NormedAddCommGroup E]
    (s₁ : ℝ) (y₁ : E) (ε β γ t₀ : ℝ) (t : ℝ) (x : E) : ℝ :=
  ‖x - y₁‖ ^ 2 / (2 * ε) + (t - s₁) ^ 2 / (2 * ε) +
    β * Real.log (1 + ‖x‖ ^ 2) + γ / (t - t₀)

private lemma contDiffAt_comparisonPenaltySlice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s₁ : ℝ) (y₁ : E) (ε β γ t₀ t₁ : ℝ) (x₁ : E) (ht₁ : t₁ ≠ t₀) :
    ContDiffAt ℝ 1 (Function.uncurry (comparisonPenaltySlice s₁ y₁ ε β γ t₀)) (t₁, x₁) := by
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ‖q.2 - y₁‖ ^ 2 / (2 * ε)) (t₁, x₁) :=
    ((((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).div_const (2 * ε)).of_le
      le_top).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ (q.1 - s₁) ^ 2 / (2 * ε)) (t₁, x₁) :=
    ((((contDiff_fst.sub contDiff_const).pow 2).div_const (2 * ε)).of_le le_top).contDiffAt
  have h3 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ β * Real.log (1 + ‖q.2‖ ^ 2)) (t₁, x₁) := by
    have hlog : ContDiff ℝ ⊤ (fun q : ℝ × E ↦ Real.log (1 + ‖q.2‖ ^ 2)) :=
      (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).log
        fun q ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
    exact ((contDiff_const.mul hlog).of_le le_top).contDiffAt
  have h4 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ γ / (q.1 - t₀)) (t₁, x₁) :=
    contDiffAt_const.div (contDiffAt_fst.sub contDiffAt_const) (sub_ne_zero.mpr ht₁)
  change ContDiffAt ℝ 1
    (fun q : ℝ × E ↦
      ‖q.2 - y₁‖ ^ 2 / (2 * ε) + (q.1 - s₁) ^ 2 / (2 * ε) +
        β * Real.log (1 + ‖q.2‖ ^ 2) + γ / (q.1 - t₀)) (t₁, x₁)
  exact ((h1.add h2).add h3).add h4

private lemma hasDerivAt_comparisonPenaltySlice {E : Type*} [NormedAddCommGroup E]
    (s₁ : ℝ) (y₁ : E) (ε β γ t₀ t₁ : ℝ) (x₁ : E) (hε : ε ≠ 0) (ht₁ : t₁ ≠ t₀) :
    HasDerivAt (fun t ↦ comparisonPenaltySlice s₁ y₁ ε β γ t₀ t x₁)
      ((t₁ - s₁) / ε - γ / (t₁ - t₀) ^ 2) t₁ := by
  have ht_sub : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht₁
  have hquad : HasDerivAt (fun t : ℝ ↦ (t - s₁) ^ 2 / (2 * ε)) ((t₁ - s₁) / ε) t₁ := by
    refine ((((hasDerivAt_id' t₁).sub_const s₁).pow 2).div_const (2 * ε)).congr_deriv ?_
    push_cast; field_simp [hε]
  have hbar : HasDerivAt (fun t : ℝ ↦ γ / (t - t₀)) (-γ / (t₁ - t₀) ^ 2) t₁ := by
    have hmul := (((hasDerivAt_id' t₁).sub_const t₀).inv ht_sub).const_mul γ
    exact (hmul.congr_of_eventuallyEq (.of_forall fun t ↦ (div_eq_mul_inv γ (t - t₀)).symm))
      |>.congr_deriv (by ring)
  have htot := (((hasDerivAt_const t₁ (‖x₁ - y₁‖ ^ 2 / (2 * ε))).add hquad).add
    (hasDerivAt_const t₁ (β * Real.log (1 + ‖x₁‖ ^ 2)))).add hbar
  exact htot.congr_deriv (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_comparisonPenaltySlice (s₁ : ℝ) (y₁ : E) (ε β γ t₀ t₁ : ℝ) (x₁ : E)
    (hε : ε ≠ 0) :
    HasGradientAt (comparisonPenaltySlice s₁ y₁ ε β γ t₀ t₁)
      ((1 / ε) • (x₁ - y₁) + (2 * β / (1 + ‖x₁‖ ^ 2)) • x₁) x₁ := by
  have hquad : HasGradientAt (fun x : E ↦ ‖x - y₁‖ ^ 2 / (2 * ε))
      ((1 / ε) • (x₁ - y₁)) x₁ := by
    have hd : HasDerivAt (fun r : ℝ ↦ r / (2 * ε)) (1 / (2 * ε)) (‖x₁ - y₁‖ ^ 2) := by
      simpa using (hasDerivAt_id' (‖x₁ - y₁‖ ^ 2)).div_const (2 * ε)
    have hcomp := HasDerivAt.comp_hasGradientAt (g := fun x : E ↦ ‖x - y₁‖ ^ 2)
      hd (TauCeti.hasGradientAt_norm_sq_sub y₁ x₁)
    have hsmul : (1 / (2 * ε)) • ((2 : ℝ) • (x₁ - y₁)) = (1 / ε) • (x₁ - y₁) := by
      rw [smul_smul]; congr 1; field_simp [hε]
    rwa [Function.comp_def, hsmul] at hcomp
  have hlog : HasGradientAt (fun x : E ↦ β * Real.log (1 + ‖x‖ ^ 2))
      ((2 * β / (1 + ‖x₁‖ ^ 2)) • x₁) x₁ := by
    have hinner : HasGradientAt (fun x : E ↦ 1 + ‖x‖ ^ 2) ((2 : ℝ) • x₁) x₁ := by
      simpa [add_comm] using TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 1 x₁
    have hd : HasDerivAt (fun r : ℝ ↦ β * Real.log r)
        (β * (1 + ‖x₁‖ ^ 2)⁻¹) (1 + ‖x₁‖ ^ 2) :=
      (Real.hasDerivAt_log (by positivity)).const_mul β
    have hcomp := HasDerivAt.comp_hasGradientAt (g := fun x : E ↦ 1 + ‖x‖ ^ 2) hd hinner
    have hsmul : (β * (1 + ‖x₁‖ ^ 2)⁻¹) • ((2 : ℝ) • x₁) =
        (2 * β / (1 + ‖x₁‖ ^ 2)) • x₁ := by rw [smul_smul]; congr 1; ring
    simpa [Function.comp_def, hsmul] using hcomp
  rw [hasGradientAt_iff_hasFDerivAt] at hquad hlog ⊢
  have hsum := (hquad.add_const ((t₁ - s₁) ^ 2 / (2 * ε))).add (hlog.add_const (γ / (t₁ - t₀)))
  refine (hsum.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · dsimp [comparisonPenaltySlice]; ring
  · ext v; simp [map_add]

private lemma viscosity_ineq_at_doubled_max
    {H : ℝ → E → E → ℝ} {t₀ tf ε β γ t₁ s₁ : ℝ} {x₁ y₁ : E} {u w : ℝ → E → ℝ}
    (hε : 0 < ε) (hγ : 0 < γ)
    (ht₁ : t₁ ∈ Ioo t₀ tf) (hs₁ : s₁ ∈ Ioo t₀ tf)
    (hu_sub : IsBackwardHJSubsolutionOn H (Ioo t₀ tf) Set.univ u)
    (hw_sup : IsBackwardHJSupersolutionOn H (Ioo t₀ tf) Set.univ w)
    (hmax : ∀ t ∈ Ioo t₀ tf, ∀ s ∈ Ioo t₀ tf, ∀ (x y : E),
      u t x - w s y - comparisonPenaltySlice s y ε β γ t₀ t x -
          (β * Real.log (1 + ‖y‖ ^ 2) + γ / (s - t₀)) ≤
        u t₁ x₁ - w s₁ y₁ - comparisonPenaltySlice s₁ y₁ ε β γ t₀ t₁ x₁ -
          (β * Real.log (1 + ‖y₁‖ ^ 2) + γ / (s₁ - t₀))) :
    2 * (γ / (tf - t₀) ^ 2) ≤
      H s₁ y₁ ((1 / ε) • (x₁ - y₁) - (2 * β / (1 + ‖y₁‖ ^ 2)) • y₁) -
        H t₁ x₁ ((1 / ε) • (x₁ - y₁) + (2 * β / (1 + ‖x₁‖ ^ 2)) • x₁) := by
  let ψ₁ := comparisonPenaltySlice s₁ y₁ ε β γ t₀
  let c₁ : ℝ := u t₁ x₁ - ψ₁ t₁ x₁
  let φ₁ : ℝ → E → ℝ := fun t x ↦ c₁ + ψ₁ t x
  have hφ₁_cd : ContDiffAt ℝ 1 (Function.uncurry φ₁) (t₁, x₁) :=
    contDiffAt_const.add (contDiffAt_comparisonPenaltySlice s₁ y₁ ε β γ t₀ t₁ x₁ (ne_of_gt ht₁.1))
  have hφ₁_touch : TouchesEvoFromAboveOn (Ioo t₀ tf) Set.univ u φ₁ t₁ x₁ := by
    refine touchesEvoFromAboveOn_iff.mpr ⟨ht₁, trivial, by dsimp [φ₁, c₁]; ring, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hm := hmax q.1 hq.1 s₁ hs₁ q.2 y₁
    dsimp only [φ₁, c₁, ψ₁]; linarith
  have hd₁ : deriv (fun t ↦ φ₁ t x₁) t₁ = (t₁ - s₁) / ε - γ / (t₁ - t₀) ^ 2 :=
    ((hasDerivAt_comparisonPenaltySlice s₁ y₁ ε β γ t₀ t₁ x₁ hε.ne'
      (ne_of_gt ht₁.1)).const_add c₁).deriv
  have hg₁ : gradient (φ₁ t₁) x₁ =
      (1 / ε) • (x₁ - y₁) + (2 * β / (1 + ‖x₁‖ ^ 2)) • x₁ := by
    have hg := hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_comparisonPenaltySlice s₁ y₁ ε β γ t₀ t₁ x₁ hε.ne')
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hg.const_add c₁)).gradient
  have hsub_ineq := (isBackwardHJSubsolutionOn_iff.mp hu_sub) t₁ x₁ φ₁ hφ₁_cd hφ₁_touch
  rw [hd₁, hg₁] at hsub_ineq
  let ψ₂ := comparisonPenaltySlice t₁ x₁ ε β γ t₀
  let c₂ : ℝ := w s₁ y₁ + ψ₂ s₁ y₁
  let φ₂ : ℝ → E → ℝ := fun s y ↦ c₂ - ψ₂ s y
  have hφ₂_cd : ContDiffAt ℝ 1 (Function.uncurry φ₂) (s₁, y₁) :=
    contDiffAt_const.sub (contDiffAt_comparisonPenaltySlice t₁ x₁ ε β γ t₀ s₁ y₁ (ne_of_gt hs₁.1))
  have hsymm_pen : ∀ s y,
      comparisonPenaltySlice s y ε β γ t₀ t₁ x₁ + (β * Real.log (1 + ‖y‖ ^ 2) + γ / (s - t₀)) =
        ψ₂ s y + (β * Real.log (1 + ‖x₁‖ ^ 2) + γ / (t₁ - t₀)) := fun s y ↦ by
    dsimp only [ψ₂, comparisonPenaltySlice]
    rw [norm_sub_rev x₁ y, show (t₁ - s) ^ 2 = (s - t₁) ^ 2 by ring]; ring
  have hφ₂_touch : TouchesEvoFromBelowOn (Ioo t₀ tf) Set.univ w φ₂ s₁ y₁ := by
    refine touchesEvoFromBelowOn_iff.mpr ⟨hs₁, trivial, by dsimp [φ₂, c₂]; ring, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hm := hmax t₁ ht₁ q.1 hq.1 x₁ q.2
    have hs1 := hsymm_pen q.1 q.2
    have hs2 := hsymm_pen s₁ y₁
    dsimp only [φ₂, c₂]; linarith
  have hd₂ : deriv (fun s ↦ φ₂ s y₁) s₁ = (t₁ - s₁) / ε + γ / (s₁ - t₀) ^ 2 :=
    (((hasDerivAt_comparisonPenaltySlice t₁ x₁ ε β γ t₀ s₁ y₁ hε.ne'
      (ne_of_gt hs₁.1)).const_sub c₂).deriv).trans (by ring)
  have hg₂ : gradient (φ₂ s₁) y₁ =
      (1 / ε) • (x₁ - y₁) - (2 * β / (1 + ‖y₁‖ ^ 2)) • y₁ := by
    have hg := hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_comparisonPenaltySlice t₁ x₁ ε β γ t₀ s₁ y₁ hε.ne')
    have hg' : HasGradientAt (φ₂ s₁)
        (-((1 / ε) • (y₁ - x₁) + (2 * β / (1 + ‖y₁‖ ^ 2)) • y₁)) y₁ :=
      hasGradientAt_iff_hasFDerivAt.mpr ((hg.const_sub c₂).congr_fderiv (by simp))
    refine hg'.gradient.trans ?_
    rw [neg_add, ← smul_neg, neg_sub, ← sub_eq_add_neg]
  have hsup_ineq := (isBackwardHJSupersolutionOn_iff.mp hw_sup) s₁ y₁ φ₂ hφ₂_cd hφ₂_touch
  rw [hd₂, hg₂] at hsup_ineq
  have hbar_t : γ / (tf - t₀) ^ 2 ≤ γ / (t₁ - t₀) ^ 2 :=
    div_le_div_of_nonneg_left hγ.le (sq_pos_of_pos (sub_pos.mpr ht₁.1))
      (pow_le_pow_left₀ (sub_pos.mpr ht₁.1).le (by linarith [ht₁.2]) 2)
  have hbar_s : γ / (tf - t₀) ^ 2 ≤ γ / (s₁ - t₀) ^ 2 :=
    div_le_div_of_nonneg_left hγ.le (sq_pos_of_pos (sub_pos.mpr hs₁.1))
      (pow_le_pow_left₀ (sub_pos.mpr hs₁.1).le (by linarith [hs₁.2]) 2)
  linarith

end ComparisonHelpers

section ComparisonPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def doubledObjective (u w : ℝ → E → ℝ) (ε β γ t₀ : ℝ)
    (z : (ℝ × ℝ) × (E × E)) : ℝ :=
  u z.1.1 z.2.1 - w z.1.2 z.2.2 -
    comparisonPenaltySlice z.1.2 z.2.2 ε β γ t₀ z.1.1 z.2.1 -
    (β * Real.log (1 + ‖z.2.2‖ ^ 2) + γ / (z.1.2 - t₀))

private lemma exists_compact_maximizer_doubledObjective
    {t₀ tf σ M β γ c_γ R_β t_star : ℝ} {x_star : E} {u w : ℝ → E → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ tf ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ tf ×ˢ Set.univ))
    (hM_pos : 0 < M)
    (hM_bd : ∀ t ∈ Icc t₀ tf, ∀ x : E, |u t x| ≤ M ∧ |w t x| ≤ M)
    (hσ_pos : 0 < σ) (hβ_pos : 0 < β) (hγ_pos : 0 < γ)
    (hc_pos : 0 < c_γ) (hc_le : c_γ ≤ γ / (2 * M))
    (hR_def : R_β = Real.exp (2 * M / β) + ‖x_star‖ + 1)
    (ht_star_K : t_star ∈ Icc (t₀ + c_γ) tf)
    (hdiag_val : ∀ ε > 0,
      σ / 2 ≤ doubledObjective u w ε β γ t₀ ((t_star, t_star), (x_star, x_star)))
    (ε : ℝ) (hε : 0 < ε) :
    let K : Set ((ℝ × ℝ) × (E × E)) :=
      (Icc (t₀ + c_γ) tf ×ˢ Icc (t₀ + c_γ) tf) ×ˢ
        (Metric.closedBall (0 : E) R_β ×ˢ Metric.closedBall (0 : E) R_β)
    ∃ z ∈ K,
      σ / 2 ≤ doubledObjective u w ε β γ t₀ z ∧
      ∀ t ∈ Ioc t₀ tf, ∀ s ∈ Ioc t₀ tf, ∀ (x y : E),
        doubledObjective u w ε β γ t₀ ((t, s), (x, y)) ≤ doubledObjective u w ε β γ t₀ z := by
  intro K
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_closedBall (0 : E) R_β).prod (isCompact_closedBall (0 : E) R_β))
  have hx_star_B : x_star ∈ Metric.closedBall (0 : E) R_β := by
    rw [Metric.mem_closedBall, dist_zero_right, hR_def]; linarith [Real.exp_pos (2 * M / β)]
  have hz_star_K : ((t_star, t_star), (x_star, x_star)) ∈ K :=
    ⟨⟨ht_star_K, ht_star_K⟩, ⟨hx_star_B, hx_star_B⟩⟩
  have hI_sub : Icc (t₀ + c_γ) tf ⊆ Icc t₀ tf := fun t ht_m ↦ ⟨by linarith [ht_m.1], ht_m.2⟩
  have hΦ_cont : ContinuousOn (doubledObjective u w ε β γ t₀) K := by
    have hu_c : ContinuousOn (fun z : (ℝ × ℝ) × (E × E) ↦ u z.1.1 z.2.1) K :=
      hu_cont.comp (continuous_fst.fst.prodMk continuous_snd.fst).continuousOn
        fun z hz ↦ ⟨hI_sub hz.1.1, trivial⟩
    have hw_c : ContinuousOn (fun z : (ℝ × ℝ) × (E × E) ↦ w z.1.2 z.2.2) K :=
      hw_cont.comp (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn
        fun z hz ↦ ⟨hI_sub hz.1.2, trivial⟩
    have hq_x : Continuous (fun z : (ℝ × ℝ) × (E × E) ↦ ‖z.2.1 - z.2.2‖ ^ 2 / (2 * ε)) :=
      ((continuous_snd.fst.sub continuous_snd.snd).norm.pow 2).div_const (2 * ε)
    have hq_t : Continuous (fun z : (ℝ × ℝ) × (E × E) ↦ (z.1.1 - z.1.2) ^ 2 / (2 * ε)) :=
      ((continuous_fst.fst.sub continuous_fst.snd).pow 2).div_const (2 * ε)
    have hlog_x : Continuous (fun z : (ℝ × ℝ) × (E × E) ↦ β * Real.log (1 + ‖z.2.1‖ ^ 2)) :=
      continuous_const.mul ((continuous_const.add (continuous_snd.fst.norm.pow 2)).log
        fun _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
    have hlog_y : Continuous (fun z : (ℝ × ℝ) × (E × E) ↦ β * Real.log (1 + ‖z.2.2‖ ^ 2)) :=
      continuous_const.mul ((continuous_const.add (continuous_snd.snd.norm.pow 2)).log
        fun _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
    have hbar_t : ContinuousOn (fun z : (ℝ × ℝ) × (E × E) ↦ γ / (z.1.1 - t₀)) K :=
      continuousOn_const.div (continuous_fst.fst.sub continuous_const).continuousOn
        fun z hz ↦ ne_of_gt (by linarith [hz.1.1.1])
    have hbar_s : ContinuousOn (fun z : (ℝ × ℝ) × (E × E) ↦ γ / (z.1.2 - t₀)) K :=
      continuousOn_const.div (continuous_fst.snd.sub continuous_const).continuousOn
        fun z hz ↦ ne_of_gt (by linarith [hz.1.2.1])
    exact (hu_c.sub hw_c).sub (((hq_x.continuousOn.add hq_t.continuousOn).add
      hlog_x.continuousOn).add hbar_t) |>.sub (hlog_y.continuousOn.add hbar_s)
  obtain ⟨z, hz_K, hz_max⟩ := hK_compact.exists_isMaxOn ⟨_, hz_star_K⟩ hΦ_cont
  have hz_low : σ / 2 ≤ doubledObjective u w ε β γ t₀ z :=
    (hdiag_val ε hε).trans (hz_max hz_star_K)
  refine ⟨z, hz_K, hz_low, fun t ht_m s hs_m x y ↦ ?_⟩
  by_cases hmem : ((t, s), (x, y)) ∈ K
  · exact hz_max hmem
  · suffices hneg : doubledObjective u w ε β γ t₀ ((t, s), (x, y)) ≤ 0 by linarith
    have huw : u t x - w s y ≤ 2 * M := by
      linarith [(abs_le.mp (hM_bd t ⟨ht_m.1.le, ht_m.2⟩ x).1).2,
        (abs_le.mp (hM_bd s ⟨hs_m.1.le, hs_m.2⟩ y).2).1]
    have hpen_qx : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
    have hpen_qt : 0 ≤ (t - s) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
    have hlogx_nn : 0 ≤ β * Real.log (1 + ‖x‖ ^ 2) :=
      mul_nonneg hβ_pos.le (Real.log_nonneg (by linarith [sq_nonneg ‖x‖]))
    have hlogy_nn : 0 ≤ β * Real.log (1 + ‖y‖ ^ 2) :=
      mul_nonneg hβ_pos.le (Real.log_nonneg (by linarith [sq_nonneg ‖y‖]))
    have hbart_nn : 0 ≤ γ / (t - t₀) := div_nonneg hγ_pos.le (sub_pos.mpr ht_m.1).le
    have hbars_nn : 0 ≤ γ / (s - t₀) := div_nonneg hγ_pos.le (sub_pos.mpr hs_m.1).le
    have hout_ball : ∀ z_v : E, z_v ∉ Metric.closedBall (0 : E) R_β →
        2 * M ≤ β * Real.log (1 + ‖z_v‖ ^ 2) := fun z_v hzv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, not_le, hR_def] at hzv
      have hexp_lt : Real.exp (2 * M / β) < 1 + ‖z_v‖ ^ 2 := by
        nlinarith [sq_nonneg (‖z_v‖ - 1), Real.exp_pos (2 * M / β), norm_nonneg x_star]
      have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rw [Real.log_exp, div_lt_iff₀ hβ_pos] at hlog_lt; linarith
    have hout_time : ∀ τ : ℝ, τ ∈ Ioc t₀ tf → τ ∉ Icc (t₀ + c_γ) tf →
        2 * M ≤ γ / (τ - t₀) := fun τ hτ hnotI ↦ by
      have hlt : τ < t₀ + c_γ := by by_contra hge; exact hnotI ⟨not_lt.mp hge, hτ.2⟩
      rw [le_div_iff₀ (sub_pos.mpr hτ.1)]
      have hc1 : τ - t₀ < γ / (2 * M) := by linarith
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hc1]
    dsimp only [doubledObjective, comparisonPenaltySlice]
    by_cases htK : t ∈ Icc (t₀ + c_γ) tf
    · by_cases hsK : s ∈ Icc (t₀ + c_γ) tf
      · by_cases hxB : x ∈ Metric.closedBall (0 : E) R_β
        · exact by linarith [hout_ball y fun hyB ↦ hmem ⟨⟨htK, hsK⟩, ⟨hxB, hyB⟩⟩]
        · linarith [hout_ball x hxB]
      · linarith [hout_time s hs_m hsK]
    · linarith [hout_time t ht_m htK]

private lemma exists_good_maximizer_doubledObjective
    {t₀ tf σ M β γ c_γ R_β δ η : ℝ} {u w : ℝ → E → ℝ}
    {εs : ℕ → ℝ} {zs : ℕ → (ℝ × ℝ) × (E × E)}
    (L : ℝ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ tf ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ tf ×ˢ Set.univ))
    (hM_bd : ∀ t ∈ Icc t₀ tf, ∀ x : E, |u t x| ≤ M ∧ |w t x| ≤ M)
    (hterm : ∀ x : E, u tf x ≤ w tf x)
    (hσ_pos : 0 < σ) (hβ_pos : 0 < β) (hγ_pos : 0 < γ) (hc_pos : 0 < c_γ)
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hεs_pos : ∀ n, 0 < εs n) (hεs_lim : Tendsto εs atTop (𝓝 0))
    (hzs_K : ∀ n, zs n ∈ (Icc (t₀ + c_γ) tf ×ˢ Icc (t₀ + c_γ) tf) ×ˢ
      (Metric.closedBall (0 : E) R_β ×ˢ Metric.closedBall (0 : E) R_β))
    (hzs_low : ∀ n, σ / 2 ≤ doubledObjective u w (εs n) β γ t₀ (zs n))
    (hzs_max : ∀ n, ∀ t ∈ Ioc t₀ tf, ∀ s ∈ Ioc t₀ tf, ∀ (x y : E),
      doubledObjective u w (εs n) β γ t₀ ((t, s), (x, y)) ≤
        doubledObjective u w (εs n) β γ t₀ (zs n)) :
    ∃ n : ℕ,
      (zs n).1.1 ∈ Ioo t₀ tf ∧
      (zs n).1.2 ∈ Ioo t₀ tf ∧
      |(zs n).1.1 - (zs n).1.2| + ‖(zs n).2.1 - (zs n).2.2‖ < δ ∧
      L * (‖(zs n).2.1 - (zs n).2.2‖ ^ 2 / εs n) < η := by
  let K : Set ((ℝ × ℝ) × (E × E)) :=
    (Icc (t₀ + c_γ) tf ×ˢ Icc (t₀ + c_γ) tf) ×ˢ
      (Metric.closedBall (0 : E) R_β ×ˢ Metric.closedBall (0 : E) R_β)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_closedBall (0 : E) R_β).prod (isCompact_closedBall (0 : E) R_β))
  obtain ⟨z_bar, hz_bar_K, φ_sub, hφ_mono, hzs_conv⟩ := hK_compact.tendsto_subseq hzs_K
  let ε' : ℕ → ℝ := fun k ↦ εs (φ_sub k)
  let t' : ℕ → ℝ := fun k ↦ (zs (φ_sub k)).1.1
  let s' : ℕ → ℝ := fun k ↦ (zs (φ_sub k)).1.2
  let x' : ℕ → E := fun k ↦ (zs (φ_sub k)).2.1
  let y' : ℕ → E := fun k ↦ (zs (φ_sub k)).2.2
  have hε'_pos : ∀ k, 0 < ε' k := fun k ↦ hεs_pos (φ_sub k)
  have hε'_lim : Tendsto ε' atTop (𝓝 0) := hεs_lim.comp hφ_mono.tendsto_atTop
  have ht'_lim : Tendsto t' atTop (𝓝 z_bar.1.1) :=
    continuous_fst.fst.continuousAt.tendsto.comp hzs_conv
  have hs'_lim : Tendsto s' atTop (𝓝 z_bar.1.2) :=
    continuous_fst.snd.continuousAt.tendsto.comp hzs_conv
  have hx'_lim : Tendsto x' atTop (𝓝 z_bar.2.1) :=
    continuous_snd.fst.continuousAt.tendsto.comp hzs_conv
  have hy'_lim : Tendsto y' atTop (𝓝 z_bar.2.2) :=
    continuous_snd.snd.continuousAt.tendsto.comp hzs_conv
  have hI_sub : Icc (t₀ + c_γ) tf ⊆ Icc t₀ tf := fun t ht_m ↦ ⟨by linarith [ht_m.1], ht_m.2⟩
  have hquad_rough : ∀ k, ‖x' k - y' k‖ ^ 2 + (t' k - s' k) ^ 2 ≤ 4 * M * ε' k := fun k ↦ by
    have hlow := hzs_low (φ_sub k)
    have hmem_k := hzs_K (φ_sub k)
    have hu_b := (abs_le.mp (hM_bd (t' k) (hI_sub hmem_k.1.1) (x' k)).1).2
    have hw_b := (abs_le.mp (hM_bd (s' k) (hI_sub hmem_k.1.2) (y' k)).2).1
    have hlog1 : 0 ≤ β * Real.log (1 + ‖x' k‖ ^ 2) :=
      mul_nonneg hβ_pos.le (Real.log_nonneg (by linarith [sq_nonneg ‖x' k‖]))
    have hlog2 : 0 ≤ β * Real.log (1 + ‖y' k‖ ^ 2) :=
      mul_nonneg hβ_pos.le (Real.log_nonneg (by linarith [sq_nonneg ‖y' k‖]))
    have hbar1 : 0 ≤ γ / (t' k - t₀) := div_nonneg hγ_pos.le (by linarith [hmem_k.1.1.1])
    have hbar2 : 0 ≤ γ / (s' k - t₀) := div_nonneg hγ_pos.le (by linarith [hmem_k.1.2.1])
    dsimp only [doubledObjective, comparisonPenaltySlice] at hlow
    have hdiv_le : (‖x' k - y' k‖ ^ 2 + (t' k - s' k) ^ 2) / (2 * ε' k) ≤ 2 * M := by
      rw [add_div]; linarith
    linarith [(div_le_iff₀ (mul_pos two_pos (hε'_pos k))).mp hdiv_le]
  have hdiag_lim : z_bar.2.1 = z_bar.2.2 ∧ z_bar.1.1 = z_bar.1.2 := by
    have h1 := ((hx'_lim.sub hy'_lim).norm.pow 2).add ((ht'_lim.sub hs'_lim).pow 2)
    have hle0 : ‖z_bar.2.1 - z_bar.2.2‖ ^ 2 + (z_bar.1.1 - z_bar.1.2) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto h1 (by simpa using hε'_lim.const_mul (4 * M))
        (.of_forall hquad_rough)
    have hsq1 : ‖z_bar.2.1 - z_bar.2.2‖ ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (z_bar.1.1 - z_bar.1.2)]) (sq_nonneg _)
    have hsq2 : (z_bar.1.1 - z_bar.1.2) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ‖z_bar.2.1 - z_bar.2.2‖]) (sq_nonneg _)
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2)⟩
  have hw_tx_lim : Tendsto (fun k ↦ w (t' k) (x' k)) atTop (𝓝 (w z_bar.1.1 z_bar.2.1)) :=
    (hw_cont (z_bar.1.1, z_bar.2.1) ⟨hI_sub hz_bar_K.1.1, trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht'_lim.prodMk_nhds hx'_lim)
        (.of_forall fun k ↦ ⟨hI_sub (hzs_K (φ_sub k)).1.1, trivial⟩))
  have hw_sy_lim : Tendsto (fun k ↦ w (s' k) (y' k)) atTop (𝓝 (w z_bar.1.1 z_bar.2.1)) := by
    rw [hdiag_lim.1, hdiag_lim.2]
    exact (hw_cont (z_bar.1.2, z_bar.2.2) ⟨hI_sub hz_bar_K.1.2, trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs'_lim.prodMk_nhds hy'_lim)
        (.of_forall fun k ↦ ⟨hI_sub (hzs_K (φ_sub k)).1.2, trivial⟩))
  have hpen_lim : Tendsto (fun k ↦ ‖x' k - y' k‖ ^ 2 / ε' k) atTop (𝓝 0) := by
    let UB : ℕ → ℝ := fun k ↦
      2 * ((w (t' k) (x' k) - w (s' k) (y' k)) +
        β * (Real.log (1 + ‖x' k‖ ^ 2) - Real.log (1 + ‖y' k‖ ^ 2)) +
        (γ / (t' k - t₀) - γ / (s' k - t₀)))
    have hle_UB : ∀ k, ‖x' k - y' k‖ ^ 2 / ε' k ≤ UB k := fun k ↦ by
      have hmem_k := hzs_K (φ_sub k)
      have ht_Ioc : t' k ∈ Ioc t₀ tf := ⟨by linarith [hmem_k.1.1.1], hmem_k.1.1.2⟩
      have hcmp := hzs_max (φ_sub k) (t' k) ht_Ioc (t' k) ht_Ioc (x' k) (x' k)
      dsimp only [doubledObjective, comparisonPenaltySlice] at hcmp
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, zero_add] at hcmp
      have hqt_nn : 0 ≤ (t' k - s' k) ^ 2 / (2 * ε' k) :=
        div_nonneg (sq_nonneg _) (by have := hε'_pos k; positivity)
      have hhalf : ‖x' k - y' k‖ ^ 2 / (2 * ε' k) = (‖x' k - y' k‖ ^ 2 / ε' k) / 2 := by ring
      dsimp only [UB]; linarith
    have hlx : Tendsto (fun k ↦ Real.log (1 + ‖x' k‖ ^ 2)) atTop
        (𝓝 (Real.log (1 + ‖z_bar.2.1‖ ^ 2))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp
        (tendsto_const_nhds.add (hx'_lim.norm.pow 2))
    have hly : Tendsto (fun k ↦ Real.log (1 + ‖y' k‖ ^ 2)) atTop
        (𝓝 (Real.log (1 + ‖z_bar.2.1‖ ^ 2))) := by
      rw [hdiag_lim.1]
      exact (Real.continuousAt_log (by positivity)).tendsto.comp
        (tendsto_const_nhds.add (hy'_lim.norm.pow 2))
    have hlog_diff_lim : Tendsto
        (fun k ↦ β * (Real.log (1 + ‖x' k‖ ^ 2) - Real.log (1 + ‖y' k‖ ^ 2))) atTop (𝓝 0) := by
      simpa using (hlx.sub hly).const_mul β
    have hbar_diff_lim : Tendsto (fun k ↦ γ / (t' k - t₀) - γ / (s' k - t₀)) atTop (𝓝 0) := by
      have hne : z_bar.1.1 - t₀ ≠ 0 := ne_of_gt (by linarith [hz_bar_K.1.1.1])
      have hbt := (tendsto_const_nhds (x := γ)).div (ht'_lim.sub tendsto_const_nhds) hne
      have hbs := (tendsto_const_nhds (x := γ)).div
        ((hdiag_lim.2 ▸ hs'_lim).sub tendsto_const_nhds) hne
      simpa using hbt.sub hbs
    have hUB_lim : Tendsto UB atTop (𝓝 0) := by
      simpa [UB] using (((hw_tx_lim.sub hw_sy_lim).add hlog_diff_lim).add hbar_diff_lim).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUB_lim
      (fun k ↦ div_nonneg (sq_nonneg _) (hε'_pos k).le) hle_UB
  have ht_bar_lt_tf : z_bar.1.1 < tf := by
    refine lt_of_le_of_ne hz_bar_K.1.1.2 fun heq_tf ↦ ?_
    have hu_tx_lim : Tendsto (fun k ↦ u (t' k) (x' k)) atTop (𝓝 (u z_bar.1.1 z_bar.2.1)) :=
      (hu_cont (z_bar.1.1, z_bar.2.1) ⟨hI_sub hz_bar_K.1.1, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht'_lim.prodMk_nhds hx'_lim)
          (.of_forall fun k ↦ ⟨hI_sub (hzs_K (φ_sub k)).1.1, trivial⟩))
    have hgap_k : ∀ k, σ / 2 ≤ u (t' k) (x' k) - w (s' k) (y' k) := fun k ↦ by
      have hlow := hzs_low (φ_sub k)
      have hmem_k := hzs_K (φ_sub k)
      have hqx : 0 ≤ ‖x' k - y' k‖ ^ 2 / (2 * ε' k) :=
        div_nonneg (sq_nonneg _) (by have := hε'_pos k; positivity)
      have hqt : 0 ≤ (t' k - s' k) ^ 2 / (2 * ε' k) :=
        div_nonneg (sq_nonneg _) (by have := hε'_pos k; positivity)
      have hl1 : 0 ≤ β * Real.log (1 + ‖x' k‖ ^ 2) :=
        mul_nonneg hβ_pos.le (Real.log_nonneg (by linarith [sq_nonneg ‖x' k‖]))
      have hl2 : 0 ≤ β * Real.log (1 + ‖y' k‖ ^ 2) :=
        mul_nonneg hβ_pos.le (Real.log_nonneg (by linarith [sq_nonneg ‖y' k‖]))
      have hb1 : 0 ≤ γ / (t' k - t₀) := div_nonneg hγ_pos.le (by linarith [hmem_k.1.1.1])
      have hb2 : 0 ≤ γ / (s' k - t₀) := div_nonneg hγ_pos.le (by linarith [hmem_k.1.2.1])
      dsimp only [doubledObjective, comparisonPenaltySlice] at hlow; linarith
    have hlim_le : σ / 2 ≤ u z_bar.1.1 z_bar.2.1 - w z_bar.1.1 z_bar.2.1 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (hu_tx_lim.sub hw_sy_lim) (.of_forall hgap_k)
    rw [heq_tf] at hlim_le; linarith [hterm z_bar.2.1]
  have ht_bar_Ioo : z_bar.1.1 ∈ Ioo t₀ tf := ⟨by linarith [hz_bar_K.1.1.1], ht_bar_lt_tf⟩
  have hs_bar_Ioo : z_bar.1.2 ∈ Ioo t₀ tf := hdiag_lim.2 ▸ ht_bar_Ioo
  have hev_t := ht'_lim.eventually (isOpen_Ioo.mem_nhds ht_bar_Ioo)
  have hev_s := hs'_lim.eventually (isOpen_Ioo.mem_nhds hs_bar_Ioo)
  have hev_δ : ∀ᶠ k in atTop, |t' k - s' k| + ‖x' k - y' k‖ < δ := by
    have hd_lim : Tendsto (fun k ↦ |t' k - s' k| + ‖x' k - y' k‖) atTop (𝓝 0) := by
      simpa [hdiag_lim.1, hdiag_lim.2] using
        ((ht'_lim.sub hs'_lim).abs).add ((hx'_lim.sub hy'_lim).norm)
    exact hd_lim.eventually (Iio_mem_nhds hδ_pos)
  have hL_lim : Tendsto (fun k ↦ L * (‖x' k - y' k‖ ^ 2 / ε' k)) atTop (𝓝 0) := by
    simpa using hpen_lim.const_mul L
  have hev_L : ∀ᶠ k in atTop, L * (‖x' k - y' k‖ ^ 2 / ε' k) < η :=
    hL_lim.eventually (Iio_mem_nhds hη_pos)
  obtain ⟨k, ⟨⟨htk, hsk⟩, hd_k⟩, hLk⟩ := (((hev_t.and hev_s).and hev_δ).and hev_L).exists
  exact ⟨φ_sub k, htk, hsk, hd_k, hLk⟩

/-- **Crandall–Evans–Lions global comparison principle for backward Hamilton–Jacobi equations**:
if `t₀ < tf`, `H` satisfies `IsCrandallLionsBackwardHamiltonianOn (Ioo t₀ tf) H`, and bounded
continuous functions `u, w` on `[t₀, tf] × E` are respectively a backward viscosity subsolution
and supersolution on `(t₀, tf) × E` with terminal ordering `u tf ≤ w tf` on `E`, then `u ≤ w`
throughout `[t₀, tf] × E`. -/
theorem le_of_isBackwardHJSubsolutionOn_supersolutionOn
    {H : ℝ → E → E → ℝ} {t₀ tf : ℝ} {u w : ℝ → E → ℝ}
    (ht : t₀ < tf)
    (hH : IsCrandallLionsBackwardHamiltonianOn (Ioo t₀ tf) H)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ tf ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ tf ×ˢ Set.univ))
    (hbdd : ∃ M, ∀ t ∈ Icc t₀ tf, ∀ x : E, |u t x| ≤ M ∧ |w t x| ≤ M)
    (hu_sub : IsBackwardHJSubsolutionOn H (Ioo t₀ tf) Set.univ u)
    (hw_sup : IsBackwardHJSupersolutionOn H (Ioo t₀ tf) Set.univ w)
    (hterm : ∀ x : E, u tf x ≤ w tf x) :
    ∀ t ∈ Icc t₀ tf, ∀ x : E, u t x ≤ w t x := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨t_raw, ht_raw, x_star, hviol⟩
  obtain ⟨t_star, ht_star, hσ_pos⟩ :=
    exists_interior_violation_point ht hu_cont hw_cont hterm ht_raw hviol
  set σ : ℝ := u t_star x_star - w t_star x_star
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ t ∈ Icc t₀ tf, ∀ x : E, |u t x| ≤ M ∧ |w t x| ≤ M := fun t ht_m x ↦
    ⟨(hM₀ t ht_m x).1.trans (le_max_left _ _), (hM₀ t ht_m x).2.trans (le_max_left _ _)⟩
  obtain ⟨L, C₀, _, hC₀_nn, hmod⟩ := isCrandallLionsBackwardHamiltonianOn_iff.mp hH
  have htf_pos : 0 < tf - t₀ := sub_pos.mpr ht
  have ht_star_pos : 0 < t_star - t₀ := sub_pos.mpr ht_star.1
  let γ : ℝ := σ * (t_star - t₀) / 10
  have hγ_pos : 0 < γ := by positivity
  have hγ_diag : 2 * (γ / (t_star - t₀)) < σ / 4 := by
    dsimp only [γ]; field_simp [ht_star_pos.ne']; linarith
  have hlog_star_nn : 0 ≤ Real.log (1 + ‖x_star‖ ^ 2) :=
    Real.log_nonneg (by linarith [sq_nonneg ‖x_star‖])
  let β₁ : ℝ := σ / (10 * (Real.log (1 + ‖x_star‖ ^ 2) + 1))
  let β₂ : ℝ := γ / (12 * (C₀ + 1) * (tf - t₀) ^ 2)
  let β : ℝ := min β₁ β₂
  have hβ_pos : 0 < β := lt_min (by positivity) (by positivity)
  have hβ_diag : 2 * β * Real.log (1 + ‖x_star‖ ^ 2) < σ / 4 := by
    have hle1 : β ≤ β₁ := min_le_left _ _
    have hle2 : 2 * β * Real.log (1 + ‖x_star‖ ^ 2) ≤
        2 * β₁ * (Real.log (1 + ‖x_star‖ ^ 2) + 1) := by nlinarith
    have heq : 2 * β₁ * (Real.log (1 + ‖x_star‖ ^ 2) + 1) = σ / 5 := by
      dsimp only [β₁]; have hden : Real.log (1 + ‖x_star‖ ^ 2) + 1 ≠ 0 := by positivity
      field_simp [hden]; ring
    linarith
  have hβ_small : 6 * C₀ * β ≤ (γ / (tf - t₀) ^ 2) / 2 := by
    have hle1 : β ≤ β₂ := min_le_right _ _
    have hle2 : 6 * C₀ * β ≤ 6 * (C₀ + 1) * β₂ := by nlinarith
    have heq : 6 * (C₀ + 1) * β₂ = (γ / (tf - t₀) ^ 2) / 2 := by
      dsimp only [β₂]; have hden : C₀ + 1 ≠ 0 := by positivity
      field_simp [hden, htf_pos.ne']; ring
    linarith
  have hdiag_val : ∀ ε > 0,
      σ / 2 ≤ doubledObjective u w ε β γ t₀ ((t_star, t_star), (x_star, x_star)) := fun ε _ ↦ by
    dsimp only [doubledObjective, comparisonPenaltySlice]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_add]
    change σ / 2 ≤ σ - (β * Real.log (1 + ‖x_star‖ ^ 2) + γ / (t_star - t₀)) -
      (β * Real.log (1 + ‖x_star‖ ^ 2) + γ / (t_star - t₀))
    linarith
  let c_γ : ℝ := min (γ / (2 * M)) ((t_star - t₀) / 2)
  have hc_pos : 0 < c_γ := lt_min (by positivity) (by positivity)
  have ht_star_K : t_star ∈ Icc (t₀ + c_γ) tf :=
    ⟨by have := min_le_right (γ / (2 * M)) ((t_star - t₀) / 2); linarith, ht_star.2.le⟩
  let εs : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεs_pos : ∀ n, 0 < εs n := fun n ↦ by dsimp [εs]; positivity
  choose zs hzs_K hzs_low hzs_max using fun n ↦
    exists_compact_maximizer_doubledObjective hu_cont hw_cont hM_pos hM_bd hσ_pos hβ_pos hγ_pos
      hc_pos (min_le_left _ _) rfl ht_star_K hdiag_val (εs n) (hεs_pos n)
  let η : ℝ := (γ / (tf - t₀) ^ 2) / 4
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hH_le⟩ := hmod η hη_pos
  obtain ⟨n, htn, hsn, hdn, hLn⟩ :=
    exists_good_maximizer_doubledObjective L hu_cont hw_cont hM_bd hterm hσ_pos hβ_pos hγ_pos
      hc_pos hδ_pos hη_pos hεs_pos tendsto_one_div_add_atTop_nhds_zero_nat hzs_K hzs_low hzs_max
  let pn : E := (1 / εs n) • ((zs n).2.1 - (zs n).2.2)
  let q1n : E := (2 * β / (1 + ‖(zs n).2.1‖ ^ 2)) • (zs n).2.1
  let q2n : E := (2 * β / (1 + ‖(zs n).2.2‖ ^ 2)) • (zs n).2.2
  have hvisc : 2 * (γ / (tf - t₀) ^ 2) ≤
      H (zs n).1.2 (zs n).2.2 (pn - q2n) - H (zs n).1.1 (zs n).2.1 (pn + q1n) :=
    viscosity_ineq_at_doubled_max (hεs_pos n) hγ_pos htn hsn hu_sub hw_sup
      fun t ht_m s hs_m x y ↦ hzs_max n t ⟨ht_m.1, ht_m.2.le⟩ s ⟨hs_m.1, hs_m.2.le⟩ x y
  have hH_n := hH_le (zs n).1.1 htn (zs n).1.2 hsn (zs n).2.1 (zs n).2.2 pn q1n q2n hdn
  have hp_norm : L * ‖(zs n).2.1 - (zs n).2.2‖ * ‖pn‖ =
      L * (‖(zs n).2.1 - (zs n).2.2‖ ^ 2 / εs n) := by
    dsimp only [pn]
    rw [norm_smul, Real.norm_of_nonneg (by have := hεs_pos n; positivity)]; ring
  have hq1_bd : C₀ * (1 + ‖(zs n).2.1‖) * ‖q1n‖ ≤ 3 * C₀ * β := by
    nlinarith [log_barrier_grad_bound β hβ_pos.le (zs n).2.1]
  have hq2_bd : C₀ * (1 + ‖(zs n).2.2‖) * ‖q2n‖ ≤ 3 * C₀ * β := by
    nlinarith [log_barrier_grad_bound β hβ_pos.le (zs n).2.2]
  have hγ_div_pos : 0 < γ / (tf - t₀) ^ 2 := by positivity
  dsimp only [η] at hH_n hLn
  linarith

/-- **Uniqueness of bounded continuous backward Hamilton–Jacobi viscosity solutions**: under the
Crandall–Evans–Lions structural Hamiltonian condition on `(t₀, tf)`, any two bounded continuous
backward viscosity solutions on `[t₀, tf] × E` with identical terminal values at `tf` coincide
throughout `[t₀, tf] × E`. -/
theorem eqOn_of_isBackwardHJSolutionOn
    {H : ℝ → E → E → ℝ} {t₀ tf : ℝ} {u w : ℝ → E → ℝ}
    (ht : t₀ < tf)
    (hH : IsCrandallLionsBackwardHamiltonianOn (Ioo t₀ tf) H)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ tf ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ tf ×ˢ Set.univ))
    (hbdd : ∃ M, ∀ t ∈ Icc t₀ tf, ∀ x : E, |u t x| ≤ M ∧ |w t x| ≤ M)
    (hu_sol : IsBackwardHJSolutionOn H (Ioo t₀ tf) Set.univ u)
    (hw_sol : IsBackwardHJSolutionOn H (Ioo t₀ tf) Set.univ w)
    (hterm : ∀ x : E, u tf x = w tf x) :
    ∀ t ∈ Icc t₀ tf, ∀ x : E, u t x = w t x := by
  obtain ⟨M, hM⟩ := hbdd
  have hle1 := le_of_isBackwardHJSubsolutionOn_supersolutionOn ht hH hu_cont hw_cont
    ⟨M, hM⟩ hu_sol.1 hw_sol.2 fun x ↦ (hterm x).le
  have hle2 := le_of_isBackwardHJSubsolutionOn_supersolutionOn ht hH hw_cont hu_cont
    ⟨M, fun t ht_m x ↦ (hM t ht_m x).symm⟩ hw_sol.1 hu_sol.2 fun x ↦ (hterm x).symm.le
  exact fun t ht_m x ↦ le_antisymm (hle1 t ht_m x) (hle2 t ht_m x)

/-- **$L^\infty$ terminal-data contraction for backward Hamilton–Jacobi viscosity solutions**: if
two bounded continuous backward viscosity solutions `u, w` satisfy `|u tf x - w tf x| ≤ C` on `E`,
then `|u t x - w t x| ≤ C` throughout `[t₀, tf] × E`. -/
theorem abs_sub_le_of_isBackwardHJSolutionOn
    {H : ℝ → E → E → ℝ} {t₀ tf C : ℝ} {u w : ℝ → E → ℝ}
    (ht : t₀ < tf)
    (hH : IsCrandallLionsBackwardHamiltonianOn (Ioo t₀ tf) H)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ tf ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ tf ×ˢ Set.univ))
    (hbdd : ∃ M, ∀ t ∈ Icc t₀ tf, ∀ x : E, |u t x| ≤ M ∧ |w t x| ≤ M)
    (hu_sol : IsBackwardHJSolutionOn H (Ioo t₀ tf) Set.univ u)
    (hw_sol : IsBackwardHJSolutionOn H (Ioo t₀ tf) Set.univ w)
    (hterm : ∀ x : E, |u tf x - w tf x| ≤ C) :
    ∀ t ∈ Icc t₀ tf, ∀ x : E, |u t x - w t x| ≤ C := by
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hterm 0)
  obtain ⟨M, hM⟩ := hbdd
  have hwC_cont : ContinuousOn (Function.uncurry fun t x ↦ w t x + C) (Icc t₀ tf ×ˢ Set.univ) := by
    change ContinuousOn (fun q ↦ Function.uncurry w q + C) (Icc t₀ tf ×ˢ Set.univ)
    exact hw_cont.add continuousOn_const
  have huC_cont : ContinuousOn (Function.uncurry fun t x ↦ u t x + C) (Icc t₀ tf ×ˢ Set.univ) := by
    change ContinuousOn (fun q ↦ Function.uncurry u q + C) (Icc t₀ tf ×ˢ Set.univ)
    exact hu_cont.add continuousOn_const
  have hbdd1 : ∃ M', ∀ t ∈ Icc t₀ tf, ∀ x : E, |u t x| ≤ M' ∧ |w t x + C| ≤ M' :=
    ⟨M + C, fun t ht_m x ↦ ⟨by linarith [(hM t ht_m x).1],
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hC_nn]; linarith [(hM t ht_m x).2])⟩⟩
  have hbdd2 : ∃ M', ∀ t ∈ Icc t₀ tf, ∀ x : E, |w t x| ≤ M' ∧ |u t x + C| ≤ M' :=
    ⟨M + C, fun t ht_m x ↦ ⟨by linarith [(hM t ht_m x).2],
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hC_nn]; linarith [(hM t ht_m x).1])⟩⟩
  have h1 := le_of_isBackwardHJSubsolutionOn_supersolutionOn ht hH hu_cont hwC_cont hbdd1
    hu_sol.1 (hw_sol.2.add_const C) fun x ↦ by linarith [(abs_le.mp (hterm x)).2]
  have h2 := le_of_isBackwardHJSubsolutionOn_supersolutionOn ht hH hw_cont huC_cont hbdd2
    hw_sol.1 (hu_sol.2.add_const C) fun x ↦ by linarith [(abs_le.mp (hterm x)).1]
  exact fun t ht_m x ↦ abs_le.mpr ⟨by linarith [h2 t ht_m x], by linarith [h1 t ht_m x]⟩

end ComparisonPrinciple

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- The nonlinear time-dependent backward eikonal/Bellman Hamiltonian
`H(t, x, p) = ‖p‖ - cos t` satisfies `IsCrandallLionsBackwardHamiltonianOn` on any time set `I`
and any normed additive commutative group `E`. -/
theorem isCrandallLionsBackwardHamiltonianOn_norm_sub_cos
    {E : Type*} [NormedAddCommGroup E] (I : Set ℝ) :
    IsCrandallLionsBackwardHamiltonianOn I (fun t (_ : E) (p : E) ↦ ‖p‖ - Real.cos t) := by
  rw [isCrandallLionsBackwardHamiltonianOn_iff]
  refine ⟨0, 1, le_rfl, zero_le_one, fun ε hε ↦ ⟨ε, hε, fun t _ s _ x y p q₁ q₂ hd ↦ ?_⟩⟩
  have htri : ‖p - q₂‖ - ‖p + q₁‖ ≤ ‖q₁‖ + ‖q₂‖ := by
    have h1 : ‖p - q₂‖ = ‖(p + q₁) - q₁ - q₂‖ := by abel_nf
    linarith [norm_sub_le (p + q₁ - q₁) q₂, norm_sub_le (p + q₁) q₁]
  have hcos : Real.cos t - Real.cos s ≤ |t - s| := by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
      (fun z _ ↦ by simpa using Real.abs_sin_le_one z) convex_univ (mem_univ s) (mem_univ t)
    simp only [Real.norm_eq_abs, one_mul] at hlip
    exact (le_abs_self _).trans hlip
  have hqx : 0 ≤ ‖x‖ * ‖q₁‖ := by positivity
  have hqy : 0 ≤ ‖y‖ * ‖q₂‖ := by positivity
  linarith [norm_nonneg (x - y)]

private lemma isBackwardHJSolutionOn_logistic_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    let v : ℝ → E → ℝ := fun t x ↦ (1 + Real.exp (-(⟪e₀, x⟫_ℝ + t)))⁻¹ - Real.sin t
    Continuous (Function.uncurry v) ∧
      (∀ t : ℝ, ∀ x : E, |v t x| ≤ 2) ∧
      IsBackwardHJSolutionOn (fun t (_ : E) (p : E) ↦ ‖p‖ - Real.cos t) Set.univ Set.univ v := by
  intro v
  let σf : ℝ → ℝ := fun z ↦ (1 + Real.exp (-z))⁻¹
  let σf' : ℝ → ℝ := fun z ↦ Real.exp (-z) / (1 + Real.exp (-z)) ^ 2
  have hσ_cd : ContDiff ℝ ⊤ σf :=
    (contDiff_const.add (Real.contDiff_exp.comp contDiff_id.neg)).inv
      fun z ↦ ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
  have hσ_deriv : ∀ z : ℝ, HasDerivAt σf (σf' z) z := fun z ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (-r)) (-Real.exp (-z)) z := by
      simpa using ((hasDerivAt_id' z).neg.exp).const_add 1
    exact (hexp.inv (ne_of_gt (by positivity : 0 < 1 + Real.exp (-z)))).congr_deriv
      (by dsimp [σf']; ring)
  have hv_cd : ContDiff ℝ 1 (Function.uncurry v) :=
    ((hσ_cd.of_le le_top).comp (((innerSL ℝ e₀).contDiff.comp contDiff_snd).add contDiff_fst)).sub
      (Real.contDiff_sin.comp contDiff_fst)
  refine ⟨hv_cd.continuous, fun t x ↦ ?_, ?_⟩
  · have hpos : 0 < 1 + Real.exp (-(⟪e₀, x⟫_ℝ + t)) := by positivity
    have hge1 : 1 ≤ 1 + Real.exp (-(⟪e₀, x⟫_ℝ + t)) := by
      linarith [Real.exp_pos (-(⟪e₀, x⟫_ℝ + t))]
    dsimp only [v]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      linarith [inv_le_one_of_one_le₀ hge1, Real.abs_sin_le_one t])
  · rw [isBackwardHJSolutionOn_iff_classical isOpen_univ isOpen_univ hv_cd.contDiffOn]
    intro t₀ _ x₀ _
    let z₀ : ℝ := ⟪e₀, x₀⟫_ℝ + t₀
    have hd : deriv (fun t ↦ v t x₀) t₀ = σf' z₀ - Real.cos t₀ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ σf (⟪e₀, x₀⟫_ℝ + t)) (σf' z₀ * 1) t₀ :=
        (hσ_deriv z₀).comp t₀ ((hasDerivAt_id' t₀).const_add ⟪e₀, x₀⟫_ℝ)
      exact (h1.sub (Real.hasDerivAt_sin t₀)).deriv.trans (by ring)
    have hg : gradient (v t₀) x₀ = σf' z₀ • e₀ := by
      have hinner_f : HasFDerivAt (fun x : E ↦ ⟪e₀, x⟫_ℝ + t₀)
          (InnerProductSpace.toDual ℝ E e₀) x₀ :=
        ((innerSL ℝ e₀).hasFDerivAt.add_const t₀).congr_fderiv
          (by ext w; simp [InnerProductSpace.toDual_apply_apply])
      have hcomp := HasDerivAt.comp_hasGradientAt (g := fun x : E ↦ ⟪e₀, x⟫_ℝ + t₀)
        (hσ_deriv z₀) (hasGradientAt_iff_hasFDerivAt.mpr hinner_f)
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        ((hasGradientAt_iff_hasFDerivAt.mp hcomp).sub_const (Real.sin t₀))).gradient
    have hσ'_pos : 0 < σf' z₀ := by dsimp [σf']; positivity
    rw [hd, hg, norm_smul, Real.norm_of_nonneg hσ'_pos.le, he₀, mul_one]; ring

/-- **Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`**: the nonlinear
time-dependent backward Bellman/eikonal Hamiltonian `H t x p = ‖p‖ - cos t` satisfies
`IsCrandallLionsBackwardHamiltonianOn (Ioo 0 1)` and admits an explicit bounded continuous
traveling-wave viscosity solution `v` on `[0, 1] × EuclideanSpace ℝ (Fin 1)` that varies
nontrivially in both space and time. -/
theorem exists_isBackwardHJSolutionOn_norm_sub_cos_fin1 :
    let H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun t _ p ↦ ‖p‖ - Real.cos t
    IsCrandallLionsBackwardHamiltonianOn (Ioo 0 1) H ∧
      ∃ v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
        ContinuousOn (Function.uncurry v) (Icc 0 1 ×ˢ Set.univ) ∧
        (∃ M, ∀ t ∈ Icc 0 1, ∀ x : EuclideanSpace ℝ (Fin 1), |v t x| ≤ M) ∧
        IsBackwardHJSolutionOn H (Ioo 0 1) Set.univ v ∧
        v 0 0 ≠ v 0 (EuclideanSpace.single 0 1) := by
  intro H
  refine ⟨isCrandallLionsBackwardHamiltonianOn_norm_sub_cos (Ioo 0 1), ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨hv_cont, hv_bd, hv_sol⟩ := isBackwardHJSolutionOn_logistic_unit he₀
  let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t x ↦ (1 + Real.exp (-(⟪e₀, x⟫_ℝ + t)))⁻¹ - Real.sin t
  refine ⟨v, hv_cont.continuousOn, ⟨2, fun t _ x ↦ hv_bd t x⟩,
    hv_sol.mono (isOpen_Ioo.prod isOpen_univ) (subset_univ _) Subset.rfl, fun heq ↦ ?_⟩
  have h1 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  dsimp only [v] at heq
  rw [inner_zero_right, h1, add_zero, add_zero, Real.sin_zero, sub_zero, sub_zero, neg_zero,
    Real.exp_zero] at heq
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith [inv_inj.mp heq]

/-- **Sharpness counterexample on `EuclideanSpace ℝ (Fin 1)`**: the terminal inequality
`∀ x, u tf x ≤ w tf x` in `le_of_isBackwardHJSubsolutionOn_supersolutionOn` cannot be dropped —
there exist `H, u, w` satisfying every other hypothesis on `[0, 1] × EuclideanSpace ℝ (Fin 1)`
while `w t x < u t x` throughout `[0, 1] × EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_not_le_of_drop_terminal_fin1 :
    ∃ (H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (u w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      (0 : ℝ) < 1 ∧
      IsCrandallLionsBackwardHamiltonianOn (Ioo 0 1) H ∧
      ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry w) (Icc 0 1 ×ˢ Set.univ) ∧
      (∃ M, ∀ t ∈ Icc 0 1, ∀ x : EuclideanSpace ℝ (Fin 1), |u t x| ≤ M ∧ |w t x| ≤ M) ∧
      IsBackwardHJSubsolutionOn H (Ioo 0 1) Set.univ u ∧
      IsBackwardHJSupersolutionOn H (Ioo 0 1) Set.univ w ∧
      ¬ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1), u t x ≤ w t x) := by
  let H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t _ p ↦ ‖p‖ - Real.cos t
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨hw_cont, hw_bd, hw_sol⟩ := isBackwardHJSolutionOn_logistic_unit he₀
  let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t x ↦ (1 + Real.exp (-(⟪e₀, x⟫_ℝ + t)))⁻¹ - Real.sin t
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ w t x + 1
  have hw_Ioo : IsBackwardHJSolutionOn H (Ioo 0 1) Set.univ w :=
    hw_sol.mono (isOpen_Ioo.prod isOpen_univ) (subset_univ _) Subset.rfl
  have hu_cont : Continuous (Function.uncurry u) := by
    change Continuous (fun q ↦ Function.uncurry w q + 1); exact hw_cont.add continuous_const
  refine ⟨H, u, w, zero_lt_one, isCrandallLionsBackwardHamiltonianOn_norm_sub_cos (Ioo 0 1),
    hu_cont.continuousOn, hw_cont.continuousOn,
    ⟨3, fun t _ x ↦ ⟨(abs_add_le _ _).trans (by norm_num; linarith [hw_bd t x]),
      by linarith [hw_bd t x]⟩⟩,
    hw_Ioo.1.add_const 1, hw_Ioo.2, fun hle ↦ ?_⟩
  have h0 := hle 0 ⟨le_rfl, zero_le_one⟩ 0
  dsimp only [u] at h0; linarith

end Witnesses

end Dynamics
