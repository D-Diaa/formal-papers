/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Differential
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P2.Asymptotics
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Multiplicative Schwartz Space `S(ℝ_{>0})` and Mellin Asymptotic Theorems

This module introduces the multiplicative Schwartz condition
`PaperLib.Analysis.MellinTransform.IsMellinSchwartz` on `(0, ∞)`, establishes its equivalence with
the additive Schwartz space `𝓢(ℝ, ℂ)` under the exponential isomorphism `x ↦ Real.exp x`, proves
Mellin-strip analyticity and rapid vertical decay consequences for
`t ^ σ * ϕ t ∈ S(ℝ_{>0})`, and establishes multiplicative-Schwartz and half-plane (`b = +∞`)
asymptotic expansion and meromorphic continuation theorems.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.Analysis.MellinTransform.IsMellinSchwartz`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_iff`,
  `PaperLib.Analysis.MellinTransform.IsMellinSchwartz.contDiffOn`,
  `PaperLib.Analysis.MellinTransform.IsMellinSchwartz.bound_log_pow_mul_norm`,
  `PaperLib.Analysis.MellinTransform.IsMellinSchwartz.congr_Ioi`,
  `PaperLib.Analysis.MellinTransform.iteratedDeriv_comp_exp_eq_eulerHomogOp`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_iff_exists_schwartzMap`: multiplicative
  Schwartz space on `(0, ∞)` and exact equivalence with `𝓢(ℝ, ℂ)` via `t = Real.exp x`.
- `PaperLib.Analysis.MellinTransform.isMellinSchwartz_zero`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_neg`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_add`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_sub`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_const_smul`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_eulerHomogOp`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_eulerHomogOp_iterate`,
  `PaperLib.Analysis.MellinTransform.IsMellinSchwartz.mellinConvergent_zero`: closure and Mellin
  integrability at abscissa `0`.
- `PaperLib.Analysis.MellinTransform.contDiffOn_ofReal_cpow_const`,
  `PaperLib.Analysis.MellinTransform.contDiffOn_of_cpow_mul_isMellinSchwartz`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_cpow_mul_eulerHomogOp`,
  `PaperLib.Analysis.MellinTransform.isMellinSchwartz_cpow_mul_eulerHomogOp_iterate`,
  `mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz`,
  `PaperLib.Analysis.MellinTransform.analyticOnNhd_mellin_of_cpow_mul_isMellinSchwartz`,
  `PaperLib.Analysis.MellinTransform.analyticOnNhd_mellin_halfPlane_of_cpow_mul_isMellinSchwartz`,
  `PaperLib.Analysis.MellinTransform.exists_bound_norm_pow_mul_mellin_of_cpow_mul_isMellinSchwartz`:
  consequences of `∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t)`.
- `PaperLib.Analysis.MellinTransform.asymptotic_expansion_of_meromorphic_mellin_schwartz`,
  `PaperLib.Analysis.MellinTransform.asymptotic_expansion_of_meromorphic_mellin_schwartz_halfPlane`,
  `PaperLib.Analysis.MellinTransform.meromorphic_continuation_of_asymptotic_expansion_schwartz`,
  `meromorphic_continuation_of_asymptotic_expansion_schwartz_halfPlane`:
  multiplicative-Schwartz asymptotic expansions and meromorphic continuations on finite strips
  and right half-planes.
- `PaperLib.Analysis.MellinTransform.isMellinSchwartz_cpow_mul_exp_neg`: exponential-power
  membership in `S(ℝ_{>0})`.

## References

* P. Flajolet, X. Gourdon, and P. Dumas, "Mellin transforms and asymptotics: Harmonic sums",
  *Theoretical Computer Science* **144** (1995), 3–58, doi:10.1016/0304-3975(95)00002-e.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I* (2003), Springer,
  doi:10.1007/978-3-642-61497-2.
* M. S. Osborne, "On the Schwartz-Bruhat space and the Paley-Wiener theorem for locally compact
  abelian groups", *Journal of Functional Analysis* **19** (1975), 40–49,
  doi:10.1016/0022-1236(75)90005-1.

## Tags

Mellin transform, Schwartz space, Euler operator, asymptotic expansion, meromorphic continuation
-/

public section

noncomputable section

open Filter Asymptotics _root_.MeasureTheory Metric Set Real Complex SchwartzMap
open scoped Topology ContDiff SchwartzMap

namespace PaperLib.Analysis.MellinTransform

/-! ### Multiplicative Schwartz space `S(ℝ_{>0})` and bridge to `𝓢(ℝ, ℂ)` -/

section IsMellinSchwartzDefs

/-- Multiplicative Schwartz condition on `(0, ∞)`: `g : ℝ → ℂ` belongs to `S(ℝ_{>0})` if it is
`C^∞` on `(0, ∞)` and every logarithmic moment `|Real.log t| ^ n * ‖eulerHomogOp^[k] g t‖` is
uniformly bounded on `(0, ∞)`. Under `x ↦ Real.exp x`, this coincides with `g ∘ Real.exp`
belonging to `𝓢(ℝ, ℂ)`. -/
def IsMellinSchwartz (g : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ g (Ioi 0) ∧
    ∀ n k : ℕ, ∃ C ≥ 0, ∀ t ∈ Ioi (0 : ℝ),
      |Real.log t| ^ n * ‖eulerHomogOp^[k] g t‖ ≤ C

/-- Characterization equivalence for `IsMellinSchwartz`. -/
theorem isMellinSchwartz_iff {g : ℝ → ℂ} :
    IsMellinSchwartz g ↔
      ContDiffOn ℝ ∞ g (Ioi 0) ∧
        ∀ n k : ℕ, ∃ C ≥ 0, ∀ t ∈ Ioi (0 : ℝ),
          |Real.log t| ^ n * ‖eulerHomogOp^[k] g t‖ ≤ C :=
  Iff.rfl

/-- Smoothness projection from `IsMellinSchwartz`. -/
theorem IsMellinSchwartz.contDiffOn {g : ℝ → ℂ} (hg : IsMellinSchwartz g) :
    ContDiffOn ℝ ∞ g (Ioi 0) :=
  hg.1

/-- Moment-decay projection from `IsMellinSchwartz`. -/
theorem IsMellinSchwartz.bound_log_pow_mul_norm {g : ℝ → ℂ} (hg : IsMellinSchwartz g)
    (n k : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ Ioi (0 : ℝ), |Real.log t| ^ n * ‖eulerHomogOp^[k] g t‖ ≤ C :=
  hg.2 n k

private lemma contDiffOn_eulerHomogOp_of_contDiffOn {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ContDiffOn ℝ ∞ (eulerHomogOp g) (Ioi 0) := by
  rw [eulerHomogOp_def]
  exact contDiffOn_id.smul (hg.deriv_of_isOpen isOpen_Ioi (by simp))

private lemma contDiffOn_eulerHomogOp_iterate_of_contDiffOn {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0)) (k : ℕ) :
    ContDiffOn ℝ ∞ (eulerHomogOp^[k] g) (Ioi 0) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [eulerHomogOp_iterate_succ]
    exact contDiffOn_eulerHomogOp_of_contDiffOn ih

/-- Under `t = Real.exp x`, the `k`-th ordinary derivative of `x ↦ g (Real.exp x)` equals the
`k`-th Euler homogeneity iterate `(eulerHomogOp^[k] g) (Real.exp x)` whenever `g` is `C^∞` on
`(0, ∞)`. -/
theorem iteratedDeriv_comp_exp_eq_eulerHomogOp {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0)) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ g (Real.exp u)) x =
      (eulerHomogOp^[k] g) (Real.exp x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, eulerHomogOp_iterate_succ]
    have hfun : iteratedDeriv k (fun u : ℝ ↦ g (Real.exp u)) =
        fun u : ℝ ↦ (eulerHomogOp^[k] g) (Real.exp u) := funext ih
    rw [hfun]
    have hdiff_k : DifferentiableOn ℝ (eulerHomogOp^[k] g) (Ioi 0) :=
      (contDiffOn_eulerHomogOp_iterate_of_contDiffOn hg k).differentiableOn (by simp)
    have hdat : DifferentiableAt ℝ (eulerHomogOp^[k] g) (Real.exp x) :=
      (hdiff_k (Real.exp x) (Real.exp_pos x)).differentiableAt
        (isOpen_Ioi.mem_nhds (Real.exp_pos x))
    have hcomp := hdat.hasDerivAt.scomp x (Real.hasDerivAt_exp x)
    rw [show (fun u : ℝ ↦ (eulerHomogOp^[k] g) (Real.exp u)) =
        (eulerHomogOp^[k] g) ∘ Real.exp from rfl, hcomp.deriv, eulerHomogOp_apply]

/-- Equivalence between `IsMellinSchwartz g` on `(0, ∞)` and existence of an additive Schwartz
representative `ψ : 𝓢(ℝ, ℂ)` with `g (Real.exp x) = ψ x` for all `x : ℝ`. -/
theorem isMellinSchwartz_iff_exists_schwartzMap {g : ℝ → ℂ} :
    IsMellinSchwartz g ↔ ∃ ψ : 𝓢(ℝ, ℂ), ∀ x : ℝ, g (Real.exp x) = ψ x := by
  constructor
  · intro hg
    have hsm : ContDiff ℝ ∞ (fun x : ℝ ↦ g (Real.exp x)) := by
      rw [← contDiffOn_univ]
      exact hg.contDiffOn.comp Real.contDiff_exp.contDiffOn fun x _ ↦ Real.exp_pos x
    refine ⟨⟨fun x ↦ g (Real.exp x), hsm, fun n k ↦ ?_⟩, fun _ ↦ rfl⟩
    obtain ⟨C, _, hC⟩ := hg.bound_log_pow_mul_norm n k
    refine ⟨C, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_comp_exp_eq_eulerHomogOp hg.contDiffOn k x]
    simpa [Real.log_exp] using hC (Real.exp x) (Real.exp_pos x)
  · rintro ⟨ψ, hψ⟩
    have heq_Ioi : EqOn g (fun t : ℝ ↦ ψ (Real.log t)) (Ioi 0) := fun t ht ↦ by
      dsimp only
      rw [← hψ (Real.log t), Real.exp_log ht]
    have hlog_smooth : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ψ (Real.log t)) (Ioi 0) :=
      (ψ.smooth ⊤).comp_contDiffOn (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht)
    have hg_smooth : ContDiffOn ℝ ∞ g (Ioi 0) :=
      hlog_smooth.congr heq_Ioi
    refine ⟨hg_smooth, fun n k ↦ ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := ψ.decay n k
    refine ⟨C, hC_pos.le, fun t ht ↦ ?_⟩
    have hcongr := eulerHomogOp_iterate_congr_open k isOpen_Ioi heq_Ioi ht
    have hfun_exp : (fun u : ℝ ↦ ψ (Real.log (Real.exp u))) = ψ := by
      ext u; simp [Real.log_exp]
    have hiter : (eulerHomogOp^[k] (fun u : ℝ ↦ ψ (Real.log u))) t =
        iteratedDeriv k ψ (Real.log t) := by
      have h0 := iteratedDeriv_comp_exp_eq_eulerHomogOp hlog_smooth k (Real.log t)
      rw [Real.exp_log ht, hfun_exp] at h0
      exact h0.symm
    rw [hcongr, hiter, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← Real.norm_eq_abs]
    exact hC (Real.log t)

/-- Congruence on `(0, ∞)` for `IsMellinSchwartz`. -/
theorem IsMellinSchwartz.congr_Ioi {g₁ g₂ : ℝ → ℂ} (h : EqOn g₁ g₂ (Ioi 0))
    (hg₁ : IsMellinSchwartz g₁) :
    IsMellinSchwartz g₂ := by
  obtain ⟨ψ, hψ⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg₁
  refine isMellinSchwartz_iff_exists_schwartzMap.mpr ⟨ψ, fun x ↦ ?_⟩
  rw [← h (Real.exp_pos x), hψ x]

/-- The zero function belongs to `S(ℝ_{>0})`. -/
@[simp]
theorem isMellinSchwartz_zero : IsMellinSchwartz 0 :=
  isMellinSchwartz_iff_exists_schwartzMap.mpr ⟨0, fun _ ↦ rfl⟩

/-- Negation preserves `S(ℝ_{>0})`. -/
@[simp]
theorem isMellinSchwartz_neg {g : ℝ → ℂ} (hg : IsMellinSchwartz g) :
    IsMellinSchwartz (-g) := by
  obtain ⟨ψ, hψ⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg
  exact isMellinSchwartz_iff_exists_schwartzMap.mpr ⟨-ψ, fun x ↦ by simp [hψ x]⟩

/-- Addition preserves `S(ℝ_{>0})`. -/
theorem isMellinSchwartz_add {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IsMellinSchwartz g₁) (hg₂ : IsMellinSchwartz g₂) :
    IsMellinSchwartz (g₁ + g₂) := by
  obtain ⟨ψ₁, hψ₁⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg₁
  obtain ⟨ψ₂, hψ₂⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg₂
  exact isMellinSchwartz_iff_exists_schwartzMap.mpr ⟨ψ₁ + ψ₂, fun x ↦ by simp [hψ₁ x, hψ₂ x]⟩

/-- Subtraction preserves `S(ℝ_{>0})`. -/
theorem isMellinSchwartz_sub {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IsMellinSchwartz g₁) (hg₂ : IsMellinSchwartz g₂) :
    IsMellinSchwartz (g₁ - g₂) := by
  obtain ⟨ψ₁, hψ₁⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg₁
  obtain ⟨ψ₂, hψ₂⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg₂
  exact isMellinSchwartz_iff_exists_schwartzMap.mpr ⟨ψ₁ - ψ₂, fun x ↦ by simp [hψ₁ x, hψ₂ x]⟩

/-- Constant complex scalar multiplication preserves `S(ℝ_{>0})`. -/
theorem isMellinSchwartz_const_smul (c : ℂ) {g : ℝ → ℂ} (hg : IsMellinSchwartz g) :
    IsMellinSchwartz (fun t ↦ c * g t) := by
  obtain ⟨ψ, hψ⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg
  exact isMellinSchwartz_iff_exists_schwartzMap.mpr
    ⟨c • ψ, fun x ↦ by simp [hψ x, smul_eq_mul]⟩

/-- Euler's homogeneity operator `eulerHomogOp` preserves `S(ℝ_{>0})`. -/
theorem isMellinSchwartz_eulerHomogOp {g : ℝ → ℂ} (hg : IsMellinSchwartz g) :
    IsMellinSchwartz (eulerHomogOp g) := by
  obtain ⟨ψ, hψ⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg
  refine isMellinSchwartz_iff_exists_schwartzMap.mpr ⟨SchwartzMap.derivCLM ℂ ℂ ψ, fun x ↦ ?_⟩
  have h1 := (iteratedDeriv_comp_exp_eq_eulerHomogOp hg.contDiffOn 1 x).symm
  rw [eulerHomogOp_iterate_one, iteratedDeriv_one] at h1
  rw [h1, SchwartzMap.derivCLM_apply]
  congr 1
  ext u
  exact hψ u

/-- Iterates `eulerHomogOp^[k]` preserve `S(ℝ_{>0})` for every `k : ℕ`. -/
theorem isMellinSchwartz_eulerHomogOp_iterate {g : ℝ → ℂ} (hg : IsMellinSchwartz g) (k : ℕ) :
    IsMellinSchwartz (eulerHomogOp^[k] g) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [eulerHomogOp_iterate_succ]
    exact isMellinSchwartz_eulerHomogOp ih

/-- Any `g ∈ S(ℝ_{>0})` is Mellin convergent at abscissa `0` (i.e. integrable on `(0, ∞)` with
respect to `dt / t`). -/
theorem IsMellinSchwartz.mellinConvergent_zero {g : ℝ → ℂ} (hg : IsMellinSchwartz g) :
    MellinConvergent g 0 := by
  obtain ⟨ψ, hψ⟩ := isMellinSchwartz_iff_exists_schwartzMap.mp hg
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl,
    mellinConvergent_ofReal_iff_integrable_mellinLogPullback]
  refine (ψ.integrable (μ := volume)).comp_neg.congr (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mellinLogPullback_apply, neg_zero, zero_mul, Real.exp_zero, one_smul, hψ (-u)]

end IsMellinSchwartzDefs

/-! ### Consequences of `t ^ σ * ϕ ∈ S(ℝ_{>0})` across vertical strips -/

section StripSchwartz

/-- `t ↦ (t : ℂ) ^ (r : ℂ)` is `C^∞` on `(0, ∞)`. -/
lemma contDiffOn_ofReal_cpow_const (r : ℝ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ (r : ℂ)) (Ioi 0) := by
  have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (r : ℂ))
      (fun t : ℝ ↦ ((Real.exp (Real.log t * r) : ℝ) : ℂ)) (Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [← Complex.ofReal_cpow ht.le, Real.rpow_def_of_pos ht r]
  refine ContDiffOn.congr (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (((Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht).mul contDiffOn_const).exp)) heq

/-- If `a < b` and `t ^ σ * ϕ ∈ S(ℝ_{>0})` for every `σ ∈ (a, b)`, then `ϕ` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_of_cpow_mul_isMellinSchwartz {a b : ℝ} (hab : a < b) {ϕ : ℝ → ℂ}
    (hϕ : ∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t)) :
    ContDiffOn ℝ ∞ ϕ (Ioi 0) := by
  obtain ⟨σ, hσ⟩ := exists_between hab
  have hsm : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t) (Ioi 0) :=
    (hϕ σ hσ).contDiffOn
  have heq : EqOn ϕ (fun t : ℝ ↦ (t : ℂ) ^ (-(σ : ℂ)) * ((t : ℂ) ^ (σ : ℂ) * ϕ t)) (Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [← mul_assoc, ← Complex.cpow_add _ _ ht0, neg_add_cancel, Complex.cpow_zero, one_mul]
  have hneg_pow : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ (-(σ : ℂ))) (Ioi 0) := by
    simpa [Complex.ofReal_neg] using contDiffOn_ofReal_cpow_const (-σ)
  exact (hneg_pow.mul hsm).congr heq

/-- For `σ ∈ (a, b)`, `t ^ σ * eulerHomogOp ϕ` also belongs to `S(ℝ_{>0})`. -/
theorem isMellinSchwartz_cpow_mul_eulerHomogOp {a b : ℝ} {ϕ : ℝ → ℂ}
    (hϕ : ∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t))
    {σ : ℝ} (hσ : σ ∈ Ioo a b) :
    IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * eulerHomogOp ϕ t) := by
  have hsm_ϕ : ContDiffOn ℝ ∞ ϕ (Ioi 0) :=
    contDiffOn_of_cpow_mul_isMellinSchwartz (hσ.1.trans hσ.2) hϕ
  have hdiff_ϕ : DifferentiableOn ℝ ϕ (Ioi 0) := hsm_ϕ.differentiableOn (by simp)
  have heq : EqOn
      (fun t : ℝ ↦ eulerHomogOp (fun u : ℝ ↦ (u : ℂ) ^ (σ : ℂ) * ϕ u) t -
        (σ : ℂ) * ((t : ℂ) ^ (σ : ℂ) * ϕ t))
      (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * eulerHomogOp ϕ t) (Ioi 0) := fun t ht ↦ by
    dsimp only
    have hp_diff : DifferentiableAt ℝ (fun u : ℝ ↦ (u : ℂ) ^ (σ : ℂ)) t :=
      ((contDiffOn_ofReal_cpow_const σ).differentiableOn (by simp) t ht).differentiableAt
        (isOpen_Ioi.mem_nhds ht)
    have hϕ_at : DifferentiableAt ℝ ϕ t :=
      (hdiff_ϕ t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)
    rw [eulerHomogOp_mul hp_diff hϕ_at, eulerHomogOp_cpow ht (σ : ℂ)]
    ring
  exact (isMellinSchwartz_sub (isMellinSchwartz_eulerHomogOp (hϕ σ hσ))
    (isMellinSchwartz_const_smul (σ : ℂ) (hϕ σ hσ))).congr_Ioi heq

/-- For every `k : ℕ` and `σ ∈ (a, b)`, `t ^ σ * eulerHomogOp^[k] ϕ` belongs to `S(ℝ_{>0})`. -/
theorem isMellinSchwartz_cpow_mul_eulerHomogOp_iterate {a b : ℝ} {ϕ : ℝ → ℂ}
    (hϕ : ∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t))
    (k : ℕ) {σ : ℝ} (hσ : σ ∈ Ioo a b) :
    IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * eulerHomogOp^[k] ϕ t) := by
  induction k generalizing ϕ with
  | zero => simpa using hϕ σ hσ
  | succ k ih =>
    have h1 : ∀ τ ∈ Ioo a b,
        IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (τ : ℂ) * eulerHomogOp ϕ t) := fun τ hτ ↦
      isMellinSchwartz_cpow_mul_eulerHomogOp hϕ hτ
    simpa only [eulerHomogOp_iterate_succ'] using ih h1

/-- For every `k : ℕ` and `σ ∈ (a, b)`, `eulerHomogOp^[k] ϕ` is Mellin convergent at `σ`. -/
theorem mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz {a b : ℝ}
    {ϕ : ℝ → ℂ} (hϕ : ∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t))
    (k : ℕ) {σ : ℝ} (hσ : σ ∈ Ioo a b) :
    MellinConvergent (eulerHomogOp^[k] ϕ) σ := by
  have h0 := (isMellinSchwartz_cpow_mul_eulerHomogOp_iterate hϕ k hσ).mellinConvergent_zero
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl,
    mellinConvergent_ofReal_iff_integrable_mellinLogPullback] at h0
  rw [mellinConvergent_ofReal_iff_integrable_mellinLogPullback]
  refine h0.congr (.of_forall fun u ↦ ?_)
  rw [mellinLogPullback_apply, mellinLogPullback_apply, neg_zero, zero_mul, Real.exp_zero,
    one_smul, Complex.real_smul, ← Complex.ofReal_cpow (Real.exp_pos _).le,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, show -u * σ = -σ * u by ring]

private lemma isBigO_rpow_of_cpow_mul_isMellinSchwartz {σ : ℝ} {ϕ : ℝ → ℂ}
    (hσ : IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t)) :
    ∃ C ≥ 0, ∀ t ∈ Ioi (0 : ℝ), ‖ϕ t‖ ≤ C * t ^ (-σ) := by
  obtain ⟨C, hC_nn, hC⟩ := hσ.bound_log_pow_mul_norm 0 0
  refine ⟨C, hC_nn, fun t ht ↦ ?_⟩
  have ht0 := hC t ht
  simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.ofReal_re] at ht0
  have hpos : 0 < t ^ σ := Real.rpow_pos_of_pos ht σ
  calc ‖ϕ t‖ = (t ^ σ)⁻¹ * (t ^ σ * ‖ϕ t‖) := by field_simp [hpos.ne']
    _ ≤ (t ^ σ)⁻¹ * C := mul_le_mul_of_nonneg_left ht0 (inv_nonneg.mpr hpos.le)
    _ = C * t ^ (-σ) := by rw [Real.rpow_neg ht.le, mul_comm]

/-- If `t ^ σ * ϕ ∈ S(ℝ_{>0})` for every `σ ∈ (a, b)`, then `mellin ϕ` is analytic on the open
vertical strip `verticalStrip a b`. -/
theorem analyticOnNhd_mellin_of_cpow_mul_isMellinSchwartz {a b : ℝ} {ϕ : ℝ → ℂ}
    (hϕ : ∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t)) :
    AnalyticOnNhd ℂ (mellin ϕ) (Complex.HadamardThreeLines.verticalStrip a b) := by
  intro s hs
  obtain ⟨c, hac, hcs⟩ := exists_between hs.1
  obtain ⟨d, hsd, hdb⟩ := exists_between hs.2
  have hc_mem : c ∈ Ioo a b := ⟨hac, hcs.trans hs.2⟩
  have hd_mem : d ∈ Ioo a b := ⟨hs.1.trans hsd, hdb⟩
  have hsm := contDiffOn_of_cpow_mul_isMellinSchwartz (hcs.trans hsd)
    (fun σ hσ ↦ hϕ σ ⟨hac.trans hσ.1, hσ.2.trans hdb⟩)
  have hloc : LocallyIntegrableOn ϕ (Ioi 0) :=
    hsm.continuousOn.locallyIntegrableOn measurableSet_Ioi
  obtain ⟨Cd, _, hCd⟩ := isBigO_rpow_of_cpow_mul_isMellinSchwartz (hϕ d hd_mem)
  obtain ⟨Cc, _, hCc⟩ := isBigO_rpow_of_cpow_mul_isMellinSchwartz (hϕ c hc_mem)
  have htop : ϕ =O[atTop] (· ^ (-d)) := IsBigO.of_bound Cd <|
    (eventually_gt_atTop 0).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      exact hCd t ht
  have hbot : ϕ =O[𝓝[>] 0] (· ^ (-c)) := IsBigO.of_bound Cc <|
    Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
      exact hCc t ht
  exact analyticOnNhd_mellin_verticalStrip hloc htop hbot s ⟨hcs, hsd⟩

/-- Half-plane (`b = +∞`) version of `analyticOnNhd_mellin_of_cpow_mul_isMellinSchwartz`. -/
theorem analyticOnNhd_mellin_halfPlane_of_cpow_mul_isMellinSchwartz {a : ℝ} {ϕ : ℝ → ℂ}
    (hϕ : ∀ σ : ℝ, a < σ → IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t)) :
    AnalyticOnNhd ℂ (mellin ϕ) {s : ℂ | a < s.re} := by
  intro s hs
  have hAn := analyticOnNhd_mellin_of_cpow_mul_isMellinSchwartz (a := a) (b := s.re + 1)
    fun σ hσ ↦ hϕ σ hσ.1
  exact hAn s ⟨hs, lt_add_one s.re⟩

/-- Rapid vertical polynomial decay on closed sub-strips: if `t ^ σ * ϕ ∈ S(ℝ_{>0})` for every
`σ ∈ (a, b)`, then for every `k : ℕ` and every closed sub-strip `c ≤ Re s ≤ d` (`a < c ≤ d < b`),
`‖s‖ ^ k * ‖mellin ϕ s‖` is uniformly bounded on `verticalClosedStrip c d`. -/
theorem exists_bound_norm_pow_mul_mellin_of_cpow_mul_isMellinSchwartz {a b : ℝ} {ϕ : ℝ → ℂ}
    (hϕ : ∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t))
    (k : ℕ) {c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c d,
      ‖s‖ ^ k * ‖mellin ϕ s‖ ≤ C := by
  have hsm_ϕ : ContDiffOn ℝ ∞ ϕ (Ioi 0) :=
    contDiffOn_of_cpow_mul_isMellinSchwartz ((hac.trans_le hcd).trans hdb) hϕ
  have hdiff : ∀ j < k, DifferentiableOn ℝ (eulerHomogOp^[j] ϕ) (Ioi 0) := fun j _ ↦
    (contDiffOn_eulerHomogOp_iterate_of_contDiffOn hsm_ϕ j).differentiableOn (by simp)
  have hc_mem : c ∈ Ioo a b := ⟨hac, hcd.trans_lt hdb⟩
  have hd_mem : d ∈ Ioo a b := ⟨hac.trans_le hcd, hdb⟩
  have hconv_c := mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz hϕ k hc_mem
  have hconv_d := mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz hϕ k hd_mem
  let M : ℝ := max (mellinL1Norm (eulerHomogOp^[k] ϕ) c) (mellinL1Norm (eulerHomogOp^[k] ϕ) d)
  have hM_nn : 0 ≤ M := (mellinL1Norm_nonneg _ c).trans (le_max_left _ _)
  refine ⟨M, hM_nn, fun s hs ↦ ?_⟩
  rw [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_ofPred_eq] at hs
  have hs_mem : s.re ∈ Ioo a b := ⟨hac.trans_le hs.1, hs.2.trans_lt hdb⟩
  have hconv_s : ∀ j ≤ k, MellinConvergent (eulerHomogOp^[j] ϕ) s.re := fun j _ ↦
    mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz hϕ j hs_mem
  have hdec := norm_pow_mul_norm_mellin_vertical_le hdiff hconv_s s.im
  have hs_eq : (s.re : ℂ) + (s.im : ℂ) * Complex.I = s := Complex.re_add_im s
  rw [hs_eq] at hdec
  refine hdec.trans ?_
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · rw [show s.re = c by linarith [hs.1, hs.2]]
    exact le_max_left _ _
  · set θ : ℝ := (s.re - c) / (d - c)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hlt).le
    have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hs.2])
    have hcomb : (1 - θ) * c + θ * d = s.re := by
      dsimp only [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hlog := mellinL1Norm_le_rpow_mul_rpow (f := eulerHomogOp^[k] ϕ)
      hconv_c hconv_d hθ0 hθ1
    rw [hcomb] at hlog
    refine hlog.trans ?_
    calc mellinL1Norm (eulerHomogOp^[k] ϕ) c ^ (1 - θ) *
          mellinL1Norm (eulerHomogOp^[k] ϕ) d ^ θ
        ≤ M ^ (1 - θ) * M ^ θ := mul_le_mul
          (Real.rpow_le_rpow (mellinL1Norm_nonneg _ c) (le_max_left _ _) (sub_nonneg.mpr hθ1))
          (Real.rpow_le_rpow (mellinL1Norm_nonneg _ d) (le_max_right _ _) hθ0)
          (Real.rpow_nonneg (mellinL1Norm_nonneg _ d) _) (Real.rpow_nonneg hM_nn _)
      _ = M := by
        rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
        · rw [← hM0]
          rcases eq_or_lt_of_le hθ0 with h0 | h0
          · rw [← h0, sub_zero, Real.rpow_zero, Real.rpow_one, mul_one]
          · rw [Real.zero_rpow h0.ne', mul_zero]
        · rw [← Real.rpow_add hMpos, sub_add_cancel, Real.rpow_one]

end StripSchwartz

/-! ### Multiplicative-Schwartz asymptotic expansion and meromorphic continuation -/

section AsymptoticExpansion

/-- Multiplicative-Schwartz formulation of asymptotic expansion from meromorphic continuation:
for `a < b` and `ϕ` with `t ^ σ * ϕ ∈ S(ℝ_{>0})` for all `σ ∈ (a, b)`, if `mellin ϕ` admits
a meromorphic continuation `f` to `verticalStrip A b` with poles at `-α` (`α ∈ S`) of exact orders
`m α ≥ 1` and no poles in `verticalStrip A (A + ε]`, and `‖s‖ ^ β * ‖f s‖` (`β > 1`) is bounded
on `verticalClosedStrip (A + ε / 2) B` for `|s.im| ≥ T₀` at some `B ∈ (a, b)` with `A + ε < B`,
then `ϕ t - ∑ α ∈ S, ∑ k ∈ Icc 1 (m α), c α k * t ^ α * (log t) ^ (k - 1) = O(t ^ (-(A + ε)))`
as `t → 0⁺` with `c α (m α) ≠ 0`. -/
theorem asymptotic_expansion_of_meromorphic_mellin_schwartz
    {A b a B ε : ℝ} {S : Finset ℂ} {m : ℂ → ℕ} {ϕ : ℝ → ℂ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hεB : A + ε < B) (hB : B ∈ Ioo a b)
    (hϕ : ∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t))
    (hS_ord : ∀ α ∈ S, 1 ≤ m α)
    (hS_re : ∀ α ∈ S, A < (-α).re ∧ (-α).re ≤ a)
    (hmero : MeromorphicOn f (Complex.HadamardThreeLines.verticalStrip A b))
    (hdiff : DifferentiableOn ℂ f
      (Complex.HadamardThreeLines.verticalStrip A b \ (S.image (-·) : Set ℂ)))
    (hord : ∀ α ∈ S, meromorphicOrderAt f (-α) = -(m α : ℤ))
    (hno_pole : ∀ s : ℂ, A < s.re → s.re ≤ A + ε → 0 ≤ meromorphicOrderAt f s)
    (heq : ∀ s ∈ Complex.HadamardThreeLines.verticalStrip a b, mellin ϕ s = f s)
    (hdecay : ∃ β : ℝ, 1 < β ∧ ∃ T₀ ≥ 0, ∃ C ≥ 0,
      ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip (A + ε / 2) B,
        T₀ ≤ |s.im| → ‖s‖ ^ β * ‖f s‖ ≤ C) :
    ∃ c : ℂ → ℕ → ℂ,
      (∀ α ∈ S, c α (m α) ≠ 0) ∧
      (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
        =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(A + ε))) := by
  have hS_re' : ∀ α ∈ S, A + ε < (-α).re ∧ (-α).re ≤ a := by
    intro α hα
    refine ⟨?_, (hS_re α hα).2⟩
    by_contra hle
    push Not at hle
    have hnp := hno_pole (-α) (hS_re α hα).1 hle
    rw [hord α hα] at hnp
    have hlt : ((-(m α : ℤ) : ℤ) : WithTop ℤ) < 0 :=
      WithTop.coe_lt_coe.mpr (by have := hS_ord α hα; omega)
    exact absurd hnp (not_le_of_gt hlt)
  have hϕ_cont : ContinuousOn ϕ (Ioi 0) :=
    (contDiffOn_of_cpow_mul_isMellinSchwartz (hB.1.trans hB.2) hϕ).continuousOn
  have hϕ_conv : MellinConvergent ϕ B :=
    mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz hϕ 0 hB
  have heq_line : ∀ y : ℝ, mellin ϕ ((B : ℂ) + (y : ℂ) * Complex.I) =
      f ((B : ℂ) + (y : ℂ) * Complex.I) := fun y ↦
    heq _ (by
      rw [Complex.HadamardThreeLines.verticalStrip, Set.mem_ofPred_eq]
      simpa using hB)
  obtain ⟨β, hβ, T₀, hT₀, C, hC, hdec⟩ := hdecay
  refine asymptotic_expansion_of_meromorphic_mellin hε hεB hB hS_ord hS_re' hϕ_cont hϕ_conv
    hmero hdiff hord heq_line ⟨β, hβ, T₀, hT₀, C, hC, fun s hs hT ↦ hdec s ?_ hT⟩
  rw [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_ofPred_eq] at hs ⊢
  exact ⟨by linarith [hs.1], hs.2⟩

/-- Half-plane (`b = +∞`) version of `asymptotic_expansion_of_meromorphic_mellin_schwartz`. -/
theorem asymptotic_expansion_of_meromorphic_mellin_schwartz_halfPlane
    {A a B ε : ℝ} {S : Finset ℂ} {m : ℂ → ℕ} {ϕ : ℝ → ℂ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hεB : A + ε < B) (haB : a < B)
    (hϕ : ∀ σ : ℝ, a < σ → IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t))
    (hS_ord : ∀ α ∈ S, 1 ≤ m α)
    (hS_re : ∀ α ∈ S, A < (-α).re ∧ (-α).re ≤ a)
    (hmero : MeromorphicOn f {s : ℂ | A < s.re})
    (hdiff : DifferentiableOn ℂ f ({s : ℂ | A < s.re} \ (S.image (-·) : Set ℂ)))
    (hord : ∀ α ∈ S, meromorphicOrderAt f (-α) = -(m α : ℤ))
    (hno_pole : ∀ s : ℂ, A < s.re → s.re ≤ A + ε → 0 ≤ meromorphicOrderAt f s)
    (heq : ∀ s : ℂ, a < s.re → mellin ϕ s = f s)
    (hdecay : ∃ β : ℝ, 1 < β ∧ ∃ T₀ ≥ 0, ∃ C ≥ 0,
      ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip (A + ε / 2) B,
        T₀ ≤ |s.im| → ‖s‖ ^ β * ‖f s‖ ≤ C) :
    ∃ c : ℂ → ℕ → ℂ,
      (∀ α ∈ S, c α (m α) ≠ 0) ∧
      (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
        =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(A + ε))) := by
  have hsub_A : Complex.HadamardThreeLines.verticalStrip A (B + 1) ⊆ {s : ℂ | A < s.re} :=
    fun _ hs ↦ hs.1
  exact asymptotic_expansion_of_meromorphic_mellin_schwartz (b := B + 1)
    hε hεB ⟨haB, lt_add_one B⟩ (fun σ hσ ↦ hϕ σ hσ.1) hS_ord hS_re
    (fun s hs ↦ hmero s (hsub_A hs)) (hdiff.mono (sdiff_subset_sdiff_left hsub_A)) hord hno_pole
    (fun s hs ↦ heq s hs.1) hdecay

/-- Multiplicative-Schwartz formulation of meromorphic continuation from an asymptotic expansion as
`t → 0⁺` on a finite strip `verticalStrip A b`. -/
theorem meromorphic_continuation_of_asymptotic_expansion_schwartz
    {A a b : ℝ} (hAa : A ≤ a) (hab : a < b)
    {S : Finset ℂ} {m : ℂ → ℕ} {c : ℂ → ℕ → ℂ}
    (hS_re : ∀ α ∈ S, A < (-α).re ∧ (-α).re ≤ a)
    (hS_ord : ∀ α ∈ S, 1 ≤ m α)
    (hc_ne : ∀ α ∈ S, c α (m α) ≠ 0)
    {ϕ : ℝ → ℂ}
    (hϕ : ∀ σ ∈ Ioo a b, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t))
    (hrem : (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-A))) :
    let F := mellinAsymptoticContinuation ϕ S m c
    MeromorphicOn F (Complex.HadamardThreeLines.verticalStrip A b) ∧
    DifferentiableOn ℂ F
      (Complex.HadamardThreeLines.verticalStrip A b \ (S.image (-·) : Set ℂ)) ∧
    (∀ α ∈ S, meromorphicOrderAt F (-α) = -(m α : ℤ)) ∧
    (∀ s ∈ Complex.HadamardThreeLines.verticalStrip a b, HasMellin ϕ s (F s)) :=
  meromorphic_continuation_of_asymptotic_expansion hAa hab hS_re hS_ord hc_ne
    ((contDiffOn_of_cpow_mul_isMellinSchwartz hab hϕ).continuousOn.locallyIntegrableOn
      measurableSet_Ioi)
    (fun _ hσ ↦ mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz hϕ 0 hσ) hrem

/-- Half-plane (`b = +∞`) version of `meromorphic_continuation_of_asymptotic_expansion_schwartz`. -/
theorem meromorphic_continuation_of_asymptotic_expansion_schwartz_halfPlane
    {A a : ℝ} (hAa : A ≤ a)
    {S : Finset ℂ} {m : ℂ → ℕ} {c : ℂ → ℕ → ℂ}
    (hS_re : ∀ α ∈ S, A < (-α).re ∧ (-α).re ≤ a)
    (hS_ord : ∀ α ∈ S, 1 ≤ m α)
    (hc_ne : ∀ α ∈ S, c α (m α) ≠ 0)
    {ϕ : ℝ → ℂ}
    (hϕ : ∀ σ : ℝ, a < σ → IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * ϕ t))
    (hrem : (fun t : ℝ ↦ ϕ t - ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 (m α),
        c α k * (t : ℂ) ^ α * (Real.log t : ℂ) ^ (k - 1))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-A))) :
    let F := mellinAsymptoticContinuation ϕ S m c
    MeromorphicOn F {s : ℂ | A < s.re} ∧
    DifferentiableOn ℂ F ({s : ℂ | A < s.re} \ (S.image (-·) : Set ℂ)) ∧
    (∀ α ∈ S, meromorphicOrderAt F (-α) = -(m α : ℤ)) ∧
    (∀ s : ℂ, a < s.re → HasMellin ϕ s (F s)) :=
  meromorphic_continuation_of_asymptotic_expansion_halfPlane hAa hS_re hS_ord hc_ne
    ((contDiffOn_of_cpow_mul_isMellinSchwartz (lt_add_one a)
      fun σ hσ ↦ hϕ σ hσ.1).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (fun σ hσ ↦ mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz (a := a)
      (b := σ + 1) (fun τ hτ ↦ hϕ τ hτ.1) 0 ⟨hσ, lt_add_one σ⟩) hrem

end AsymptoticExpansion

/-! ### Exponential-power Schwartz membership and sanity examples -/

section Examples

private lemma contDiffOn_cpow_mul_exp_neg (a : ℝ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ (a : ℂ) * (Real.exp (-t) : ℂ)) (Ioi 0) :=
  (contDiffOn_ofReal_cpow_const a).mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)).contDiffOn

private lemma eulerHomogOp_cpow_mul_exp_neg_eq_on_Ioi (a : ℝ) :
    EqOn (eulerHomogOp (fun u : ℝ ↦ (u : ℂ) ^ (a : ℂ) * (Real.exp (-u) : ℂ)))
      (fun t : ℝ ↦ (a : ℂ) * ((t : ℂ) ^ (a : ℂ) * (Real.exp (-t) : ℂ)) -
        (t : ℂ) ^ ((a + 1 : ℝ) : ℂ) * (Real.exp (-t) : ℂ)) (Ioi 0) := by
  intro t ht
  have hp_diff : DifferentiableAt ℝ (fun u : ℝ ↦ (u : ℂ) ^ (a : ℂ)) t :=
    ((contDiffOn_ofReal_cpow_const a).differentiableOn (by simp) t ht).differentiableAt
      (isOpen_Ioi.mem_nhds ht)
  have he_diff : DifferentiableAt ℝ (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) t :=
    (Complex.ofRealCLM.differentiable.comp (Real.differentiable_exp.comp differentiable_neg))
      |>.differentiableAt
  rw [eulerHomogOp_mul hp_diff he_diff, eulerHomogOp_cpow ht (a : ℂ), eulerHomogOp_exp_neg]
  have hp1 : (t : ℂ) ^ ((a + 1 : ℝ) : ℂ) = (t : ℂ) ^ (a : ℂ) * (t : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]
  dsimp only
  rw [hp1]
  ring

private lemma eulerHomogOp_iterate_sub_const_smul_on_Ioi {g₁ g₂ : ℝ → ℂ} (c : ℂ)
    (hg₁ : ContDiffOn ℝ ∞ g₁ (Ioi 0)) (hg₂ : ContDiffOn ℝ ∞ g₂ (Ioi 0)) (k : ℕ) :
    EqOn (eulerHomogOp^[k] (fun t : ℝ ↦ c * g₁ t - g₂ t))
      (fun t : ℝ ↦ c * eulerHomogOp^[k] g₁ t - eulerHomogOp^[k] g₂ t) (Ioi 0) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro t ht
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_iterate_succ, eulerHomogOp_iterate_succ,
      eulerHomogOp_congr_open isOpen_Ioi ih ht]
    have h1 : DifferentiableAt ℝ (eulerHomogOp^[k] g₁) t :=
      ((contDiffOn_eulerHomogOp_iterate_of_contDiffOn hg₁ k).differentiableOn (by simp) t ht)
        |>.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have h2 : DifferentiableAt ℝ (eulerHomogOp^[k] g₂) t :=
      ((contDiffOn_eulerHomogOp_iterate_of_contDiffOn hg₂ k).differentiableOn (by simp) t ht)
        |>.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hsub := eulerHomogOp_sub (h1.const_smul c) h2
    change eulerHomogOp (c • eulerHomogOp^[k] g₁ - eulerHomogOp^[k] g₂) t = _
    rw [hsub, eulerHomogOp_const_smul]
    rfl

private lemma bound_log_pow_mul_rpow_exp_neg {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ Ioi (0 : ℝ),
      |Real.log t| ^ n * ‖(t : ℂ) ^ (a : ℂ) * (Real.exp (-t) : ℂ)‖ ≤ C := by
  let C₁ : ℝ := (2 * ((n : ℝ) + 1) / a) ^ n
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let m : ℕ := n + ⌈a⌉₊
  let C₂ : ℝ := (m.factorial : ℝ)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun t ht ↦ ?_⟩
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.ofReal_re,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.le ht1)
    rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
    let δ : ℝ := a / (2 * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hlog_le : -Real.log t ≤ δ⁻¹ * t ^ (-δ) := by
      have hu : 0 < t ^ (-δ) := Real.rpow_pos_of_pos ht (-δ)
      have h1 := (Real.log_le_sub_one_of_pos hu).trans (sub_le_self _ zero_le_one)
      rw [Real.log_rpow ht (-δ)] at h1
      have h1' : δ * (-Real.log t) ≤ t ^ (-δ) := by linarith
      calc -Real.log t = δ⁻¹ * (δ * (-Real.log t)) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * t ^ (-δ) := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hδ.le)
    have hpow_le : (-Real.log t) ^ n ≤ C₁ * t ^ (-(n : ℝ) * δ) := by
      have h1 := pow_le_pow_left₀ hlog_nn hlog_le n
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-δ)) n, ← Real.rpow_mul ht.le,
        show (δ⁻¹) ^ n = C₁ by simp [C₁, δ, inv_div]] at h1
      simpa [neg_mul, mul_comm] using h1
    have hexp_rem : t ^ (a - (n : ℝ) * δ) ≤ 1 := by
      have hexp_nn : 0 ≤ a - (n : ℝ) * δ := by
        have hn_lt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one _
        have hhalf : (n : ℝ) * δ ≤ a / 2 := by
          dsimp only [δ]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      exact Real.rpow_le_one ht.le ht1 hexp_nn
    calc (-Real.log t) ^ n * (t ^ a * Real.exp (-t))
        ≤ (C₁ * t ^ (-(n : ℝ) * δ)) * (t ^ a * 1) :=
          mul_le_mul hpow_le (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr ht.le)) (Real.rpow_nonneg ht.le _))
            (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
            (mul_nonneg hC₁ (Real.rpow_nonneg ht.le _))
      _ = C₁ * (t ^ (-(n : ℝ) * δ) * t ^ a) := by ring
      _ = C₁ * t ^ (a - (n : ℝ) * δ) := by
          rw [← Real.rpow_add ht]; congr 2; ring
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hexp_rem hC₁
      _ = C₁ := mul_one C₁
      _ ≤ max C₁ C₂ := le_max_left _ _
  · have hlog_le : Real.log t ≤ t :=
      (Real.log_le_sub_one_of_pos ht).trans (sub_le_self _ zero_le_one)
    rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
    have ha_le : t ^ a ≤ t ^ (⌈a⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil a)
    have hfact : t ^ m * Real.exp (-t) ≤ C₂ := by
      have h1 := Real.pow_div_factorial_le_exp t (by positivity) m
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial), mul_comm] at h1
      calc t ^ m * Real.exp (-t)
          ≤ ((m.factorial : ℝ) * Real.exp t) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = C₂ * (Real.exp t * Real.exp (-t)) := by ring
        _ = C₂ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc Real.log t ^ n * (t ^ a * Real.exp (-t))
        ≤ t ^ n * (t ^ (⌈a⌉₊ : ℝ) * Real.exp (-t)) :=
          mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg ht1.le) hlog_le n)
            (mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = t ^ m * Real.exp (-t) := by
          rw [Real.rpow_natCast, ← mul_assoc, ← pow_add]
      _ ≤ C₂ := hfact
      _ ≤ max C₁ C₂ := le_max_right _ _

private lemma bound_log_pow_mul_eulerHomogOp_iterate_cpow_exp_neg (k : ℕ) :
    ∀ a : ℝ, 0 < a → ∀ n : ℕ, ∃ C ≥ 0, ∀ t ∈ Ioi (0 : ℝ),
      |Real.log t| ^ n *
        ‖eulerHomogOp^[k] (fun u : ℝ ↦ (u : ℂ) ^ (a : ℂ) * (Real.exp (-u) : ℂ)) t‖ ≤ C := by
  induction k with
  | zero =>
    intro a ha n
    simpa using bound_log_pow_mul_rpow_exp_neg ha n
  | succ k ih =>
    intro a ha n
    obtain ⟨C₁, hC₁, hbd₁⟩ := ih a ha n
    obtain ⟨C₂, hC₂, hbd₂⟩ := ih (a + 1) (by linarith) n
    refine ⟨|a| * C₁ + C₂, by positivity, fun t ht ↦ ?_⟩
    rw [eulerHomogOp_iterate_succ']
    have heq1 := eulerHomogOp_iterate_congr_open k isOpen_Ioi
      (eulerHomogOp_cpow_mul_exp_neg_eq_on_Ioi a) ht
    have heq2 := eulerHomogOp_iterate_sub_const_smul_on_Ioi (a : ℂ)
      (contDiffOn_cpow_mul_exp_neg a) (contDiffOn_cpow_mul_exp_neg (a + 1)) k ht
    rw [heq1, heq2]
    have htri :
        ‖(a : ℂ) * eulerHomogOp^[k] (fun u ↦ (u : ℂ) ^ (a : ℂ) * (Real.exp (-u) : ℂ)) t -
          eulerHomogOp^[k] (fun u ↦ (u : ℂ) ^ ((a + 1 : ℝ) : ℂ) * (Real.exp (-u) : ℂ)) t‖ ≤
          |a| * ‖eulerHomogOp^[k] (fun u ↦ (u : ℂ) ^ (a : ℂ) * (Real.exp (-u) : ℂ)) t‖ +
            ‖eulerHomogOp^[k] (fun u ↦ (u : ℂ) ^ ((a + 1 : ℝ) : ℂ) * (Real.exp (-u) : ℂ)) t‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.log t| ^ n * _
        ≤ |Real.log t| ^ n *
            (|a| * ‖eulerHomogOp^[k] (fun u ↦ (u : ℂ) ^ (a : ℂ) * (Real.exp (-u) : ℂ)) t‖ +
              ‖eulerHomogOp^[k] (fun u ↦
                (u : ℂ) ^ ((a + 1 : ℝ) : ℂ) * (Real.exp (-u) : ℂ)) t‖) :=
          mul_le_mul_of_nonneg_left htri (pow_nonneg (abs_nonneg _) _)
      _ = |a| * (|Real.log t| ^ n *
            ‖eulerHomogOp^[k] (fun u ↦ (u : ℂ) ^ (a : ℂ) * (Real.exp (-u) : ℂ)) t‖) +
            |Real.log t| ^ n *
              ‖eulerHomogOp^[k] (fun u ↦
                (u : ℂ) ^ ((a + 1 : ℝ) : ℂ) * (Real.exp (-u) : ℂ)) t‖ := by
          ring
      _ ≤ |a| * C₁ + C₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (hbd₁ t ht) (abs_nonneg _)) (hbd₂ t ht)

/-- For every `σ > 0`, `t ↦ (t : ℂ) ^ (σ : ℂ) * (Real.exp (-t) : ℂ)` belongs to `S(ℝ_{>0})`. -/
theorem isMellinSchwartz_cpow_mul_exp_neg {σ : ℝ} (hσ : 0 < σ) :
    IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * (Real.exp (-t) : ℂ)) :=
  ⟨contDiffOn_cpow_mul_exp_neg σ,
    fun n k ↦ bound_log_pow_mul_eulerHomogOp_iterate_cpow_exp_neg k σ hσ n⟩

example : IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ) * (Real.exp (-t) : ℂ)) :=
  isMellinSchwartz_cpow_mul_exp_neg zero_lt_one

example : ¬ IsMellinSchwartz (fun _ : ℝ ↦ (1 : ℂ)) := by
  intro h
  obtain ⟨C, _, hC⟩ := h.bound_log_pow_mul_norm 1 0
  have ht := hC (Real.exp (C + 1)) (Real.exp_pos _)
  simp only [pow_one, Function.iterate_zero, id_eq, norm_one, mul_one, Real.log_exp] at ht
  linarith [le_abs_self (C + 1)]

end Examples

end PaperLib.Analysis.MellinTransform
