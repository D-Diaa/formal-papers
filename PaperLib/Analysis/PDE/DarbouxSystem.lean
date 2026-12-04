/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlinearGoursat.Existence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Planar First-Order Linear Hyperbolic Darboux Characteristic System

This module develops the classical local existence, uniqueness, `C^∞` regularity, and strict
positivity theory for the planar first-order linear hyperbolic Darboux characteristic system on
open domains and rectangles in `ℝ × ℝ`:
$$
  \partial_v \varphi(u, v) = f_1(u, v)\,\varphi(u, v) + f_2(u, v)\,\psi(u, v), \qquad
  \partial_u \psi(u, v) = f_3(u, v)\,\varphi(u, v) + f_4(u, v)\,\psi(u, v),
$$
with prescribed characteristic boundary data $\varphi(u, v_0) = g_1(u)$ along $v = v_0$ and
$\psi(u_0, v) = g_2(v)$ along $u = u_0$.

Uniqueness on subrectangles `[a, b] ×ˢ [c, d]` centered at `(u₀, v₀)` is proved by an
exponentially weighted Bielecki-norm estimate around the characteristic cross `u = u₀`, `v = v₀`.
Local existence and `C^∞` regularity are proved by reducing the first-order system to the
second-order `ℝ × ℝ`-valued nonlinear Goursat problem for the characteristic potential
`W (u, v) = (W₁ (u, v), W₂ (u, v))` with `φ = ∂_u W₁` and `ψ = ∂_v W₂`, using Schwarz symmetry
`∂_v ∂_u W₂ = ∂_u ∂_v W₂`. Positivity near `(u₀, v₀)` follows by continuity when `g₁ u₀ > 0`
and `g₂ v₀ > 0`.

## Main declarations

* `PDE.IsDarbouxSystemSolOn`: `C^1` solution predicate for the Darboux characteristic
  system on `U ⊆ ℝ × ℝ`, with `isDarbouxSystemSolOn_def`,
  `@[simp, grind =] isDarbouxSystemSolOn_iff`, `.mono`, `.congrOn`, `.zero`, `.add`, `.sub`,
  `.neg`, `.smul`, and `.glue`.
* `PDE.eqOn_of_isDarbouxSystemSolOn_rect`,
  `PDE.eqOn_of_isDarbouxSystemSolOn_open_rect`: Bielecki-norm uniqueness of Darboux
  solutions on closed and open rectangles sharing characteristic data at `(u₀, v₀)`.
* `PDE.exists_isDarbouxSystemSolOn_of_contDiffOn`: local existence and `C^∞` regularity on
  a small open square `(u₀ - δ, u₀ + δ) ×ˢ (v₀ - δ, v₀ + δ)` for `C^∞` coefficients and boundary
  traces.
* `PDE.exists_pos_isDarbouxSystemSolOn_of_contDiffOn`: strict positivity on a shrunken
  open square when `0 < g₁ u₀` and `0 < g₂ v₀`.
* `PDE.isDarbouxSystemSolOn_exp_witness`,
  `PDE.not_isDarbouxSystemSolOn_const_witness`,
  `PDE.exists_isDarbouxSystemSolOn_and_not`: positive and negative non-vacuity witnesses on
  `ℝ × ℝ`.
-/

@[expose] public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Darboux Characteristic System Predicate and Linearity API -/

section Predicate

/-- A pair `(φ, ψ)` of planar functions `ℝ × ℝ → ℝ` is a classical (`C^1`) solution of the
planar first-order linear hyperbolic Darboux characteristic system
`∂_v φ = f₁ * φ + f₂ * ψ`, `∂_u ψ = f₃ * φ + f₄ * ψ` on a domain `U ⊆ ℝ × ℝ` if `φ` and `ψ` are
`C^1` on `U` and satisfy both equations pointwise at every `p ∈ U`. -/
def IsDarbouxSystemSolOn (f₁ f₂ f₃ f₄ φ ψ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 1 φ U ∧ ContDiffOn ℝ 1 ψ U ∧
    ∀ p ∈ U, partialSnd φ p = f₁ p * φ p + f₂ p * ψ p ∧
      partialFst ψ p = f₃ p * φ p + f₄ p * ψ p

/-- Definitional unfolding of `IsDarbouxSystemSolOn`. -/
theorem isDarbouxSystemSolOn_def (f₁ f₂ f₃ f₄ φ ψ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ U =
      (ContDiffOn ℝ 1 φ U ∧ ContDiffOn ℝ 1 ψ U ∧
        ∀ p ∈ U, partialSnd φ p = f₁ p * φ p + f₂ p * ψ p ∧
          partialFst ψ p = f₃ p * φ p + f₄ p * ψ p) :=
  rfl

/-- Characterization of `IsDarbouxSystemSolOn`. -/
@[simp, grind =]
theorem isDarbouxSystemSolOn_iff {f₁ f₂ f₃ f₄ φ ψ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ U ↔
      ContDiffOn ℝ 1 φ U ∧ ContDiffOn ℝ 1 ψ U ∧
        ∀ p ∈ U, partialSnd φ p = f₁ p * φ p + f₂ p * ψ p ∧
          partialFst ψ p = f₃ p * φ p + f₄ p * ψ p :=
  Iff.rfl

/-- Domain monotonicity for solutions of the Darboux characteristic system. -/
theorem IsDarbouxSystemSolOn.mono {f₁ f₂ f₃ f₄ φ ψ : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hsol : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ V) (hUV : U ⊆ V) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ U :=
  ⟨hsol.1.mono hUV, hsol.2.1.mono hUV, fun p hp ↦ hsol.2.2 p (hUV hp)⟩

/-- Agreement on an open set `U` preserves `IsDarbouxSystemSolOn`. -/
theorem IsDarbouxSystemSolOn.congrOn {f₁ f₂ f₃ f₄ φ₁ ψ₁ φ₂ ψ₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsol : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₁ ψ₁ U)
    (heq₁ : EqOn φ₁ φ₂ U) (heq₂ : EqOn ψ₁ ψ₂ U) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₂ ψ₂ U := by
  refine ⟨hsol.1.congr heq₁.symm, hsol.2.1.congr heq₂.symm, fun p hp ↦ ?_⟩
  rw [← partialSnd_congrOn hU hp heq₁, ← partialFst_congrOn hU hp heq₂, ← heq₁ hp, ← heq₂ hp]
  exact hsol.2.2 p hp

/-- The zero pair `(0, 0)` solves the Darboux characteristic system on any domain `U`. -/
theorem IsDarbouxSystemSolOn.zero (f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ 0 0 U := by
  have h0 : (0 : ℝ × ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  refine ⟨contDiffOn_const, contDiffOn_const, fun p _ ↦ ?_⟩
  rw [h0, partialSnd_const, partialFst_const]
  simp

/-- On an open domain `U`, the sum of two Darboux solutions is again a Darboux solution. -/
theorem IsDarbouxSystemSolOn.add {f₁ f₂ f₃ f₄ φ₁ ψ₁ φ₂ ψ₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h₁ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₁ ψ₁ U)
    (h₂ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₂ ψ₂ U) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ (φ₁ + φ₂) (ψ₁ + ψ₂) U := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun p hp ↦ ?_⟩
  have haddφ : (φ₁ + φ₂ : ℝ × ℝ → ℝ) = fun q ↦ φ₁ q + φ₂ q := rfl
  have haddψ : (ψ₁ + ψ₂ : ℝ × ℝ → ℝ) = fun q ↦ ψ₁ q + ψ₂ q := rfl
  rw [haddφ, haddψ, h₁.1.partialSnd_add h₂.1 hU hp, h₁.2.1.partialFst_add h₂.2.1 hU hp]
  obtain ⟨hp1a, hp1b⟩ := h₁.2.2 p hp
  obtain ⟨hp2a, hp2b⟩ := h₂.2.2 p hp
  constructor <;> linarith

/-- A real scalar multiple of a Darboux solution is again a Darboux solution. -/
theorem IsDarbouxSystemSolOn.smul {f₁ f₂ f₃ f₄ φ ψ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (μ : ℝ)
    (hsol : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ U) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ (μ • φ) (μ • ψ) U := by
  refine ⟨contDiffOn_const.smul hsol.1, contDiffOn_const.smul hsol.2.1, fun p hp ↦ ?_⟩
  have hsmφ : (μ • φ : ℝ × ℝ → ℝ) = fun q ↦ μ • φ q := rfl
  have hsmψ : (μ • ψ : ℝ × ℝ → ℝ) = fun q ↦ μ • ψ q := rfl
  rw [hsmφ, hsmψ, partialSnd_const_smul, partialFst_const_smul]
  obtain ⟨hpa, hpb⟩ := hsol.2.2 p hp
  simp only [smul_eq_mul] at hpa hpb ⊢
  constructor
  · rw [hpa]; ring
  · rw [hpb]; ring

/-- The negation of a Darboux solution is again a Darboux solution. -/
theorem IsDarbouxSystemSolOn.neg {f₁ f₂ f₃ f₄ φ ψ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hsol : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ U) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ (-φ) (-ψ) U := by
  simpa only [neg_one_smul] using hsol.smul (-1)

/-- On an open domain `U`, the difference of two Darboux solutions is again a Darboux solution. -/
theorem IsDarbouxSystemSolOn.sub {f₁ f₂ f₃ f₄ φ₁ ψ₁ φ₂ ψ₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h₁ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₁ ψ₁ U)
    (h₂ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₂ ψ₂ U) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ (φ₁ - φ₂) (ψ₁ - ψ₂) U := by
  simpa only [sub_eq_add_neg] using h₁.add hU h₂.neg

/-- Gluing two Darboux solutions on open sets `U₁, U₂` that agree on `U₁ ∩ U₂` into a solution on
`U₁ ∪ U₂`. -/
theorem IsDarbouxSystemSolOn.glue {f₁ f₂ f₃ f₄ φ₁ ψ₁ φ₂ ψ₂ : ℝ × ℝ → ℝ}
    {U₁ U₂ : Set (ℝ × ℝ)} [DecidablePred (· ∈ U₁)]
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h₁ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₁ ψ₁ U₁)
    (h₂ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₂ ψ₂ U₂)
    (hinter₁ : EqOn φ₁ φ₂ (U₁ ∩ U₂)) (hinter₂ : EqOn ψ₁ ψ₂ (U₁ ∩ U₂)) :
    IsDarbouxSystemSolOn f₁ f₂ f₃ f₄
      (fun p ↦ if p ∈ U₁ then φ₁ p else φ₂ p)
      (fun p ↦ if p ∈ U₁ then ψ₁ p else ψ₂ p) (U₁ ∪ U₂) := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ if p ∈ U₁ then φ₁ p else φ₂ p
  let ψ : ℝ × ℝ → ℝ := fun p ↦ if p ∈ U₁ then ψ₁ p else ψ₂ p
  have heq₁φ : EqOn φ₁ φ U₁ := fun p hp ↦ by simp [φ, hp]
  have heq₁ψ : EqOn ψ₁ ψ U₁ := fun p hp ↦ by simp [ψ, hp]
  have heq₂φ : EqOn φ₂ φ U₂ := fun p hp ↦ by
    by_cases hp1 : p ∈ U₁
    · simp [φ, hp1, hinter₁ ⟨hp1, hp⟩]
    · simp [φ, hp1]
  have heq₂ψ : EqOn ψ₂ ψ U₂ := fun p hp ↦ by
    by_cases hp1 : p ∈ U₁
    · simp [ψ, hp1, hinter₂ ⟨hp1, hp⟩]
    · simp [ψ, hp1]
  have hsol₁ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ U₁ := h₁.congrOn hU₁ heq₁φ heq₁ψ
  have hsol₂ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ U₂ := h₂.congrOn hU₂ heq₂φ heq₂ψ
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rcases hp with hp1 | hp2
    · exact (hsol₁.1.contDiffAt (hU₁.mem_nhds hp1)).contDiffWithinAt
    · exact (hsol₂.1.contDiffAt (hU₂.mem_nhds hp2)).contDiffWithinAt
  · rcases hp with hp1 | hp2
    · exact (hsol₁.2.1.contDiffAt (hU₁.mem_nhds hp1)).contDiffWithinAt
    · exact (hsol₂.2.1.contDiffAt (hU₂.mem_nhds hp2)).contDiffWithinAt
  · rcases hp with hp1 | hp2
    · exact hsol₁.2.2 p hp1
    · exact hsol₂.2.2 p hp2

end Predicate

/-! ### 2. Bielecki-Norm Uniqueness on Rectangles -/

section Uniqueness

private lemma bielecki_abs_intervalIntegral_le {g : ℝ → ℝ} {x₀ x₁ C lam : ℝ}
    (hC : 0 ≤ C) (hlam : 0 < lam)
    (hg : ContinuousOn g (uIcc x₀ x₁))
    (hbd : ∀ t ∈ uIcc x₀ x₁, |g t| ≤ C * Real.exp (lam * |t - x₀|)) :
    |∫ t in x₀..x₁, g t| ≤ (C / lam) * Real.exp (lam * |x₁ - x₀|) := by
  rcases le_total x₀ x₁ with hle | hge
  · rw [uIcc_of_le hle] at hg hbd
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hint_g : IntervalIntegrable (fun t ↦ |g t|) volume x₀ x₁ :=
      ((uIcc_of_le hle ▸ hg.abs).intervalIntegrable (μ := volume))
    have hint_e : IntervalIntegrable (fun t ↦ C * Real.exp (lam * (t - x₀))) volume x₀ x₁ :=
      ((by fun_prop : Continuous fun t : ℝ ↦
        C * Real.exp (lam * (t - x₀))).intervalIntegrable (μ := volume) x₀ x₁)
    have hnorm : |∫ t in x₀..x₁, g t| ≤ ∫ t in x₀..x₁, |g t| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := g) hle
    have hmono : ∫ t in x₀..x₁, |g t| ≤ ∫ t in x₀..x₁, C * Real.exp (lam * (t - x₀)) := by
      refine intervalIntegral.integral_mono_on (μ := volume) hle hint_g hint_e fun t ht ↦ ?_
      have habs : |t - x₀| = t - x₀ := abs_of_nonneg (sub_nonneg.mpr ht.1)
      simpa [habs] using hbd t ht
    have hconst : ∀ t : ℝ,
        Real.exp (lam * (t - x₀)) = Real.exp (-lam * x₀) * Real.exp (lam * t) := fun t ↦ by
      rw [← Real.exp_add]; congr 1; ring
    have heval : ∫ t in x₀..x₁, C * Real.exp (lam * (t - x₀)) ≤
        (C / lam) * Real.exp (lam * (x₁ - x₀)) := by
      have hint_exp : ∫ t in x₀..x₁, Real.exp (lam * (t - x₀)) =
          Real.exp (-lam * x₀) * (lam⁻¹ * (Real.exp (lam * x₁) - Real.exp (lam * x₀))) := by
        simp_rw [hconst, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) hlam.ne', integral_exp]
        simp only [smul_eq_mul]
      have hsub : Real.exp (lam * x₁) - Real.exp (lam * x₀) ≤ Real.exp (lam * x₁) := by
        linarith [Real.exp_pos (lam * x₀)]
      calc ∫ t in x₀..x₁, C * Real.exp (lam * (t - x₀))
          = C * ∫ t in x₀..x₁, Real.exp (lam * (t - x₀)) :=
            intervalIntegral.integral_const_mul _ _
        _ = C * (Real.exp (-lam * x₀) * (lam⁻¹ * (Real.exp (lam * x₁) - Real.exp (lam * x₀)))) := by
            rw [hint_exp]
        _ ≤ C * (Real.exp (-lam * x₀) * (lam⁻¹ * Real.exp (lam * x₁))) := by
            gcongr
        _ = (C / lam) * (Real.exp (-lam * x₀) * Real.exp (lam * x₁)) := by
            rw [inv_mul_eq_div]; ring
        _ = (C / lam) * Real.exp (lam * (x₁ - x₀)) := by
            rw [← Real.exp_add]; congr 2; ring
    exact hnorm.trans (hmono.trans heval)
  · rw [uIcc_of_ge hge] at hg hbd
    rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
    rw [intervalIntegral.integral_symm x₁ x₀, abs_neg]
    have hint_g : IntervalIntegrable (fun t ↦ |g t|) volume x₁ x₀ :=
      ((uIcc_of_le hge ▸ hg.abs).intervalIntegrable (μ := volume))
    have hint_e : IntervalIntegrable (fun t ↦ C * Real.exp (lam * (x₀ - t))) volume x₁ x₀ :=
      ((by fun_prop : Continuous fun t : ℝ ↦
        C * Real.exp (lam * (x₀ - t))).intervalIntegrable (μ := volume) x₁ x₀)
    have hnorm : |∫ t in x₁..x₀, g t| ≤ ∫ t in x₁..x₀, |g t| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := g) hge
    have hmono : ∫ t in x₁..x₀, |g t| ≤ ∫ t in x₁..x₀, C * Real.exp (lam * (x₀ - t)) := by
      refine intervalIntegral.integral_mono_on (μ := volume) hge hint_g hint_e fun t ht ↦ ?_
      have habs : |t - x₀| = x₀ - t := by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      simpa [habs] using hbd t ht
    have hconst : ∀ t : ℝ,
        Real.exp (lam * (x₀ - t)) = Real.exp (lam * x₀) * Real.exp (-lam * t) := fun t ↦ by
      rw [← Real.exp_add]; congr 1; ring
    have heval : ∫ t in x₁..x₀, C * Real.exp (lam * (x₀ - t)) ≤
        (C / lam) * Real.exp (lam * (x₀ - x₁)) := by
      have hint_exp : ∫ t in x₁..x₀, Real.exp (lam * (x₀ - t)) =
          Real.exp (lam * x₀) * ((Real.exp (-lam * x₁) - Real.exp (-lam * x₀)) / lam) := by
        simp_rw [hconst, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) (neg_ne_zero.mpr hlam.ne'),
          integral_exp]
        simp only [smul_eq_mul]
        field_simp [hlam.ne']
        ring
      have hsub : Real.exp (-lam * x₁) - Real.exp (-lam * x₀) ≤ Real.exp (-lam * x₁) := by
        linarith [Real.exp_pos (-lam * x₀)]
      calc ∫ t in x₁..x₀, C * Real.exp (lam * (x₀ - t))
          = C * ∫ t in x₁..x₀, Real.exp (lam * (x₀ - t)) :=
            intervalIntegral.integral_const_mul _ _
        _ = C * (Real.exp (lam * x₀) *
              ((Real.exp (-lam * x₁) - Real.exp (-lam * x₀)) / lam)) := by
            rw [hint_exp]
        _ ≤ C * (Real.exp (lam * x₀) * (Real.exp (-lam * x₁) / lam)) := by
            gcongr
        _ = (C / lam) * (Real.exp (lam * x₀) * Real.exp (-lam * x₁)) := by ring
        _ = (C / lam) * Real.exp (lam * (x₀ - x₁)) := by
            rw [← Real.exp_add]; congr 2; ring
    exact hnorm.trans (hmono.trans heval)

private lemma bielecki_darboux_slice_bound {f_a f_b φ ψ : ℝ × ℝ → ℝ}
    {a b c d u₀ v₀ L lam M : ℝ} (hv₀ : v₀ ∈ Icc c d)
    (hL : 0 ≤ L) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hfa : ContinuousOn f_a (Icc a b ×ˢ Icc c d))
    (hfb : ContinuousOn f_b (Icc a b ×ˢ Icc c d))
    (hφc : ContinuousOn φ (Icc a b ×ˢ Icc c d))
    (hψc : ContinuousOn ψ (Icc a b ×ˢ Icc c d))
    (hbd_a : ∀ p ∈ Icc a b ×ˢ Icc c d, |f_a p| ≤ L)
    (hbd_b : ∀ p ∈ Icc a b ×ˢ Icc c d, |f_b p| ≤ L)
    (hF_bd : ∀ q ∈ Icc a b ×ˢ Icc c d,
      |φ q| + |ψ q| ≤ M * Real.exp (lam * (|q.1 - u₀| + |q.2 - v₀|)))
    (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ Icc a b ×ˢ Icc c d) :
    |∫ t in v₀..p₀.2, (f_a (p₀.1, t) * φ (p₀.1, t) + f_b (p₀.1, t) * ψ (p₀.1, t))| ≤
      (L / lam) * M * Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) := by
  have ht_sub : uIcc v₀ p₀.2 ⊆ Icc c d :=
    (convex_Icc c d).ordConnected.uIcc_subset hv₀ hp₀.2
  have hC : 0 ≤ L * M * Real.exp (lam * |p₀.1 - u₀|) := by positivity
  have hcont_g : ContinuousOn (fun t ↦ f_a (p₀.1, t) * φ (p₀.1, t) + f_b (p₀.1, t) * ψ (p₀.1, t))
      (uIcc v₀ p₀.2) :=
    ((hfa.mul hφc).add (hfb.mul hψc)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hp₀.1, ht_sub ht⟩
  have hbd_g : ∀ t ∈ uIcc v₀ p₀.2,
      |f_a (p₀.1, t) * φ (p₀.1, t) + f_b (p₀.1, t) * ψ (p₀.1, t)| ≤
        (L * M * Real.exp (lam * |p₀.1 - u₀|)) * Real.exp (lam * |t - v₀|) := fun t ht ↦ by
    have hpR : (p₀.1, t) ∈ Icc a b ×ˢ Icc c d := ⟨hp₀.1, ht_sub ht⟩
    calc |f_a (p₀.1, t) * φ (p₀.1, t) + f_b (p₀.1, t) * ψ (p₀.1, t)|
        ≤ |f_a (p₀.1, t) * φ (p₀.1, t)| + |f_b (p₀.1, t) * ψ (p₀.1, t)| := abs_add_le _ _
      _ = |f_a (p₀.1, t)| * |φ (p₀.1, t)| + |f_b (p₀.1, t)| * |ψ (p₀.1, t)| := by
          rw [abs_mul, abs_mul]
      _ ≤ L * |φ (p₀.1, t)| + L * |ψ (p₀.1, t)| :=
          add_le_add (mul_le_mul_of_nonneg_right (hbd_a _ hpR) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hbd_b _ hpR) (abs_nonneg _))
      _ = L * (|φ (p₀.1, t)| + |ψ (p₀.1, t)|) := by ring
      _ ≤ L * (M * Real.exp (lam * (|p₀.1 - u₀| + |t - v₀|))) :=
          mul_le_mul_of_nonneg_left (hF_bd _ hpR) hL
      _ = (L * M * Real.exp (lam * |p₀.1 - u₀|)) * Real.exp (lam * |t - v₀|) := by
          rw [mul_add, Real.exp_add]; ring
  refine (bielecki_abs_intervalIntegral_le hC hlam hcont_g hbd_g).trans_eq ?_
  rw [mul_add, Real.exp_add]; ring

/-- **Uniqueness on closed subrectangles for the Darboux characteristic system**:
if two `C^1` solutions `(φ₁, ψ₁)` and `(φ₂, ψ₂)` on an open set `U` containing
`[a, b] ×ˢ [c, d]` agree along the characteristic segments `[a, b] ×ˢ {v₀}` and
`{u₀} ×ˢ [c, d]` for some `(u₀, v₀) ∈ [a, b] ×ˢ [c, d]`, and `f₁, f₂, f₃, f₄` are continuous on
`[a, b] ×ˢ [c, d]`, then `φ₁ = φ₂` and `ψ₁ = ψ₂` on `[a, b] ×ˢ [c, d]`. -/
theorem eqOn_of_isDarbouxSystemSolOn_rect
    {f₁ f₂ f₃ f₄ φ₁ ψ₁ φ₂ ψ₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b c d u₀ v₀ : ℝ} (hu₀ : u₀ ∈ Icc a b) (hv₀ : v₀ ∈ Icc c d)
    (hsub : Icc a b ×ˢ Icc c d ⊆ U)
    (hf₁ : ContinuousOn f₁ (Icc a b ×ˢ Icc c d))
    (hf₂ : ContinuousOn f₂ (Icc a b ×ˢ Icc c d))
    (hf₃ : ContinuousOn f₃ (Icc a b ×ˢ Icc c d))
    (hf₄ : ContinuousOn f₄ (Icc a b ×ˢ Icc c d))
    (h₁ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₁ ψ₁ U)
    (h₂ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₂ ψ₂ U)
    (hbot : ∀ u ∈ Icc a b, φ₁ (u, v₀) = φ₂ (u, v₀))
    (hleft : ∀ v ∈ Icc c d, ψ₁ (u₀, v) = ψ₂ (u₀, v)) :
    EqOn φ₁ φ₂ (Icc a b ×ˢ Icc c d) ∧ EqOn ψ₁ ψ₂ (Icc a b ×ˢ Icc c d) := by
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_ne : R.Nonempty := ⟨(u₀, v₀), hu₀, hv₀⟩
  let Φ : ℝ × ℝ → ℝ := φ₁ - φ₂
  let Ψ : ℝ × ℝ → ℝ := ψ₁ - ψ₂
  have hdiff : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ Φ Ψ U := h₁.sub hU h₂
  have hΦ_cont : ContinuousOn Φ R := hdiff.1.continuousOn.mono hsub
  have hΨ_cont : ContinuousOn Ψ R := hdiff.2.1.continuousOn.mono hsub
  obtain ⟨M₁, hM₁⟩ := hR_comp.exists_bound_of_continuousOn hf₁
  obtain ⟨M₂, hM₂⟩ := hR_comp.exists_bound_of_continuousOn hf₂
  obtain ⟨M₃, hM₃⟩ := hR_comp.exists_bound_of_continuousOn hf₃
  obtain ⟨M₄, hM₄⟩ := hR_comp.exists_bound_of_continuousOn hf₄
  let L : ℝ := max (max M₁ 0) (max (max M₂ 0) (max (max M₃ 0) (max M₄ 0)))
  have hL : 0 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbd_f₁ : ∀ p ∈ R, |f₁ p| ≤ L := fun p hp ↦
    (Real.norm_eq_abs (f₁ p) ▸ hM₁ p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hbd_f₂ : ∀ p ∈ R, |f₂ p| ≤ L := fun p hp ↦
    (Real.norm_eq_abs (f₂ p) ▸ hM₂ p hp).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hbd_f₃ : ∀ p ∈ R, |f₃ p| ≤ L := fun p hp ↦
    (Real.norm_eq_abs (f₃ p) ▸ hM₃ p hp).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  have hbd_f₄ : ∀ p ∈ R, |f₄ p| ≤ L := fun p hp ↦
    (Real.norm_eq_abs (f₄ p) ▸ hM₄ p hp).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  have hΦ_eq : ∀ p ∈ R, Φ p = ∫ t in v₀..p.2, (f₁ (p.1, t) * Φ (p.1, t) +
      f₂ (p.1, t) * Ψ (p.1, t)) := fun p hp ↦ by
    have ht_sub : uIcc v₀ p.2 ⊆ Icc c d :=
      (convex_Icc c d).ordConnected.uIcc_subset hv₀ hp.2
    have hdrv : ∀ t ∈ uIcc v₀ p.2, HasDerivAt (fun y ↦ Φ (p.1, y))
        (f₁ (p.1, t) * Φ (p.1, t) + f₂ (p.1, t) * Ψ (p.1, t)) t := fun t ht ↦ by
      have hpU : (p.1, t) ∈ U := hsub ⟨hp.1, ht_sub ht⟩
      have hd := (hdiff.1.differentiableAt_snd hU le_rfl hpU).hasDerivAt
      rw [← partialSnd_def, (hdiff.2.2 (p.1, t) hpU).1] at hd
      exact hd
    have hc : ContinuousOn (fun t ↦ f₁ (p.1, t) * Φ (p.1, t) + f₂ (p.1, t) * Ψ (p.1, t))
        (uIcc v₀ p.2) :=
      (((hf₁.mul hΦ_cont).add (hf₂.mul hΨ_cont)).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hp.1, ht_sub ht⟩)
    have hint :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv (hc.intervalIntegrable (μ := volume))
    have h0 : Φ (p.1, v₀) = 0 := sub_eq_zero.mpr (hbot p.1 hp.1)
    change Φ (p.1, p.2) = _
    rw [hint, h0, sub_zero]
  have hΨ_eq : ∀ p ∈ R, Ψ p = ∫ s in u₀..p.1, (f₃ (s, p.2) * Φ (s, p.2) +
      f₄ (s, p.2) * Ψ (s, p.2)) := fun p hp ↦ by
    have hs_sub : uIcc u₀ p.1 ⊆ Icc a b :=
      (convex_Icc a b).ordConnected.uIcc_subset hu₀ hp.1
    have hdrv : ∀ s ∈ uIcc u₀ p.1, HasDerivAt (fun x ↦ Ψ (x, p.2))
        (f₃ (s, p.2) * Φ (s, p.2) + f₄ (s, p.2) * Ψ (s, p.2)) s := fun s hs ↦ by
      have hpU : (s, p.2) ∈ U := hsub ⟨hs_sub hs, hp.2⟩
      have hd := (hdiff.2.1.differentiableAt_fst hU le_rfl hpU).hasDerivAt
      rw [← partialFst_def, (hdiff.2.2 (s, p.2) hpU).2] at hd
      exact hd
    have hc : ContinuousOn (fun s ↦ f₃ (s, p.2) * Φ (s, p.2) + f₄ (s, p.2) * Ψ (s, p.2))
        (uIcc u₀ p.1) :=
      (((hf₃.mul hΦ_cont).add (hf₄.mul hΨ_cont)).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs_sub hs, hp.2⟩)
    have hint :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv (hc.intervalIntegrable (μ := volume))
    have h0 : Ψ (u₀, p.2) = 0 := sub_eq_zero.mpr (hleft p.2 hp.2)
    change Ψ (p.1, p.2) = _
    rw [hint, h0, sub_zero]
  let F : ℝ × ℝ → ℝ := fun p ↦ |Φ p| + |Ψ p|
  have hF_cont : ContinuousOn F R := hΦ_cont.abs.add hΨ_cont.abs
  let lam : ℝ := 4 * L + 1
  have hlam : 0 < lam := by dsimp [lam]; linarith
  let w : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam * (|p.1 - u₀| + |p.2 - v₀|)) * F p
  have hw_cont : ContinuousOn w R :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Real.exp (-lam * (|p.1 - u₀| + |p.2 - v₀|))).continuousOn).mul hF_cont
  obtain ⟨p₀, hp₀, hp₀_max⟩ := hR_comp.exists_isMaxOn hR_ne hw_cont
  let M : ℝ := w p₀
  have hM0 : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (by dsimp [F]; positivity)
  have hF_bd : ∀ q ∈ R, F q ≤ M * Real.exp (lam * (|q.1 - u₀| + |q.2 - v₀|)) := by
    intro q hq
    have hq_le : w q ≤ M := hp₀_max hq
    have hexp_pos : 0 < Real.exp (lam * (|q.1 - u₀| + |q.2 - v₀|)) := Real.exp_pos _
    calc F q = Real.exp (lam * (|q.1 - u₀| + |q.2 - v₀|)) * w q := by
          simp only [w, ← mul_assoc, ← Real.exp_add]
          rw [show lam * (|q.1 - u₀| + |q.2 - v₀|) + -lam * (|q.1 - u₀| + |q.2 - v₀|) = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (lam * (|q.1 - u₀| + |q.2 - v₀|)) * M :=
          mul_le_mul_of_nonneg_left hq_le hexp_pos.le
      _ = M * Real.exp (lam * (|q.1 - u₀| + |q.2 - v₀|)) := mul_comm _ _
  have hΦ_p₀ : |Φ p₀| ≤ (L / lam) * M * Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) := by
    rw [hΦ_eq p₀ hp₀]
    exact bielecki_darboux_slice_bound hv₀ hL hlam hM0 hf₁ hf₂ hΦ_cont hΨ_cont
      hbd_f₁ hbd_f₂ hF_bd p₀ hp₀
  have hΨ_p₀ : |Ψ p₀| ≤ (L / lam) * M * Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) := by
    have hsw : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g R →
        ContinuousOn (g ∘ Prod.swap) (Icc c d ×ˢ Icc a b) := fun hg ↦
      hg.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩
    have hsw_bd := bielecki_darboux_slice_bound (f_a := f₃ ∘ Prod.swap) (f_b := f₄ ∘ Prod.swap)
      (φ := Φ ∘ Prod.swap) (ψ := Ψ ∘ Prod.swap) hu₀ hL hlam hM0
      (hsw hf₃) (hsw hf₄) (hsw hΦ_cont) (hsw hΨ_cont)
      (fun q hq ↦ hbd_f₃ (q.2, q.1) ⟨hq.2, hq.1⟩)
      (fun q hq ↦ hbd_f₄ (q.2, q.1) ⟨hq.2, hq.1⟩)
      (fun q hq ↦ by simpa [F, add_comm] using hF_bd q.swap ⟨hq.2, hq.1⟩)
      (p₀.2, p₀.1) ⟨hp₀.2, hp₀.1⟩
    rw [hΨ_eq p₀ hp₀]
    simpa [add_comm] using hsw_bd
  have hM_le : M ≤ (2 * L / lam) * M := by
    have hF_le : F p₀ ≤ (2 * L / lam) * M * Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) := by
      dsimp [F]
      calc |Φ p₀| + |Ψ p₀|
          ≤ (L / lam) * M * Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) +
            (L / lam) * M * Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) :=
            add_le_add hΦ_p₀ hΨ_p₀
        _ = (2 * L / lam) * M * Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) := by ring
    calc M = Real.exp (-lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) * F p₀ := rfl
      _ ≤ Real.exp (-lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) *
            ((2 * L / lam) * M * Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|))) :=
          mul_le_mul_of_nonneg_left hF_le (Real.exp_pos _).le
      _ = (2 * L / lam) * M *
            (Real.exp (-lam * (|p₀.1 - u₀| + |p₀.2 - v₀|)) *
              Real.exp (lam * (|p₀.1 - u₀| + |p₀.2 - v₀|))) := by ring
      _ = (2 * L / lam) * M := by
          rw [← Real.exp_add,
            show -lam * (|p₀.1 - u₀| + |p₀.2 - v₀|) + lam * (|p₀.1 - u₀| + |p₀.2 - v₀|) = 0 by
              ring,
            Real.exp_zero, mul_one]
  have hsmall : 2 * L / lam < 1 := by
    rw [div_lt_one hlam]; dsimp [lam]; linarith
  have hM0_eq : M = 0 := by nlinarith [hM0, hsmall]
  have hF0 : ∀ q ∈ R, F q = 0 := fun q hq ↦ by
    have hq_le := hF_bd q hq
    rw [hM0_eq, zero_mul] at hq_le
    exact le_antisymm hq_le (by dsimp [F]; positivity)
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hq0 := hF0 q hq
    have hΦ0 : |Φ q| = 0 := by dsimp [F] at hq0; linarith [abs_nonneg (Φ q), abs_nonneg (Ψ q)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hΦ0)
  · have hq0 := hF0 q hq
    have hΨ0 : |Ψ q| = 0 := by dsimp [F] at hq0; linarith [abs_nonneg (Φ q), abs_nonneg (Ψ q)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hΨ0)

/-- **Uniqueness on open convex rectangles for the Darboux characteristic system**:
if two `C^1` solutions `(φ₁, ψ₁)` and `(φ₂, ψ₂)` on an open convex rectangle `I ×ˢ J` containing
`(u₀, v₀)` agree along `I ×ˢ {v₀}` and `{u₀} ×ˢ J`, and `f₁, f₂, f₃, f₄` are continuous on
`I ×ˢ J`, then `φ₁ = φ₂` and `ψ₁ = ψ₂` on `I ×ˢ J`. -/
theorem eqOn_of_isDarbouxSystemSolOn_open_rect
    {f₁ f₂ f₃ f₄ φ₁ ψ₁ φ₂ ψ₂ : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {u₀ v₀ : ℝ} (hu₀ : u₀ ∈ I) (hv₀ : v₀ ∈ J)
    (hf₁ : ContinuousOn f₁ (I ×ˢ J)) (hf₂ : ContinuousOn f₂ (I ×ˢ J))
    (hf₃ : ContinuousOn f₃ (I ×ˢ J)) (hf₄ : ContinuousOn f₄ (I ×ˢ J))
    (h₁ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₁ ψ₁ (I ×ˢ J))
    (h₂ : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ₂ ψ₂ (I ×ˢ J))
    (hbot : ∀ u ∈ I, φ₁ (u, v₀) = φ₂ (u, v₀))
    (hleft : ∀ v ∈ J, ψ₁ (u₀, v) = ψ₂ (u₀, v)) :
    EqOn φ₁ φ₂ (I ×ˢ J) ∧ EqOn ψ₁ ψ₂ (I ×ˢ J) := by
  have hpt : ∀ p ∈ I ×ˢ J, φ₁ p = φ₂ p ∧ ψ₁ p = ψ₂ p := fun p hp ↦ by
    let a := min u₀ p.1
    let b := max u₀ p.1
    let c := min v₀ p.2
    let d := max v₀ p.2
    have hIsub : Icc a b ⊆ I :=
      hIc.ordConnected.out (min_rec' (· ∈ I) hu₀ hp.1) (max_rec' (· ∈ I) hu₀ hp.1)
    have hJsub : Icc c d ⊆ J :=
      hJc.ordConnected.out (min_rec' (· ∈ J) hv₀ hp.2) (max_rec' (· ∈ J) hv₀ hp.2)
    have hsub : Icc a b ×ˢ Icc c d ⊆ I ×ˢ J := Set.prod_mono hIsub hJsub
    have heq := eqOn_of_isDarbouxSystemSolOn_rect (hI.prod hJ)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      hsub (hf₁.mono hsub) (hf₂.mono hsub) (hf₃.mono hsub) (hf₄.mono hsub)
      h₁ h₂ (fun u hu ↦ hbot u (hIsub hu)) (fun v hv ↦ hleft v (hJsub hv))
    have hpR : p ∈ Icc a b ×ˢ Icc c d :=
      ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩
    exact ⟨heq.1 hpR, heq.2 hpR⟩
  exact ⟨fun p hp ↦ (hpt p hp).1, fun p hp ↦ (hpt p hp).2⟩

end Uniqueness

/-! ### 3. Local Existence, `C^∞` Regularity, and Positivity -/

section Existence

private lemma contDiffOn_infty_intervalIntegral {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {a₀ : ℝ} (ha₀ : a₀ ∈ I) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g I) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ s in a₀..x, g s) I := by
  let G : ℝ → ℝ := fun x ↦ ∫ s in a₀..x, g s
  have hdrv : ∀ x ∈ I, HasDerivAt G (g x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hg.continuousOn.mono
        (hIc.ordConnected.uIcc_subset ha₀ hx)).intervalIntegrable (μ := volume))
      (hg.continuousOn.stronglyMeasurableAtFilter hI x hx)
      (hg.continuousOn.continuousAt (hI.mem_nhds hx))
  have hG_diff : DifferentiableOn ℝ G I := fun x hx ↦
    (hdrv x hx).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty_iff_deriv_of_isOpen hI]
  exact ⟨hG_diff, hg.congr fun x hx ↦ (hdrv x hx).deriv⟩

/-- **Local existence and `C^∞` regularity for the planar first-order linear hyperbolic Darboux
characteristic system**:
Given `C^∞` coefficients `f₁, f₂, f₃, f₄` on an open neighborhood `Ω` of `(u₀, v₀)` and `C^∞`
characteristic boundary data `g₁` on open `I₀ ∋ u₀` and `g₂` on open `J₀ ∋ v₀`, there exist
`δ > 0` and `C^∞` functions `φ, ψ` on `U = (u₀ - δ, u₀ + δ) ×ˢ (v₀ - δ, v₀ + δ) ⊆ Ω` with
`(u₀ - δ, u₀ + δ) ⊆ I₀`, `(v₀ - δ, v₀ + δ) ⊆ J₀`, solving the Darboux characteristic system on
`U` with `φ (u, v₀) = g₁ u` on `(u₀ - δ, u₀ + δ)` and `ψ (u₀, v) = g₂ v` on `(v₀ - δ, v₀ + δ)`. -/
theorem exists_isDarbouxSystemSolOn_of_contDiffOn {u₀ v₀ : ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hp₀ : (u₀, v₀) ∈ Ω)
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hu₀ : u₀ ∈ I₀) (hJ₀ : IsOpen J₀) (hv₀ : v₀ ∈ J₀)
    {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ Ω) (hf₂ : ContDiffOn ℝ ∞ f₂ Ω)
    (hf₃ : ContDiffOn ℝ ∞ f₃ Ω) (hf₄ : ContDiffOn ℝ ∞ f₄ Ω)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiffOn ℝ ∞ g₁ I₀) (hg₂ : ContDiffOn ℝ ∞ g₂ J₀) :
    ∃ δ > 0,
      Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ) ⊆ Ω ∧
      Ioo (u₀ - δ) (u₀ + δ) ⊆ I₀ ∧
      Ioo (v₀ - δ) (v₀ + δ) ⊆ J₀ ∧
      ∃ φ ψ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ ∞ φ (Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ)) ∧
        ContDiffOn ℝ ∞ ψ (Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ)) ∧
        IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ
          (Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ)) ∧
        (∀ u ∈ Ioo (u₀ - δ) (u₀ + δ), φ (u, v₀) = g₁ u) ∧
        (∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), ψ (u₀, v) = g₂ v) := by
  obtain ⟨r₁, hr₁, hball_I⟩ := Metric.mem_nhds_iff.mp (hI₀.mem_nhds hu₀)
  obtain ⟨r₂, hr₂, hball_J⟩ := Metric.mem_nhds_iff.mp (hJ₀.mem_nhds hv₀)
  let I₁ : Set ℝ := Ioo (u₀ - r₁) (u₀ + r₁)
  let J₁ : Set ℝ := Ioo (v₀ - r₂) (v₀ + r₂)
  have hI₁_sub : I₁ ⊆ I₀ := fun u hu ↦ hball_I (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hJ₁_sub : J₁ ⊆ J₀ := fun v hv ↦ hball_J (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2])
  have hu₀_I₁ : u₀ ∈ I₁ := ⟨by linarith, by linarith⟩
  have hv₀_J₁ : v₀ ∈ J₁ := ⟨by linarith, by linarith⟩
  let Ω' : Set (ℝ × ℝ) := Ω ∩ (I₁ ×ˢ J₁)
  have hΩ' : IsOpen Ω' := hΩ.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hp₀' : (u₀, v₀) ∈ Ω' := ⟨hp₀, hu₀_I₁, hv₀_J₁⟩
  let Φ : ℝ → ℝ × ℝ := fun u ↦ (∫ s in u₀..u, g₁ s, 0)
  let Ψ : ℝ → ℝ × ℝ := fun v ↦ (0, ∫ t in v₀..v, g₂ t)
  have hΦ_cd : ContDiffOn ℝ ∞ Φ I₁ :=
    (contDiffOn_infty_intervalIntegral isOpen_Ioo (convex_Ioo _ _) hu₀_I₁
      (hg₁.mono hI₁_sub)).prodMk contDiffOn_const
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ J₁ :=
    contDiffOn_const.prodMk
      (contDiffOn_infty_intervalIntegral isOpen_Ioo (convex_Ioo _ _) hv₀_J₁ (hg₂.mono hJ₁_sub))
  have hcompat : Φ u₀ = Ψ v₀ := by simp [Φ, Ψ]
  let H : ℝ × ℝ → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ := fun p _ pu pv ↦
    (f₁ p * pu.1 + f₂ p * pv.2, f₃ p * pu.1 + f₄ p * pv.2)
  have hH_cd : ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Ω' ×ˢ univ) := by
    let p_proj : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun z ↦ z.1
    have hp_cd : ContDiff ℝ ∞ p_proj := contDiff_fst
    have hpu1 : ContDiff ℝ ∞
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have hpv2 : ContDiff ℝ ∞
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hf_comp : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f Ω →
        ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ f z.1)
          (Ω' ×ˢ univ) := fun hf ↦
      hf.comp hp_cd.contDiffOn fun z hz ↦ hz.1.1
    exact (((hf_comp hf₁).mul hpu1.contDiffOn).add ((hf_comp hf₂).mul hpv2.contDiffOn)).prodMk
      (((hf_comp hf₃).mul hpu1.contDiffOn).add ((hf_comp hf₄).mul hpv2.contDiffOn))
  obtain ⟨δ, hδ, W, hW_cd, hW_sol, hU_sub', hW_bot, hW_left⟩ :=
    TauCeti.PDE.exists_isNonlinearGoursatSolOn_of_contDiffOn (E := ℝ × ℝ) (m := ⊤) (le_top)
      hΩ' isOpen_univ hH_cd isOpen_Ioo hu₀_I₁ isOpen_Ioo hv₀_J₁ hp₀' hΦ_cd hΨ_cd hcompat
      (mem_univ _)
  let I := Ioo (u₀ - δ) (u₀ + δ)
  let J := Ioo (v₀ - δ) (v₀ + δ)
  let U := I ×ˢ J
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_sub_Ω : U ⊆ Ω := hU_sub'.trans inter_subset_left
  have hu₀_I : u₀ ∈ I := ⟨by linarith, by linarith⟩
  have hv₀_J : v₀ ∈ J := ⟨by linarith, by linarith⟩
  have hI_sub₀ : I ⊆ I₀ := fun u hu ↦
    hI₁_sub (hU_sub' (show (u, v₀) ∈ I ×ˢ J from ⟨hu, hv₀_J⟩)).2.1
  have hJ_sub₀ : J ⊆ J₀ := fun v hv ↦
    hJ₁_sub (hU_sub' (show (u₀, v) ∈ I ×ˢ J from ⟨hu₀_I, hv⟩)).2.2
  let W₁ : ℝ × ℝ → ℝ := fun p ↦ (W p).1
  let W₂ : ℝ × ℝ → ℝ := fun p ↦ (W p).2
  have hW₁_cd : ContDiffOn ℝ ∞ W₁ U :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn hW_cd
  have hW₂_cd : ContDiffOn ℝ ∞ W₂ U :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hW_cd
  let φ : ℝ × ℝ → ℝ := partialFst W₁
  let ψ : ℝ × ℝ → ℝ := partialSnd W₂
  have hφ_cd : ContDiffOn ℝ ∞ φ U :=
    (hW₁_cd.of_le (by simp : ((∞ + 1 : WithTop ℕ∞) ≤ ∞))).partialFst hU_open
  have hψ_cd : ContDiffOn ℝ ∞ ψ U :=
    (hW₂_cd.of_le (by simp : ((∞ + 1 : WithTop ℕ∞) ≤ ∞))).partialSnd hU_open
  have hW_fst_eq : ∀ p ∈ U, partialFst W p = (φ p, partialFst W₂ p) := fun p hp ↦ by
    have hd : HasDerivAt (fun x ↦ W (x, p.2)) (partialFst W p) p.1 :=
      (hW_cd.differentiableAt_fst hU_open (by simp) hp).hasDerivAt
    have hd1 : HasDerivAt (fun x ↦ W₁ (x, p.2)) (partialFst W p).1 p.1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hd
    have hd2 : HasDerivAt (fun x ↦ W₂ (x, p.2)) (partialFst W p).2 p.1 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hd
    exact Prod.ext hd1.deriv.symm hd2.deriv.symm
  have hW_snd_eq : ∀ p ∈ U, partialSnd W p = (partialSnd W₁ p, ψ p) := fun p hp ↦ by
    have hd : HasDerivAt (fun y ↦ W (p.1, y)) (partialSnd W p) p.2 :=
      (hW_cd.differentiableAt_snd hU_open (by simp) hp).hasDerivAt
    have hd1 : HasDerivAt (fun y ↦ W₁ (p.1, y)) (partialSnd W p).1 p.2 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hd
    have hd2 : HasDerivAt (fun y ↦ W₂ (p.1, y)) (partialSnd W p).2 p.2 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hd
    exact Prod.ext hd1.deriv.symm hd2.deriv.symm
  have hW_mix_eq : ∀ p ∈ U,
      partialSnd (partialFst W) p = (partialSnd φ p, partialSnd (partialFst W₂) p) := fun p hp ↦ by
    have hF : ContDiffOn ℝ 1 (partialFst W) U :=
      (hW_cd.of_le (by simp : ((1 : WithTop ℕ∞) + 1 ≤ ∞))).partialFst hU_open
    have hd : HasDerivAt (fun y ↦ partialFst W (p.1, y)) (partialSnd (partialFst W) p) p.2 :=
      (hF.differentiableAt_snd hU_open le_rfl hp).hasDerivAt
    have hd1 : HasDerivAt (fun y ↦ (partialFst W (p.1, y)).1)
        (partialSnd (partialFst W) p).1 p.2 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hd
    have hd2 : HasDerivAt (fun y ↦ (partialFst W (p.1, y)).2)
        (partialSnd (partialFst W) p).2 p.2 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hd
    have heq1 : EqOn (fun q ↦ (partialFst W q).1) φ U := fun q hq ↦
      congrArg Prod.fst (hW_fst_eq q hq)
    have heq2 : EqOn (fun q ↦ (partialFst W q).2) (partialFst W₂) U := fun q hq ↦
      congrArg Prod.snd (hW_fst_eq q hq)
    have hs1 : partialSnd φ p = (partialSnd (partialFst W) p).1 := by
      rw [← partialSnd_congrOn hU_open hp heq1, partialSnd_def, hd1.deriv]
    have hs2 : partialSnd (partialFst W₂) p = (partialSnd (partialFst W) p).2 := by
      rw [← partialSnd_congrOn hU_open hp heq2, partialSnd_def, hd2.deriv]
    exact Prod.ext hs1.symm hs2.symm
  have hsol : IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ U := by
    refine ⟨hφ_cd.of_le (by simp), hψ_cd.of_le (by simp), fun p hp ↦ ?_⟩
    have hpde := hW_sol.2 p hp
    rw [hW_mix_eq p hp, hW_fst_eq p hp, hW_snd_eq p hp] at hpde
    have hp1 := congrArg Prod.fst hpde
    have hp2 := congrArg Prod.snd hpde
    dsimp only [H] at hp1 hp2
    refine ⟨hp1, ?_⟩
    dsimp only [ψ]
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hU_open (hW₂_cd.of_le (by simp)) hp]
    exact hp2
  have hφ_bot : ∀ u ∈ I, φ (u, v₀) = g₁ u := fun u hu ↦ by
    have hev : (fun s ↦ W₁ (s, v₀)) =ᶠ[𝓝 u] (fun s ↦ ∫ t in u₀..s, g₁ t) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) fun s hs ↦ by
        simp [W₁, hW_bot s hs, Φ]
    have hdrv : HasDerivAt (fun s ↦ ∫ t in u₀..s, g₁ t) (g₁ u) u :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg₁.continuousOn.mono ((convex_Ioo _ _).ordConnected.uIcc_subset hu₀_I hu |>.trans
          hI_sub₀)).intervalIntegrable (μ := volume))
        ((hg₁.mono hI_sub₀).continuousOn.stronglyMeasurableAtFilter isOpen_Ioo u hu)
        ((hg₁.mono hI_sub₀).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hu))
    dsimp only [φ]
    rw [partialFst_def, hev.deriv_eq, hdrv.deriv]
  have hψ_left : ∀ v ∈ J, ψ (u₀, v) = g₂ v := fun v hv ↦ by
    have hev : (fun t ↦ W₂ (u₀, t)) =ᶠ[𝓝 v] (fun t ↦ ∫ s in v₀..t, g₂ s) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv) fun t ht ↦ by
        simp [W₂, hW_left t ht, Ψ]
    have hdrv : HasDerivAt (fun t ↦ ∫ s in v₀..t, g₂ s) (g₂ v) v :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg₂.continuousOn.mono ((convex_Ioo _ _).ordConnected.uIcc_subset hv₀_J hv |>.trans
          hJ_sub₀)).intervalIntegrable (μ := volume))
        ((hg₂.mono hJ_sub₀).continuousOn.stronglyMeasurableAtFilter isOpen_Ioo v hv)
        ((hg₂.mono hJ_sub₀).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hv))
    dsimp only [ψ]
    rw [partialSnd_def, hev.deriv_eq, hdrv.deriv]
  exact ⟨δ, hδ, hU_sub_Ω, hI_sub₀, hJ_sub₀, φ, ψ, hφ_cd, hψ_cd, hsol, hφ_bot, hψ_left⟩

/-- **Local existence, `C^∞` regularity, and strict positivity for the Darboux characteristic
system**:
under the hypotheses of `exists_isDarbouxSystemSolOn_of_contDiffOn` together with strict
positivity `0 < g₁ u₀` and `0 < g₂ v₀` at the corner `(u₀, v₀)`, the radius `δ > 0` may be chosen
small enough that the smooth solution `(φ, ψ)` also satisfies `0 < φ p ∧ 0 < ψ p` everywhere on
`U = (u₀ - δ, u₀ + δ) ×ˢ (v₀ - δ, v₀ + δ)`. -/
theorem exists_pos_isDarbouxSystemSolOn_of_contDiffOn {u₀ v₀ : ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hp₀ : (u₀, v₀) ∈ Ω)
    {I₀ J₀ : Set ℝ} (hI₀ : IsOpen I₀) (hu₀ : u₀ ∈ I₀) (hJ₀ : IsOpen J₀) (hv₀ : v₀ ∈ J₀)
    {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ Ω) (hf₂ : ContDiffOn ℝ ∞ f₂ Ω)
    (hf₃ : ContDiffOn ℝ ∞ f₃ Ω) (hf₄ : ContDiffOn ℝ ∞ f₄ Ω)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiffOn ℝ ∞ g₁ I₀) (hg₂ : ContDiffOn ℝ ∞ g₂ J₀)
    (hg₁_pos : 0 < g₁ u₀) (hg₂_pos : 0 < g₂ v₀) :
    ∃ δ > 0,
      Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ) ⊆ Ω ∧
      Ioo (u₀ - δ) (u₀ + δ) ⊆ I₀ ∧
      Ioo (v₀ - δ) (v₀ + δ) ⊆ J₀ ∧
      ∃ φ ψ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ ∞ φ (Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ)) ∧
        ContDiffOn ℝ ∞ ψ (Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ)) ∧
        IsDarbouxSystemSolOn f₁ f₂ f₃ f₄ φ ψ
          (Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ)) ∧
        (∀ u ∈ Ioo (u₀ - δ) (u₀ + δ), φ (u, v₀) = g₁ u) ∧
        (∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), ψ (u₀, v) = g₂ v) ∧
        ∀ p ∈ Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ), 0 < φ p ∧ 0 < ψ p := by
  obtain ⟨δ₀, hδ₀, hU₀_Ω, hI₀_sub, hJ₀_sub, φ, ψ, hφ_cd, hψ_cd, hsol, hφ_bot, hψ_left⟩ :=
    exists_isDarbouxSystemSolOn_of_contDiffOn hΩ hp₀ hI₀ hu₀ hJ₀ hv₀ hf₁ hf₂ hf₃ hf₄ hg₁ hg₂
  let U₀ : Set (ℝ × ℝ) := Ioo (u₀ - δ₀) (u₀ + δ₀) ×ˢ Ioo (v₀ - δ₀) (v₀ + δ₀)
  have hU₀_open : IsOpen U₀ := isOpen_Ioo.prod isOpen_Ioo
  have hp₀_U₀ : (u₀, v₀) ∈ U₀ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hφ_at : ContinuousAt φ (u₀, v₀) := hφ_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hp₀_U₀)
  have hψ_at : ContinuousAt ψ (u₀, v₀) := hψ_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hp₀_U₀)
  have hφ_pos₀ : 0 < φ (u₀, v₀) := by rw [hφ_bot u₀ hp₀_U₀.1]; exact hg₁_pos
  have hψ_pos₀ : 0 < ψ (u₀, v₀) := by rw [hψ_left v₀ hp₀_U₀.2]; exact hg₂_pos
  obtain ⟨δ₁, hδ₁, hball_φ⟩ := Metric.mem_nhds_iff.mp (hφ_at.eventually (Ioi_mem_nhds hφ_pos₀))
  obtain ⟨δ₂, hδ₂, hball_ψ⟩ := Metric.mem_nhds_iff.mp (hψ_at.eventually (Ioi_mem_nhds hψ_pos₀))
  let δ : ℝ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hδ_le₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hI_sub : Ioo (u₀ - δ) (u₀ + δ) ⊆ Ioo (u₀ - δ₀) (u₀ + δ₀) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hJ_sub : Ioo (v₀ - δ) (v₀ + δ) ⊆ Ioo (v₀ - δ₀) (v₀ + δ₀) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hU_sub : Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (v₀ - δ) (v₀ + δ) ⊆ U₀ :=
    Set.prod_mono hI_sub hJ_sub
  refine ⟨δ, hδ, hU_sub.trans hU₀_Ω, hI_sub.trans hI₀_sub, hJ_sub.trans hJ₀_sub,
    φ, ψ, hφ_cd.mono hU_sub, hψ_cd.mono hU_sub, hsol.mono hU_sub,
    fun u hu ↦ hφ_bot u (hI_sub hu), fun v hv ↦ hψ_left v (hJ_sub hv), fun p hp ↦ ?_⟩
  have hp_dist : dist p (u₀, v₀) < δ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_ <;> rw [Real.dist_eq, abs_lt]
    · constructor <;> linarith [hp.1.1, hp.1.2]
    · constructor <;> linarith [hp.2.1, hp.2.2]
  exact ⟨hball_φ (hp_dist.trans_le hδ_le₁), hball_ψ (hp_dist.trans_le hδ_le₂)⟩

end Existence

/-! ### 4. Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: `φ (u, v) = exp (u + v)` and `ψ (u, v) = exp (u + v)` form a strictly
positive smooth solution of the coupled Darboux system `∂_v φ = ψ`, `∂_u ψ = φ` on `ℝ × ℝ`. -/
theorem isDarbouxSystemSolOn_exp_witness :
    IsDarbouxSystemSolOn 0 (fun _ ↦ 1) (fun _ ↦ 1) 0
      (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2))
      (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2)) univ := by
  refine ⟨(contDiffOn_fst.add contDiffOn_snd).exp,
    (contDiffOn_fst.add contDiffOn_snd).exp, fun p _ ↦ ?_⟩
  have hd₁ : HasDerivAt (fun y : ℝ ↦ Real.exp (p.1 + y)) (Real.exp (p.1 + p.2)) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2)).exp
  have hd₂ : HasDerivAt (fun x : ℝ ↦ Real.exp (x + p.2)) (Real.exp (p.1 + p.2)) p.1 := by
    simpa using ((hasDerivAt_id p.1).add (hasDerivAt_const p.1 p.2)).exp
  rw [partialSnd_def, hd₁.deriv, partialFst_def, hd₂.deriv]
  simp

/-- Negative witness: the constant pair `(1, 1)` does NOT solve the coupled Darboux system
`∂_v φ = ψ`, `∂_u ψ = φ` on `ℝ × ℝ` (since `∂_v 1 = 0 ≠ 1`). -/
theorem not_isDarbouxSystemSolOn_const_witness :
    ¬ IsDarbouxSystemSolOn 0 (fun _ ↦ 1) (fun _ ↦ 1) 0
      (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (fun _ : ℝ × ℝ ↦ (1 : ℝ)) univ := by
  intro hsol
  have hp := (hsol.2.2 (0, 0) (mem_univ _)).1
  rw [partialSnd_const] at hp
  norm_num at hp

/-- Non-vacuity and non-tautology witness on `ℝ × ℝ`: for the coupled Darboux system
`∂_v φ = ψ`, `∂_u ψ = φ` on `univ`, there exists both a solution and a non-solution. -/
theorem exists_isDarbouxSystemSolOn_and_not :
    (∃ φ ψ : ℝ × ℝ → ℝ, IsDarbouxSystemSolOn 0 (fun _ ↦ 1) (fun _ ↦ 1) 0 φ ψ univ) ∧
    (∃ φ ψ : ℝ × ℝ → ℝ, ¬ IsDarbouxSystemSolOn 0 (fun _ ↦ 1) (fun _ ↦ 1) 0 φ ψ univ) :=
  ⟨⟨_, _, isDarbouxSystemSolOn_exp_witness⟩,
   ⟨_, _, not_isDarbouxSystemSolOn_const_witness⟩⟩

end Witnesses

end PDE

end
