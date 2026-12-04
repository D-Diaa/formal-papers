module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.Viscosity.CrandallIshii

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Sublinear Infinity-Eigenvalue Viscosity Equations and Comparison Principle

This module develops the viscosity theory of the sublinear and linear $\infty$-eigenvalue equations
$$
  \min\{-\Delta_\infty u,\; \|\nabla u\| - \lambda u^\ell\} = 0 \qquad (\lambda > 0,\; \ell \ge 0)
$$
on bounded open subsets $\Omega$ of finite-dimensional real inner product spaces: viscosity
subsolution, supersolution, and solution predicates, strict-touching and closed-semijet bridges,
radial and directional Hessian formulas, automatic $\lambda$-Lipschitz regularity, the strong
minimum principle for viscosity $\infty$-superharmonic functions, and the unconditional
Charro–Peral comparison principle and uniqueness theorem for $0 < \ell < 1$.

## Main declarations

* `TauCeti.PDE.IsSublinearInftySubsolOn`, `TauCeti.PDE.IsSublinearInftySupersolOn`,
  `TauCeti.PDE.IsSublinearInftySolOn`, `TauCeti.PDE.IsInftyEigenSubsolOn`,
  `TauCeti.PDE.IsInftyEigenSupersolOn`, `TauCeti.PDE.IsInftyEigenSolOn`,
  `TauCeti.PDE.isSublinearInftySubsolOn_iff_strict`,
  `TauCeti.PDE.isSublinearInftySupersolOn_iff_strict`,
  `TauCeti.PDE.closedUpperSemijet_sublinearInfty`,
  `TauCeti.PDE.closedLowerSemijet_sublinearInfty`.
* `TauCeti.PDE.iteratedDeriv_two_line_eq_inner_hessianOperator`,
  `TauCeti.PDE.radial_gradient_and_infinityLaplacian`.
* `TauCeti.PDE.lipschitzOnWith_of_isSublinearInftySubsolOn`.
* `TauCeti.PDE.pos_of_inftySuperharmonicOn`, `TauCeti.PDE.pos_of_isSublinearInftySupersolOn`.
* `TauCeti.PDE.sublinearInfty_comparison`, `TauCeti.PDE.sublinearInfty_unique`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

namespace TauCeti.PDE

/-! ### Section 1: Viscosity Predicates and Semijet / Strict-Touching Bridges -/

section ViscosityPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution of $\min\{-\Delta_\infty u,\; \|\nabla u\| - \lambda u^\ell\} \le 0$. -/
def IsSublinearInftySubsolOn (Ω : Set E) (lam ell : ℝ) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
    -infinityLaplacian φ x₀ ≤ 0 ∨ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell ≤ 0

/-- Viscosity supersolution of $\min\{-\Delta_\infty u,\; \|\nabla u\| - \lambda u^\ell\} \ge 0$. -/
def IsSublinearInftySupersolOn (Ω : Set E) (lam ell : ℝ) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
    0 ≤ -infinityLaplacian φ x₀ ∧ 0 ≤ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell

/-- Viscosity solution of $\min\{-\Delta_\infty u,\; \|\nabla u\| - \lambda u^\ell\} = 0$. -/
def IsSublinearInftySolOn (Ω : Set E) (lam ell : ℝ) (u : E → ℝ) : Prop :=
  IsSublinearInftySubsolOn Ω lam ell u ∧ IsSublinearInftySupersolOn Ω lam ell u

/-- Viscosity subsolution of the $\infty$-eigenvalue equation ($\ell = 1$). -/
def IsInftyEigenSubsolOn (Ω : Set E) (lam : ℝ) (u : E → ℝ) : Prop :=
  IsSublinearInftySubsolOn Ω lam 1 u

/-- Viscosity supersolution of the $\infty$-eigenvalue equation ($\ell = 1$). -/
def IsInftyEigenSupersolOn (Ω : Set E) (lam : ℝ) (u : E → ℝ) : Prop :=
  IsSublinearInftySupersolOn Ω lam 1 u

/-- Viscosity solution of the $\infty$-eigenvalue equation ($\ell = 1$). -/
def IsInftyEigenSolOn (Ω : Set E) (lam : ℝ) (u : E → ℝ) : Prop :=
  IsSublinearInftySolOn Ω lam 1 u

/-- Definitional unfolding of `IsSublinearInftySubsolOn`. -/
theorem isSublinearInftySubsolOn_def (Ω : Set E) (lam ell : ℝ) (u : E → ℝ) :
    IsSublinearInftySubsolOn Ω lam ell u =
      (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
        -infinityLaplacian φ x₀ ≤ 0 ∨ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell ≤ 0) := by
  rw [IsSublinearInftySubsolOn]

/-- Definitional unfolding of `IsSublinearInftySupersolOn`. -/
theorem isSublinearInftySupersolOn_def (Ω : Set E) (lam ell : ℝ) (u : E → ℝ) :
    IsSublinearInftySupersolOn Ω lam ell u =
      (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
        0 ≤ -infinityLaplacian φ x₀ ∧ 0 ≤ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell) := by
  rw [IsSublinearInftySupersolOn]

/-- Definitional unfolding of `IsSublinearInftySolOn`. -/
theorem isSublinearInftySolOn_def (Ω : Set E) (lam ell : ℝ) (u : E → ℝ) :
    IsSublinearInftySolOn Ω lam ell u =
      (IsSublinearInftySubsolOn Ω lam ell u ∧ IsSublinearInftySupersolOn Ω lam ell u) := by
  rw [IsSublinearInftySolOn]

/-- Definitional unfolding of `IsInftyEigenSubsolOn`. -/
theorem isInftyEigenSubsolOn_def (Ω : Set E) (lam : ℝ) (u : E → ℝ) :
    IsInftyEigenSubsolOn Ω lam u = IsSublinearInftySubsolOn Ω lam 1 u := by
  rw [IsInftyEigenSubsolOn]

/-- Definitional unfolding of `IsInftyEigenSupersolOn`. -/
theorem isInftyEigenSupersolOn_def (Ω : Set E) (lam : ℝ) (u : E → ℝ) :
    IsInftyEigenSupersolOn Ω lam u = IsSublinearInftySupersolOn Ω lam 1 u := by
  rw [IsInftyEigenSupersolOn]

/-- Definitional unfolding of `IsInftyEigenSolOn`. -/
theorem isInftyEigenSolOn_def (Ω : Set E) (lam : ℝ) (u : E → ℝ) :
    IsInftyEigenSolOn Ω lam u = IsSublinearInftySolOn Ω lam 1 u := by rw [IsInftyEigenSolOn]

@[simp, grind =]
theorem isSublinearInftySubsolOn_iff {Ω : Set E} {lam ell : ℝ} {u : E → ℝ} :
    IsSublinearInftySubsolOn Ω lam ell u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
        -infinityLaplacian φ x₀ ≤ 0 ∨ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell ≤ 0 := by
  rw [isSublinearInftySubsolOn_def]

@[simp, grind =]
theorem isSublinearInftySupersolOn_iff {Ω : Set E} {lam ell : ℝ} {u : E → ℝ} :
    IsSublinearInftySupersolOn Ω lam ell u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
        0 ≤ -infinityLaplacian φ x₀ ∧ 0 ≤ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell := by
  rw [isSublinearInftySupersolOn_def]

@[simp, grind =]
theorem isSublinearInftySolOn_iff {Ω : Set E} {lam ell : ℝ} {u : E → ℝ} :
    IsSublinearInftySolOn Ω lam ell u ↔
      IsSublinearInftySubsolOn Ω lam ell u ∧ IsSublinearInftySupersolOn Ω lam ell u := by
  rw [isSublinearInftySolOn_def]

/-- Linear ($\ell = 1$) characterization of `IsInftyEigenSubsolOn`. -/
@[simp, grind =]
theorem isInftyEigenSubsolOn_iff {Ω : Set E} {lam : ℝ} {u : E → ℝ} :
    IsInftyEigenSubsolOn Ω lam u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
        -infinityLaplacian φ x₀ ≤ 0 ∨ ‖∇ φ x₀‖ - lam * φ x₀ ≤ 0 := by
  simp only [isInftyEigenSubsolOn_def, isSublinearInftySubsolOn_iff, Real.rpow_one]

/-- Linear ($\ell = 1$) characterization of `IsInftyEigenSupersolOn`. -/
@[simp, grind =]
theorem isInftyEigenSupersolOn_iff {Ω : Set E} {lam : ℝ} {u : E → ℝ} :
    IsInftyEigenSupersolOn Ω lam u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
        0 ≤ -infinityLaplacian φ x₀ ∧ 0 ≤ ‖∇ φ x₀‖ - lam * φ x₀ := by
  simp only [isInftyEigenSupersolOn_def, isSublinearInftySupersolOn_iff, Real.rpow_one]

@[simp, grind =]
theorem isInftyEigenSolOn_iff {Ω : Set E} {lam : ℝ} {u : E → ℝ} :
    IsInftyEigenSolOn Ω lam u ↔
      IsInftyEigenSubsolOn Ω lam u ∧ IsInftyEigenSupersolOn Ω lam u := by
  rw [isInftyEigenSolOn_def, isSublinearInftySolOn_iff, isInftyEigenSubsolOn_def,
    isInftyEigenSupersolOn_def]

/-- Restriction of a subsolution to an open subset. -/
theorem IsSublinearInftySubsolOn.mono_open {Ω U : Set E} {lam ell : ℝ} {u : E → ℝ}
    (hu : IsSublinearInftySubsolOn Ω lam ell u) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsSublinearInftySubsolOn U lam ell u := fun x₀ hx₀ φ hφ ht ↦ by
  rw [touchesFromAboveOn_iff, hU.nhdsWithin_eq hx₀] at ht
  exact hu x₀ (hsub hx₀) φ hφ
    (touchesFromAboveOn_iff.mpr ⟨hsub hx₀, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Restriction of a supersolution to an open subset. -/
theorem IsSublinearInftySupersolOn.mono_open {Ω U : Set E} {lam ell : ℝ} {u : E → ℝ}
    (hu : IsSublinearInftySupersolOn Ω lam ell u) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsSublinearInftySupersolOn U lam ell u := fun x₀ hx₀ φ hφ ht ↦ by
  rw [touchesFromBelowOn_iff, hU.nhdsWithin_eq hx₀] at ht
  exact hu x₀ (hsub hx₀) φ hφ
    (touchesFromBelowOn_iff.mpr ⟨hsub hx₀, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Global continuous degenerate-elliptic operator
$F(x, r, p, X) = \min\{-\langle X p, p\rangle,\; \|p\| - \lambda \max(r, 0)^\ell\}$. -/
private def sublinearInftyOp (lam ell : ℝ) (_ : E) (r : ℝ) (p : E) (X : E →L[ℝ] E) : ℝ :=
  min (-⟪X p, p⟫_ℝ) (‖p‖ - lam * (max r 0) ^ ell)

omit [CompleteSpace E] in
private lemma continuous_sublinearInftyOp (lam : ℝ) {ell : ℝ} (hell : 0 ≤ ell) :
    Continuous (fun q : E × ℝ × E × (E →L[ℝ] E) ↦
      sublinearInftyOp lam ell q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  (((isBoundedBilinearMap_apply.continuous.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).inner
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).neg).min
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).norm.sub
      (continuous_const.mul
        (((continuous_fst.comp continuous_snd).max continuous_const).rpow_const
          fun _ ↦ Or.inr hell)))

/-- Equivalence of `IsSublinearInftySubsolOn` with strict touching by $C^2$ test functions. -/
theorem isSublinearInftySubsolOn_iff_strict {Ω : Set E} {lam ell : ℝ} {u : E → ℝ} :
    IsSublinearInftySubsolOn Ω lam ell u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → StrictTouchesFromAboveOn Ω u φ x₀ →
        -infinityLaplacian φ x₀ ≤ 0 ∨ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell ≤ 0 := by
  rw [isSublinearInftySubsolOn_iff]
  refine ⟨fun h x₀ hx₀ φ hφ ht ↦ h x₀ hx₀ φ hφ ht.touchesFromAboveOn, fun h x₀ hx₀ φ hφ ht ↦ ?_⟩
  by_cases h2 : ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell ≤ 0
  · exact Or.inr h2
  · left; have hjet := mem_upperSemijet_of_touchesFromAboveOn hφ ht
    have hval : u x₀ = φ x₀ := (touchesFromAboveOn_iff.mp ht).2.1
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (‖∇ φ x₀‖ ^ 2 + 1)
    obtain ⟨hψ_cd, hψ_st, hψ_grad, hψ_hess⟩ :=
      strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hjet (by positivity : 0 < δ)
    have hres := h x₀ hx₀ _ (hψ_cd.contDiffAt.of_le (by simp)) hψ_st
    rw [hψ_grad, show u x₀ + ⟪∇ φ x₀, x₀ - x₀⟫_ℝ + (1 / 2 : ℝ) *
      ⟪(hessianOperator φ x₀ + δ • ContinuousLinearMap.id ℝ E) (x₀ - x₀), x₀ - x₀⟫_ℝ = φ x₀ by
      simp [hval]] at hres
    have h1 := hres.resolve_right h2; rw [infinityLaplacian_def, hψ_hess, hψ_grad] at h1
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, ← infinityLaplacian_def] at h1
    have hmul : δ * ‖∇ φ x₀‖ ^ 2 ≤ ε := by
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- Equivalence of `IsSublinearInftySupersolOn` with strict touching by $C^2$ test functions. -/
theorem isSublinearInftySupersolOn_iff_strict {Ω : Set E} {lam ell : ℝ} {u : E → ℝ} :
    IsSublinearInftySupersolOn Ω lam ell u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → StrictTouchesFromBelowOn Ω u φ x₀ →
        0 ≤ -infinityLaplacian φ x₀ ∧ 0 ≤ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell := by
  rw [isSublinearInftySupersolOn_iff]
  refine ⟨fun h x₀ hx₀ φ hφ ht ↦ h x₀ hx₀ φ hφ ht.touchesFromBelowOn, fun h x₀ hx₀ φ hφ ht ↦ ?_⟩
  have hjet := mem_lowerSemijet_of_touchesFromBelowOn hφ ht
  have hval : u x₀ = φ x₀ := (touchesFromBelowOn_iff.mp ht).2.1
  have hδ : ∀ δ : ℝ, 0 < δ → 0 ≤ -infinityLaplacian φ x₀ + δ * ‖∇ φ x₀‖ ^ 2 ∧
      0 ≤ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell := fun δ hδ ↦ by
    obtain ⟨hψ_cd, hψ_st, hψ_grad, hψ_hess⟩ :=
      strictTouchesFromBelowOn_quadratic_of_mem_lowerSemijet hjet hδ
    have hres := h x₀ hx₀ _ (hψ_cd.contDiffAt.of_le (by simp)) hψ_st
    rw [hψ_grad, show u x₀ + ⟪∇ φ x₀, x₀ - x₀⟫_ℝ + (1 / 2 : ℝ) *
      ⟪(hessianOperator φ x₀ - δ • ContinuousLinearMap.id ℝ E) (x₀ - x₀), x₀ - x₀⟫_ℝ = φ x₀ by
      simp [hval]] at hres
    have h1 := hres.1; rw [infinityLaplacian_def, hψ_hess, hψ_grad] at h1
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, ← infinityLaplacian_def] at h1
    exact ⟨by linarith, hres.2⟩
  refine ⟨by
    have hle : infinityLaplacian φ x₀ ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      set δ : ℝ := ε / (‖∇ φ x₀‖ ^ 2 + 1); have h1 := (hδ δ (by positivity)).1
      have hmul : δ * ‖∇ φ x₀‖ ^ 2 ≤ ε := by
        dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    linarith, (hδ 1 zero_lt_one).2⟩

/-- Closed upper semijet bridge for sublinear $\infty$-eigenvalue subsolutions ($\ell \ge 0$,
$u \ge 0$ on $\Omega$). -/
theorem closedUpperSemijet_sublinearInfty {Ω : Set E} {lam ell : ℝ} (hell : 0 ≤ ell)
    {u : E → ℝ} (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x) (hsub : IsSublinearInftySubsolOn Ω lam ell u)
    {x p : E} {X : E →L[ℝ] E} (hq : (p, X) ∈ closedUpperSemijet Ω u x) :
    -⟪X p, p⟫_ℝ ≤ 0 ∨ ‖p‖ - lam * (u x) ^ ell ≤ 0 := by
  have hx : x ∈ Ω := (mem_closedUpperSemijet_iff.mp hq).1
  have h14 := (tfae_viscositySubsolution (Ω := Ω) (u := u) (F := sublinearInftyOp lam ell)
    (continuous_sublinearInftyOp lam hell)).out 1 4
  have hcl := h14.mp (fun y hy φ hφ ht ↦ by
    have hval : φ y = u y := (touchesFromAboveOn_iff.mp ht).2.1.symm
    rw [sublinearInftyOp, min_le_iff, max_eq_left (hu_nonneg y hy), ← hval, ← infinityLaplacian_def]
    exact isSublinearInftySubsolOn_iff.mp hsub y hy φ hφ ht) x hx p X hq
  rwa [sublinearInftyOp, min_le_iff, max_eq_left (hu_nonneg x hx)] at hcl

/-- Closed lower semijet bridge for sublinear $\infty$-eigenvalue supersolutions ($\ell \ge 0$,
$u \ge 0$ on $\Omega$). -/
theorem closedLowerSemijet_sublinearInfty {Ω : Set E} {lam ell : ℝ} (hell : 0 ≤ ell)
    {u : E → ℝ} (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x) (hsup : IsSublinearInftySupersolOn Ω lam ell u)
    {x p : E} {Y : E →L[ℝ] E} (hq : (p, Y) ∈ closedLowerSemijet Ω u x) :
    0 ≤ -⟪Y p, p⟫_ℝ ∧ 0 ≤ ‖p‖ - lam * (u x) ^ ell := by
  have hx : x ∈ Ω := (mem_closedLowerSemijet_iff.mp hq).1
  have h14 := (tfae_viscositySupersolution (Ω := Ω) (u := u) (F := sublinearInftyOp lam ell)
    (continuous_sublinearInftyOp lam hell)).out 1 4
  have hcl := h14.mp (fun y hy φ hφ ht ↦ by
    have hval : φ y = u y := (touchesFromBelowOn_iff.mp ht).2.1.symm
    rw [sublinearInftyOp, le_min_iff, max_eq_left (hu_nonneg y hy), ← hval, ← infinityLaplacian_def]
    exact isSublinearInftySupersolOn_iff.mp hsup y hy φ hφ ht) x hx p Y hq
  rwa [sublinearInftyOp, le_min_iff, max_eq_left (hu_nonneg x hx)] at hcl

end ViscosityPredicates

/-! ### Section 2: Radial Calculus Helpers and Automatic Lipschitz Regularity -/

section RadialHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Second derivative of a $C^2$ function along a straight line $t \mapsto x_0 + t v$ equals
$\langle D^2 \varphi(x_0) v, v\rangle$. -/
theorem iteratedDeriv_two_line_eq_inner_hessianOperator {φ : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) (v : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ φ (x₀ + t • v)) 0 = ⟪hessianOperator φ x₀ v, v⟫_ℝ := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x₀
  have hd1_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ ↦ φ (x₀ + s • v)) t = ⟪∇ φ (x₀ + t • v), v⟫_ℝ := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x₀ + s • v) 0 := by fun_prop
    have hφ_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ φ y :=
      (hφ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hcont.eventually (by simpa using hφ_ev)] with t ht
    have hc : HasDerivAt (fun s : ℝ ↦ φ (x₀ + s • v)) (fderiv ℝ φ (x₀ + t • v) v) t :=
      ht.hasFDerivAt.comp_hasDerivAt t (hline t)
    rw [hc.deriv, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hd_grad : HasFDerivAt (∇ φ) (hessianOperator φ x₀) x₀ := by
    have hcd1 : ContDiffAt ℝ 1 (∇ φ) x₀ :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x₀
        (hφ.fderiv_right (m := 1) (by norm_num))
    rw [← TauCeti.fderiv_gradient]; exact (hcd1.differentiableAt one_ne_zero).hasFDerivAt
  have hd2 : HasDerivAt (fun t : ℝ ↦ ⟪∇ φ (x₀ + t • v), v⟫_ℝ)
      ⟪hessianOperator φ x₀ v, v⟫_ℝ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ∇ φ (x₀ + t • v)) (hessianOperator φ x₀ v) 0 := by
      have hfd : HasFDerivAt (∇ φ) (hessianOperator φ x₀) (x₀ + (0 : ℝ) • v) := by
        simpa using hd_grad
      exact hfd.comp_hasDerivAt 0 (hline 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ (innerSL ℝ v) (∇ φ (x₀ + t • v)))
        ((innerSL ℝ v) (hessianOperator φ x₀ v)) 0 :=
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
    simpa only [innerSL_apply_apply, real_inner_comm] using h2
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hd1_ev, hd2.deriv]

/-- Gradient and infinity Laplacian of $x \mapsto f(\|x - y\|)$ at $x_0 \neq y$. -/
theorem radial_gradient_and_infinityLaplacian {f : ℝ → ℝ} {x₀ y : E} (hne : x₀ ≠ y)
    (hf : ContDiffAt ℝ 2 f ‖x₀ - y‖) :
    ContDiffAt ℝ 2 (fun x : E ↦ f ‖x - y‖) x₀ ∧
      ∇ (fun x : E ↦ f ‖x - y‖) x₀ = deriv f ‖x₀ - y‖ • (‖x₀ - y‖⁻¹ • (x₀ - y)) ∧
      infinityLaplacian (fun x : E ↦ f ‖x - y‖) x₀ =
        (deriv f ‖x₀ - y‖) ^ 2 * iteratedDeriv 2 f ‖x₀ - y‖ := by
  set r : ℝ := ‖x₀ - y‖; have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set e : E := r⁻¹ • (x₀ - y)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hcomp_cd : ContDiffAt ℝ 2 (fun x : E ↦ f ‖x - y‖) x₀ :=
    hf.comp x₀ ((contDiffAt_norm ℝ (sub_ne_zero.mpr hne)).comp x₀
      (contDiffAt_id.sub contDiffAt_const))
  have hnorm_fderiv : HasFDerivAt (fun x : E ↦ ‖x - y‖) (innerSL ℝ e) x₀ := by
    have h1 := (hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hne)).comp x₀
      ((hasFDerivAt_id x₀).sub_const y)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [e, r])
  have hgrad : ∇ (fun x : E ↦ f ‖x - y‖) x₀ = deriv f r • e :=
    (hasGradientAt_iff_hasFDerivAt.mpr
      (((hf.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt x₀
        hnorm_fderiv).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply]))).gradient
  have hline_ev : (fun t : ℝ ↦ f ‖(x₀ + t • e) - y‖) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ f (r + t) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) one_pos] with t ht
    have hvec : (x₀ + t • e) - y = (r + t) • e := by
      have hx₀y : x₀ - y = r • e := by simp [e, smul_smul, mul_inv_cancel₀ hr.ne']
      rw [add_sub_right_comm, hx₀y, ← add_smul]
    rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), he_norm, mul_one]
  have hhess_ee : ⟪hessianOperator (fun x : E ↦ f ‖x - y‖) x₀ e, e⟫_ℝ = iteratedDeriv 2 f r := by
    rw [← iteratedDeriv_two_line_eq_inner_hessianOperator hcomp_cd e,
      Filter.EventuallyEq.iteratedDeriv_eq 2 hline_ev]
    simpa [add_zero] using congrFun (iteratedDeriv_comp_const_add 2 f r) 0
  refine ⟨hcomp_cd, hgrad, ?_⟩
  rw [infinityLaplacian_def, hgrad, map_smul, real_inner_smul_left, real_inner_smul_right, hhess_ee]
  ring

end RadialHelpers

section AutomaticLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma nonneg_closure_of_nonneg_open {Ω : Set E} {u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) (h0 : ∀ x ∈ Ω, 0 ≤ u x) :
    ∀ x ∈ closure Ω, 0 ≤ u x := fun x hx ↦ by
  by_contra hneg; push Not at hneg
  obtain ⟨U, hU_sub, hU_open, hxU⟩ :=
    _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ((hu x hx).eventually (Iio_mem_nhds hneg)))
  obtain ⟨z, hzU, hzΩ⟩ := mem_closure_iff.mp hx U hU_open hxU
  linarith [hU_sub hzU (subset_closure hzΩ), h0 z hzΩ]

/-- Automatic $\lambda$-Lipschitz regularity on $\overline{\Omega}$ for normalized sublinear
$\infty$-eigenvalue subsolutions ($0 \le u \le 1$ on $\Omega$, $u \le 0$ on $\partial\Omega$). -/
theorem lipschitzOnWith_of_isSublinearInftySubsolOn {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : IsBounded Ω) {lam ell : ℝ} (hlam : 0 ≤ lam) (hell : 0 ≤ ell) {u : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_range : ∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ 1)
    (hu_bdry : ∀ x ∈ frontier Ω, u x ≤ 0) (hsub : IsSublinearInftySubsolOn Ω lam ell u) :
    LipschitzOnWith (Real.toNNReal lam) u (closure Ω) := by
  have hu_cl0 := nonneg_closure_of_nonneg_open hu_cont fun x hx ↦ (hu_range x hx).1
  have hu_bdry_eq : ∀ x ∈ frontier Ω, u x = 0 := fun x hx ↦
    le_antisymm (hu_bdry x hx) (hu_cl0 x hx.1)
  have hM_bound : ∀ y ∈ closure Ω, ∀ M > lam, ∀ x ∈ closure Ω, u x - u y ≤ M * ‖x - y‖ := by
    intro y hy M hM
    set D : ℝ := Metric.diam (closure Ω); have hD0 : 0 ≤ D := Metric.diam_nonneg
    have hdist_le : ∀ x ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx ↦
      dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hΩ_bdd.closure hx hy
    have hδ_bound : ∀ δ : ℝ, 0 < δ → 2 * δ * D < M - lam →
        ∀ x ∈ closure Ω, u x ≤ u y + M * ‖x - y‖ - δ * ‖x - y‖ ^ 2 := by
      intro δ hδ hδD; set φ : E → ℝ := fun x ↦ u y + M * ‖x - y‖ - δ * ‖x - y‖ ^ 2
      obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn ⟨y, hy⟩
        (hu_cont.sub (by fun_prop : Continuous φ).continuousOn)
      by_contra hnot; push Not at hnot; obtain ⟨x₁, hx₁_cl, hx₁_gt⟩ := hnot
      have hmax_pos : 0 < u x₀ - φ x₀ := lt_of_lt_of_le (sub_pos.mpr hx₁_gt) (hx₀_max hx₁_cl)
      have hx₀_ne : x₀ ≠ y := by rintro rfl; simp [φ] at hmax_pos
      have hx₀_Ω : x₀ ∈ Ω := by
        rw [← hΩ_open.interior_eq]; by_contra hni
        have h1 := hu_bdry_eq x₀ ⟨hx₀_cl, hni⟩
        have hφ0 : 0 ≤ φ x₀ := by
          rw [show φ x₀ = u y + ‖x₀ - y‖ * (M - δ * ‖x₀ - y‖) by dsimp [φ]; ring]
          exact add_nonneg (hu_cl0 y hy)
            (mul_nonneg (norm_nonneg _) (by nlinarith [hdist_le x₀ hx₀_cl, hδD, hlam]))
        linarith
      set f : ℝ → ℝ := fun r ↦ u y + M * r - δ * r ^ 2 + (u x₀ - φ x₀)
      have hf_d1 : ∀ r : ℝ, deriv f r = M - 2 * δ * r := fun r ↦
        (show (0 : ℝ) + M * 1 - δ * (((2 : ℕ) : ℝ) * r ^ (2 - 1)) + 0 = M - 2 * δ * r by
          push_cast; ring) ▸ ((((hasDerivAt_const r (u y)).add ((hasDerivAt_id' r).const_mul M)).sub
          ((hasDerivAt_pow 2 r).const_mul δ)).add (hasDerivAt_const r (u x₀ - φ x₀))) |>.deriv
      have hf_d2 : iteratedDeriv 2 f ‖x₀ - y‖ = -2 * δ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          show deriv f = fun r ↦ M - 2 * δ * r from funext hf_d1]
        exact (show (0 : ℝ) - (2 * δ) * 1 = -2 * δ by ring) ▸ ((hasDerivAt_const ‖x₀ - y‖ M).sub
          ((hasDerivAt_id' ‖x₀ - y‖).const_mul (2 * δ))) |>.deriv
      set ψ : E → ℝ := fun x ↦ f ‖x - y‖
      obtain ⟨hψ_cd, hψ_grad, hψ_inf⟩ := radial_gradient_and_infinityLaplacian hx₀_ne
        ((by fun_prop : ContDiff ℝ ⊤ f).contDiffAt.of_le (by simp))
      have hψ_touch : TouchesFromAboveOn Ω u ψ x₀ := touchesFromAboveOn_iff.mpr
        ⟨hx₀_Ω, by simp [ψ, f, φ], eventually_nhdsWithin_of_forall fun z hz ↦ by
          have hm : u z - φ z ≤ u x₀ - φ x₀ := hx₀_max (subset_closure hz)
          dsimp only [ψ, f, φ] at hm ⊢; linarith⟩
      have hgrad_pos : lam < M - 2 * δ * ‖x₀ - y‖ := by nlinarith [hdist_le x₀ hx₀_cl, hδD]
      have hgrad_norm : ‖∇ ψ x₀‖ = M - 2 * δ * ‖x₀ - y‖ := by
        rw [hψ_grad, hf_d1, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₀_ne)), mul_one]
      have hpow : (ψ x₀) ^ ell ≤ 1 := by
        rw [show ψ x₀ = u x₀ by simp [ψ, f, φ]]
        exact Real.rpow_le_one (hu_range x₀ hx₀_Ω).1 (hu_range x₀ hx₀_Ω).2 hell
      rcases isSublinearInftySubsolOn_iff.mp hsub x₀ hx₀_Ω ψ hψ_cd hψ_touch with h1 | h2
      · rw [hψ_inf, hf_d1, hf_d2] at h1
        nlinarith [sq_pos_of_pos (by linarith : 0 < M - 2 * δ * ‖x₀ - y‖)]
      · rw [hgrad_norm] at h2; nlinarith
    intro x hx; by_contra hlt; push Not at hlt
    set gap : ℝ := u x - (u y + M * ‖x - y‖); have hgap : 0 < gap := sub_pos.mpr (by linarith)
    set δ : ℝ := min ((M - lam) / (4 * D + 1)) (gap / (2 * (D ^ 2 + 1)))
    have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr hM) (by positivity))
      (div_pos hgap (by positivity))
    have hδD : 2 * δ * D < M - lam := by
      have h1 : 2 * δ * D ≤ 2 * ((M - lam) / (4 * D + 1)) * D := by gcongr; exact min_le_left _ _
      have h2 : 2 * ((M - lam) / (4 * D + 1)) * D < M - lam := by
        rw [mul_comm 2, mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr hM]
      linarith
    have hle := hδ_bound δ hδ_pos hδD x hx
    have hδx : δ * ‖x - y‖ ^ 2 < gap := by
      have h1 : δ * ‖x - y‖ ^ 2 ≤ gap / (2 * (D ^ 2 + 1)) * (D ^ 2 + 1) := mul_le_mul
        (min_le_right _ _) (by linarith [pow_le_pow_left₀ (norm_nonneg _) (hdist_le x hx) 2])
        (sq_nonneg _) (by positivity)
      have h2 : gap / (2 * (D ^ 2 + 1)) * (D ^ 2 + 1) = gap / 2 := by field_simp
      linarith [half_lt_self hgap]
    dsimp only [gap] at hδx; linarith [mul_nonneg hδ_pos.le (sq_nonneg ‖x - y‖)]
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal lam hlam]
  have hle_xy : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, u a - u b ≤ lam * ‖a - b‖ := fun a ha b hb ↦ by
    by_contra hgt; push Not at hgt; by_cases hab : a = b
    · subst hab; simp at hgt
    · have hn : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hdiv : lam < (u a - u b) / ‖a - b‖ := (lt_div_iff₀ hn).mpr hgt
      set M : ℝ := (lam + (u a - u b) / ‖a - b‖) / 2
      linarith [(lt_div_iff₀ hn).mp (show M < (u a - u b) / ‖a - b‖ by dsimp [M]; linarith),
        hM_bound b hb M (by dsimp [M]; linarith) a ha]
  exact abs_le.mpr
    ⟨by have h := hle_xy y hy x hx; rw [norm_sub_rev] at h; linarith, hle_xy x hx y hy⟩

end AutomaticLipschitz

/-! ### Section 3: Strong Minimum Principle for $\infty$-Superharmonic Functions -/

section StrongMinimumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strong minimum principle for continuous nonnegative viscosity $\infty$-superharmonic functions
on an open preconnected set $\Omega$. -/
theorem pos_of_inftySuperharmonicOn {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) {u : E → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x) (hu_pos : ∃ x ∈ Ω, 0 < u x)
    (hsup : ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
      0 ≤ -infinityLaplacian φ x₀) :
    ∀ x ∈ Ω, 0 < u x := by
  by_cases hsub : Subsingleton E
  · obtain ⟨x_p, _, hux_p⟩ := hu_pos; intro x _; rwa [Subsingleton.elim x x_p]
  have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  set Z : Set E := {x ∈ Ω | u x = 0}; set P : Set E := {x ∈ Ω | 0 < u x}
  have hP_open : IsOpen P := isOpen_iff_mem_nhds.mpr fun x hx ↦
    Filter.inter_mem (hΩ_open.mem_nhds hx.1)
      (hΩ_open.nhdsWithin_eq hx.1 ▸ (hu_cont x hx.1).eventually (Ioi_mem_nhds hx.2))
  by_contra hnot; push Not at hnot; obtain ⟨z_bad, hz_bad_Ω, hz_bad_le⟩ := hnot
  have hZ_ne : Z.Nonempty := ⟨z_bad, hz_bad_Ω, le_antisymm hz_bad_le (hu_nonneg z_bad hz_bad_Ω)⟩
  have hbdry_pt : ∃ z₀ ∈ Z, z₀ ∈ closure P := by
    by_contra hnone; push Not at hnone
    obtain ⟨x_p, hx_p, hux_p⟩ := hu_pos; obtain ⟨z, hz⟩ := hZ_ne
    obtain ⟨w, _, hwP, hwC⟩ := hΩ_conn P (closure P)ᶜ hP_open isClosed_closure.isOpen_compl
      (fun x hx ↦ (eq_or_lt_of_le (hu_nonneg x hx)).elim
        (fun h0 ↦ Or.inr (hnone x ⟨hx, h0.symm⟩)) (fun hp ↦ Or.inl ⟨hx, hp⟩))
      ⟨x_p, hx_p, hx_p, hux_p⟩ ⟨z, hz.1, hnone z hz⟩
    exact hwC (subset_closure hwP)
  obtain ⟨z₀, hz₀_Z, hz₀_clP⟩ := hbdry_pt
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀_Z.1
  set r₀ : ℝ := ε₀ / 4; have hr₀_pos : 0 < r₀ := by positivity
  obtain ⟨x₁, hx₁_P, hx₁_ball⟩ := Metric.mem_closure_iff.mp hz₀_clP r₀ hr₀_pos
  have hx₁_dist : dist x₁ z₀ < r₀ := by simpa [dist_comm] using hx₁_ball
  have hball1_sub : closedBall x₁ (2 * r₀) ⊆ Ω := fun x hx ↦ by
    apply hε₀_sub; rw [mem_ball]
    have h1 := dist_triangle x x₁ z₀; have h2 := mem_closedBall.mp hx
    dsimp only [r₀] at *; linarith
  set K : Set E := Z ∩ closedBall x₁ (2 * r₀)
  have hK_closed : IsClosed K := isSeqClosed_iff_isClosed.mp fun xs x hxs hx_lim ↦ by
    have hx_cb := isClosed_closedBall.mem_of_tendsto hx_lim (.of_forall fun n ↦ (hxs n).2)
    have hx_Ω := hball1_sub hx_cb
    exact ⟨⟨hx_Ω, tendsto_nhds_unique
      (((hu_cont x hx_Ω).continuousAt (hΩ_open.mem_nhds hx_Ω)).tendsto.comp hx_lim)
      (tendsto_const_nhds.congr fun n ↦ ((hxs n).1.2).symm)⟩, hx_cb⟩
  have hz₀_K : z₀ ∈ K := ⟨hz₀_Z, mem_closedBall.mpr (by rw [dist_comm]; linarith)⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x₁ (2 * r₀)).of_isClosed_subset hK_closed inter_subset_right
  obtain ⟨x₀, hx₀_K, hx₀_min⟩ :=
    hK_comp.exists_isMinOn ⟨z₀, hz₀_K⟩ (continuous_id.dist continuous_const).continuousOn
  set R : ℝ := dist x₀ x₁
  have hR_lt : R < r₀ := lt_of_le_of_lt (hx₀_min hz₀_K) (by simpa [dist_comm] using hx₁_dist)
  have hR_pos : 0 < R := dist_pos.mpr fun heq ↦ by linarith [heq ▸ hx₀_K.1.2, hx₁_P.2]
  have hsphere_ne : (sphere x₁ (R / 2)).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvn := norm_pos_iff.mpr hv
    refine ⟨x₁ + ((R / 2) / ‖v‖) • v, ?_⟩
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
  have hsphere_Ω : sphere x₁ (R / 2) ⊆ Ω := fun x hx ↦
    hball1_sub (mem_closedBall.mpr (by linarith [mem_sphere.mp hx, hR_lt]))
  obtain ⟨y_m, hy_m_sph, hy_m_min⟩ :=
    (isCompact_sphere x₁ (R / 2)).exists_isMinOn hsphere_ne (hu_cont.mono hsphere_Ω)
  set m₀ : ℝ := u y_m
  have hm₀_pos : 0 < m₀ := by
    have hy_cb : y_m ∈ closedBall x₁ (2 * r₀) :=
      mem_closedBall.mpr (by linarith [mem_sphere.mp hy_m_sph, hR_lt])
    refine lt_of_le_of_ne (hu_nonneg y_m (hball1_sub hy_cb)) fun h0 ↦ ?_
    have hle : R ≤ dist y_m x₁ := hx₀_min ⟨⟨hball1_sub hy_cb, h0.symm⟩, hy_cb⟩
    linarith [mem_sphere.mp hy_m_sph]
  set α : ℝ := 3 / R ^ 2; have hα_pos : 0 < α := by positivity
  set denom : ℝ := Real.exp (-α * (R / 2) ^ 2) - Real.exp (-α * R ^ 2)
  have hdenom_pos : 0 < denom :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [show (R / 2) ^ 2 < R ^ 2 by nlinarith]))
  set c : ℝ := m₀ / denom; have hc_pos : 0 < c := div_pos hm₀_pos hdenom_pos
  set f : ℝ → ℝ := fun r ↦ c * (Real.exp (-α * r ^ 2) - Real.exp (-α * R ^ 2))
  set φ : E → ℝ := fun x ↦ f ‖x - x₁‖
  have harg : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ -α * t ^ 2) (-2 * α * r) r := fun r ↦
    (show -α * (((2 : ℕ) : ℝ) * r ^ (2 - 1)) = -2 * α * r by push_cast; ring) ▸
      (hasDerivAt_pow 2 r).const_mul (-α)
  have hf_d1 : ∀ r : ℝ, deriv f r = c * (-2 * α * r) * Real.exp (-α * r ^ 2) := fun r ↦
    (show c * (Real.exp (-α * r ^ 2) * (-2 * α * r) - 0) =
      c * (-2 * α * r) * Real.exp (-α * r ^ 2) by ring) ▸
      (((harg r).exp).sub (hasDerivAt_const r (Real.exp (-α * R ^ 2)))).const_mul c |>.deriv
  have hf_d2 : ∀ r : ℝ, iteratedDeriv 2 f r =
      2 * α * c * (2 * α * r ^ 2 - 1) * Real.exp (-α * r ^ 2) := fun r ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv f = fun t ↦ c * (-2 * α * t) * Real.exp (-α * t ^ 2) from funext hf_d1]
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (-2 * α * t)) (c * (-2 * α)) r :=
      (show c * (-2 * α * 1) = c * (-2 * α) by ring) ▸
        ((hasDerivAt_id' r).const_mul (-2 * α)).const_mul c
    exact (show c * (-2 * α) * Real.exp (-α * r ^ 2) +
      c * (-2 * α * r) * (Real.exp (-α * r ^ 2) * (-2 * α * r)) =
      2 * α * c * (2 * α * r ^ 2 - 1) * Real.exp (-α * r ^ 2) by ring) ▸
      (hlin.mul (harg r).exp) |>.deriv
  have hφ_neg_inf : ∀ x : E, R / 2 ≤ ‖x - x₁‖ →
      ContDiffAt ℝ 2 φ x ∧ -infinityLaplacian φ x < 0 := fun x hx ↦ by
    obtain ⟨hcd, _, hinf⟩ := radial_gradient_and_infinityLaplacian
      (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
      ((by fun_prop : ContDiff ℝ ⊤ f).contDiffAt.of_le (by simp))
    refine ⟨hcd, ?_⟩; rw [hinf, hf_d1, hf_d2]
    have hd1_sq : 0 < (c * (-2 * α * ‖x - x₁‖) * Real.exp (-α * ‖x - x₁‖ ^ 2)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hc_pos.ne' (by nlinarith)) (Real.exp_pos _).ne')
    have hα_mul : 2 * α * (R / 2) ^ 2 = 3 / 2 := by dsimp only [α]; field_simp [hR_pos.ne']
    have hcurv : 0 < 2 * α * ‖x - x₁‖ ^ 2 - 1 := by
      nlinarith [show (R / 2) ^ 2 ≤ ‖x - x₁‖ ^ 2 by nlinarith]
    linarith [mul_pos hd1_sq (mul_pos (mul_pos (mul_pos (mul_pos two_pos hα_pos) hc_pos) hcurv)
      (Real.exp_pos (-α * ‖x - x₁‖ ^ 2)))]
  set A : Set E := closedBall x₁ R \ ball x₁ (R / 2)
  have hA_sub_Ω : A ⊆ Ω := fun x hx ↦
    hball1_sub (mem_closedBall.mpr (by linarith [mem_closedBall.mp hx.1, hR_lt]))
  have hA_le : ∀ x ∈ A, φ x ≤ u x := by
    obtain ⟨x_m, hx_m_A, hx_m_min⟩ := ((isCompact_closedBall x₁ R).diff isOpen_ball).exists_isMinOn
      ⟨x₀, mem_closedBall.mpr le_rfl, by rw [mem_ball]; linarith⟩
      ((hu_cont.mono hA_sub_Ω).sub (by fun_prop : Continuous φ).continuousOn)
    by_contra hnot; push Not at hnot; obtain ⟨x_b, hx_b_A, hx_b_lt⟩ := hnot
    have hmin_neg : u x_m - φ x_m < 0 := lt_of_le_of_lt (hx_m_min hx_b_A) (sub_neg.mpr hx_b_lt)
    have hnorm_le : ‖x_m - x₁‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp hx_m_A.1
    have hnorm_ge : R / 2 ≤ ‖x_m - x₁‖ := by simpa [dist_eq_norm, mem_ball, not_lt] using hx_m_A.2
    have hnorm_gt : R / 2 < ‖x_m - x₁‖ := lt_of_le_of_ne hnorm_ge fun heq ↦ by
      have h1 : φ x_m = m₀ := by
        dsimp only [φ, f, c]; rw [← heq]; exact div_mul_cancel₀ _ hdenom_pos.ne'
      have h2 : m₀ ≤ u x_m := hy_m_min (by rw [mem_sphere, dist_eq_norm, ← heq])
      linarith
    have hnorm_lt : ‖x_m - x₁‖ < R := lt_of_le_of_ne hnorm_le fun heq ↦ by
      have h1 : φ x_m = 0 := by simp [φ, f, heq]
      linarith [hu_nonneg x_m (hA_sub_Ω hx_m_A)]
    obtain ⟨hφ_cd, hφ_inf⟩ := hφ_neg_inf x_m hnorm_ge
    have hres := hsup x_m (hA_sub_Ω hx_m_A) (fun z ↦ φ z + (u x_m - φ x_m))
      (hφ_cd.add contDiffAt_const) (touchesFromBelowOn_iff.mpr ⟨hA_sub_Ω hx_m_A, by ring, by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds
          ⟨by rw [mem_ball, dist_eq_norm]; exact hnorm_lt,
           by rw [mem_closedBall, dist_eq_norm, not_le]; exact hnorm_gt⟩)] with z hz
        have hle : u x_m - φ x_m ≤ u z - φ z :=
          hx_m_min ⟨ball_subset_closedBall hz.1, fun hb ↦ hz.2 (ball_subset_closedBall hb)⟩
        linarith⟩)
    rw [infinityLaplacian_add_const] at hres; linarith
  have hx₀_norm : ‖x₀ - x₁‖ = R := (dist_eq_norm x₀ x₁).symm
  obtain ⟨hφ_cd₀, hφ_inf₀⟩ := hφ_neg_inf x₀ (by linarith)
  have hres := hsup x₀ hx₀_K.1.1 φ hφ_cd₀ (touchesFromBelowOn_iff.mpr
    ⟨hx₀_K.1.1, by simp [φ, f, hx₀_norm, hx₀_K.1.2], by
      have hx₀_out : x₀ ∈ (closedBall x₁ (R / 2))ᶜ := by
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, hx₀_norm, not_le]; linarith
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hx₀_out)] with z hzΩ hz_out
      have hge : R / 2 < ‖z - x₁‖ := by
        simpa [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using hz_out
      by_cases hleR : ‖z - x₁‖ ≤ R
      · exact hA_le z ⟨by rw [mem_closedBall, dist_eq_norm]; exact hleR,
          by rw [mem_ball, dist_eq_norm, not_lt]; exact hge.le⟩
      · push Not at hleR; have hsq : R ^ 2 ≤ ‖z - x₁‖ ^ 2 := by nlinarith
        exact (mul_nonpos_of_nonneg_of_nonpos hc_pos.le
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))).trans (hu_nonneg z hzΩ)⟩)
  linarith

/-- Strong minimum principle for continuous nonnegative sublinear $\infty$-eigenvalue
supersolutions on an open preconnected set $\Omega$. -/
theorem pos_of_isSublinearInftySupersolOn {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) {lam ell : ℝ} {u : E → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x) (hu_pos : ∃ x ∈ Ω, 0 < u x)
    (hsup : IsSublinearInftySupersolOn Ω lam ell u) :
    ∀ x ∈ Ω, 0 < u x :=
  pos_of_inftySuperharmonicOn hΩ_open hΩ_conn hu_cont hu_nonneg hu_pos fun x₀ hx₀ φ hφ ht ↦
    (isSublinearInftySupersolOn_iff.mp hsup x₀ hx₀ φ hφ ht).1

end StrongMinimumPrinciple

/-! ### Section 4: Unconditional Charro–Peral Comparison Principle ($0 < \ell < 1$) -/

section ComparisonPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def sublinearTransform (ell t : ℝ) : ℝ := (1 - ell)⁻¹ * (max t 0) ^ (1 - ell)

private lemma continuous_sublinearTransform {ell : ℝ} (hell1 : ell < 1) :
    Continuous (sublinearTransform ell) :=
  continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    fun _ ↦ Or.inr (sub_nonneg.mpr hell1.le))

private lemma sublinearTransform_strictMonoOn {ell : ℝ} (hell1 : ell < 1) :
    StrictMonoOn (sublinearTransform ell) (Ici 0) := fun a ha b hb hab ↦ by
  have h1 : 0 < 1 - ell := sub_pos.mpr hell1
  simp only [sublinearTransform, max_eq_left ha, max_eq_left hb]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab h1) (inv_pos.mpr h1)

private lemma sublinearTransform_nonneg {ell : ℝ} (hell1 : ell < 1) (t : ℝ) :
    0 ≤ sublinearTransform ell t :=
  mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hell1).le) (Real.rpow_nonneg (le_max_right t 0) _)

private lemma sublinearTransform_derivs {ell t : ℝ} (hell1 : ell < 1) (ht : 0 < t) :
    ContDiffAt ℝ 2 (sublinearTransform ell) t ∧
      deriv (sublinearTransform ell) t = t ^ (-ell) ∧
      iteratedDeriv 2 (sublinearTransform ell) t / (deriv (sublinearTransform ell) t) ^ 2 =
        -ell * t ^ (ell - 1) := by
  have h1 : 0 < 1 - ell := sub_pos.mpr hell1
  have hev : sublinearTransform ell =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - ell)⁻¹ * s ^ (1 - ell) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [sublinearTransform, max_eq_left hs.le]
  have hd1_raw : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun r : ℝ ↦ (1 - ell)⁻¹ * r ^ (1 - ell)) (s ^ (-ell)) s := fun s hs ↦
    (show (1 - ell)⁻¹ * ((1 - ell) * s ^ (1 - ell - 1)) = s ^ (-ell) by
      rw [← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul]; congr 1; ring) ▸
      (Real.hasDerivAt_rpow_const (p := 1 - ell) (Or.inl hs.ne')).const_mul (1 - ell)⁻¹
  have hd1 : deriv (sublinearTransform ell) t = t ^ (-ell) := by
    rw [hev.deriv_eq]; exact (hd1_raw t ht).deriv
  have hd2 : iteratedDeriv 2 (sublinearTransform ell) t = -ell * t ^ (-ell - 1) := by
    have hd1_ev : deriv (sublinearTransform ell) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (-ell) := by
      filter_upwards [eventually_eventually_nhds.mpr hev, Ioi_mem_nhds ht] with s hs_eq hs_pos
      rw [Filter.EventuallyEq.deriv_eq hs_eq]; exact (hd1_raw s hs_pos).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq]
    exact (Real.hasDerivAt_rpow_const (p := -ell) (Or.inl ht.ne')).deriv
  refine ⟨(contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne ht.ne')).congr_of_eventuallyEq hev,
    hd1, ?_⟩
  rw [hd1, hd2, ← Real.rpow_natCast (t ^ (-ell)) 2, ← Real.rpow_mul ht.le, mul_div_assoc,
    ← Real.rpow_sub ht]; congr 2; push_cast; ring

/-- Unconditional Charro–Peral comparison principle for $0 < \ell < 1$ on bounded open sets. -/
theorem sublinearInfty_comparison {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {lam ell : ℝ} (hlam : 0 < lam) (hell0 : 0 < ell) (hell1 : ell < 1) {u v : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_sub : IsSublinearInftySubsolOn Ω lam ell u)
    (hv_sup : IsSublinearInftySupersolOn Ω lam ell v)
    (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have hu_cl0 := nonneg_closure_of_nonneg_open hu_cont hu_nonneg
  have hv_cl0 := nonneg_closure_of_nonneg_open hv_cont fun x hx ↦ (hv_pos x hx).le
  set ψ : ℝ → ℝ := sublinearTransform ell
  have hψ_cont := continuous_sublinearTransform hell1
  have hψ_mono := sublinearTransform_strictMonoOn hell1
  set z₁ : E → ℝ := ψ ∘ u; set z₂ : E → ℝ := ψ ∘ v
  have hz₁_cont : ContinuousOn z₁ (closure Ω) := hψ_cont.comp_continuousOn hu_cont
  have hz₂_cont : ContinuousOn z₂ (closure Ω) := hψ_cont.comp_continuousOn hv_cont
  by_contra hnot; push Not at hnot; obtain ⟨x_s, hx_s_cl, hlt_s⟩ := hnot
  have hz_lt : z₂ x_s < z₁ x_s := hψ_mono (hv_cl0 x_s hx_s_cl) (hu_cl0 x_s hx_s_cl) hlt_s
  have hz₂0 : ∀ x, 0 ≤ z₂ x := fun x ↦ sublinearTransform_nonneg hell1 (v x)
  set θ : ℝ := 1 + (z₁ x_s - z₂ x_s) / (2 * (z₂ x_s + 1))
  have hden : 0 < 2 * (z₂ x_s + 1) := by linarith [hz₂0 x_s]
  have hθ_gt1 : 1 < θ := by dsimp only [θ]; linarith [div_pos (sub_pos.mpr hz_lt) hden]
  have hθ_pos : 0 < θ := by linarith
  have hθ_strict : θ * z₂ x_s < z₁ x_s := by
    have hfrac : z₂ x_s / (2 * (z₂ x_s + 1)) < 1 := (div_lt_one hden).mpr (by linarith [hz₂0 x_s])
    have hmul : (z₁ x_s - z₂ x_s) / (2 * (z₂ x_s + 1)) * z₂ x_s < z₁ x_s - z₂ x_s := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; nlinarith
    dsimp only [θ]; linarith
  have hK := hΩ_bdd.isCompact_closure
  have hz₂θ_cont : ContinuousOn (fun y ↦ θ * z₂ y) (closure Ω) := continuousOn_const.mul hz₂_cont
  obtain ⟨x_max, hx_max_cl, hx_max⟩ := hK.exists_isMaxOn ⟨x_s, hx_s_cl⟩ (hz₁_cont.sub hz₂θ_cont)
  set M : ℝ := z₁ x_max - θ * z₂ x_max
  have hM_pos : 0 < M := lt_of_lt_of_le (sub_pos.mpr hθ_strict) (hx_max hx_s_cl)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hz₁_cont
  have hB_pos : 0 < B + 1 := by linarith [(norm_nonneg (z₁ x_s)).trans (hB x_s hx_s_cl)]
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hz₁_cont) (M / 2) (half_pos hM_pos)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hz₂θ_cont) (M / 2) (half_pos hM_pos)
  set η : ℝ := min η₁ η₂; have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
  set ε : ℝ := η ^ 2 / (4 * (B + 1)); have hε_pos : 0 < ε := by positivity
  set Φ : E × E → ℝ := fun q ↦ z₁ q.1 - θ * z₂ q.2 - ‖q.1 - q.2‖ ^ 2 / (2 * ε)
  have hΦ_cont : ContinuousOn Φ (closure Ω ×ˢ closure Ω) :=
    ((hz₁_cont.comp continuous_fst.continuousOn (fun _ (h : _ ∈ closure Ω ×ˢ closure Ω) ↦ h.1)).sub
      (hz₂θ_cont.comp continuous_snd.continuousOn
        (fun _ (h : _ ∈ closure Ω ×ˢ closure Ω) ↦ h.2))).sub
      (by fun_prop : Continuous (fun q : E × E ↦ ‖q.1 - q.2‖ ^ 2 / (2 * ε))).continuousOn
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀_cl, hy₀_cl⟩, hmax_Φ⟩ := (hK.prod hK).exists_isMaxOn
    ⟨(x_max, x_max), hx_max_cl, hx_max_cl⟩ hΦ_cont
  have hΦ_ge_M : M ≤ z₁ x₀ - θ * z₂ y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε) := by
    simpa [Φ, M] using
      hmax_Φ (show (x_max, x_max) ∈ closure Ω ×ˢ closure Ω from ⟨hx_max_cl, hx_max_cl⟩)
  have hdiff_ge_M : M ≤ z₁ x₀ - θ * z₂ y₀ := by
    linarith [show 0 ≤ ‖x₀ - y₀‖ ^ 2 / (2 * ε) by positivity]
  have hdist_lt : ‖x₀ - y₀‖ < η := by
    have hz₁_B : z₁ x₀ ≤ B :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB x₀ hx₀_cl)
    have hsq : ‖x₀ - y₀‖ ^ 2 ≤ (B + 1) * (2 * ε) := (div_le_iff₀ (by positivity)).mp (by
      linarith [mul_nonneg hθ_pos.le (hz₂0 y₀)])
    have h2ε : (B + 1) * (2 * ε) = η ^ 2 / 2 := by dsimp only [ε]; field_simp [hB_pos.ne']; ring
    rw [h2ε] at hsq; nlinarith [norm_nonneg (x₀ - y₀), hη_pos]
  have hbd_le : ∀ w ∈ frontier Ω, z₁ w ≤ θ * z₂ w := fun w hw ↦ by
    have h1 : z₁ w ≤ z₂ w := hψ_mono.monotoneOn (hu_cl0 w hw.1) (hv_cl0 w hw.1) (hbdry w hw)
    nlinarith [hz₂0 w]
  have hx₀_Ω : x₀ ∈ Ω := by
    rw [← hΩ_open.interior_eq]; by_contra hni
    have hcl := hη₂ x₀ hx₀_cl y₀ hy₀_cl (dist_eq_norm x₀ y₀ ▸ hdist_lt.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hcl; linarith [(abs_lt.mp hcl).2, hbd_le x₀ ⟨hx₀_cl, hni⟩]
  have hy₀_Ω : y₀ ∈ Ω := by
    rw [← hΩ_open.interior_eq]; by_contra hni
    have hcl := hη₁ x₀ hx₀_cl y₀ hy₀_cl (dist_eq_norm x₀ y₀ ▸ hdist_lt.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hcl; linarith [(abs_lt.mp hcl).2, hbd_le y₀ ⟨hy₀_cl, hni⟩]
  have hu_x₀_pos : 0 < u x₀ := by
    by_contra hle; push Not at hle
    have h0 : z₁ x₀ = 0 := by
      simp only [z₁, Function.comp_apply, ψ, sublinearTransform, max_eq_right hle,
        Real.zero_rpow (sub_pos.mpr hell1).ne', mul_zero]
    linarith [mul_nonneg hθ_pos.le (hz₂0 y₀)]
  have hv_y₀_pos : 0 < v y₀ := hv_pos y₀ hy₀_Ω
  obtain ⟨X, Y, hX_jet, hY_jet, hXY⟩ := crandall_ishii_loewner_of_isLocalMaxOn hΩ_open
    (hz₁_cont.mono subset_closure) (hz₂θ_cont.mono subset_closure)
    hε_pos hx₀_Ω hy₀_Ω (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦
      hmax_Φ ⟨subset_closure hq.1, subset_closure hq.2⟩)
  set p : E := (1 / ε) • (x₀ - y₀)
  obtain ⟨hψ_u_cd, hψ_u_d1, hbu⟩ := sublinearTransform_derivs hell1 hu_x₀_pos
  obtain ⟨hψ_v_cd, hψ_v_d1, hbv⟩ := sublinearTransform_derivs hell1 hv_y₀_pos
  have hu_jet := mem_closedUpperSemijet_of_comp hψ_u_cd
    (by rw [hψ_u_d1]; exact Real.rpow_pos_of_pos hu_x₀_pos _) (hu_cont.mono subset_closure) hX_jet
  have hv_jet := mem_closedLowerSemijet_of_comp hψ_v_cd
    (by rw [hψ_v_d1]; exact Real.rpow_pos_of_pos hv_y₀_pos _) (hv_cont.mono subset_closure)
    ((mem_closedLowerSemijet_smul_iff hθ_pos).mp (by
      rwa [smul_inv_smul₀ hθ_pos.ne', smul_inv_smul₀ hθ_pos.ne']))
  have hsub_ineq := closedUpperSemijet_sublinearInfty hell0.le hu_nonneg hu_sub hu_jet
  have hsup_ineq := closedLowerSemijet_sublinearInfty hell0.le
    (fun y hy ↦ (hv_pos y hy).le) hv_sup hv_jet
  have hau_inv : (deriv ψ (u x₀))⁻¹ = (u x₀) ^ ell := by
    rw [hψ_u_d1, ← Real.rpow_neg hu_x₀_pos.le, neg_neg]
  have hav_inv : (deriv ψ (v y₀))⁻¹ = (v y₀) ^ ell := by
    rw [hψ_v_d1, ← Real.rpow_neg hv_y₀_pos.le, neg_neg]
  have hp_ge : θ * lam ≤ ‖p‖ := by
    have hgv := hsup_ineq.2
    rw [hav_inv, smul_smul, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hv_y₀_pos.le _) (inv_nonneg.mpr hθ_pos.le))] at hgv
    have h1 : lam ≤ θ⁻¹ * ‖p‖ := le_of_mul_le_mul_left (by linarith)
      (Real.rpow_pos_of_pos hv_y₀_pos ell)
    simpa only [mul_inv_cancel_left₀ hθ_pos.ne'] using mul_le_mul_of_nonneg_left h1 hθ_pos.le
  have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (mul_pos hθ_pos hlam) hp_ge
  have hsub_hess : -⟪X p, p⟫_ℝ - ell * (u x₀) ^ (ell - 1) * ‖p‖ ^ 4 ≤ 0 := by
    rcases hsub_ineq with h1 | h2
    · rw [hau_inv, hbu] at h1
      have hev : ⟪((u x₀) ^ ell • (X - (-ell * (u x₀) ^ (ell - 1)) • symmRankOne p))
            ((u x₀) ^ ell • p), (u x₀) ^ ell • p⟫_ℝ =
          ((u x₀) ^ ell) ^ 3 * (⟪X p, p⟫_ℝ + ell * (u x₀) ^ (ell - 1) * ‖p‖ ^ 4) := by
        simp only [smul_apply, sub_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
          inner_sub_left, inner_symmRankOne_self, real_inner_self_eq_norm_sq]; ring
      rw [hev] at h1
      exact nonpos_of_mul_nonpos_right (by linarith)
        (pow_pos (Real.rpow_pos_of_pos hu_x₀_pos ell) 3)
    · exfalso
      rw [hau_inv, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu_x₀_pos.le ell)] at h2
      nlinarith [le_of_mul_le_mul_left (by linarith : (u x₀) ^ ell * ‖p‖ ≤ (u x₀) ^ ell * lam)
        (Real.rpow_pos_of_pos hu_x₀_pos ell)]
  have hsup_hess : 0 ≤ -⟪Y p, p⟫_ℝ - ell * θ⁻¹ * (v y₀) ^ (ell - 1) * ‖p‖ ^ 4 := by
    have h1 := hsup_ineq.1; rw [hav_inv, hbv] at h1
    have hev : ⟪((v y₀) ^ ell • (θ⁻¹ • Y - (-ell * (v y₀) ^ (ell - 1)) •
          symmRankOne (θ⁻¹ • p))) ((v y₀) ^ ell • (θ⁻¹ • p)), (v y₀) ^ ell • (θ⁻¹ • p)⟫_ℝ =
        ((v y₀) ^ ell) ^ 3 * θ⁻¹ ^ 3 * (⟪Y p, p⟫_ℝ + ell * θ⁻¹ * (v y₀) ^ (ell - 1) * ‖p‖ ^ 4) := by
      rw [symmRankOne_smul]
      simp only [smul_apply, sub_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
        inner_sub_left, inner_symmRankOne_self, real_inner_self_eq_norm_sq]; ring
    rw [hev] at h1
    exact nonneg_of_mul_nonneg_right (by linarith)
      (mul_pos (pow_pos (Real.rpow_pos_of_pos hv_y₀_pos ell) 3) (pow_pos (inv_pos.mpr hθ_pos) 3))
  have hpow_cmp : θ⁻¹ * (v y₀) ^ (ell - 1) ≤ (u x₀) ^ (ell - 1) :=
    le_of_mul_le_mul_left (by linarith [hXY p]) (mul_pos hell0 (pow_pos hp_pos 4))
  have hinv_rpow : ∀ {t : ℝ}, 0 < t → t ^ (ell - 1) = (t ^ (1 - ell))⁻¹ := fun ht ↦ by
    rw [← Real.rpow_neg ht.le]; congr 1; ring
  rw [hinv_rpow hu_x₀_pos, hinv_rpow hv_y₀_pos] at hpow_cmp
  have hu1 := Real.rpow_pos_of_pos hu_x₀_pos (1 - ell)
  have hv1 := Real.rpow_pos_of_pos hv_y₀_pos (1 - ell)
  have hmul_cmp : (u x₀) ^ (1 - ell) ≤ θ * (v y₀) ^ (1 - ell) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_cmp (mul_nonneg (mul_nonneg hθ_pos.le hu1.le) hv1.le)
    have hl : θ * (u x₀) ^ (1 - ell) * (v y₀) ^ (1 - ell) * (θ⁻¹ * ((v y₀) ^ (1 - ell))⁻¹) =
        (u x₀) ^ (1 - ell) := by field_simp [hθ_pos.ne', hv1.ne']
    have hr : θ * (u x₀) ^ (1 - ell) * (v y₀) ^ (1 - ell) * ((u x₀) ^ (1 - ell))⁻¹ =
        θ * (v y₀) ^ (1 - ell) := by field_simp [hu1.ne']
    linarith
  have hz_cmp : z₁ x₀ ≤ θ * z₂ y₀ := by
    simp only [z₁, z₂, Function.comp_apply, ψ, sublinearTransform,
      max_eq_left hu_x₀_pos.le, max_eq_left hv_y₀_pos.le]
    linarith [mul_le_mul_of_nonneg_left hmul_cmp (inv_nonneg.mpr (sub_pos.mpr hell1).le)]
  linarith

/-- Uniqueness of continuous positive sublinear $\infty$-eigenvalue solutions ($0 < \ell < 1$). -/
theorem sublinearInfty_unique {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {lam ell : ℝ} (hlam : 0 < lam) (hell0 : 0 < ell) (hell1 : ell < 1) {u v : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_sol : IsSublinearInftySolOn Ω lam ell u) (hv_sol : IsSublinearInftySolOn Ω lam ell v)
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hbdry : ∀ x ∈ frontier Ω, u x = v x) :
    ∀ x ∈ closure Ω, u x = v x := fun x hx ↦
  le_antisymm
    (sublinearInfty_comparison hΩ_open hΩ_bdd hlam hell0 hell1 hu_cont hv_cont hu_sol.1 hv_sol.2
      (fun y hy ↦ (hu_pos y hy).le) hv_pos (fun y hy ↦ (hbdry y hy).le) x hx)
    (sublinearInfty_comparison hΩ_open hΩ_bdd hlam hell0 hell1 hv_cont hu_cont hv_sol.1 hu_sol.2
      (fun y hy ↦ (hv_pos y hy).le) hu_pos (fun y hy ↦ (hbdry y hy).ge) x hx)

end ComparisonPrinciple

end TauCeti.PDE
