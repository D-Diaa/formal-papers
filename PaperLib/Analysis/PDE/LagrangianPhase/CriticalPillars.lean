/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LagrangianPhase.DirichletInterfaces
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.PDE.LagrangianPhase.Concavity
import PaperLib.Analysis.PDE.LagrangianPhase.Regularity
import PaperLib.Analysis.PDE.SpectralHessian.BallDirichlet
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Canonical Interior Hessian Pillar and Supercritical Dirichlet Solvability for Lagrangian Phase

Isolates Bhattacharya's interior Hessian `megatheorem` for the inhomogeneous Lagrangian phase
equation `lagrangianPhase (coordHessianMatrix u x) = ψ x` in `PaperLib.PDE`, derives smooth
strictly supercritical classical Dirichlet solvability from the unified Caffarelli–Nirenberg–
Spruck–Trudinger–Guan theorem `PaperLib.PDE.cns_guan_concave_spectral_dirichlet`, and records their
canonical named constant, `@[megatheorem_corollary]` consequences, and unmarked standard
Lean-axiom hypothesis-sharpness witnesses:

1. **Bhattacharya's interior Hessian estimate** (`bhattacharya_critical_hessian_estimate`):
   on `ball 0 1 ⊆ ℝⁿ` (`n ≥ 2`), every `C⁴` solution `u` with critical or supercritical `C²` phase
   `ψ ≥ (n - 2) * (π / 2)` bounded in `C²` by `(M₀, M₁, M₂)` and gradient `‖∇ u‖ ≤ L` satisfies
   `‖coordHessianMatrix u 0‖ ≤ C * exp (C * L ^ (2 * n - 2))` for a positive constant `C` depending
   only on `(n, M₀, M₁, M₂)`. Packaged via `criticalHessianConstant`,
   `criticalHessianConstant_pos`, `norm_hessianMatrix_zero_le_criticalHessianConstant`, and the
   translated/rescaled ball estimates `norm_hessianMatrix_le_criticalHessianConstant_ball` and
   `exists_critical_hessian_bound_ball`.
2. **Smooth strictly supercritical classical Dirichlet solvability**
   (`caffarelliNirenbergSpruck_supercritical_dirichlet_exists`, `@[megatheorem_corollary]`): on any
   smooth (`C^∞`) uniformly convex bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), smooth boundary data `φ` and
   smooth strictly supercritical phase `(n - 2) * (π / 2) + δ ≤ ψ ≤ n * (π / 2) - δ` (`δ > 0`)
   admit a classical `C⁴(Ω) ∩ C⁰(closure Ω)` Dirichlet solution, proved from
   `PaperLib.PDE.cns_guan_concave_spectral_dirichlet` via Collins–Picard–Wu exponential concavity
   and `PaperLib.PDE.contDiffOn_four_of_lagrangianPhase`, yielding canonicalized existence-and-
   uniqueness `existsUnique_smooth_supercritical_dirichletSolution` and Euclidean ball solvability
   `exists_smooth_supercritical_dirichletSolution_ball`.
3. **Standard Lean-axiom sharpness obstructions**:
   `not_exists_dirichletSolution_upperEndpoint` (`δ = 0` at `n * (π / 2)`) and
   `not_exists_unitBall_hessian_bound_dim_one` (`n = 1` sharpness).

## Main definitions

- `PaperLib.PDE.criticalHessianConstant`: canonical positive constant witnessing Bhattacharya's
  unit-ball critical Hessian estimate for `n ≥ 2`.

## Main results

- `PaperLib.PDE.bhattacharya_critical_hessian_estimate`: canonical `megatheorem` pillar.
- `PaperLib.PDE.caffarelliNirenbergSpruck_supercritical_dirichlet_exists`:
  `@[megatheorem_corollary]` supercritical Dirichlet solvability deduced from
  `PaperLib.PDE.cns_guan_concave_spectral_dirichlet`.
- `PaperLib.PDE.criticalHessianConstant_def`,
  `PaperLib.PDE.criticalHessianConstant_pos`,
  `PaperLib.PDE.norm_hessianMatrix_zero_le_criticalHessianConstant`,
  `PaperLib.PDE.norm_hessianMatrix_le_criticalHessianConstant_ball`,
  `PaperLib.PDE.exists_critical_hessian_bound_ball`: `@[megatheorem_corollary]` interior Hessian
  bounds.
- `PaperLib.PDE.existsUnique_smooth_supercritical_dirichletSolution`,
  `PaperLib.PDE.exists_smooth_supercritical_dirichletSolution_ball`: `@[megatheorem_corollary]`
  supercritical Dirichlet solvability consequences.
- `PaperLib.PDE.not_exists_dirichletSolution_upperEndpoint`,
  `PaperLib.PDE.not_exists_unitBall_hessian_bound_dim_one`: standard Lean-axiom
  hypothesis-sharpness counterexamples.

## References

- A. Bhattacharya, *Hessian estimates for Lagrangian mean curvature equation*, Calc. Var. Partial
  Differential Equations **60** (2021), Paper No. 9, `doi:10.1007/s00526-021-02097-0`.
- A. Bhattacharya, *A note on Hessian estimates for the Lagrangian mean curvature equation*,
  Pacific J. Math. **319** (2022), no. 1, 1–14.
- L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301, `doi:10.1007/bf02392544`.
- T. C. Collins, S. Picard, and X. Wu, *Concavity of the Lagrangian phase operator and
  applications*, Calc. Var. Partial Differential Equations **56** (2017), Paper No. 89.
- B. Guan, *Second-order estimates and regularity for fully nonlinear elliptic equations on
  Riemannian manifolds*, Duke Math. J. **163** (2014), no. 8, 1491–1524,
  `doi:10.1215/00127094-2713591`.
- L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloq. Publ. **43**, Amer.
  Math. Soc., 1995, `doi:10.1090/coll/043`.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open PaperLib.Analysis.PDE
open PaperLib.Analysis.PDE.LagrangianPhase
open ContinuousLinearMap Filter InnerProductSpace Matrix Metric Set TopologicalSpace
open scoped _root_.ContDiff Gradient Matrix Matrix.Norms.Elementwise NNReal
open scoped RealInnerProductSpace Topology

/-! ### 1. Canonical External PDE Megatheorem and Supercritical Dirichlet Reduction -/

section Megatheorems

/-- **Bhattacharya's interior Hessian estimate for critical and supercritical Lagrangian phase**
(Bhattacharya 2021, *Calc. Var. Partial Differential Equations* 60; Bhattacharya 2022,
*Pacific J. Math.* 319).
In dimension `n ≥ 2`, given nonnegative `C²` phase bounds `(M₀, M₁, M₂)`, there exists a positive
constant `C > 0` depending only on `(n, M₀, M₁, M₂)` such that every `C⁴` solution `u` of
`lagrangianPhase (coordHessianMatrix u x) = ψ x` on the unit ball `ball 0 1 ⊆ ℝⁿ` with critical or
supercritical `C²` phase `ψ ≥ (n - 2) * (π / 2)` bounded by `(|ψ| ≤ M₀, ‖∇ ψ‖ ≤ M₁, ‖D²ψ‖ ≤ M₂)`
and `‖∇ u‖ ≤ L` (`L ≥ 0`) satisfies `‖coordHessianMatrix u 0‖ ≤ C * exp (C * L ^ (2 * n - 2))`. -/
megatheorem bhattacharya_critical_hessian_estimate {n : ℕ} (hn : 2 ≤ n)
    {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ} {u ψ : EuclideanSpace ℝ (Fin n) → ℝ},
        0 ≤ L →
        ContDiffOn ℝ 4 u (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        ContDiffOn ℝ 2 ψ (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((n : ℝ) - 2) * (Real.pi / 2) ≤ ψ x) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |ψ x| ≤ M₀) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ ψ x‖ ≤ M₁) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M₂) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ u x‖ ≤ L) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ‖coordHessianMatrix u 0‖ ≤ C * Real.exp (C * L ^ (2 * n - 2))

private lemma exp_lagrangianPhase_quad_nonneg {n : ℕ} (hn : 2 ≤ n) {δ' : ℝ}
    (hδ' : 0 < δ') (hδ'_le : δ' ≤ Real.pi / 2) {lam : Fin n → ℝ}
    (hphase : ((n : ℝ) - 2) * (Real.pi / 2) + δ' ≤ ∑ i : Fin n, Real.arctan (lam i))
    (w : Fin n → ℝ) :
    0 ≤ (2 / Real.sin δ') * (∑ i : Fin n, w i) ^ 2 + 2 * ∑ i : Fin n, lam i * (w i) ^ 2 := by
  have hsin_pos : 0 < Real.sin δ' :=
    Real.sin_pos_of_pos_of_lt_pi hδ' (by linarith [Real.pi_pos])
  set A : ℝ := 2 / Real.sin δ'
  have hA_pos : 0 < A := by positivity
  by_cases hall : ∀ i : Fin n, 0 ≤ lam i
  · have h1 : 0 ≤ A * (∑ i : Fin n, w i) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
    have h2 : 0 ≤ ∑ i : Fin n, lam i * (w i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hall i) (sq_nonneg _)
    linarith
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    obtain ⟨hpos_other, hinv⟩ := sum_inv_mul_le_one_of_supercritical_phase hn hδ'.le
      (by linarith [Real.pi_pos]) hphase hk
    set E : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase k
    have hE_ne : E.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      omega
    set T : ℝ := ∑ i ∈ E, (lam i)⁻¹
    have hT_pos : 0 < T :=
      Finset.sum_pos (fun i hi ↦ inv_pos.mpr (hpos_other i (Finset.mem_erase.mp hi).1)) hE_ne
    set S : ℝ := ∑ i ∈ E, w i
    have hcs : S ^ 2 ≤ T * ∑ i ∈ E, lam i * (w i) ^ 2 := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq E
        (fun i ↦ (Real.sqrt (lam i))⁻¹) (fun i ↦ Real.sqrt (lam i) * w i)
      have hlhs : ∑ i ∈ E, (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * w i) = S := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hli : 0 < lam i := hpos_other i (Finset.mem_erase.mp hi).1
        have hsr : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hli).ne'
        field_simp [hsr]
      have hr1 : ∑ i ∈ E, ((Real.sqrt (lam i))⁻¹) ^ 2 = T := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hli : 0 < lam i := hpos_other i (Finset.mem_erase.mp hi).1
        rw [inv_pow, Real.sq_sqrt hli.le]
      have hr2 : ∑ i ∈ E, (Real.sqrt (lam i) * w i) ^ 2 = ∑ i ∈ E, lam i * (w i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hli : 0 < lam i := hpos_other i (Finset.mem_erase.mp hi).1
        rw [mul_pow, Real.sq_sqrt hli.le]
      rwa [hlhs, hr1, hr2] at hsq
    have hsum_w : ∑ i : Fin n, w i = w k + S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hsum_lw : ∑ i : Fin n, lam i * (w i) ^ 2 =
        lam k * (w k) ^ 2 + ∑ i ∈ E, lam i * (w i) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hlam_k : lam k = -|lam k| := by rw [abs_of_neg hk, neg_neg]
    have hS_div : S ^ 2 / T ≤ ∑ i ∈ E, lam i * (w i) ^ 2 := (div_le_iff₀ hT_pos).mpr (by linarith)
    have hdisc : 0 ≤ A * (1 - |lam k| * T) - 2 * |lam k| := by
      have h1 : |lam k| * Real.sin δ' ≤ 1 - |lam k| * T := by
        have hst : 0 < Real.sin δ' * T := mul_pos hsin_pos hT_pos
        linarith
      have hA_sin : A * Real.sin δ' = 2 := div_mul_cancel₀ 2 hsin_pos.ne'
      have h2 : A * (|lam k| * Real.sin δ') ≤ A * (1 - |lam k| * T) :=
        mul_le_mul_of_nonneg_left h1 hA_pos.le
      have h3 : A * (|lam k| * Real.sin δ') = 2 * |lam k| := by
        calc A * (|lam k| * Real.sin δ') = |lam k| * (A * Real.sin δ') := by ring
          _ = 2 * |lam k| := by rw [hA_sin]; ring
      linarith
    have hpos_fac : 0 < A + 2 / T := by positivity
    have hquad_id : (A + 2 / T) *
        ((A - 2 * |lam k|) * (w k) ^ 2 + 2 * A * (w k) * S + (A + 2 / T) * S ^ 2) =
        ((A + 2 / T) * S + A * (w k)) ^ 2 +
          (2 / T) * (A * (1 - |lam k| * T) - 2 * |lam k|) * (w k) ^ 2 := by
      field_simp [hT_pos.ne']
      ring
    have hquad_nn :
        0 ≤ (A - 2 * |lam k|) * (w k) ^ 2 + 2 * A * (w k) * S + (A + 2 / T) * S ^ 2 := by
      have hprod_nn : 0 ≤ (A + 2 / T) *
          ((A - 2 * |lam k|) * (w k) ^ 2 + 2 * A * (w k) * S + (A + 2 / T) * S ^ 2) := by
        rw [hquad_id]
        have hterm2 : 0 ≤ (2 / T) * (A * (1 - |lam k| * T) - 2 * |lam k|) * (w k) ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity) hdisc) (sq_nonneg _)
        linarith [sq_nonneg ((A + 2 / T) * S + A * w k)]
      exact nonneg_of_mul_nonneg_right hprod_nn hpos_fac
    have hexpand : A * (w k + S) ^ 2 + 2 * (-(|lam k|) * (w k) ^ 2 + S ^ 2 / T) =
        (A - 2 * |lam k|) * (w k) ^ 2 + 2 * A * (w k) * S + (A + 2 / T) * S ^ 2 := by ring
    rw [hsum_w, hsum_lw, hlam_k]
    linarith

private lemma isConcaveSpectralOp_exp_lagrangianPhase {n : ℕ} (hn : 2 ≤ n) {δ' : ℝ}
    (hδ' : 0 < δ') (hδ'_le : δ' ≤ Real.pi / 4) :
    let c₀ : ℝ := ((n : ℝ) - 2) * (Real.pi / 2) + δ'
    let A : ℝ := 2 / Real.sin δ'
    let Γ : Set (Fin n → ℝ) := {lam : Fin n → ℝ | c₀ < ∑ i : Fin n, Real.arctan (lam i)}
    let f : (Fin n → ℝ) → ℝ := fun lam ↦
      Real.exp (-A * c₀) - Real.exp (-A * ∑ i : Fin n, Real.arctan (lam i))
    IsConcaveSpectralOp Γ f := by
  intro c₀ A Γ f
  have hsin_pos : 0 < Real.sin δ' :=
    Real.sin_pos_of_pos_of_lt_pi hδ' (by linarith [Real.pi_pos])
  have hA_pos : 0 < A := by positivity
  have hc₀_pos : 0 < c₀ := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 0 ≤ ((n : ℝ) - 2) * (Real.pi / 2) := by nlinarith [Real.pi_pos]
    dsimp only [c₀]; linarith
  have hΘ_cd : ContDiff ℝ ∞ (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, Real.arctan (lam i)) :=
    ContDiff.sum fun i _ ↦ Real.contDiff_arctan.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)
  have hΘ_cont : Continuous (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, Real.arctan (lam i)) :=
    hΘ_cd.continuous
  have hopen : IsOpen Γ := isOpen_lt continuous_const hΘ_cont
  have hconv : Convex ℝ Γ := by
    intro lam hlam mu hmu a b ha hb hab
    change c₀ < ∑ i : Fin n, Real.arctan ((a • lam + b • mu) i)
    set c₁ : ℝ := min (∑ i : Fin n, Real.arctan (lam i)) (∑ i : Fin n, Real.arctan (mu i))
    have hc₀_lt_c₁ : c₀ < c₁ := lt_min hlam hmu
    have hc₁_ge : ((n : ℝ) - 2) * (Real.pi / 2) ≤ c₁ := by
      dsimp only [c₀] at hc₀_lt_c₁; linarith
    have hconv_mat := convex_superlevel_lagrangianPhase hn hc₁_ge
    have hM : Matrix.diagonal lam ∈ {M : Matrix (Fin n) (Fin n) ℝ | c₁ ≤ lagrangianPhase M} := by
      change c₁ ≤ lagrangianPhase (Matrix.diagonal lam)
      rw [lagrangianPhase_diagonal]; exact min_le_left _ _
    have hN : Matrix.diagonal mu ∈ {M : Matrix (Fin n) (Fin n) ℝ | c₁ ≤ lagrangianPhase M} := by
      change c₁ ≤ lagrangianPhase (Matrix.diagonal mu)
      rw [lagrangianPhase_diagonal]; exact min_le_right _ _
    have hcomb : c₁ ≤ lagrangianPhase (a • Matrix.diagonal lam + b • Matrix.diagonal mu) :=
      hconv_mat hM hN ha hb hab
    have hdiag_eq : a • Matrix.diagonal lam + b • Matrix.diagonal mu =
        Matrix.diagonal (a • lam + b • mu) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hdiag_eq, lagrangianPhase_diagonal] at hcomb
    linarith
  have hne : Γ.Nonempty := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set θ₀ : ℝ := (c₀ / (n : ℝ) + Real.pi / 2) / 2
    have hc₀_lt_top : c₀ < (n : ℝ) * (Real.pi / 2) := by
      dsimp only [c₀]; nlinarith [Real.pi_pos]
    have hθ₀_gt : c₀ / (n : ℝ) < θ₀ := by
      have : c₀ / (n : ℝ) < Real.pi / 2 := (div_lt_iff₀ hn_pos).mpr (by linarith)
      dsimp only [θ₀]; linarith
    have hθ₀_lt : θ₀ < Real.pi / 2 := by
      have : c₀ / (n : ℝ) < Real.pi / 2 := (div_lt_iff₀ hn_pos).mpr (by linarith)
      dsimp only [θ₀]; linarith
    have hθ₀_pos : -(Real.pi / 2) < θ₀ := by
      have : 0 < c₀ / (n : ℝ) := div_pos hc₀_pos hn_pos
      dsimp only [θ₀]; linarith [Real.pi_pos]
    refine ⟨fun _ ↦ Real.tan θ₀, ?_⟩
    change c₀ < ∑ _i : Fin n, Real.arctan (Real.tan θ₀)
    rw [Real.arctan_tan hθ₀_pos hθ₀_lt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmul := (div_lt_iff₀ hn_pos).mp hθ₀_gt
    linarith
  have h0not : (0 : Fin n → ℝ) ∉ Γ := by
    change ¬ (c₀ < ∑ i : Fin n, Real.arctan (0 : ℝ))
    simp only [Real.arctan_zero, Finset.sum_const_zero]
    linarith
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ := by
    intro σ lam hlam
    change c₀ < ∑ i : Fin n, Real.arctan (lam (σ i))
    rwa [Equiv.sum_comp σ (fun i ↦ Real.arctan (lam i))]
  have hmono : ∀ {lam mu : Fin n → ℝ}, lam ∈ Γ → (∀ i : Fin n, lam i ≤ mu i) → mu ∈ Γ := by
    intro lam mu hlam hle
    change c₀ < ∑ i : Fin n, Real.arctan (mu i)
    exact lt_of_lt_of_le hlam (Finset.sum_le_sum fun i _ ↦ Real.arctan_mono (hle i))
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hΘ_cd))
  have hf_partial : ∀ (lam : Fin n → ℝ) (i : Fin n),
      vecPartial f lam i =
        A * Real.exp (-A * ∑ j : Fin n, Real.arctan (lam j)) * (1 + (lam i) ^ 2)⁻¹ := by
    intro lam i
    let e : Fin n → ℝ := Pi.single i 1
    have hline : HasDerivAt (fun t : ℝ ↦ f (lam + t • e))
        (A * Real.exp (-A * ∑ j : Fin n, Real.arctan (lam j)) * (1 + (lam i) ^ 2)⁻¹) 0 := by
      have hterm : ∀ j : Fin n, HasDerivAt (fun t : ℝ ↦ Real.arctan (lam j + t * e j))
          (e j * (1 + (lam j) ^ 2)⁻¹) 0 := fun j ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ lam j + t * e j) (e j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e j)).const_add (lam j)
        have hcomp := (Real.hasDerivAt_arctan (lam j + (0 : ℝ) * e j)).comp (0 : ℝ) hlin
        exact hcomp.congr_deriv (by simp [one_div, mul_comm])
      have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin n, Real.arctan ((lam + t • e) j))
          ((1 + (lam i) ^ 2)⁻¹) 0 := by
        have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
        have hsum_eq : ∑ j : Fin n, e j * (1 + (lam j) ^ 2)⁻¹ = (1 + (lam i) ^ 2)⁻¹ := by
          rw [Finset.sum_eq_single i]
          · simp [e]
          · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum_eq] at h1
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
      have hexp := ((hsum_d.const_mul (-A)).exp).const_sub (Real.exp (-A * c₀))
      simpa [f, mul_assoc, mul_comm, mul_left_comm] using hexp
    have hγ0 : HasDerivAt (fun t : ℝ ↦ lam + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add lam
    have hfd0 : HasFDerivAt f (fderiv ℝ f lam) (lam + (0 : ℝ) • e) := by
      simpa using (hf_cd.differentiable (by simp) lam).hasFDerivAt
    have hfd : HasDerivAt (fun t : ℝ ↦ f (lam + t • e)) (fderiv ℝ f lam e) 0 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt 0 hfd0 hγ0
    rw [vecPartial_def]
    exact hfd.unique hline
  have hf_conc : ConcaveOn ℝ Γ f := by
    refine ⟨hconv, fun lam hlam mu hmu a b ha hb hab ↦ ?_⟩
    let v : Fin n → ℝ := mu - lam
    let γ : ℝ → Fin n → ℝ := fun t ↦ lam + t • v
    let θ : ℝ → ℝ := fun t ↦ ∑ i : Fin n, Real.arctan (γ t i)
    let g : ℝ → ℝ := fun t ↦ f (γ t)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Γ := fun t ⟨ht0, ht1⟩ ↦ by
      have heq : γ t = (1 - t) • lam + t • mu := by
        ext i; simp only [γ, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [heq]
      exact hconv hlam hmu (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hθ_d1 : ∀ t : ℝ, HasDerivAt θ (∑ i : Fin n, v i * (1 + (γ t i) ^ 2)⁻¹) t := fun t ↦ by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivAt (fun s : ℝ ↦ γ s i) (v i) t := by
        simpa [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          ((hasDerivAt_id t).mul_const (v i)).const_add (lam i)
      have hcomp := (Real.hasDerivAt_arctan (γ t i)).comp t hlin
      exact hcomp.congr_deriv (by rw [one_div, mul_comm])
    have hθ_d2 : ∀ t : ℝ, HasDerivAt (fun s ↦ ∑ i : Fin n, v i * (1 + (γ s i) ^ 2)⁻¹)
        (∑ i : Fin n, (-2 * γ t i * (v i) ^ 2) * ((1 + (γ t i) ^ 2) ^ 2)⁻¹) t := fun t ↦ by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivAt (fun s : ℝ ↦ γ s i) (v i) t := by
        simpa [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          ((hasDerivAt_id t).mul_const (v i)).const_add (lam i)
      have hden : HasDerivAt (fun s : ℝ ↦ 1 + (γ s i) ^ 2) (2 * γ t i * v i) t := by
        have hsq := hlin.pow 2
        simpa [mul_assoc, mul_comm, mul_left_comm] using hsq.const_add 1
      have hpos_den : 1 + (γ t i) ^ 2 ≠ 0 := by positivity
      have hinv := (hden.inv hpos_den).const_mul (v i)
      convert hinv using 1
      ring
    have hg_d1 : ∀ t : ℝ, HasDerivAt g
        (A * Real.exp (-A * θ t) * (∑ i : Fin n, v i * (1 + (γ t i) ^ 2)⁻¹)) t := fun t ↦ by
      have h1 := (((hθ_d1 t).const_mul (-A)).exp).const_sub (Real.exp (-A * c₀))
      convert h1 using 1
      ring
    have hg_d2 : ∀ t : ℝ, HasDerivAt (deriv g)
        (A * Real.exp (-A * θ t) *
          ((∑ i : Fin n, (-2 * γ t i * (v i) ^ 2) * ((1 + (γ t i) ^ 2) ^ 2)⁻¹) -
            A * (∑ i : Fin n, v i * (1 + (γ t i) ^ 2)⁻¹) ^ 2)) t := fun t ↦ by
      have hderiv_eq : deriv g =
          fun s ↦ A * Real.exp (-A * θ s) * (∑ i : Fin n, v i * (1 + (γ s i) ^ 2)⁻¹) :=
        funext fun s ↦ (hg_d1 s).deriv
      rw [hderiv_eq]
      have h1 := (((hθ_d1 t).const_mul (-A)).exp).const_mul A
      have h2 := h1.mul (hθ_d2 t)
      convert h2 using 1
      ring
    have hg_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) g := by
      refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
        (fun t _ ↦ (hg_d1 t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_d1 t).differentiableAt.differentiableWithinAt)
        (fun t _ ↦ (hg_d2 t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [(hg_d2 t).deriv]
      have hphase_t : ((n : ℝ) - 2) * (Real.pi / 2) + δ' ≤ ∑ i : Fin n, Real.arctan (γ t i) :=
        le_of_lt (hγ_mem t (interior_subset ht))
      have hq := exp_lagrangianPhase_quad_nonneg hn hδ'
        (hδ'_le.trans (by linarith [Real.pi_pos])) hphase_t
        (fun i ↦ v i * (1 + (γ t i) ^ 2)⁻¹)
      have hsum_eq : ∑ i : Fin n, (-2 * γ t i * (v i) ^ 2) * ((1 + (γ t i) ^ 2) ^ 2)⁻¹ =
          -(2 * ∑ i : Fin n, γ t i * (v i * (1 + (γ t i) ^ 2)⁻¹) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← inv_pow]; ring
      rw [hsum_eq]
      have hfac_pos : 0 < A * Real.exp (-A * θ t) := mul_pos hA_pos (Real.exp_pos _)
      nlinarith
    have hstep := hg_conc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
    have h0 : g 0 = f lam := by simp [g, γ]
    have h1 : g 1 = f mu := by simp [g, γ, v]
    have hab_eq : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • lam + b • mu := by
      ext i
      simp only [γ, v, smul_eq_mul, mul_zero, zero_add, mul_one, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring
    change a • g 0 + b • g 1 ≤ f (γ (a • (0 : ℝ) + b • (1 : ℝ))) at hstep
    rw [h0, h1, hab_eq] at hstep
    exact hstep
  refine ⟨⟨hopen, hconv, hne, h0not, hperm, hmono⟩,
    hf_cd.continuous.continuousOn, (hf_cd.of_le (by simp)).contDiffOn,
    fun σ lam _ ↦ by
      dsimp only [f]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp σ (fun i ↦ Real.arctan (lam i))],
    ⟨fun lam hlam ↦ by
        dsimp only [f]
        have hlt : -A * ∑ i : Fin n, Real.arctan (lam i) < -A * c₀ := by
          nlinarith [show c₀ < _ from hlam]
        linarith [Real.exp_lt_exp.mpr hlt],
      fun lam hlam ↦ by
        have hcl_sub : closure Γ ⊆ {x : Fin n → ℝ | c₀ ≤ ∑ i : Fin n, Real.arctan (x i)} :=
          closure_minimal (fun x hx ↦ show c₀ ≤ _ from le_of_lt hx)
            (isClosed_le continuous_const hΘ_cont)
        have hge : c₀ ≤ ∑ i : Fin n, Real.arctan (lam i) := hcl_sub hlam.1
        have hle : ∑ i : Fin n, Real.arctan (lam i) ≤ c₀ := by
          by_contra hlt; push Not at hlt
          exact hlam.2 (hopen.interior_eq.symm ▸ (show lam ∈ Γ from hlt))
        have heq : ∑ i : Fin n, Real.arctan (lam i) = c₀ := le_antisymm hle hge
        simp [f, heq]⟩,
    fun lam _ i ↦ by
      rw [hf_partial lam i]
      positivity,
    hf_conc,
    fun μ _ ↦ ?_⟩
  set m : ℝ := ∑ i : Fin n, Real.arctan (μ i)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hm_lt : m < (n : ℝ) * (Real.pi / 2) := by
    have : ∑ i : Fin n, Real.arctan (μ i) < ∑ _i : Fin n, (Real.pi / 2) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ Real.arctan_lt_pi_div_two (μ i)
    simpa [m, Finset.sum_const, nsmul_eq_mul] using this
  have hm_div_lt : m / (n : ℝ) < Real.pi / 2 := (div_lt_iff₀ hn_pos).mpr (by linarith)
  have hlo_gt : -(Real.pi / 2) < -(Real.pi / 2) + δ' := by linarith
  have hlo_lt : -(Real.pi / 2) + δ' < Real.pi / 2 := by linarith [Real.pi_pos]
  set B : ℝ := max |Real.tan (-(Real.pi / 2) + δ')| |Real.tan (m / (n : ℝ))|
  refine ⟨A * Real.exp (-A * m) * (1 + B ^ 2)⁻¹, by positivity, fun lam hlam hfle ↦ ?_⟩
  have hθ_le : ∑ i : Fin n, Real.arctan (lam i) ≤ m := by
    dsimp only [f] at hfle
    have hexp_le : Real.exp (-A * m) ≤ Real.exp (-A * ∑ i : Fin n, Real.arctan (lam i)) := by
      linarith
    have hneg_le : -A * m ≤ -A * ∑ i : Fin n, Real.arctan (lam i) := Real.exp_le_exp.mp hexp_le
    nlinarith
  have hex_i0 : ∃ i₀ : Fin n, Real.arctan (lam i₀) ≤ m / (n : ℝ) := by
    by_contra hall; push Not at hall
    have hsum_gt : ∑ _i : Fin n, (m / (n : ℝ)) < ∑ i : Fin n, Real.arctan (lam i) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ hall i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn_pos.ne'] at hsum_gt
    linarith
  obtain ⟨i₀, hi₀_up⟩ := hex_i0
  have hi₀_lo : -(Real.pi / 2) + δ' < Real.arctan (lam i₀) := by
    have hother : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀, Real.arctan (lam j) ≤
        ((n : ℝ) - 1) * (Real.pi / 2) := by
      have h1 : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀, Real.arctan (lam j) ≤
          ∑ _j ∈ (Finset.univ : Finset (Fin n)).erase i₀, (Real.pi / 2) :=
        Finset.sum_le_sum fun j _ ↦ (Real.arctan_lt_pi_div_two (lam j)).le
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
      exact h1
    have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ Real.arctan (lam j))
      (Finset.mem_univ i₀)).symm
    have hlam' : c₀ < ∑ j : Fin n, Real.arctan (lam j) := hlam
    dsimp only [c₀] at hlam'
    linarith
  have hm_div_gt : -(Real.pi / 2) < m / (n : ℝ) := by linarith
  have hlam_lo : Real.tan (-(Real.pi / 2) + δ') ≤ lam i₀ := by
    rw [← Real.tan_arctan (lam i₀)]
    exact (Real.strictMonoOn_tan ⟨hlo_gt, hlo_lt⟩
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hi₀_lo).le
  have hlam_hi : lam i₀ ≤ Real.tan (m / (n : ℝ)) := by
    rw [← Real.tan_arctan (lam i₀)]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
      ⟨hm_div_gt, hm_div_lt⟩ hi₀_up
  have hlam_abs : |lam i₀| ≤ B := by
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp (le_max_left |Real.tan (-(Real.pi / 2) + δ')|
        |Real.tan (m / (n : ℝ))|)).1],
      hlam_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hsq_le : (lam i₀) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (lam i₀)]
    exact sq_le_sq' (by linarith [abs_nonneg (lam i₀)]) hlam_abs
  have hinv_ge : (1 + B ^ 2)⁻¹ ≤ (1 + (lam i₀) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  have hsum_ge : (1 + (lam i₀) ^ 2)⁻¹ ≤ ∑ i : Fin n, (1 + (lam i) ^ 2)⁻¹ :=
    Finset.single_le_sum (f := fun i : Fin n ↦ (1 + (lam i) ^ 2)⁻¹)
      (fun i _ ↦ by positivity) (Finset.mem_univ i₀)
  have hexp_ge : Real.exp (-A * m) ≤ Real.exp (-A * ∑ j : Fin n, Real.arctan (lam j)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsum_part : ∑ i : Fin n, vecPartial f lam i =
      A * Real.exp (-A * ∑ j : Fin n, Real.arctan (lam j)) *
        ∑ i : Fin n, (1 + (lam i) ^ 2)⁻¹ := by
    simp_rw [hf_partial, ← Finset.mul_sum]
  rw [hsum_part]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge hA_pos.le) (hinv_ge.trans hsum_ge)
    (by positivity) (by positivity)

private lemma euclidHessian_eq_coordHessianMatrix {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.euclidHessian u x = coordHessianMatrix u x := by
  ext i j
  rw [TauCeti.PDE.euclidHessian_apply, coordHessianMatrix_apply, partialDeriv_apply]
  congr 1

private lemma posSemidef_euclidHessian_sub_smul_one_of_uniformlyConvex {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiffOn ℝ 2 ρ W)
    {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W)
    (hconv : ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    (TauCeti.PDE.euclidHessian ρ x - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hρ_at : ContDiffAt ℝ 2 ρ x := hρ.contDiffAt (hW.mem_nhds hx)
  have hH_herm : (TauCeti.PDE.euclidHessian ρ x).IsHermitian :=
    TauCeti.PDE.pv_hessian_isHerm hW hρ hx
  have hc1_herm : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial,
      Matrix.isHermitian_one.eq]
  have hgrad_at : DifferentiableAt ℝ (∇ ρ) x := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
      (hρ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.differentiableAt.comp
      x hfd)
  have hentry : ∀ i j : Fin n,
      ⟪fderiv ℝ (∇ ρ) x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        TauCeti.PDE.euclidHessian ρ x i j := fun i j ↦ by
    have hev : (fun y ↦ ⟪∇ ρ y, EuclideanSpace.single j 1⟫_ℝ) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ ρ y (EuclideanSpace.single j 1) := by
      filter_upwards [hW.mem_nhds hx] with y hy
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hd : HasFDerivAt (fun y ↦ ⟪∇ ρ y, EuclideanSpace.single j 1⟫_ℝ)
        ((innerSL ℝ (EuclideanSpace.single j 1)).comp (fderiv ℝ (∇ ρ) x)) x := by
      have h1 := ((innerSL ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x hgrad_at.hasFDerivAt)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [real_inner_comm])
    rw [TauCeti.PDE.euclidHessian_apply, ← hev.fderiv_eq, hd.fderiv]
    simp [real_inner_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH_herm.sub hc1_herm, fun v ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hu_exp : u = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp only [u, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.single]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hnorm_u : ‖u‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, Real.norm_eq_abs, sq_abs]
  have hinner_eq : ⟪fderiv ℝ (∇ ρ) x u, u⟫_ℝ =
      ∑ i : Fin n, v i * ∑ j : Fin n, TauCeti.PDE.euclidHessian ρ x i j * v j := by
    conv_lhs => rw [hu_exp]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, hentry i j]
    ring
  have hdiag : ∑ i : Fin n, v i * ∑ j : Fin n, (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * v j =
      c * ∑ i : Fin n, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
    · intro j _ hji; simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdot : star v ⬝ᵥ (TauCeti.PDE.euclidHessian ρ x - c • 1) *ᵥ v =
      (∑ i : Fin n, v i * ∑ j : Fin n, TauCeti.PDE.euclidHessian ρ x i j * v j) -
        (∑ i : Fin n, v i * ∑ j : Fin n, (c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * v j) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
  rw [hdot, hdiag, ← hinner_eq, ← hnorm_u]
  linarith [hconv u]

private lemma c11_on_closure_of_contDiffOn_two {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass ∞ Ω)
    (hW : IsOpen W) (hsub : closure Ω ⊆ W)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 2 g W) :
    ContDiffOn ℝ 1 g (closure Ω) ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (fderivWithin ℝ g (closure Ω)) (closure Ω) := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hUD : UniqueDiffOn ℝ (closure Ω) :=
    uniqueDiffOn_convex hΩ.convex.closure ⟨x₀, interior_maximal subset_closure hΩ.isOpen hx₀⟩
  refine ⟨(hg.mono hsub).of_le (by norm_num), ?_⟩
  have hg' : ContDiffOn ℝ 1 (fderiv ℝ g) W := hg.fderiv_of_isOpen hW (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    ((hg'.continuousOn_fderiv_of_isOpen hW le_rfl).mono hsub)
  have heq : ∀ z ∈ closure Ω, fderivWithin ℝ g (closure Ω) z = fderiv ℝ g z := fun z hz ↦
    fderivWithin_eq_fderiv (hUD z hz)
      ((hg.contDiffAt (hW.mem_nhds (hsub hz))).differentiableAt (by norm_num))
  refine ⟨(max M₀ 0).toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right M₀ 0), dist_eq_norm, dist_eq_norm, heq x hx, heq y hy]
  exact hΩ.convex.closure.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hg'.contDiffAt (hW.mem_nhds (hsub hz))).differentiableAt one_ne_zero)
    (fun z hz ↦ (hM₀ z hz).trans (le_max_left M₀ 0)) hy hx

private lemma c31_on_closure_of_contDiffOn_four {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass ∞ Ω)
    (hW : IsOpen W) (hsub : closure Ω ⊆ W)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 4 g W) :
    ContDiffOn ℝ 3 g (closure Ω) ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (iteratedFDerivWithin ℝ 3 g (closure Ω)) (closure Ω) := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hUD : UniqueDiffOn ℝ (closure Ω) :=
    uniqueDiffOn_convex hΩ.convex.closure ⟨x₀, interior_maximal subset_closure hΩ.isOpen hx₀⟩
  refine ⟨(hg.mono hsub).of_le (by norm_num), ?_⟩
  obtain ⟨M₀, hM₀⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (((hg.continuousOn_iteratedFDerivWithin le_rfl hW.uniqueDiffOn).congr
      (fun z hz ↦ (iteratedFDerivWithin_of_isOpen 4 hW hz).symm)).mono hsub)
  have heq : ∀ z ∈ closure Ω,
      iteratedFDerivWithin ℝ 3 g (closure Ω) z = iteratedFDeriv ℝ 3 g z := fun z hz ↦
    iteratedFDerivWithin_eq_iteratedFDeriv hUD
      ((hg.contDiffAt (hW.mem_nhds (hsub hz))).of_le (by norm_num)) hz
  refine ⟨(max M₀ 0).toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right M₀ 0), dist_eq_norm, dist_eq_norm, heq x hx, heq y hy]
  exact hΩ.convex.closure.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hg.contDiffAt (hW.mem_nhds (hsub hz))).differentiableAt_iteratedFDeriv
      (by norm_num))
    (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact (hM₀ z hz).trans (le_max_left M₀ 0)) hy hx

private lemma exists_holderOnWith_iteratedFDeriv_two_of_contDiffOn_three {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu3 : ContDiffOn ℝ 3 u Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, closedBall x₀ r ⊆ Ω ∧
      ∃ V : ℝ≥0, HolderOnWith V (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcl_ball : closedBall x₀ r ⊆ ball x₀ R := closedBall_subset_ball (half_lt_self hR)
  have hD3_cont : ContinuousOn (iteratedFDeriv ℝ 3 u) (closedBall x₀ r) :=
    (((hu3.mono hRΩ).continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).congr
      (fun z hz ↦ (iteratedFDerivWithin_of_isOpen 3 isOpen_ball hz).symm)).mono hcl_ball
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hD3_cont
  set L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right L₀ 0
  set K : ℝ≥0 := (L * (2 * r) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ))).toNNReal
  refine ⟨r, hr, hcl_ball.trans hRΩ, K, fun x hx y hy ↦ ?_⟩
  have hlip : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ L * ‖x - y‖ :=
    (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦
        (hu3.contDiffAt (hΩ.mem_nhds (hRΩ (hcl_ball hz)))).differentiableAt_iteratedFDeriv
          (by norm_num))
      (fun z hz ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact (hL₀ z hz).trans (le_max_left L₀ 0))
      hy hx
  have hxy : ‖x - y‖ ≤ 2 * r := by
    have hx' : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hy' : ‖y - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
    linarith [show ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ by
      simpa [dist_eq_norm, norm_sub_rev] using dist_triangle x x₀ y]
  have hrpow : ‖x - y‖ ≤ (2 * r) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) *
      ‖x - y‖ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    by_cases h0 : ‖x - y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : ‖x - y‖ ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) ≤ (2 * r) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) :=
        Real.rpow_le_rpow hpos.le hxy (by norm_num)
      calc ‖x - y‖ = ‖x - y‖ ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * ‖x - y‖ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 * r) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * ‖x - y‖ ^ ((1 / 2 : ℝ≥0) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
  have hle : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
      (K : ℝ) * ‖x - y‖ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hlip.trans (by nlinarith [mul_le_mul_of_nonneg_left hrpow hL])
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

private lemma posSemidef_add_smul_one_of_norm_hess_le {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ i j : Fin n, |M i j| ≤ B) :
    (M + ((n : ℝ) * B) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have h1H : (((n : ℝ) * B) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial,
      Matrix.isHermitian_one.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM.add h1H, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  have hdiag : ∑ i : Fin n, v i * ∑ j : Fin n, (if i = j then (n : ℝ) * B else 0) * v j =
      ((n : ℝ) * B) * ∑ i : Fin n, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hquad : -(((n : ℝ) * B) * ∑ i : Fin n, (v i) ^ 2) ≤
      ∑ i : Fin n, v i * ∑ j : Fin n, M i j * v j := by
    have hterm : ∀ i j : Fin n, -(B * ((v i) ^ 2 + (v j) ^ 2) / 2) ≤ v i * (M i j * v j) := by
      intro i j
      have h1 : |v i * (M i j * v j)| ≤ B * (|v i| * |v j|) := by
        rw [abs_mul, abs_mul]
        calc |v i| * (|M i j| * |v j|) ≤ |v i| * (B * |v j|) := by gcongr; exact hbd i j
          _ = B * (|v i| * |v j|) := by ring
      have h2 : |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      have h3 : |v i * (M i j * v j)| ≤ B * ((v i) ^ 2 + (v j) ^ 2) / 2 :=
        h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 hB])
      linarith [(abs_le.mp h3).1]
    have hsum_ineq :
        ∑ i : Fin n, ∑ j : Fin n, -(B * ((v i) ^ 2 + (v j) ^ 2) / 2) ≤
          ∑ i : Fin n, v i * ∑ j : Fin n, M i j * v j := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm i j
    have hsum_eq :
        ∑ i : Fin n, ∑ j : Fin n, -(B * ((v i) ^ 2 + (v j) ^ 2) / 2) =
          -(((n : ℝ) * B) * ∑ i : Fin n, (v i) ^ 2) := by
      have hsplit : ∀ i j : Fin n, -(B * ((v i) ^ 2 + (v j) ^ 2) / 2) =
          -(B / 2) * (v i) ^ 2 + -(B / 2) * (v j) ^ 2 := fun _ _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  have hrew : ∑ i : Fin n, v i * (∑ j : Fin n, M i j * v j +
      ∑ j : Fin n, (if i = j then (n : ℝ) * B else 0) * v j) =
      (∑ i : Fin n, v i * ∑ j : Fin n, M i j * v j) +
      (∑ i : Fin n, v i * ∑ j : Fin n, (if i = j then (n : ℝ) * B else 0) * v j) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hrew, hdiag]
  linarith

/-- **Classical smooth Dirichlet solvability for strictly supercritical Lagrangian phase**
(Caffarelli–Nirenberg–Spruck 1985, *Acta Math.* 155, 261–301; Collins–Picard–Wu 2017,
*Calc. Var. Partial Differential Equations* 56).
On any smooth (`C^∞`) uniformly convex bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), for every strict
supercriticality margin `δ > 0`, smooth boundary datum `φ ∈ C^∞(ℝⁿ)`, and smooth phase
`ψ ∈ C^∞(ℝⁿ)` satisfying `(n - 2) * (π / 2) + δ ≤ ψ(x) ≤ n * (π / 2) - δ` on `closure Ω`, there
exists a classical solution `u ∈ C⁴(Ω) ∩ C⁰(closure Ω)` of
`lagrangianPhase (coordHessianMatrix u x) = ψ x` in `Ω` with `u = φ` on `frontier Ω`. -/
@[megatheorem_corollary]
theorem caffarelliNirenbergSpruck_supercritical_dirichlet_exists {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass ∞ Ω)
    {δ : ℝ} (hδ : 0 < δ)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ_range : ∀ x ∈ closure Ω,
      ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ ψ x ∧
        ψ x ≤ (n : ℝ) * (Real.pi / 2) - δ) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 4 u Ω ∧ IsLagrangianPhaseDirichletSolution Ω ψ φ u := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hδ_le_half : δ ≤ Real.pi / 2 := by
    have hr := hψ_range x₀ (subset_closure hx₀)
    linarith
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hδ'_le : δ' ≤ Real.pi / 4 := by dsimp only [δ']; linarith
  have hsin_pos : 0 < Real.sin δ' :=
    Real.sin_pos_of_pos_of_lt_pi hδ' (by linarith [Real.pi_pos])
  set c₀ : ℝ := ((n : ℝ) - 2) * (Real.pi / 2) + δ'
  set A : ℝ := 2 / Real.sin δ'
  have hA_pos : 0 < A := by positivity
  let Γ : Set (Fin n → ℝ) := {lam : Fin n → ℝ | c₀ < ∑ i : Fin n, Real.arctan (lam i)}
  let f : (Fin n → ℝ) → ℝ := fun lam ↦
    Real.exp (-A * c₀) - Real.exp (-A * ∑ i : Fin n, Real.arctan (lam i))
  have hΓf : IsConcaveSpectralOp Γ f := isConcaveSpectralOp_exp_lagrangianPhase hn hδ' hδ'_le
  let ψT : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    Real.exp (-A * c₀) - Real.exp (-A * ψ x)
  have hψT_cd : ContDiff ℝ ∞ ψT :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hψ))
  have hψT_reg : ContDiffOn ℝ 1 ψT (closure Ω) ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (fderivWithin ℝ ψT (closure Ω)) (closure Ω) :=
    c11_on_closure_of_contDiffOn_two hΩ isOpen_univ (subset_univ _)
      (hψT_cd.of_le (by simp)).contDiffOn
  have hψT_pos : ∀ x ∈ closure Ω, 0 < ψT x := fun x hx ↦ by
    have hlo : c₀ < ψ x := by
      have hr := (hψ_range x hx).1
      dsimp only [c₀, δ']; linarith
    dsimp only [ψT]
    linarith [Real.exp_lt_exp.mpr (show -A * ψ x < -A * c₀ by nlinarith)]
  obtain ⟨_, _, _, _, _, W, ρ, c, hW_open, hcl_W, hρ_c2, hρ_inf, hc_pos, _, hρ_bdy, hρ_conv⟩ :=
    (isUniformlyConvexDomainOfClass_def ∞ Ω).mp hΩ
  have hφ_hess_bd : ∃ Mφ ≥ 0, ∀ x ∈ Ω, ∀ i j : Fin n,
      |TauCeti.PDE.euclidHessian φ x i j| ≤ Mφ := by
    obtain ⟨M₀, hM₀⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
      ((hφ.continuous_iteratedFDeriv (m := 2) (by simp)).continuousOn)
    refine ⟨max M₀ 0, le_max_right M₀ 0, fun x hx i j ↦ ?_⟩
    have hcg : ContDiffAt ℝ 2 φ x := (hφ.of_le (by simp)).contDiffAt
    have hclm : TauCeti.PDE.euclidHessian φ x i j =
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      have hdf : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
        ((hcg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      rw [TauCeti.PDE.euclidHessian_apply, (hdf.clm_apply (hasFDerivAt_const _ x)).fderiv]
      simp
    have hnorm_single : ∀ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have hnorm_eq : ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
        LinearIsometryEquiv.norm_map]
    rw [hclm, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)‖ *
            ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
            ‖EuclideanSpace.single j (1 : ℝ)‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 φ x‖ := by simp [hnorm_single, hnorm_eq]
      _ ≤ max M₀ 0 := (hM₀ x (subset_closure hx)).trans (le_max_left M₀ 0)
  obtain ⟨Mφ, hMφ_nn, hφ_bd⟩ := hφ_hess_bd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set θ_hi : ℝ := Real.pi / 2 - δ / (2 * (n : ℝ))
  have hθ_hi_gt : -(Real.pi / 2) < θ_hi := by
    have : δ / (2 * (n : ℝ)) < Real.pi / 2 := by
      have : 2 * (n : ℝ) ≥ 4 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    dsimp only [θ_hi]; linarith [Real.pi_pos]
  have hθ_hi_lt : θ_hi < Real.pi / 2 := by
    have : 0 < δ / (2 * (n : ℝ)) := by positivity
    dsimp only [θ_hi]; linarith
  set M_tan : ℝ := Real.tan θ_hi
  set K_sub : ℝ := (max M_tan 0 + (n : ℝ) * Mφ + 1) / c
  have hK_pos : 0 < K_sub := by positivity
  let uSub : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x + K_sub * ρ x
  have huSub_cd : ContDiffOn ℝ 4 uSub W :=
    ((hφ.of_le (by simp)).contDiffOn).add (contDiffOn_const.mul (hρ_inf.of_le (by simp)))
  have huSub_reg : ContDiffOn ℝ 3 uSub (closure Ω) ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (iteratedFDerivWithin ℝ 3 uSub (closure Ω)) (closure Ω) :=
    c31_on_closure_of_contDiffOn_four hΩ hW_open hcl_W huSub_cd
  have hε_pos : 0 < Real.exp (-A * ((n : ℝ) * (Real.pi / 2) - δ)) -
      Real.exp (-A * ((n : ℝ) * (Real.pi / 2) - δ / 2)) := by
    have hlt : -A * ((n : ℝ) * (Real.pi / 2) - δ / 2) < -A * ((n : ℝ) * (Real.pi / 2) - δ) := by
      nlinarith
    linarith [Real.exp_lt_exp.mpr hlt]
  have huSub_adm : ∃ ε > 0, ∀ x ∈ Ω,
      TauCeti.PDE.euclidHessian uSub x ∈ spectralMatrixCone Γ ∧
        ψT x + ε ≤ spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian uSub x) := by
    refine ⟨Real.exp (-A * ((n : ℝ) * (Real.pi / 2) - δ)) -
        Real.exp (-A * ((n : ℝ) * (Real.pi / 2) - δ / 2)), hε_pos, fun x hx ↦ ?_⟩
    have hxW : x ∈ W := hcl_W (subset_closure hx)
    have hH_uSub : TauCeti.PDE.euclidHessian uSub x =
        TauCeti.PDE.euclidHessian φ x + K_sub • TauCeti.PDE.euclidHessian ρ x := by
      have hφ2 : ContDiffOn ℝ 2 φ W := (hφ.of_le (by simp)).contDiffOn
      have hKρ2 : ContDiffOn ℝ 2 (fun y ↦ K_sub * ρ y) W := contDiffOn_const.mul hρ_c2
      have h1 : (fun y ↦ φ y - -(K_sub * ρ y)) = fun y ↦ φ y + K_sub * ρ y := by
        ext y; simp
      have hneg : TauCeti.PDE.euclidHessian (fun y ↦ -(K_sub * ρ y)) x =
          -TauCeti.PDE.euclidHessian (fun z ↦ K_sub * ρ z) x := by
        have h0 := TauCeti.PDE.euclidHessian_sub hW_open hxW (contDiffOn_const (c := (0 : ℝ))) hKρ2
        have hsub0 : (fun y ↦ (0 : ℝ) - K_sub * ρ y) = fun y ↦ -(K_sub * ρ y) := by ext y; simp
        rw [hsub0, TauCeti.PDE.euclidHessian_const, zero_sub] at h0
        exact h0
      have hmul : TauCeti.PDE.euclidHessian (fun z ↦ K_sub * ρ z) x =
          K_sub • TauCeti.PDE.euclidHessian ρ x :=
        TauCeti.PDE.pv_hessian_const_mul hW_open hρ_c2 K_sub hxW
      have hsub := TauCeti.PDE.euclidHessian_sub hW_open hxW hφ2 hKρ2.neg
      change TauCeti.PDE.euclidHessian (fun y ↦ φ y + K_sub * ρ y) x = _
      simpa [h1, hneg, sub_neg_eq_add, hmul] using hsub
    have hH_herm : (TauCeti.PDE.euclidHessian uSub x).IsHermitian :=
      TauCeti.PDE.pv_hessian_isHerm hW_open (huSub_cd.of_le (by norm_num)) hxW
    have hM_herm : (M_tan • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial,
        Matrix.isHermitian_one.eq]
    have hpsd_diff : (TauCeti.PDE.euclidHessian uSub x -
        M_tan • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      have hpsd1 := posSemidef_add_smul_one_of_norm_hess_le
        (TauCeti.PDE.pv_hessian_isHerm hW_open (hφ.of_le (by simp)).contDiffOn hxW)
        hMφ_nn (hφ_bd x hx)
      have hpsd2 := (posSemidef_euclidHessian_sub_smul_one_of_uniformlyConvex hW_open hρ_c2 hxW
        (hρ_conv x hxW)).smul hK_pos.le
      have hrem_nn : 0 ≤ K_sub * c - ((n : ℝ) * Mφ + M_tan) := by
        have hKc : K_sub * c = max M_tan 0 + (n : ℝ) * Mφ + 1 :=
          div_mul_cancel₀ _ hc_pos.ne'
        linarith [le_max_left M_tan 0]
      have hpsd3 : ((K_sub * c - ((n : ℝ) * Mφ + M_tan)) •
          (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hrem_nn
      have hdecomp : TauCeti.PDE.euclidHessian uSub x - M_tan • (1 : Matrix (Fin n) (Fin n) ℝ) =
          (TauCeti.PDE.euclidHessian φ x + ((n : ℝ) * Mφ) • 1) +
            K_sub • (TauCeti.PDE.euclidHessian ρ x - c • 1) +
            (K_sub * c - ((n : ℝ) * Mφ + M_tan)) • 1 := by
        rw [hH_uSub, smul_sub, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hdecomp]
      exact (hpsd1.add hpsd2).add hpsd3
    have hphase_ge : (n : ℝ) * (Real.pi / 2) - δ / 2 ≤
        lagrangianPhase (TauCeti.PDE.euclidHessian uSub x) := by
      have hle := lagrangianPhase_le_of_posSemidef_sub hM_herm hH_herm hpsd_diff
      rw [lagrangianPhase_smul_one, Real.arctan_tan hθ_hi_gt hθ_hi_lt] at hle
      have hmul : (n : ℝ) * θ_hi = (n : ℝ) * (Real.pi / 2) - δ / 2 := by
        dsimp only [θ_hi]; field_simp [hn_pos.ne']
      linarith
    have heig_sum : ∑ i : Fin n, Real.arctan (hH_herm.eigenvalues i) =
        lagrangianPhase (TauCeti.PDE.euclidHessian uSub x) :=
      (lagrangianPhase_eq_sum_eigenvalues hH_herm).symm
    have hmem : TauCeti.PDE.euclidHessian uSub x ∈ spectralMatrixCone Γ := by
      rw [mem_spectralMatrixCone_iff_eigenvalues hH_herm]
      change c₀ < ∑ i : Fin n, Real.arctan (hH_herm.eigenvalues i)
      rw [heig_sum]
      have : c₀ < (n : ℝ) * (Real.pi / 2) - δ / 2 := by
        dsimp only [c₀, δ']; linarith [Real.pi_pos]
      linarith
    refine ⟨hmem, ?_⟩
    rw [spectralMatrixOp_eq_apply_eigenvalues hH_herm hmem]
    dsimp only [f, ψT]
    rw [heig_sum]
    have h1 : Real.exp (-A * lagrangianPhase (TauCeti.PDE.euclidHessian uSub x)) ≤
        Real.exp (-A * ((n : ℝ) * (Real.pi / 2) - δ / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-A * ((n : ℝ) * (Real.pi / 2) - δ)) ≤ Real.exp (-A * ψ x) :=
      Real.exp_le_exp.mpr (by nlinarith [(hψ_range x (subset_closure hx)).2])
    linarith
  have hα₀ : (0 : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have hα₁ : ((1 / 2 : ℝ≥0) : ℝ) < 1 := by norm_num
  obtain ⟨v, hv_reg, hv_pde, hv_bdy⟩ := cns_guan_concave_spectral_dirichlet hn hΓf hΩ
    (α := 1 / 2) hα₀ hα₁ hψT_reg hψT_pos huSub_reg huSub_adm
  have hv_c3 : ContDiffOn ℝ 3 v Ω := hv_reg.1.mono subset_closure
  have hv_cont : ContinuousOn v (closure Ω) := hv_reg.1.continuousOn
  have hv_lp : ∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix v x) = ψ x := fun x hx ↦ by
    obtain ⟨hmem, heq⟩ := hv_pde x hx
    have hH_herm : (TauCeti.PDE.euclidHessian v x).IsHermitian :=
      TauCeti.PDE.pv_hessian_isHerm hΩ.isOpen (hv_c3.of_le (by norm_num)) hx
    rw [spectralMatrixOp_eq_apply_eigenvalues hH_herm hmem] at heq
    dsimp only [f, ψT] at heq
    rw [← lagrangianPhase_eq_sum_eigenvalues hH_herm] at heq
    have hexp_eq : Real.exp (-A * lagrangianPhase (TauCeti.PDE.euclidHessian v x)) =
        Real.exp (-A * ψ x) := by linarith
    have hmul_eq : -A * lagrangianPhase (TauCeti.PDE.euclidHessian v x) = -A * ψ x :=
      Real.exp_injective hexp_eq
    have hlp_eq : lagrangianPhase (TauCeti.PDE.euclidHessian v x) = ψ x :=
      mul_left_cancel₀ (neg_ne_zero.mpr hA_pos.ne') hmul_eq
    rwa [euclidHessian_eq_coordHessianMatrix] at hlp_eq
  have hv_bdy_φ : ∀ x ∈ frontier Ω, v x = φ x := fun x hx ↦ by
    rw [hv_bdy x hx]
    simp only [uSub, (hρ_bdy x hx).1, mul_zero, add_zero]
  have hv_c4 : ContDiffOn ℝ 4 v Ω := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    exact contDiffOn_four_of_lagrangianPhase (m := m) (α := 1 / 2) (by norm_num) (by norm_num)
      hΩ.isOpen (hv_c3.of_le (by norm_num)) ((hψ.of_le (by simp)).contDiffOn)
      (fun y hy ↦ exists_holderOnWith_iteratedFDeriv_two_of_contDiffOn_three hΩ.isOpen hv_c3 hy)
      hv_lp
  exact ⟨v, hv_c4, ⟨hv_c3.of_le (by norm_num), hv_cont, hv_lp, hv_bdy_φ⟩⟩

end Megatheorems

/-! ### 2. Named Constant and `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

/-- Canonical positive constant `C(n, M₀, M₁, M₂) > 0` witnessing Bhattacharya's unit-ball critical
Hessian bound for `2 ≤ n` (clamping `M₀, M₁, M₂` to nonnegative bounds and defaulting to `1` when
`n < 2`). -/
@[expose, megatheorem_corollary]
def criticalHessianConstant (n : ℕ) (M₀ M₁ M₂ : ℝ) : ℝ :=
  if hn : 2 ≤ n then
    Classical.choose (bhattacharya_critical_hessian_estimate hn
      (le_max_right M₀ 0) (le_max_right M₁ 0) (le_max_right M₂ 0))
  else 1

/-- Definitional unfolding of `criticalHessianConstant`. -/
@[megatheorem_corollary]
theorem criticalHessianConstant_def (n : ℕ) (M₀ M₁ M₂ : ℝ) :
    criticalHessianConstant n M₀ M₁ M₂ =
      if hn : 2 ≤ n then
        Classical.choose (bhattacharya_critical_hessian_estimate hn
          (le_max_right M₀ 0) (le_max_right M₁ 0) (le_max_right M₂ 0))
      else 1 := by
  rw [criticalHessianConstant]

/-- Strict positivity of `criticalHessianConstant n M₀ M₁ M₂` for all `n : ℕ` and
`M₀, M₁, M₂ : ℝ`. -/
@[megatheorem_corollary]
theorem criticalHessianConstant_pos (n : ℕ) (M₀ M₁ M₂ : ℝ) :
    0 < criticalHessianConstant n M₀ M₁ M₂ := by
  rw [criticalHessianConstant_def]
  split_ifs with hn
  · exact (Classical.choose_spec (bhattacharya_critical_hessian_estimate hn
      (le_max_right M₀ 0) (le_max_right M₁ 0) (le_max_right M₂ 0))).1
  · exact zero_lt_one

/-- For every `n ≥ 2` and `M₀, M₁, M₂ : ℝ`, `criticalHessianConstant n M₀ M₁ M₂` satisfies
Bhattacharya's unit-ball critical Hessian estimate at the origin. -/
@[megatheorem_corollary]
theorem norm_hessianMatrix_zero_le_criticalHessianConstant {n : ℕ} (hn : 2 ≤ n)
    {M₀ M₁ M₂ L : ℝ} (hL : 0 ≤ L) {u ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c4 : ContDiffOn ℝ 4 u (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hcrit : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ((n : ℝ) - 2) * (Real.pi / 2) ≤ ψ x)
    (hm₀ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |ψ x| ≤ M₀)
    (hm₁ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ ψ x‖ ≤ M₁)
    (hm₂ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M₂)
    (hgrad_u : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ u x‖ ≤ L)
    (hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      lagrangianPhase (coordHessianMatrix u x) = ψ x) :
    ‖coordHessianMatrix u 0‖ ≤ criticalHessianConstant n M₀ M₁ M₂ *
      Real.exp (criticalHessianConstant n M₀ M₁ M₂ * L ^ (2 * n - 2)) := by
  rw [criticalHessianConstant_def]
  simp only [hn, ↓reduceDIte]
  exact (Classical.choose_spec (bhattacharya_critical_hessian_estimate hn
    (le_max_right M₀ 0) (le_max_right M₁ 0) (le_max_right M₂ 0))).2
    hL hu_c4 hψ_c2 hcrit
    (fun x hx ↦ (hm₀ x hx).trans (le_max_left M₀ 0))
    (fun x hx ↦ (hm₁ x hx).trans (le_max_left M₁ 0))
    (fun x hx ↦ (hm₂ x hx).trans (le_max_left M₂ 0))
    hgrad_u hpde

private lemma partialDeriv_translate_scale {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f (x₀ + R • y)) (i : Fin n) :
    partialDeriv i (fun z ↦ c * f (x₀ + R • z)) y =
      (c * R) * partialDeriv i f (x₀ + R • y) := by
  have hmap : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ x₀ + R • z)
      (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    ((hasFDerivAt_id y).const_smul R).const_add x₀
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ c * f (x₀ + R • z))
      (c • ((fderiv ℝ f (x₀ + R • y)).comp
        (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
    (hf.hasFDerivAt.comp y hmap).const_mul c
  rw [partialDeriv_apply, hcomp.fderiv, partialDeriv_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, id_apply, map_smul, smul_eq_mul]
  ring

private lemma hessianMatrix_parabolic_translate {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : R ≠ 0) {u : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (x₀ + R • y)) :
    coordHessianMatrix (fun z ↦ (R ^ 2)⁻¹ * u (x₀ + R • z)) y =
      coordHessianMatrix u (x₀ + R • y) := by
  have hmap_cd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ x₀ + R • z) :=
    contDiff_const.add (contDiff_id.const_smul R)
  have hev_diff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (x₀ + R • z) := by
    filter_upwards [hmap_cd.continuous.continuousAt.eventually (hu.eventually (by norm_num))]
      with z hz
    exact hz.differentiableAt (by norm_num)
  ext i j
  have hev_pd : partialDeriv j (fun z ↦ (R ^ 2)⁻¹ * u (x₀ + R • z)) =ᶠ[𝓝 y]
      fun z ↦ ((R ^ 2)⁻¹ * R) * partialDeriv j u (x₀ + R • z) :=
    hev_diff.mono fun z hz ↦ partialDeriv_translate_scale x₀ R (R ^ 2)⁻¹ hz j
  have hpd_diff : DifferentiableAt ℝ (partialDeriv j u) (x₀ + R • y) :=
    (ContDiffAt.partialDeriv hu (m := 1) (by norm_num) j).differentiableAt one_ne_zero
  rw [coordHessianMatrix_apply, partialDeriv_congr_nhds i hev_pd,
    partialDeriv_translate_scale x₀ R ((R ^ 2)⁻¹ * R) hpd_diff i, ← coordHessianMatrix_apply]
  have h1 : (R ^ 2)⁻¹ * R * R = 1 := by field_simp [hR]
  rw [h1, one_mul]

private lemma norm_hessianMatrix_le_of_unitBall_bound {n : ℕ}
    {M₀ M₁ M₂ C : ℝ}
    (hC : ∀ {L : ℝ} {u ψ : EuclideanSpace ℝ (Fin n) → ℝ},
      0 ≤ L →
      ContDiffOn ℝ 4 u (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
      ContDiffOn ℝ 2 ψ (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((n : ℝ) - 2) * (Real.pi / 2) ≤ ψ x) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |ψ x| ≤ M₀) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ ψ x‖ ≤ M₁) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M₂) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ u x‖ ≤ L) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        lagrangianPhase (coordHessianMatrix u x) = ψ x) →
      ‖coordHessianMatrix u 0‖ ≤ C * Real.exp (C * L ^ (2 * n - 2)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {R L : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L)
    {u ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c4 : ContDiffOn ℝ 4 u (ball x₀ R))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (ball x₀ R))
    (hcrit : ∀ x ∈ ball x₀ R, ((n : ℝ) - 2) * (Real.pi / 2) ≤ ψ x)
    (hm₀ : ∀ x ∈ ball x₀ R, |ψ x| ≤ M₀)
    (hm₁ : ∀ x ∈ ball x₀ R, R * ‖∇ ψ x‖ ≤ M₁)
    (hm₂ : ∀ x ∈ ball x₀ R, R ^ 2 * ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M₂)
    (hgrad_u : ∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ L)
    (hpde : ∀ x ∈ ball x₀ R, lagrangianPhase (coordHessianMatrix u x) = ψ x) :
    ‖coordHessianMatrix u x₀‖ ≤ C * Real.exp (C * (L / R) ^ (2 * n - 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : E → E := fun y ↦ x₀ + R • y
  have hT_cd : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_id.const_smul R)
  have hT_maps : MapsTo T (ball (0 : E) 1) (ball x₀ R) := fun y hy ↦ by
    rw [mem_ball, dist_zero_right] at hy
    rw [mem_ball, dist_eq_norm]
    simpa [T, norm_smul, Real.norm_of_nonneg hR.le] using mul_lt_of_lt_one_right hR hy
  let u₁ : E → ℝ := fun y ↦ (R ^ 2)⁻¹ * u (T y)
  let ψ₁ : E → ℝ := fun y ↦ ψ (T y)
  have hu₁_c4 : ContDiffOn ℝ 4 u₁ (ball 0 1) :=
    contDiffOn_const.mul (hu_c4.comp (hT_cd.of_le (by norm_num)).contDiffOn hT_maps)
  have hψ₁_c2 : ContDiffOn ℝ 2 ψ₁ (ball 0 1) :=
    hψ_c2.comp (hT_cd.of_le (by norm_num)).contDiffOn hT_maps
  have hgrad_u₁ : ∀ y ∈ ball (0 : E) 1, ‖∇ u₁ y‖ ≤ L / R := fun y hy ↦ by
    have hdu : DifferentiableAt ℝ u (T y) :=
      (hu_c4.contDiffAt (isOpen_ball.mem_nhds (hT_maps hy))).differentiableAt (by norm_num)
    have hmap : HasFDerivAt T (R • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).const_smul R).const_add x₀
    have hgu : HasGradientAt u₁ (((R ^ 2)⁻¹ * R) • ∇ u (T y)) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (((hasGradientAt_iff_hasFDerivAt.mp hdu.hasGradientAt).comp y hmap).const_mul
        (R ^ 2)⁻¹).congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, id_apply,
        toDual_apply_apply, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
      ring
    rw [hgu.gradient, norm_smul, Real.norm_of_nonneg (by positivity),
      show (R ^ 2)⁻¹ * R = R⁻¹ by field_simp [hR.ne'], inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hgrad_u (T y) (hT_maps hy)) hR.le
  have hgrad_ψ₁ : ∀ y ∈ ball (0 : E) 1, ‖∇ ψ₁ y‖ ≤ M₁ := fun y hy ↦ by
    have hdψ : DifferentiableAt ℝ ψ (T y) :=
      (hψ_c2.contDiffAt (isOpen_ball.mem_nhds (hT_maps hy))).differentiableAt (by norm_num)
    have hmap : HasFDerivAt T (R • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).const_smul R).const_add x₀
    have hgψ : HasGradientAt ψ₁ (R • ∇ ψ (T y)) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasGradientAt_iff_hasFDerivAt.mp hdψ.hasGradientAt).comp y hmap).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, id_apply,
        toDual_apply_apply, real_inner_smul_left, real_inner_smul_right]
    rw [hgψ.gradient, norm_smul, Real.norm_of_nonneg hR.le]
    exact hm₁ (T y) (hT_maps hy)
  have hhess_ψ₁ : ∀ y ∈ ball (0 : E) 1, ‖iteratedFDeriv ℝ 2 ψ₁ y‖ ≤ M₂ := fun y hy ↦ by
    have hψ_at : ContDiffAt ℝ 2 ψ (T y) :=
      hψ_c2.contDiffAt (isOpen_ball.mem_nhds (hT_maps hy))
    have hmap1 : ∀ z : E, HasFDerivAt T (R • ContinuousLinearMap.id ℝ E) z := fun z ↦
      ((hasFDerivAt_id z).const_smul R).const_add x₀
    have hfd1 : fderiv ℝ ψ₁ =ᶠ[𝓝 y]
        fun z ↦ (fderiv ℝ ψ (T z)).comp (R • ContinuousLinearMap.id ℝ E) := by
      filter_upwards [(hT_cd.continuous.continuousAt (x := y)).eventually
        (hψ_at.eventually (by norm_num))] with z hz
      exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (hmap1 z)).fderiv
    let post : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E E ℝ).flip (R • ContinuousLinearMap.id ℝ E)
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ ψ) (T y) :=
      (hψ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd2 : fderiv ℝ (fderiv ℝ ψ₁) y =
        (post.comp (fderiv ℝ (fderiv ℝ ψ) (T y))).comp (R • ContinuousLinearMap.id ℝ E) := by
      rw [hfd1.fderiv_eq]
      exact (post.hasFDerivAt.comp y (hd_fderiv.hasFDerivAt.comp y (hmap1 y))).fderiv
    rw [← LinearIsometryEquiv.norm_map (TauCeti.continuousMultilinearCurryFin2 ℝ E ℝ),
      TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, hfd2]
    have hle : ‖(post.comp (fderiv ℝ (fderiv ℝ ψ) (T y))).comp
        (R • ContinuousLinearMap.id ℝ E)‖ ≤
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ ψ) (T y)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, post, flip_apply, compL_apply, smul_apply,
        id_apply, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hR]
      calc R * (R * |fderiv ℝ (fderiv ℝ ψ) (T y) v w|)
          ≤ R * (R * (‖fderiv ℝ (fderiv ℝ ψ) (T y)‖ * ‖v‖ * ‖w‖)) := by
            gcongr
            exact (fderiv ℝ (fderiv ℝ ψ) (T y)).le_opNorm₂ v w
        _ = R ^ 2 * ‖fderiv ℝ (fderiv ℝ ψ) (T y)‖ * ‖v‖ * ‖w‖ := by ring
    have hnorm_eq : ‖fderiv ℝ (fderiv ℝ ψ) (T y)‖ = ‖iteratedFDeriv ℝ 2 ψ (T y)‖ := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
        LinearIsometryEquiv.norm_map]
    rw [hnorm_eq] at hle
    exact hle.trans (hm₂ (T y) (hT_maps hy))
  have hpde_u₁ : ∀ y ∈ ball (0 : E) 1, lagrangianPhase (coordHessianMatrix u₁ y) = ψ₁ y :=
      fun y hy ↦ by
    have hu_c2 : ContDiffAt ℝ 2 u (T y) :=
      (hu_c4.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds (hT_maps hy))
    rw [hessianMatrix_parabolic_translate x₀ hR.ne' hu_c2]
    exact hpde (T y) (hT_maps hy)
  have hhess0 : coordHessianMatrix u₁ 0 = coordHessianMatrix u x₀ := by
    have hu0 : ContDiffAt ℝ 2 u (x₀ + R • (0 : E)) := by
      simpa using (hu_c4.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self hR))
    simpa [u₁, T] using hessianMatrix_parabolic_translate x₀ hR.ne' hu0
  rw [← hhess0]
  exact hC (div_nonneg hL hR.le) hu₁_c4 hψ₁_c2
    (fun y hy ↦ hcrit (T y) (hT_maps hy))
    (fun y hy ↦ hm₀ (T y) (hT_maps hy))
    hgrad_ψ₁ hhess_ψ₁ hgrad_u₁ hpde_u₁

/-- Pointwise translated and scale-invariant interior Hessian estimate on `ball x₀ R ⊆ ℝⁿ`
(`n ≥ 2`, `R > 0`) with explicit named constant `criticalHessianConstant n M₀ M₁ M₂`. -/
@[megatheorem_corollary]
theorem norm_hessianMatrix_le_criticalHessianConstant_ball {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {M₀ M₁ M₂ R L : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L)
    {u ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c4 : ContDiffOn ℝ 4 u (ball x₀ R))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (ball x₀ R))
    (hcrit : ∀ x ∈ ball x₀ R, ((n : ℝ) - 2) * (Real.pi / 2) ≤ ψ x)
    (hm₀ : ∀ x ∈ ball x₀ R, |ψ x| ≤ M₀)
    (hm₁ : ∀ x ∈ ball x₀ R, R * ‖∇ ψ x‖ ≤ M₁)
    (hm₂ : ∀ x ∈ ball x₀ R, R ^ 2 * ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M₂)
    (hgrad_u : ∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ L)
    (hpde : ∀ x ∈ ball x₀ R, lagrangianPhase (coordHessianMatrix u x) = ψ x) :
    ‖coordHessianMatrix u x₀‖ ≤ criticalHessianConstant n M₀ M₁ M₂ *
      Real.exp (criticalHessianConstant n M₀ M₁ M₂ * (L / R) ^ (2 * n - 2)) :=
  norm_hessianMatrix_le_of_unitBall_bound
    (fun hL' hu' hψ' hcrit' hm₀' hm₁' hm₂' hgrad' hpde' ↦
      norm_hessianMatrix_zero_le_criticalHessianConstant hn hL' hu' hψ' hcrit' hm₀' hm₁' hm₂'
        hgrad' hpde')
    x₀ hR hL hu_c4 hψ_c2 hcrit hm₀ hm₁ hm₂ hgrad_u hpde

/-- Translated and scale-invariant interior Hessian estimate on arbitrary balls
`ball x₀ R ⊆ ℝⁿ` (`n ≥ 2`, `R > 0`), deduced from `bhattacharya_critical_hessian_estimate`. -/
@[megatheorem_corollary]
theorem exists_critical_hessian_bound_ball {n : ℕ} (hn : 2 ≤ n)
    {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {R L : ℝ}
        {u ψ : EuclideanSpace ℝ (Fin n) → ℝ},
        0 < R → 0 ≤ L →
        ContDiffOn ℝ 4 u (ball x₀ R) →
        ContDiffOn ℝ 2 ψ (ball x₀ R) →
        (∀ x ∈ ball x₀ R, ((n : ℝ) - 2) * (Real.pi / 2) ≤ ψ x) →
        (∀ x ∈ ball x₀ R, |ψ x| ≤ M₀) →
        (∀ x ∈ ball x₀ R, R * ‖∇ ψ x‖ ≤ M₁) →
        (∀ x ∈ ball x₀ R, R ^ 2 * ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M₂) →
        (∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ L) →
        (∀ x ∈ ball x₀ R, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ‖coordHessianMatrix u x₀‖ ≤ C * Real.exp (C * (L / R) ^ (2 * n - 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := bhattacharya_critical_hessian_estimate hn hM₀ hM₁ hM₂
  refine ⟨C, hC_pos, fun x₀ R L u ψ hR hL hu hψ hcrit hm₀ hm₁ hm₂ hgrad hpde ↦ ?_⟩
  exact norm_hessianMatrix_le_of_unitBall_bound hC x₀ hR hL hu hψ hcrit hm₀ hm₁ hm₂ hgrad hpde

private lemma hessianMatrix_congr_nhds_local {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (huv : u =ᶠ[𝓝 x] v) :
    coordHessianMatrix u x = coordHessianMatrix v x := by
  ext i j
  rcases _root_.eventually_nhds_iff.mp huv with ⟨U, hU_eq, hU_open, hxU⟩
  have hpd : partialDeriv j u =ᶠ[𝓝 x] partialDeriv j v := by
    filter_upwards [hU_open.mem_nhds hxU] with y hy
    exact partialDeriv_congr_nhds j (Filter.eventually_of_mem (hU_open.mem_nhds hy) hU_eq)
  rw [coordHessianMatrix_apply, coordHessianMatrix_apply, partialDeriv_congr_nhds i hpd]

/-- Smooth strictly supercritical Dirichlet existence and uniqueness (canonicalized to vanish
outside `closure Ω`) on any smooth (`C^∞`) uniformly convex bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
@[megatheorem_corollary]
theorem existsUnique_smooth_supercritical_dirichletSolution {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass ∞ Ω)
    {δ : ℝ} (hδ : 0 < δ)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ_range : ∀ x ∈ closure Ω,
      ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ ψ x ∧
        ψ x ≤ (n : ℝ) * (Real.pi / 2) - δ) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 4 u Ω ∧ IsLagrangianPhaseDirichletSolution Ω ψ φ u ∧
        (∀ x ∉ closure Ω, u x = 0) ∧
        (∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          IsLagrangianPhaseDirichletSolution Ω ψ φ v → ∀ x ∈ closure Ω, v x = u x) := by
  classical
  obtain ⟨u₀, hu₀_c4, hu₀_sol⟩ :=
    caffarelliNirenbergSpruck_supercritical_dirichlet_exists hn hΩ hδ hφ hψ hψ_range
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ closure Ω then u₀ x else 0
  have hu_eq_cl : ∀ x ∈ closure Ω, u x = u₀ x := fun x hx ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hu_c4 : ContDiffOn ℝ 4 u Ω :=
    hu₀_c4.congr fun x hx ↦ hu_eq_cl x (subset_closure hx)
  rw [isLagrangianPhaseDirichletSolution_iff] at hu₀_sol
  rcases hu₀_sol with ⟨_, hu₀_cont, hu₀_pde, hu₀_bdry⟩
  have hu_sol : IsLagrangianPhaseDirichletSolution Ω ψ φ u := by
    rw [isLagrangianPhaseDirichletSolution_iff]
    refine ⟨hu_c4.of_le (by norm_num), hu₀_cont.congr hu_eq_cl, fun x hx ↦ ?_,
      fun x hx ↦ (hu_eq_cl x (frontier_subset_closure hx)).trans (hu₀_bdry x hx)⟩
    have hnhds : u =ᶠ[𝓝 x] u₀ :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hu_eq_cl y (subset_closure hy)
    rw [hessianMatrix_congr_nhds_local hnhds]
    exact hu₀_pde x hx
  exact ⟨u, hu_c4, hu_sol, fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx, fun v hv x hx ↦
    lagrangianPhase_dirichletSolution_unique hΩ.dim_pos hΩ.isOpen hΩ.isBounded hv hu_sol x hx⟩

/-- Specialization of `caffarelliNirenbergSpruck_supercritical_dirichlet_exists` to any open
Euclidean ball `ball x₀ R ⊆ ℝⁿ` (`n ≥ 2`, `R > 0`). -/
@[megatheorem_corollary]
theorem exists_smooth_supercritical_dirichletSolution_ball {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ_range : ∀ x ∈ closedBall x₀ R,
      ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ ψ x ∧
        ψ x ≤ (n : ℝ) * (Real.pi / 2) - δ) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 4 u (ball x₀ R) ∧ IsLagrangianPhaseDirichletSolution (ball x₀ R) ψ φ u := by
  refine caffarelliNirenbergSpruck_supercritical_dirichlet_exists hn
    (isUniformlyConvexDomainOfClass_ball (by omega) ∞ x₀ hR) hδ hφ hψ ?_
  rwa [closure_ball x₀ hR.ne']

end MegatheoremCorollaries

/-! ### 3. Standard Lean-Axiom Hypothesis-Sharpness Counterexamples -/

section Sharpness

/-- Hypothesis-sharpness witness for `δ > 0` in
`caffarelliNirenbergSpruck_supercritical_dirichlet_exists`: at `δ = 0`, the constant upper-endpoint
phase `ψ ≡ n * (π / 2)` admits no classical Dirichlet solution on any nonempty domain `Ω ⊆ ℝⁿ`
(`n ≥ 1`), because `lagrangianPhase M < n * (π / 2)` for every real `n × n` matrix `M`. -/
theorem not_exists_dirichletSolution_upperEndpoint {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      IsLagrangianPhaseDirichletSolution Ω (fun _ ↦ (n : ℝ) * (Real.pi / 2)) φ u := by
  rintro ⟨u, hu⟩
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  rw [isLagrangianPhaseDirichletSolution_iff] at hu
  have hpde := hu.2.2.1 x₀ hx₀
  linarith [lagrangianPhase_lt_mul_pi_div_two hn (coordHessianMatrix u x₀)]

/-- Hypothesis-sharpness witness for `2 ≤ n` in `bhattacharya_critical_hessian_estimate`: in
dimension `n = 1` with nonnegative `C²` phase bounds `M₀ = π / 2`, `M₁ = 0`, and `M₂ = 0`, no
positive constant `C > 0` satisfies the unit-ball critical Hessian estimate. -/
theorem not_exists_unitBall_hessian_bound_dim_one :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ} {u ψ : EuclideanSpace ℝ (Fin 1) → ℝ},
        0 ≤ L →
        ContDiffOn ℝ 4 u (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) →
        ContDiffOn ℝ 2 ψ (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ((1 : ℝ) - 2) * (Real.pi / 2) ≤ ψ x) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, |ψ x| ≤ Real.pi / 2) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖∇ ψ x‖ ≤ 0) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ 0) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖∇ u x‖ ≤ L) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ‖coordHessianMatrix u 0‖ ≤ C * Real.exp (C * L ^ (2 * 1 - 2)) := by
  rintro ⟨C, hC_pos, hC⟩
  set K : ℝ := C * Real.exp C + 1
  have hK_pos : 0 < K := by positivity
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp_norm : ‖p‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound p zero_le_one fun v ↦ by
      simpa [p] using PiLp.norm_apply_le v 0
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * K * (x 0) ^ 2
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ Real.arctan K
  have hu_cd : ContDiff ℝ ∞ u :=
    contDiff_const.mul (p.contDiff.pow 2)
  have hu_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt u ((K * x 0) • p) x := fun x ↦ by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2) ((2 * x 0) • p) x := by
      simpa [p, nsmul_eq_mul] using (p.hasFDerivAt (x := x)).pow 2
    refine (hsq.const_mul ((1 / 2 : ℝ) * K)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hgrad_u : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖∇ u x‖ ≤ K := fun x hx ↦ by
    have hx_norm : |x 0| ≤ 1 := by
      have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      have h2 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      simpa [Real.norm_eq_abs] using h1.trans h2.le
    have hnorm_grad : ‖∇ u x‖ = ‖fderiv ℝ u x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hnorm_grad, (hu_fderiv x).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hK_pos]
    calc K * |x 0| * ‖p‖ ≤ K * 1 * 1 := by gcongr
      _ = K := by ring
  have hpd0 : ∀ y : EuclideanSpace ℝ (Fin 1), partialDeriv 0 u y = K * y 0 := fun y ↦ by
    rw [partialDeriv_apply, (hu_fderiv y).fderiv, smul_apply, smul_eq_mul]
    have hp0 : p (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by simp [p]
    rw [hp0, mul_one]
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 1),
      coordHessianMatrix u x = Matrix.diagonal (fun _ ↦ K) := fun x ↦ by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, coordHessianMatrix_apply,
      partialDeriv_congr_nhds 0 (Eventually.of_forall hpd0), partialDeriv_apply]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ K * y 0) (K • p) x :=
      (p.hasFDerivAt (x := x)).const_mul K
    rw [hfd.fderiv, smul_apply, smul_eq_mul]
    have hp0 : p (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by simp [p]
    simp [hp0]
  have hgrad_ψ : ∀ x : EuclideanSpace ℝ (Fin 1), ‖∇ ψ x‖ ≤ 0 := fun x ↦ by
    have hfd : fderiv ℝ ψ x = 0 := (hasFDerivAt_const (Real.arctan K) x).fderiv
    have hnorm : ‖∇ ψ x‖ = ‖fderiv ℝ ψ x‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hnorm, hfd, norm_zero]
  have hhess_ψ : ∀ x : EuclideanSpace ℝ (Fin 1), ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ 0 := fun x ↦ by
    simp [ψ, iteratedFDeriv_const_of_ne]
  have hbound := hC hK_pos.le (hu_cd.of_le (by simp)).contDiffOn contDiffOn_const
    (fun x _ ↦ by linarith [Real.neg_pi_div_two_lt_arctan K])
    (fun x _ ↦ abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan K).le,
      (Real.arctan_lt_pi_div_two K).le⟩)
    (fun x _ ↦ hgrad_ψ x)
    (fun x _ ↦ hhess_ψ x)
    hgrad_u
    (fun x _ ↦ by simp [hhess x, lagrangianPhase_diagonal])
  have h0_le : K ≤ ‖coordHessianMatrix u 0‖ := by
    calc K = ‖coordHessianMatrix u 0 0 0‖ := by
          rw [hhess 0]; simp [Real.norm_eq_abs, abs_of_pos hK_pos]
      _ ≤ ‖coordHessianMatrix u 0‖ := Matrix.norm_apply_le_norm (coordHessianMatrix u 0)
  simp only [Nat.sub_self, pow_zero, mul_one] at hbound
  linarith

end Sharpness

end PaperLib.PDE
