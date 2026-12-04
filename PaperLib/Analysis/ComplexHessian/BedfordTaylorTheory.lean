/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BedfordTaylor

import PaperLib.Analysis.ComplexHessian.BallPerronDirichlet
import PaperLib.Analysis.ComplexHessian.BedfordTaylorComparison
import PaperLib.Analysis.ComplexHessian.BedfordTaylorExistence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bedford–Taylor Pluripotential Theory: Existence, Comparison, and Ball Dirichlet Solvability

Unconditional standard-Lean-axioms formalization of the pluripotential Monge–Ampère theorems of
Eric Bedford and B. A. Taylor (*Invent. Math.* **37**, 1976, pp. 1–44; *Acta Math.* **148**,
1982, pp. 1–40) on `EuclideanSpace ℂ (Fin n)` with Lebesgue measure `MeasureTheory.volume` and
smooth density $2^n \det(\partial\bar\partial \varphi) = 2^n H_n[\varphi]$:

1. **Existence and weak continuity of $(dd^c u)^n$** (`Complex.exists_isBedfordTaylorMeasureOn`):
   for every open set `Ω ⊆ ℂⁿ` and every continuous plurisubharmonic function `u` on `Ω`, there
   exists a (unique) Borel measure `μ` satisfying `Complex.IsBedfordTaylorMeasureOn Ω u μ`,
   constructed unconditionally via `Complex.bedfordTaylorRieszMeasure`. Combining this with
   standard-Lean-axioms uniqueness and mollification in
   `PaperLib.Analysis.ComplexHessian.BedfordTaylor` yields
   `Complex.isBedfordTaylorMeasureOn_bedfordTaylorMeasure`,
   `Complex.bedfordTaylorMeasure_restrict_self`, and open-subset locality
   `Complex.bedfordTaylorMeasure_restrict_eq_of_eqOn`.
2. **Pluripotential comparison principle** (`Complex.bedfordTaylor_comparison_principle`):
   for `1 ≤ n` and bounded open `Ω ⊆ ℂⁿ`, if `u, v ∈ C(closure Ω)` are plurisubharmonic on `Ω`
   with `(dd^c v)^n|_Ω ≤ (dd^c u)^n|_Ω` and `u ≤ v` on `frontier Ω`, then `u ≤ v` on `Ω` (and
   on `closure Ω`, `Complex.bedfordTaylor_comparison_principle_closure`, with Euclidean-ball
   specialization `Complex.bedfordTaylor_comparison_principle_ball`).
3. **Dirichlet problem on Euclidean balls** (`Complex.bedfordTaylor_exists_dirichlet_ball`):
   for `1 ≤ n`, `z₀ ∈ ℂⁿ`, `r > 0`, continuous nonnegative `f` on `closedBall z₀ r`, and
   continuous boundary data `g` on `sphere z₀ r`, there exists `u ∈ C(closedBall z₀ r)`
   plurisubharmonic on `ball z₀ r` solving `(dd^c u)^n = f dV` on `ball z₀ r` with `u = g` on
   `sphere z₀ r` (unique on `closedBall z₀ r` via
   `Complex.eqOn_closedBall_of_isPluripotentialMASol_ball`).
4. **Base cases and hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   smooth uniqueness on Euclidean balls (`Complex.eqOn_closedBall_of_smooth_ball_ma`),
   failure of `Complex.bedfordTaylor_comparison_principle` at `n = 0`
   (`Complex.not_bedfordTaylor_comparison_dim_zero`), on unbounded open domains
   (`Complex.not_bedfordTaylor_comparison_unbounded`), and without plurisubharmonicity of `u` in
   nonlinear dimension `n = 2` (`Complex.not_smooth_ball_comparison_without_psh`), and failure of
   `Complex.bedfordTaylor_exists_dirichlet_ball` at `n = 0`
   (`Complex.not_bedfordTaylor_dirichlet_ball_dim_zero`).

## Main declarations

* `Complex.exists_isBedfordTaylorMeasureOn`,
  `Complex.isBedfordTaylorMeasureOn_bedfordTaylorMeasure`,
  `Complex.bedfordTaylorMeasure_restrict_self`,
  `Complex.bedfordTaylorMeasure_restrict_eq_of_eqOn`.
* `Complex.bedfordTaylor_comparison_principle`,
  `Complex.bedfordTaylor_comparison_principle_closure`,
  `Complex.bedfordTaylor_comparison_principle_ball`,
  `Complex.eqOn_closedBall_of_isPluripotentialMASol_ball`.
* `Complex.bedfordTaylor_exists_dirichlet_ball`,
  `Complex.existsUnique_isPluripotentialMASol_ball`.
* Base cases (under standard Lean axioms) & sharpness counterexamples:
  `Complex.eqOn_closedBall_of_smooth_ball_ma`,
  `Complex.not_bedfordTaylor_comparison_dim_zero`,
  `Complex.not_bedfordTaylor_comparison_unbounded`,
  `Complex.not_bedfordTaylor_dirichlet_ball_dim_zero`,
  `Complex.not_smooth_ball_comparison_without_psh`.

## Source correspondence

* E. Bedford and B. A. Taylor, *The Dirichlet problem for a complex Monge–Ampère equation*,
  Invent. Math. **37** (1976), 1–44 (Theorem A, §§2–3, Proposition 2.9, Corollary 6.3, Theorem 8.3).
* E. Bedford and B. A. Taylor, *A new capacity for plurisubharmonic functions*,
  Acta Math. **148** (1982), 1–40 (Theorem 4.1).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal InnerProductSpace Topology

namespace Complex

section TheoremsAndCorollaries

variable {n : ℕ}

/-- **Bedford–Taylor Monge–Ampère measure existence and local uniform convergence**
(Bedford & Taylor, *Invent. Math.* **37**, 1976, pp. 1–44): for every open set `Ω ⊆ ℂⁿ` and every
continuous plurisubharmonic function `u` on `Ω`, there exists a Borel measure `μ` on `ℂⁿ`
supported on `Ω` and finite on compact subsets of `Ω` such that along every sequence of `C²`
plurisubharmonic functions converging locally uniformly to `u` on an open subset `U ⊆ Ω`, the
classical Monge–Ampère measures `2 ^ n H_n[φ_k] dV` converge weakly to `μ` against compactly
supported test functions `χ ∈ C_c(ℂⁿ, ℝ)` with `tsupport χ ⊆ U`. -/
theorem exists_isBedfordTaylorMeasureOn {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    ∃ μ : Measure (EuclideanSpace ℂ (Fin n)), IsBedfordTaylorMeasureOn Ω u μ :=
  ⟨bedfordTaylorRieszMeasure hΩ hu_cont hu_psh,
    isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu_cont hu_psh⟩

/-- The canonical operator `Complex.bedfordTaylorMeasure Ω u` satisfies
`Complex.IsBedfordTaylorMeasureOn Ω u (bedfordTaylorMeasure Ω u)` for every continuous
plurisubharmonic function `u` on an open set `Ω ⊆ ℂⁿ`. -/
theorem isBedfordTaylorMeasureOn_bedfordTaylorMeasure
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    IsBedfordTaylorMeasureOn Ω u (bedfordTaylorMeasure Ω u) :=
  isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
    (exists_isBedfordTaylorMeasureOn hΩ hu_cont hu_psh)

/-- For continuous plurisubharmonic `u` on an open set `Ω ⊆ ℂⁿ`, `bedfordTaylorMeasure Ω u` is
already restricted to `Ω`. -/
theorem bedfordTaylorMeasure_restrict_self
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    (bedfordTaylorMeasure Ω u).restrict Ω = bedfordTaylorMeasure Ω u :=
  (isBedfordTaylorMeasureOn_bedfordTaylorMeasure hΩ hu_cont hu_psh).1

/-- **Open-subset locality of `Complex.bedfordTaylorMeasure`**: if `u₁` on open `Ω₁ ⊆ ℂⁿ` and `u₂`
on open `Ω₂ ⊆ ℂⁿ` are continuous and plurisubharmonic and agree on an open subset `U ⊆ Ω₁ ∩ Ω₂`,
then `(bedfordTaylorMeasure Ω₁ u₁).restrict U = (bedfordTaylorMeasure Ω₂ u₂).restrict U`. -/
theorem bedfordTaylorMeasure_restrict_eq_of_eqOn
    {Ω₁ Ω₂ U : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hU : IsOpen U) (hU₁ : U ⊆ Ω₁) (hU₂ : U ⊆ Ω₂)
    {u₁ u₂ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu₁_cont : ContinuousOn u₁ Ω₁) (hu₁_psh : IsPlurisubharmonicOn (fun z ↦ (u₁ z : EReal)) Ω₁)
    (hu₂_cont : ContinuousOn u₂ Ω₂) (hu₂_psh : IsPlurisubharmonicOn (fun z ↦ (u₂ z : EReal)) Ω₂)
    (hEq : EqOn u₁ u₂ U) :
    (bedfordTaylorMeasure Ω₁ u₁).restrict U = (bedfordTaylorMeasure Ω₂ u₂).restrict U :=
  (isBedfordTaylorMeasureOn_bedfordTaylorMeasure hΩ₁ hu₁_cont hu₁_psh).restrict_eq_of_eqOn
    hU hU₁ hU₂ (hu₁_cont.mono hU₁) (hu₁_psh.mono hU₁) hEq
    (isBedfordTaylorMeasureOn_bedfordTaylorMeasure hΩ₂ hu₂_cont hu₂_psh)

/-- **Bedford–Taylor pluripotential comparison principle**
(Bedford & Taylor, *Invent. Math.* **37**, 1976, pp. 1–44; *Acta Math.* **148**, 1982, pp. 1–40):
on any bounded open set `Ω ⊆ ℂⁿ` (`1 ≤ n`), if `u, v ∈ C(closure Ω)` are plurisubharmonic on `Ω`,
`(dd^c v)^n|_Ω ≤ (dd^c u)^n|_Ω`, and `u ≤ v` on `frontier Ω`, then `u ≤ v` throughout `Ω`. -/
theorem bedfordTaylor_comparison_principle (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {u v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω)
    (hmeas : (bedfordTaylorMeasure Ω v).restrict Ω ≤ (bedfordTaylorMeasure Ω u).restrict Ω)
    (hfr : ∀ z ∈ frontier Ω, u z ≤ v z) :
    ∀ z ∈ Ω, u z ≤ v z :=
  bedfordTaylor_comparison_principle_of_riesz hn hΩ hΩ_bdd hu_cont hv_cont hu_psh hv_psh
    hmeas hfr

/-- Closure-inclusive form of `Complex.bedfordTaylor_comparison_principle`: `u ≤ v` on
`closure Ω`. -/
theorem bedfordTaylor_comparison_principle_closure (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {u v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω)
    (hmeas : (bedfordTaylorMeasure Ω v).restrict Ω ≤ (bedfordTaylorMeasure Ω u).restrict Ω)
    (hfr : ∀ z ∈ frontier Ω, u z ≤ v z) :
    ∀ z ∈ closure Ω, u z ≤ v z := fun z hz ↦ by
  by_cases hzΩ : z ∈ Ω
  · exact bedfordTaylor_comparison_principle hn hΩ hΩ_bdd hu_cont hv_cont hu_psh hv_psh
      hmeas hfr z hzΩ
  · exact hfr z ⟨hz, fun hint ↦ hzΩ (interior_subset hint)⟩

/-- Euclidean-ball specialization of the Bedford–Taylor comparison principle on `closedBall z₀ r`
with open-domain measure locality from ambient `Ω₁, Ω₂` containing `ball z₀ r`. -/
theorem bedfordTaylor_comparison_principle_ball (hn : 1 ≤ n)
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {u v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedBall z₀ r)) (hv_cont : ContinuousOn v (closedBall z₀ r))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball z₀ r))
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) (ball z₀ r))
    (hmeas : (bedfordTaylorMeasure (ball z₀ r) v).restrict (ball z₀ r) ≤
      (bedfordTaylorMeasure (ball z₀ r) u).restrict (ball z₀ r))
    (hsph : ∀ z ∈ sphere z₀ r, u z ≤ v z) :
    ∀ z ∈ closedBall z₀ r, u z ≤ v z := by
  have hcl : closure (ball z₀ r) = closedBall z₀ r := closure_ball z₀ hr.ne'
  have hfr : frontier (ball z₀ r) = sphere z₀ r := frontier_ball z₀ hr.ne'
  rw [← hcl] at hu_cont hv_cont ⊢
  exact bedfordTaylor_comparison_principle_closure hn isOpen_ball isBounded_ball hu_cont hv_cont
    hu_psh hv_psh hmeas (fun z hz ↦ hsph z (hfr ▸ hz))

/-- Uniqueness on `closedBall z₀ r` (`1 ≤ n`, `r > 0`) for continuous plurisubharmonic solutions of
`(dd^c u)^n = f(z)\,dV` on `ball z₀ r` with identical boundary values on `sphere z₀ r`. -/
theorem eqOn_closedBall_of_isPluripotentialMASol_ball (hn : 1 ≤ n)
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {u v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedBall z₀ r)) (hv_cont : ContinuousOn v (closedBall z₀ r))
    (hu_sol : IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) u)
    (hv_sol : IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) v)
    (hsph : EqOn u v (sphere z₀ r)) :
    EqOn u v (closedBall z₀ r) := fun z hz ↦
  le_antisymm
    (bedfordTaylor_comparison_principle_ball hn hr hu_cont hv_cont hu_sol.2.1 hv_sol.2.1
      (by rw [hv_sol.2.2, hu_sol.2.2]) (fun _ hw ↦ (hsph hw).le) z hz)
    (bedfordTaylor_comparison_principle_ball hn hr hv_cont hu_cont hv_sol.2.1 hu_sol.2.1
      (by rw [hu_sol.2.2, hv_sol.2.2]) (fun _ hw ↦ (hsph hw).ge) z hz)

/-- **Bedford–Taylor Dirichlet solvability on Euclidean balls**
(Bedford & Taylor, *Invent. Math.* **37**, 1976, pp. 1–44): for `1 ≤ n`, `z₀ ∈ ℂⁿ`, `r > 0`, every
continuous nonnegative right-hand side `f` on `closedBall z₀ r`, and every continuous boundary
function `g` on `sphere z₀ r`, there exists `u ∈ C(closedBall z₀ r)` plurisubharmonic on
`ball z₀ r` solving `(dd^c u)^n = f dV` on `ball z₀ r` with `u = g` on `sphere z₀ r`. -/
theorem bedfordTaylor_exists_dirichlet_ball (hn : 1 ≤ n)
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closedBall z₀ r)) (hf_nn : ∀ z ∈ closedBall z₀ r, 0 ≤ f z)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg_cont : ContinuousOn g (sphere z₀ r)) :
    ∃ u : EuclideanSpace ℂ (Fin n) → ℝ,
      ContinuousOn u (closedBall z₀ r) ∧
      IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) u ∧
      EqOn u g (sphere z₀ r) :=
  exists_isPluripotentialMASol_ball_dirichlet hn hr hf_cont hf_nn hg_cont

/-- Unique solvability (up to `EqOn` on `closedBall z₀ r`) of the Bedford–Taylor Dirichlet problem
on Euclidean balls `ball z₀ r ⊆ ℂⁿ` (`1 ≤ n`, `r > 0`). -/
theorem existsUnique_isPluripotentialMASol_ball (hn : 1 ≤ n)
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closedBall z₀ r)) (hf_nn : ∀ z ∈ closedBall z₀ r, 0 ≤ f z)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg_cont : ContinuousOn g (sphere z₀ r)) :
    ∃ u : EuclideanSpace ℂ (Fin n) → ℝ,
      ContinuousOn u (closedBall z₀ r) ∧
      IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) u ∧
      EqOn u g (sphere z₀ r) ∧
      ∀ v, ContinuousOn v (closedBall z₀ r) →
        IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) v →
        EqOn v g (sphere z₀ r) → EqOn v u (closedBall z₀ r) := by
  obtain ⟨u, hu_cont, hu_sol, hu_bdry⟩ :=
    bedfordTaylor_exists_dirichlet_ball hn hr hf_cont hf_nn hg_cont
  exact ⟨u, hu_cont, hu_sol, hu_bdry, fun v hv_cont hv_sol hv_bdry ↦
    eqOn_closedBall_of_isPluripotentialMASol_ball hn hr hv_cont hu_cont hv_sol hu_sol
      (hv_bdry.trans hu_bdry.symm)⟩

end TheoremsAndCorollaries

section StandardLeanAxiomsBaseCasesAndSharpness

variable {n : ℕ}

/-- **Classical $C^2$ uniqueness on Euclidean balls (under standard Lean axioms)**: any two `C²`
plurisubharmonic solutions of `(dd^c u)^n = f(z)\,dV` on `ball z₀ r ⊆ ℂⁿ` (`1 ≤ n`, `r > 0`)
continuous up to `closedBall z₀ r` and agreeing on `sphere z₀ r` agree throughout
`closedBall z₀ r`. -/
theorem eqOn_closedBall_of_smooth_ball_ma (hn : 1 ≤ n)
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {u v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (ball z₀ r)) (hv_c2 : ContDiffOn ℝ 2 v (ball z₀ r))
    (hu_cont : ContinuousOn u (closedBall z₀ r)) (hv_cont : ContinuousOn v (closedBall z₀ r))
    (hu_sol : IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) u)
    (hv_sol : IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) v)
    (hsph : EqOn u v (sphere z₀ r)) :
    EqOn u v (closedBall z₀ r) := by
  have hden_eq : ∀ z ∈ ball z₀ r, complexHessianOp n u z = complexHessianOp n v z := by
    have hmeas : (bedfordTaylorMeasure (ball z₀ r) u).restrict (ball z₀ r) =
        (bedfordTaylorMeasure (ball z₀ r) v).restrict (ball z₀ r) :=
      hu_sol.2.2.trans hv_sol.2.2.symm
    rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn isOpen_ball hu_c2 hu_sol.2.1,
      bedfordTaylorMeasure_eq_withDensity_of_contDiffOn isOpen_ball hv_c2 hv_sol.2.1,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_self,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_self] at hmeas
    have hcu : ContinuousOn (fun z ↦ (2 : ℝ) ^ n * complexHessianOp n u z) (ball z₀ r) :=
      continuousOn_const.mul (continuousOn_complexHessianOp_self isOpen_ball hu_c2)
    have hcv : ContinuousOn (fun z ↦ (2 : ℝ) ^ n * complexHessianOp n v z) (ball z₀ r) :=
      continuousOn_const.mul (continuousOn_complexHessianOp_self isOpen_ball hv_c2)
    have hnnu : ∀ z ∈ ball z₀ r, 0 ≤ (2 : ℝ) ^ n * complexHessianOp n u z := fun z hz ↦
      mul_nonneg (by positivity)
        (complexHessianOp_self_nonneg_of_isPlurisubharmonicOn isOpen_ball hu_c2 hu_sol.2.1 z hz)
    have hnnv : ∀ z ∈ ball z₀ r, 0 ≤ (2 : ℝ) ^ n * complexHessianOp n v z := fun z hz ↦
      mul_nonneg (by positivity)
        (complexHessianOp_self_nonneg_of_isPlurisubharmonicOn isOpen_ball hv_c2 hv_sol.2.1 z hz)
    intro z hz
    have h1 := leOn_of_withDensity_restrict_le isOpen_ball hcu hcv hnnv hmeas.le z hz
    have h2 := leOn_of_withDensity_restrict_le isOpen_ball hcv hcu hnnu hmeas.ge z hz
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  intro z hz
  rcases eq_or_lt_of_le (mem_closedBall.mp hz) with heq | hlt
  · exact hsph (mem_sphere.mpr heq)
  · exact le_antisymm
      (smooth_ball_comparison hn hr hu_c2 hv_c2 hu_sol.2.1 hu_cont hv_cont
        (fun w hw ↦ (hden_eq w hw).ge) (fun w hw ↦ (hsph hw).le) z (mem_ball.mpr hlt))
      (smooth_ball_comparison hn hr hv_c2 hu_c2 hv_sol.2.1 hv_cont hu_cont
        (fun w hw ↦ (hden_eq w hw).le) (fun w hw ↦ (hsph hw).ge) z (mem_ball.mpr hlt))

/-- **Sharpness (under standard Lean axioms) of `1 ≤ n` in
`Complex.bedfordTaylor_comparison_principle`**: at complex dimension `n = 0`, `Ω = Set.univ` is
open and bounded with `frontier Ω = ∅`, and `u ≡ 1`, `v ≡ 0` are continuous plurisubharmonic
functions satisfying `(bedfordTaylorMeasure Ω v).restrict Ω ≤ (bedfordTaylorMeasure Ω u).restrict Ω`
and vacuously `u ≤ v` on `frontier Ω`, yet `u 0 > v 0`. -/
theorem not_bedfordTaylor_comparison_dim_zero :
    let Ω : Set (EuclideanSpace ℂ (Fin 0)) := Set.univ
    let u : EuclideanSpace ℂ (Fin 0) → ℝ := fun _ ↦ 1
    let v : EuclideanSpace ℂ (Fin 0) → ℝ := fun _ ↦ 0
    IsOpen Ω ∧ IsBounded Ω ∧
      ContinuousOn u (closure Ω) ∧ ContinuousOn v (closure Ω) ∧
      IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
      IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω ∧
      (bedfordTaylorMeasure Ω v).restrict Ω ≤ (bedfordTaylorMeasure Ω u).restrict Ω ∧
      (∀ z ∈ frontier Ω, u z ≤ v z) ∧ ∃ z ∈ Ω, ¬ u z ≤ v z := by
  intro Ω u v
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω :=
    isPlurisubharmonicOn_coe_const 1 Ω
  have hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω :=
    isPlurisubharmonicOn_coe_const 0 Ω
  have hbdd : IsBounded Ω :=
    Metric.isBounded_iff_subset_closedBall 0 |>.2
      ⟨1, fun z _ ↦ by simp [Subsingleton.elim z 0]⟩
  refine ⟨isOpen_univ, hbdd, continuousOn_const, continuousOn_const, hu_psh, hv_psh, ?_,
    fun z hz ↦ by simp [Ω] at hz, ⟨0, mem_univ 0, by norm_num [u, v]⟩⟩
  rw [bedfordTaylorMeasure_zero_dim, bedfordTaylorMeasure_zero_dim]

/-- **Sharpness (under standard Lean axioms) of `IsBounded Ω` in
`Complex.bedfordTaylor_comparison_principle`**: on the unbounded open set `Ω = Set.univ ⊆ ℂ¹`
(`1 ≤ 1`), `u ≡ 1` and `v ≡ 0` are smooth plurisubharmonic functions satisfying
`(bedfordTaylorMeasure Ω v).restrict Ω ≤ (bedfordTaylorMeasure Ω u).restrict Ω` and vacuously
`u ≤ v` on `frontier Ω = ∅`, yet `u 0 > v 0`. -/
theorem not_bedfordTaylor_comparison_unbounded :
    let Ω : Set (EuclideanSpace ℂ (Fin 1)) := Set.univ
    let u : EuclideanSpace ℂ (Fin 1) → ℝ := fun _ ↦ 1
    let v : EuclideanSpace ℂ (Fin 1) → ℝ := fun _ ↦ 0
    1 ≤ (1 : ℕ) ∧ IsOpen Ω ∧
      ContinuousOn u (closure Ω) ∧ ContinuousOn v (closure Ω) ∧
      IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
      IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω ∧
      (bedfordTaylorMeasure Ω v).restrict Ω ≤ (bedfordTaylorMeasure Ω u).restrict Ω ∧
      (∀ z ∈ frontier Ω, u z ≤ v z) ∧ ∃ z ∈ Ω, ¬ u z ≤ v z := by
  intro Ω u v
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω :=
    isPlurisubharmonicOn_coe_const 1 Ω
  have hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Ω :=
    isPlurisubharmonicOn_coe_const 0 Ω
  refine ⟨le_rfl, isOpen_univ, continuousOn_const, continuousOn_const, hu_psh, hv_psh, ?_,
    fun z hz ↦ by simp [Ω] at hz, ⟨0, mem_univ 0, by norm_num [u, v]⟩⟩
  rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn (u := v) isOpen_univ contDiffOn_const
      hv_psh,
    bedfordTaylorMeasure_eq_withDensity_of_contDiffOn (u := u) isOpen_univ contDiffOn_const
      hu_psh]
  simp [u, v, complexHessianOp_const le_rfl]

/-- **Sharpness (under standard Lean axioms) of `1 ≤ n` in
`Complex.bedfordTaylor_exists_dirichlet_ball`**: at complex dimension `n = 0`, on `ball 0 1 ⊆ ℂ⁰`
with `f ≡ 2` and `g ≡ 0`, no function `u` satisfies
`IsPluripotentialMASol (ball 0 1) (fun z _ ↦ 2) u` because `(dd^c u)^0 = volume` whereas
`2 dV ≠ volume` on the nonempty open singleton `ball 0 1`. -/
theorem not_bedfordTaylor_dirichlet_ball_dim_zero :
    let z₀ : EuclideanSpace ℂ (Fin 0) := 0
    let r : ℝ := 1
    let f : EuclideanSpace ℂ (Fin 0) → ℝ := fun _ ↦ 2
    let g : EuclideanSpace ℂ (Fin 0) → ℝ := fun _ ↦ 0
    0 < r ∧ ContinuousOn f (closedBall z₀ r) ∧ (∀ z ∈ closedBall z₀ r, 0 ≤ f z) ∧
      ContinuousOn g (sphere z₀ r) ∧
      ¬ ∃ u : EuclideanSpace ℂ (Fin 0) → ℝ,
        ContinuousOn u (closedBall z₀ r) ∧
        IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) u ∧
        EqOn u g (sphere z₀ r) := by
  intro z₀ r f g
  refine ⟨zero_lt_one, continuousOn_const, fun _ _ ↦ by norm_num [f], continuousOn_const, ?_⟩
  rintro ⟨u, _, ⟨_, _, hmeas⟩, _⟩
  rw [bedfordTaylorMeasure_zero_dim,
    Measure.restrict_restrict isOpen_ball.measurableSet, inter_self] at hmeas
  have hle : ∀ z ∈ ball z₀ r, (2 : ℝ) ≤ 1 := by
    have h1 : ((volume : Measure (EuclideanSpace ℂ (Fin 0))).withDensity
        (fun _ ↦ ENNReal.ofReal (2 : ℝ))).restrict (ball z₀ r) ≤
        (volume.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ))).restrict (ball z₀ r) := by
      simpa [f] using hmeas.ge
    exact leOn_of_withDensity_restrict_le isOpen_ball continuousOn_const continuousOn_const
      (fun _ _ ↦ zero_le_one) h1
  have hbad := hle 0 (mem_ball_self zero_lt_one)
  norm_num at hbad

/-- **Sharpness (under standard Lean axioms) of plurisubharmonicity of `u` in Monge–Ampère
comparison**: on the unit ball `ball 0 1 ⊆ ℂ²` (`1 ≤ 2`), the smooth non-plurisubharmonic function
`u(z) = 1 - ‖z‖²` and the smooth plurisubharmonic function `v ≡ 0` satisfy every remaining
hypothesis of `Complex.smooth_ball_comparison` — including
`complexHessianOp 2 v z ≤ complexHessianOp 2 u z` (`0 ≤ (-1)² = 1`) throughout `ball 0 1` and
`u = v = 0` on `sphere 0 1` — yet `u 0 = 1 > 0 = v 0`. -/
theorem not_smooth_ball_comparison_without_psh :
    let u : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ 1 - ‖z‖ ^ 2
    let v : EuclideanSpace ℂ (Fin 2) → ℝ := fun _ ↦ 0
    1 ≤ (2 : ℕ) ∧ (0 : ℝ) < 1 ∧
      ContDiffOn ℝ 2 u (ball 0 1) ∧ ContDiffOn ℝ 2 v (ball 0 1) ∧
      IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) (ball 0 1) ∧
      ContinuousOn u (closedBall 0 1) ∧ ContinuousOn v (closedBall 0 1) ∧
      (∀ z ∈ ball 0 1, complexHessianOp 2 v z ≤ complexHessianOp 2 u z) ∧
      (∀ z ∈ sphere 0 1, u z ≤ v z) ∧ ¬ ∀ z ∈ ball 0 1, u z ≤ v z := by
  intro u v
  have hu_cd : ContDiff ℝ 2 u := contDiff_const.sub (contDiff_norm_sq ℂ)
  have hu_op : ∀ z : EuclideanSpace ℂ (Fin 2), complexHessianOp 2 u z = 1 := fun z ↦ by
    have heq : u = fun w : EuclideanSpace ℂ (Fin 2) ↦
        ((-1 : ℝ) • fun y : EuclideanSpace ℂ (Fin 2) ↦ ‖y‖ ^ 2) w + 1 := by
      ext w; simp [u]; ring
    rw [heq, complexHessianOp_add_const, complexHessianOp_smul, complexHessianOp_norm_sq,
      Nat.choose_self, Nat.cast_one]
    norm_num
  have hv_op : ∀ z : EuclideanSpace ℂ (Fin 2), complexHessianOp 2 v z = 0 :=
    complexHessianOp_const (by omega) 0
  refine ⟨by omega, zero_lt_one, hu_cd.contDiffOn, contDiffOn_const,
    isPlurisubharmonicOn_coe_const 0 (ball 0 1), hu_cd.continuous.continuousOn, continuousOn_const,
    fun z _ ↦ by rw [hv_op, hu_op]; norm_num,
    fun z hz ↦ ?_, fun hall ↦ ?_⟩
  · dsimp only [u, v]
    rw [show ‖z‖ = 1 by simpa using mem_sphere_zero_iff_norm.mp hz]
    norm_num
  · have h0 := hall 0 (mem_ball_self zero_lt_one)
    norm_num [u, v] at h0

end StandardLeanAxiomsBaseCasesAndSharpness

end Complex
