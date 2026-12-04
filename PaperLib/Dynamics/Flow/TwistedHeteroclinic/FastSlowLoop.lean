/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.TwistedHeteroclinic.Melnikov
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fenichel–Deng Persistence and Strong Inclination of Fast–Slow Twisted Heteroclinic Loops

Building on `PaperLib.Dynamics.Flow.TwistedHeteroclinic.Melnikov`, this module states the
geometric singular perturbation pillar for persistence and strong inclination of three-dimensional
fast–slow twisted heteroclinic loops, together with `@[megatheorem_corollary]` consequences for
Shilnikov return-exponent divergence and equilibrium/pulse-swap symmetry:

1. **Fenichel–Deng persistence and strong inclination pillar
   (`PaperLib.Dynamics.fenichel_deng_fastSlow_twisted_loop_persistence`)**: given a singular
   fast–slow heteroclinic loop (`PaperLib.Dynamics.IsFastSlowSingularLoop`), nonzero
   two-parameter fast Melnikov Jacobian determinant (`PaperLib.Dynamics.fastMelnikovDet ≠ 0`),
   and opposite-sign slow-variable Melnikov integrals (`PaperLib.Dynamics.fastMelnikovU > 0` on
   the fast front and `< 0` on the fast back), there exists $\varepsilon_0 > 0$ such that for
   all $\varepsilon \in (0, \varepsilon_0)$ the perturbed three-dimensional fast–slow ODE admits
   a genuine Sandstede twisted heteroclinic loop (`Dynamics.IsSandstedeTwistedLoop`) at
   $\omega^*(\varepsilon) \to (D_0, \mu_0)$ with slow weak
   eigenvalues $\lambda_2^\iota(\varepsilon) / \varepsilon \to g_\iota'(u_\iota) < 0$, $O(1)$ fast
   unstable eigenvalues $\lambda_3^\iota(\varepsilon) \to
   \mathrm{planarFastUnstableEig}(\Phi, \kappa_\iota(u_\iota), u_\iota, D_0, \mu_0) > 0$,
   parameter Melnikov vectors converging to the singular fast Melnikov vectors, and the 1D adjoint
   normalization $\psi_\iota^\varepsilon(0)_1 = -\dot{q}_\iota(0)$ with
   $\psi_\iota^\varepsilon(0)_0 \to \ddot{q}_\iota(0)$.
2. **Corollaries (`PaperLib.Dynamics.fenichel_deng_shilnikov_ratio_tendsto_atTop`,
   `PaperLib.Dynamics.fenichel_deng_sandstedeEta_tendsto_atTop`,
   `PaperLib.Dynamics.fenichel_deng_fastSlow_twisted_loop_persistence_symm`)**:
   $O(\varepsilon^{-1})$ divergence of Shilnikov eigenvalue ratios $\beta_\iota(\varepsilon) \to
   +\infty$, divergence of every Sandstede return exponent
   $\eta(\beta_1(\varepsilon), \beta_2(\varepsilon), N, k) \to +\infty$ ($k < N$), and persistence
   of the index-swapped back–front twisted heteroclinic loop.

## Main declarations

* `PaperLib.Dynamics.planarFastUnstableEig`: positive unstable eigenvalue of the planar fast
  linearization at a saddle critical point $(\kappa, 0)$.
* `PaperLib.Dynamics.IsPersistedFastSlowDomains`,
  `PaperLib.Dynamics.IsPersistedFastSlowAsymptotics`,
  `PaperLib.Dynamics.IsPersistedFastSlowNormalization`: domain compatibility, $\varepsilon \to 0^+$
  asymptotic predicates, and initial section/adjoint normalization for persisted fast–slow loops.
* `PaperLib.Dynamics.fenichel_deng_fastSlow_twisted_loop_persistence` (`megatheorem`):
  Fenichel–Deng–Lin–Kuehn singular persistence and strong inclination theorem.
* `PaperLib.Dynamics.fenichel_deng_shilnikov_ratio_tendsto_atTop` (`@[megatheorem_corollary]`):
  divergence $\beta_1(\varepsilon), \beta_2(\varepsilon) \to +\infty$ as $\varepsilon \to 0^+$.
* `PaperLib.Dynamics.fenichel_deng_sandstedeEta_tendsto_atTop` (`@[megatheorem_corollary]`):
  divergence $\eta(\beta_1(\varepsilon), \beta_2(\varepsilon), N, k) \to +\infty$ for
  $0 \le k < N$.
* `PaperLib.Dynamics.fenichel_deng_fastSlow_twisted_loop_persistence_symm`
  (`@[megatheorem_corollary]`): index-swapped twisted loop persistence for $N$-back bifurcation.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Dynamics

open _root_.Dynamics

/-- Positive unstable eigenvalue
$\frac{1}{2}\bigl(\partial_s\Phi + \sqrt{(\partial_s\Phi)^2 + 4 \partial_q\Phi}\bigr)$ of the
planar fast saddle linearization $\begin{pmatrix} 0 & 1 \\ \partial_q\Phi & \partial_s\Phi
\end{pmatrix}$ at $(q_0, 0)$ when $\partial_q\Phi(q_0, 0, u, D, \mu) > 0$. -/
@[expose] noncomputable def planarFastUnstableEig
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q₀ u D μ : ℝ) : ℝ :=
  let tr := deriv (fun s ↦ Φ q₀ s u D μ) 0
  let detNeg := deriv (fun q ↦ Φ q 0 u D μ) q₀
  (tr + Real.sqrt (tr ^ 2 + 4 * detNeg)) / 2

/-- Definitional equality for `PaperLib.Dynamics.planarFastUnstableEig`. -/
lemma planarFastUnstableEig_def
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q₀ u D μ : ℝ) :
    planarFastUnstableEig Φ q₀ u D μ =
      (deriv (fun s ↦ Φ q₀ s u D μ) 0 +
        Real.sqrt (deriv (fun s ↦ Φ q₀ s u D μ) 0 ^ 2 +
          4 * deriv (fun q ↦ Φ q 0 u D μ) q₀)) / 2 := rfl

/-- Strict positivity of `planarFastUnstableEig` at any planar fast saddle ($\partial_q\Phi >
0$). -/
theorem planarFastUnstableEig_pos
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q₀ u D μ : ℝ}
    (hq : 0 < deriv (fun q ↦ Φ q 0 u D μ) q₀) :
    0 < planarFastUnstableEig Φ q₀ u D μ := by
  rw [planarFastUnstableEig_def]
  set tr := deriv (fun s ↦ Φ q₀ s u D μ) 0
  have hlt : |tr| < Real.sqrt (tr ^ 2 + 4 * deriv (fun q ↦ Φ q 0 u D μ) q₀) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg tr) (by linarith)
  have hneg : -tr ≤ |tr| := neg_le_abs tr
  linarith

/-- In the undamped case $\partial_s\Phi(q_0, s, u, D, \mu) \equiv 0$, `planarFastUnstableEig`
simplifies to $\sqrt{\partial_q\Phi(q_0, 0, u, D, \mu)}$. -/
theorem planarFastUnstableEig_of_undamped
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {q₀ u D μ : ℝ}
    (hs : deriv (fun s ↦ Φ q₀ s u D μ) 0 = 0) :
    planarFastUnstableEig Φ q₀ u D μ = Real.sqrt (deriv (fun q ↦ Φ q 0 u D μ) q₀) := by
  rw [planarFastUnstableEig_def, hs]
  have h4 : (0 : ℝ) ^ 2 + 4 * deriv (fun q ↦ Φ q 0 u D μ) q₀ =
      (2 : ℝ) ^ 2 * deriv (fun q ↦ Φ q 0 u D μ) q₀ := by ring
  rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- Persisted phase-space and parameter-domain compatibility for singular perturbation of a
fast–slow heteroclinic loop: every state $x \in \Omega$ satisfies $x_2 \in U_{\mathrm{dom}}$, and
$W \subseteq W_{D\mu}$ contains the singular parameter point $(D_0, \mu_0)$. -/
@[expose] def IsPersistedFastSlowDomains
    (Udom : Set ℝ) (W_Dμ : Set (ℝ × ℝ)) (D₀ μ₀ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) : Prop :=
  (∀ x ∈ Ω, x 2 ∈ Udom) ∧ W ⊆ W_Dμ ∧ (D₀, μ₀) ∈ W

/-- Definitional equality for `PaperLib.Dynamics.IsPersistedFastSlowDomains`. -/
lemma isPersistedFastSlowDomains_def
    (Udom : Set ℝ) (W_Dμ : Set (ℝ × ℝ)) (D₀ μ₀ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) :
    IsPersistedFastSlowDomains Udom W_Dμ D₀ μ₀ Ω W =
      ((∀ x ∈ Ω, x 2 ∈ Udom) ∧ W ⊆ W_Dμ ∧ (D₀, μ₀) ∈ W) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPersistedFastSlowDomains`. -/
@[grind =]
theorem isPersistedFastSlowDomains_iff
    {Udom : Set ℝ} {W_Dμ : Set (ℝ × ℝ)} {D₀ μ₀ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} :
    IsPersistedFastSlowDomains Udom W_Dμ D₀ μ₀ Ω W ↔
      (∀ x ∈ Ω, x 2 ∈ Udom) ∧ W ⊆ W_Dμ ∧ (D₀, μ₀) ∈ W := Iff.rfl

/-- Singular $\varepsilon \to 0^+$ asymptotic limits along a persisted fast–slow twisted loop:
$\omega^*(\varepsilon) \to (D_0, \mu_0)$, $\lambda_2^\iota(\varepsilon) / \varepsilon \to
g_\iota'(u_\iota)$, $\lambda_3^\iota(\varepsilon) \to \mathrm{planarFastUnstableEig}$, parameter
Melnikov vectors converge to the singular fast Melnikov vectors, and the first adjoint
coordinates satisfy $\psi_f^\varepsilon(0)_0 \to \ddot{q}_f(0)$ and
$\psi_b^\varepsilon(0)_0 \to \ddot{q}_b(0)$ under the 1D scaling normalization
$\psi_\iota^\varepsilon(0)_1 = -\dot{q}_\iota(0)$. -/
@[expose] def IsPersistedFastSlowAsymptotics
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D₀ μ₀ u₁ u₂ : ℝ) (κ₁ κ₂ qf qb : ℝ → ℝ)
    (ωStar : ℝ → ℝ × ℝ) (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ)
    (γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Tendsto ωStar (𝓝[>] 0) (𝓝 (D₀, μ₀)) ∧
    Tendsto (fun ε ↦ lam2₁ ε / ε) (𝓝[>] 0)
      (𝓝 (deriv (fun u ↦ Ψ (κ₁ u) u D₀ μ₀) u₁)) ∧
    Tendsto (fun ε ↦ lam2₂ ε / ε) (𝓝[>] 0)
      (𝓝 (deriv (fun u ↦ Ψ (κ₂ u) u D₀ μ₀) u₂)) ∧
    Tendsto lam3₁ (𝓝[>] 0) (𝓝 (planarFastUnstableEig Φ (κ₁ u₁) u₁ D₀ μ₀)) ∧
    Tendsto lam3₂ (𝓝[>] 0) (𝓝 (planarFastUnstableEig Φ (κ₂ u₂) u₂ D₀ μ₀)) ∧
    Tendsto (fun ε ↦ paramMelnikovVec
      (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
        (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
      (ωStar ε) (γf ε) (ψf ε)) (𝓝[>] 0)
      (𝓝 (fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            u₁ (D₀, μ₀) (1, 0) qf,
          fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            u₁ (D₀, μ₀) (0, 1) qf)) ∧
    Tendsto (fun ε ↦ paramMelnikovVec
      (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
        (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
      (ωStar ε) (γb ε) (ψb ε)) (𝓝[>] 0)
      (𝓝 (fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            u₂ (D₀, μ₀) (1, 0) qb,
          fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            u₂ (D₀, μ₀) (0, 1) qb)) ∧
    Tendsto (fun ε ↦ ψf ε 0 0) (𝓝[>] 0) (𝓝 (deriv (deriv qf) 0)) ∧
    Tendsto (fun ε ↦ ψb ε 0 0) (𝓝[>] 0) (𝓝 (deriv (deriv qb) 0))

/-- Definitional equality for `PaperLib.Dynamics.IsPersistedFastSlowAsymptotics`. -/
lemma isPersistedFastSlowAsymptotics_def
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D₀ μ₀ u₁ u₂ : ℝ) (κ₁ κ₂ qf qb : ℝ → ℝ)
    (ωStar : ℝ → ℝ × ℝ) (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ)
    (γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsPersistedFastSlowAsymptotics Φ Ψ D₀ μ₀ u₁ u₂ κ₁ κ₂ qf qb
        ωStar lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb =
      (Tendsto ωStar (𝓝[>] 0) (𝓝 (D₀, μ₀)) ∧
        Tendsto (fun ε ↦ lam2₁ ε / ε) (𝓝[>] 0)
          (𝓝 (deriv (fun u ↦ Ψ (κ₁ u) u D₀ μ₀) u₁)) ∧
        Tendsto (fun ε ↦ lam2₂ ε / ε) (𝓝[>] 0)
          (𝓝 (deriv (fun u ↦ Ψ (κ₂ u) u D₀ μ₀) u₂)) ∧
        Tendsto lam3₁ (𝓝[>] 0) (𝓝 (planarFastUnstableEig Φ (κ₁ u₁) u₁ D₀ μ₀)) ∧
        Tendsto lam3₂ (𝓝[>] 0) (𝓝 (planarFastUnstableEig Φ (κ₂ u₂) u₂ D₀ μ₀)) ∧
        Tendsto (fun ε ↦ paramMelnikovVec
          (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
          (ωStar ε) (γf ε) (ψf ε)) (𝓝[>] 0)
          (𝓝 (fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
                u₁ (D₀, μ₀) (1, 0) qf,
              fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
                u₁ (D₀, μ₀) (0, 1) qf)) ∧
        Tendsto (fun ε ↦ paramMelnikovVec
          (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
          (ωStar ε) (γb ε) (ψb ε)) (𝓝[>] 0)
          (𝓝 (fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
                u₂ (D₀, μ₀) (1, 0) qb,
              fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
                u₂ (D₀, μ₀) (0, 1) qb)) ∧
        Tendsto (fun ε ↦ ψf ε 0 0) (𝓝[>] 0) (𝓝 (deriv (deriv qf) 0)) ∧
        Tendsto (fun ε ↦ ψb ε 0 0) (𝓝[>] 0) (𝓝 (deriv (deriv qb) 0))) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPersistedFastSlowAsymptotics`. -/
@[grind =]
theorem isPersistedFastSlowAsymptotics_iff
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {D₀ μ₀ u₁ u₂ : ℝ} {κ₁ κ₂ qf qb : ℝ → ℝ}
    {ωStar : ℝ → ℝ × ℝ} {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ}
    {γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsPersistedFastSlowAsymptotics Φ Ψ D₀ μ₀ u₁ u₂ κ₁ κ₂ qf qb
        ωStar lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb ↔
      Tendsto ωStar (𝓝[>] 0) (𝓝 (D₀, μ₀)) ∧
        Tendsto (fun ε ↦ lam2₁ ε / ε) (𝓝[>] 0)
          (𝓝 (deriv (fun u ↦ Ψ (κ₁ u) u D₀ μ₀) u₁)) ∧
        Tendsto (fun ε ↦ lam2₂ ε / ε) (𝓝[>] 0)
          (𝓝 (deriv (fun u ↦ Ψ (κ₂ u) u D₀ μ₀) u₂)) ∧
        Tendsto lam3₁ (𝓝[>] 0) (𝓝 (planarFastUnstableEig Φ (κ₁ u₁) u₁ D₀ μ₀)) ∧
        Tendsto lam3₂ (𝓝[>] 0) (𝓝 (planarFastUnstableEig Φ (κ₂ u₂) u₂ D₀ μ₀)) ∧
        Tendsto (fun ε ↦ paramMelnikovVec
          (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
          (ωStar ε) (γf ε) (ψf ε)) (𝓝[>] 0)
          (𝓝 (fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
                u₁ (D₀, μ₀) (1, 0) qf,
              fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
                u₁ (D₀, μ₀) (0, 1) qf)) ∧
        Tendsto (fun ε ↦ paramMelnikovVec
          (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
          (ωStar ε) (γb ε) (ψb ε)) (𝓝[>] 0)
          (𝓝 (fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
                u₂ (D₀, μ₀) (1, 0) qb,
              fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
                u₂ (D₀, μ₀) (0, 1) qb)) ∧
        Tendsto (fun ε ↦ ψf ε 0 0) (𝓝[>] 0) (𝓝 (deriv (deriv qf) 0)) ∧
        Tendsto (fun ε ↦ ψb ε 0 0) (𝓝[>] 0) (𝓝 (deriv (deriv qb) 0)) := Iff.rfl

/-- Index-swap symmetry of `PaperLib.Dynamics.IsPersistedFastSlowAsymptotics` under exchanging
front and back data $(u_1, \kappa_1, q_f, \lambda_2^1, \lambda_3^1, \gamma_f, \psi_f)
\leftrightarrow (u_2, \kappa_2, q_b, \lambda_2^2, \lambda_3^2, \gamma_b, \psi_b)$. -/
theorem IsPersistedFastSlowAsymptotics.symm
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {D₀ μ₀ u₁ u₂ : ℝ} {κ₁ κ₂ qf qb : ℝ → ℝ}
    {ωStar : ℝ → ℝ × ℝ} {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ}
    {γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsPersistedFastSlowAsymptotics Φ Ψ D₀ μ₀ u₁ u₂ κ₁ κ₂ qf qb
      ωStar lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb) :
    IsPersistedFastSlowAsymptotics Φ Ψ D₀ μ₀ u₂ u₁ κ₂ κ₁ qb qf
      ωStar lam2₂ lam3₂ lam2₁ lam3₁ γb γf ψb ψf := by
  rcases h with ⟨hω, h2₁, h2₂, h3₁, h3₂, hMf, hMb, hψf, hψb⟩
  exact ⟨hω, h2₂, h2₁, h3₂, h3₁, hMb, hMf, hψb, hψf⟩

/-- Transverse section pinning and 1D adjoint scaling normalization at $\xi = 0$ for a persisted
fast–slow heteroclinic loop relative to the singular profiles $(q_f, q_b)$ in layers $(u_1, u_2)$:
$\gamma_f(0) \in \Sigma^\perp\bigl((q_f(0), \dot{q}_f(0), u_1), (\dot{q}_f(0), \ddot{q}_f(0),
0)\bigr)$, $\gamma_b(0) \in \Sigma^\perp\bigl((q_b(0), \dot{q}_b(0), u_2), (\dot{q}_b(0),
\ddot{q}_b(0), 0)\bigr)$, $\psi_f(0)_1 = -\dot{q}_f(0)$, and $\psi_b(0)_1 = -\dot{q}_b(0)$. -/
@[expose] def IsPersistedFastSlowNormalization
    (u₁ u₂ : ℝ) (qf qb : ℝ → ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  γf 0 ∈ orthoSection !₂[qf 0, deriv qf 0, u₁] !₂[deriv qf 0, deriv (deriv qf) 0, 0] ∧
    γb 0 ∈ orthoSection !₂[qb 0, deriv qb 0, u₂] !₂[deriv qb 0, deriv (deriv qb) 0, 0] ∧
    ψf 0 1 = -deriv qf 0 ∧
    ψb 0 1 = -deriv qb 0

/-- Definitional equality for `PaperLib.Dynamics.IsPersistedFastSlowNormalization`. -/
lemma isPersistedFastSlowNormalization_def
    (u₁ u₂ : ℝ) (qf qb : ℝ → ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsPersistedFastSlowNormalization u₁ u₂ qf qb γf γb ψf ψb =
      (γf 0 ∈ orthoSection !₂[qf 0, deriv qf 0, u₁] !₂[deriv qf 0, deriv (deriv qf) 0, 0] ∧
        γb 0 ∈ orthoSection !₂[qb 0, deriv qb 0, u₂] !₂[deriv qb 0, deriv (deriv qb) 0, 0] ∧
        ψf 0 1 = -deriv qf 0 ∧
        ψb 0 1 = -deriv qb 0) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPersistedFastSlowNormalization`. -/
@[grind =]
theorem isPersistedFastSlowNormalization_iff
    {u₁ u₂ : ℝ} {qf qb : ℝ → ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsPersistedFastSlowNormalization u₁ u₂ qf qb γf γb ψf ψb ↔
      γf 0 ∈ orthoSection !₂[qf 0, deriv qf 0, u₁] !₂[deriv qf 0, deriv (deriv qf) 0, 0] ∧
        γb 0 ∈ orthoSection !₂[qb 0, deriv qb 0, u₂] !₂[deriv qb 0, deriv (deriv qb) 0, 0] ∧
        ψf 0 1 = -deriv qf 0 ∧
        ψb 0 1 = -deriv qb 0 := Iff.rfl

/-- Index-swap symmetry of `PaperLib.Dynamics.IsPersistedFastSlowNormalization` under exchanging
front and back data $(u_1, q_f, \gamma_f, \psi_f) \leftrightarrow (u_2, q_b, \gamma_b, \psi_b)$. -/
theorem IsPersistedFastSlowNormalization.symm
    {u₁ u₂ : ℝ} {qf qb : ℝ → ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsPersistedFastSlowNormalization u₁ u₂ qf qb γf γb ψf ψb) :
    IsPersistedFastSlowNormalization u₂ u₁ qb qf γb γf ψb ψf := by
  rcases h with ⟨hSf, hSb, hψf, hψb⟩
  exact ⟨hSb, hSf, hψb, hψf⟩

/-- **Fenichel–Deng Persistence and Strong Inclination of Fast–Slow Twisted Heteroclinic Loops**
(Fenichel 1979, *J. Differential Equations* **31**, 53–98; Deng 1989, *J. Differential Equations*
**79**, 189–231; Deng 1991, *SIAM J. Math. Anal.* **22**(3), 653–679; Lin 1990, *Proc. Roy. Soc.
Edinburgh Sect. A* **116**, 295–325; Kuehn 2015, *Multiple Time Scale Dynamics*, Springer):

Given a singular fast–slow heteroclinic loop (`IsFastSlowSingularLoop`), a nonzero two-parameter
fast Melnikov determinant (`fastMelnikovDet ≠ 0`), and opposite-sign slow-variable fast Melnikov
integrals (`fastMelnikovU > 0` along $q_f$ and `fastMelnikovU < 0` along $q_b$), there exist
$\varepsilon_0 > 0$, open domains $\Omega \subseteq \mathbb{R} \times \mathbb{R} \times
U_{\mathrm{dom}}$ and $W \subseteq W_{D\mu}$ containing $(D_0, \mu_0)$, and $\varepsilon$-indexed
families of bifurcation parameters $\omega^*(\varepsilon) \in W$, eigenvalues, primary front/back
heteroclinic orbits $\gamma_f^\varepsilon, \gamma_b^\varepsilon$, bounded adjoint variational modes
$\psi_f^\varepsilon, \psi_b^\varepsilon$ normalized by `IsPersistedFastSlowNormalization`, and
rescaled asymptotic vectors satisfying all of Sandstede's twisted heteroclinic loop hypotheses
(`IsSandstedeTwistedLoop`), together with all singular asymptotic limits
(`IsPersistedFastSlowAsymptotics`) as $\varepsilon \to 0^+$. -/
megatheorem fenichel_deng_fastSlow_twisted_loop_persistence
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Udom : Set ℝ) (W_Dμ : Set (ℝ × ℝ))
    (D₀ μ₀ u₁ u₂ a₁ b₁ a₂ b₂ : ℝ)
    (κ₁ κ₂ qf qb : ℝ → ℝ)
    (hSing : IsFastSlowSingularLoop (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
      (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2)
      Udom W_Dμ (D₀, μ₀) u₁ u₂ a₁ b₁ a₂ b₂ κ₁ κ₂ qf qb)
    (hDet : fastMelnikovDet (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
      u₁ u₂ (D₀, μ₀) (1, 0) (0, 1) qf qb ≠ 0)
    (hTwistF : 0 < fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2) u₁ (D₀, μ₀) qf)
    (hTwistB : fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2) u₂ (D₀, μ₀) qb < 0) :
    ∃ (ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
      (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
        ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₀ ∧
      IsPersistedFastSlowDomains Udom W_Dμ D₀ μ₀ Ω W ∧
      (∀ ε ∈ Ioo 0 ε₀,
        IsSandstedeTwistedLoop Ω W (ωStar ε)
          (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
          (fun _ ↦ !₂[κ₁ u₁, 0, u₁])
          (fun _ ↦ !₂[κ₂ u₂, 0, u₂])
          (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
          (γf ε) (γb ε) (ψf ε) (ψb ε)
          (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
          (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε) ∧
        IsPersistedFastSlowNormalization u₁ u₂ qf qb (γf ε) (γb ε) (ψf ε) (ψb ε)) ∧
      IsPersistedFastSlowAsymptotics Φ Ψ D₀ μ₀ u₁ u₂ κ₁ κ₂ qf qb
        ωStar lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb

private lemma tendsto_atTop_shilnikov_ratio_of_slow_fast
    {lam2 lam3 : ℝ → ℝ} {g' μFast : ℝ}
    (hg' : g' < 0) (hμ : 0 < μFast)
    (h2 : Tendsto (fun ε ↦ lam2 ε / ε) (𝓝[>] 0) (𝓝 g'))
    (h3 : Tendsto lam3 (𝓝[>] 0) (𝓝 μFast)) :
    Tendsto (fun ε ↦ -lam3 ε / lam2 ε) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro B
  set M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hneg_pos : 0 < -g' := neg_pos.mpr hg'
  have h2_neg : Tendsto (fun ε ↦ -lam2 ε / ε) (𝓝[>] 0) (𝓝 (-g')) :=
    h2.neg.congr fun ε ↦ by ring
  have hU2 : Ioo ((-g') / 2) (2 * (-g')) ∈ 𝓝 (-g') :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hU3 : Ioi (μFast / 2) ∈ 𝓝 μFast := Ioi_mem_nhds (by linarith)
  set δ : ℝ := μFast / (4 * (-g') * M) with hδ_def
  have hδ : 0 < δ := div_pos hμ (mul_pos (mul_pos (by norm_num) hneg_pos) hM_pos)
  filter_upwards [Ioo_mem_nhdsGT hδ, h2_neg.eventually hU2, h3.eventually hU3] with ε hε h2ε h3ε
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < δ := hε.2
  have hdiv_pos : 0 < -lam2 ε / ε := lt_trans (by linarith) h2ε.1
  have hneg_lam2_pos : 0 < -lam2 ε := by
    have := mul_pos hdiv_pos hε_pos
    rwa [div_mul_cancel₀ _ hε_pos.ne'] at this
  have hneg_lam2_lt : -lam2 ε < 2 * (-g') * ε := by
    have := mul_lt_mul_of_pos_right h2ε.2 hε_pos
    rwa [div_mul_cancel₀ _ hε_pos.ne'] at this
  have hprod_lt : (-lam2 ε) * M < μFast / 2 := by
    have h4pos : 0 < 4 * (-g') * M := mul_pos (mul_pos (by norm_num) hneg_pos) hM_pos
    have hεM : 2 * (-g') * ε * M < μFast / 2 := by
      have h1 : ε * (4 * (-g') * M) < μFast := by
        have := mul_lt_mul_of_pos_right hε_lt h4pos
        rwa [hδ_def, div_mul_cancel₀ _ h4pos.ne'] at this
      linarith
    exact lt_trans (mul_lt_mul_of_pos_right hneg_lam2_lt hM_pos) hεM
  have hle_B : B ≤ M := le_max_left B 1
  have hratio : M < lam3 ε / (-lam2 ε) := by
    rw [lt_div_iff₀ hneg_lam2_pos]
    have h3gt : μFast / 2 < lam3 ε := h3ε
    linarith
  have heq : -lam3 ε / lam2 ε = lam3 ε / (-lam2 ε) := by ring
  rw [heq]
  exact le_of_lt (lt_of_le_of_lt hle_B hratio)

/-- **Shilnikov Ratio Divergence of Persisted Fast–Slow Twisted Loops**: along the persisted
fast–slow twisted loop family of `fenichel_deng_fastSlow_twisted_loop_persistence`, both Shilnikov
eigenvalue ratios $\beta_\iota(\varepsilon) = -\lambda_3^\iota(\varepsilon) /
\lambda_2^\iota(\varepsilon)$ diverge to $+\infty$ as $\varepsilon \to 0^+$. -/
@[megatheorem_corollary]
theorem fenichel_deng_shilnikov_ratio_tendsto_atTop
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Udom : Set ℝ) (W_Dμ : Set (ℝ × ℝ))
    (D₀ μ₀ u₁ u₂ a₁ b₁ a₂ b₂ : ℝ)
    (κ₁ κ₂ qf qb : ℝ → ℝ)
    (hSing : IsFastSlowSingularLoop (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
      (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2)
      Udom W_Dμ (D₀, μ₀) u₁ u₂ a₁ b₁ a₂ b₂ κ₁ κ₂ qf qb)
    (hDet : fastMelnikovDet (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
      u₁ u₂ (D₀, μ₀) (1, 0) (0, 1) qf qb ≠ 0)
    (hTwistF : 0 < fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2) u₁ (D₀, μ₀) qf)
    (hTwistB : fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2) u₂ (D₀, μ₀) qb < 0) :
    ∃ (ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
      (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
        ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₀ ∧
      (∀ ε ∈ Ioo 0 ε₀,
        IsSandstedeTwistedLoop Ω W (ωStar ε)
          (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
          (fun _ ↦ !₂[κ₁ u₁, 0, u₁])
          (fun _ ↦ !₂[κ₂ u₂, 0, u₂])
          (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
          (γf ε) (γb ε) (ψf ε) (ψb ε)
          (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
          (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε)) ∧
      Tendsto (fun ε ↦ -lam3₁ ε / lam2₁ ε) (𝓝[>] 0) atTop ∧
      Tendsto (fun ε ↦ -lam3₂ ε / lam2₂ ε) (𝓝[>] 0) atTop := by
  obtain ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, _, hLoop, hAsym⟩ :=
    fenichel_deng_fastSlow_twisted_loop_persistence Φ Ψ Udom W_Dμ D₀ μ₀ u₁ u₂ a₁ b₁ a₂ b₂
      κ₁ κ₂ qf qb hSing hDet hTwistF hTwistB
  rcases hAsym with ⟨_, h2₁, h2₂, h3₁, h3₂, _, _, _, _⟩
  rcases hSing with ⟨_, _, _, _, _, hu₂₁, ha₁, hb₁, _, ha₂, hb₂, _,
    _, _, _, hκ₁_sad, hκ₂_sad, _, hg₁', hg₂', _, _⟩
  have hμ₁ : 0 < planarFastUnstableEig Φ (κ₁ u₁) u₁ D₀ μ₀ :=
    planarFastUnstableEig_pos (hκ₁_sad u₁ ⟨by linarith, hb₁.le⟩).2
  have hμ₂ : 0 < planarFastUnstableEig Φ (κ₂ u₂) u₂ D₀ μ₀ :=
    planarFastUnstableEig_pos (hκ₂_sad u₂ ⟨ha₂.le, by linarith⟩).2
  exact ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, fun ε hε ↦ (hLoop ε hε).1,
    tendsto_atTop_shilnikov_ratio_of_slow_fast hg₁' hμ₁ h2₁ h3₁,
    tendsto_atTop_shilnikov_ratio_of_slow_fast hg₂' hμ₂ h2₂ h3₂⟩

/-- **Sandstede Return-Exponent Divergence as $\varepsilon \to 0^+$**: along the persisted
fast–slow twisted loop family, for every $N \ge 1$ and $0 \le k < N$, the return-time exponent
$\eta(-\lambda_3^1(\varepsilon)/\lambda_2^1(\varepsilon),
-\lambda_3^2(\varepsilon)/\lambda_2^2(\varepsilon), N, k)$ diverges to $+\infty$ as
$\varepsilon \to 0^+$. -/
@[megatheorem_corollary]
theorem fenichel_deng_sandstedeEta_tendsto_atTop
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Udom : Set ℝ) (W_Dμ : Set (ℝ × ℝ))
    (D₀ μ₀ u₁ u₂ a₁ b₁ a₂ b₂ : ℝ)
    (κ₁ κ₂ qf qb : ℝ → ℝ)
    (hSing : IsFastSlowSingularLoop (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
      (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2)
      Udom W_Dμ (D₀, μ₀) u₁ u₂ a₁ b₁ a₂ b₂ κ₁ κ₂ qf qb)
    (hDet : fastMelnikovDet (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
      u₁ u₂ (D₀, μ₀) (1, 0) (0, 1) qf qb ≠ 0)
    (hTwistF : 0 < fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2) u₁ (D₀, μ₀) qf)
    (hTwistB : fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2) u₂ (D₀, μ₀) qb < 0) :
    ∃ (ε₀ : ℝ) (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ),
      0 < ε₀ ∧
      ∀ ⦃N k : ℕ⦄, k < N →
        (∀ ε ∈ Ioo 0 ε₀,
          0 < sandstedeEta (-lam3₁ ε / lam2₁ ε) (-lam3₂ ε / lam2₂ ε) N k) ∧
        Tendsto (fun ε ↦ sandstedeEta (-lam3₁ ε / lam2₁ ε) (-lam3₂ ε / lam2₂ ε) N k)
          (𝓝[>] 0) atTop := by
  obtain ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, hLoop, hβ₁, hβ₂⟩ :=
    fenichel_deng_shilnikov_ratio_tendsto_atTop Φ Ψ Udom W_Dμ D₀ μ₀ u₁ u₂ a₁ b₁ a₂ b₂
      κ₁ κ₂ qf qb hSing hDet hTwistF hTwistB
  refine ⟨ε₀, lam2₁, lam3₁, lam2₂, lam3₂, hε₀, fun {N k} hk ↦ ⟨fun ε hε ↦ ?_, ?_⟩⟩
  · have hL := hLoop ε hε
    have hS₁ := hL.2.2.2.2.2.2.2.1
    have hS₂ := hL.2.2.2.2.2.2.2.2.1
    have hb₁ : 1 < -lam3₁ ε / lam2₁ ε := by
      have hpos : 0 < -lam2₁ ε := neg_pos.mpr hS₁.2.1
      rw [show -lam3₁ ε / lam2₁ ε = lam3₁ ε / (-lam2₁ ε) by ring, one_lt_div hpos]
      exact hS₁.2.2.2.1
    have hb₂ : 1 < -lam3₂ ε / lam2₂ ε := by
      have hpos : 0 < -lam2₂ ε := neg_pos.mpr hS₂.2.1
      rw [show -lam3₂ ε / lam2₂ ε = lam3₂ ε / (-lam2₂ ε) by ring, one_lt_div hpos]
      exact hS₂.2.2.2.1
    exact sandstedeEta_pos (le_trans zero_le_one hb₁.le)
      (lt_trans hb₁ (lt_mul_of_one_lt_right (lt_trans zero_lt_one hb₁) hb₂)) hk
  · rw [tendsto_atTop]
    intro B
    set M : ℝ := max (B + 2) 2
    filter_upwards [hβ₁.eventually (Ici_mem_atTop M), hβ₂.eventually (Ici_mem_atTop M)]
      with ε h1 h2
    have h1_gt : 1 < -lam3₁ ε / lam2₁ ε := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      (le_trans (le_max_right _ _) h1)
    have h2_gt : 1 < -lam3₂ ε / lam2₂ ε := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      (le_trans (le_max_right _ _) h2)
    have hanti := strictAntiOn_sandstedeEta h1_gt h2_gt N
    have hge_pred : sandstedeEta (-lam3₁ ε / lam2₁ ε) (-lam3₂ ε / lam2₂ ε) N (N - 1) ≤
        sandstedeEta (-lam3₁ ε / lam2₁ ε) (-lam3₂ ε / lam2₂ ε) N k := by
      rcases eq_or_lt_of_le (show k ≤ N - 1 by omega) with rfl | hlt
      · exact le_rfl
      · exact (hanti (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) hlt).le
    rw [sandstedeEta_pred _ _ (by omega)] at hge_pred
    have hM_ge1 : (1 : ℝ) ≤ M := le_trans (by norm_num) (le_max_right (B + 2) 2)
    have hprod_ge : M ≤ (-lam3₁ ε / lam2₁ ε) * (-lam3₂ ε / lam2₂ ε) := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ (-lam3₁ ε / lam2₁ ε) * (-lam3₂ ε / lam2₂ ε) :=
          mul_le_mul h1 (le_trans hM_ge1 h2) zero_le_one (le_trans zero_le_one h1_gt.le)
    have hB : B + 2 ≤ M := le_max_left (B + 2) 2
    linarith

/-- **Index-Swapped Persistence of Fast–Slow Twisted Loops**: for every $\varepsilon \in (0,
\varepsilon_0)$, the equilibrium- and pulse-swapped tuple $(X_2, X_1, \gamma_b^\varepsilon,
\gamma_f^\varepsilon, \psi_b^\varepsilon, \psi_f^\varepsilon)$ also satisfies all of Sandstede's
twisted heteroclinic loop hypotheses at $\omega^*(\varepsilon)$. -/
@[megatheorem_corollary]
theorem fenichel_deng_fastSlow_twisted_loop_persistence_symm
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Udom : Set ℝ) (W_Dμ : Set (ℝ × ℝ))
    (D₀ μ₀ u₁ u₂ a₁ b₁ a₂ b₂ : ℝ)
    (κ₁ κ₂ qf qb : ℝ → ℝ)
    (hSing : IsFastSlowSingularLoop (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
      (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2)
      Udom W_Dμ (D₀, μ₀) u₁ u₂ a₁ b₁ a₂ b₂ κ₁ κ₂ qf qb)
    (hDet : fastMelnikovDet (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
      u₁ u₂ (D₀, μ₀) (1, 0) (0, 1) qf qb ≠ 0)
    (hTwistF : 0 < fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2) u₁ (D₀, μ₀) qf)
    (hTwistB : fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2) u₂ (D₀, μ₀) qb < 0) :
    ∃ (ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam1₂ lam2₂ lam3₂ lam1₁ lam2₁ lam3₁ : ℝ → ℝ)
      (γb γf ψb ψf : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
      (vbMinus vfPlus vfMinus vbPlus wbPlus wfMinus wfPlus wbMinus :
        ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₀ ∧
      (∀ ε ∈ Ioo 0 ε₀,
        IsSandstedeTwistedLoop Ω W (ωStar ε)
          (fun p ↦ fastSlowVecField (fun q s u (ω : ℝ × ℝ) ↦ Φ q s u ω.1 ω.2)
            (fun q u (ω : ℝ × ℝ) ↦ Ψ q u ω.1 ω.2) p.2 ε p.1)
          (fun _ ↦ !₂[κ₂ u₂, 0, u₂])
          (fun _ ↦ !₂[κ₁ u₁, 0, u₁])
          (lam1₂ ε) (lam2₂ ε) (lam3₂ ε) (lam1₁ ε) (lam2₁ ε) (lam3₁ ε)
          (γb ε) (γf ε) (ψb ε) (ψf ε)
          (vbMinus ε) (vfPlus ε) (vfMinus ε) (vbPlus ε)
          (wbPlus ε) (wfMinus ε) (wfPlus ε) (wbMinus ε)) ∧
      Tendsto ωStar (𝓝[>] 0) (𝓝 (D₀, μ₀)) := by
  obtain ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, _, hLoop, hAsym⟩ :=
    fenichel_deng_fastSlow_twisted_loop_persistence Φ Ψ Udom W_Dμ D₀ μ₀ u₁ u₂ a₁ b₁ a₂ b₂
      κ₁ κ₂ qf qb hSing hDet hTwistF hTwistB
  exact ⟨ε₀, Ω, W, ωStar, lam1₂, lam2₂, lam3₂, lam1₁, lam2₁, lam3₁,
    γb, γf, ψb, ψf, vbMinus, vfPlus, vfMinus, vbPlus, wbPlus, wfMinus, wfPlus, wbMinus,
    hε₀, fun ε hε ↦ (hLoop ε hε).1.symm, hAsym.1⟩

end PaperLib.Dynamics
