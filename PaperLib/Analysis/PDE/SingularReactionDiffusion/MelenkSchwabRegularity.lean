/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.Defs

import PaperLib.Meta.Megatheorem
import PaperLib.Analysis.PDE.SingularReactionDiffusion.BoundaryLayerResidual
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Melenk--Schwab Analytic Elliptic Regularity and Vishik--Lyusternik Decomposition

Establishes the planar $\varepsilon$-explicit analytic elliptic regularity pillar and the
constructive Vishik--Lyusternik asymptotic decomposition of J. M. Melenk and C. Schwab (1998,
*SIAM J. Numer. Anal.* **35**(4), 1520--1557, Theorems 2.2 and 2.3; J. M. Melenk, 2002, *Lecture
Notes in Mathematics* **1796**, Springer, Theorems 2.2.1 and 2.3.4) on real-analytic bounded planar
domains, together with their BVP-transfer, weak-classical coupling, and exponentially small
remainder corollaries:

1. **`PaperLib.PDE.melenkSchwab_planar_analytic_regularity`**: canonical external elliptic
   regularity megatheorem giving global $\varepsilon$-explicit Cauchy--Sobolev derivative estimates
   $\|D^\alpha u_\varepsilon\|_{L^2(\Omega)} \le
   C K^{|\alpha|} \max(|\alpha|, \varepsilon^{-1})^{|\alpha|}$ for all $\varepsilon \in (0, 1]$ and
   $\alpha \in \mathbb{N}^2$.
2. **`PaperLib.PDE.melenkSchwab_planar_analytic_regularity_zero`** and
   **`PaperLib.PDE.melenkSchwab_planar_bdyLayer_decomposition`**: proved unconditionally under
   standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the former covers the
   homogeneous-forcing base case and the latter provides the $M$-term Vishik--Lyusternik smooth +
   boundary-layer + remainder decomposition $u = w_M + U_M^{\mathrm{BL}} + r_M$ in boundary-fitted
   normal--arclength collar coordinates $(\rho, \theta)$ for every $\beta \in (0, \sqrt{c_b})$ via
   `PaperLib.SingularReactionDiffusion.exists_melenkSchwab_planar_bdyLayer_decomposition`.
3. **`@[megatheorem_corollary]` consequences**:
   - `PaperLib.PDE.melenkSchwab_planar_analytic_regularity_of_bvp`: transfers the Cauchy--Sobolev
     derivative estimates to *every* smooth classical solution via
     `eq_on_closure_of_satisfiesReactionDiffusionBVP2D`;
   - `PaperLib.PDE.exists_unique_weak_and_analytic_classical_solution_2d`: couples Lax--Milgram
     $H_0^1(\Omega)$ solvability with real-analytic classical regularity;
   - `PaperLib.PDE.melenkSchwab_planar_bdyLayer_decomposition_exp_remainder`: optimizes the
     truncation order $2 M + 2 \approx \delta / \varepsilon$ to obtain an exponentially small
     remainder $\|D^\alpha r_\varepsilon\|_{L^2(\Omega)} \le C'_k \varepsilon^{-k}
     e^{-\gamma_r / \varepsilon}$.

## Main results

* `PaperLib.PDE.melenkSchwab_planar_analytic_regularity`
* `PaperLib.PDE.melenkSchwab_planar_analytic_regularity_zero`
* `PaperLib.PDE.melenkSchwab_planar_bdyLayer_decomposition`
* `PaperLib.PDE.melenkSchwab_planar_analytic_regularity_of_bvp`
* `PaperLib.PDE.exists_unique_weak_and_analytic_classical_solution_2d`
* `PaperLib.PDE.melenkSchwab_planar_bdyLayer_decomposition_exp_remainder`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602` (Theorems 2.2 and 2.3).
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`,
  DOI: `10.1007/b84212` (Theorems 2.2.1 and 2.3.4).
-/

public section

noncomputable section

namespace PaperLib.PDE

open _root_.MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- **Melenk--Schwab planar $\varepsilon$-explicit real-analytic elliptic regularity**
(J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557, Theorem 2.2,
DOI: `10.1137/S0036142997317602`; J. M. Melenk, *hp-Finite Element Methods for Singular
Perturbations*, Lecture Notes in Mathematics, vol. 1796, Springer, 2002, Theorem 2.2.1,
DOI: `10.1007/b84212`): on any real-analytic bounded planar domain $\Omega \subset \mathbb{R}^2$
with real-analytic reaction-diffusion data $(b, f)$ satisfying $b \ge c_b > 0$ on $\Omega$, there
exist constants $C, K > 0$ such that for every $\varepsilon \in (0, 1]$ there exists a smooth
classical solution $u_\varepsilon \in C^\infty(\mathbb{R}^2)$ of
$-\varepsilon^2 \Delta u_\varepsilon + b u_\varepsilon = f$ in $\Omega$, $u_\varepsilon = 0$ on
$\partial\Omega$, satisfying
$\|\partial_x^{\alpha_1} \partial_y^{\alpha_2} u_\varepsilon\|_{L^2(\Omega)} \le
C K^{\alpha_1 + \alpha_2} \max(\alpha_1 + \alpha_2, \varepsilon^{-1})^{\alpha_1 + \alpha_2}$
for all $\alpha_1, \alpha_2 \in \mathbb{N}$. -/
megatheorem melenkSchwab_planar_analytic_regularity
    {Ω : Set (ℝ × ℝ)} (hΩ : IsAnalyticBoundedDomain2D Ω)
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f) :
    ∃ C > 0, ∃ K > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧
        SatisfiesReactionDiffusionBVP2D Ω ε b f u ∧
        ∀ α₁ α₂ : ℕ,
          Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ u pt.1 pt.2) ^ 2) ≤
            C * K ^ (α₁ + α₂) * max ((α₁ + α₂ : ℕ) : ℝ) (ε⁻¹) ^ (α₁ + α₂)

/-- **Homogeneous-forcing base case of Melenk--Schwab analytic regularity** (proved unconditionally
under standard Lean axioms): for any planar set $\Omega \subset \mathbb{R}^2$ and reaction
coefficient $b$ with zero forcing $f \equiv 0$, the zero solution $u \equiv 0$ satisfies the
uniform Cauchy--Sobolev derivative bounds for every $\varepsilon \in (0, 1]$ with $C = K = 1$. -/
theorem melenkSchwab_planar_analytic_regularity_zero
    (Ω : Set (ℝ × ℝ)) (b : ℝ × ℝ → ℝ) :
    ∃ C > 0, ∃ K > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧
        SatisfiesReactionDiffusionBVP2D Ω ε b (fun _ ↦ 0) u ∧
        ∀ α₁ α₂ : ℕ,
          Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ u pt.1 pt.2) ^ 2) ≤
            C * K ^ (α₁ + α₂) * max ((α₁ + α₂ : ℕ) : ℝ) (ε⁻¹) ^ (α₁ + α₂) := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε ↦ ⟨fun _ ↦ 0, contDiff_const, ?_, ?_⟩⟩
  · exact ⟨fun pt _ ↦ reactionDiffusionOp2D_zero ε b pt, fun _ _ ↦ rfl⟩
  · intro α₁ α₂
    have hzero : ∀ pt : ℝ × ℝ, planarIteratedPartial α₁ α₂ (fun _ ↦ (0 : ℝ)) pt.1 pt.2 = 0 :=
      fun pt ↦ by rw [planarIteratedPartial_const]; split_ifs <;> rfl
    simp only [hzero, sq, mul_zero, integral_zero, Real.sqrt_zero]
    have hε0 : 0 < ε := hε.1
    positivity

/-- Non-degenerate joint-hypothesis witness for `melenkSchwab_planar_analytic_regularity`: the
open unit disk with constant positive reaction $b \equiv 1$ and nonzero forcing $f \equiv 1$. -/
example :
    ∃ (Ω : Set (ℝ × ℝ)) (b f : ℝ × ℝ → ℝ),
      IsAnalyticBoundedDomain2D Ω ∧ IsAnalyticReactionDiffusion2D Ω b f ∧
      (0, 0) ∈ Ω ∧ b (0, 0) = 1 ∧ f (0, 0) = 1 :=
  ⟨{x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 1}, fun _ ↦ 1, fun _ ↦ 1,
    isAnalyticBoundedDomain2D_unitDisk, isAnalyticReactionDiffusion2D_const _ zero_lt_one 1,
    by norm_num, rfl, rfl⟩

/-- **Melenk--Schwab Vishik--Lyusternik smooth + boundary-layer + remainder decomposition**
(J. M. Melenk and C. Schwab, *SIAM J. Numer. Anal.* **35** (1998), no. 4, 1520--1557,
Theorem 2.3; J. M. Melenk, *Lecture Notes in Mathematics*, vol. 1796, Springer, 2002,
Theorem 2.3.4), proved unconditionally under standard Lean axioms: on any real-analytic bounded
planar domain $\Omega \subset \mathbb{R}^2$ with connected boundary $\partial\Omega$ and
real-analytic reaction-diffusion data $(b, f)$ satisfying $b \ge c_b > 0$ on $\Omega$, for any
decay threshold $\beta \in (0, \sqrt{c_b})$, $\Omega$ admits an inward boundary collar chart
$(L, \rho_0, X, Y, \chi)$ and constants $C, K_w, K_1, K_2, K_3, K > 0$ and
$(C_{\mathrm{rem}, k})_{k \in \mathbb{N}}$ decomposing every smooth classical BVP solution $u$ as
$u = w_M + U_M^{\mathrm{BL}} + r_M$ whenever $\varepsilon \in (0, 1]$ and
$\varepsilon (2 M + 2) < K_3$. -/
theorem melenkSchwab_planar_bdyLayer_decomposition
    {Ω : Set (ℝ × ℝ)} (hΩ : IsAnalyticBoundedDomain2D Ω) (hfr : IsConnected (frontier Ω))
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f)
    {cb β : ℝ} (hcb : 0 < cb) (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt)
    (hβ0 : 0 < β) (hβ1 : β < Real.sqrt cb) :
    ∃ (L ρ₀ : ℝ) (X Y χ : ℝ → ℝ),
      IsBoundaryCollarChart2D Ω L ρ₀ X Y χ ∧
      ∃ C > 0, ∃ Kw > 0, ∃ K1 > 0, ∃ K2 > 0, ∃ K3 > 0, ∃ K > 0,
      ∃ Crem : ℕ → ℝ, (∀ k, 0 < Crem k) ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ M : ℕ, ε * ((2 * M + 2 : ℕ) : ℝ) < K3 →
          ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
            SatisfiesReactionDiffusionBVP2D Ω ε b f u →
            ∃ w_M uBL_M UBL_M r_M : ℝ × ℝ → ℝ,
              ContDiff ℝ (⊤ : ℕ∞) w_M ∧ ContDiff ℝ (⊤ : ℕ∞) uBL_M ∧
              ContDiff ℝ (⊤ : ℕ∞) UBL_M ∧ ContDiff ℝ (⊤ : ℕ∞) r_M ∧
              (∀ x ∈ closure Ω, u x = w_M x + UBL_M x + r_M x) ∧
              (∀ ρ θ : ℝ, uBL_M (ρ, θ + L) = uBL_M (ρ, θ)) ∧
              (∀ ρ ∈ Icc (0 : ℝ) ρ₀, ∀ θ : ℝ,
                UBL_M (boundaryCollarMap2D X Y (ρ, θ)) = χ ρ * uBL_M (ρ, θ)) ∧
              (∀ x ∈ closure Ω \ (boundaryCollarMap2D X Y '' (Icc 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L)),
                UBL_M x = 0) ∧
              (∀ α₁ α₂ : ℕ, ∀ pt ∈ Ω,
                |planarIteratedPartial α₁ α₂ w_M pt.1 pt.2| ≤
                  C * Kw ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
              (∀ m q : ℕ, ∀ ρ ∈ Icc (0 : ℝ) ρ₀, ∀ θ ∈ Ico (0 : ℝ) L,
                |planarIteratedPartial m q uBL_M ρ θ| ≤
                  C * (q.factorial : ℝ) * K2 ^ q * K1 ^ m * (ε⁻¹) ^ m *
                    Real.exp (-β * ρ / ε)) ∧
              SatisfiesPlanarDirichletBC Ω r_M ∧
              (∀ k α₁ α₂ : ℕ, α₁ + α₂ ≤ k →
                Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ r_M pt.1 pt.2) ^ 2) ≤
                  Crem k * (ε⁻¹) ^ k * (ε * K * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2)) :=
  PaperLib.SingularReactionDiffusion.exists_melenkSchwab_planar_bdyLayer_decomposition
    hΩ hfr hbf hcb hb_lo hβ0 hβ1

/-- **Uniqueness-transferred Cauchy--Sobolev regularity**: every smooth classical solution $u$ of
$-\varepsilon^2 \Delta u + b u = f$ in $\Omega$, $u = 0$ on $\partial\Omega$, satisfies the
Melenk--Schwab derivative bounds with uniform constants $C, K > 0$ independent of $\varepsilon$ and
$u$. -/
@[megatheorem_corollary]
theorem melenkSchwab_planar_analytic_regularity_of_bvp
    {Ω : Set (ℝ × ℝ)} (hΩ : IsAnalyticBoundedDomain2D Ω)
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f) :
    ∃ C > 0, ∃ K > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u → SatisfiesReactionDiffusionBVP2D Ω ε b f u →
      ∀ α₁ α₂ : ℕ,
        Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ u pt.1 pt.2) ^ 2) ≤
          C * K ^ (α₁ + α₂) * max ((α₁ + α₂ : ℕ) : ℝ) (ε⁻¹) ^ (α₁ + α₂) := by
  obtain ⟨C, hC, K, hK, hreg⟩ := melenkSchwab_planar_analytic_regularity hΩ hbf
  rcases hbf with ⟨_, _, _, _, _, _, _, _, cb, hcb, _, _, _, _, hb_lo⟩
  refine ⟨C, hC, K, hK, fun ε hε u hu hbvp α₁ α₂ ↦ ?_⟩
  obtain ⟨u₀, hu₀_cd, hu₀_bvp, hu₀_bd⟩ := hreg ε hε
  have huniq := eq_on_closure_of_satisfiesReactionDiffusionBVP2D hΩ.2.1 hΩ.2.2.1
    (fun pt hpt ↦ lt_of_lt_of_le hcb (hb_lo pt hpt)) hu hu₀_cd hbvp hu₀_bvp
  have hint_eq : (∫ pt in Ω, (planarIteratedPartial α₁ α₂ u pt.1 pt.2) ^ 2) =
      ∫ pt in Ω, (planarIteratedPartial α₁ α₂ u₀ pt.1 pt.2) ^ 2 :=
    setIntegral_congr_fun hΩ.2.1.measurableSet fun pt hpt ↦ by rw [huniq.2 α₁ α₂ pt hpt]
  rw [hint_eq]
  exact hu₀_bd α₁ α₂

/-- **Coupled weak `W1p0` ($H_0^1(\Omega)$) and smooth analytic classical solvability**: for every
real-analytic bounded planar domain $\Omega$, real-analytic reaction-diffusion data $(b, f)$, and
$\varepsilon \in (0, 1]$, the unique weak Dirichlet solution $u_\varepsilon \in \mathrm{W1p0}$ is
represented almost everywhere on $\Omega$ by a smooth classical BVP solution $u_{\mathrm{cl}}$
satisfying the Melenk--Schwab Cauchy--Sobolev derivative bounds. -/
@[megatheorem_corollary]
theorem exists_unique_weak_and_analytic_classical_solution_2d
    {Ω : Set (ℝ × ℝ)} (hΩ : IsAnalyticBoundedDomain2D Ω)
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f) :
    (∃ f_lp : PlanarL2 Ω,
      (f_lp : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (planarEucSet Ω)] (f ∘ eucTwoToProd)) ∧
    ∃ C > 0, ∃ K > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∀ (f_lp : PlanarL2 Ω),
        (f_lp : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (planarEucSet Ω)] (f ∘ eucTwoToProd) →
        ∃ (u_cl : ℝ × ℝ → ℝ) (u_weak : PlanarH10 hΩ.2.1),
          ContDiff ℝ (⊤ : ℕ∞) u_cl ∧
          SatisfiesReactionDiffusionBVP2D Ω ε b f u_cl ∧
          IsWeakReactionDiffusionDirichlet2D hΩ.2.1 ε b f_lp u_weak ∧
          (∀ v_weak : PlanarH10 hΩ.2.1,
            IsWeakReactionDiffusionDirichlet2D hΩ.2.1 ε b f_lp v_weak →
            v_weak = u_weak) ∧
          PlanarH10AeEq hΩ.2.1 u_weak u_cl ∧
          ∀ α₁ α₂ : ℕ,
            Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ u_cl pt.1 pt.2) ^ 2) ≤
              C * K ^ (α₁ + α₂) * max ((α₁ + α₂ : ℕ) : ℝ) (ε⁻¹) ^ (α₁ + α₂) := by
  refine ⟨exists_lp_ae_eq_of_isAnalyticReactionDiffusion2D hΩ.2.1 hΩ.2.2.1 hbf, ?_⟩
  obtain ⟨C, hC, K, hK, hreg⟩ := melenkSchwab_planar_analytic_regularity hΩ hbf
  rcases hbf with ⟨_, _, _, _, Cb, _, _, _, cb, hcb, hb_cd, _, _, hb_bd, hb_lo⟩
  have hb_hi : ∀ pt ∈ Ω, |b pt| ≤ Cb := fun pt hpt ↦ by
    simpa using hb_bd 0 0 pt hpt
  refine ⟨C, hC, K, hK, fun ε hε f_lp hf_lp ↦ ?_⟩
  obtain ⟨u_cl, hu_cd, hu_bvp, hu_bd⟩ := hreg ε hε
  obtain ⟨u_weak, huv, hweak⟩ := exists_w1p0_ae_eq_of_satisfiesReactionDiffusionBVP2D
    hΩ.2.1 hΩ.2.2.1 hε.1 hb_cd.continuous.continuousOn hb_hi f_lp hf_lp hu_cd hu_bvp
  have hexu := existsUnique_isWeakReactionDiffusionDirichlet2D hΩ.2.1 hε.1 hcb
    hb_cd.continuous.continuousOn hb_lo hb_hi f_lp
  exact ⟨u_cl, u_weak, hu_cd, hu_bvp, hweak,
    fun v_weak hv ↦ hexu.unique hv hweak, huv, hu_bd⟩

/-- **Exponentially small remainder decomposition**: optimizing the asymptotic expansion order
$2 M + 2 \approx \delta / \varepsilon$ in `melenkSchwab_planar_bdyLayer_decomposition` yields a
decomposition $u = w_\varepsilon + U_\varepsilon^{\mathrm{BL}} + r_\varepsilon$ whose remainder
satisfies $\|\partial_x^{\alpha_1} \partial_y^{\alpha_2} r_\varepsilon\|_{L^2(\Omega)} \le
C'_k \varepsilon^{-k} e^{-\gamma_r / \varepsilon}$ across all $\varepsilon \in (0, 1]$ and
$\alpha_1 + \alpha_2 \le k$. -/
@[megatheorem_corollary]
theorem melenkSchwab_planar_bdyLayer_decomposition_exp_remainder
    {Ω : Set (ℝ × ℝ)} (hΩ : IsAnalyticBoundedDomain2D Ω) (hfr : IsConnected (frontier Ω))
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f)
    {cb β : ℝ} (hcb : 0 < cb) (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt)
    (hβ0 : 0 < β) (hβ1 : β < Real.sqrt cb) :
    ∃ (L ρ₀ : ℝ) (X Y χ : ℝ → ℝ),
      IsBoundaryCollarChart2D Ω L ρ₀ X Y χ ∧
      ∃ C > 0, ∃ Kw > 0, ∃ K1 > 0, ∃ K2 > 0, ∃ γ_r > 0,
      ∃ Crem' : ℕ → ℝ, (∀ k, 0 < Crem' k) ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) u → SatisfiesReactionDiffusionBVP2D Ω ε b f u →
          ∃ w_ε uBL_ε UBL_ε r_ε : ℝ × ℝ → ℝ,
            ContDiff ℝ (⊤ : ℕ∞) w_ε ∧ ContDiff ℝ (⊤ : ℕ∞) uBL_ε ∧
            ContDiff ℝ (⊤ : ℕ∞) UBL_ε ∧ ContDiff ℝ (⊤ : ℕ∞) r_ε ∧
            (∀ x ∈ closure Ω, u x = w_ε x + UBL_ε x + r_ε x) ∧
            (∀ ρ θ : ℝ, uBL_ε (ρ, θ + L) = uBL_ε (ρ, θ)) ∧
            (∀ ρ ∈ Icc (0 : ℝ) ρ₀, ∀ θ : ℝ,
              UBL_ε (boundaryCollarMap2D X Y (ρ, θ)) = χ ρ * uBL_ε (ρ, θ)) ∧
            (∀ x ∈ closure Ω \ (boundaryCollarMap2D X Y '' (Icc 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L)),
              UBL_ε x = 0) ∧
            (∀ α₁ α₂ : ℕ, ∀ pt ∈ Ω,
              |planarIteratedPartial α₁ α₂ w_ε pt.1 pt.2| ≤
                C * Kw ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
            (∀ m q : ℕ, ∀ ρ ∈ Icc (0 : ℝ) ρ₀, ∀ θ ∈ Ico (0 : ℝ) L,
              |planarIteratedPartial m q uBL_ε ρ θ| ≤
                C * (q.factorial : ℝ) * K2 ^ q * K1 ^ m * (ε⁻¹) ^ m *
                  Real.exp (-β * ρ / ε)) ∧
            SatisfiesPlanarDirichletBC Ω r_ε ∧
            (∀ k α₁ α₂ : ℕ, α₁ + α₂ ≤ k →
              Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ r_ε pt.1 pt.2) ^ 2) ≤
                Crem' k * (ε⁻¹) ^ k * Real.exp (-γ_r / ε)) := by
  obtain ⟨L, ρ₀, X, Y, χ, hcollar, C, hC, Kw, hKw, K1, hK1, K2, hK2, K3, hK3, K, hK,
    Crem, hCrem, hdecomp⟩ :=
    melenkSchwab_planar_bdyLayer_decomposition hΩ hfr hbf hcb hb_lo hβ0 hβ1
  obtain ⟨Cu, hCu, Ku, hKu, hreg_bvp⟩ := melenkSchwab_planar_analytic_regularity_of_bvp hΩ hbf
  let δ : ℝ := min (K3 / 2) (1 / (2 * Real.exp 1 * K))
  have hδ_pos : 0 < δ := lt_min (half_pos hK3) (by positivity)
  let ε_cut : ℝ := min (1 / 2) (δ / 4)
  have hε_cut_pos : 0 < ε_cut := lt_min (by norm_num) (by positivity)
  let Crem' : ℕ → ℝ := fun k ↦
    max (Crem k * Real.exp 2)
      (Cu * (max Ku 1) ^ k * (max (k : ℝ) (ε_cut⁻¹)) ^ k * Real.exp (δ / ε_cut))
  have hCrem'_pos : ∀ k, 0 < Crem' k := fun k ↦
    lt_of_lt_of_le (mul_pos (hCrem k) (Real.exp_pos 2)) (le_max_left _ _)
  refine ⟨L, ρ₀, X, Y, χ, hcollar, C, hC, Kw, hKw, K1, hK1, K2, hK2, δ, hδ_pos,
    Crem', hCrem'_pos, fun ε hε u hu_cd hu_bvp ↦ ?_⟩
  rcases hε with ⟨hε0, hε1⟩
  by_cases hsmall : ε < ε_cut
  · have hε_lt_δ4 : ε < δ / 4 := lt_of_lt_of_le hsmall (min_le_right _ _)
    have hquot_gt2 : 2 < δ / (2 * ε) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    let N : ℕ := ⌊δ / (2 * ε)⌋₊
    have hN_ge2 : 2 ≤ N := Nat.le_floor hquot_gt2.le
    let M : ℕ := N - 1
    have h2M2_eq : ((2 * M + 2 : ℕ) : ℝ) = 2 * (N : ℝ) := by
      have : 2 * M + 2 = 2 * N := by omega
      exact_mod_cast this
    have hN_le : (N : ℝ) ≤ δ / (2 * ε) := Nat.floor_le (by positivity)
    have h2M2_le : ((2 * M + 2 : ℕ) : ℝ) ≤ δ / ε := by
      rw [h2M2_eq]
      calc 2 * (N : ℝ) ≤ 2 * (δ / (2 * ε)) := by linarith
        _ = δ / ε := by field_simp [hε0.ne']
    have hM_cond : ε * ((2 * M + 2 : ℕ) : ℝ) < K3 := by
      have h1 : ε * ((2 * M + 2 : ℕ) : ℝ) ≤ δ :=
        (mul_le_mul_of_nonneg_left h2M2_le hε0.le).trans_eq (mul_div_cancel₀ δ hε0.ne')
      have h2 : δ ≤ K3 / 2 := min_le_left _ _
      linarith
    obtain ⟨w_M, uBL_M, UBL_M, r_M, hw_cd, huBL_cd, hUBL_cd, hr_cd, hsum, hper, hcol, hsupp,
      hw_bd, huBL_bd, hr_bc, hr_bd⟩ := hdecomp ε ⟨hε0, hε1⟩ M hM_cond u hu_cd hu_bvp
    refine ⟨w_M, uBL_M, UBL_M, r_M, hw_cd, huBL_cd, hUBL_cd, hr_cd, hsum, hper, hcol, hsupp,
      hw_bd, huBL_bd, hr_bc, fun k α₁ α₂ hαk ↦ ?_⟩
    have hbase_le : ε * K * ((2 * M + 2 : ℕ) : ℝ) ≤ Real.exp (-1) := by
      have h1 : ε * ((2 * M + 2 : ℕ) : ℝ) ≤ δ :=
        (mul_le_mul_of_nonneg_left h2M2_le hε0.le).trans_eq (mul_div_cancel₀ δ hε0.ne')
      have h2 : δ ≤ 1 / (2 * Real.exp 1 * K) := min_le_right _ _
      calc ε * K * ((2 * M + 2 : ℕ) : ℝ)
          = K * (ε * ((2 * M + 2 : ℕ) : ℝ)) := by ring
        _ ≤ K * (1 / (2 * Real.exp 1 * K)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hK.le
        _ = (Real.exp 1)⁻¹ / 2 := by field_simp [hK.ne', (Real.exp_pos 1).ne']
        _ ≤ (Real.exp 1)⁻¹ := by linarith [inv_pos.mpr (Real.exp_pos 1)]
        _ = Real.exp (-1) := (Real.exp_neg 1).symm
    have hpow_le : (ε * K * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) ≤
        Real.exp 2 * Real.exp (-δ / ε) := by
      have hgt : δ / (2 * ε) - 1 < (N : ℝ) := Nat.sub_one_lt_floor (δ / (2 * ε))
      have h2M2_gt : δ / ε - 2 < ((2 * M + 2 : ℕ) : ℝ) := by
        rw [h2M2_eq]
        have : δ / ε = 2 * (δ / (2 * ε)) := by field_simp [hε0.ne']
        linarith
      calc (ε * K * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2)
          ≤ (Real.exp (-1)) ^ (2 * M + 2) :=
            pow_le_pow_left₀ (by positivity) hbase_le (2 * M + 2)
        _ = Real.exp (((2 * M + 2 : ℕ) : ℝ) * (-1)) := (Real.exp_nat_mul (-1) (2 * M + 2)).symm
        _ ≤ Real.exp (2 + (-δ / ε)) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        _ = Real.exp 2 * Real.exp (-δ / ε) := Real.exp_add 2 (-δ / ε)
    have hcoef_nn : 0 ≤ Crem k * (ε⁻¹) ^ k :=
      mul_nonneg (hCrem k).le (pow_nonneg (inv_nonneg.mpr hε0.le) k)
    calc Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ r_M pt.1 pt.2) ^ 2)
        ≤ Crem k * (ε⁻¹) ^ k * (ε * K * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) :=
          hr_bd k α₁ α₂ hαk
      _ ≤ Crem k * (ε⁻¹) ^ k * (Real.exp 2 * Real.exp (-δ / ε)) :=
          mul_le_mul_of_nonneg_left hpow_le hcoef_nn
      _ = (Crem k * Real.exp 2) * (ε⁻¹) ^ k * Real.exp (-δ / ε) := by ring
      _ ≤ Crem' k * (ε⁻¹) ^ k * Real.exp (-δ / ε) := by
          gcongr
          exact le_max_left _ _
  · have hε_ge : ε_cut ≤ ε := not_lt.mp hsmall
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, u, contDiff_const, contDiff_const, contDiff_const,
      hu_cd, fun x _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ ↦ rfl,
      fun α₁ α₂ pt _ ↦ ?_, fun m q ρ _ θ _ ↦ ?_, hu_bvp.2, fun k α₁ α₂ hαk ↦ ?_⟩
    · rw [planarIteratedPartial_const]
      split_ifs <;> simp only [abs_zero] <;> positivity
    · rw [planarIteratedPartial_const]
      split_ifs <;> simp only [abs_zero] <;> positivity
    · have hu_est := hreg_bvp ε ⟨hε0, hε1⟩ u hu_cd hu_bvp α₁ α₂
      have hKu_pow : Ku ^ (α₁ + α₂) ≤ (max Ku 1) ^ k :=
        (pow_le_pow_left₀ hKu.le (le_max_left Ku 1) (α₁ + α₂)).trans
          (pow_le_pow_right₀ (le_max_right Ku 1) hαk)
      have hε_inv_le : ε⁻¹ ≤ ε_cut⁻¹ := inv_anti₀ hε_cut_pos hε_ge
      have h1_le_inv_cut : 1 ≤ ε_cut⁻¹ :=
        (one_le_inv₀ hε_cut_pos).mpr ((min_le_left _ _).trans (by norm_num))
      have hmax_base : max ((α₁ + α₂ : ℕ) : ℝ) (ε⁻¹) ≤ max (k : ℝ) (ε_cut⁻¹) :=
        max_le_max (by exact_mod_cast hαk) hε_inv_le
      have hmax_pow : max ((α₁ + α₂ : ℕ) : ℝ) (ε⁻¹) ^ (α₁ + α₂) ≤
          (max (k : ℝ) (ε_cut⁻¹)) ^ k :=
        (pow_le_pow_left₀ (by positivity) hmax_base (α₁ + α₂)).trans
          (pow_le_pow_right₀ (h1_le_inv_cut.trans (le_max_right _ _)) hαk)
      have h1_le_invk : (1 : ℝ) ≤ (ε⁻¹) ^ k := one_le_pow₀ ((one_le_inv₀ hε0).mpr hε1)
      have hexp_mono : Real.exp (-δ / ε_cut) ≤ Real.exp (-δ / ε) := by
        apply Real.exp_le_exp.mpr
        have hdiv : δ / ε ≤ δ / ε_cut := div_le_div_of_nonneg_left hδ_pos.le hε_cut_pos hε_ge
        rw [neg_div, neg_div]
        linarith
      have h1_le_tail : (1 : ℝ) ≤ Real.exp (δ / ε_cut) * ((ε⁻¹) ^ k * Real.exp (-δ / ε)) := by
        calc (1 : ℝ)
            = Real.exp (δ / ε_cut + (-δ / ε_cut)) := by rw [neg_div, add_neg_cancel, Real.exp_zero]
          _ = Real.exp (δ / ε_cut) * Real.exp (-δ / ε_cut) := Real.exp_add _ _
          _ ≤ Real.exp (δ / ε_cut) * (1 * Real.exp (-δ / ε)) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left hexp_mono (Real.exp_pos _).le
          _ ≤ Real.exp (δ / ε_cut) * ((ε⁻¹) ^ k * Real.exp (-δ / ε)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1_le_invk (Real.exp_pos _).le) (Real.exp_pos _).le
      calc Real.sqrt (∫ pt in Ω, (planarIteratedPartial α₁ α₂ u pt.1 pt.2) ^ 2)
          ≤ Cu * Ku ^ (α₁ + α₂) * max ((α₁ + α₂ : ℕ) : ℝ) (ε⁻¹) ^ (α₁ + α₂) := hu_est
        _ ≤ Cu * (max Ku 1) ^ k * (max (k : ℝ) (ε_cut⁻¹)) ^ k * 1 := by
            rw [mul_one]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hKu_pow hCu.le) hmax_pow
              (by positivity) (by positivity)
        _ ≤ Cu * (max Ku 1) ^ k * (max (k : ℝ) (ε_cut⁻¹)) ^ k *
              (Real.exp (δ / ε_cut) * ((ε⁻¹) ^ k * Real.exp (-δ / ε))) :=
            mul_le_mul_of_nonneg_left h1_le_tail (by positivity)
        _ = (Cu * (max Ku 1) ^ k * (max (k : ℝ) (ε_cut⁻¹)) ^ k * Real.exp (δ / ε_cut)) *
              (ε⁻¹) ^ k * Real.exp (-δ / ε) := by ring
        _ ≤ Crem' k * (ε⁻¹) ^ k * Real.exp (-δ / ε) := by
            gcongr
            exact le_max_right _ _

end PaperLib.PDE
