/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.CenterManifoldReduction.Homological
public import PaperLib.Meta.Megatheorem

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Carr--Muncaster--Vanderbauwhede Parabolic Slow-Manifold Reduction

Canonical infinite-dimensional parabolic slow-manifold reduction `megatheorem` for sectorial
evolutionary slow systems $\partial_t j(v) = \mathcal{F}(v, p)$, $\mathcal{B}(v, p) = 0$ on
complete real Banach spaces $(V, W, B)$ with finite-dimensional amplitude and parameter spaces
$(U, P)$, together with its standard `@[megatheorem_corollary]` consequences: equilibrium-locus
coverage, gauge derivative closure, spectral-projection closure, extended tangent-space dimension
counting (including $|\mathrm{Idx}| + 2$ on two-parameter finite grids), exponential slow-manifold
emergence, slicewise and open-collar uniform residual-order asymptotic approximation, holistic
$\gamma = 1$ full-coupling error specialization, combined emergence-plus-Grönwall finite-horizon
trajectory tracking, bounded Banach-ODE slow-manifold reduction on canonical
`Dynamics.IsInvariantSlowManifoldOn` carriers, and downward regularity monotonicity.

## Main results

* `PaperLib.Dynamics.carrMuncaster_parabolic_slow_manifold_reduction`: canonical `megatheorem`
  asserting existence of a continuous positive parameter-radius profile $r \colon U \to \mathbb{R}$
  on $U_{\mathrm{adm}}$ and a $C^m$ slow-manifold reduction chart $(\Phi, g)$ satisfying
  `Dynamics.IsSlowManifoldReductionChart` for any $C^{m+1}$ semilinear sectorial evolutionary slow
  system ($m \ge 1$).
* `PaperLib.Dynamics.exists_slowManifoldChart_of_isSectorialSlowSystem`,
  `PaperLib.Dynamics.exists_slowManifoldChart_spectralProj_of_isSectorialSlowSystem`,
  `PaperLib.Dynamics.exists_slowManifoldChart_finrank_of_isSectorialSlowSystem`,
  `PaperLib.Dynamics.exists_twoParamGrid_slowManifoldChart_of_isSectorialSlowSystem`,
  `PaperLib.Dynamics.exists_attracting_reduced_solution_of_isSectorialSlowSystem`,
  `PaperLib.Dynamics.exists_asymptotic_approx_of_isSectorialSlowSystem`,
  `PaperLib.Dynamics.exists_fullCoupling_error_bound_of_isSectorialSlowSystem`,
  `PaperLib.Dynamics.exists_trajectory_tracking_of_isSectorialSlowSystem`,
  `PaperLib.Dynamics.exists_bounded_slowManifold_reduction_of_hasFastSpectralGap`,
  `PaperLib.Dynamics.exists_slowManifoldChart_of_le_of_isSectorialSlowSystem`:
  `@[megatheorem_corollary]` consequences covering equilibrium coverage, gauge and spectral
  closure, extended tangent dimension, two-parameter grids, emergence, asymptotic approximation,
  full coupling, trajectory tracking, bounded Banach ODEs, and smoothness monotonicity.

## References

* J. Carr (1981), *Applications of Centre Manifold Theory*, Applied Mathematical Sciences **35**,
  Springer-Verlag, New York–Berlin, ISBN `978-0-387-90577-8`, DOI `10.1007/978-1-4612-5929-9`.
* J. Carr and R. G. Muncaster (1983), "The application of centre manifolds to amplitude expansions.
  I. Ordinary differential equations", *J. Differential Equations* **50**, no. 2, 260–279,
  DOI `10.1016/0022-0396(83)90077-3`.
* J. Carr and R. G. Muncaster (1983), "The application of centre manifolds to amplitude expansions.
  II. Infinite dimensional problems", *J. Differential Equations* **50**, no. 2, 280–288,
  DOI `10.1016/0022-0396(83)90078-5`.
* D. Henry (1981), *Geometric Theory of Semilinear Parabolic Equations*, Lecture Notes in
  Mathematics **840**, Springer-Verlag, Berlin–Heidelberg, ISBN `978-3-540-10557-2`,
  DOI `10.1007/BFb0089647`, Ch. 6.
* S.-N. Chow and K. Lu (1988), "Invariant manifolds for flows in Banach spaces",
  *J. Differential Equations* **74**, no. 2, 285–317, DOI `10.1016/0022-0396(88)90007-1`.
* A. Vanderbauwhede (1989), "Centre manifolds, normal forms and elementary bifurcations", in
  *Dynamics Reported*, Vol. 2, Wiley / Teubner, pp. 89–169.
* A. Vanderbauwhede and G. Iooss (1992), "Center manifold theory in infinite dimensions", in
  *Dynamics Reported: Expositions in Dynamical Systems* (New Series), Vol. 1, Springer-Verlag,
  Berlin, pp. 125–163, DOI `10.1007/978-3-642-61243-5_4`.
* A. Lunardi (1995), *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Progress
  in Nonlinear Differential Equations and Their Applications **16**, Birkhäuser, Basel,
  ISBN `978-3-7643-5172-4` (reprint ISBN `978-3-0348-0556-8`), DOI `10.1007/978-3-0348-0557-5`,
  Ch. 9.
* P. W. Bates, K. Lu, and C. Zeng (1998), *Existence and Persistence of Invariant Manifolds for
  Semiflows in Banach Space*, *Mem. Amer. Math. Soc.* **135**, no. 645, DOI `10.1090/memo/0645`.
-/

public section

open Dynamics Set Filter
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Canonical parabolic slow-manifold reduction megatheorem -/

section ParabolicSlowManifoldReduction

/-- **Carr--Muncaster--Vanderbauwhede Parabolic Slow-Manifold Reduction**: on finite-dimensional
real normed spaces $(U, P)$ and complete real Banach spaces $(V, W, B)$, every sectorial
evolutionary slow system
$E = (U_{\mathrm{adm}}, j, \mathcal{F}, \mathcal{B}, \Pi_V, \Pi_W, \iota_V, L, \nu)$ that is
$C^{m+1}$ semilinear near $\mathbb{E}_0(U_{\mathrm{adm}})$ ($m \ge 1$) admits a continuous positive
parameter-radius profile $r \colon U \to \mathbb{R}$ on $U_{\mathrm{adm}}$ and a $C^m$
slow-manifold reduction chart $(\Phi, g)$ on $\Omega(U_{\mathrm{adm}}, r)$ simultaneously
satisfying invariance, exponential slow-manifold emergence, and residual-order asymptotic
approximation.

Literature references:
* J. Carr (1981), *Applications of Centre Manifold Theory*, Applied Mathematical Sciences **35**,
  Springer-Verlag, DOI `10.1007/978-1-4612-5929-9`;
* J. Carr and R. G. Muncaster (1983), "The application of centre manifolds to amplitude expansions.
  II. Infinite dimensional problems", *J. Differential Equations* **50**, no. 2, 280–288,
  DOI `10.1016/0022-0396(83)90078-5` (cf. Part I, pp. 260–279, DOI `10.1016/0022-0396(83)90077-3`);
* D. Henry (1981), *Geometric Theory of Semilinear Parabolic Equations*, LNM **840**,
  Springer-Verlag, Ch. 6, DOI `10.1007/BFb0089647`;
* S.-N. Chow and K. Lu (1988), "Invariant manifolds for flows in Banach spaces",
  *J. Differential Equations* **74**, no. 2, 285–317, DOI `10.1016/0022-0396(88)90007-1`;
* A. Vanderbauwhede (1989), "Centre manifolds, normal forms and elementary bifurcations",
  *Dynamics Reported* **2**, pp. 89–169;
* A. Vanderbauwhede and G. Iooss (1992), "Center manifold theory in infinite dimensions",
  *Dynamics Reported* (New Series) **1**, Springer-Verlag, pp. 125–163,
  DOI `10.1007/978-3-642-61243-5_4`;
* A. Lunardi (1995), *Analytic Semigroups and Optimal Regularity in Parabolic Problems*,
  Birkhäuser, Ch. 9, DOI `10.1007/978-3-0348-0557-5`;
* P. W. Bates, K. Lu, and C. Zeng (1998), *Existence and Persistence of Invariant Manifolds for
  Semiflows in Banach Space*, *Mem. Amer. Math. Soc.* **135**, no. 645, DOI `10.1090/memo/0645`. -/
megatheorem carrMuncaster_parabolic_slow_manifold_reduction
    {U P V W B : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Module.Finite ℝ U]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Module.Finite ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B}
    {πV : V →L[ℝ] U} {πW : W →L[ℝ] U} {ιV : U →L[ℝ] V}
    {L : U → V →L[ℝ] W} {ν : U → ℝ} {m : ℕ}
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1)) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g

end ParabolicSlowManifoldReduction

/-! ### Standard corollaries on general finite-dimensional bases -/

section GeneralCorollaries

variable {U P V W B : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [Module.Finite ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Module.Finite ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {Uadm : Set U} {j : V →L[ℝ] W} {F : V × P → W} {Bop : V × P → B}
  {πV : V →L[ℝ] U} {πW : W →L[ℝ] U} {ιV : U →L[ℝ] V}
  {L : U → V →L[ℝ] W} {ν : U → ℝ} {m : ℕ}

/-- Every $C^{m+1}$ semilinear ($m \ge 1$) sectorial evolutionary slow system admits a $C^m$
slow-manifold reduction chart $(\Phi, g)$ on $\Omega(U_{\mathrm{adm}}, r)$ whose extended
embedding covers $\mathbb{E}_0(U_{\mathrm{adm}})$ and satisfies the gauge derivative identity
$\Pi_V(D_u\Phi(u, p)[g(u, p)]) = g(u, p)$ throughout $\Omega(U_{\mathrm{adm}}, r)$. -/
@[megatheorem_corollary]
theorem exists_slowManifoldChart_of_isSectorialSlowSystem
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1)) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ∧
      admissibleEquilSet Uadm ιV ⊆ extendedChartMap Φ '' parameterSliceSet Uadm r ∧
      ∀ u p, (u, p) ∈ parameterSliceSet Uadm r →
        πV (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p))) = g (u, p) := by
  obtain ⟨r, Φ, g, hchart⟩ := carrMuncaster_parabolic_slow_manifold_reduction hm hS hsemi
  obtain ⟨hr_pos, hr_cont, _, _, hinv, _, _⟩ := isSlowManifoldReductionChart_iff.mp hchart
  exact ⟨r, Φ, g, hchart, admissibleEquilSet_subset_image_extendedChartMap hr_pos hinv,
    fun u p hmem ↦ hinv.ampGauge_fderiv_chartMap_reducedField hmem
      (eventually_mem_parameterSliceSet_nhds_amp hS.isDissipative.isOpen_admissibleBase
        hr_cont hmem)⟩

/-- When the amplitude gauge factors through the spectral projection ($\Pi_V = \Pi_W \circ j$),
every $C^{m+1}$ semilinear ($m \ge 1$) sectorial evolutionary slow system admits a $C^m$
slow-manifold reduction chart $(\Phi, g)$ satisfying spectral-projection reduced-field closure
$g(u, p) = \Pi_W(\mathcal{F}(\Phi(u, p), p))$ on $\Omega(U_{\mathrm{adm}}, r)$. -/
@[megatheorem_corollary]
theorem exists_slowManifoldChart_spectralProj_of_isSectorialSlowSystem
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1))
    (hspec : ∀ v : V, πV v = πW (j v)) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ∧
      ∀ u p, (u, p) ∈ parameterSliceSet Uadm r → g (u, p) = πW (F (Φ (u, p), p)) := by
  obtain ⟨r, Φ, g, hchart⟩ := carrMuncaster_parabolic_slow_manifold_reduction hm hS hsemi
  obtain ⟨_, hr_cont, _, _, hinv, _, _⟩ := isSlowManifoldReductionChart_iff.mp hchart
  exact ⟨r, Φ, g, hchart, fun u p hmem ↦
    hinv.reducedField_eq_spectralProj_evolutionOp πW hspec hmem
      (eventually_mem_parameterSliceSet_nhds_amp hS.isDissipative.isOpen_admissibleBase
        hr_cont hmem)⟩

/-- Every $C^{m+1}$ semilinear ($m \ge 1$) sectorial evolutionary slow system admits a $C^m$
slow-manifold reduction chart $(\Phi, g)$ on $\Omega(U_{\mathrm{adm}}, r)$ covering
$\mathbb{E}_0(U_{\mathrm{adm}})$ whose extended tangent space $\mathrm{im}(D\hat\Phi(u, p))$ has
exact dimension $\mathrm{finrank}_{\mathbb{R}} U + \mathrm{finrank}_{\mathbb{R}} P$ at every
$(u, p) \in \Omega(U_{\mathrm{adm}}, r)$. -/
@[megatheorem_corollary]
theorem exists_slowManifoldChart_finrank_of_isSectorialSlowSystem
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1)) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ∧
      admissibleEquilSet Uadm ιV ⊆ extendedChartMap Φ '' parameterSliceSet Uadm r ∧
      ∀ u p, (u, p) ∈ parameterSliceSet Uadm r →
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (extendedChartMap Φ) (u, p)).toLinearMap) =
          Module.finrank ℝ U + Module.finrank ℝ P := by
  obtain ⟨r, Φ, g, hchart⟩ := carrMuncaster_parabolic_slow_manifold_reduction hm hS hsemi
  obtain ⟨hr_pos, hr_cont, hΦ, _, hinv, _, _⟩ := isSlowManifoldReductionChart_iff.mp hchart
  have hΩ_open : IsOpen (parameterSliceSet (P := P) Uadm r) :=
    isOpen_parameterSliceSet hS.isDissipative.isOpen_admissibleBase hr_cont
  exact ⟨r, Φ, g, hchart, admissibleEquilSet_subset_image_extendedChartMap hr_pos hinv,
    fun u p hmem ↦ finrank_range_fderiv_extendedChartMap hΩ_open (hΦ.of_le (by exact_mod_cast hm))
      (fun _ _ h ↦ hinv.ampGauge_chartMap h) hmem⟩

/-- Unpacks exponential slow-manifold emergence from parabolic slow-manifold reduction on every
compact subset $K \subseteq U_{\mathrm{adm}}$, producing uniform constants
$(\rho, \delta, \mu, C_{\mathrm{em}})$ controlling exponential attraction of nearby admissible
trajectories to lifted reduced trajectories. -/
@[megatheorem_corollary]
theorem exists_attracting_reduced_solution_of_isSectorialSlowSystem
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1)) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ∧
      ∀ K : Set U, IsCompact K → K ⊆ Uadm →
        ∃ ρ δ μ Cem : ℝ, 0 < ρ ∧ (∀ u ∈ K, ρ ≤ r u) ∧ 0 < δ ∧ 0 < μ ∧ 0 < Cem ∧
          ∀ (v : ℝ → V) (p : P) (t₀ T : ℝ), t₀ ≤ T → ‖p‖ < ρ →
            IsAdmissibleEvolutionaryTrajectory j F Bop v p t₀ T →
            (∀ t ∈ Icc t₀ T, πV (v t) ∈ K) →
            (∀ t ∈ Icc t₀ T, ‖v t - Φ (πV (v t), p)‖ ≤ δ) →
            ∃ uRed : ℝ → U,
              ContinuousOn uRed (Icc t₀ T) ∧
              (∀ t ∈ Icc t₀ T, (uRed t, p) ∈ parameterSliceSet Uadm r) ∧
              (∀ t ∈ Ico t₀ T, HasDerivWithinAt uRed (g (uRed t, p)) (Ici t) t) ∧
              ∀ t ∈ Icc t₀ T,
                ‖v t - Φ (uRed t, p)‖ ≤
                  Cem * ‖v t₀ - Φ (πV (v t₀), p)‖ * Real.exp (-μ * (t - t₀)) := by
  obtain ⟨r, Φ, g, hchart⟩ := carrMuncaster_parabolic_slow_manifold_reduction hm hS hsemi
  obtain ⟨_, _, _, _, _, hem, _⟩ := isSlowManifoldReductionChart_iff.mp hchart
  exact ⟨r, Φ, g, hchart, (hasSlowManifoldEmergence_iff.mp hem).2.2.2⟩

/-- Unpacks both slicewise $O(\|p\|^k)$ asymptotic accuracy ($\tilde\Phi - \Phi$ and
$\tilde g - g$) and open-collar uniform residual-to-error transfer
(`Dynamics.HasUniformResidualErrorTransfer`) from parabolic slow-manifold reduction for every
locally uniformly order-$k$ residual-accurate approximate chart ($k \ge 1$). -/
@[megatheorem_corollary]
theorem exists_asymptotic_approx_of_isSectorialSlowSystem
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1)) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (Φapp : U × P → V) (gapp : U × P → U) (rapp : U → ℝ),
        (∀ u ∈ Uadm, 0 < rapp u) → ContinuousOn rapp Uadm →
        IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV Φapp gapp
          (parameterSliceSet Uadm rapp) k →
        (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (0 : P)) (fun p ↦ Φapp (u, p) - Φ (u, p))
          (fun p ↦ ‖p‖ ^ k)) ∧
        (∀ u ∈ Uadm, Asymptotics.IsBigO (𝓝 (0 : P)) (fun p ↦ gapp (u, p) - g (u, p))
          (fun p ↦ ‖p‖ ^ k)) ∧
        HasUniformResidualErrorTransfer Uadm j F Bop Φ g Φapp gapp r rapp k := by
  obtain ⟨r, Φ, g, hchart⟩ := carrMuncaster_parabolic_slow_manifold_reduction hm hS hsemi
  obtain ⟨_, _, _, _, _, _, happ⟩ := isSlowManifoldReductionChart_iff.mp hchart
  exact ⟨r, Φ, g, hchart, (hasSlowManifoldResidualApprox_iff.mp happ).2.2.2⟩

/-- Combines exponential slow-manifold emergence with Grönwall finite-horizon trajectory tracking
for any approximate chart $(\tilde\Phi, \tilde g)$ and approximate reduced trajectory $\tilde u$:
every admissible trajectory $v$ staying near the slow manifold over a compact base $K \subseteq
U_{\mathrm{adm}}$ is tracked simultaneously by the exact reduced trajectory $u_{\mathrm{red}}$ and
by $\tilde\Phi(\tilde u(t), p)$ with explicit emergence, Grönwall, and chart-error bounds. -/
@[megatheorem_corollary]
theorem exists_trajectory_tracking_of_isSectorialSlowSystem
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1)) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ∧
      ∀ K : Set U, IsCompact K → K ⊆ Uadm →
        ∃ ρ δ μ Cem : ℝ, 0 < ρ ∧ (∀ u ∈ K, ρ ≤ r u) ∧ 0 < δ ∧ 0 < μ ∧ 0 < Cem ∧
          ∀ (v : ℝ → V) (p : P) (t₀ T : ℝ), t₀ ≤ T → ‖p‖ < ρ →
            IsAdmissibleEvolutionaryTrajectory j F Bop v p t₀ T →
            (∀ t ∈ Icc t₀ T, πV (v t) ∈ K) →
            (∀ t ∈ Icc t₀ T, ‖v t - Φ (πV (v t), p)‖ ≤ δ) →
            ∃ uRed : ℝ → U,
              ContinuousOn uRed (Icc t₀ T) ∧
              (∀ t ∈ Icc t₀ T, (uRed t, p) ∈ parameterSliceSet Uadm r) ∧
              (∀ t ∈ Ico t₀ T, HasDerivWithinAt uRed (g (uRed t, p)) (Ici t) t) ∧
              (∀ t ∈ Icc t₀ T,
                ‖v t - Φ (uRed t, p)‖ ≤
                  Cem * ‖v t₀ - Φ (πV (v t₀), p)‖ * Real.exp (-μ * (t - t₀))) ∧
              ∀ (Φapp : U × P → V) (gapp : U × P → U) (uApprox : ℝ → U) (K' : Set U)
                (LΦ Lg εΦ εg : ℝ),
                ContinuousOn uApprox (Icc t₀ T) →
                (∀ t ∈ Icc t₀ T, uRed t ∈ K') →
                (∀ t ∈ Icc t₀ T, uApprox t ∈ K') →
                (∀ t ∈ Ico t₀ T, HasDerivWithinAt uApprox (gapp (uApprox t, p)) (Ici t) t) →
                0 ≤ LΦ →
                (∀ u₁ ∈ K', ∀ u₂ ∈ K', ‖Φ (u₁, p) - Φ (u₂, p)‖ ≤ LΦ * ‖u₁ - u₂‖) →
                (∀ u₁ ∈ K', ∀ u₂ ∈ K', ‖g (u₁, p) - g (u₂, p)‖ ≤ Lg * ‖u₁ - u₂‖) →
                (∀ u ∈ K', ‖Φapp (u, p) - Φ (u, p)‖ ≤ εΦ) →
                (∀ u ∈ K', ‖gapp (u, p) - g (u, p)‖ ≤ εg) →
                (∀ t ∈ Icc t₀ T,
                  ‖uApprox t - uRed t‖ ≤
                    gronwallBound ‖uApprox t₀ - uRed t₀‖ Lg εg (t - t₀)) ∧
                ∀ t ∈ Icc t₀ T,
                  ‖v t - Φapp (uApprox t, p)‖ ≤
                    Cem * ‖v t₀ - Φ (πV (v t₀), p)‖ * Real.exp (-μ * (t - t₀)) +
                      LΦ * gronwallBound ‖uApprox t₀ - uRed t₀‖ Lg εg (t - t₀) + εΦ := by
  obtain ⟨r, Φ, g, hchart, hem⟩ :=
    exists_attracting_reduced_solution_of_isSectorialSlowSystem hm hS hsemi
  refine ⟨r, Φ, g, hchart, fun K hK_comp hK_sub ↦ ?_⟩
  obtain ⟨ρ, δ, μ, Cem, hρ, hρ_le, hδ, hμ, hCem, htraj⟩ := hem K hK_comp hK_sub
  refine ⟨ρ, δ, μ, Cem, hρ, hρ_le, hδ, hμ, hCem, fun v p t₀ T ht₀ hp hv hK hδv ↦ ?_⟩
  obtain ⟨uRed, huRed_cont, huRed_mem, huRed_deriv, hdecay⟩ := htraj v p t₀ T ht₀ hp hv hK hδv
  refine ⟨uRed, huRed_cont, huRed_mem, huRed_deriv, hdecay,
    fun Φapp gapp uApprox K' LΦ Lg εΦ εg huApp_cont huRed_K' huApp_K' huApp_deriv hLΦ
      hLipΦ hLipg herrΦ herrg ↦ ⟨?_, ?_⟩⟩
  · exact norm_reduced_approx_trajectory_sub_le huRed_cont huApp_cont
      (fun t ht ↦ huRed_K' t ⟨ht.1, ht.2.le⟩) (fun t ht ↦ huApp_K' t ⟨ht.1, ht.2.le⟩)
      huRed_deriv huApp_deriv hLipg herrg
  · exact norm_trajectory_approx_reduced_le hdecay huRed_cont huApp_cont
      huRed_K' huApp_K' huRed_deriv huApp_deriv hLΦ hLipΦ hLipg herrΦ herrg

/-- Downward smoothness monotonicity of parabolic slow-manifold reduction: if $1 \le m_1 \le m_2$
and a sectorial evolutionary slow system is $C^{m_2 + 1}$ semilinear near
$\mathbb{E}_0(U_{\mathrm{adm}})$, then it admits a $C^{m_1}$ slow-manifold reduction chart. -/
@[megatheorem_corollary]
theorem exists_slowManifoldChart_of_le_of_isSectorialSlowSystem
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m₂ + 1)) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m₁ r Φ g := by
  obtain ⟨r, Φ, g, hchart⟩ :=
    carrMuncaster_parabolic_slow_manifold_reduction (hm₁.trans hle) hS hsemi
  exact ⟨r, Φ, g, hchart.of_le hle⟩

end GeneralCorollaries

/-! ### Two-parameter grids, full coupling, and bounded Banach-ODE specializations -/

section SpecializedCorollaries

/-- Two-parameter finite-grid specialization ($U = (\mathrm{Idx} \to \mathbb{R})$ for finite
$\mathrm{Idx}$ and $P = \mathbb{R} \times \mathbb{R}$): every $C^{m+1}$ semilinear ($m \ge 1$)
sectorial evolutionary slow system admits a $C^m$ slow-manifold reduction chart $(\Phi, g)$
covering $\mathbb{E}_0(U_{\mathrm{adm}})$ with extended tangent-space dimension
$|\mathrm{Idx}| + 2$ at every point of $\Omega(U_{\mathrm{adm}}, r)$ and enjoying both exponential
emergence and residual-order asymptotic approximation. -/
@[megatheorem_corollary]
theorem exists_twoParamGrid_slowManifoldChart_of_isSectorialSlowSystem
    {Idx V W B : Type*} [Fintype Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Uadm : Set (Idx → ℝ)} {j : V →L[ℝ] W}
    {F : V × (ℝ × ℝ) → W} {Bop : V × (ℝ × ℝ) → B}
    {πV : V →L[ℝ] (Idx → ℝ)} {πW : W →L[ℝ] (Idx → ℝ)} {ιV : (Idx → ℝ) →L[ℝ] V}
    {L : (Idx → ℝ) → V →L[ℝ] W} {ν : (Idx → ℝ) → ℝ} {m : ℕ}
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1)) :
    ∃ (r : (Idx → ℝ) → ℝ) (Φ : (Idx → ℝ) × (ℝ × ℝ) → V) (g : (Idx → ℝ) × (ℝ × ℝ) → (Idx → ℝ)),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ∧
      admissibleEquilSet Uadm ιV ⊆ extendedChartMap Φ '' parameterSliceSet Uadm r ∧
      (∀ u p, (u, p) ∈ parameterSliceSet Uadm r →
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (extendedChartMap Φ) (u, p)).toLinearMap) =
          Fintype.card Idx + 2) ∧
      HasSlowManifoldEmergence Uadm j F Bop πV πW ιV L ν Φ g r ∧
      HasSlowManifoldResidualApprox Uadm j F Bop πV πW ιV L ν Φ g r := by
  obtain ⟨r, Φ, g, hchart⟩ := carrMuncaster_parabolic_slow_manifold_reduction hm hS hsemi
  obtain ⟨hr_pos, hr_cont, hΦ, _, hinv, hem, happ⟩ := isSlowManifoldReductionChart_iff.mp hchart
  have hΩ_open : IsOpen (parameterSliceSet (P := ℝ × ℝ) Uadm r) :=
    isOpen_parameterSliceSet hS.isDissipative.isOpen_admissibleBase hr_cont
  refine ⟨r, Φ, g, hchart, admissibleEquilSet_subset_image_extendedChartMap hr_pos hinv,
    fun u p hmem ↦ ?_, hem, happ⟩
  rw [finrank_range_fderiv_extendedChartMap hΩ_open (hΦ.of_le (by exact_mod_cast hm))
      (fun _ _ h ↦ hinv.ampGauge_chartMap h) hmem,
    Module.finrank_pi, Module.finrank_prod, Module.finrank_self]

/-- Holistic two-parameter ($P = \mathbb{R} \times \mathbb{R}$) full-coupling ($\gamma = 1$)
error transfer corollary: transfers uniform order-$k$ ($k \ge 1$) residual bounds on an open
collar $U_K \subseteq U_{\mathrm{adm}}$ around compact $K \subseteq U_K$ into uniform
$C_{\mathrm{err}}\|p\|^k$ bounds on $K \times B(0, \rho')$, and whenever $\rho' > 1$ and
$|\alpha| \le 1$, yields $\|\tilde\Phi(u, (1, \alpha)) - \Phi(u, (1, \alpha))\| \le
C_{\mathrm{err}}$ and $\|\tilde g(u, (1, \alpha)) - g(u, (1, \alpha))\| \le C_{\mathrm{err}}$
uniformly over $u \in K$. -/
@[megatheorem_corollary]
theorem exists_fullCoupling_error_bound_of_isSectorialSlowSystem
    {U V W B : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Module.Finite ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Uadm : Set U} {j : V →L[ℝ] W} {F : V × (ℝ × ℝ) → W} {Bop : V × (ℝ × ℝ) → B}
    {πV : V →L[ℝ] U} {πW : W →L[ℝ] U} {ιV : U →L[ℝ] V}
    {L : U → V →L[ℝ] W} {ν : U → ℝ} {m : ℕ}
    (hm : 1 ≤ m)
    (hS : IsSectorialSlowSystem Uadm j F Bop πV πW ιV L ν)
    (hsemi : IsSemilinearNearEquilSet Uadm j πV ιV F Bop (m + 1)) :
    ∃ (r : U → ℝ) (Φ : U × (ℝ × ℝ) → V) (g : U × (ℝ × ℝ) → U),
      IsSlowManifoldReductionChart Uadm j F Bop πV πW ιV L ν m r Φ g ∧
      ∀ (k : ℕ), 1 ≤ k →
        ∀ (Φapp : U × (ℝ × ℝ) → V) (gapp : U × (ℝ × ℝ) → U) (rapp : U → ℝ),
          (∀ u ∈ Uadm, 0 < rapp u) → ContinuousOn rapp Uadm →
          IsAsymptoticSlowChartApprox Uadm j F Bop πV ιV Φapp gapp
            (parameterSliceSet Uadm rapp) k →
          ∀ (K U_K : Set U) (ρ Cres : ℝ), IsCompact K → IsOpen U_K → K ⊆ U_K → U_K ⊆ Uadm →
            0 < ρ → 0 ≤ Cres → (∀ u ∈ U_K, ρ ≤ r u ∧ ρ ≤ rapp u) →
            (∀ u ∈ U_K, ∀ p : ℝ × ℝ, ‖p‖ < ρ →
              ‖evolutionaryTangencyResidual j F Φapp gapp (u, p)‖ ≤ Cres * ‖p‖ ^ k ∧
              ‖evolutionaryBoundaryResidual Bop Φapp (u, p)‖ ≤ Cres * ‖p‖ ^ k) →
            ∃ ρ' Cerr : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ 0 ≤ Cerr ∧
              (∀ u ∈ K, ∀ p : ℝ × ℝ, ‖p‖ < ρ' →
                ‖Φapp (u, p) - Φ (u, p)‖ ≤ Cerr * ‖p‖ ^ k ∧
                ‖gapp (u, p) - g (u, p)‖ ≤ Cerr * ‖p‖ ^ k) ∧
              (1 < ρ' → ∀ α : ℝ, |α| ≤ 1 → ∀ u ∈ K,
                ‖Φapp (u, (1, α)) - Φ (u, (1, α))‖ ≤ Cerr ∧
                ‖gapp (u, (1, α)) - g (u, (1, α))‖ ≤ Cerr) := by
  obtain ⟨r, Φ, g, hchart, happ⟩ :=
    exists_asymptotic_approx_of_isSectorialSlowSystem hm hS hsemi
  refine ⟨r, Φ, g, hchart,
    fun k hk Φapp gapp rapp hrapp hrapp_cont happrox K U_K ρ Cres hK_comp hUK_open hK_sub hUK
      hρ hCres hrad hres ↦ ?_⟩
  have htr := (happ k hk Φapp gapp rapp hrapp hrapp_cont happrox).2.2
  obtain ⟨ρ', Cerr, hρ'_pos, hρ'_le, hCerr, hunif⟩ :=
    hasUniformResidualErrorTransfer_iff.mp htr K U_K ρ Cres hK_comp hUK_open hK_sub hUK
      hρ hCres hrad hres
  refine ⟨ρ', Cerr, hρ'_pos, hρ'_le, hCerr, hunif, fun hρ'_gt α hα u hu ↦ ?_⟩
  have hp_norm : ‖((1 : ℝ), α)‖ = 1 := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, max_eq_left hα]
  exact ⟨norm_param_sub_le_of_norm_eq_one hp_norm hρ'_gt
      (fun u' hu' p hp ↦ (hunif u' hu' p hp).1) hu,
    norm_param_sub_le_of_norm_eq_one hp_norm hρ'_gt
      (fun u' hu' p hp ↦ (hunif u' hu' p hp).2) hu⟩

/-- Bounded Banach-ODE slow-manifold reduction directly on canonical
`Dynamics.IsAmplitudeSplitting` / `Dynamics.HasFastSpectralGap` carriers: over finite-dimensional
$(U, P)$ and a complete real Banach space $V$, any $C^{m+1}$-smooth ($m \ge 1$) vector field
$\mathcal{F} \colon V \times P \to V$ having equilibria along $\iota(U_{\mathrm{adm}}) \times \{0\}$
and fast spectral gap `Dynamics.HasFastSpectralGap` on open $U_{\mathrm{adm}}$ admits a continuous
positive profile $r$ and a $C^m$ invariant slow manifold `Dynamics.IsInvariantSlowManifoldOn`
simultaneously enjoying exponential emergence and residual-order asymptotic approximation. -/
@[megatheorem_corollary]
theorem exists_bounded_slowManifold_reduction_of_hasFastSpectralGap
    {U P V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Module.Finite ℝ U]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Module.Finite ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Uadm : Set U} {F : V × P → V} {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    {L : U → V →L[ℝ] V} {ν : U → ℝ} {Ω₀ : Set (V × P)} {m : ℕ}
    (hm : 1 ≤ m)
    (hopen : IsOpen Uadm)
    (hsplit : IsAmplitudeSplitting π ι)
    (hequil : ∀ u ∈ Uadm, F (ι u, 0) = 0)
    (hderiv : ∀ u ∈ Uadm, HasFDerivAt (fun v ↦ F (v, 0)) (L u) (ι u))
    (hgap : ∀ u ∈ Uadm, HasFastSpectralGap π ι (L u) (ν u))
    (hΩ₀_open : IsOpen Ω₀)
    (hsub : admissibleEquilSet Uadm ι ⊆ Ω₀)
    (hF : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F Ω₀) :
    ∃ (r : U → ℝ) (Φ : U × P → V) (g : U × P → U),
      (∀ u ∈ Uadm, 0 < r u) ∧
      ContinuousOn r Uadm ∧
      ContDiffOn ℝ m Φ (parameterSliceSet Uadm r) ∧
      ContDiffOn ℝ m g (parameterSliceSet Uadm r) ∧
      IsInvariantSlowManifoldOn π ι F (parameterSliceSet Uadm r) Φ g ∧
      HasSlowManifoldEmergence Uadm (ContinuousLinearMap.id ℝ V) F
        (fun _ : V × P ↦ (0 : Fin 0 → ℝ)) π π ι L ν Φ g r ∧
      HasSlowManifoldResidualApprox Uadm (ContinuousLinearMap.id ℝ V) F
        (fun _ : V × P ↦ (0 : Fin 0 → ℝ)) π π ι L ν Φ g r := by
  have hS := isSectorialSlowSystem_of_hasFastSpectralGap hopen hsplit hequil hderiv hgap
  have hsemi := isSemilinearNearEquilSet_of_id_zero hopen hsplit hΩ₀_open hsub hF
  obtain ⟨r, Φ, g, hchart⟩ := carrMuncaster_parabolic_slow_manifold_reduction hm hS hsemi
  obtain ⟨hr_pos, hr_cont, hΦ, hg, hinv, hem, happ⟩ := isSlowManifoldReductionChart_iff.mp hchart
  exact ⟨r, Φ, g, hr_pos, hr_cont, hΦ, hg,
    (isInvariantEvolutionaryChartOn_id_iff (B := Fin 0 → ℝ) F π ι _ Φ g).mp hinv, hem, happ⟩

end SpecializedCorollaries

end PaperLib.Dynamics
