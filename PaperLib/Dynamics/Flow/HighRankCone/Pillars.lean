module

public import PaperLib.Dynamics.HighRankCone.Defs
public import PaperLib.Meta.Megatheorem

import PaperLib.Dynamics.Flow.ConeSeparation
import PaperLib.Dynamics.HighRankCone.StrongStableManifold
import PaperLib.Dynamics.Torus.KroneckerContinuous
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# High-Rank Cone External Pillars, Rank-Two Poincaré–Bendixson Theory, and Sharpness

This module establishes the remaining published external dynamical-systems pillar underlying smooth
flows monotone with respect to Fusco–Oliva and Krasnosel'skiĭ cones of rank $k$ (the
Sanchez–Feng–Wang–Wu rank-two Poincaré–Bendixson theorem), proves Tereščák's $k$-exponential
separation theorem unconditionally under standard Lean axioms (via
`PaperLib.Dynamics.Flow.ConeSeparation`) and the Feng–Wang–Wu non-positive $k$-Lyapunov
alternative unconditionally under standard Lean axioms (via
`PaperLib.Dynamics.HighRankCone.StrongStableManifold`), derives the unique-primitive rank-two and
classical planar $C^1$ Poincaré–Bendixson theorems as `@[megatheorem_corollary]` consequences, and
proves under standard Lean axioms the unconditional periodic base case together with concrete
$C^\infty$ counterexamples demonstrating sharpness of the rank-$2$, equilibrium-avoidance, and
bounded-forward-orbit hypotheses:

1. **Closed-orbit uniqueness and periodic-orbit limit sets (under standard Lean axioms)**:
   - `PaperLib.Flow.ClosedOrbit.support_nonempty`,
     `PaperLib.Flow.ClosedOrbit.isPeriodicPoint_of_mem_support`,
     `PaperLib.Flow.ClosedOrbit.disjoint_support_stationarySet`,
     `PaperLib.Flow.ClosedOrbit.minimalPeriod_eq_of_support_eq`, and
     `PaperLib.Flow.ClosedOrbit.eq_of_isPrimitive_of_support_eq`: every closed orbit has nonempty
     support consisting of non-stationary periodic points, and primitive closed orbits are uniquely
     determined by their support.
   - `PaperLib.Flow.posOrbit_eq_orbit_of_isPeriodicPoint`,
     `PaperLib.Flow.isCompact_posOrbit_of_isPeriodicPoint`, and
     `PaperLib.Flow.omegaLimitPt_eq_orbit_of_isPeriodicPoint`: for any periodic point $x$ on a
     Hausdorff space, $\mathcal{O}^+(x) = \mathcal{O}(x)$ is compact and equals $\omega(x)$.
   - `PaperLib.Dynamics.isStronglyConeMonotone_univ`,
     `PaperLib.Dynamics.hasLinearizedConeContraction_univ_of_contDiff`,
     `PaperLib.Dynamics.mem_pseudoOrderedSet_univ_iff`, and
     `PaperLib.Dynamics.satisfiesHighRankConeHyp_univ_of_contDiff`: full-space cone (`Set.univ`)
     instances for smooth flows on $\mathbb{R}^n$.
2. **Tereščák's separation, the FWW alternative, and the rank-two Poincaré–Bendixson pillar**:
   - `PaperLib.Dynamics.terescak_kExpSeparation`: Tereščák's $k$-exponential separation theorem
     along compact invariant subsets for $C^1$ flows with linearized cone contraction on $k$-solid
     cones, proved unconditionally under standard Lean axioms via
     `PaperLib.Dynamics.Flow.ConeSeparation`.
   - `PaperLib.Dynamics.fww_mem_pseudoOrderedSet_union_singletonOmegaSet_of_nonpos_kLyapunovExp`:
     the Feng–Wang–Wu non-positive $k$-Lyapunov alternative, proved unconditionally under standard
     Lean axioms via `PaperLib.Dynamics.HighRankCone.StrongStableManifold`.
   - `PaperLib.Dynamics.sanchez_fww_exists_closedOrbit_of_rank_two` and
     `PaperLib.Dynamics.sanchez_fww_existsUnique_primitive_closedOrbit_of_rank_two`: the
     Sanchez–Feng–Wang–Wu rank-two Poincaré–Bendixson theorem and unique primitive closed orbit
     representation.
   - `PaperLib.Dynamics.planar_poincare_bendixson`: the classical planar $C^1$ Poincaré–Bendixson
     theorem on $\mathbb{R}^2$.
3. **Unmarked base case and hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   - `PaperLib.Dynamics.exists_closedOrbit_omegaLimitPt_of_isPeriodicPoint`: unconditional
     periodic base case on any metric space.
   - `PaperLib.Dynamics.torusEmbed`, `PaperLib.Dynamics.torusSet`, and
     `PaperLib.Dynamics.exists_rank_three_torus_counterexample`: concrete $C^\infty$ globally
     Lipschitz irrationally-winding rotational $2$-torus flow on $\mathbb{R}^3$ whose
     $\omega$-limit set is `PaperLib.Dynamics.torusSet` (homeomorphic to $\mathbb{T}^2$), refuting
     Poincaré–Bendixson at cone rank $k = 3$.
   - `PaperLib.Dynamics.planarContractionFlow`, `PaperLib.Dynamics.planarContractionFlow_sharpness`,
     `PaperLib.Dynamics.exists_contraction_equilibrium_counterexample`,
     `PaperLib.Dynamics.planarTranslationFlow`, `PaperLib.Dynamics.planarTranslationFlow_sharpness`,
     and `PaperLib.Dynamics.exists_translation_unbounded_counterexample`: concrete $C^\infty$ flows
     on $\mathbb{R}^2$ demonstrating sharpness of equilibrium avoidance and forward-orbit
     boundedness.

## Main declarations

- `PaperLib.Flow.ClosedOrbit.support_nonempty`,
  `PaperLib.Flow.ClosedOrbit.isPeriodicPoint_of_mem_support`,
  `PaperLib.Flow.ClosedOrbit.disjoint_support_stationarySet`,
  `PaperLib.Flow.ClosedOrbit.minimalPeriod_eq_of_support_eq`,
  `PaperLib.Flow.ClosedOrbit.eq_of_isPrimitive_of_support_eq`.
- `PaperLib.Flow.posOrbit_eq_orbit_of_isPeriodicPoint`,
  `PaperLib.Flow.isCompact_posOrbit_of_isPeriodicPoint`,
  `PaperLib.Flow.omegaLimitPt_eq_orbit_of_isPeriodicPoint`.
- `PaperLib.Dynamics.isStronglyConeMonotone_univ`,
  `PaperLib.Dynamics.hasLinearizedConeContraction_univ_of_contDiff`,
  `PaperLib.Dynamics.mem_pseudoOrderedSet_univ_iff`,
  `PaperLib.Dynamics.isKSolid_univ_euclideanSpace`,
  `PaperLib.Dynamics.isComplementedCone_univ_euclideanSpace`,
  `PaperLib.Dynamics.satisfiesHighRankConeHyp_univ_of_contDiff`.
- `PaperLib.Dynamics.terescak_kExpSeparation`,
  `PaperLib.Dynamics.fww_mem_pseudoOrderedSet_union_singletonOmegaSet_of_nonpos_kLyapunovExp`,
  `PaperLib.Dynamics.sanchez_fww_exists_closedOrbit_of_rank_two`,
  `PaperLib.Dynamics.sanchez_fww_existsUnique_primitive_closedOrbit_of_rank_two`,
  `PaperLib.Dynamics.planar_poincare_bendixson`.
- `PaperLib.Dynamics.exists_closedOrbit_omegaLimitPt_of_isPeriodicPoint`,
  `PaperLib.Dynamics.torusEmbed`, `PaperLib.Dynamics.torusSet`,
  `PaperLib.Dynamics.exists_rank_three_torus_counterexample`,
  `PaperLib.Dynamics.planarContractionFlow`, `PaperLib.Dynamics.planarContractionFlow_sharpness`,
  `PaperLib.Dynamics.exists_contraction_equilibrium_counterexample`,
  `PaperLib.Dynamics.planarTranslationFlow`, `PaperLib.Dynamics.planarTranslationFlow_sharpness`,
  `PaperLib.Dynamics.exists_translation_unbounded_counterexample`.

## References

- P. Poláčik and I. Tereščák, *Exponential separation and invariant bundles for maps in ordered
  Banach spaces with applications to parabolic equations*, *J. Dynam. Differential Equations* 5
  (1993), 279–303, DOI: `10.1007/BF01053163`.
- J. Mierczyński, *The principal spectrum for linear nonautonomous parabolic PDEs of second order:
  basic properties*, *J. Differential Equations* 168 (2000), 453–476,
  DOI: `10.1006/jdeq.2000.3893`.
- L. A. Sanchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of monotone
  systems*, *J. Differential Equations* 246 (2009), 1978–1990,
  DOI: `10.1016/j.jde.2008.10.015`.
- Z. Lian and Y. Wang, *$K$-dimensional invariant cones of random dynamical systems in
  $\mathbb{R}^n$ with applications*, *J. Differential Equations* 259 (2015), 2807–2832,
  DOI: `10.1016/j.jde.2015.04.003`.
- L. Feng, Y. Wang, and J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, *SIAM J. Math. Anal.* 49 (2017), 142–161, DOI: `10.1137/16M1064295`.
- L. Feng, Y. Wang, and J. Wu, *Generic behavior of flows strongly monotone with respect to
  high-rank cones*, *J. Differential Equations* 275 (2021), 858–881,
  DOI: `10.1016/j.jde.2020.11.004`.
- H. L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Math. Surveys Monogr. 41, Amer. Math. Soc. (2008),
  DOI: `10.1090/surv/041`.
- L. Perko, *Differential Equations and Dynamical Systems*, Texts Appl. Math. 7, Springer (2001),
  DOI: `10.1007/978-1-4613-0003-8`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff NNReal

/-! ### 1. Closed-Orbit Uniqueness and Periodic-Point Limit Sets (under standard Lean axioms)-/

namespace PaperLib.Flow

namespace ClosedOrbit

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {Φ : Flow ℝ X}

/-- The support of every closed orbit of a continuous $\mathbb{R}$-flow is nonempty. -/
theorem support_nonempty (γ : Flow.ClosedOrbit Φ) : γ.support.Nonempty :=
  γ.ind fun c ↦ by simpa using Φ.nonempty_orbit c.point

/-- Every point in the support of a closed orbit of $\Phi$ is a non-stationary periodic point of
$\Phi$. -/
theorem isPeriodicPoint_of_mem_support {γ : Flow.ClosedOrbit Φ} {x : X} (hx : x ∈ γ.support) :
    Φ.IsPeriodicPoint x := by
  induction γ using Flow.ClosedOrbit.ind with | h c => ?_
  rw [Flow.ClosedOrbit.support_mk, Flow.mem_orbit_iff] at hx
  obtain ⟨s, rfl⟩ := hx
  rw [Φ.isPeriodicPoint_apply_iff]
  exact (Φ.isPeriodicPoint_iff_nonempty_periodicTrajectory).mpr ⟨⟨c, rfl⟩⟩

/-- The support of every closed orbit of $\Phi$ is disjoint from the stationary set
$\mathrm{Fix}(\Phi)$. -/
theorem disjoint_support_stationarySet (γ : Flow.ClosedOrbit Φ) :
    Disjoint γ.support Φ.stationarySet :=
  Set.disjoint_left.mpr fun _ hx hstat ↦
    (isPeriodicPoint_of_mem_support hx).1 (Φ.mem_stationarySet_iff.mp hstat)

/-- Two closed orbits with the same support have equal minimal period. -/
theorem minimalPeriod_eq_of_support_eq {γ₁ γ₂ : Flow.ClosedOrbit Φ} (hs : γ₁.support = γ₂.support) :
    γ₁.minimalPeriod = γ₂.minimalPeriod := by
  induction γ₁ using Flow.ClosedOrbit.ind with | h c₁ => ?_
  induction γ₂ using Flow.ClosedOrbit.ind with | h c₂ => ?_
  simp only [Flow.ClosedOrbit.support_mk, Flow.ClosedOrbit.minimalPeriod_mk] at hs ⊢
  exact Φ.minimalPeriod_eq_of_mem_orbit (hs ▸ Φ.mem_orbit_self c₁.point)

/-- Primitive closed orbits are uniquely determined by their support: if $\gamma_1$ and $\gamma_2$
are primitive closed orbits of $\Phi$ with $\mathrm{supp}(\gamma_1) = \mathrm{supp}(\gamma_2)$,
then $\gamma_1 = \gamma_2$. -/
theorem eq_of_isPrimitive_of_support_eq {γ₁ γ₂ : Flow.ClosedOrbit Φ} (h₁ : γ₁.IsPrimitive)
    (h₂ : γ₂.IsPrimitive) (hs : γ₁.support = γ₂.support) : γ₁ = γ₂ :=
  Flow.ClosedOrbit.ext hs <| (Flow.ClosedOrbit.isPrimitive_iff.mp h₁).trans <|
    (minimalPeriod_eq_of_support_eq hs).trans (Flow.ClosedOrbit.isPrimitive_iff.mp h₂).symm

end TopologicalSpace

end ClosedOrbit

section PeriodicPointOmegaLimit

variable {X : Type*} [TopologicalSpace X] {Φ : Flow ℝ X}

/-- If $x$ is a periodic point of $\Phi$, then its forward orbit $\mathcal{O}^+(x)$ coincides with
its full orbit $\mathcal{O}(x)$. -/
theorem posOrbit_eq_orbit_of_isPeriodicPoint {x : X} (hx : Φ.IsPeriodicPoint x) :
    Φ.posOrbit x = Φ.orbit x := by
  obtain ⟨_, T, hTpos, hTx⟩ := Φ.isPeriodicPoint_iff.mp hx
  refine Subset.antisymm (Φ.posOrbit_subset_orbit x) ?_
  rw [Φ.orbit_eq_image_Icc_of_pos_period hTpos hTx]
  rintro _ ⟨t, ht, rfl⟩
  exact Φ.apply_mem_posOrbit ht.1

/-- If $x$ is a periodic point of $\Phi$, then its forward orbit $\mathcal{O}^+(x)$ is compact. -/
theorem isCompact_posOrbit_of_isPeriodicPoint {x : X} (hx : Φ.IsPeriodicPoint x) :
    IsCompact (Φ.posOrbit x) := by
  obtain ⟨_, T, hTpos, hTx⟩ := Φ.isPeriodicPoint_iff.mp hx
  rw [posOrbit_eq_orbit_of_isPeriodicPoint hx]
  exact Φ.isCompact_orbit_of_pos_period hTpos hTx

/-- On a Hausdorff ($T_2$) space, the $\omega$-limit set $\omega(x)$ of any periodic point $x$
equals its full orbit $\mathcal{O}(x)$. -/
theorem omegaLimitPt_eq_orbit_of_isPeriodicPoint [T2Space X] {x : X} (hx : Φ.IsPeriodicPoint x) :
    Φ.omegaLimitPt x = Φ.orbit x := by
  obtain ⟨_, T, hTpos, hTx⟩ := Φ.isPeriodicPoint_iff.mp hx
  have hx_mem : x ∈ Φ.omegaLimitPt x := by
    rw [Flow.mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently]
    intro U hU
    rw [frequently_atTop]
    intro a
    obtain ⟨m, hm⟩ := exists_nat_ge (a / T)
    have hper : Φ ((m : ℝ) * T) x = x := by
      have hnsmul : m • T ∈ Φ.periods x := (Φ.periods x).nsmul_mem (Φ.mem_periods.mpr hTx) m
      simpa [nsmul_eq_mul, Flow.mem_periods] using hnsmul
    exact ⟨(m : ℝ) * T, (div_le_iff₀ hTpos).mp hm, hper.symm ▸ mem_of_mem_nhds hU⟩
  have hsub : Φ.omegaLimitPt x ⊆ Φ.orbit x := by
    calc Φ.omegaLimitPt x
        ⊆ closure (Φ.posOrbit x) := Φ.omegaLimitPt_subset_closure_posOrbit x
      _ = closure (Φ.orbit x) := by rw [posOrbit_eq_orbit_of_isPeriodicPoint hx]
      _ = Φ.orbit x := (Φ.isClosed_orbit_of_pos_period hTpos hTx).closure_eq
  exact (Φ.isMinimalSet_orbit_of_pos_period hTpos hTx).eq_of_subset hsub
    (Φ.isClosed_omegaLimitPt x) ⟨x, hx_mem⟩ (Φ.isInvariant_omegaLimitPt x)

end PeriodicPointOmegaLimit

end PaperLib.Flow

open Dynamics

namespace PaperLib.Dynamics

/-! ### 2. Full-Space Cone (`Set.univ`) Regularity and Pseudo-Ordering Lemmas -/

section UnivCone

/-- Every continuous $\mathbb{R}$-flow is strongly monotone with respect to the full-space cone
`Set.univ`. -/
theorem isStronglyConeMonotone_univ {E : Type*} [Sub E] [TopologicalSpace E] (Φ : Flow ℝ E) :
    IsStronglyConeMonotone (Set.univ : Set E) Φ := by
  rw [isStronglyConeMonotone_def]
  intro _ _ _ _ _ _
  simp [coneStronglyOrdered_iff]

/-- Every $C^1$ flow on a real normed space satisfies linearized cone contraction with respect to
the full-space cone `Set.univ`. -/
theorem hasLinearizedConeContraction_univ_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : Flow ℝ E} (hΦ : ContDiff ℝ 1 (uncurry Φ)) :
    HasLinearizedConeContraction (Set.univ : Set E) Φ :=
  (hasLinearizedConeContraction_iff_of_contDiff hΦ).mpr fun _ _ _ _ _ ↦ by simp

/-- With respect to the full-space cone `Set.univ`, a point $x$ belongs to the pseudo-ordered locus
$Q_E(\Phi)$ if and only if $x$ is not a stationary point of $\Phi$. -/
@[grind =]
theorem mem_pseudoOrderedSet_univ_iff {E : Type*} [Sub E] [TopologicalSpace E] {Φ : Flow ℝ E}
    {x : E} :
    x ∈ pseudoOrderedSet (Set.univ : Set E) Φ ↔ ¬ Φ.IsStationaryPt x := by
  refine ⟨not_isStationaryPt_of_mem_pseudoOrderedSet, fun hns ↦ ?_⟩
  rw [Flow.isStationaryPt_iff, not_forall] at hns
  obtain ⟨t, ht⟩ := hns
  rw [mem_pseudoOrderedSet_iff]
  rcases le_or_gt 0 t with ht0 | ht0
  · refine ⟨t, ht0, 0, le_rfl, ?_, by simp⟩
    rwa [Φ.map_zero_apply]
  · refine ⟨-t, ( neg_pos.mpr ht0).le, 0, le_rfl, ?_, by simp⟩
    rw [Φ.map_zero_apply]
    intro heq
    apply ht
    have happ := congrArg (Φ t) heq
    rwa [Φ.map_apply_map_neg, eq_comm] at happ

/-- On $\mathbb{R}^n$ with $n \ge 1$, the full space `Set.univ` is an $n$-solid cone. -/
theorem isKSolid_univ_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    IsKSolid n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  have h := isKSolid_univ (E := EuclideanSpace ℝ (Fin n)) (by simpa using hn)
  rwa [finrank_euclideanSpace_fin] at h

/-- On $\mathbb{R}^n$, the full space `Set.univ` is an $n$-complemented cone. -/
theorem isComplementedCone_univ_euclideanSpace (n : ℕ) :
    IsComplementedCone n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  have h := isComplementedCone_univ (E := EuclideanSpace ℝ (Fin n))
  rwa [finrank_euclideanSpace_fin] at h

/-- Every $C^2$ flow on $\mathbb{R}^n$ ($n \ge 1$) satisfies the high-rank cone hypothesis
$(n, 1, \mathbb{R}^n, \Phi)$ with respect to the full-space cone `Set.univ`. -/
theorem satisfiesHighRankConeHyp_univ_of_contDiff {n : ℕ} (hn : 1 ≤ n)
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} (hΦ : ContDiff ℝ 2 (uncurry Φ)) :
    SatisfiesHighRankConeHyp n 1 Set.univ Φ := by
  have hC1 : ContDiff ℝ 1 (uncurry Φ) := hΦ.of_le (by norm_num)
  have hhol : PaperLib.ContDiffHolder 1 (1 : ℝ).toNNReal (uncurry Φ) :=
    PaperLib.ContDiff.contDiffHolder_of_succ
      (show ContDiff ℝ (1 + 1 : ℕ) (uncurry Φ) from hΦ) (by simp)
  exact satisfiesHighRankConeHyp_iff.mpr
    ⟨isKSolid_univ_euclideanSpace hn, ⟨⟨zero_lt_one, le_rfl⟩, hhol⟩,
      isStronglyConeMonotone_univ Φ, hasLinearizedConeContraction_univ_of_contDiff hC1⟩

end UnivCone

/-! ### 3. External Pillars, Non-Positive $k$-Lyapunov Alternative, and Planar Poincaré–Bendixson
-/

/-- **Tereščák's $k$-Exponential Separation Theorem** (under standard Lean axioms; Poláčik and
Tereščák, *J. Dynam. Differential Equations* 5 (1993), 279–303, DOI: `10.1007/BF01053163`;
Mierczyński, *J. Differential Equations* 168 (2000), 453–476, DOI: `10.1006/jdeq.2000.3893`; Lian
and Wang, *J. Differential Equations* 259 (2015), 2807–2832, DOI: `10.1016/j.jde.2015.04.003`;
Feng, Wang, and Wu, *J. Differential Equations* 275 (2021), 858–881, Lemma 3.3,
DOI: `10.1016/j.jde.2020.11.004`): if $C \subseteq \mathbb{R}^n$ is a $k$-solid cone,
$\Phi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ is a $C^1$ flow satisfying linearized cone
contraction $D_x \Phi_t(C \setminus \{0\}) \subseteq \mathrm{int}(C)$ for all $x \in \mathbb{R}^n$
and $t > 0$, and $K \subseteq \mathbb{R}^n$ is a compact $\Phi$-invariant subset, then the
skew-product flow $(\Phi_t, D\Phi_t)$ admits a $k$-exponential separation along $K$ associated with
$C$. -/
theorem terescak_kExpSeparation {k n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsKSolid k C) (hΦ : ContDiff ℝ 1 (Function.uncurry Φ))
    (hlin : HasLinearizedConeContraction C Φ)
    (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K) :
    AdmitsKExpSeparation k n Φ K C :=
  PaperLib.Dynamics.HighRankCone.admitsKExpSeparation_of_hasLinearizedConeContraction
    hC hΦ hlin hK_compact hK_inv

/-- **Feng–Wang–Wu Non-Positive $k$-Lyapunov Alternative** (under standard Lean axioms; Feng, Wang,
and Wu, *J. Differential Equations* 275 (2021), 858–881, Theorem 4.2,
DOI: `10.1016/j.jde.2020.11.004`): let $(k, \alpha, C, \Phi)$ satisfy the high-rank cone
hypothesis on $\mathbb{R}^n$, let $x \in \mathbb{R}^n$ have bounded forward orbit
$\mathcal{O}^+(x)$, and let $S$ be a $k$-exponential separation of $(\Phi_t, D\Phi_t)$ along a
compact $\Phi$-invariant subset $K \supseteq \omega(x)$ associated with $C$. If there exists a
Lyapunov-regular point $z \in \omega(x)$ with non-positive $k$-Lyapunov exponent
$\lambda_{k, z} \le 0$, then either $x \in Q_C(\Phi)$ (`pseudoOrderedSet C Φ`) or $\omega(x)$ is a
singleton (`singletonOmegaSet Φ`). -/
theorem fww_mem_pseudoOrderedSet_union_singletonOmegaSet_of_nonpos_kLyapunovExp
    {k n : ℕ} {α : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (S : KExpSeparation k n Φ K)
    (hH : SatisfiesHighRankConeHyp k α C Φ)
    (hbdd : Bornology.IsBounded (Φ.posOrbit x))
    (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K)
    (hωK : Φ.omegaLimitPt x ⊆ K) (hSC : S.IsAssociatedWithCone C)
    {z : K} (hz_mem : z.1 ∈ Φ.omegaLimitPt x)
    (hz_reg : S.IsKLyapunovRegular z) (hz_nonpos : S.kLyapunovExp z ≤ 0) :
    x ∈ pseudoOrderedSet C Φ ∪ singletonOmegaSet Φ := by
  rcases S.exists_tendsto_isStationaryPt_or_mem_pseudoOrderedSet
      hH hK_compact hK_inv hSC hz_mem hz_reg hz_nonpos with
    ⟨p₀, htend_p₀, hp₀_stat⟩ | hxQ
  · have hp_mem : p₀ ∈ Φ.omegaLimitPt x :=
      (Φ.isClosed_omegaLimitPt x).mem_of_tendsto htend_p₀
        (Eventually.of_forall fun t ↦ Φ.isInvariant_omegaLimitPt x t hz_mem)
    let p : K := ⟨p₀, hωK hp_mem⟩
    have hp_nonpos : S.kLyapunovExp p ≤ 0 :=
      (S.kLyapunovExp_le_of_tendsto hH.isC1AlphaFlow.contDiff hK_compact hK_inv htend_p₀).trans
        hz_nonpos
    exact S.mem_pseudoOrderedSet_union_singletonOmegaSet_of_isStationaryPt
      hH hbdd hK_inv hSC hp_mem hp₀_stat hp_nonpos
  · exact Or.inl hxQ

/-- **Sanchez–Feng–Wang–Wu Rank-Two Poincaré–Bendixson Theorem** (Sanchez, *J. Differential
Equations* 246 (2009), 1978–1990, Theorem 1, DOI: `10.1016/j.jde.2008.10.015`; Feng, Wang, and Wu,
*SIAM J. Math. Anal.* 49 (2017), 142–161, Theorem C, DOI: `10.1137/16M1064295`): let
$C \subseteq \mathbb{R}^n$ be a $2$-complemented, $2$-solid cone of rank $2$, and let
$\Phi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a $C^1$ flow that is strongly monotone
with respect to $C$ and satisfies linearized cone contraction with respect to $C$. If
$x \in Q_C(\Phi)$ has bounded forward orbit $\mathcal{O}^+(x)$ and $\omega(x)$ contains no
stationary point of $\Phi$, then $\omega(x)$ is the support of a primitive closed orbit of
$\Phi$. -/
megatheorem sanchez_fww_exists_closedOrbit_of_rank_two {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC_solid : IsKSolid 2 C) (hC_compl : IsComplementedCone 2 C)
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ))
    (hmono : IsStronglyConeMonotone C Φ) (hlin : HasLinearizedConeContraction C Φ)
    (hxQ : x ∈ pseudoOrderedSet C Φ) (hbdd : Bornology.IsBounded (Φ.posOrbit x))
    (hdisj : Disjoint (Φ.omegaLimitPt x) Φ.stationarySet) :
    ∃ γ : Flow.ClosedOrbit Φ, γ.IsPrimitive ∧ Φ.omegaLimitPt x = γ.support

/-- **Unique Primitive Closed Orbit in the Rank-Two Poincaré–Bendixson Theorem**: under the
hypotheses of `PaperLib.Dynamics.sanchez_fww_exists_closedOrbit_of_rank_two`, there exists a
*unique* primitive closed orbit $\gamma$ of $\Phi$ whose support equals $\omega(x)$. -/
@[megatheorem_corollary]
theorem sanchez_fww_existsUnique_primitive_closedOrbit_of_rank_two {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    (hC_solid : IsKSolid 2 C) (hC_compl : IsComplementedCone 2 C)
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ))
    (hmono : IsStronglyConeMonotone C Φ) (hlin : HasLinearizedConeContraction C Φ)
    (hxQ : x ∈ pseudoOrderedSet C Φ) (hbdd : Bornology.IsBounded (Φ.posOrbit x))
    (hdisj : Disjoint (Φ.omegaLimitPt x) Φ.stationarySet) :
    ∃! γ : Flow.ClosedOrbit Φ, γ.IsPrimitive ∧ Φ.omegaLimitPt x = γ.support := by
  obtain ⟨γ, hprim, hsupp⟩ :=
    sanchez_fww_exists_closedOrbit_of_rank_two hC_solid hC_compl hΦ hmono hlin hxQ hbdd hdisj
  exact ⟨γ, ⟨hprim, hsupp⟩, fun γ' ⟨hprim', hsupp'⟩ ↦
    PaperLib.Flow.ClosedOrbit.eq_of_isPrimitive_of_support_eq
      hprim' hprim (hsupp'.symm.trans hsupp)⟩

/-- **Classical Planar $C^1$ Poincaré–Bendixson Theorem**: for any $C^1$ flow
$\Phi : \mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}^2$ and any $x \in \mathbb{R}^2$ whose forward
orbit $\mathcal{O}^+(x)$ is bounded and whose $\omega$-limit set $\omega(x)$ is disjoint from the
stationary set $\mathrm{Fix}(\Phi)$, there exists a unique primitive closed orbit $\gamma$ of
$\Phi$ such that $\omega(x) = \mathrm{supp}(\gamma)$. -/
@[megatheorem_corollary]
theorem planar_poincare_bendixson {Φ : Flow ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hΦ : ContDiff ℝ 1 (Function.uncurry Φ))
    (hbdd : Bornology.IsBounded (Φ.posOrbit x))
    (hdisj : Disjoint (Φ.omegaLimitPt x) Φ.stationarySet) :
    ∃! γ : Flow.ClosedOrbit Φ, γ.IsPrimitive ∧ Φ.omegaLimitPt x = γ.support := by
  have hxQ : x ∈ pseudoOrderedSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) Φ := by
    rw [mem_pseudoOrderedSet_univ_iff]
    intro hstat
    have hxω : x ∈ Φ.omegaLimitPt x := by
      have hconst : Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 x) :=
        tendsto_const_nhds.congr fun t ↦ (hstat t).symm
      exact Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr hconst.mapClusterPt
    exact Set.disjoint_left.mp hdisj hxω (Φ.mem_stationarySet_iff.mpr hstat)
  exact sanchez_fww_existsUnique_primitive_closedOrbit_of_rank_two
    (isKSolid_univ_euclideanSpace (by omega)) (isComplementedCone_univ_euclideanSpace 2) hΦ
    (isStronglyConeMonotone_univ Φ) (hasLinearizedConeContraction_univ_of_contDiff hΦ) hxQ hbdd
    hdisj

/-! ### 4. Periodic Base Case and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)
-/

/-- **Unconditional Periodic Base Case**: for any continuous $\mathbb{R}$-flow $\Phi$ on a metric
space $X$ and any periodic point $x \in X$, the forward orbit $\mathcal{O}^+(x)$ is bounded,
$\omega(x)$ is disjoint from $\mathrm{Fix}(\Phi)$, and there exists a unique primitive closed orbit
$\gamma$ of $\Phi$ whose support equals $\omega(x)$. -/
theorem exists_closedOrbit_omegaLimitPt_of_isPeriodicPoint {X : Type*} [MetricSpace X]
    {Φ : Flow ℝ X} {x : X} (hx : Φ.IsPeriodicPoint x) :
    Bornology.IsBounded (Φ.posOrbit x) ∧
      Disjoint (Φ.omegaLimitPt x) Φ.stationarySet ∧
      ∃! γ : Flow.ClosedOrbit Φ, γ.IsPrimitive ∧ Φ.omegaLimitPt x = γ.support := by
  obtain ⟨⟨c, rfl⟩⟩ := (Φ.isPeriodicPoint_iff_nonempty_periodicTrajectory).mp hx
  let γ : Flow.ClosedOrbit Φ := (Flow.ClosedOrbit.mk c).primitive
  have hsupp : Φ.omegaLimitPt c.point = γ.support := by
    rw [PaperLib.Flow.omegaLimitPt_eq_orbit_of_isPeriodicPoint hx]
    simp [γ]
  refine ⟨(PaperLib.Flow.isCompact_posOrbit_of_isPeriodicPoint hx).isBounded,
    hsupp ▸ PaperLib.Flow.ClosedOrbit.disjoint_support_stationarySet γ,
    γ, ⟨Flow.ClosedOrbit.isPrimitive_primitive _, hsupp⟩,
    fun γ' ⟨hprim', hsupp'⟩ ↦ PaperLib.Flow.ClosedOrbit.eq_of_isPrimitive_of_support_eq hprim'
      (Flow.ClosedOrbit.isPrimitive_primitive _) (hsupp'.symm.trans hsupp)⟩

section TorusCounterexample

/-- Standard smooth parametrization of the rotational $2$-torus of major radius $2$ and minor
radius $1$ in $\mathbb{R}^3$, sending $(\theta, \varphi) \in \mathbb{R}^2$ to
$((2 + \cos \theta) \cos \varphi, (2 + \cos \theta) \sin \varphi, \sin \theta)$. -/
@[expose] noncomputable def torusEmbed (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(2 + Real.cos θ) * Real.cos φ, (2 + Real.cos θ) * Real.sin φ, Real.sin θ]

theorem torusEmbed_def (θ φ : ℝ) :
    torusEmbed θ φ =
      WithLp.toLp 2
        ![(2 + Real.cos θ) * Real.cos φ, (2 + Real.cos θ) * Real.sin φ, Real.sin θ] := rfl

@[simp, grind =]
theorem torusEmbed_apply_zero (θ φ : ℝ) :
    torusEmbed θ φ 0 = (2 + Real.cos θ) * Real.cos φ := rfl

@[simp, grind =]
theorem torusEmbed_apply_one (θ φ : ℝ) :
    torusEmbed θ φ 1 = (2 + Real.cos θ) * Real.sin φ := rfl

@[simp, grind =]
theorem torusEmbed_apply_two (θ φ : ℝ) :
    torusEmbed θ φ 2 = Real.sin θ := rfl

/-- The embedded rotational $2$-torus in $\mathbb{R}^3$, defined as the range of `torusEmbed`. -/
@[expose] noncomputable def torusSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  range fun p : ℝ × ℝ ↦ torusEmbed p.1 p.2

theorem torusSet_def : torusSet = range fun p : ℝ × ℝ ↦ torusEmbed p.1 p.2 := rfl

@[grind =]
theorem mem_torusSet_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ torusSet ↔ ∃ θ φ : ℝ, torusEmbed θ φ = y := by
  simp [torusSet, Prod.exists]

private lemma one_le_two_add_cos (θ : ℝ) : 1 ≤ 2 + Real.cos θ := by
  linarith [Real.neg_one_le_cos θ]

private lemma two_add_cos_pos (θ : ℝ) : 0 < 2 + Real.cos θ := by
  linarith [one_le_two_add_cos θ]

private lemma torusEmbed_sq_zero_add_sq_one (θ φ : ℝ) :
    torusEmbed θ φ 0 ^ 2 + torusEmbed θ φ 1 ^ 2 = (2 + Real.cos θ) ^ 2 := by
  rw [torusEmbed_apply_zero, torusEmbed_apply_one]
  calc ((2 + Real.cos θ) * Real.cos φ) ^ 2 + ((2 + Real.cos θ) * Real.sin φ) ^ 2
      = (2 + Real.cos θ) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = (2 + Real.cos θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma continuous_torusEmbed : Continuous (fun p : ℝ × ℝ ↦ torusEmbed p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 3 ↦ ℝ)
    (n := 0)).continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_const.add (Real.continuous_cos.comp continuous_fst)).mul
      (Real.continuous_cos.comp continuous_snd)
  · exact (continuous_const.add (Real.continuous_cos.comp continuous_fst)).mul
      (Real.continuous_sin.comp continuous_snd)
  · exact Real.continuous_sin.comp continuous_fst

private lemma torusEmbed_add_int_mul_two_pi (θ φ : ℝ) (k₁ k₂ : ℤ) :
    torusEmbed (θ + (k₁ : ℝ) * (2 * Real.pi)) (φ + (k₂ : ℝ) * (2 * Real.pi)) =
      torusEmbed θ φ := by
  ext i
  fin_cases i <;>
    simp [torusEmbed_def, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma isCompact_torusSet : IsCompact torusSet := by
  have heq : torusSet =
      (fun p : ℝ × ℝ ↦ torusEmbed p.1 p.2) '' (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨⟨θ, φ⟩, rfl⟩
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k₁ : ℤ := ⌊θ / (2 * Real.pi)⌋
    let k₂ : ℤ := ⌊φ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - k₁ * (2 * Real.pi)
    let φ' : ℝ := φ - k₂ * (2 * Real.pi)
    have hθ'0 : 0 ≤ θ' := sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _))
    have hθ'1 : θ' ≤ 2 * Real.pi := by
      have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      dsimp [θ', k₁] at hlt ⊢; linarith
    have hφ'0 : 0 ≤ φ' := sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _))
    have hφ'1 : φ' ≤ 2 * Real.pi := by
      have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
      dsimp [φ', k₂] at hlt ⊢; linarith
    refine ⟨(θ', φ'), ⟨⟨hθ'0, hθ'1⟩, ⟨hφ'0, hφ'1⟩⟩, ?_⟩
    have hθ'_eq : θ' = θ + ((-k₁ : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [θ']; push_cast; ring
    have hφ'_eq : φ' = φ + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [φ']; push_cast; ring
    dsimp only
    rw [hθ'_eq, hφ'_eq, torusEmbed_add_int_mul_two_pi]
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_torusEmbed

private def cylAxisCompl : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 < p 0 ^ 2 + p 1 ^ 2}

private lemma isOpen_cylAxisCompl : IsOpen cylAxisCompl := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 :=
    (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := 0) (i := (0 : Fin 3))).continuous
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1 :=
    (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := 0) (i := (1 : Fin 3))).continuous
  exact isOpen_lt continuous_const ((h0.pow 2).add (h1.pow 2))

private noncomputable def torusCutoff (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (2 * (p 0 ^ 2 + p 1 ^ 2) - 1) *
    Real.smoothTransition (10 - (p 0 ^ 2 + p 1 ^ 2)) *
    Real.smoothTransition (3 - p 2 ^ 2)

private lemma contDiff_torusCutoff : ContDiff ℝ ∞ torusCutoff := by
  have hc0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 := contDiff_piLp_apply 2
  have hc1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1 := contDiff_piLp_apply 2
  have hc2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2 := contDiff_piLp_apply 2
  have hsq : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 ^ 2 + p 1 ^ 2 :=
    (hc0.pow 2).add (hc1.pow 2)
  exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hsq).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (hc2.pow 2)))

private lemma torusCutoff_torusEmbed (θ φ : ℝ) : torusCutoff (torusEmbed θ φ) = 1 := by
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hr_ge : 1 ≤ 2 + Real.cos θ := one_le_two_add_cos θ
  have hr_le : 2 + Real.cos θ ≤ 3 := by linarith
  have hs_ge : 1 ≤ (2 + Real.cos θ) ^ 2 := by nlinarith
  have hs_le : (2 + Real.cos θ) ^ 2 ≤ 9 := by nlinarith [hr_le]
  have hsin_sq : Real.sin θ ^ 2 ≤ 1 := by
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
  simp only [torusCutoff, torusEmbed_sq_zero_add_sq_one, torusEmbed_apply_two]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private noncomputable def cylRho (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

private lemma cylRho_torusEmbed (θ φ : ℝ) : cylRho (torusEmbed θ φ) = 2 + Real.cos θ := by
  rw [cylRho, torusEmbed_sq_zero_add_sq_one, Real.sqrt_sq (two_add_cos_pos θ).le]

private noncomputable def rawTorusField (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![-Real.sqrt 2 * p 2 * p 0 / cylRho p - p 1,
      -Real.sqrt 2 * p 2 * p 1 / cylRho p + p 0,
      Real.sqrt 2 * (cylRho p - 2)]

private lemma contDiffOn_rawTorusField : ContDiffOn ℝ ∞ rawTorusField cylAxisCompl := by
  have hc0 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) cylAxisCompl :=
    contDiffOn_piLp_apply 2
  have hc1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) cylAxisCompl :=
    contDiffOn_piLp_apply 2
  have hc2 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) cylAxisCompl :=
    contDiffOn_piLp_apply 2
  have hsq : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 ^ 2 + p 1 ^ 2)
      cylAxisCompl := (hc0.pow 2).add (hc1.pow 2)
  have hrho : ContDiffOn ℝ ∞ cylRho cylAxisCompl :=
    hsq.sqrt fun _ hp ↦ ne_of_gt hp
  have hrho_ne : ∀ p ∈ cylAxisCompl, cylRho p ≠ 0 :=
    fun _ hp ↦ (Real.sqrt_pos.mpr hp).ne'
  refine contDiffOn_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact (((contDiffOn_const.mul hc2).mul hc0).div hrho hrho_ne).sub hc1
  · exact (((contDiffOn_const.mul hc2).mul hc1).div hrho hrho_ne).add hc0
  · exact contDiffOn_const.mul (hrho.sub contDiffOn_const)

private lemma rawTorusField_torusEmbed (θ φ : ℝ) :
    rawTorusField (torusEmbed θ φ) =
      WithLp.toLp 2
        ![-Real.sqrt 2 * Real.sin θ * Real.cos φ - (2 + Real.cos θ) * Real.sin φ,
          -Real.sqrt 2 * Real.sin θ * Real.sin φ + (2 + Real.cos θ) * Real.cos φ,
          Real.sqrt 2 * Real.cos θ] := by
  have hr : (2 + Real.cos θ) ≠ 0 := (two_add_cos_pos θ).ne'
  ext i
  fin_cases i
  · change -Real.sqrt 2 * torusEmbed θ φ 2 * torusEmbed θ φ 0 / cylRho (torusEmbed θ φ) -
        torusEmbed θ φ 1 =
      -Real.sqrt 2 * Real.sin θ * Real.cos φ - (2 + Real.cos θ) * Real.sin φ
    rw [cylRho_torusEmbed, torusEmbed_apply_zero, torusEmbed_apply_one, torusEmbed_apply_two]
    field_simp [hr]
  · change -Real.sqrt 2 * torusEmbed θ φ 2 * torusEmbed θ φ 1 / cylRho (torusEmbed θ φ) +
        torusEmbed θ φ 0 =
      -Real.sqrt 2 * Real.sin θ * Real.sin φ + (2 + Real.cos θ) * Real.cos φ
    rw [cylRho_torusEmbed, torusEmbed_apply_zero, torusEmbed_apply_one, torusEmbed_apply_two]
    field_simp [hr]
  · change Real.sqrt 2 * (cylRho (torusEmbed θ φ) - 2) = Real.sqrt 2 * Real.cos θ
    rw [cylRho_torusEmbed]
    ring

private lemma rawTorusField_torusEmbed_ne_zero (θ φ : ℝ) :
    rawTorusField (torusEmbed θ φ) ≠ 0 := by
  intro h0
  have h00 : rawTorusField (torusEmbed θ φ) 0 = 0 := by rw [h0]; rfl
  have h01 : rawTorusField (torusEmbed θ φ) 1 = 0 := by rw [h0]; rfl
  rw [rawTorusField_torusEmbed] at h00 h01
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have hcomb : -(rawTorusField (torusEmbed θ φ) 0) * Real.sin φ +
      rawTorusField (torusEmbed θ φ) 1 * Real.cos φ = 2 + Real.cos θ := by
    rw [rawTorusField_torusEmbed]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc -(-Real.sqrt 2 * Real.sin θ * Real.cos φ - (2 + Real.cos θ) * Real.sin φ) * Real.sin φ +
            (-Real.sqrt 2 * Real.sin θ * Real.sin φ + (2 + Real.cos θ) * Real.cos φ) * Real.cos φ
        = (2 + Real.cos θ) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = 2 + Real.cos θ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [rawTorusField_torusEmbed] at hcomb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, neg_zero, zero_mul,
    add_zero] at hcomb
  linarith [two_add_cos_pos θ]

private lemma hasDerivAt_torusCurve (θ₀ φ₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ torusEmbed (θ₀ + Real.sqrt 2 * s) (φ₀ + s))
      (rawTorusField (torusEmbed (θ₀ + Real.sqrt 2 * t) (φ₀ + t))) t := by
  set θ := θ₀ + Real.sqrt 2 * t
  set φ := φ₀ + t
  have hθ : HasDerivAt (fun s : ℝ ↦ θ₀ + Real.sqrt 2 * s) (Real.sqrt 2) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2) |>.const_add θ₀
  have hφ : HasDerivAt (fun s : ℝ ↦ φ₀ + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add φ₀
  have hcosθ : HasDerivAt (fun s : ℝ ↦ 2 + Real.cos (θ₀ + Real.sqrt 2 * s))
      (-Real.sin θ * Real.sqrt 2) t :=
    hθ.cos.const_add 2
  have hsinθ : HasDerivAt (fun s : ℝ ↦ Real.sin (θ₀ + Real.sqrt 2 * s))
      (Real.cos θ * Real.sqrt 2) t :=
    hθ.sin
  have hcosφ : HasDerivAt (fun s : ℝ ↦ Real.cos (φ₀ + s)) (-Real.sin φ) t := by
    simpa using hφ.cos
  have hsinφ : HasDerivAt (fun s : ℝ ↦ Real.sin (φ₀ + s)) (Real.cos φ) t := by
    simpa using hφ.sin
  rw [rawTorusField_torusEmbed]
  have hpi : HasDerivAt
      (fun s : ℝ ↦ ![(2 + Real.cos (θ₀ + Real.sqrt 2 * s)) * Real.cos (φ₀ + s),
        (2 + Real.cos (θ₀ + Real.sqrt 2 * s)) * Real.sin (φ₀ + s),
        Real.sin (θ₀ + Real.sqrt 2 * s)])
      ![-Real.sqrt 2 * Real.sin θ * Real.cos φ - (2 + Real.cos θ) * Real.sin φ,
        -Real.sqrt 2 * Real.sin θ * Real.sin φ + (2 + Real.cos θ) * Real.cos φ,
        Real.sqrt 2 * Real.cos θ] t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · change HasDerivAt
        (fun s : ℝ ↦ (2 + Real.cos (θ₀ + Real.sqrt 2 * s)) * Real.cos (φ₀ + s))
        (-Real.sqrt 2 * Real.sin θ * Real.cos φ - (2 + Real.cos θ) * Real.sin φ) t
      convert hcosθ.mul hcosφ using 1
      dsimp [θ, φ]; ring
    · change HasDerivAt
        (fun s : ℝ ↦ (2 + Real.cos (θ₀ + Real.sqrt 2 * s)) * Real.sin (φ₀ + s))
        (-Real.sqrt 2 * Real.sin θ * Real.sin φ + (2 + Real.cos θ) * Real.cos φ) t
      convert hcosθ.mul hsinφ using 1
      dsimp [θ, φ]; ring
    · change HasDerivAt (fun s : ℝ ↦ Real.sin (θ₀ + Real.sqrt 2 * s))
        (Real.sqrt 2 * Real.cos θ) t
      convert hsinθ using 1
      dsimp [θ]; ring
  exact (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt t hpi

private lemma torusEmbed_eq_imp_exists_int {θ₁ φ₁ θ₀ φ₀ : ℝ}
    (heq : torusEmbed θ₁ φ₁ = torusEmbed θ₀ φ₀) :
    (∃ k₁ : ℤ, (k₁ : ℝ) * (2 * Real.pi) = θ₁ - θ₀) ∧
      (∃ k₂ : ℤ, (k₂ : ℝ) * (2 * Real.pi) = φ₁ - φ₀) := by
  have heq0 : (2 + Real.cos θ₁) * Real.cos φ₁ = (2 + Real.cos θ₀) * Real.cos φ₀ :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) heq
  have heq1 : (2 + Real.cos θ₁) * Real.sin φ₁ = (2 + Real.cos θ₀) * Real.sin φ₀ :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) heq
  have heq2 : Real.sin θ₁ = Real.sin θ₀ :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
  have hsq : (2 + Real.cos θ₁) ^ 2 = (2 + Real.cos θ₀) ^ 2 := by
    rw [← torusEmbed_sq_zero_add_sq_one θ₁ φ₁, ← torusEmbed_sq_zero_add_sq_one θ₀ φ₀, heq]
  have hr_eq : 2 + Real.cos θ₁ = 2 + Real.cos θ₀ := by
    nlinarith [two_add_cos_pos θ₁, two_add_cos_pos θ₀]
  have hcosθ : Real.cos θ₁ = Real.cos θ₀ := by linarith
  have hr₀_ne : 2 + Real.cos θ₀ ≠ 0 := (two_add_cos_pos θ₀).ne'
  have hcosφ : Real.cos φ₁ = Real.cos φ₀ := mul_left_cancel₀ hr₀_ne (hr_eq ▸ heq0)
  have hsinφ : Real.sin φ₁ = Real.sin φ₀ := mul_left_cancel₀ hr₀_ne (hr_eq ▸ heq1)
  have hcosdθ : Real.cos (θ₁ - θ₀) = 1 := by
    rw [Real.cos_sub, hcosθ, heq2]; ring_nf; exact Real.cos_sq_add_sin_sq θ₀
  have hcosdφ : Real.cos (φ₁ - φ₀) = 1 := by
    rw [Real.cos_sub, hcosφ, hsinφ]; ring_nf; exact Real.cos_sq_add_sin_sq φ₀
  exact ⟨(Real.cos_eq_one_iff _).mp hcosdθ, (Real.cos_eq_one_iff _).mp hcosdφ⟩

private lemma not_torusEmbed_periodic {θ₀ φ₀ P : ℝ} (hP : 0 < P)
    (heq : torusEmbed (θ₀ + Real.sqrt 2 * P) (φ₀ + P) = torusEmbed θ₀ φ₀) : False := by
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := torusEmbed_eq_imp_exists_int heq
  have hP_eq : (k : ℝ) * (2 * Real.pi) = P := by linarith
  have hm_eq : (m : ℝ) * (2 * Real.pi) = Real.sqrt 2 * P := by linarith
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := fun hk0 ↦ by rw [hk0, zero_mul] at hP_eq; linarith
  have hrel : (m : ℝ) = Real.sqrt 2 * (k : ℝ) :=
    mul_right_cancel₀ h2pi_ne (by rw [hm_eq, ← hP_eq]; ring)
  have hrat : Real.sqrt 2 = (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact (eq_div_iff hk_ne).mpr hrel.symm
  exact irrational_sqrt_two.ne_rat ((m : ℚ) / (k : ℚ)) hrat

private noncomputable def homeomorphAddCircleProdTorusSet :
    (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₜ torusSet := by
  have hfact : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let raw : ℝ → ℝ → torusSet := fun u v ↦
    ⟨torusEmbed (2 * Real.pi * u) (2 * Real.pi * v), ⟨(2 * Real.pi * u, 2 * Real.pi * v), rfl⟩⟩
  have hresp : ∀ a₁ a₂ b₁ b₂ : ℝ,
      QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) a₁ b₁ →
      QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) a₂ b₂ →
      raw a₁ a₂ = raw b₁ b₂ := by
    intro a₁ a₂ b₁ b₂ h₁ h₂
    obtain ⟨k₁, hk₁⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp h₁)
    obtain ⟨k₂, hk₂⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp h₂)
    simp only [zsmul_eq_mul, mul_one] at hk₁ hk₂
    apply Subtype.ext
    change torusEmbed (2 * Real.pi * a₁) (2 * Real.pi * a₂) =
      torusEmbed (2 * Real.pi * b₁) (2 * Real.pi * b₂)
    have hb₁ : 2 * Real.pi * b₁ = 2 * Real.pi * a₁ + (k₁ : ℝ) * (2 * Real.pi) := by
      linarith [congrArg ((2 * Real.pi) * ·) hk₁]
    have hb₂ : 2 * Real.pi * b₂ = 2 * Real.pi * a₂ + (k₂ : ℝ) * (2 * Real.pi) := by
      linarith [congrArg ((2 * Real.pi) * ·) hk₂]
    rw [hb₁, hb₂, torusEmbed_add_int_mul_two_pi]
  let f : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → torusSet :=
    fun p ↦ Quotient.liftOn₂ p.1 p.2 raw hresp
  have hf_cont : Continuous f := by
    rw [(QuotientAddGroup.isOpenQuotientMap_mk.prodMap
      QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap.continuous_iff]
    exact (continuous_torusEmbed.comp
      ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd))).subtype_mk _
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy
    refine Quotient.inductionOn₂ x₁ x₂ (fun u₁ u₂ ↦ ?_) hxy
    refine Quotient.inductionOn₂ y₁ y₂ (fun v₁ v₂ huv ↦ ?_)
    obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := torusEmbed_eq_imp_exists_int (congrArg Subtype.val huv)
    have hu : (k₁ : ℝ) = u₁ - u₂ := mul_right_cancel₀ h2pi_ne (by linarith)
    have hv : (k₂ : ℝ) = v₁ - v₂ := mul_right_cancel₀ h2pi_ne (by linarith)
    refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
    · exact QuotientAddGroup.leftRel_apply.mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k₁, by simp [zsmul_eq_mul]; linarith⟩)
    · exact QuotientAddGroup.leftRel_apply.mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k₂, by simp [zsmul_eq_mul]; linarith⟩)
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, ⟨⟨θ, φ⟩, rfl⟩⟩
    refine ⟨(QuotientAddGroup.mk (θ / (2 * Real.pi)), QuotientAddGroup.mk (φ / (2 * Real.pi))),
      Subtype.ext ?_⟩
    change torusEmbed (2 * Real.pi * (θ / (2 * Real.pi))) (2 * Real.pi * (φ / (2 * Real.pi))) =
      torusEmbed θ φ
    rw [mul_div_cancel₀ _ h2pi_ne, mul_div_cancel₀ _ h2pi_ne]
  exact (show Continuous (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) from
    hf_cont).homeoOfEquivCompactToT2

/-- **Rank-$3$ Toral Sharpness Counterexample**: on $\mathbb{R}^3$ equipped with the complemented
$3$-solid cone $C = \mathbb{R}^3$, there exist a $C^\infty$ flow
$\Phi : \mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}^3$ and a point $x \in \mathbb{R}^3$
satisfying the high-rank cone hypothesis $(3, 1, \mathbb{R}^3, \Phi)$,
$x \in Q_{\mathbb{R}^3}(\Phi)$, boundedness of $\mathcal{O}^+(x)$, and
$\omega(x) \cap \mathrm{Fix}(\Phi) = \emptyset$, whose $\omega$-limit set equals the embedded
$2$-torus `torusSet` (homeomorphic to $\mathbb{T}^2 = (\mathbb{R} / \mathbb{Z})^2$) and is *not*
the support of any closed orbit of $\Phi$ (demonstrating sharpness of rank $k = 2$ in
`PaperLib.Dynamics.sanchez_fww_exists_closedOrbit_of_rank_two`). -/
theorem exists_rank_three_torus_counterexample :
    ∃ (Φ : Flow ℝ (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)),
      IsKSolid 3 (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      IsComplementedCone 3 (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ (Function.uncurry Φ) ∧
      SatisfiesHighRankConeHyp 3 1 Set.univ Φ ∧
      x ∈ pseudoOrderedSet Set.univ Φ ∧
      Bornology.IsBounded (Φ.posOrbit x) ∧
      Disjoint (Φ.omegaLimitPt x) Φ.stationarySet ∧
      Φ.omegaLimitPt x = torusSet ∧
      Nonempty ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₜ Φ.omegaLimitPt x) ∧
      ¬ ∃ γ : Flow.ClosedOrbit Φ, Φ.omegaLimitPt x = γ.support := by
  let V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ torusCutoff p • rawTorusField p
  have hV_smooth : ContDiff ℝ ∞ V := by
    refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
    by_cases hp : p ∈ cylAxisCompl
    · exact contDiff_torusCutoff.contDiffAt.smul
        (contDiffOn_rawTorusField.contDiffAt (isOpen_cylAxisCompl.mem_nhds hp))
    · have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 < 1 / 2} := by
        have h0c : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 :=
          (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := 0) (i := (0 : Fin 3))).continuous
        have h1c : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1 :=
          (contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := 0) (i := (1 : Fin 3))).continuous
        exact isOpen_lt ((h0c.pow 2).add (h1c.pow 2)) continuous_const
      have hp_mem : p 0 ^ 2 + p 1 ^ 2 < 1 / 2 := by
        have hle : p 0 ^ 2 + p 1 ^ 2 ≤ 0 := not_lt.mp hp
        linarith
      refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hp_mem] with q hq
      have hq' : q 0 ^ 2 + q 1 ^ 2 < 1 / 2 := hq
      have hcut0 : torusCutoff q = 0 := by
        simp only [torusCutoff]
        have hst0 : Real.smoothTransition (2 * (q 0 ^ 2 + q 1 ^ 2) - 1) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith [hq'])
        rw [hst0, zero_mul, zero_mul]
      simp [V, hcut0]
  have hV_cpt : HasCompactSupport V := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4) ?_
    intro p hp
    rw [Function.mem_support] at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcut_ne : torusCutoff p ≠ 0 := fun hc ↦ hp (by simp [V, hc])
    have hs_lt : p 0 ^ 2 + p 1 ^ 2 < 10 := by
      by_contra hge
      apply hcut_ne
      have hst0 : Real.smoothTransition (10 - (p 0 ^ 2 + p 1 ^ 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [torusCutoff, hst0]
    have hz_lt : p 2 ^ 2 < 3 := by
      by_contra hge
      apply hcut_ne
      have hst0 : Real.smoothTransition (3 - p 2 ^ 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [torusCutoff, hst0]
    have hnorm_sq : ‖p‖ ^ 2 ≤ 4 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg p]
  obtain ⟨K, hV_lip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hV_cpt (hV_smooth.of_le (by simp)) one_ne_zero
  let Φ : Flow ℝ (EuclideanSpace ℝ (Fin 3)) := TauCeti.flowOfLipschitz V hV_lip
  have hΦ_smooth : ContDiff ℝ ∞ (Function.uncurry Φ) := by
    have hsol : ContDiff ℝ ((⊤ : ℕ∞) + 1)
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ODE.globalSolution V hV_lip q.1 q.2) :=
      ODE.contDiff_globalSolution (n := ⊤) V hV_lip (by simpa using hV_smooth)
    have hsol' : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ODE.globalSolution V hV_lip q.1 q.2) := by
      simpa using hsol
    have hfun : Function.uncurry Φ =
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ODE.globalSolution V hV_lip q.1 q.2) ∘
          fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (p.2, p.1) :=
      funext fun ⟨t, y⟩ ↦ TauCeti.flowOfLipschitz_apply hV_lip t y
    rw [hfun]
    exact hsol'.comp (contDiff_snd.prodMk contDiff_fst)
  have hV_on_T : ∀ θ φ : ℝ, V (torusEmbed θ φ) = rawTorusField (torusEmbed θ φ) := by
    intro θ φ
    simp [V, torusCutoff_torusEmbed]
  have hΦ_torus : ∀ (θ₀ φ₀ t : ℝ),
      Φ t (torusEmbed θ₀ φ₀) = torusEmbed (θ₀ + Real.sqrt 2 * t) (φ₀ + t) := by
    intro θ₀ φ₀ t
    have hcurve : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ ↦ torusEmbed (θ₀ + Real.sqrt 2 * r) (φ₀ + r))
          (V (torusEmbed (θ₀ + Real.sqrt 2 * s) (φ₀ + s))) s := by
      intro s
      rw [hV_on_T]
      exact hasDerivAt_torusCurve θ₀ φ₀ s
    have heq := TauCeti.eq_flowOfLipschitz hV_lip hcurve t
    simpa [Φ] using heq.symm
  let x : EuclideanSpace ℝ (Fin 3) := torusEmbed 0 0
  have hpos_sub : Φ.posOrbit x ⊆ torusSet := by
    rintro _ ⟨t, -, rfl⟩
    change Φ t (torusEmbed 0 0) ∈ torusSet
    rw [hΦ_torus]
    exact ⟨(0 + Real.sqrt 2 * t, 0 + t), rfl⟩
  have hω_sub : Φ.omegaLimitPt x ⊆ torusSet :=
    (Φ.omegaLimitPt_subset_closure_posOrbit x).trans
      ((closure_mono hpos_sub).trans isCompact_torusSet.isClosed.closure_eq.subset)
  have htorus_sub_ω : torusSet ⊆ Φ.omegaLimitPt x := by
    rintro _ ⟨⟨θ, φ⟩, rfl⟩
    rw [Flow.mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently]
    intro U hU
    obtain ⟨η, hη, hball⟩ :=
      Metric.mem_nhds_iff.mp (continuous_torusEmbed.continuousAt (x := (θ, φ)) hU)
    rw [frequently_atTop]
    intro a
    set T₀ : ℝ := max a 0
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
    let α : Fin 2 → ℝ := ![(φ - T₀) / (2 * Real.pi), (θ - Real.sqrt 2 * T₀) / (2 * Real.pi)]
    obtain ⟨r, p, hr_pos, hrp⟩ :=
      UnitAddTorus.exists_pos_abs_mul_vecCons_one_sqrt_two_sub_sub_lt α (div_pos hη h2pi_pos)
    set t : ℝ := T₀ + 2 * Real.pi * r
    have ht_ge : a ≤ t := (le_max_left a 0).trans (le_add_of_nonneg_right (by positivity))
    refine ⟨t, ht_ge, ?_⟩
    change Φ t (torusEmbed 0 0) ∈ U
    rw [hΦ_torus, zero_add, zero_add]
    set θ' : ℝ := Real.sqrt 2 * t - (p 1 : ℝ) * (2 * Real.pi)
    set φ' : ℝ := t - (p 0 : ℝ) * (2 * Real.pi)
    have hper : torusEmbed (Real.sqrt 2 * t) t = torusEmbed θ' φ' := by
      have h1 : Real.sqrt 2 * t = θ' + (p 1 : ℝ) * (2 * Real.pi) := by dsimp [θ']; ring
      have h2 : t = φ' + (p 0 : ℝ) * (2 * Real.pi) := by dsimp [φ']; ring
      rw [h1, h2, torusEmbed_add_int_mul_two_pi]
    rw [hper]
    change (θ', φ') ∈ (fun q : ℝ × ℝ ↦ torusEmbed q.1 q.2) ⁻¹' U
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have h0 := hrp 0
    have h1 := hrp 1
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
    have hφ_diff : φ' - φ = (2 * Real.pi) * (r - (p 0 : ℝ) - (φ - T₀) / (2 * Real.pi)) := by
      dsimp [φ', t]; field_simp [h2pi_ne]; ring
    have hθ_diff : θ' - θ =
        (2 * Real.pi) * (r * Real.sqrt 2 - (p 1 : ℝ) - (θ - Real.sqrt 2 * T₀) / (2 * Real.pi)) := by
      dsimp [θ', t]; field_simp [h2pi_ne]; ring
    exact ⟨by rw [hθ_diff, abs_mul, abs_of_pos h2pi_pos]; exact (lt_div_iff₀' h2pi_pos).mp h1,
      by rw [hφ_diff, abs_mul, abs_of_pos h2pi_pos]; exact (lt_div_iff₀' h2pi_pos).mp h0⟩
  have hω_eq : Φ.omegaLimitPt x = torusSet := Subset.antisymm hω_sub htorus_sub_ω
  have hnot_stat_T : ∀ p ∈ torusSet, ¬ Φ.IsStationaryPt p := by
    rintro _ ⟨⟨θ, φ⟩, rfl⟩ hstat
    have hV0 : V (torusEmbed θ φ) = 0 :=
      (TauCeti.forall_flowOfLipschitz_eq_self_iff hV_lip (torusEmbed θ φ)).mp hstat
    rw [hV_on_T] at hV0
    exact rawTorusField_torusEmbed_ne_zero θ φ hV0
  refine ⟨Φ, x, isKSolid_univ_euclideanSpace (by omega),
    isComplementedCone_univ_euclideanSpace 3, hΦ_smooth,
    satisfiesHighRankConeHyp_univ_of_contDiff (by omega) (hΦ_smooth.of_le (by simp)),
    mem_pseudoOrderedSet_univ_iff.mpr (hnot_stat_T x ⟨(0, 0), rfl⟩),
    isCompact_torusSet.isBounded.subset hpos_sub,
    Set.disjoint_left.mpr fun p hp hst ↦
      hnot_stat_T p (hω_sub hp) (Φ.mem_stationarySet_iff.mp hst),
    hω_eq, ⟨homeomorphAddCircleProdTorusSet.trans (Homeomorph.setCongr hω_eq.symm)⟩, ?_⟩
  rintro ⟨γ, hγ⟩
  obtain ⟨p, hp⟩ := PaperLib.Flow.ClosedOrbit.support_nonempty γ
  obtain ⟨⟨θ₀, φ₀⟩, rfl⟩ := hω_sub (hγ.symm ▸ hp)
  obtain ⟨_, P, hPpos, hPp⟩ := Flow.isPeriodicPoint_iff.mp
    (PaperLib.Flow.ClosedOrbit.isPeriodicPoint_of_mem_support hp)
  rw [hΦ_torus] at hPp
  exact not_torusEmbed_periodic hPpos hPp

end TorusCounterexample

section PlanarCounterexamples

/-- The smooth linear contraction flow $\Phi_t(y) = e^{-t} y$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def planarContractionFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t y := Real.exp (-t) • y
  cont' := (Real.continuous_exp.comp continuous_fst.neg).smul continuous_snd
  map_add' t₁ t₂ y := by rw [neg_add, Real.exp_add, mul_smul]
  map_zero' y := by simp

theorem planarContractionFlow_def :
    planarContractionFlow =
      { toFun := fun t y ↦ Real.exp (-t) • y
        cont' := planarContractionFlow.cont'
        map_add' := planarContractionFlow.map_add'
        map_zero' := planarContractionFlow.map_zero' } := rfl

@[simp, grind =]
theorem planarContractionFlow_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    planarContractionFlow t y = Real.exp (-t) • y := rfl

/-- The smooth unit horizontal translation flow $\Psi_t(y) = y + t e_0$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def planarTranslationFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t y := y + t • EuclideanSpace.single 0 1
  cont' := continuous_snd.add (continuous_fst.smul continuous_const)
  map_add' t₁ t₂ y := by rw [add_smul]; abel
  map_zero' y := by simp

theorem planarTranslationFlow_def :
    planarTranslationFlow =
      { toFun := fun t y ↦ y + t • EuclideanSpace.single 0 1
        cont' := planarTranslationFlow.cont'
        map_add' := planarTranslationFlow.map_add'
        map_zero' := planarTranslationFlow.map_zero' } := rfl

@[simp, grind =]
theorem planarTranslationFlow_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    planarTranslationFlow t y = y + t • EuclideanSpace.single 0 1 := rfl

private lemma omegaLimitPt_eq_singleton_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {Φ : Flow ℝ X} {x p : X} (h : Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 p)) :
    Φ.omegaLimitPt x = {p} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr ?_)
  · rw [Flow.mem_omegaLimitPt_iff_mapClusterPt] at hy
    exact mem_singleton_iff.mpr (eq_of_nhds_neBot (Filter.NeBot.mono hy (inf_le_inf_left _ h)))
  · exact Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr h.mapClusterPt

/-- **Equilibrium-Avoidance Sharpness for `planarContractionFlow`**: on $\mathbb{R}^2$ with
$C = \mathbb{R}^2$, the $C^\infty$ linear contraction flow `planarContractionFlow` at
$e_0 = (1, 0)$ satisfies all hypotheses of
`PaperLib.Dynamics.sanchez_fww_exists_closedOrbit_of_rank_two` and
`PaperLib.Dynamics.planar_poincare_bendixson` except disjointness of $\omega(e_0)$ from
$\mathrm{Fix}(\Phi)$, and has $\omega(e_0) = \{0\}$, which is not the support of any closed
orbit. -/
theorem planarContractionFlow_sharpness :
    IsKSolid 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsComplementedCone 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiff ℝ ∞ (Function.uncurry planarContractionFlow) ∧
      SatisfiesHighRankConeHyp 2 1 Set.univ planarContractionFlow ∧
      EuclideanSpace.single 0 1 ∈ pseudoOrderedSet Set.univ planarContractionFlow ∧
      Bornology.IsBounded (planarContractionFlow.posOrbit (EuclideanSpace.single 0 1)) ∧
      planarContractionFlow.omegaLimitPt (EuclideanSpace.single 0 1) = {0} ∧
      ¬ Disjoint (planarContractionFlow.omegaLimitPt (EuclideanSpace.single 0 1))
          planarContractionFlow.stationarySet ∧
      ¬ ∃ γ : Flow.ClosedOrbit planarContractionFlow,
          planarContractionFlow.omegaLimitPt (EuclideanSpace.single 0 1) = γ.support := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hΦ_smooth : ContDiff ℝ ∞ (Function.uncurry planarContractionFlow) :=
    (Real.contDiff_exp.comp contDiff_fst.neg).smul contDiff_snd
  have hx_ns : ¬ planarContractionFlow.IsStationaryPt x := by
    intro hstat
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (hstat 1)
    simp [x] at h1
  have hbdd : Bornology.IsBounded (planarContractionFlow.posOrbit x) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := ‖x‖)).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖planarContractionFlow t x‖ ≤ ‖x‖
    rw [planarContractionFlow_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg x) (Real.exp_le_one_iff.mpr (by linarith))
  have hω : planarContractionFlow.omegaLimitPt x = {0} := by
    refine omegaLimitPt_eq_singleton_of_tendsto ?_
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const x
  have h0_stat : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarContractionFlow.stationarySet :=
    planarContractionFlow.mem_stationarySet_iff.mpr fun t ↦ by simp
  refine ⟨isKSolid_univ_euclideanSpace (by omega),
    isComplementedCone_univ_euclideanSpace 2, hΦ_smooth,
    satisfiesHighRankConeHyp_univ_of_contDiff (by omega) (hΦ_smooth.of_le (by simp)),
    mem_pseudoOrderedSet_univ_iff.mpr hx_ns, hbdd, hω,
    fun hdisj ↦ Set.disjoint_left.mp hdisj (hω.symm ▸ mem_singleton 0) h0_stat, ?_⟩
  rintro ⟨γ, hγ⟩
  exact Set.disjoint_left.mp (PaperLib.Flow.ClosedOrbit.disjoint_support_stationarySet γ)
    (hγ ▸ hω.symm ▸ mem_singleton 0) h0_stat

/-- **Equilibrium-Avoidance Sharpness Counterexample**: on $\mathbb{R}^2$ with $C = \mathbb{R}^2$,
there exist a $C^\infty$ flow $\Phi$ and a point $x \in \mathbb{R}^2$ satisfying all hypotheses of
`PaperLib.Dynamics.sanchez_fww_exists_closedOrbit_of_rank_two` and
`PaperLib.Dynamics.planar_poincare_bendixson` except disjointness of $\omega(x)$ from
$\mathrm{Fix}(\Phi)$, with $\omega(x) = \{0\}$ not equal to the support of any closed orbit of
$\Phi$. -/
theorem exists_contraction_equilibrium_counterexample :
    ∃ (Φ : Flow ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)),
      IsKSolid 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsComplementedCone 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiff ℝ ∞ (Function.uncurry Φ) ∧
      SatisfiesHighRankConeHyp 2 1 Set.univ Φ ∧
      x ∈ pseudoOrderedSet Set.univ Φ ∧
      Bornology.IsBounded (Φ.posOrbit x) ∧
      Φ.omegaLimitPt x = {0} ∧
      ¬ Disjoint (Φ.omegaLimitPt x) Φ.stationarySet ∧
      ¬ ∃ γ : Flow.ClosedOrbit Φ, Φ.omegaLimitPt x = γ.support :=
  ⟨planarContractionFlow, EuclideanSpace.single 0 1, planarContractionFlow_sharpness⟩

/-- **Bounded-Orbit Sharpness for `planarTranslationFlow`**: on $\mathbb{R}^2$ with
$C = \mathbb{R}^2$, the $C^\infty$ unit translation flow `planarTranslationFlow` at $0$ satisfies
all hypotheses of `PaperLib.Dynamics.sanchez_fww_exists_closedOrbit_of_rank_two` and
`PaperLib.Dynamics.planar_poincare_bendixson` except boundedness of $\mathcal{O}^+(0)$, and has
$\omega(0) = \emptyset$, which is not the support of any closed orbit. -/
theorem planarTranslationFlow_sharpness :
    IsKSolid 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsComplementedCone 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiff ℝ ∞ (Function.uncurry planarTranslationFlow) ∧
      SatisfiesHighRankConeHyp 2 1 Set.univ planarTranslationFlow ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ pseudoOrderedSet Set.univ planarTranslationFlow ∧
      ¬ Bornology.IsBounded (planarTranslationFlow.posOrbit 0) ∧
      planarTranslationFlow.omegaLimitPt 0 = ∅ ∧
      Disjoint (planarTranslationFlow.omegaLimitPt 0) planarTranslationFlow.stationarySet ∧
      ¬ ∃ γ : Flow.ClosedOrbit planarTranslationFlow,
          planarTranslationFlow.omegaLimitPt 0 = γ.support := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hΨ_smooth : ContDiff ℝ ∞ (Function.uncurry planarTranslationFlow) :=
    contDiff_snd.add (contDiff_fst.smul contDiff_const)
  have h0_ns : ¬ planarTranslationFlow.IsStationaryPt 0 := by
    intro hstat
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (hstat 1)
    simp at h1
  have hunbdd : ¬ Bornology.IsBounded (planarTranslationFlow.posOrbit 0) := by
    intro hbdd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    set t : ℝ := max R 0 + 1
    have ht0 : 0 ≤ t := by positivity
    have hle := hR (planarTranslationFlow t 0) (planarTranslationFlow.apply_mem_posOrbit ht0)
    have hnorm : ‖planarTranslationFlow t 0‖ = t := by
      rw [planarTranslationFlow_apply, zero_add, norm_smul, Real.norm_of_nonneg ht0, he₀_norm,
        mul_one]
    rw [hnorm] at hle
    linarith [le_max_left R 0]
  have hω : planarTranslationFlow.omegaLimitPt 0 = ∅ := by
    ext y
    simp only [mem_empty_iff_false, iff_false]
    intro hy
    rw [Flow.mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently] at hy
    have hfreq := frequently_atTop.mp (hy (Metric.ball y 1) (Metric.ball_mem_nhds y one_pos))
    obtain ⟨t, ht_ge, ht_ball⟩ := hfreq (‖y‖ + 2)
    have ht0 : 0 ≤ t := by linarith [norm_nonneg y]
    have hnorm : ‖planarTranslationFlow t 0‖ = t := by
      rw [planarTranslationFlow_apply, zero_add, norm_smul, Real.norm_of_nonneg ht0, he₀_norm,
        mul_one]
    have hdist : ‖planarTranslationFlow t 0 - y‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using ht_ball
    linarith [norm_sub_norm_le (planarTranslationFlow t 0) y]
  refine ⟨isKSolid_univ_euclideanSpace (by omega),
    isComplementedCone_univ_euclideanSpace 2, hΨ_smooth,
    satisfiesHighRankConeHyp_univ_of_contDiff (by omega) (hΨ_smooth.of_le (by simp)),
    mem_pseudoOrderedSet_univ_iff.mpr h0_ns, hunbdd, hω,
    by simp [hω], ?_⟩
  rintro ⟨γ, hγ⟩
  exact (PaperLib.Flow.ClosedOrbit.support_nonempty γ).ne_empty (hγ.symm.trans hω)

/-- **Bounded-Orbit Sharpness Counterexample**: on $\mathbb{R}^2$ with $C = \mathbb{R}^2$, there
exist a $C^\infty$ flow $\Psi$ and a point $x \in \mathbb{R}^2$ satisfying all hypotheses of
`PaperLib.Dynamics.sanchez_fww_exists_closedOrbit_of_rank_two` and
`PaperLib.Dynamics.planar_poincare_bendixson` except boundedness of $\mathcal{O}^+(x)$, with
$\omega(x) = \emptyset$ not equal to the support of any closed orbit of $\Psi$. -/
theorem exists_translation_unbounded_counterexample :
    ∃ (Ψ : Flow ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)),
      IsKSolid 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsComplementedCone 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiff ℝ ∞ (Function.uncurry Ψ) ∧
      SatisfiesHighRankConeHyp 2 1 Set.univ Ψ ∧
      x ∈ pseudoOrderedSet Set.univ Ψ ∧
      ¬ Bornology.IsBounded (Ψ.posOrbit x) ∧
      Ψ.omegaLimitPt x = ∅ ∧
      Disjoint (Ψ.omegaLimitPt x) Ψ.stationarySet ∧
      ¬ ∃ γ : Flow.ClosedOrbit Ψ, Ψ.omegaLimitPt x = γ.support :=
  ⟨planarTranslationFlow, 0, planarTranslationFlow_sharpness⟩

end PlanarCounterexamples

end PaperLib.Dynamics

