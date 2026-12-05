module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton
public import PaperLib.Probability.JumpDirichletHeatKernel.SpectralEigenvalue
import PaperLib.Probability.JumpDirichletHeatKernel.BrownianExitProof
import PaperLib.Probability.JumpDirichletHeatKernel.ConeSurvivalProof
import PaperLib.Probability.JumpDirichletHeatKernel.ConeUltracontractProof
import PaperLib.Probability.JumpDirichletHeatKernel.ConvexExitProof
import PaperLib.Probability.JumpDirichletHeatKernel.StableExitProcess

/-!
# Isotropic $\alpha$-Stable and Brownian Exit-Time Megatheorems and Stability Corollaries

Canonical Layer 3 megatheorem pillar leaf for first exit times of isotropic $\alpha$-stable Hunt
processes ($0 < \alpha < 2$) and Brownian motion ($\alpha = 2$) on open domains
$D \subseteq \mathbb{R}^d$ ($d \ge 1$). This module defines the (under standard Lean axioms)
boundary
survival,
cone spectral ultracontractivity, and Hausdorff-perturbation exit-time $L^q$ moment predicates;
establishes (under standard Lean axioms) structural bridges on
`ProbabilityTheory.IsIsotropicStableExitProcess`
(survival-rate eigenvalue identification, survival-comparison eigenvalue ordering, and two-domain
$L^q$ exit-time perturbation bounds across all $q > 0$); constructs unconditional (Lean with
standard axioms) base-case witnesses and hypothesis-sharpness counterexamples for every pillar;
declares the five
canonical proved external megatheorems (Blumenthal–Getoor–Aizenman–Simon–Bass realization,
Bogdan exterior-cone boundary survival regularity, Davies–Chen–Song–Kulczycki intrinsic
ultracontractivity, DeBlassie–Bañuelos–Mariano–Wang Brownian exit-time moment perturbation, and
Kulczycki–Siudeja convex stable exit-time moment perturbation); and derives their direct
`@[megatheorem_corollary]` consequences.

## Main declarations

* `SatisfiesConeBoundarySurvivalRegularity`,
  `SatisfiesConeBoundarySurvivalRegularity.tendsto_of_hasUniformConeCondition`,
  `SatisfiesConeBoundarySurvivalRegularity.tendsto_of_convex`: exterior-cone boundary survival
  vanishing predicate and (under standard Lean axioms) specializations to uniform-cone and convex
  domains.
* `SatisfiesConeSpectralUltracontractivity`,
  `SatisfiesConeSpectralUltracontractivity.principalDirichletEigenvalue_pos`: intrinsic
  ultracontractivity predicate on bounded connected uniform-cone and convex open sets and
  (under standard Lean axioms) strict positivity of the principal Dirichlet eigenvalue.
* `SatisfiesBrownianExitMomentBound`, `SatisfiesBrownianExitMomentBound.exists_of_subset_ball`,
  `SatisfiesConvexStableExitMomentBound`,
  `SatisfiesConvexStableExitMomentBound.exists_of_subset_ball`: uniform $L^1$ and domain-wise
  $L^q$ ($q \ge 1$) exit-time perturbation predicates on $\mathcal{O}_{\varepsilon, B}$ and
  bounded open convex sets, with arbitrary-ball-center specializations.
* `IsIsotropicStableExitProcess.tendsto_neg_log_prob_exitTime_gt_div`,
  `IsIsotropicStableExitProcess.principalDirichletEigenvalue_le_of_prob_exitTime_gt_le`,
  `IsIsotropicStableExitProcess.lintegral_ennrealAbsDiff_twoDomain_of_brownianExitMomentBound`,
  `IsIsotropicStableExitProcess.lintegral_ennrealAbsDiff_twoDomain_of_convexExitMomentBound`: proved
  under standard Lean axioms, structural bridges connecting intrinsic ultracontractivity,
  exit-time survival rates,
  principal eigenvalue comparison, and two-domain $L^q$ exit-time bounds across all $q > 0$.
* `boundaryDistExitTime`, `scaledBoundaryDistExitTime`, `coneSpectralWitnessKernel`,
  `coneSpectralWitnessKernelScaled`, `unitBallStepExitTime`,
  `exists_satisfiesConeBoundarySurvivalRegularity`,
  `exists_satisfiesConeSpectralUltracontractivity`, `exists_satisfiesBrownianExitMomentBound`,
  `exists_satisfiesConvexStableExitMomentBound`, `not_exists_isotropicStableExit_dim_zero`,
  `not_exists_isotropicStableExit_alpha_nonpos`, `not_exists_isotropicStableExit_alpha_gt_two`,
  `not_satisfiesConeBoundarySurvivalRegularity_const`,
  `not_hasExteriorConeCondition_puncturedBall`,
  `not_satisfiesConeSpectralUltracontractivity_zero`,
  `not_satisfiesBrownianExitMomentBound_unitBallStepExitTime`,
  `not_satisfiesConvexStableExitMomentBound_unitBallStepExitTime`: proved in Lean with standard
  axioms, base-case witnesses
  and hypothesis-sharpness counterexamples.
* `blumenthalGetoor_isotropicStableExit_exists`, `bogdan_cone_boundarySurvival`,
  `kulczycki_cone_intrinsicUltracontractivity`, `deBlassie_brownian_exitMomentBound`,
  `kulczyckiSiudeja_convex_exitMomentBound`: the five canonical external megatheorems.
* `exists_isotropicStableExitProcess_nontrivial`,
  `IsIsotropicStableExitProcess.tendsto_boundarySurvival_of_uniformCone`,
  `IsIsotropicStableExitProcess.tendsto_boundarySurvival_of_convex`,
  `IsIsotropicStableExitProcess.principalDirichletEigenvalue_pos_of_cone_or_convex`,
  `IsIsotropicStableExitProcess.tendsto_neg_log_prob_exitTime_gt_div_of_cone_or_convex`,
  `IsIsotropicStableExitProcess.exists_brownian_exitMomentBound_of_subset_ball`,
  `IsIsotropicStableExitProcess.exists_convex_exitMomentBound_of_subset_ball`,
  `IsIsotropicStableExitProcess.tendsto_uniform_survival_of_exteriorCone`:
  `@[megatheorem_corollary]` consequences.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. standard Lean axioms Predicates and Structural Bridges -/

section BoundarySurvivalPredicate

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Boundary survival vanishing regularity on bounded exterior-cone open sets: for every bounded
open set $D \subset \mathbb{R}^d$ satisfying `ProbabilityTheory.HasExteriorConeCondition` with
parameter $\varepsilon$, every boundary point $Q \in \partial D$, and every $t > 0$,
$\lim_{y \to Q,\, y \in D} \mathbb{P}_y(\tau_D > t) = 0$. -/
def SatisfiesConeBoundarySurvivalRegularity
    (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞) : Prop :=
  ∀ {D : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ},
    IsOpen D → Bornology.IsBounded D → HasExteriorConeCondition D ε →
    ∀ Q ∈ frontier D, ∀ t > 0,
      Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal t < exitTime D ω})
        (nhdsWithin Q D) (nhds 0)

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesConeBoundarySurvivalRegularity`. -/
@[simp, grind =]
lemma satisfiesConeBoundarySurvivalRegularity_iff
    (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞) :
    SatisfiesConeBoundarySurvivalRegularity prob exitTime ↔
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ},
        IsOpen D → Bornology.IsBounded D → HasExteriorConeCondition D ε →
        ∀ Q ∈ frontier D, ∀ t > 0,
          Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal t < exitTime D ω})
            (nhdsWithin Q D) (nhds 0) :=
  Iff.rfl

/-- Under standard Lean axioms, boundary survival vanishing on bounded open domains satisfying
Henrot–Pierre's
`ProbabilityTheory.HasUniformConeCondition`. -/
theorem SatisfiesConeBoundarySurvivalRegularity.tendsto_of_hasUniformConeCondition
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hreg : SatisfiesConeBoundarySurvivalRegularity prob exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hcone : HasUniformConeCondition D ε)
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier D) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal t < exitTime D ω})
      (nhdsWithin Q D) (nhds 0) :=
  hreg hD_open hD_bdd (hcone.hasExteriorConeCondition hD_open) Q hQ t ht

/-- Under standard Lean axioms, boundary survival vanishing on bounded open convex domains via
geometric Hahn–Banach
exterior-cone separation (`ProbabilityTheory.hasExteriorConeCondition_of_isOpen_convex`). -/
theorem SatisfiesConeBoundarySurvivalRegularity.tendsto_of_convex
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hreg : SatisfiesConeBoundarySurvivalRegularity prob exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hconv : Convex ℝ D)
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier D) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal t < exitTime D ω})
      (nhdsWithin Q D) (nhds 0) :=
  hreg hD_open hD_bdd (hasExteriorConeCondition_of_isOpen_convex hD_open hconv) Q hQ t ht

end BoundarySurvivalPredicate

section SpectralUltracontractivityPredicate

variable {d : ℕ}

/-- Intrinsic ultracontractivity on bounded connected uniform-cone and convex open domains: for
every nonempty bounded connected open set $D \subset \mathbb{R}^d$ satisfying either
`ProbabilityTheory.HasUniformConeCondition` (for some $\varepsilon$) or `Convex` over $\mathbb{R}$,
there exists a positive ground-state profile $\varphi : \mathbb{R}^d \to \mathbb{R}$ such that for
every threshold $T > 0$ there exists $c \ge 1$ for which $p_D$ satisfies
`ProbabilityTheory.SatisfiesIntrinsicUltracontractivity` on $D$ with parameters
$(\lambda_1^D(p_D), T, c, \varphi)$. -/
def SatisfiesConeSpectralUltracontractivity
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
    D.Nonempty → IsOpen D → Bornology.IsBounded D → IsConnected D →
    ((∃ ε, HasUniformConeCondition D ε) ∨ Convex ℝ D) →
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ∀ T > 0, ∃ c ≥ 1,
      SatisfiesIntrinsicUltracontractivity (pD D) D
        (principalDirichletEigenvalue (pD D) D volume) T c φ

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesConeSpectralUltracontractivity`. -/
@[simp, grind =]
lemma satisfiesConeSpectralUltracontractivity_iff
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesConeSpectralUltracontractivity pD ↔
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        D.Nonempty → IsOpen D → Bornology.IsBounded D → IsConnected D →
        ((∃ ε, HasUniformConeCondition D ε) ∨ Convex ℝ D) →
        ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ∀ T > 0, ∃ c ≥ 1,
          SatisfiesIntrinsicUltracontractivity (pD D) D
            (principalDirichletEigenvalue (pD D) D volume) T c φ :=
  Iff.rfl

/-- Strict positivity $\lambda_1^D(p_D) > 0$ of the principal Dirichlet eigenvalue on any nonempty
bounded connected uniform-cone or convex open set under
`ProbabilityTheory.SatisfiesConeSpectralUltracontractivity`. -/
theorem SatisfiesConeSpectralUltracontractivity.principalDirichletEigenvalue_pos
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hultra : SatisfiesConeSpectralUltracontractivity pD)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_ne : D.Nonempty) (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_conn : IsConnected D) (hgeom : (∃ ε, HasUniformConeCondition D ε) ∨ Convex ℝ D) :
    0 < principalDirichletEigenvalue (pD D) D volume := by
  obtain ⟨φ, hφ⟩ := hultra hD_ne hD_open hD_bdd hD_conn hgeom
  obtain ⟨c, _, hiu⟩ := hφ 1 zero_lt_one
  exact hiu.eig_pos

end SpectralUltracontractivityPredicate

section ExitMomentPredicates

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform exit-time $L^q$ moment perturbation bound on $\mathcal{O}_{\varepsilon, B}$ for
Brownian motion ($\alpha = 2$): for every $\varepsilon > 0$ and $B > 0$ there exist an exponent
$\beta \in (0, 2]$ and a uniform $L^1$ constant $C_1 > 0$, and for every $q \ge 1$ and
$D \in \mathcal{O}_{\varepsilon, B}$ a constant $C_q > 0$, such that for every open
$G \subseteq \mathbb{R}^d$ and $x \in D$,
$\int_\Omega |\tau_D - \tau_{D \cap G}|_\infty^q\,d\mathbb{P}_x \le
\mathrm{ofReal}(C_q \cdot \mathrm{boundaryDistSup}(D, D \setminus G)^\beta)$. -/
def SatisfiesBrownianExitMomentBound
    (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞) : Prop :=
  ∀ {ε B : ℝ}, 0 < ε → 0 < B →
    ∃ β C₁ : ℝ, 0 < β ∧ β ≤ 2 ∧ 0 < C₁ ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))}, D ∈ coneBoundedOpenClass ε B →
        ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
            ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ β)) ∧
      (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        D ∈ coneBoundedOpenClass ε B →
        ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
            ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ β))

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesBrownianExitMomentBound`. -/
@[simp, grind =]
lemma satisfiesBrownianExitMomentBound_iff
    (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞) :
    SatisfiesBrownianExitMomentBound prob exitTime ↔
      ∀ {ε B : ℝ}, 0 < ε → 0 < B →
        ∃ β C₁ : ℝ, 0 < β ∧ β ≤ 2 ∧ 0 < C₁ ∧
          (∀ {D : Set (EuclideanSpace ℝ (Fin d))}, D ∈ coneBoundedOpenClass ε B →
            ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
              ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
                ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ β)) ∧
          (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
            D ∈ coneBoundedOpenClass ε B →
            ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
              ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
                ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ β)) :=
  Iff.rfl

/-- Arbitrary-ball-center specialization of `ProbabilityTheory.SatisfiesBrownianExitMomentBound`:
for any open ball $B(c, R) \subset \mathbb{R}^d$ ($R > 0$) and $\varepsilon > 0$, uniform $L^1$ and
domain-wise $L^q$ ($q \ge 1$) exit-time perturbation bounds hold across all open sets
$D \subseteq B(c, R)$ satisfying `ProbabilityTheory.HasUniformConeCondition` with parameter
$\varepsilon$. -/
theorem SatisfiesBrownianExitMomentBound.exists_of_subset_ball
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hmom : SatisfiesBrownianExitMomentBound prob exitTime)
    {ε : ℝ} (hε : 0 < ε) (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∃ β C₁ : ℝ, 0 < β ∧ β ≤ 2 ∧ 0 < C₁ ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball c R → HasUniformConeCondition D ε →
        ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
            ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ β)) ∧
      (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball c R → HasUniformConeCondition D ε →
        ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
            ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ β)) := by
  have hB : 0 < ‖c‖ + R := add_pos_of_nonneg_of_pos (norm_nonneg c) hR
  obtain ⟨β, C₁, hβ0, hβ2, hC₁, hL1, hLq⟩ := hmom hε hB
  exact ⟨β, C₁, hβ0, hβ2, hC₁,
    fun hD hsub hcone ↦ hL1 (mem_coneBoundedOpenClass_of_subset_ball hD hsub hcone),
    fun {q} hq {D} hD hsub hcone ↦
      hLq hq (mem_coneBoundedOpenClass_of_subset_ball hD hsub hcone)⟩

/-- Uniform exit-time $L^q$ moment perturbation bound on bounded open convex domains
$D \subseteq B(0, B)$ for isotropic $\alpha$-stable processes ($\alpha \in (0, 2]$) with exponent
$\alpha / 2$: for every $B > 0$ there exists a uniform $L^1$ constant $C_1 > 0$, and for every
$q \ge 1$ and open convex $D \subseteq B(0, B)$ a constant $C_q > 0$, such that for every open
$G \subseteq \mathbb{R}^d$ and $x \in D$,
$\int_\Omega |\tau_D - \tau_{D \cap G}|_\infty^q\,d\mathbb{P}_x \le
\mathrm{ofReal}(C_q \cdot \mathrm{boundaryDistSup}(D, D \setminus G)^{\alpha / 2})$. -/
def SatisfiesConvexStableExitMomentBound
    (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞)
    (α : ℝ) : Prop :=
  ∀ {B : ℝ}, 0 < B →
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball 0 B → Convex ℝ D →
        ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
            ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ (α / 2))) ∧
      (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball 0 B → Convex ℝ D →
        ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
            ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ (α / 2)))

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesConvexStableExitMomentBound`. -/
@[simp, grind =]
lemma satisfiesConvexStableExitMomentBound_iff
    (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞)
    (α : ℝ) :
    SatisfiesConvexStableExitMomentBound prob exitTime α ↔
      ∀ {B : ℝ}, 0 < B →
        ∃ C₁ : ℝ, 0 < C₁ ∧
          (∀ {D : Set (EuclideanSpace ℝ (Fin d))},
            IsOpen D → D ⊆ Metric.ball 0 B → Convex ℝ D →
            ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
              ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
                ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ (α / 2))) ∧
          (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
            IsOpen D → D ⊆ Metric.ball 0 B → Convex ℝ D →
            ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
              ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
                ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ (α / 2))) :=
  Iff.rfl

/-- Arbitrary-ball-center specialization of
`ProbabilityTheory.SatisfiesConvexStableExitMomentBound`: for any open ball
$B(c, R) \subset \mathbb{R}^d$ ($R > 0$), uniform $L^1$ and domain-wise $L^q$ ($q \ge 1$)
exit-time perturbation bounds with exponent $\alpha / 2$ hold across all open convex subsets
$D \subseteq B(c, R)$. -/
theorem SatisfiesConvexStableExitMomentBound.exists_of_subset_ball
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    {α : ℝ} (hmom : SatisfiesConvexStableExitMomentBound prob exitTime α)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball c R → Convex ℝ D →
        ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
            ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ (α / 2))) ∧
      (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball c R → Convex ℝ D →
        ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
            ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ (α / 2))) := by
  have hB : 0 < ‖c‖ + R := add_pos_of_nonneg_of_pos (norm_nonneg c) hR
  obtain ⟨C₁, hC₁, hL1, hLq⟩ := hmom hB
  exact ⟨C₁, hC₁,
    fun hD hsub hconv ↦ hL1 hD (subset_ball_zero_of_subset_ball hsub) hconv,
    fun {q} hq {D} hD hsub hconv ↦ hLq hq hD (subset_ball_zero_of_subset_ball hsub) hconv⟩

end ExitMomentPredicates

section StructuralBridges

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

private lemma ofReal_mul_rpow_add_eq {C a b β q : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) :
    ENNReal.ofReal (C * a ^ β) ^ q + ENNReal.ofReal (C * b ^ β) ^ q =
      ENNReal.ofReal (C ^ q * (a ^ (β * q) + b ^ (β * q))) := by
  have haβ : 0 ≤ a ^ β := Real.rpow_nonneg ha β
  have hbβ : 0 ≤ b ^ β := Real.rpow_nonneg hb β
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC haβ) hq,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC hbβ) hq,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (mul_nonneg hC haβ) q)
      (Real.rpow_nonneg (mul_nonneg hC hbβ) q),
    Real.mul_rpow hC haβ, Real.mul_rpow hC hbβ, ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← mul_add]

private lemma ofReal_add_le_max_mul {CD CG a b β : ℝ} (hCD : 0 ≤ CD) (hCG : 0 ≤ CG)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (CD * a ^ β) + ENNReal.ofReal (CG * b ^ β) ≤
      ENNReal.ofReal (max CD CG * (a ^ β + b ^ β)) := by
  have haβ : 0 ≤ a ^ β := Real.rpow_nonneg ha β
  have hbβ : 0 ≤ b ^ β := Real.rpow_nonneg hb β
  rw [← ENNReal.ofReal_add (mul_nonneg hCD haβ) (mul_nonneg hCG hbβ), mul_add]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left CD CG) haβ)
    (mul_le_mul_of_nonneg_right (le_max_right CD CG) hbβ))

namespace IsIsotropicStableExitProcess

/-- Under standard Lean axioms, pointwise survival-rate identification of
`ProbabilityTheory.principalDirichletEigenvalue` for an isotropic $\alpha$-stable or Brownian
exit-time process: whenever $p_D$ satisfies `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity`
on an open set $D \subseteq \mathbb{R}^d$,
$\lim_{t \to \infty} -\frac{1}{t}\log \mathbb{P}_x(\tau_D > t) = \lambda_1^D(p_D)$ for every
$x \in D$. -/
theorem tendsto_neg_log_prob_exitTime_gt_div
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {eig T c : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hiu : SatisfiesIntrinsicUltracontractivity (pD D) D eig T c φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Tendsto
      (fun t : ℝ ↦ -Real.log ((prob x).real {ω | ENNReal.ofReal t < exitTime D ω}) / t)
      atTop (nhds (principalDirichletEigenvalue (pD D) D volume)) := by
  have hpD_sym := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hint : ∀ t ≥ T, IntegrableOn (fun y ↦ pD D t x y) D volume := fun t ht ↦
    hpD_sym.integrableOn (hiu.threshold_pos.trans_le ht) x
  refine (hiu.tendsto_neg_log_survivalProb_eigenvalue hD_open hx hint).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hsys.prob_exitTime_gt_eq_survivalProb hD_open ht x]

/-- Under standard Lean axioms, principal eigenvalue comparison from eventual exit-time survival
comparison: if
$\mathbb{P}_{x_1}(\tau_{D_1} > t) \le \mathbb{P}_{x_2}(\tau_{D_2} > t)$ eventually as
$t \to \infty$ for some $x_1 \in D_1$ and $x_2 \in D_2$ on open domains whose killed kernels satisfy
`ProbabilityTheory.SatisfiesIntrinsicUltracontractivity`, then
$\lambda_1^{D_2}(p_{D_2}) \le \lambda_1^{D_1}(p_{D_1})$. -/
theorem principalDirichletEigenvalue_le_of_prob_exitTime_gt_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hD₁_open : IsOpen D₁) (hD₂_open : IsOpen D₂)
    {eig₁ T₁ c₁ eig₂ T₂ c₂ : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hiu₁ : SatisfiesIntrinsicUltracontractivity (pD D₁) D₁ eig₁ T₁ c₁ φ₁)
    (hiu₂ : SatisfiesIntrinsicUltracontractivity (pD D₂) D₂ eig₂ T₂ c₂ φ₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ D₁) (hx₂ : x₂ ∈ D₂)
    (hle : ∀ᶠ t in atTop,
      (prob x₁).real {ω | ENNReal.ofReal t < exitTime D₁ ω} ≤
        (prob x₂).real {ω | ENNReal.ofReal t < exitTime D₂ ω}) :
    principalDirichletEigenvalue (pD D₂) D₂ volume ≤
      principalDirichletEigenvalue (pD D₁) D₁ volume := by
  have hint₁ : ∀ t ≥ T₁, IntegrableOn (fun y ↦ pD D₁ t x₁ y) D₁ volume := fun t ht ↦
    (hsys.killedFamily.isSymmetricSubMarkovDensity hD₁_open).integrableOn
      (hiu₁.threshold_pos.trans_le ht) x₁
  have hint₂ : ∀ t ≥ T₂, IntegrableOn (fun y ↦ pD D₂ t x₂ y) D₂ volume := fun t ht ↦
    (hsys.killedFamily.isSymmetricSubMarkovDensity hD₂_open).integrableOn
      (hiu₂.threshold_pos.trans_le ht) x₂
  refine principalDirichletEigenvalue_le_of_survivalProb_le hD₁_open hD₂_open hiu₁ hiu₂
    hx₁ hx₂ hint₁ hint₂ ?_
  filter_upwards [hle, eventually_gt_atTop (0 : ℝ)] with t ht_le ht0
  rwa [← hsys.prob_exitTime_gt_eq_survivalProb hD₁_open ht0 x₁,
    ← hsys.prob_exitTime_gt_eq_survivalProb hD₂_open ht0 x₂]

/-- Under standard Lean axioms, two-domain $L^q$ exit-time perturbation bound across all $q > 0$
on
$\mathcal{O}_{\varepsilon, B}$ deduced from `ProbabilityTheory.SatisfiesBrownianExitMomentBound`
and the pathwise intersection minimum law: yields a uniform bound across all
$D, G \in \mathcal{O}_{\varepsilon, B}$ and $x \in \mathbb{R}^d$ for $q \in (0, 1]$, and a
domain-pair bound for every $q \ge 1$. -/
theorem lintegral_ennrealAbsDiff_twoDomain_of_brownianExitMomentBound
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hmom : SatisfiesBrownianExitMomentBound prob exitTime)
    {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ β C₁ : ℝ, 0 < β ∧ β ≤ 2 ∧ 0 < C₁ ∧
      (∀ {q : ℝ}, 0 < q → q ≤ 1 →
        ∀ {D G : Set (EuclideanSpace ℝ (Fin d))},
          D ∈ coneBoundedOpenClass ε B → G ∈ coneBoundedOpenClass ε B →
          ∀ x : EuclideanSpace ℝ (Fin d),
            ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q ∂(prob x) ≤
              ENNReal.ofReal (C₁ ^ q * (boundaryDistSup D (D \ G) ^ (β * q) +
                boundaryDistSup G (G \ D) ^ (β * q)))) ∧
      (∀ {q : ℝ}, 1 ≤ q →
        ∀ {D G : Set (EuclideanSpace ℝ (Fin d))},
          D ∈ coneBoundedOpenClass ε B → G ∈ coneBoundedOpenClass ε B →
          ∃ Cq > 0, ∀ x : EuclideanSpace ℝ (Fin d),
            ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q ∂(prob x) ≤
              ENNReal.ofReal (Cq * (boundaryDistSup D (D \ G) ^ β +
                boundaryDistSup G (G \ D) ^ β))) := by
  obtain ⟨β, C₁, hβ0, hβ2, hC₁, hL1, hLq⟩ := hmom hε hB
  refine ⟨β, C₁, hβ0, hβ2, hC₁, ?_, ?_⟩
  · intro q hq0 hq1 D G hD hG x
    have hD_open : IsOpen D := (mem_coneBoundedOpenClass_iff.mp hD).1
    have hG_open : IsOpen G := (mem_coneBoundedOpenClass_iff.mp hG).1
    refine (hsys.lintegral_ennrealAbsDiff_rpow_le_of_le_one hD_open hG_open hq0 hq1
      (fun y hy ↦ hL1 hD hG_open y hy) (fun y hy ↦ hL1 hG hD_open y hy) x).trans_eq ?_
    exact ofReal_mul_rpow_add_eq hC₁.le (boundaryDistSup_nonneg D (D \ G))
      (boundaryDistSup_nonneg G (G \ D)) hq0.le
  · intro q hq D G hD hG
    have hD_open : IsOpen D := (mem_coneBoundedOpenClass_iff.mp hD).1
    have hG_open : IsOpen G := (mem_coneBoundedOpenClass_iff.mp hG).1
    obtain ⟨CD, hCD_pos, hCD⟩ := hLq hq hD
    obtain ⟨CG, hCG_pos, hCG⟩ := hLq hq hG
    refine ⟨max CD CG, lt_of_lt_of_le hCD_pos (le_max_left _ _), fun x ↦ ?_⟩
    exact (hsys.lintegral_ennrealAbsDiff_rpow_le hD_open hG_open (zero_lt_one.trans_le hq)
      (fun y hy ↦ hCD hG_open y hy) (fun y hy ↦ hCG hD_open y hy) x).trans
      (ofReal_add_le_max_mul hCD_pos.le hCG_pos.le (boundaryDistSup_nonneg D (D \ G))
        (boundaryDistSup_nonneg G (G \ D)))

/-- Under standard Lean axioms, two-domain $L^q$ exit-time perturbation bound across all $q > 0$
on bounded open
convex sets $D, G \subseteq B(0, B)$ deduced from
`ProbabilityTheory.SatisfiesConvexStableExitMomentBound` and the pathwise intersection minimum law:
yields a uniform bound for $q \in (0, 1]$ and a domain-pair bound for every $q \ge 1$. -/
theorem lintegral_ennrealAbsDiff_twoDomain_of_convexExitMomentBound
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (hmom : SatisfiesConvexStableExitMomentBound prob exitTime α)
    {B : ℝ} (hB : 0 < B) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ {q : ℝ}, 0 < q → q ≤ 1 →
        ∀ {D G : Set (EuclideanSpace ℝ (Fin d))},
          IsOpen D → D ⊆ Metric.ball 0 B → Convex ℝ D →
          IsOpen G → G ⊆ Metric.ball 0 B → Convex ℝ G →
          ∀ x : EuclideanSpace ℝ (Fin d),
            ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q ∂(prob x) ≤
              ENNReal.ofReal (C₁ ^ q * (boundaryDistSup D (D \ G) ^ (α / 2 * q) +
                boundaryDistSup G (G \ D) ^ (α / 2 * q)))) ∧
      (∀ {q : ℝ}, 1 ≤ q →
        ∀ {D G : Set (EuclideanSpace ℝ (Fin d))},
          IsOpen D → D ⊆ Metric.ball 0 B → Convex ℝ D →
          IsOpen G → G ⊆ Metric.ball 0 B → Convex ℝ G →
          ∃ Cq > 0, ∀ x : EuclideanSpace ℝ (Fin d),
            ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime G ω) ^ q ∂(prob x) ≤
              ENNReal.ofReal (Cq * (boundaryDistSup D (D \ G) ^ (α / 2) +
                boundaryDistSup G (G \ D) ^ (α / 2)))) := by
  obtain ⟨C₁, hC₁, hL1, hLq⟩ := hmom hB
  refine ⟨C₁, hC₁, ?_, ?_⟩
  · intro q hq0 hq1 D G hD_open hD_sub hD_conv hG_open hG_sub hG_conv x
    refine (hsys.lintegral_ennrealAbsDiff_rpow_le_of_le_one hD_open hG_open hq0 hq1
      (fun y hy ↦ hL1 hD_open hD_sub hD_conv hG_open y hy)
      (fun y hy ↦ hL1 hG_open hG_sub hG_conv hD_open y hy) x).trans_eq ?_
    exact ofReal_mul_rpow_add_eq hC₁.le (boundaryDistSup_nonneg D (D \ G))
      (boundaryDistSup_nonneg G (G \ D)) hq0.le
  · intro q hq D G hD_open hD_sub hD_conv hG_open hG_sub hG_conv
    obtain ⟨CD, hCD_pos, hCD⟩ := hLq hq hD_open hD_sub hD_conv
    obtain ⟨CG, hCG_pos, hCG⟩ := hLq hq hG_open hG_sub hG_conv
    refine ⟨max CD CG, lt_of_lt_of_le hCD_pos (le_max_left _ _), fun x ↦ ?_⟩
    exact (hsys.lintegral_ennrealAbsDiff_rpow_le hD_open hG_open (zero_lt_one.trans_le hq)
      (fun y hy ↦ hCD hG_open y hy) (fun y hy ↦ hCG hD_open y hy) x).trans
      (ofReal_add_le_max_mul hCD_pos.le hCG_pos.le (boundaryDistSup_nonneg D (D \ G))
        (boundaryDistSup_nonneg G (G \ D)))

end IsIsotropicStableExitProcess

end StructuralBridges

/-! ### 2. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section GeometricExitTimeWitnesses

variable {d : ℕ}

/-- Positive-scaled geometric exit-time model
$\tau_{c, D}(\omega) = \mathrm{ofReal}(c\,\delta_D(\omega))$ on $\Omega = \mathbb{R}^d$, serving
as an unconditional witness under standard Lean axioms for boundary survival regularity and
exit-time $L^q$ moment
perturbation bounds for every scaling factor $c > 0$. -/
noncomputable def scaledBoundaryDistExitTime (c : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (c * boundaryDist D ω)

/-- Unit-scale geometric exit-time model $\tau_D(\omega) = \mathrm{ofReal}(\delta_D(\omega))$ on
$\Omega = \mathbb{R}^d$. -/
noncomputable def boundaryDistExitTime
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (boundaryDist D ω)

/-- Evaluation formula for `ProbabilityTheory.scaledBoundaryDistExitTime`. -/
@[simp, grind =] lemma scaledBoundaryDistExitTime_apply (c : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d)) :
    scaledBoundaryDistExitTime c D ω = ENNReal.ofReal (c * boundaryDist D ω) := rfl

/-- Evaluation formula for `ProbabilityTheory.boundaryDistExitTime`. -/
@[simp, grind =] lemma boundaryDistExitTime_apply
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d)) :
    boundaryDistExitTime D ω = ENNReal.ofReal (boundaryDist D ω) := rfl

/-- Unit-scaling specialization of `ProbabilityTheory.scaledBoundaryDistExitTime`. -/
lemma scaledBoundaryDistExitTime_one :
    scaledBoundaryDistExitTime (d := d) 1 = boundaryDistExitTime := by ext D ω; simp

/-- Measurability of `ProbabilityTheory.scaledBoundaryDistExitTime`. -/
lemma measurable_scaledBoundaryDistExitTime (c : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (scaledBoundaryDistExitTime c D) :=
  ENNReal.measurable_ofReal.comp ((continuous_const.mul (continuous_boundaryDist D)).measurable)

/-- Measurability of `ProbabilityTheory.boundaryDistExitTime`. -/
lemma measurable_boundaryDistExitTime (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (boundaryDistExitTime D) := by
  rw [← scaledBoundaryDistExitTime_one]; exact measurable_scaledBoundaryDistExitTime 1 D

/-- Positivity of `ProbabilityTheory.scaledBoundaryDistExitTime` at the origin of the unit ball. -/
lemma scaledBoundaryDistExitTime_unitBall_zero_pos (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    0 < scaledBoundaryDistExitTime c (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) 0 := by
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [scaledBoundaryDistExitTime_apply, boundaryDist_ball_self 0 zero_lt_one, mul_one]
  exact ENNReal.ofReal_pos.mpr hc

/-- Positivity of `ProbabilityTheory.boundaryDistExitTime` at the origin of the unit ball. -/
lemma boundaryDistExitTime_unitBall_zero_pos (hd : 1 ≤ d) :
    0 < boundaryDistExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) 0 := by
  rw [← scaledBoundaryDistExitTime_one]
  exact scaledBoundaryDistExitTime_unitBall_zero_pos hd zero_lt_one

/-- Unconditional witness under standard Lean axioms: for every scaling factor $c > 0$,
`ProbabilityTheory.scaledBoundaryDistExitTime` under $\mathbb{P}_x = \delta_x$ satisfies
`ProbabilityTheory.SatisfiesConeBoundarySurvivalRegularity`. -/
theorem satisfiesConeBoundarySurvivalRegularity_scaledBoundaryDistExitTime {c : ℝ} (hc : 0 < c) :
    SatisfiesConeBoundarySurvivalRegularity
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac x)
      (scaledBoundaryDistExitTime c) := by
  intro D ε hD_open _ _ Q hQ t ht
  have hQ_notMem : Q ∉ D := fun hQD ↦ hQ.2 (hD_open.interior_eq.symm ▸ hQD)
  have hmeas_ev : MeasurableSet
      {ω : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < scaledBoundaryDistExitTime c D ω} :=
    measurableSet_lt measurable_const (measurable_scaledBoundaryDistExitTime c D)
  refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.congr' ?_)
  filter_upwards [Metric.ball_mem_nhds Q (div_pos ht hc)] with y hy
  have hbd_lt : c * boundaryDist D y < t := by
    have hlt : boundaryDist D y < t / c :=
      (boundaryDist_le_dist_of_notMem hQ_notMem).trans_lt (Metric.mem_ball.mp hy)
    exact (mul_lt_mul_of_pos_left hlt hc).trans_eq (mul_div_cancel₀ t hc.ne')
  have hnot_mem : y ∉ {ω : EuclideanSpace ℝ (Fin d) |
      ENNReal.ofReal t < scaledBoundaryDistExitTime c D ω} := by
    simp only [Set.mem_ofPred_eq, scaledBoundaryDistExitTime_apply, not_lt]
    exact ENNReal.ofReal_le_ofReal hbd_lt.le
  rw [Measure.real, Measure.dirac_apply' y hmeas_ev, Set.indicator_of_notMem hnot_mem,
    ENNReal.toReal_zero]

/-- Unconditional witness under standard Lean axioms: `ProbabilityTheory.boundaryDistExitTime`
under
$\mathbb{P}_x = \delta_x$ satisfies `ProbabilityTheory.SatisfiesConeBoundarySurvivalRegularity`. -/
theorem satisfiesConeBoundarySurvivalRegularity_boundaryDistExitTime :
    SatisfiesConeBoundarySurvivalRegularity
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac x) boundaryDistExitTime := by
  rw [← scaledBoundaryDistExitTime_one]
  exact satisfiesConeBoundarySurvivalRegularity_scaledBoundaryDistExitTime zero_lt_one

/-- Explicit `Nontrivial` (under standard Lean axioms) positive witness for
`ProbabilityTheory.SatisfiesConeBoundarySurvivalRegularity` in every dimension $d \ge 1$. -/
theorem exists_satisfiesConeBoundarySurvivalRegularity (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (prob : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
      (exitTime : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
      (∀ x, IsProbabilityMeasure (prob x)) ∧
        0 < exitTime (Metric.ball 0 1) 0 ∧
        SatisfiesConeBoundarySurvivalRegularity prob exitTime :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, fun x ↦ Measure.dirac x, boundaryDistExitTime,
    fun _ ↦ Measure.dirac.isProbabilityMeasure, boundaryDistExitTime_unitBall_zero_pos hd,
    satisfiesConeBoundarySurvivalRegularity_boundaryDistExitTime⟩

private lemma compl_nonempty_of_subset_ball (hd : 1 ≤ d) {B : ℝ} (hB : 0 < B)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hsub : D ⊆ Metric.ball 0 B) : Dᶜ.Nonempty := by
  have := nontrivial_euclideanSpace_of_one_le hd
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) hB.le
  refine ⟨v, fun hvD ↦ ?_⟩
  have hlt := Metric.mem_ball.mp (hsub hvD)
  rw [dist_zero_right, hv] at hlt; exact lt_irrefl B hlt

private lemma lintegral_dirac_scaledBoundaryDistExitTime_rpow_le (hd : 1 ≤ d)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    {D G : Set (EuclideanSpace ℝ (Fin d))} (hsub : D ⊆ Metric.ball 0 B)
    {q β : ℝ} (hβ0 : 0 < β) (hβq : β ≤ q) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ennrealAbsDiff (scaledBoundaryDistExitTime c D ω)
        (scaledBoundaryDistExitTime c (D ∩ G) ω) ^ q ∂(Measure.dirac x) ≤
      ENNReal.ofReal
        (c ^ q * max 1 ((2 * B) ^ (q - β)) * boundaryDistSup D (D \ G) ^ β) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  have hq0 : 0 < q := hβ0.trans_le hβq
  have hm : Measurable (fun ω ↦
      ennrealAbsDiff (scaledBoundaryDistExitTime c D ω)
        (scaledBoundaryDistExitTime c (D ∩ G) ω) ^ q) := by
    simp_rw [ennrealAbsDiff_def]
    exact (((measurable_scaledBoundaryDistExitTime c D).sub
      (measurable_scaledBoundaryDistExitTime c (D ∩ G))).max
      ((measurable_scaledBoundaryDistExitTime c (D ∩ G)).sub
        (measurable_scaledBoundaryDistExitTime c D))).pow_const q
  rw [lintegral_dirac' x hm]
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_subset_ball hd hB hsub
  let Δ : ℝ := boundaryDist D x - boundaryDist (D ∩ G) x
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (boundaryDist_mono_domain inter_subset_left hDc x)
  have hΔ_le : Δ ≤ boundaryDistSup D (D \ G) :=
    boundaryDist_sub_inter_le_boundaryDistSup (Metric.isBounded_ball.subset hsub) hDc G x
  have hS_le : boundaryDistSup D (D \ G) ≤ 2 * B :=
    boundaryDistSup_le_two_mul_of_subset_ball hB hsub sdiff_subset
  rw [scaledBoundaryDistExitTime_apply, scaledBoundaryDistExitTime_apply,
    ennrealAbsDiff_ofReal (mul_nonneg hc.le (boundaryDist_nonneg D x))
      (mul_nonneg hc.le (boundaryDist_nonneg (D ∩ G) x)),
    ← mul_sub, abs_of_nonneg (mul_nonneg hc.le hΔ_nn),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc.le hΔ_nn) hq0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  let S : ℝ := boundaryDistSup D (D \ G)
  have hS_nn : 0 ≤ S := boundaryDistSup_nonneg D (D \ G)
  rw [Real.mul_rpow hc.le hΔ_nn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc.le q)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hΔ0 : Δ = 0 := le_antisymm (hΔ_le.trans hS0.symm.le) hΔ_nn
    rw [hΔ0, Real.zero_rpow hq0.ne']
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.rpow_nonneg hS_nn β)
  · calc Δ ^ q
        ≤ S ^ q := Real.rpow_le_rpow hΔ_nn hΔ_le hq0.le
      _ = S ^ ((q - β) + β) := by rw [sub_add_cancel]
      _ = S ^ (q - β) * S ^ β := Real.rpow_add hS_pos (q - β) β
      _ ≤ (2 * B) ^ (q - β) * S ^ β :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hS_nn hS_le (sub_nonneg.mpr hβq)) (Real.rpow_nonneg hS_nn β)
      _ ≤ max 1 ((2 * B) ^ (q - β)) * S ^ β :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hS_nn β)

/-- Unconditional witness under standard Lean axioms: for every $d \ge 1$ and $c > 0$,
`ProbabilityTheory.scaledBoundaryDistExitTime` under $\mathbb{P}_x = \delta_x$ satisfies
`ProbabilityTheory.SatisfiesBrownianExitMomentBound` with exponent $\beta = 1$. -/
theorem satisfiesBrownianExitMomentBound_scaledBoundaryDistExitTime (hd : 1 ≤ d)
    {c : ℝ} (hc : 0 < c) :
    SatisfiesBrownianExitMomentBound
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac x)
      (scaledBoundaryDistExitTime c) := by
  intro ε B _ hB
  refine ⟨1, c ^ (1 : ℝ) * max 1 ((2 * B) ^ ((1 : ℝ) - 1)), zero_lt_one, one_le_two,
    mul_pos (Real.rpow_pos_of_pos hc 1) (zero_lt_one.trans_le (le_max_left _ _)), ?_, ?_⟩
  · intro D hD G _ x _
    simpa [ENNReal.rpow_one] using
      lintegral_dirac_scaledBoundaryDistExitTime_rpow_le hd hc hB
        (mem_coneBoundedOpenClass_iff.mp hD).2.1 zero_lt_one le_rfl x
  · intro q hq D hD
    refine ⟨c ^ q * max 1 ((2 * B) ^ (q - 1)),
      mul_pos (Real.rpow_pos_of_pos hc q) (zero_lt_one.trans_le (le_max_left _ _)),
      fun {G} _ x _ ↦ lintegral_dirac_scaledBoundaryDistExitTime_rpow_le hd hc hB
        (mem_coneBoundedOpenClass_iff.mp hD).2.1 zero_lt_one hq x⟩

/-- Unconditional witness under standard Lean axioms: for every $d \ge 1$,
`ProbabilityTheory.boundaryDistExitTime` under $\mathbb{P}_x = \delta_x$ satisfies
`ProbabilityTheory.SatisfiesBrownianExitMomentBound`. -/
theorem satisfiesBrownianExitMomentBound_boundaryDistExitTime (hd : 1 ≤ d) :
    SatisfiesBrownianExitMomentBound
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac x) boundaryDistExitTime := by
  rw [← scaledBoundaryDistExitTime_one]
  exact satisfiesBrownianExitMomentBound_scaledBoundaryDistExitTime hd zero_lt_one

/-- Explicit `Nontrivial` (under standard Lean axioms) positive witness for
`ProbabilityTheory.SatisfiesBrownianExitMomentBound` in every dimension $d \ge 1$. -/
theorem exists_satisfiesBrownianExitMomentBound (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (prob : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
      (exitTime : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
      (∀ x, IsProbabilityMeasure (prob x)) ∧
        0 < exitTime (Metric.ball 0 1) 0 ∧
        SatisfiesBrownianExitMomentBound prob exitTime :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, fun x ↦ Measure.dirac x, boundaryDistExitTime,
    fun _ ↦ Measure.dirac.isProbabilityMeasure, boundaryDistExitTime_unitBall_zero_pos hd,
    satisfiesBrownianExitMomentBound_boundaryDistExitTime hd⟩

/-- Unconditional witness under standard Lean axioms: for every $d \ge 1$, $\alpha \in (0, 2]$,
and $c > 0$,
`ProbabilityTheory.scaledBoundaryDistExitTime` under $\mathbb{P}_x = \delta_x$ satisfies
`ProbabilityTheory.SatisfiesConvexStableExitMomentBound` with exponent $\alpha / 2$. -/
theorem satisfiesConvexStableExitMomentBound_scaledBoundaryDistExitTime (hd : 1 ≤ d)
    {α c : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hc : 0 < c) :
    SatisfiesConvexStableExitMomentBound
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac x)
      (scaledBoundaryDistExitTime c) α := by
  have hα_half_pos : 0 < α / 2 := half_pos hα0
  have hα_half_le1 : α / 2 ≤ 1 := by linarith
  intro B hB
  refine ⟨c ^ (1 : ℝ) * max 1 ((2 * B) ^ (1 - α / 2)),
    mul_pos (Real.rpow_pos_of_pos hc 1) (zero_lt_one.trans_le (le_max_left _ _)), ?_, ?_⟩
  · intro D _ hsub _ G _ x _
    simpa [ENNReal.rpow_one] using
      lintegral_dirac_scaledBoundaryDistExitTime_rpow_le hd hc hB hsub
        hα_half_pos hα_half_le1 x
  · intro q hq D _ hsub _
    refine ⟨c ^ q * max 1 ((2 * B) ^ (q - α / 2)),
      mul_pos (Real.rpow_pos_of_pos hc q) (zero_lt_one.trans_le (le_max_left _ _)),
      fun {G} _ x _ ↦ lintegral_dirac_scaledBoundaryDistExitTime_rpow_le hd hc hB hsub
        hα_half_pos (hα_half_le1.trans hq) x⟩

/-- Unconditional witness under standard Lean axioms: for every $d \ge 1$ and $\alpha \in (0, 2]$,
`ProbabilityTheory.boundaryDistExitTime` under $\mathbb{P}_x = \delta_x$ satisfies
`ProbabilityTheory.SatisfiesConvexStableExitMomentBound`. -/
theorem satisfiesConvexStableExitMomentBound_boundaryDistExitTime (hd : 1 ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    SatisfiesConvexStableExitMomentBound
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac x) boundaryDistExitTime α := by
  rw [← scaledBoundaryDistExitTime_one]
  exact satisfiesConvexStableExitMomentBound_scaledBoundaryDistExitTime hd hα0 hα2 zero_lt_one

/-- Explicit `Nontrivial` (under standard Lean axioms) positive witness for
`ProbabilityTheory.SatisfiesConvexStableExitMomentBound` for every $d \ge 1$ and
$\alpha \in (0, 2]$. -/
theorem exists_satisfiesConvexStableExitMomentBound (hd : 1 ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (prob : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
      (exitTime : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
      (∀ x, IsProbabilityMeasure (prob x)) ∧
        0 < exitTime (Metric.ball 0 1) 0 ∧
        SatisfiesConvexStableExitMomentBound prob exitTime α :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, fun x ↦ Measure.dirac x, boundaryDistExitTime,
    fun _ ↦ Measure.dirac.isProbabilityMeasure, boundaryDistExitTime_unitBall_zero_pos hd,
    satisfiesConvexStableExitMomentBound_boundaryDistExitTime hd hα0 hα2⟩

end GeometricExitTimeWitnesses

section SpectralUltracontractivityWitnesses

variable {d : ℕ}

/-- Rank-one boundary-weighted spectral kernel family with arbitrary positive decay rate
$\lambda > 0$: $p_D(t, x, y) = e^{-\lambda t} w_D^{\mathrm{sm}}(1, 1, x) w_D^{\mathrm{sm}}(1, 1, y)$
for $t > 0$ (and $0$ for $t \le 0$). -/
noncomputable def coneSpectralWitnessKernelScaled (eig : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  spectralModelKernel D 1 eig 1 t x y

/-- Unit-decay rank-one boundary-weighted spectral kernel family
$p_D(t, x, y) = e^{-t} w_D^{\mathrm{sm}}(1, 1, x) w_D^{\mathrm{sm}}(1, 1, y)$ for $t > 0$ (and $0$
for $t \le 0$). -/
noncomputable def coneSpectralWitnessKernel
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  coneSpectralWitnessKernelScaled 1 D t x y

/-- Evaluation formula for `ProbabilityTheory.coneSpectralWitnessKernelScaled`. -/
@[simp, grind =] lemma coneSpectralWitnessKernelScaled_apply (eig : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    coneSpectralWitnessKernelScaled eig D t x y = spectralModelKernel D 1 eig 1 t x y := rfl

/-- Evaluation formula for `ProbabilityTheory.coneSpectralWitnessKernel`. -/
@[simp, grind =] lemma coneSpectralWitnessKernel_apply
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    coneSpectralWitnessKernel D t x y = coneSpectralWitnessKernelScaled 1 D t x y := rfl

private lemma satisfiesIntrinsicUltracontractivity_coneSpectralWitnessKernelScaled (hd : 1 ≤ d)
    {eig : ℝ} (heig : 0 < eig)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {T : ℝ} (hT : 0 < T) :
    SatisfiesIntrinsicUltracontractivity (coneSpectralWitnessKernelScaled eig D) D eig T 1
      (dirichletBoundaryFactor 1 D 1) := by
  have hiu1 := (satisfiesLargeTimeSpectralBounds_spectralModelKernel hD_open.measurableSet
    hD_bdd zero_lt_one heig zero_lt_one).satisfiesIntrinsicUltracontractivity
    hd hD_open hD_bdd hD_ne
  obtain ⟨_, _, _, hφ_meas, hφ_pos, hφ_int, hφ2_int, hφ2_pos, _, _⟩ :=
    (satisfiesIntrinsicUltracontractivity_iff ..).mp hiu1
  rw [satisfiesIntrinsicUltracontractivity_iff]
  refine ⟨heig, hT, le_rfl, hφ_meas, hφ_pos, hφ_int, hφ2_int, hφ2_pos, ?_, ?_⟩
  · intro t ht
    have hfn : (fun x ↦ coneSpectralWitnessKernelScaled eig D t x x) =
        fun x ↦ Real.exp (-eig * t) * dirichletBoundaryFactor 1 D 1 x ^ 2 := by
      ext x
      rw [coneSpectralWitnessKernelScaled_apply,
        spectralModelKernel_of_pos D 1 eig 1 (hT.trans_le ht) x x]; ring
    rw [hfn]; exact hφ2_int.const_mul _
  · intro t ht x _ y _
    simp [coneSpectralWitnessKernelScaled_apply,
      spectralModelKernel_of_pos D 1 eig 1 (hT.trans_le ht)]

/-- Unconditional witness under standard Lean axioms: for every $d \ge 1$ and decay rate $\lambda
> 0$,
`ProbabilityTheory.coneSpectralWitnessKernelScaled` satisfies
`ProbabilityTheory.SatisfiesConeSpectralUltracontractivity`. -/
theorem satisfiesConeSpectralUltracontractivity_witnessScaled (hd : 1 ≤ d)
    {eig : ℝ} (heig : 0 < eig) :
    SatisfiesConeSpectralUltracontractivity (coneSpectralWitnessKernelScaled (d := d) eig) := by
  intro D hD_ne hD_open hD_bdd _ _
  rw [show principalDirichletEigenvalue (coneSpectralWitnessKernelScaled eig D) D volume = eig from
    principalDirichletEigenvalue_spectralModelKernel hd hD_open hD_bdd hD_ne zero_lt_one heig
      zero_lt_one]
  exact ⟨dirichletBoundaryFactor 1 D 1, fun T hT ↦ ⟨1, le_rfl,
    satisfiesIntrinsicUltracontractivity_coneSpectralWitnessKernelScaled hd heig hD_ne hD_open
      hD_bdd hT⟩⟩

/-- Unconditional witness under standard Lean axioms: for every $d \ge 1$,
`ProbabilityTheory.coneSpectralWitnessKernel` satisfies
`ProbabilityTheory.SatisfiesConeSpectralUltracontractivity`. -/
theorem satisfiesConeSpectralUltracontractivity_witness (hd : 1 ≤ d) :
    SatisfiesConeSpectralUltracontractivity (coneSpectralWitnessKernel (d := d)) :=
  satisfiesConeSpectralUltracontractivity_witnessScaled hd zero_lt_one

/-- Explicit `Nontrivial` (under standard Lean axioms) positive witness for
`ProbabilityTheory.SatisfiesConeSpectralUltracontractivity` in every dimension $d \ge 1$. -/
theorem exists_satisfiesConeSpectralUltracontractivity (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      SatisfiesConeSpectralUltracontractivity pD :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, coneSpectralWitnessKernel,
    satisfiesConeSpectralUltracontractivity_witness hd⟩

end SpectralUltracontractivityWitnesses

section SharpnessCounterexamples

/-- Hypothesis sharpness for `ProbabilityTheory.blumenthalGetoor_isotropicStableExit_exists`:
no `ProbabilityTheory.IsIsotropicStableExitProcess` exists in dimension $d = 0$. -/
theorem not_exists_isotropicStableExit_dim_zero (α : ℝ) :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (p : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin 0)) → ℝ →
        EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ)
      (subDensity : ℝ → ℝ → ℝ) (prob : EuclideanSpace ℝ (Fin 0) → Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin 0))
      (exitTime : Set (EuclideanSpace ℝ (Fin 0)) → Ω → ℝ≥0∞),
      IsIsotropicStableExitProcess α p pD subDensity prob X exitTime := by
  rintro ⟨_, _, _, _, _, _, _, _, hsys⟩; exact Nat.not_succ_le_zero 0 hsys.one_le_dim

/-- Hypothesis sharpness for `ProbabilityTheory.blumenthalGetoor_isotropicStableExit_exists`:
no `ProbabilityTheory.IsIsotropicStableExitProcess` exists for nonpositive stability index
$\alpha \le 0$. -/
theorem not_exists_isotropicStableExit_alpha_nonpos {d : ℕ} {α : ℝ} (hα : α ≤ 0) :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (subDensity : ℝ → ℝ → ℝ) (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
      (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞),
      IsIsotropicStableExitProcess α p pD subDensity prob X exitTime := by
  rintro ⟨_, _, _, _, _, _, _, _, hsys⟩; linarith [hsys.alpha_pos]

/-- Hypothesis sharpness for `ProbabilityTheory.blumenthalGetoor_isotropicStableExit_exists`:
no `ProbabilityTheory.IsIsotropicStableExitProcess` exists for stability index $\alpha > 2$. -/
theorem not_exists_isotropicStableExit_alpha_gt_two {d : ℕ} {α : ℝ} (hα : 2 < α) :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (subDensity : ℝ → ℝ → ℝ) (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
      (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞),
      IsIsotropicStableExitProcess α p pD subDensity prob X exitTime := by
  rintro ⟨_, _, _, _, _, _, _, _, hsys⟩; linarith [hsys.alpha_le_two]

/-- Sharpness counterexample for `ProbabilityTheory.bogdan_cone_boundarySurvival`: the constant
exit-time family $\tau_D \equiv 2$ under $\mathbb{P}_x = \delta_0$ has survival probability $1$ at
$t = 1$ on $B(0, 1)$, refuting `ProbabilityTheory.SatisfiesConeBoundarySurvivalRegularity`. -/
theorem not_satisfiesConeBoundarySurvivalRegularity_const {d : ℕ} (hd : 1 ≤ d) :
    ¬ SatisfiesConeBoundarySurvivalRegularity
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac (0 : ℝ)) (fun _ _ ↦ (2 : ℝ≥0∞)) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  intro hreg
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) zero_le_one
  have hv_front : v ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine ⟨?_, ?_⟩
    · rw [closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero,
        Metric.mem_closedBall, dist_zero_right, hv]
    · rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, hv]
      exact lt_irrefl 1
  have : Filter.NeBot (nhdsWithin v (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hv_front.1
  have hlim := hreg Metric.isOpen_ball Metric.isBounded_ball
    (hasExteriorConeCondition_ball 0 zero_lt_one) v hv_front 1 zero_lt_one
  have hconst : (fun _ : EuclideanSpace ℝ (Fin d) ↦
      (Measure.dirac (0 : ℝ)).real {ω : ℝ | ENNReal.ofReal 1 < (2 : ℝ≥0∞)}) =
      fun _ ↦ 1 := by ext y; simp
  rw [hconst] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Geometric sharpness witness for `ProbabilityTheory.bogdan_cone_boundarySurvival` (complementing
`ProbabilityTheory.not_hasExteriorConeCondition_compl_singleton` on $\mathbb{R}^d \setminus \{0\}$):
even a bounded open punctured ball $B(0, r) \setminus \{0\} \subset \mathbb{R}^d$ ($d \ge 1$,
$r > 0$) fails `ProbabilityTheory.HasExteriorConeCondition` at the isolated boundary puncture
$0 \in \partial(B(0, r) \setminus \{0\})$ for every $\varepsilon \in \mathbb{R}$. -/
theorem not_hasExteriorConeCondition_puncturedBall {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (ε : ℝ) :
    ¬ HasExteriorConeCondition (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0}) ε := by
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [hasExteriorConeCondition_iff]
  rintro ⟨hε, _, hcone⟩
  have h0_front : (0 : EuclideanSpace ℝ (Fin d)) ∈
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0}) := by
    refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, fun hint ↦ (interior_subset hint).2 rfl⟩
    obtain ⟨u, hu⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) zero_le_one
    let s : ℝ := min (r / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hr) (half_pos hδ)
    have hs_norm : ‖s • u‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hu, mul_one]
    refine ⟨s • u, ⟨?_, fun h0 ↦ ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hs_norm]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · have hzero := congr_arg Norm.norm (mem_singleton_iff.mp h0)
      rw [hs_norm, norm_zero] at hzero; linarith
    · rw [dist_zero_left, hs_norm]; exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨ξ, hξ, hsub⟩ := hcone 0 h0_front
  let s : ℝ := min (ε / 2) (r / 2)
  have hs_pos : 0 < s := lt_min (half_pos hε) (half_pos hr)
  have hs_norm : ‖s • ξ‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hξ, mul_one]
  have hmem_cone : s • ξ ∈ puncturedConeSet (0 : EuclideanSpace ℝ (Fin d)) ξ ε := by
    rw [mem_puncturedConeSet_iff, sub_zero, hs_norm, inner_smul_left, real_inner_self_eq_norm_sq,
      hξ, one_pow, mul_one, RCLike.conj_to_real]
    exact ⟨by simpa [mul_comm] using mul_le_of_le_one_left hs_pos.le (Real.cos_le_one ε), hs_pos,
      (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  refine (hsub hmem_cone : s • ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r \ {0}) ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, hs_norm]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)
  · intro h0
    have hzero := congr_arg Norm.norm (mem_singleton_iff.mp h0)
    rw [hs_norm, norm_zero] at hzero; linarith

/-- Sharpness counterexample for `ProbabilityTheory.kulczycki_cone_intrinsicUltracontractivity`:
the identically zero kernel family has principal Dirichlet eigenvalue $0$ on $B(0, 1)$, refuting
`ProbabilityTheory.SatisfiesConeSpectralUltracontractivity`. -/
theorem not_satisfiesConeSpectralUltracontractivity_zero {d : ℕ} :
    ¬ SatisfiesConeSpectralUltracontractivity
      (0 : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro hultra
  have hconn : IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨Metric.nonempty_ball.mpr zero_lt_one, (convex_ball 0 1).isPreconnected⟩
  have hpos := hultra.principalDirichletEigenvalue_pos
    (Metric.nonempty_ball.mpr zero_lt_one) Metric.isOpen_ball Metric.isBounded_ball hconn
    (Or.inr (convex_ball 0 1))
  rw [Pi.zero_apply, principalDirichletEigenvalue_zero_kernel] at hpos
  exact lt_irrefl 0 hpos

/-- Step-indicator exit time equal to $1$ on $B(0, 1)$ and $0$ on every other domain, used as a
sharpness under standard Lean axioms counterexample refuting both
`ProbabilityTheory.SatisfiesBrownianExitMomentBound` and
`ProbabilityTheory.SatisfiesConvexStableExitMomentBound` along concentric inner balls
$G_\delta = B(0, 1 - \delta)$ as $\delta \to 0^+$. -/
noncomputable def unitBallStepExitTime {d : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d))) : ℝ → ℝ≥0∞ :=
  fun _ ↦ if U = Metric.ball 0 1 then 1 else 0

/-- Evaluation formula for `ProbabilityTheory.unitBallStepExitTime`. -/
@[simp, grind =]
lemma unitBallStepExitTime_apply {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (ω : ℝ) :
    unitBallStepExitTime U ω = if U = Metric.ball 0 1 then 1 else 0 := rfl

private lemma boundaryDistSup_ball_diff_le {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr1 : r < 1) :
    boundaryDistSup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (Metric.ball 0 1 \ Metric.ball 0 r) ≤ 1 - r := by
  have := nontrivial_euclideanSpace_of_one_le hd
  refine boundaryDistSup_le_of_bdd (by linarith) fun y ⟨hy1, hyr⟩ ↦ ?_
  rw [boundaryDist_ball 0 hy1]; rw [Metric.mem_ball, not_lt] at hyr; linarith

private lemma not_unitBallStepExitTime_moment_bound {d : ℕ} (hd : 1 ≤ d)
    {β C₁ : ℝ} (hβ0 : 0 < β) (hC₁ : 0 < C₁)
    (hL1 : ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G →
      ∫⁻ ω, ennrealAbsDiff (unitBallStepExitTime (d := d) (Metric.ball 0 1) ω)
        (unitBallStepExitTime (d := d) (Metric.ball 0 1 ∩ G) ω) ∂(Measure.dirac (0 : ℝ)) ≤
          ENNReal.ofReal (C₁ * boundaryDistSup (Metric.ball 0 1)
            (Metric.ball 0 1 \ G) ^ β)) :
    False := by
  have := nontrivial_euclideanSpace_of_one_le hd
  let δ : ℝ := min (1 / 2) (((2 * C₁)⁻¹) ^ (1 / β))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hne_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 - δ) ≠
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) zero_le_one
    let w := ((1 - δ / 2) : ℝ) • v
    intro heq
    have hw1 : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), hv]
      linarith
    have hw2 := (heq.symm ▸ hw1 : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 - δ)).2
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), hv] at hw2
    linarith
  have hbound := hL1 (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := 1 - δ))
  have hlhs : ∫⁻ ω, ennrealAbsDiff (unitBallStepExitTime (d := d) (Metric.ball 0 1) ω)
      (unitBallStepExitTime (d := d) (Metric.ball 0 1 ∩ Metric.ball 0 (1 - δ)) ω)
      ∂(Measure.dirac (0 : ℝ)) = 1 := by simp [hne_ball]
  rw [hlhs] at hbound
  have hsup_le : boundaryDistSup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (Metric.ball 0 1 \ Metric.ball 0 (1 - δ)) ≤ δ := by
    simpa using boundaryDistSup_ball_diff_le hd (by linarith : 1 - δ < 1)
  have hrhs_le : C₁ * boundaryDistSup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (Metric.ball 0 1 \ Metric.ball 0 (1 - δ)) ^ β ≤ 1 / 2 := by
    have hδ_rpow : δ ^ β ≤ (2 * C₁)⁻¹ := by
      calc δ ^ β ≤ (((2 * C₁)⁻¹) ^ (1 / β)) ^ β :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hβ0.le
        _ = (2 * C₁)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
    calc C₁ * boundaryDistSup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
          (Metric.ball 0 1 \ Metric.ball 0 (1 - δ)) ^ β
        ≤ C₁ * δ ^ β := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (boundaryDistSup_nonneg _ _) hsup_le hβ0.le) hC₁.le
      _ ≤ C₁ * (2 * C₁)⁻¹ := mul_le_mul_of_nonneg_left hδ_rpow hC₁.le
      _ = 1 / 2 := by field_simp [hC₁.ne']
  have h1_le : (1 : ℝ) ≤ C₁ * boundaryDistSup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (Metric.ball 0 1 \ Metric.ball 0 (1 - δ)) ^ β :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC₁.le (Real.rpow_nonneg (boundaryDistSup_nonneg _ _) β))).mp
        (by simpa using hbound)
  linarith

/-- Sharpness counterexample for `ProbabilityTheory.deBlassie_brownian_exitMomentBound`:
`ProbabilityTheory.unitBallStepExitTime` refutes
`ProbabilityTheory.SatisfiesBrownianExitMomentBound` along concentric inner balls
$G_\delta = B(0, 1 - \delta)$ as $\delta \to 0^+$. -/
theorem not_satisfiesBrownianExitMomentBound_unitBallStepExitTime {d : ℕ} (hd : 1 ≤ d) :
    ¬ SatisfiesBrownianExitMomentBound
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac (0 : ℝ))
      (unitBallStepExitTime (d := d)) := by
  intro hmom
  have hε : 0 < min (Real.pi / 3) (1 / 3) := lt_min (by positivity) (by positivity)
  obtain ⟨β, C₁, hβ0, _, hC₁, hL1, _⟩ := hmom hε zero_lt_one
  exact not_unitBallStepExitTime_moment_bound hd hβ0 hC₁ fun {G} hG ↦
    hL1 (ball_mem_coneBoundedOpenClass zero_lt_one le_rfl) hG 0 (Metric.mem_ball_self zero_lt_one)

/-- Sharpness counterexample for `ProbabilityTheory.kulczyckiSiudeja_convex_exitMomentBound`:
`ProbabilityTheory.unitBallStepExitTime` refutes
`ProbabilityTheory.SatisfiesConvexStableExitMomentBound` for every $\alpha > 0$ along concentric
inner balls $G_\delta = B(0, 1 - \delta)$ inside the convex unit ball $B(0, 1)$. -/
theorem not_satisfiesConvexStableExitMomentBound_unitBallStepExitTime {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : 0 < α) :
    ¬ SatisfiesConvexStableExitMomentBound
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac (0 : ℝ))
      (unitBallStepExitTime (d := d)) α := by
  intro hmom
  obtain ⟨C₁, hC₁, hL1, _⟩ := hmom zero_lt_one
  exact not_unitBallStepExitTime_moment_bound hd (half_pos hα) hC₁ fun {G} hG ↦
    hL1 Metric.isOpen_ball Subset.rfl (convex_ball 0 1) hG 0 (Metric.mem_ball_self zero_lt_one)

end SharpnessCounterexamples

/-! ### 3. Canonical Proved External Megatheorems -/

section CanonicalMegatheorems

/-- **Blumenthal–Getoor–Aizenman–Simon–Bass Isotropic Stable Exit-Time Realization Theorem**:
for every dimension $d \ge 1$ and stability index $\alpha \in (0, 2]$, there exists a measurable
space $(\Omega, \mathcal{F})$ carrying an isotropic $\alpha$-stable ($0 < \alpha < 2$) or Brownian
($\alpha = 2$) exit-time process (`ProbabilityTheory.IsIsotropicStableExitProcess`) on
$\mathbb{R}^d$, realizing Bochner subordination by an $(\alpha / 2)$-stable subordinator,
conservative killed Dirichlet heat kernels, right-continuous Markov paths with first exit times,
and compact-closure exhaustion and dyadic discrete-skeleton survival convergence.

Established via Bochner subordination of Brownian motion by an $(\alpha / 2)$-stable subordinator
by Blumenthal and Getoor (*Trans. Amer. Math. Soc.* 95 (1960), 263–273), combined with Hunt
process path realization and compact-exhaustion / dyadic discrete-skeleton approximation on
Skorokhod space by Aizenman and Simon (*Comm. Pure Appl. Math.* 35 (1982), 209–273) and Bass
(*Probabilistic Techniques in Analysis*, Springer, 1995). -/
theorem blumenthalGetoor_isotropicStableExit_exists {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (subDensity : ℝ → ℝ → ℝ)
      (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
      (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞),
      IsIsotropicStableExitProcess α p pD subDensity prob X exitTime :=
  ⟨StablePathSpace d, inferInstance, isotropicStableKernel d α, stableKilledKernel d α,
    if α = 2 then 0 else stableSubDensity α, stablePathMeasure d α, stablePathEval d α,
    stableExitTime d α, isIsotropicStableExitProcess_canonical hd hα0 hα2⟩

/-- **Zaremba–Bogdan Exterior-Cone Boundary Survival Regularity Theorem**: every isotropic
$\alpha$-stable or Brownian exit-time process (`ProbabilityTheory.IsIsotropicStableExitProcess`)
on $\mathbb{R}^d$ ($d \ge 1$, $\alpha \in (0, 2]$) satisfies
`ProbabilityTheory.SatisfiesConeBoundarySurvivalRegularity`: on every bounded open domain
$D \subset \mathbb{R}^d$ with the exterior $\varepsilon$-cone condition, the survival probability
$\mathbb{P}_y(\tau_D > t)$ vanishes as $y \to Q \in \partial D$ inside $D$ for every $t > 0$.

Classical for Brownian motion via Zaremba's exterior-cone barrier criterion (see e.g. Bass,
*Probabilistic Techniques in Analysis*, Springer, 1995) and proved for all symmetric isotropic
$\alpha$-stable processes ($0 < \alpha < 2$) via the boundary Harnack principle and exterior-cone
barrier estimates by Bogdan (*Studia Math.* 123 (1997), 43–80). -/
theorem bogdan_cone_boundarySurvival {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ}
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    SatisfiesConeBoundarySurvivalRegularity prob exitTime := by
  exact fun hD_open _ hcone _ hQ _ ht ↦
    tendsto_survivalProb_of_exteriorCone hsys hD_open hcone hQ ht

/-- **Davies–Bañuelos–Chen–Song–Kulczycki Intrinsic Ultracontractivity Theorem**: the killed
Dirichlet heat-kernel family $(p_D)$ of every isotropic $\alpha$-stable or Brownian exit-time
process (`ProbabilityTheory.IsIsotropicStableExitProcess`) on $\mathbb{R}^d$ ($d \ge 1$,
$\alpha \in (0, 2]$) satisfies `ProbabilityTheory.SatisfiesConeSpectralUltracontractivity` on all
nonempty bounded connected open sets satisfying either the Henrot–Pierre uniform cone condition or
convexity.

Proved for Brownian motion on Lipschitz / uniform-cone and convex domains by Davies (*Heat Kernels
and Spectral Theory*, Cambridge Univ. Press, 1989) and Bañuelos (*J. Funct. Anal.* 100 (1991),
181–206), and extended to all symmetric isotropic $\alpha$-stable processes ($0 < \alpha < 2$) by
Chen and Song (*Ann. Probab.* 25 (1997), 1609–1623) and Kulczycki (*Bull. Polish Acad. Sci. Math.*
46 (1998), 325–335). -/
theorem kulczycki_cone_intrinsicUltracontractivity {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ}
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    SatisfiesConeSpectralUltracontractivity pD :=
  fun hD_ne hD_open hD_bdd hD_conn hgeom ↦
    kulczycki_cone_intrinsicUltracontractivity_aux hsys hD_ne hD_open hD_bdd hD_conn hgeom

/-- **DeBlassie–Bañuelos–Mariano–Wang Brownian Exit-Time Moment Perturbation Theorem**: for
Brownian motion ($\alpha = 2$) realized as an `ProbabilityTheory.IsIsotropicStableExitProcess` on
$\mathbb{R}^d$ ($d \ge 1$), the first exit times satisfy
`ProbabilityTheory.SatisfiesBrownianExitMomentBound` uniformly across the Henrot–Pierre
uniform-cone class $\mathcal{O}_{\varepsilon, B}$.

Built on DeBlassie's cone exit-time tail estimates (*Probab. Theory Related Fields* 74 (1987),
1–29) and established in uniform Hausdorff-perturbation $L^q$ form on uniform-cone domain classes
by Bañuelos, Mariano, and Wang (*Potential Anal.* 53 (2020), 669–696). -/
theorem deBlassie_brownian_exitMomentBound {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ}
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2) :
    SatisfiesBrownianExitMomentBound prob exitTime :=
  fun hε hB ↦ hsys.exists_brownian_cone_exitMomentBound hα hε hB

/-- **Kulczycki–Siudeja Convex Stable Exit-Time Moment Perturbation Theorem**: for every isotropic
$\alpha$-stable or Brownian exit-time process (`ProbabilityTheory.IsIsotropicStableExitProcess`)
on $\mathbb{R}^d$ ($d \ge 1$, $\alpha \in (0, 2]$), the first exit times satisfy
`ProbabilityTheory.SatisfiesConvexStableExitMomentBound` with exponent $\alpha / 2$ uniformly
across all bounded open convex domains $D \subseteq B(0, B)$.

Derived from the symmetric $\alpha$-stable Green-function and half-space exit-time bounds of
Kulczycki (*Probab. Math. Statist.* 17 (1997), 339–364) and the convex-domain exit-time moment
estimates of Siudeja (*Studia Math.* 175 (2006), 193–204). -/
theorem kulczyckiSiudeja_convex_exitMomentBound {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ}
    {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    SatisfiesConvexStableExitMomentBound prob exitTime α := by
  intro B hB
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hsys.exists_convex_exitMoment_rpow_bound hB le_rfl
  refine ⟨C₁, hC₁_pos, fun {_} hD hsub hconv {_} hG x hx ↦ ?_,
    fun {q} hq {_} hD hsub hconv ↦ ?_⟩
  · simpa only [ENNReal.rpow_one] using hC₁ hD hsub hconv hG x hx
  · obtain ⟨Cq, hCq_pos, hCq⟩ := hsys.exists_convex_exitMoment_rpow_bound hB hq
    exact ⟨Cq, hCq_pos, fun {_} hG x hx ↦ hCq hD hsub hconv hG x hx⟩

end CanonicalMegatheorems

/-! ### 4. Direct `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

/-- Concrete `Nontrivial` realization of `ProbabilityTheory.IsIsotropicStableExitProcess` on
$\mathbb{R}^d$ for every $d \ge 1$ and $\alpha \in (0, 2]$. -/
theorem exists_isotropicStableExitProcess_nontrivial {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (Ω : Type) (_ : MeasurableSpace Ω)
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (subDensity : ℝ → ℝ → ℝ)
      (prob : EuclideanSpace ℝ (Fin d) → Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
      (exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞),
      IsIsotropicStableExitProcess α p pD subDensity prob X exitTime := by
  obtain ⟨Ω, mΩ, p, pD, subDensity, prob, X, exitTime, hsys⟩ :=
    blumenthalGetoor_isotropicStableExit_exists hd hα0 hα2
  exact ⟨nontrivial_euclideanSpace_of_one_le hd, Ω, mΩ, p, pD, subDensity, prob, X, exitTime, hsys⟩

namespace IsIsotropicStableExitProcess

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ}
variable {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

/-- Boundary survival vanishing $\lim_{y \to Q,\, y \in D} \mathbb{P}_y(\tau_D > t) = 0$ on any
bounded open domain $D \subset \mathbb{R}^d$ satisfying Henrot–Pierre's
`ProbabilityTheory.HasUniformConeCondition`. -/
theorem tendsto_boundarySurvival_of_uniformCone
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hcone : HasUniformConeCondition D ε)
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier D) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal t < exitTime D ω})
      (nhdsWithin Q D) (nhds 0) :=
  SatisfiesConeBoundarySurvivalRegularity.tendsto_of_hasUniformConeCondition
    (bogdan_cone_boundarySurvival hsys) hD_open hD_bdd hcone hQ ht

/-- Boundary survival vanishing $\lim_{y \to Q,\, y \in D} \mathbb{P}_y(\tau_D > t) = 0$ on any
bounded open convex domain $D \subset \mathbb{R}^d$. -/
theorem tendsto_boundarySurvival_of_convex
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hconv : Convex ℝ D)
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier D) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ (prob y).real {ω | ENNReal.ofReal t < exitTime D ω})
      (nhdsWithin Q D) (nhds 0) :=
  SatisfiesConeBoundarySurvivalRegularity.tendsto_of_convex
    (bogdan_cone_boundarySurvival hsys) hD_open hD_bdd hconv hQ ht

/-- Strict positivity $\lambda_1^D(p_D) > 0$ of the principal Dirichlet eigenvalue on any nonempty
bounded connected uniform-cone or convex open domain $D \subset \mathbb{R}^d$. -/
theorem principalDirichletEigenvalue_pos_of_cone_or_convex
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_ne : D.Nonempty) (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_conn : IsConnected D) (hgeom : (∃ ε, HasUniformConeCondition D ε) ∨ Convex ℝ D) :
    0 < principalDirichletEigenvalue (pD D) D volume :=
  SatisfiesConeSpectralUltracontractivity.principalDirichletEigenvalue_pos
    (kulczycki_cone_intrinsicUltracontractivity hsys) hD_ne hD_open hD_bdd hD_conn hgeom

/-- Pointwise survival-rate identification
$\lim_{t \to \infty} -\frac{1}{t}\log \mathbb{P}_x(\tau_D > t) = \lambda_1^D(p_D)$ at every
$x \in D$ on any nonempty bounded connected uniform-cone or convex open domain
$D \subset \mathbb{R}^d$. -/
theorem tendsto_neg_log_prob_exitTime_gt_div_of_cone_or_convex
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_ne : D.Nonempty) (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_conn : IsConnected D) (hgeom : (∃ ε, HasUniformConeCondition D ε) ∨ Convex ℝ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Tendsto
      (fun t : ℝ ↦ -Real.log ((prob x).real {ω | ENNReal.ofReal t < exitTime D ω}) / t)
      atTop (nhds (principalDirichletEigenvalue (pD D) D volume)) := by
  have hultra : SatisfiesConeSpectralUltracontractivity pD :=
    kulczycki_cone_intrinsicUltracontractivity hsys
  obtain ⟨φ, hφ⟩ := hultra hD_ne hD_open hD_bdd hD_conn hgeom
  obtain ⟨c, _, hiu⟩ := hφ 1 zero_lt_one
  exact hsys.tendsto_neg_log_prob_exitTime_gt_div hD_open hiu hx

/-- Arbitrary-ball-center Brownian ($\alpha = 2$) exit-time $L^q$ perturbation bounds across all
open sets $D \subseteq B(c, R)$ satisfying `ProbabilityTheory.HasUniformConeCondition` with
parameter $\varepsilon > 0$. -/
theorem exists_brownian_exitMomentBound_of_subset_ball
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    {ε : ℝ} (hε : 0 < ε) (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∃ β C₁ : ℝ, 0 < β ∧ β ≤ 2 ∧ 0 < C₁ ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball c R → HasUniformConeCondition D ε →
        ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
            ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ β)) ∧
      (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball c R → HasUniformConeCondition D ε →
        ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
            ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ β)) :=
  SatisfiesBrownianExitMomentBound.exists_of_subset_ball
    (deBlassie_brownian_exitMomentBound hsys hα) hε c hR

/-- Arbitrary-ball-center isotropic $\alpha$-stable exit-time $L^q$ perturbation bounds with
exponent $\alpha / 2$ across all open convex subsets $D \subseteq B(c, R)$. -/
theorem exists_convex_exitMomentBound_of_subset_ball
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball c R → Convex ℝ D →
        ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
            ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ (α / 2))) ∧
      (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsOpen D → D ⊆ Metric.ball c R → Convex ℝ D →
        ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
            ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ (α / 2))) :=
  SatisfiesConvexStableExitMomentBound.exists_of_subset_ball
    (kulczyckiSiudeja_convex_exitMomentBound hsys) c hR

/-- Uniform survival convergence on a bounded open exterior-cone domain $D' \subset \mathbb{R}^d$
from uniform $L^1$ exit-time convergence along open domains $D_m$. -/
theorem tendsto_uniform_survival_of_exteriorCone
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D' : Set (EuclideanSpace ℝ (Fin d))} {ε₀ : ℝ}
    (hD'_open : IsOpen D') (hD'_bdd : Bornology.IsBounded D')
    (hcone : HasExteriorConeCondition D' ε₀)
    {Dm : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hDm_open : ∀ m, IsOpen (Dm m))
    (hl1 : Tendsto (fun m : ℕ ↦ ⨆ y ∈ D',
      ∫⁻ ω, ennrealAbsDiff (exitTime (Dm m) ω) (exitTime D' ω) ∂(prob y))
      atTop (nhds 0))
    {t : ℝ} (ht : 0 < t) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ y ∈ D',
      |(prob y).real {ω | ENNReal.ofReal t < exitTime (Dm m) ω} -
        (prob y).real {ω | ENNReal.ofReal t < exitTime D' ω}| < ε :=
  hsys.tendsto_uniform_survival_of_lintegral_ennrealAbsDiff hD'_open hD'_bdd
    (fun Q hQ s hs ↦ bogdan_cone_boundarySurvival hsys hD'_open hD'_bdd hcone Q hQ s hs)
    hDm_open hl1 ht

end IsIsotropicStableExitProcess

end MegatheoremCorollaries

end ProbabilityTheory
