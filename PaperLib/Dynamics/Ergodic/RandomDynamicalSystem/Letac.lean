module

public import PaperLib.Dynamics.Ergodic.RandomDynamicalSystem.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.Compact

/-!
# Backward Composition, Coding Map, and Letac's Principle for Random Dynamical Systems

This module develops backward compositions, the coding map $\pi_p$, and Letac's principle for
uniformly contracting i.i.d. random dynamical systems on nonempty compact metric Borel spaces:

1. **Backward composition and coding map**: `Dynamics.rdsBackwardComp`, `Dynamics.rdsCodingMap`,
   uniform Cauchy convergence (`Dynamics.IsUniformContractionRDS.tendsto_rdsBackwardComp`),
   base-point independence (`Dynamics.IsUniformContractionRDS.rdsCodingMap_eq_of_point`),
   measurability (`Dynamics.IsUniformContractionRDS.measurable_rdsCodingMap`), and the
   functional equation (`Dynamics.IsUniformContractionRDS.rdsCodingMap_eq_step`).
2. **Letac's principle**: stationarity of the pushforward measure $P.\mathrm{map}(\pi_p)$
   (`Dynamics.invariant_map_rdsCodingMap`), uniqueness of stationary probability measures
   (`Dynamics.stationary_eq_map_rdsCodingMap`), and packaged existence-and-uniqueness
   (`Dynamics.existsUnique_stationary_of_isUniformContractionRDS`).

## Main declarations

- `Dynamics.rdsBackwardComp`, `Dynamics.rdsBackwardComp_zero`, `Dynamics.rdsBackwardComp_succ`,
  `Dynamics.rdsBackwardComp_succ_right`, `Dynamics.measurable_rdsBackwardComp`: $n$-step backward
  compositions and their recursion and measurability.
- `Dynamics.rdsCodingMap`, `Dynamics.rdsCodingMap_def`,
  `Dynamics.IsUniformContractionRDS.tendsto_rdsBackwardComp`,
  `Dynamics.IsUniformContractionRDS.rdsCodingMap_eq_of_point`,
  `Dynamics.IsUniformContractionRDS.measurable_rdsCodingMap`,
  `Dynamics.IsUniformContractionRDS.rdsCodingMap_eq_step`: coding map and its analytic properties.
- `Dynamics.invariant_map_rdsCodingMap`, `Dynamics.stationary_eq_map_rdsCodingMap`,
  `Dynamics.existsUnique_stationary_of_isUniformContractionRDS`: Letac's principle.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Dynamics

/-! ### 1. Backward Composition, Coding Map, and Letac's Principle -/

section BackwardCompBasic

variable {Ω M : Type*}

/-- The $n$-step backward composition
$\psi_n(\omega, p) = \varphi(1, \omega, \cdot) \circ \varphi(1, \theta \omega, \cdot) \circ
\cdots \circ \varphi(1, \theta^{n-1} \omega, p)$ associated with $\theta$ and $\varphi$. -/
def rdsBackwardComp (θ : Ω → Ω) (φ : ℕ → Ω → M → M) : ℕ → Ω → M → M
  | 0, _, p => p
  | n + 1, ω, p => φ 1 ω (rdsBackwardComp θ φ n (θ ω) p)

/-- Base case of `Dynamics.rdsBackwardComp`. -/
@[simp, grind =]
lemma rdsBackwardComp_zero (θ : Ω → Ω) (φ : ℕ → Ω → M → M) (ω : Ω) (p : M) :
    rdsBackwardComp θ φ 0 ω p = p :=
  rfl

/-- Recursive step of `Dynamics.rdsBackwardComp`. -/
@[simp, grind =]
lemma rdsBackwardComp_succ (θ : Ω → Ω) (φ : ℕ → Ω → M → M) (n : ℕ) (ω : Ω) (p : M) :
    rdsBackwardComp θ φ (n + 1) ω p = φ 1 ω (rdsBackwardComp θ φ n (θ ω) p) :=
  rfl

/-- Right-insertion identity for backward compositions:
$\psi_{n+1}(\omega, p) = \psi_n(\omega, \varphi(1, \theta^n \omega, p))$. -/
lemma rdsBackwardComp_succ_right (θ : Ω → Ω) (φ : ℕ → Ω → M → M) (n : ℕ) (ω : Ω) (p : M) :
    rdsBackwardComp θ φ (n + 1) ω p = rdsBackwardComp θ φ n ω (φ 1 (θ^[n] ω) p) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [rdsBackwardComp_succ, ih (θ ω), rdsBackwardComp_succ, Function.iterate_succ_apply]

/-- Measurability of $\omega \mapsto \psi_n(\omega, p)$ for every $n \in \mathbb{N}$ and
$p \in M$. -/
lemma measurable_rdsBackwardComp [MeasurableSpace Ω] [MeasurableSpace M]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (hθ : Measurable θ) (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2) (n : ℕ) (p : M) :
    Measurable fun ω ↦ rdsBackwardComp θ φ n ω p := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact hmeas.comp (measurable_id.prodMk (ih.comp hθ))

/-- The coding map $\pi_p(\omega) = \lim_{n \to \infty} \psi_n(\omega, p)$ of a random dynamical
system. For a uniform contraction RDS on a nonempty compact metric space, the limit exists for
every $\omega \in \Omega$ and is independent of $p \in M$. -/
noncomputable def rdsCodingMap [TopologicalSpace M] [Nonempty M]
    (θ : Ω → Ω) (φ : ℕ → Ω → M → M) (p : M) (ω : Ω) : M :=
  limUnder atTop (fun n ↦ rdsBackwardComp θ φ n ω p)

/-- Explicit equational unfolding of `Dynamics.rdsCodingMap`. -/
lemma rdsCodingMap_def [TopologicalSpace M] [Nonempty M]
    (θ : Ω → Ω) (φ : ℕ → Ω → M → M) (p : M) (ω : Ω) :
    rdsCodingMap θ φ p ω = limUnder atTop (fun n ↦ rdsBackwardComp θ φ n ω p) :=
  rfl

end BackwardCompBasic

section LetacPrinciple

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] [Nonempty M] [BorelSpace M] in
/-- Contraction bound for $n$-step backward compositions under a uniform contraction RDS. -/
lemma IsUniformContractionRDS.dist_rdsBackwardComp_le {P : Measure Ω} {θ : Ω → Ω}
    {φ : ℕ → Ω → M → M} {r : ℝ} (h : IsUniformContractionRDS P θ φ r)
    (n : ℕ) (ω : Ω) (p q : M) :
    dist (rdsBackwardComp θ φ n ω p) (rdsBackwardComp θ φ n ω q) ≤ r ^ n * dist p q := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    simp only [rdsBackwardComp_succ, pow_succ', mul_assoc]
    exact (h.dist_one_le ω _ _).trans (mul_le_mul_of_nonneg_left (ih (θ ω)) h.rate_nonneg)

omit [Nonempty M] [BorelSpace M] in
/-- Uniform Cauchy bound for the backward composition sequence under a uniform contraction RDS. -/
lemma IsUniformContractionRDS.dist_rdsBackwardComp_add_le {P : Measure Ω} {θ : Ω → Ω}
    {φ : ℕ → Ω → M → M} {r : ℝ} (h : IsUniformContractionRDS P θ φ r)
    (n k : ℕ) (ω : Ω) (p : M) :
    dist (rdsBackwardComp θ φ n ω p) (rdsBackwardComp θ φ (n + k) ω p) ≤
      r ^ n * Metric.diam (Set.univ : Set M) := by
  have hcomp : ∀ j m (ω' : Ω) (q : M),
      rdsBackwardComp θ φ (j + m) ω' q =
        rdsBackwardComp θ φ j ω' (rdsBackwardComp θ φ m (θ^[j] ω') q) := by
    intro j
    induction j with
    | zero => intro m ω' q; simp
    | succ j ih =>
      intro m ω' q
      rw [Nat.succ_add, rdsBackwardComp_succ, rdsBackwardComp_succ, ih m (θ ω') q,
        Function.iterate_succ_apply]
  rw [hcomp n k ω p]
  refine (h.dist_rdsBackwardComp_le n ω p _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
    (pow_nonneg h.rate_nonneg n)

omit [BorelSpace M] in
/-- Pointwise convergence of the backward composition sequence $\psi_n(\omega, p)$ to the coding
map $\pi_p(\omega)$ for every $\omega \in \Omega$ and $p \in M$. -/
theorem IsUniformContractionRDS.tendsto_rdsBackwardComp {P : Measure Ω} {θ : Ω → Ω}
    {φ : ℕ → Ω → M → M} {r : ℝ} (h : IsUniformContractionRDS P θ φ r) (p : M) (ω : Ω) :
    Tendsto (fun n ↦ rdsBackwardComp θ φ n ω p) atTop (𝓝 (rdsCodingMap θ φ p ω)) := by
  have hcauchy : CauchySeq (fun n ↦ rdsBackwardComp θ φ n ω p) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let D : ℝ := Metric.diam (Set.univ : Set M)
    have hD : 0 ≤ D := Metric.diam_nonneg
    have hlim : Tendsto (fun n ↦ r ^ n * D) atTop (𝓝 (0 * D)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_nonneg h.rate_lt_one).mul_const D
    rw [zero_mul] at hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      calc dist (rdsBackwardComp θ φ m ω p) (rdsBackwardComp θ φ (m + k) ω p)
          ≤ r ^ m * D := h.dist_rdsBackwardComp_add_le m k ω p
        _ = |r ^ m * D - 0| := by
            rw [sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg h.rate_nonneg m) hD)]
        _ < ε := hN m hm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [dist_comm]
      calc dist (rdsBackwardComp θ φ n ω p) (rdsBackwardComp θ φ (n + k) ω p)
          ≤ r ^ n * D := h.dist_rdsBackwardComp_add_le n k ω p
        _ = |r ^ n * D - 0| := by
            rw [sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg h.rate_nonneg n) hD)]
        _ < ε := hN n hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [rdsCodingMap_def, hx.limUnder_eq]
  exact hx

omit [BorelSpace M] in
/-- Independence of `Dynamics.rdsCodingMap` from the base point $p \in M$ under a uniform
contraction RDS. -/
theorem IsUniformContractionRDS.rdsCodingMap_eq_of_point {P : Measure Ω} {θ : Ω → Ω}
    {φ : ℕ → Ω → M → M} {r : ℝ} (h : IsUniformContractionRDS P θ φ r) (p q : M) (ω : Ω) :
    rdsCodingMap θ φ p ω = rdsCodingMap θ φ q ω := by
  have h1 := h.tendsto_rdsBackwardComp p ω
  have h2 := h.tendsto_rdsBackwardComp q ω
  have hdist : Tendsto (fun n ↦ dist (rdsBackwardComp θ φ n ω p) (rdsBackwardComp θ φ n ω q))
      atTop (𝓝 (dist (rdsCodingMap θ φ p ω) (rdsCodingMap θ φ q ω))) :=
    h1.dist h2
  have hzero : Tendsto (fun n ↦ dist (rdsBackwardComp θ φ n ω p) (rdsBackwardComp θ φ n ω q))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ h.dist_rdsBackwardComp_le n ω p q) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_nonneg h.rate_lt_one).mul_const
      (dist p q)
  exact dist_eq_zero.mp (tendsto_nhds_unique hdist hzero)

/-- Measurability of the coding map $\omega \mapsto \pi_p(\omega)$ under a uniform contraction
RDS. -/
theorem IsUniformContractionRDS.measurable_rdsCodingMap {P : Measure Ω} {θ : Ω → Ω}
    {φ : ℕ → Ω → M → M} {r : ℝ} (h : IsUniformContractionRDS P θ φ r) (p : M) :
    Measurable (rdsCodingMap θ φ p) :=
  measurable_of_tendsto_metrizable
    (fun n ↦ measurable_rdsBackwardComp h.isIIDContinuousRDS.measurePreserving.measurable
      (h.isIIDContinuousRDS.isRandomCocycle.measurable 1) n p)
    (tendsto_pi_nhds.mpr fun ω ↦ h.tendsto_rdsBackwardComp p ω)

omit [BorelSpace M] in
/-- Functional equation for the coding map:
$\pi_p(\omega) = \varphi(1, \omega, \pi_p(\theta \omega))$ for all $\omega \in \Omega$. -/
theorem IsUniformContractionRDS.rdsCodingMap_eq_step {P : Measure Ω} {θ : Ω → Ω}
    {φ : ℕ → Ω → M → M} {r : ℝ} (h : IsUniformContractionRDS P θ φ r) (p : M) (ω : Ω) :
    rdsCodingMap θ φ p ω = φ 1 ω (rdsCodingMap θ φ p (θ ω)) := by
  have h1 : Tendsto (fun n ↦ rdsBackwardComp θ φ (n + 1) ω p) atTop
      (𝓝 (rdsCodingMap θ φ p ω)) :=
    (h.tendsto_rdsBackwardComp p ω).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ φ 1 ω (rdsBackwardComp θ φ n (θ ω) p)) atTop
      (𝓝 (φ 1 ω (rdsCodingMap θ φ p (θ ω)))) :=
    ((h.isIIDContinuousRDS.continuous_one ω).tendsto _).comp
      (h.tendsto_rdsBackwardComp p (θ ω))
  exact tendsto_nhds_unique h1 h2

/-- Helper: under an i.i.d. uniform contraction RDS, the time-0 step map
$\omega \mapsto \varphi(1, \omega, \cdot)$ is independent of the shifted coding map
$\omega \mapsto \pi_p(\theta \omega)$. -/
private lemma indepFun_stepMap_zero_rdsCodingMap_shift {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} {r : ℝ} (h : IsUniformContractionRDS P θ φ r) (p : M) :
    IndepFun (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)
      (fun ω ↦ rdsCodingMap θ φ p (θ ω)) P := by
  have hm_step : ∀ k : ℕ, Measurable (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one k) :=
    fun k ↦ measurable_rdsStepMap h.isIIDContinuousRDS.measurePreserving.measurable
      (h.isIIDContinuousRDS.isRandomCocycle.measurable 1)
      h.isIIDContinuousRDS.continuous_one k
  -- Backward composition at offset `j + 1` as a measurable function of `(Set.Ici 1 → C(M, M))`.
  let backEval : ℕ → ℕ → (Set.Ici (1 : ℕ) → C(M, M)) → M := fun n ↦
    Nat.recOn n (fun _ _ ↦ p) fun k rec j f ↦
      f ⟨j + 1, Set.mem_Ici.mpr (Nat.succ_le_succ (Nat.zero_le j))⟩ (rec (j + 1) f)
  have hback_eq : ∀ n j (ω : Ω),
      backEval n j (fun i : Set.Ici (1 : ℕ) ↦
        rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one i.1 ω) =
        rdsBackwardComp θ φ n (θ^[j + 1] ω) p := by
    intro n
    induction n with
    | zero => intro j ω; rfl
    | succ k ih =>
      intro j ω
      change rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one (j + 1) ω
        (backEval k (j + 1) (fun i : Set.Ici (1 : ℕ) ↦
          rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one i.1 ω)) =
        φ 1 (θ^[j + 1] ω) (rdsBackwardComp θ φ k (θ (θ^[j + 1] ω)) p)
      rw [ih (j + 1) ω, rdsStepMap_apply]
      simp only [Function.iterate_succ_apply']
  have hback_meas : ∀ n j, Measurable (backEval n j) := by
    intro n
    induction n with
    | zero => intro j; exact measurable_const
    | succ k ih =>
      intro j
      have hev : Measurable fun f : Set.Ici (1 : ℕ) → C(M, M) ↦
          (f ⟨j + 1, Set.mem_Ici.mpr (Nat.succ_le_succ (Nat.zero_le j))⟩, backEval k (j + 1) f) :=
        (measurable_pi_apply _).prodMk (ih (j + 1))
      exact continuous_eval.measurable.comp hev
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici (1 : ℕ)) := by
    rw [Set.disjoint_singleton_left]
    simp
  have hind_set : IndepFun
      (fun ω (i : ({0} : Set ℕ)) ↦ rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one i.1 ω)
      (fun ω (i : Set.Ici (1 : ℕ)) ↦ rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one i.1 ω) P :=
    h.isIIDContinuousRDS.iIndepFun_stepMap.indepFun_set {0} (Set.Ici 1) hdisj hm_step
  have hind_n : ∀ n : ℕ, IndepFun (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)
      (fun ω ↦ rdsBackwardComp θ φ n (θ ω) p) P := by
    intro n
    have hcomp1 : rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0 =
        (fun g : ({0} : Set ℕ) → C(M, M) ↦ g ⟨0, Set.mem_singleton 0⟩) ∘
          fun ω (i : ({0} : Set ℕ)) ↦
            rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one i.1 ω := rfl
    have hcomp2 : (fun ω ↦ rdsBackwardComp θ φ n (θ ω) p) =
        backEval n 0 ∘
          fun ω (i : Set.Ici (1 : ℕ)) ↦
            rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one i.1 ω := by
      ext ω
      simpa using (hback_eq n 0 ω).symm
    rw [hcomp1, hcomp2]
    exact hind_set.comp (measurable_pi_apply _) (hback_meas n 0)
  have hm_lim : Measurable fun ω ↦ rdsCodingMap θ φ p (θ ω) :=
    (h.measurable_rdsCodingMap p).comp h.isIIDContinuousRDS.measurePreserving.measurable
  rw [indepFun_iff_map_prod_eq_prod_map_map (hm_step 0).aemeasurable hm_lim.aemeasurable]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  have hm_back : ∀ n, Measurable fun ω ↦ rdsBackwardComp θ φ n (θ ω) p := fun n ↦
    (measurable_rdsBackwardComp h.isIIDContinuousRDS.measurePreserving.measurable
      (h.isIIDContinuousRDS.isRandomCocycle.measurable 1) n p).comp
      h.isIIDContinuousRDS.measurePreserving.measurable
  have h_lhs_tend : Tendsto
      (fun n ↦ ∫ z, g z ∂(P.map fun ω ↦ (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0 ω,
        rdsBackwardComp θ φ n (θ ω) p)))
      atTop
      (𝓝 (∫ z, g z ∂(P.map fun ω ↦ (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0 ω,
        rdsCodingMap θ φ p (θ ω))))) := by
    have heq_n : ∀ n, ∫ z, g z ∂(P.map fun ω ↦
        (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0 ω, rdsBackwardComp θ φ n (θ ω) p)) =
        ∫ ω, g (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0 ω,
          rdsBackwardComp θ φ n (θ ω) p) ∂P := fun n ↦
      integral_map ((hm_step 0).prodMk (hm_back n)).aemeasurable g.continuous.aestronglyMeasurable
    have heq_lim : ∫ z, g z ∂(P.map fun ω ↦
        (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0 ω, rdsCodingMap θ φ p (θ ω))) =
        ∫ ω, g (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0 ω,
          rdsCodingMap θ φ p (θ ω)) ∂P :=
      integral_map ((hm_step 0).prodMk hm_lim).aemeasurable g.continuous.aestronglyMeasurable
    simp_rw [heq_n, heq_lim]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (g.continuous.measurable.comp ((hm_step 0).prodMk (hm_back n))).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _
    · exact Filter.Eventually.of_forall fun ω ↦
        (g.continuous.tendsto _).comp
          (tendsto_const_nhds.prodMk_nhds (h.tendsto_rdsBackwardComp p (θ ω)))
  have h_rhs_tend : Tendsto
      (fun n ↦ ∫ z, g z ∂((P.map (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)).prod
        (P.map fun ω ↦ rdsBackwardComp θ φ n (θ ω) p)))
      atTop
      (𝓝 (∫ z, g z ∂((P.map (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)).prod
        (P.map fun ω ↦ rdsCodingMap θ φ p (θ ω))))) := by
    have hrhs_n : ∀ n, ∫ z, g z ∂((P.map
        (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)).prod
        (P.map fun ω ↦ rdsBackwardComp θ φ n (θ ω) p)) =
        ∫ f, ∫ ω, g (f, rdsBackwardComp θ φ n (θ ω) p) ∂P ∂(P.map
          (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)) := by
      intro n
      rw [integral_prod _ (g.integrable _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun f ↦ ?_)
      exact integral_map (hm_back n).aemeasurable
        (g.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hrhs_lim : ∫ z, g z ∂((P.map (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)).prod
        (P.map fun ω ↦ rdsCodingMap θ φ p (θ ω))) =
        ∫ f, ∫ ω, g (f, rdsCodingMap θ φ p (θ ω)) ∂P ∂(P.map
          (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)) := by
      rw [integral_prod _ (g.integrable _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun f ↦ ?_)
      exact integral_map hm_lim.aemeasurable
        (g.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    simp_rw [hrhs_n, hrhs_lim]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hmeas_n : Measurable fun q : C(M, M) × Ω ↦
          g (q.1, rdsBackwardComp θ φ n (θ q.2) p) :=
        g.continuous.measurable.comp (measurable_fst.prodMk ((hm_back n).comp measurable_snd))
      exact hmeas_n.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun f ↦ ?_
      calc ‖∫ ω, g (f, rdsBackwardComp θ φ n (θ ω) p) ∂P‖
          ≤ ∫ ω, ‖g (f, rdsBackwardComp θ φ n (θ ω) p)‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖g‖ ∂P := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
        _ = ‖g‖ := by simp
    · refine Filter.Eventually.of_forall fun f ↦ ?_
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) ?_ (integrable_const _) ?_ ?_
      · intro n
        exact ((g.continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (hm_back n)).aestronglyMeasurable
      · intro n
        exact Filter.Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _
      · exact Filter.Eventually.of_forall fun ω ↦
          ((g.continuous.comp (continuous_const.prodMk continuous_id)).tendsto _).comp
            (h.tendsto_rdsBackwardComp p (θ ω))
  have heq_seq : ∀ n,
      ∫ z, g z ∂(P.map fun ω ↦ (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0 ω,
        rdsBackwardComp θ φ n (θ ω) p)) =
      ∫ z, g z ∂((P.map (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)).prod
        (P.map fun ω ↦ rdsBackwardComp θ φ n (θ ω) p)) := by
    intro n
    rw [(hind_n n).map_prod_eq_prod_map_map (hm_step 0).aemeasurable (hm_back n).aemeasurable]
  simp_rw [heq_seq] at h_lhs_tend
  exact tendsto_nhds_unique h_lhs_tend h_rhs_tend

/-- **Letac's Principle (existence)**: for any uniform contraction RDS on a nonempty compact
metric Borel space, the pushforward $m_0 = (\pi_p)_* P$ of $P$ by the coding map is a stationary
probability measure for `rdsTransitionKernel`. -/
theorem invariant_map_rdsCodingMap {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} {r : ℝ}
    (h : IsUniformContractionRDS P θ φ r) (p : M) :
    (rdsTransitionKernel P φ (h.isIIDContinuousRDS.isRandomCocycle.measurable 1)).Invariant
      (P.map (rdsCodingMap θ φ p)) := by
  have hm_pi : Measurable (rdsCodingMap θ φ p) := h.measurable_rdsCodingMap p
  change (rdsTransitionKernel P φ (h.isIIDContinuousRDS.isRandomCocycle.measurable 1)) ∘ₘ
      (P.map (rdsCodingMap θ φ p)) = P.map (rdsCodingMap θ φ p)
  rw [comp_rdsTransitionKernel_eq_map_prod]
  have hm0 : Measurable (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0) :=
    measurable_rdsStepMap h.isIIDContinuousRDS.measurePreserving.measurable
      (h.isIIDContinuousRDS.isRandomCocycle.measurable 1)
      h.isIIDContinuousRDS.continuous_one 0
  have hm_shift : Measurable fun ω ↦ rdsCodingMap θ φ p (θ ω) :=
    hm_pi.comp h.isIIDContinuousRDS.measurePreserving.measurable
  have hshift_law : P.map (fun ω ↦ rdsCodingMap θ φ p (θ ω)) = P.map (rdsCodingMap θ φ p) := by
    have : (fun ω ↦ rdsCodingMap θ φ p (θ ω)) = rdsCodingMap θ φ p ∘ θ := rfl
    rw [this, ← Measure.map_map hm_pi h.isIIDContinuousRDS.measurePreserving.measurable,
      h.isIIDContinuousRDS.measurePreserving.map_eq]
  have hprod_eq : (P.prod (P.map (rdsCodingMap θ φ p))).map (fun q : Ω × M ↦ φ 1 q.1 q.2) =
      ((P.map (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)).prod
        (P.map (fun ω ↦ rdsCodingMap θ φ p (θ ω)))).map (fun q : C(M, M) × M ↦ q.1 q.2) := by
    rw [hshift_law]
    have hmp : (P.map (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0)).prod
        (P.map (rdsCodingMap θ φ p)) =
        (P.prod (P.map (rdsCodingMap θ φ p))).map
          (Prod.map (rdsStepMap θ φ h.isIIDContinuousRDS.continuous_one 0) id) := by
      simpa [Measure.map_id] using
        Measure.map_prod_map P (P.map (rdsCodingMap θ φ p)) hm0 measurable_id
    rw [hmp, Measure.map_map continuous_eval.measurable (hm0.prodMap measurable_id)]
    rfl
  have hpair_eq := (indepFun_stepMap_zero_rdsCodingMap_shift h p).map_prod_eq_prod_map_map
    hm0.aemeasurable hm_shift.aemeasurable
  rw [hprod_eq, ← hpair_eq, Measure.map_map continuous_eval.measurable (hm0.prodMk hm_shift)]
  congr 1
  ext ω
  exact (h.rdsCodingMap_eq_step p ω).symm

/-- **Letac's Principle (uniqueness)**: for any uniform contraction RDS on a nonempty compact
metric Borel space, any stationary probability measure $m$ for `rdsTransitionKernel` coincides
with $P.\mathrm{map}(\pi_p)$. -/
theorem stationary_eq_map_rdsCodingMap {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} {r : ℝ}
    (h : IsUniformContractionRDS P θ φ r) (p : M)
    {m : Measure M} [IsProbabilityMeasure m]
    (hinv : (rdsTransitionKernel P φ
      (h.isIIDContinuousRDS.isRandomCocycle.measurable 1)).Invariant m) :
    m = P.map (rdsCodingMap θ φ p) := by
  have hinv₀ : (rdsTransitionKernel P φ
      (h.isIIDContinuousRDS.isRandomCocycle.measurable 1)).Invariant
      (P.map (rdsCodingMap θ φ p)) := invariant_map_rdsCodingMap h p
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  have h_eq_t : ∀ t : ℕ,
      ∫ x, g x ∂m - ∫ x, g x ∂(P.map (rdsCodingMap θ φ p)) =
        ∫ q : Ω × M × M, (g (φ t q.1 q.2.1) - g (φ t q.1 q.2.2))
          ∂(P.prod (m.prod (P.map (rdsCodingMap θ φ p)))) := by
    intro t
    have hm_t : ∫ x, g x ∂m = ∫ q : Ω × M, g (φ t q.1 q.2) ∂(P.prod m) := by
      have hmap := map_rds_eq_of_invariant h.isIIDContinuousRDS hinv t
      calc ∫ x, g x ∂m
          = ∫ x, g x ∂((P.prod m).map fun p : Ω × M ↦ φ t p.1 p.2) := by rw [hmap]
        _ = ∫ q : Ω × M, g (φ t q.1 q.2) ∂(P.prod m) :=
            integral_map (h.isIIDContinuousRDS.isRandomCocycle.measurable t).aemeasurable
              g.continuous.aestronglyMeasurable
    have hm0_t : ∫ x, g x ∂(P.map (rdsCodingMap θ φ p)) =
        ∫ q : Ω × M, g (φ t q.1 q.2) ∂(P.prod (P.map (rdsCodingMap θ φ p))) := by
      have hmap := map_rds_eq_of_invariant h.isIIDContinuousRDS hinv₀ t
      calc ∫ x, g x ∂(P.map (rdsCodingMap θ φ p))
          = ∫ x, g x ∂((P.prod (P.map (rdsCodingMap θ φ p))).map fun q : Ω × M ↦ φ t q.1 q.2) := by
              rw [hmap]
        _ = ∫ q : Ω × M, g (φ t q.1 q.2) ∂(P.prod (P.map (rdsCodingMap θ φ p))) :=
            integral_map (h.isIIDContinuousRDS.isRandomCocycle.measurable t).aemeasurable
              g.continuous.aestronglyMeasurable
    have hint1 : Integrable (fun q : Ω × M × M ↦ g (φ t q.1 q.2.1))
        (P.prod (m.prod (P.map (rdsCodingMap θ φ p)))) := by
      refine Integrable.of_bound ?_ ‖g‖ (Filter.Eventually.of_forall fun q ↦ g.norm_coe_le_norm _)
      exact (g.continuous.measurable.comp ((h.isIIDContinuousRDS.isRandomCocycle.measurable t).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).aestronglyMeasurable
    have hint2 : Integrable (fun q : Ω × M × M ↦ g (φ t q.1 q.2.2))
        (P.prod (m.prod (P.map (rdsCodingMap θ φ p)))) := by
      refine Integrable.of_bound ?_ ‖g‖ (Filter.Eventually.of_forall fun q ↦ g.norm_coe_le_norm _)
      exact (g.continuous.measurable.comp ((h.isIIDContinuousRDS.isRandomCocycle.measurable t).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
    rw [integral_sub hint1 hint2, hm_t, hm0_t]
    congr 1
    · rw [integral_prod _ hint1, integral_prod _]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hinner : Integrable (fun xy : M × M ↦ g (φ t ω xy.1))
            (m.prod (P.map (rdsCodingMap θ φ p))) := by
          refine Integrable.of_bound ?_ ‖g‖
            (Filter.Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
          exact (g.continuous.comp
            ((h.isIIDContinuousRDS.continuous t ω).comp continuous_fst)).aestronglyMeasurable
        change ∫ y, g (φ t ω y) ∂m =
          ∫ xy : M × M, g (φ t ω xy.1) ∂(m.prod (P.map (rdsCodingMap θ φ p)))
        rw [integral_prod _ hinner]
        simp
      · refine Integrable.of_bound ?_ ‖g‖ (Filter.Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
        exact (g.continuous.measurable.comp
          (h.isIIDContinuousRDS.isRandomCocycle.measurable t)).aestronglyMeasurable
    · rw [integral_prod _ hint2, integral_prod _]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hinner : Integrable (fun xy : M × M ↦ g (φ t ω xy.2))
            (m.prod (P.map (rdsCodingMap θ φ p))) := by
          refine Integrable.of_bound ?_ ‖g‖
            (Filter.Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
          exact (g.continuous.comp
            ((h.isIIDContinuousRDS.continuous t ω).comp continuous_snd)).aestronglyMeasurable
        change ∫ y, g (φ t ω y) ∂(P.map (rdsCodingMap θ φ p)) =
          ∫ xy : M × M, g (φ t ω xy.2) ∂(m.prod (P.map (rdsCodingMap θ φ p)))
        rw [integral_prod_symm _ hinner]
        simp
      · refine Integrable.of_bound ?_ ‖g‖ (Filter.Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
        exact (g.continuous.measurable.comp
          (h.isIIDContinuousRDS.isRandomCocycle.measurable t)).aestronglyMeasurable
  refine sub_eq_zero.mp ?_
  by_contra hne
  have hpos : 0 < |∫ x, g x ∂m - ∫ x, g x ∂(P.map (rdsCodingMap θ φ p))| := abs_pos.mpr hne
  set ε := |∫ x, g x ∂m - ∫ x, g x ∂(P.map (rdsCodingMap θ φ p))| / 2 with hε_def
  have hε : 0 < ε := half_pos hpos
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  let D : ℝ := Metric.diam (Set.univ : Set M)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hlim : Tendsto (fun t ↦ r ^ t * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_nonneg h.rate_lt_one).mul_const D
  obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  have hrt : r ^ t * D < δ := by
    have h1 := ht t le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg h.rate_nonneg t) hD)] at h1
  have hbound : |∫ x, g x ∂m - ∫ x, g x ∂(P.map (rdsCodingMap θ φ p))| ≤ ε := by
    rw [h_eq_t t, ← Real.norm_eq_abs]
    calc ‖∫ q : Ω × M × M, (g (φ t q.1 q.2.1) - g (φ t q.1 q.2.2))
            ∂(P.prod (m.prod (P.map (rdsCodingMap θ φ p))))‖
        ≤ ∫ q : Ω × M × M, ‖g (φ t q.1 q.2.1) - g (φ t q.1 q.2.2)‖
            ∂(P.prod (m.prod (P.map (rdsCodingMap θ φ p)))) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω × M × M, ε ∂(P.prod (m.prod (P.map (rdsCodingMap θ φ p)))) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun q ↦ ?_)
          have hdist : dist (φ t q.1 q.2.1) (φ t q.1 q.2.2) < δ :=
            calc dist (φ t q.1 q.2.1) (φ t q.1 q.2.2)
                ≤ r ^ t * dist q.2.1 q.2.2 := h.dist_le t q.1 q.2.1 q.2.2
              _ ≤ r ^ t * D := mul_le_mul_of_nonneg_left
                  (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _)
                    (Set.mem_univ _)) (pow_nonneg h.rate_nonneg t)
              _ < δ := hrt
          exact (hδg hdist).le
      _ = ε := by simp
  linarith

/-- **Letac's Principle (existence and uniqueness)**: for any uniform contraction RDS on a nonempty
compact metric Borel space, there exists a unique stationary probability measure for
`rdsTransitionKernel`, and it equals $P.\mathrm{map}(\pi_p)$. -/
theorem existsUnique_stationary_of_isUniformContractionRDS {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} {r : ℝ}
    (h : IsUniformContractionRDS P θ φ r) (p : M) :
    ∃! m : ProbabilityMeasure M,
      (rdsTransitionKernel P φ (h.isIIDContinuousRDS.isRandomCocycle.measurable 1)).Invariant
        (m : Measure M) := by
  refine ⟨⟨P.map (rdsCodingMap θ φ p), inferInstance⟩, invariant_map_rdsCodingMap h p,
    fun m hm ↦ ProbabilityMeasure.toMeasure_injective (stationary_eq_map_rdsCodingMap h p hm)⟩

end LetacPrinciple

end Dynamics
