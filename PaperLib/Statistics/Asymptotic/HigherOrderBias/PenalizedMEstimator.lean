module

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Penalized $M$- and $Z$-Estimators: Existence, Consistency, Bahadur Linearization, and Normality

This module develops the finite-dimensional Euclidean theory of penalized $M$-estimators and
penalized $Z$-estimating equations:

1. **Penalized empirical criteria and first-order optimality**: defines
   `ProbabilityTheory.penalizedEmpiricalCriterion` and `ProbabilityTheory.penalizedScoreEquation`,
   proves Fréchet differentiability of the penalized empirical criterion, and derives the
   first-order estimating equation `penalizedScoreEquation ψ gradPen lam x θ_hat = 0` at interior
   local minimizers.
2. **Existence and consistency in probability**: proves global minimizer existence on compact
   parameter sets and with probability tending to `1` under stochastic coercivity on closed
   parameter sets, together with consistency in probability of approximate penalized $M$-estimators
   under vanishing regularization $\lambda_n \to 0$.
3. **Bahadur linear expansion at perturbation rate $n^{-1/2} + |\lambda_n|$ and Gaussian
   normality**: proves the $O_P(n^{-1/2} + |\lambda_n|)$ convergence rate and first-order Bahadur
   representation
   $(\hat{\theta}_n - \theta_0) + A^{-1} \Psi_n(\theta_0) = o_P(n^{-1/2} + |\lambda_n|)$,
   together with Huber sandwich normality $\mathcal{N}(0, A^{-1} B A^{-1})$ and Fisher
   information normality $\mathcal{N}(0, I_0^{-1})$ when $n^{1/2} \lambda_n \to 0$.
4. **Active two-dimensional witness**: constructs an explicit non-degenerate Ridge-penalized
   anisotropic quadratic $M$-estimator on `EuclideanSpace ℝ (Fin 2)` witnessing existence, score
   optimality, consistency, Bahadur rate expansion, and sandwich normality.

## Main declarations

* `ProbabilityTheory.penalizedEmpiricalCriterion`,
  `ProbabilityTheory.penalizedEmpiricalCriterion_def`,
  `ProbabilityTheory.penalizedEmpiricalCriterion_apply`,
  `ProbabilityTheory.penalizedScoreEquation`,
  `ProbabilityTheory.penalizedScoreEquation_def`,
  `ProbabilityTheory.penalizedScoreEquation_apply`,
  `ProbabilityTheory.hasFDerivAt_penalizedEmpiricalCriterion`,
  `ProbabilityTheory.penalizedScoreEquation_eq_zero_of_isLocalMin`.
* `ProbabilityTheory.exists_eventually_isMinOn_penalizedCriterion_of_compact`,
  `ProbabilityTheory.tendsto_measureReal_exists_isMinOn_penalizedCriterion_of_compact`,
  `ProbabilityTheory.exists_eventually_isMinOn_penalizedCriterion_of_stochasticallyCoercive`,
  `ProbabilityTheory.tendsto_measureReal_penalizedMEstimator_of_compact`,
  `ProbabilityTheory.tendsto_measureReal_penalizedMEstimator_of_stochasticallyCoercive`.
* `ProbabilityTheory.tendsto_penalizedZEstimator_bahadur_rate`,
  `ProbabilityTheory.tendstoInDistribution_penalizedMEstimator_sandwich`,
  `ProbabilityTheory.tendstoInDistribution_penalizedMEstimator_fisher`.
* `ProbabilityTheory.exists_penalizedMEstimator_2d_witness`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Penalized Empirical Criterion and Estimating Equation -/

section DefinitionsAndOptimality

/-- **Penalized empirical criterion**: sample average `(n : ℝ)⁻¹ * ∑ i, ρ (x i) θ` augmented by a
regularization penalty `lam * pen θ`. -/
noncomputable def penalizedEmpiricalCriterion {X Θ : Type*} (ρ : X → Θ → ℝ) (pen : Θ → ℝ)
    (lam : ℝ) {n : ℕ} (x : Fin n → X) (θ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, ρ (x i) θ) + lam * pen θ

/-- Definitional formula for `ProbabilityTheory.penalizedEmpiricalCriterion`. -/
theorem penalizedEmpiricalCriterion_def {X Θ : Type*} (ρ : X → Θ → ℝ) (pen : Θ → ℝ) (lam : ℝ)
    {n : ℕ} (x : Fin n → X) :
    penalizedEmpiricalCriterion ρ pen lam x =
      fun θ ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, ρ (x i) θ) + lam * pen θ :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.penalizedEmpiricalCriterion`. -/
@[simp, grind =]
theorem penalizedEmpiricalCriterion_apply {X Θ : Type*} (ρ : X → Θ → ℝ) (pen : Θ → ℝ) (lam : ℝ)
    {n : ℕ} (x : Fin n → X) (θ : Θ) :
    penalizedEmpiricalCriterion ρ pen lam x θ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ρ (x i) θ) + lam * pen θ :=
  rfl

/-- **Penalized estimating equation (score map)**: sample average `(n : ℝ)⁻¹ • ∑ i, ψ (x i) θ`
augmented by `lam • gradPen θ`. -/
noncomputable def penalizedScoreEquation {X Θ F : Type*} [AddCommMonoid F] [Module ℝ F]
    (ψ : X → Θ → F) (gradPen : Θ → F) (lam : ℝ) {n : ℕ} (x : Fin n → X) (θ : Θ) : F :=
  (n : ℝ)⁻¹ • (∑ i : Fin n, ψ (x i) θ) + lam • gradPen θ

/-- Definitional formula for `ProbabilityTheory.penalizedScoreEquation`. -/
theorem penalizedScoreEquation_def {X Θ F : Type*} [AddCommMonoid F] [Module ℝ F]
    (ψ : X → Θ → F) (gradPen : Θ → F) (lam : ℝ) {n : ℕ} (x : Fin n → X) :
    penalizedScoreEquation ψ gradPen lam x =
      fun θ ↦ (n : ℝ)⁻¹ • (∑ i : Fin n, ψ (x i) θ) + lam • gradPen θ :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.penalizedScoreEquation`. -/
@[simp, grind =]
theorem penalizedScoreEquation_apply {X Θ F : Type*} [AddCommMonoid F] [Module ℝ F]
    (ψ : X → Θ → F) (gradPen : Θ → F) (lam : ℝ) {n : ℕ} (x : Fin n → X) (θ : Θ) :
    penalizedScoreEquation ψ gradPen lam x θ =
      (n : ℝ)⁻¹ • (∑ i : Fin n, ψ (x i) θ) + lam • gradPen θ :=
  rfl

/-- Fréchet derivative of `ProbabilityTheory.penalizedEmpiricalCriterion`. -/
theorem hasFDerivAt_penalizedEmpiricalCriterion {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : X → E → ℝ} {pen : E → ℝ} {lam : ℝ} {n : ℕ} {x : Fin n → X} {θ : E}
    {f' : Fin n → StrongDual ℝ E} {pen' : StrongDual ℝ E}
    (hf' : ∀ i : Fin n, HasFDerivAt (ρ (x i)) (f' i) θ)
    (hpen' : HasFDerivAt pen pen' θ) :
    HasFDerivAt (penalizedEmpiricalCriterion ρ pen lam x)
      ((n : ℝ)⁻¹ • (∑ i : Fin n, f' i) + lam • pen') θ := by
  have hsum : HasFDerivAt (fun ϑ ↦ ∑ i : Fin n, ρ (x i) ϑ) (∑ i : Fin n, f' i) θ := by
    convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hf' i; simp
  exact (hsum.const_mul (n : ℝ)⁻¹).add (hpen'.const_mul lam)

/-- **First-order optimality for interior local minimizers**: if `θ_hat ∈ interior Θ` is a local
minimizer of `penalizedEmpiricalCriterion ρ pen lam x` on `Θ : Set (EuclideanSpace ℝ (Fin d))`, and
`ρ (x i)` and `pen` have gradients `ψ (x i) θ_hat` and `gradPen θ_hat` at `θ_hat`, then
`penalizedScoreEquation ψ gradPen lam x θ_hat = 0`. -/
theorem penalizedScoreEquation_eq_zero_of_isLocalMin {X : Type*} {d : ℕ}
    {ρ : X → EuclideanSpace ℝ (Fin d) → ℝ} {pen : EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} {n : ℕ} {x : Fin n → X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_hat : EuclideanSpace ℝ (Fin d)}
    (hmin_on : IsLocalMinOn (penalizedEmpiricalCriterion ρ pen lam x) Θ θ_hat)
    (hint : θ_hat ∈ interior Θ)
    (hψ : ∀ i : Fin n, HasGradientAt (ρ (x i)) (ψ (x i) θ_hat) θ_hat)
    (hpen : HasGradientAt pen (gradPen θ_hat) θ_hat) :
    penalizedScoreEquation ψ gradPen lam x θ_hat = 0 := by
  have hmin : IsLocalMin (penalizedEmpiricalCriterion ρ pen lam x) θ_hat := by
    rwa [IsLocalMinOn, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hint)] at hmin_on
  have hfderiv : HasFDerivAt (penalizedEmpiricalCriterion ρ pen lam x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (penalizedScoreEquation ψ gradPen lam x θ_hat)) θ_hat := by
    have hraw := hasFDerivAt_penalizedEmpiricalCriterion (lam := lam)
      (fun i ↦ (hψ i).hasFDerivAt) hpen.hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (penalizedScoreEquation ψ gradPen lam x θ_hat) =
        (n : ℝ)⁻¹ • (∑ i : Fin n, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (ψ (x i) θ_hat)) +
        lam • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradPen θ_hat) := by
      rw [penalizedScoreEquation_apply, map_add, map_smul, map_smul, map_sum]
    exact hdual ▸ hraw
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).map_eq_zero_iff.mp
    (hmin.hasFDerivAt_eq_zero hfderiv)

end DefinitionsAndOptimality

/-! ### 2. Existence and Consistency in Probability of Penalized $M$-Estimators -/

section ExistenceAndConsistency

private lemma continuousOn_fin_sum {E : Type*} [TopologicalSpace E] {n : ℕ}
    {g : Fin n → E → ℝ} {s : Set E} (hg : ∀ i, ContinuousOn (g i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin n, g i x) s := by
  induction n with
  | zero => simp [continuousOn_const]
  | succ _ ih => simp_rw [Fin.sum_univ_succ]; exact (hg 0).add (ih fun i ↦ hg i.succ)

private lemma continuousOn_penalizedEmpiricalCriterion {Ξ : Type*} {d : ℕ}
    {ρ : Ξ → EuclideanSpace ℝ (Fin d) → ℝ} {pen : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} {n : ℕ} {x : Fin n → Ξ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hρ : ∀ i : Fin n, ContinuousOn (ρ (x i)) Θ) (hpen : ContinuousOn pen Θ) :
    ContinuousOn (penalizedEmpiricalCriterion ρ pen lam x) Θ :=
  (continuousOn_const.mul (continuousOn_fin_sum hρ)).add (continuousOn_const.mul hpen)

private lemma tendsto_measureReal_compl_of_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Set (Ω n)}
    (hS : Tendsto (fun n ↦ (P n).real (S n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (S n)ᶜ) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hS) tendsto_const_nhds
    (fun n ↦ sub_le_iff_le_add'.mpr ((probReal_univ.symm.trans
      (by rw [Set.union_compl_self])).trans_le (measureReal_union_le _ _)))
    (fun _ ↦ measureReal_le_one)

/-- **Existence of global penalized $M$-estimators on compact sets**: on a compact nonempty subset
`Θ` of `EuclideanSpace ℝ (Fin d)`, if `ρ (X n ω i)` and `pen` are continuous on `Θ`, a global
minimizer `θ_hat ∈ Θ` of `penalizedEmpiricalCriterion ρ pen (lam n) (X n ω)` exists for all `n`
and `ω`. -/
theorem exists_eventually_isMinOn_penalizedCriterion_of_compact
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*}
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ρ : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {pen : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℕ → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (hρ_cont : ∀ n ω (i : Fin n), ContinuousOn (ρ (X n ω i)) Θ)
    (hpen_cont : ContinuousOn pen Θ) :
    ∀ n ω, ∃ θ_hat ∈ Θ,
      IsMinOn (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω)) Θ θ_hat :=
  fun n ω ↦ hΘ_compact.exists_isMinOn hΘ_ne
    (continuousOn_penalizedEmpiricalCriterion (hρ_cont n ω) hpen_cont)

/-- Probability-one limit form of
`ProbabilityTheory.exists_eventually_isMinOn_penalizedCriterion_of_compact`. -/
theorem tendsto_measureReal_exists_isMinOn_penalizedCriterion_of_compact
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ρ : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {pen : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℕ → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (hρ_cont : ∀ n ω (i : Fin n), ContinuousOn (ρ (X n ω i)) Θ)
    (hpen_cont : ContinuousOn pen Θ) :
    Tendsto (fun n ↦ (P n).real {ω | ∃ θ_hat ∈ Θ,
      IsMinOn (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω)) Θ θ_hat})
      atTop (𝓝 1) := by
  have huniv (n : ℕ) : {ω | ∃ θ_hat ∈ Θ,
      IsMinOn (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω)) Θ θ_hat} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦
      exists_eventually_isMinOn_penalizedCriterion_of_compact hΘ_compact hΘ_ne hρ_cont hpen_cont
        n ω
  simp_rw [huniv, probReal_univ]; exact tendsto_const_nhds

/-- **Existence of global penalized $M$-estimators under stochastic coercivity**: on a closed subset
`Θ` of `EuclideanSpace ℝ (Fin d)` containing `θ₀`, if `ρ (X n ω i)` and `pen` are continuous on `Θ`,
`(P n).real {ω | Q θ₀ + 1 ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀} → 0`, and
`penalizedEmpiricalCriterion` is stochastically coercive, then a global minimizer on `Θ` exists
with `(P n)`-probability tending to `1`. -/
theorem exists_eventually_isMinOn_penalizedCriterion_of_stochasticallyCoercive
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ρ : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {pen Q : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℕ → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hΘ_closed : IsClosed Θ) (hθ₀ : θ₀ ∈ Θ)
    (hρ_cont : ∀ n ω (i : Fin n), ContinuousOn (ρ (X n ω i)) Θ)
    (hpen_cont : ContinuousOn pen Θ)
    (h0 : Tendsto (fun n ↦ (P n).real {ω |
      Q θ₀ + 1 ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀}) atTop (𝓝 0))
    (hcoerc : ∀ M : ℝ, ∃ R > 0, Tendsto (fun n ↦ (P n).real {ω |
      ¬ ∀ θ ∈ Θ, R ≤ ‖θ‖ →
        M ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | ∃ θ_hat ∈ Θ,
      IsMinOn (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω)) Θ θ_hat})
      atTop (𝓝 1) := by
  obtain ⟨R, _, hcoerc_R⟩ := hcoerc (Q θ₀ + 2)
  let R₁ : ℝ := max R (‖θ₀‖ + 1)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Θ ∩ Metric.closedBall 0 R₁
  have hK_compact : IsCompact K := (isCompact_closedBall 0 R₁).inter_left hΘ_closed
  have hθ₀_K : θ₀ ∈ K :=
    ⟨hθ₀, mem_closedBall_zero_iff.mpr (by linarith [le_max_right R (‖θ₀‖ + 1)])⟩
  let Bad₁ : (n : ℕ) → Set (Ω n) := fun n ↦
    {ω | Q θ₀ + 1 ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀}
  let Bad₂ : (n : ℕ) → Set (Ω n) := fun n ↦
    {ω | ¬ ∀ θ ∈ Θ, R ≤ ‖θ‖ → Q θ₀ + 2 ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ}
  let NoMin : (n : ℕ) → Set (Ω n) := fun n ↦
    {ω | ¬ ∃ θ_hat ∈ Θ, IsMinOn (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω)) Θ θ_hat}
  have hsub (n : ℕ) : NoMin n ⊆ Bad₁ n ∪ Bad₂ n := fun ω hω ↦ by
    simp only [NoMin, Bad₁, Bad₂, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hgood; obtain ⟨h1, h2⟩ := hgood
    have hcont_K : ContinuousOn (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω)) K :=
      (continuousOn_penalizedEmpiricalCriterion (hρ_cont n ω) hpen_cont).mono
        Set.inter_subset_left
    obtain ⟨θ_hat, hθ_hat_K, hmin_K⟩ := hK_compact.exists_isMinOn ⟨θ₀, hθ₀_K⟩ hcont_K
    refine hω ⟨θ_hat, hθ_hat_K.1, fun θ hθ ↦ ?_⟩
    by_cases hnorm : ‖θ‖ ≤ R₁
    · exact hmin_K ⟨hθ, mem_closedBall_zero_iff.mpr hnorm⟩
    · have hR_le : R ≤ ‖θ‖ := (le_max_left R (‖θ₀‖ + 1)).trans (not_le.mp hnorm).le
      exact (hmin_K hθ₀_K).trans (h1.le.trans
        ((by norm_num : Q θ₀ + 1 ≤ Q θ₀ + 2).trans (h2 θ hθ hR_le)))
  have hnoMin_tend : Tendsto (fun n ↦ (P n).real (NoMin n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _))
      (by simpa only [add_zero] using h0.add hcoerc_R)
  simpa only [NoMin, Set.compl_ofPred, not_not] using
    tendsto_measureReal_compl_of_tendsto_zero hnoMin_tend

private lemma tendsto_measureReal_mem_compact_and_dist_ge
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ρ : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {pen Q : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℕ → ℝ}
    {Θ K : Set (EuclideanSpace ℝ (Fin d))} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    (hK_sub : K ⊆ Θ) (hK_compact : IsCompact K) (hθ₀_K : θ₀ ∈ K)
    (hρ_cont : ∀ n ω (i : Fin n), ContinuousOn (ρ (X n ω i)) Θ)
    (hQ_cont : ContinuousOn Q Θ)
    (hunif : ∀ K' ⊆ Θ, IsCompact K' → ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ (P n).real {ω | c ≤ sSup ((fun θ ↦
        |(n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ) - Q θ|) '' K')}) atTop (𝓝 0))
    (hlam : Tendsto lam atTop (𝓝 0))
    (hpen_bdd : ∀ K' ⊆ Θ, IsCompact K' → BddAbove (abs ∘ pen '' K'))
    (happrox : ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ (P n).real {ω |
        c ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
          penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀}) atTop (𝓝 0))
    {ε δ : ℝ} (hδ : 0 < δ) (hsep_K : ∀ θ ∈ K, ε ≤ ‖θ - θ₀‖ → Q θ₀ + δ ≤ Q θ) :
    Tendsto (fun n ↦ (P n).real {ω | θ_hat n ω ∈ K ∧ ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) := by
  let M_pen : ℝ := max 0 (sSup (abs ∘ pen '' K))
  have hpen_le : ∀ θ ∈ K, |pen θ| ≤ M_pen := fun θ hθ ↦
    (le_csSup (hpen_bdd K hK_sub hK_compact) ⟨θ, hθ, rfl⟩).trans (le_max_right 0 _)
  let U_emp : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    sSup ((fun θ ↦ |(n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ) - Q θ|) '' K)
  let U : (n : ℕ) → Ω n → ℝ := fun n ω ↦ U_emp n ω + |lam n| * M_pen
  let η : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    max 0 (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
      penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀)
  have hU_bound : ∀ n ω, ∀ θ ∈ K,
      |penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ - Q θ| ≤ U n ω := fun n ω θ hθ ↦ by
    have hemp_le : |(n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ) - Q θ| ≤ U_emp n ω :=
      le_csSup (hK_compact.image_of_continuousOn
        (((continuousOn_const.mul (continuousOn_fin_sum (hρ_cont n ω))).sub hQ_cont).abs.mono
          hK_sub)).bddAbove ⟨θ, hθ, rfl⟩
    have htri : |penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ - Q θ| ≤
        |(n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ) - Q θ| + |lam n| * |pen θ| := by
      rw [penalizedEmpiricalCriterion_apply, add_sub_right_comm, ← abs_mul]; exact abs_add_le _ _
    exact htri.trans (add_le_add hemp_le
      (mul_le_mul_of_nonneg_left (hpen_le θ hθ) (abs_nonneg (lam n))))
  have hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ (P n).real {ω | c ≤ U n ω}) atTop (𝓝 0) := by
    intro c hc; have hc2 : 0 < c / 2 := by positivity
    have hpen_lim : Tendsto (fun n ↦ |lam n| * M_pen) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using hlam.abs.mul_const M_pen
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hunif K hK_sub hK_compact (c / 2) hc2)
    filter_upwards [hpen_lim.eventually (ge_mem_nhds hc2)] with n hn
    exact measureReal_mono fun ω (hω : c ≤ U_emp n ω + |lam n| * M_pen) ↦ by
      change c / 2 ≤ U_emp n ω; linarith
  have hη_tend : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ (P n).real {ω | c ≤ η n ω}) atTop (𝓝 0) := by
    intro c hc
    have heq (n : ℕ) : {ω | c ≤ η n ω} = {ω |
        c ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
          penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀} := by
      ext ω; simp only [η, Set.mem_ofPred_eq, le_max_iff]
      exact or_iff_right (not_le_of_gt hc)
    simp_rw [heq]; exact happrox c hc
  have hA_le (n : ℕ) : {ω | θ_hat n ω ∈ K ∧ ε ≤ ‖θ_hat n ω - θ₀‖} ⊆
      {ω | δ ≤ 2 * U n ω + η n ω} := fun ω ⟨hmem, hdist⟩ ↦ by
    change δ ≤ 2 * U n ω + η n ω
    have hgap := hsep_K (θ_hat n ω) hmem hdist
    have hU0 := (abs_le.mp (hU_bound n ω θ₀ hθ₀_K)).2
    have hU1 := (abs_le.mp (hU_bound n ω (θ_hat n ω) hmem)).1
    have hη_le : penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
        penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀ ≤ η n ω := le_max_right 0 _
    linarith
  exact tendsto_measureReal_of_superset_of_isApproxMaximizer hδ hU_tend hη_tend hA_le

/-- Bridge from global `IsWellSeparatedMaximizer` on `E` to the subtype `↥Θ`. -/
theorem isWellSeparatedMaximizer_coe_of_isWellSeparatedMaximizer
    {E : Type*} [PseudoMetricSpace E] {M : E → ℝ} {Θ : Set E} {θ₀ : E} (hθ₀ : θ₀ ∈ Θ)
    (hsep : IsWellSeparatedMaximizer M θ₀) :
    IsWellSeparatedMaximizer (fun θ : ↥Θ ↦ M θ.1) ⟨θ₀, hθ₀⟩ := by
  rw [isWellSeparatedMaximizer_iff] at hsep ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
  exact ⟨δ, hδ_pos, fun θ hdist ↦ hδ θ.1 hdist⟩

/-- **Consistency in probability of penalized $M$-estimators on compact sets**: on a compact subset
`Θ` of `EuclideanSpace ℝ (Fin d)` with unique minimizer `θ₀ ∈ Θ` of `Q`, uniform convergence in
probability of the empirical risk on compacts, `lam n → 0`, boundedness of `pen` on compacts, and
the approximate minimizer property imply `(P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖} → 0` for all
`ε > 0`. -/
theorem tendsto_measureReal_penalizedMEstimator_of_compact
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ρ : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {pen Q : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℕ → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    (hΘ_compact : IsCompact Θ) (hθ₀ : θ₀ ∈ Θ) (hθ_hat : ∀ n ω, θ_hat n ω ∈ Θ)
    (hρ_cont : ∀ n ω (i : Fin n), ContinuousOn (ρ (X n ω i)) Θ)
    (hQ_cont : ContinuousOn Q Θ) (hQ_uniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q θ₀ < Q θ)
    (hunif : ∀ K ⊆ Θ, IsCompact K → ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ (P n).real {ω | c ≤ sSup ((fun θ ↦
        |(n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ) - Q θ|) '' K)}) atTop (𝓝 0))
    (hlam : Tendsto lam atTop (𝓝 0))
    (hpen_bdd : ∀ K ⊆ Θ, IsCompact K → BddAbove (abs ∘ pen '' K))
    (happrox : ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ (P n).real {ω |
        c ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
          penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) := by
  have hcomp_sub : CompactSpace ↥Θ := isCompact_iff_compactSpace.mp hΘ_compact
  let M : ↥Θ → ℝ := fun θ ↦ -Q θ.1
  have hM_cont : Continuous M := continuousOn_iff_continuous_domRestrict.mp hQ_cont.neg
  have hM_sep : IsWellSeparatedMaximizer M ⟨θ₀, hθ₀⟩ :=
    isWellSeparatedMaximizer_of_compact hM_cont.upperSemicontinuous fun θ hne ↦
      neg_lt_neg (hQ_uniq θ.1 θ.2 (fun h ↦ hne (Subtype.ext h)))
  obtain ⟨δ, hδ_pos, hδ⟩ := (isWellSeparatedMaximizer_iff.mp hM_sep) ε hε
  have hsep_Θ : ∀ θ ∈ Θ, ε ≤ ‖θ - θ₀‖ → Q θ₀ + δ ≤ Q θ := fun θ hθ hdist ↦ by
    have hle : -Q θ ≤ -Q θ₀ - δ :=
      hδ ⟨θ, hθ⟩ (by simpa [Subtype.dist_eq, dist_eq_norm] using hdist)
    linarith
  have heq (n : ℕ) : {ω | ε ≤ ‖θ_hat n ω - θ₀‖} =
      {ω | θ_hat n ω ∈ Θ ∧ ε ≤ ‖θ_hat n ω - θ₀‖} := by ext ω; simp [hθ_hat n ω]
  simp_rw [heq]
  exact tendsto_measureReal_mem_compact_and_dist_ge Subset.rfl hΘ_compact hθ₀ hρ_cont hQ_cont
    hunif hlam hpen_bdd happrox hδ_pos hsep_Θ

/-- **Consistency in probability of penalized $M$-estimators under stochastic coercivity**: on a
closed subset `Θ` of `EuclideanSpace ℝ (Fin d)` where `θ ↦ -Q θ` is well-separated at `θ₀ ∈ Θ`,
uniform convergence in probability on compacts, `lam n → 0`, boundedness of `pen` on compacts, the
approximate minimizer property, and stochastic coercivity imply
`(P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖} → 0` for all `ε > 0`. -/
theorem tendsto_measureReal_penalizedMEstimator_of_stochasticallyCoercive
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ρ : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {pen Q : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℕ → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    (hΘ_closed : IsClosed Θ) (hθ₀ : θ₀ ∈ Θ) (hθ_hat : ∀ n ω, θ_hat n ω ∈ Θ)
    (hρ_cont : ∀ n ω (i : Fin n), ContinuousOn (ρ (X n ω i)) Θ)
    (hQ_cont : ContinuousOn Q Θ)
    (hsep : IsWellSeparatedMaximizer (fun θ : ↥Θ ↦ -Q θ.1) ⟨θ₀, hθ₀⟩)
    (hunif : ∀ K ⊆ Θ, IsCompact K → ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ (P n).real {ω | c ≤ sSup ((fun θ ↦
        |(n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ) - Q θ|) '' K)}) atTop (𝓝 0))
    (hlam : Tendsto lam atTop (𝓝 0))
    (hpen_bdd : ∀ K ⊆ Θ, IsCompact K → BddAbove (abs ∘ pen '' K))
    (happrox : ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ (P n).real {ω |
        c ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
          penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀}) atTop (𝓝 0))
    (hcoerc : ∀ M : ℝ, ∃ R > 0, Tendsto (fun n ↦ (P n).real {ω |
      ¬ ∀ θ ∈ Θ, R ≤ ‖θ‖ →
        M ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) := by
  obtain ⟨R, _, hcoerc_R⟩ := hcoerc (Q θ₀ + 2)
  let R₁ : ℝ := max R (‖θ₀‖ + 1)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Θ ∩ Metric.closedBall 0 R₁
  have hK_compact : IsCompact K := (isCompact_closedBall 0 R₁).inter_left hΘ_closed
  have hθ₀_K : θ₀ ∈ K :=
    ⟨hθ₀, mem_closedBall_zero_iff.mpr (by linarith [le_max_right R (‖θ₀‖ + 1)])⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := (isWellSeparatedMaximizer_iff.mp hsep) ε hε
  have hsep_K : ∀ θ ∈ K, ε ≤ ‖θ - θ₀‖ → Q θ₀ + δ ≤ Q θ := fun θ hθ hdist ↦ by
    have hle : -Q θ ≤ -Q θ₀ - δ :=
      hδ ⟨θ, hθ.1⟩ (by simpa [Subtype.dist_eq, dist_eq_norm] using hdist)
    linarith
  have h_in := tendsto_measureReal_mem_compact_and_dist_ge Set.inter_subset_left hK_compact hθ₀_K
    hρ_cont hQ_cont hunif hlam hpen_bdd happrox hδ_pos hsep_K
  have h0_tend : Tendsto (fun n ↦ (P n).real {ω |
      Q θ₀ + 1 ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀}) atTop (𝓝 0) := by
    have hpen0 : Tendsto (fun n ↦ |lam n| * |pen θ₀|) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using hlam.abs.mul_const |pen θ₀|
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hunif {θ₀} (Set.singleton_subset_iff.mpr hθ₀) isCompact_singleton (1 / 2) (by norm_num))
    filter_upwards [hpen0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.image_singleton, csSup_singleton] at hω ⊢
    rw [penalizedEmpiricalCriterion_apply] at hω
    have htri : ((n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ₀) - Q θ₀) + lam n * pen θ₀ ≤
        |(n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ₀) - Q θ₀| + |lam n| * |pen θ₀| := by
      rw [← abs_mul]; exact le_trans (le_abs_self _) (abs_add_le _ _)
    linarith
  have h_out : Tendsto (fun n ↦ (P n).real {ω | R₁ < ‖θ_hat n ω‖}) atTop (𝓝 0) := by
    have hsub_out (n : ℕ) : {ω | R₁ < ‖θ_hat n ω‖} ⊆
        ({ω | Q θ₀ + 1 ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀} ∪
         {ω | 1 ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
           penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀}) ∪
        {ω | ¬ ∀ θ ∈ Θ, R ≤ ‖θ‖ →
          Q θ₀ + 2 ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hgood; obtain ⟨⟨h1, h2⟩, h3⟩ := hgood
      linarith [h3 (θ_hat n ω) (hθ_hat n ω) ((le_max_left R (‖θ₀‖ + 1)).trans hω.le)]
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (measureReal_mono (hsub_out n)).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)))
      (by simpa only [add_zero] using (h0_tend.add (happrox 1 zero_lt_one)).add hcoerc_R)
  have hsplit (n : ℕ) : {ω | ε ≤ ‖θ_hat n ω - θ₀‖} ⊆
      {ω | θ_hat n ω ∈ K ∧ ε ≤ ‖θ_hat n ω - θ₀‖} ∪ {ω | R₁ < ‖θ_hat n ω‖} := fun ω hω ↦ by
    simp only [K, Set.mem_inter_iff, mem_closedBall_zero_iff, Set.mem_ofPred_eq,
      Set.mem_union] at hω ⊢
    exact (le_or_gt ‖θ_hat n ω‖ R₁).elim (fun h ↦ Or.inl ⟨⟨hθ_hat n ω, h⟩, hω⟩) Or.inr
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsplit n)).trans (measureReal_union_le _ _))
    (by simpa only [add_zero] using h_in.add h_out)

end ExistenceAndConsistency

/-! ### 3. Bahadur Linear Expansion at Perturbation Rate $n^{-1/2} + |\lambda_n|$ and Normality -/

section BahadurAndNormality

private lemma rpow_neg_half_eq_inv_sqrt (n : ℕ) : (n : ℝ) ^ (-1 / 2 : ℝ) = (√(n : ℝ))⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
    ← Real.sqrt_eq_rpow]

private lemma rpow_half_mul_rpow_neg_half {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) = 1 := by
  rw [rpow_neg_half_eq_inv_sqrt, ← Real.sqrt_eq_rpow,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']

private lemma tendsto_rpow_neg_half_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
  simp_rw [rpow_neg_half_eq_inv_sqrt]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma measureReal_quad_union_lt_nat {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {n : ℕ}
    {S A₁ A₂ A₃ A₄ : Set (Ω n)} {η : ℝ} (hsub : S ⊆ (A₁ ∪ A₂) ∪ (A₃ ∪ A₄))
    (h₁ : (P n).real A₁ < η / 4) (h₂ : (P n).real A₂ < η / 4)
    (h₃ : (P n).real A₃ < η / 4) (h₄ : (P n).real A₄ < η / 4) : (P n).real S < η :=
  calc (P n).real S ≤ (P n).real ((A₁ ∪ A₂) ∪ (A₃ ∪ A₄)) := measureReal_mono hsub
    _ ≤ ((P n).real A₁ + (P n).real A₂) + ((P n).real A₃ + (P n).real A₄) :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
          (measureReal_union_le _ _))
    _ < η := by linarith

private lemma exists_radius_remainder_bounds {d : ℕ}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Dpen : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {A : Matrix (Fin d) (Fin d) ℝ} {Θ U : Set (EuclideanSpace ℝ (Fin d))}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {lam : ℕ → ℝ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hU_open : IsOpen U) (hθ₀_U : θ₀ ∈ U)
    (hgradPen : HasFDerivAt gradPen Dpen θ₀)
    (hM_cont : ContinuousAt M θ₀) (hM_eq : M θ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (hlam : Tendsto lam atTop (𝓝 0)) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, Metric.ball θ₀ δ ⊆ U ∩ interior Θ ∧
      (∀ θ' ∈ Metric.ball θ₀ δ, ‖M θ' - Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ < α / 2) ∧
      (∀ᶠ n : ℕ in atTop, ∀ θ, ‖θ - θ₀‖ < δ →
        ‖lam n • (gradPen θ - gradPen θ₀)‖ ≤ α * ‖θ - θ₀‖) := by
  obtain ⟨δ_U, hδ_U, hball_U⟩ :=
    Metric.isOpen_iff.mp (hU_open.inter isOpen_interior) θ₀ ⟨hθ₀_U, hθ₀_int⟩
  obtain ⟨δ_M, hδ_M, hball_M⟩ := Metric.continuousAt_iff.mp hM_cont (α / 2) (half_pos hα)
  obtain ⟨δ_pen, hδ_pen, hball_pen⟩ :=
    Metric.eventually_nhds_iff.mp (hgradPen.isLittleO.bound zero_lt_one)
  let δ : ℝ := min δ_U (min δ_M δ_pen)
  refine ⟨δ, lt_min hδ_U (lt_min hδ_M hδ_pen),
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_U, fun θ' hθ' ↦ ?_, ?_⟩
  · simpa only [hM_eq, dist_eq_norm] using hball_M
      ((Metric.mem_ball.mp hθ').trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · have hpen_slope : ∀ θ, ‖θ - θ₀‖ < δ →
        ‖gradPen θ - gradPen θ₀‖ ≤ (‖Dpen‖ + 1) * ‖θ - θ₀‖ := fun θ hθ ↦ by
      have ho : ‖gradPen θ - gradPen θ₀ - Dpen (θ - θ₀)‖ ≤ ‖θ - θ₀‖ := by
        simpa only [one_mul] using hball_pen
          (by rw [dist_eq_norm]; exact hθ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have htri : ‖gradPen θ - gradPen θ₀‖ ≤
          ‖Dpen (θ - θ₀)‖ + ‖gradPen θ - gradPen θ₀ - Dpen (θ - θ₀)‖ := by
        conv_lhs => rw [show gradPen θ - gradPen θ₀ =
          Dpen (θ - θ₀) + (gradPen θ - gradPen θ₀ - Dpen (θ - θ₀)) by abel]
        exact norm_add_le _ _
      linarith [Dpen.le_opNorm (θ - θ₀)]
    have hlam_lim : Tendsto (fun n : ℕ ↦ |lam n| * (‖Dpen‖ + 1)) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using hlam.abs.mul_const (‖Dpen‖ + 1)
    filter_upwards [hlam_lim.eventually (ge_mem_nhds hα)] with n hn θ hθ
    rw [norm_smul, Real.norm_eq_abs]
    calc |lam n| * ‖gradPen θ - gradPen θ₀‖
        ≤ |lam n| * ((‖Dpen‖ + 1) * ‖θ - θ₀‖) :=
          mul_le_mul_of_nonneg_left (hpen_slope θ hθ) (abs_nonneg (lam n))
      _ ≤ α * ‖θ - θ₀‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

private lemma norm_empScore_remainder_le {Ξ : Type*} {d n : ℕ}
    {X : Fin n → Ξ} {ψ : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {A : Matrix (Fin d) (Fin d) ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {θ₀ θ : EuclideanSpace ℝ (Fin d)} {δ α : ℝ} (hδ : 0 < δ)
    (hball_sub : Metric.ball θ₀ δ ⊆ U)
    (hDψ_deriv : ∀ ϑ ∈ U, HasFDerivAt (fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X i) z) (Dψ ϑ) ϑ)
    (hM_bound : ∀ ϑ ∈ Metric.ball θ₀ δ, ‖M ϑ - Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ < α / 2)
    (hDψ_unif : ∀ ϑ ∈ U, ‖Dψ ϑ - M ϑ‖ < α / 2)
    (hθ_dist : ‖θ - θ₀‖ < δ) :
    ‖((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X i) θ) - ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X i) θ₀) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - θ₀)‖ ≤ α * ‖θ - θ₀‖ := by
  have hbound : ∀ ϑ ∈ Metric.ball θ₀ δ,
      ‖Dψ ϑ - Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ α := fun ϑ hϑ ↦ by
    have htri : ‖Dψ ϑ - Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤
        ‖Dψ ϑ - M ϑ‖ + ‖M ϑ - Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ :=
      (by rw [sub_add_sub_cancel] : Dψ ϑ - Matrix.toEuclideanCLM (𝕜 := ℝ) A =
        (Dψ ϑ - M ϑ) + (M ϑ - Matrix.toEuclideanCLM (𝕜 := ℝ) A)) ▸ norm_add_le _ _
    linarith [hDψ_unif ϑ (hball_sub hϑ), hM_bound ϑ hϑ]
  exact (convex_ball θ₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun ϑ hϑ ↦ (hDψ_deriv ϑ (hball_sub hϑ)).hasFDerivWithinAt) hbound
    (Metric.mem_ball_self hδ) (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hθ_dist))

private lemma score_decomposition_identity {Ξ : Type*} {d n : ℕ}
    {ψ : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} {x : Fin n → Ξ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA_ne : A.det ≠ 0)
    (θ θ₀ : EuclideanSpace ℝ (Fin d)) :
    let V := A.toEuclideanCLE hA_ne
    let R_ψ := ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ) -
      ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ₀) - Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - θ₀)
    let R_pen := lam • (gradPen θ - gradPen θ₀)
    (θ - θ₀) + A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen lam x θ₀) =
      V.symm (penalizedScoreEquation ψ gradPen lam x θ - R_ψ - R_pen) := by
  intro V R_ψ R_pen
  have hV_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - θ₀) = V (θ - θ₀) := by
    rw [← Matrix.coe_toEuclideanCLE A hA_ne, ContinuousLinearEquiv.coe_coe]
  have hmaster : V (θ - θ₀) + penalizedScoreEquation ψ gradPen lam x θ₀ =
      penalizedScoreEquation ψ gradPen lam x θ - R_ψ - R_pen := by
    simp only [R_ψ, R_pen, ← hV_eq, penalizedScoreEquation_apply, smul_sub]; abel
  rw [← V.symm_apply_apply (θ - θ₀), ← Matrix.toEuclideanCLE_symm_apply A hA_ne, ← map_add,
    hmaster]

private lemma norm_sub_le_of_score_bounds {Ξ : Type*} {d n : ℕ}
    {ψ : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam α : ℝ} {x : Fin n → Ξ} {A : Matrix (Fin d) (Fin d) ℝ} (hA_ne : A.det ≠ 0)
    {θ θ₀ : EuclideanSpace ℝ (Fin d)}
    (hRψ : ‖((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ) - ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ₀) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - θ₀)‖ ≤ α * ‖θ - θ₀‖)
    (hRpen : ‖lam • (gradPen θ - gradPen θ₀)‖ ≤ α * ‖θ - θ₀‖)
    (hhalf : 2 * ‖(A.toEuclideanCLE hA_ne).symm.toContinuousLinearMap‖ * α = 1 / 2) :
    ‖θ - θ₀‖ ≤ 2 * ‖(A.toEuclideanCLE hA_ne).symm.toContinuousLinearMap‖ *
      (‖penalizedScoreEquation ψ gradPen lam x θ‖ +
        ‖penalizedScoreEquation ψ gradPen lam x θ₀‖) := by
  let V := A.toEuclideanCLE hA_ne; let K_V : ℝ := ‖V.symm.toContinuousLinearMap‖
  have hKV_nn : 0 ≤ K_V := norm_nonneg _
  let R_ψ := ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ) -
    ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ₀) - Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - θ₀)
  let R_pen := lam • (gradPen θ - gradPen θ₀)
  have hsub_eq : θ - θ₀ = V.symm (penalizedScoreEquation ψ gradPen lam x θ - R_ψ - R_pen) -
      A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen lam x θ₀) := by
    rw [← score_decomposition_identity (ψ := ψ) (gradPen := gradPen) (lam := lam) (x := x)
      hA_ne θ θ₀]; abel
  have hinv_le : ‖A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen lam x θ₀)‖ ≤
      K_V * ‖penalizedScoreEquation ψ gradPen lam x θ₀‖ := by
    rw [← Matrix.toEuclideanCLE_symm_apply A hA_ne]; exact V.symm.toContinuousLinearMap.le_opNorm _
  have hsymm_le : ‖V.symm (penalizedScoreEquation ψ gradPen lam x θ - R_ψ - R_pen)‖ ≤
      K_V * (‖penalizedScoreEquation ψ gradPen lam x θ‖ + ‖R_ψ‖ + ‖R_pen‖) := by
    refine (V.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ hKV_nn)
    linarith [norm_sub_le (penalizedScoreEquation ψ gradPen lam x θ - R_ψ) R_pen,
      norm_sub_le (penalizedScoreEquation ψ gradPen lam x θ) R_ψ]
  have htri : ‖θ - θ₀‖ ≤ ‖V.symm (penalizedScoreEquation ψ gradPen lam x θ - R_ψ - R_pen)‖ +
      ‖A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen lam x θ₀)‖ := by
    rw [hsub_eq]; exact norm_sub_le _ _
  have hmul_R : K_V * (‖R_ψ‖ + ‖R_pen‖) ≤ (2 * K_V * α) * ‖θ - θ₀‖ :=
    (mul_le_mul_of_nonneg_left (by linarith : ‖R_ψ‖ + ‖R_pen‖ ≤ (2 * α) * ‖θ - θ₀‖)
      hKV_nn).trans_eq (by ring)
  have hθ_ub : ‖θ - θ₀‖ ≤ K_V * (‖penalizedScoreEquation ψ gradPen lam x θ‖ +
      ‖penalizedScoreEquation ψ gradPen lam x θ₀‖) + (2 * K_V * α) * ‖θ - θ₀‖ := by linarith
  have hhalf' : 2 * K_V * α = 1 / 2 := hhalf
  rw [hhalf'] at hθ_ub; linarith

private lemma norm_bahadur_le_of_score_bounds {Ξ : Type*} {d n : ℕ}
    {ψ : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam α : ℝ} {x : Fin n → Ξ} {A : Matrix (Fin d) (Fin d) ℝ} (hA_ne : A.det ≠ 0)
    {θ θ₀ : EuclideanSpace ℝ (Fin d)}
    (hRψ : ‖((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ) - ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ₀) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - θ₀)‖ ≤ α * ‖θ - θ₀‖)
    (hRpen : ‖lam • (gradPen θ - gradPen θ₀)‖ ≤ α * ‖θ - θ₀‖) :
    ‖(θ - θ₀) + A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen lam x θ₀)‖ ≤
      ‖(A.toEuclideanCLE hA_ne).symm.toContinuousLinearMap‖ *
        (‖penalizedScoreEquation ψ gradPen lam x θ‖ + 2 * α * ‖θ - θ₀‖) := by
  let V := A.toEuclideanCLE hA_ne
  let R_ψ := ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ) -
    ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (x i) θ₀) - Matrix.toEuclideanCLM (𝕜 := ℝ) A (θ - θ₀)
  let R_pen := lam • (gradPen θ - gradPen θ₀)
  rw [score_decomposition_identity (ψ := ψ) (gradPen := gradPen) (lam := lam) (x := x)
    hA_ne θ θ₀]
  refine (V.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  linarith [norm_sub_le (penalizedScoreEquation ψ gradPen lam x θ - R_ψ) R_pen,
    norm_sub_le (penalizedScoreEquation ψ gradPen lam x θ) R_ψ]

private lemma eventually_measureReal_bahadur_lt
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ψ : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℕ → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {Θ U : Set (EuclideanSpace ℝ (Fin d))} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    {Dψ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Dpen : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hθ₀_int : θ₀ ∈ interior Θ) (hU_open : IsOpen U) (hθ₀_U : θ₀ ∈ U)
    (hgradPen : HasFDerivAt gradPen Dpen θ₀)
    (hDψ_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ∃ θ ∈ U, ε ≤ ‖Dψ n ω θ - M θ‖}) atTop (𝓝 0))
    (hM_cont : ContinuousAt M θ₀) (hM_eq : M θ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (hlam : Tendsto lam atTop (𝓝 0))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω |
        ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
          ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖}) atTop (𝓝 0))
    (α β η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    {E₁ : (n : ℕ) → Set (Ω n)} (hE₁ : ∀ᶠ n : ℕ in atTop, (P n).real (E₁ n) < η / 4)
    {S : (n : ℕ) → Set (Ω n)}
    (hstep : ∀ δ > 0, Metric.ball θ₀ δ ⊆ U ∩ interior Θ →
      (∀ θ' ∈ Metric.ball θ₀ δ, ‖M θ' - Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ < α / 2) →
      ∀ᶠ n : ℕ in atTop, ∀ ω, 1 ≤ n → ω ∉ E₁ n → ‖θ_hat n ω - θ₀‖ < δ →
        ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖ <
          β * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) →
        (∀ θ ∈ U, ‖Dψ n ω θ - M θ‖ < α / 2) →
        ‖lam n • (gradPen (θ_hat n ω) - gradPen θ₀)‖ ≤ α * ‖θ_hat n ω - θ₀‖ →
        ω ∉ S n) :
    ∀ᶠ n : ℕ in atTop, (P n).real (S n) < η := by
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨δ, hδ_pos, hball_sub, hM_bound, hev_pen⟩ := exists_radius_remainder_bounds
    hθ₀_int hU_open hθ₀_U hgradPen hM_cont hM_eq hlam hα
  filter_upwards [eventually_ge_atTop 1, hE₁, (hθ_cons δ hδ_pos).eventually (gt_mem_nhds hη4),
    (hZ_approx β hβ).eventually (gt_mem_nhds hη4),
    (hDψ_unif (α / 2) (half_pos hα)).eventually (gt_mem_nhds hη4),
    hev_pen, hstep δ hδ_pos hball_sub hM_bound] with n hn1 hnE₁ hnθ hnZ hnDψ hnpen hS
  have hsub : S n ⊆ (E₁ n ∪ {ω | δ ≤ ‖θ_hat n ω - θ₀‖}) ∪
      ({ω | β * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
        ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖} ∪
      {ω | ∃ θ ∈ U, α / 2 ≤ ‖Dψ n ω θ - M θ‖}) := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union]; by_contra! hgood
    exact hS ω hn1 hgood.1.1 hgood.1.2 hgood.2.1 hgood.2.2 (hnpen (θ_hat n ω) hgood.1.2) hω
  exact measureReal_quad_union_lt_nat hsub hnE₁
    (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hnθ)
    (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hnZ)
    (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hnDψ)

/-- **First-order Bahadur linear expansion and $O_P(n^{-1/2} + |\lambda_n|)$ rate bound for
penalized $Z$-estimators**:
under nonsingular Jacobian `A` at `θ₀ ∈ interior Θ`, uniform convergence in probability of the
empirical score derivative to `M` (`M θ₀ = Matrix.toEuclideanCLM A`), Fréchet differentiability of
`gradPen` at `θ₀`, `lam n → 0`, consistency `θ_hat n → θ₀` in probability, approximate score
optimality at rate `τ n := (n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|`, and tightness of
`(n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i, ψ (X n ω i) θ₀)`, both:
1. `(θ_hat n ω - θ₀) + A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)`
   is `o_P(n⁻¹/² + |lam n|)`, and
2. `‖θ_hat n ω - θ₀‖ = O_P(n⁻¹/² + |lam n|)` holds. -/
theorem tendsto_penalizedZEstimator_bahadur_rate
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ψ : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℕ → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {Θ U : Set (EuclideanSpace ℝ (Fin d))} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    {Dψ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Dpen : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : IsUnit A.det) (hθ₀_int : θ₀ ∈ interior Θ)
    (hU_open : IsOpen U) (hθ₀_U : θ₀ ∈ U)
    (hDψ_deriv : ∀ (n : ℕ) ω, ∀ θ ∈ U,
      HasFDerivAt (fun ϑ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) ϑ) (Dψ n ω θ) θ)
    (hgradPen : HasFDerivAt gradPen Dpen θ₀)
    (hDψ_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ∃ θ ∈ U, ε ≤ ‖Dψ n ω θ - M θ‖}) atTop (𝓝 0))
    (hM_cont : ContinuousAt M θ₀)
    (hM_eq : M θ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (hlam : Tendsto lam atTop (𝓝 0))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω |
        ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
          ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖}) atTop (𝓝 0))
    (htight : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, (P n).real {ω |
        K ≤ ‖(n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀)‖} < η) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω |
        ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
          ‖(θ_hat n ω - θ₀) +
            A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖})
        atTop (𝓝 0)) ∧
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (P n).real {ω |
        C * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤ ‖θ_hat n ω - θ₀‖} < η) := by
  let τ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|
  have hτ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < τ n :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (abs_nonneg (lam n))
  by_cases hE : Subsingleton (EuclideanSpace ℝ (Fin d))
  · refine ⟨fun ε hε ↦ tendsto_const_nhds.congr' ?_, fun η hη ↦ ⟨1, zero_lt_one, ?_⟩⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hemp : {ω : Ω n | ε * τ n ≤ ‖(θ_hat n ω - θ₀) +
          A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hle ↦ by
          have hle' : ε * τ n ≤ ‖(θ_hat n ω - θ₀) +
              A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖ := hle
          rw [Subsingleton.elim ((θ_hat n ω - θ₀) +
            A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)) 0,
            norm_zero] at hle'
          exact not_lt_of_ge hle' (mul_pos hε (hτ_pos hn))
      change 0 = _; rw [hemp, measureReal_empty]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hemp : {ω : Ω n | 1 * τ n ≤ ‖θ_hat n ω - θ₀‖} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hle ↦ by
          have hle' : 1 * τ n ≤ ‖θ_hat n ω - θ₀‖ := hle
          rw [Subsingleton.elim (θ_hat n ω) θ₀, sub_self, norm_zero, one_mul] at hle'
          exact not_lt_of_ge hle' (hτ_pos hn)
      rw [hemp, measureReal_empty]; exact hη
  · have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := not_subsingleton_iff_nontrivial.mp hE
    have hA_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp hA
    let V := A.toEuclideanCLE hA_ne
    let K_V : ℝ := ‖V.symm.toContinuousLinearMap‖
    have hKV_pos : 0 < K_V := by
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
      have hle : ‖v₀‖ ≤ K_V * ‖V v₀‖ := by
        simpa only [K_V, ContinuousLinearEquiv.coe_coe, V.symm_apply_apply] using
          V.symm.toContinuousLinearMap.le_opNorm (V v₀)
      by_contra! hnonpos
      linarith [norm_pos_iff.mpr hv₀, mul_nonpos_of_nonpos_of_nonneg hnonpos (norm_nonneg (V v₀))]
    have hrate : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in atTop, (P n).real {ω | C * τ n ≤ ‖θ_hat n ω - θ₀‖} < η := by
      intro η hη
      obtain ⟨K_t, _, hev_Kt⟩ := htight (η / 4) (by positivity)
      let α : ℝ := (4 * K_V)⁻¹; let M₀ : ℝ := max K_t ‖gradPen θ₀‖
      let C : ℝ := 2 * K_V * (1 + M₀) + 1
      refine ⟨C, by positivity, eventually_measureReal_bahadur_lt hθ₀_int hU_open hθ₀_U
        hgradPen hDψ_unif hM_cont hM_eq hlam hθ_cons hZ_approx α 1 η (by positivity) zero_lt_one
        hη hev_Kt fun δ hδ hball hMb ↦ Eventually.of_forall fun n ω hn1 hKt hδ_lt hZ_lt hDψ_lt
          hpen (hω : C * τ n ≤ ‖θ_hat n ω - θ₀‖) ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, not_le] at hKt
      have hRψ := norm_empScore_remainder_le hδ (hball.trans Set.inter_subset_left)
        (hDψ_deriv n ω) hMb hDψ_lt hδ_lt
      have hhalf : 2 * K_V * α = 1 / 2 := by dsimp [α]; field_simp [hKV_pos.ne']; norm_num
      have hθ_ub := norm_sub_le_of_score_bounds (ψ := ψ) (gradPen := gradPen) (lam := lam n)
        (x := X n ω) hA_ne hRψ hpen hhalf
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
      have hemp0_le : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀‖ ≤
          K_t * (n : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg hn_pos.le] at hKt
        have hmul := mul_le_mul_of_nonneg_left hKt.le
          (Real.rpow_nonneg (Nat.cast_nonneg n) (-1 / 2 : ℝ))
        rwa [← mul_assoc, mul_comm ((n : ℝ) ^ (-1 / 2 : ℝ)), rpow_half_mul_rpow_neg_half hn1,
          one_mul, mul_comm] at hmul
      have hscore0_le : ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀‖ ≤ M₀ * τ n := by
        rw [penalizedScoreEquation_apply]
        have htri : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀ + lam n • gradPen θ₀‖ ≤
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀‖ + |lam n| * ‖gradPen θ₀‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using
            norm_add_le ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀) (lam n • gradPen θ₀)
        have h1 := mul_le_mul_of_nonneg_right (le_max_left K_t ‖gradPen θ₀‖)
          (Real.rpow_nonneg (Nat.cast_nonneg n) (-1 / 2 : ℝ))
        have h2 := (mul_comm _ _).trans_le
          (mul_le_mul_of_nonneg_right (le_max_right K_t ‖gradPen θ₀‖) (abs_nonneg (lam n)))
        dsimp [M₀, τ] at h1 h2 ⊢; linarith
      have hsum_bd : ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖ +
          ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀‖ ≤ (1 + M₀) * τ n :=
        (add_le_add hZ_lt.le hscore0_le).trans_eq (by dsimp [τ]; ring)
      have hfinal : ‖θ_hat n ω - θ₀‖ ≤ 2 * K_V * (1 + M₀) * τ n := by
        dsimp [K_V, V]
        exact (hθ_ub.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))).trans_eq (by ring)
      have hlt_C : 2 * K_V * (1 + M₀) * τ n < C * τ n := by dsimp [C]; nlinarith [hτ_pos hn1]
      linarith
    have hbah : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (P n).real {ω | ε * τ n ≤
        ‖(θ_hat n ω - θ₀) +
          A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖})
        atTop (𝓝 0) := by
      intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
      obtain ⟨C, hC_pos, hev_C⟩ := hrate (η / 4) (by positivity)
      dsimp [τ] at hev_C
      let α : ℝ := ε / (4 * K_V * C); let β : ℝ := ε / (4 * K_V)
      refine (eventually_measureReal_bahadur_lt hθ₀_int hU_open hθ₀_U hgradPen hDψ_unif
        hM_cont hM_eq hlam hθ_cons hZ_approx α β η (by positivity) (by positivity) hη hev_C
        fun δ hδ hball hMb ↦ Eventually.of_forall fun n ω hn1 hC hδ_lt hZ_lt hDψ_lt hpen
          (hω : ε * τ n ≤ ‖(θ_hat n ω - θ₀) +
            A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖) ↦ ?_).mono
        fun n hn ↦ by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hn
      simp only [Set.mem_ofPred_eq, not_le] at hC
      have hRψ := norm_empScore_remainder_le hδ (hball.trans Set.inter_subset_left)
        (hDψ_deriv n ω) hMb hDψ_lt hδ_lt
      have hnorm_le := norm_bahadur_le_of_score_bounds (ψ := ψ) (gradPen := gradPen)
        (lam := lam n) (x := X n ω) hA_ne hRψ hpen
      change ‖(θ_hat n ω - θ₀) +
          A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖ ≤
        K_V * (‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖ +
          2 * α * ‖θ_hat n ω - θ₀‖) at hnorm_le
      have h2αC : 2 * α * (C * τ n) = (ε / (2 * K_V)) * τ n := by
        dsimp [α]; field_simp [hKV_pos.ne', hC_pos.ne']; norm_num
      have h2α_le : 2 * α * ‖θ_hat n ω - θ₀‖ ≤ (ε / (2 * K_V)) * τ n :=
        (mul_le_mul_of_nonneg_left hC.le (by positivity)).trans_eq h2αC
      have hsum_lt : ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖ +
          2 * α * ‖θ_hat n ω - θ₀‖ < (3 * ε / (4 * K_V)) * τ n :=
        (add_lt_add_of_lt_of_le hZ_lt h2α_le).trans_eq (by dsimp [β, τ]; ring)
      have hKV3 : K_V * ((3 * ε / (4 * K_V)) * τ n) = (3 / 4) * (ε * τ n) := by
        field_simp [hKV_pos.ne']
      have h34 : (3 / 4) * (ε * τ n) < ε * τ n := by linarith [mul_pos hε (hτ_pos hn1)]
      exact absurd (hnorm_le.trans_lt ((mul_lt_mul_of_pos_left hsum_lt hKV_pos).trans
        (by linarith))) (not_lt_of_ge hω)
    exact ⟨hbah, hrate⟩

/-- **Huber sandwich asymptotic normality for penalized $M$-estimators**: when
`(n : ℝ) ^ (1 / 2 : ℝ) * lam n → 0`, `A.PosDef`, `B.PosSemidef`, and
`(n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i, ψ (X n ω i) θ₀)` converges in distribution to `Z`
with law `multivariateGaussian 0 B`, the normalized estimator
`(n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀)` converges in distribution to any `W` with law
`multivariateGaussian 0 (A⁻¹ * B * A⁻¹)`. -/
theorem tendstoInDistribution_penalizedMEstimator_sandwich
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ψ : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℕ → ℝ} {A B : Matrix (Fin d) (Fin d) ℝ}
    {Θ U : Set (EuclideanSpace ℝ (Fin d))} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    {Dψ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Dpen : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)} {W : Ω'' → EuclideanSpace ℝ (Fin d)}
    (hA : A.PosDef) (hB : B.PosSemidef) (hθ₀_int : θ₀ ∈ interior Θ)
    (hU_open : IsOpen U) (hθ₀_U : θ₀ ∈ U)
    (hDψ_deriv : ∀ (n : ℕ) ω, ∀ θ ∈ U,
      HasFDerivAt (fun ϑ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) ϑ) (Dψ n ω θ) θ)
    (hgradPen : HasFDerivAt gradPen Dpen θ₀)
    (hDψ_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ∃ θ ∈ U, ε ≤ ‖Dψ n ω θ - M θ‖}) atTop (𝓝 0))
    (hM_cont : ContinuousAt M θ₀)
    (hM_eq : M θ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (hsqrt_lam : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) * lam n) atTop (𝓝 0))
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω |
        ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
          ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 B) P')
    (hW : HasLaw W (multivariateGaussian 0 (A⁻¹ * B * A⁻¹)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀))
      atTop W P P'' := by
  have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hlam : Tendsto lam atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * lam n))
        atTop (𝓝 0) := by simpa only [mul_zero] using tendsto_rpow_neg_half_atTop.mul hsqrt_lam
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← mul_assoc, mul_comm ((n : ℝ) ^ (-1 / 2 : ℝ)), rpow_half_mul_rpow_neg_half hn, one_mul]
  have htight : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, (P n).real {ω |
        K ≤ ‖(n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀)‖} < η := fun η hη ↦
    let ⟨K, hK1, hev⟩ := hCLT.exists_eventually_measureReal_norm_ge_lt hη
    ⟨K, zero_lt_one.trans_le hK1, hev⟩
  have hbah := (tendsto_penalizedZEstimator_bahadur_rate hA_unit hθ₀_int hU_open hθ₀_U
    hDψ_deriv hgradPen hDψ_unif hM_cont hM_eq hlam hθ_cons hZ_approx htight).1
  let L : Matrix (Fin d) (Fin d) ℝ := -A⁻¹
  let linMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ L.toEuclideanLin x + 0
  have hlin_cont : Continuous linMap := by fun_prop
  have hlin_CLT := hCLT.continuous_comp (g := linMap) hlin_cont
  have hY_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀)) (P n) :=
    fun n ↦ (measurable_const_smul ((n : ℝ) ^ (1 / 2 : ℝ))).comp_aemeasurable
      ((hθ_meas n).sub_const θ₀)
  have hsqrt_lam_abs : Tendsto (fun n : ℕ ↦ |(n : ℝ) ^ (1 / 2 : ℝ) * lam n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hsqrt_lam.abs
  have hdist_tend : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (P n).real {ω |
      ε ≤ dist ((n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀))
        (linMap ((n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀)))})
      atTop (𝓝 0) := by
    intro ε hε; have hε4 : 0 < ε / 4 := by positivity
    let biasVec : EuclideanSpace ℝ (Fin d) := A⁻¹.toEuclideanLin (gradPen θ₀)
    have hbias_lim : Tendsto (fun n : ℕ ↦ |(n : ℝ) ^ (1 / 2 : ℝ) * lam n| * ‖biasVec‖)
        atTop (𝓝 0) := by simpa only [zero_mul] using hsqrt_lam_abs.mul_const ‖biasVec‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hbah (ε / 4) hε4)
    filter_upwards [eventually_ge_atTop 1, hsqrt_lam_abs.eventually (ge_mem_nhds zero_lt_one),
      hbias_lim.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hn_lam1 hn_bias
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, dist_eq_norm] at hω ⊢; by_contra! hrem_lt
    have hn_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hdiff_id : (n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀) -
        linMap ((n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀)) =
        (n : ℝ) ^ (1 / 2 : ℝ) • ((θ_hat n ω - θ₀) +
          A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)) -
        ((n : ℝ) ^ (1 / 2 : ℝ) * lam n) • biasVec := by
      simp only [linMap, L, add_zero, map_neg, penalizedScoreEquation_apply, map_add, map_smul,
        LinearMap.neg_apply, smul_add, smul_smul, sub_eq_add_neg, biasVec]; abel
    have hnorm_diff : ‖(n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀) -
        linMap ((n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀))‖ ≤
        (n : ℝ) ^ (1 / 2 : ℝ) * ‖(θ_hat n ω - θ₀) +
          A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖ +
        |(n : ℝ) ^ (1 / 2 : ℝ) * lam n| * ‖biasVec‖ := by
      rw [hdiff_id]
      simpa only [norm_smul, Real.norm_of_nonneg hn_nn, Real.norm_eq_abs] using
        norm_sub_le ((n : ℝ) ^ (1 / 2 : ℝ) • ((θ_hat n ω - θ₀) +
          A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)))
          (((n : ℝ) ^ (1 / 2 : ℝ) * lam n) • biasVec)
    have hscale_rate : (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤ 2 := by
      rw [mul_add, ← abs_of_nonneg hn_nn, ← abs_mul, abs_of_nonneg hn_nn,
        rpow_half_mul_rpow_neg_half hn1]; linarith
    have hterm1 : (n : ℝ) ^ (1 / 2 : ℝ) * ‖(θ_hat n ω - θ₀) +
        A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hrem_lt.le hn_nn).trans
        ((by ring : (n : ℝ) ^ (1 / 2 : ℝ) * ((ε / 4) * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|)) =
          (ε / 4) * ((n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|))) ▸
          ((mul_le_mul_of_nonneg_left hscale_rate hε4.le).trans_eq (by ring)))
    linarith
  have hY_lin := tendstoInDistribution_of_tendsto_measure_dist_ge hlin_CLT hY_meas hdist_tend
  have hmap : P'.map (linMap ∘ Z) = multivariateGaussian 0 (A⁻¹ * B * A⁻¹) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hlin_cont.measurable.aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hB L 0, map_zero, add_zero]
    have hsymm : A⁻¹.transpose = A⁻¹ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
    have hcov : L * B * L.transpose = A⁻¹ * B * A⁻¹ := by
      change (-A⁻¹) * B * (-A⁻¹).transpose = A⁻¹ * B * A⁻¹
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hsymm]
    rw [hcov]
  have hpm : (⟨P'.map (linMap ∘ Z), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) = ⟨P''.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap.trans hW.map_eq.symm)
  exact ⟨hY_lin.forall_aemeasurable, hW.aemeasurable, hpm ▸ hY_lin.tendsto⟩

/-- **Bartlett information-equality specialization for penalized $M$-estimators**: when `A = I₀`
and `B = I₀` with `I₀.PosDef`, `(n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀)` converges in
distribution to `multivariateGaussian 0 I₀⁻¹`. -/
theorem tendstoInDistribution_penalizedMEstimator_fisher
    {Ξ : Type*} {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : (n : ℕ) → Ω n → Fin n → Ξ}
    {ψ : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradPen : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℕ → ℝ} {I₀ : Matrix (Fin d) (Fin d) ℝ}
    {Θ U : Set (EuclideanSpace ℝ (Fin d))} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    {Dψ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Dpen : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)} {W : Ω'' → EuclideanSpace ℝ (Fin d)}
    (hI₀ : I₀.PosDef) (hθ₀_int : θ₀ ∈ interior Θ)
    (hU_open : IsOpen U) (hθ₀_U : θ₀ ∈ U)
    (hDψ_deriv : ∀ (n : ℕ) ω, ∀ θ ∈ U,
      HasFDerivAt (fun ϑ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) ϑ) (Dψ n ω θ) θ)
    (hgradPen : HasFDerivAt gradPen Dpen θ₀)
    (hDψ_unif : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ∃ θ ∈ U, ε ≤ ‖Dψ n ω θ - M θ‖}) atTop (𝓝 0))
    (hM_cont : ContinuousAt M θ₀)
    (hM_eq : M θ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) I₀)
    (hsqrt_lam : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) * lam n) atTop (𝓝 0))
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (P n).real {ω |
        ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
          ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 I₀) P')
    (hW : HasLaw W (multivariateGaussian 0 I₀⁻¹) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀))
      atTop W P P'' := by
  have hinv_eq : I₀⁻¹ * I₀ * I₀⁻¹ = I₀⁻¹ := by
    rw [Matrix.nonsing_inv_mul I₀ ((Matrix.isUnit_iff_isUnit_det I₀).mp hI₀.isUnit), Matrix.one_mul]
  exact tendstoInDistribution_penalizedMEstimator_sandwich hI₀ hI₀.posSemidef hθ₀_int
    hU_open hθ₀_U hDψ_deriv hgradPen hDψ_unif hM_cont hM_eq hsqrt_lam hθ_meas hθ_cons
    hZ_approx hCLT hZ (hinv_eq.symm ▸ hW)

end BahadurAndNormality

/-! ### 4. Active Two-Dimensional Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

private noncomputable def penWitnessA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]

private noncomputable def penWitnessB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 0], ![0, 9]]

private noncomputable def penWitnessRegMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 + t, 0], ![0, 3 + t]]

private noncomputable def penWitnessRegMatInv (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(2 + t)⁻¹, 0], ![0, (3 + t)⁻¹]]

private lemma posDef_penWitnessA : penWitnessA.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [penWitnessA], fun x hx ↦ ?_⟩
  have hval : star x ⬝ᵥ penWitnessA.mulVec x = 2 * x 0 ^ 2 + 3 * x 1 ^ 2 := by
    simp [penWitnessA, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hval]; by_contra! hle
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])

private lemma posSemidef_penWitnessB : penWitnessB.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [penWitnessB], fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ penWitnessB.mulVec x = 4 * x 0 ^ 2 + 9 * x 1 ^ 2 by
    simp [penWitnessB, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  positivity

private lemma penWitness_sandwich_eq_one :
    penWitnessA⁻¹ * penWitnessB * penWitnessA⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hinv : penWitnessA⁻¹ = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1 / 3]] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [penWitnessA, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [penWitnessB, Matrix.mul_apply, Fin.sum_univ_two]

private lemma penWitnessRegMat_mul_inv {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 2)) :
    (penWitnessRegMat t).toEuclideanLin ((penWitnessRegMatInv t).toEuclideanLin v) = v := by
  have h2 : (2 : ℝ) + t ≠ 0 := by linarith
  have h3 : (3 : ℝ) + t ≠ 0 := by linarith
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, penWitnessRegMat, penWitnessRegMatInv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_mul, zero_add]
    exact mul_inv_cancel_left₀ h2 (v.ofLp 0)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, penWitnessRegMat, penWitnessRegMatInv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_mul, zero_add]
    exact mul_inv_cancel_left₀ h3 (v.ofLp 1)

private lemma inner_penWitnessRegMat_nonneg {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪v, (penWitnessRegMat t).toEuclideanLin v⟫ := by
  rw [show ⟪v, (penWitnessRegMat t).toEuclideanLin v⟫ = (2 + t) * v 0 ^ 2 + (3 + t) * v 1 ^ 2 by
    simp [penWitnessRegMat, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, Fin.sum_univ_two]; ring]
  positivity

private lemma inner_penWitnessA_ge (v : EuclideanSpace ℝ (Fin 2)) :
    2 * ‖v‖ ^ 2 ≤ ⟪v, penWitnessA.toEuclideanLin v⟫ := by
  have hval : ⟪v, penWitnessA.toEuclideanLin v⟫ = 2 * v 0 ^ 2 + 3 * v 1 ^ 2 := by
    simp [penWitnessA, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct, Fin.sum_univ_two]; ring
  have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  rw [hval, hnorm]; nlinarith [sq_nonneg (v 1)]

private lemma penWitnessA_entry (i j : Fin 2) :
    penWitnessA i j = if i = j then if i = 0 then (2 : ℝ) else 3 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma penWitnessRegMat_entry (t : ℝ) (i j : Fin 2) :
    penWitnessRegMat t i j = if i = j then if i = 0 then 2 + t else 3 + t else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma penWitness_quad_identity (θ₀ u θs v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ((1 / 2 : ℝ) * ⟪(θs + v) - θ₀, penWitnessA.toEuclideanLin ((θs + v) - θ₀)⟫ -
      ⟪u, (θs + v) - θ₀⟫ + t * ((1 / 2 : ℝ) * ‖θs + v‖ ^ 2)) -
    ((1 / 2 : ℝ) * ⟪θs - θ₀, penWitnessA.toEuclideanLin (θs - θ₀)⟫ -
      ⟪u, θs - θ₀⟫ + t * ((1 / 2 : ℝ) * ‖θs‖ ^ 2)) =
    ⟪(penWitnessRegMat t).toEuclideanLin (θs - θ₀) - (u - t • θ₀), v⟫ +
      (1 / 2 : ℝ) * ⟪v, (penWitnessRegMat t).toEuclideanLin v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, penWitnessA_entry, penWitnessRegMat_entry,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  norm_num; ring

private lemma penWitness_invSqrt_norm_tendsto_zero (B : Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (multivariateGaussian 0 B).real
      {ω : EuclideanSpace ℝ (Fin 2) | c ≤ (n : ℝ) ^ (-1 / 2 : ℝ) * ‖ω‖}) atTop (𝓝 0) := by
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 B
  have hCLT : TendstoInDistribution
      (fun (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) ↦ √(n : ℝ) • ((n : ℝ) ^ (-1 / 2 : ℝ) • ω - 0))
      atTop id (fun _ ↦ P₀) P₀ := by
    refine ⟨fun _ ↦ by fun_prop, aemeasurable_id, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [show (fun ω : EuclideanSpace ℝ (Fin 2) ↦
        √(n : ℝ) • ((n : ℝ) ^ (-1 / 2 : ℝ) • ω - 0)) = id by
      ext ω; rw [sub_zero, smul_smul, Real.sqrt_eq_rpow, rpow_half_mul_rpow_neg_half hn, one_smul,
        id]]
  have ht := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hCLT hc
  refine ht.congr fun n ↦ ?_; congr 1; ext ω
  simp [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-- **Active two-dimensional non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**:
constructs an anisotropic Ridge-penalized quadratic $M$-estimator with `A = diag(2, 3)`,
`B = diag(4, 9)` (`A ≠ B`, `A⁻¹ * B * A⁻¹ = 1`), nonzero target `θ₀ = (1, -2)`, and positive
regularization `lam n = (n + 1)⁻¹`, verifying global minimizer existence, exact score equation
optimality, consistency in probability, the $O_P(n^{-1/2} + |\lambda_n|)$ Bahadur linear
expansion, and Huber sandwich normality to `multivariateGaussian 0 1`. -/
theorem exists_penalizedMEstimator_2d_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2))
        (ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (pen : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (gradPen : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (lam : ℕ → ℝ)
        (X : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → Fin n → EuclideanSpace ℝ (Fin 2))
        (θ_hat : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        θ₀ ≠ 0 ∧ A ≠ B ∧ A.PosDef ∧ B.PosSemidef ∧ (∀ n, 0 < lam n) ∧
        (∀ n ω, IsMinOn (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω))
          Set.univ (θ_hat n ω)) ∧
        (∀ n ω, penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω) = 0) ∧
        (∀ ε > 0, Tendsto (fun n : ℕ ↦ (multivariateGaussian 0 B).real
          {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0)) ∧
        (∀ ε > 0, Tendsto (fun n : ℕ ↦ (multivariateGaussian 0 B).real
          {ω | ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
            ‖(θ_hat n ω - θ₀) +
              A⁻¹.toEuclideanLin (penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ₀)‖})
          atTop (𝓝 0)) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • (θ_hat n ω - θ₀))
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ multivariateGaussian 0 B)
          (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let A := penWitnessA; let B := penWitnessB
  have hA_pd : A.PosDef := posDef_penWitnessA; have hB_psd : B.PosSemidef := posSemidef_penWitnessB
  have hAB_ne : A ≠ B := fun h ↦ by
    have h00 : A 0 0 = B 0 0 := congrFun (congrFun h 0) 0
    norm_num [A, B, penWitnessA, penWitnessB] at h00
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 B
  have _ : IsProbabilityMeasure P₀ := inferInstance
  let θ₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, -2]
  have hθ₀_ne : θ₀ ≠ 0 :=
    fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun θ ↦ (1 / 2 : ℝ) * ⟪θ - θ₀, A.toEuclideanLin (θ - θ₀)⟫
  let ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x θ ↦ Q θ - ⟪x, θ - θ₀⟫
  let pen : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x θ ↦ A.toEuclideanLin (θ - θ₀) - x
  let gradPen : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let lam : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hlam_pos (n : ℕ) : 0 < lam n := by dsimp [lam]; positivity
  have hlam_tend : Tendsto lam atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt_lam : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) * lam n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hlam_pos n).le) ?_ tendsto_rpow_neg_half_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [rpow_neg_half_eq_inv_sqrt, ← Real.sqrt_eq_rpow]
    refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.mpr hpos)
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne',
      show √(n : ℝ) * (√(n : ℝ) * lam n) = (n : ℝ) / ((n : ℝ) + 1) by
        dsimp [lam]; rw [← mul_assoc, Real.mul_self_sqrt hpos.le, mul_one_div]]
    exact (div_le_one (by positivity)).mpr (by linarith)
  let X : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun n ω _ ↦ (n : ℝ) ^ (-1 / 2 : ℝ) • ω
  let θ_hat : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    if n = 0 then 0 else
      θ₀ + (penWitnessRegMatInv (lam n)).toEuclideanLin ((n : ℝ) ^ (-1 / 2 : ℝ) • ω - lam n • θ₀)
  have h_emp_psi {n : ℕ} (hn : 1 ≤ n) (ω θ : EuclideanSpace ℝ (Fin 2)) :
      (n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ =
        A.toEuclideanLin (θ - θ₀) - (n : ℝ) ^ (-1 / 2 : ℝ) • ω := by
    simp only [X, ψ, Finset.sum_const, Finset.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
      inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_smul]
  have h_emp_rho {n : ℕ} (hn : 1 ≤ n) (ω ϑ : EuclideanSpace ℝ (Fin 2)) :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ρ (X n ω i) ϑ = Q ϑ - ⟪(n : ℝ) ^ (-1 / 2 : ℝ) • ω, ϑ - θ₀⟫ := by
    simp only [ρ, X, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]
  have hscore_eq {n : ℕ} (hn : 1 ≤ n) (ω θ : EuclideanSpace ℝ (Fin 2)) :
      penalizedScoreEquation ψ gradPen (lam n) (X n ω) θ =
        (penWitnessRegMat (lam n)).toEuclideanLin (θ - θ₀) -
          ((n : ℝ) ^ (-1 / 2 : ℝ) • ω - lam n • θ₀) := by
    rw [penalizedScoreEquation_apply, h_emp_psi hn]
    ext i; fin_cases i <;>
      simp [A, penWitnessA, penWitnessRegMat, gradPen, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_two] <;> ring
  have hscore_zero (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) :
      penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [θ_hat, penalizedScoreEquation_apply, gradPen]
    · have hhat_eq : θ_hat n ω = θ₀ + (penWitnessRegMatInv (lam n)).toEuclideanLin
          ((n : ℝ) ^ (-1 / 2 : ℝ) • ω - lam n • θ₀) := ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne'
      rw [hscore_eq hn, hhat_eq, add_sub_cancel_left,
        penWitnessRegMat_mul_inv (hlam_pos n).le, sub_self]
  have hmin (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) :
      IsMinOn (penalizedEmpiricalCriterion ρ pen (lam n) (X n ω)) Set.univ (θ_hat n ω) := by
    intro θ _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : θ_hat 0 ω = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [h0]; simp only [penalizedEmpiricalCriterion_apply, CharP.cast_eq_zero, inv_zero,
        Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add, pen, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (hlam_pos 0).le (mul_nonneg (by norm_num) (sq_nonneg _))
    · let θs := θ_hat n ω; let v := θ - θs
      have hθ_eq : θ = θs + v := by dsimp [v]; abel
      have hquad : penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θs + v) -
          penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θs =
          ⟪penalizedScoreEquation ψ gradPen (lam n) (X n ω) θs, v⟫ +
            (1 / 2 : ℝ) * ⟪v, (penWitnessRegMat (lam n)).toEuclideanLin v⟫ := by
        rw [penalizedEmpiricalCriterion_apply, penalizedEmpiricalCriterion_apply,
          h_emp_rho hn ω (θs + v), h_emp_rho hn ω θs, hscore_eq hn ω θs]
        exact penWitness_quad_identity θ₀ ((n : ℝ) ^ (-1 / 2 : ℝ) • ω) θs v (lam n)
      have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪v, (penWitnessRegMat (lam n)).toEuclideanLin v⟫ :=
        mul_nonneg (by norm_num) (inner_penWitnessRegMat_nonneg (hlam_pos n).le v)
      rw [hscore_zero n ω, inner_zero_left, zero_add] at hquad
      rw [hθ_eq]; exact sub_nonneg.mp (hquad ▸ hnn)
  have hQ_cont' : Continuous Q := continuous_const.mul ((continuous_id.sub
    continuous_const).inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp
      (continuous_id.sub continuous_const)))
  have hpen_cont : ContinuousOn pen Set.univ :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hpen_bdd : ∀ K ⊆ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact K → BddAbove (abs ∘ pen '' K) := fun K _ hK ↦
    (hK.image_of_continuousOn (hpen_cont.abs.mono (Set.subset_univ K))).bddAbove
  have hrho_cont : ∀ n ω (i : Fin n), ContinuousOn (ρ (X n ω i)) Set.univ := fun n ω _ ↦
    (hQ_cont'.sub (continuous_const.inner (continuous_id.sub continuous_const))).continuousOn
  have hQ_sep : IsWellSeparatedMaximizer (fun θ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ↦
      -Q θ.1) ⟨θ₀, Set.mem_univ θ₀⟩ := by
    rw [isWellSeparatedMaximizer_iff]; intro ε hε
    refine ⟨ε ^ 2, sq_pos_of_pos hε, fun θ hdist ↦ ?_⟩
    have hle : ε ≤ ‖θ.1 - θ₀‖ := by simpa [Subtype.dist_eq, dist_eq_norm] using hdist
    have hge := inner_penWitnessA_ge (θ.1 - θ₀)
    have hsq : ε ^ 2 ≤ ‖θ.1 - θ₀‖ ^ 2 := by nlinarith [norm_nonneg (θ.1 - θ₀)]
    change -Q θ.1 ≤ -Q θ₀ - ε ^ 2
    have hQ0 : Q θ₀ = 0 := by simp [Q]
    rw [hQ0]; dsimp [Q]; linarith
  have hunif : ∀ K ⊆ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), IsCompact K → ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ ↦ P₀.real {ω | c ≤ sSup ((fun θ ↦
        |(n : ℝ)⁻¹ * (∑ i : Fin n, ρ (X n ω i) θ) - Q θ|) '' K)}) atTop (𝓝 0) := by
    intro K _ hK c hc; rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp only [Set.image_empty, Real.sSup_empty]
      have hemp : {ω : EuclideanSpace ℝ (Fin 2) | c ≤ 0} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hc
      simp [hemp]
    · obtain ⟨R_K, _, hRK_sub⟩ := hK.isBounded.subset_ball_lt 0 0
      let R_tot : ℝ := R_K + ‖θ₀‖; have hRtot_pos : 0 < R_tot := by positivity
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (penWitness_invSqrt_norm_tendsto_zero B (c / R_tot) (div_pos hc hRtot_pos))
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
      refine (div_le_iff₀ hRtot_pos).mpr (hω.trans (csSup_le (hK_ne.image _) ?_))
      rintro _ ⟨θ, hθK, rfl⟩; simp only [h_emp_rho hn ω θ, sub_sub_cancel_left, abs_neg]
      have hcs := abs_real_inner_le_norm ((n : ℝ) ^ (-1 / 2 : ℝ) • ω) (θ - θ₀)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hcs
      have hnorm_θ : ‖θ - θ₀‖ ≤ R_tot := by
        have h1 : ‖θ‖ < R_K := by simpa [dist_eq_norm] using hRK_sub hθK
        linarith [norm_sub_le θ θ₀]
      exact hcs.trans (mul_le_mul_of_nonneg_left hnorm_θ (by positivity))
  have happrox : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ P₀.real {ω |
      c ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
        penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀}) atTop (𝓝 0) := by
    intro c hc
    have hemp (n : ℕ) : {ω | c ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) (θ_hat n ω) -
        penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (hle : c ≤ _) ↦
        hc.not_ge (hle.trans (sub_nonpos.mpr (hmin n ω (Set.mem_univ θ₀))))
    simp_rw [hemp, measureReal_empty]; exact tendsto_const_nhds
  have hcoerc : ∀ M : ℝ, ∃ R > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω |
      ¬ ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), R ≤ ‖θ‖ →
        M ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ}) atTop (𝓝 0) := by
    intro M; let R : ℝ := ‖θ₀‖ + max 2 M + 1; refine ⟨R, by positivity, ?_⟩
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (penWitness_invSqrt_norm_tendsto_zero B 1 zero_lt_one)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω ⊢
    by_contra! hω_lt; obtain ⟨θ, _, hR_le, hM_lt⟩ := hω
    have hpen_nn : 0 ≤ lam n * pen θ := mul_nonneg (hlam_pos n).le (by dsimp [pen]; positivity)
    have hcs : |⟪(n : ℝ) ^ (-1 / 2 : ℝ) • ω, θ - θ₀⟫| ≤ ‖θ - θ₀‖ := by
      have h1 := abs_real_inner_le_norm ((n : ℝ) ^ (-1 / 2 : ℝ) • ω) (θ - θ₀)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h1
      nlinarith [norm_nonneg (θ - θ₀)]
    have hinner_ge : -‖θ - θ₀‖ ≤ -⟪(n : ℝ) ^ (-1 / 2 : ℝ) • ω, θ - θ₀⟫ := by
      linarith [(abs_le.mp hcs).2]
    have hQ_ge : ‖θ - θ₀‖ ^ 2 ≤ Q θ := by dsimp [Q]; linarith [inner_penWitnessA_ge (θ - θ₀)]
    have hnorm_diff : max 2 M + 1 ≤ ‖θ - θ₀‖ := by
      have h1 : ‖θ‖ ≤ ‖θ - θ₀‖ + ‖θ₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (θ - θ₀) θ₀
      dsimp [R] at hR_le; linarith
    have hcrit_ge : M ≤ penalizedEmpiricalCriterion ρ pen (lam n) (X n ω) θ := by
      rw [penalizedEmpiricalCriterion_apply, h_emp_rho hn ω θ]
      have h2 : 2 ≤ ‖θ - θ₀‖ := le_trans (by linarith [le_max_left 2 M]) hnorm_diff
      have hM1 : M + 1 ≤ ‖θ - θ₀‖ := le_trans (by linarith [le_max_right 2 M]) hnorm_diff
      nlinarith [sq_nonneg (‖θ - θ₀‖ - 1)]
    linarith
  have hθ_cons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_penalizedMEstimator_of_stochasticallyCoercive
      isClosed_univ (Set.mem_univ θ₀) (fun _ _ ↦ Set.mem_univ _) hrho_cont hQ_cont'.continuousOn
      hQ_sep hunif hlam_tend hpen_bdd happrox hcoerc hε
  let Dψ : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun n _ _ ↦ if n = 0 then 0 else Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hDψ_eq {n : ℕ} (hn : 1 ≤ n) (ω θ : EuclideanSpace ℝ (Fin 2)) :
      Dψ n ω θ = Matrix.toEuclideanCLM (𝕜 := ℝ) A :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hn)
  have hDψ_deriv : ∀ (n : ℕ) ω, ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      HasFDerivAt (fun ϑ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) ϑ) (Dψ n ω θ) θ := by
    intro n ω θ _; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Dψ, ↓reduceIte, CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty,
        Finset.sum_empty, smul_zero]; exact hasFDerivAt_const 0 θ
    · have hfn : (fun ϑ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) ϑ) =
          fun ϑ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A ϑ -
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A θ₀ + (n : ℝ) ^ (-1 / 2 : ℝ) • ω) := by
        funext ϑ; rw [h_emp_psi hn ω ϑ, map_sub, ← Matrix.toEuclideanCLM_apply A ϑ,
          ← Matrix.toEuclideanCLM_apply A θ₀, sub_sub]
      rw [hfn, hDψ_eq hn ω θ]
      exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt (x := θ)).sub_const _
  have hDψ_unif : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω |
      ∃ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ ‖Dψ n ω θ - M θ‖}) atTop (𝓝 0) := by
    intro ε hε; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hemp : {ω : EuclideanSpace ℝ (Fin 2) |
        ∃ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ε ≤ ‖Dψ n ω θ - M θ‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨θ, _, hle⟩ ↦ by
        rw [hDψ_eq hn ω θ, show M θ = Matrix.toEuclideanCLM (𝕜 := ℝ) A from rfl,
          sub_self, norm_zero] at hle; exact not_lt_of_ge hle hε
    change 0 = _; rw [hemp, measureReal_empty]
  have hZ_approx : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω |
      ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
        ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖}) atTop (𝓝 0) := by
    intro ε hε; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hτ_pos : 0 < (n : ℝ) ^ (-1 / 2 : ℝ) + |lam n| :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (abs_nonneg _)
    have hemp : {ω : EuclideanSpace ℝ (Fin 2) | ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤
        ‖penalizedScoreEquation ψ gradPen (lam n) (X n ω) (θ_hat n ω)‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (hle : ε * ((n : ℝ) ^ (-1 / 2 : ℝ) + |lam n|) ≤ _) ↦ by
        rw [hscore_zero n ω, norm_zero] at hle; exact not_lt_of_ge hle (mul_pos hε hτ_pos)
    change 0 = _; rw [hemp, measureReal_empty]
  have hCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀))
      atTop (fun ω ↦ -ω) (fun _ ↦ P₀) P₀ :=
    ⟨fun n ↦ by
      rw [show (fun ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀)) =
          fun ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ •
            (n • (A.toEuclideanLin (θ₀ - θ₀) - (n : ℝ) ^ (-1 / 2 : ℝ) • ω))) by
        funext ω; simp only [X, ψ, Finset.sum_const, Finset.card_fin]]
      fun_prop,
    measurable_neg.aemeasurable, tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [show (fun ω ↦ (n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀)) =
          fun ω ↦ -ω by
        funext ω; rw [h_emp_psi hn ω θ₀, sub_self, map_zero, zero_sub, smul_neg, smul_smul,
          rpow_half_mul_rpow_neg_half hn, one_smul]])⟩
  have hZ_law : HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ -ω) (multivariateGaussian 0 B) P₀ :=
    ⟨measurable_neg.aemeasurable, by
      rw [show (fun ω : EuclideanSpace ℝ (Fin 2) ↦ -ω) =
          fun x ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x + 0 by funext ω; ext i; simp,
        TauCeti.Probability.map_affine_multivariateGaussian 0 hB_psd (-1) 0, map_zero, add_zero,
        Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg,
        Matrix.mul_one, neg_neg]⟩
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (A⁻¹ * B * A⁻¹))
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    penWitness_sandwich_eq_one ▸ HasLaw.id
  have htight : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, P₀.real {ω |
        K ≤ ‖(n : ℝ) ^ (1 / 2 : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ψ (X n ω i) θ₀)‖} < η := fun η hη ↦
    let ⟨K, hK1, hev⟩ := hCLT.exists_eventually_measureReal_norm_ge_lt hη
    ⟨K, zero_lt_one.trans_le hK1, hev⟩
  have hθ_meas : ∀ n : ℕ, AEMeasurable (θ_hat n) P₀ := fun n ↦ match n with
    | 0 => by simp only [θ_hat, ↓reduceIte]; exact aemeasurable_const
    | n + 1 => by
      rw [show θ_hat (n + 1) = fun ω ↦ θ₀ + (penWitnessRegMatInv (lam (n + 1))).toEuclideanLin
          (((n + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) • ω - lam (n + 1) • θ₀) by
        funext ω; simp [θ_hat]]
      fun_prop
  have hθ₀_int : θ₀ ∈ interior (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [interior_univ]; exact Set.mem_univ θ₀
  exact ⟨hnt, A, B, θ₀, ρ, pen, ψ, gradPen, lam, X, θ_hat, hθ₀_ne, hAB_ne, hA_pd, hB_psd,
    hlam_pos, hmin, hscore_zero, hθ_cons,
    (tendsto_penalizedZEstimator_bahadur_rate ((Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit)
      hθ₀_int isOpen_univ (Set.mem_univ θ₀) hDψ_deriv (hasFDerivAt_id θ₀) hDψ_unif
      continuousAt_const rfl hlam_tend hθ_cons hZ_approx htight).1,
    tendstoInDistribution_penalizedMEstimator_sandwich hA_pd hB_psd hθ₀_int isOpen_univ
      (Set.mem_univ θ₀) hDψ_deriv (hasFDerivAt_id θ₀) hDψ_unif continuousAt_const rfl hsqrt_lam
      hθ_meas hθ_cons hZ_approx hCLT hZ_law hW_law⟩

end NonVacuityWitness

end ProbabilityTheory

end
