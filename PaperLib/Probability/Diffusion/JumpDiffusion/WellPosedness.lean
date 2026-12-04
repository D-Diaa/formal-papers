module

public import PaperLib.Probability.Diffusion.JumpDiffusion.Defs

import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow

/-!
# Markov Cylinder Laws, Fast-Scale Law Equivalence, and Base Witnesses for Symmetric Jump SDEs

Multi-time Markov cylinder law characterization and deterministic $\nu = 0$ / $\alpha \ge 2$
witnesses for Euclidean jump-diffusion stochastic differential equations driven by symmetric
pure-jump Lévy processes:

1. **Multi-time Markov cylinder law (`markovChainFrom`, `HasMarkovFDD`)**:
   recursive semigroup cylinder integration along ordered `ℝ≥0` time tuples, invariance under
   fast-time rescaling $t \mapsto t / \varepsilon$ (`HasMarkovFDD.timeRescale`), and equality of
   arbitrary finite-dimensional distributions from semigroup equality via joint characteristic
   functions on $\ell^2$-products and finite order-isomorphism reindexing
   (`fdd_map_eq_of_hasMarkovFDD_of_semigroup_eq`).
2. **Unconditional $\nu = 0$ ODE uniqueness, `HasMarkovFDD` base case, and sharpness witnesses**
   (proved under standard Lean axioms):
   every symmetric jump-SDE realization at $\nu = 0$ with Lipschitz drift coincides pathwise almost
   surely with `pathwiseFlow`, has deterministic Dirac transition kernels, and satisfies
   `HasMarkovFDD`, yielding unconditional existence and semigroup uniqueness at $\nu = 0$
   (`exists_isSymmetricJumpSDERealization_markovFDD_zero_levyMeasure`,
   `isSymmetricJumpSDERealization_semigroup_eq_zero_levyMeasure`), distinct transition semigroups
   for distinct constant drifts (`not_semigroup_eq_of_distinct_drift_zero_levyMeasure`), and
   non-existence of realizations for $\nu_{\alpha, c}$ when $\alpha \ge 2$
   (`not_exists_isSymmetricJumpSDERealization_of_two_le_isotropicStableLevyMeasure`).

## Main declarations

* `PaperLib.ProbabilityTheory.markovChainFrom`, `PaperLib.ProbabilityTheory.markovChainFrom_zero`,
  `PaperLib.ProbabilityTheory.markovChainFrom_succ`,
  `PaperLib.ProbabilityTheory.markovChainFrom_congr_semigroup`,
  `PaperLib.ProbabilityTheory.markovChainFrom_timeRescale`.
* `PaperLib.ProbabilityTheory.HasMarkovFDD`, `PaperLib.ProbabilityTheory.hasMarkovFDD_def`,
  `PaperLib.ProbabilityTheory.hasMarkovFDD_iff`,
  `PaperLib.ProbabilityTheory.HasMarkovFDD.cylinder_integral`,
  `PaperLib.ProbabilityTheory.HasMarkovFDD.timeRescale`,
  `PaperLib.ProbabilityTheory.fdd_map_eq_of_hasMarkovFDD_of_semigroup_eq`.
* `PaperLib.ProbabilityTheory.exists_isSymmetricJumpSDERealization_markovFDD_zero_levyMeasure`,
  `PaperLib.ProbabilityTheory.isSymmetricJumpSDERealization_semigroup_eq_zero_levyMeasure`,
  `PaperLib.ProbabilityTheory.not_semigroup_eq_of_distinct_drift_zero_levyMeasure`,
  `not_exists_isSymmetricJumpSDERealization_of_two_le_isotropicStableLevyMeasure`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Multi-time Markov cylinder law and finite-dimensional distribution uniqueness -/

section MarkovFDD

/-- Recursive complex cylinder expectation along an ordered time tuple `t : Fin m → ℝ≥0` starting
from previous time `sPrev : ℝ≥0` and state `x : EuclideanSpace ℝ (Fin d)` under a transition
family `P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))`. -/
def markovChainFrom {d : ℕ}
    (P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    ∀ (m : ℕ), ℝ≥0 → EuclideanSpace ℝ (Fin d) → (Fin m → ℝ≥0) →
      (Fin m → EuclideanSpace ℝ (Fin d) → ℂ) → ℂ
  | 0, _, _, _, _ => 1
  | m + 1, sPrev, x, t, g =>
    ∫ z, g 0 z *
      markovChainFrom P m (t 0) z (fun j ↦ t j.succ) (fun j ↦ g j.succ) ∂(P (t 0 - sPrev) x)

/-- Base case `m = 0` of `PaperLib.ProbabilityTheory.markovChainFrom`. -/
@[simp, grind =]
theorem markovChainFrom_zero {d : ℕ}
    (P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (sPrev : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (t : Fin 0 → ℝ≥0)
    (g : Fin 0 → EuclideanSpace ℝ (Fin d) → ℂ) :
    markovChainFrom P 0 sPrev x t g = 1 := by rfl

/-- Recursive step `m + 1` of `PaperLib.ProbabilityTheory.markovChainFrom`. -/
@[simp, grind =]
theorem markovChainFrom_succ {d : ℕ}
    (P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (sPrev : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (t : Fin (m + 1) → ℝ≥0)
    (g : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℂ) :
    markovChainFrom P (m + 1) sPrev x t g =
      ∫ z, g 0 z *
        markovChainFrom P m (t 0) z (fun j ↦ t j.succ) (fun j ↦ g j.succ) ∂(P (t 0 - sPrev) x) := by
  rfl

/-- `markovChainFrom` depends on `P` only pointwise on `ℝ≥0`. -/
theorem markovChainFrom_congr_semigroup {d : ℕ}
    {P₁ P₂ : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ r : ℝ≥0, P₁ r = P₂ r) :
    ∀ (m : ℕ) (sPrev : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ≥0)
      (g : Fin m → EuclideanSpace ℝ (Fin d) → ℂ),
      markovChainFrom P₁ m sPrev x t g = markovChainFrom P₂ m sPrev x t g
  | 0, _, _, _, _ => rfl
  | m + 1, sPrev, x, t, g => by
    simp only [markovChainFrom_succ, hP (t 0 - sPrev)]
    congr 1; ext z; congr 1
    exact markovChainFrom_congr_semigroup hP m (t 0) z (fun j ↦ t j.succ) (fun j ↦ g j.succ)

/-- Exact time-rescaling identity for `markovChainFrom` under `r ↦ r / cε` (`cε : ℝ≥0`). -/
theorem markovChainFrom_timeRescale {d : ℕ}
    (P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (cε : ℝ≥0) :
    ∀ (m : ℕ) (sPrev : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ≥0)
      (g : Fin m → EuclideanSpace ℝ (Fin d) → ℂ),
      markovChainFrom (fun r ↦ P (r / cε)) m sPrev x t g =
        markovChainFrom P m (sPrev / cε) x (fun i ↦ t i / cε) g
  | 0, _, _, _, _ => rfl
  | m + 1, sPrev, x, t, g => by
    have hdiv : (t 0 - sPrev) / cε = t 0 / cε - sPrev / cε := by
      simp only [div_eq_mul_inv, tsub_mul]
    simp only [markovChainFrom_succ, hdiv]
    congr 1; ext z; congr 1
    exact markovChainFrom_timeRescale P cε m (t 0) z (fun j ↦ t j.succ) (fun j ↦ g j.succ)

/-- **Multi-time Markov cylinder law**: for every initial state `y`, finite horizon length `k`,
monotone time tuple `t 0 ≤ … ≤ t (k - 1)` in `ℝ≥0`, and bounded Borel complex test functions
`g 0, …, g (k - 1)`, the product expectation `∫ ω, ∏ i, g i (Y y (t i) ω) ∂μ` equals the iterated
Markov semigroup integral `markovChainFrom P k 0 y t g`. -/
def HasMarkovFDD {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : Fin k → ℝ≥0), Monotone t →
    ∀ (g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ i, Measurable (g i)) → (∀ i, ∃ M ≥ 0, ∀ z, ‖g i z‖ ≤ M) →
      ∫ ω, (∏ i : Fin k, g i (Y y (t i) ω)) ∂μ = markovChainFrom P k 0 y t g

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.HasMarkovFDD`. -/
theorem hasMarkovFDD_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    HasMarkovFDD μ P Y =
      (∀ (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : Fin k → ℝ≥0), Monotone t →
        ∀ (g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ),
          (∀ i, Measurable (g i)) → (∀ i, ∃ M ≥ 0, ∀ z, ‖g i z‖ ≤ M) →
          ∫ ω, (∏ i : Fin k, g i (Y y (t i) ω)) ∂μ = markovChainFrom P k 0 y t g) := by rfl

/-- Defining equivalence for `PaperLib.ProbabilityTheory.HasMarkovFDD`. -/
@[grind =]
theorem hasMarkovFDD_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    HasMarkovFDD μ P Y ↔
      ∀ (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : Fin k → ℝ≥0), Monotone t →
        ∀ (g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ),
          (∀ i, Measurable (g i)) → (∀ i, ∃ M ≥ 0, ∀ z, ‖g i z‖ ≤ M) →
          ∫ ω, (∏ i : Fin k, g i (Y y (t i) ω)) ∂μ = markovChainFrom P k 0 y t g := Iff.rfl

/-- Cylinder expectation projection of `HasMarkovFDD`. -/
theorem HasMarkovFDD.cylinder_integral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasMarkovFDD μ P Y) (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) {t : Fin k → ℝ≥0}
    (ht : Monotone t) {g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hgm : ∀ i, Measurable (g i))
    (hgb : ∀ i, ∃ M ≥ 0, ∀ z, ‖g i z‖ ≤ M) :
    ∫ ω, (∏ i : Fin k, g i (Y y (t i) ω)) ∂μ = markovChainFrom P k 0 y t g :=
  h y k t ht g hgm hgb

/-- Invariance of `HasMarkovFDD` under fast-time rescaling `t ↦ t / cε` (`cε : ℝ≥0`). -/
theorem HasMarkovFDD.timeRescale {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasMarkovFDD μ P Y) (cε : ℝ≥0) :
    HasMarkovFDD μ (fun t ↦ P (t / cε)) (fun y t ω ↦ Y y (t / cε) ω) := by
  intro y k t ht g hgm hgb
  rw [markovChainFrom_timeRescale, zero_div]
  exact h y k (fun i ↦ t i / cε) (fun _ _ hij ↦ div_le_div_of_nonneg_right (ht hij) zero_le)
    g hgm hgb

private lemma charFun_map_toLp_eq_markovChainFrom {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ y (t : ℝ≥0), Measurable (Y y t))
    (hfdd : HasMarkovFDD μ P Y) (y : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {t : Fin k → ℝ≥0} (ht : Monotone t)
    (ξ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))) :
    charFun ((μ.map (fun ω (i : Fin k) ↦ Y y (t i) ω)).map
      (MeasurableEquiv.toLp 2 (Fin k → EuclideanSpace ℝ (Fin d)))) ξ =
      markovChainFrom P k 0 y t
        (fun i z ↦ Complex.exp ((⟪z, ξ i⟫_ℝ : ℂ) * Complex.I)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ : Ω → (Fin k → E) := fun ω i ↦ Y y (t i) ω
  let e := MeasurableEquiv.toLp 2 (Fin k → E)
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ hY y (t i)
  have hcont : Continuous (fun x : PiLp 2 (fun _ : Fin k ↦ E) ↦
      Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) := by fun_prop
  rw [Measure.map_map e.measurable hΦ, charFun_apply,
    integral_map (e.measurable.comp hΦ).aemeasurable hcont.aestronglyMeasurable]
  have hprod : ∀ ω : Ω,
      Complex.exp ((⟪(e ∘ Φ) ω, ξ⟫_ℝ : ℂ) * Complex.I) =
        ∏ i : Fin k, Complex.exp ((⟪Y y (t i) ω, ξ i⟫_ℝ : ℂ) * Complex.I) := fun ω ↦ by
    dsimp only [Function.comp_apply]
    rw [MeasurableEquiv.coe_toLp, PiLp.inner_apply]
    simp only [Φ, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      real_inner_comm (ξ _)]
  simp_rw [hprod]
  exact hfdd y k t ht (fun i z ↦ Complex.exp ((⟪z, ξ i⟫_ℝ : ℂ) * Complex.I))
    (fun i ↦ (by fun_prop : Continuous fun z : E ↦
      Complex.exp ((⟪z, ξ i⟫_ℝ : ℂ) * Complex.I)).measurable)
    (fun i ↦ ⟨1, zero_le_one, fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le⟩)

private lemma fdd_map_eq_of_monotone {d : ℕ}
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {Ω₂ : Type*} [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P₁ P₂ : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {Y₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {Y₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hY₁ : ∀ y (t : ℝ≥0), Measurable (Y₁ y t))
    (hY₂ : ∀ y (t : ℝ≥0), Measurable (Y₂ y t))
    (hfdd₁ : HasMarkovFDD μ₁ P₁ Y₁) (hfdd₂ : HasMarkovFDD μ₂ P₂ Y₂)
    (hP : ∀ t : ℝ≥0, P₁ t = P₂ t)
    (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) {t : Fin k → ℝ≥0} (ht : Monotone t) :
    μ₁.map (fun ω (i : Fin k) ↦ Y₁ y (t i) ω) =
      μ₂.map (fun ω (i : Fin k) ↦ Y₂ y (t i) ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := MeasurableEquiv.toLp 2 (Fin k → E)
  have hΦ₁ : Measurable (fun ω (i : Fin k) ↦ Y₁ y (t i) ω) :=
    Measurable.of_eval fun i ↦ hY₁ y (t i)
  have hΦ₂ : Measurable (fun ω (i : Fin k) ↦ Y₂ y (t i) ω) :=
    Measurable.of_eval fun i ↦ hY₂ y (t i)
  have : IsProbabilityMeasure (μ₁.map (fun ω (i : Fin k) ↦ Y₁ y (t i) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hΦ₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ₂.map (fun ω (i : Fin k) ↦ Y₂ y (t i) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hΦ₂.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((μ₁.map (fun ω (i : Fin k) ↦ Y₁ y (t i) ω)).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((μ₂.map (fun ω (i : Fin k) ↦ Y₂ y (t i) ω)).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine e.map_measurableEquiv_injective <| Measure.ext_of_charFun <| funext fun ξ ↦ ?_
  rw [charFun_map_toLp_eq_markovChainFrom hY₁ hfdd₁ y k ht ξ,
    charFun_map_toLp_eq_markovChainFrom hY₂ hfdd₂ y k ht ξ]
  exact markovChainFrom_congr_semigroup hP k 0 y t _

/-- **Finite-dimensional distribution equality from `HasMarkovFDD` and semigroup equality**:
if two measurable stochastic flows `Y₁` and `Y₂` on probability spaces `(Ω₁, μ₁)` and `(Ω₂, μ₂)`
satisfy `HasMarkovFDD μ₁ P₁ Y₁` and `HasMarkovFDD μ₂ P₂ Y₂` with `P₁ t = P₂ t` for all `t : ℝ≥0`,
then for every initial state `y`, every arity `k : ℕ`, and every (not necessarily monotone) time
tuple `t : Fin k → ℝ≥0`, `(Y₁ y (t i))_{i : Fin k}` under `μ₁` and `(Y₂ y (t i))_{i : Fin k}` under
`μ₂` have identical joint laws on `Fin k → ℝ^d`. -/
theorem fdd_map_eq_of_hasMarkovFDD_of_semigroup_eq {d : ℕ}
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {Ω₂ : Type*} [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P₁ P₂ : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {Y₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {Y₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hY₁ : ∀ y (t : ℝ≥0), Measurable (Y₁ y t))
    (hY₂ : ∀ y (t : ℝ≥0), Measurable (Y₂ y t))
    (hfdd₁ : HasMarkovFDD μ₁ P₁ Y₁) (hfdd₂ : HasMarkovFDD μ₂ P₂ Y₂)
    (hP : ∀ t : ℝ≥0, P₁ t = P₂ t)
    (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : Fin k → ℝ≥0) :
    μ₁.map (fun ω (i : Fin k) ↦ Y₁ y (t i) ω) =
      μ₂.map (fun ω (i : Fin k) ↦ Y₂ y (t i) ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Finset ℝ≥0 := Finset.univ.image t
  let o : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let s : Fin S.card → ℝ≥0 := fun j ↦ (o j : ℝ≥0)
  have hs_mono : Monotone s := fun _ _ hij ↦ o.monotone hij
  have h_ord := fdd_map_eq_of_monotone hY₁ hY₂ hfdd₁ hfdd₂ hP y S.card hs_mono
  let π : (Fin S.card → E) → (Fin k → E) :=
    fun v i ↦ v (o.symm ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩)
  have hπ : Measurable π := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp₁ : (fun ω (i : Fin k) ↦ Y₁ y (t i) ω) = π ∘ (fun ω j ↦ Y₁ y (s j) ω) := by
    ext ω i; dsimp only [Function.comp_apply, π, s]; rw [o.apply_symm_apply]
  have hcomp₂ : (fun ω (i : Fin k) ↦ Y₂ y (t i) ω) = π ∘ (fun ω j ↦ Y₂ y (s j) ω) := by
    ext ω i; dsimp only [Function.comp_apply, π, s]; rw [o.apply_symm_apply]
  rw [hcomp₁, ← Measure.map_map hπ (Measurable.of_eval fun j ↦ hY₁ y (s j)),
    h_ord, Measure.map_map hπ (Measurable.of_eval fun j ↦ hY₂ y (s j)), ← hcomp₂]

end MarkovFDD

/-! ### 2. Unmarked witnesses (under standard Lean axioms) at $\nu = 0$ and $\alpha \ge 2$ -/

section StandardAxiomWitnesses

private lemma ae_zero_count_of_zero_levyMeasure {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))} {μ : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N 0 μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, N ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ) = 0 := by
  refine ae_all_iff.mpr fun n ↦ hN.isPoisson.ae_eq_zero ?_
  rw [Measure.prod_prod]; simp

private lemma euclideanCompensatedPoissonIntegral_zero_levyMeasure_ae {d : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))} {μ : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N 0 μ)
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ 0 μ H) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, euclideanCompensatedPoissonIntegral ℱ N 0 μ H t ω = 0 := by
  have : IsProbabilityMeasure μ := hN.isProbabilityMeasure
  have hsq : ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N 0 μ H t ω‖ ^ 2 ∂μ = 0 := by
    rw [integral_norm_sq_euclideanCompensatedPoissonIntegral hN hH t, Measure.prod_zero,
      integral_zero_measure]
  have hint : Integrable (fun ω ↦ ‖euclideanCompensatedPoissonIntegral ℱ N 0 μ H t ω‖ ^ 2) μ :=
    ((memLp_euclideanCompensatedPoissonIntegral hN hH t).norm).integrable_sq
  have hae : (fun ω ↦ ‖euclideanCompensatedPoissonIntegral ℱ N 0 μ H t ω‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _) hint).mp hsq
  filter_upwards [hae] with ω hω
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)

private lemma ae_eq_pathwiseFlow_of_zero_levyMeasure {d : ℕ} {K : ℝ≥0} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith K f) (h : IsSymmetricJumpSDERealization 0 f δ μ ℱ L N Y)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, Y y t ω = pathwiseFlow f (fun _ ↦ 0) y (t : ℝ) := by
  have hN := h.driver.isFilteredPoissonRandomMeasure
  let coeQ : {q : ℚ // 0 ≤ q} → ℝ≥0 := fun q ↦ ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩
  have hcomp_q : ∀ q : {q : ℚ // 0 ≤ q}, ∀ᵐ ω ∂μ,
      euclideanCompensatedPoissonIntegral ℱ N 0 μ (jumpSDESmallIntegrand δ Y y 1)
        (coeQ q) ω = 0 := fun q ↦
    euclideanCompensatedPoissonIntegral_zero_levyMeasure_ae hN
      (h.flow.integrable_small y zero_lt_one) (coeQ q)
  have hdrift_n : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      IntegrableOn (fun s : ℝ ↦ f (Y y s.toNNReal ω)) (Set.Icc 0 ((n : ℝ≥0) : ℝ)) volume :=
    ae_all_iff.mpr fun n ↦ h.flow.integrableOn_drift_ae y (n : ℝ≥0)
  have hY_q : ∀ᵐ ω ∂μ, ∀ q : {q : ℚ // 0 ≤ q},
      Y y (coeQ q) ω = y + (∫ s in Set.Icc (0 : ℝ) ((coeQ q : ℝ≥0) : ℝ), f (Y y s.toNNReal ω)) +
        jumpSDEJumpIntegral ℱ N 0 μ δ Y y (coeQ q) ω :=
    ae_all_iff.mpr fun q ↦ h.flow.ae_eq_integral y (coeQ q)
  filter_upwards [ae_zero_count_of_zero_levyMeasure hN, ae_all_iff.mpr hcomp_q,
    hdrift_n, hY_q] with ω hN0 hcomp hdrift hYq
  have hq_ode : ∀ q : {q : ℚ // 0 ≤ q},
      Y y (coeQ q) ω = y + ∫ s in Set.Icc (0 : ℝ) ((coeQ q : ℝ≥0) : ℝ), f (Y y s.toNNReal ω) := by
    intro q
    obtain ⟨n, hn⟩ := exists_nat_ge (coeQ q : ℝ)
    have hqn : coeQ q ≤ (n : ℝ≥0) := by exact_mod_cast hn
    have hrest : (N ω).restrict (Set.Ioc 0 (coeQ q) ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ) = 0 := by
      refine Measure.restrict_eq_zero.mpr (le_antisymm ?_ zero_le)
      rw [← hN0 n]
      exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hqn) (Set.subset_univ _))
    rw [hYq q, jumpSDEJumpIntegral_apply, hcomp q, hrest, integral_zero_measure, add_zero,
      add_zero]
  have h_ode : ∀ t : ℝ≥0,
      Y y t ω = y + ∫ s in Set.Icc (0 : ℝ) (t : ℝ), f (Y y s.toNNReal ω) := fun t ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    have h_prim : ContinuousOn
        (fun r : ℝ ↦ y + ∫ s in Set.Icc (0 : ℝ) r, f (Y y s.toNNReal ω))
        (Set.Icc 0 (n : ℝ)) := by
      have hint : IntegrableOn (fun s : ℝ ↦ f (Y y s.toNNReal ω)) (Set.Icc 0 (n : ℝ)) volume := by
        simpa using hdrift n
      exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_Icc hint)
    have hex : ∀ k : ℕ, ∃ q : ℚ,
        (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < min (n : ℝ) ((t : ℝ) + 1 / ((k : ℝ) + 1)) := fun k ↦
      exists_rat_btwn (lt_min hn (lt_add_of_pos_right (t : ℝ) (by positivity)))
    choose q hq using hex
    let u : ℕ → ℝ≥0 := fun k ↦ ⟨(q k : ℝ), (NNReal.coe_nonneg t).trans (hq k).1.le⟩
    have hu_mem : ∀ k : ℕ, (u k : ℝ) ∈ Set.Icc 0 (n : ℝ) := fun k ↦
      ⟨NNReal.coe_nonneg _, ((hq k).2.trans_le (min_le_left _ _)).le⟩
    have hu_real : Tendsto (fun k : ℕ ↦ (u k : ℝ)) atTop (𝓝 (t : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun k ↦ (hq k).1.le) (fun k ↦ ((hq k).2.trans_le (min_le_right _ _)).le)
    have hu_gt : Tendsto u atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (NNReal.tendsto_coe.mp hu_real)
        (Eventually.of_forall fun k ↦ NNReal.coe_lt_coe.mp (hq k).1)
    have hlim_Y := ((h.flow.isCadlag_Y y ω).isRightContinuous t).tendsto.comp hu_gt
    have hlim_int : Tendsto
        (fun k ↦ y + ∫ s in Set.Icc (0 : ℝ) (u k : ℝ), f (Y y s.toNNReal ω)) atTop
        (𝓝 (y + ∫ s in Set.Icc (0 : ℝ) (t : ℝ), f (Y y s.toNNReal ω))) :=
      (h_prim.continuousWithinAt ⟨NNReal.coe_nonneg t, hn.le⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu_real, Eventually.of_forall hu_mem⟩)
    have heq_seq : (fun k ↦ Y y (u k) ω) =
        fun k ↦ y + ∫ s in Set.Icc (0 : ℝ) (u k : ℝ), f (Y y s.toNNReal ω) := funext fun k ↦ by
      let q₀ : {q : ℚ // 0 ≤ q} :=
        ⟨q k, by exact_mod_cast (NNReal.coe_nonneg t).trans (hq k).1.le⟩
      have hqu : coeQ q₀ = u k := by ext; rfl
      simpa [hqu] using hq_ode q₀
    change Tendsto (fun k ↦ Y y (u k) ω) atTop _ at hlim_Y
    rw [heq_seq] at hlim_Y
    exact tendsto_nhds_unique hlim_Y hlim_int
  intro t
  have hint_t : IntegrableOn (fun s : ℝ ↦ f (Y y s.toNNReal ω)) (Set.Icc 0 (t : ℝ)) volume := by
    obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
    have hn_int : IntegrableOn (fun s : ℝ ↦ f (Y y s.toNNReal ω)) (Set.Icc 0 (n : ℝ)) volume := by
      simpa using hdrift n
    exact hn_int.mono_set (Set.Icc_subset_Icc_right hn)
  have hcont_on : ContinuousOn (fun s : ℝ ↦ Y y s.toNNReal ω) (Set.Icc 0 (t : ℝ)) :=
    ((continuousOn_const (c := y)).add
      (intervalIntegral.continuousOn_primitive_Icc hint_t)).congr fun s hs ↦ by
        rw [h_ode s.toNNReal, Real.coe_toNNReal _ hs.1]; rfl
  have hsol : SolvesAdditiveIntegralEqOn (t : ℝ) f (fun _ ↦ 0) y (fun s ↦ Y y s.toNNReal ω) := by
    refine solvesAdditiveIntegralEqOn_iff.mpr ⟨hcont_on, fun s hs ↦ ?_⟩
    rw [h_ode s.toNNReal, Real.coe_toNNReal _ hs.1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.1, sub_self, add_zero]
  simpa [Real.toNNReal_coe] using
    eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hf continuous_const hsol
      ⟨NNReal.coe_nonneg t, le_rfl⟩

private lemma markovChainFrom_eq_prod_pathwiseFlow {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : LipschitzWith K f)
    {P : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ x (r : ℝ≥0), P r x = Measure.dirac (pathwiseFlow f (fun _ ↦ 0) x (r : ℝ))) :
    ∀ (m : ℕ) (sPrev : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) {t : Fin m → ℝ≥0},
      (∀ i, sPrev ≤ t i) → Monotone t →
      ∀ {g : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}, (∀ i, Measurable (g i)) →
      markovChainFrom P m sPrev x t g =
        ∏ i : Fin m, g i (pathwiseFlow f (fun _ ↦ 0) x ((t i - sPrev : ℝ≥0) : ℝ))
  | 0, _, _, _, _, _, _, _ => by simp
  | m + 1, sPrev, x, t, hs, ht, g, hg => by
    let w0 : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
    have hw0 : Continuous w0 := continuous_const
    rw [markovChainFrom_succ, hP x (t 0 - sPrev)]
    have hih : ∀ z,
        markovChainFrom P m (t 0) z (fun j ↦ t j.succ) (fun j ↦ g j.succ) =
          ∏ j : Fin m, g j.succ (pathwiseFlow f w0 z ((t j.succ - t 0 : ℝ≥0) : ℝ)) := fun z ↦
      markovChainFrom_eq_prod_pathwiseFlow hf hP m (t 0) z
        (fun j ↦ ht (Fin.zero_le j.succ))
        (fun _ _ hij ↦ ht (Fin.succ_le_succ_iff.mpr hij))
        (fun j ↦ hg j.succ)
    simp_rw [hih]
    have hmeas : Measurable (fun z ↦ g 0 z *
        ∏ j : Fin m, g j.succ (pathwiseFlow f w0 z ((t j.succ - t 0 : ℝ≥0) : ℝ))) :=
      (hg 0).mul (Finset.measurable_prod _ fun j _ ↦ (hg j.succ).comp
        (((continuous_uncurry_pathwiseFlow hf hw0).comp
          (continuous_id.prodMk continuous_const)).measurable))
    rw [integral_dirac' _ _ hmeas.stronglyMeasurable, Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    have hcoc := pathwiseFlow_add hf hw0 x ((t 0 - sPrev : ℝ≥0) : ℝ) ((t j.succ - t 0 : ℝ≥0) : ℝ)
    have hw_sub : (fun r : ℝ ↦ w0 (((t 0 - sPrev : ℝ≥0) : ℝ) + r) -
        w0 ((t 0 - sPrev : ℝ≥0) : ℝ)) = w0 := by
      ext r; simp [w0]
    rw [hw_sub] at hcoc
    have hadd : ((t 0 - sPrev : ℝ≥0) : ℝ) + ((t j.succ - t 0 : ℝ≥0) : ℝ) =
        ((t j.succ - sPrev : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub (hs 0), NNReal.coe_sub (ht (Fin.zero_le j.succ)),
        NNReal.coe_sub (hs j.succ)]
      ring
    rw [← hcoc, hadd]

private theorem hasMarkovFDD_and_kernel_eq_dirac_of_zero_levyMeasure {d : ℕ} {K : ℝ≥0}
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith K f) (h : IsSymmetricJumpSDERealization 0 f δ μ ℱ L N Y) :
    HasMarkovFDD μ h.transitionKernel Y ∧
      ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0),
        h.transitionKernel t y = Measure.dirac (pathwiseFlow f (fun _ ↦ 0) y (t : ℝ)) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hP_dir : ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0),
      h.transitionKernel t y = Measure.dirac (pathwiseFlow f (fun _ ↦ 0) y (t : ℝ)) := fun y t ↦ by
    rw [h.transitionKernel_apply]
    have hae : Y y t =ᵐ[μ] fun _ ↦ pathwiseFlow f (fun _ ↦ 0) y (t : ℝ) := by
      filter_upwards [ae_eq_pathwiseFlow_of_zero_levyMeasure hf h y] with ω hω
      exact hω t
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  refine ⟨fun y k t ht g hgm _ ↦ ?_, hP_dir⟩
  rw [markovChainFrom_eq_prod_pathwiseFlow hf hP_dir k 0 y (fun _ ↦ zero_le) ht hgm]
  simp_rw [tsub_zero]
  have hae_prod : (fun ω ↦ ∏ i : Fin k, g i (Y y (t i) ω)) =ᵐ[μ]
      fun _ ↦ ∏ i : Fin k, g i (pathwiseFlow f (fun _ ↦ 0) y (t i : ℝ)) := by
    filter_upwards [ae_eq_pathwiseFlow_of_zero_levyMeasure hf h y] with ω hω
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hω (t i)]
  rw [integral_congr_ae hae_prod, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- **Deterministic ODE base-case witness with `HasMarkovFDD` at `ν = 0`** (unmarked, proved in
standard Lean axioms): for any globally Lipschitz jump-SDE coefficient pair `(f, δ)`, there
exists a filtered probability space carrying a joint witness of
`IsSymmetricJumpSDERealization 0 f δ` and `HasMarkovFDD`. -/
theorem exists_isSymmetricJumpSDERealization_markovFDD_zero_levyMeasure {d : ℕ} {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hlip : IsLipschitzJumpSDECoeff L_f L_δ f δ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : @Filtration Ω ℝ≥0 _ mΩ)
      (L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
      (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (h : @IsSymmetricJumpSDERealization d Ω mΩ 0 f δ μ ℱ L N Y),
      @HasMarkovFDD d Ω mΩ μ h.transitionKernel Y := by
  obtain ⟨Ω, mΩ, μ, ℱ, L, N, Y, h⟩ :=
    exists_isSymmetricJumpSDERealization_zero_levyMeasure hlip
  have hf_lip : LipschitzWith (Real.toNNReal L_f) f :=
    (lipschitzWith_iff_norm_sub_le (C := Real.toNNReal L_f)).mpr fun y₁ y₂ ↦ by
      rw [Real.coe_toNNReal L_f hlip.drift_lip_nonneg]; exact hlip.norm_drift_sub_le y₁ y₂
  exact ⟨Ω, mΩ, μ, ℱ, L, N, Y, h,
    (hasMarkovFDD_and_kernel_eq_dirac_of_zero_levyMeasure hf_lip h).1⟩

/-- **Deterministic ODE semigroup uniqueness at `ν = 0`** (unmarked, proved in Lean with standard
axioms): any two symmetric jump-SDE realizations of `(f, δ, 0)` with Lipschitz `(f, δ)` have
identical transition semigroups `h₁.transitionKernel t = h₂.transitionKernel t` for all
`t : ℝ≥0`. -/
theorem isSymmetricJumpSDERealization_semigroup_eq_zero_levyMeasure {d : ℕ} {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hlip : IsLipschitzJumpSDECoeff L_f L_δ f δ)
    {Ω₁ : Type*} [mΩ₁ : MeasurableSpace Ω₁] {μ₁ : Measure Ω₁}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {L₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {N₁ : Ω₁ → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {Ω₂ : Type*} [mΩ₂ : MeasurableSpace Ω₂] {μ₂ : Measure Ω₂}
    {ℱ₂ : Filtration ℝ≥0 mΩ₂} {L₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d)}
    {N₂ : Ω₂ → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsSymmetricJumpSDERealization 0 f δ μ₁ ℱ₁ L₁ N₁ Y₁)
    (h₂ : IsSymmetricJumpSDERealization 0 f δ μ₂ ℱ₂ L₂ N₂ Y₂) (t : ℝ≥0) :
    h₁.transitionKernel t = h₂.transitionKernel t := by
  have hf_lip : LipschitzWith (Real.toNNReal L_f) f :=
    (lipschitzWith_iff_norm_sub_le (C := Real.toNNReal L_f)).mpr fun y₁ y₂ ↦ by
      rw [Real.coe_toNNReal L_f hlip.drift_lip_nonneg]; exact hlip.norm_drift_sub_le y₁ y₂
  ext y : 1
  rw [(hasMarkovFDD_and_kernel_eq_dirac_of_zero_levyMeasure hf_lip h₁).2 y t,
    (hasMarkovFDD_and_kernel_eq_dirac_of_zero_levyMeasure hf_lip h₂).2 y t]

/-- **Distinct-drift semigroup separation at `ν = 0`** (unmarked sharpness witness, proved in Lean
with standard axioms): for any two distinct constant drifts `v₁ ≠ v₂` on `ℝ^d` and `ν = 0`, any
realizations satisfy `h₁.transitionKernel 1 ≠ h₂.transitionKernel 1`. -/
theorem not_semigroup_eq_of_distinct_drift_zero_levyMeasure {d : ℕ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (hv : v₁ ≠ v₂)
    {δ₁ δ₂ : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Ω₁ : Type*} [mΩ₁ : MeasurableSpace Ω₁] {μ₁ : Measure Ω₁}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {L₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {N₁ : Ω₁ → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {Ω₂ : Type*} [mΩ₂ : MeasurableSpace Ω₂] {μ₂ : Measure Ω₂}
    {ℱ₂ : Filtration ℝ≥0 mΩ₂} {L₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d)}
    {N₂ : Ω₂ → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {Y₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsSymmetricJumpSDERealization 0 (fun _ ↦ v₁) δ₁ μ₁ ℱ₁ L₁ N₁ Y₁)
    (h₂ : IsSymmetricJumpSDERealization 0 (fun _ ↦ v₂) δ₂ μ₂ ℱ₂ L₂ N₂ Y₂) :
    h₁.transitionKernel 1 ≠ h₂.transitionKernel 1 := by
  intro heq
  have hp1 := (hasMarkovFDD_and_kernel_eq_dirac_of_zero_levyMeasure
    (LipschitzWith.const v₁) h₁).2 0 1
  have hp2 := (hasMarkovFDD_and_kernel_eq_dirac_of_zero_levyMeasure
    (LipschitzWith.const v₂) h₂).2 0 1
  have hflow : ∀ v : EuclideanSpace ℝ (Fin d),
      pathwiseFlow (fun _ ↦ v) (fun _ ↦ 0) 0 1 = v := fun v ↦ by
    rw [pathwiseFlow_eq_integral (LipschitzWith.const v) continuous_const 0 1]
    simp
  rw [NNReal.coe_one, hflow v₁] at hp1
  rw [NNReal.coe_one, hflow v₂] at hp2
  have hdir : (Measure.dirac v₁ : Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac v₂ :=
    hp1.symm.trans ((congrArg (fun κ : Kernel _ _ ↦ κ 0) heq).trans hp2)
  have heval := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m {v₁}) hdir
  simp [hv.symm] at heval

/-- **Sharpness of the Lévy-measure exponent bound `α < 2`** (unmarked counterexample, proved in
standard Lean axioms): in dimension `d ≥ 1` with `α ≥ 2` and `c > 0`, no filtered probability
space can carry a symmetric jump-SDE realization driven by `isotropicStableLevyMeasure d α c`. -/
theorem not_exists_isSymmetricJumpSDERealization_of_two_le_isotropicStableLevyMeasure
    {d : ℕ} (hd : 1 ≤ d) {α c : ℝ} (hα : 2 ≤ α) (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ¬ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : @Filtration Ω ℝ≥0 _ mΩ)
      (L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (N : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
      (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      @IsSymmetricJumpSDERealization d Ω mΩ
        (isotropicStableLevyMeasure d α c) f δ μ ℱ L N Y := by
  rintro ⟨_, _, _, _, _, _, _, h⟩
  exact not_isLevyMeasure_isotropicStableLevyMeasure_of_two_le hd hα hc h.isLevyMeasure

end StandardAxiomWitnesses

end PaperLib.ProbabilityTheory
