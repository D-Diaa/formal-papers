module

public import PaperLib.Statistics.Depth.HalfspaceDepth
public import PaperLib.Statistics.Depth.HalfspaceDepth.Defs
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Zuo–Serfling Statistical Depth Axioms and Classical Depth Functions

Formalizes Zuo and Serfling's (2000) four statistical depth axioms (`HasAffineInvariance` (P1),
`HasCenterMaximality` (P2), `HasRayMonotonicity` (P3), and `HasVanishingAtInfinity` (P4)),
together with central symmetry (`IsCentrallySymmetricMeasure`), quasi-concavity
(`IsQuasiConcaveDepth`), and closed convex central regions (`HasConvexClosedCentralRegions`), and
verifies these properties under standard Lean axioms for:

1. **Tukey halfspace depth**: equivalence between `MeasureTheory.Measure.halfspaceDepth` and
   `PaperLib.ProbabilityTheory.halfspaceDepth`, center-of-symmetry lower/upper half bounds without
   hyperplane-atomlessness, and all four Zuo–Serfling axioms plus closed convex central regions.
2. **Mahalanobis depth**: parametric `mahalanobisDepth` and moment-based
   `momentMahalanobisDepth`, ellipsoid central-region convexity/closedness, quasi-concavity,
   cobounded vanishing, and full Zuo–Serfling axioms for finite-second-moment laws with positive
   definite covariance.
3. **Projection depth**: general `projectionDepth`, canonical univariate median (`uniMedian`) and
   median absolute deviation (`uniMAD`), `medianMADProjectionDepth`, and full Zuo–Serfling axioms
   for laws with uniformly positive directional MAD.
4. **Liu's simplicial depth**: `liuSimplicialDepth` in arbitrary dimension, general affine
   invariance (P1) and vanishing at infinity (P4), full Zuo–Serfling axioms and quasi-concavity for
   one-dimensional atomless laws via `SD = 2 · HD · (1 - HD)`, and a discrete symmetric two-point
   counterexample demonstrating failure of center maximality (P2) without atomlessness.

## Main declarations

* `Statistics.LauritzenHSICTukey.IsCentrallySymmetricMeasure`,
  `Statistics.LauritzenHSICTukey.isCentrallySymmetricMeasure_iff`,
  `Statistics.LauritzenHSICTukey.IsCentrallySymmetricMeasure.map_affine`,
  `Statistics.LauritzenHSICTukey.isCentrallySymmetricMeasure_stdGaussian_zero`.
* `Statistics.LauritzenHSICTukey.HasAffineInvariance`,
  `Statistics.LauritzenHSICTukey.HasCenterMaximality`,
  `Statistics.LauritzenHSICTukey.HasRayMonotonicity`,
  `Statistics.LauritzenHSICTukey.HasVanishingAtInfinity`,
  `Statistics.LauritzenHSICTukey.IsZuoSerflingDepth`,
  `Statistics.LauritzenHSICTukey.HasConvexClosedCentralRegions`,
  `Statistics.LauritzenHSICTukey.IsQuasiConcaveDepth`,
  `Statistics.LauritzenHSICTukey.IsQuasiConcaveDepth.hasRayMonotonicity`,
  `Statistics.LauritzenHSICTukey.IsZuoSerflingDepth.mono`.
* `Statistics.LauritzenHSICTukey.measure_halfspaceDepth_eq_probabilityTheory`,
  `Statistics.LauritzenHSICTukey.half_le_halfspaceDepth_of_centrallySymmetric`,
  `Statistics.LauritzenHSICTukey.halfspaceDepth_le_half_of_centrallySymmetric_ne`,
  `Statistics.LauritzenHSICTukey.isMaxOn_halfspaceDepth_of_centrallySymmetric`,
  `Statistics.LauritzenHSICTukey.tukeyHalfspaceDepth_satisfies_zuoSerflingAxioms`.
* `Statistics.LauritzenHSICTukey.mahalanobisDepth`,
  `Statistics.LauritzenHSICTukey.momentMahalanobisDepth`,
  `Statistics.LauritzenHSICTukey.mahalanobisDepth_self`,
  `Statistics.LauritzenHSICTukey.mahalanobisDepth_pos_and_le_one`,
  `Statistics.LauritzenHSICTukey.convex_and_isClosed_mahalanobisCentralRegion`,
  `Statistics.LauritzenHSICTukey.min_mahalanobisDepth_le`,
  `Statistics.LauritzenHSICTukey.tendsto_mahalanobisDepth_cobounded`,
  `Statistics.LauritzenHSICTukey.momentMahalanobisDepth_satisfies_zuoSerflingAxioms`.
* `Statistics.LauritzenHSICTukey.projectionDepth`,
  `Statistics.LauritzenHSICTukey.convex_and_isClosed_projectionCentralRegion`,
  `Statistics.LauritzenHSICTukey.min_projectionDepth_le`,
  `Statistics.LauritzenHSICTukey.tendsto_projectionDepth_cobounded`,
  `Statistics.LauritzenHSICTukey.uniMedian`, `Statistics.LauritzenHSICTukey.uniMAD`,
  `Statistics.LauritzenHSICTukey.medianMADProjectionDepth`,
  `Statistics.LauritzenHSICTukey.medianMADProjectionDepth_satisfies_zuoSerflingAxioms`.
* `Statistics.LauritzenHSICTukey.liuSimplicialDepth`,
  `Statistics.LauritzenHSICTukey.simplicialDepth_hasAffineInvariance`,
  `Statistics.LauritzenHSICTukey.tendsto_simplicialDepth_cobounded`,
  `Statistics.LauritzenHSICTukey.simplicialDepth_oneDim_atomless_satisfies_zuoSerflingAxioms`,
  `Statistics.LauritzenHSICTukey.simplicialDepth_fails_centerMaximality_witness`.
-/

public section

namespace Statistics.LauritzenHSICTukey

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder Pointwise Topology

/-! ### 1. Zuo–Serfling Statistical Depth Axioms -/

section ZuoSerflingAxioms

variable {ι : Type*}

/-- Central (point-reflection) symmetry of a Borel measure `μ` about `m`. -/
def IsCentrallySymmetricMeasure (μ : Measure (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) :
    Prop := μ.map (fun y ↦ 2 • m - y) = μ

/-- Characterization of `IsCentrallySymmetricMeasure`. -/
@[simp, grind =]
theorem isCentrallySymmetricMeasure_iff {μ : Measure (EuclideanSpace ℝ ι)}
    {m : EuclideanSpace ℝ ι} :
    IsCentrallySymmetricMeasure μ m ↔ μ.map (fun y ↦ 2 • m - y) = μ := Iff.rfl

/-- Central symmetry is preserved under invertible affine pushforwards `y ↦ L y + b`. -/
theorem IsCentrallySymmetricMeasure.map_affine [Finite ι] {μ : Measure (EuclideanSpace ℝ ι)}
    {m : EuclideanSpace ℝ ι} (hμ : IsCentrallySymmetricMeasure μ m)
    (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    IsCentrallySymmetricMeasure (μ.map (fun y ↦ L y + b)) (L m + b) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [isCentrallySymmetricMeasure_iff] at hμ ⊢
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun y ↦ 2 • (L m + b) - y) ∘ fun y ↦ L y + b) =
        (fun y ↦ L y + b) ∘ fun y ↦ 2 • m - y by ext y i; simp [map_sub, two_smul]; ring,
    ← Measure.map_map (by fun_prop) (by fun_prop), hμ]

/-- The standard Gaussian measure on `EuclideanSpace ℝ ι` is centrally symmetric about `0`. -/
theorem isCentrallySymmetricMeasure_stdGaussian_zero [Fintype ι] :
    IsCentrallySymmetricMeasure (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) 0 := by
  rw [isCentrallySymmetricMeasure_iff,
    show (fun y : EuclideanSpace ℝ ι ↦ 2 • (0 : EuclideanSpace ℝ ι) - y) = (-·) by ext y i; simp]
  exact ProbabilityTheory.IsGaussian.map_neg_eq_self _ ProbabilityTheory.integral_id_stdGaussian

variable (ℱ : Set (Measure (EuclideanSpace ℝ ι)))
  (D : Measure (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι → ℝ)

/-- **Zuo–Serfling Axiom (P1)**: affine invariance of a depth function `D` over `ℱ`. -/
def HasAffineInvariance : Prop :=
  ∀ μ ∈ ℱ, ∀ (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (b x : EuclideanSpace ℝ ι),
    D (μ.map (fun y ↦ L y + b)) (L x + b) = D μ x

/-- Characterization of `HasAffineInvariance`. -/
@[simp, grind =]
theorem hasAffineInvariance_iff {ℱ D} : HasAffineInvariance (ι := ι) ℱ D ↔
    ∀ μ ∈ ℱ, ∀ (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (b x : EuclideanSpace ℝ ι),
      D (μ.map (fun y ↦ L y + b)) (L x + b) = D μ x := Iff.rfl

/-- **Zuo–Serfling Axiom (P2)**: maximality at any center of central symmetry. -/
def HasCenterMaximality : Prop :=
  ∀ μ ∈ ℱ, ∀ m : EuclideanSpace ℝ ι, IsCentrallySymmetricMeasure μ m → IsMaxOn (D μ) Set.univ m

/-- Characterization of `HasCenterMaximality`. -/
@[grind =]
theorem hasCenterMaximality_iff {ℱ D} : HasCenterMaximality (ι := ι) ℱ D ↔
    ∀ μ ∈ ℱ, ∀ m : EuclideanSpace ℝ ι,
      IsCentrallySymmetricMeasure μ m → IsMaxOn (D μ) Set.univ m := Iff.rfl

/-- **Zuo–Serfling Axiom (P3)**: monotonicity along rays emanating from any global maximizer. -/
def HasRayMonotonicity : Prop :=
  ∀ μ ∈ ℱ, ∀ θ : EuclideanSpace ℝ ι, IsMaxOn (D μ) Set.univ θ →
    ∀ v : EuclideanSpace ℝ ι, AntitoneOn (fun t : ℝ ↦ D μ (θ + t • v)) (Set.Ici 0)

/-- Characterization of `HasRayMonotonicity`. -/
@[simp, grind =]
theorem hasRayMonotonicity_iff {ℱ D} : HasRayMonotonicity (ι := ι) ℱ D ↔
    ∀ μ ∈ ℱ, ∀ θ : EuclideanSpace ℝ ι, IsMaxOn (D μ) Set.univ θ →
      ∀ v : EuclideanSpace ℝ ι, AntitoneOn (fun t : ℝ ↦ D μ (θ + t • v)) (Set.Ici 0) := Iff.rfl

/-- **Zuo–Serfling Axiom (P4)**: vanishing at infinity along `Bornology.cobounded`. -/
def HasVanishingAtInfinity : Prop :=
  ∀ μ ∈ ℱ, Tendsto (D μ) (Bornology.cobounded (EuclideanSpace ℝ ι)) (𝓝 0)

/-- Characterization of `HasVanishingAtInfinity`. -/
@[simp, grind =]
theorem hasVanishingAtInfinity_iff {ℱ D} : HasVanishingAtInfinity (ι := ι) ℱ D ↔
    ∀ μ ∈ ℱ, Tendsto (D μ) (Bornology.cobounded (EuclideanSpace ℝ ι)) (𝓝 0) := Iff.rfl

/-- Canonical Zuo–Serfling (2000) four-axiom statistical depth bundle. -/
def IsZuoSerflingDepth : Prop :=
  HasAffineInvariance ℱ D ∧ HasCenterMaximality ℱ D ∧
    HasRayMonotonicity ℱ D ∧ HasVanishingAtInfinity ℱ D

/-- Characterization of `IsZuoSerflingDepth`. -/
@[grind =]
theorem isZuoSerflingDepth_iff {ℱ D} : IsZuoSerflingDepth (ι := ι) ℱ D ↔
    HasAffineInvariance ℱ D ∧ HasCenterMaximality ℱ D ∧
      HasRayMonotonicity ℱ D ∧ HasVanishingAtInfinity ℱ D := Iff.rfl

/-- Closedness and convexity of all upper level sets (central regions) `{x | α ≤ D μ x}`. -/
def HasConvexClosedCentralRegions : Prop :=
  ∀ μ ∈ ℱ, ∀ α : ℝ, Convex ℝ {x | α ≤ D μ x} ∧ IsClosed {x | α ≤ D μ x}

/-- Characterization of `HasConvexClosedCentralRegions`. -/
@[simp, grind =]
theorem hasConvexClosedCentralRegions_iff {ℱ D} : HasConvexClosedCentralRegions (ι := ι) ℱ D ↔
    ∀ μ ∈ ℱ, ∀ α : ℝ, Convex ℝ {x | α ≤ D μ x} ∧ IsClosed {x | α ≤ D μ x} := Iff.rfl

/-- Quasi-concavity of a depth function `D` over a family `ℱ`. -/
def IsQuasiConcaveDepth : Prop :=
  ∀ μ ∈ ℱ, ∀ x z : EuclideanSpace ℝ ι, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    min (D μ x) (D μ z) ≤ D μ ((1 - t) • x + t • z)

/-- Characterization of `IsQuasiConcaveDepth`. -/
@[simp, grind =]
theorem isQuasiConcaveDepth_iff {ℱ D} : IsQuasiConcaveDepth (ι := ι) ℱ D ↔
    ∀ μ ∈ ℱ, ∀ x z : EuclideanSpace ℝ ι, ∀ t : ℝ,
      0 ≤ t → t ≤ 1 → min (D μ x) (D μ z) ≤ D μ ((1 - t) • x + t • z) := Iff.rfl

/-- Quasi-concavity implies Zuo–Serfling axiom (P3) (ray monotonicity from any maximizer). -/
theorem IsQuasiConcaveDepth.hasRayMonotonicity {ℱ D} (hqc : IsQuasiConcaveDepth (ι := ι) ℱ D) :
    HasRayMonotonicity ℱ D := fun μ hμ θ hθ v s hs t _ hst ↦ by
  rcases eq_or_lt_of_le (le_trans hs hst) with rfl | ht_pos
  · simp [le_antisymm hst hs]
  · have hcomb : (1 - s / t) • θ + (s / t) • (θ + t • v) = θ + s • v := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [ht_pos.ne']; ring
    have hmin := hqc μ hμ θ (θ + t • v) (s / t) (div_nonneg hs ht_pos.le)
      ((div_le_one ht_pos).mpr hst)
    rwa [hcomb, min_eq_right (hθ (mem_univ _))] at hmin

/-- Monotonicity of `IsZuoSerflingDepth` under shrinking the family `ℱ`. -/
theorem IsZuoSerflingDepth.mono {ℱ₁ ℱ₂ D} (hD : IsZuoSerflingDepth (ι := ι) ℱ₂ D)
    (hsub : ℱ₁ ⊆ ℱ₂) : IsZuoSerflingDepth ℱ₁ D :=
  ⟨fun μ hμ ↦ hD.1 μ (hsub hμ), fun μ hμ ↦ hD.2.1 μ (hsub hμ),
   fun μ hμ ↦ hD.2.2.1 μ (hsub hμ), fun μ hμ ↦ hD.2.2.2 μ (hsub hμ)⟩

end ZuoSerflingAxioms

/-! ### 2. Tukey Halfspace Depth Bridge, Central Symmetry, and Zuo–Serfling Axioms -/

section TukeyHalfspaceAxioms

variable {ι : Type*} [Fintype ι]

private lemma nonempty_halfspace_set [Nonempty ι] (μ : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    ((fun H ↦ μ.real H) '' {H | Measure.IsClosedHalfspace H ∧ x ∈ H}).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hu : u ≠ 0 := fun h0 ↦ by simpa [u] using congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) h0
  exact ⟨_, ⟨{y | ⟪u, x⟫_ℝ ≤ ⟪u, y⟫_ℝ},
    ⟨Measure.isClosedHalfspace_iff.mpr ⟨u, hu, ⟪u, x⟫_ℝ, rfl⟩, mem_ofPred_eq.mpr le_rfl⟩, rfl⟩⟩

private lemma exists_closedBall_measureReal_gt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p < 1) : ∃ R : ℝ, 0 < R ∧ p < μ.real (Metric.closedBall (0 : E) R) := by
  have hunion : (⋃ n : ℕ, Metric.closedBall (0 : E) (n + 1 : ℝ)) = Set.univ := by
    ext x; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact ⟨n, by linarith⟩
  have hmono : Monotone (fun n : ℕ ↦ Metric.closedBall (0 : E) (n + 1 : ℝ)) := fun a b hab x hx ↦
    (Metric.mem_closedBall.mp hx).trans (by exact_mod_cast Nat.add_le_add_right hab 1)
  have htend : Tendsto (fun n : ℕ ↦ μ.real (Metric.closedBall (0 : E) (n + 1 : ℝ)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ μ (Metric.closedBall (0 : E) (n + 1 : ℝ)))
        atTop (𝓝 (μ Set.univ)) :=
      hunion ▸ MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
    have h2 : Tendsto (fun n : ℕ ↦ (μ (Metric.closedBall (0 : E) (n + 1 : ℝ))).toReal)
        atTop (𝓝 (μ Set.univ).toReal) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ Set.univ)).tendsto.comp h1
    simpa only [← measureReal_def, probReal_univ] using h2
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).1 p hp).exists
  exact ⟨(n + 1 : ℝ), by positivity, hn⟩

/-- Exact equivalence between `MeasureTheory.Measure.halfspaceDepth` and
`PaperLib.ProbabilityTheory.halfspaceDepth` on `EuclideanSpace ℝ ι`. -/
theorem measure_halfspaceDepth_eq_probabilityTheory [Nonempty ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    μ.halfspaceDepth x = PaperLib.ProbabilityTheory.halfspaceDepth μ x := by
  rw [Measure.halfspaceDepth_eq_sInf_sphere, PaperLib.ProbabilityTheory.halfspaceDepth_def]
  congr 1; ext r; constructor
  · rintro ⟨u, -, rfl⟩
    have hu : (u : EuclideanSpace ℝ ι) ≠ 0 := fun h0 ↦ by
      have h1 : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := by simp
      simp [h0] at h1
    refine ⟨{y | ⟪y - x, -(u : EuclideanSpace ℝ ι)⟫_ℝ ≤ 0},
      PaperLib.ProbabilityTheory.mem_closedHalfspacesThrough_iff.mpr
        ⟨_, neg_ne_zero.mpr hu, rfl⟩,
      congrArg μ.real (by ext y; simp only [mem_ofPred_eq, inner_neg_right, real_inner_comm]
                          exact ⟨neg_nonpos.mp, neg_nonpos.mpr⟩)⟩
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨u, hu, rfl⟩ := PaperLib.ProbabilityTheory.mem_closedHalfspacesThrough_iff.mp hH
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨⟨‖u‖⁻¹ • (-u), by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩, mem_univ _,
      congrArg μ.real (by
        ext y; change 0 ≤ ⟪‖u‖⁻¹ • (-u), y - x⟫_ℝ ↔ ⟪y - x, u⟫_ℝ ≤ 0
        rw [real_inner_smul_left, inner_neg_left, real_inner_comm]
        exact ⟨fun h ↦ nonpos_of_mul_nonpos_right (neg_nonneg.mp (by linarith)) (inv_pos.mpr hn),
          fun h ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn.le) h]⟩)⟩

/-- For every probability measure `μ` centrally symmetric about `m`, `1 / 2 ≤ μ.halfspaceDepth m`
(no hyperplane-atomlessness needed). -/
theorem half_le_halfspaceDepth_of_centrallySymmetric [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] {m : EuclideanSpace ℝ ι}
    (hμ : IsCentrallySymmetricMeasure μ m) : (1 : ℝ) / 2 ≤ μ.halfspaceDepth m := by
  rw [Measure.halfspaceDepth_def]; refine le_csInf (nonempty_halfspace_set μ m) ?_
  rintro _ ⟨H, ⟨hH, hmH⟩, rfl⟩; obtain ⟨u, hu, c, rfl⟩ := Measure.isClosedHalfspace_iff.mp hH
  let R : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ 2 • m - y
  have hHm : MeasurableSet {y : EuclideanSpace ℝ ι | c ≤ ⟪u, y⟫_ℝ} :=
    (Measure.isClosedHalfspace_iff.mpr ⟨u, hu, c, rfl⟩).measurableSet
  have huniv : {y | c ≤ ⟪u, y⟫_ℝ} ∪ R ⁻¹' {y | c ≤ ⟪u, y⟫_ℝ} = Set.univ := by
    ext y; simp only [mem_union, mem_preimage, mem_ofPred_eq, mem_univ, iff_true, R]
    by_cases hy : c ≤ ⟪u, y⟫_ℝ
    · exact Or.inl hy
    · right; rw [inner_sub_right, two_smul, inner_add_right]; linarith [show c ≤ ⟪u, m⟫_ℝ from hmH]
  have hmap : μ.real (R ⁻¹' {y | c ≤ ⟪u, y⟫_ℝ}) = μ.real {y | c ≤ ⟪u, y⟫_ℝ} := by
    rw [measureReal_def, ← Measure.map_apply (by fun_prop) hHm,
      isCentrallySymmetricMeasure_iff.mp hμ, ← measureReal_def]
  have hle : (1 : ℝ) ≤ μ.real {y | c ≤ ⟪u, y⟫_ℝ} + μ.real (R ⁻¹' {y | c ≤ ⟪u, y⟫_ℝ}) := by
    rw [← probReal_univ (μ := μ), ← huniv]; exact measureReal_union_le _ _
  linarith

/-- For every probability measure `μ` centrally symmetric about `m` and every `x ≠ m`,
`μ.halfspaceDepth x ≤ 1 / 2` (no atomlessness assumption). -/
theorem halfspaceDepth_le_half_of_centrallySymmetric_ne
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] {m x : EuclideanSpace ℝ ι}
    (hμ : IsCentrallySymmetricMeasure μ m) (hx : x ≠ m) : μ.halfspaceDepth x ≤ (1 : ℝ) / 2 := by
  have hu : x - m ≠ 0 := sub_ne_zero.mpr hx
  let H : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪x - m, y - x⟫_ℝ}
  let R : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ 2 • m - y
  have hHm : MeasurableSet H := (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hdisj : Disjoint H (R ⁻¹' H) := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
    simp only [H, R, mem_preimage, mem_ofPred_eq] at hy1 hy2
    have hsum : 0 ≤ ⟪x - m, (y - x) + ((2 • m - y) - x)⟫_ℝ := by rw [inner_add_right]; linarith
    rw [show (y - x) + ((2 • m - y) - x) = (-2 : ℝ) • (x - m) by ext i; simp [two_smul]; ring,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hsum
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hu)]
  have hmap : μ.real (R ⁻¹' H) = μ.real H := by
    rw [measureReal_def, ← Measure.map_apply (by fun_prop) hHm,
      isCentrallySymmetricMeasure_iff.mp hμ, ← measureReal_def]
  have hunion : μ.real H + μ.real (R ⁻¹' H) ≤ 1 := by
    rw [← measureReal_union hdisj ((by fun_prop : Measurable R) hHm)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  exact (μ.halfspaceDepth_le_measureReal_halfspace x hu).trans (by linarith)

/-- Every center of central symmetry `m` is a global maximizer of Tukey halfspace depth. -/
theorem isMaxOn_halfspaceDepth_of_centrallySymmetric [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] {m : EuclideanSpace ℝ ι}
    (hμ : IsCentrallySymmetricMeasure μ m) : IsMaxOn μ.halfspaceDepth Set.univ m := fun x _ ↦ by
  change μ.halfspaceDepth x ≤ μ.halfspaceDepth m
  by_cases hx : x = m
  · simp [hx]
  · exact (halfspaceDepth_le_half_of_centrallySymmetric_ne hμ hx).trans
      (half_le_halfspaceDepth_of_centrallySymmetric hμ)

/-- **Tukey halfspace depth satisfies all four Zuo–Serfling (2000) statistical depth axioms**, has
closed convex central regions, and is quasi-concave over all Borel probability measures. -/
theorem tukeyHalfspaceDepth_satisfies_zuoSerflingAxioms [Nonempty ι] :
    IsZuoSerflingDepth {μ : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure μ}
        MeasureTheory.Measure.halfspaceDepth ∧
      HasConvexClosedCentralRegions {μ : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure μ}
        MeasureTheory.Measure.halfspaceDepth ∧
      IsQuasiConcaveDepth {μ : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure μ}
        MeasureTheory.Measure.halfspaceDepth :=
  ⟨⟨fun μ _ L b x ↦ μ.halfspaceDepth_map_affine L b x,
    fun μ hμ _ hm ↦ have : IsProbabilityMeasure μ := hμ
      isMaxOn_halfspaceDepth_of_centrallySymmetric hm,
    fun μ hμ _ hθ v ↦ have : IsProbabilityMeasure μ := hμ; μ.halfspaceDepth_antitone_ray hθ v,
    fun μ hμ ↦ have : IsProbabilityMeasure μ := hμ; μ.tendsto_halfspaceDepth_cobounded⟩,
   fun μ hμ α ↦ by
     have : IsProbabilityMeasure μ := hμ
     simpa only [Measure.halfspaceCentralRegion_def] using
       And.intro (μ.convex_halfspaceCentralRegion α) (μ.isClosed_halfspaceCentralRegion α),
   fun μ hμ x z _ ht0 ht1 ↦ have : IsProbabilityMeasure μ := hμ
     μ.min_halfspaceDepth_le x z ht0 ht1⟩

end TukeyHalfspaceAxioms

/-! ### 3. Mahalanobis Depth, Projection Depth, and Liu's Simplicial Depth -/

section MahalanobisDepth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parametric Mahalanobis depth `(1 + mahalanobisSq m S x)⁻¹`. -/
noncomputable def mahalanobisDepth (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 + ProbabilityTheory.mahalanobisSq m S x)⁻¹

/-- Definitional equation for `mahalanobisDepth`. -/
theorem mahalanobisDepth_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    mahalanobisDepth m S x = (1 + ProbabilityTheory.mahalanobisSq m S x)⁻¹ := by rfl

/-- Evaluation of `mahalanobisDepth`. -/
@[grind =]
theorem mahalanobisDepth_apply (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    mahalanobisDepth m S x = (1 + ProbabilityTheory.mahalanobisSq m S x)⁻¹ := by rfl

/-- Moment-based Mahalanobis depth `mahalanobisDepth (∫ y, y ∂μ) (covMatrix μ) x`. -/
noncomputable def momentMahalanobisDepth (μ : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  mahalanobisDepth (∫ y, y ∂μ) (TauCeti.covMatrix μ) x

/-- Definitional equation for `momentMahalanobisDepth`. -/
theorem momentMahalanobisDepth_def (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    momentMahalanobisDepth μ x = mahalanobisDepth (∫ y, y ∂μ) (TauCeti.covMatrix μ) x := by rfl

/-- Evaluation of `momentMahalanobisDepth`. -/
@[simp, grind =]
theorem momentMahalanobisDepth_apply (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    momentMahalanobisDepth μ x = mahalanobisDepth (∫ y, y ∂μ) (TauCeti.covMatrix μ) x := by rfl

/-- At the location center `m`, `mahalanobisDepth m S m = 1`. -/
@[simp, grind =]
theorem mahalanobisDepth_self (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    mahalanobisDepth m S m = 1 := by simp [mahalanobisDepth]

/-- For positive semidefinite `S`, `mahalanobisDepth m S x ∈ (0, 1]`. -/
theorem mahalanobisDepth_pos_and_le_one {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (m x : EuclideanSpace ℝ ι) :
    0 < mahalanobisDepth m S x ∧ mahalanobisDepth m S x ≤ 1 := by
  have hsq := ProbabilityTheory.mahalanobisSq_nonneg hS m x
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

private lemma mahalanobisSq_convex_comb {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (m x z : EuclideanSpace ℝ ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ProbabilityTheory.mahalanobisSq m S ((1 - t) • x + t • z) ≤
      (1 - t) * ProbabilityTheory.mahalanobisSq m S x +
        t * ProbabilityTheory.mahalanobisSq m S z := by
  set u := x - m; set v := z - m
  have hcomb : ((1 - t) • x + t • z) - m = (1 - t) • u + t • v := by ext i; simp [u, v]; ring
  have hsymm : ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ = ⟪v, S⁻¹.toEuclideanLin u⟫_ℝ := by
    have hH : ∀ i j, S⁻¹ j i = S⁻¹ i j := fun i j ↦ by
      simpa using congrFun (congrFun hS.inv.isHermitian i) j
    have hlin : ∀ (w : EuclideanSpace ℝ ι) (i : ι),
        (S⁻¹.toEuclideanLin w).ofLp i = ∑ j : ι, S⁻¹ i j * w.ofLp j := fun w i ↦ by
      change (Matrix.toLpLin 2 2 S⁻¹ w).ofLp i = _
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hlin, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hH i j]; ring
  have hnn := ProbabilityTheory.inner_toEuclideanLin_nonneg_of_posSemidef hS.inv (u - v)
  have hexp : (1 - t) * ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ + t * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ -
      ⟪(1 - t) • u + t • v, S⁻¹.toEuclideanLin ((1 - t) • u + t • v)⟫_ℝ =
      (1 - t) * t * ⟪u - v, S⁻¹.toEuclideanLin (u - v)⟫_ℝ := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsymm]; ring
  simp only [ProbabilityTheory.mahalanobisSq_def, hcomb]
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ht0) hnn]

/-- Closedness and convexity of Mahalanobis ellipsoid trimmed regions for PSD `S`. -/
theorem convex_and_isClosed_mahalanobisCentralRegion {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (m : EuclideanSpace ℝ ι) (α : ℝ) :
    Convex ℝ {x | α ≤ mahalanobisDepth m S x} ∧ IsClosed {x | α ≤ mahalanobisDepth m S x} := by
  by_cases hα : α ≤ 0
  · rw [show {x | α ≤ mahalanobisDepth m S x} = univ by
      ext x; exact iff_true_intro (hα.trans (mahalanobisDepth_pos_and_le_one hS m x).1.le)]
    exact ⟨convex_univ, isClosed_univ⟩
  · push Not at hα
    rw [show {x | α ≤ mahalanobisDepth m S x} = {x | mahalanobisSq m S x ≤ α⁻¹ - 1} by
      ext x
      have hpos : 0 < 1 + mahalanobisSq m S x := by linarith [mahalanobisSq_nonneg hS m x]
      simp only [mem_ofPred_eq, mahalanobisDepth_apply]
      exact ⟨fun h ↦ by linarith [show 1 + _ ≤ α⁻¹ by simpa using inv_anti₀ hα h],
        fun h ↦ by simpa using inv_anti₀ hpos (show 1 + _ ≤ α⁻¹ by linarith)⟩]
    have hcont : Continuous (mahalanobisSq m S) := by
      change Continuous (fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin.toContinuousLinearMap (x - m)⟫_ℝ)
      fun_prop
    refine ⟨fun x hx z hz a b ha hb hab ↦ ?_, isClosed_le hcont continuous_const⟩
    rw [show a = 1 - b by linarith]
    have hx' : mahalanobisSq m S x ≤ α⁻¹ - 1 := hx
    have hz' : mahalanobisSq m S z ≤ α⁻¹ - 1 := hz
    have hcv := mahalanobisSq_convex_comb hS m x z hb (by linarith)
    change mahalanobisSq m S ((1 - b) • x + b • z) ≤ α⁻¹ - 1; nlinarith

/-- Quasi-concavity of `mahalanobisDepth m S` for positive semidefinite `S`. -/
theorem min_mahalanobisDepth_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (m x z : EuclideanSpace ℝ ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (mahalanobisDepth m S x) (mahalanobisDepth m S z) ≤
      mahalanobisDepth m S ((1 - t) • x + t • z) :=
  (convex_and_isClosed_mahalanobisCentralRegion hS m _).1
    (mem_ofPred_eq.mpr (min_le_left _ _)) (mem_ofPred_eq.mpr (min_le_right _ _))
    (sub_nonneg.mpr ht1) ht0 (by ring)

/-- Vanishing at infinity for `mahalanobisDepth m S` whenever `S` is positive definite. -/
theorem tendsto_mahalanobisDepth_cobounded {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    Tendsto (mahalanobisDepth m S) (cobounded (EuclideanSpace ℝ ι)) (𝓝 0) := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have hcont : Continuous (fun v : EuclideanSpace ℝ ι ↦ ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ) := by
      change Continuous (fun v ↦ ⟪v, S⁻¹.toEuclideanLin.toContinuousLinearMap v⟫_ℝ); fun_prop
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
      ⟨EuclideanSpace.single i 1, by simp⟩ hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖u₀‖ = 1 := by simpa using hu₀
      simp [h0] at h1
    set c := ⟪u₀, S⁻¹.toEuclideanLin u₀⟫_ℝ
    have hc : 0 < c := lt_of_le_of_ne (mahalanobisForm_nonneg hS u₀)
      (Ne.symm ((mahalanobisForm_eq_zero_iff hS u₀).not.mpr hu₀_ne))
    have hbound : ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ := fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hle : c ≤ ⟪‖v‖⁻¹ • v, S⁻¹.toEuclideanLin (‖v‖⁻¹ • v)⟫_ℝ :=
          hmin (show ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ ι) 1 by
            simp [norm_smul, inv_mul_cancel₀ hnv.ne'])
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
        have hEq : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ)) =
            ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ := by field_simp [hnv.ne']
        linarith
    rw [Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_iff_exists_mem]
    refine ⟨(closedBall (0 : EuclideanSpace ℝ ι) (‖m‖ + Real.sqrt (ε⁻¹ / c) + 1))ᶜ,
      isBounded_closedBall, fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    have hxm : Real.sqrt (ε⁻¹ / c) < ‖x - m‖ := by
      linarith [show ‖x‖ ≤ ‖x - m‖ + ‖m‖ by simpa [sub_add_cancel] using norm_add_le (x - m) m]
    have hsq_ge : ε⁻¹ / c < ‖x - m‖ ^ 2 :=
      (Real.sq_sqrt (div_nonneg (inv_nonneg.mpr hε.le) hc.le)) ▸
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (ε⁻¹ / c)]) hxm
    have hq : ε⁻¹ < mahalanobisSq m S x := by
      have h2 := mul_lt_mul_of_pos_left hsq_ge hc
      rw [mul_div_cancel₀ _ hc.ne'] at h2; exact lt_of_lt_of_le h2 (hbound (x - m))
    rw [Real.dist_eq, sub_zero, abs_of_pos (mahalanobisDepth_pos_and_le_one hS.posSemidef m x).1,
      mahalanobisDepth_apply]
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hε) (by linarith)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hbot : cobounded (EuclideanSpace ℝ ι) = ⊥ := Filter.empty_mem_iff_bot.mp (by
      rw [show (∅ : Set (EuclideanSpace ℝ ι)) = (closedBall 0 0)ᶜ by
        ext x; simp [Subsingleton.elim x 0]]; exact isBounded_closedBall)
    rw [hbot]; exact tendsto_bot

private lemma integral_id_map_affine {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(μ.map (fun x ↦ A.toEuclideanLin x + m)) = A.toEuclideanLin (∫ x, x ∂μ) + m := by
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) μ := hμ.integrable one_le_two
  have hlin : Integrable (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x) μ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).integrable_comp hint
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x + m) := by
    change Continuous (fun x ↦ A.toEuclideanLin.toContinuousLinearMap x + m)
    fun_prop
  rw [integral_map hcont.measurable.aemeasurable
      (f := fun x : EuclideanSpace ℝ ι ↦ x) aestronglyMeasurable_id,
    integral_add hlin (integrable_const m), integral_const, probReal_univ, one_smul]
  congr 1
  simpa only [Matrix.toEuclideanCLM_apply] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).integral_comp_comm hint

private lemma covMatrix_map_affine {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (fun x ↦ A.toEuclideanLin x + m)) =
      A * TauCeti.covMatrix μ * A.transpose := by
  set L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x + m) := by
    change Continuous (fun x ↦ A.toEuclideanLin.toContinuousLinearMap x + m)
    fun_prop
  have hmap_eq : μ.map (fun x ↦ A.toEuclideanLin x + m) = (μ.map L).map (m + ·) := by
    rw [Measure.map_map (f := L) (g := fun x ↦ m + x) (by fun_prop) L.continuous.measurable]
    congr 1
    funext x
    simp only [Function.comp_apply, L, Matrix.toEuclideanCLM_apply, add_comm]
  have hmem_map : MemLp id 2 (μ.map (fun x ↦ A.toEuclideanLin x + m)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hcont.measurable.aemeasurable]
    have hL : MemLp (fun x ↦ L x) 2 μ := L.comp_memLp' hμ
    simpa only [L, Matrix.toEuclideanCLM_apply, Function.id_comp, Pi.add_def] using
      hL.add (memLp_const m)
  have hbilin (x y : EuclideanSpace ℝ ι) :
      ⟪x, (TauCeti.covMatrix (μ.map (fun x ↦ A.toEuclideanLin x + m))).toEuclideanLin y⟫_ℝ =
        ⟪x, (A * TauCeti.covMatrix μ * A.transpose).toEuclideanLin y⟫_ℝ := by
    rw [← TauCeti.covarianceBilin_eq_covMatrix _ hmem_map, hmap_eq,
      covarianceBilin_map_const_add, covarianceBilin_map hμ L,
      TauCeti.covarianceBilin_eq_covMatrix μ hμ, Matrix.adjoint_toEuclideanCLM]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanCLM_apply] using
      (Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose (𝕜 := ℝ) A
        (TauCeti.covMatrix μ) x y).symm
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ?_)
  exact ext_inner_left ℝ fun x ↦ hbilin x y

/-- **Moment-based Mahalanobis depth satisfies all four Zuo–Serfling (2000) axioms**, has closed
convex ellipsoid central regions, and is quasi-concave over finite-second-moment probability laws
with positive definite covariance matrix. -/
theorem momentMahalanobisDepth_satisfies_zuoSerflingAxioms :
    let ℱ : Set (Measure (EuclideanSpace ℝ ι)) :=
      {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (covMatrix μ).PosDef}
    IsZuoSerflingDepth ℱ momentMahalanobisDepth ∧
      HasConvexClosedCentralRegions ℱ momentMahalanobisDepth ∧
      IsQuasiConcaveDepth ℱ momentMahalanobisDepth := by
  intro ℱ
  have hqc : IsQuasiConcaveDepth ℱ momentMahalanobisDepth :=
    fun μ hμ x z _ ht0 ht1 ↦ min_mahalanobisDepth_le hμ.2.2.posSemidef (∫ y, y ∂μ) x z ht0 ht1
  refine ⟨⟨?_, ?_, hqc.hasRayMonotonicity, fun μ hμ ↦ tendsto_mahalanobisDepth_cobounded hμ.2.2 _⟩,
    fun μ hμ α ↦ convex_and_isClosed_mahalanobisCentralRegion hμ.2.2.posSemidef _ α, hqc⟩
  · rintro μ ⟨hprob, hmem, _⟩ L b x; have : IsProbabilityMeasure μ := hprob
    let A : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm L.toLinearMap
    let B : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm L.symm.toLinearMap
    have hA : ∀ y, A.toEuclideanLin y = L y := fun y ↦ by
      change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm L.toLinearMap)) y = L y
      rw [LinearEquiv.apply_symm_apply]; rfl
    have hBA : B * A = 1 := Matrix.toEuclideanLin.injective (by
      ext y i; change (Matrix.toLpLin 2 2 (B * A) y) i = (Matrix.toLpLin 2 2 1 y) i
      rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, Matrix.toLpLin_one]
      change (Matrix.toEuclideanLin B (A.toEuclideanLin y)) i = y i; rw [hA]
      change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm L.symm.toLinearMap)) (L y) i = y i
      rw [LinearEquiv.apply_symm_apply]; simp)
    have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr
      (right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hBA, Matrix.det_one]))
    simp only [momentMahalanobisDepth_apply, mahalanobisDepth_apply,
      show (fun y ↦ L y + b) = fun y ↦ A.toEuclideanLin y + b by ext y i; simp [hA], ← hA x,
      integral_id_map_affine hmem A b, covMatrix_map_affine hmem A b, mahalanobisSq_affine hAu]
  · rintro μ ⟨hprob, hmem, hpos⟩ m hsym x _; have : IsProbabilityMeasure μ := hprob
    change momentMahalanobisDepth μ x ≤ momentMahalanobisDepth μ m
    have hmean : ∫ y, y ∂μ = m := by
      have h1 : ∫ y, y ∂μ = ∫ y, (2 • m - id y) ∂μ :=
        (by rw [isCentrallySymmetricMeasure_iff.mp hsym] :
          ∫ y, y ∂μ = ∫ y, y ∂(μ.map (fun y ↦ 2 • m - y))).trans
          (integral_map (by fun_prop : Measurable _).aemeasurable
            (by fun_prop : Continuous id).aestronglyMeasurable)
      rw [integral_sub (integrable_const _) (hmem.integrable one_le_two), integral_const,
        probReal_univ, one_smul] at h1
      exact smul_right_injective (EuclideanSpace ℝ ι) (by norm_num : (2 : ℝ) ≠ 0) (by
        ext i; have hi := congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) h1
        simp only [PiLp.sub_apply, two_smul, PiLp.add_apply, id_eq] at hi ⊢; linarith)
    rw [momentMahalanobisDepth_apply, momentMahalanobisDepth_apply, hmean, mahalanobisDepth_self]
    exact (mahalanobisDepth_pos_and_le_one hpos.posSemidef m x).2

end MahalanobisDepth

section ProjectionDepth

variable {ι : Type*} [Fintype ι]

/-- Parametric projection depth `(1 + ⨆ u ∈ S^{d-1}, |⟪u, x⟫ - m u| / s u)⁻¹`. -/
noncomputable def projectionDepth
    (m s : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 + ⨆ u : sphere (0 : EuclideanSpace ℝ ι) 1, |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u)⁻¹

/-- Definitional equation for `projectionDepth`. -/
theorem projectionDepth_def (m s : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ)
    (x : EuclideanSpace ℝ ι) :
    projectionDepth m s x =
      (1 + ⨆ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u)⁻¹ := by rfl

/-- Evaluation of `projectionDepth`. -/
@[simp, grind =]
theorem projectionDepth_apply (m s : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ)
    (x : EuclideanSpace ℝ ι) :
    projectionDepth m s x =
      (1 + ⨆ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u)⁻¹ := by rfl

private lemma bddAbove_projOutlyingness {m s : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ}
    {M s₀ : ℝ} (hs₀ : 0 < s₀) (hm : ∀ u, |m u| ≤ M) (hs : ∀ u, s₀ ≤ s u)
    (x : EuclideanSpace ℝ ι) :
    BddAbove (range fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u) := by
  refine ⟨(‖x‖ + M) / s₀, ?_⟩; rintro _ ⟨u, rfl⟩
  have hcs : |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ| ≤ ‖x‖ := by
    simpa [show ‖(u : EuclideanSpace ℝ ι)‖ = 1 by simp] using
      abs_real_inner_le_norm (u : EuclideanSpace ℝ ι) x
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hcs (hm u)))
    (lt_of_lt_of_le hs₀ (hs u)).le).trans (div_le_div_of_nonneg_left
      (by linarith [norm_nonneg x, (abs_nonneg (m u)).trans (hm u)]) hs₀ (hs u))

private lemma projOutlyingness_nonneg [Nonempty ι] {m s : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ}
    {M s₀ : ℝ} (hs₀ : 0 < s₀) (hm : ∀ u, |m u| ≤ M) (hs : ∀ u, s₀ ≤ s u)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ ⨆ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let u₀ : sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨EuclideanSpace.single i 1, by simp⟩
  exact (div_nonneg (abs_nonneg _) (lt_of_lt_of_le hs₀ (hs u₀)).le).trans
    (le_ciSup (bddAbove_projOutlyingness hs₀ hm hs x) u₀)

/-- Closedness and convexity of projection-depth trimmed central regions. -/
theorem convex_and_isClosed_projectionCentralRegion [Nonempty ι]
    {m s : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ} {M s₀ : ℝ} (hs₀ : 0 < s₀)
    (hm : ∀ u, |m u| ≤ M) (hs : ∀ u, s₀ ≤ s u) (α : ℝ) :
    Convex ℝ {x | α ≤ projectionDepth m s x} ∧ IsClosed {x | α ≤ projectionDepth m s x} := by
  by_cases hα : α ≤ 0
  · rw [show {x | α ≤ projectionDepth m s x} = univ by
      ext x; exact iff_true_intro
        (hα.trans (inv_pos.mpr (by linarith [projOutlyingness_nonneg hs₀ hm hs x])).le)]
    exact ⟨convex_univ, isClosed_univ⟩
  · push Not at hα
    rw [show {x | α ≤ projectionDepth m s x} =
        ⋂ u : sphere (0 : EuclideanSpace ℝ ι) 1,
          {x | |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u ≤ α⁻¹ - 1} by
      ext x
      have hden : 0 < 1 + ⨆ u : sphere (0 : EuclideanSpace ℝ ι) 1,
          |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u := by
        linarith [projOutlyingness_nonneg hs₀ hm hs x]
      simp only [mem_ofPred_eq, mem_iInter, projectionDepth_apply]; constructor
      · intro h u
        have h1 : 1 + ⨆ v : sphere (0 : EuclideanSpace ℝ ι) 1,
            |⟪(v : EuclideanSpace ℝ ι), x⟫_ℝ - m v| / s v ≤ α⁻¹ := by simpa using inv_anti₀ hα h
        linarith [le_ciSup (bddAbove_projOutlyingness hs₀ hm hs x) u]
      · intro hu
        classical
        obtain ⟨i⟩ := ‹Nonempty ι›
        have : Nonempty (sphere (0 : EuclideanSpace ℝ ι) 1) :=
          ⟨⟨EuclideanSpace.single i 1, by simp⟩⟩
        simpa using inv_anti₀ hden (show 1 + _ ≤ α⁻¹ by linarith [ciSup_le hu])]
    refine ⟨convex_iInter fun u x hx z hz a b ha hb hab ↦ ?_,
      isClosed_iInter fun u ↦ isClosed_le (by fun_prop) continuous_const⟩
    simp only [mem_ofPred_eq] at hx hz ⊢
    have hsu : 0 < s u := lt_of_lt_of_le hs₀ (hs u)
    rw [show ⟪(u : EuclideanSpace ℝ ι), a • x + b • z⟫_ℝ - m u =
        a * (⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u) + b * (⟪(u : EuclideanSpace ℝ ι), z⟫_ℝ - m u) by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [show (a + b) * m u = m u by rw [hab, one_mul]]]
    have h1 : |a * (⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u) +
          b * (⟪(u : EuclideanSpace ℝ ι), z⟫_ℝ - m u)| / s u ≤
        a * (|⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u) +
          b * (|⟪(u : EuclideanSpace ℝ ι), z⟫_ℝ - m u| / s u) := by
      refine (div_le_div_of_nonneg_right (abs_add_le _ _) hsu.le).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, add_div, mul_div_assoc,
        mul_div_assoc]
    have h2 : a * (|⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u) +
        b * (|⟪(u : EuclideanSpace ℝ ι), z⟫_ℝ - m u| / s u) ≤ α⁻¹ - 1 := by
      have := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hb)
      rwa [← add_mul, hab, one_mul] at this
    exact h1.trans h2

/-- Quasi-concavity of `projectionDepth m s`. -/
theorem min_projectionDepth_le [Nonempty ι] {m s : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ}
    {M s₀ : ℝ} (hs₀ : 0 < s₀) (hm : ∀ u, |m u| ≤ M) (hs : ∀ u, s₀ ≤ s u)
    (x z : EuclideanSpace ℝ ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (projectionDepth m s x) (projectionDepth m s z) ≤
      projectionDepth m s ((1 - t) • x + t • z) :=
  (convex_and_isClosed_projectionCentralRegion hs₀ hm hs _).1
    (mem_ofPred_eq.mpr (min_le_left _ _)) (mem_ofPred_eq.mpr (min_le_right _ _))
    (sub_nonneg.mpr ht1) ht0 (by ring)

/-- Vanishing at infinity for `projectionDepth m s` under bounded location and scale. -/
theorem tendsto_projectionDepth_cobounded [Nonempty ι] {m s : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ}
    {M s₀ S : ℝ} (hs₀ : 0 < s₀) (hm : ∀ u, |m u| ≤ M) (hs_lo : ∀ u, s₀ ≤ s u)
    (hs_hi : ∀ u, s u ≤ S) :
    Tendsto (projectionDepth m s) (cobounded (EuclideanSpace ℝ ι)) (𝓝 0) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let e₀ : sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨EuclideanSpace.single i 1, by simp⟩
  have hS : 0 < S := lt_of_lt_of_le hs₀ ((hs_lo e₀).trans (hs_hi e₀))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm e₀)
  rw [Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_iff_exists_mem]
  refine ⟨(closedBall (0 : EuclideanSpace ℝ ι) (M + S * ε⁻¹ + 1))ᶜ, isBounded_closedBall,
    fun x hx ↦ ?_⟩
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  have hnx : 0 < ‖x‖ := by linarith [mul_nonneg hS.le (inv_nonneg.mpr hε.le)]
  let u : sphere (0 : EuclideanSpace ℝ ι) 1 :=
    ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hnx.ne']⟩
  have hinner : ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ = ‖x‖ := by
    simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnx.ne']
  have habs : S * ε⁻¹ < |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| := by
    rw [hinner]; exact lt_of_lt_of_le (by linarith [(le_abs_self _).trans (hm u)]) (le_abs_self _)
  have hdiv : ε⁻¹ < |⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ - m u| / s u := by
    rw [lt_div_iff₀ (lt_of_lt_of_le hs₀ (hs_lo u))]
    linarith [mul_le_mul_of_nonneg_left (hs_hi u) (inv_nonneg.mpr hε.le)]
  have hsup := lt_of_lt_of_le hdiv (le_ciSup (bddAbove_projOutlyingness hs₀ hm hs_lo x) u)
  rw [Real.dist_eq, sub_zero,
    abs_of_pos (inv_pos.mpr (by linarith [projOutlyingness_nonneg hs₀ hm hs_lo x])),
    projectionDepth_apply]
  simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hε) (by linarith)

/-- Canonical symmetric midpoint univariate median `(q₋(ν) + q₊(ν)) / 2`. -/
noncomputable def uniMedian (ν : Measure ℝ) : ℝ :=
  (sInf {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Iic t)} + sSup {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Ici t)}) / 2

/-- Unfolding lemma for `uniMedian`. -/
theorem uniMedian_def (ν : Measure ℝ) :
    uniMedian ν =
      (sInf {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Iic t)} +
        sSup {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Ici t)}) / 2 := by rfl

/-- Canonical univariate median absolute deviation (MAD) about `uniMedian ν`. -/
noncomputable def uniMAD (ν : Measure ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ (1 : ℝ) / 2 ≤ ν.real {t : ℝ | |t - uniMedian ν| ≤ r}}

/-- Unfolding lemma for `uniMAD`. -/
theorem uniMAD_def (ν : Measure ℝ) :
    uniMAD ν = sInf {r : ℝ | 0 ≤ r ∧ (1 : ℝ) / 2 ≤ ν.real {t : ℝ | |t - uniMedian ν| ≤ r}} := by
  rfl

/-- Canonical median/MAD directional projection depth of `x` with respect to `μ`. -/
noncomputable def medianMADProjectionDepth (μ : Measure (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  projectionDepth (fun u ↦ uniMedian (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)))
    (fun u ↦ uniMAD (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ))) x

/-- Unfolding lemma for `medianMADProjectionDepth`. -/
theorem medianMADProjectionDepth_def (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    medianMADProjectionDepth μ x =
      projectionDepth (fun u ↦ uniMedian (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)))
        (fun u ↦ uniMAD (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ))) x := by rfl

private lemma sInf_image_mul_add {S : Set ℝ} (hS : S.Nonempty) (hB : BddBelow S)
    {a : ℝ} (ha : 0 < a) (c : ℝ) : sInf ((fun r ↦ a * r + c) '' S) = a * sInf S + c := by
  obtain ⟨b, hb⟩ := hB
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf (hS.image _) fun _ ⟨r, hr, h⟩ ↦ h ▸ by nlinarith [csInf_le ⟨b, hb⟩ hr])
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt hS
    (show sInf S < sInf S + ε / a by linarith [div_pos hε ha])
  have hle : sInf ((fun r ↦ a * r + c) '' S) ≤ a * r + c :=
    csInf_le ⟨a * b + c, by rintro _ ⟨y, hy, rfl⟩; nlinarith [hb hy]⟩ ⟨r, hr, rfl⟩
  have hmul : a * (sInf S + ε / a) = a * sInf S + ε := by field_simp [ha.ne']
  nlinarith

private lemma sSup_image_mul_add {S : Set ℝ} (hS : S.Nonempty) (hB : BddAbove S)
    {a : ℝ} (ha : 0 < a) (c : ℝ) : sSup ((fun r ↦ a * r + c) '' S) = a * sSup S + c := by
  have hB' : BddBelow (-S) :=
    let ⟨u, hu⟩ := hB; ⟨-u, fun _ hy ↦ neg_le.mp (hu hy)⟩
  have h := sInf_image_mul_add hS.neg hB' ha (-c)
  rw [show (fun r ↦ a * r + (-c)) '' (-S) = -((fun r ↦ a * r + c) '' S) by
    ext t; simp only [mem_image, Set.mem_neg]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨-y, hy, by ring⟩,
      by rintro ⟨y, hy, h⟩; exact ⟨-y, by simpa using hy, by linarith⟩⟩,
    Real.sInf_neg, Real.sInf_neg] at h; linarith

private lemma uniMedian_bounds_of_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {R : ℝ}
    (hR : 0 < R) (hIcc : (3 : ℝ) / 4 < ν.real (Icc (-R) R)) :
    R ∈ {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Iic t)} ∧ (-R) ∈ {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Ici t)} ∧
      (∀ t ∈ {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Iic t)}, -R ≤ t) ∧
      (∀ t ∈ {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Ici t)}, t ≤ R) ∧
      |uniMedian ν| ≤ R ∧ uniMAD ν ≤ 2 * R := by
  have h1 : (1 : ℝ) / 2 ≤ ν.real (Iic R) := by
    linarith [measureReal_mono (show Icc (-R) R ⊆ Iic R from fun _ h ↦ h.2) (μ := ν)]
  have h2 : (1 : ℝ) / 2 ≤ ν.real (Ici (-R)) := by
    linarith [measureReal_mono (show Icc (-R) R ⊆ Ici (-R) from fun _ h ↦ h.1) (μ := ν)]
  have h3 : ∀ t ∈ {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Iic t)}, -R ≤ t := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    have hsum : ν.real (Iic t) + ν.real (Icc (-R) R) ≤ 1 := by
      rw [← measureReal_union (disjoint_left.mpr fun y h1 h2 ↦ by
        simp only [mem_Iic, mem_Icc] at h1 h2; linarith) measurableSet_Icc]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    linarith [show (1 : ℝ) / 2 ≤ ν.real (Iic t) from ht]
  have h4 : ∀ t ∈ {t : ℝ | (1 : ℝ) / 2 ≤ ν.real (Ici t)}, t ≤ R := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    have hsum : ν.real (Icc (-R) R) + ν.real (Ici t) ≤ 1 := by
      rw [← measureReal_union (disjoint_left.mpr fun y h1 h2 ↦ by
        simp only [mem_Icc, mem_Ici] at h1 h2; linarith) measurableSet_Ici]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    linarith [show (1 : ℝ) / 2 ≤ ν.real (Ici t) from ht]
  have hm : |uniMedian ν| ≤ R := by
    rw [uniMedian_def]
    exact abs_le.mpr ⟨by linarith [le_csInf ⟨R, h1⟩ h3, le_csSup ⟨R, h4⟩ h2],
      by linarith [csInf_le ⟨-R, h3⟩ h1, csSup_le ⟨-R, h2⟩ h4]⟩
  have hmad : uniMAD ν ≤ 2 * R := by
    rw [uniMAD_def]; refine csInf_le ⟨0, fun _ hr ↦ hr.1⟩ ⟨by linarith, ?_⟩
    linarith [measureReal_mono (show Icc (-R) R ⊆ {t | |t - uniMedian ν| ≤ 2 * R} from
      fun t ⟨ht1, ht2⟩ ↦ by change |t - uniMedian ν| ≤ 2 * R
                            linarith [abs_sub t (uniMedian ν), abs_le.mpr ⟨ht1, ht2⟩]) (μ := ν)]
  exact ⟨h1, h2, h3, h4, hm, hmad⟩

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma uniMedian_map_affine (ν : Measure ℝ) [IsProbabilityMeasure ν] {a : ℝ} (ha : a ≠ 0)
    (c : ℝ) : uniMedian (ν.map (fun t ↦ a * t + c)) = a * uniMedian ν + c := by
  have hpos : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (_ : 0 < a) (c : ℝ),
      uniMedian (μ.map (fun t ↦ a * t + c)) = a * uniMedian μ + c := fun μ _ a ha c ↦ by
    obtain ⟨R, hR, hball⟩ := exists_closedBall_measureReal_gt μ (p := (3 : ℝ) / 4) (by norm_num)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hball
    obtain ⟨h1, h2, h3, h4, _, _⟩ := uniMedian_bounds_of_Icc hR hball
    have himg : ∀ (I : ℝ → Set ℝ), (∀ t, MeasurableSet (I t)) →
        (∀ t, (fun r ↦ a * r + c) ⁻¹' I t = I ((t - c) / a)) →
        {t | (1 : ℝ) / 2 ≤ (μ.map (fun r ↦ a * r + c)).real (I t)} =
          (fun r ↦ a * r + c) '' {t | (1 : ℝ) / 2 ≤ μ.real (I t)} := fun I hIm hpre ↦ by
      ext t; simp only [mem_ofPred_eq, mem_image]
      rw [measureReal_def, Measure.map_apply (by fun_prop) (hIm t), hpre, ← measureReal_def]
      exact ⟨fun h ↦ ⟨(t - c) / a, h, by field_simp [ha.ne']; ring⟩,
        by rintro ⟨r, hr, rfl⟩; rwa [show (a * r + c - c) / a = r by field_simp [ha.ne']; ring]⟩
    have hset1 := himg Iic (fun _ ↦ measurableSet_Iic) (fun t ↦ by
      ext r; simp only [mem_preimage,
        mem_Iic]; rw [le_div_iff₀ ha]; constructor <;> intro <;> linarith)
    have hset2 := himg Ici (fun _ ↦ measurableSet_Ici) (fun t ↦ by
      ext r; simp only [mem_preimage,
        mem_Ici]; rw [div_le_iff₀ ha]; constructor <;> intro <;> linarith)
    rw [uniMedian_def, uniMedian_def, hset1, hset2,
      sInf_image_mul_add ⟨R, h1⟩ ⟨-R, h3⟩ ha c, sSup_image_mul_add ⟨-R, h2⟩ ⟨R, h4⟩ ha c]; ring
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hneg : uniMedian (ν.map (-·)) = -uniMedian ν := by
      have h1 : {t | (1 : ℝ) / 2 ≤ (ν.map (-·)).real (Iic t)} =
          -{t | (1 : ℝ) / 2 ≤ ν.real (Ici t)} := by
        ext t; simp only [mem_ofPred_eq, Set.mem_neg]
        rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic, ← measureReal_def,
          show ((-·) : ℝ → ℝ) ⁻¹' Iic t = Ici (-t) by ext r; simp]
      have h2 : {t | (1 : ℝ) / 2 ≤ (ν.map (-·)).real (Ici t)} =
          -{t | (1 : ℝ) / 2 ≤ ν.real (Iic t)} := by
        ext t; simp only [mem_ofPred_eq, Set.mem_neg]
        rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici, ← measureReal_def,
          show ((-·) : ℝ → ℝ) ⁻¹' Ici t = Iic (-t) by ext r; simp]
      rw [uniMedian_def, uniMedian_def, h1, h2, Real.sInf_neg, Real.sSup_neg]; ring
    have : IsProbabilityMeasure (ν.map (-·)) := isProb_map measurable_neg
    rw [show (fun t ↦ a * t + c) = (fun t ↦ (-a) * t + c) ∘ (-·) by ext t; simp,
      ← Measure.map_map (by fun_prop) measurable_neg, hpos _ (neg_pos.mpr ha_neg) c, hneg]; ring
  · exact hpos ν ha_pos c

private lemma uniMAD_map_affine (ν : Measure ℝ) [IsProbabilityMeasure ν] {a : ℝ} (ha : a ≠ 0)
    (c : ℝ) : uniMAD (ν.map (fun t ↦ a * t + c)) = |a| * uniMAD ν := by
  have habs : 0 < |a| := abs_pos.mpr ha
  obtain ⟨R, hR, hball⟩ := exists_closedBall_measureReal_gt ν (p := (3 : ℝ) / 4) (by norm_num)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hball
  obtain ⟨_, _, _, _, hm, _⟩ := uniMedian_bounds_of_Icc hR hball
  set T := {r : ℝ | 0 ≤ r ∧ (1 : ℝ) / 2 ≤ ν.real {t : ℝ | |t - uniMedian ν| ≤ r}}
  have hT_ne : T.Nonempty := ⟨2 * R, by linarith, by
    linarith [measureReal_mono (show Icc (-R) R ⊆ {t | |t - uniMedian ν| ≤ 2 * R} from
      fun t ⟨h1, h2⟩ ↦ by change |t - uniMedian ν| ≤ 2 * R
                          linarith [abs_sub t (uniMedian ν), abs_le.mpr ⟨h1, h2⟩]) (μ := ν)]⟩
  have hset : {r | 0 ≤ r ∧ (1 : ℝ) / 2 ≤ (ν.map (fun t ↦ a * t + c)).real
      {t | |t - uniMedian (ν.map (fun t ↦ a * t + c))| ≤ r}} = (fun r ↦ |a| * r + 0) '' T := by
    ext r; simp only [mem_ofPred_eq, mem_image, add_zero, T]; rw [uniMedian_map_affine ν ha c]
    rw [measureReal_def, Measure.map_apply (by fun_prop)
        (isClosed_le (by fun_prop) continuous_const).measurableSet, ← measureReal_def,
      show (fun t ↦ a * t + c) ⁻¹' {t | |t - (a * uniMedian ν + c)| ≤ r} =
          {t | |t - uniMedian ν| ≤ r / |a|} by
        ext t; simp only [mem_preimage, mem_ofPred_eq]
        rw [show a * t + c - (a * uniMedian ν + c) = a * (t - uniMedian ν) by ring, abs_mul,
          le_div_iff₀' habs]]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨r / |a|, ⟨div_nonneg h0 habs.le, h1⟩, mul_div_cancel₀ r habs.ne'⟩,
      by rintro ⟨s, ⟨h0, h1⟩, rfl⟩
         exact ⟨mul_nonneg habs.le h0, by rwa [mul_div_cancel_left₀ s habs.ne']⟩⟩
  rw [uniMAD_def, uniMAD_def, hset, sInf_image_mul_add hT_ne ⟨0, fun _ hr ↦ hr.1⟩ habs 0, add_zero]

private lemma uniMedian_uniMAD_sphere_bounds (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    ∃ M S : ℝ, 0 < S ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        |uniMedian (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ))| ≤ M) ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        uniMAD (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)) ≤ S) := by
  obtain ⟨R, hR, hmass⟩ := exists_closedBall_measureReal_gt μ (p := (3 : ℝ) / 4) (by norm_num)
  have hb : ∀ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      |uniMedian (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ))| ≤ R ∧
      uniMAD (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)) ≤ 2 * R := fun u ↦ by
    have : IsProbabilityMeasure (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)) :=
      isProb_map (by fun_prop)
    have hIcc : (3 : ℝ) / 4 <
        (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)).real (Icc (-R) R) := by
      rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Icc, ← measureReal_def]
      refine lt_of_lt_of_le hmass (measureReal_mono fun y hy ↦ abs_le.mp ?_)
      simpa [show ‖(u : EuclideanSpace ℝ ι)‖ = 1 by simp] using
        (abs_real_inner_le_norm (u : EuclideanSpace ℝ ι) y).trans
          (by simpa [mem_closedBall] using hy)
    have h := uniMedian_bounds_of_Icc hR hIcc; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  exact ⟨R, 2 * R, by linarith, fun u ↦ (hb u).1, fun u ↦ (hb u).2⟩

/-- **Canonical median/MAD projection depth satisfies all four Zuo–Serfling (2000) axioms**, has
closed convex central regions, and is quasi-concave over all probability laws with uniformly
positive directional MAD. -/
theorem medianMADProjectionDepth_satisfies_zuoSerflingAxioms [Nonempty ι] :
    let ℱ : Set (Measure (EuclideanSpace ℝ ι)) :=
      {μ | IsProbabilityMeasure μ ∧ ∃ s₀ : ℝ, 0 < s₀ ∧
        ∀ u : sphere (0 : EuclideanSpace ℝ ι) 1,
          s₀ ≤ uniMAD (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ))}
    IsZuoSerflingDepth ℱ medianMADProjectionDepth ∧
      HasConvexClosedCentralRegions ℱ medianMADProjectionDepth ∧
      IsQuasiConcaveDepth ℱ medianMADProjectionDepth := by
  intro ℱ
  have hqc : IsQuasiConcaveDepth ℱ medianMADProjectionDepth := by
    rintro μ ⟨hprob, s₀, hs₀, hmad⟩ x z _ ht0 ht1; have : IsProbabilityMeasure μ := hprob
    obtain ⟨M, _, _, hm, _⟩ := uniMedian_uniMAD_sphere_bounds μ
    exact min_projectionDepth_le hs₀ hm hmad x z ht0 ht1
  refine ⟨⟨?_, ?_, hqc.hasRayMonotonicity, ?_⟩, ?_, hqc⟩
  · rintro μ ⟨hprob, _, _, _⟩ L b x; have : IsProbabilityMeasure μ := hprob
    let Ladj := (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).adjoint
    have hratio : ∀ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        ∃ v : sphere (0 : EuclideanSpace ℝ ι) 1,
          (v : EuclideanSpace ℝ ι) = ‖Ladj (u : EuclideanSpace ℝ ι)‖⁻¹ • Ladj u ∧
          |⟪(u : EuclideanSpace ℝ ι), L x + b⟫_ℝ -
              uniMedian ((μ.map (fun y ↦ L y + b)).map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ))| /
            uniMAD ((μ.map (fun y ↦ L y + b)).map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)) =
          |⟪(v : EuclideanSpace ℝ ι), x⟫_ℝ -
              uniMedian (μ.map (fun y ↦ ⟪(v : EuclideanSpace ℝ ι), y⟫_ℝ))| /
            uniMAD (μ.map (fun y ↦ ⟪(v : EuclideanSpace ℝ ι), y⟫_ℝ)) := fun u ↦ by
      set w := Ladj (u : EuclideanSpace ℝ ι)
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
        have h1 : ⟪w, L.symm (u : EuclideanSpace ℝ ι)⟫_ℝ = ⟪(u : EuclideanSpace ℝ ι), u⟫_ℝ := by
          simp [w, Ladj, ContinuousLinearMap.adjoint_inner_left]
        rw [h0, inner_zero_left] at h1
        have h2 : (u : EuclideanSpace ℝ ι) = 0 := inner_self_eq_zero.mp h1.symm
        have h3 : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := by simp
        simp [h2] at h3
      let v : sphere (0 : EuclideanSpace ℝ ι) 1 :=
        ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ hnw.ne']⟩
      have hadj : ∀ y, ⟪(u : EuclideanSpace ℝ ι), L y⟫_ℝ =
          ‖w‖ * ⟪(v : EuclideanSpace ℝ ι), y⟫_ℝ := fun y ↦ by
        have h1 : ⟪(u : EuclideanSpace ℝ ι), L y⟫_ℝ = ⟪w, y⟫_ℝ := by
          simpa [w, Ladj] using (ContinuousLinearMap.adjoint_inner_left
            (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) y (u : EuclideanSpace ℝ ι)).symm
        rw [h1]; simp only [v, real_inner_smul_left]; field_simp [hnw.ne']
      have hmap : (μ.map (fun y ↦ L y + b)).map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ) =
          (μ.map (fun y ↦ ⟪(v : EuclideanSpace ℝ ι), y⟫_ℝ)).map
            (fun t ↦ ‖w‖ * t + ⟪(u : EuclideanSpace ℝ ι), b⟫_ℝ) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1; ext y; simp [inner_add_right, hadj]
      have : IsProbabilityMeasure (μ.map (fun y ↦ ⟪(v : EuclideanSpace ℝ ι), y⟫_ℝ)) :=
        isProb_map (by fun_prop)
      refine ⟨v, rfl, ?_⟩
      rw [hmap, uniMedian_map_affine _ hnw.ne', uniMAD_map_affine _ hnw.ne', abs_of_pos hnw,
        inner_add_right, hadj x, show ‖w‖ * ⟪(v : EuclideanSpace ℝ ι), x⟫_ℝ +
          ⟪(u : EuclideanSpace ℝ ι), b⟫_ℝ - (‖w‖ * uniMedian _ + ⟪(u : EuclideanSpace ℝ ι), b⟫_ℝ) =
          ‖w‖ * (⟪(v : EuclideanSpace ℝ ι), x⟫_ℝ - uniMedian _) by ring,
        abs_mul, abs_of_pos hnw, mul_div_mul_left _ _ hnw.ne']
    rw [medianMADProjectionDepth_def, medianMADProjectionDepth_def, projectionDepth_apply,
      projectionDepth_apply]; congr 2; apply congrArg sSup; ext r; constructor
    · rintro ⟨u, rfl⟩; obtain ⟨v, _, hv⟩ := hratio u; exact ⟨v, hv.symm⟩
    · rintro ⟨v, rfl⟩
      let w₀ := (L.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).adjoint
        (v : EuclideanSpace ℝ ι)
      have hw₀ : Ladj w₀ = (v : EuclideanSpace ℝ ι) :=
        ext_inner_right ℝ fun y ↦ by simp [Ladj, w₀, ContinuousLinearMap.adjoint_inner_left]
      have hnw₀ : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, map_zero] at hw₀; have : ‖(v : EuclideanSpace ℝ ι)‖ = 1 := by simp
        rw [← hw₀] at this; simp at this
      let u : sphere (0 : EuclideanSpace ℝ ι) 1 :=
        ⟨‖w₀‖⁻¹ • w₀, by simp [norm_smul, inv_mul_cancel₀ hnw₀.ne']⟩
      obtain ⟨v', hv'_eq, hv'⟩ := hratio u
      have hvs : v' = v := Subtype.ext (by
        rw [hv'_eq]; simp only [u, map_smul, hw₀, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnw₀), show ‖(v : EuclideanSpace ℝ ι)‖ = 1 by simp, mul_one,
          inv_inv, smul_smul, mul_inv_cancel₀ hnw₀.ne', one_smul])
      exact ⟨u, by dsimp only; rw [hv', hvs]⟩
  · rintro μ ⟨hprob, s₀, hs₀, hmad⟩ m hsym x _; have : IsProbabilityMeasure μ := hprob
    change medianMADProjectionDepth μ x ≤ medianMADProjectionDepth μ m
    obtain ⟨M, _, _, hm, _⟩ := uniMedian_uniMAD_sphere_bounds μ
    have hmed : ∀ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        uniMedian (μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)) =
          ⟪(u : EuclideanSpace ℝ ι), m⟫_ℝ := fun u ↦ by
      set ν := μ.map (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ)
      have : IsProbabilityMeasure ν := isProb_map (by fun_prop)
      have hνs : ν.map (fun t ↦ (-1 : ℝ) * t + 2 * ⟪(u : EuclideanSpace ℝ ι), m⟫_ℝ) = ν := by
        dsimp only [ν]; rw [Measure.map_map (by fun_prop) (by fun_prop),
          show ((fun t ↦ (-1 : ℝ) * t + 2 * ⟪(u : EuclideanSpace ℝ ι), m⟫_ℝ) ∘
              fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ) =
              (fun y ↦ ⟪(u : EuclideanSpace ℝ ι), y⟫_ℝ) ∘ fun y ↦ 2 • m - y by
            ext y; simp [inner_sub_right, two_smul, inner_add_right]; ring,
          ← Measure.map_map (by fun_prop) (by fun_prop), isCentrallySymmetricMeasure_iff.mp hsym]
      have heq := uniMedian_map_affine ν (by norm_num : (-1 : ℝ) ≠ 0)
        (2 * ⟪(u : EuclideanSpace ℝ ι), m⟫_ℝ)
      rw [hνs] at heq; linarith
    have hval : medianMADProjectionDepth μ m = 1 := by simp [medianMADProjectionDepth_def, hmed]
    rw [hval, medianMADProjectionDepth_def, projectionDepth_apply]
    exact inv_le_one_of_one_le₀ (by linarith [projOutlyingness_nonneg hs₀ hm hmad x])
  · rintro μ ⟨hprob, s₀, hs₀, hmad⟩; have : IsProbabilityMeasure μ := hprob
    obtain ⟨M, S, _, hm, hS⟩ := uniMedian_uniMAD_sphere_bounds μ
    exact tendsto_projectionDepth_cobounded hs₀ hm hmad hS
  · rintro μ ⟨hprob, s₀, hs₀, hmad⟩ α; have : IsProbabilityMeasure μ := hprob
    obtain ⟨M, _, _, hm, _⟩ := uniMedian_uniMAD_sphere_bounds μ
    exact convex_and_isClosed_projectionCentralRegion hs₀ hm hmad α

end ProjectionDepth

section SimplicialDepth

-- Upstream `PaperLib.Statistics.StatisticalDepth.Basic` fails to compile under Lean v4.36.0
-- (`Basic.lean:303:62`, `unusedSimpArgs`), so `liuSimplicialDepth` is defined locally here.
/-- Liu's simplicial depth on `EuclideanSpace ℝ (Fin d)`: the probability that `x` lies in the
convex hull of `d + 1` i.i.d. draws from `μ`. -/
noncomputable def liuSimplicialDepth {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Measure.pi fun _ : Fin (d + 1) ↦ μ).real
    {X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | x ∈ convexHull ℝ (Set.range X)}

/-- Unfolding lemma for `liuSimplicialDepth`. -/
theorem liuSimplicialDepth_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    liuSimplicialDepth μ x = (Measure.pi fun _ : Fin (d + 1) ↦ μ).real
      {X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | x ∈ convexHull ℝ (Set.range X)} := by rfl

/-- Evaluation of `liuSimplicialDepth`. -/
@[simp, grind =]
theorem liuSimplicialDepth_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    liuSimplicialDepth μ x = (Measure.pi fun _ : Fin (d + 1) ↦ μ).real
      {X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | x ∈ convexHull ℝ (Set.range X)} := by rfl

/-- **Zuo–Serfling (P1) affine invariance** of Liu's simplicial depth in every dimension `d`. -/
theorem simplicialDepth_hasAffineInvariance (d : ℕ) :
    HasAffineInvariance {μ : Measure (EuclideanSpace ℝ (Fin d)) | IsProbabilityMeasure μ}
      (liuSimplicialDepth (d := d)) := by
  intro μ hμ L b x; have : IsProbabilityMeasure μ := hμ
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (L.toHomeomorph.trans (Homeomorph.addRight b)).toMeasurableEquiv
  let ePi := MeasurableEquiv.piCongrRight fun _ : Fin (d + 1) ↦ e
  have hpi : (Measure.pi fun _ : Fin (d + 1) ↦ μ.map (fun y ↦ L y + b)) =
      (Measure.pi fun _ : Fin (d + 1) ↦ μ).map ePi :=
    (Measure.pi_map_pi (μ := fun _ : Fin (d + 1) ↦ μ) (f := fun _ ↦ (fun y ↦ L y + b))
      (fun _ ↦ (by fun_prop : Measurable _).aemeasurable)).symm.trans (by congr 1)
  let T := L.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ b)
  have hTe : ∀ y, T.toAffineMap y = L y + b := fun y ↦ by simp [T, vadd_eq_add, add_comm]
  have hpre : ePi ⁻¹' {X | L x + b ∈ convexHull ℝ (Set.range X)} =
      {X | x ∈ convexHull ℝ (Set.range X)} := by
    ext X; simp only [mem_preimage, mem_ofPred_eq]
    have hr : Set.range (ePi X) = T.toAffineMap '' Set.range X := by
      ext z; simp only [mem_range, mem_image, hTe]
      exact ⟨by rintro ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩⟩
    rw [hr, ← AffineMap.image_convexHull T.toAffineMap, ← hTe x]; exact T.injective.mem_set_image
  rw [liuSimplicialDepth_def, liuSimplicialDepth_def, hpi, measureReal_def,
    ePi.map_apply, hpre, ← measureReal_def]

/-- **Zuo–Serfling (P4) vanishing at infinity** of Liu's simplicial depth in every dimension `d`. -/
theorem tendsto_simplicialDepth_cobounded {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    Tendsto (liuSimplicialDepth μ) (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_iff_exists_mem]
  have hδ : 0 < ε / (d + 1 : ℝ) := div_pos hε (by positivity)
  obtain ⟨R, _, hR⟩ := exists_closedBall_measureReal_gt μ (p := 1 - ε / (d + 1 : ℝ)) (by linarith)
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  refine ⟨Bᶜ, Metric.isBounded_closedBall, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, liuSimplicialDepth_def, abs_of_nonneg measureReal_nonneg]
  have hsub : {X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | x ∈ convexHull ℝ (Set.range X)} ⊆
      ⋃ i : Fin (d + 1), {X | X i ∈ Bᶜ} := fun X hX ↦ by
    by_contra hnot; simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_exists,
      not_not] at hnot
    exact hx (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hnot i) (convex_closedBall 0 R) hX)
  set π := Measure.pi (fun _ : Fin (d + 1) ↦ μ)
  have hcoord : ∀ i : Fin (d + 1), π.real {X | X i ∈ Bᶜ} = μ.real Bᶜ := fun i ↦ by
    have heq : {X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | X i ∈ Bᶜ} =
        Set.univ.pi (fun j : Fin (d + 1) ↦ if j = i then Bᶜ else Set.univ) := by
      ext X; simp only [mem_ofPred_eq, mem_univ_pi]
      exact ⟨fun h j ↦ by split_ifs with hji; exacts [hji ▸ h, trivial], fun h ↦ by simpa using h i⟩
    rw [heq, measureReal_def, Measure.pi_pi, Finset.prod_eq_single i
      (fun j _ hji ↦ by simp [hji, measure_univ]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [measureReal_def]
  have hcompl : μ.real Bᶜ < ε / (d + 1 : ℝ) := by
    rw [measureReal_compl Metric.isClosed_closedBall.measurableSet, probReal_univ]; linarith
  calc π.real {X | x ∈ convexHull ℝ (Set.range X)}
      ≤ ∑ i : Fin (d + 1), π.real {X | X i ∈ Bᶜ} :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ = (d + 1 : ℝ) * μ.real Bᶜ := by simp_rw [hcoord]; simp [Finset.sum_const, nsmul_eq_mul]
    _ < (d + 1 : ℝ) * (ε / (d + 1 : ℝ)) := mul_lt_mul_of_pos_left hcompl (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma liuSimplicialDepth_fin1_formula (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure μ] (x : EuclideanSpace ℝ (Fin 1)) :
    liuSimplicialDepth μ x =
      2 * μ.real {y | y 0 ≤ x 0} * μ.real {y | x 0 ≤ y 0} - (μ.real {x}) ^ 2 := by
  let L := {y : EuclideanSpace ℝ (Fin 1) | y 0 ≤ x 0}
  let U := {y : EuclideanSpace ℝ (Fin 1) | x 0 ≤ y 0}
  have hLm : MeasurableSet L := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hUm : MeasurableSet U := (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hLU_inter : L ∩ U = {x} := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, L, U]
    exact ⟨fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i; exact le_antisymm h1 h2,
      by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩
  have hseg : ∀ X : Fin 2 → EuclideanSpace ℝ (Fin 1), x ∈ convexHull ℝ (Set.range X) ↔
      (X 0 0 ≤ x 0 ∧ x 0 ≤ X 1 0) ∨ (X 1 0 ≤ x 0 ∧ x 0 ≤ X 0 0) := fun X ↦ by
    have hr : Set.range X = {X 0, X 1} := by
      ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1,
        rfl⟩]⟩
    rw [hr, convexHull_pair, segment_eq_image]; constructor
    · rintro ⟨t, ⟨h0, h1⟩, ht⟩
      have hc : (1 - t) * X 0 0 + t * X 1 0 = x 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ht
      rcases le_total (X 0 0) (X 1 0) with h | h <;> [left; right] <;> constructor <;> nlinarith
    · have hmk : ∀ {a b : EuclideanSpace ℝ (Fin 1)}, a 0 ≤ x 0 → x 0 ≤ b 0 →
          ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b = x := fun {a b} h1 h2 ↦ by
        by_cases heq : a 0 = b 0
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; fin_cases i; simp; linarith⟩
        · have hp : 0 < b 0 - a 0 := sub_pos.mpr (lt_of_le_of_ne (h1.trans h2) heq)
          refine ⟨(x 0 - a 0) / (b 0 - a 0),
            ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
          ext i; fin_cases i; change (1 - _) * a 0 + _ * b 0 = x 0; field_simp [hp.ne']; ring
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hmk h1 h2
      · obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := hmk h1 h2
        exact ⟨1 - t, ⟨by linarith, by linarith⟩, by simpa [sub_sub_cancel, add_comm] using ht⟩
  set π := Measure.pi (fun _ : Fin 2 ↦ μ)
  let A := Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then L else U)
  let B := Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then U else L)
  have hAB : {X : Fin 2 → EuclideanSpace ℝ (Fin 1) | x ∈ convexHull ℝ (Set.range X)} = A ∪ B := by
    ext X; simp only [mem_ofPred_eq, mem_union, mem_univ_pi, A, B, L, U]; rw [hseg]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; intro i; fin_cases i <;> simp [h1, h2]
      · right; intro i; fin_cases i <;> simp [h1, h2]
    · rintro (h | h)
      · left; exact ⟨by simpa using h 0, by simpa using h 1⟩
      · right; exact ⟨by simpa using h 1, by simpa using h 0⟩
  have hAB_inter : A ∩ B = Set.univ.pi (fun _ : Fin 2 ↦ ({x} : Set _)) := by
    ext X; simp only [mem_inter_iff, mem_univ_pi, A, B]
    constructor
    · rintro ⟨hA, hB⟩ i
      fin_cases i
      · exact hLU_inter ▸ ⟨by simpa using hA 0, by simpa using hB 0⟩
      · exact hLU_inter ▸ ⟨by simpa using hB 1, by simpa using hA 1⟩
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi : X i ∈ L ∩ U := hLU_inter.symm ▸ h i
        fin_cases i <;> [exact hi.1; exact hi.2]
      · have hi : X i ∈ L ∩ U := hLU_inter.symm ▸ h i
        fin_cases i <;> [exact hi.2; exact hi.1]
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> assumption
  have h := measureReal_union_add_inter (μ := π) (s := A) (t := B) hBm
  have hA_val : π.real A = μ.real L * μ.real U := by
    rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]; rfl
  have hB_val : π.real B = μ.real U * μ.real L := by
    rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]; rfl
  have hI_val : π.real (A ∩ B) = (μ.real {x}) ^ 2 := by
    rw [hAB_inter, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul, sq]; rfl
  rw [liuSimplicialDepth_def, hAB]; linarith

/-- **Dimension-1 atomless simplicial depth satisfies all four Zuo–Serfling axioms** and is
quasi-concave, via `SD(x; μ) = 2 · HD(x; μ) · (1 - HD(x; μ))` on `[0, 1 / 2]`. -/
theorem simplicialDepth_oneDim_atomless_satisfies_zuoSerflingAxioms :
    let ℱ : Set (Measure (EuclideanSpace ℝ (Fin 1))) :=
      {μ | IsProbabilityMeasure μ ∧ NullSingletonClass μ}
    IsZuoSerflingDepth ℱ (liuSimplicialDepth (d := 1)) ∧
      IsQuasiConcaveDepth ℱ (liuSimplicialDepth (d := 1)) := by
  intro ℱ
  have hform : ∀ μ ∈ ℱ, ∀ x : EuclideanSpace ℝ (Fin 1),
      liuSimplicialDepth μ x = 2 * μ.halfspaceDepth x * (1 - μ.halfspaceDepth x) ∧
        μ.halfspaceDepth x ≤ 1 / 2 := by
    rintro μ ⟨hprob, hatom⟩ x; have : IsProbabilityMeasure μ := hprob
    have : NullSingletonClass μ := hatom
    let L := {y : EuclideanSpace ℝ (Fin 1) | y 0 ≤ x 0}
    let U := {y : EuclideanSpace ℝ (Fin 1) | x 0 ≤ y 0}
    have hLU_inter : L ∩ U = {x} := by
      ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, L, U]
      exact ⟨fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i; exact le_antisymm h1 h2,
        by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩
    have hLU_sum : μ.real L + μ.real U = 1 := by
      have h := measureReal_union_add_inter (μ := μ) (s := L) (t := U)
        (isClosed_le continuous_const (by fun_prop)).measurableSet
      rw [show L ∪ U = Set.univ by ext y; simp [L, U, le_total], hLU_inter, probReal_univ,
        measureReal_def (s := {x}), measure_singleton, ENNReal.toReal_zero, add_zero] at h; linarith
    have hhd : μ.halfspaceDepth x = min (μ.real L) (μ.real U) := by
      rw [Measure.halfspaceDepth_eq_sInf_sphere]
      have himg : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
          μ.real {y | 0 ≤ ⟪(u : EuclideanSpace ℝ (Fin 1)), y - x⟫_ℝ}) '' Set.univ =
          {μ.real L, μ.real U} := by
        ext r; simp only [mem_image, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨u, rfl⟩
          have hu1 : |u.1 0| = 1 := by
            have hn : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
              abs_abs] at hn; exact hn
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hu1 with h1 | h1
          · right; congr 1; ext y; simp [PiLp.inner_apply, h1, U, sub_nonneg]
          · left; congr 1; ext y; simp [PiLp.inner_apply, h1, L, sub_nonneg]
        · rintro (rfl | rfl)
          · exact ⟨⟨EuclideanSpace.single 0 (-1), by simp⟩,
            by congr 1; ext y; simp [PiLp.inner_apply, L, sub_nonneg]⟩
          · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by congr 1; ext y; simp [PiLp.inner_apply,
            U, sub_nonneg]⟩
      rw [himg, csInf_pair]
    have hsd : liuSimplicialDepth μ x = 2 * μ.real L * μ.real U := by
      rw [liuSimplicialDepth_fin1_formula, measureReal_def (s := {x}), measure_singleton,
        ENNReal.toReal_zero]; ring
    rw [hsd, hhd]; rcases le_total (μ.real L) (μ.real U) with h | h
    · rw [min_eq_left h, show 1 - μ.real L = μ.real U by linarith]; exact ⟨rfl, by linarith⟩
    · rw [min_eq_right h, show 1 - μ.real U = μ.real L by linarith]; exact ⟨by ring, by linarith⟩
  have hphi : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → 2 * a * (1 - a) ≤ 2 * b * (1 - b) :=
    fun _ _ _ ↦ by nlinarith
  have hqc : IsQuasiConcaveDepth ℱ (liuSimplicialDepth (d := 1)) := fun μ hμ x z t ht0 ht1 ↦ by
    have : IsProbabilityMeasure μ := hμ.1
    rw [(hform μ hμ x).1, (hform μ hμ z).1, (hform μ hμ _).1]
    have hmin := μ.min_halfspaceDepth_le x z ht0 ht1
    rcases le_total (μ.halfspaceDepth x) (μ.halfspaceDepth z) with hxz | hzx
    · rw [min_eq_left hxz] at hmin
      exact (min_le_left _ _).trans (hphi (μ.halfspaceDepth_nonneg x) hmin (hform μ hμ _).2)
    · rw [min_eq_right hzx] at hmin
      exact (min_le_right _ _).trans (hphi (μ.halfspaceDepth_nonneg z) hmin (hform μ hμ _).2)
  refine ⟨⟨fun μ hμ L b x ↦ simplicialDepth_hasAffineInvariance 1 μ hμ.1 L b x, ?_,
    hqc.hasRayMonotonicity, fun μ hμ ↦ by
      have : IsProbabilityMeasure μ := hμ.1; exact tendsto_simplicialDepth_cobounded μ⟩, hqc⟩
  intro μ hμ m hsym x _; have : IsProbabilityMeasure μ := hμ.1
  change liuSimplicialDepth μ x ≤ liuSimplicialDepth μ m
  rw [(hform μ hμ x).1, (hform μ hμ m).1]
  exact hphi (μ.halfspaceDepth_nonneg x)
    (isMaxOn_halfspaceDepth_of_centrallySymmetric hsym (mem_univ x)) (hform μ hμ m).2

/-- **Negative sharpness witness**: on `EuclideanSpace ℝ (Fin 1)`, the symmetric two-point law
`μ = (1 / 2) δ_{-1} + (1 / 2) δ_1` has simplicial depth `1 / 2` at `0` and `3 / 4` at `1`, so
Liu's simplicial depth fails Zuo–Serfling axiom (P2) over general probability measures. -/
theorem simplicialDepth_fails_centerMaximality_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧ IsCentrallySymmetricMeasure μ 0 ∧
        liuSimplicialDepth μ 0 = 1 / 2 ∧
        liuSimplicialDepth μ (EuclideanSpace.single 0 (1 : ℝ)) = 3 / 4 ∧
        ¬ HasCenterMaximality {ν : Measure (EuclideanSpace ℝ (Fin 1)) | IsProbabilityMeasure ν}
          (liuSimplicialDepth (d := 1)) := by
  classical
  let pN : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
  let pP : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ((1 : ℝ≥0∞) / 2) • Measure.dirac pN + ((1 : ℝ≥0∞) / 2) • Measure.dirac pP
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]; exact ENNReal.add_halves 1⟩
  have : IsProbabilityMeasure μ := hprob
  have hsym : IsCentrallySymmetricMeasure μ 0 := by
    rw [isCentrallySymmetricMeasure_iff]
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦
        2 • (0 : EuclideanSpace ℝ (Fin 1)) - y) := by fun_prop
    ext s hs; rw [Measure.map_apply hm hs]
    have h1 : 2 • (0 : EuclideanSpace ℝ (Fin 1)) - pN = pP := by ext i; fin_cases i; simp [pN, pP]
    have h2 : 2 • (0 : EuclideanSpace ℝ (Fin 1)) - pP = pN := by ext i; fin_cases i; simp [pN, pP]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs, Set.indicator, mem_preimage,
      h1, h2, Pi.one_apply, smul_eq_mul]; rw [add_comm]
  have hμ_eval : ∀ (s : Set (EuclideanSpace ℝ (Fin 1))), MeasurableSet s →
      μ.real s = (if pN ∈ s then (1 : ℝ) / 2 else 0) + (if pP ∈ s then (1 : ℝ) / 2 else 0) :=
    fun s hs ↦ by
      simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply]
      split_ifs <;> simp [ENNReal.toReal_add]
  have hsd0 : liuSimplicialDepth μ 0 = 1 / 2 := by
    rw [liuSimplicialDepth_fin1_formula,
      hμ_eval _ (isClosed_le (by fun_prop) continuous_const).measurableSet,
      hμ_eval _ (isClosed_le continuous_const (by fun_prop)).measurableSet,
      hμ_eval _ (measurableSet_singleton _)]
    have h0N : pN ≠ 0 :=
      fun h ↦ by simpa [pN] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    have h0P : pP ≠ 0 :=
      fun h ↦ by simpa [pP] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    simp [pN, pP, h0N, h0P]; norm_num
  have hsd1 : liuSimplicialDepth μ pP = 3 / 4 := by
    rw [liuSimplicialDepth_fin1_formula,
      hμ_eval _ (isClosed_le (by fun_prop) continuous_const).measurableSet,
      hμ_eval _ (isClosed_le continuous_const (by fun_prop)).measurableSet,
      hμ_eval _ (measurableSet_singleton _)]
    have hne : pN ≠ pP := fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; simp [pN, pP] at h0; linarith
    simp [pN, pP, hne]; norm_num
  refine ⟨μ, hprob, hsym, hsd0, hsd1, fun hmax ↦ ?_⟩
  have hle : liuSimplicialDepth μ pP ≤ liuSimplicialDepth μ 0 := hmax μ hprob 0 hsym (mem_univ pP)
  linarith

end SimplicialDepth

end Statistics.LauritzenHSICTukey

end
