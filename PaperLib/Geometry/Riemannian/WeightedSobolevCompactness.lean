/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedManifoldH1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import PaperLib.Analysis.Sobolev.EuclideanBenciFortunato
import PaperLib.Analysis.Sobolev.WeightedManifoldCompactness
import PaperLib.Geometry.Riemannian.HebeySobolevEmbedding
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Sequences
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# Compact Weighted Sobolev Embeddings on Riemannian Manifolds and Euclidean Space

This module defines the geometric and potential hypotheses governing compact embeddings
`H¹_V(M) ↪ L^q(M, dV)` (`q ∈ [2, 2*)`) for the weighted Sobolev space `WeightedSobolevH1 I M V`
introduced in `PaperLib.Analysis.Sobolev.WeightedManifoldH1`, proves the two classical
compactness theorems of Faraci–Farkas / Hebey and Benci–Fortunato unconditionally under standard
Lean axioms, and establishes base-case and sharpness witnesses on `ℝ³`.

## Main definitions

- `RiemannianSobolev.HasLocallyBoundedPotential`, `RiemannianSobolev.HasUniformUnitBallVolume`,
  `RiemannianSobolev.HasAsymptoticallyNonnegRicci`, `RiemannianSobolev.IsCoercivePotential`,
  `RiemannianSobolev.HasBenciFortunatoPotential`.

## Main results

- `RiemannianSobolev.HasLocallyBoundedPotential.of_continuous`,
  `RiemannianSobolev.HasLocallyBoundedPotential.isAdmissiblePotential`,
  `RiemannianSobolev.HasAsymptoticallyNonnegRicci.exists_ricci_lower_bound`.
- `RiemannianSobolev.faraciFarkas_compactWeightedSobolevEmbedding_of_isAdmissible`,
  `RiemannianSobolev.faraciFarkas_compactWeightedSobolevEmbedding` (Faraci–Farkas 2019, Lemma 2.1;
  Hebey 2000, Theorem 3.2),
  `RiemannianSobolev.benciFortunato_compactWeightedSobolevEmbedding_of_isAdmissible`,
  `RiemannianSobolev.benciFortunato_compactWeightedSobolevEmbedding` (Benci–Fortunato 1978,
  Theorem 2.4).
- `RiemannianSobolev.harmonicPotential_satisfies_faraciFarkas_and_benciFortunato`,
  `RiemannianSobolev.not_hasCompactWeightedSobolevEmbedding_const_euclidean_three`.

## References

* V. Benci and D. Fortunato, *Discreteness conditions of the spectrum of Schrödinger operators*,
  J. Math. Anal. Appl. **64** (1978), 695–700 (zbMATH 0360.35018).
* F. Faraci and C. Farkas, *A characterization related to Schrödinger equations on Riemannian
  manifolds*, Commun. Contemp. Math. **21** (2019), no. 8, 1850060, 24 pp., MR4020749.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes in Mathematics, vol. 5, American Mathematical Society, Providence, RI, 2000.
-/

public section

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module PaperLib Set TauCeti
  TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace RiemannianSobolev

section Predicates

section LocallyBounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A potential `V : M → ℝ` is locally bounded with respect to the Riemannian volume measure if it
is `riemannianVolume I M`-a.e. strongly measurable and essentially bounded on every compact set. -/
def HasLocallyBoundedPotential (V : M → ℝ) : Prop :=
  AEStronglyMeasurable V (riemannianVolume I M) ∧
    ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ᵐ x ∂(riemannianVolume I M).restrict K, |V x| ≤ C

@[simp]
theorem hasLocallyBoundedPotential_iff (V : M → ℝ) :
    HasLocallyBoundedPotential I M V ↔
      AEStronglyMeasurable V (riemannianVolume I M) ∧
        ∀ K : Set M, IsCompact K →
          ∃ C : ℝ, ∀ᵐ x ∂(riemannianVolume I M).restrict K, |V x| ≤ C := by
  rw [HasLocallyBoundedPotential]

variable {I M}

/-- Every continuous potential on a smooth Riemannian manifold is locally bounded. -/
theorem HasLocallyBoundedPotential.of_continuous {V : M → ℝ} (hV : Continuous V) :
    HasLocallyBoundedPotential I M V := by
  refine ⟨hV.measurable.aestronglyMeasurable, fun K hK ↦ ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  refine ⟨C + 1, ?_⟩
  let U : Set M := {y : M | |V y| < C + 1}
  have hU_open : IsOpen U := isOpen_lt hV.abs continuous_const
  have hKU : K ⊆ U := fun x hx ↦ by
    have hx' : |V x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hx
    exact lt_of_le_of_lt hx' (lt_add_one C)
  have hle : (riemannianVolume I M).restrict K ≤ (riemannianVolume I M).restrict U :=
    Measure.restrict_mono hKU le_rfl
  exact ((ae_restrict_mem hU_open.measurableSet).filter_mono (ae_mono hle)).mono
    fun _ hx ↦ hx.le

/-- A locally bounded potential bounded below almost everywhere by a positive constant is
admissible. -/
theorem HasLocallyBoundedPotential.isAdmissiblePotential {V : M → ℝ}
    (hV : HasLocallyBoundedPotential I M V)
    (hpos : ∃ v₀ > 0, ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x) :
    IsAdmissiblePotential I M V :=
  IsAdmissiblePotential.of_locallyBounded hV.1 hV.2 hpos

end LocallyBounded

section UniformBallVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [PseudoMetricSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Uniform positive lower bound on the Riemannian volume of unit metric balls in `M`. -/
def HasUniformUnitBallVolume : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : M, ENNReal.ofReal c₀ ≤ riemannianVolume I M (Metric.ball x 1)

@[simp]
theorem hasUniformUnitBallVolume_iff :
    HasUniformUnitBallVolume I M ↔
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : M, ENNReal.ofReal c₀ ≤ riemannianVolume I M (Metric.ball x 1) := by
  rw [HasUniformUnitBallVolume]

end UniformBallVolume

section AsymptoticallyNonnegRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Asymptotically nonnegative Ricci curvature with respect to a basepoint `σ₀ : M`: there exists
a nonnegative bounded `C¹` function `κ` on `[0, ∞)` with `t ↦ t * κ t` integrable on `[0, ∞)`
such that `Ric_x(v, v) ≥ -(n - 1) κ(d(σ₀, x)) ‖v‖²` for every `x : M` and `v ∈ T_x M`. -/
def HasAsymptoticallyNonnegRicci (σ₀ : M) : Prop :=
  let _ := ‹I.Boundaryless›
  let _ := ‹IsRiemannianManifold I M›
  ∃ κ : ℝ → ℝ, ContDiffOn ℝ 1 κ (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ κ t) ∧
    (∃ K ≥ 0, ∀ t ≥ 0, κ t ≤ K) ∧ IntegrableOn (fun t ↦ t * κ t) (Set.Ici 0) volume ∧
    ∀ (x : M) (v : TangentSpace I x),
      ((1 : ℝ) - (Module.finrank ℝ E : ℝ)) * κ (dist σ₀ x) * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v

@[simp]
theorem hasAsymptoticallyNonnegRicci_iff (σ₀ : M) :
    HasAsymptoticallyNonnegRicci I M σ₀ ↔
      ∃ κ : ℝ → ℝ, ContDiffOn ℝ 1 κ (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ κ t) ∧
        (∃ K ≥ 0, ∀ t ≥ 0, κ t ≤ K) ∧ IntegrableOn (fun t ↦ t * κ t) (Set.Ici 0) volume ∧
        ∀ (x : M) (v : TangentSpace I x),
          ((1 : ℝ) - (Module.finrank ℝ E : ℝ)) * κ (dist σ₀ x) * ‖v‖ ^ 2 ≤
            (leviCivitaConnection I M).ricciTensor x v v := by
  rw [HasAsymptoticallyNonnegRicci]

variable {I M}

/-- An asymptotically nonnegative Ricci lower bound yields a uniform global lower bound
`Ric ≥ -K g` whenever `dim M ≥ 1`. -/
theorem HasAsymptoticallyNonnegRicci.exists_ricci_lower_bound {σ₀ : M}
    (h : HasAsymptoticallyNonnegRicci I M σ₀) (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ K ≥ 0, ∀ (x : M) (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v := by
  rw [hasAsymptoticallyNonnegRicci_iff] at h
  obtain ⟨κ, _, _, ⟨K₀, hK₀, hκ_le⟩, _, hRic⟩ := h
  have h1d : (1 : ℝ) ≤ Module.finrank ℝ E := Nat.one_le_cast.2 hdim
  refine ⟨(Module.finrank ℝ E - 1 : ℝ) * K₀, mul_nonneg (sub_nonneg.2 h1d) hK₀, fun x v ↦ ?_⟩
  have hmul : ((1 : ℝ) - Module.finrank ℝ E) * K₀ ≤
      ((1 : ℝ) - Module.finrank ℝ E) * κ (dist σ₀ x) :=
    mul_le_mul_of_nonpos_left (hκ_le _ dist_nonneg) (sub_nonpos.2 h1d)
  have hsq : -((Module.finrank ℝ E - 1 : ℝ) * K₀) * ‖v‖ ^ 2 ≤
      ((1 : ℝ) - Module.finrank ℝ E) * κ (dist σ₀ x) * ‖v‖ ^ 2 := by
    rw [show -((Module.finrank ℝ E - 1 : ℝ) * K₀) = ((1 : ℝ) - Module.finrank ℝ E) * K₀ by ring]
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  exact hsq.trans (hRic x v)

end AsymptoticallyNonnegRicci

section CoerciveAndBenciFortunato

/-- A potential `V : M → ℝ` is coercive if `V x → +∞` as `dist σ₀ x → +∞`. -/
def IsCoercivePotential {M : Type*} [PseudoMetricSpace M] (σ₀ : M) (V : M → ℝ) : Prop :=
  Tendsto V (Filter.comap (dist σ₀) atTop) atTop

@[simp]
theorem isCoercivePotential_iff {M : Type*} [PseudoMetricSpace M] (σ₀ : M) (V : M → ℝ) :
    IsCoercivePotential σ₀ V ↔ Tendsto V (Filter.comap (dist σ₀) atTop) atTop := by
  rw [IsCoercivePotential]

/-- The Benci–Fortunato integral decay condition on `ℝ^d`: `∫_{B_1(x)} V(y)⁻¹ dy → 0` as
`‖x‖ → ∞`. -/
def HasBenciFortunatoPotential (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y in Metric.ball x 1, (V y)⁻¹)
    (Filter.comap norm atTop) (𝓝 0)

@[simp]
theorem hasBenciFortunatoPotential_iff (d : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBenciFortunatoPotential d V ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y in Metric.ball x 1, (V y)⁻¹)
        (Filter.comap norm atTop) (𝓝 0) := by
  rw [HasBenciFortunatoPotential]

end CoerciveAndBenciFortunato

end Predicates

section CompactnessTheorems

open PaperLib.RiemannianSobolev

/-- **Faraci–Farkas / Hebey compact weighted Sobolev embedding on complete manifolds** (general
admissible potential version without connectedness or continuity assumptions).
Let `(M, g)` be a complete, boundaryless, smooth, Lindelöf Riemannian manifold of dimension
`n ≥ 3` with asymptotically nonnegative Ricci curvature (`HasAsymptoticallyNonnegRicci`) and
uniformly positive unit-ball volume (`HasUniformUnitBallVolume`). If `V : M → ℝ` is admissible
(`IsAdmissiblePotential`) and coercive (`IsCoercivePotential`), then the weighted Sobolev space
`H¹_V(M)` embeds continuously into `L^q(M, dV)` for all `q ∈ [2, 2*]` and compactly for all
`q ∈ [2, 2*)`. -/
theorem faraciFarkas_compactWeightedSobolevEmbedding_of_isAdmissible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hdim : 3 ≤ Module.finrank ℝ E) {σ₀ : M}
    (hRic : HasAsymptoticallyNonnegRicci I M σ₀)
    (hvol : HasUniformUnitBallVolume I M)
    {V : M → ℝ} [IsAdmissiblePotential I M V]
    (hcoerc : IsCoercivePotential σ₀ V) :
    HasCompactWeightedSobolevEmbedding I M (Module.finrank ℝ E) V := by
  have _ : ProperSpace M := properSpace_of_completeSpace I
  have _ : Fact (1 ≤ ENNReal.ofReal (sobolevCriticalExp (Module.finrank ℝ E))) :=
    fact_one_le_ofReal_of_two_le (two_lt_sobolevCriticalExp (by omega)).le
  obtain ⟨c₀, hc₀, hvol'⟩ := (hasUniformUnitBallVolume_iff I M).mp hvol
  obtain ⟨T_crit, hT_crit⟩ := exists_clm_weightedSobolevH1_sobolevCritical (V := V) hdim
    (hRic.exists_ricci_lower_bound (by omega)) hc₀ hvol'
  exact hasCompactWeightedSobolevEmbedding_of_critical_and_compactL2 (by omega) T_crit hT_crit
    (isCompactOperator_toL2_of_coercive (I := I) (M := M) (V := V)
      ((isCoercivePotential_iff σ₀ V).mp hcoerc))

/-- **Faraci–Farkas / Hebey compact weighted Sobolev embedding on complete manifolds.**
Let `(M, g)` be a complete, connected, boundaryless, smooth, Lindelöf Riemannian manifold of
dimension `n ≥ 3` with asymptotically nonnegative Ricci curvature (`HasAsymptoticallyNonnegRicci`)
and uniformly positive unit-ball volume (`HasUniformUnitBallVolume`). If `V : M → ℝ` is continuous,
admissible (`IsAdmissiblePotential`), and coercive (`IsCoercivePotential`), then the weighted
Sobolev space `H¹_V(M)` embeds continuously into `L^q(M, dV)` for all `q ∈ [2, 2*]` and compactly
for all `q ∈ [2, 2*)`.

Citations:
* F. Faraci and C. Farkas, *A characterization related to Schrödinger equations on Riemannian
  manifolds*, Commun. Contemp. Math. **21** (2019), no. 8, 1850060, 24 pp., MR4020749.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes in Mathematics, vol. 5, American Mathematical Society, Providence, RI, 2000. -/
@[nolint unusedArguments]
theorem faraciFarkas_compactWeightedSobolevEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ConnectedSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hdim : 3 ≤ Module.finrank ℝ E) {σ₀ : M}
    (hRic : HasAsymptoticallyNonnegRicci I M σ₀)
    (hvol : HasUniformUnitBallVolume I M)
    {V : M → ℝ} (hV : Continuous V) [IsAdmissiblePotential I M V]
    (hcoerc : IsCoercivePotential σ₀ V) :
    HasCompactWeightedSobolevEmbedding I M (Module.finrank ℝ E) V := by
  have hpos := ‹IsAdmissiblePotential I M V›.exists_lower_bound
  let _ : IsAdmissiblePotential I M V :=
    (HasLocallyBoundedPotential.of_continuous hV).isAdmissiblePotential hpos
  exact faraciFarkas_compactWeightedSobolevEmbedding_of_isAdmissible hdim hRic hvol hcoerc

/-- **Benci–Fortunato compact weighted Sobolev embedding on `ℝ^d`** (general admissible potential
version without local boundedness assumption).
In dimension `d ≥ 3`, if `V : ℝ^d → ℝ` is admissible (`IsAdmissiblePotential`) and satisfies the
Benci–Fortunato integral decay condition `∫_{B_1(x)} V(y)⁻¹ dy → 0` as `‖x‖ → ∞`, then
`H¹_V(ℝ^d)` embeds continuously into `L^q(ℝ^d)` for all `q ∈ [2, 2*]` and compactly for all
`q ∈ [2, 2*)`. -/
theorem benciFortunato_compactWeightedSobolevEmbedding_of_isAdmissible
    {d : ℕ} (hd : 3 ≤ d)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    [IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    (hBF : HasBenciFortunatoPotential d V) :
    HasCompactWeightedSobolevEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) d V := by
  have _ : Fact (1 ≤ ENNReal.ofReal (sobolevCriticalExp d)) :=
    fact_one_le_ofReal_of_two_le (two_lt_sobolevCriticalExp (by omega)).le
  obtain ⟨T_crit, hT_crit⟩ := euclidean_weightedSobolevH1_embedCritical hd V
  exact hasCompactWeightedSobolevEmbedding_of_critical_and_compactL2 (by omega) T_crit hT_crit
    (isCompactOperator_toL2_benciFortunato hd ((hasBenciFortunatoPotential_iff d V).mp hBF))

/-- **Benci–Fortunato compact weighted Sobolev embedding on `ℝ^d`.**
In dimension `d ≥ 3`, if `V : ℝ^d → ℝ` is locally bounded (`HasLocallyBoundedPotential`),
admissible (`IsAdmissiblePotential`), and satisfies the Benci–Fortunato integral decay condition
`∫_{B_1(x)} V(y)⁻¹ dy → 0` as `‖x‖ → ∞`, then `H¹_V(ℝ^d)` embeds continuously into
`L^q(ℝ^d)` for all `q ∈ [2, 2*]` and compactly for all `q ∈ [2, 2*)`.

Citation:
* V. Benci and D. Fortunato, *Discreteness conditions of the spectrum of Schrödinger operators*,
  J. Math. Anal. Appl. **64** (1978), 695–700 (zbMATH 0360.35018). -/
theorem benciFortunato_compactWeightedSobolevEmbedding
    {d : ℕ} (hd : 3 ≤ d)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_loc : HasLocallyBoundedPotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) V)
    [IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    (hBF : HasBenciFortunatoPotential d V) :
    HasCompactWeightedSobolevEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) d V := by
  have hpos := ‹IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) V›.exists_lower_bound
  let _ : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V :=
    hV_loc.isAdmissiblePotential hpos
  exact benciFortunato_compactWeightedSobolevEmbedding_of_isAdmissible hd hBF

end CompactnessTheorems

section EuclideanWitnesses

private theorem riemannianVolume_innerProductSpace_eq_volume
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)] :
    riemannianVolume 𝓘(ℝ, F) F = (volume : Measure F) := by
  symm
  refine eq_riemannianVolume_iff.2 fun α ↦ ?_
  have hsource : (chartAt F α).source = Set.univ := rfl
  rw [hsource, Measure.restrict_univ]
  have hmap := map_addHaar_eq_chartVolumeDensity_inv_smul_volume (I := 𝓘(ℝ, F)) (M := F) α
    (ContinuousLinearEquiv.refl ℝ F) (fun v w ↦ by
      simp only [ContinuousLinearEquiv.coe_refl', id_eq, TangentBundle.symmL_model_space]
      rfl)
  ext s hs
  have hm_eq : ‹MeasurableSpace F› = extChartAtMeasurableSpaceE (E := F) :=
    BorelSpace.measurable_eq.trans extChartAtBorelSpaceE.measurable_eq.symm
  have hmeas : @Measurable F F extChartAtMeasurableSpaceE _ (ContinuousLinearEquiv.refl ℝ F) := by
    change @Measurable F F extChartAtMeasurableSpaceE _ id
    rw [hm_eq]
    exact measurable_id
  have hmap_s := congrArg (fun ν : Measure F ↦ ν s) hmap
  rw [Measure.map_apply hmeas hs, ContinuousLinearEquiv.coe_refl', preimage_id] at hmap_s
  rw [chartRiemannianVolume_apply α hs]
  have himage : extChartAt 𝓘(ℝ, F) α '' (s ∩ (extChartAt 𝓘(ℝ, F) α).source) = s := by simp
  rw [himage]
  have hgram : ∀ x : F, Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) α x =
      Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) α α := fun x ↦ by
    ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      TangentBundle.symmL_model_space]
    rfl
  have hconst : ∀ y ∈ s,
      ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α ((extChartAt 𝓘(ℝ, F) α).symm y)) =
        ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α α) := fun y _ ↦ by
    rw [chartVolumeDensity_def, chartVolumeDensity_def, hgram]
  have hs' : @MeasurableSet F extChartAtMeasurableSpaceE s := hm_eq ▸ hs
  rw [setLIntegral_congr_fun hs' hconst, setLIntegral_const, hmap_s, smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  have hpos : 0 < chartVolumeDensity (I := 𝓘(ℝ, F)) α α :=
    chartVolumeDensity_pos α (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) α)
  rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (inv_nonneg.2 hpos.le), ← ENNReal.ofReal_mul hpos.le,
    mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

private theorem measure_ball_eq_zero_center {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (x : F) (r : ℝ) :
    (volume : Measure F) (Metric.ball x r) = (volume : Measure F) (Metric.ball (0 : F) r) := by
  have hpre : (fun y : F ↦ y + x) ⁻¹' Metric.ball x r = Metric.ball (0 : F) r := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  rw [← hpre, measure_preimage_add_right]

private theorem hasUniformUnitBallVolume_euclidean (d : ℕ)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)] :
    HasUniformUnitBallVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := by
  rw [hasUniformUnitBallVolume_iff]
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hlt : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) < ⊤ :=
    measure_ball_lt_top
  refine ⟨((volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1)).toReal,
    ENNReal.toReal_pos hpos.ne' hlt.ne, fun x ↦ ?_⟩
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball x 1) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) :=
    measure_ball_eq_zero_center x 1
  rw [riemannianVolume_innerProductSpace_eq_volume, hball, ENNReal.ofReal_toReal hlt.ne]

private theorem hasBenciFortunatoPotential_harmonic_three :
    HasBenciFortunatoPotential 3 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2 + 1) := by
  rw [hasBenciFortunatoPotential_iff]
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let c₀ : ℝ := ((volume : Measure E₃) (Metric.ball 0 1)).toReal
  have hlim : Tendsto (fun x : E₃ ↦ c₀ * ((‖x‖ - 1) ^ 2 + 1)⁻¹)
      (Filter.comap norm atTop) (𝓝 0) := by
    have hnorm : Tendsto (norm : E₃ → ℝ) (Filter.comap norm atTop) atTop := tendsto_comap
    have hsub : Tendsto (fun x : E₃ ↦ ‖x‖ - 1) (Filter.comap norm atTop) atTop := by
      simp_rw [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right (Filter.comap norm atTop) (-1) hnorm
    have hden : Tendsto (fun x : E₃ ↦ (‖x‖ - 1) ^ 2 + 1) (Filter.comap norm atTop) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp hsub).atTop_add tendsto_const_nhds
    have hmul : Tendsto (fun x : E₃ ↦ c₀ * ((‖x‖ - 1) ^ 2 + 1)⁻¹)
        (Filter.comap norm atTop) (𝓝 (c₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
    rwa [mul_zero] at hmul
  have hev : ∀ᶠ x : E₃ in Filter.comap norm atTop,
      0 ≤ ∫ y in Metric.ball x 1, (‖y‖ ^ 2 + 1)⁻¹ ∧
        ∫ y in Metric.ball x 1, (‖y‖ ^ 2 + 1)⁻¹ ≤ c₀ * ((‖x‖ - 1) ^ 2 + 1)⁻¹ := by
    refine (tendsto_comap.eventually (Filter.eventually_ge_atTop (2 : ℝ))).mono fun x hx ↦ ?_
    refine ⟨setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ by positivity, ?_⟩
    have hle : ∀ y ∈ Metric.ball x 1, (‖y‖ ^ 2 + 1)⁻¹ ≤ ((‖x‖ - 1) ^ 2 + 1)⁻¹ := fun y hy ↦ by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
      have hny : ‖x‖ - 1 ≤ ‖y‖ := by linarith [norm_sub_norm_le x y]
      have hx1 : 0 ≤ ‖x‖ - 1 := by linarith
      have hden_le : (‖x‖ - 1) ^ 2 + 1 ≤ ‖y‖ ^ 2 + 1 := by nlinarith
      exact inv_anti₀ (by positivity) hden_le
    calc ∫ y in Metric.ball x 1, (‖y‖ ^ 2 + 1)⁻¹
        ≤ ∫ _ in Metric.ball x 1, ((‖x‖ - 1) ^ 2 + 1)⁻¹ := by
          refine setIntegral_mono_on ?_ ?_ Metric.isOpen_ball.measurableSet hle
          · have hcont : Continuous (fun y : E₃ ↦ (‖y‖ ^ 2 + 1)⁻¹) :=
              ((continuous_norm.pow 2).add continuous_const).inv₀
                fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
            exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall x 1) |>.mono_set
              Metric.ball_subset_closedBall
          · exact integrableOn_const (hs := measure_ball_lt_top.ne)
      _ = c₀ * ((‖x‖ - 1) ^ 2 + 1)⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, measure_ball_eq_zero_center]
  exact squeeze_zero' (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2) hlim

/-- **Harmonic potential base-case witness (`ℝ³`)** under standard Lean axioms: the harmonic
potential `V(x) = ‖x‖² + 1` on `EuclideanSpace ℝ (Fin 3)` satisfies all hypotheses of both
`faraciFarkas_compactWeightedSobolevEmbedding` and
`benciFortunato_compactWeightedSobolevEmbedding`. -/
theorem harmonicPotential_satisfies_faraciFarkas_and_benciFortunato :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E₃)) (n := ∞)
    let V : E₃ → ℝ := fun x ↦ ‖x‖ ^ 2 + 1
    Continuous V ∧
      IsAdmissiblePotential 𝓘(ℝ, E₃) E₃ V ∧
      HasLocallyBoundedPotential 𝓘(ℝ, E₃) E₃ V ∧
      IsCoercivePotential (0 : E₃) V ∧
      HasBenciFortunatoPotential 3 V ∧
      HasAsymptoticallyNonnegRicci 𝓘(ℝ, E₃) E₃ (0 : E₃) ∧
      HasUniformUnitBallVolume 𝓘(ℝ, E₃) E₃ := by
  intro E₃ _ V
  have hcont : Continuous V := (continuous_norm.pow 2).add continuous_const
  refine ⟨hcont,
    IsAdmissiblePotential.of_continuous hcont
      ⟨1, zero_lt_one, fun x ↦ le_add_of_nonneg_left (sq_nonneg _)⟩,
    HasLocallyBoundedPotential.of_continuous hcont, ?_, hasBenciFortunatoPotential_harmonic_three,
    ?_, hasUniformUnitBallVolume_euclidean 3⟩
  · rw [isCoercivePotential_iff]
    change Tendsto (fun x : E₃ ↦ ‖x‖ ^ 2 + 1) (Filter.comap (dist 0) atTop) atTop
    simp_rw [← dist_zero_left]
    exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_comap).atTop_add tendsto_const_nhds
  · rw [hasAsymptoticallyNonnegRicci_iff]
    refine ⟨0, contDiffOn_const, fun _ _ ↦ le_rfl, ⟨0, le_rfl, fun _ _ ↦ le_rfl⟩, ?_,
      fun x v ↦ ?_⟩
    · simpa only [Pi.zero_apply, mul_zero] using integrableOn_zero
    · rw [Pi.zero_apply, mul_zero, zero_mul, ricciTensor_leviCivitaConnection_model_space x]
      rfl

private theorem gradient_comp_sub_right_euclid {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (c x : F) :
    gradient (fun y ↦ f (y - c)) x = gradient f (x - c) := by
  apply (InnerProductSpace.toDual ℝ F).injective
  rw [toDual_gradient, toDual_gradient]
  simp_rw [sub_eq_add_neg]
  rw [fderiv_comp_add_right (-c)]

/-- **Sharpness counterexample (`V ≡ 1` on `ℝ³`)** under standard Lean axioms: for the constant
potential `V(x) = 1` on `EuclideanSpace ℝ (Fin 3)` (which satisfies every geometric and local
regularity hypothesis of both theorems, failing only coercivity / Benci–Fortunato decay),
`H¹_1(ℝ³)` does **not** embed compactly into `L²(ℝ³)`. -/
theorem not_hasCompactWeightedSobolevEmbedding_const_euclidean_three :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E₃)) (n := ∞)
    let _ : IsAdmissiblePotential 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)) :=
      IsAdmissiblePotential.of_continuous continuous_const ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
    ¬ HasCompactWeightedSobolevEmbedding 𝓘(ℝ, E₃) E₃ 3 (fun _ ↦ (1 : ℝ)) := by
  intro E₃ _ _ hEmb
  let V : E₃ → ℝ := fun _ ↦ 1
  have hvol_eq : riemannianVolume 𝓘(ℝ, E₃) E₃ = (volume : Measure E₃) :=
    riemannianVolume_innerProductSpace_eq_volume
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E₃ zero_le_one
  let φ₀ : ContDiffBump (0 : E₃) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let c : ℕ → E₃ := fun n ↦ ((2 : ℝ) * n) • e₀
  let φ : ℕ → E₃ → ℝ := fun n x ↦ φ₀ (x - c n)
  have hφ_cd (n : ℕ) : ContMDiff 𝓘(ℝ, E₃) 𝓘(ℝ) ∞ (φ n) :=
    contMDiff_iff_contDiff.2 (φ₀.contDiff.comp (contDiff_id.sub contDiff_const))
  have hφ_supp_sub (n : ℕ) : Function.support (φ n) ⊆ Metric.ball (c n) (1 / 2) := fun x hx ↦ by
    have hx' : x - c n ∈ Function.support φ₀ := hx
    rw [φ₀.support_eq, Metric.mem_ball, dist_zero_right] at hx'
    simpa only [Metric.mem_ball, dist_eq_norm] using hx'
  have hφ_hc (n : ℕ) : HasCompactSupport (φ n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c n) (1 / 2))
      ((hφ_supp_sub n).trans Metric.ball_subset_closedBall)
  let u : ℕ → SmoothCompactFun 𝓘(ℝ, E₃) E₃ := fun n ↦
    SmoothCompactFun.mk ⟨φ n, hφ_cd n⟩ (hφ_hc n)
  have hu_eq (k : ℕ) : (u k : E₃ → ℝ) = φ k := SmoothCompactFun.coe_mk ⟨φ k, hφ_cd k⟩ (hφ_hc k)
  let w : ℕ → WeightedSobolevH1 𝓘(ℝ, E₃) E₃ V := fun n ↦ ofSmoothCompact (u n)
  have hw_norm_sq (n : ℕ) : ‖w n‖ ^ 2 = ‖w 0‖ ^ 2 := by
    rw [norm_ofSmoothCompact_sq (u n), norm_ofSmoothCompact_sq (u 0), hvol_eq]
    have h1 (k : ℕ) : ∫ x, ‖mgradient 𝓘(ℝ, E₃) (u k : E₃ → ℝ) x‖ ^ 2 ∂(volume : Measure E₃) =
        ∫ x, ‖gradient φ₀ x‖ ^ 2 ∂(volume : Measure E₃) := by
      have heq : (fun x ↦ ‖mgradient 𝓘(ℝ, E₃) (u k : E₃ → ℝ) x‖ ^ 2) =
          fun x ↦ ‖gradient φ₀ (x - c k)‖ ^ 2 := by
        ext x
        rw [norm_mgradient_eq_norm_gradient_of_eq rfl, hu_eq k]
        change ‖gradient (fun y ↦ φ₀ (y - c k)) x‖ ^ 2 = _
        rw [gradient_comp_sub_right_euclid]
      rw [heq]
      exact integral_sub_right_eq_self (fun x ↦ ‖gradient φ₀ x‖ ^ 2) (c k)
    have h2 (k : ℕ) : ∫ x, V x * (u k x) ^ 2 ∂(volume : Measure E₃) =
        ∫ x, (φ₀ x) ^ 2 ∂(volume : Measure E₃) := by
      have heq : (fun x ↦ V x * (u k x) ^ 2) = fun x ↦ (φ₀ (x - c k)) ^ 2 := by
        ext x; simp [V, hu_eq k, φ]
      rw [heq]
      exact integral_sub_right_eq_self (fun x ↦ (φ₀ x) ^ 2) (c k)
    rw [h1 n, h2 n, h1 0, h2 0]
  have hw_bdd (n : ℕ) : w n ∈ Metric.closedBall (0 : WeightedSobolevH1 𝓘(ℝ, E₃) E₃ V) ‖w 0‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hw_norm_sq n).le
  have hq : (2 : ℝ) ∈ Set.Icc 2 (sobolevCriticalExp 3) :=
    ⟨le_rfl, (two_lt_sobolevCriticalExp (by norm_num)).le⟩
  have hsub : (2 : ℝ) < sobolevCriticalExp 3 := two_lt_sobolevCriticalExp (by norm_num)
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal_of_two_le le_rfl
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    (hEmb.isCompactOperator_embedLq 2 hq hsub).image_closedBall_subset_compact ‖w 0‖
  let a : ℕ → Lp ℝ (ENNReal.ofReal 2) (riemannianVolume 𝓘(ℝ, E₃) E₃) :=
    fun n ↦ hEmb.embedLq 2 hq (w n)
  obtain ⟨lim, _, ψ, hψ_mono, hψ_lim⟩ :=
    hK_comp.tendsto_subseq fun n ↦ hK_sub (Set.mem_image_of_mem _ (hw_bdd n))
  have hcauchy : Tendsto (fun k ↦ dist (a (ψ k)) (a (ψ (k + 1)))) atTop (𝓝 0) := by
    have hlim' : Tendsto (fun k ↦ dist (a (ψ k)) (a (ψ (k + 1)))) atTop (𝓝 (dist lim lim)) :=
      hψ_lim.dist (hψ_lim.comp (tendsto_add_atTop_nat 1))
    rwa [dist_self] at hlim'
  have hpos_int : 0 < ∫ x, (φ₀ x) ^ 2 ∂(volume : Measure E₃) := by
    have hint_φ0 : Integrable (fun x ↦ (φ₀ x) ^ 2) (volume : Measure E₃) :=
      (φ₀.continuous.pow 2).integrable_of_hasCompactSupport
        (φ₀.hasCompactSupport.comp_left (zero_pow two_ne_zero))
    have hball_pos : 0 < (volume : Measure E₃).real (Metric.ball (0 : E₃) (1 / 4)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
        measure_ball_lt_top.ne
    have hset : (volume : Measure E₃).real (Metric.ball (0 : E₃) (1 / 4)) ≤
        ∫ x in Metric.ball (0 : E₃) (1 / 4), (φ₀ x) ^ 2 ∂(volume : Measure E₃) := by
      calc (volume : Measure E₃).real (Metric.ball (0 : E₃) (1 / 4))
          = ∫ _ in Metric.ball (0 : E₃) (1 / 4), (1 : ℝ) ∂(volume : Measure E₃) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ x in Metric.ball (0 : E₃) (1 / 4), (φ₀ x) ^ 2 ∂(volume : Measure E₃) := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              hint_φ0.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
            rw [φ₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_pow]
    exact hball_pos.trans_le (hset.trans (setIntegral_le_integral hint_φ0
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)))
  let δ : ℝ := Real.sqrt (2 * ∫ x, (φ₀ x) ^ 2 ∂(volume : Measure E₃))
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (mul_pos two_pos hpos_int)
  have hsep (m n : ℕ) (hmn : m ≠ n) : δ ≤ dist (a m) (a n) := by
    rw [dist_eq_norm]
    have hae : (⇑(a m - a n) : E₃ → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, E₃) E₃]
        ⇑(toL2 (w m - w n)) := by
      filter_upwards [Lp.coeFn_sub (a m) (a n), hEmb.embedLq_ae_eq_toL2 2 hq (w m),
        hEmb.embedLq_ae_eq_toL2 2 hq (w n), Lp.coeFn_sub (toL2 (w m)) (toL2 (w n))]
        with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, map_sub, h4, Pi.sub_apply]
    have hnorm_eq : ‖a m - a n‖ = ‖toL2 (w m - w n)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      have h2eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
      calc eLpNorm (⇑(a m - a n)) (ENNReal.ofReal 2) (riemannianVolume 𝓘(ℝ, E₃) E₃)
          = eLpNorm (⇑(toL2 (w m - w n))) (ENNReal.ofReal 2) (riemannianVolume 𝓘(ℝ, E₃) E₃) :=
            eLpNorm_congr_ae hae
        _ = eLpNorm (⇑(toL2 (w m - w n))) 2 (riemannianVolume 𝓘(ℝ, E₃) E₃) := by rw [h2eq]
    rw [hnorm_eq]
    have hsq_eq : ‖toL2 (w m - w n)‖ ^ 2 = 2 * ∫ x, (φ₀ x) ^ 2 ∂(volume : Measure E₃) := by
      rw [← real_inner_self_eq_norm_sq, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_toL2_ofSmoothCompact, inner_toL2_ofSmoothCompact, inner_toL2_ofSmoothCompact,
        inner_toL2_ofSmoothCompact, hvol_eq]
      have hdisj : ∀ x : E₃, u m x * u n x = 0 := fun x ↦ by
        by_contra hnz
        rw [hu_eq m, hu_eq n] at hnz
        have hxm : x ∈ Metric.ball (c m) (1 / 2) := hφ_supp_sub m (left_ne_zero_of_mul hnz)
        have hxn : x ∈ Metric.ball (c n) (1 / 2) := hφ_supp_sub n (right_ne_zero_of_mul hnz)
        have hdist_lt : dist (c m) (c n) < 1 := by
          have := dist_triangle (c m) x (c n)
          rw [Metric.mem_ball, dist_comm] at hxm
          rw [Metric.mem_ball] at hxn
          linarith
        have hdist_ge : 2 ≤ dist (c m) (c n) := by
          rw [dist_eq_norm]
          change 2 ≤ ‖((2 : ℝ) * m) • e₀ - ((2 : ℝ) * n) • e₀‖
          rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs,
            show (2 : ℝ) * m - 2 * n = 2 * ((m : ℝ) - n) by ring, abs_mul,
            abs_of_pos two_pos]
          have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
            rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
            · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          linarith
        linarith
      have hcross : ∫ x, u m x * u n x ∂(volume : Measure E₃) = 0 := by
        simp_rw [hdisj, integral_zero]
      have hcross' : ∫ x, u n x * u m x ∂(volume : Measure E₃) = 0 := by
        simp_rw [mul_comm (u n _), hdisj, integral_zero]
      have hself (k : ℕ) : ∫ x, u k x * u k x ∂(volume : Measure E₃) =
          ∫ x, (φ₀ x) ^ 2 ∂(volume : Measure E₃) := by
        have heq : (fun x ↦ u k x * u k x) = fun x ↦ (φ₀ (x - c k)) ^ 2 := by
          ext x; simp [hu_eq k, φ, sq]
        rw [heq]
        exact integral_sub_right_eq_self (fun x ↦ (φ₀ x) ^ 2) (c k)
      rw [hself m, hself n, hcross, hcross']
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq_eq]
  have hlt_ev := (hcauchy.eventually (eventually_lt_nhds hδ_pos)).exists
  obtain ⟨k, hk⟩ := hlt_ev
  exact absurd (hsep (ψ k) (ψ (k + 1)) (hψ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self k))))
    (not_le.2 hk)

end EuclideanWitnesses

end RiemannianSobolev

end
