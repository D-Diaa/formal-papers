/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.GradientFlow.EVI.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.EulerLagrange
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Resolvent

/-!
# Wasserstein Optimal Transport, Benamou–Brenier Dynamics, JKO Schemes, and EVI Gradient Flows

This module develops reusable optimal-transport and metric-measure gradient-flow constructions on
`TauCeti.WassersteinSpace`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on `TauCeti`'s Kantorovich duality, Brenier–McCann, Benamou–Brenier,
Moreau–Yosida, and `EVI_λ` foundations:

1. **Isometric Dirac embedding and Riemannian free energy on `p`-Wasserstein spaces**:
   canonical isometric embedding `PaperLib.MeasureTheory.diracWassersteinPoint p`
   (`X → TauCeti.WassersteinSpace p X` for `1 ≤ p`), Riemannian relative free energy
   `PaperLib.MeasureTheory.riemannianFreeEnergy I V` combining Boltzmann entropy with respect to
   `TauCeti.riemannianVolume I M` and potential energy `∫ V dμ` on `C¹` Riemannian manifolds
   `(M, g)`, and unconditional `W_p` lower semicontinuity and lower finiteness (`≠ ⊥`) on compact
   Riemannian manifolds.
2. **Atomic non-existence sharpness in Brenier's theorem**: explicit symmetric two-point target law
   `PaperLib.MeasureTheory.diracSplitTargetMeasure` (`½ δ_{-1} + ½ δ_1`) proving that no
   deterministic transport map pushes `δ_0` to `½ δ_{-1} + ½ δ_1` when `μ ≪ volume` is dropped.
3. **Benamou–Brenier kinetic `p`-action**: definition of
   `PaperLib.MeasureTheory.benamouBrenierAction` and zero-velocity action vanishing for `p > 0`.
4. **Jordan–Kinderlehrer–Otto (JKO) minimizing-movement schemes and global `EVI_1` Wasserstein
   gradient flows**: `PaperLib.MeasureTheory.IsJKOScheme` predicate, unconditional existence of
   infinite JKO trajectories for lower semicontinuous bounded-below potentials on proper Polish
   spaces, and the exact global `EVI_1` gradient-flow semigroup
   `PaperLib.MeasureTheory.wassersteinDriftFlow t μ₀ = (e^{-t} • id)_# μ₀` for the quadratic
   potential energy `∫ (‖x‖^2 / 2) dμ` on `WassersteinSpace 2 E`.

## Main definitions

* `PaperLib.MeasureTheory.diracWassersteinPoint`, `PaperLib.MeasureTheory.riemannianFreeEnergy`:
  canonical Dirac embedding into `TauCeti.WassersteinSpace p X` and Riemannian free energy on
  `WassersteinSpace p M`.
* `PaperLib.MeasureTheory.diracSplitTargetMeasure`: symmetric two-point target probability
  measure `½ δ_{-1} + ½ δ_1` on `ℝ`.
* `PaperLib.MeasureTheory.benamouBrenierAction`: Benamou–Brenier kinetic `p`-action for curves of
  finite measures and velocity fields.
* `PaperLib.MeasureTheory.IsJKOScheme`: Jordan–Kinderlehrer–Otto minimizing-movement scheme
  predicate on `TauCeti.WassersteinSpace p X`.
* `PaperLib.MeasureTheory.quadraticPotentialEnergy`,
  `PaperLib.MeasureTheory.wassersteinDriftFlow`: quadratic confining potential energy and linear
  contraction drift semigroup on `TauCeti.WassersteinSpace 2 E`.

## Main results

* `PaperLib.MeasureTheory.coe_diracWassersteinPoint`,
  `PaperLib.MeasureTheory.edist_diracWassersteinPoint`,
  `PaperLib.MeasureTheory.isometry_diracWassersteinPoint`,
  `PaperLib.MeasureTheory.dist_diracWassersteinPoint`,
  `PaperLib.MeasureTheory.lowerSemicontinuous_and_ne_bot_riemannianFreeEnergy`: isometric Dirac
  embedding and lower semicontinuity / lower finiteness of Riemannian free energy.
* `PaperLib.MeasureTheory.not_exists_pushforward_dirac_to_diracSplitTargetMeasure`: atomic
  non-existence sharpness of absolute continuity in Brenier's theorem.
* `PaperLib.MeasureTheory.benamouBrenierAction_zero_velocity`: vanishing of kinetic `p`-action
  for zero velocity fields.
* `PaperLib.MeasureTheory.IsJKOScheme.zero`, `PaperLib.MeasureTheory.IsJKOScheme.step`,
  `PaperLib.MeasureTheory.exists_isJKOScheme_potentialEnergy`: JKO scheme projections and
  unconditional existence of infinite JKO trajectories.
* `PaperLib.MeasureTheory.quadraticPotentialEnergy_eq_integral`,
  `PaperLib.MeasureTheory.lowerSemicontinuous_quadraticPotentialEnergy`,
  `PaperLib.MeasureTheory.coe_wassersteinDriftFlow`,
  `PaperLib.MeasureTheory.wassersteinDriftFlow_zero`,
  `PaperLib.MeasureTheory.wassersteinDriftFlow_add`,
  `PaperLib.MeasureTheory.continuous_wassersteinDriftFlow`,
  `PaperLib.MeasureTheory.isEVISolution_wassersteinDriftFlow`: finiteness, lower semicontinuity,
  semigroup laws, continuity, and global `EVI_1` Wasserstein gradient-flow theorem for
  `wassersteinDriftFlow`.

## References

* C. Villani, *Topics in Optimal Transportation* (2003), Graduate Studies in Mathematics 58,
  Chapters 1, 2, and 8, doi:10.1090/gsm/058, ISBN 978-0-8218-3312-4.
* C. Villani, *Optimal Transport: Old and New* (2009), Grundlehren der mathematischen Wissenschaften
  338, Chapters 5--7 and 23, doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs, and
  Modeling* (2015), Progress in Nonlinear Differential Equations and Their Applications 87, Chapters
  5, 7, and 8, doi:10.1007/978-3-319-20828-2, ISBN 978-3-319-20827-5.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser, 2008, Chapters 4 and 7–11.
* R. Jordan, D. Kinderlehrer, and F. Otto, *The variational formulation of the Fokker–Planck
  equation*, SIAM J. Math. Anal. 29 (1998), 1–17.
* J.-D. Benamou and Y. Brenier, *A computational fluid mechanics solution to the Monge–Kantorovich
  mass transfer problem*, Numer. Math. 84 (2000), 375–393.

## Tags

Wasserstein space, optimal transport, Benamou-Brenier, JKO scheme, EVI gradient flow
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Manifold Topology RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Isometric Dirac embedding and Riemannian free energy on `p`-Wasserstein spaces -/

section WassersteinAndFreeEnergy

/-- The Dirac point mass `δ_x` as an element of `TauCeti.WassersteinSpace p X`. -/
def diracWassersteinPoint {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p : ℝ≥0∞) (x : X) : TauCeti.WassersteinSpace p X :=
  TauCeti.WassersteinSpace.mk (diracProba x)
    (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using TauCeti.hasFiniteMoment_dirac p x)

/-- Underlying measure of `diracWassersteinPoint p x` is `Measure.dirac x`. -/
@[simp]
theorem coe_diracWassersteinPoint {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p : ℝ≥0∞) (x : X) :
    ((diracWassersteinPoint p x : ProbabilityMeasure X) : Measure X) = Measure.dirac x := by
  rw [diracWassersteinPoint, TauCeti.WassersteinSpace.coe_mk, diracProba,
    ProbabilityMeasure.coe_mk]

/-- Exact `edist` preservation of `diracWassersteinPoint p` (`1 ≤ p`) on any separable Polish-Borel
pseudo-metric space. -/
theorem edist_diracWassersteinPoint {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [MeasurableSingletonClass X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (x y : X) :
    edist (diracWassersteinPoint p x) (diracWassersteinPoint p y) = edist x y := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  rw [TauCeti.WassersteinSpace.edist_def, coe_diracWassersteinPoint, coe_diracWassersteinPoint,
    TauCeti.wassersteinEDist_dirac_dirac hp0]

/-- `diracWassersteinPoint p` is an isometric embedding `X → TauCeti.WassersteinSpace p X`. -/
theorem isometry_diracWassersteinPoint {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [MeasurableSingletonClass X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Isometry (diracWassersteinPoint p : X → TauCeti.WassersteinSpace p X) :=
  edist_diracWassersteinPoint

/-- Real Wasserstein distance between Dirac laws equals ground distance `dist x y`. -/
theorem dist_diracWassersteinPoint {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [MeasurableSingletonClass X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (x y : X) :
    dist (diracWassersteinPoint p x) (diracWassersteinPoint p y) = dist x y :=
  (isometry_diracWassersteinPoint (p := p)).dist_eq x y

/-- **Riemannian Relative Free Energy** `ℱ_V(μ) = Ent_{vol_g}(μ) + ∫_M V dμ` on
`TauCeti.WassersteinSpace p M` over a `C¹` manifold `M` equipped with a continuous Riemannian bundle
metric and its canonical Riemannian volume `TauCeti.riemannianVolume I M`. -/
@[expose] def riemannianFreeEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ≥0∞} (V : M → ℝ) (μ : TauCeti.WassersteinSpace p M) : EReal :=
  TauCeti.boltzmannEntropy (TauCeti.riemannianVolume I M) ((μ : ProbabilityMeasure M) : Measure M) +
    TauCeti.potentialEnergy V ((μ : ProbabilityMeasure M) : Measure M)

/-- **Lower Semicontinuity and Lower Finiteness of Riemannian Free Energy**: on any nonempty compact
Riemannian manifold `M` (carrying a compatible metric and `StandardBorelSpace` structure) and any
lower semicontinuous bounded-below potential `V : M → ℝ`, `riemannianFreeEnergy I V` is lower
semicontinuous and never takes the value `⊥` on `TauCeti.WassersteinSpace p M` (`1 ≤ p`). -/
theorem lowerSemicontinuous_and_ne_bot_riemannianFreeEnergy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [StandardBorelSpace M] [CompactSpace M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : M → ℝ} (hV : LowerSemicontinuous V)
    (hb : BddBelow (Set.range V)) :
    LowerSemicontinuous (riemannianFreeEnergy (p := p) I V) ∧
      ∀ μ : TauCeti.WassersteinSpace p M, riemannianFreeEnergy I V μ ≠ ⊥ := by
  have : IsLocallyFiniteMeasure (TauCeti.riemannianVolume I M) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hexp : Integrable (fun x : M ↦ Real.exp (-(0 * dist x x₀ ^ p.toReal)))
      (TauCeti.riemannianVolume I M) := by
    simp
  have hlsc_ent : LowerSemicontinuous (fun μ : TauCeti.WassersteinSpace p M ↦
      TauCeti.boltzmannEntropy (TauCeti.riemannianVolume I M)
        ((μ : ProbabilityMeasure M) : Measure M)) :=
    TauCeti.WassersteinSpace.lowerSemicontinuous_boltzmannEntropy hexp
  have hbot_ent : ∀ μ : TauCeti.WassersteinSpace p M,
      TauCeti.boltzmannEntropy (TauCeti.riemannianVolume I M)
        ((μ : ProbabilityMeasure M) : Measure M) ≠ ⊥ :=
    TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot hexp
  have hlsc_pot : LowerSemicontinuous (fun μ : TauCeti.WassersteinSpace p M ↦
      TauCeti.potentialEnergy V ((μ : ProbabilityMeasure M) : Measure M)) :=
    (TauCeti.lowerSemicontinuous_potentialEnergy hV hb).comp
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  obtain ⟨c, hc⟩ := hb
  have hbot_pot : ∀ μ : TauCeti.WassersteinSpace p M,
      TauCeti.potentialEnergy V ((μ : ProbabilityMeasure M) : Measure M) ≠ ⊥ := fun μ ↦
    TauCeti.potentialEnergy_ne_bot_of_le (integrable_const c)
      (Eventually.of_forall fun x ↦ hc (Set.mem_range_self x))
  refine ⟨LowerSemicontinuous.add' hlsc_ent hlsc_pot fun μ ↦
    EReal.continuousAt_add (Or.inr (hbot_pot μ)) (Or.inl (hbot_ent μ)), fun μ ↦ ?_⟩
  rw [riemannianFreeEnergy, ne_eq, EReal.add_eq_bot_iff, not_or]
  exact ⟨hbot_ent μ, hbot_pot μ⟩

end WassersteinAndFreeEnergy

/-! ### Sharpness of absolute continuity in Brenier's theorem -/

section KantorovichBrenierMcCann

/-- Symmetric two-point target law `½ δ_{-1} + ½ δ_1` on `ℝ`. -/
@[expose] def diracSplitTargetMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- **Sharpness of Source Absolute Continuity in Brenier's Theorem**: `Measure.dirac 0` and
`diracSplitTargetMeasure` are Borel probability measures on `ℝ`, yet no map `T : ℝ → ℝ` pushes
`Measure.dirac 0` forward to `diracSplitTargetMeasure`. -/
theorem not_exists_pushforward_dirac_to_diracSplitTargetMeasure :
    IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧
      IsProbabilityMeasure diracSplitTargetMeasure ∧
      ¬ ∃ T : ℝ → ℝ, (Measure.dirac (0 : ℝ)).map T = diracSplitTargetMeasure := by
  have hprob : IsProbabilityMeasure diracSplitTargetMeasure := by
    refine ⟨?_⟩
    rw [diracSplitTargetMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  refine ⟨Measure.dirac.isProbabilityMeasure, hprob, ?_⟩
  rintro ⟨T, hT⟩
  rw [Measure.map_dirac] at hT
  have hs1 : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton (1 : ℝ)
  have heval := congrArg (fun μ : Measure ℝ ↦ μ ({1} : Set ℝ)) hT
  have hrhs : diracSplitTargetMeasure ({1} : Set ℝ) = 1 / 2 := by
    rw [diracSplitTargetMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' (-1 : ℝ) hs1, Measure.dirac_apply' (1 : ℝ) hs1,
      Set.indicator_of_notMem (by norm_num : (-1 : ℝ) ∉ ({1} : Set ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (1 : ℝ)) 1,
      Pi.one_apply, smul_zero, zero_add, smul_eq_mul, mul_one]
  rw [hrhs, Measure.dirac_apply' (T 0) hs1] at heval
  by_cases hT0 : T 0 ∈ ({1} : Set ℝ)
  · rw [Set.indicator_of_mem hT0 1, Pi.one_apply] at heval
    have h2 := congrArg ENNReal.toReal heval
    norm_num at h2
  · rw [Set.indicator_of_notMem hT0] at heval
    have h2 := congrArg (· * 2) heval
    rw [zero_mul, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at h2
    exact zero_ne_one h2

end KantorovichBrenierMcCann

/-! ### Benamou–Brenier dynamical continuity-equation formulation -/

section BenamouBrenier

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Kinetic `p`-action `∫_a^b ∫_E ‖v_t(x)‖^p dν_t(x) dt` (`benamouBrenierAction`) of a curve of
finite measures `ν : ℝ → FiniteMeasure E` and velocity field `v : ℝ → E → E` on `(a, b)`. -/
@[expose] def benamouBrenierAction (p : ℝ) (a b : ℝ) (ν : ℝ → FiniteMeasure E)
    (v : ℝ → E → E) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo a b, ∫⁻ x, ‖v t x‖ₑ ^ p ∂(ν t : Measure E)

/-- For `p > 0`, the Benamou–Brenier kinetic action of the zero velocity field vanishes. -/
@[simp]
theorem benamouBrenierAction_zero_velocity {p : ℝ} (hp : 0 < p) (a b : ℝ)
    (ν : ℝ → FiniteMeasure E) :
    benamouBrenierAction p a b ν (fun _ _ ↦ 0) = 0 := by
  simp [benamouBrenierAction, ENNReal.zero_rpow_of_pos hp]

end BenamouBrenier

/-! ### JKO minimizing-movement schemes and global `EVI_1` Wasserstein gradient flow -/

section JKOAndEVIGradientFlows

/-- A sequence `μ : ℕ → TauCeti.WassersteinSpace p X` is a *Jordan–Kinderlehrer–Otto (JKO)
minimizing-movement scheme* (`IsJKOScheme φ τ μ₀ μ`) of step size `τ : ℝ≥0` for an energy
`φ : TauCeti.WassersteinSpace p X → EReal` starting at `μ₀` if `μ 0 = μ₀` and
`μ (n + 1) ∈ TauCeti.moreauYosidaResolvent φ τ (μ n)` for every `n : ℕ`. -/
@[expose] def IsJKOScheme {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : TauCeti.WassersteinSpace p X → EReal) (τ : ℝ≥0) (μ₀ : TauCeti.WassersteinSpace p X)
    (μ : ℕ → TauCeti.WassersteinSpace p X) : Prop :=
  μ 0 = μ₀ ∧ ∀ n, μ (n + 1) ∈ TauCeti.moreauYosidaResolvent φ τ (μ n)

/-- Initial-value projection of `IsJKOScheme`. -/
theorem IsJKOScheme.zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : TauCeti.WassersteinSpace p X → EReal} {τ : ℝ≥0} {μ₀ : TauCeti.WassersteinSpace p X}
    {μ : ℕ → TauCeti.WassersteinSpace p X} (h : IsJKOScheme φ τ μ₀ μ) :
    μ 0 = μ₀ :=
  h.1

/-- Single-step resolvent membership projection of `IsJKOScheme`. -/
theorem IsJKOScheme.step {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : TauCeti.WassersteinSpace p X → EReal} {τ : ℝ≥0} {μ₀ : TauCeti.WassersteinSpace p X}
    {μ : ℕ → TauCeti.WassersteinSpace p X} (h : IsJKOScheme φ τ μ₀ μ) (n : ℕ) :
    μ (n + 1) ∈ TauCeti.moreauYosidaResolvent φ τ (μ n) :=
  h.2 n

/-- **Unconditional Existence of Infinite JKO Trajectories for Potential Energies**: on any proper
separable metric Borel space `X`, for every lower semicontinuous bounded-below potential
`V : X → ℝ`, every step size `τ : ℝ≥0`, and every initial law `μ₀ : TauCeti.WassersteinSpace p X`
(`1 ≤ p`), there exists an infinite JKO trajectory `IsJKOScheme`. -/
theorem exists_isJKOScheme_potentialEnergy {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [ProperSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {V : X → ℝ} (hV : LowerSemicontinuous V) (hb : BddBelow (Set.range V)) (τ : ℝ≥0)
    (μ₀ : TauCeti.WassersteinSpace p X) :
    ∃ μ : ℕ → TauCeti.WassersteinSpace p X,
      IsJKOScheme (fun ν ↦ TauCeti.potentialEnergy V ((ν : ProbabilityMeasure X) : Measure X))
        τ μ₀ μ := by
  let nextStep : TauCeti.WassersteinSpace p X → TauCeti.WassersteinSpace p X := fun ν ↦
    (TauCeti.WassersteinSpace.moreauYosidaResolvent_potentialEnergy_nonempty hV hb
      (τ := τ) ν).choose
  have hnext : ∀ ν, nextStep ν ∈ TauCeti.moreauYosidaResolvent
      (fun ρ : TauCeti.WassersteinSpace p X ↦
        TauCeti.potentialEnergy V ((ρ : ProbabilityMeasure X) : Measure X)) τ ν := fun ν ↦
    (TauCeti.WassersteinSpace.moreauYosidaResolvent_potentialEnergy_nonempty hV hb
      (τ := τ) ν).choose_spec
  refine ⟨fun n ↦ Nat.recOn n μ₀ (fun _ ρ ↦ nextStep ρ), rfl, fun n ↦ hnext _⟩

section GlobalQuadraticDriftEVI

section NormedDriftSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [BorelSpace E] in
/-- Quadratic confining potential energy `μ ↦ ∫ (‖x‖^2 / 2) dμ` on `TauCeti.WassersteinSpace 2 E`.
-/
@[expose] def quadraticPotentialEnergy (μ : TauCeti.WassersteinSpace 2 E) : EReal :=
  TauCeti.potentialEnergy (fun x : E ↦ ‖x‖ ^ 2 / 2) ((μ : ProbabilityMeasure E) : Measure E)

omit [NormedSpace ℝ E] in
private lemma integrable_half_norm_sq [SecondCountableTopology E]
    (μ : TauCeti.WassersteinSpace 2 E) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 / 2) ((μ : ProbabilityMeasure E) : Measure E) :=
  ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1
    μ.hasFiniteMoment.memLp_id).div_const 2

omit [NormedSpace ℝ E] in
/-- Every law `μ : TauCeti.WassersteinSpace 2 E` has finite Bochner `quadraticPotentialEnergy`. -/
theorem quadraticPotentialEnergy_eq_integral [SecondCountableTopology E]
    (μ : TauCeti.WassersteinSpace 2 E) :
    quadraticPotentialEnergy μ =
      ((∫ x : E, ‖x‖ ^ 2 / 2 ∂((μ : ProbabilityMeasure E) : Measure E) : ℝ) : EReal) :=
  TauCeti.potentialEnergy_of_integrable (integrable_half_norm_sq μ)

omit [NormedSpace ℝ E] in
/-- `quadraticPotentialEnergy` is lower semicontinuous on `TauCeti.WassersteinSpace 2 E`. -/
theorem lowerSemicontinuous_quadraticPotentialEnergy [CompleteSpace E] [SecondCountableTopology E] :
    LowerSemicontinuous (quadraticPotentialEnergy : TauCeti.WassersteinSpace 2 E → EReal) := by
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ 2 / 2) :=
    ((continuous_norm.pow 2).div_const 2)
  have hbdd : BddBelow (Set.range fun x : E ↦ ‖x‖ ^ 2 / 2) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩
  exact (TauCeti.lowerSemicontinuous_potentialEnergy hcont.lowerSemicontinuous hbdd).comp
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

omit [MeasurableSpace E] [BorelSpace E] in
private lemma lipschitzWith_exp_neg_smul (t : ℝ) :
    LipschitzWith (Real.exp (-t)).toNNReal (fun x : E ↦ Real.exp (-t) • x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (Real.exp_pos (-t)).le, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t)), ← dist_eq_norm]

/-- Exact linear-drift contraction flow `wassersteinDriftFlow t μ₀ = (x ↦ e^{-t} • x)_# μ₀` on
`TauCeti.WassersteinSpace 2 E`. -/
def wassersteinDriftFlow (t : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) :
    TauCeti.WassersteinSpace 2 E :=
  TauCeti.WassersteinSpace.map (fun x : E ↦ Real.exp (-t) • x) (fun _ ↦ measurable_edist_right)
    (measurable_id.const_smul (Real.exp (-t))) (lipschitzWith_exp_neg_smul t) μ₀

/-- Underlying measure of `wassersteinDriftFlow t μ₀`. -/
@[simp]
theorem coe_wassersteinDriftFlow (t : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) :
    ((wassersteinDriftFlow t μ₀ : ProbabilityMeasure E) : Measure E) =
      ((μ₀ : ProbabilityMeasure E) : Measure E).map (fun x : E ↦ Real.exp (-t) • x) := by
  rw [wassersteinDriftFlow, TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]

/-- Identity at `t = 0`: `wassersteinDriftFlow 0 μ₀ = μ₀`. -/
@[simp]
theorem wassersteinDriftFlow_zero (μ₀ : TauCeti.WassersteinSpace 2 E) :
    wassersteinDriftFlow 0 μ₀ = μ₀ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp [coe_wassersteinDriftFlow, one_smul]

/-- Exact semigroup property `wassersteinDriftFlow s (wassersteinDriftFlow t μ₀) =
wassersteinDriftFlow (s + t) μ₀`. -/
theorem wassersteinDriftFlow_add (s t : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) :
    wassersteinDriftFlow s (wassersteinDriftFlow t μ₀) = wassersteinDriftFlow (s + t) μ₀ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  have hm_s : Measurable (fun x : E ↦ Real.exp (-s) • x) := by fun_prop
  have hm_t : Measurable (fun x : E ↦ Real.exp (-t) • x) := by fun_prop
  rw [coe_wassersteinDriftFlow, coe_wassersteinDriftFlow, coe_wassersteinDriftFlow,
    Measure.map_map hm_s hm_t]
  congr 1
  ext x
  simp only [Function.comp_apply, smul_smul, ← Real.exp_add, neg_add]

private lemma wassersteinDriftFlow_sub (s t : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) :
    wassersteinDriftFlow (s - t) (wassersteinDriftFlow t μ₀) = wassersteinDriftFlow s μ₀ := by
  rw [wassersteinDriftFlow_add, sub_add_cancel]

end NormedDriftSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma quad_cs_nonneg (u v : E) (h : ℝ) :
    0 ≤ ‖u‖ ^ 2 + 2 * h * ⟪u, v⟫ + h ^ 2 * ‖v‖ ^ 2 := by
  have h1 : -(2 * |h| * (‖u‖ * ‖v‖)) ≤ 2 * h * ⟪u, v⟫ := by
    have ha : -|h * ⟪u, v⟫| ≤ h * ⟪u, v⟫ := neg_abs_le _
    rw [abs_mul] at ha
    have hb : |h| * |⟪u, v⟫| ≤ |h| * (‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg h)
    linarith
  nlinarith [sq_abs h, sq_nonneg (‖u‖ - |h| * ‖v‖)]

private lemma dist_sq_wassersteinDriftFlow_le {μ_t ν : TauCeti.WassersteinSpace 2 E}
    {γ : Measure (E × E)}
    (hγ : TauCeti.IsCoupling γ ((μ_t : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E))
    (hγ₂ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ) (s t : ℝ) :
    dist (wassersteinDriftFlow (s - t) μ_t) ν ^ 2 ≤
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) +
        2 * (Real.exp (-(s - t)) - 1) * (∫ z, ⟪z.1 - z.2, z.1⟫ ∂γ) +
        (Real.exp (-(s - t)) - 1) ^ 2 *
          ∫ x, ‖x‖ ^ 2 ∂((μ_t : ProbabilityMeasure E) : Measure E) := by
  let h : ℝ := Real.exp (-(s - t)) - 1
  have hmap_eq : ((wassersteinDriftFlow (s - t) μ_t : ProbabilityMeasure E) : Measure E) =
      ((μ_t : ProbabilityMeasure E) : Measure E).map (fun x : E ↦ x + h • id x) := by
    rw [coe_wassersteinDriftFlow]
    congr 1
    ext x
    dsimp only [h, id]
    module
  have hξ : MemLp (id : E → E) 2 ((μ_t : ProbabilityMeasure E) : Measure E) :=
    μ_t.hasFiniteMoment.memLp_id
  have hW := TauCeti.wassersteinEDist_map_add_smul_sq_le hγ hγ₂ hξ h
  rw [← hmap_eq, ← TauCeti.WassersteinSpace.edist_def, edist_dist,
    ← ENNReal.ofReal_pow dist_nonneg] at hW
  have hξγ := hξ.comp_measurePreserving hγ.measurePreserving_fst
  have hξ₂ : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hξγ.aestronglyMeasurable).1 hξγ
  have hinner : Integrable (fun z : E × E ↦ ⟪z.1 - z.2, z.1⟫) γ :=
    hγ.integrable_inner_sub_comp_fst hγ₂ hξ
  have hterm2 : Integrable (fun z : E × E ↦ 2 * h * ⟪z.1 - z.2, z.1⟫) γ :=
    hinner.const_mul (2 * h)
  have hterm12 : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 + 2 * h * ⟪z.1 - z.2, z.1⟫) γ :=
    hγ₂.add hterm2
  have hterm3 : Integrable (fun z : E × E ↦ h ^ 2 * ‖z.1‖ ^ 2) γ :=
    hξ₂.const_mul (h ^ 2)
  have hR_eq : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) + 2 * h * (∫ z, ⟪z.1 - z.2, z.1⟫ ∂γ) +
      h ^ 2 * (∫ x, ‖x‖ ^ 2 ∂((μ_t : ProbabilityMeasure E) : Measure E)) =
      ∫ z, (‖z.1 - z.2‖ ^ 2 + 2 * h * ⟪z.1 - z.2, z.1⟫ + h ^ 2 * ‖z.1‖ ^ 2) ∂γ := by
    have hfst_sq : (∫ x, ‖x‖ ^ 2 ∂((μ_t : ProbabilityMeasure E) : Measure E)) =
        ∫ z, ‖z.1‖ ^ 2 ∂γ :=
      (hγ.integral_comp_fst (f := fun x : E ↦ ‖x‖ ^ 2)
        (aestronglyMeasurable_id.norm.pow 2)).symm
    rw [hfst_sq, integral_add hterm12 hterm3, integral_add hγ₂ hterm2,
      integral_const_mul, integral_const_mul]
  have hR_nn : 0 ≤ (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) + 2 * h * (∫ z, ⟪z.1 - z.2, z.1⟫ ∂γ) +
      h ^ 2 * (∫ x, ‖x‖ ^ 2 ∂((μ_t : ProbabilityMeasure E) : Measure E)) := by
    rw [hR_eq]
    exact integral_nonneg fun z ↦ quad_cs_nonneg (z.1 - z.2) z.1 h
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 hW

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma ae_zero_diagonalCoupling (ρ : Measure E) {f : E × E → ℝ} (hf : Continuous f)
    (hdiag : ∀ x : E, f (x, x) = 0) :
    f =ᵐ[ρ.diagonalCoupling] fun _ ↦ (0 : ℝ) := by
  have hm : MeasurableSet {z : E × E | f z = 0} := (isClosed_eq hf continuous_const).measurableSet
  change ∀ᵐ z ∂ρ.diagonalCoupling, f z = 0
  rw [← ρ.measurePreserving_diagonal.map_eq,
    ae_map_iff (measurable_id'.prodMk measurable_id').aemeasurable hm]
  exact Eventually.of_forall hdiag

/-- Continuity of the trajectory `t ↦ wassersteinDriftFlow t μ₀` on `ℝ`. -/
@[fun_prop]
theorem continuous_wassersteinDriftFlow (μ₀ : TauCeti.WassersteinSpace 2 E) :
    Continuous (fun t : ℝ ↦ wassersteinDriftFlow t μ₀) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff']
  intro ε hε
  let μ_t := wassersteinDriftFlow t μ₀
  let ρ : Measure E := ((μ_t : ProbabilityMeasure E) : Measure E)
  -- Step 1: bound `dist (flow s) (flow t)^2` via the diagonal coupling of `μ_t`.
  have hzero_sub : (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) =ᵐ[ρ.diagonalCoupling] fun _ ↦ (0 : ℝ) :=
    ae_zero_diagonalCoupling ρ (by fun_prop) fun x ↦ by simp
  have hγ₀_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) ρ.diagonalCoupling :=
    (integrable_zero _ _ _).congr hzero_sub.symm
  have hzero_in : (fun z : E × E ↦ ⟪z.1 - z.2, z.1⟫) =ᵐ[ρ.diagonalCoupling] fun _ ↦ (0 : ℝ) :=
    ae_zero_diagonalCoupling ρ (by fun_prop) fun x ↦ by simp
  -- Step 2: drive the quadratic displacement `(e^{-(s - t)} - 1)^2 ∫ ‖x‖^2 dρ` below `ε^2`.
  let B : ℝ := ∫ x, ‖x‖ ^ 2 ∂ρ
  have hlim : Tendsto (fun s : ℝ ↦ (Real.exp (-(s - t)) - 1) ^ 2 * B) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ (Real.exp (-(s - t)) - 1) ^ 2 * B) := by fun_prop
    simpa using hc.tendsto t
  filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with s hs
  have hbound := dist_sq_wassersteinDriftFlow_le ρ.isCoupling_diagonalCoupling hγ₀_int s t
  rw [integral_congr_ae hzero_sub, integral_const, smul_zero, zero_add,
    integral_congr_ae hzero_in, integral_const, smul_zero, mul_zero, zero_add,
    wassersteinDriftFlow_sub s t μ₀] at hbound
  have hsq_lt : dist (wassersteinDriftFlow s μ₀) μ_t ^ 2 < ε ^ 2 := hbound.trans_lt hs
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 hsq_lt

/-- **Global `EVI_1` Wasserstein Gradient Flow Theorem**: for every initial law
`μ₀ : TauCeti.WassersteinSpace 2 E` on a complete separable real inner product space `E`, the
exponential drift semigroup `t ↦ wassersteinDriftFlow t μ₀` solves the `1`-contractive evolution
variational inequality `TauCeti.IsEVISolution 1 quadraticPotentialEnergy`. -/
theorem isEVISolution_wassersteinDriftFlow (μ₀ : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsEVISolution 1 quadraticPotentialEnergy (fun t ↦ wassersteinDriftFlow t μ₀) where
  continuousOn := (continuous_wassersteinDriftFlow μ₀).continuousOn
  apply_ne_top _ := by
    rw [quadraticPotentialEnergy_eq_integral]
    exact EReal.coe_ne_top _
  apply_ne_bot _ := by
    rw [quadraticPotentialEnergy_eq_integral]
    exact EReal.coe_ne_bot _
  limsup_slope_add_le {ν} _ {t} _ := by
    -- Step 1: choose a quadratic optimal coupling `γ` between `μ_t` and `ν`.
    let μ_t := wassersteinDriftFlow t μ₀
    obtain ⟨γ, hγ, hmem_sub, hdist_t, -⟩ :=
      TauCeti.WassersteinSpace.exists_dist_sq_eq_integral_isGeodesicSegment_map_smul_add_smul μ_t ν
    have hγ₂ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hmem_sub
    -- Step 2: majorize `s ↦ dist (flow s) ν ^ 2 / 2` near `t` by a smooth quadratic envelope `g`.
    let A : ℝ := ∫ z, ⟪z.1 - z.2, z.1⟫ ∂γ
    let B : ℝ := ∫ x, ‖x‖ ^ 2 ∂((μ_t : ProbabilityMeasure E) : Measure E)
    let g : ℝ → ℝ := fun s ↦ dist μ_t ν ^ 2 / 2 + (Real.exp (-(s - t)) - 1) * A +
      (Real.exp (-(s - t)) - 1) ^ 2 / 2 * B
    have hg_t : g t = dist μ_t ν ^ 2 / 2 := by simp [g]
    have hslope_le : ∀ᶠ s in 𝓝[>] t,
        ((slope (fun r ↦ dist (wassersteinDriftFlow r μ₀) ν ^ 2 / 2) t s : ℝ) : EReal) ≤
          ((slope g t s : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      rw [EReal.coe_le_coe_iff, slope_def_field, slope_def_field, hg_t]
      have hst_pos : 0 < s - t := sub_pos.2 hs
      have hd := dist_sq_wassersteinDriftFlow_le hγ hγ₂ s t
      rw [← hdist_t, wassersteinDriftFlow_sub s t μ₀] at hd
      refine div_le_div_of_nonneg_right ?_ hst_pos.le
      dsimp only [g]
      linarith
    -- Step 3: evaluate `g'(t) = -A` and pass to the right-hand upper Dini derivative `limsup`.
    have hg_deriv : HasDerivAt g (-A) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - t)) - 1) (-1) t := by
        have h1 := (((hasDerivAt_id t).sub_const t).neg).exp
        simpa using h1.sub_const (1 : ℝ)
      have hsq : HasDerivAt (fun s : ℝ ↦ (Real.exp (-(s - t)) - 1) ^ 2 / 2 * B) 0 t := by
        have h2 := ((hexp.pow 2).div_const 2).mul_const B
        simpa using h2
      have hlin : HasDerivAt (fun s : ℝ ↦ dist μ_t ν ^ 2 / 2 + (Real.exp (-(s - t)) - 1) * A)
          (-A) t := by
        simpa using (hexp.mul_const A).const_add (dist μ_t ν ^ 2 / 2)
      have hsum := hlin.add hsq
      rw [add_zero] at hsum
      exact hsum
    have hg_tendsto : Tendsto (fun s ↦ ((slope g t s : ℝ) : EReal)) (𝓝[>] t)
        (𝓝 ((-A : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hg_deriv.hasDerivWithinAt)
    have hlimsup_le :
        limsup (fun s ↦
          ((slope (fun r ↦ dist (wassersteinDriftFlow r μ₀) ν ^ 2 / 2) t s : ℝ) : EReal))
            (𝓝[>] t) ≤ ((-A : ℝ) : EReal) :=
      (limsup_le_limsup hslope_le).trans_eq hg_tendsto.limsup_eq
    -- Step 4: identify `-A + dist μ_t ν ^ 2 / 2 = Φ(ν) - Φ(μ_t)` via the polarization identity.
    have h_z1 : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2 / 2) γ :=
      hγ.integrable_comp_fst (integrable_half_norm_sq μ_t)
    have h_z2 : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2 / 2) γ :=
      hγ.integrable_comp_snd (integrable_half_norm_sq ν)
    have h_in : Integrable (fun z : E × E ↦ ⟪z.1 - z.2, z.1⟫) γ :=
      hγ.integrable_inner_sub_comp_fst hγ₂ μ_t.hasFiniteMoment.memLp_id
    have halg : -A + dist μ_t ν ^ 2 / 2 =
        (∫ y : E, ‖y‖ ^ 2 / 2 ∂((ν : ProbabilityMeasure E) : Measure E)) -
          ∫ x : E, ‖x‖ ^ 2 / 2 ∂((μ_t : ProbabilityMeasure E) : Measure E) := by
      have hpt : (fun z : E × E ↦ -⟪z.1 - z.2, z.1⟫ + ‖z.1 - z.2‖ ^ 2 / 2) =
          fun z : E × E ↦ ‖z.2‖ ^ 2 / 2 - ‖z.1‖ ^ 2 / 2 := by
        ext z
        rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm]
        ring
      have h_neg : Integrable (fun z : E × E ↦ -⟪z.1 - z.2, z.1⟫) γ := h_in.neg
      have h_div : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) γ := hγ₂.div_const 2
      have hlhs : -A + dist μ_t ν ^ 2 / 2 =
          ∫ z : E × E, (-⟪z.1 - z.2, z.1⟫ + ‖z.1 - z.2‖ ^ 2 / 2) ∂γ := by
        rw [integral_add h_neg h_div, integral_neg, integral_div, ← hdist_t]
      have hcont_half : Continuous (fun x : E ↦ ‖x‖ ^ 2 / 2) := by fun_prop
      have hrhs : ∫ z : E × E, (‖z.2‖ ^ 2 / 2 - ‖z.1‖ ^ 2 / 2) ∂γ =
          (∫ y : E, ‖y‖ ^ 2 / 2 ∂((ν : ProbabilityMeasure E) : Measure E)) -
            ∫ x : E, ‖x‖ ^ 2 / 2 ∂((μ_t : ProbabilityMeasure E) : Measure E) := by
        rw [integral_sub h_z2 h_z1, hγ.integral_comp_snd hcont_half.aestronglyMeasurable,
          hγ.integral_comp_fst hcont_half.aestronglyMeasurable]
      rw [hlhs, hpt, hrhs]
    rw [quadraticPotentialEnergy_eq_integral ν, quadraticPotentialEnergy_eq_integral μ_t,
      ← EReal.coe_sub]
    calc limsup (fun s ↦
          ((slope (fun r ↦ dist (wassersteinDriftFlow r μ₀) ν ^ 2 / 2) t s : ℝ) : EReal))
            (𝓝[>] t) + ((1 * (dist μ_t ν ^ 2 / 2) : ℝ) : EReal)
        ≤ ((-A : ℝ) : EReal) + ((1 * (dist μ_t ν ^ 2 / 2) : ℝ) : EReal) :=
          add_le_add hlimsup_le le_rfl
      _ = (((-A + dist μ_t ν ^ 2 / 2 : ℝ)) : EReal) := by
          rw [← EReal.coe_add, one_mul]
      _ = _ := by rw [halg]

end GlobalQuadraticDriftEVI

end JKOAndEVIGradientFlows

end PaperLib.MeasureTheory
