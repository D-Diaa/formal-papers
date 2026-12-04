module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.EpisodicFiniteHorizon
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Coverage Objectives, Coverability Parameters, and Structured Episodic MDPs

This module formalizes average-case and worst-case occupancy coverage measures, coverability
parameters, convex relaxations, block Markov decision processes, low-rank Markov decision processes,
and generalized Mahalanobis feature coverage for episodic finite-horizon MDPs.

## Main declarations

- `ProbabilityTheory.RewardFreeMDP.l1Coverage`, `ProbabilityTheory.RewardFreeMDP.l1Coverability`,
  `ProbabilityTheory.RewardFreeMDP.l1CoverabilityMax`: admissible $L_1$-coverage objective and
  minimax optimal coverability parameters.
- `ProbabilityTheory.RewardFreeMDP.lInfConcentrability`,
  `ProbabilityTheory.RewardFreeMDP.lInfCoverability`,
  `ProbabilityTheory.RewardFreeMDP.lInfCoverabilityMax`,
  `ProbabilityTheory.RewardFreeMDP.lInfRelaxation`,
  `ProbabilityTheory.RewardFreeMDP.lInfRelaxationOpt`: non-admissible $L_\infty$-concentrability,
  $L_\infty$-coverability, and the $L_\infty$-coverage relaxation.
- `ProbabilityTheory.RewardFreeMDP.pushforwardConcentrability`,
  `ProbabilityTheory.RewardFreeMDP.pushforwardCoverability`,
  `ProbabilityTheory.RewardFreeMDP.pushforwardCoverabilityMax`,
  `ProbabilityTheory.RewardFreeMDP.pushforwardRelaxation`,
  `ProbabilityTheory.RewardFreeMDP.pushforwardRelaxationOpt`: pushforward concentrability,
  pushforward coverability, and the pushforward coverage relaxation.
- `ProbabilityTheory.RewardFreeMDP.avgConcentrability`,
  `ProbabilityTheory.RewardFreeMDP.avgCoverability`,
  `ProbabilityTheory.RewardFreeMDP.avgCoverabilityMax`,
  `ProbabilityTheory.RewardFreeMDP.lInfAdmissibleCoverage`,
  `ProbabilityTheory.RewardFreeMDP.lInfAdmissibleCoverability`: non-admissible $L_1$-coverability
  and admissible $L_\infty$-coverage.
- `ProbabilityTheory.BlockEpisodicMDP`, `ProbabilityTheory.LowRankEpisodicMDP`,
  `ProbabilityTheory.featureOuterProd`, `ProbabilityTheory.featureCovMatrix`,
  `ProbabilityTheory.RewardFreeMDP.expectedFeature`, `ProbabilityTheory.genMahalanobisSq`,
  `ProbabilityTheory.RewardFreeMDP.featureCoverageConcentrability`,
  `ProbabilityTheory.RewardFreeMDP.featureCoverability`,
  `ProbabilityTheory.RewardFreeMDP.featureCoverabilityMax`: block and low-rank episodic MDP
  structures with generalized Mahalanobis feature coverage.
- `ProbabilityTheory.exists_nontrivial_blockEpisodicMDP`,
  `ProbabilityTheory.exists_nontrivial_lowRankEpisodicMDP`: non-degenerate finite witnesses.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace

universe u v w

namespace ProbabilityTheory

namespace RewardFreeMDP

variable {X : Type u} {A : Type v} {H : ℕ} (M : RewardFreeMDP X A H)

/-! ### $L_1$-Coverage and $L_1$-Coverability -/

/-- Layerwise $L_1$-coverage objective of a policy mixture `p` relative to policy class `Pi₀` at
layer `h` and regularization parameter `ε`. -/
noncomputable def l1Coverage (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) : ℝ≥0∞ :=
  ⨆ π ∈ Pi₀, ∑' xa : X × A,
    M.stateActionOccupancy π h xa *
      (M.stateActionOccupancy π h xa /
        (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa))

/-- Unfolding formula for `l1Coverage`. -/
lemma l1Coverage_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) :
    M.l1Coverage Pi₀ h ε p =
      ⨆ π ∈ Pi₀, ∑' xa : X × A,
        M.stateActionOccupancy π h xa *
          (M.stateActionOccupancy π h xa /
            (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa)) :=
  rfl

/-- Alternative squared-numerator expression for `l1Coverage`. -/
lemma l1Coverage_eq_tsum_sq (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) :
    M.l1Coverage Pi₀ h ε p =
      ⨆ π ∈ Pi₀, ∑' xa : X × A,
        (M.stateActionOccupancy π h xa) ^ 2 /
          (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa) := by
  refine iSup_congr fun π ↦ iSup_congr fun _ ↦ tsum_congr fun xa ↦ ?_
  rw [sq, ← mul_div_assoc]

/-- For every `π ∈ Pi₀`, the policy expectation in `l1Coverage` is bounded by
`M.l1Coverage Pi₀ h ε p`. -/
lemma tsum_l1Coverage_le {Pi₀ : Set (RandPolicy X A H)} {h : Fin H} {ε : ℝ≥0∞}
    {p : PMF (RandPolicy X A H)} {π : RandPolicy X A H} (hπ : π ∈ Pi₀) :
    (∑' xa : X × A,
      M.stateActionOccupancy π h xa *
        (M.stateActionOccupancy π h xa /
          (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa))) ≤
      M.l1Coverage Pi₀ h ε p :=
  le_iSup₂ (f := fun π _ ↦ ∑' xa : X × A,
    M.stateActionOccupancy π h xa *
      (M.stateActionOccupancy π h xa /
        (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa))) π hπ

/-- Layerwise minimax $L_1$-coverability parameter over mixtures supported in `Pi₀`. -/
noncomputable def l1Coverability (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (p : PMF (RandPolicy X A H)) (_ : (p.support : Set (RandPolicy X A H)) ⊆ Pi₀),
    M.l1Coverage Pi₀ h ε p

/-- Unfolding formula for `l1Coverability`. -/
lemma l1Coverability_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞) :
    M.l1Coverability Pi₀ h ε =
      ⨅ (p : PMF (RandPolicy X A H)) (_ : (p.support : Set (RandPolicy X A H)) ⊆ Pi₀),
        M.l1Coverage Pi₀ h ε p :=
  rfl

/-- Horizon-maximum $L_1$-coverability parameter across all layers `h : Fin H`. -/
noncomputable def l1CoverabilityMax (Pi₀ : Set (RandPolicy X A H)) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ h : Fin H, M.l1Coverability Pi₀ h ε

/-- Unfolding formula for `l1CoverabilityMax`. -/
lemma l1CoverabilityMax_def (Pi₀ : Set (RandPolicy X A H)) (ε : ℝ≥0∞) :
    M.l1CoverabilityMax Pi₀ ε = ⨆ h : Fin H, M.l1Coverability Pi₀ h ε :=
  rfl

/-- Helper: universal pointwise ratio bound `d / (m + ε * d) ≤ ε⁻¹`. -/
private lemma div_add_mul_le_inv (d m ε : ℝ≥0∞) (hd_top : d ≠ ⊤) :
    d / (m + ε * d) ≤ ε⁻¹ := by
  by_cases hε0 : ε = 0
  · simp [hε0]
  · by_cases hd0 : d = 0
    · simp [hd0]
    · have hden : ε * d ≤ m + ε * d := le_add_self
      refine le_trans (ENNReal.div_le_div_left hden d) ?_
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hε0) (Or.inr hd0), mul_assoc,
        mul_comm d⁻¹ d, ENNReal.mul_inv_cancel hd0 hd_top, mul_one]

/-- Universal regularization upper bound `l1Coverage M Pi₀ h ε p ≤ ε⁻¹`. -/
theorem l1Coverage_le_inv (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) :
    M.l1Coverage Pi₀ h ε p ≤ ε⁻¹ := by
  refine iSup₂_le fun π _ ↦ ?_
  calc
    (∑' xa : X × A,
      M.stateActionOccupancy π h xa *
        (M.stateActionOccupancy π h xa /
          (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa)))
      ≤ ∑' xa : X × A, M.stateActionOccupancy π h xa * ε⁻¹ := by
          refine tsum_le_tsum fun xa ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          exact div_add_mul_le_inv _ _ _ ((M.stateActionOccupancy π h).apply_ne_top xa)
    _ = (∑' xa : X × A, M.stateActionOccupancy π h xa) * ε⁻¹ := ENNReal.tsum_mul_right
    _ = ε⁻¹ := by rw [(M.stateActionOccupancy π h).tsum_coe, one_mul]

/-- Monotonicity of `l1Coverage` in the policy class `Pi₀`. -/
theorem l1Coverage_mono_set {Pi₁ Pi₂ : Set (RandPolicy X A H)} (hPi : Pi₁ ⊆ Pi₂) (h : Fin H)
    (ε : ℝ≥0∞) (p : PMF (RandPolicy X A H)) :
    M.l1Coverage Pi₁ h ε p ≤ M.l1Coverage Pi₂ h ε p :=
  iSup₂_le fun _ hπ ↦ M.tsum_l1Coverage_le (hPi hπ)

/-- Antitonicity of `l1Coverage` in the regularization parameter `ε`. -/
theorem l1Coverage_anti_eps (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) {ε₁ ε₂ : ℝ≥0∞}
    (hε : ε₁ ≤ ε₂) (p : PMF (RandPolicy X A H)) :
    M.l1Coverage Pi₀ h ε₂ p ≤ M.l1Coverage Pi₀ h ε₁ p := by
  refine iSup₂_le fun π hπ ↦ le_iSup₂_of_le π hπ (tsum_le_tsum fun xa ↦ ?_)
  refine mul_le_mul_of_nonneg_left (ENNReal.div_le_div_left ?_ _) zero_le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hε zero_le)

/-! ### $L_\infty$-Concentrability, $L_\infty$-Coverability, and $L_\infty$-Relaxation -/

/-- Layerwise $L_\infty$-concentrability coefficient of a reference state-action distribution
`μ : PMF (X × A)` relative to policy class `Pi₀`. -/
noncomputable def lInfConcentrability (Pi₀ : Set (RandPolicy X A H)) (h : Fin H)
    (μ : PMF (X × A)) : ℝ≥0∞ :=
  ⨆ π ∈ Pi₀, ⨆ xa : X × A, M.stateActionOccupancy π h xa / μ xa

/-- Unfolding formula for `lInfConcentrability`. -/
lemma lInfConcentrability_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (μ : PMF (X × A)) :
    M.lInfConcentrability Pi₀ h μ =
      ⨆ π ∈ Pi₀, ⨆ xa : X × A, M.stateActionOccupancy π h xa / μ xa :=
  rfl

/-- Pointwise density-ratio bound from finite `lInfConcentrability`. -/
lemma stateActionOccupancy_le_lInfConcentrability_mul {Pi₀ : Set (RandPolicy X A H)}
    {h : Fin H} {μ : PMF (X × A)} (hC : M.lInfConcentrability Pi₀ h μ ≠ ⊤)
    {π : RandPolicy X A H} (hπ : π ∈ Pi₀) (xa : X × A) :
    M.stateActionOccupancy π h xa ≤ M.lInfConcentrability Pi₀ h μ * μ xa := by
  have hdiv : M.stateActionOccupancy π h xa / μ xa ≤ M.lInfConcentrability Pi₀ h μ :=
    le_trans (le_iSup (fun xa' ↦ M.stateActionOccupancy π h xa' / μ xa') xa)
      (le_iSup₂ (f := fun π' _ ↦ ⨆ xa', M.stateActionOccupancy π' h xa' / μ xa') π hπ)
  exact (ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl (μ.apply_ne_top xa))).mp hdiv

/-- Non-admissible $L_\infty$-coverability parameter at layer `h`. -/
noncomputable def lInfCoverability (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) : ℝ≥0∞ :=
  ⨅ μ : PMF (X × A), M.lInfConcentrability Pi₀ h μ

/-- Unfolding formula for `lInfCoverability`. -/
lemma lInfCoverability_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) :
    M.lInfCoverability Pi₀ h = ⨅ μ : PMF (X × A), M.lInfConcentrability Pi₀ h μ :=
  rfl

/-- Horizon-maximum non-admissible $L_\infty$-coverability parameter. -/
noncomputable def lInfCoverabilityMax (Pi₀ : Set (RandPolicy X A H)) : ℝ≥0∞ :=
  ⨆ h : Fin H, M.lInfCoverability Pi₀ h

/-- Unfolding formula for `lInfCoverabilityMax`. -/
lemma lInfCoverabilityMax_def (Pi₀ : Set (RandPolicy X A H)) :
    M.lInfCoverabilityMax Pi₀ = ⨆ h : Fin H, M.lInfCoverability Pi₀ h :=
  rfl

/-- $L_\infty$-coverage relaxation objective with reference distribution `μ`. -/
noncomputable def lInfRelaxation (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (μ : PMF (X × A)) (p : PMF (RandPolicy X A H)) : ℝ≥0∞ :=
  ⨆ π ∈ Pi₀, ∑' xa : X × A,
    M.stateActionOccupancy π h xa *
      (μ xa /
        (M.mixStateActionOccupancy p h xa + ε * M.lInfConcentrability Pi₀ h μ * μ xa))

/-- Unfolding formula for `lInfRelaxation`. -/
lemma lInfRelaxation_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (μ : PMF (X × A)) (p : PMF (RandPolicy X A H)) :
    M.lInfRelaxation Pi₀ h ε μ p =
      ⨆ π ∈ Pi₀, ∑' xa : X × A,
        M.stateActionOccupancy π h xa *
          (μ xa /
            (M.mixStateActionOccupancy p h xa + ε * M.lInfConcentrability Pi₀ h μ * μ xa)) :=
  rfl

/-- Optimal value of the $L_\infty$-coverage relaxation over mixtures supported in `Pi₀`. -/
noncomputable def lInfRelaxationOpt (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (μ : PMF (X × A)) : ℝ≥0∞ :=
  ⨅ (p : PMF (RandPolicy X A H)) (_ : (p.support : Set (RandPolicy X A H)) ⊆ Pi₀),
    M.lInfRelaxation Pi₀ h ε μ p

/-- Unfolding formula for `lInfRelaxationOpt`. -/
lemma lInfRelaxationOpt_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (μ : PMF (X × A)) :
    M.lInfRelaxationOpt Pi₀ h ε μ =
      ⨅ (p : PMF (RandPolicy X A H)) (_ : (p.support : Set (RandPolicy X A H)) ⊆ Pi₀),
        M.lInfRelaxation Pi₀ h ε μ p :=
  rfl

/-! ### Pushforward Concentrability, Pushforward Coverability, and Pushforward Relaxation -/

/-- Layerwise pushforward concentrability coefficient of a state distribution `μ : PMF X`. At
layer `0`, it bounds ratios against `M.initState`; at layer `k + 1`, it bounds transition kernel
ratios `M.trans ⟨k, _⟩ x a x' / μ x'`. -/
noncomputable def pushforwardConcentrability (h : Fin H) (μ : PMF X) : ℝ≥0∞ :=
  match h with
  | ⟨0, _⟩ => ⨆ x' : X, M.initState x' / μ x'
  | ⟨k + 1, hk⟩ =>
      ⨆ x : X, ⨆ a : A, ⨆ x' : X, M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ x a x' / μ x'

/-- Evaluating `pushforwardConcentrability` at layer `0`. -/
@[simp]
lemma pushforwardConcentrability_zero (h0 : 0 < H) (μ : PMF X) :
    M.pushforwardConcentrability ⟨0, h0⟩ μ = ⨆ x' : X, M.initState x' / μ x' :=
  rfl

/-- Evaluating `pushforwardConcentrability` at layer `k + 1`. -/
@[simp]
lemma pushforwardConcentrability_succ {k : ℕ} (hk : k + 1 < H) (μ : PMF X) :
    M.pushforwardConcentrability ⟨k + 1, hk⟩ μ =
      ⨆ x : X, ⨆ a : A, ⨆ x' : X, M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ x a x' / μ x' :=
  rfl

/-- Layerwise pushforward coverability parameter `C_push;h^M`. -/
noncomputable def pushforwardCoverability (h : Fin H) : ℝ≥0∞ :=
  ⨅ μ : PMF X, M.pushforwardConcentrability h μ

/-- Unfolding formula for `pushforwardCoverability`. -/
lemma pushforwardCoverability_def (h : Fin H) :
    M.pushforwardCoverability h = ⨅ μ : PMF X, M.pushforwardConcentrability h μ :=
  rfl

/-- Horizon-maximum pushforward coverability parameter `C_push^M`. -/
noncomputable def pushforwardCoverabilityMax : ℝ≥0∞ :=
  ⨆ h : Fin H, M.pushforwardCoverability h

/-- Unfolding formula for `pushforwardCoverabilityMax`. -/
lemma pushforwardCoverabilityMax_def :
    M.pushforwardCoverabilityMax = ⨆ h : Fin H, M.pushforwardCoverability h :=
  rfl

/-- Pushforward coverage relaxation objective `PCov_{h,ε}^M(p)`. At layer `0`, it integrates
`d₀(x') / (d_0^p(x') + ε d₀(x'))`; at layer `k + 1`, it integrates
`P_k(x' | x, a) / (d_{k+1}^p(x') + ε P_k(x' | x, a))`. -/
noncomputable def pushforwardRelaxation (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) : ℝ≥0∞ :=
  match h with
  | ⟨0, h0⟩ =>
      ⨆ _ ∈ Pi₀, ∑' x' : X,
        M.initState x' *
          (M.initState x' / (M.mixStateOccupancy p ⟨0, h0⟩ x' + ε * M.initState x'))
  | ⟨k + 1, hk⟩ =>
      ⨆ π ∈ Pi₀, ∑' xa : X × A,
        M.stateActionOccupancy π ⟨k, Nat.lt_of_succ_lt hk⟩ xa *
          ∑' x' : X, M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2 x' *
            (M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2 x' /
              (M.mixStateOccupancy p ⟨k + 1, hk⟩ x' +
                ε * M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2 x'))

/-- Evaluating `pushforwardRelaxation` at layer `0`. -/
@[simp]
lemma pushforwardRelaxation_zero (Pi₀ : Set (RandPolicy X A H)) (h0 : 0 < H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) :
    M.pushforwardRelaxation Pi₀ ⟨0, h0⟩ ε p =
      ⨆ _ ∈ Pi₀, ∑' x' : X,
        M.initState x' *
          (M.initState x' / (M.mixStateOccupancy p ⟨0, h0⟩ x' + ε * M.initState x')) :=
  rfl

/-- Evaluating `pushforwardRelaxation` at layer `k + 1`. -/
@[simp]
lemma pushforwardRelaxation_succ (Pi₀ : Set (RandPolicy X A H)) {k : ℕ} (hk : k + 1 < H)
    (ε : ℝ≥0∞) (p : PMF (RandPolicy X A H)) :
    M.pushforwardRelaxation Pi₀ ⟨k + 1, hk⟩ ε p =
      ⨆ π ∈ Pi₀, ∑' xa : X × A,
        M.stateActionOccupancy π ⟨k, Nat.lt_of_succ_lt hk⟩ xa *
          ∑' x' : X, M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2 x' *
            (M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2 x' /
              (M.mixStateOccupancy p ⟨k + 1, hk⟩ x' +
                ε * M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2 x')) :=
  rfl

/-- Optimal value of the pushforward coverage relaxation over mixtures supported in `Pi₀`. -/
noncomputable def pushforwardRelaxationOpt (Pi₀ : Set (RandPolicy X A H)) (h : Fin H)
    (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (p : PMF (RandPolicy X A H)) (_ : (p.support : Set (RandPolicy X A H)) ⊆ Pi₀),
    M.pushforwardRelaxation Pi₀ h ε p

/-- Unfolding formula for `pushforwardRelaxationOpt`. -/
lemma pushforwardRelaxationOpt_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞) :
    M.pushforwardRelaxationOpt Pi₀ h ε =
      ⨅ (p : PMF (RandPolicy X A H)) (_ : (p.support : Set (RandPolicy X A H)) ⊆ Pi₀),
        M.pushforwardRelaxation Pi₀ h ε p :=
  rfl

/-! ### Non-Admissible $L_1$-Coverability and Admissible $L_\infty$-Coverage -/

/-- Non-admissible average-case ($L_1$) concentrability coefficient of `μ : PMF (X × A)` relative
to policy class `Pi₀` at layer `h`. -/
noncomputable def avgConcentrability (Pi₀ : Set (RandPolicy X A H)) (h : Fin H)
    (μ : PMF (X × A)) : ℝ≥0∞ :=
  ⨆ π ∈ Pi₀, ∑' xa : X × A,
    M.stateActionOccupancy π h xa * (M.stateActionOccupancy π h xa / μ xa)

/-- Unfolding formula for `avgConcentrability`. -/
lemma avgConcentrability_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (μ : PMF (X × A)) :
    M.avgConcentrability Pi₀ h μ =
      ⨆ π ∈ Pi₀, ∑' xa : X × A,
        M.stateActionOccupancy π h xa * (M.stateActionOccupancy π h xa / μ xa) :=
  rfl

/-- Non-admissible average-case ($L_1$) coverability parameter `C_{1;h}^M`. -/
noncomputable def avgCoverability (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) : ℝ≥0∞ :=
  ⨅ μ : PMF (X × A), M.avgConcentrability Pi₀ h μ

/-- Unfolding formula for `avgCoverability`. -/
lemma avgCoverability_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) :
    M.avgCoverability Pi₀ h = ⨅ μ : PMF (X × A), M.avgConcentrability Pi₀ h μ :=
  rfl

/-- Horizon-maximum non-admissible $L_1$-coverability parameter `C_1^M`. -/
noncomputable def avgCoverabilityMax (Pi₀ : Set (RandPolicy X A H)) : ℝ≥0∞ :=
  ⨆ h : Fin H, M.avgCoverability Pi₀ h

/-- Unfolding formula for `avgCoverabilityMax`. -/
lemma avgCoverabilityMax_def (Pi₀ : Set (RandPolicy X A H)) :
    M.avgCoverabilityMax Pi₀ = ⨆ h : Fin H, M.avgCoverability Pi₀ h :=
  rfl

/-- Admissible $L_\infty$-coverage objective `Cov_{\infty;h,ε}^M(p)`. -/
noncomputable def lInfAdmissibleCoverage (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) : ℝ≥0∞ :=
  ⨆ π ∈ Pi₀, ⨆ xa : X × A,
    M.stateActionOccupancy π h xa /
      (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa)

/-- Unfolding formula for `lInfAdmissibleCoverage`. -/
lemma lInfAdmissibleCoverage_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) :
    M.lInfAdmissibleCoverage Pi₀ h ε p =
      ⨆ π ∈ Pi₀, ⨆ xa : X × A,
        M.stateActionOccupancy π h xa /
          (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa) :=
  rfl

/-- Universal regularization upper bound `lInfAdmissibleCoverage M Pi₀ h ε p ≤ ε⁻¹`. -/
theorem lInfAdmissibleCoverage_le_inv (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞)
    (p : PMF (RandPolicy X A H)) :
    M.lInfAdmissibleCoverage Pi₀ h ε p ≤ ε⁻¹ :=
  iSup₂_le fun π _ ↦ iSup_le fun xa ↦
    div_add_mul_le_inv _ _ _ ((M.stateActionOccupancy π h).apply_ne_top xa)

/-- Minimax admissible $L_\infty$-coverability parameter over mixtures supported in `Pi₀`. -/
noncomputable def lInfAdmissibleCoverability (Pi₀ : Set (RandPolicy X A H)) (h : Fin H)
    (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (p : PMF (RandPolicy X A H)) (_ : (p.support : Set (RandPolicy X A H)) ⊆ Pi₀),
    M.lInfAdmissibleCoverage Pi₀ h ε p

/-- Unfolding formula for `lInfAdmissibleCoverability`. -/
lemma lInfAdmissibleCoverability_def (Pi₀ : Set (RandPolicy X A H)) (h : Fin H) (ε : ℝ≥0∞) :
    M.lInfAdmissibleCoverability Pi₀ h ε =
      ⨅ (p : PMF (RandPolicy X A H)) (_ : (p.support : Set (RandPolicy X A H)) ⊆ Pi₀),
        M.lInfAdmissibleCoverage Pi₀ h ε p :=
  rfl

end RewardFreeMDP

/-! ### Block MDPs, Low-Rank MDPs, and Generalized Mahalanobis Feature Coverage -/

/-- A Block MDP factorization of `M : RewardFreeMDP X A H` over latent state space `S`: observations
are generated from latent states via disjoint-support emissions `emission : S → PMF X` inverted by
`decode : X → S`, with latent initial distribution and latent Markov transitions. -/
@[ext]
structure BlockEpisodicMDP {X : Type u} {A : Type v} {H : ℕ}
    (M : RewardFreeMDP X A H) (S : Type w) : Type (max u v w) where
  /-- Ground-truth decoding map recovering the latent state from an observation. -/
  decode : X → S
  /-- Initial latent-state distribution. -/
  initLatent : PMF S
  /-- Latent-state transition kernels at each layer `h : Fin H`. -/
  latentTrans : Fin H → S → A → PMF S
  /-- State emission distribution generating observations from latent states. -/
  emission : S → PMF X
  /-- Disjoint-support (decodability) condition for emissions. -/
  decode_of_pos_emission : ∀ s x, emission s x ≠ 0 → decode x = s
  /-- Initial observation distribution equals emitting from `initLatent`. -/
  initState_eq : M.initState = initLatent.bind emission
  /-- Observation transitions factor through `decode`, `latentTrans`, and `emission`. -/
  trans_eq : ∀ h x a, M.trans h x a = (latentTrans h (decode x) a).bind emission

/-- A low-rank MDP factorization of `M : RewardFreeMDP X A H` of feature dimension `d`, where each
transition probability `P_h(x' | x, a)` equals `⟪feature h x a, nextFeature h x'⟫` and the
state-action features `feature` are uniformly norm-bounded. -/
@[ext]
structure LowRankEpisodicMDP {X : Type u} {A : Type v} {H : ℕ}
    (M : RewardFreeMDP X A H) (d : ℕ) : Type (max u v) where
  /-- State-action feature map `φ_h(x, a) ∈ ℝ^d`. -/
  feature : Fin H → X → A → EuclideanSpace ℝ (Fin d)
  /-- Next-state feature map `ψ_{h+1}(x') ∈ ℝ^d`. -/
  nextFeature : Fin H → X → EuclideanSpace ℝ (Fin d)
  /-- Uniform Euclidean norm bound on `feature`. -/
  featureBound : ℝ
  /-- Nonnegativity of `featureBound`. -/
  featureBound_nonneg : 0 ≤ featureBound
  /-- Uniform bound `‖feature h x a‖ ≤ featureBound`. -/
  norm_feature_le : ∀ h x a, ‖feature h x a‖ ≤ featureBound
  /-- Low-rank factorization of transition probabilities. -/
  trans_factor : ∀ h x a x', (M.trans h x a x').toReal = ⟪feature h x a, nextFeature h x'⟫

/-- If a `LowRankEpisodicMDP M d` has positive horizon `0 < H` and nonempty action space, then the
feature dimension `d` is strictly positive. -/
theorem LowRankEpisodicMDP.pos_dim {X : Type u} {A : Type v} {H : ℕ}
    {M : RewardFreeMDP X A H} {d : ℕ} (L : LowRankEpisodicMDP M d) (hH : 0 < H)
    [Nonempty A] : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
  subst hd0
  let ⟨x₀, _⟩ := M.initState.support_nonempty
  let a₀ : A := Classical.arbitrary A
  have hzero : ∀ x' : X, (M.trans ⟨0, hH⟩ x₀ a₀ x').toReal = 0 := by
    intro x'
    rw [L.trans_factor ⟨0, hH⟩ x₀ a₀ x']
    have hφ : L.feature ⟨0, hH⟩ x₀ a₀ = 0 := Subsingleton.elim _ _
    simp [hφ]
  have hsum : ∑' x' : X, (M.trans ⟨0, hH⟩ x₀ a₀ x').toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (M.trans ⟨0, hH⟩ x₀ a₀).apply_ne_top, PMF.tsum_coe,
      ENNReal.toReal_one]
  simp only [hzero, tsum_zero] at hsum
  exact zero_ne_one hsum

/-- Rank-one outer product matrix `v vᵀ` of `v : EuclideanSpace ℝ (Fin d)`. -/
def featureOuterProd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ v i * v j

/-- Entrywise evaluation of `featureOuterProd`. -/
@[simp, grind =]
lemma featureOuterProd_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    featureOuterProd v i j = v i * v j :=
  rfl

/-- Symmetry (`IsHermitian`) of `featureOuterProd v`. -/
lemma isHermitian_featureOuterProd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (featureOuterProd v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Positive semidefiniteness of `featureOuterProd v`. -/
lemma posSemidef_featureOuterProd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (featureOuterProd v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_featureOuterProd v) fun x ↦ ?_
  have hdot : star x ⬝ᵥ (featureOuterProd v).mulVec x = (∑ i : Fin d, v i * x i) ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, featureOuterProd_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  exact sq_nonneg _

/-- Quadratic form of `featureOuterProd v` evaluated at `w` equals `⟪v, w⟫ ^ 2`. -/
@[simp, grind =]
lemma matrixQuadForm_featureOuterProd {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    matrixQuadForm (featureOuterProd v) w = ⟪v, w⟫ ^ 2 := by
  rw [matrixQuadForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, featureOuterProd_apply, dotProduct, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma pmf_summable_toReal_cov {α : Type*} (p : PMF α) :
    Summable (fun z ↦ (p z).toReal) := by
  have hs : Summable (fun z ↦ (p z).toNNReal) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have hcoe : (fun z ↦ ((p z).toNNReal : ℝ≥0∞)) = p := by
      funext z
      exact ENNReal.coe_toNNReal (p.apply_ne_top z)
    rw [hcoe]
    exact p.tsum_coe_ne_top
  exact NNReal.summable_coe.mpr hs

private lemma summable_pmf_toReal_mul_cov {α : Type*} (p : PMF α) (f : α → ℝ)
    {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    Summable (fun z ↦ (p z).toReal * f z) := by
  have habs : Summable (fun z ↦ (p z).toReal * C) := (pmf_summable_toReal_cov p).mul_right C
  refine Summable.of_norm_bounded habs fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf z) ENNReal.toReal_nonneg

private lemma norm_coord_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- Expected feature outer-product covariance matrix
`Σ_μ = E_{(x,a)~μ}[φ(x, a) φ(x, a)ᵀ]`. -/
noncomputable def featureCovMatrix {X : Type u} {A : Type v} {d : ℕ}
    (φ : X → A → EuclideanSpace ℝ (Fin d)) (μ : PMF (X × A)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑' xa : X × A, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j)

/-- Entrywise evaluation of `featureCovMatrix`. -/
@[simp, grind =]
lemma featureCovMatrix_apply {X : Type u} {A : Type v} {d : ℕ}
    (φ : X → A → EuclideanSpace ℝ (Fin d)) (μ : PMF (X × A)) (i j : Fin d) :
    featureCovMatrix φ μ i j = ∑' xa : X × A, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j) :=
  rfl

/-- Symmetry (`IsHermitian`) of `featureCovMatrix φ μ`. -/
lemma isHermitian_featureCovMatrix {X : Type u} {A : Type v} {d : ℕ}
    (φ : X → A → EuclideanSpace ℝ (Fin d)) (μ : PMF (X × A)) :
    (featureCovMatrix φ μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, featureCovMatrix_apply]
  exact tsum_congr fun xa ↦ by rw [mul_comm (φ xa.1 xa.2 j) (φ xa.1 xa.2 i)]

/-- Positive semidefiniteness of `featureCovMatrix φ μ` for any norm-bounded feature map `φ`. -/
lemma posSemidef_featureCovMatrix {X : Type u} {A : Type v} {d : ℕ}
    (φ : X → A → EuclideanSpace ℝ (Fin d)) (μ : PMF (X × A))
    {B : ℝ} (hφ : ∀ x a, ‖φ x a‖ ≤ B) :
    (featureCovMatrix φ μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_featureCovMatrix φ μ) fun x ↦ ?_
  have hB : 0 ≤ B := by
    let ⟨xa₀, _⟩ := μ.support_nonempty
    exact le_trans (norm_nonneg _) (hφ xa₀.1 xa₀.2)
  have hsum_ij : ∀ i j : Fin d, Summable (fun xa : X × A ↦
      (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j)) := by
    intro i j
    refine summable_pmf_toReal_mul_cov μ _ (C := B ^ 2) fun xa ↦ ?_
    rw [abs_mul, sq]
    exact mul_le_mul (le_trans (norm_coord_le _ i) (hφ xa.1 xa.2))
      (le_trans (norm_coord_le _ j) (hφ xa.1 xa.2)) (abs_nonneg _) hB
  have hsum_xa : ∀ i : Fin d, Summable (fun xa : X × A ↦
      ∑ j : Fin d, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j) * x j) := by
    intro i
    refine summable_sum fun j _ ↦ ?_
    simpa only [mul_assoc] using (hsum_ij i j).mul_right (x j)
  have hdot :
      star x ⬝ᵥ (featureCovMatrix φ μ).mulVec x =
        ∑' xa : X × A, (μ xa).toReal * (∑ i : Fin d, φ xa.1 xa.2 i * x i) ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, featureCovMatrix_apply]
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d, (∑' xa : X × A, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j)) * x j) =
          ∑' xa : X × A, ∑ j : Fin d, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j) * x j := by
      intro i
      have hterm : ∀ j : Fin d,
          (∑' xa : X × A, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j)) * x j =
            ∑' xa : X × A, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j) * x j :=
        fun j ↦ tsum_mul_right.symm
      simp_rw [hterm]
      exact (Summable.tsum_finsetSum (s := Finset.univ)
        fun j _ ↦ (hsum_ij i j).mul_right (x j)).symm
    simp_rw [hinner, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦ (hsum_xa i).mul_left (x i)]
    refine tsum_congr fun xa ↦ ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  exact tsum_nonneg fun xa ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Quadratic form identity
`matrixQuadForm (featureCovMatrix φ μ) w = ∑' xa, (μ xa).toReal * ⟪φ xa, w⟫ ^ 2`
for norm-bounded feature maps `φ`. -/
lemma matrixQuadForm_featureCovMatrix {X : Type u} {A : Type v} {d : ℕ}
    (φ : X → A → EuclideanSpace ℝ (Fin d)) (μ : PMF (X × A))
    {B : ℝ} (hφ : ∀ x a, ‖φ x a‖ ≤ B) (w : EuclideanSpace ℝ (Fin d)) :
    matrixQuadForm (featureCovMatrix φ μ) w =
      ∑' xa : X × A, (μ xa).toReal * ⟪φ xa.1 xa.2, w⟫ ^ 2 := by
  have hB : 0 ≤ B := by
    let ⟨xa₀, _⟩ := μ.support_nonempty
    exact le_trans (norm_nonneg _) (hφ xa₀.1 xa₀.2)
  have hsum_ij : ∀ i j : Fin d, Summable (fun xa : X × A ↦
      (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j)) := by
    intro i j
    refine summable_pmf_toReal_mul_cov μ _ (C := B ^ 2) fun xa ↦ ?_
    rw [abs_mul, sq]
    exact mul_le_mul (le_trans (norm_coord_le _ i) (hφ xa.1 xa.2))
      (le_trans (norm_coord_le _ j) (hφ xa.1 xa.2)) (abs_nonneg _) hB
  have hsum_xa : ∀ i : Fin d, Summable (fun xa : X × A ↦
      ∑ j : Fin d, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j) * w j) := by
    intro i
    refine summable_sum fun j _ ↦ ?_
    simpa only [mul_assoc] using (hsum_ij i j).mul_right (w j)
  have hlhs :
      matrixQuadForm (featureCovMatrix φ μ) w =
        ∑' xa : X × A, (μ xa).toReal * (∑ i : Fin d, φ xa.1 xa.2 i * w i) ^ 2 := by
    rw [matrixQuadForm_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, featureCovMatrix_apply, dotProduct]
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d, (∑' xa : X × A, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j)) * w j) =
          ∑' xa : X × A, ∑ j : Fin d, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j) * w j := by
      intro i
      have hterm : ∀ j : Fin d,
          (∑' xa : X × A, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j)) * w j =
            ∑' xa : X × A, (μ xa).toReal * (φ xa.1 xa.2 i * φ xa.1 xa.2 j) * w j :=
        fun j ↦ tsum_mul_right.symm
      simp_rw [hterm]
      exact (Summable.tsum_finsetSum (s := Finset.univ)
        fun j _ ↦ (hsum_ij i j).mul_right (w j)).symm
    simp_rw [hinner, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦ (hsum_xa i).mul_right (w i)]
    refine tsum_congr fun xa ↦ ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlhs]
  refine tsum_congr fun xa ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum_eq : ∑ i : Fin d, φ xa.1 xa.2 i * w i = ∑ i : Fin d, w i * φ xa.1 xa.2 i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum_eq]

/-- Expected feature vector `E^{M, π}[φ(x_h, a_h)] : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def RewardFreeMDP.expectedFeature {X : Type u} {A : Type v} {H : ℕ} {d : ℕ}
    (M : RewardFreeMDP X A H) (π : RandPolicy X A H) (h : Fin H)
    (φ : X → A → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ∑' xa : X × A, (M.stateActionOccupancy π h xa).toReal * φ xa.1 xa.2 i)

/-- Coordinate evaluation of `RewardFreeMDP.expectedFeature`. -/
@[simp, grind =]
lemma RewardFreeMDP.expectedFeature_apply {X : Type u} {A : Type v} {H : ℕ} {d : ℕ}
    (M : RewardFreeMDP X A H) (π : RandPolicy X A H) (h : Fin H)
    (φ : X → A → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    M.expectedFeature π h φ i =
      ∑' xa : X × A, (M.stateActionOccupancy π h xa).toReal * φ xa.1 xa.2 i :=
  rfl

/-- Inner product with `RewardFreeMDP.expectedFeature` commutes with the state-action occupancy
expectation for norm-bounded features. -/
lemma RewardFreeMDP.inner_expectedFeature {X : Type u} {A : Type v} {H : ℕ} {d : ℕ}
    (M : RewardFreeMDP X A H) (π : RandPolicy X A H) (h : Fin H)
    (φ : X → A → EuclideanSpace ℝ (Fin d)) {B : ℝ} (hφ : ∀ x a, ‖φ x a‖ ≤ B)
    (w : EuclideanSpace ℝ (Fin d)) :
    ⟪M.expectedFeature π h φ, w⟫ =
      ∑' xa : X × A, (M.stateActionOccupancy π h xa).toReal * ⟪φ xa.1 xa.2, w⟫ := by
  have hsum : ∀ i : Fin d, Summable (fun xa : X × A ↦
      (M.stateActionOccupancy π h xa).toReal * (φ xa.1 xa.2 i * w i)) := by
    intro i
    have hi := (summable_pmf_toReal_mul_cov (M.stateActionOccupancy π h)
      (fun xa ↦ φ xa.1 xa.2 i) (C := B)
      fun xa ↦ le_trans (norm_coord_le _ i) (hφ xa.1 xa.2)).mul_right (w i)
    simpa only [mul_assoc] using hi
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    RewardFreeMDP.expectedFeature_apply]
  have hterm : ∀ i : Fin d,
      w i * (∑' xa : X × A, (M.stateActionOccupancy π h xa).toReal * φ xa.1 xa.2 i) =
        ∑' xa : X × A, (M.stateActionOccupancy π h xa).toReal * (φ xa.1 xa.2 i * w i) := by
    intro i
    rw [mul_comm (w i), ← tsum_mul_right]
    exact tsum_congr fun xa ↦ mul_assoc _ _ _
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦ hsum i]
  refine tsum_congr fun xa ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Generalized squared Mahalanobis norm `‖v‖_{S^{-1}}^2` over `ℝ≥0∞`, defined via Fenchel
conjugacy as `⨆ w, ENNReal.ofReal (2 * ⟪v, w⟫ - matrixQuadForm S w)`. When `S.PosDef`, it equals
`ENNReal.ofReal (mahalanobisForm S v)`; when `S` is singular and `v ∉ range S`, it evaluates to
`∞` rather than collapsing to `0`. -/
noncomputable def genMahalanobisSq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (2 * ⟪v, w⟫ - matrixQuadForm S w)

/-- Unfolding formula for `genMahalanobisSq`. -/
lemma genMahalanobisSq_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    genMahalanobisSq S v =
      ⨆ w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (2 * ⟪v, w⟫ - matrixQuadForm S w) :=
  rfl

/-- Unconditional Fenchel–Young inner-product bound for `genMahalanobisSq` when `S.PosSemidef`. -/
theorem two_mul_inner_le_genMahalanobisSq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (v w : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (2 * ⟪v, w⟫) ≤ genMahalanobisSq S v + ENNReal.ofReal (matrixQuadForm S w) := by
  have hQ : 0 ≤ matrixQuadForm S w := matrixQuadForm_nonneg_of_posSemidef hS w
  have hsub : ENNReal.ofReal (2 * ⟪v, w⟫) - ENNReal.ofReal (matrixQuadForm S w) =
      ENNReal.ofReal (2 * ⟪v, w⟫ - matrixQuadForm S w) :=
    (ENNReal.ofReal_sub _ hQ).symm
  refine tsub_le_iff_right.mp ?_
  rw [hsub]
  exact le_iSup (fun y ↦ ENNReal.ofReal (2 * ⟪v, y⟫ - matrixQuadForm S y)) w

/-- Exact agreement between `genMahalanobisSq S v` and `ENNReal.ofReal (mahalanobisForm S v)`
whenever `S` is positive definite. -/
theorem genMahalanobisSq_eq_inv_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    genMahalanobisSq S v = ENNReal.ofReal (mahalanobisForm S v) := by
  let u : EuclideanSpace ℝ (Fin d) := S⁻¹.toEuclideanLin v
  have hu_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSu : S.toEuclideanLin u = v := by
    simp only [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hu_det, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hadj : ∀ x y : EuclideanSpace ℝ (Fin d),
      ⟪x, S.toEuclideanLin y⟫ = ⟪y, S.toEuclideanLin x⟫ := by
    intro x y
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hS.isHermitian.eq, real_inner_comm]
  have hu_quad : matrixQuadForm S u = mahalanobisForm S v := by
    rw [matrixQuadForm_def, hSu, real_inner_comm, mahalanobisForm_def]
  have hu_inner : ⟪v, u⟫ = mahalanobisForm S v := by
    rw [mahalanobisForm_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun w ↦ ENNReal.ofReal_le_ofReal ?_
    have hquad_wu : 0 ≤ matrixQuadForm S (w - u) :=
      matrixQuadForm_nonneg_of_posSemidef hS.posSemidef (w - u)
    have hexpand :
        matrixQuadForm S (w - u) =
          matrixQuadForm S w - 2 * ⟪v, w⟫ + mahalanobisForm S v := by
      have hw_u : ⟪w, S.toEuclideanLin u⟫ = ⟪v, w⟫ := by
        rw [hSu, real_inner_comm]
      have hu_w : ⟪u, S.toEuclideanLin w⟫ = ⟪v, w⟫ := by
        rw [hadj u w, hw_u]
      rw [matrixQuadForm_def]
      simp only [map_sub, inner_sub_left, inner_sub_right]
      rw [← matrixQuadForm_def S w, ← matrixQuadForm_def S u, hw_u, hu_w, hu_quad]
      ring
    linarith [hquad_wu, hexpand]
  · refine le_trans ?_ (le_iSup (fun y ↦ ENNReal.ofReal (2 * ⟪v, y⟫ - matrixQuadForm S y)) u)
    rw [hu_inner, hu_quad]
    have heq : 2 * mahalanobisForm S v - mahalanobisForm S v = mahalanobisForm S v := by ring
    rw [heq]

/-- Layerwise feature coverage concentrability coefficient `C_{feat;h}^M(φ, μ)` under feature map
`φ : X → A → EuclideanSpace ℝ (Fin d)` and reference distribution `μ : PMF (X × A)`. -/
noncomputable def RewardFreeMDP.featureCoverageConcentrability {X : Type u} {A : Type v} {H : ℕ}
    {d : ℕ} (M : RewardFreeMDP X A H) (Pi₀ : Set (RandPolicy X A H)) (h : Fin H)
    (φ : X → A → EuclideanSpace ℝ (Fin d)) (μ : PMF (X × A)) : ℝ≥0∞ :=
  ⨆ π ∈ Pi₀, genMahalanobisSq (featureCovMatrix φ μ) (M.expectedFeature π h φ)

/-- Unfolding formula for `RewardFreeMDP.featureCoverageConcentrability`. -/
lemma RewardFreeMDP.featureCoverageConcentrability_def {X : Type u} {A : Type v} {H : ℕ} {d : ℕ}
    (M : RewardFreeMDP X A H) (Pi₀ : Set (RandPolicy X A H)) (h : Fin H)
    (φ : X → A → EuclideanSpace ℝ (Fin d)) (μ : PMF (X × A)) :
    M.featureCoverageConcentrability Pi₀ h φ μ =
      ⨆ π ∈ Pi₀, genMahalanobisSq (featureCovMatrix φ μ) (M.expectedFeature π h φ) :=
  rfl

/-- Layerwise minimax feature coverability parameter `C_{feat;h}^M(φ)`. -/
noncomputable def RewardFreeMDP.featureCoverability {X : Type u} {A : Type v} {H : ℕ} {d : ℕ}
    (M : RewardFreeMDP X A H) (Pi₀ : Set (RandPolicy X A H)) (h : Fin H)
    (φ : X → A → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨅ μ : PMF (X × A), M.featureCoverageConcentrability Pi₀ h φ μ

/-- Unfolding formula for `RewardFreeMDP.featureCoverability`. -/
lemma RewardFreeMDP.featureCoverability_def {X : Type u} {A : Type v} {H : ℕ} {d : ℕ}
    (M : RewardFreeMDP X A H) (Pi₀ : Set (RandPolicy X A H)) (h : Fin H)
    (φ : X → A → EuclideanSpace ℝ (Fin d)) :
    M.featureCoverability Pi₀ h φ = ⨅ μ : PMF (X × A), M.featureCoverageConcentrability Pi₀ h φ μ :=
  rfl

/-- Horizon-maximum feature coverability parameter `C_{feat}^M(φ)` over a layerwise feature family
`φ : Fin H → X → A → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def RewardFreeMDP.featureCoverabilityMax {X : Type u} {A : Type v} {H : ℕ} {d : ℕ}
    (M : RewardFreeMDP X A H) (Pi₀ : Set (RandPolicy X A H))
    (φ : Fin H → X → A → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ h : Fin H, M.featureCoverability Pi₀ h (φ h)

/-- Unfolding formula for `RewardFreeMDP.featureCoverabilityMax`. -/
lemma RewardFreeMDP.featureCoverabilityMax_def {X : Type u} {A : Type v} {H : ℕ} {d : ℕ}
    (M : RewardFreeMDP X A H) (Pi₀ : Set (RandPolicy X A H))
    (φ : Fin H → X → A → EuclideanSpace ℝ (Fin d)) :
    M.featureCoverabilityMax Pi₀ φ = ⨆ h : Fin H, M.featureCoverability Pi₀ h (φ h) :=
  rfl

/-- Non-degenerate finite witness of a `BlockEpisodicMDP` on observations `Bool × Bool`, latent
states `Bool`, actions `Bool`, and horizon `2`, with non-Dirac uniform emissions over pairs
`{s} × Bool` and policies visiting distinct latent and observation distributions. -/
theorem exists_nontrivial_blockEpisodicMDP :
    ∃ (M : RewardFreeMDP.{0, 0} (Bool × Bool) Bool 2)
      (_ : BlockEpisodicMDP M Bool)
      (π π' : RandPolicy (Bool × Bool) Bool 2),
      π ∈ detPolicySet (Bool × Bool) Bool 2 ∧
      π' ∈ detPolicySet (Bool × Bool) Bool 2 ∧
      M.stateOccupancy π ⟨1, by decide⟩ ≠ M.stateOccupancy π' ⟨1, by decide⟩ := by
  let emission : Bool → PMF (Bool × Bool) :=
    fun s ↦ (PMF.uniformFintype Bool).map fun b ↦ (s, b)
  let initLatent : PMF Bool := PMF.pure false
  let latentTrans : Fin 2 → Bool → Bool → PMF Bool :=
    fun h s a ↦ if h.1 = 0 then PMF.pure a else PMF.pure s
  let M : RewardFreeMDP.{0, 0} (Bool × Bool) Bool 2 :=
    { initState := initLatent.bind emission
      trans := fun h x a ↦ (latentTrans h x.1 a).bind emission }
  have hdec : ∀ s x, emission s x ≠ 0 → x.1 = s := by
    intro s x hx
    by_contra hne
    apply hx
    classical
    simp only [emission, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun b ↦ ite_eq_right fun heq ↦ ?_
    exact hne (congrArg Prod.fst heq)
  let B : BlockEpisodicMDP M Bool :=
    { decode := Prod.fst
      initLatent := initLatent
      latentTrans := latentTrans
      emission := emission
      decode_of_pos_emission := hdec
      initState_eq := rfl
      trans_eq := fun _ _ _ ↦ rfl }
  let π₀ : DetPolicy (Bool × Bool) Bool 2 := fun _ _ ↦ false
  let π₁ : DetPolicy (Bool × Bool) Bool 2 := fun _ _ ↦ true
  let π := π₀.toRandPolicy
  let π' := π₁.toRandPolicy
  have heval_occ : ∀ (c : Bool),
      M.stateOccupancy (fun _ _ ↦ PMF.pure c) ⟨1, by decide⟩ (c, true) = (2 : ℝ≥0∞)⁻¹ := by
    intro c
    classical
    rw [M.stateOccupancy_succ _ (by decide), M.stateActionOccupancy_zero _ (by decide),
      PMF.bind_bind]
    have hstep : ∀ x : Bool × Bool,
        ((PMF.pure c).map (x, ·)).bind (fun xa ↦ M.trans ⟨0, by decide⟩ xa.1 xa.2) =
          emission c := by
      intro x
      simp [M, latentTrans]
    simp_rw [hstep, PMF.bind_const]
    simp [emission, PMF.map_apply, PMF.uniformFintype_apply]
  have hne : M.stateOccupancy π ⟨1, by decide⟩ ≠ M.stateOccupancy π' ⟨1, by decide⟩ := by
    intro heq
    have hft := congrArg (fun p : PMF (Bool × Bool) ↦ p (false, true)) heq
    have h1 : M.stateOccupancy π ⟨1, by decide⟩ (false, true) = (2 : ℝ≥0∞)⁻¹ :=
      heval_occ false
    have h2 : M.stateOccupancy π' ⟨1, by decide⟩ (false, true) = 0 := by
      classical
      rw [M.stateOccupancy_succ _ (by decide), M.stateActionOccupancy_zero _ (by decide),
        PMF.bind_bind]
      have hstep : ∀ x : Bool × Bool,
          ((π' ⟨0, by decide⟩ x).map (x, ·)).bind (fun xa ↦ M.trans ⟨0, by decide⟩ xa.1 xa.2) =
            emission true := by
        intro x
        simp [M, latentTrans, π', π₁]
      simp_rw [hstep, PMF.bind_const]
      simp only [emission, PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun b ↦ ite_eq_right fun heq' ↦ by
        have := congrArg Prod.fst heq'
        simp at this
    rw [h1, h2] at hft
    norm_num at hft
  exact ⟨M, B, π, π', ⟨π₀, rfl⟩, ⟨π₁, rfl⟩, hne⟩

/-- Non-degenerate finite witness of a rank-`2` `LowRankEpisodicMDP` on binary state and action
spaces over horizon `2` with stochastic transitions and strictly separated policy occupancies. -/
theorem exists_nontrivial_lowRankEpisodicMDP :
    ∃ (M : RewardFreeMDP.{0, 0} Bool Bool 2)
      (L : LowRankEpisodicMDP M 2)
      (π π' : RandPolicy Bool Bool 2),
      π ∈ detPolicySet Bool Bool 2 ∧
      π' ∈ detPolicySet Bool Bool 2 ∧
      0 < L.featureBound ∧
      M.stateOccupancy π ⟨1, by decide⟩ ≠ M.stateOccupancy π' ⟨1, by decide⟩ := by
  let k0 : Bool → ℝ≥0 := fun x ↦ if x then 1 / 4 else 3 / 4
  let k1 : Bool → ℝ≥0 := fun x ↦ if x then 3 / 4 else 1 / 4
  have hk0_nn : ∑ x : Bool, k0 x = 1 := by
    rw [Fintype.sum_bool]
    dsimp [k0]
    ext
    norm_num
  have hk1_nn : ∑ x : Bool, k1 x = 1 := by
    rw [Fintype.sum_bool]
    dsimp [k1]
    ext
    norm_num
  have hk0 : ∑ x : Bool, (k0 x : ℝ≥0∞) = 1 := by
    exact_mod_cast hk0_nn
  have hk1 : ∑ x : Bool, (k1 x : ℝ≥0∞) = 1 := by
    exact_mod_cast hk1_nn
  let p0 : PMF Bool := PMF.ofFintype (fun x ↦ (k0 x : ℝ≥0∞)) hk0
  let p1 : PMF Bool := PMF.ofFintype (fun x ↦ (k1 x : ℝ≥0∞)) hk1
  let M : RewardFreeMDP.{0, 0} Bool Bool 2 :=
    { initState := PMF.pure false
      trans := fun _ _ a ↦ if a then p1 else p0 }
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 1 then 1 else 0
  let φ : Fin 2 → Bool → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ a ↦ if a then e1 else e0
  let ψ : Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) := fun _ x' ↦
    WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then (if x' then 1 / 4 else 3 / 4) else (if x' then 3 / 4 else 1 / 4)
  have he0_norm : ‖e0‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0]
  have he1_norm : ‖e1‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1]
  have hnorm : ∀ h x a, ‖φ h x a‖ ≤ 1 := by
    intro h x a
    dsimp [φ]
    split_ifs <;> assumption
  have hfactor : ∀ h x a x', (M.trans h x a x').toReal = ⟪φ h x a, ψ h x'⟫ := by
    intro h x a x'
    cases a <;> cases x' <;>
      simp [M, φ, ψ, p0, p1, k0, k1, e0, e1, PiLp.inner_apply, RCLike.inner_apply]
  let L : LowRankEpisodicMDP M 2 :=
    { feature := φ
      nextFeature := ψ
      featureBound := 1
      featureBound_nonneg := zero_le_one
      norm_feature_le := hnorm
      trans_factor := hfactor }
  let π₀ : DetPolicy Bool Bool 2 := fun _ _ ↦ false
  let π₁ : DetPolicy Bool Bool 2 := fun _ _ ↦ true
  let π := π₀.toRandPolicy
  let π' := π₁.toRandPolicy
  have hso0 : M.stateOccupancy π ⟨1, by decide⟩ = p0 := by
    rw [M.stateOccupancy_succ π (by decide), M.stateActionOccupancy_zero π (by decide)]
    ext x
    simp [M, π, π₀]
  have hso1 : M.stateOccupancy π' ⟨1, by decide⟩ = p1 := by
    rw [M.stateOccupancy_succ π' (by decide), M.stateActionOccupancy_zero π' (by decide)]
    ext x
    simp [M, π', π₁]
  have hne : M.stateOccupancy π ⟨1, by decide⟩ ≠ M.stateOccupancy π' ⟨1, by decide⟩ := by
    intro heq
    have hfalse := congrArg (fun p : PMF Bool ↦ p false) heq
    rw [hso0, hso1] at hfalse
    dsimp [p0, p1, k0, k1] at hfalse
    rw [ENNReal.coe_inj] at hfalse
    have hreal := congrArg NNReal.toReal hfalse
    norm_num at hreal
  exact ⟨M, L, π, π', ⟨π₀, rfl⟩, ⟨π₁, rfl⟩, zero_lt_one, hne⟩

end ProbabilityTheory
