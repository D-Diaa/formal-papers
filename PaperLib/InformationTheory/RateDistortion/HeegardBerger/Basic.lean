module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.RateDistortion.Geometry

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Heegard–Berger Rate-Distortion Theory with Decoder Side Information

Foundational operational and single-letter definitions and bounds for discrete memoryless source
coding when side information may be absent at the decoder (the Heegard–Berger problem), proved
under standard Lean axioms:

- operational length-$n$, size-$M$ Heegard–Berger block codes (`HBBlockCode`), average per-symbol
  block distortions at the uninformed and side-information-informed decoders
  (`hbBlockDistortion1`, `hbBlockDistortion2`), best constant-reconstruction distortion
  (`constMinDistortion`, alongside `minExpectedDistortion` from
  `PaperLib.InformationTheory.RateDistortion.Geometry`), operational rate achievability
  (`IsHBAchievableRate`), and the operational Heegard–Berger rate-distortion function
  (`hbOperationalRateDistortion`);
- single-letter Markov encoder joint distributions (`hbJointPMF`), natural-base single-letter
  Heegard–Berger rate $I(X; W) + I(X; U \mid Y, W)$ (`hbChannelRateNat`) and its measure-theoretic
  bridge (`hbChannelRateNat_eq_mutualInfoRV_add_condMutualInfoRVReal`), single-letter expected
  distortions (`hbExpectedDistortion1`, `hbExpectedDistortion2`), admissibility (`IsHBAdmissible`),
  finite-auxiliary feasible rate sets (`hbFeasibleRates`), and the information rate-distortion
  function (`hbInfoRateDistortion`);
- nonnegativity, alphabet-bijection invariance, antitonicity, minimum-distortion feasibility
  thresholds, and exact characterization of the zero-rate regime under constant reconstructions.

## Main declarations

- `InformationTheory.HBBlockCode`, `InformationTheory.hbBlockDistortion1`,
  `InformationTheory.hbBlockDistortion2`, `InformationTheory.constMinDistortion`,
  `InformationTheory.IsHBAchievableRate`, `InformationTheory.hbOperationalRateDistortion`.
- `InformationTheory.hbJointPMF`, `InformationTheory.hbJointPMF_apply`,
  `InformationTheory.hbChannelRateNat`, `InformationTheory.hbExpectedDistortion1`,
  `InformationTheory.hbExpectedDistortion2`, `InformationTheory.IsHBAdmissible`,
  `InformationTheory.hbFeasibleRates`, `InformationTheory.hbInfoRateDistortion`.
- `InformationTheory.hbChannelRateNat_eq_mutualInfoRV_add_condMutualInfoRVReal`,
  `InformationTheory.hbChannelRateNat_nonneg`, `InformationTheory.hbChannelRateNat_pure`,
  `InformationTheory.hbChannelRateNat_map_equiv`,
  `InformationTheory.hbInfoRateDistortion_nonneg`,
  `InformationTheory.hbInfoRateDistortion_le_of_isHBAdmissible`,
  `InformationTheory.hbInfoRateDistortion_anti`,
  `InformationTheory.IsHBAchievableRate.nonneg`,
  `InformationTheory.hbOperationalRateDistortion_nonneg`,
  `InformationTheory.hbOperationalRateDistortion_anti`.
- `InformationTheory.minExpectedDistortion_le_constMinDistortion`,
  `InformationTheory.minExpectedDistortion_le_hbExpectedDistortion1`,
  `InformationTheory.minExpectedDistortion_le_hbExpectedDistortion2`,
  `InformationTheory.minExpectedDistortion_le_hbBlockDistortion1`,
  `InformationTheory.minExpectedDistortion_le_hbBlockDistortion2`,
  `InformationTheory.not_isHBAchievableRate_of_lt_minExpectedDistortion1`,
  `InformationTheory.not_isHBAchievableRate_of_lt_minExpectedDistortion2`,
  `InformationTheory.hbFeasibleRates_eq_empty_of_lt_minExpectedDistortion1`,
  `InformationTheory.hbFeasibleRates_eq_empty_of_lt_minExpectedDistortion2`,
  `InformationTheory.hbFeasibleRates_nonempty_of_minExpectedDistortion_le`.
- `InformationTheory.isHBAchievableRate_zero_of_constMinDistortion_le`,
  `InformationTheory.hbOperationalRateDistortion_eq_zero_of_constMinDistortion_le`,
  `InformationTheory.isLeast_hbFeasibleRates_zero_of_constMinDistortion_le`,
  `InformationTheory.hbInfoRateDistortion_eq_zero_of_constMinDistortion_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Operational Heegard–Berger block codes and rate-distortion -/

section OperationalDefinitions

/-- A length-`n`, index-size-`M` **Heegard–Berger block code** for source alphabet `X`, decoder
side-information alphabet `Y`, uninformed reconstruction alphabet `Xhat₁`, and side-information
reconstruction alphabet `Xhat₂`. -/
@[ext]
structure HBBlockCode (X Y Xhat₁ Xhat₂ : Type*) (n M : ℕ) where
  /-- Block encoder mapping a source word `xⁿ : Fin n → X` to a message index in `Fin M`. -/
  encoder : (Fin n → X) → Fin M
  /-- Uninformed block decoder reconstructing `x̂₁ⁿ : Fin n → Xhat₁` from the index alone. -/
  decoder1 : Fin M → (Fin n → Xhat₁)
  /-- Side-information-informed block decoder reconstructing `x̂₂ⁿ : Fin n → Xhat₂` from the
  message index and the side-information word `yⁿ : Fin n → Y`. -/
  decoder2 : Fin M → (Fin n → Y) → (Fin n → Xhat₂)

/-- Expected per-symbol block distortion at the uninformed decoder of `C` under the memoryless
product law `PMF.pi (fun _ : Fin n ↦ pXY)` and distortion measure `d₁`. -/
def hbBlockDistortion1 {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] {n M : ℕ}
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) : ℝ :=
  ∑ z : Fin n → X × Y,
    ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, d₁ (z i).1 (C.decoder1 (C.encoder (fun j ↦ (z j).1)) i))

/-- Definitional unfolding of `hbBlockDistortion1`. -/
lemma hbBlockDistortion1_def {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] {n M : ℕ}
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) :
    hbBlockDistortion1 pXY d₁ C =
      ∑ z : Fin n → X × Y,
        ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal *
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            d₁ (z i).1 (C.decoder1 (C.encoder (fun j ↦ (z j).1)) i)) := by rfl

/-- Expected per-symbol block distortion at the side-information-informed decoder of `C` under the
memoryless product law `PMF.pi (fun _ : Fin n ↦ pXY)` and distortion measure `d₂`. -/
def hbBlockDistortion2 {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] {n M : ℕ}
    (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ) (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) : ℝ :=
  ∑ z : Fin n → X × Y,
    ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal *
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        d₂ (z i).1 (C.decoder2 (C.encoder (fun j ↦ (z j).1)) (fun j ↦ (z j).2) i))

/-- Definitional unfolding of `hbBlockDistortion2`. -/
lemma hbBlockDistortion2_def {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] {n M : ℕ}
    (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ) (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) :
    hbBlockDistortion2 pXY d₂ C =
      ∑ z : Fin n → X × Y,
        ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal *
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            d₂ (z i).1 (C.decoder2 (C.encoder (fun j ↦ (z j).1)) (fun j ↦ (z j).2) i)) := by rfl

/-- Best constant-reconstruction expected distortion
$D_{\mathrm{const}}(p_X, d) = \min_{\hat{x} \in \hat{X}} \sum_{x \in X} p_X(x) d(x, \hat{x})$. -/
def constMinDistortion {X Xhat : Type*} [Fintype X] [Fintype Xhat] [Nonempty Xhat]
    (pX : PMF X) (d : X → Xhat → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun xh : Xhat ↦ ∑ x : X, (pX x).toReal * d x xh

/-- Definitional unfolding of `constMinDistortion`. -/
lemma constMinDistortion_def {X Xhat : Type*} [Fintype X] [Fintype Xhat] [Nonempty Xhat]
    (pX : PMF X) (d : X → Xhat → ℝ) :
    constMinDistortion pX d =
      Finset.univ.inf' Finset.univ_nonempty
        fun xh : Xhat ↦ ∑ x : X, (pX x).toReal * d x xh := by rfl

/-- Operational achievability (in nats per source symbol) of a rate `R` at distortion pair
`(D₁, D₂)` for a memoryless source-side-information pair `pXY`: for every `ε > 0`, there exists a
block code of positive blocklength `n` and positive codebook size `M` with rate `(log M) / n ≤
R + ε` and average block distortions at most `D₁ + ε` and `D₂ + ε`. -/
def IsHBAchievableRate {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ R : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n M : ℕ), 0 < n ∧ 0 < M ∧ ∃ C : HBBlockCode X Y Xhat₁ Xhat₂ n M,
    Real.log (M : ℝ) / (n : ℝ) ≤ R + ε ∧
      hbBlockDistortion1 pXY d₁ C ≤ D₁ + ε ∧
      hbBlockDistortion2 pXY d₂ C ≤ D₂ + ε

/-- Definitional unfolding of `IsHBAchievableRate`. -/
lemma isHBAchievableRate_def {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ R : ℝ) :
    IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R =
      (∀ ε > 0, ∃ (n M : ℕ), 0 < n ∧ 0 < M ∧ ∃ C : HBBlockCode X Y Xhat₁ Xhat₂ n M,
        Real.log (M : ℝ) / (n : ℝ) ≤ R + ε ∧
          hbBlockDistortion1 pXY d₁ C ≤ D₁ + ε ∧
          hbBlockDistortion2 pXY d₂ C ≤ D₂ + ε) := by rfl

/-- Operational Heegard–Berger rate-distortion function
$R_{\mathrm{HB}}^{\mathrm{op}}(D_1, D_2) = \inf \{R \in \mathbb{R} \mid R \text{ is achievable}\}$.
-/
def hbOperationalRateDistortion {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) : ℝ :=
  sInf {R : ℝ | IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R}

/-- Definitional unfolding of `hbOperationalRateDistortion`. -/
lemma hbOperationalRateDistortion_def {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) :
    hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ =
      sInf {R : ℝ | IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R} := by rfl

end OperationalDefinitions

/-! ### Single-letter Heegard–Berger channel and information rate-distortion -/

section SingleLetterDefinitions

/-- Joint probability mass function $p(x, y, w, u) = p_{XY}(x, y) \kappa(w, u \mid x)$ on
`(X × Y) × (W × U)` induced by a source-side-information law `pXY` and a Markov test channel
`κ : X → PMF (W × U)` satisfying $(W, U) - X - Y$. -/
def hbJointPMF {X Y W U : Type*} (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    PMF ((X × Y) × (W × U)) :=
  pXY.bind fun xy ↦ (κ xy.1).map fun wu ↦ (xy, wu)

/-- Definitional unfolding of `hbJointPMF`. -/
lemma hbJointPMF_def {X Y W U : Type*} (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    hbJointPMF pXY κ = pXY.bind fun xy ↦ (κ xy.1).map fun wu ↦ (xy, wu) := by rfl

/-- Pointwise evaluation of `hbJointPMF`:
`hbJointPMF pXY κ ((x, y), (w, u)) = pXY (x, y) * κ x (w, u)`. -/
@[simp, grind =]
theorem hbJointPMF_apply {X Y W U : Type*} (pXY : PMF (X × Y)) (κ : X → PMF (W × U))
    (z : (X × Y) × (W × U)) :
    hbJointPMF pXY κ z = pXY z.1 * κ z.1.1 z.2 := by
  rw [hbJointPMF_def, PMF.bind_apply, tsum_eq_single z.1]
  · rw [PMF.map_apply, tsum_eq_single z.2]
    · simp
    · intro wu hwu; simp [Prod.ext_iff, Ne.symm hwu]
  · intro xy hxy
    suffices (κ xy.1).map (fun wu ↦ (xy, wu)) z = 0 by simp [this]
    rw [PMF.map_apply, tsum_eq_zero_iff]; intro wu; simp [Prod.ext_iff, hxy.symm]

/-- Natural-base single-letter Heegard–Berger mutual-information rate
$I(X; W) + I(X; U \mid Y, W)$ expressed directly in terms of discrete `pmfShannonEntropyReal`
marginals of `μ := hbJointPMF pXY κ`. -/
def hbChannelRateNat {X Y W U : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) : ℝ :=
  let μ := hbJointPMF pXY κ
  (pmfShannonEntropyReal (μ.map fun z ↦ z.1.1) +
      pmfShannonEntropyReal (μ.map fun z ↦ z.2.1) -
      pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.2.1))) +
    (pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.1.2, z.2.1)) +
      pmfShannonEntropyReal (μ.map fun z ↦ (z.2.2, z.1.2, z.2.1)) -
      pmfShannonEntropyReal (μ.map fun z ↦ (z.1.2, z.2.1)) -
      pmfShannonEntropyReal μ)

/-- Definitional unfolding of `hbChannelRateNat`. -/
lemma hbChannelRateNat_def {X Y W U : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    hbChannelRateNat pXY κ =
      let μ := hbJointPMF pXY κ
      (pmfShannonEntropyReal (μ.map fun z ↦ z.1.1) +
          pmfShannonEntropyReal (μ.map fun z ↦ z.2.1) -
          pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.2.1))) +
        (pmfShannonEntropyReal (μ.map fun z ↦ (z.1.1, z.1.2, z.2.1)) +
          pmfShannonEntropyReal (μ.map fun z ↦ (z.2.2, z.1.2, z.2.1)) -
          pmfShannonEntropyReal (μ.map fun z ↦ (z.1.2, z.2.1)) -
          pmfShannonEntropyReal μ) := by rfl

/-- Single-letter expected distortion $\mathbb{E}[d_1(X, g_1(W))]$ at the uninformed decoder. -/
def hbExpectedDistortion1 {X Y W U Xhat₁ : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (d₁ : X → Xhat₁ → ℝ) (g₁ : W → Xhat₁) : ℝ :=
  ∑ z : (X × Y) × (W × U), (hbJointPMF pXY κ z).toReal * d₁ z.1.1 (g₁ z.2.1)

/-- Definitional unfolding of `hbExpectedDistortion1`. -/
lemma hbExpectedDistortion1_def {X Y W U Xhat₁ : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (d₁ : X → Xhat₁ → ℝ) (g₁ : W → Xhat₁) :
    hbExpectedDistortion1 pXY κ d₁ g₁ =
      ∑ z : (X × Y) × (W × U), (hbJointPMF pXY κ z).toReal * d₁ z.1.1 (g₁ z.2.1) := by rfl

/-- Single-letter expected distortion $\mathbb{E}[d_2(X, g_2(W, U, Y))]$ at the
side-information-informed decoder. -/
def hbExpectedDistortion2 {X Y W U Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (d₂ : X → Xhat₂ → ℝ)
    (g₂ : W → U → Y → Xhat₂) : ℝ :=
  ∑ z : (X × Y) × (W × U), (hbJointPMF pXY κ z).toReal * d₂ z.1.1 (g₂ z.2.1 z.2.2 z.1.2)

/-- Definitional unfolding of `hbExpectedDistortion2`. -/
lemma hbExpectedDistortion2_def {X Y W U Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (d₂ : X → Xhat₂ → ℝ)
    (g₂ : W → U → Y → Xhat₂) :
    hbExpectedDistortion2 pXY κ d₂ g₂ =
      ∑ z : (X × Y) × (W × U),
        (hbJointPMF pXY κ z).toReal * d₂ z.1.1 (g₂ z.2.1 z.2.2 z.1.2) := by rfl

/-- Single-letter Heegard–Berger admissibility of a test channel `κ` and single-letter decoders
`g₁`, `g₂` at distortion thresholds `(D₁, D₂)`. -/
def IsHBAdmissible {X Y W U Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ)
    (κ : X → PMF (W × U)) (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) : Prop :=
  hbExpectedDistortion1 pXY κ d₁ g₁ ≤ D₁ ∧ hbExpectedDistortion2 pXY κ d₂ g₂ ≤ D₂

/-- Definitional unfolding of `IsHBAdmissible`. -/
lemma isHBAdmissible_def {X Y W U Xhat₁ Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ)
    (κ : X → PMF (W × U)) (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) :
    IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂ =
      (hbExpectedDistortion1 pXY κ d₁ g₁ ≤ D₁ ∧ hbExpectedDistortion2 pXY κ d₂ g₂ ≤ D₂) := by rfl

/-- Equivalence characterization of `IsHBAdmissible`. -/
@[simp, grind =]
theorem isHBAdmissible_iff {X Y W U Xhat₁ Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    {κ : X → PMF (W × U)} {g₁ : W → Xhat₁} {g₂ : W → U → Y → Xhat₂} :
    IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂ ↔
      hbExpectedDistortion1 pXY κ d₁ g₁ ≤ D₁ ∧
        hbExpectedDistortion2 pXY κ d₂ g₂ ≤ D₂ := by rfl

/-- Set of single-letter Heegard–Berger rates achieved by admissible finite nonempty auxiliary
alphabets `Fin (kW + 1)` and `Fin (kU + 1)`. -/
def hbFeasibleRates {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (kW kU : ℕ) (κ : X → PMF (Fin (kW + 1) × Fin (kU + 1)))
    (g₁ : Fin (kW + 1) → Xhat₁) (g₂ : Fin (kW + 1) → Fin (kU + 1) → Y → Xhat₂),
    IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂ ∧ r = hbChannelRateNat pXY κ}

/-- Definitional unfolding of `hbFeasibleRates`. -/
lemma hbFeasibleRates_def {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) :
    hbFeasibleRates pXY d₁ d₂ D₁ D₂ =
      {r : ℝ | ∃ (kW kU : ℕ) (κ : X → PMF (Fin (kW + 1) × Fin (kU + 1)))
        (g₁ : Fin (kW + 1) → Xhat₁) (g₂ : Fin (kW + 1) → Fin (kU + 1) → Y → Xhat₂),
        IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂ ∧ r = hbChannelRateNat pXY κ} := by rfl

/-- Membership characterization for `hbFeasibleRates`. -/
@[simp, grind =]
theorem mem_hbFeasibleRates_iff {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ r : ℝ} :
    r ∈ hbFeasibleRates pXY d₁ d₂ D₁ D₂ ↔
      ∃ (kW kU : ℕ) (κ : X → PMF (Fin (kW + 1) × Fin (kU + 1)))
        (g₁ : Fin (kW + 1) → Xhat₁) (g₂ : Fin (kW + 1) → Fin (kU + 1) → Y → Xhat₂),
        IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂ ∧ r = hbChannelRateNat pXY κ := by rfl

/-- Single-letter Heegard–Berger information rate-distortion function
$R_{\mathrm{HB}}(D_1, D_2) = \inf \mathcal{R}_{\mathrm{HB}}(D_1, D_2)$. -/
def hbInfoRateDistortion {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) : ℝ :=
  sInf (hbFeasibleRates pXY d₁ d₂ D₁ D₂)

/-- Definitional unfolding of `hbInfoRateDistortion`. -/
lemma hbInfoRateDistortion_def {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) :
    hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ = sInf (hbFeasibleRates pXY d₁ d₂ D₁ D₂) := by rfl

end SingleLetterDefinitions

/-! ### Measure-theoretic bridge, nonnegativity, invariance, and monotonicity -/

section RateProperties

private lemma shannonEntropyRVReal_toMeasure_eq {Ω α : Type*}
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF Ω) {f : Ω → α} (hf : Measurable f) :
    shannonEntropyRVReal f μ.toMeasure = pmfShannonEntropyReal (μ.map f) := by
  rw [shannonEntropyRVReal_def, μ.toMeasure_map f hf, shannonEntropyReal_toMeasure]

/-- Bridge between the discrete entropy formula `hbChannelRateNat pXY κ` and the measure-theoretic
mutual-information sum $I(X; W) + I(X; U \mid Y, W)$ under `(hbJointPMF pXY κ).toMeasure` on finite
measurable singleton spaces. -/
theorem hbChannelRateNat_eq_mutualInfoRV_add_condMutualInfoRVReal
    {X Y W U : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    hbChannelRateNat pXY κ =
      (mutualInfoRV (fun z ↦ z.1.1) (fun z ↦ z.2.1) (hbJointPMF pXY κ).toMeasure).toReal +
        condMutualInfoRVReal (fun z ↦ z.1.1) (fun z ↦ z.2.2) (fun z ↦ (z.1.2, z.2.1))
          (hbJointPMF pXY κ).toMeasure := by
  set μ := hbJointPMF pXY κ
  have hfX : Measurable (fun z : (X × Y) × (W × U) ↦ z.1.1) := measurable_fst.fst
  have hfY : Measurable (fun z : (X × Y) × (W × U) ↦ z.1.2) := measurable_fst.snd
  have hfW : Measurable (fun z : (X × Y) × (W × U) ↦ z.2.1) := measurable_snd.fst
  have hfU : Measurable (fun z : (X × Y) × (W × U) ↦ z.2.2) := measurable_snd.snd
  have hfYW : Measurable (fun z : (X × Y) × (W × U) ↦ (z.1.2, z.2.1)) := hfY.prodMk hfW
  rw [toReal_mutualInfoRV_eq_add_sub_joint hfX.aemeasurable hfW.aemeasurable,
    condMutualInfoRVReal_eq_joint hfX.aemeasurable hfU.aemeasurable hfYW.aemeasurable,
    shannonEntropyRVReal_toMeasure_eq μ hfX,
    shannonEntropyRVReal_toMeasure_eq μ hfW,
    shannonEntropyRVReal_toMeasure_eq μ (hfX.prodMk hfW),
    shannonEntropyRVReal_toMeasure_eq μ (hfX.prodMk hfYW),
    shannonEntropyRVReal_toMeasure_eq μ (hfU.prodMk hfYW),
    shannonEntropyRVReal_toMeasure_eq μ ((hfX.prodMk hfU).prodMk hfYW),
    shannonEntropyRVReal_toMeasure_eq μ hfYW]
  have hperm :
      pmfShannonEntropyReal (μ.map fun z ↦ ((z.1.1, z.2.2), (z.1.2, z.2.1))) =
        pmfShannonEntropyReal μ := by
    refine (pmfShannonEntropyReal_map_eq_iff μ _).2 (Function.Injective.injOn ?_)
    rintro ⟨⟨x₁, y₁⟩, ⟨w₁, u₁⟩⟩ ⟨⟨x₂, y₂⟩, ⟨w₂, u₂⟩⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.2.2, h.1.2⟩⟩
  rw [hperm, hbChannelRateNat_def]
  ring

private lemma hbChannelRateNat_nonneg_of_measurable
    {X Y W U : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    0 ≤ hbChannelRateNat pXY κ := by
  rw [hbChannelRateNat_eq_mutualInfoRV_add_condMutualInfoRVReal]
  exact add_nonneg ENNReal.toReal_nonneg
    (condMutualInfoRVReal_nonneg measurable_fst.fst.aemeasurable
      measurable_snd.snd.aemeasurable
      (measurable_fst.snd.prodMk measurable_snd.fst).aemeasurable)

private lemma top_measurableSingletonClass (α : Type*) :
    @MeasurableSingletonClass α (⊤ : MeasurableSpace α) :=
  @MeasurableSingletonClass.mk α ⊤ fun _ ↦ trivial

/-- Nonnegativity of the single-letter Heegard–Berger rate: `0 ≤ hbChannelRateNat pXY κ`. -/
theorem hbChannelRateNat_nonneg
    {X Y W U : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) :
    0 ≤ hbChannelRateNat pXY κ :=
  @hbChannelRateNat_nonneg_of_measurable X Y W U _ _ _ _
    ⊤ (top_measurableSingletonClass X) ⊤ (top_measurableSingletonClass Y)
    ⊤ (top_measurableSingletonClass W) ⊤ (top_measurableSingletonClass U) pXY κ

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    rw [ite_eq_right_iff.mpr]
    intro hab
    exact False.elim (ha (e.injective (by simpa using hab.symm)))

private lemma pmfShannonEntropyReal_map_comp_inj {α β γ : Type*} [Fintype β] [Fintype γ]
    (μ : PMF α) (h : α → γ) (f : α → β) {g : β → γ} (hh : h = g ∘ f)
    (hg : Function.Injective g) :
    pmfShannonEntropyReal (μ.map h) = pmfShannonEntropyReal (μ.map f) := by
  rw [hh, ← PMF.map_comp]
  exact (pmfShannonEntropyReal_map_eq_iff _ _).2 hg.injOn

/-- A constant Dirac auxiliary channel `fun _ ↦ PMF.pure (w₀, u₀)` has zero single-letter
Heegard–Berger rate. -/
@[simp]
theorem hbChannelRateNat_pure
    {X Y W U : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (w₀ : W) (u₀ : U) :
    hbChannelRateNat pXY (fun _ ↦ PMF.pure (w₀, u₀)) = 0 := by
  have hμ : hbJointPMF pXY (fun _ ↦ PMF.pure (w₀, u₀)) = pXY.map (fun xy ↦ (xy, (w₀, u₀))) := by
    classical
    ext ⟨xy₀, wu₀⟩
    rw [hbJointPMF_apply, PMF.map_apply, tsum_eq_single xy₀]
    · by_cases hwu : wu₀ = (w₀, u₀) <;> simp [PMF.pure_apply, hwu]
    · intro xy hxy; simp [Prod.ext_iff, Ne.symm hxy]
  rw [hbChannelRateNat_def]
  dsimp only
  rw [hμ]
  simp only [PMF.map_comp]
  have hW : (pXY.map ((fun z : (X × Y) × (W × U) ↦ z.2.1) ∘ fun xy ↦ (xy, (w₀, u₀)))) =
      PMF.pure w₀ := by
    classical
    ext w
    rw [PMF.map_apply, PMF.pure_apply]
    simp only [Function.comp_apply]
    by_cases hw : w = w₀
    · subst hw; simp only [↓reduceIte]; exact pXY.tsum_coe
    · simp [hw]
  have hXW := pmfShannonEntropyReal_map_comp_inj pXY
    ((fun z : (X × Y) × (W × U) ↦ (z.1.1, z.2.1)) ∘ fun xy ↦ (xy, (w₀, u₀)))
    ((fun z : (X × Y) × (W × U) ↦ z.1.1) ∘ fun xy ↦ (xy, (w₀, u₀)))
    (g := fun x : X ↦ (x, w₀)) rfl (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hXYW : pmfShannonEntropyReal
      (pXY.map
        ((fun z : (X × Y) × (W × U) ↦ (z.1.1, z.1.2, z.2.1)) ∘ fun xy ↦ (xy, (w₀, u₀)))) =
      pmfShannonEntropyReal pXY :=
    (pmfShannonEntropyReal_map_eq_iff pXY _).2 (Function.Injective.injOn <| by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      simp only [Function.comp_apply, Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.1⟩)
  have hUYW := pmfShannonEntropyReal_map_comp_inj pXY
    ((fun z : (X × Y) × (W × U) ↦ (z.2.2, z.1.2, z.2.1)) ∘ fun xy ↦ (xy, (w₀, u₀)))
    ((fun z : (X × Y) × (W × U) ↦ (z.1.2, z.2.1)) ∘ fun xy ↦ (xy, (w₀, u₀)))
    (g := fun yw : Y × W ↦ (u₀, yw)) rfl (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hXYWU : pmfShannonEntropyReal (pXY.map fun xy : X × Y ↦ (xy, (w₀, u₀))) =
      pmfShannonEntropyReal pXY :=
    (pmfShannonEntropyReal_map_eq_iff pXY _).2
      (Function.Injective.injOn fun _ _ h ↦ (Prod.mk.inj h).1)
  rw [hW, pmfShannonEntropyReal_pure, hXW, hXYW, hUYW, hXYWU]
  ring

/-- Invariance of `hbChannelRateNat` under bijections `eW : W ≃ W'` and `eU : U ≃ U'` of the
auxiliary alphabets. -/
theorem hbChannelRateNat_map_equiv
    {X Y W U W' U' : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Fintype U] [Fintype W'] [Fintype U']
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (eW : W ≃ W') (eU : U ≃ U') :
    hbChannelRateNat pXY (fun x ↦ (κ x).map (Prod.map eW eU)) = hbChannelRateNat pXY κ := by
  let eWU : (W × U) ≃ (W' × U') := eW.prodCongr eU
  let eZ : ((X × Y) × (W × U)) ≃ ((X × Y) × (W' × U')) := (Equiv.refl (X × Y)).prodCongr eWU
  have hμ : hbJointPMF pXY (fun x ↦ (κ x).map (Prod.map eW eU)) =
      (hbJointPMF pXY κ).map (Prod.map id (Prod.map eW eU)) := by
    ext z'
    change hbJointPMF pXY (fun x ↦ (κ x).map eWU) z' = (hbJointPMF pXY κ).map eZ z'
    rw [pmf_map_equiv_apply, hbJointPMF_apply, hbJointPMF_apply, pmf_map_equiv_apply]
    rfl
  set μ := hbJointPMF pXY κ
  rw [hbChannelRateNat_def, hbChannelRateNat_def]
  dsimp only
  rw [hμ]
  simp only [PMF.map_comp]
  have h1 : ((fun z : (X × Y) × (W' × U') ↦ z.1.1) ∘ Prod.map id (Prod.map eW eU)) =
      fun z : (X × Y) × (W × U) ↦ z.1.1 := rfl
  have h2 := pmfShannonEntropyReal_map_comp_inj μ
    ((fun z : (X × Y) × (W' × U') ↦ z.2.1) ∘ Prod.map id (Prod.map eW eU))
    (fun z : (X × Y) × (W × U) ↦ z.2.1) rfl eW.injective
  have h3 := pmfShannonEntropyReal_map_comp_inj μ
    ((fun z : (X × Y) × (W' × U') ↦ (z.1.1, z.2.1)) ∘ Prod.map id (Prod.map eW eU))
    (fun z : (X × Y) × (W × U) ↦ (z.1.1, z.2.1)) rfl
    (Function.injective_id.prodMap eW.injective)
  have h4 := pmfShannonEntropyReal_map_comp_inj μ
    ((fun z : (X × Y) × (W' × U') ↦ (z.1.1, z.1.2, z.2.1)) ∘ Prod.map id (Prod.map eW eU))
    (fun z : (X × Y) × (W × U) ↦ (z.1.1, z.1.2, z.2.1)) rfl
    (Function.injective_id.prodMap (Function.injective_id.prodMap eW.injective))
  have h5 := pmfShannonEntropyReal_map_comp_inj μ
    ((fun z : (X × Y) × (W' × U') ↦ (z.2.2, z.1.2, z.2.1)) ∘ Prod.map id (Prod.map eW eU))
    (fun z : (X × Y) × (W × U) ↦ (z.2.2, z.1.2, z.2.1)) rfl
    (eU.injective.prodMap (Function.injective_id.prodMap eW.injective))
  have h6 := pmfShannonEntropyReal_map_comp_inj μ
    ((fun z : (X × Y) × (W' × U') ↦ (z.1.2, z.2.1)) ∘ Prod.map id (Prod.map eW eU))
    (fun z : (X × Y) × (W × U) ↦ (z.1.2, z.2.1)) rfl
    (Function.injective_id.prodMap eW.injective)
  have h7 : pmfShannonEntropyReal (μ.map (Prod.map id (Prod.map eW eU))) =
      pmfShannonEntropyReal μ :=
    (pmfShannonEntropyReal_map_eq_iff _ _).2
      (Function.injective_id.prodMap (eW.injective.prodMap eU.injective)).injOn
  rw [h1, h2, h3, h4, h5, h6, h7]

private lemma bddBelow_hbFeasibleRates {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) :
    BddBelow (hbFeasibleRates pXY d₁ d₂ D₁ D₂) :=
  ⟨0, by rintro _ ⟨_, _, κ, _, _, _, rfl⟩; exact hbChannelRateNat_nonneg pXY κ⟩

/-- Nonnegativity of the single-letter Heegard–Berger information rate-distortion function. -/
theorem hbInfoRateDistortion_nonneg {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) :
    0 ≤ hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ := by
  rw [hbInfoRateDistortion_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, κ, _, _, _, hr⟩ ↦ hr ▸ hbChannelRateNat_nonneg pXY κ

/-- Every single-letter admissible tuple `(κ, g₁, g₂)` on arbitrary finite nonempty auxiliary
alphabets `W` and `U` bounds `hbInfoRateDistortion pXY d₁ d₂ D₁ D₂` from above by
`hbChannelRateNat pXY κ`. -/
theorem hbInfoRateDistortion_le_of_isHBAdmissible
    {X Y W U Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype W] [Nonempty W] [Fintype U] [Nonempty U]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    {κ : X → PMF (W × U)} {g₁ : W → Xhat₁} {g₂ : W → U → Y → Xhat₂}
    (hadm : IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂) :
    hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ ≤ hbChannelRateNat pXY κ := by
  let kW : ℕ := Fintype.card W - 1
  let kU : ℕ := Fintype.card U - 1
  have hkW : Fintype.card W = kW + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  have hkU : Fintype.card U = kU + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let eW : W ≃ Fin (kW + 1) := (Fintype.equivFin W).trans (finCongr hkW)
  let eU : U ≃ Fin (kU + 1) := (Fintype.equivFin U).trans (finCongr hkU)
  let κ' : X → PMF (Fin (kW + 1) × Fin (kU + 1)) := fun x ↦ (κ x).map (Prod.map eW eU)
  let g₁' : Fin (kW + 1) → Xhat₁ := fun w' ↦ g₁ (eW.symm w')
  let g₂' : Fin (kW + 1) → Fin (kU + 1) → Y → Xhat₂ :=
    fun w' u' y ↦ g₂ (eW.symm w') (eU.symm u') y
  have hmap_apply : ∀ (x : X) (w : W) (u : U), κ' x (eW w, eU u) = κ x (w, u) := fun x w u ↦ by
    change (κ x).map (eW.prodCongr eU) ((eW.prodCongr eU) (w, u)) = κ x (w, u)
    rw [pmf_map_equiv_apply, Equiv.symm_apply_apply]
  let eAll : ((X × Y) × (W × U)) ≃ ((X × Y) × (Fin (kW + 1) × Fin (kU + 1))) :=
    (Equiv.refl (X × Y)).prodCongr (eW.prodCongr eU)
  have hd1 : hbExpectedDistortion1 pXY κ' d₁ g₁' = hbExpectedDistortion1 pXY κ d₁ g₁ := by
    rw [hbExpectedDistortion1_def, ← eAll.sum_comp, hbExpectedDistortion1_def]
    refine Finset.sum_congr rfl ?_
    rintro ⟨⟨x, y⟩, ⟨w, u⟩⟩ _
    simp [eAll, g₁', hmap_apply]
  have hd2 : hbExpectedDistortion2 pXY κ' d₂ g₂' = hbExpectedDistortion2 pXY κ d₂ g₂ := by
    rw [hbExpectedDistortion2_def, ← eAll.sum_comp, hbExpectedDistortion2_def]
    refine Finset.sum_congr rfl ?_
    rintro ⟨⟨x, y⟩, ⟨w, u⟩⟩ _
    simp [eAll, g₂', hmap_apply]
  rw [hbInfoRateDistortion_def]
  refine csInf_le (bddBelow_hbFeasibleRates pXY d₁ d₂ D₁ D₂) ?_
  rw [mem_hbFeasibleRates_iff]
  refine ⟨kW, kU, κ', g₁', g₂', ?_, (hbChannelRateNat_map_equiv pXY κ eW eU).symm⟩
  rw [isHBAdmissible_iff, hd1, hd2]
  exact isHBAdmissible_iff.mp hadm

/-- Antitonicity of `hbInfoRateDistortion` in the distortion thresholds `(D₁, D₂)` on its feasible
domain. -/
theorem hbInfoRateDistortion_anti {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ}
    {D₁ D₂ D₁' D₂' : ℝ} (hne : (hbFeasibleRates pXY d₁ d₂ D₁ D₂).Nonempty)
    (hD₁ : D₁ ≤ D₁') (hD₂ : D₂ ≤ D₂') :
    hbInfoRateDistortion pXY d₁ d₂ D₁' D₂' ≤ hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ := by
  rw [hbInfoRateDistortion_def, hbInfoRateDistortion_def]
  refine csInf_le_csInf (bddBelow_hbFeasibleRates pXY d₁ d₂ D₁' D₂') hne ?_
  rintro r ⟨kW, kU, κ, g₁, g₂, hadm, hr⟩
  rw [isHBAdmissible_iff] at hadm
  exact ⟨kW, kU, κ, g₁, g₂, isHBAdmissible_iff.mpr ⟨hadm.1.trans hD₁, hadm.2.trans hD₂⟩, hr⟩

/-- Every operationally achievable Heegard–Berger rate is nonnegative. -/
theorem IsHBAchievableRate.nonneg {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ R : ℝ}
    (hR : IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R) : 0 ≤ R := by
  by_contra! hlt
  rw [isHBAchievableRate_def] at hR
  obtain ⟨n, M, hn, hM, _, hrate, _, _⟩ := hR (-R / 2) (by linarith)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hM
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn : 0 ≤ Real.log (M : ℝ) / (n : ℝ) := div_nonneg (Real.log_nonneg hM1) hn0
  linarith

/-- Nonnegativity of the operational Heegard–Berger rate-distortion function. -/
theorem hbOperationalRateDistortion_nonneg {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ) :
    0 ≤ hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ := by
  rw [hbOperationalRateDistortion_def]
  exact Real.sInf_nonneg fun _ hR ↦ hR.nonneg

/-- Antitonicity of `hbOperationalRateDistortion` in the distortion thresholds `(D₁, D₂)` whenever
at least one rate is achievable at `(D₁, D₂)`. -/
theorem hbOperationalRateDistortion_anti {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ}
    {D₁ D₂ D₁' D₂' : ℝ}
    (hne : {R : ℝ | IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R}.Nonempty)
    (hD₁ : D₁ ≤ D₁') (hD₂ : D₂ ≤ D₂') :
    hbOperationalRateDistortion pXY d₁ d₂ D₁' D₂' ≤
      hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ := by
  rw [hbOperationalRateDistortion_def, hbOperationalRateDistortion_def]
  refine csInf_le_csInf ⟨0, fun _ hR ↦ hR.nonneg⟩ hne ?_
  intro R hR
  rw [Set.mem_ofPred_eq, isHBAchievableRate_def] at hR ⊢
  intro ε hε
  obtain ⟨n, M, hn, hM, C, hrate, hd1, hd2⟩ := hR ε hε
  exact ⟨n, M, hn, hM, C, hrate, by linarith, by linarith⟩

end RateProperties

/-! ### Minimum distortion thresholds and feasibility -/

section DistortionThresholds

private lemma map_fst_toReal_apply {X Y : Type*} [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    (pXY.map Prod.fst x).toReal = ∑ y : Y, (pXY (x, y)).toReal := by
  rw [pXY.map_fst_apply_fintype x, ENNReal.toReal_sum fun y _ ↦ pXY.apply_ne_top (x, y)]

private lemma sum_hbJointPMF_toReal_mul_fst {X Y W U : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (φ : X → ℝ) :
    ∑ z : (X × Y) × (W × U), (hbJointPMF pXY κ z).toReal * φ z.1.1 =
      ∑ x : X, (pXY.map Prod.fst x).toReal * φ x := by
  rw [Fintype.sum_prod_type]
  simp_rw [hbJointPMF_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
  have hκ : ∀ x : X, ∑ wu : W × U, (κ x wu).toReal * φ x = φ x := fun x ↦ by
    rw [← Finset.sum_mul, (κ x).sum_toReal_eq_one, one_mul]
  simp_rw [hκ]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_fst_toReal_apply, Finset.sum_mul]

private lemma sum_pi_toReal_mul_fst {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (pXY : PMF (X × Y)) (φ : X → ℝ) (i : Fin n) :
    ∑ z : Fin n → X × Y,
      ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal * φ (z i).1 =
        ∑ x : X, (pXY.map Prod.fst x).toReal * φ x := by
  let f : Fin n → X × Y → ℝ :=
    fun j xy ↦ (pXY xy).toReal * if j = i then φ xy.1 else 1
  have hprod : ∀ z : Fin n → X × Y,
      ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal * φ (z i).1 = ∏ j : Fin n, f j (z j) := by
    intro z
    dsimp only [f]
    rw [Finset.prod_mul_distrib, PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_ite_eq']
    simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum f]
  have hfactor : ∀ j : Fin n,
      (∑ xy : X × Y, f j xy) =
        if j = i then ∑ x : X, (pXY.map Prod.fst x).toReal * φ x else 1 := by
    intro j
    dsimp only [f]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_fst_toReal_apply, Finset.sum_mul]
    · simp [hji, pXY.sum_toReal_eq_one]
  simp_rw [hfactor]
  simp

/-- Minimum pointwise expected distortion never exceeds best constant-reconstruction distortion:
`minExpectedDistortion pX d ≤ constMinDistortion pX d`. -/
theorem minExpectedDistortion_le_constMinDistortion
    {X Xhat : Type*} [Fintype X] [Fintype Xhat] [Nonempty Xhat]
    (pX : PMF X) (d : X → Xhat → ℝ) :
    minExpectedDistortion pX d ≤ constMinDistortion pX d := by
  rw [minExpectedDistortion_def, constMinDistortion_def]
  refine Finset.le_inf' Finset.univ_nonempty _ fun xh _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le (d x) (Finset.mem_univ xh))
    ENNReal.toReal_nonneg

/-- Single-letter uninformed expected distortion is bounded below by `minExpectedDistortion`. -/
theorem minExpectedDistortion_le_hbExpectedDistortion1
    {X Y W U Xhat₁ : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    [Fintype Xhat₁] [Nonempty Xhat₁]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (d₁ : X → Xhat₁ → ℝ) (g₁ : W → Xhat₁) :
    minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ hbExpectedDistortion1 pXY κ d₁ g₁ := by
  rw [minExpectedDistortion_def, ← sum_hbJointPMF_toReal_mul_fst pXY κ, hbExpectedDistortion1_def]
  refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact Finset.inf'_le (d₁ z.1.1) (Finset.mem_univ (g₁ z.2.1))

/-- Single-letter informed expected distortion is bounded below by `minExpectedDistortion`. -/
theorem minExpectedDistortion_le_hbExpectedDistortion2
    {X Y W U Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]
    [Fintype Xhat₂] [Nonempty Xhat₂]
    (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (d₂ : X → Xhat₂ → ℝ)
    (g₂ : W → U → Y → Xhat₂) :
    minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ hbExpectedDistortion2 pXY κ d₂ g₂ := by
  rw [minExpectedDistortion_def, ← sum_hbJointPMF_toReal_mul_fst pXY κ, hbExpectedDistortion2_def]
  refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact Finset.inf'_le (d₂ z.1.1) (Finset.mem_univ (g₂ z.2.1 z.2.2 z.1.2))

private lemma minExpectedDistortion_le_block_avg {X Y Xhat : Type*}
    [Fintype X] [Fintype Y] [Fintype Xhat] [Nonempty Xhat] {n : ℕ} (hn : 0 < n)
    (pXY : PMF (X × Y)) (d : X → Xhat → ℝ) (dec : (Fin n → X × Y) → Fin n → Xhat) :
    minExpectedDistortion (pXY.map Prod.fst) d ≤
      ∑ z : Fin n → X × Y,
        ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, d (z i).1 (dec z i)) := by
  let m : X → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty (d x)
  have hle : ∑ z : Fin n → X × Y,
        ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal * ((n : ℝ)⁻¹ * ∑ i : Fin n, m (z i).1) ≤
      ∑ z : Fin n → X × Y,
        ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, d (z i).1 (dec z i)) :=
    Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ Finset.inf'_le (d (z i).1) (Finset.mem_univ _))
        (inv_nonneg.mpr (Nat.cast_nonneg n)))
      ENNReal.toReal_nonneg
  refine le_trans ?_ hle
  have hstep : ∀ z : Fin n → X × Y,
      ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal * ((n : ℝ)⁻¹ * ∑ i : Fin n, m (z i).1) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((PMF.pi (fun _ : Fin n ↦ pXY)) z).toReal * m (z i).1 :=
    fun _ ↦ by rw [mul_left_comm, Finset.mul_sum]
  simp_rw [hstep]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_pi_toReal_mul_fst pXY m]
  dsimp only [m]
  simp_rw [← minExpectedDistortion_def]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- For any positive blocklength `0 < n`, the uninformed block distortion `hbBlockDistortion1` is
bounded below by `minExpectedDistortion (pXY.map Prod.fst) d₁`. -/
theorem minExpectedDistortion_le_hbBlockDistortion1
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype Xhat₁] [Nonempty Xhat₁]
    {n M : ℕ} (hn : 0 < n) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) :
    minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ hbBlockDistortion1 pXY d₁ C := by
  rw [hbBlockDistortion1_def]
  exact minExpectedDistortion_le_block_avg hn pXY d₁ _

/-- For any positive blocklength `0 < n`, the side-information-informed block distortion
`hbBlockDistortion2` is bounded below by `minExpectedDistortion (pXY.map Prod.fst) d₂`. -/
theorem minExpectedDistortion_le_hbBlockDistortion2
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype Xhat₂] [Nonempty Xhat₂]
    {n M : ℕ} (hn : 0 < n) (pXY : PMF (X × Y)) (d₂ : X → Xhat₂ → ℝ)
    (C : HBBlockCode X Y Xhat₁ Xhat₂ n M) :
    minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ hbBlockDistortion2 pXY d₂ C := by
  rw [hbBlockDistortion2_def]
  exact minExpectedDistortion_le_block_avg hn pXY d₂ _

/-- No rate `R` is operationally achievable when `D₁ < minExpectedDistortion (pXY.map Prod.fst) d₁`.
-/
theorem not_isHBAchievableRate_of_lt_minExpectedDistortion1
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype Xhat₁] [Nonempty Xhat₁]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ R : ℝ}
    (hD₁ : D₁ < minExpectedDistortion (pXY.map Prod.fst) d₁) :
    ¬ IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R := by
  intro hR
  rw [isHBAchievableRate_def] at hR
  obtain ⟨n, _, hn, _, C, _, hd1, _⟩ :=
    hR ((minExpectedDistortion (pXY.map Prod.fst) d₁ - D₁) / 2) (by linarith)
  linarith [minExpectedDistortion_le_hbBlockDistortion1 hn pXY d₁ C]

/-- No rate `R` is operationally achievable when `D₂ < minExpectedDistortion (pXY.map Prod.fst) d₂`.
-/
theorem not_isHBAchievableRate_of_lt_minExpectedDistortion2
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype Xhat₂] [Nonempty Xhat₂]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ R : ℝ}
    (hD₂ : D₂ < minExpectedDistortion (pXY.map Prod.fst) d₂) :
    ¬ IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R := by
  intro hR
  rw [isHBAchievableRate_def] at hR
  obtain ⟨n, _, hn, _, C, _, _, hd2⟩ :=
    hR ((minExpectedDistortion (pXY.map Prod.fst) d₂ - D₂) / 2) (by linarith)
  linarith [minExpectedDistortion_le_hbBlockDistortion2 hn pXY d₂ C]

/-- The single-letter feasible rate set `hbFeasibleRates` is empty whenever
`D₁ < minExpectedDistortion (pXY.map Prod.fst) d₁`. -/
theorem hbFeasibleRates_eq_empty_of_lt_minExpectedDistortion1
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype Xhat₁] [Nonempty Xhat₁]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    (hD₁ : D₁ < minExpectedDistortion (pXY.map Prod.fst) d₁) :
    hbFeasibleRates pXY d₁ d₂ D₁ D₂ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro r ⟨_, _, κ, g₁, _, hadm, _⟩
  rw [isHBAdmissible_iff] at hadm
  linarith [minExpectedDistortion_le_hbExpectedDistortion1 pXY κ d₁ g₁, hadm.1]

/-- The single-letter feasible rate set `hbFeasibleRates` is empty whenever
`D₂ < minExpectedDistortion (pXY.map Prod.fst) d₂`. -/
theorem hbFeasibleRates_eq_empty_of_lt_minExpectedDistortion2
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype Xhat₂] [Nonempty Xhat₂]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    (hD₂ : D₂ < minExpectedDistortion (pXY.map Prod.fst) d₂) :
    hbFeasibleRates pXY d₁ d₂ D₁ D₂ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro r ⟨_, _, κ, _, g₂, hadm, _⟩
  rw [isHBAdmissible_iff] at hadm
  linarith [minExpectedDistortion_le_hbExpectedDistortion2 pXY κ d₂ g₂, hadm.2]

/-- Whenever both distortion budgets meet or exceed `minExpectedDistortion`, the single-letter
feasible rate set `hbFeasibleRates pXY d₁ d₂ D₁ D₂` is nonempty. -/
theorem hbFeasibleRates_nonempty_of_minExpectedDistortion_le
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype Xhat₁] [Nonempty Xhat₁] [Fintype Xhat₂] [Nonempty Xhat₂]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    (hD₁ : minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ D₁)
    (hD₂ : minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ D₂) :
    (hbFeasibleRates pXY d₁ d₂ D₁ D₂).Nonempty := by
  have hneX : Nonempty X := ⟨pXY.support_nonempty.some.1⟩
  let kW : ℕ := Fintype.card X - 1
  have hkW : Fintype.card X = kW + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let eX : X ≃ Fin (kW + 1) := (Fintype.equivFin X).trans (finCongr hkW)
  choose xh₁ _ hxh₁ using fun x : X ↦ Finset.exists_mem_eq_inf' Finset.univ_nonempty (d₁ x)
  choose xh₂ _ hxh₂ using fun x : X ↦ Finset.exists_mem_eq_inf' Finset.univ_nonempty (d₂ x)
  let κ : X → PMF (Fin (kW + 1) × Fin 1) := fun x ↦ PMF.pure (eX x, 0)
  let g₁ : Fin (kW + 1) → Xhat₁ := fun w ↦ xh₁ (eX.symm w)
  let g₂ : Fin (kW + 1) → Fin 1 → Y → Xhat₂ := fun w _ _ ↦ xh₂ (eX.symm w)
  refine ⟨hbChannelRateNat pXY κ, kW, 0, κ, g₁, g₂, isHBAdmissible_iff.mpr ⟨?_, ?_⟩, rfl⟩
  · have heq : hbExpectedDistortion1 pXY κ d₁ g₁ =
        minExpectedDistortion (pXY.map Prod.fst) d₁ := by
      rw [hbExpectedDistortion1_def]
      have hterm : ∀ z : (X × Y) × (Fin (kW + 1) × Fin 1),
          (hbJointPMF pXY κ z).toReal * d₁ z.1.1 (g₁ z.2.1) =
            (hbJointPMF pXY κ z).toReal * Finset.univ.inf' Finset.univ_nonempty (d₁ z.1.1) := by
        rintro ⟨⟨x, y⟩, ⟨w, u⟩⟩
        by_cases hw : (w, u) = (eX x, 0)
        · cases hw
          simp [g₁, hxh₁]
        · have h0 : κ x (w, u) = 0 := by simp [κ, PMF.pure_apply, hw]
          simp [hbJointPMF_apply, h0]
      simp_rw [hterm]
      rw [sum_hbJointPMF_toReal_mul_fst pXY κ
          (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (d₁ x)),
        minExpectedDistortion_def]
    exact heq.trans_le hD₁
  · have heq : hbExpectedDistortion2 pXY κ d₂ g₂ =
        minExpectedDistortion (pXY.map Prod.fst) d₂ := by
      rw [hbExpectedDistortion2_def]
      have hterm : ∀ z : (X × Y) × (Fin (kW + 1) × Fin 1),
          (hbJointPMF pXY κ z).toReal * d₂ z.1.1 (g₂ z.2.1 z.2.2 z.1.2) =
            (hbJointPMF pXY κ z).toReal * Finset.univ.inf' Finset.univ_nonempty (d₂ z.1.1) := by
        rintro ⟨⟨x, y⟩, ⟨w, u⟩⟩
        by_cases hw : (w, u) = (eX x, 0)
        · cases hw
          simp [g₂, hxh₂]
        · have h0 : κ x (w, u) = 0 := by simp [κ, PMF.pure_apply, hw]
          simp [hbJointPMF_apply, h0]
      simp_rw [hterm]
      rw [sum_hbJointPMF_toReal_mul_fst pXY κ
          (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (d₂ x)),
        minExpectedDistortion_def]
    exact heq.trans_le hD₂

/-! ### Zero-rate characterization under constant reconstructions -/

/-- Whenever both distortion thresholds meet or exceed `constMinDistortion`, rate `0` is
operationally achievable via a single-codeword (`M = 1`) blocklength-`1` constant code. -/
theorem isHBAchievableRate_zero_of_constMinDistortion_le
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype Xhat₁] [Nonempty Xhat₁] [Fintype Xhat₂] [Nonempty Xhat₂]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    (hD₁ : constMinDistortion (pXY.map Prod.fst) d₁ ≤ D₁)
    (hD₂ : constMinDistortion (pXY.map Prod.fst) d₂ ≤ D₂) :
    IsHBAchievableRate pXY d₁ d₂ D₁ D₂ 0 := by
  obtain ⟨xh₁, _, hxh₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun xh : Xhat₁ ↦ ∑ x : X, (pXY.map Prod.fst x).toReal * d₁ x xh
  obtain ⟨xh₂, _, hxh₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun xh : Xhat₂ ↦ ∑ x : X, (pXY.map Prod.fst x).toReal * d₂ x xh
  rw [isHBAchievableRate_def]
  intro ε hε
  let C : HBBlockCode X Y Xhat₁ Xhat₂ 1 1 :=
    { encoder := fun _ ↦ 0
      decoder1 := fun _ _ ↦ xh₁
      decoder2 := fun _ _ _ ↦ xh₂ }
  refine ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one, C, ?_, ?_, ?_⟩
  · simp [hε.le]
  · have hb1 : hbBlockDistortion1 pXY d₁ C =
        ∑ x : X, (pXY.map Prod.fst x).toReal * d₁ x xh₁ := by
      rw [hbBlockDistortion1_def]
      simp only [C, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
      exact sum_pi_toReal_mul_fst pXY (fun x ↦ d₁ x xh₁) 0
    rw [hb1, ← hxh₁, ← constMinDistortion_def]
    linarith
  · have hb2 : hbBlockDistortion2 pXY d₂ C =
        ∑ x : X, (pXY.map Prod.fst x).toReal * d₂ x xh₂ := by
      rw [hbBlockDistortion2_def]
      simp only [C, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
      exact sum_pi_toReal_mul_fst pXY (fun x ↦ d₂ x xh₂) 0
    rw [hb2, ← hxh₂, ← constMinDistortion_def]
    linarith

/-- Whenever both distortion thresholds meet or exceed `constMinDistortion`, the operational
Heegard–Berger rate-distortion function vanishes:
`hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ = 0`. -/
theorem hbOperationalRateDistortion_eq_zero_of_constMinDistortion_le
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype Xhat₁] [Nonempty Xhat₁] [Fintype Xhat₂] [Nonempty Xhat₂]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    (hD₁ : constMinDistortion (pXY.map Prod.fst) d₁ ≤ D₁)
    (hD₂ : constMinDistortion (pXY.map Prod.fst) d₂ ≤ D₂) :
    hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ = 0 := by
  refine le_antisymm ?_ (hbOperationalRateDistortion_nonneg pXY d₁ d₂ D₁ D₂)
  rw [hbOperationalRateDistortion_def]
  exact csInf_le ⟨0, fun _ hR ↦ hR.nonneg⟩
    (isHBAchievableRate_zero_of_constMinDistortion_le hD₁ hD₂)

/-- Whenever both distortion thresholds meet or exceed `constMinDistortion`, `0` is the least
element of `hbFeasibleRates pXY d₁ d₂ D₁ D₂`. -/
theorem isLeast_hbFeasibleRates_zero_of_constMinDistortion_le
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype Xhat₁] [Nonempty Xhat₁] [Fintype Xhat₂] [Nonempty Xhat₂]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    (hD₁ : constMinDistortion (pXY.map Prod.fst) d₁ ≤ D₁)
    (hD₂ : constMinDistortion (pXY.map Prod.fst) d₂ ≤ D₂) :
    IsLeast (hbFeasibleRates pXY d₁ d₂ D₁ D₂) 0 := by
  obtain ⟨xh₁, _, hxh₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun xh : Xhat₁ ↦ ∑ x : X, (pXY.map Prod.fst x).toReal * d₁ x xh
  obtain ⟨xh₂, _, hxh₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun xh : Xhat₂ ↦ ∑ x : X, (pXY.map Prod.fst x).toReal * d₂ x xh
  refine ⟨?_, ?_⟩
  · rw [mem_hbFeasibleRates_iff]
    let κ : X → PMF (Fin 1 × Fin 1) := fun _ ↦ PMF.pure (0, 0)
    refine ⟨0, 0, κ, fun _ ↦ xh₁, fun _ _ _ ↦ xh₂, isHBAdmissible_iff.mpr ⟨?_, ?_⟩,
      (hbChannelRateNat_pure pXY 0 0).symm⟩
    · rw [hbExpectedDistortion1_def, sum_hbJointPMF_toReal_mul_fst pXY κ (fun x ↦ d₁ x xh₁),
        ← hxh₁, ← constMinDistortion_def]
      exact hD₁
    · rw [hbExpectedDistortion2_def, sum_hbJointPMF_toReal_mul_fst pXY κ (fun x ↦ d₂ x xh₂),
        ← hxh₂, ← constMinDistortion_def]
      exact hD₂
  · rintro _ ⟨_, _, κ, _, _, _, rfl⟩
    exact hbChannelRateNat_nonneg pXY κ

/-- Whenever both distortion thresholds meet or exceed `constMinDistortion`, the single-letter
Heegard–Berger information rate-distortion function vanishes:
`hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ = 0`. -/
theorem hbInfoRateDistortion_eq_zero_of_constMinDistortion_le
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype Xhat₁] [Nonempty Xhat₁] [Fintype Xhat₂] [Nonempty Xhat₂]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    (hD₁ : constMinDistortion (pXY.map Prod.fst) d₁ ≤ D₁)
    (hD₂ : constMinDistortion (pXY.map Prod.fst) d₂ ≤ D₂) :
    hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ = 0 := by
  rw [hbInfoRateDistortion_def]
  exact (isLeast_hbFeasibleRates_zero_of_constMinDistortion_le hD₁ hD₂).csInf_eq

end DistortionThresholds

end InformationTheory

end
