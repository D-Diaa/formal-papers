module

public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto
public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.RateDistortion.Duality

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Distortion-Rate Functions, Zero-Rate Formula, and Rate-Distortion Reciprocity

Single-letter discrete distortion-rate theory (both natural-base nats and base-$2$ bits) for
finite-alphabet memoryless sources, covering rate-constrained feasible channel sets, compact
simplex attainment for $R \ge 0$ and nonempty reconstruction alphabets, antitonicity and convexity
in the rate threshold $R$, the zero-rate characterization $D(p, d, 0) = \min_{y \in Y}
\sum_{x \in X} p(x)\, d(x, y)$ attained by a constant deterministic channel, Lagrangian minimizer
optimality, Galois sublevel reciprocity with `rateDistortion` and `erateDistortion`, and binary
Hamming benchmarks on `Bool`.

## Main declarations

- `InformationTheory.drFeasibleChannelsNat`, `InformationTheory.drFeasibleChannelsNat_def`,
  `InformationTheory.mem_drFeasibleChannelsNat_iff`, `InformationTheory.drFeasibleChannelsNat_mono`,
  `InformationTheory.channelMutualInfoNat_const_pure`,
  `InformationTheory.drFeasibleChannelsNat_nonempty`,
  `InformationTheory.drFeasibleChannelsNat_eq_empty_of_neg`,
  `InformationTheory.channelMix_mem_drFeasibleChannelsNat`,
  `InformationTheory.convex_drFeasibleChannelsNat`,
  `InformationTheory.drFeasibleChannels`, `InformationTheory.drFeasibleChannels_def`,
  `InformationTheory.mem_drFeasibleChannels_iff`,
  `InformationTheory.drFeasibleChannels_eq_drFeasibleChannelsNat_mul_log_two`,
  `InformationTheory.drFeasibleChannels_mono`,
  `InformationTheory.channelMutualInfo_const_pure`,
  `InformationTheory.drFeasibleChannels_nonempty`,
  `InformationTheory.drFeasibleChannels_eq_empty_of_neg`,
  `InformationTheory.channelMix_mem_drFeasibleChannels`,
  `InformationTheory.convex_drFeasibleChannels`.
- `InformationTheory.distortionRateNat`, `InformationTheory.distortionRateNat_def`,
  `InformationTheory.distortionRate`, `InformationTheory.distortionRate_def`,
  `InformationTheory.distortionRate_eq_distortionRateNat_mul_log_two`,
  `InformationTheory.bddBelow_image_expectedDistortion`,
  `InformationTheory.distortionRateNat_le_of_mem_drFeasibleChannelsNat`,
  `InformationTheory.distortionRate_le_of_mem_drFeasibleChannels`,
  `InformationTheory.distortionRateNat_nonneg`, `InformationTheory.distortionRate_nonneg`,
  `InformationTheory.distortionRateNat_anti`, `InformationTheory.distortionRate_anti`,
  `InformationTheory.distortionRateNat_attained`, `InformationTheory.distortionRate_attained`,
  `InformationTheory.distortionRateNat_mix_le`, `InformationTheory.convexOn_distortionRateNat`,
  `InformationTheory.distortionRate_mix_le`, `InformationTheory.convexOn_distortionRate`.
- `InformationTheory.expectedDistortion_const_pure`,
  `InformationTheory.channelMutualInfoNat_eq_zero_iff`,
  `InformationTheory.channelMutualInfo_eq_zero_iff_channelOutputPMF`,
  `InformationTheory.distortionRateNat_zero`, `InformationTheory.distortionRate_zero`,
  `InformationTheory.exists_pure_distortionRate_zero`.
- `InformationTheory.expectedDistortion_eq_distortionRateNat_of_isLagrangianMinimizer`,
  `InformationTheory.expectedDistortion_eq_distortionRate_of_isLagrangianMinimizer`,
  `InformationTheory.channelMutualInfoNat_eq_rateDistortion_of_isLagrangianMinimizer`,
  `InformationTheory.distortionRateNat_le_iff_rateDistortion_le`,
  `InformationTheory.distortionRate_le_iff_erateDistortion_le`,
  `InformationTheory.rateDistortion_distortionRateNat_le`,
  `InformationTheory.distortionRateNat_rateDistortion_le`,
  `InformationTheory.erateDistortion_distortionRate_le`,
  `InformationTheory.distortionRate_toReal_erateDistortion_le`.
- `InformationTheory.distortionRate_uniformBool_hammingDistortion_zero`,
  `InformationTheory.distortionRate_uniformBool_hammingDistortion_one`,
  `InformationTheory.distortionRate_uniformBool_hammingDistortion_strict_lt`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set

namespace InformationTheory

private lemma log_two_pos_dr : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Rate-feasible channel sets and the distortion-rate functions -/

section FeasibleSetsAndDefs

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Constant deterministic channel `fun _ ↦ PMF.pure y₀` has zero natural-base mutual information.
-/
@[simp]
theorem channelMutualInfoNat_const_pure (p : PMF X) (y₀ : Y) :
    channelMutualInfoNat p (fun _ : X ↦ PMF.pure y₀) = 0 := by
  have hout : channelOutputPMF p (fun _ : X ↦ PMF.pure y₀) = PMF.pure y₀ := by
    rw [channelOutputPMF_def, PMF.bind_const]
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout, pmfShannonEntropyReal_pure]
  simp

/-- Constant deterministic channel `fun _ ↦ PMF.pure y₀` has zero base-$2$ mutual information. -/
@[simp]
theorem channelMutualInfo_const_pure (p : PMF X) (y₀ : Y) :
    channelMutualInfo p (fun _ : X ↦ PMF.pure y₀) = 0 := by
  have h := channelMutualInfoNat_const_pure p y₀
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo] at h
  exact (mul_eq_zero.mp h).resolve_left log_two_pos_dr.ne'

/-- Set of discrete test channels whose natural-base mutual information (in nats) with `p` is at
most `R`: $\mathcal{C}_{\mathrm{nat}}(p, R) = \{W : X \to \mathrm{PMF}\,Y \mid
I_{\mathrm{nat}}(p, W) \le R\}$. -/
@[expose] def drFeasibleChannelsNat (p : PMF X) (R : ℝ) : Set (DiscreteChannel X Y) :=
  {W | channelMutualInfoNat p W ≤ R}

/-- Definitional unfolding of `drFeasibleChannelsNat`. -/
lemma drFeasibleChannelsNat_def (p : PMF X) (R : ℝ) :
    drFeasibleChannelsNat (Y := Y) p R = {W | channelMutualInfoNat p W ≤ R} := rfl

/-- Membership characterization for `drFeasibleChannelsNat`. -/
@[simp, grind =]
theorem mem_drFeasibleChannelsNat_iff {p : PMF X} {R : ℝ} {W : DiscreteChannel X Y} :
    W ∈ drFeasibleChannelsNat p R ↔ channelMutualInfoNat p W ≤ R := Iff.rfl

/-- Monotonicity of `drFeasibleChannelsNat` in the rate threshold `R`. -/
theorem drFeasibleChannelsNat_mono (p : PMF X) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    drFeasibleChannelsNat (Y := Y) p R₁ ⊆ drFeasibleChannelsNat (Y := Y) p R₂ :=
  fun _ hW ↦ le_trans hW hR

/-- For a nonempty output alphabet `Y` and `0 ≤ R`, `drFeasibleChannelsNat p R` is nonempty,
witnessed by any constant deterministic channel `fun _ ↦ PMF.pure y₀`. -/
theorem drFeasibleChannelsNat_nonempty [Nonempty Y] (p : PMF X) {R : ℝ} (hR : 0 ≤ R) :
    (drFeasibleChannelsNat (Y := Y) p R).Nonempty :=
  let ⟨y₀⟩ := ‹Nonempty Y›
  ⟨fun _ ↦ PMF.pure y₀, by
    rw [mem_drFeasibleChannelsNat_iff, channelMutualInfoNat_const_pure]; exact hR⟩

/-- For strictly negative rate thresholds `R < 0`, `drFeasibleChannelsNat p R` is empty. -/
theorem drFeasibleChannelsNat_eq_empty_of_neg (p : PMF X) {R : ℝ} (hR : R < 0) :
    drFeasibleChannelsNat (Y := Y) p R = ∅ := by
  ext W
  simp only [mem_drFeasibleChannelsNat_iff, mem_empty_iff_false, iff_false, not_le]
  exact hR.trans_le (channelMutualInfoNat_nonneg p W)

/-- A convex mixture `channelMix hab W₁ W₂` of test channels feasible at natural rates `R₁` and
`R₂` is feasible at natural rate `a * R₁ + b * R₂`. -/
theorem channelMix_mem_drFeasibleChannelsNat {p : PMF X} {R₁ R₂ : ℝ} {a b : ℝ≥0} (hab : a + b = 1)
    {W₁ W₂ : DiscreteChannel X Y} (hW₁ : W₁ ∈ drFeasibleChannelsNat p R₁)
    (hW₂ : W₂ ∈ drFeasibleChannelsNat p R₂) :
    channelMix hab W₁ W₂ ∈ drFeasibleChannelsNat p ((a : ℝ) * R₁ + (b : ℝ) * R₂) := by
  rw [mem_drFeasibleChannelsNat_iff] at hW₁ hW₂ ⊢
  exact (channelMutualInfoNat_channelMix_le hab p W₁ W₂).trans
    (add_le_add (mul_le_mul_of_nonneg_left hW₁ a.coe_nonneg)
      (mul_le_mul_of_nonneg_left hW₂ b.coe_nonneg))

/-- Convexity of `drFeasibleChannelsNat p R` under `channelMix`. -/
theorem convex_drFeasibleChannelsNat (p : PMF X) (R : ℝ) {a b : ℝ≥0} (hab : a + b = 1)
    {W₁ W₂ : DiscreteChannel X Y} (hW₁ : W₁ ∈ drFeasibleChannelsNat p R)
    (hW₂ : W₂ ∈ drFeasibleChannelsNat p R) :
    channelMix hab W₁ W₂ ∈ drFeasibleChannelsNat p R := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hmix := channelMix_mem_drFeasibleChannelsNat hab hW₁ hW₂
  rwa [← add_mul, hab_r, one_mul] at hmix

/-- Set of discrete test channels whose base-$2$ mutual information (in bits) with `p` is at most
`R`: $\mathcal{C}(p, R) = \{W : X \to \mathrm{PMF}\,Y \mid I(p, W) \le R\}$. -/
@[expose] def drFeasibleChannels (p : PMF X) (R : ℝ) : Set (DiscreteChannel X Y) :=
  {W | channelMutualInfo p W ≤ R}

/-- Definitional unfolding of `drFeasibleChannels`. -/
lemma drFeasibleChannels_def (p : PMF X) (R : ℝ) :
    drFeasibleChannels (Y := Y) p R = {W | channelMutualInfo p W ≤ R} := rfl

/-- Membership characterization for `drFeasibleChannels`. -/
@[simp, grind =]
theorem mem_drFeasibleChannels_iff {p : PMF X} {R : ℝ} {W : DiscreteChannel X Y} :
    W ∈ drFeasibleChannels p R ↔ channelMutualInfo p W ≤ R := Iff.rfl

/-- Unit-conversion identity between base-$2$ and natural-base rate-feasible channel sets:
`drFeasibleChannels p R = drFeasibleChannelsNat p (R * Real.log 2)`. -/
theorem drFeasibleChannels_eq_drFeasibleChannelsNat_mul_log_two (p : PMF X) (R : ℝ) :
    drFeasibleChannels (Y := Y) p R = drFeasibleChannelsNat (Y := Y) p (R * Real.log 2) := by
  ext W
  rw [mem_drFeasibleChannels_iff, mem_drFeasibleChannelsNat_iff,
    channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, mul_comm R (Real.log 2),
    mul_le_mul_iff_right₀ log_two_pos_dr]

/-- Monotonicity of `drFeasibleChannels` in the rate threshold `R`. -/
theorem drFeasibleChannels_mono (p : PMF X) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    drFeasibleChannels (Y := Y) p R₁ ⊆ drFeasibleChannels (Y := Y) p R₂ :=
  fun _ hW ↦ le_trans hW hR

/-- For a nonempty output alphabet `Y` and `0 ≤ R`, `drFeasibleChannels p R` is nonempty. -/
theorem drFeasibleChannels_nonempty [Nonempty Y] (p : PMF X) {R : ℝ} (hR : 0 ≤ R) :
    (drFeasibleChannels (Y := Y) p R).Nonempty := by
  rw [drFeasibleChannels_eq_drFeasibleChannelsNat_mul_log_two]
  exact drFeasibleChannelsNat_nonempty p (mul_nonneg hR log_two_pos_dr.le)

/-- For strictly negative rate thresholds `R < 0`, `drFeasibleChannels p R` is empty. -/
theorem drFeasibleChannels_eq_empty_of_neg (p : PMF X) {R : ℝ} (hR : R < 0) :
    drFeasibleChannels (Y := Y) p R = ∅ := by
  rw [drFeasibleChannels_eq_drFeasibleChannelsNat_mul_log_two]
  exact drFeasibleChannelsNat_eq_empty_of_neg p (mul_neg_of_neg_of_pos hR log_two_pos_dr)

/-- A convex mixture `channelMix hab W₁ W₂` of test channels feasible at base-$2$ rates `R₁` and
`R₂` is feasible at base-$2$ rate `a * R₁ + b * R₂`. -/
theorem channelMix_mem_drFeasibleChannels {p : PMF X} {R₁ R₂ : ℝ} {a b : ℝ≥0} (hab : a + b = 1)
    {W₁ W₂ : DiscreteChannel X Y} (hW₁ : W₁ ∈ drFeasibleChannels p R₁)
    (hW₂ : W₂ ∈ drFeasibleChannels p R₂) :
    channelMix hab W₁ W₂ ∈ drFeasibleChannels p ((a : ℝ) * R₁ + (b : ℝ) * R₂) := by
  rw [drFeasibleChannels_eq_drFeasibleChannelsNat_mul_log_two] at hW₁ hW₂ ⊢
  rw [add_mul, mul_assoc, mul_assoc]
  exact channelMix_mem_drFeasibleChannelsNat hab hW₁ hW₂

/-- Convexity of `drFeasibleChannels p R` under `channelMix`. -/
theorem convex_drFeasibleChannels (p : PMF X) (R : ℝ) {a b : ℝ≥0} (hab : a + b = 1)
    {W₁ W₂ : DiscreteChannel X Y} (hW₁ : W₁ ∈ drFeasibleChannels p R)
    (hW₂ : W₂ ∈ drFeasibleChannels p R) :
    channelMix hab W₁ W₂ ∈ drFeasibleChannels p R := by
  rw [drFeasibleChannels_eq_drFeasibleChannelsNat_mul_log_two] at hW₁ hW₂ ⊢
  exact convex_drFeasibleChannelsNat p (R * Real.log 2) hab hW₁ hW₂

/-- Natural-base single-letter **distortion-rate function** (with rate `R` in nats)
$D_{\mathrm{nat}}(p, d, R) = \inf_{W \in \mathcal{C}_{\mathrm{nat}}(p, R)} \mathbb{E}_{p, W}[d]$.
Meaningful on its feasible domain `0 ≤ R` with `[Nonempty Y]`, where `drFeasibleChannelsNat p R` is
nonempty. -/
@[expose] def distortionRateNat (p : PMF X) (d : X → Y → ℝ) (R : ℝ) : ℝ :=
  sInf ((fun W ↦ expectedDistortion p W d) '' drFeasibleChannelsNat p R)

/-- Definitional unfolding of `distortionRateNat`. -/
lemma distortionRateNat_def (p : PMF X) (d : X → Y → ℝ) (R : ℝ) :
    distortionRateNat p d R =
      sInf ((fun W ↦ expectedDistortion p W d) '' drFeasibleChannelsNat p R) := rfl

/-- Base-$2$ single-letter **distortion-rate function** (with rate `R` in bits)
$D(p, d, R) = \inf_{W \in \mathcal{C}(p, R)} \mathbb{E}_{p, W}[d]$.
Meaningful on its feasible domain `0 ≤ R` with `[Nonempty Y]`, where `drFeasibleChannels p R` is
nonempty. -/
@[expose] def distortionRate (p : PMF X) (d : X → Y → ℝ) (R : ℝ) : ℝ :=
  sInf ((fun W ↦ expectedDistortion p W d) '' drFeasibleChannels p R)

/-- Definitional unfolding of `distortionRate`. -/
lemma distortionRate_def (p : PMF X) (d : X → Y → ℝ) (R : ℝ) :
    distortionRate p d R =
      sInf ((fun W ↦ expectedDistortion p W d) '' drFeasibleChannels p R) := rfl

/-- Unit-conversion identity relating `distortionRate` (bits) to `distortionRateNat` (nats):
`distortionRate p d R = distortionRateNat p d (R * Real.log 2)`. -/
theorem distortionRate_eq_distortionRateNat_mul_log_two (p : PMF X) (d : X → Y → ℝ) (R : ℝ) :
    distortionRate p d R = distortionRateNat p d (R * Real.log 2) := by
  rw [distortionRate_def, distortionRateNat_def,
    drFeasibleChannels_eq_drFeasibleChannelsNat_mul_log_two]

end FeasibleSetsAndDefs

/-! ### Boundedness, monotonicity, compact simplex attainment, and convexity -/

section AttainmentAndConvexity

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] in
private lemma channelPolytope_isCompact_dr :
    IsCompact {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} := by
  have hK_eq : {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} =
      (⋂ x : X, ⋂ y : Y, {w : X → Y → ℝ | 0 ≤ w x y}) ∩
        (⋂ x : X, {w : X → Y → ℝ | ∑ y : Y, w x y = 1}) := by ext w; simp
  have hK_closed :
      IsClosed {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} := by
    rw [hK_eq]
    exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hK_closed fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun x y ↦ (Finset.single_le_sum (fun y' _ ↦ hw0 x y') (Finset.mem_univ y)).trans_eq
      (hw1 x)⟩

omit [Fintype X] in
private lemma channel_of_polytope_dr {w : X → Y → ℝ} (hw0 : ∀ x y, 0 ≤ w x y)
    (hw1 : ∀ x, ∑ y : Y, w x y = 1) :
    ∃ W : DiscreteChannel X Y, ∀ x y, (W x y).toReal = w x y :=
  ⟨fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (w x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hw0 x y, hw1 x, ENNReal.ofReal_one]),
    fun x y ↦ by rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 x y)]⟩

private def polyDistDR (p : PMF X) (d : X → Y → ℝ) (w : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal * w x y * d x y

private def polyMutualInfoNatDR (p : PMF X) (w : X → Y → ℝ) : ℝ :=
  (∑ y : Y, Real.negMulLog (∑ x : X, (p x).toReal * w x y)) -
    ∑ x : X, (p x).toReal * ∑ y : Y, Real.negMulLog (w x y)

private lemma continuous_polyDistDR (p : PMF X) (d : X → Y → ℝ) :
    Continuous (polyDistDR p d) := by unfold polyDistDR; fun_prop

private lemma continuous_polyMutualInfoNatDR (p : PMF X) :
    Continuous (polyMutualInfoNatDR (Y := Y) p) := by unfold polyMutualInfoNatDR; fun_prop

private lemma polyMutualInfoNatDR_channel (p : PMF X) (W : DiscreteChannel X Y) :
    polyMutualInfoNatDR (Y := Y) p (fun x y ↦ (W x y).toReal) = channelMutualInfoNat p W := by
  unfold polyMutualInfoNatDR
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def]
  simp_rw [← toReal_channelOutputPMF_apply, pmfShannonEntropyReal_def]

/-- The image of any set of discrete channels under `W ↦ expectedDistortion p W d` is bounded below
by `-∑ x, ∑ y, |d x y|`. -/
theorem bddBelow_image_expectedDistortion (p : PMF X) (d : X → Y → ℝ)
    (S : Set (DiscreteChannel X Y)) :
    BddBelow ((fun W ↦ expectedDistortion p W d) '' S) := by
  let M : ℝ := ∑ x : X, ∑ y : Y, |d x y|
  have hM (x : X) (y : Y) : |d x y| ≤ M :=
    (Finset.single_le_sum (f := fun y' ↦ |d x y'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ y)).trans (Finset.single_le_sum (f := fun x' ↦ ∑ y' : Y, |d x' y'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))
  refine ⟨-M, ?_⟩
  rintro _ ⟨W, _, rfl⟩
  dsimp only
  have hup := expectedDistortion_le_const p W (d := fun x y ↦ -d x y) (M := M)
    fun x y ↦ by linarith [(abs_le.mp (hM x y)).1]
  rw [expectedDistortion_def] at hup ⊢
  simp_rw [mul_neg, Finset.sum_neg_distrib] at hup
  linarith

/-- Every natural-rate-feasible channel `W ∈ drFeasibleChannelsNat p R` upper-bounds
`distortionRateNat p d R`. -/
theorem distortionRateNat_le_of_mem_drFeasibleChannelsNat {p : PMF X} {d : X → Y → ℝ} {R : ℝ}
    {W : DiscreteChannel X Y} (hW : W ∈ drFeasibleChannelsNat p R) :
    distortionRateNat p d R ≤ expectedDistortion p W d :=
  csInf_le (bddBelow_image_expectedDistortion p d _) ⟨W, hW, rfl⟩

/-- Every rate-feasible channel `W ∈ drFeasibleChannels p R` upper-bounds `distortionRate p d R`.
-/
theorem distortionRate_le_of_mem_drFeasibleChannels {p : PMF X} {d : X → Y → ℝ} {R : ℝ}
    {W : DiscreteChannel X Y} (hW : W ∈ drFeasibleChannels p R) :
    distortionRate p d R ≤ expectedDistortion p W d :=
  csInf_le (bddBelow_image_expectedDistortion p d _) ⟨W, hW, rfl⟩

/-- Nonnegativity of `distortionRateNat p d R` for `0 ≤ R`, `[Nonempty Y]`, and pointwise
nonnegative distortion `d`. -/
theorem distortionRateNat_nonneg [Nonempty Y] (p : PMF X) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ distortionRateNat p d R :=
  le_csInf ((drFeasibleChannelsNat_nonempty p hR).image _)
    (by rintro _ ⟨W, _, rfl⟩; exact expectedDistortion_nonneg p W hd)

/-- Nonnegativity of `distortionRate p d R` for `0 ≤ R`, `[Nonempty Y]`, and pointwise nonnegative
distortion `d`. -/
theorem distortionRate_nonneg [Nonempty Y] (p : PMF X) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ distortionRate p d R := by
  rw [distortionRate_eq_distortionRateNat_mul_log_two]
  exact distortionRateNat_nonneg p hd (mul_nonneg hR log_two_pos_dr.le)

/-- Antitonicity of `distortionRateNat p d` on `[0, ∞)` when `Y` is nonempty. -/
theorem distortionRateNat_anti [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    distortionRateNat p d R₂ ≤ distortionRateNat p d R₁ :=
  csInf_le_csInf (bddBelow_image_expectedDistortion p d _)
    ((drFeasibleChannelsNat_nonempty p hR₁).image _)
    (Set.image_mono (drFeasibleChannelsNat_mono p hR))

/-- Antitonicity of `distortionRate p d` on `[0, ∞)` when `Y` is nonempty. -/
theorem distortionRate_anti [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    distortionRate p d R₂ ≤ distortionRate p d R₁ := by
  rw [distortionRate_eq_distortionRateNat_mul_log_two,
    distortionRate_eq_distortionRateNat_mul_log_two]
  exact distortionRateNat_anti p d (mul_nonneg hR₁ log_two_pos_dr.le)
    (mul_le_mul_of_nonneg_right hR log_two_pos_dr.le)

/-- **Compact simplex attainment of `distortionRateNat`**: when `Y` is nonempty and `0 ≤ R`, there
exists a natural-rate-feasible channel `W₀ ∈ drFeasibleChannelsNat p R` attaining
`expectedDistortion p W₀ d = distortionRateNat p d R`. -/
theorem distortionRateNat_attained [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ W ∈ drFeasibleChannelsNat p R, expectedDistortion p W d = distortionRateNat p d R := by
  let KR : Set (X → Y → ℝ) :=
    {w | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} ∩
      {w | polyMutualInfoNatDR (Y := Y) p w ≤ R}
  have hKR_compact : IsCompact KR :=
    channelPolytope_isCompact_dr.of_isClosed_subset
      (channelPolytope_isCompact_dr.isClosed.inter
        (isClosed_le (continuous_polyMutualInfoNatDR (Y := Y) p) continuous_const))
      Set.inter_subset_left
  obtain ⟨W₁, hW₁⟩ := drFeasibleChannelsNat_nonempty (Y := Y) p hR
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hKR_compact.exists_isMinOn
    ⟨fun x y ↦ (W₁ x y).toReal,
      ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W₁ x).sum_toReal_eq_one⟩, by
      change polyMutualInfoNatDR (Y := Y) p (fun x y ↦ (W₁ x y).toReal) ≤ R
      rwa [polyMutualInfoNatDR_channel]⟩
    (continuous_polyDistDR p d).continuousOn
  obtain ⟨W₀, hW₀⟩ := channel_of_polytope_dr hw₀_mem.1.1 hw₀_mem.1.2
  have hw₀_eq : (fun x y ↦ (W₀ x y).toReal) = w₀ := funext fun x ↦ funext (hW₀ x)
  have hW₀_feas : W₀ ∈ drFeasibleChannelsNat p R := by
    rw [mem_drFeasibleChannelsNat_iff, ← polyMutualInfoNatDR_channel, hw₀_eq]
    exact hw₀_mem.2
  refine ⟨W₀, hW₀_feas, le_antisymm ?_ (distortionRateNat_le_of_mem_drFeasibleChannelsNat hW₀_feas)⟩
  refine le_csInf ⟨expectedDistortion p W₀ d, W₀, hW₀_feas, rfl⟩ ?_
  rintro _ ⟨W, hW, rfl⟩
  change polyDistDR p d (fun x y ↦ (W₀ x y).toReal) ≤ polyDistDR p d (fun x y ↦ (W x y).toReal)
  rw [hw₀_eq]
  exact hw₀_min ⟨⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W x).sum_toReal_eq_one⟩, by
    change polyMutualInfoNatDR (Y := Y) p (fun x y ↦ (W x y).toReal) ≤ R
    rwa [polyMutualInfoNatDR_channel]⟩

/-- **Compact simplex attainment of `distortionRate`**: when `Y` is nonempty and `0 ≤ R`, there
exists a rate-feasible channel `W₀ ∈ drFeasibleChannels p R` attaining
`expectedDistortion p W₀ d = distortionRate p d R`. -/
theorem distortionRate_attained [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ W ∈ drFeasibleChannels p R, expectedDistortion p W d = distortionRate p d R := by
  rw [distortionRate_eq_distortionRateNat_mul_log_two,
    drFeasibleChannels_eq_drFeasibleChannelsNat_mul_log_two]
  exact distortionRateNat_attained p d (mul_nonneg hR log_two_pos_dr.le)

/-- **Mixture convexity inequality for `distortionRateNat`**: for `[Nonempty Y]`, `0 ≤ R₁`,
`0 ≤ R₂`, and `a, b : ℝ≥0` with `a + b = 1`,
`distortionRateNat p d (a * R₁ + b * R₂) ≤
  a * distortionRateNat p d R₁ + b * distortionRateNat p d R₂`. -/
theorem distortionRateNat_mix_le [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {a b : ℝ≥0} (hab : a + b = 1) :
    distortionRateNat p d ((a : ℝ) * R₁ + (b : ℝ) * R₂) ≤
      (a : ℝ) * distortionRateNat p d R₁ + (b : ℝ) * distortionRateNat p d R₂ := by
  obtain ⟨W₁, hW₁, hW₁_eq⟩ := distortionRateNat_attained p d hR₁
  obtain ⟨W₂, hW₂, hW₂_eq⟩ := distortionRateNat_attained p d hR₂
  calc distortionRateNat p d ((a : ℝ) * R₁ + (b : ℝ) * R₂)
      ≤ expectedDistortion p (channelMix hab W₁ W₂) d :=
        distortionRateNat_le_of_mem_drFeasibleChannelsNat
          (channelMix_mem_drFeasibleChannelsNat hab hW₁ hW₂)
    _ = (a : ℝ) * expectedDistortion p W₁ d + (b : ℝ) * expectedDistortion p W₂ d :=
        expectedDistortion_channelMix hab p W₁ W₂ d
    _ = (a : ℝ) * distortionRateNat p d R₁ + (b : ℝ) * distortionRateNat p d R₂ := by
        rw [hW₁_eq, hW₂_eq]

/-- **Convexity of `distortionRateNat`** on `[0, ∞)` when `Y` is nonempty. -/
theorem convexOn_distortionRateNat [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) :
    ConvexOn ℝ (Set.Ici 0) (distortionRateNat p d) := by
  refine ⟨convex_Ici 0, fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ?_⟩
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  exact distortionRateNat_mix_le p d hR₁ hR₂ hab'

/-- **Mixture convexity inequality for `distortionRate`**: for `[Nonempty Y]`, `0 ≤ R₁`, `0 ≤ R₂`,
and `a, b : ℝ≥0` with `a + b = 1`,
`distortionRate p d (a * R₁ + b * R₂) ≤ a * distortionRate p d R₁ + b * distortionRate p d R₂`. -/
theorem distortionRate_mix_le [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {a b : ℝ≥0} (hab : a + b = 1) :
    distortionRate p d ((a : ℝ) * R₁ + (b : ℝ) * R₂) ≤
      (a : ℝ) * distortionRate p d R₁ + (b : ℝ) * distortionRate p d R₂ := by
  obtain ⟨W₁, hW₁, hW₁_eq⟩ := distortionRate_attained p d hR₁
  obtain ⟨W₂, hW₂, hW₂_eq⟩ := distortionRate_attained p d hR₂
  calc distortionRate p d ((a : ℝ) * R₁ + (b : ℝ) * R₂)
      ≤ expectedDistortion p (channelMix hab W₁ W₂) d :=
        distortionRate_le_of_mem_drFeasibleChannels (channelMix_mem_drFeasibleChannels hab hW₁ hW₂)
    _ = (a : ℝ) * expectedDistortion p W₁ d + (b : ℝ) * expectedDistortion p W₂ d :=
        expectedDistortion_channelMix hab p W₁ W₂ d
    _ = (a : ℝ) * distortionRate p d R₁ + (b : ℝ) * distortionRate p d R₂ := by
        rw [hW₁_eq, hW₂_eq]

/-- **Convexity of `distortionRate`** on `[0, ∞)` when `Y` is nonempty. -/
theorem convexOn_distortionRate [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) :
    ConvexOn ℝ (Set.Ici 0) (distortionRate p d) := by
  refine ⟨convex_Ici 0, fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ?_⟩
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  exact distortionRate_mix_le p d hR₁ hR₂ hab'

end AttainmentAndConvexity

/-! ### Zero-rate characterization and optimal constant reconstruction -/

section ZeroRateCharacterization

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma discreteKLDiv_pmf_eq_zero_iff_dr (r q : PMF Y)
    (hsupp : ∀ y, (q y).toReal = 0 → (r y).toReal = 0) :
    discreteKLDiv (fun y ↦ (r y).toReal) (fun y ↦ (q y).toReal) = 0 ↔ r = q := by
  refine ⟨fun hkl ↦ ?_, fun heq ↦ by rw [heq, discreteKLDiv_self]⟩
  classical
  let term : Y → ℝ := fun y ↦
    if (q y).toReal = 0 then 0 else (q y).toReal * klFun ((r y).toReal / (q y).toReal)
  have hterm_eq : ∀ y : Y,
      term y = (r y).toReal * Real.log ((r y).toReal / (q y).toReal) - (r y).toReal +
        (q y).toReal := fun y ↦ by
    dsimp only [term]
    by_cases hqy : (q y).toReal = 0
    · simp [hqy, hsupp y hqy]
    · simp only [hqy, ↓reduceIte, klFun_apply]
      field_simp [hqy]
      ring
  have hterm_nn : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ term y := fun y _ ↦ by
    dsimp only [term]
    by_cases hqy : (q y).toReal = 0
    · simp [hqy]
    · simp only [hqy, ↓reduceIte]
      exact mul_nonneg ENNReal.toReal_nonneg
        (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  have hsum_zero : ∑ y : Y, term y = 0 := by
    have hsum_eq : ∑ y : Y, term y =
        (∑ y : Y, (r y).toReal * Real.log ((r y).toReal / (q y).toReal)) -
          (∑ y : Y, (r y).toReal) + ∑ y : Y, (q y).toReal := by
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_eq, ← discreteKLDiv_eq_sum, hkl, r.sum_toReal_eq_one, q.sum_toReal_eq_one]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  ext y
  have hreal : (r y).toReal = (q y).toReal := by
    by_cases hqy : (q y).toReal = 0
    · rw [hqy, hsupp y hqy]
    · have hy0 := hall y (Finset.mem_univ y)
      dsimp only [term] at hy0
      simp only [↓reduceIte, mul_eq_zero, hqy, false_or] at hy0
      exact (div_eq_one_iff_eq hqy).mp
        ((klFun_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp hy0)
  exact (ENNReal.toReal_eq_toReal_iff' (r.apply_ne_top y) (q.apply_ne_top y)).mp hreal

/-- Expected distortion of a constant deterministic channel `fun _ ↦ PMF.pure y₀` equals
`∑ x : X, (p x).toReal * d x y₀`. -/
@[simp]
theorem expectedDistortion_const_pure (p : PMF X) (y₀ : Y) (d : X → Y → ℝ) :
    expectedDistortion p (fun _ : X ↦ PMF.pure y₀) d = ∑ x : X, (p x).toReal * d x y₀ := by
  classical
  rw [expectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y₀]
  · simp [PMF.pure_apply]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro hy₀; exact False.elim (hy₀ (Finset.mem_univ y₀))

/-- **Zero-information characterization for `channelMutualInfoNat`**:
`channelMutualInfoNat p W = 0` if and only if every input `x` with `p x ≠ 0` induces the same
output law `W x = channelOutputPMF p W`. -/
theorem channelMutualInfoNat_eq_zero_iff (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W = 0 ↔ ∀ x : X, p x ≠ 0 → W x = channelOutputPMF p W := by
  have hsupp (x : X) (hpx : p x ≠ 0) (y : Y)
      (hq0 : (channelOutputPMF p W y).toReal = 0) : (W x y).toReal = 0 := by
    rw [toReal_channelOutputPMF_apply] at hq0
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hq0 x (Finset.mem_univ x)
    have hpx_pos : (p x).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpx, p.apply_ne_top x⟩
    exact (mul_eq_zero.mp hsum).resolve_left hpx_pos
  have hkl_nn (x : X) : 0 ≤ (p x).toReal *
      discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) := by
    by_cases hpx : p x = 0
    · simp [hpx]
    · exact mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
        (W x).sum_toReal_eq_one (channelOutputPMF p W).sum_toReal_eq_one (hsupp x hpx))
  rw [channelMutualInfoNat_eq_sum_discreteKLDiv,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hkl_nn x]
  refine ⟨fun hall x hpx ↦ ?_, fun hind x _ ↦ ?_⟩
  · have hx := hall x (Finset.mem_univ x)
    have hpx_ne : (p x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpx, p.apply_ne_top x⟩
    exact (discreteKLDiv_pmf_eq_zero_iff_dr (W x) (channelOutputPMF p W) (hsupp x hpx)).mp
      ((mul_eq_zero.mp hx).resolve_left hpx_ne)
  · by_cases hpx : p x = 0
    · simp [hpx]
    · rw [hind x hpx, discreteKLDiv_self, mul_zero]

/-- **Zero-information characterization for base-$2$ `channelMutualInfo`**:
`channelMutualInfo p W = 0` if and only if `∀ x, p x ≠ 0 → W x = channelOutputPMF p W`. -/
theorem channelMutualInfo_eq_zero_iff_channelOutputPMF (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W = 0 ↔ ∀ x : X, p x ≠ 0 → W x = channelOutputPMF p W := by
  rw [← channelMutualInfoNat_eq_zero_iff, channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    mul_eq_zero, or_iff_right log_two_pos_dr.ne']

/-- **Zero-rate formula for `distortionRateNat`**: for a nonempty finite output alphabet `Y`,
`distortionRateNat p d 0 = sInf (Set.range fun y : Y ↦ ∑ x : X, (p x).toReal * d x y)`. -/
theorem distortionRateNat_zero [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) :
    distortionRateNat p d 0 = sInf (Set.range fun y : Y ↦ ∑ x : X, (p x).toReal * d x y) := by
  let S : Set ℝ := Set.range fun y : Y ↦ ∑ x : X, (p x).toReal * d x y
  have hS_bdd : BddBelow S := (Set.finite_range _).bddBelow
  have hS_ne : S.Nonempty := Set.range_nonempty _
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨y, rfl⟩
    have hfeas : (fun _ : X ↦ PMF.pure y) ∈ drFeasibleChannelsNat p 0 := by
      rw [mem_drFeasibleChannelsNat_iff, channelMutualInfoNat_const_pure]
    exact (distortionRateNat_le_of_mem_drFeasibleChannelsNat hfeas).trans_eq
      (expectedDistortion_const_pure p y d)
  · refine le_csInf ((drFeasibleChannelsNat_nonempty (Y := Y) p le_rfl).image _) ?_
    rintro _ ⟨W, hW, rfl⟩
    dsimp only
    have hmi0 : channelMutualInfoNat p W = 0 :=
      le_antisymm hW (channelMutualInfoNat_nonneg p W)
    have hind := (channelMutualInfoNat_eq_zero_iff p W).mp hmi0
    let q : PMF Y := channelOutputPMF p W
    have hdist_eq : expectedDistortion p W d =
        ∑ y : Y, (q y).toReal * ∑ x : X, (p x).toReal * d x y := by
      rw [expectedDistortion_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · rw [hind x hpx]; ring
    rw [hdist_eq]
    calc ∑ y : Y, (q y).toReal * ∑ x : X, (p x).toReal * d x y
        ≥ ∑ y : Y, (q y).toReal * sInf S :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (csInf_le hS_bdd ⟨y, rfl⟩) ENNReal.toReal_nonneg
      _ = (∑ y : Y, (q y).toReal) * sInf S := (Finset.sum_mul _ _ _).symm
      _ = sInf S := by rw [q.sum_toReal_eq_one, one_mul]

/-- **Zero-rate formula for `distortionRate`**: for a nonempty finite output alphabet `Y`,
`distortionRate p d 0 = sInf (Set.range fun y : Y ↦ ∑ x : X, (p x).toReal * d x y)`. -/
theorem distortionRate_zero [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) :
    distortionRate p d 0 = sInf (Set.range fun y : Y ↦ ∑ x : X, (p x).toReal * d x y) := by
  rw [distortionRate_eq_distortionRateNat_mul_log_two, zero_mul, distortionRateNat_zero]

/-- **Optimal constant-symbol attainment at zero rate**: when `Y` is nonempty, there exists a
symbol `y₀ : Y` whose constant deterministic channel `fun _ ↦ PMF.pure y₀` achieves
`distortionRate p d 0` and minimizes `y ↦ ∑ x : X, (p x).toReal * d x y`. -/
theorem exists_pure_distortionRate_zero [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) :
    ∃ y₀ : Y,
      distortionRate p d 0 = expectedDistortion p (fun _ ↦ PMF.pure y₀) d ∧
        ∀ y : Y, distortionRate p d 0 ≤ ∑ x : X, (p x).toReal * d x y := by
  let f : Y → ℝ := fun y ↦ ∑ x : X, (p x).toReal * d x y
  obtain ⟨y₀, _, hy₀_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hinf : sInf (Set.range f) = f y₀ := by
    refine le_antisymm (csInf_le (Set.finite_range f).bddBelow ⟨y₀, rfl⟩) ?_
    refine le_csInf (Set.range_nonempty f) ?_
    rintro _ ⟨y, rfl⟩
    exact hy₀_min y (Finset.mem_univ y)
  refine ⟨y₀, ?_, fun y ↦ ?_⟩
  · rw [distortionRate_zero, hinf, expectedDistortion_const_pure]
  · rw [distortionRate_zero, hinf]
    exact hy₀_min y (Finset.mem_univ y)

end ZeroRateCharacterization

/-! ### Lagrangian optimality and rate-distortion / distortion-rate reciprocity -/

section DualityAndLagrangian

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Lagrangian minimizer achieves `distortionRateNat` at its own rate**: if `0 < β` and `W`
minimizes `rdLagrangian p d β` over all discrete channels, then
`expectedDistortion p W d = distortionRateNat p d (channelMutualInfoNat p W)`. -/
theorem expectedDistortion_eq_distortionRateNat_of_isLagrangianMinimizer {p : PMF X}
    {d : X → Y → ℝ} {β : ℝ} (hβ : 0 < β) {W : DiscreteChannel X Y}
    (hmin : ∀ W' : DiscreteChannel X Y, rdLagrangian p d β W ≤ rdLagrangian p d β W') :
    expectedDistortion p W d = distortionRateNat p d (channelMutualInfoNat p W) := by
  have hW_mem : W ∈ drFeasibleChannelsNat p (channelMutualInfoNat p W) :=
    mem_drFeasibleChannelsNat_iff.mpr le_rfl
  refine le_antisymm ?_ (distortionRateNat_le_of_mem_drFeasibleChannelsNat hW_mem)
  refine le_csInf ⟨expectedDistortion p W d, W, hW_mem, rfl⟩ ?_
  rintro _ ⟨W', hW', rfl⟩
  have hlag := hmin W'
  rw [rdLagrangian_def, rdLagrangian_def] at hlag
  rw [mem_drFeasibleChannelsNat_iff] at hW'
  have hmul : β * expectedDistortion p W d ≤ β * expectedDistortion p W' d := by linarith
  exact le_of_mul_le_mul_left hmul hβ

/-- **Base-$2$ Lagrangian minimizer achieves `distortionRate` at its own rate**: if `0 < β` and `W`
minimizes `channelMutualInfo p · + β * expectedDistortion p · d` over all discrete channels, then
`expectedDistortion p W d = distortionRate p d (channelMutualInfo p W)`. -/
theorem expectedDistortion_eq_distortionRate_of_isLagrangianMinimizer {p : PMF X}
    {d : X → Y → ℝ} {β : ℝ} (hβ : 0 < β) {W : DiscreteChannel X Y}
    (hmin : ∀ W' : DiscreteChannel X Y,
      channelMutualInfo p W + β * expectedDistortion p W d ≤
        channelMutualInfo p W' + β * expectedDistortion p W' d) :
    expectedDistortion p W d = distortionRate p d (channelMutualInfo p W) := by
  have hW_mem : W ∈ drFeasibleChannels p (channelMutualInfo p W) :=
    mem_drFeasibleChannels_iff.mpr le_rfl
  refine le_antisymm ?_ (distortionRate_le_of_mem_drFeasibleChannels hW_mem)
  refine le_csInf ⟨expectedDistortion p W d, W, hW_mem, rfl⟩ ?_
  rintro _ ⟨W', hW', rfl⟩
  have hlag := hmin W'
  rw [mem_drFeasibleChannels_iff] at hW'
  have hmul : β * expectedDistortion p W d ≤ β * expectedDistortion p W' d := by linarith
  exact le_of_mul_le_mul_left hmul hβ

/-- **Lagrangian minimizer achieves `rateDistortion` at its own distortion**: if `0 ≤ β` and `W`
minimizes `rdLagrangian p d β` over all discrete channels, then
`channelMutualInfoNat p W = rateDistortion p d (expectedDistortion p W d)`. -/
theorem channelMutualInfoNat_eq_rateDistortion_of_isLagrangianMinimizer {p : PMF X}
    {d : X → Y → ℝ} {β : ℝ} (hβ : 0 ≤ β) {W : DiscreteChannel X Y}
    (hmin : ∀ W' : DiscreteChannel X Y, rdLagrangian p d β W ≤ rdLagrangian p d β W') :
    channelMutualInfoNat p W = rateDistortion p d (expectedDistortion p W d) := by
  have hW_mem : W ∈ rdFeasibleChannels p d (expectedDistortion p W d) :=
    mem_rdFeasibleChannels_iff.mpr le_rfl
  refine le_antisymm ?_ (rateDistortion_le_of_mem_rdFeasibleChannels hW_mem)
  refine le_csInf ⟨channelMutualInfoNat p W, W, hW_mem, rfl⟩ ?_
  rintro _ ⟨W', hW', rfl⟩
  have hlag := hmin W'
  rw [rdLagrangian_def, rdLagrangian_def] at hlag
  rw [mem_rdFeasibleChannels_iff] at hW'
  have hmul : β * expectedDistortion p W' d ≤ β * expectedDistortion p W d :=
    mul_le_mul_of_nonneg_left hW' hβ
  linarith

/-- **Galois sublevel equivalence between `distortionRateNat` and `rateDistortion`**: when `Y` is
nonempty and `0 ≤ R`, `distortionRateNat p d R ≤ D` if and only if `D` is distortion-feasible and
`rateDistortion p d D ≤ R`. -/
theorem distortionRateNat_le_iff_rateDistortion_le [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    {R D : ℝ} (hR : 0 ≤ R) :
    distortionRateNat p d R ≤ D ↔
      (rdFeasibleChannels p d D).Nonempty ∧ rateDistortion p d D ≤ R := by
  refine ⟨fun hle ↦ ?_, fun ⟨hfeas, hle⟩ ↦ ?_⟩
  · obtain ⟨W, hW_rate, hW_dist⟩ := distortionRateNat_attained p d hR
    have hW_d : W ∈ rdFeasibleChannels p d D := by
      rw [mem_rdFeasibleChannels_iff, hW_dist]
      exact hle
    exact ⟨⟨W, hW_d⟩, (rateDistortion_le_of_mem_rdFeasibleChannels hW_d).trans hW_rate⟩
  · obtain ⟨W, hW_d, hW_rate⟩ := rateDistortion_attained hfeas
    have hW_r : W ∈ drFeasibleChannelsNat p R := by
      rw [mem_drFeasibleChannelsNat_iff, hW_rate]
      exact hle
    exact (distortionRateNat_le_of_mem_drFeasibleChannelsNat hW_r).trans hW_d

/-- **Galois sublevel equivalence between `distortionRate` and `erateDistortion`**: when `Y` is
nonempty and `0 ≤ R`, `distortionRate p d R ≤ D ↔ erateDistortion p d D ≤ ENNReal.ofReal R`. -/
theorem distortionRate_le_iff_erateDistortion_le [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    {R D : ℝ} (hR : 0 ≤ R) :
    distortionRate p d R ≤ D ↔ erateDistortion p d D ≤ ENNReal.ofReal R := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨W, hW_rate, hW_dist⟩ := distortionRate_attained p d hR
    have hW_d : W ∈ rdFeasibleChannels p d D := by
      rw [mem_rdFeasibleChannels_iff, hW_dist]
      exact hle
    exact (erateDistortion_le_of_mem_rdFeasibleChannels hW_d).trans
      (ENNReal.ofReal_le_ofReal hW_rate)
  · have hne_top : erateDistortion p d D ≠ ⊤ :=
      (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hfeas : (rdFeasibleChannels p d D).Nonempty :=
      by_contra fun hemp ↦ hne_top ((erateDistortion_eq_top_iff p d D).mpr fun W ↦
        not_le.mp fun hWd ↦ hemp ⟨W, hWd⟩)
    obtain ⟨W, hW_d, hW_rate⟩ := erateDistortion_attained hfeas
    have hW_r : W ∈ drFeasibleChannels p R := by
      rw [mem_drFeasibleChannels_iff]
      have hof : ENNReal.ofReal (channelMutualInfo p W) ≤ ENNReal.ofReal R :=
        hW_rate.trans_le hle
      exact (ENNReal.ofReal_le_ofReal_iff hR).mp hof
    exact (distortionRate_le_of_mem_drFeasibleChannels hW_r).trans hW_d

/-- Counit inequality: for `[Nonempty Y]` and `0 ≤ R`,
`rateDistortion p d (distortionRateNat p d R) ≤ R`. -/
theorem rateDistortion_distortionRateNat_le [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    rateDistortion p d (distortionRateNat p d R) ≤ R :=
  ((distortionRateNat_le_iff_rateDistortion_le p d hR).mp le_rfl).2

/-- Unit inequality: whenever `rdFeasibleChannels p d D` is nonempty (which implies `[Nonempty Y]`),
`distortionRateNat p d (rateDistortion p d D) ≤ D`. -/
theorem distortionRateNat_rateDistortion_le {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    distortionRateNat p d (rateDistortion p d D) ≤ D := by
  have hY : Nonempty Y := by
    obtain ⟨W, _⟩ := hfeas
    obtain ⟨x⟩ := p.support_nonempty
    obtain ⟨y⟩ := (W x).support_nonempty
    exact ⟨y⟩
  exact (distortionRateNat_le_iff_rateDistortion_le p d (rateDistortion_nonneg hfeas)).mpr
    ⟨hfeas, le_rfl⟩

/-- Counit inequality: for `[Nonempty Y]` and `0 ≤ R`,
`erateDistortion p d (distortionRate p d R) ≤ ENNReal.ofReal R`. -/
theorem erateDistortion_distortionRate_le [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    erateDistortion p d (distortionRate p d R) ≤ ENNReal.ofReal R :=
  (distortionRate_le_iff_erateDistortion_le p d hR).mp le_rfl

/-- Unit inequality: whenever `rdFeasibleChannels p d D` is nonempty,
`distortionRate p d (erateDistortion p d D).toReal ≤ D`. -/
theorem distortionRate_toReal_erateDistortion_le {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    distortionRate p d (erateDistortion p d D).toReal ≤ D := by
  have hY : Nonempty Y := by
    obtain ⟨W, _⟩ := hfeas
    obtain ⟨x⟩ := p.support_nonempty
    obtain ⟨y⟩ := (W x).support_nonempty
    exact ⟨y⟩
  have hne_top : erateDistortion p d D ≠ ⊤ := by
    rw [ne_eq, erateDistortion_eq_top_iff]; push Not; exact hfeas
  exact (distortionRate_le_iff_erateDistortion_le p d ENNReal.toReal_nonneg).mpr
    (ENNReal.ofReal_toReal hne_top).ge

end DualityAndLagrangian

/-! ### Binary symmetric source Hamming distortion-rate benchmark on `Bool` -/

section BoolBenchmark

/-- At rate `R = 0`, the uniform `Bool` source under Hamming distortion has distortion-rate `1 / 2`.
-/
theorem distortionRate_uniformBool_hammingDistortion_zero :
    distortionRate (PMF.uniformFintype Bool) (hammingDistortion Bool) 0 = 1 / 2 := by
  have heval (y : Bool) :
      (∑ x : Bool, (PMF.uniformFintype Bool x).toReal * hammingDistortion Bool x y) = 1 / 2 := by
    cases y <;> simp [PMF.uniformFintype_apply, Fintype.card_bool, hammingDistortion_def]
  have hrange : (Set.range fun y : Bool ↦
      ∑ x : Bool, (PMF.uniformFintype Bool x).toReal * hammingDistortion Bool x y) = {1 / 2} := by
    ext v
    simp only [Set.mem_range, Set.mem_singleton_iff, heval, exists_const, eq_comm]
  rw [distortionRate_zero, hrange, csInf_singleton]

/-- At rate `R = 1` bit, the uniform `Bool` source under Hamming distortion achieves zero
distortion: `distortionRate (PMF.uniformFintype Bool) (hammingDistortion Bool) 1 = 0`. -/
theorem distortionRate_uniformBool_hammingDistortion_one :
    distortionRate (PMF.uniformFintype Bool) (hammingDistortion Bool) 1 = 0 := by
  refine le_antisymm ?_
    (distortionRate_nonneg (PMF.uniformFintype Bool) (hammingDistortion_nonneg Bool) zero_le_one)
  rw [distortionRate_le_iff_erateDistortion_le (PMF.uniformFintype Bool) (hammingDistortion Bool)
    zero_le_one, erateDistortion_uniformBool_hammingDistortion_zero]

/-- Strict separation between `R = 1` and `R = 0` for the uniform `Bool` Hamming distortion-rate
function: `distortionRate u₂ d_Ham 1 < distortionRate u₂ d_Ham 0`. -/
theorem distortionRate_uniformBool_hammingDistortion_strict_lt :
    distortionRate (PMF.uniformFintype Bool) (hammingDistortion Bool) 1 <
      distortionRate (PMF.uniformFintype Bool) (hammingDistortion Bool) 0 := by
  rw [distortionRate_uniformBool_hammingDistortion_one,
    distortionRate_uniformBool_hammingDistortion_zero]
  norm_num

end BoolBenchmark

end InformationTheory

end
