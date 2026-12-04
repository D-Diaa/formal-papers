module

public import PaperLib.Probability.Martingale.Transform.Basic
public import PaperLib.Probability.Martingale.Transform.Isometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Martingale.Basic

/-!
# Martingale Hardy Spaces: Operators, Predictable Controls, and Regular Filtrations

This module develops the foundational operators, extended-nonnegative-real (`ℝ≥0∞`) Hardy
quasinorms, predictable control classes, and regular-filtration theory for discrete-time
real-valued martingales on a filtered finite measure space $(\Omega, \mathcal{F}, \mu)$ with
$(\mathcal{F}_n)_{n \in \mathbb{N}}$, following Weisz (*Martingale Hardy Spaces and Their
Applications in Fourier Analysis*, Ch. 2).

## Main declarations

* `MeasureTheory.extCondExp`: monotone-truncated `[0, ∞]`-valued conditional expectation
  $\mathbb{E}_\mu[X \mid m] = \sup_{M \in \mathbb{N}} \mathbb{E}_\mu[\min(X, M) \mid m]$, avoiding
  Bochner totalization to `0` on non-integrable nonnegative functions while agreeing a.e. with
  `ENNReal.ofReal ∘ μ[· | m]` on integrable nonnegative functions.
* `MeasureTheory.martingaleDiff`: Weisz-convention discrete martingale differences (`d_0 f = 0`,
  `d_{n+1} f = f_{n+1} - f_n`).
* `MeasureTheory.martingaleMaximalUpTo`, `MeasureTheory.martingaleMaximal`: finite- and
  infinite-horizon maximal operators $f^*_n$ and $f^*$.
* `MeasureTheory.martingaleQuadVarUpTo`, `MeasureTheory.martingaleQuadVar`: finite- and
  infinite-horizon quadratic variation operators $S_n(f)$ and $S(f)$.
* `MeasureTheory.martingaleCondQuadVarUpTo`, `MeasureTheory.martingaleCondQuadVar`: finite- and
  infinite-horizon conditional quadratic variation operators $s_n(f)$ and $s(f)$, bridged a.e. to
  `MeasureTheory.predictableQuadVariation` on locally $L^2$ increments.
* `MeasureTheory.martingaleTotalVar`, `MeasureTheory.martingaleMaxJump`: total variation
  $\sum_n |d_n f|$ and maximal jump $\sup_n |d_n f|$.
* `MeasureTheory.IsPredictableControl`, `MeasureTheory.predictableControlLim`,
  `MeasureTheory.IsPredQuadControl`, `MeasureTheory.IsPredMaxControl`: predictable majorant classes.
* `MeasureTheory.eMartingaleHardySNorm`, `MeasureTheory.eMartingaleHardysNorm`,
  `MeasureTheory.eMartingaleHardyMaxNorm`, `MeasureTheory.eMartingaleHardyQNorm`,
  `MeasureTheory.eMartingaleHardyPNorm`, `MeasureTheory.eMartingaleGarsiaNorm`,
  `MeasureTheory.eMartingaleJumpNorm`: `ℝ≥0∞`-valued $H_p^S$, $H_p^s$, $H_p^*$,
  $\mathcal{Q}_p$, $\mathcal{P}_p$, $\mathcal{G}_p$, and $\mathcal{BD}_p$ quasinorms for all
  $0 < p \le \infty$.
* `MeasureTheory.Filtration.IsRegular`, `MeasureTheory.Filtration.IsRegularBasis`,
  `MeasureTheory.isRegular_fairCoinFiltration`: regular filtrations and verification on the
  fair-coin filtration on `Bool` with $R = 2$.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Extended `ℝ≥0∞`-valued conditional expectation -/

section CondExpENNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Monotone-truncated extended conditional expectation for `[0, ∞]`-valued functions:
$\mathbb{E}_\mu[X \mid m] = \sup_{M \in \mathbb{N}} \mathbb{E}_\mu[\min(X, M) \mid m]$. -/
def extCondExp (m : MeasurableSpace Ω) (μ : Measure[m0] Ω) (X : Ω → ℝ≥0∞) (ω : Ω) :
    ℝ≥0∞ :=
  ⨆ M : ℕ, ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m] ω)
theorem extCondExp_def (m : MeasurableSpace Ω) (μ : Measure[m0] Ω) (X : Ω → ℝ≥0∞)
    (ω : Ω) : extCondExp m μ X ω =
      ⨆ M : ℕ, ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m] ω) := rfl
/-- `extCondExp m μ X` is always `m`-measurable. -/
theorem measurable_extCondExp (m : MeasurableSpace Ω) (μ : Measure[m0] Ω) (X : Ω → ℝ≥0∞) :
    Measurable[m] (extCondExp m μ X) :=
  Measurable.iSup fun _ ↦
    ENNReal.measurable_ofReal.comp (stronglyMeasurable_condExp (m := m) (μ := μ)).measurable
@[simp, grind =]
theorem extCondExp_zero (m : MeasurableSpace Ω) (μ : Measure[m0] Ω) (ω : Ω) :
    extCondExp m μ 0 ω = 0 := by simp [extCondExp_def]
private lemma integrable_min_nat_toReal {μ : Measure[m0] Ω} [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) (M : ℕ) :
    Integrable (fun ω ↦ (min (X ω) (M : ℝ≥0∞)).toReal) μ := by
  refine (MemLp.of_bound
    ((ENNReal.measurable_toReal.comp_aemeasurable
      (hX.min aemeasurable_const)).aestronglyMeasurable) (M : ℝ) (.of_forall fun ω ↦ ?_)).integrable
    one_le_two
  rw [Function.comp_apply, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _)).trans_eq (by simp)
private lemma iSup_min_nat_eq (x : ℝ≥0∞) : ⨆ M : ℕ, min x (M : ℝ≥0∞) = x := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
  rcases eq_top_or_lt_top x with rfl | hlt
  · rw [top_le_iff, iSup_eq_top]
    intro b hb
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hb.ne
    exact ⟨M, by simp [hM]⟩
  · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlt.ne
    exact le_iSup_of_le M (le_of_eq (min_eq_left hM.le).symm)

/-- Almost-everywhere monotonicity of `extCondExp`. -/
theorem extCondExp_mono_ae (m : MeasurableSpace Ω) {μ : Measure[m0] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hXY : X ≤ᵐ[μ] Y) :
    extCondExp m μ X ≤ᵐ[μ] extCondExp m μ Y := by
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m] ω) ≤
        ENNReal.ofReal (μ[fun ω' ↦ (min (Y ω') (M : ℝ≥0∞)).toReal | m] ω) := fun M ↦
    (condExp_mono (integrable_min_nat_toReal hX M) (integrable_min_nat_toReal hY M)
      (hXY.mono fun _ hω ↦ ENNReal.toReal_mono (by simp) (min_le_min_right _ hω))).mono
      fun _ h ↦ ENNReal.ofReal_le_ofReal h
  filter_upwards [ae_all_iff.mpr hM] with ω hω using iSup_mono hω

/-- Almost-everywhere congruence of `extCondExp`. -/
theorem extCondExp_congr_ae (m : MeasurableSpace Ω) {μ : Measure[m0] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hXY : X =ᵐ[μ] Y) :
    extCondExp m μ X =ᵐ[μ] extCondExp m μ Y :=
  (extCondExp_mono_ae m hX hY hXY.le).antisymm (extCondExp_mono_ae m hY hX hXY.symm.le)

/-- Set-integral identity for `extCondExp` on any `m`-measurable set. -/
theorem setLIntegral_extCondExp {m : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) {A : Set Ω}
    (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, extCondExp m μ X ω ∂μ = ∫⁻ ω in A, X ω ∂μ := by
  let f : ℕ → Ω → ℝ≥0∞ := fun M ω ↦
    ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m] ω)
  have hf_meas : ∀ M, Measurable[m0] (f M) := fun M ↦
    (ENNReal.measurable_ofReal.comp
      (stronglyMeasurable_condExp (m := m) (μ := μ)).measurable).mono hm le_rfl
  have hf_mono : ∀ M, ∀ᵐ ω ∂μ.restrict A, f M ω ≤ f (M + 1) ω := fun M ↦ ae_restrict_of_ae <|
    (condExp_mono (m := m) (integrable_min_nat_toReal hX M)
      (integrable_min_nat_toReal hX (M + 1)) (.of_forall fun ω ↦ ENNReal.toReal_mono (by simp)
        (min_le_min_left _ (by exact_mod_cast Nat.le_succ M)))).mono
      fun _ h ↦ ENNReal.ofReal_le_ofReal h
  calc ∫⁻ ω in A, extCondExp m μ X ω ∂μ
      = ⨆ M : ℕ, ∫⁻ ω in A, f M ω ∂μ := lintegral_iSup_ae hf_meas hf_mono
    _ = ⨆ M : ℕ, ENNReal.ofReal (∫ ω in A,
          μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m] ω ∂μ) := by
        congr 1 with M
        exact (ofReal_integral_eq_lintegral_ofReal
          (integrable_condExp (μ := μ) (m := m)).integrableOn
          (ae_restrict_of_ae (condExp_nonneg (.of_forall fun _ ↦ ENNReal.toReal_nonneg)))).symm
    _ = ⨆ M : ℕ, ENNReal.ofReal (∫ ω in A, (min (X ω) (M : ℝ≥0∞)).toReal ∂μ) := by
        congr 1 with M; rw [setIntegral_condExp hm (integrable_min_nat_toReal hX M) hA]
    _ = ⨆ M : ℕ, ∫⁻ ω in A, min (X ω) (M : ℝ≥0∞) ∂μ := by
        congr 1 with M
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_min_nat_toReal hX M).integrableOn
          (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
        exact lintegral_congr fun ω ↦ ENNReal.ofReal_toReal
          ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top M)).ne
    _ = ∫⁻ ω in A, ⨆ M : ℕ, min (X ω) (M : ℝ≥0∞) ∂μ :=
        (lintegral_iSup' (fun _ ↦ (hX.min aemeasurable_const).restrict)
          (.of_forall fun ω _ _ hMN ↦ min_le_min_left _ (by exact_mod_cast hMN))).symm
    _ = ∫⁻ ω in A, X ω ∂μ := lintegral_congr fun ω ↦ by rw [iSup_min_nat_eq]

/-- Total-integral identity for `extCondExp`. -/
theorem lintegral_extCondExp {m : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) :
    ∫⁻ ω, extCondExp m μ X ω ∂μ = ∫⁻ ω, X ω ∂μ := by
  simpa only [Measure.restrict_univ] using setLIntegral_extCondExp hm hX MeasurableSet.univ

/-- Additivity of `extCondExp` a.e. on `AEMeasurable` extended functions. -/
theorem extCondExp_add_ae_eq (m : MeasurableSpace Ω) {μ : Measure[m0] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    extCondExp m μ (X + Y) =ᵐ[μ] extCondExp m μ X + extCondExp m μ Y := by
  have hle_M : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      ENNReal.ofReal (μ[fun ω' ↦ (min (X ω' + Y ω') (M : ℝ≥0∞)).toReal | m] ω) ≤
        extCondExp m μ X ω + extCondExp m μ Y ω := fun M ↦ by
    have hpt : (fun ω ↦ (min (X ω + Y ω) (M : ℝ≥0∞)).toReal) ≤
        fun ω ↦ (min (X ω) (M : ℝ≥0∞)).toReal + (min (Y ω) (M : ℝ≥0∞)).toReal := fun ω ↦ by
      have hM : ∀ Z : Ω → ℝ≥0∞, min (Z ω) (M : ℝ≥0∞) ≠ ⊤ := fun Z ↦
        ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _)
      have hmin : min (X ω + Y ω) (M : ℝ≥0∞) ≤ min (X ω) (M : ℝ≥0∞) + min (Y ω) (M : ℝ≥0∞) := by
        rcases le_total (X ω) M with hx | hx
        · rcases le_total (Y ω) M with hy | hy
          · rw [min_eq_left hx, min_eq_left hy]; exact min_le_left _ _
          · rw [min_eq_right hy]; exact (min_le_right _ _).trans le_add_self
        · rw [min_eq_right hx]; exact (min_le_right _ _).trans le_self_add
      dsimp only; rw [← ENNReal.toReal_add (hM X) (hM Y)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hM X, hM Y⟩) hmin
    have hce := (condExp_mono (integrable_min_nat_toReal (hX.add hY) M)
      ((integrable_min_nat_toReal hX M).add (integrable_min_nat_toReal hY M))
      (.of_forall hpt) (m := m)).trans_eq
      (condExp_add (integrable_min_nat_toReal hX M) (integrable_min_nat_toReal hY M) m)
    refine hce.mono fun ω hω ↦ (ENNReal.ofReal_le_ofReal hω).trans ?_
    rw [extCondExp_def, extCondExp_def]
    exact ENNReal.ofReal_add_le.trans (add_le_add
      (le_iSup (fun K : ℕ ↦ ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (K : ℝ≥0∞)).toReal | m] ω)) M)
      (le_iSup (fun K : ℕ ↦ ENNReal.ofReal (μ[fun ω' ↦ (min (Y ω') (K : ℝ≥0∞)).toReal | m] ω)) M))
  have hge_MN : ∀ M N : ℕ, ∀ᵐ ω ∂μ,
      ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m] ω) +
        ENNReal.ofReal (μ[fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal | m] ω) ≤
        extCondExp m μ (X + Y) ω := fun M N ↦ by
    have hpt : (fun ω ↦ (min (X ω) (M : ℝ≥0∞)).toReal + (min (Y ω) (N : ℝ≥0∞)).toReal) ≤
        fun ω ↦ (min (X ω + Y ω) ((M + N : ℕ) : ℝ≥0∞)).toReal := fun ω ↦ by
      dsimp only
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))]
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top (M + N)) (min_le_right _ _)) ?_
      rw [Nat.cast_add]
      exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
        (add_le_add (min_le_right _ _) (min_le_right _ _))
    have hce := (condExp_add (integrable_min_nat_toReal hX M)
      (integrable_min_nat_toReal hY N) m).symm.trans_le
      (condExp_mono ((integrable_min_nat_toReal hX M).add (integrable_min_nat_toReal hY N))
        (integrable_min_nat_toReal (hX.add hY) (M + N)) (.of_forall hpt) (m := m))
    have hnnX := condExp_nonneg (m := m) (μ := μ)
      (f := fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hnnY := condExp_nonneg (m := m) (μ := μ)
      (f := fun ω' ↦ (min (Y ω') (N : ℝ≥0∞)).toReal) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    filter_upwards [hce, hnnX, hnnY] with ω hω hx hy
    dsimp only [Pi.add_apply] at hω
    rw [← ENNReal.ofReal_add hx hy, extCondExp_def]
    exact (ENNReal.ofReal_le_ofReal hω).trans (le_iSup
      (fun K : ℕ ↦ ENNReal.ofReal (μ[fun ω' ↦ (min (X ω' + Y ω') (K : ℝ≥0∞)).toReal | m] ω))
      (M + N))
  filter_upwards [ae_all_iff.mpr hle_M, ae_all_iff.mpr fun M ↦ ae_all_iff.mpr (hge_MN M)] with
    ω hle hge
  refine le_antisymm (iSup_le hle) ?_
  simp only [Pi.add_apply, extCondExp_def]
  rw [ENNReal.iSup_add]; refine iSup_le fun M ↦ ?_; rw [ENNReal.add_iSup]; exact iSup_le (hge M)

/-- Homogeneity of `extCondExp` under multiplication by a finite `ℝ≥0` constant. -/
theorem extCondExp_const_mul_ae_eq (m : MeasurableSpace Ω) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] (c : ℝ≥0) {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) :
    extCondExp m μ (fun ω ↦ (c : ℝ≥0∞) * X ω) =ᵐ[μ]
      fun ω ↦ (c : ℝ≥0∞) * extCondExp m μ X ω := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact .of_eq (funext fun ω ↦ by simp [extCondExp_def])
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  obtain ⟨K1, hK1⟩ := exists_nat_ge (c : ℝ)
  obtain ⟨K2, hK2⟩ := exists_nat_ge (c : ℝ)⁻¹
  have hle_M : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      ENNReal.ofReal (μ[fun ω' ↦ (min ((c : ℝ≥0∞) * X ω') (M : ℝ≥0∞)).toReal | m] ω) ≤
        (c : ℝ≥0∞) * extCondExp m μ X ω := fun M ↦ by
    let N : ℕ := K2 * M
    have hpt : (fun ω ↦ (min ((c : ℝ≥0∞) * X ω) (M : ℝ≥0∞)).toReal) ≤
        fun ω ↦ (c : ℝ) * (min (X ω) (N : ℝ≥0∞)).toReal := fun ω ↦ by
      dsimp only
      rw [← ENNReal.coe_toReal (r := c), ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))) ?_
      rcases le_total (X ω) N with hx | hx
      · rw [min_eq_left hx]; exact min_le_left _ _
      · rw [min_eq_right hx]
        refine (min_le_right _ _).trans ?_
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hc_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (M : ℝ) = (c : ℝ) * ((c : ℝ)⁻¹ * M) := by field_simp
          _ ≤ (c : ℝ) * (K2 * M) := by gcongr
          _ = (c : ℝ) * (N : ℝ) := by push_cast [N]; rfl
    have hce := (condExp_mono (integrable_min_nat_toReal (hX.const_mul _) M)
      ((integrable_min_nat_toReal hX N).const_mul (c : ℝ)) (.of_forall hpt) (m := m)).trans_eq
      (condExp_smul (c : ℝ) _ m)
    refine hce.mono fun ω hω ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul] at hω
    refine (ENNReal.ofReal_le_ofReal hω).trans ?_
    rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_coe_nnreal, extCondExp_def]
    gcongr
    exact le_iSup
      (fun K : ℕ ↦ ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (K : ℝ≥0∞)).toReal | m] ω)) N
  have hge_M : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      (c : ℝ≥0∞) * ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m] ω) ≤
        extCondExp m μ (fun ω' ↦ (c : ℝ≥0∞) * X ω') ω := fun M ↦ by
    let N : ℕ := K1 * M
    have hpt : (fun ω ↦ (c : ℝ) * (min (X ω) (M : ℝ≥0∞)).toReal) ≤
        fun ω ↦ (min ((c : ℝ≥0∞) * X ω) (N : ℝ≥0∞)).toReal := fun ω ↦ by
      dsimp only
      rw [← ENNReal.coe_toReal (r := c), ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)) ?_
      refine le_min (mul_le_mul_right (min_le_left _ _) _) ?_
      refine (mul_le_mul_right (min_le_right _ _) _).trans ?_
      calc (c : ℝ≥0∞) * (M : ℝ≥0∞) ≤ (K1 : ℝ≥0∞) * (M : ℝ≥0∞) := by gcongr; exact_mod_cast hK1
        _ = (N : ℝ≥0∞) := by push_cast [N]; rfl
    have hce := (condExp_smul (c : ℝ) _ m).symm.trans_le
      (condExp_mono ((integrable_min_nat_toReal hX M).const_mul (c : ℝ))
        (integrable_min_nat_toReal (hX.const_mul _) N) (.of_forall hpt) (m := m))
    refine hce.mono fun ω hω ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul] at hω
    conv_lhs => rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc_pos.le]
    rw [extCondExp_def]
    exact (ENNReal.ofReal_le_ofReal hω).trans (le_iSup (fun K : ℕ ↦ ENNReal.ofReal
      (μ[fun ω' ↦ (min ((c : ℝ≥0∞) * X ω') (K : ℝ≥0∞)).toReal | m] ω)) N)
  filter_upwards [ae_all_iff.mpr hle_M, ae_all_iff.mpr hge_M] with ω hle hge
  refine le_antisymm (iSup_le hle) ?_
  dsimp only [extCondExp]
  rw [ENNReal.mul_iSup]
  exact iSup_le hge

/-- Indicator commutation with `extCondExp` for an `m`-measurable set. -/
theorem extCondExp_indicator_ae_eq (m : MeasurableSpace Ω) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) {A : Set Ω}
    (hA : MeasurableSet[m] A) :
    extCondExp m μ (A.indicator X) =ᵐ[μ] A.indicator (extCondExp m μ X) := by
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (min (A.indicator X ω') (M : ℝ≥0∞)).toReal | m] ω =
        A.indicator (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | m]) ω := fun M ↦ by
    have heq : (fun ω' ↦ (min (A.indicator X ω') (M : ℝ≥0∞)).toReal) =
        A.indicator (fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal) := by
      ext ω'; by_cases hω' : ω' ∈ A <;> simp [hω']
    rw [heq]; exact condExp_indicator (integrable_min_nat_toReal hX M) hA
  filter_upwards [ae_all_iff.mpr hM] with ω hω
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA]; simp only [extCondExp_def]
    congr 1 with M; rw [hω M, Set.indicator_of_mem hωA]
  · rw [Set.indicator_of_notMem hωA]; simp only [extCondExp_def]
    trans (⨆ _ : ℕ, (0 : ℝ≥0∞))
    · congr 1 with M; rw [hω M, Set.indicator_of_notMem hωA, ENNReal.ofReal_zero]
    · simp

/-- Agreement of `extCondExp` with `ENNReal.ofReal ∘ condExp` on integrable nonnegative
functions. -/
theorem extCondExp_ofReal_ae_eq {m : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_nn : 0 ≤ᵐ[μ] f) (hf_int : Integrable f μ) :
    extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (μ[f | m] ω) := by
  have hle : extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ≤ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (μ[f | m] ω) := by
    have hM : ∀ M : ℕ, ∀ᵐ ω ∂μ,
        ENNReal.ofReal (μ[fun ω' ↦ (min (ENNReal.ofReal (f ω')) (M : ℝ≥0∞)).toReal | m] ω) ≤
          ENNReal.ofReal (μ[f | m] ω) := fun M ↦
      (condExp_mono (m := m) (integrable_min_nat_toReal
        (ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable hf_int.aemeasurable) M) hf_int
        (hf_nn.mono fun ω hω ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (min_le_left _ _)).trans_eq (ENNReal.toReal_ofReal hω))).mono
        fun _ h ↦ ENNReal.ofReal_le_ofReal h
    filter_upwards [ae_all_iff.mpr hM] with ω hω using iSup_le hω
  have hX_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)) μ :=
    ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable hf_int.aemeasurable
  have hint_eq : ∫⁻ ω, extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω ∂μ =
      ∫⁻ ω, ENNReal.ofReal (μ[f | m] ω) ∂μ := by
    rw [lintegral_extCondExp hm hX_meas, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
      ← integral_condExp hm (f := f),
      ofReal_integral_eq_lintegral_ofReal integrable_condExp (condExp_nonneg hf_nn)]
  have hce_meas : Measurable[m0] (fun ω ↦ ENNReal.ofReal (μ[f | m] ω)) := fun s hs ↦
    hm _ ((ENNReal.measurable_ofReal.comp
      (stronglyMeasurable_condExp (m := m) (μ := μ)).measurable) hs)
  have hcond_meas : Measurable[m0] (extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω))) :=
    fun s hs ↦ hm _ (measurable_extCondExp m μ _ hs)
  have hadd_ae : (fun ω ↦ ENNReal.ofReal (μ[f | m] ω)) =ᵐ[μ]
      fun ω ↦ extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω +
        (ENNReal.ofReal (μ[f | m] ω) - extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω) :=
    hle.mono fun ω hω ↦ (add_tsub_cancel_of_le hω).symm
  have hsum_eq : ∫⁻ ω, ENNReal.ofReal (μ[f | m] ω) ∂μ =
      ∫⁻ ω, extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω ∂μ +
        ∫⁻ ω, ENNReal.ofReal (μ[f | m] ω) -
          extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω ∂μ := by
    calc ∫⁻ ω, ENNReal.ofReal (μ[f | m] ω) ∂μ
        = ∫⁻ ω, extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω +
            (ENNReal.ofReal (μ[f | m] ω) -
              extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω) ∂μ :=
          lintegral_congr_ae hadd_ae
      _ = _ := lintegral_add_left' hcond_meas.aemeasurable _
  have h_fin : ∫⁻ ω, ENNReal.ofReal (μ[f | m] ω) ∂μ ≠ ⊤ :=
    (Integrable.lintegral_lt_top (integrable_condExp (μ := μ) (m := m) (f := f))).ne
  have hD_fin : ∫⁻ ω, ENNReal.ofReal (μ[f | m] ω) -
      extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin (by rw [hsum_eq]; exact le_add_self)
  have hdiff_zero : ∫⁻ ω, ((fun ω' ↦ ENNReal.ofReal (μ[f | m] ω')) -
      extCondExp m μ (fun ω' ↦ ENNReal.ofReal (f ω'))) ω ∂μ = 0 := by
    have htr := congrArg ENNReal.toReal hsum_eq
    rw [ENNReal.toReal_add (hint_eq ▸ h_fin) hD_fin, hint_eq] at htr
    have h0 : (∫⁻ ω, ENNReal.ofReal (μ[f | m] ω) -
        extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) ω ∂μ).toReal = 0 := by linarith
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hD_fin
  rw [lintegral_eq_zero_iff' (hce_meas.aemeasurable.sub hcond_meas.aemeasurable)] at hdiff_zero
  filter_upwards [hle, hdiff_zero] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply, tsub_eq_zero_iff_le] at h2
  exact le_antisymm h1 h2

/-- For any a.e.-nonnegative `f`, `ENNReal.ofReal (μ[f | m] ω)` is bounded above a.e. by
`extCondExp m μ (ENNReal.ofReal ∘ f) ω` (without any integrability hypothesis). -/
theorem ofReal_condExp_le_extCondExp_ae {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure[m0] Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_nn : 0 ≤ᵐ[μ] f) :
    (fun ω ↦ ENNReal.ofReal (μ[f | m] ω)) ≤ᵐ[μ]
      extCondExp m μ (fun ω ↦ ENNReal.ofReal (f ω)) := by
  by_cases hint : Integrable f μ
  · exact (extCondExp_ofReal_ae_eq hm hf_nn hint).symm.le
  · filter_upwards with ω; simp [condExp_of_not_integrable hint]

end CondExpENNReal

/-! ### 2. Weisz-convention discrete martingale differences -/

section MartingaleDiff

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Weisz-convention discrete martingale differences: $d_0 f = 0$ and
$d_{n+1} f = f_{n+1} - f_n$. -/
def martingaleDiff (f : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => 0
  | n + 1 => f (n + 1) - f n
theorem martingaleDiff_def (f : ℕ → Ω → ℝ) (n : ℕ) :
    martingaleDiff f n = match n with | 0 => 0 | k + 1 => f (k + 1) - f k := by cases n <;> rfl
@[simp, grind =] theorem martingaleDiff_zero (f : ℕ → Ω → ℝ) : martingaleDiff f 0 = 0 := rfl
@[simp, grind =] theorem martingaleDiff_succ (f : ℕ → Ω → ℝ) (n : ℕ) :
    martingaleDiff f (n + 1) = f (n + 1) - f n := rfl
@[simp, grind =] theorem martingaleDiff_zero_proc (n : ℕ) :
    martingaleDiff (0 : ℕ → Ω → ℝ) n = 0 := by cases n <;> simp
@[simp] theorem martingaleDiff_neg (f : ℕ → Ω → ℝ) (n : ℕ) :
    martingaleDiff (-f) n = -martingaleDiff f n := by
  cases n with | zero => simp | succ k => ext ω; simp [sub_eq_add_neg]; ring
theorem martingaleDiff_add (f g : ℕ → Ω → ℝ) (n : ℕ) :
    martingaleDiff (f + g) n = martingaleDiff f n + martingaleDiff g n := by
  cases n with | zero => simp | succ k => ext ω; simp; ring
theorem martingaleDiff_sub (f g : ℕ → Ω → ℝ) (n : ℕ) :
    martingaleDiff (f - g) n = martingaleDiff f n - martingaleDiff g n := by
  cases n with | zero => simp | succ k => ext ω; simp; ring
theorem martingaleDiff_smul (c : ℝ) (f : ℕ → Ω → ℝ) (n : ℕ) :
    martingaleDiff (c • f) n = c • martingaleDiff f n := by
  cases n with | zero => simp | succ k => ext ω; simp [mul_sub]
theorem martingaleDiff_indicator (A : Set Ω) (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleDiff (fun k ↦ A.indicator (f k)) n ω = A.indicator (martingaleDiff f n) ω := by
  cases n with | zero => simp | succ k => by_cases hω : ω ∈ A <;> simp [hω]
theorem sum_range_martingaleDiff (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range (n + 1), martingaleDiff f k ω = f n ω - f 0 ω := by
  rw [Finset.sum_range_succ', martingaleDiff_zero, Pi.zero_apply, add_zero]
  exact Finset.sum_range_sub (fun k ↦ f k ω) n
theorem sum_martingaleDiff_sq_eq_quadraticVariation (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range (n + 1), ‖martingaleDiff f k ω‖ ^ 2 = quadraticVariation f n ω := by
  rw [Finset.sum_range_succ', martingaleDiff_zero, Pi.zero_apply, norm_zero, sq, mul_zero,
    add_zero, quadraticVariation_def]; rfl
theorem StronglyAdapted.martingaleDiff {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) :
    StronglyAdapted ℱ (MeasureTheory.martingaleDiff f) := fun n ↦ by
  cases n with
  | zero => simp [stronglyMeasurable_zero]
  | succ k => exact (hf (k + 1)).sub ((hf k).mono (ℱ.mono (Nat.le_succ k)))
theorem Martingale.condExp_martingaleDiff_succ [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) (n : ℕ) : μ[martingaleDiff f (n + 1) | ℱ n] =ᵐ[μ] 0 := by
  rw [martingaleDiff_succ]
  refine (condExp_sub (hf.integrable (n + 1)) (hf.integrable n) (ℱ n)).trans ?_
  filter_upwards [hf.condExp_ae_eq (Nat.le_succ n),
    (condExp_of_stronglyMeasurable (ℱ.le n) (hf.stronglyMeasurable n)
      (hf.integrable n)).eventuallyEq] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]
end MartingaleDiff

/-! ### 3. `ℝ≥0∞`-valued maximal, quadratic, conditional quadratic, total, and jump operators -/

section Operators

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Finite-horizon maximal operator $f^*_n(\omega) = \sup_{i \le n} |f_i(\omega)|$ in `ℝ≥0∞`. -/
def martingaleMaximalUpTo (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ i ≤ n, ‖f i ω‖ₑ

theorem martingaleMaximalUpTo_def (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo f n ω = ⨆ i ≤ n, ‖f i ω‖ₑ := rfl
@[simp, grind =] theorem martingaleMaximalUpTo_zero (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaximalUpTo f 0 ω = ‖f 0 ω‖ₑ := by simp [martingaleMaximalUpTo_def]

theorem martingaleMaximalUpTo_succ (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo f (n + 1) ω = max (martingaleMaximalUpTo f n ω) ‖f (n + 1) ω‖ₑ := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (max_le (iSup₂_le fun i hi ↦ ?_) ?_)
  · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact le_max_of_le_left (le_iSup₂ (f := fun j _ ↦ ‖f j ω‖ₑ) i (Nat.lt_succ_iff.mp hlt))
    · exact le_max_right _ _
  · exact le_iSup₂ (f := fun j _ ↦ ‖f j ω‖ₑ) i (hi.trans (Nat.le_succ n))
  · exact le_iSup₂ (f := fun j _ ↦ ‖f j ω‖ₑ) (n + 1) le_rfl
theorem monotone_martingaleMaximalUpTo (f : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun n ↦ martingaleMaximalUpTo f n ω) := fun _ _ hmn ↦
  iSup₂_le fun i hi ↦ le_iSup₂ (f := fun j _ ↦ ‖f j ω‖ₑ) i (hi.trans hmn)
theorem martingaleMaximalUpTo_lt_top (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo f n ω < ⊤ := by
  induction n with | zero => simp | succ k ih =>
    rw [martingaleMaximalUpTo_succ]; exact max_lt ih (by simp)
theorem martingaleMaximalUpTo_eq_ofReal_partialSups (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo f n ω = ENNReal.ofReal (partialSups (fun k ω' ↦ |f k ω'|) n ω) := by
  induction n with
  | zero => simp [Real.eNorm_eq_ofReal_abs]
  | succ k ih =>
    rw [martingaleMaximalUpTo_succ, ih, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_max]
    congr 1; simp
private lemma measurable_iSup_le_nat {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ i ≤ n, Measurable (g i)) :
    Measurable (fun ω ↦ ⨆ i ≤ n, g i ω) :=
  Measurable.iSup fun i ↦ Measurable.iSup fun hi ↦ hg i hi
theorem StronglyAdapted.measurable_martingaleMaximalUpTo {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) (n : ℕ) : Measurable[ℱ n] (martingaleMaximalUpTo f n) :=
  @measurable_iSup_le_nat Ω (ℱ n) n (fun i ω ↦ ‖f i ω‖ₑ) fun i hi _ ht ↦
    ((hf i).mono (ℱ.mono hi)).eNorm ht
@[simp, grind =] theorem martingaleMaximalUpTo_zero_proc (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo (0 : ℕ → Ω → ℝ) n ω = 0 := by simp [martingaleMaximalUpTo_def]
@[simp] theorem martingaleMaximalUpTo_neg (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo (-f) n ω = martingaleMaximalUpTo f n ω := by
  simp [martingaleMaximalUpTo_def]
theorem martingaleMaximalUpTo_add_le (f g : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo (f + g) n ω ≤
      martingaleMaximalUpTo f n ω + martingaleMaximalUpTo g n ω :=
  iSup₂_le fun i hi ↦ (eNorm_add_le (f i ω) (g i ω)).trans (add_le_add
    (le_iSup₂ (f := fun j _ ↦ ‖f j ω‖ₑ) i hi) (le_iSup₂ (f := fun j _ ↦ ‖g j ω‖ₑ) i hi))
theorem martingaleMaximalUpTo_smul (c : ℝ) (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo (c • f) n ω = ‖c‖ₑ * martingaleMaximalUpTo f n ω := by
  simp only [martingaleMaximalUpTo_def, Pi.smul_apply, smul_eq_mul, eNorm_mul]
  rw [ENNReal.mul_iSup]; congr 1 with i; rw [ENNReal.mul_iSup]
theorem martingaleMaximalUpTo_indicator (A : Set Ω) (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo (fun k ↦ A.indicator (f k)) n ω =
      A.indicator (martingaleMaximalUpTo f n) ω := by
  by_cases hω : ω ∈ A <;> simp [martingaleMaximalUpTo_def, hω]

/-- Infinite-horizon maximal operator $f^*(\omega) = \sup_{n \in \mathbb{N}} |f_n(\omega)|$. -/
def martingaleMaximal (f : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, ‖f n ω‖ₑ
theorem martingaleMaximal_def (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaximal f ω = ⨆ n : ℕ, ‖f n ω‖ₑ := rfl
theorem le_martingaleMaximal (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ‖f n ω‖ₑ ≤ martingaleMaximal f ω := le_iSup (fun k ↦ ‖f k ω‖ₑ) n
theorem martingaleMaximalUpTo_le_martingaleMaximal (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleMaximalUpTo f n ω ≤ martingaleMaximal f ω :=
  iSup₂_le fun i _ ↦ le_martingaleMaximal f i ω
theorem martingaleMaximal_eq_iSup_upTo (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaximal f ω = ⨆ n : ℕ, martingaleMaximalUpTo f n ω :=
  le_antisymm (iSup_le fun n ↦ le_iSup_of_le n (le_iSup₂ (f := fun i _ ↦ ‖f i ω‖ₑ) n le_rfl))
    (iSup_le fun n ↦ martingaleMaximalUpTo_le_martingaleMaximal f n ω)
theorem measurable_martingaleMaximal {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (martingaleMaximal f) := Measurable.iSup fun n ↦ (hf n).eNorm
theorem StronglyAdapted.measurable_martingaleMaximal {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) : Measurable (martingaleMaximal f) :=
  MeasureTheory.measurable_martingaleMaximal fun n ↦ ((hf n).mono (ℱ.le n)).measurable
theorem StronglyAdapted.aestronglyMeasurable_martingaleMaximal {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) : AEStronglyMeasurable (martingaleMaximal f) μ :=
  hf.measurable_martingaleMaximal.aestronglyMeasurable
@[simp, grind =] theorem martingaleMaximal_zero (ω : Ω) :
    martingaleMaximal (0 : ℕ → Ω → ℝ) ω = 0 := by simp [martingaleMaximal_def]
@[simp] theorem martingaleMaximal_neg (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaximal (-f) ω = martingaleMaximal f ω := by simp [martingaleMaximal_def]
theorem martingaleMaximal_add_le (f g : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaximal (f + g) ω ≤ martingaleMaximal f ω + martingaleMaximal g ω :=
  iSup_le fun n ↦ (eNorm_add_le (f n ω) (g n ω)).trans
    (add_le_add (le_martingaleMaximal f n ω) (le_martingaleMaximal g n ω))
theorem martingaleMaximal_smul (c : ℝ) (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaximal (c • f) ω = ‖c‖ₑ * martingaleMaximal f ω := by
  simp only [martingaleMaximal_def, Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_iSup]
theorem martingaleMaximal_indicator (A : Set Ω) (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaximal (fun k ↦ A.indicator (f k)) ω = A.indicator (martingaleMaximal f) ω := by
  by_cases hω : ω ∈ A <;> simp [martingaleMaximal_def, hω]

/-- Finite-horizon quadratic variation operator $S_n(f)(\omega) = [f]_n(\omega)^{1/2}$. -/
def martingaleQuadVarUpTo (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (quadraticVariation f n ω))
theorem martingaleQuadVarUpTo_def (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo f n ω = ENNReal.ofReal (Real.sqrt (quadraticVariation f n ω)) := rfl
@[simp, grind =] theorem martingaleQuadVarUpTo_zero (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleQuadVarUpTo f 0 ω = 0 := by simp [martingaleQuadVarUpTo_def]
@[simp, grind =] theorem martingaleQuadVarUpTo_zero_proc (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo (0 : ℕ → Ω → ℝ) n ω = 0 := by
  simp [martingaleQuadVarUpTo_def, quadraticVariation_def]
theorem martingaleQuadVarUpTo_lt_top (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo f n ω < ⊤ := ENNReal.ofReal_lt_top
theorem martingaleQuadVarUpTo_sq (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo f n ω ^ (2 : ℝ) = ENNReal.ofReal (quadraticVariation f n ω) := by
  rw [martingaleQuadVarUpTo_def, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (quadraticVariation_nonneg f n ω) (by norm_num),
    ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
theorem martingaleQuadVarUpTo_eq_sum_enorm_sq (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo f n ω =
      (∑ k ∈ Finset.range (n + 1), ‖martingaleDiff f k ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [martingaleQuadVarUpTo_def, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (quadraticVariation_nonneg f n ω) (by norm_num)]
  congr 1
  rw [← sum_martingaleDiff_sq_eq_quadraticVariation,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ← ENNReal.ofReal_pow (norm_nonneg _)]
theorem monotone_martingaleQuadVarUpTo (f : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun n ↦ martingaleQuadVarUpTo f n ω) := fun _ _ hmn ↦
  ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (monotone_quadraticVariation f ω hmn))
theorem StronglyAdapted.measurable_martingaleQuadVarUpTo {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) (n : ℕ) : Measurable[ℱ n] (martingaleQuadVarUpTo f n) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (hf.quadraticVariation n).measurable)
@[simp] theorem martingaleQuadVarUpTo_neg (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo (-f) n ω = martingaleQuadVarUpTo f n ω := by
  simp [martingaleQuadVarUpTo_def]
theorem martingaleQuadVarUpTo_smul (c : ℝ) (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo (c • f) n ω = ‖c‖ₑ * martingaleQuadVarUpTo f n ω := by
  rw [martingaleQuadVarUpTo_def, quadraticVariation_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (abs_nonneg c), Real.eNorm_eq_ofReal_abs,
    martingaleQuadVarUpTo_def]
theorem martingaleQuadVarUpTo_add_le (f g : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo (f + g) n ω ≤
      martingaleQuadVarUpTo f n ω + martingaleQuadVarUpTo g n ω := by
  rw [martingaleQuadVarUpTo_def, martingaleQuadVarUpTo_def, martingaleQuadVarUpTo_def,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  let a : ℕ → ℝ := fun k ↦ ‖f (k + 1) ω - f k ω‖
  let b : ℕ → ℝ := fun k ↦ ‖g (k + 1) ω - g k ω‖
  have hcs_sqrt : ∑ k ∈ Finset.range n, a k * b k ≤
      Real.sqrt (quadraticVariation f n ω) * Real.sqrt (quadraticVariation g n ω) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← Real.sqrt_mul (quadraticVariation_nonneg f n ω)]
    exact Real.sqrt_le_sqrt (by simpa only [quadraticVariation_def, a, b] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) a b)
  calc quadraticVariation (f + g) n ω
      ≤ ∑ k ∈ Finset.range n, (a k + b k) ^ 2 := by
        rw [quadraticVariation_def]
        exact Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (by
          simpa [a, b, add_sub_add_comm] using
            norm_add_le (f (k + 1) ω - f k ω) (g (k + 1) ω - g k ω)) 2
    _ = quadraticVariation f n ω + 2 * ∑ k ∈ Finset.range n, a k * b k +
          quadraticVariation g n ω := by
        simp only [add_sq, Finset.sum_add_distrib, quadraticVariation_def, a, b]
        rw [Finset.mul_sum]; congr 1; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (Real.sqrt (quadraticVariation f n ω) + Real.sqrt (quadraticVariation g n ω)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (quadraticVariation_nonneg f n ω),
          Real.sq_sqrt (quadraticVariation_nonneg g n ω)]; linarith
theorem martingaleQuadVarUpTo_indicator (A : Set Ω) (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo (fun k ↦ A.indicator (f k)) n ω =
      A.indicator (martingaleQuadVarUpTo f n) ω := by
  by_cases hω : ω ∈ A <;> simp [martingaleQuadVarUpTo_def, quadraticVariation_def, hω]

/-- Infinite-horizon quadratic variation operator $S(f)(\omega) = \sup_n S_n(f)(\omega)$. -/
def martingaleQuadVar (f : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, martingaleQuadVarUpTo f n ω
theorem martingaleQuadVar_def (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleQuadVar f ω = ⨆ n : ℕ, martingaleQuadVarUpTo f n ω := rfl
theorem martingaleQuadVarUpTo_le_martingaleQuadVar (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleQuadVarUpTo f n ω ≤ martingaleQuadVar f ω :=
  le_iSup (fun k ↦ martingaleQuadVarUpTo f k ω) n

theorem martingaleQuadVar_eq_tsum_enorm_sq (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleQuadVar f ω = (∑' k : ℕ, ‖martingaleDiff f k ω‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  let S : ℕ → ℝ≥0∞ := fun n ↦ ∑ k ∈ Finset.range (n + 1), ‖martingaleDiff f k ω‖ₑ ^ 2
  have hsum : ∑' k : ℕ, ‖martingaleDiff f k ω‖ₑ ^ 2 = ⨆ n : ℕ, S n := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact le_antisymm
      (iSup_le fun n ↦ le_iSup_of_le n
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n))))
      (iSup_le fun n ↦ le_iSup (fun m ↦ ∑ k ∈ Finset.range m, ‖martingaleDiff f k ω‖ₑ ^ 2) (n + 1))
  rw [hsum, martingaleQuadVar_def]
  simp_rw [martingaleQuadVarUpTo_eq_sum_enorm_sq]
  refine le_antisymm (iSup_le fun n ↦ ENNReal.rpow_le_rpow (le_iSup S n) (by norm_num)) ?_
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num), ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  refine iSup_le fun n ↦ ?_
  calc S n = (S n ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ (⨆ k, S k ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (le_iSup (fun k ↦ S k ^ (1 / 2 : ℝ)) n) (by norm_num)

theorem measurable_martingaleQuadVar {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (martingaleQuadVar f) :=
  Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (by
      rw [show quadraticVariation f n = fun ω ↦ ∑ k ∈ Finset.range n, ‖f (k + 1) ω - f k ω‖ ^ 2
        from funext (quadraticVariation_def f n)]
      exact Finset.measurable_sum _ fun k _ ↦ (((hf (k + 1)).sub (hf k)).norm.pow_const 2)))

theorem StronglyAdapted.measurable_martingaleQuadVar {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) : Measurable (martingaleQuadVar f) :=
  MeasureTheory.measurable_martingaleQuadVar fun n ↦ ((hf n).mono (ℱ.le n)).measurable
theorem StronglyAdapted.aestronglyMeasurable_martingaleQuadVar {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) : AEStronglyMeasurable (martingaleQuadVar f) μ :=
  hf.measurable_martingaleQuadVar.aestronglyMeasurable

@[simp, grind =] theorem martingaleQuadVar_zero (ω : Ω) :
    martingaleQuadVar (0 : ℕ → Ω → ℝ) ω = 0 := by simp [martingaleQuadVar_def]
@[simp] theorem martingaleQuadVar_neg (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleQuadVar (-f) ω = martingaleQuadVar f ω := by
  simp only [martingaleQuadVar_def, martingaleQuadVarUpTo_neg]
theorem martingaleQuadVar_add_le (f g : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleQuadVar (f + g) ω ≤ martingaleQuadVar f ω + martingaleQuadVar g ω :=
  iSup_le fun n ↦ (martingaleQuadVarUpTo_add_le f g n ω).trans
    (add_le_add (martingaleQuadVarUpTo_le_martingaleQuadVar f n ω)
      (martingaleQuadVarUpTo_le_martingaleQuadVar g n ω))
theorem martingaleQuadVar_smul (c : ℝ) (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleQuadVar (c • f) ω = ‖c‖ₑ * martingaleQuadVar f ω := by
  simp only [martingaleQuadVar_def, martingaleQuadVarUpTo_smul, ENNReal.mul_iSup]
theorem martingaleQuadVar_indicator (A : Set Ω) (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleQuadVar (fun k ↦ A.indicator (f k)) ω = A.indicator (martingaleQuadVar f) ω := by
  by_cases hω : ω ∈ A <;> simp [martingaleQuadVar_def, martingaleQuadVarUpTo_indicator, hω]

/-- Finite-horizon conditional quadratic variation
$s_n(f) = (\sum_{k < n} \mathbb{E}[|d_{k+1} f|^2 \mid \mathcal{F}_k])^{1/2}$, using
`extCondExp` so non-$L^2$ increments are handled cleanly in `[0, ∞]`. -/
def martingaleCondQuadVarUpTo (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range n,
    extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω) ^ (1 / 2 : ℝ)

theorem martingaleCondQuadVarUpTo_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    martingaleCondQuadVarUpTo f ℱ μ n ω = (∑ k ∈ Finset.range n,
      extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω) ^ (1 / 2 : ℝ) := rfl

@[simp, grind =] theorem martingaleCondQuadVarUpTo_zero (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (ω : Ω) : martingaleCondQuadVarUpTo f ℱ μ 0 ω = 0 := by
  simp [martingaleCondQuadVarUpTo_def]
@[simp, grind =] theorem martingaleCondQuadVarUpTo_zero_proc (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : martingaleCondQuadVarUpTo (0 : ℕ → Ω → ℝ) ℱ μ n ω = 0 := by
  simp [martingaleCondQuadVarUpTo_def, show (fun _ : Ω ↦ (0 : ℝ≥0∞)) = 0 from rfl]

theorem martingaleCondQuadVarUpTo_sq (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    martingaleCondQuadVarUpTo f ℱ μ n ω ^ (2 : ℝ) = ∑ k ∈ Finset.range n,
      extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω := by
  rw [martingaleCondQuadVarUpTo_def, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
    ENNReal.rpow_one]

theorem monotone_martingaleCondQuadVarUpTo (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (ω : Ω) :
    Monotone (fun n ↦ martingaleCondQuadVarUpTo f ℱ μ n ω) := fun _ _ hmn ↦ by
  dsimp only; rw [martingaleCondQuadVarUpTo_def, martingaleCondQuadVarUpTo_def]
  exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) (by norm_num)

theorem measurable_martingaleCondQuadVarUpTo_add_one (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) :
    Measurable[ℱ n] (martingaleCondQuadVarUpTo f ℱ μ (n + 1)) :=
  Measurable.pow_const (Finset.measurable_sum _ fun k hk ↦
    (measurable_extCondExp (ℱ k) μ _).mono
      (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) le_rfl) (1 / 2 : ℝ)

theorem measurable_martingaleCondQuadVarUpTo (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) : Measurable[ℱ n] (martingaleCondQuadVarUpTo f ℱ μ n) := by
  cases n with
  | zero =>
    have h0 : martingaleCondQuadVarUpTo f ℱ μ 0 = 0 := funext fun ω ↦ by simp
    rw [h0]; exact measurable_const
  | succ k =>
    exact (measurable_martingaleCondQuadVarUpTo_add_one f ℱ μ k).mono
      (ℱ.mono (Nat.le_succ k)) le_rfl

@[simp] theorem martingaleCondQuadVarUpTo_neg (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    martingaleCondQuadVarUpTo (-f) ℱ μ n ω = martingaleCondQuadVarUpTo f ℱ μ n ω := by
  simp_rw [martingaleCondQuadVarUpTo_def, Pi.neg_apply]
  congr 2 with k
  have h : (fun ω' ↦ ‖-f (k + 1) ω' - -f k ω'‖ₑ ^ 2) = fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 := by
    ext ω'; rw [neg_sub_neg, ← eNorm_neg (f (k + 1) ω' - f k ω'), neg_sub]
  rw [h]

theorem martingaleCondQuadVarUpTo_smul_ae_eq [IsFiniteMeasure μ] (c : ℝ) {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) (n : ℕ) :
    martingaleCondQuadVarUpTo (c • f) ℱ μ n =ᵐ[μ]
      fun ω ↦ ‖c‖ₑ * martingaleCondQuadVarUpTo f ℱ μ n ω := by
  have hterm : ∀ k : ℕ, extCondExp (ℱ k) μ
      (fun ω' ↦ ‖(c • f) (k + 1) ω' - (c • f) k ω'‖ₑ ^ 2) =ᵐ[μ]
      fun ω ↦ ((‖c‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) *
        extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω := fun k ↦ by
    have heq : (fun ω' ↦ ‖(c • f) (k + 1) ω' - (c • f) k ω'‖ₑ ^ 2) =
        fun ω' ↦ ((‖c‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) * ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 := by
      ext ω'; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, eNorm_eq_nnNorm, nnNorm_mul,
        ENNReal.coe_mul, mul_pow, ENNReal.coe_pow]
    rw [heq]
    exact extCondExp_const_mul_ae_eq (ℱ k) (‖c‖₊ ^ 2)
      ((((hf (k + 1)).mono (ℱ.le (k + 1))).sub ((hf k).mono (ℱ.le k))).eNorm.pow_const
        2).aemeasurable
  filter_upwards [ae_ball_iff (Finset.countable_toSet (Finset.range n)) |>.mpr fun k _ ↦ hterm k]
    with ω hω
  rw [martingaleCondQuadVarUpTo_def, Finset.sum_congr rfl fun k hk ↦ hω k hk,
    ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    eNorm_eq_nnNorm, martingaleCondQuadVarUpTo_def]

theorem martingaleCondQuadVarUpTo_indicator_ae_eq [IsFiniteMeasure μ] {A : Set Ω}
    (hA : ∀ n, MeasurableSet[ℱ n] A) {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) (n : ℕ) :
    martingaleCondQuadVarUpTo (fun k ↦ A.indicator (f k)) ℱ μ n =ᵐ[μ]
      A.indicator (martingaleCondQuadVarUpTo f ℱ μ n) := by
  have hterm : ∀ k : ℕ, extCondExp (ℱ k) μ
      (fun ω' ↦ ‖A.indicator (f (k + 1)) ω' - A.indicator (f k) ω'‖ₑ ^ 2) =ᵐ[μ]
      A.indicator (extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2)) := fun k ↦ by
    have heq : (fun ω' ↦ ‖A.indicator (f (k + 1)) ω' - A.indicator (f k) ω'‖ₑ ^ 2) =
        A.indicator (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) := by
      ext ω'; by_cases hω' : ω' ∈ A <;> simp [hω']
    rw [heq]
    exact extCondExp_indicator_ae_eq (ℱ k)
      ((((hf (k + 1)).mono (ℱ.le (k + 1))).sub ((hf k).mono (ℱ.le k))).eNorm.pow_const
        2).aemeasurable (hA k)
  filter_upwards [ae_ball_iff (Finset.countable_toSet (Finset.range n)) |>.mpr fun k _ ↦ hterm k]
    with ω hω
  rw [martingaleCondQuadVarUpTo_def, Finset.sum_congr rfl fun k hk ↦ hω k hk]
  by_cases hωA : ω ∈ A
  · simp [hωA, martingaleCondQuadVarUpTo_def]
  · simp [hωA]

/-- Bridge to `predictableQuadVariation` on locally $L^2$ increments. -/
theorem martingaleCondQuadVarUpTo_ae_eq_predictableQuadVariation [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (n : ℕ)
    (hint : ∀ k < n, Integrable (fun ω ↦ ‖f (k + 1) ω - f k ω‖ ^ 2) μ) :
    martingaleCondQuadVarUpTo f ℱ μ n =ᵐ[μ] fun ω ↦
      ENNReal.ofReal (Real.sqrt (max (predictableQuadVariation f ℱ μ n ω) 0)) := by
  have hterm : ∀ k < n, extCondExp (ℱ k) μ
      (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ ^ 2 | ℱ k] ω) := fun k hk ↦ by
    have heq : (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) =
        fun ω' ↦ ENNReal.ofReal (‖f (k + 1) ω' - f k ω'‖ ^ 2) := by
      ext ω'
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq]
    exact extCondExp_ofReal_ae_eq (ℱ.le k) (.of_forall fun _ ↦ sq_nonneg _) (hint k hk)
  have hnn : ∀ k < n, ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ ^ 2 | ℱ k] ω := fun _ _ ↦
    condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [ae_ball_iff (Finset.countable_toSet (Finset.range n)) |>.mpr
      fun k hk ↦ hterm k (Finset.mem_range.mp hk),
    ae_ball_iff (Finset.countable_toSet (Finset.range n)) |>.mpr
      fun k hk ↦ hnn k (Finset.mem_range.mp hk)] with ω h1 h2
  have hsum_nn : 0 ≤ predictableQuadVariation f ℱ μ n ω := by
    rw [predictableQuadVariation_def]; exact Finset.sum_nonneg fun k hk ↦ h2 k hk
  rw [martingaleCondQuadVarUpTo_def, Finset.sum_congr rfl fun k hk ↦ h1 k hk,
    ← ENNReal.ofReal_sum_of_nonneg fun k hk ↦ h2 k hk, ← predictableQuadVariation_def,
    max_eq_left hsum_nn, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hsum_nn (by norm_num)]

private lemma two_mul_le_ofReal_rat_sq {q : ℚ} (hq : 0 < q) (u v : ℝ≥0∞) :
    2 * u * v ≤ ENNReal.ofReal (q : ℝ) * u ^ 2 + ENNReal.ofReal (q⁻¹ : ℝ) * v ^ 2 := by
  have hqr : (0 : ℝ) < q := Rat.cast_pos.mpr hq
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rcases eq_top_or_lt_top u with rfl | hu
  · have hqp : ENNReal.ofReal (q : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hqr).ne'
    simp [hqp]
  rcases eq_top_or_lt_top v with rfl | hv
  · simp [hqr]
  rw [← ENNReal.ofReal_toReal hu.ne, ← ENNReal.ofReal_toReal hv.ne,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hqr.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hqr.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : 0 ≤ (q : ℝ)⁻¹ * ((q : ℝ) * u.toReal - v.toReal) ^ 2 := by positivity
  have hid : (q : ℝ) * u.toReal ^ 2 + (q : ℝ)⁻¹ * v.toReal ^ 2 - 2 * u.toReal * v.toReal =
      (q : ℝ)⁻¹ * ((q : ℝ) * u.toReal - v.toReal) ^ 2 := by field_simp; ring
  linarith

private lemma ennreal_rpow_half_add_le_of_rat {C A B : ℝ≥0∞}
    (h : ∀ q : ℚ, 0 < q → C ≤ (1 + ENNReal.ofReal (q : ℝ)) * A +
      (1 + ENNReal.ofReal (q⁻¹ : ℝ)) * B) :
    C ^ (1 / 2 : ℝ) ≤ A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ) := by
  rcases eq_top_or_lt_top A with rfl | hA
  · simp [ENNReal.top_rpow_of_pos]
  rcases eq_top_or_lt_top B with rfl | hB
  · simp [ENNReal.top_rpow_of_pos]
  have hC_lt : C < ⊤ := (h 1 one_pos).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hA, ENNReal.mul_lt_top (by simp) hB⟩)
  set a := A.toReal; set b := B.toReal; set c := C.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg; have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hreal : ∀ q : ℚ, 0 < q → c ≤ (1 + (q : ℝ)) * a + (1 + (q : ℝ)⁻¹) * b := fun q hq ↦ by
    have hqr : (0 : ℝ) < q := Rat.cast_pos.mpr hq
    have hq_le := h q hq
    rw [← ENNReal.ofReal_toReal hA.ne, ← ENNReal.ofReal_toReal hB.ne,
      ← ENNReal.ofReal_toReal hC_lt.ne, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hqr.le,
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hqr.le),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hq_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hq_le
  have hsqrt : Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by
    by_contra! hlt
    have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 < c := by
      simpa only [Real.sq_sqrt hc] using pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    let ψ : ℝ → ℝ := fun ε ↦ (Real.sqrt (a + ε) + Real.sqrt (b + ε)) ^ 2
    have hψ_cont : ContinuousAt ψ 0 := by fun_prop
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp
      (hψ_cont.eventually (Iio_mem_nhds (by simpa [ψ] using hsq)))
    set ε := δ₁ / 2; have hε : 0 < ε := by positivity
    have hψ_lt : ψ ε < c := hsub₁ (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hδ₁))
    set a' := a + ε; set b' := b + ε; have ha' : 0 < a' := by linarith
    have hb' : 0 < b' := by linarith
    set r := Real.sqrt b' / Real.sqrt a'
    have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hb') (Real.sqrt_pos.mpr ha')
    let φ : ℝ → ℝ := fun t ↦ (1 + t) * a' + (1 + t⁻¹) * b'
    have hφ_cont : ContinuousAt φ r := by fun_prop (disch := exact hr_pos.ne')
    have hφ_val : φ r = ψ ε := by
      dsimp only [φ, r, ψ, a', b']; rw [add_mul, add_mul, one_mul, one_mul, inv_div]
      have h1 : Real.sqrt b' / Real.sqrt a' * a' = Real.sqrt a' * Real.sqrt b' := by
        conv_lhs => rhs; rw [← Real.sq_sqrt ha'.le]
        field_simp [(Real.sqrt_pos.mpr ha').ne']
      have h2 : Real.sqrt a' / Real.sqrt b' * b' = Real.sqrt a' * Real.sqrt b' := by
        conv_lhs => rhs; rw [← Real.sq_sqrt hb'.le]
        field_simp [(Real.sqrt_pos.mpr hb').ne']
      rw [h1, h2, add_sq, Real.sq_sqrt ha'.le, Real.sq_sqrt hb'.le]; ring
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Ioi_mem_nhds hr_pos) (hφ_cont.eventually (Iio_mem_nhds (hφ_val ▸ hψ_lt))))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + δ₂ / 2 by linarith)
    obtain ⟨hq_pos, hq_lt⟩ := hsub₂ (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    have hqr : (0 : ℝ) < q := hq_pos
    have hmono : (1 + (q : ℝ)) * a + (1 + (q : ℝ)⁻¹) * b ≤ φ q := by
      dsimp only [φ, a', b']; gcongr <;> linarith
    exact not_le_of_gt (hmono.trans_lt hq_lt) (hreal q (Rat.cast_pos.mp hq_pos))
  rw [← ENNReal.ofReal_toReal hA.ne, ← ENNReal.ofReal_toReal hB.ne,
    ← ENNReal.ofReal_toReal hC_lt.ne]
  dsimp only [a, b, c] at hsqrt
  rw [show ENNReal.ofReal A.toReal ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt A.toReal) by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)],
    show ENNReal.ofReal B.toReal ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt B.toReal) by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)],
    show ENNReal.ofReal C.toReal ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt C.toReal) by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)],
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hsqrt

/-- Subadditivity a.e. of `martingaleCondQuadVarUpTo`. -/
theorem martingaleCondQuadVarUpTo_add_le_ae [IsFiniteMeasure μ] {f g : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) (hg : StronglyAdapted ℱ g) (n : ℕ) :
    martingaleCondQuadVarUpTo (f + g) ℱ μ n ≤ᵐ[μ]
      martingaleCondQuadVarUpTo f ℱ μ n + martingaleCondQuadVarUpTo g ℱ μ n := by
  have hrat : ∀ q : {q : ℚ // 0 < q}, ∀ᵐ ω ∂μ,
      ∑ k ∈ Finset.range n, extCondExp (ℱ k) μ
        (fun ω' ↦ ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2) ω ≤
      (1 + ENNReal.ofReal (q.1 : ℝ)) * ∑ k ∈ Finset.range n, extCondExp (ℱ k) μ
        (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω +
      (1 + ENNReal.ofReal ((q.1)⁻¹ : ℝ)) * ∑ k ∈ Finset.range n, extCondExp (ℱ k) μ
        (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) ω := fun q ↦ by
    have hq0 : 0 ≤ (q.1 : ℝ) := Rat.cast_nonneg.mpr q.2.le
    set c1 : ℝ≥0 := ⟨1 + (q.1 : ℝ), by positivity⟩
    set c2 : ℝ≥0 := ⟨1 + ((q.1)⁻¹ : ℝ), by positivity⟩
    have hc1_eq : (c1 : ℝ≥0∞) = 1 + ENNReal.ofReal (q.1 : ℝ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hq0, ← ENNReal.coe_one, ← ENNReal.coe_add]; rfl
    have hc2_eq : (c2 : ℝ≥0∞) = 1 + ENNReal.ofReal ((q.1)⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hq0), ← ENNReal.coe_one, ← ENNReal.coe_add]
      rfl
    have hterm : ∀ k : ℕ, ∀ᵐ ω ∂μ,
        extCondExp (ℱ k) μ (fun ω' ↦ ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2) ω ≤
          (c1 : ℝ≥0∞) * extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω +
          (c2 : ℝ≥0∞) * extCondExp (ℱ k) μ (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) ω := by
      intro k
      have hXf : AEMeasurable (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) μ :=
        ((((hf (k + 1)).mono (ℱ.le (k + 1))).sub ((hf k).mono (ℱ.le k))).eNorm.pow_const
          2).aemeasurable
      have hXg : AEMeasurable (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) μ :=
        ((((hg (k + 1)).mono (ℱ.le (k + 1))).sub ((hg k).mono (ℱ.le k))).eNorm.pow_const
          2).aemeasurable
      have hXfg : AEMeasurable (fun ω' ↦ ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2) μ :=
        (((((hf (k + 1)).add (hg (k + 1))).mono (ℱ.le (k + 1))).sub
          (((hf k).add (hg k)).mono (ℱ.le k))).eNorm.pow_const 2).aemeasurable
      have hpt : ∀ ω', ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2 ≤
          (c1 : ℝ≥0∞) * ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 +
            (c2 : ℝ≥0∞) * ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2 := fun ω' ↦ by
        have htri : ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ≤
            ‖f (k + 1) ω' - f k ω'‖ₑ + ‖g (k + 1) ω' - g k ω'‖ₑ := by
          simpa [Pi.add_apply, add_sub_add_comm] using
            eNorm_add_le (f (k + 1) ω' - f k ω') (g (k + 1) ω' - g k ω')
        calc ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2
            ≤ (‖f (k + 1) ω' - f k ω'‖ₑ + ‖g (k + 1) ω' - g k ω'‖ₑ) ^ 2 :=
              pow_le_pow_left₀ zero_le htri 2
          _ = ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 +
                2 * ‖f (k + 1) ω' - f k ω'‖ₑ * ‖g (k + 1) ω' - g k ω'‖ₑ +
                ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2 := by ring
          _ ≤ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 +
                (ENNReal.ofReal (q.1 : ℝ) * ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 +
                  ENNReal.ofReal ((q.1)⁻¹ : ℝ) * ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) +
                ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2 := by
              gcongr; exact two_mul_le_ofReal_rat_sq q.2 _ _
          _ = (c1 : ℝ≥0∞) * ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 +
                (c2 : ℝ≥0∞) * ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2 := by rw [hc1_eq, hc2_eq]; ring
      filter_upwards [extCondExp_mono_ae (ℱ k) hXfg
        ((hXf.const_mul (c1 : ℝ≥0∞)).add (hXg.const_mul (c2 : ℝ≥0∞))) (.of_forall hpt),
        extCondExp_add_ae_eq (ℱ k) (hXf.const_mul (c1 : ℝ≥0∞))
          (hXg.const_mul (c2 : ℝ≥0∞)),
        extCondExp_const_mul_ae_eq (ℱ k) c1 hXf,
        extCondExp_const_mul_ae_eq (ℱ k) c2 hXg] with ω ha hb hc hd
      exact ha.trans (hb.trans_le (by simp [hc, hd]))
    filter_upwards [ae_ball_iff (Finset.countable_toSet (Finset.range n)) |>.mpr
      fun k _ ↦ hterm k] with ω hω
    calc ∑ k ∈ Finset.range n, extCondExp (ℱ k) μ
            (fun ω' ↦ ‖(f + g) (k + 1) ω' - (f + g) k ω'‖ₑ ^ 2) ω
        ≤ ∑ k ∈ Finset.range n,
            ((c1 : ℝ≥0∞) * extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω +
            (c2 : ℝ≥0∞) * extCondExp (ℱ k) μ (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) ω) :=
          Finset.sum_le_sum fun k hk ↦ hω k hk
      _ = (1 + ENNReal.ofReal (q.1 : ℝ)) * ∑ k ∈ Finset.range n, extCondExp (ℱ k) μ
              (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω +
            (1 + ENNReal.ofReal ((q.1)⁻¹ : ℝ)) * ∑ k ∈ Finset.range n, extCondExp (ℱ k) μ
              (fun ω' ↦ ‖g (k + 1) ω' - g k ω'‖ₑ ^ 2) ω := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1_eq, hc2_eq]
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  exact ennreal_rpow_half_add_le_of_rat fun q hq ↦ hω ⟨q, hq⟩

/-- Infinite-horizon conditional quadratic variation $s(f) = \sup_n s_n(f)$. -/
def martingaleCondQuadVar (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, martingaleCondQuadVarUpTo f ℱ μ n ω
theorem martingaleCondQuadVar_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (ω : Ω) : martingaleCondQuadVar f ℱ μ ω = ⨆ n : ℕ, martingaleCondQuadVarUpTo f ℱ μ n ω := rfl
theorem martingaleCondQuadVarUpTo_le_martingaleCondQuadVar (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    martingaleCondQuadVarUpTo f ℱ μ n ω ≤ martingaleCondQuadVar f ℱ μ ω :=
  le_iSup (fun k ↦ martingaleCondQuadVarUpTo f ℱ μ k ω) n
theorem measurable_martingaleCondQuadVar (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    Measurable (martingaleCondQuadVar f ℱ μ) :=
  Measurable.iSup fun n ↦ (measurable_martingaleCondQuadVarUpTo f ℱ μ n).mono (ℱ.le n) le_rfl
theorem aestronglyMeasurable_martingaleCondQuadVar (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) : AEStronglyMeasurable (martingaleCondQuadVar f ℱ μ) μ :=
  (measurable_martingaleCondQuadVar f ℱ μ).aestronglyMeasurable
@[simp, grind =] theorem martingaleCondQuadVar_zero (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (ω : Ω) : martingaleCondQuadVar (0 : ℕ → Ω → ℝ) ℱ μ ω = 0 := by
  simp [martingaleCondQuadVar_def]
@[simp] theorem martingaleCondQuadVar_neg (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (ω : Ω) : martingaleCondQuadVar (-f) ℱ μ ω = martingaleCondQuadVar f ℱ μ ω := by
  simp only [martingaleCondQuadVar_def, martingaleCondQuadVarUpTo_neg]

theorem martingaleCondQuadVar_smul_ae_eq [IsFiniteMeasure μ] (c : ℝ) {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) :
    martingaleCondQuadVar (c • f) ℱ μ =ᵐ[μ] fun ω ↦ ‖c‖ₑ * martingaleCondQuadVar f ℱ μ ω := by
  filter_upwards [ae_all_iff.mpr fun n ↦ martingaleCondQuadVarUpTo_smul_ae_eq c hf n] with ω hω
  simp only [martingaleCondQuadVar_def, hω, ENNReal.mul_iSup]

theorem martingaleCondQuadVar_add_le_ae [IsFiniteMeasure μ] {f g : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) (hg : StronglyAdapted ℱ g) :
    martingaleCondQuadVar (f + g) ℱ μ ≤ᵐ[μ]
      martingaleCondQuadVar f ℱ μ + martingaleCondQuadVar g ℱ μ := by
  filter_upwards [ae_all_iff.mpr fun n ↦ martingaleCondQuadVarUpTo_add_le_ae hf hg n] with ω hω
  exact iSup_le fun n ↦ (hω n).trans (add_le_add
    (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar f ℱ μ n ω)
    (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar g ℱ μ n ω))

theorem martingaleCondQuadVar_indicator_ae_eq [IsFiniteMeasure μ] {A : Set Ω}
    (hA : ∀ n, MeasurableSet[ℱ n] A) {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) :
    martingaleCondQuadVar (fun k ↦ A.indicator (f k)) ℱ μ =ᵐ[μ]
      A.indicator (martingaleCondQuadVar f ℱ μ) := by
  filter_upwards [ae_all_iff.mpr fun n ↦ martingaleCondQuadVarUpTo_indicator_ae_eq hA hf n]
    with ω hω
  by_cases hωA : ω ∈ A
  · simp [martingaleCondQuadVar_def, hωA, hω]
  · simp [martingaleCondQuadVar_def, hωA, hω]

/-- Total variation operator $\sum_{n=0}^{\infty} |d_n f(\omega)|$. -/
def martingaleTotalVar (f : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := ∑' n : ℕ, ‖martingaleDiff f n ω‖ₑ
theorem martingaleTotalVar_def (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleTotalVar f ω = ∑' n : ℕ, ‖martingaleDiff f n ω‖ₑ := rfl

theorem measurable_martingaleTotalVar {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (martingaleTotalVar f) := by
  have heq : martingaleTotalVar f =
      fun ω ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n, ‖martingaleDiff f k ω‖ₑ :=
    funext fun ω ↦ by rw [martingaleTotalVar_def, ENNReal.tsum_eq_iSup_nat]
  rw [heq]
  exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun k _ ↦ by
    cases k with | zero => simp [measurable_const] | succ j => exact ((hf (j + 1)).sub (hf j)).eNorm

theorem StronglyAdapted.measurable_martingaleTotalVar {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) : Measurable (martingaleTotalVar f) :=
  MeasureTheory.measurable_martingaleTotalVar fun n ↦ ((hf n).mono (ℱ.le n)).measurable
theorem StronglyAdapted.aestronglyMeasurable_martingaleTotalVar {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) : AEStronglyMeasurable (martingaleTotalVar f) μ :=
  hf.measurable_martingaleTotalVar.aestronglyMeasurable
@[simp, grind =] theorem martingaleTotalVar_zero (ω : Ω) :
    martingaleTotalVar (0 : ℕ → Ω → ℝ) ω = 0 := by simp [martingaleTotalVar_def]
@[simp] theorem martingaleTotalVar_neg (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleTotalVar (-f) ω = martingaleTotalVar f ω := by simp [martingaleTotalVar_def]

theorem martingaleTotalVar_add_le (f g : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleTotalVar (f + g) ω ≤ martingaleTotalVar f ω + martingaleTotalVar g ω := by
  have hadd := tsum_add (f := fun n ↦ ‖martingaleDiff f n ω‖ₑ)
    (g := fun n ↦ ‖martingaleDiff g n ω‖ₑ)
  rw [martingaleTotalVar_def, martingaleTotalVar_def, martingaleTotalVar_def, ← hadd]
  exact tsum_le_tsum fun n ↦ by rw [martingaleDiff_add, Pi.add_apply]; exact eNorm_add_le _ _

theorem martingaleTotalVar_smul (c : ℝ) (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleTotalVar (c • f) ω = ‖c‖ₑ * martingaleTotalVar f ω := by
  simp only [martingaleTotalVar_def, martingaleDiff_smul, Pi.smul_apply, smul_eq_mul, eNorm_mul,
    ENNReal.tsum_mul_left]

theorem martingaleTotalVar_indicator (A : Set Ω) (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleTotalVar (fun k ↦ A.indicator (f k)) ω = A.indicator (martingaleTotalVar f) ω := by
  by_cases hω : ω ∈ A <;> simp [martingaleTotalVar_def, martingaleDiff_indicator, hω]

theorem martingaleQuadVar_le_martingaleTotalVar (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleQuadVar f ω ≤ martingaleTotalVar f ω := by
  rw [martingaleQuadVar_eq_tsum_enorm_sq, martingaleTotalVar_def,
    ← ENNReal.rpow_one (∑' n, ‖martingaleDiff f n ω‖ₑ)]
  conv_rhs => rw [show (1 : ℝ) = ((2 : ℕ) : ℝ) * (1 / 2) by norm_num, ENNReal.rpow_mul,
    ENNReal.rpow_natCast]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ ?_
  have hfin : ∑ k ∈ Finset.range n, ‖martingaleDiff f k ω‖ₑ ^ 2 ≤
      (∑ k ∈ Finset.range n, ‖martingaleDiff f k ω‖ₑ) ^ 2 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sq, add_right_comm]
      exact (add_le_add ih le_rfl).trans le_self_add
  refine hfin.trans (pow_le_pow_left₀ zero_le ?_ 2)
  rw [ENNReal.tsum_eq_iSup_nat]
  exact le_iSup (fun m ↦ ∑ k ∈ Finset.range m, ‖martingaleDiff f k ω‖ₑ) n

/-- Maximal jump operator $\sup_{n \in \mathbb{N}} |d_n f(\omega)|$. -/
def martingaleMaxJump (f : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, ‖martingaleDiff f n ω‖ₑ

theorem martingaleMaxJump_def (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaxJump f ω = ⨆ n : ℕ, ‖martingaleDiff f n ω‖ₑ := rfl
theorem le_martingaleMaxJump (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ‖martingaleDiff f n ω‖ₑ ≤ martingaleMaxJump f ω := le_iSup (fun k ↦ ‖martingaleDiff f k ω‖ₑ) n

theorem measurable_martingaleMaxJump {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (martingaleMaxJump f) :=
  Measurable.iSup fun n ↦ by
    cases n with | zero => simp [measurable_const] | succ k => exact ((hf (k + 1)).sub (hf k)).eNorm

theorem StronglyAdapted.measurable_martingaleMaxJump {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) : Measurable (martingaleMaxJump f) :=
  MeasureTheory.measurable_martingaleMaxJump fun n ↦ ((hf n).mono (ℱ.le n)).measurable
theorem StronglyAdapted.aestronglyMeasurable_martingaleMaxJump {f : ℕ → Ω → ℝ}
    (hf : StronglyAdapted ℱ f) : AEStronglyMeasurable (martingaleMaxJump f) μ :=
  hf.measurable_martingaleMaxJump.aestronglyMeasurable

@[simp, grind =] theorem martingaleMaxJump_zero (ω : Ω) :
    martingaleMaxJump (0 : ℕ → Ω → ℝ) ω = 0 := by simp [martingaleMaxJump_def]
@[simp] theorem martingaleMaxJump_neg (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaxJump (-f) ω = martingaleMaxJump f ω := by simp [martingaleMaxJump_def]
theorem martingaleMaxJump_add_le (f g : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaxJump (f + g) ω ≤ martingaleMaxJump f ω + martingaleMaxJump g ω :=
  iSup_le fun n ↦ by
    rw [martingaleDiff_add, Pi.add_apply]
    exact (eNorm_add_le _ _).trans
      (add_le_add (le_martingaleMaxJump f n ω) (le_martingaleMaxJump g n ω))
theorem martingaleMaxJump_smul (c : ℝ) (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaxJump (c • f) ω = ‖c‖ₑ * martingaleMaxJump f ω := by
  simp only [martingaleMaxJump_def, martingaleDiff_smul, Pi.smul_apply, smul_eq_mul, eNorm_mul,
    ENNReal.mul_iSup]
theorem martingaleMaxJump_indicator (A : Set Ω) (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaxJump (fun k ↦ A.indicator (f k)) ω = A.indicator (martingaleMaxJump f) ω := by
  by_cases hω : ω ∈ A <;> simp [martingaleMaxJump_def, martingaleDiff_indicator, hω]

theorem martingaleMaxJump_le_martingaleQuadVar (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaxJump f ω ≤ martingaleQuadVar f ω := by
  rw [martingaleMaxJump_def, martingaleQuadVar_eq_tsum_enorm_sq]
  refine iSup_le fun n ↦ ?_
  conv_lhs => rw [← ENNReal.rpow_one ‖martingaleDiff f n ω‖ₑ,
    show (1 : ℝ) = ((2 : ℕ) : ℝ) * (1 / 2) by norm_num, ENNReal.rpow_mul, ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow (le_tsum (fun k ↦ ‖martingaleDiff f k ω‖ₑ ^ 2) n)
    (by norm_num)

theorem martingaleMaxJump_le_two_mul_martingaleMaximal (f : ℕ → Ω → ℝ) (ω : Ω) :
    martingaleMaxJump f ω ≤ 2 * martingaleMaximal f ω := by
  refine iSup_le fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    rw [martingaleDiff_succ, Pi.sub_apply, two_mul]
    exact eNorm_sub_le.trans
      (add_le_add (le_martingaleMaximal f (k + 1) ω) (le_martingaleMaximal f k ω))

end Operators

/-! ### 4. Predictable controls and `ℝ≥0∞`-valued Hardy quasinorms -/

section ControlsAndNorms

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {f g : ℕ → Ω → ℝ}

/-- A predictable control sequence `ϱ : ℕ → Ω → ℝ≥0∞` is `ℱ n`-measurable at each `n` and
pointwise nondecreasing in `n`. -/
def IsPredictableControl (ℱ : Filtration ℕ m0) (ϱ : ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ n : ℕ, Measurable[ℱ n] (ϱ n)) ∧ (∀ ω : Ω, Monotone (fun n ↦ ϱ n ω))

theorem isPredictableControl_def (ℱ : Filtration ℕ m0) (ϱ : ℕ → Ω → ℝ≥0∞) :
    IsPredictableControl ℱ ϱ ↔
      (∀ n : ℕ, Measurable[ℱ n] (ϱ n)) ∧ (∀ ω : Ω, Monotone (fun n ↦ ϱ n ω)) := Iff.rfl

/-- Limit `ϱ_∞(ω) = ⨆ n, ϱ n ω` of a predictable control sequence. -/
def predictableControlLim (ϱ : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, ϱ n ω

theorem predictableControlLim_def (ϱ : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    predictableControlLim ϱ ω = ⨆ n : ℕ, ϱ n ω := rfl

theorem IsPredictableControl.measurable_lim {ϱ : ℕ → Ω → ℝ≥0∞}
    (hϱ : IsPredictableControl ℱ ϱ) : Measurable (predictableControlLim ϱ) :=
  Measurable.iSup fun n ↦ (hϱ.1 n).mono (ℱ.le n) le_rfl
theorem IsPredictableControl.aestronglyMeasurable_lim {ϱ : ℕ → Ω → ℝ≥0∞}
    (hϱ : IsPredictableControl ℱ ϱ) : AEStronglyMeasurable (predictableControlLim ϱ) μ :=
  hϱ.measurable_lim.aestronglyMeasurable
theorem IsPredictableControl.zero (ℱ : Filtration ℕ m0) :
    IsPredictableControl ℱ (0 : ℕ → Ω → ℝ≥0∞) := ⟨fun _ ↦ measurable_const, fun _ _ _ _ ↦ le_rfl⟩
theorem IsPredictableControl.add {ϱ₁ ϱ₂ : ℕ → Ω → ℝ≥0∞}
    (h₁ : IsPredictableControl ℱ ϱ₁) (h₂ : IsPredictableControl ℱ ϱ₂) :
    IsPredictableControl ℱ (ϱ₁ + ϱ₂) :=
  ⟨fun n ↦ (h₁.1 n).add (h₂.1 n), fun ω _ _ hmn ↦ add_le_add (h₁.2 ω hmn) (h₂.2 ω hmn)⟩
theorem IsPredictableControl.smul {ϱ : ℕ → Ω → ℝ≥0∞} (c : ℝ≥0∞)
    (hϱ : IsPredictableControl ℱ ϱ) : IsPredictableControl ℱ (fun n ω ↦ c * ϱ n ω) :=
  ⟨fun n ↦ measurable_const.mul (hϱ.1 n), fun ω _ _ hmn ↦ mul_le_mul_right (hϱ.2 ω hmn) c⟩

/-- Predictable quadratic-variation control `S_{n+1}(f) ≤ᵐ ϱ_n` (Weisz $\mathcal{Q}_p$). -/
def IsPredQuadControl (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (ϱ : ℕ → Ω → ℝ≥0∞) : Prop :=
  IsPredictableControl ℱ ϱ ∧ ∀ n : ℕ, martingaleQuadVarUpTo f (n + 1) ≤ᵐ[μ] ϱ n
theorem isPredQuadControl_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (ϱ : ℕ → Ω → ℝ≥0∞) : IsPredQuadControl f ℱ μ ϱ ↔
      IsPredictableControl ℱ ϱ ∧ ∀ n : ℕ, martingaleQuadVarUpTo f (n + 1) ≤ᵐ[μ] ϱ n := Iff.rfl

/-- Predictable maximal control `|f_{n+1}| ≤ᵐ ϱ_n` (Weisz $\mathcal{P}_p$). -/
def IsPredMaxControl (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (ϱ : ℕ → Ω → ℝ≥0∞) : Prop :=
  IsPredictableControl ℱ ϱ ∧ ∀ n : ℕ, (fun ω ↦ ‖f (n + 1) ω‖ₑ) ≤ᵐ[μ] ϱ n
theorem isPredMaxControl_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (ϱ : ℕ → Ω → ℝ≥0∞) : IsPredMaxControl f ℱ μ ϱ ↔
      IsPredictableControl ℱ ϱ ∧ ∀ n : ℕ, (fun ω ↦ ‖f (n + 1) ω‖ₑ) ≤ᵐ[μ] ϱ n := Iff.rfl

theorem IsPredQuadControl.martingaleQuadVar_ae_le {ϱ : ℕ → Ω → ℝ≥0∞}
    (hϱ : IsPredQuadControl f ℱ μ ϱ) : martingaleQuadVar f ≤ᵐ[μ] predictableControlLim ϱ := by
  filter_upwards [ae_all_iff.mpr hϱ.2] with ω hω
  exact iSup_le fun n ↦ match n with
    | 0 => by simp
    | k + 1 => (hω k).trans (le_iSup (fun j ↦ ϱ j ω) k)

theorem IsPredMaxControl.martingaleMaximal_ae_le {ϱ : ℕ → Ω → ℝ≥0∞}
    (h0 : f 0 =ᵐ[μ] 0) (hϱ : IsPredMaxControl f ℱ μ ϱ) :
    martingaleMaximal f ≤ᵐ[μ] predictableControlLim ϱ := by
  filter_upwards [h0, ae_all_iff.mpr hϱ.2] with ω hω0 hω
  exact iSup_le fun n ↦ match n with
    | 0 => by simp [hω0]
    | k + 1 => (hω k).trans (le_iSup (fun j ↦ ϱ j ω) k)

theorem IsPredQuadControl.add {ϱ₁ ϱ₂ : ℕ → Ω → ℝ≥0∞}
    (h₁ : IsPredQuadControl f ℱ μ ϱ₁) (h₂ : IsPredQuadControl g ℱ μ ϱ₂) :
    IsPredQuadControl (f + g) ℱ μ (ϱ₁ + ϱ₂) :=
  ⟨h₁.1.add h₂.1, fun n ↦ (h₁.2 n).mp ((h₂.2 n).mono fun ω h2 h1 ↦
    (martingaleQuadVarUpTo_add_le f g (n + 1) ω).trans (add_le_add h1 h2))⟩
theorem IsPredMaxControl.add {ϱ₁ ϱ₂ : ℕ → Ω → ℝ≥0∞}
    (h₁ : IsPredMaxControl f ℱ μ ϱ₁) (h₂ : IsPredMaxControl g ℱ μ ϱ₂) :
    IsPredMaxControl (f + g) ℱ μ (ϱ₁ + ϱ₂) :=
  ⟨h₁.1.add h₂.1, fun n ↦ (h₁.2 n).mp ((h₂.2 n).mono fun ω h2 h1 ↦
    (eNorm_add_le (f (n + 1) ω) (g (n + 1) ω)).trans (add_le_add h1 h2))⟩

/-- Hardy $H_p^S$ quasinorm `eLpNorm (martingaleQuadVar f) p μ`. -/
def eMartingaleHardySNorm (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) : ℝ≥0∞ :=
  eLpNorm (martingaleQuadVar f) p μ
/-- Hardy $H_p^s$ quasinorm `eLpNorm (martingaleCondQuadVar f ℱ μ) p μ`. -/
def eMartingaleHardysNorm (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : ℝ≥0∞ := eLpNorm (martingaleCondQuadVar f ℱ μ) p μ
/-- Hardy $H_p^*$ quasinorm `eLpNorm (martingaleMaximal f) p μ`. -/
def eMartingaleHardyMaxNorm (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) : ℝ≥0∞ :=
  eLpNorm (martingaleMaximal f) p μ
/-- Predictable Hardy $\mathcal{Q}_p$ quasinorm. -/
def eMartingaleHardyQNorm (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (ϱ : ℕ → Ω → ℝ≥0∞) (_ : IsPredQuadControl f ℱ μ ϱ), eLpNorm (predictableControlLim ϱ) p μ
/-- Predictable Hardy $\mathcal{P}_p$ quasinorm. -/
def eMartingaleHardyPNorm (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (ϱ : ℕ → Ω → ℝ≥0∞) (_ : IsPredMaxControl f ℱ μ ϱ), eLpNorm (predictableControlLim ϱ) p μ
/-- Garsia $\mathcal{G}_p$ quasinorm `eLpNorm (martingaleTotalVar f) p μ`. -/
def eMartingaleGarsiaNorm (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) : ℝ≥0∞ :=
  eLpNorm (martingaleTotalVar f) p μ
/-- Jump $\mathcal{BD}_p$ quasinorm `eLpNorm (martingaleMaxJump f) p μ`. -/
def eMartingaleJumpNorm (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) : ℝ≥0∞ :=
  eLpNorm (martingaleMaxJump f) p μ

theorem eMartingaleHardySNorm_def (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) :
    eMartingaleHardySNorm f p μ = eLpNorm (martingaleQuadVar f) p μ := rfl
theorem eMartingaleHardysNorm_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : eMartingaleHardysNorm f ℱ μ p = eLpNorm (martingaleCondQuadVar f ℱ μ) p μ := rfl
theorem eMartingaleHardyMaxNorm_def (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) :
    eMartingaleHardyMaxNorm f p μ = eLpNorm (martingaleMaximal f) p μ := rfl
theorem eMartingaleHardyQNorm_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : eMartingaleHardyQNorm f ℱ μ p =
      ⨅ (ϱ : ℕ → Ω → ℝ≥0∞) (_ : IsPredQuadControl f ℱ μ ϱ),
        eLpNorm (predictableControlLim ϱ) p μ := rfl
theorem eMartingaleHardyPNorm_def (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : eMartingaleHardyPNorm f ℱ μ p =
      ⨅ (ϱ : ℕ → Ω → ℝ≥0∞) (_ : IsPredMaxControl f ℱ μ ϱ),
        eLpNorm (predictableControlLim ϱ) p μ := rfl
theorem eMartingaleGarsiaNorm_def (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) :
    eMartingaleGarsiaNorm f p μ = eLpNorm (martingaleTotalVar f) p μ := rfl
theorem eMartingaleJumpNorm_def (f : ℕ → Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) :
    eMartingaleJumpNorm f p μ = eLpNorm (martingaleMaxJump f) p μ := rfl

@[simp, grind =] theorem eMartingaleHardySNorm_zero (p : ℝ≥0∞) (μ : Measure Ω) :
    eMartingaleHardySNorm (0 : ℕ → Ω → ℝ) p μ = 0 := by
  simp [eMartingaleHardySNorm_def, show martingaleQuadVar (0 : ℕ → Ω → ℝ) = 0 from funext fun _ ↦
    martingaleQuadVar_zero _]
@[simp, grind =] theorem eMartingaleHardysNorm_zero (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : eMartingaleHardysNorm (0 : ℕ → Ω → ℝ) ℱ μ p = 0 := by
  simp [eMartingaleHardysNorm_def, show martingaleCondQuadVar (0 : ℕ → Ω → ℝ) ℱ μ = 0 from
    funext fun _ ↦ martingaleCondQuadVar_zero _ _ _]
@[simp, grind =] theorem eMartingaleHardyMaxNorm_zero (p : ℝ≥0∞) (μ : Measure Ω) :
    eMartingaleHardyMaxNorm (0 : ℕ → Ω → ℝ) p μ = 0 := by
  simp [eMartingaleHardyMaxNorm_def, show martingaleMaximal (0 : ℕ → Ω → ℝ) = 0 from funext fun _ ↦
    martingaleMaximal_zero _]
@[simp, grind =] theorem eMartingaleHardyQNorm_zero (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : eMartingaleHardyQNorm (0 : ℕ → Ω → ℝ) ℱ μ p = 0 := by
  refine le_antisymm (iInf₂_le_of_le 0 ⟨IsPredictableControl.zero ℱ,
    fun _ ↦ .of_forall fun _ ↦ by simp⟩ ?_) zero_le
  rw [show predictableControlLim (0 : ℕ → Ω → ℝ≥0∞) = 0 from funext fun _ ↦ by
    simp [predictableControlLim_def]]; simp
@[simp, grind =] theorem eMartingaleHardyPNorm_zero (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : eMartingaleHardyPNorm (0 : ℕ → Ω → ℝ) ℱ μ p = 0 := by
  refine le_antisymm (iInf₂_le_of_le 0 ⟨IsPredictableControl.zero ℱ,
    fun _ ↦ .of_forall fun _ ↦ by simp⟩ ?_) zero_le
  rw [show predictableControlLim (0 : ℕ → Ω → ℝ≥0∞) = 0 from funext fun _ ↦ by
    simp [predictableControlLim_def]]; simp
@[simp, grind =] theorem eMartingaleGarsiaNorm_zero (p : ℝ≥0∞) (μ : Measure Ω) :
    eMartingaleGarsiaNorm (0 : ℕ → Ω → ℝ) p μ = 0 := by
  simp [eMartingaleGarsiaNorm_def, show martingaleTotalVar (0 : ℕ → Ω → ℝ) = 0 from funext fun _ ↦
    martingaleTotalVar_zero _]
@[simp, grind =] theorem eMartingaleJumpNorm_zero (p : ℝ≥0∞) (μ : Measure Ω) :
    eMartingaleJumpNorm (0 : ℕ → Ω → ℝ) p μ = 0 := by
  simp [eMartingaleJumpNorm_def, show martingaleMaxJump (0 : ℕ → Ω → ℝ) = 0 from funext fun _ ↦
    martingaleMaxJump_zero _]

theorem eMartingaleHardySNorm_smul (c : ℝ) (hf : StronglyAdapted ℱ f) (p : ℝ≥0∞) :
    eMartingaleHardySNorm (c • f) p μ = ‖c‖ₑ * eMartingaleHardySNorm f p μ := by
  rw [eMartingaleHardySNorm_def, eMartingaleHardySNorm_def,
    show martingaleQuadVar (c • f) = fun ω ↦ ‖c‖ₑ * martingaleQuadVar f ω from
      funext fun ω ↦ martingaleQuadVar_smul c f ω]
  exact eLpNorm_const_mul_ennreal hf.aestronglyMeasurable_martingaleQuadVar
theorem eMartingaleHardyMaxNorm_smul (c : ℝ) (hf : StronglyAdapted ℱ f) (p : ℝ≥0∞) :
    eMartingaleHardyMaxNorm (c • f) p μ = ‖c‖ₑ * eMartingaleHardyMaxNorm f p μ := by
  rw [eMartingaleHardyMaxNorm_def, eMartingaleHardyMaxNorm_def,
    show martingaleMaximal (c • f) = fun ω ↦ ‖c‖ₑ * martingaleMaximal f ω from
      funext fun ω ↦ martingaleMaximal_smul c f ω]
  exact eLpNorm_const_mul_ennreal hf.aestronglyMeasurable_martingaleMaximal
theorem eMartingaleGarsiaNorm_smul (c : ℝ) (hf : StronglyAdapted ℱ f) (p : ℝ≥0∞) :
    eMartingaleGarsiaNorm (c • f) p μ = ‖c‖ₑ * eMartingaleGarsiaNorm f p μ := by
  rw [eMartingaleGarsiaNorm_def, eMartingaleGarsiaNorm_def,
    show martingaleTotalVar (c • f) = fun ω ↦ ‖c‖ₑ * martingaleTotalVar f ω from
      funext fun ω ↦ martingaleTotalVar_smul c f ω]
  exact eLpNorm_const_mul_ennreal hf.aestronglyMeasurable_martingaleTotalVar
theorem eMartingaleJumpNorm_smul (c : ℝ) (hf : StronglyAdapted ℱ f) (p : ℝ≥0∞) :
    eMartingaleJumpNorm (c • f) p μ = ‖c‖ₑ * eMartingaleJumpNorm f p μ := by
  rw [eMartingaleJumpNorm_def, eMartingaleJumpNorm_def,
    show martingaleMaxJump (c • f) = fun ω ↦ ‖c‖ₑ * martingaleMaxJump f ω from
      funext fun ω ↦ martingaleMaxJump_smul c f ω]
  exact eLpNorm_const_mul_ennreal hf.aestronglyMeasurable_martingaleMaxJump
theorem eMartingaleHardysNorm_smul [IsFiniteMeasure μ] (c : ℝ) (hf : StronglyAdapted ℱ f)
    (p : ℝ≥0∞) : eMartingaleHardysNorm (c • f) ℱ μ p = ‖c‖ₑ * eMartingaleHardysNorm f ℱ μ p := by
  rw [eMartingaleHardysNorm_def, eMartingaleHardysNorm_def,
    eLpNorm_congr_ae (martingaleCondQuadVar_smul_ae_eq c hf)]
  exact eLpNorm_const_mul_ennreal (aestronglyMeasurable_martingaleCondQuadVar f ℱ μ)

theorem eMartingaleHardySNorm_add_le (hf : StronglyAdapted ℱ f) (hg : StronglyAdapted ℱ g)
    (p : ℝ≥0∞) : eMartingaleHardySNorm (f + g) p μ ≤
      ENNReal.LpAddConst p * (eMartingaleHardySNorm f p μ + eMartingaleHardySNorm g p μ) :=
  (eLpNorm_mono_eNorm (hf.add hg).aestronglyMeasurable_martingaleQuadVar fun ω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]
    exact martingaleQuadVar_add_le f g ω).trans (eLpNorm_add_le' p)
theorem eMartingaleHardyMaxNorm_add_le (hf : StronglyAdapted ℱ f) (hg : StronglyAdapted ℱ g)
    (p : ℝ≥0∞) : eMartingaleHardyMaxNorm (f + g) p μ ≤
      ENNReal.LpAddConst p * (eMartingaleHardyMaxNorm f p μ + eMartingaleHardyMaxNorm g p μ) :=
  (eLpNorm_mono_eNorm (hf.add hg).aestronglyMeasurable_martingaleMaximal fun ω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]
    exact martingaleMaximal_add_le f g ω).trans (eLpNorm_add_le' p)
theorem eMartingaleGarsiaNorm_add_le (hf : StronglyAdapted ℱ f) (hg : StronglyAdapted ℱ g)
    (p : ℝ≥0∞) : eMartingaleGarsiaNorm (f + g) p μ ≤
      ENNReal.LpAddConst p * (eMartingaleGarsiaNorm f p μ + eMartingaleGarsiaNorm g p μ) :=
  (eLpNorm_mono_eNorm (hf.add hg).aestronglyMeasurable_martingaleTotalVar fun ω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]
    exact martingaleTotalVar_add_le f g ω).trans (eLpNorm_add_le' p)
theorem eMartingaleJumpNorm_add_le (hf : StronglyAdapted ℱ f) (hg : StronglyAdapted ℱ g)
    (p : ℝ≥0∞) : eMartingaleJumpNorm (f + g) p μ ≤
      ENNReal.LpAddConst p * (eMartingaleJumpNorm f p μ + eMartingaleJumpNorm g p μ) :=
  (eLpNorm_mono_eNorm (hf.add hg).aestronglyMeasurable_martingaleMaxJump fun ω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]
    exact martingaleMaxJump_add_le f g ω).trans (eLpNorm_add_le' p)
theorem eMartingaleHardysNorm_add_le [IsFiniteMeasure μ] (hf : StronglyAdapted ℱ f)
    (hg : StronglyAdapted ℱ g) (p : ℝ≥0∞) : eMartingaleHardysNorm (f + g) ℱ μ p ≤
      ENNReal.LpAddConst p * (eMartingaleHardysNorm f ℱ μ p + eMartingaleHardysNorm g ℱ μ p) :=
  (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_martingaleCondQuadVar (f + g) ℱ μ)
    ((martingaleCondQuadVar_add_le_ae hf hg).mono fun ω hω ↦ by
      rw [eNorm_eq_self, eNorm_eq_self]; exact hω)).trans (eLpNorm_add_le' p)
end ControlsAndNorms

/-! ### 5. Regular filtrations and `fairCoinFiltration` witness -/

section RegularFiltration

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A discrete filtration `ℱ` is `R`-regular with respect to `μ` (Weisz Def. 2.18) if `0 < R`
and every a.e.-nonnegative `(ℱ, μ)`-martingale `f` satisfies `f (n + 1) ≤ᵐ[μ] R • f n`. -/
def Filtration.IsRegular (ℱ : Filtration ℕ m0) (μ : Measure Ω) (R : ℝ) : Prop :=
  0 < R ∧ ∀ f : ℕ → Ω → ℝ, Martingale f ℱ μ → (∀ n : ℕ, 0 ≤ᵐ[μ] f n) →
    ∀ n : ℕ, f (n + 1) ≤ᵐ[μ] R • f n
theorem Filtration.isRegular_def (ℱ : Filtration ℕ m0) (μ : Measure Ω) (R : ℝ) :
    ℱ.IsRegular μ R ↔ 0 < R ∧ ∀ f : ℕ → Ω → ℝ, Martingale f ℱ μ → (∀ n : ℕ, 0 ≤ᵐ[μ] f n) →
      ∀ n : ℕ, f (n + 1) ≤ᵐ[μ] R • f n := Iff.rfl

/-- Existential regularity predicate: `ℱ` is regular with respect to `μ` for some `R > 0`. -/
def Filtration.IsRegularBasis (ℱ : Filtration ℕ m0) (μ : Measure Ω) : Prop :=
  ∃ R > 0, ℱ.IsRegular μ R
theorem Filtration.isRegularBasis_def (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    ℱ.IsRegularBasis μ ↔ ∃ R > 0, ℱ.IsRegular μ R := Iff.rfl

/-- Under an `R`-regular filtration, every `ℱ (n + 1)`-measurable extended-nonnegative function `X`
is bounded a.e. by `ENNReal.ofReal R * extCondExp (ℱ n) μ X`. -/
theorem Filtration.IsRegular.ae_le_extCondExp {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {R : ℝ} (hReg : ℱ.IsRegular μ R) {n : ℕ} {X : Ω → ℝ≥0∞}
    (hX : Measurable[ℱ (n + 1)] X) :
    X ≤ᵐ[μ] fun ω ↦ ENNReal.ofReal R * extCondExp (ℱ n) μ X ω := by
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      min (X ω) (M : ℝ≥0∞) ≤ ENNReal.ofReal R *
        ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (M : ℝ≥0∞)).toReal | ℱ n] ω) := fun M ↦ by
    let g : Ω → ℝ := fun ω ↦ (min (X ω) (M : ℝ≥0∞)).toReal
    have hg_sm : StronglyMeasurable[ℱ (n + 1)] g :=
      (ENNReal.measurable_toReal.comp (hX.min measurable_const)).stronglyMeasurable
    have hg_int : Integrable g μ :=
      integrable_min_nat_toReal (hX.mono (ℱ.le (n + 1)) le_rfl).aemeasurable M
    have hstep := hReg.2 (fun k ↦ μ[g | ℱ k]) (martingale_condExp g ℱ μ)
      (fun _ ↦ condExp_nonneg (.of_forall fun _ ↦ ENNReal.toReal_nonneg)) n
    have heq_n1 : μ[g | ℱ (n + 1)] = g :=
      condExp_of_stronglyMeasurable (ℱ.le (n + 1)) hg_sm hg_int
    refine hstep.mono fun ω hω ↦ ?_
    rw [heq_n1] at hω
    have hle_of : ENNReal.ofReal (g ω) ≤ ENNReal.ofReal R * ENNReal.ofReal (μ[g | ℱ n] ω) := by
      rw [← ENNReal.ofReal_mul hReg.1.le]; exact ENNReal.ofReal_le_ofReal hω
    rwa [ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))] at hle_of
  filter_upwards [ae_all_iff.mpr hM] with ω hω
  rw [← iSup_min_nat_eq (X ω)]
  refine iSup_le fun M ↦ (hω M).trans ?_
  rw [extCondExp_def]; gcongr
  exact le_iSup
    (fun K : ℕ ↦ ENNReal.ofReal (μ[fun ω' ↦ (min (X ω') (K : ℝ≥0∞)).toReal | ℱ n] ω)) M

/-- The fair-coin filtration on `Bool` with fair Bernoulli probability measure is `2`-regular. -/
theorem isRegular_fairCoinFiltration :
    fairCoinFiltration.IsRegular
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) 2 := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨by norm_num, fun f hf hnn n ↦ ?_⟩
  have hμ_ae : ∀ P : Bool → Prop, (∀ᵐ b ∂μ, P b) → ∀ b : Bool, P b := fun P hP b ↦ by
    have hzero : μ {b | ¬ P b} = 0 := ae_iff.mp hP
    by_contra hb
    have hpos : 0 < μ {b} := by
      cases b
      · dsimp only [μ]
        rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
          (by simp) rfl, ENNReal.coe_pos]
        exact NNReal.coe_pos.mp (by norm_num [unitInterval.coe_symm_eq])
      · dsimp only [μ]
        rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
          rfl (by simp), ENNReal.coe_pos]
        exact NNReal.coe_pos.mp (by norm_num)
    exact hpos.ne' (le_antisymm (hzero ▸ measure_mono (Set.singleton_subset_iff.mpr hb)) zero_le)
  have hnn_all : ∀ k b, 0 ≤ f k b := fun k ↦ hμ_ae (fun b ↦ 0 ≤ f k b) (hnn k)
  cases n with
  | zero =>
    have hc : f 0 true = f 0 false := by
      have hset : MeasurableSet[fairCoinFiltration 0] {b | f 0 b = f 0 true} :=
        (hf.stronglyMeasurable 0).measurable (measurableSet_singleton (f 0 true))
      rw [fairCoinFiltration_zero] at hset
      rcases MeasurableSpace.measurableSet_bot_iff.mp hset with he | hu
      · exact False.elim ((Set.ext_iff.mp he true).mp rfl)
      · exact ((Set.ext_iff.mp hu false).mpr trivial).symm
    have hint : ∫ b, f 0 b ∂μ = ∫ b, f 1 b ∂μ := by
      rw [← setIntegral_univ (μ := μ), hf.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ,
        setIntegral_univ]
    simp only [μ, ProbabilityTheory.integral_bernoulliMeasure] at hint
    norm_num at hint
    have hsum : f 1 true + f 1 false = 2 * f 0 true := by linarith
    refine .of_forall fun b ↦ ?_
    cases b <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
      linarith [hnn_all 1 true, hnn_all 1 false]
  | succ k =>
    have hce := hf.condExp_ae_eq (Nat.le_succ (k + 1))
    have hsm : StronglyMeasurable[fairCoinFiltration (k + 1)] (f (k + 2)) := by
      rw [fairCoinFiltration_succ]
      exact (hf.stronglyMeasurable (k + 2)).mono le_top
    rw [condExp_of_stronglyMeasurable (fairCoinFiltration.le (k + 1)) hsm (hf.integrable _)] at hce
    refine hce.mono fun b hb ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; linarith [hb, hnn_all (k + 1) b]

/-- The fair-coin filtration on `Bool` with fair Bernoulli probability measure is regular. -/
theorem isRegularBasis_fairCoinFiltration :
    fairCoinFiltration.IsRegularBasis
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) :=
  ⟨2, by norm_num, isRegular_fairCoinFiltration⟩
end RegularFiltration
end MeasureTheory
